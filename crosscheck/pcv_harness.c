#include <stdio.h>
#include "epanet2_2.h"
/* PCV with a curve ending at (80 % open, 50 % Kv/Kvo); sweep the setting and report
   the head loss across the valve. SI units (LPS, m). */
int main(int argc, char **argv){
  double s[] = {70, 80, 85, 90, 95, 99, 99.9, 100};
  printf("setting%%  headloss_m\n");
  for (int i = 0; i < 8; i++){
    EN_Project ph; EN_createproject(&ph);
    int e = EN_open(ph, argv[1], "pcv.rpt", ""); if (e) { printf("open %d\n", e); return 1; }
    int k; EN_getlinkindex(ph, "V1", &k);
    EN_setlinkvalue(ph, k, EN_INITSETTING, s[i]);
    e = EN_solveH(ph); if (e > 100) printf("solve %d\n", e);
    double hl; EN_getlinkvalue(ph, k, EN_HEADLOSS, &hl);
    printf("%7.1f  %10.4f\n", s[i], hl);
    EN_close(ph); EN_deleteproject(ph);
  }
  return 0;
}
