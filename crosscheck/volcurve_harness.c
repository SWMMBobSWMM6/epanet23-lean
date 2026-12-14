#include <stdio.h>
#include "epanet2_2.h"
int main(int argc, char **argv){
  EN_Project ph; EN_createproject(&ph);
  int e = EN_open(ph, argv[1], "vc.rpt", "");
  if (e) { printf("EN_open error %d\n", e); return 0; }
  e = EN_openH(ph); if (e) { printf("EN_openH error %d\n", e); return 0; }
  EN_initH(ph, 0);
  int n; EN_getnodeindex(ph, "T1", &n);
  long t, tstep;
  do { e = EN_runH(ph, &t); if (e > 100) { printf("EN_runH error %d\n", e); return 0; }
       double lvl, vol; EN_getnodevalue(ph, n, EN_HEAD, &lvl); lvl -= 20.0; EN_getnodevalue(ph, n, EN_TANKVOLUME, &vol);
       printf("t=%5ld s  level %.3f m  volume %.1f m3\n", t, lvl, vol); EN_nextH(ph, &tstep); } while (tstep > 0);
  return 0;
}
