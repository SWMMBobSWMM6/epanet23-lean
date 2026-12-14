#include <stdio.h>
#include "epanet2_2.h"
int main(int argc, char **argv){
  EN_Project ph; EN_createproject(&ph);
  int e = EN_open(ph, argv[1], "rule.rpt", ""); if (e) { printf("open %d\n", e); return 1; }
  int k1, k2; EN_getlinkindex(ph, "P1", &k1); EN_getlinkindex(ph, "P2", &k2);
  EN_openH(ph); EN_initH(ph, 0);
  long t, tstep;
  do {
    EN_runH(ph, &t);
    double q1, q2; EN_getlinkvalue(ph, k1, EN_FLOW, &q1); EN_getlinkvalue(ph, k2, EN_FLOW, &q2);
    printf("t=%6ld s  P1 flow %7.3f  P2 flow %7.3f\n", t, q1, q2);
    EN_nextH(ph, &tstep);
  } while (tstep > 0);
  return 0;
}
