#include <stdio.h>
#include "epanet2_2.h"
int main(int argc, char **argv){
  EN_Project ph; EN_createproject(&ph);
  if (EN_open(ph, argv[1], "rule.rpt", "")) return 1;
  int k1; EN_getlinkindex(ph, "P1", &k1);
  EN_openH(ph); EN_initH(ph, 0);
  long t, tstep;
  do { EN_runH(ph, &t); double q1; EN_getlinkvalue(ph, k1, EN_FLOW, &q1);
       printf("t=%6ld s  P1 flow %7.3f\n", t, q1); EN_nextH(ph, &tstep); } while (tstep > 0 && t < 4000);
  return 0;
}
