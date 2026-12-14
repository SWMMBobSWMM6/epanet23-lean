#include <stdio.h>
#include "epanet2_2.h"
int main(int argc, char **argv){
  EN_Project ph; EN_createproject(&ph);
  if (EN_open(ph, argv[1], "relop.rpt", "")) return 1;
  const char *ids[] = {"PLT","PLE","PGT","PGE","PLE2"};
  const char *txt[] = {"DEMAND <  10     ","DEMAND <= 10     ","DEMAND >  10     ","DEMAND >= 10     ","DEMAND <= 10.0005"};
  EN_openH(ph); EN_initH(ph, 0);
  long t, tstep; EN_runH(ph, &t); EN_nextH(ph, &tstep); EN_runH(ph, &t);
  int j; EN_getnodeindex(ph, "J1", &j); double d; EN_getnodevalue(ph, j, EN_DEMAND, &d);
  printf("t=%ld s, J1 demand = %.6f L/s\n", t, d);
  for (int i = 0; i < 5; i++) { int k; double s; EN_getlinkindex(ph, ids[i], &k);
    EN_getlinkvalue(ph, k, EN_STATUS, &s);
    printf("IF %s -> rule fired? %s\n", txt[i], s == 0 ? "YES (pipe closed)" : "no"); }
  return 0;
}
