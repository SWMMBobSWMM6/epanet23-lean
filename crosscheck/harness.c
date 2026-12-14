#include <stdio.h>
#include <math.h>
#include "types.h"
#include "funcs.h"
#include "epanet2_2.h"
int main(int argc, char** argv){
  EN_Project ph; EN_createproject(&ph);
  int err = EN_open(ph, argv[1], "out.rpt", "");
  if (err) { printf("open err %d\n", err); return 1; }
  Project *pr = (Project*)ph;
  long t; EN_openH(ph); EN_initH(ph, 0); err = EN_runH(ph, &t);
  printf("runH err %d  iterations? relerr %.3g\n", err, pr->hydraul.RelativeError);
  Hydraul *hyd = &pr->hydraul; Network *net = &pr->network;
  for (int i = 1; i <= net->Njuncs; i++){
    double h = hyd->NodeHead[i] - net->Node[i].El;
    double cfa = hyd->Leakage[i].cfa, cva = hyd->Leakage[i].cva;
    double qref = 0.0;
    if (cfa > 0) qref = sqrt(h/cfa);
    if (cva > 0) qref += pow(h/cva, 1.5);
    double qtest = hyd->Leakage[i].qfa + hyd->Leakage[i].qva;
    double hg = h < 0 ? 0 : h;
    double qrefg = 0.0;
    if (cfa > 0) qrefg = sqrt(hg/cfa);
    if (cva > 0) qrefg += pow(hg/cva, 1.5);
    printf("%s pressure %.4f ft  qref %g  qtest %.3e cfs  stock test fails? %d  guarded qref %g\n",
      net->Node[i].ID, h, qref, qtest, fabs(qref - qtest) > 0.0001, qrefg);
  }
  printf("leakagehasconverged() = %d\n", leakagehasconverged(pr));
  // the same check with a deliberately wrong leakage flow at the negative-pressure node
  hyd->Leakage[2].qfa = 10.0;
  printf("after setting J2 qfa = 10 cfs (absurd): leakagehasconverged() = %d\n", leakagehasconverged(pr));
  hyd->Leakage[1].qfa += 10.0;
  printf("same absurd change at J1 (positive pressure): leakagehasconverged() = %d\n", leakagehasconverged(pr));
  return 0;
}
