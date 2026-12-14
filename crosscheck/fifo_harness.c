#include <stdio.h>
#include "types.h"
#include "funcs.h"
#include "epanet2_2.h"
/* Step hydraulics and quality together; after each quality step compare the
   tank's hydraulic volume with the sum of its FIFO segment volumes. */
int main(int argc, char **argv){
  EN_Project ph; EN_createproject(&ph);
  if (EN_open(ph, argv[1], "fifo.rpt", "")) { printf("open err\n"); return 1; }
  Project *pr = (Project *)ph;
  int n; EN_getnodeindex(ph, "T1", &n);
  int j = n - pr->network.Njuncs, k = pr->network.Nlinks + j;
  EN_openH(ph); EN_initH(ph, 0); EN_openQ(ph); EN_initQ(ph, 0);
  long t, tq, th, tstep;
  do {
    EN_runH(ph, &th); EN_runQ(ph, &tq);
    double vh = pr->network.Tank[j].V, vs = 0, ms = 0; int ns = 0;
    for (Pseg s = pr->quality.FirstSeg[k]; s; s = s->prev) { vs += s->v; ms += s->v * s->c; ns++; }
    double c; EN_getnodevalue(ph, n, EN_QUALITY, &c);
    printf("t=%5ld s  hydraulic V=%8.4f m3  segment V=%8.4f m3  segs=%d  tank C=%.4f\n",
           th, vh * 0.0283168, vs * 0.0283168, ns, c);
    EN_nextH(ph, &tstep); EN_nextQ(ph, &tq);
  } while (tstep > 0);
  EN_closeQ(ph); EN_closeH(ph);
  return 0;
}
