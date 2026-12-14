"""EPANET 2.3 Lean cross-check: constants, transition-zone hypotheses, pump step size.
Formulas copied from hydcoeffs.c / validate.c (tag v2.3)."""
import math
A1=3.14159265358979323850e+03;A2=1.57079632679489661930e+03;A8=4.61841319859066668690e+00
A9=-8.68588963806503655300e-01;AA=-1.5634601348517065795e+00;AB=3.28895476345399058690e-03
AC=-5.14214965799093883760e-03;pi=math.pi
print("== Stage 1 constant relations (double precision) ==")
print(f"A8 - 5.74*(pi/4)^0.9   = {A8-5.74*(pi/4)**.9:.2e}")
print(f"AB - A8/A1^0.9         = {AB-A8/A1**.9:.2e}   (y1 at Re=4000 equals AB)")
print(f"AA - 1.8*A9            = {AA-1.8*A9:.2e}")
print(f"AC - AA*AB             = {AC-AA*AB:.2e}   (so AC = 1.8*A9*AB)")
print(f"A9 + 2/ln10            = {A9+2/math.log(10):.2e}")
def fafb(e):
    y2=e/3.7+AB; y3=A9*math.log(y2); fa=1/y3**2; fb=(2+AC/(y2*y3))*fa; return fa,fb
print("\n== Stage 1 hypotheses fa >= 1/25, 0 < fb <= 2 fa, over relative roughness e ==")
fa_min=min(fafb(i*1e-5)[0] for i in range(0,20001))
print(f"min fa over e in [0,0.2]: {fa_min:.5f}  (>= 0.04: {fa_min>=0.04})")
lo,hi=0.0,3.0
for _ in range(80):
    mid=(lo+hi)/2
    if fafb(mid)[1]>0: lo=mid
    else: hi=mid
print(f"fb > 0 for relative roughness e < {lo:.4f}")
print("fb <= 2fa for all e in [0,0.2]:", all(fafb(i*1e-5)[1] <= 2*fafb(i*1e-5)[0] for i in range(20001)))
print("\n== Stage 2 pump step, Net1 pump (1-point curve 1500 gpm @ 250 ft) ==")
GPMperCFS=448.831
q1=1500/GPMperCFS; h1=250.0; h0=1.33334*h1; q2=2*q1; h2=0.0
c=math.log((h0-h2)/(h0-h1))/math.log(q2/q1); b=-(h0-h1)/q1**c; R=-b
for RQ in (1e-7, 1e-3):
    qs=(RQ/(c*R))**(1/(c-1))
    gap=RQ*qs*(1-1/c)
    print(f"RQtol={RQ:g}: n={c:.5f} R={R:.4f} ft/cfs^n  switch flow q*={qs:.3e} cfs  step={gap:.3e} ft  window ({qs/c:.3e}, {qs:.3e}) cfs")
