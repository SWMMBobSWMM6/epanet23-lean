# epanet23-lean

[![Lean proofs](https://github.com/SWMMBobSWMM6/epanet23-lean/actions/workflows/lean.yml/badge.svg)](https://github.com/SWMMBobSWMM6/epanet23-lean/actions/workflows/lean.yml)

Lean 4 proofs about the hydraulic core of **EPANET 2.3** (OpenWaterAnalytics/EPANET, tag `v2.3`).
Core Lean only, no Mathlib: 18 files, 146 theorems and lemmas, about 2,400 lines. A clean build takes under 10 seconds.
No `sorry`. No axioms beyond Lean's standard three (`propext`, `Classical.choice`, `Quot.sound`); some theorems use fewer or none. `Audit.lean` prints them.

Part of the SWMM-in-Lean set (SWMM 1, EXTRAN III, SWMM 4, SWMM 5, SWMM5+, SWMM 6). This is the first one for the drinking-water engine.

## Build

```
lake build              # toolchain pinned in lean-toolchain (leanprover/lean4:v4.37.0-rc2)
lake env lean Audit.lean
```

### Checked on every push

GitHub Actions (`.github/workflows/lean.yml`) rebuilds every stage on the pinned toolchain. It fails the build if any source file contains `sorry` or `admit`, or if any audited theorem depends on an axiom beyond Lean's standard three (`scripts/check_axioms.py`). A second, informational job tries the latest stable Lean, v4.37.0.

## What is proved

| Stage | File | EPANET 2.3 source | Result |
|---|---|---|---|
| 1 | `S1_FrictionFactor.lean` | `hydcoeffs.c` `frictionFactor`, `DWpipecoeff` (737-784, 692-734) | The Dunlop cubic meets Hagen-Poiseuille at Re = 2000 and Swamee-Jain at Re = 4000 in **value and slope**, for every roughness. The Swamee-Jain `dfdq` line is the true chain-rule derivative. The Darcy-Weisbach gradient `hgrad` is **strictly positive through the whole 2000–4000 transition** (Bernstein-basis proof). The laminar branch is the same law as f = 64/Re. |
| 2 | `S2_LowFlow.lean` | `pipecoeff`, `emitterheadloss`, `pumpcoeff` (624-689, 504-541, 787-911) | The pipe and emitter low-flow line (`RQtol/Hexp`) joins the power law without a gap, sits above it, and keeps head loss strictly increasing. **The pump version (`hgrad = RQtol`, no `/n`) leaves a step at the switch flow, and the head loss goes down across a window (q\*/n, q\*).** With `RQtol/n` the step closes and the law is monotone again (proved). |
| 3 | `S3_Barrier.lean` | `addlowerbarrier`, `addupperbarrier` (69-101), `leakage.c` copy | Barrier values have the right sign. Gradient increments lie strictly between 0 and 1e9, and they are the true derivative of the value added. Taken together they form the two walls of the PDA window 0 ≤ D ≤ Dfull. |
| 4 | `S4_Network.lean` | GGA equations (`hydsolver.c`) | Tellegen's identity on an EPANET network. **Flows are unique:** two solutions with the same demands and fixed heads have the same flow in every link whenever every link's head loss is strictly increasing. Head drops across links then match too. |
| 5 | `S5_Leakage.lean` | `leakage.c` (new in 2.3) | Node-emitter bookkeeping and per-pipe reporting count the same leak water (junction–junction and junction–tank pipes). The fixed- and variable-area emitter laws reproduce FAVAD. **`leakagehasconverged` passes at every junction with negative pressure, whatever the leakage flow.** A `MAX(h,0)` guard fixes it (proved). |
| 6 | `S6_Capstone.lean` | Stages 2 + 4 | A network of regularised HW/CM pipes has exactly one set of flows. A stock power-function pump breaks the hypothesis. |
| 7 | `S7_PcvCurve.lean` | `pcvlosscoeff` (205-235) | Above the last curve point the PCV line aims at (1, 1) instead of (100 %, 100 %). It arrives at fully open short by 99·(x − y)/(x − 1) points, so Kv/Kvo steps at 100 %. For a normal curve it sits below the intended line, which gives too much head loss. The `100.` repair meets fully open exactly. |
| 8 | `S8_TankLevels.lean` | `tanklevels` (hydraul.c) | The "empty within the next second" snap tests `V − q` where the "full" test uses `V + q`. A draining tank above empty is never snapped. A filling tank within one second of empty is snapped back, deleting the inflow. The `V + q` repair is bounded and mirrors the full test. |
| 9 | `S9_ValveStatus.lean` | `prvstatus`, `psvstatus`, `fcvstatus` (hydstatus.c) | No OPEN→ACTIVE→OPEN flip (or the reverse) for a PRV or PSV, provided the solver's open-valve head loss differs from the status code's Km·q² by less than 2·Htol. With Km = 0 that holds for flows under 1000 cfs at the default Htol. Reverse flow always closes the valve, and the two CLOSED tests are mutually exclusive. FCV's become-active and stay-active tests are exact complements. |
| 10 | `S10_PumpCurve.lean` | `customcurvepump`, `curvecoeff`, `pumpcoeff` CUSTOM | Neighbouring segments agree at every knot, and head strictly falls on each segment and across knots. The speed setting is exactly the affinity law H_s(q) = s²·H(q/s). Custom pumps therefore satisfy Stage 4's hypothesis, which stock power-function pumps do not. |
| 11 | `S11_TankMixing.lean` | `tankmix1`, `tankmix2` (qualreact.c) | Each complete-mix and two-compartment step conserves mass (stored + outflow + overflow = old + inflow). The mixed concentration stays between the old tank value and the inflow value. Mass can be created only by the `MAX(0, ·)` clamp when a tank is over-drained. MIX2 relies on the invariant "stagnant zone non-empty ⇒ mix zone full", which the code keeps. |
| 12 | `S12_Reactions.lean` | `bulkrate`, `pipereact` (qualreact.c) | First-order decay never raises a concentration or makes it negative. Saturation growth stays at or below CL iff kb·Δt ≤ 1 (kb ≤ 288/day at the default 5-minute step). Beyond that a step overshoots CL and stays there, because the potential MAX(0, CL − c) is 0. When the MAX(0, ·) clamp acts, `Wbulk` books (|kb|·Δt − 1)·c·v more reacted mass than left the water. These are stability conditions, not defects. |
| 13 | `S13_Transport.lean` | `evalnodeinflow`, `evalnodeoutflow`, `findnodequal` (qualroute.c) | Draining segments conserves volume and mass, and delivers exactly \|q\|·Δt whenever the link holds that much. With topological order (push upstream, then drain), a pipe keeps its volume even when a step moves more than the pipe holds. Segment merging conserves mass and moves each concentration by less than Ctol. Junction mixing never exceeds the largest inflow concentration. |
| 14 | `S14_EventTiming.lean` | `controltimestep`, `tanktimestep`, `controls`, `tanklevels` | ROUND puts a step within half a second of a level event, and the controls' one-second window (`vplus = \|q\|`) always catches it: at the end of the step, or at once when ROUND gives 0. No level control or tank-full event is skipped. With the stock V − q empty test, a draining tank left just above empty is neither snapped nor given a shorter next step. That is the mechanism behind SIM-01. |
| 15 | `S15_Rules.lean` | `evalpremises`, `checktime`, `onactionlist` (rules.c), `ruletimestep` | The premise loop computes an AND of OR-groups, so OR binds tighter than AND, as the manual states. The early `return FALSE` never changes the answer. Rule-check windows tile the clock, so `SYSTEM TIME = x` fires exactly once for every x after the start. On conflicting actions for a link, the highest priority wins and ties keep the earlier rule. **F5:** the start time is in no window. |
| 16 | `S16_RuleCompare.lean` | `checkvalue` (rules.c) | **F6:** the tolerance signs are swapped between `<`/`<=` and `>`/`>=`. At the setting, `<` and `>` both hold, while `<=` and `>=` both fail. The repair is a sound comparison: strict implies non-strict, `<` and `>` exclude each other, it is exact outside the ±tol band, and it is proved and run in C. |
| 17 | `S17_PdaDemand.lean` | `demandheadloss` (hydcoeffs.c) | The PDA virtual link's head loss is exactly the inverted Wagner law, its gradient is the true derivative and positive, and with the barriers it is strictly increasing, so Stage 4's uniqueness covers pressure-driven demands. Review SIM-14's coefficient/update mismatch (v2.3.5) is confirmed. |

## Findings and their upstream status

Checked against every 2.3 release tag (v2.3 to v2.3.5, Feb 2026), the `dev` branch (57d8bd8, 26 Oct 2026), and the 109-item epanet-js Claude code review in issue #942 (github.com/epanet-js/epanet-code-review).

| # | Finding | In releases | `dev` | In the #942 review? |
|---|---|---|---|---|
| F1 | Pump low-flow branch: step and non-monotone window | v2.3 – v2.3.5 | **still present** | **No: new** |
| F2 | Leakage convergence test passes at negative pressure (NaN) | v2.3 – v2.3.2 | fixed | No. Fixed by Lew Rossman, d345541, 10 Sep 2025, released in v2.3.3. Lean found it independently. |
| F3 | PCV extrapolation aims at (1, 1), not (100, 100) | v2.3 – v2.3.5 | fixed, unreleased | Yes, SIM-13 (fixed in 8040ec6, 4 Oct 2026) |
| F4 | Tank "empty" snap uses V − q | v2.3 – v2.3.5 | fixed, unreleased | Yes, SIM-01 / #936 (fixed by PR #940, 1 Oct 2026) |
| F5 | No rule is evaluated at the start time; `SYSTEM TIME = 0` never fires | v2.3 – v2.3.5 | **still present** | **No: new** (the manual is silent; may be by design) |
| F6 | Rule value comparisons: `<`/`<=` and `>`/`>=` tolerances swapped | every version since the 2014 first commit (inherited from 2.0) | **still present** | **No: new** |

**F1 — pump low-flow branch (hydcoeffs.c 890-898).** The code as it stands in v2.3.5 and `dev`:

```c
hgrad = n * r * pow(q, n - 1.0);
if (hgrad < hyd->RQtol)
{
    hgrad = hyd->RQtol;
    hloss = h0 + hgrad * hyd->LinkFlow[k];
}
else hloss = h0 + hgrad * hyd->LinkFlow[k] / n;
```

Pipes (line 670) and emitters (line 529) use `RQtol / Hexp` and `RQtol / Qexp`. The pump branch drops the `/ n`. The two branches therefore differ by RQtol·q\*·(1 − 1/n) at the switch, and head loss falls across (q\*/n, q\*). On the Net1 pump, q\* is 6.7e-9 cfs and the step is 3.3e-16 ft at the default RQtol, or 3.4e-8 ft at RQTOL 0.001. **This is a consistency defect, not a practical one.** Fix: `hgrad = hyd->RQtol / n;`.

**F2 — leakage convergence check (leakage.c 431-444, v2.3 to v2.3.2).** The code as it stood in v2.3:

```c
h = hyd->NodeHead[i] - net->Node[i].El;
qref = 0.0;
if (hyd->Leakage[i].cfa > 0.0)
    qref = sqrt(h / hyd->Leakage[i].cfa);
if (hyd->Leakage[i].cva > 0.0)
    qref += pow((h / hyd->Leakage[i].cva), 1.5);
...
if (fabs(qref - qtest) > QTOL) return FALSE;
```

With h < 0, `qref` is NaN and the junction always passes. On compiled v2.3, junction J2 at −34.3 ft (−10.4 m) passed even after its leakage was set to an absurd 10 cfs. On compiled v2.3.5 the same change is caught. Upstream's `if ( h > 0.0)` guard is proved equivalent to `MAX(h, 0)` and proved to catch the false leak (`upstream_guard_catches_false_leak`).

**F3 — PCV curve extrapolation (hydcoeffs.c 213).** The code as it stands in v2.3.5:

```c
kvr = (s - x[k2]) / (1. -  x[k2]) * (1. - y[k2]) + y[k2];
```

`dev` has `100.` in both places. Compiled, with a curve ending at (80 %, 50 %), minor loss 5 and 60 L/s in SI: v2.3.5 gives 0.581 m of valve head loss at 90 % open, 0.472 m at 99.9 % and 0.184 m at 100 %. `dev` gives 0.326 m, 0.184 m and 0.184 m. The 99.9 %/100 % ratio of 2.57 is (100/62.4)², and 62.4 is the gap formula 100 − 99·30/79.

**F4 — tank empty snap (hydraul.c tanklevels).** The code as it stands in v2.3.5:

```c
if (tank->V + hyd->NodeDemand[n] >= tank->Vmax)
    tank->V = tank->Vmax;
else if (tank->V - hyd->NodeDemand[n] <= tank->Vmin)
    tank->V = tank->Vmin;
```

`dev` uses `tank->V + hyd->NodeDemand[n] <= tank->Vmin`. Lean confirms both halves of the defect and the repair. No new numeric run was made; the review's SIM-01 has its own test.

**F5 — rules never evaluated at the start time (hydraul.c ruletimestep, rules.c checktime).** The code as it stands in v2.3.5 and `dev`:

```c
// hydraul.c, ruletimestep()
do
{
    time->Htime += dt1;                // Update simulation clock
    tanklevels(pr, dt1);                // Find new tank levels
    if (checkrules(pr, dt1)) break;     // Stop if any rule fires
    ...
// rules.c, checkrules()
rules->Time1 = time->Htime - dt + 1;
```

The clock advances before the first check, and the window starts at `Htime − dt + 1`, so time 0 (more generally, the start of each run) is never inside a window. Compiled v2.3.5 and `dev`, 6-minute rule step, SI: `IF SYSTEM TIME = 0 THEN PIPE P1 STATUS IS CLOSED` never acts, while `= 1` (hour) acts at 3600 s. `IF SYSTEM TIME < 1` first acts at 360 s, so the first rule step runs as if the rule were false. The manual's [RULES] and [TIMES] text does not say whether rules are checked at the start. Initial settings belong in [STATUS], so this may be intended. It is worth one sentence in the manual, or a `checkrules` call at time 0.

**F6 — rule value comparisons (rules.c checkvalue).** The code as it stands in v2.3.5 and `dev`, unchanged since the repository's first commit in 2014:

```c
case LT: if (x > p->value + tol) return 0;      break;
case LE: if (x > p->value - tol) return 0;      break;
case GT: if (x < p->value - tol) return 0;      break;
case GE: if (x < p->value + tol) return 0;      break;
```

`tol` is 0.001 in the user's units. `<` passes up to v + tol, but `<=` needs x ≤ v − tol, so the strict operator is the lenient one. Compiled v2.3.5 and `dev`, with junction demand exactly 10 L/s: `< 10` and `> 10` both fire, while `<= 10`, `>= 10` and `<= 10.0005` do not. It matters wherever a value sits exactly on its setting, for example `IF PUMP P1 SETTING >= 1` on a pump at speed 1.0. With a level that moves, it shifts each threshold 1 mm the wrong way. Repair (crosscheck/F6_fix.patch, proved in Stage 16; patched `dev` gives `<` no, `<=` yes, `>` no, `>=` yes, `<= 10.0005` yes):

```c
case LT: if (x >= p->value - tol) return 0;     break;
case LE: if (x >  p->value + tol) return 0;     break;
case GT: if (x <= p->value + tol) return 0;     break;
case GE: if (x <  p->value - tol) return 0;     break;
```

Lean caught a gap in the first draft of this repair: with `>` / `<` kept in the strict cases, `<` and `>=` both held at x = v − tol. The seven networks in the EPANET repository contain no rules, so their results are unchanged by the repair.

**Observation, not a finding — FIFO tank.** When a FIFO tank drains to a zero minimum, the quality solver keeps 0.0001 m³ in its segment after the hydraulic volume reaches 0 (crosscheck/fifo_output.txt, v2.3.5 and `dev`). The cause is the tank snap to empty, which is not passed on to the segments. Separately, `tankmix3` never shortens or removes the last segment once it is used up. Neither is large enough to matter. The FIFO/LIFO overflow bug is review WQ-03.

## What this does not show

- `log`, `pow` and `sqrt` are abstract. Theorems take the relations the C code writes down as hypotheses. The numeric constants are checked in double precision (`crosscheck/crosscheck.py`), not in Lean.
- Stage 1 positivity assumes fa ≥ 1/25 and 0 < fb ≤ 2fa. These are checked numerically for relative roughness 0–0.2, with fb > 0 up to 3.
- Rationals, not IEEE doubles. Rounding is not modelled, except for the NaN behaviour in Stage 5.
- The uniqueness theorem covers links whose head loss strictly increases. It does not cover PRV/PSV/FCV, check valves, closed links, or tank and rule dynamics. It says nothing about GGA convergence, only that the answer is unique.
- Not yet modelled in Lean: FIFO/LIFO tank models (review WQ-03; a numeric check is in crosscheck), wall reactions and Michaelis-Menten kinetics (whose CL − C / CL + C convention matches InfoWorks WS Pro's documentation), PDA convergence tests, tank volume curves.

## Layout

```
Epanet23Lean/Basic.lean            ordered-field helpers for Rat
Epanet23Lean/S1_FrictionFactor     Stage 1
Epanet23Lean/S2_LowFlow            Stage 2
Epanet23Lean/S3_Barrier            Stage 3
Epanet23Lean/S4_Network            Stage 4 (+ finite-sum library)
Epanet23Lean/S5_Leakage            Stage 5
Epanet23Lean/S6_Capstone           Stage 6
Epanet23Lean/S7_PcvCurve           Stage 7
Epanet23Lean/S8_TankLevels         Stage 8
Epanet23Lean/S9_ValveStatus        Stage 9
Epanet23Lean/S10_PumpCurve         Stage 10
Epanet23Lean/S11_TankMixing        Stage 11
Epanet23Lean/S12_Reactions         Stage 12
Epanet23Lean/S13_Transport         Stage 13
Epanet23Lean/S14_EventTiming       Stage 14
Epanet23Lean/S15_Rules             Stage 15
Epanet23Lean/S16_RuleCompare       Stage 16
Epanet23Lean/S17_PdaDemand         Stage 17
Audit.lean                         axiom audit
crosscheck/                        constants, hypothesis ranges, pump step size, leakage, PCV, rule, comparison and FIFO C harnesses + .inp files, outputs for v2.3, v2.3.5 and dev, F6_fix.patch
```

## AI use

Built with Claude, Anthropic's AI model, in December 2026, under the direction of Robert (Bob) Dickinson, who chose the target (EPANET 2.3) and the Lean approach used in his SWMM work. Responsibility for the work is his. Claude chose the theorems and read the EPANET 2.3 source. It wrote all the Lean code, the numeric cross-check, the C harnesses and the test networks, and it checked every finding against the 2.3.x release tags, the dev branch and the epanet-js code review. It also wrote this text. The proofs are machine-checked by the Lean kernel. The cross-check numbers come from running the code. The match between each Lean model and the C lines it cites rests on Claude's reading of the source: no person has yet checked those correspondences line by line. F1, F5 and F6 have not been raised with the EPANET maintainers.

## License

MIT (see LICENSE). EPANET itself is MIT-licensed; source lines quoted above are from OpenWaterAnalytics/EPANET v2.3.
