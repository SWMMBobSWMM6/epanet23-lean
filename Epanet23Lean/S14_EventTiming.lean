/-
  Stage 14 — Time steps and events, EPANET 2.3 `hydraul.c`
  (controltimestep, tanktimestep, controls, tanklevels; v2.3 → v2.3.5).

  controltimestep, level controls:
      v = tankvolume(pr, j, control->Grade) - net->Tank[j].V;
      t = (long)ROUND(v/q);
      ...
      if (t > 0 && t < *tstep) { ... *tstep = t; }
  tanktimestep: the same with v = Vmax − V (filling) or Vmin − V (draining).
  controls, level trigger with a one-second window:
      vplus = ABS(hyd->NodeDemand[n]);
      if (control->Type == LOWLEVEL && v1 <= v2 + vplus) reset = 1;
      if (control->Type == HILEVEL && v1 >= v2 - vplus)  reset = 1;
  tanklevels snaps a tank within one second of full (and, after the dev fix,
  of empty: Stage 8).

  Flows are constant over a hydraulic step, so volumes are linear in time.
  ROUND(x) for x ≥ 0 is the whole number t with t ≤ x + 1/2 < t + 1.

  Results: the rounded step lands within half a second of the event, and the
  one-second window always catches it — at the end of that step, or at once
  when ROUND gives 0 (which the step code ignores). No level control and no
  tank full event is skipped. With the stock empty test (V − q) a draining tank
  can be left just above empty, unsnapped, with a time-to-empty that rounds to
  0 and so does not shorten the next step: that is how SIM-01's "tank keeps
  supplying after empty" arises.
-/
import Epanet23Lean.Basic

namespace Epanet23.EventTiming

/-- t is ROUND(x) for x ≥ 0. -/
def IsRound (x t : Rat) : Prop := t ≤ x + 1/2 ∧ x + 1/2 < t + 1

/-! ### HILEVEL control on a filling tank (q > 0, remaining volume v ≥ 0) -/

/-- If the time to the control level rounds to t ≥ 1 and the step is cut to t,
    the trigger fires at the end of the step (under- or overshoot ≤ q/2). -/
theorem hilevel_caught_after_step (v q t : Rat) (hq : 0 < q) (hv : 0 ≤ v)
    (hr : IsRound (v / q) t) :
    -- volume still to go after t seconds is v − q·t; the trigger needs it ≤ q
    v - q * t ≤ q ∧ -(q / 2) ≤ v - q * t := by
  have hq0 : q ≠ 0 := by grind
  obtain ⟨h1, h2⟩ := hr
  have e1 : v / q * q = v := by grind
  have a := mul_le_mul_right' h1 (Rat.le_of_lt hq)
  have b := mul_lt_mul_right' h2 hq
  constructor <;> grind

/-- If it rounds to 0 the step code ignores it, but then the trigger already
    fires now: less than half a second of flow remains. -/
theorem hilevel_caught_now (v q : Rat) (hq : 0 < q) (hv : 0 ≤ v)
    (hr : IsRound (v / q) 0) : v ≤ q := by
  have hq0 : q ≠ 0 := by grind
  obtain ⟨_, h2⟩ := hr
  have e1 : v / q * q = v := by grind
  have b := mul_lt_mul_right' h2 hq
  grind

/-! ### LOWLEVEL control on a draining tank (q < 0, remaining v ≤ 0) -/

theorem lowlevel_caught_after_step (v q t : Rat) (hq : q < 0) (hv : v ≤ 0)
    (hr : IsRound (v / q) t) :
    q ≤ v - q * t ∧ v - q * t ≤ -(q / 2) := by
  -- mirror image: put w = −v, p = −q
  have hp : 0 < -q := by grind
  have hq0 : q ≠ 0 := by grind
  have hx : v / q = (-v) / (-q) := by grind
  rw [hx] at hr
  have := hilevel_caught_after_step (-v) (-q) t hp (by grind) hr
  grind

theorem lowlevel_caught_now (v q : Rat) (hq : q < 0) (hv : v ≤ 0)
    (hr : IsRound (v / q) 0) : q ≤ v := by
  have hq0 : q ≠ 0 := by grind
  have hx : v / q = (-v) / (-q) := by grind
  rw [hx] at hr
  have := hilevel_caught_now (-v) (-q) (by grind) (by grind) hr
  grind

/-! ### Tanks full / empty: tanklevels' one-second snap catches the rounding -/

/-- Filling to Vmax: after the rounded step, V' + q ≥ Vmax holds, so tanklevels
    snaps the tank to Vmax and tankstatus sees it full. -/
theorem tank_full_caught (V Vmax q t : Rat) (hq : 0 < q) (hV : V ≤ Vmax)
    (hr : IsRound ((Vmax - V) / q) t) : V + q * t + q ≥ Vmax := by
  have := (hilevel_caught_after_step (Vmax - V) q t hq (by grind) hr).1
  grind

/-- Draining to Vmin with the dev-branch test (V + q ≤ Vmin): caught. -/
theorem tank_empty_caught_fixed (V Vmin q t : Rat) (hq : q < 0) (hV : Vmin ≤ V)
    (hr : IsRound ((Vmin - V) / q) t) : V + q * t + q ≤ Vmin := by
  have := (lowlevel_caught_after_step (Vmin - V) q t hq (by grind) hr).1
  grind

/-- With the stock test (V − q ≤ Vmin) a tank the rounded step leaves just
    above empty is not snapped, and its remaining time-to-empty rounds to 0,
    so tanktimestep does not shorten the next step either. Worked case:
    q = −1 ft³/s, 0.25 ft³ above Vmin. -/
example :
    ¬ ((41/4 : Rat) - (-1) ≤ 10) ∧ ((41/4 : Rat) + (-1) ≤ 10) ∧
    IsRound (((10 : Rat) - 41/4) / (-1)) 0 := by
  unfold IsRound
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

end Epanet23.EventTiming
