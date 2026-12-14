/-
  Stage 12 — Bulk reactions in pipes, EPANET 2.3 `qualreact.c`
  (bulkrate, pipereact; unchanged v2.3 → v2.3.5 apart from review items).

  pipereact, as the code stands:
      rbulk = bulkrate(pr, c, net->Link[k].Kb, qual->BulkOrder) * qual->Bucf;
      ...
      dcbulk = rbulk * (double)dt;
      if (pr->times.Htime >= pr->times.Rstart)
          qual->Wbulk += fabs(dcbulk) * v;
      dc = dcbulk + dcwall;
      cnew = c + dc;
      cnew = MAX(0.0, cnew);

  bulkrate, n-th order with a limiting concentration CL:
      if (qual->Climit == 0.0) c1 = c;
      else c1 = MAX(0.0, SGN(kb) * (qual->Climit - c));
      if (order == 1.0) c = c1; ...
      if (c < 0) c = 0;
      return kb * c;

  One explicit Euler step per quality time step. Results (first order):
  * Decay never raises the concentration or drives it negative.
  * Growth towards CL stays at or below CL iff kb·dt ≤ 1. Past that the step
    overshoots CL, and then the potential MAX(0, CL − c) is 0, so the
    concentration is stuck above CL for good. At the default 5-minute quality
    step that needs kb > 288 /day, so it is a stability condition, not a defect.
  * When the MAX(0, ·) clamp acts (|kb|·dt > 1 for decay), Wbulk books
    |dc|·v of reacted mass but only c·v left the water: the mass-balance
    report over-counts by (|kb|·dt − 1)·c·v.
-/
import Epanet23Lean.Basic

namespace Epanet23.Reactions

/-- bulkrate's potential for order 1 with a limit CL ≠ 0 (sgn = SGN(kb)). -/
def pot1 (sgn CL c : Rat) : Rat := if sgn * (CL - c) < 0 then 0 else sgn * (CL - c)

/-- One pipereact step (bulk only), before and after the clamp. -/
def rawStep (kb dt p c : Rat) : Rat := c + kb * p * dt
def clampStep (kb dt p c : Rat) : Rat := if rawStep kb dt p c < 0 then 0 else rawStep kb dt p c

/-! ### Simple first-order decay (CL = 0, potential = c) -/

theorem decay_stays_in_range (kb dt c : Rat) (hkb : kb < 0) (hdt : 0 ≤ dt) (hc : 0 ≤ c) :
    0 ≤ clampStep kb dt c c ∧ clampStep kb dt c c ≤ c := by
  unfold clampStep rawStep
  have : kb * c * dt ≤ 0 := by
    have h1 : kb * c ≤ 0 := by
      have := mul_le_mul_right' (Rat.le_of_lt hkb) hc; grind
    have := mul_le_mul_right' h1 hdt; grind
  split <;> constructor <;> grind

/-- Reacted-mass bookkeeping: with no clamp, Wbulk's |dc|·v equals the actual
    loss of mass; with the clamp it exceeds it by (|kb|·dt − 1)·c·v. -/
theorem decay_booking (kb dt c v : Rat) (hkb : kb < 0) (hc : 0 ≤ c) :
    let dc := kb * c * dt
    (¬ rawStep kb dt c c < 0 → (-dc) * v = (c - clampStep kb dt c c) * v) ∧
    (rawStep kb dt c c < 0 → (-dc) * v - (c - clampStep kb dt c c) * v = ((-kb) * dt - 1) * c * v) := by
  intro dc
  unfold clampStep
  constructor
  · intro h; simp [h]; unfold rawStep; grind
  · intro h; simp [h]; grind

/-! ### First-order saturation growth (kb > 0, CL > 0) -/

theorem growth_potential (CL c : Rat) (hc : c ≤ CL) : pot1 1 CL c = CL - c := by
  unfold pot1; split <;> grind

/-- With kb·dt ≤ 1 one step from below CL lands in [c, CL]: no overshoot. -/
theorem growth_no_overshoot (kb dt CL c : Rat) (hkb : 0 ≤ kb) (hdt : 0 ≤ dt)
    (hstep : kb * dt ≤ 1) (hc0 : 0 ≤ c) (hc : c ≤ CL) :
    c ≤ rawStep kb dt (pot1 1 CL c) c ∧ rawStep kb dt (pot1 1 CL c) c ≤ CL := by
  rw [growth_potential CL c hc]; unfold rawStep
  have hd : 0 ≤ CL - c := by grind
  have hkd : 0 ≤ kb * dt := mul_nonneg' hkb hdt
  have e : kb * (CL - c) * dt = (kb * dt) * (CL - c) := by grind
  have a := mul_nonneg' hkd hd
  have b := mul_le_mul_right' hstep hd
  constructor <;> grind

/-- With kb·dt > 1 a step from strictly below CL overshoots it ... -/
theorem growth_overshoots (kb dt CL c : Rat) (hstep : 1 < kb * dt) (hc : c < CL) :
    CL < rawStep kb dt (pot1 1 CL c) c := by
  rw [growth_potential CL c (Rat.le_of_lt hc)]; unfold rawStep
  have hd : 0 < CL - c := by grind
  have := mul_lt_mul_right' hstep hd
  grind

/-- ... and above CL the growth potential is zero, so it never comes back. -/
theorem growth_stuck_above (CL c : Rat) (hc : CL < c) : pot1 1 CL c = 0 := by
  unfold pot1; split <;> grind

/-- The default quality step is 300 s; with kb in 1/day the condition
    kb·dt ≤ 1 reads kb ≤ 288 per day. -/
example : (288 : Rat) / 86400 * 300 = 1 := by grind

end Epanet23.Reactions
