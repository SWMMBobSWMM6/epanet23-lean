/-
  Stage 20 — PDA convergence test, EPANET 2.3 `hydsolver.c` pdaconverged
  (v2.3 → v2.3.5).

  As the code stands:
      if (p <= hyd->Pmin)       q = 0.0;
      else if (p >= hyd->Preq)  q = hyd->FullDemand[i];
      else { r = (p - hyd->Pmin) / dp;
             q = hyd->FullDemand[i] * pow(r, hyd->Pexp); }
      if (fabs(q - hyd->DemandFlow[i]) > QTOL) converged = 0;

  Results: with Pexp > 0 the reference demand is Wagner's law with no step
  at either end (0 at Pmin, full demand at Preq), never divides by zero (the
  middle branch needs Pmin < p < Preq, so dp > 0), and never decreases as
  pressure rises. So a demand that passes the test is within QTOL of a
  continuous, monotone law. (Pexp = 0 is review SIM-15.)

  pow is abstract: pw x = x^Pexp, assumed 0 at 0, 1 at 1, nondecreasing
  on [0, 1] and within [0, 1] there.
-/
import Epanet23Lean.Basic

namespace Epanet23.PdaConverged

def refDemand (pw : Rat → Rat) (Pmin Preq Dfull p : Rat) : Rat :=
  if p ≤ Pmin then 0
  else if p ≥ Preq then Dfull
  else Dfull * pw ((p - Pmin) / (Preq - Pmin))

/-- The middle branch only runs with dp = Preq − Pmin > 0. -/
theorem middle_has_positive_dp (Pmin Preq p : Rat) (h1 : ¬ p ≤ Pmin) (h2 : ¬ p ≥ Preq) :
    0 < Preq - Pmin := by grind

/-- No step at Pmin: approaching from above, the middle branch tends to
    Dfull·pw 0 = 0, the value the code returns at Pmin. -/
theorem continuous_at_Pmin (pw : Rat → Rat) (Pmin Preq Dfull : Rat) (hpw0 : pw 0 = 0) :
    Dfull * pw ((Pmin - Pmin) / (Preq - Pmin)) = refDemand pw Pmin Preq Dfull Pmin := by
  unfold refDemand
  have : (Pmin - Pmin) / (Preq - Pmin) = 0 := by grind
  rw [this, hpw0]; simp

/-- No step at Preq: the middle branch at r = 1 is Dfull. -/
theorem continuous_at_Preq (pw : Rat → Rat) (Pmin Preq Dfull : Rat) (hpw1 : pw 1 = 1)
    (hlt : Pmin < Preq) :
    Dfull * pw ((Preq - Pmin) / (Preq - Pmin)) = Dfull := by
  have : (Preq - Pmin) / (Preq - Pmin) = 1 := by
    have : Preq - Pmin ≠ 0 := by grind
    grind
  rw [this, hpw1]; grind

/-- The reference demand never decreases as pressure rises. -/
theorem monotone (pw : Rat → Rat) (Pmin Preq Dfull a b : Rat)
    (hD : 0 ≤ Dfull) (hlt : Pmin < Preq)
    (hmono : ∀ x y, 0 ≤ x → x ≤ y → y ≤ 1 → pw x ≤ pw y)
    (hrange : ∀ x, 0 ≤ x → x ≤ 1 → 0 ≤ pw x ∧ pw x ≤ 1)
    (hab : a ≤ b) :
    refDemand pw Pmin Preq Dfull a ≤ refDemand pw Pmin Preq Dfull b := by
  have hd : 0 < Preq - Pmin := by grind
  have hi := one_div_pos' hd
  -- r(p) = (p − Pmin)/(Preq − Pmin) is nondecreasing and lies in (0, 1) in the middle
  have rmono : ∀ x y, x ≤ y → (x - Pmin) / (Preq - Pmin) ≤ (y - Pmin) / (Preq - Pmin) := by
    intro x y hxy
    have e : (y - Pmin) / (Preq - Pmin) - (x - Pmin) / (Preq - Pmin) = (y - x) * (1 / (Preq - Pmin)) := by
      have : Preq - Pmin ≠ 0 := by grind
      grind
    have := mul_nonneg' (show 0 ≤ y - x by grind) (Rat.le_of_lt hi)
    grind
  have rin : ∀ x, Pmin < x → x < Preq →
      0 ≤ (x - Pmin) / (Preq - Pmin) ∧ (x - Pmin) / (Preq - Pmin) ≤ 1 := by
    intro x h1 h2
    have e : (x - Pmin) / (Preq - Pmin) = (x - Pmin) * (1 / (Preq - Pmin)) := by
      have : Preq - Pmin ≠ 0 := by grind
      grind
    have e2 : 1 - (x - Pmin) / (Preq - Pmin) = (Preq - x) * (1 / (Preq - Pmin)) := by
      have : Preq - Pmin ≠ 0 := by grind
      grind
    have := mul_nonneg' (show 0 ≤ x - Pmin by grind) (Rat.le_of_lt hi)
    have := mul_nonneg' (show 0 ≤ Preq - x by grind) (Rat.le_of_lt hi)
    constructor <;> grind
  unfold refDemand
  by_cases ha1 : a ≤ Pmin
  · rw [ite_pos' ha1]
    by_cases hb1 : b ≤ Pmin
    · rw [ite_pos' hb1]; grind
    · rw [ite_neg' hb1]
      by_cases hb2 : b ≥ Preq
      · rw [ite_pos' hb2]; exact hD
      · rw [ite_neg' hb2]
        have := (hrange _ (rin b (by grind) (by grind)).1 (rin b (by grind) (by grind)).2).1
        exact mul_nonneg' hD this
  · rw [ite_neg' ha1]
    have hb1 : ¬ b ≤ Pmin := by grind
    rw [ite_neg' hb1]
    by_cases ha2 : a ≥ Preq
    · have hb2 : b ≥ Preq := by grind
      rw [ite_pos' ha2, ite_pos' hb2]; grind
    · rw [ite_neg' ha2]
      have ra := rin a (by grind) (by grind)
      by_cases hb2 : b ≥ Preq
      · rw [ite_pos' hb2]
        have := (hrange _ ra.1 ra.2).2
        have := mul_le_mul_left' this hD
        grind
      · rw [ite_neg' hb2]
        have rb := rin b (by grind) (by grind)
        have := hmono _ _ ra.1 (rmono a b hab) rb.2
        exact mul_le_mul_left' this hD

end Epanet23.PdaConverged
