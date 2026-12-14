/-
  Stage 2 — The low-flow linear branch (RQtol), EPANET 2.3 `hydcoeffs.c`

  Power-law links have a gradient that goes to zero at zero flow, which would
  make P = 1/hgrad blow up. EPANET swaps in a straight line below a small
  gradient RQtol (default 1e-7). It does this three times, and not the same way.

  pipecoeff (lines 663-674), Hazen-Williams / Chezy-Manning pipes:
      hgrad = hyd->Hexp * r * pow(q, hyd->Hexp - 1.0);
      if (hgrad < hyd->RQtol) {
          hgrad = hyd->RQtol / hyd->Hexp;
          hloss = hgrad * q;
      }
      else hloss = hgrad * q / hyd->Hexp;

  emitterheadloss (lines 524-534): the same pattern, `hyd->RQtol / hyd->Qexp`.

  pumpcoeff, power-function pump (lines 890-898):
      hgrad = n * r * pow(q, n - 1.0);
      if (hgrad < hyd->RQtol) {
          hgrad = hyd->RQtol;                       // <-- not RQtol / n
          hloss = h0 + hgrad * hyd->LinkFlow[k];
      }
      else hloss = h0 + hgrad * hyd->LinkFlow[k] / n;

  Model. g q = n·r·q^(n-1) is the true gradient, kept abstract: we only assume
  it is nonnegative and nondecreasing (n ≥ 1) or strictly increasing (n > 1)
  on q ≥ 0. k = 1/n is the reciprocal exponent (k > 0). The pipe law with k
  gives g·q·k = r·q^n.
-/
import Epanet23Lean.Basic

namespace Epanet23.LowFlow

/-- pipecoeff / emitterheadloss head loss for q ≥ 0. -/
def pipeLoss (g : Rat → Rat) (RQ k q : Rat) : Rat :=
  if g q < RQ then (RQ * k) * q else g q * q * k

/-- pumpcoeff head loss for q ≥ 0 (h0 = -shutoff head, so loss = h0 + ...). -/
def pumpLoss (g : Rat → Rat) (RQ k h0 q : Rat) : Rat :=
  if g q < RQ then h0 + RQ * q else h0 + g q * q * k

/-- The repaired pump law: same linear slope as pipes and emitters. -/
def pumpLossFixed (g : Rat → Rat) (RQ k h0 q : Rat) : Rat :=
  if g q < RQ then h0 + (RQ * k) * q else h0 + g q * q * k

/-! ### Pipes and emitters: the switch is seamless -/

/-- At the switch flow q* (where g q* = RQtol) both branches give the same
    head loss. -/
theorem pipe_branches_agree_at_switch (g : Rat → Rat) (RQ k qs : Rat)
    (hs : g qs = RQ) : (RQ * k) * qs = g qs * qs * k := by
  rw [hs]; grind

/-- The linear branch never undercuts the true law: below the switch,
    (RQ/n)·q ≥ r·q^n = g q·q/n. -/
theorem pipe_linear_branch_above_true_law (g : Rat → Rat) (RQ k q : Rat)
    (hk : 0 < k) (hq : 0 ≤ q) (hlow : g q < RQ) :
    g q * q * k ≤ pipeLoss g RQ k q := by
  unfold pipeLoss; rw [ite_pos' hlow]
  have h1 : g q * q ≤ RQ * q := mul_le_mul_right' (Rat.le_of_lt hlow) hq
  have h2 := mul_le_mul_right' h1 (Rat.le_of_lt hk)
  grind

/-- The regularised pipe / emitter head loss is strictly increasing in flow on
    q ≥ 0, so the GGA gradient is never negative and Stage 4's uniqueness
    theorem applies. -/
theorem pipeLoss_strictMono (g : Rat → Rat) (RQ k : Rat)
    (hRQ : 0 < RQ) (hk : 0 < k)
    (hg0 : ∀ q, 0 ≤ q → 0 ≤ g q)
    (hgmono : ∀ a b, 0 ≤ a → a ≤ b → g a ≤ g b) :
    ∀ a b, 0 ≤ a → a < b → pipeLoss g RQ k a < pipeLoss g RQ k b := by
  intro a b ha hab
  have hb : 0 ≤ b := by grind
  have hRk : 0 < RQ * k := mul_pos' hRQ hk
  unfold pipeLoss
  by_cases hA : g a < RQ <;> by_cases hB : g b < RQ
  · rw [ite_pos' hA, ite_pos' hB]
    have := mul_lt_mul_right' hab hRk; grind
  · rw [ite_pos' hA, ite_neg' hB]
    have hB' : RQ ≤ g b := by grind
    have e1 : RQ * a < RQ * b := by have := mul_lt_mul_right' hab hRQ; grind
    have e2 : RQ * b ≤ g b * b := mul_le_mul_right' hB' hb
    have e3 := mul_lt_mul_right' (show RQ * a < g b * b by grind) hk
    grind
  · rw [ite_neg' hA, ite_pos' hB]
    have := hgmono a b ha (Rat.le_of_lt hab); grind
  · rw [ite_neg' hA, ite_neg' hB]
    have hga : RQ ≤ g a := by grind
    have hgb : g a ≤ g b := hgmono a b ha (Rat.le_of_lt hab)
    have hgbpos : 0 < g b := by grind
    have e1 : g a * a ≤ g b * a := mul_le_mul_right' hgb ha
    have e2 : g b * a < g b * b := by have := mul_lt_mul_right' hab hgbpos; grind
    have e3 := mul_lt_mul_right' (show g a * a < g b * b by grind) hk
    grind

/-- With g 0 below RQtol (always true: g 0 = 0 for n > 1), zero flow gives
    zero head loss — needed to extend the law to negative flow by sign. -/
theorem pipeLoss_zero (g : Rat → Rat) (RQ k : Rat) (h0 : g 0 < RQ) :
    pipeLoss g RQ k 0 = 0 := by
  unfold pipeLoss; rw [ite_pos' h0]; grind

/-! ### Pumps: the switch leaves a step, and the step goes the wrong way -/

/-- At the switch flow the two pump branches differ by RQ·q*·(1 - 1/n).
    Zero only when n = 1 (k = 1) or q* = 0. -/
theorem pump_branches_gap_at_switch (g : Rat → Rat) (RQ k h0 qs : Rat)
    (hs : g qs = RQ) :
    (h0 + RQ * qs) - (h0 + g qs * qs * k) = RQ * qs * (1 - k) := by
  rw [hs]; grind

theorem pump_gap_nonzero (RQ k qs : Rat)
    (hRQ : 0 < RQ) (hqs : 0 < qs) (hk : k < 1) : RQ * qs * (1 - k) ≠ 0 := by
  have := mul_pos' (mul_pos' hRQ hqs) (show 0 < 1 - k by grind)
  grind

/-- **Finding.** For a power-function pump with exponent n > 1 (k = 1/n < 1)
    the regularised head loss is *not* monotone: every flow q1 strictly
    between q*/n and q* has a larger head loss than q* itself. On that window
    the pump curve EPANET hands to the GGA solver has head gain rising with
    flow. -/
theorem pump_not_monotone (g : Rat → Rat) (RQ k h0 qs q1 : Rat)
    (hRQ : 0 < RQ)
    (hgstrict : ∀ a b, 0 ≤ a → a < b → g a < g b)
    (hs : g qs = RQ)
    (hlo : qs * k < q1) (hhi : q1 < qs) (hq1 : 0 ≤ q1) :
    pumpLoss g RQ k h0 qs < pumpLoss g RQ k h0 q1 := by
  have hg1 : g q1 < RQ := by have := hgstrict q1 qs hq1 hhi; grind
  unfold pumpLoss
  rw [ite_pos' hg1, ite_neg' (by grind : ¬ g qs < RQ), hs]
  have := mul_lt_mul_right' hlo hRQ
  grind

/-- The window is non-empty whenever n > 1: q*/n < q* for q* > 0, k < 1. -/
theorem pump_window_nonempty (qs k : Rat) (hqs : 0 < qs) (hk0 : 0 < k) (hk : k < 1) :
    qs * k < qs * ((1 + k) / 2) ∧ qs * ((1 + k) / 2) < qs := by
  constructor
  · have := mul_lt_mul_right' (show k < (1 + k) / 2 by grind) hqs; grind
  · have := mul_lt_mul_right' (show (1 + k) / 2 < 1 by grind) hqs; grind

/-- The one-token repair (hgrad = RQtol / n, as pipes and emitters already
    do) closes the gap and restores strict monotonicity. -/
theorem pumpFixed_strictMono (g : Rat → Rat) (RQ k h0 : Rat)
    (hRQ : 0 < RQ) (hk : 0 < k)
    (hg0 : ∀ q, 0 ≤ q → 0 ≤ g q)
    (hgmono : ∀ a b, 0 ≤ a → a ≤ b → g a ≤ g b) :
    ∀ a b, 0 ≤ a → a < b → pumpLossFixed g RQ k h0 a < pumpLossFixed g RQ k h0 b := by
  intro a b ha hab
  have := pipeLoss_strictMono g RQ k hRQ hk hg0 hgmono a b ha hab
  unfold pumpLossFixed; unfold pipeLoss at this
  by_cases hA : g a < RQ <;> by_cases hB : g b < RQ <;> simp [hA, hB] at this ⊢ <;> grind

theorem pumpFixed_branches_agree_at_switch (g : Rat → Rat) (RQ k h0 qs : Rat)
    (hs : g qs = RQ) : h0 + (RQ * k) * qs = h0 + g qs * qs * k := by
  rw [hs]; grind

/-! ### Signed flow

pipecoeff works on q = |LinkFlow| and multiplies hloss by SGN(LinkFlow).
An odd extension of a strictly increasing law with L 0 = 0 is strictly
increasing on all flows. -/

def oddExt (L : Rat → Rat) (q : Rat) : Rat := if 0 ≤ q then L q else -(L (-q))

theorem oddExt_strictMono (L : Rat → Rat) (hL0 : L 0 = 0)
    (hL : ∀ a b, 0 ≤ a → a < b → L a < L b) :
    ∀ a b, a < b → oddExt L a < oddExt L b := by
  intro a b hab
  unfold oddExt
  by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
  · rw [ite_pos' ha, ite_pos' hb]; exact hL a b ha hab
  · grind
  · rw [ite_neg' ha, ite_pos' hb]
    have h1 : 0 < -a := by grind
    have e1 := hL 0 (-a) (by grind) h1
    rcases (show b = 0 ∨ 0 < b by grind) with h | h
    · subst h; grind
    · have e2 := hL 0 b (by grind) h; grind
  · rw [ite_neg' ha, ite_neg' hb]
    have := hL (-b) (-a) (by grind) (by grind); grind

end Epanet23.LowFlow
