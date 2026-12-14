/-
  Stage 3 — Barrier functions, EPANET 2.3 `hydcoeffs.c` and `leakage.c`

  hydcoeffs.c lines 69-101 (leakage.c 512-527 has a private copy of the lower one):

      void addlowerbarrier(double dq, double* hloss, double* hgrad) {
          double a = 1.e9 * dq;
          double b = sqrt(a*a + 1.e-6);
          *hloss += (a - b) / 2.;
          *hgrad += (1.e9 / 2.) * ( 1.0 - a / b);
      }
      void addupperbarrier(...)   // same with (a + b)/2 and (1 + a/b)

  Used by: emitters with no backflow, pressure-driven demands (0 ≤ D ≤ Dfull),
  and 2.3's FAVAD leakage (leak flow ≥ 0).

  sqrt is abstract: b is any positive number with b² = a² + ε, ε > 0.
  K stands for 1e9.
-/
import Epanet23Lean.Basic

namespace Epanet23.Barrier

/-- b strictly exceeds |a|: the key fact behind every barrier property. -/
theorem b_gt_abs (a b ε : Rat) (hb : 0 < b) (hε : 0 < ε) (hbb : b * b = a * a + ε) :
    a < b ∧ -a < b := by
  constructor
  · rcases (show a < b ∨ b ≤ a by grind) with h | h
    · exact h
    · exfalso
      have h1 : b * b ≤ a * b := mul_le_mul_right' h (Rat.le_of_lt hb)
      have h2 : a * b ≤ a * a := mul_le_mul_left' h (by grind)
      grind
  · rcases (show -a < b ∨ b ≤ -a by grind) with h | h
    · exact h
    · exfalso
      have h1 : b * b ≤ (-a) * b := mul_le_mul_right' h (Rat.le_of_lt hb)
      have h2 : (-a) * b ≤ (-a) * (-a) := mul_le_mul_left' h (by grind)
      have h3 : (-a) * (-a) = a * a := by grind
      grind

/-- Lower barrier adds a strictly negative head loss, below both a and 0:
    flow under the limit is pushed back hard (slope ≈ K for dq < 0). -/
theorem lower_value (a b ε : Rat) (hb : 0 < b) (hε : 0 < ε) (hbb : b * b = a * a + ε) :
    (a - b) / 2 < 0 ∧ (a - b) / 2 < a := by
  have := b_gt_abs a b ε hb hε hbb; constructor <;> grind

/-- Upper barrier adds a strictly positive head loss, above both a and 0. -/
theorem upper_value (a b ε : Rat) (hb : 0 < b) (hε : 0 < ε) (hbb : b * b = a * a + ε) :
    0 < (a + b) / 2 ∧ a < (a + b) / 2 := by
  have := b_gt_abs a b ε hb hε hbb; constructor <;> grind

/-- Both barrier gradient increments lie strictly between 0 and K, so adding
    a barrier never makes hgrad negative or zero, and never adds more than K.
    (Stated multiplied through by b > 0: (K/2)(1 - a/b) = (K/2)(b - a)/b.) -/
theorem gradient_bounds (K a b ε : Rat) (hK : 0 < K) (hb : 0 < b) (hε : 0 < ε)
    (hbb : b * b = a * a + ε) :
    (0 < K / 2 * (b - a) ∧ K / 2 * (b - a) < K * b) ∧
    (0 < K / 2 * (b + a) ∧ K / 2 * (b + a) < K * b) := by
  have h := b_gt_abs a b ε hb hε hbb
  have hK2 : 0 < K / 2 := by grind
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact mul_pos' hK2 (by grind)
  · have := mul_lt_mul_right' (show b - a < 2 * b by grind) hK2; grind
  · exact mul_pos' hK2 (by grind)
  · have := mul_lt_mul_right' (show b + a < 2 * b by grind) hK2; grind

/-- The gradient the code adds is the true derivative of the value it adds:
    with b' = a/b (derivative of sqrt(a² + ε)) and a = K·dq,
    d/d(dq) [(a - b)/2] = K·(1 - a/b)/2. -/
theorem lower_gradient_consistent (K dq b db : Rat) (hb : b ≠ 0)
    (hdb : db = (K * dq) / b * K) :
    K / 2 - db / 2 = K / 2 * (1 - (K * dq) / b) := by
  subst hdb; grind

/-- Pressure-driven demand window: with the lower barrier on D and the upper
    barrier on D - Dfull, the added head loss is negative below D = 0 and
    positive above D = Dfull — the two walls of 0 ≤ D ≤ Dfull. -/
theorem pda_walls (a1 b1 a2 b2 ε : Rat) (hε : 0 < ε)
    (hb1 : 0 < b1) (h1 : b1 * b1 = a1 * a1 + ε)
    (hb2 : 0 < b2) (h2 : b2 * b2 = a2 * a2 + ε) :
    (a1 - b1) / 2 < 0 ∧ 0 < (a2 + b2) / 2 :=
  ⟨(lower_value a1 b1 ε hb1 hε h1).1, (upper_value a2 b2 ε hb2 hε h2).1⟩

end Epanet23.Barrier
