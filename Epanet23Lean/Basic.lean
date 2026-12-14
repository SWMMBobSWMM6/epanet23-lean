/-
  Epanet23Lean.Basic — small ordered-field facts about `Rat` that core Lean
  does not ship by these names. Everything in the project is core Lean 4
  (no Mathlib), so the whole thing checks in seconds on any machine.
-/

namespace Epanet23

theorem mul_pos' {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a * b :=
  Rat.mul_pos ha hb

theorem mul_nonneg' {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b :=
  Rat.mul_nonneg ha hb

theorem mul_lt_mul_right' {a b c : Rat} (h : a < b) (hc : 0 < c) : a * c < b * c :=
  (Rat.mul_lt_mul_right hc).mpr h

theorem mul_le_mul_right' {a b c : Rat} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c :=
  Rat.mul_le_mul_of_nonneg_right h hc

theorem mul_le_mul_left' {a b c : Rat} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b :=
  Rat.mul_le_mul_of_nonneg_left h hc

/-- product of two negatives is positive -/
theorem mul_pos_of_neg_neg {a b : Rat} (ha : a < 0) (hb : b < 0) : 0 < a * b := by
  have h1 : 0 < -a := by grind
  have h2 : 0 < -b := by grind
  have h3 := mul_pos' h1 h2
  have h4 : (-a) * (-b) = a * b := by grind
  grind

theorem mul_self_nonneg' (a : Rat) : 0 ≤ a * a := by
  rcases (Rat.le_total : (0:Rat) ≤ a ∨ a ≤ 0) with h | h
  · exact mul_nonneg' h h
  · have h1 : 0 ≤ -a := by grind
    have h2 := mul_nonneg' h1 h1
    have h3 : (-a) * (-a) = a * a := by grind
    grind

/-- (x - y) * (f x - f y) > 0 whenever f is strictly increasing and x ≠ y. -/
theorem strictMono_cross_pos (f : Rat → Rat)
    (hf : ∀ a b, a < b → f a < f b) (x y : Rat) (hxy : x ≠ y) :
    0 < (f x - f y) * (x - y) := by
  rcases (show x < y ∨ y < x by grind) with h | h
  · have h1 : f x - f y < 0 := by have := hf x y h; grind
    have h2 : x - y < 0 := by grind
    exact mul_pos_of_neg_neg h1 h2
  · have h1 : 0 < f x - f y := by have := hf y x h; grind
    have h2 : 0 < x - y := by grind
    exact mul_pos' h1 h2

theorem ite_pos' {α : Type} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by simp [h]

theorem ite_neg' {α : Type} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by simp [h]

theorem one_div_pos' {c : Rat} (hc : 0 < c) : 0 < 1 / c := by
  have hc0 : c ≠ 0 := by grind
  rcases (show 1 / c ≤ 0 ∨ 0 < 1 / c by grind) with h1 | h1
  · exfalso
    have h2 : c * (1 / c) ≤ c * 0 := mul_le_mul_left' h1 (Rat.le_of_lt hc)
    have h3 : c * (1 / c) = 1 := by grind
    grind
  · exact h1

end Epanet23
