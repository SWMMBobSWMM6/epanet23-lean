/-
  Stage 16 — Rule value comparisons, EPANET 2.3 `rules.c` checkvalue
  (identical in the first commit of the repository, 2014; v2.3.5 and dev).

  As the code stands (tol = 1.e-3, in the user's units):
      case EQ: if (ABS(x - p->value) > tol) return 0; break;
      case NE: if (ABS(x - p->value) < tol) return 0; break;
      case LT: if (x > p->value + tol) return 0;      break;
      case LE: if (x > p->value - tol) return 0;      break;
      case GT: if (x < p->value - tol) return 0;      break;
      case GE: if (x < p->value + tol) return 0;      break;

  So "<" holds for x ≤ v + tol while "<=" needs x ≤ v − tol: the strict
  operator is the lenient one. **Finding F6.** At x = v, "<" and ">" are both
  true and "<=" and ">=" are both false. Compiled v2.3.5 and dev, junction
  demand exactly 10 L/s: `< 10` and `> 10` fire, `<= 10`, `>= 10` and even
  `<= 10.0005` do not.

  Repair: swap the tolerance signs between each strict / non-strict pair,
  and make the strict tests strict (Lean found that with `>` / `<` left in
  the strict cases, "<" and ">=" both hold at x = v − tol):
      case LT: if (x >= p->value - tol) return 0;  // definitely below
      case LE: if (x >  p->value + tol) return 0;  // below or within tol
      case GT: if (x <= p->value + tol) return 0;  // definitely above
      case GE: if (x <  p->value - tol) return 0;  // above or within tol
-/
import Epanet23Lean.Basic

namespace Epanet23.RuleCompare

inductive Rel where | EQ | NE | LT | LE | GT | GE

/-- checkvalue's result (true = premise holds), as the code stands. -/
def stock (r : Rel) (x v tol : Rat) : Bool :=
  match r with
  | .EQ => !(decide (x - v > tol) || decide (v - x > tol))
  | .NE => !(decide (x - v < tol) && decide (v - x < tol))
  | .LT => !(decide (x > v + tol))
  | .LE => !(decide (x > v - tol))
  | .GT => !(decide (x < v - tol))
  | .GE => !(decide (x < v + tol))

/-- The repair. -/
def fixed (r : Rel) (x v tol : Rat) : Bool :=
  match r with
  | .LT => !(decide (x ≥ v - tol))
  | .LE => !(decide (x > v + tol))
  | .GT => !(decide (x ≤ v + tol))
  | .GE => !(decide (x < v - tol))
  | other => stock other x v tol

/-- **F6.** At the setting itself the stock code says x < v and x > v, and
    denies x ≤ v and x ≥ v. -/
theorem stock_at_setting (v tol : Rat) (ht : 0 < tol) :
    stock .LT v v tol = true ∧ stock .GT v v tol = true ∧
    stock .LE v v tol = false ∧ stock .GE v v tol = false ∧
    stock .EQ v v tol = true := by
  simp only [stock]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp <;> grind

/-- The stock "<" and ">" can hold together (whenever |x − v| ≤ tol). -/
theorem stock_lt_and_gt (x v tol : Rat) (h1 : x - v ≤ tol) (h2 : v - x ≤ tol) :
    stock .LT x v tol = true ∧ stock .GT x v tol = true := by
  simp only [stock]; constructor <;> simp <;> grind

/-- The stock "<=" can fail where the stock "<" holds: strict is weaker. -/
theorem stock_lt_not_le (v tol : Rat) (ht : 0 < tol) :
    stock .LT v v tol = true ∧ stock .LE v v tol = false :=
  ⟨(stock_at_setting v tol ht).1, (stock_at_setting v tol ht).2.2.1⟩

/-- Example from the compiled run: demand 10, premise `<= 10.0005`. -/
example : stock .LE 10 (100005/10000) (1/1000) = false := by
  simp [stock]; grind

/-! ### The repair is a sound three-valued comparison -/

/-- "<" implies "<=" and ">" implies ">=". -/
theorem fixed_strict_implies (x v tol : Rat) (ht : 0 ≤ tol) :
    (fixed .LT x v tol = true → fixed .LE x v tol = true) ∧
    (fixed .GT x v tol = true → fixed .GE x v tol = true) := by
  simp only [fixed]; constructor <;> intro h <;> simp at h ⊢ <;> grind

/-- "<" and ">" never hold together, and "<" excludes ">=" (and ">" excludes "<="). -/
theorem fixed_exclusive (x v tol : Rat) (ht : 0 < tol) :
    ¬ (fixed .LT x v tol = true ∧ fixed .GT x v tol = true) ∧
    ¬ (fixed .LT x v tol = true ∧ fixed .GE x v tol = true) ∧
    ¬ (fixed .GT x v tol = true ∧ fixed .LE x v tol = true) := by
  simp only [fixed]
  refine ⟨?_, ?_, ?_⟩ <;> intro h <;> simp at h <;> grind

/-- At the setting: "<=", ">=", "=" hold and "<", ">" do not. -/
theorem fixed_at_setting (v tol : Rat) (ht : 0 < tol) :
    fixed .LE v v tol = true ∧ fixed .GE v v tol = true ∧
    fixed .LT v v tol = false ∧ fixed .GT v v tol = false ∧ fixed .EQ v v tol = true := by
  simp only [fixed, stock]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp <;> grind

/-- Away from the setting (|x − v| > tol) the repair agrees with exact
    comparison, as does the stock code: the defect lives only in the
    2·tol band around the setting. -/
theorem fixed_exact_away (x v tol : Rat) (hfar : tol < x - v ∨ tol < v - x) (ht : 0 ≤ tol) :
    (fixed .LT x v tol = decide (x < v)) ∧ (fixed .LE x v tol = decide (x ≤ v)) ∧
    (fixed .GT x v tol = decide (x > v)) ∧ (fixed .GE x v tol = decide (x ≥ v)) ∧
    (stock .LT x v tol = decide (x < v)) ∧ (stock .GE x v tol = decide (x ≥ v)) := by
  simp only [fixed, stock]
  rcases hfar with h | h <;>
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp <;> grind

end Epanet23.RuleCompare
