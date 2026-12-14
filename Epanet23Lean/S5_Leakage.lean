/-
  Stage 5 — FAVAD pipe leakage, new in EPANET 2.3 (`leakage.c`)

  A leaky pipe loses Q = Co·L·(Ao + m·H)·sqrt(H). EPANET 2.3 splits each pipe
  in half, hands each half to its end junction, and models a junction's
  leakage as two emitters:
      fixed area     H = Cfa·Qfa²       Cfa = 1/(Σ c·a)²
      variable area  H = Cva·Qva^(2/3)  Cva = 1/(Σ c·m)^(2/3)
  (convert_pipe_to_node_leakage lines 139-199, init_node_leakage 201-238).
  Reporting goes the other way, pipe by pipe (findlinkleakage 254-315).

  Part A proves those two bookkeepings agree. Part B is the convergence test
  (leakagehasconverged, lines 408-447):

      h = hyd->NodeHead[i] - net->Node[i].El;          // no MAX(h, 0) here
      qref = 0.0;
      if (hyd->Leakage[i].cfa > 0.0) qref = sqrt(h / hyd->Leakage[i].cfa);
      if (hyd->Leakage[i].cva > 0.0) qref += pow((h / hyd->Leakage[i].cva), 1.5);
      qtest = hyd->Leakage[i].qfa + hyd->Leakage[i].qva;
      if (fabs(qref - qtest) > QTOL) return FALSE;

  compared with findlinkleakage, which does guard:
      h1 = hyd->NodeHead[n1] - net->Node[n1].El;
      h1 = MAX(h1, 0.0);

  Status upstream: Lew Rossman's commit d345541 (10 Sep 2025, "Avoid possible
  NAN in leakage.c") wraps the reference calculation in `if ( h > 0.0)`, first
  released in v2.3.3. So the defect is in v2.3, v2.3.1 and v2.3.2. The Lean
  work found it independently; `upstream_guard_catches_false_leak` below proves
  the upstream guard does the job.

  sqrt and pow are abstract. Part B uses a two-value float model (a number or
  NaN) with the IEEE rules the check depends on: sqrt and pow(x, 1.5) of a
  negative x give NaN, NaN propagates through + and -, and every ordered
  comparison with NaN is false.
-/
import Epanet23Lean.Basic
import Epanet23Lean.S4_Network

namespace Epanet23.Leakage
open Epanet23.Network

/-! ## Part A — node emitters and pipe reports count the same water -/

/-- Leak from one pipe half at end-node pressure h (s = sqrt h, s ≥ 0). -/
def halfLeak (c a m h s : Rat) : Rat := c * (a + m * h) * s

/-- A pipe joining two junctions. findlinkleakage: c = Co·len/2, q1 + q2.
    Node side: each end gets c_area = Co·a·len/2 and c_expan = Co·m·len/2,
    giving c_area·s + c_expan·h·s at that end. -/
theorem pipe_junction_junction (Co len a m h1 s1 h2 s2 : Rat) :
    let c := Co * len / 2
    halfLeak c a m h1 s1 + halfLeak c a m h2 s2 =
      ((Co * a * (len / 2)) * s1 + (Co * m * (len / 2)) * h1 * s1) +
      ((Co * a * (len / 2)) * s2 + (Co * m * (len / 2)) * h2 * s2) := by
  intro c; unfold halfLeak; grind

/-- A pipe from a junction to a tank or reservoir. findlinkleakage halves the
    length then doubles q1 (`if (n2 > net->Njuncs) q1 *= 2.0`); the node side
    never halves. Same water. -/
theorem pipe_junction_fixed (Co len a m h1 s1 : Rat) :
    let c := Co * len / 2
    2 * halfLeak c a m h1 s1 = (Co * a * len) * s1 + (Co * m * len) * h1 * s1 := by
  intro c; unfold halfLeak; grind

/-- Fixed-area emitter. With Sa = Σ c·a > 0 and Cfa = 1/Sa², the flow
    Qfa = Sa·s solves H = Cfa·Qfa², and it is the only nonnegative solution. -/
theorem fixed_area_emitter (Sa H s Q : Rat) (hSa : 0 < Sa) (hs : 0 ≤ s) (hss : s * s = H)
    (hQ : 0 ≤ Q) :
    (1 / (Sa * Sa)) * (Sa * s) * (Sa * s) = H ∧
    ((1 / (Sa * Sa)) * Q * Q = H → Q = Sa * s) := by
  have hSa0 : Sa ≠ 0 := by grind
  constructor
  · rw [← hss]; grind
  · intro hQH
    have e : Q * Q = (Sa * s) * (Sa * s) := by
      have : Q * Q = Sa * Sa * ((1 / (Sa * Sa)) * Q * Q) := by grind
      rw [this, hQH, ← hss]; grind
    have hy : 0 ≤ Sa * s := mul_nonneg' (Rat.le_of_lt hSa) hs
    rcases (show Q < Sa * s ∨ Q = Sa * s ∨ Sa * s < Q by grind) with h | h | h
    · exfalso
      have h1 : Q * Q ≤ Q * (Sa * s) := mul_le_mul_left' (Rat.le_of_lt h) hQ
      have h2 : Q * (Sa * s) < (Sa * s) * (Sa * s) := by
        rcases (show Q = 0 ∨ 0 < Q by grind) with h0 | h0
        · subst h0
          have : 0 < Sa * s := by grind
          have := mul_pos' this this; grind
        · have := mul_lt_mul_right' h (show 0 < Sa * s by grind); grind
      grind
    · exact h
    · exfalso
      have h1 : (Sa * s) * (Sa * s) ≤ (Sa * s) * Q := mul_le_mul_left' (Rat.le_of_lt h) hy
      have h2 : (Sa * s) * Q < Q * Q := by
        have := mul_lt_mul_right' h (show 0 < Q by grind); grind
      grind

/-- Variable-area emitter. H = Cva·Qva^(2/3) cubed is H³ = Cva³·Qva², with
    Cva³ = 1/Sm². Qva = Sm·H·s (that is, Sm·H^1.5) satisfies it. -/
theorem variable_area_emitter (Sm H s : Rat) (hSm : Sm ≠ 0) (hss : s * s = H) :
    H * H * H = (1 / (Sm * Sm)) * (Sm * H * s) * (Sm * H * s) := by
  have e : (1 / (Sm * Sm)) * (Sm * H * s) * (Sm * H * s)
      = (1 / (Sm * Sm)) * (Sm * Sm) * (H * H * (s * s)) := by grind
  rw [e, hss]; grind

/-- Junction totals: the two emitters together leak exactly the sum of the
    pipe halves attached to the junction (Sa = Σ c·a, Sm = Σ c·m over those
    halves, listed by index in `halves`). -/
theorem junction_total (halves : List Nat) (c a m : Nat → Rat) (H s : Rat) :
    lsum halves (fun p => c p * a p) * s + lsum halves (fun p => c p * m p) * H * s =
    lsum halves (fun p => halfLeak (c p) (a p) (m p) H s) := by
  induction halves with
  | nil => simp; grind
  | cons p l ih => simp only [lsum_cons]; rw [← ih]; unfold halfLeak; grind

/-! ## Part B — the convergence test lets negative-pressure junctions through -/

/-- A double is a number or NaN (for this test that is all that matters). -/
inductive F where
  | num : Rat → F
  | nan : F

/-- sqrt(x): NaN for x < 0. `sq` is the true square root on x ≥ 0. -/
def sqrtF (sq : Rat → Rat) (x : Rat) : F := if x < 0 then .nan else .num (sq x)

/-- pow(x, 1.5): NaN for x < 0 (negative base, non-integer exponent). -/
def pow15F (pw : Rat → Rat) (x : Rat) : F := if x < 0 then .nan else .num (pw x)

def addF : F → F → F
  | .num x, .num y => .num (x + y)
  | _, _ => .nan

def subF : F → F → F
  | .num x, .num y => .num (x - y)
  | _, _ => .nan

def absF : F → F
  | .num x => .num (if x < 0 then -x else x)
  | .nan => .nan

/-- `x > y` in C: false whenever x is NaN. -/
def gtF : F → Rat → Bool
  | .num x, y => decide (y < x)
  | .nan, _ => false

/-- One junction of leakagehasconverged, line for line. Returns true when the
    junction does NOT trigger `return FALSE`. -/
def leakCheckPasses (sq pw : Rat → Rat) (cfa cva h qtest QTOL : Rat) : Bool :=
  let q0 : F := .num 0
  let q1 : F := if 0 < cfa then sqrtF sq (h / cfa) else q0
  let q2 : F := if 0 < cva then addF q1 (pow15F pw (h / cva)) else q1
  !(gtF (absF (subF q2 (.num qtest))) QTOL)

theorem div_neg_of_neg_pos {h c : Rat} (hh : h < 0) (hc : 0 < c) : h / c < 0 := by
  have hc0 : c ≠ 0 := by grind
  have hi : 0 < 1 / c := by
    rcases (show 1 / c ≤ 0 ∨ 0 < 1 / c by grind) with h1 | h1
    · exfalso
      have : c * (1 / c) ≤ 0 := by
        have := mul_le_mul_left' h1 (Rat.le_of_lt hc); grind
      have : c * (1 / c) = 1 := by grind
      grind
    · exact h1
  have : h * (1 / c) < 0 * (1 / c) := mul_lt_mul_right' hh hi
  grind

/-- **Finding.** At any leaking junction with negative pressure head the test
    passes, whatever the solver's leakage flow is. qref becomes NaN, NaN minus
    anything is NaN, and `fabs(NaN) > QTOL` is false. -/
theorem negative_pressure_always_passes (sq pw : Rat → Rat) (cfa cva h qtest QTOL : Rat)
    (hleak : 0 < cfa ∨ 0 < cva) (hneg : h < 0) :
    leakCheckPasses sq pw cfa cva h qtest QTOL = true := by
  unfold leakCheckPasses
  rcases hleak with hc | hc
  · have hd := div_neg_of_neg_pos hneg hc
    simp only [ite_pos' hc, sqrtF, ite_pos' hd]
    by_cases hv : 0 < cva
    · simp [hv, addF, subF, absF, gtF]
    · simp [hv, subF, absF, gtF]
  · have hd := div_neg_of_neg_pos hneg hc
    by_cases hf : 0 < cfa
    · have hd' := div_neg_of_neg_pos hneg hf
      simp [hf, hc, sqrtF, pow15F, hd, hd', addF, subF, absF, gtF]
    · simp [hf, hc, pow15F, hd, addF, subF, absF, gtF]

/-- Example: a junction 5 ft below atmospheric, fixed-area leak only, solver
    claiming 1000 cfs of leakage. The test still passes. -/
example (sq pw : Rat → Rat) :
    leakCheckPasses sq pw 2 0 (-5) 1000 (1/10000) = true :=
  negative_pressure_always_passes sq pw 2 0 (-5) 1000 (1/10000)
    (Or.inl (by grind)) (by grind)

/-- The guarded test (h = MAX(h, 0), as findlinkleakage already does) has
    qref = 0 at negative pressure and so rejects any leakage above QTOL. -/
def leakCheckGuarded (sq pw : Rat → Rat) (cfa cva h qtest QTOL : Rat) : Bool :=
  leakCheckPasses sq pw cfa cva (if h < 0 then 0 else h) qtest QTOL

theorem guarded_catches_false_leak (sq pw : Rat → Rat) (cfa cva h qtest QTOL : Rat)
    (hsq0 : sq 0 = 0) (hpw0 : pw 0 = 0)
    (hneg : h < 0) (hbig : QTOL < qtest) (hQ : 0 ≤ QTOL) :
    leakCheckGuarded sq pw cfa cva h qtest QTOL = false := by
  unfold leakCheckGuarded leakCheckPasses
  have h0 : (0:Rat) / cfa = 0 := by grind
  have h0' : (0:Rat) / cva = 0 := by grind
  have hn : ¬ ((0:Rat) < 0) := by grind
  have hq : ¬ (0 - qtest < 0) → False := by intro h; grind
  by_cases hf : 0 < cfa <;> by_cases hv : 0 < cva <;>
    simp [hneg, hf, hv, h0, h0', sqrtF, pow15F, hn, hsq0, hpw0, addF, subF, absF, gtF] <;>
    grind

/-- The v2.3.3+ code: `qref = 0.0; if ( h > 0.0) { ...same two lines... }`. -/
def leakCheckUpstream (sq pw : Rat → Rat) (cfa cva h qtest QTOL : Rat) : Bool :=
  if 0 < h then leakCheckPasses sq pw cfa cva h qtest QTOL
  else !(gtF (absF (subF (.num 0) (.num qtest))) QTOL)

/-- The upstream guard behaves exactly like the MAX(h, 0) guard at every
    pressure (given sqrt 0 = 0 and 0^1.5 = 0). -/
theorem upstream_guard_eq_max_guard (sq pw : Rat → Rat) (cfa cva h qtest QTOL : Rat)
    (hsq0 : sq 0 = 0) (hpw0 : pw 0 = 0) :
    leakCheckUpstream sq pw cfa cva h qtest QTOL = leakCheckGuarded sq pw cfa cva h qtest QTOL := by
  unfold leakCheckUpstream leakCheckGuarded leakCheckPasses
  by_cases hp : 0 < h
  · have : ¬ h < 0 := by grind
    simp [hp, this]
  · have h0 : (0:Rat) / cfa = 0 := by grind
    have h0' : (0:Rat) / cva = 0 := by grind
    rcases (show h < 0 ∨ h = 0 by grind) with hn | hz
    · by_cases hf : 0 < cfa <;> by_cases hv : 0 < cva <;>
        simp [hp, hn, hf, hv, h0, h0', sqrtF, pow15F, hsq0, hpw0, addF, subF, absF, gtF, Rat.add_zero]
    · subst hz
      by_cases hf : 0 < cfa <;> by_cases hv : 0 < cva <;>
        simp [hf, hv, h0, h0', sqrtF, pow15F, hsq0, hpw0, addF, subF, absF, gtF, Rat.add_zero]

theorem upstream_guard_catches_false_leak (sq pw : Rat → Rat) (cfa cva h qtest QTOL : Rat)
    (hsq0 : sq 0 = 0) (hpw0 : pw 0 = 0)
    (hneg : h < 0) (hbig : QTOL < qtest) (hQ : 0 ≤ QTOL) :
    leakCheckUpstream sq pw cfa cva h qtest QTOL = false := by
  rw [upstream_guard_eq_max_guard sq pw cfa cva h qtest QTOL hsq0 hpw0]
  exact guarded_catches_false_leak sq pw cfa cva h qtest QTOL hsq0 hpw0 hneg hbig hQ

end Epanet23.Leakage
