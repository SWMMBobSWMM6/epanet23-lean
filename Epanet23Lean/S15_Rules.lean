/-
  Stage 15 — Rule-based controls, EPANET 2.3 `rules.c` and `hydraul.c`
  (evalpremises, checktime, onactionlist, ruletimestep; v2.3 → v2.3.5 → dev).

  evalpremises, as the code stands:
      result = TRUE;
      p = net->Rule[i].Premises;
      while (p != NULL) {
          if (p->logop == r_OR) {
              if (result == FALSE) result = checkpremise(pr, p);
          } else {
              if (result == FALSE) return (FALSE);
              result = checkpremise(pr, p);
          }
          p = p->next;
      }
  checktime, SYSTEM TIME = x: true when x lies in [Time1, Htime], where
      rules->Time1 = time->Htime - dt + 1;
  and ruletimestep calls checkrules only after advancing the clock:
      do { time->Htime += dt1; tanklevels(pr, dt1);
           if (checkrules(pr, dt1)) break; ... } while (dt > 0);
  onactionlist keeps, per link, the action of the higher-priority rule:
      if (net->Rule[i].priority > net->Rule[i1].priority) { replace }

  Results:
  * The loop computes AND of OR-groups: OR binds tighter than AND, as the
    EPANET manual states ("IF A or B and C" = "IF (A or B) and C"), and the
    early `return FALSE` never changes the answer.
  * Successive evaluation windows tile the clock, so a SYSTEM TIME = x premise
    is true at exactly one rule check for every x after the start.
  * Finding F5: the first window starts at Htime + 1, so no rule is ever
    evaluated at the start time. SYSTEM TIME = 0 never fires, and a rule
    true from the start first acts one rule step later (compiled v2.3.5 and
    dev: 360 s with a 6-minute rule step). The manual does not say either way.
  * Conflicting actions on one link resolve to the highest priority, the
    earliest rule winning ties.
-/
import Epanet23Lean.Basic

namespace Epanet23.Rules

/-! ### Premise logic -/

/-- A premise: (isOr, value). The first premise (IF) counts as AND. -/
abbrev Prem := Bool × Bool

/-- evalpremises, line for line (with its early return). -/
def evalC : Bool → List Prem → Bool
  | r, [] => r
  | r, (true, v) :: ps => evalC (if r = false then v else r) ps
  | r, (false, v) :: ps => if r = false then false else evalC v ps

/-- Specification: AND of OR-groups, each AND starting a new group;
    `cur` is the value of the group being built. -/
def cnf : Bool → List Prem → Bool
  | cur, [] => cur
  | cur, (true, v) :: ps => cnf (cur || v) ps
  | cur, (false, v) :: ps => cur && cnf v ps

theorem evalC_eq_cnf (r : Bool) (ps : List Prem) : evalC r ps = cnf r ps := by
  induction ps generalizing r with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨o, v⟩ := p
    cases o <;> cases r <;> simp [evalC, cnf, ih]

/-- A rule IF p0 then the rest. -/
def rule (v0 : Bool) (ps : List Prem) : Bool := evalC true ((false, v0) :: ps)

/-- "IF A OR B AND C" means (A or B) and C — OR binds tighter. -/
theorem or_binds_tighter (a b c : Bool) :
    rule a [(true, b), (false, c)] = ((a || b) && c) := by
  cases a <;> cases b <;> cases c <;> rfl

/-- "IF A AND B OR C" means A and (B or C), not (A and B) or C. -/
theorem and_b_or_c (a b c : Bool) :
    rule a [(false, b), (true, c)] = (a && (b || c)) := by
  cases a <;> cases b <;> cases c <;> rfl

/-- The difference is real: with A false and C true the usual reading
    "(A and B) or C" would fire; EPANET's does not. -/
example : rule false [(false, false), (true, true)] = false ∧ ((false && false) || true) = true := by
  decide

/-- Evaluation without the early return gives the same answer. -/
def evalFull : Bool → List Prem → Bool
  | r, [] => r
  | r, (true, v) :: ps => evalFull (r || v) ps
  | r, (false, v) :: ps => r && evalFull v ps

theorem early_return_harmless (r : Bool) (ps : List Prem) : evalC r ps = evalFull r ps := by
  induction ps generalizing r with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨o, v⟩ := p
    cases o <;> cases r <;> simp [evalC, evalFull, ih]

/-! ### SYSTEM TIME = x windows -/

/-- Window checked when the clock reaches t after the previous check at s:
    [s + 1, t] (Time1 = Htime − dt + 1 with dt = t − s). -/
def inWindow (s t x : Int) : Prop := s + 1 ≤ x ∧ x ≤ t

/-- Check times start at t0 and increase; windows are [t_{k-1}+1, t_k]. -/
def hitCount : Int → List Int → Int → Nat
  | _, [], _ => 0
  | s, t :: ts, x => (if s + 1 ≤ x ∧ x ≤ t then 1 else 0) + hitCount t ts x

def Increasing : Int → List Int → Prop
  | _, [] => True
  | s, t :: ts => s < t ∧ Increasing t ts

def lastOr : Int → List Int → Int
  | s, [] => s
  | _, t :: ts => lastOr t ts

theorem lastOr_ge (s : Int) (ts : List Int) (h : Increasing s ts) : s ≤ lastOr s ts := by
  induction ts generalizing s with
  | nil => simp [lastOr]
  | cons t ts ih => simp [Increasing] at h; simp [lastOr]; have := ih t h.2; omega

theorem hitCount_zero_below (s : Int) (ts : List Int) (x : Int) (h : Increasing s ts)
    (hx : x ≤ s) : hitCount s ts x = 0 := by
  induction ts generalizing s with
  | nil => rfl
  | cons t ts ih =>
    simp [Increasing] at h
    simp [hitCount]
    constructor
    · omega
    · exact ih t h.2 (by omega)

/-- Every time after the start and up to the last check is hit by exactly
    one window: `SYSTEM TIME = x` fires exactly once. -/
theorem exactly_once (s : Int) (ts : List Int) (x : Int) (h : Increasing s ts)
    (hlo : s < x) (hhi : x ≤ lastOr s ts) : hitCount s ts x = 1 := by
  induction ts generalizing s with
  | nil => simp [lastOr] at hhi; omega
  | cons t ts ih =>
    simp [Increasing] at h
    simp only [hitCount]
    by_cases hx : x ≤ t
    · have : s + 1 ≤ x ∧ x ≤ t := ⟨by omega, hx⟩
      rw [if_pos this, hitCount_zero_below t ts x h.2 hx]
    · have : ¬ (s + 1 ≤ x ∧ x ≤ t) := by omega
      rw [if_neg this]
      simp only [lastOr] at hhi
      have := ih t h.2 (by omega) hhi
      omega

/-- **Finding F5.** The start time itself is in no window: the first check
    already looks at [start + 1, …]. So `SYSTEM TIME = 0` never fires. -/
theorem start_time_never_hit (s : Int) (ts : List Int) (h : Increasing s ts) :
    hitCount s ts s = 0 :=
  hitCount_zero_below s ts s h (Int.le_refl s)

/-- Worked case matching the compiled run: rule step 360 s from time 0. -/
example : hitCount 0 [360, 720, 1080] 0 = 0 ∧ hitCount 0 [360, 720, 1080] 360 = 1 := by
  decide

/-! ### Action priority -/

/-- One rule's action on a link: (rule index, priority). The list is built in
    rule order; onactionlist replaces only on strictly higher priority. -/
def resolve : Option (Nat × Rat) → List (Nat × Rat) → Option (Nat × Rat)
  | cur, [] => cur
  | none, a :: as => resolve (some a) as
  | some c, a :: as => resolve (if a.2 > c.2 then some a else some c) as

/-- The winner has priority ≥ every rule acting on the link ... -/
theorem resolve_max (c : Nat × Rat) (as : List (Nat × Rat)) :
    ∃ w, resolve (some c) as = some w ∧ c.2 ≤ w.2 ∧ ∀ a ∈ as, a.2 ≤ w.2 := by
  induction as generalizing c with
  | nil => exact ⟨c, rfl, Rat.le_refl, by simp⟩
  | cons a as ih =>
    simp only [resolve]
    by_cases hg : a.2 > c.2
    · obtain ⟨w, hw, h1, h2⟩ := ih a
      refine ⟨w, by simp [hg, hw], by grind, ?_⟩
      intro b hb; simp at hb; rcases hb with hb | hb
      · subst hb; exact h1
      · exact h2 b hb
    · obtain ⟨w, hw, h1, h2⟩ := ih c
      refine ⟨w, by simp [hg, hw], h1, ?_⟩
      intro b hb; simp at hb; rcases hb with hb | hb
      · subst hb; grind
      · exact h2 b hb

/-- ... and on a tie the earlier rule is kept (a later rule needs strictly
    higher priority to replace it). -/
theorem tie_keeps_earlier (c a : Nat × Rat) (h : a.2 = c.2) :
    resolve (some c) [a] = some c := by
  simp [resolve, h]

end Epanet23.Rules
