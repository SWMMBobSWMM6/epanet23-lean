/-
  Stage 22 — The GGA matrix is positive definite, EPANET 2.3 `hydcoeffs.c`
  matrixcoeffs / linkcoeffs and `smatrix.c` linsolve.

  linkcoeffs assembles, for each link k with P_k = 1/hgrad_k > 0:
      if (n1 <= net->Njuncs) sm->Aii[sm->Row[n1]] += hyd->P[k];   // junction end
      if (n2 <= net->Njuncs) sm->Aii[sm->Row[n2]] += hyd->P[k];
      if both ends are junctions: sm->Aij[...] -= hyd->P[k];
  (heads of tanks and reservoirs go to the right-hand side). linsolve then
  factors the matrix and stops if a pivot is not positive:
      diagj = Aii[j] - diagj;
      if (diagj <= 0.0)        // Check for ill-conditioning
  after which hydsolver either blames a control valve or quits (error 110).

  Results:
  * For any junction heads x, xᵀAx = Σ_k P_k·(x̂(fr k) − x̂(to k))², where x̂
    is x at junctions and 0 at fixed-head nodes. Each link's assembled
    contribution is exactly its term (per-link identity, all four
    junction/fixed cases).
  * So A is positive semidefinite whenever every P_k > 0 (Stages 1–3, 17).
  * It is positive definite when every junction reaches a tank or reservoir
    through links (stated as a rooted spanning forest). For a symmetric
    positive definite matrix Cholesky meets no non-positive pivot in exact
    arithmetic — a standard linear-algebra fact, not re-proved here — so
    `diagj <= 0.0` can then only come from round-off, a closed or zero-P
    link, or a part of the network cut off from every fixed head.
-/
import Epanet23Lean.Basic
import Epanet23Lean.S4_Network

namespace Epanet23.GgaMatrix
open Epanet23.Network

/-- Head with fixed-head nodes pinned to 0 (their heads are on the RHS). -/
def pin (n : Net) (x : Nat → Rat) (i : Nat) : Rat := if n.fixedHead i then 0 else x i

/-- One link's contribution to xᵀAx exactly as linkcoeffs assembles it:
    P·x_f² for a junction from-end, P·x_t² for a junction to-end, and
    2·(−P)·x_f·x_t when both ends are junctions. -/
def assembled (jf jt : Bool) (P xf xt : Rat) : Rat :=
  (if jf then P * xf * xf else 0) + (if jt then P * xt * xt else 0)
  + (if jf ∧ jt then 2 * (-P) * xf * xt else 0)

/-- Per-link identity: the assembled contribution is P·(x̂f − x̂t)². -/
theorem link_term (jf jt : Bool) (P xf xt : Rat) :
    assembled jf jt P xf xt =
      P * ((if jf then xf else 0) - (if jt then xt else 0)) *
          ((if jf then xf else 0) - (if jt then xt else 0)) := by
  unfold assembled
  cases jf <;> cases jt <;> simp <;> grind

/-- The quadratic form as a sum over links. -/
def Q (n : Net) (P : Nat → Rat) (x : Nat → Rat) : Rat :=
  lsum (List.range n.M) (fun k =>
    P k * (pin n x (n.fr k) - pin n x (n.to k)) * (pin n x (n.fr k) - pin n x (n.to k)))

/-- xᵀAx (assembled link by link, as linkcoeffs does) equals Q. -/
theorem assembled_eq_Q (n : Net) (P x : Nat → Rat) :
    lsum (List.range n.M) (fun k =>
      assembled (!n.fixedHead (n.fr k)) (!n.fixedHead (n.to k)) (P k)
        (x (n.fr k)) (x (n.to k))) = Q n P x := by
  unfold Q
  apply lsum_congr; intro k _
  rw [link_term]
  unfold pin
  cases n.fixedHead (n.fr k) <;> cases n.fixedHead (n.to k) <;> simp

theorem sq_nonneg' (a : Rat) : 0 ≤ a * a := mul_self_nonneg' a

theorem sq_eq_zero {a : Rat} (h : a * a = 0) : a = 0 := by
  rcases (show a < 0 ∨ a = 0 ∨ 0 < a by grind) with h1 | h1 | h1
  · have := mul_pos_of_neg_neg h1 h1; grind
  · exact h1
  · have := mul_pos' h1 h1; grind

/-- Positive semidefinite: Q ≥ 0 whenever every P_k ≥ 0. -/
theorem Q_nonneg (n : Net) (P x : Nat → Rat) (hP : ∀ k, k < n.M → 0 ≤ P k) :
    0 ≤ Q n P x := by
  unfold Q
  apply lsum_nonneg; intro k hk
  have := hP k (List.mem_range.mp hk)
  have e : P k * (pin n x (n.fr k) - pin n x (n.to k)) * (pin n x (n.fr k) - pin n x (n.to k))
      = P k * ((pin n x (n.fr k) - pin n x (n.to k)) * (pin n x (n.fr k) - pin n x (n.to k))) := by grind
  rw [e]; exact mul_nonneg' this (sq_nonneg' _)

/-- Every junction reaches a fixed-head node: junction i has a tree link
    `par i` to a node that is fixed or of lower rank. -/
structure Rooted (n : Net) where
  par  : Nat → Nat
  rank : Nat → Nat
  link_ok : ∀ i, i < n.N → n.fixedHead i = false → par i < n.M
  joins   : ∀ i, i < n.N → n.fixedHead i = false →
    (n.fr (par i) = i ∧ n.to (par i) ≠ i ∧
       (n.fixedHead (n.to (par i)) = true ∨ rank (n.to (par i)) < rank i)) ∨
    (n.to (par i) = i ∧ n.fr (par i) ≠ i ∧
       (n.fixedHead (n.fr (par i)) = true ∨ rank (n.fr (par i)) < rank i))

/-- Positive definite: if every P_k > 0, the network is rooted, and Q = 0,
    then every junction head is 0. -/
theorem Q_definite (n : Net) (P x : Nat → Rat) (hP : ∀ k, k < n.M → 0 < P k)
    (r : Rooted n) (hQ : Q n P x = 0) :
    ∀ i, i < n.N → pin n x i = 0 := by
  -- every link term is zero
  have hterm : ∀ k, k < n.M → pin n x (n.fr k) = pin n x (n.to k) := by
    intro k hk
    have hz := lsum_nonneg_eq_zero (List.range n.M) _
      (fun k' hk' => by
        have := hP k' (List.mem_range.mp hk')
        have e : P k' * (pin n x (n.fr k') - pin n x (n.to k')) * (pin n x (n.fr k') - pin n x (n.to k'))
            = P k' * ((pin n x (n.fr k') - pin n x (n.to k')) * (pin n x (n.fr k') - pin n x (n.to k'))) := by grind
        rw [e]; exact mul_nonneg' (Rat.le_of_lt this) (sq_nonneg' _))
      hQ k (List.mem_range.mpr hk)
    have hp := hP k hk
    have e : P k * ((pin n x (n.fr k) - pin n x (n.to k)) * (pin n x (n.fr k) - pin n x (n.to k))) = 0 := by
      have : P k * (pin n x (n.fr k) - pin n x (n.to k)) * (pin n x (n.fr k) - pin n x (n.to k))
          = P k * ((pin n x (n.fr k) - pin n x (n.to k)) * (pin n x (n.fr k) - pin n x (n.to k))) := by grind
      rw [← this]; exact hz
    have hsq : (pin n x (n.fr k) - pin n x (n.to k)) * (pin n x (n.fr k) - pin n x (n.to k)) = 0 := by
      rcases (show (pin n x (n.fr k) - pin n x (n.to k)) * (pin n x (n.fr k) - pin n x (n.to k)) = 0 ∨
          0 < (pin n x (n.fr k) - pin n x (n.to k)) * (pin n x (n.fr k) - pin n x (n.to k)) by
            have := sq_nonneg' (pin n x (n.fr k) - pin n x (n.to k)); grind) with h | h
      · exact h
      · have := mul_pos' hp h; grind
    have := sq_eq_zero hsq; grind
  -- strong induction on rank
  have main : ∀ m, ∀ i, i < n.N → r.rank i ≤ m → pin n x i = 0 := by
    intro m
    induction m with
    | zero =>
      intro i hi hr
      cases hf : n.fixedHead i
      · rcases r.joins i hi hf with ⟨h1, _, h3⟩ | ⟨h1, _, h3⟩
        · rcases h3 with h3 | h3
          · have := hterm (r.par i) (r.link_ok i hi hf); rw [h1] at this
            rw [this]; unfold pin; simp [h3]
          · omega
        · rcases h3 with h3 | h3
          · have := hterm (r.par i) (r.link_ok i hi hf); rw [h1] at this
            rw [← this]; unfold pin; simp [h3]
          · omega
      · unfold pin; simp [hf]
    | succ m ih =>
      intro i hi hr
      cases hf : n.fixedHead i
      · rcases r.joins i hi hf with ⟨h1, _, h3⟩ | ⟨h1, _, h3⟩
        · have ht := hterm (r.par i) (r.link_ok i hi hf); rw [h1] at ht
          rcases h3 with h3 | h3
          · rw [ht]; unfold pin; simp [h3]
          · have hj := n.hto (r.par i) (r.link_ok i hi hf)
            rw [ht]; exact ih _ hj (by omega)
        · have ht := hterm (r.par i) (r.link_ok i hi hf); rw [h1] at ht
          rcases h3 with h3 | h3
          · rw [← ht]; unfold pin; simp [h3]
          · have hj := n.hfr (r.par i) (r.link_ok i hi hf)
            rw [← ht]; exact ih _ hj (by omega)
      · unfold pin; simp [hf]
  intro i hi
  exact main (r.rank i) i hi (Nat.le_refl _)

/-- Contrapositive form used by the solver: any nonzero junction head vector
    gives xᵀAx > 0. -/
theorem Q_pos (n : Net) (P x : Nat → Rat) (hP : ∀ k, k < n.M → 0 < P k)
    (r : Rooted n) (i : Nat) (hi : i < n.N) (hx : pin n x i ≠ 0) : 0 < Q n P x := by
  have h0 := Q_nonneg n P x (fun k hk => Rat.le_of_lt (hP k hk))
  rcases (show Q n P x = 0 ∨ 0 < Q n P x by grind) with h | h
  · exact absurd (Q_definite n P x hP r h i hi) hx
  · exact h

end Epanet23.GgaMatrix
