/-
  Stage 4 — Network well-posedness: unique flows (Tellegen / content argument)

  EPANET's GGA solver (hydsolver.c, Todini–Pilati 1988) solves, for every link k
  from node fr k to node to k and every junction i,

      energy:     hloss_k(q_k) = H(fr k) - H(to k)
      continuity: Σ_k q_k·([fr k = i] - [to k = i]) = demand_i      (junctions)
      fixed head: H_i = Hfix_i                                       (tanks, reservoirs)

  Theorem: if every link head loss is strictly increasing in its flow, two
  solutions with the same demands and fixed heads have the same flow in every
  link. Stage 2 shows the regularised pipe / emitter laws are strictly
  increasing (after the sign extension) and the stock pump law is not.

  Nodes are 0..N-1 and links 0..M-1 (Nat indices); sums run over List.range.
-/
import Epanet23Lean.Basic

namespace Epanet23.Network

/-! ### Finite sums over lists of indices -/

def lsum : List Nat → (Nat → Rat) → Rat
  | [], _ => 0
  | a :: l, f => f a + lsum l f

@[simp] theorem lsum_nil (f : Nat → Rat) : lsum [] f = 0 := rfl
@[simp] theorem lsum_cons (a : Nat) (l : List Nat) (f : Nat → Rat) :
    lsum (a :: l) f = f a + lsum l f := rfl

theorem lsum_append (l1 l2 : List Nat) (f : Nat → Rat) :
    lsum (l1 ++ l2) f = lsum l1 f + lsum l2 f := by
  induction l1 with
  | nil => simp [Rat.zero_add]
  | cons a l ih => simp [ih] <;> grind

theorem lsum_add (l : List Nat) (f g : Nat → Rat) :
    lsum l (fun i => f i + g i) = lsum l f + lsum l g := by
  induction l with
  | nil => simp [Rat.add_zero, Rat.sub_self, Rat.mul_zero]
  | cons a l ih => simp [ih] <;> grind

theorem lsum_sub (l : List Nat) (f g : Nat → Rat) :
    lsum l (fun i => f i - g i) = lsum l f - lsum l g := by
  induction l with
  | nil => simp [Rat.add_zero, Rat.sub_self, Rat.mul_zero]
  | cons a l ih => simp [ih] <;> grind

theorem lsum_mul_left (l : List Nat) (c : Rat) (f : Nat → Rat) :
    lsum l (fun i => c * f i) = c * lsum l f := by
  induction l with
  | nil => simp [Rat.add_zero, Rat.sub_self, Rat.mul_zero]
  | cons a l ih => simp [ih] <;> grind

theorem lsum_congr (l : List Nat) (f g : Nat → Rat) (h : ∀ a ∈ l, f a = g a) :
    lsum l f = lsum l g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [lsum_cons]
    rw [h a (by simp), ih (fun x hx => h x (by simp [hx]))]

theorem lsum_zero (l : List Nat) : lsum l (fun _ => 0) = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih, Rat.add_zero]

/-- Swap the order of a double sum. -/
theorem lsum_comm (l1 l2 : List Nat) (F : Nat → Nat → Rat) :
    lsum l1 (fun i => lsum l2 (fun k => F i k)) =
    lsum l2 (fun k => lsum l1 (fun i => F i k)) := by
  induction l1 with
  | nil => simp; exact (lsum_zero l2).symm
  | cons a l ih =>
    simp only [lsum_cons]
    rw [ih, ← lsum_add]

/-- Picking one term out of a sum over 0..N-1 with an indicator. -/
theorem lsum_range_indicator (N j : Nat) (hj : j < N) (x : Nat → Rat) :
    lsum (List.range N) (fun i => if j = i then x i else 0) = x j := by
  induction N with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, lsum_append]
    simp only [lsum_cons, lsum_nil]
    by_cases h : j = n
    · subst h
      have : lsum (List.range j) (fun i => if j = i then x i else 0) = 0 := by
        rw [lsum_congr _ _ (fun _ => 0)]
        · exact lsum_zero _
        · intro a ha
          have : a < j := List.mem_range.mp ha
          have hne : ¬ j = a := by omega
          simp [hne]
      rw [this]; simp [Rat.add_zero, Rat.zero_add]
    · have hj' : j < n := by omega
      rw [ih hj']; simp [h, Rat.add_zero]

theorem lsum_nonneg (l : List Nat) (f : Nat → Rat)
    (hnn : ∀ a ∈ l, 0 ≤ f a) : 0 ≤ lsum l f := by
  induction l with
  | nil => simp
  | cons b l ih =>
    simp only [lsum_cons]
    have h1 := hnn b (by simp)
    have h2 := ih (fun a ha => hnn a (by simp [ha]))
    grind

theorem lsum_nonneg_eq_zero (l : List Nat) (f : Nat → Rat)
    (hnn : ∀ a ∈ l, 0 ≤ f a) (h0 : lsum l f = 0) : ∀ a ∈ l, f a = 0 := by
  induction l with
  | nil => intro a ha; simp at ha
  | cons b l ih =>
    have hb := hnn b (by simp)
    have hrest : ∀ a ∈ l, 0 ≤ f a := fun a ha => hnn a (by simp [ha])
    have hl := lsum_nonneg l f hrest
    simp only [lsum_cons] at h0
    have hfb : f b = 0 := by grind
    have hls : lsum l f = 0 := by grind
    intro a ha
    simp at ha
    rcases ha with h | h
    · subst h; exact hfb
    · exact ih hrest hls a h

/-! ### Network -/

structure Net where
  N  : Nat               -- nodes 0..N-1
  M  : Nat               -- links 0..M-1
  fr : Nat → Nat
  to : Nat → Nat
  hfr : ∀ k, k < M → fr k < N
  hto : ∀ k, k < M → to k < N
  fixedHead : Nat → Bool -- tanks and reservoirs

/-- Net outflow at node i: Σ_k q_k ([fr k = i] - [to k = i]). -/
def outflow (n : Net) (q : Nat → Rat) (i : Nat) : Rat :=
  lsum (List.range n.M) (fun k =>
    q k * ((if n.fr k = i then 1 else 0) - (if n.to k = i then 1 else 0)))

/-- Tellegen's identity on an EPANET network: for any node potentials x and
    any link flows q,
      Σ_k (x(fr k) - x(to k))·q_k = Σ_i x_i · outflow_i(q). -/
theorem tellegen (n : Net) (x q : Nat → Rat) :
    lsum (List.range n.M) (fun k => (x (n.fr k) - x (n.to k)) * q k) =
    lsum (List.range n.N) (fun i => x i * outflow n q i) := by
  unfold outflow
  have step1 : lsum (List.range n.N) (fun i => x i *
      lsum (List.range n.M) (fun k =>
        q k * ((if n.fr k = i then 1 else 0) - (if n.to k = i then 1 else 0)))) =
      lsum (List.range n.N) (fun i => lsum (List.range n.M) (fun k =>
        q k * ((if n.fr k = i then x i else 0) - (if n.to k = i then x i else 0)))) := by
    apply lsum_congr; intro i _
    rw [← lsum_mul_left]; apply lsum_congr; intro k _
    by_cases h1 : n.fr k = i <;> by_cases h2 : n.to k = i <;> simp [h1, h2] <;> grind
  rw [step1, lsum_comm]
  apply lsum_congr; intro k hk
  have hk' : k < n.M := List.mem_range.mp hk
  rw [lsum_mul_left, lsum_sub,
      lsum_range_indicator n.N (n.fr k) (n.hfr k hk') x,
      lsum_range_indicator n.N (n.to k) (n.hto k hk') x]
  grind

/-- A hydraulic solution: heads H and flows q satisfying EPANET's equations. -/
structure IsSolution (n : Net) (hl : Nat → Rat → Rat)
    (demand Hfix : Nat → Rat) (H q : Nat → Rat) : Prop where
  energy     : ∀ k, k < n.M → hl k (q k) = H (n.fr k) - H (n.to k)
  continuity : ∀ i, i < n.N → n.fixedHead i = false → outflow n q i = - demand i
  fixed      : ∀ i, i < n.N → n.fixedHead i = true → H i = Hfix i

theorem outflow_sub (n : Net) (q q' : Nat → Rat) (i : Nat) :
    outflow n q i - outflow n q' i = outflow n (fun k => q k - q' k) i := by
  unfold outflow; rw [← lsum_sub]; apply lsum_congr; intro k _; grind

/-- **Uniqueness of link flows.** If every link's head loss is strictly
    increasing, any two solutions with the same demands and fixed heads have
    identical flows in every link. -/
theorem flows_unique (n : Net) (hl : Nat → Rat → Rat)
    (hmono : ∀ k, k < n.M → ∀ a b, a < b → hl k a < hl k b)
    (demand Hfix : Nat → Rat) (H q H' q' : Nat → Rat)
    (s1 : IsSolution n hl demand Hfix H q) (s2 : IsSolution n hl demand Hfix H' q') :
    ∀ k, k < n.M → q k = q' k := by
  let D : Nat → Rat := fun k => (hl k (q k) - hl k (q' k)) * (q k - q' k)
  -- every term is ≥ 0
  have hnn : ∀ k ∈ List.range n.M, 0 ≤ D k := by
    intro k hk
    have hk' := List.mem_range.mp hk
    by_cases he : q k = q' k
    · show 0 ≤ (hl k (q k) - hl k (q' k)) * (q k - q' k)
      rw [he]; grind
    · exact Rat.le_of_lt (strictMono_cross_pos (hl k) (hmono k hk') _ _ he)
  -- the terms sum to zero, by Tellegen
  have hsum : lsum (List.range n.M) D = 0 := by
    have e1 : lsum (List.range n.M) D =
        lsum (List.range n.M) (fun k =>
          ((fun i => H i - H' i) (n.fr k) - (fun i => H i - H' i) (n.to k)) *
          (fun k => q k - q' k) k) := by
      apply lsum_congr; intro k hk
      have hk' := List.mem_range.mp hk
      show (hl k (q k) - hl k (q' k)) * (q k - q' k) = _
      rw [s1.energy k hk', s2.energy k hk']; grind
    rw [e1, tellegen n (fun i => H i - H' i) (fun k => q k - q' k)]
    rw [lsum_congr _ _ (fun _ => 0)]
    · exact lsum_zero _
    · intro i hi
      have hi' := List.mem_range.mp hi
      rw [← outflow_sub]
      cases hf : n.fixedHead i
      · rw [s1.continuity i hi' hf, s2.continuity i hi' hf]; grind
      · rw [s1.fixed i hi' hf, s2.fixed i hi' hf]; grind
  intro k hk
  have hz := lsum_nonneg_eq_zero _ D hnn hsum k (List.mem_range.mpr hk)
  by_cases he : q k = q' k
  · exact he
  · have := strictMono_cross_pos (hl k) (hmono k hk) _ _ he
    exfalso
    show False
    have : D k = (hl k (q k) - hl k (q' k)) * (q k - q' k) := rfl
    grind

/-- Head differences across every link then agree as well. -/
theorem head_drops_unique (n : Net) (hl : Nat → Rat → Rat)
    (hmono : ∀ k, k < n.M → ∀ a b, a < b → hl k a < hl k b)
    (demand Hfix : Nat → Rat) (H q H' q' : Nat → Rat)
    (s1 : IsSolution n hl demand Hfix H q) (s2 : IsSolution n hl demand Hfix H' q') :
    ∀ k, k < n.M → H (n.fr k) - H (n.to k) = H' (n.fr k) - H' (n.to k) := by
  intro k hk
  rw [← s1.energy k hk, ← s2.energy k hk,
      flows_unique n hl hmono demand Hfix H q H' q' s1 s2 k hk]

end Epanet23.Network
