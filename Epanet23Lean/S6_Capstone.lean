/-
  Stage 6 — Capstone: an EPANET 2.3 pipe network solved with pipecoeff's
  regularised head-loss law has exactly one set of link flows.

  Each pipe k has its own true gradient g k (n·r·q^(n-1), any exponent n ≥ 1
  with nonnegative, nondecreasing gradient and g 0 < RQtol), its own k = 1/n,
  and the shared RQtol. The signed law is pipecoeff's `hloss *= SGN(flow)`.
  Pumps are deliberately absent: Stage 2 shows the stock pump law is not
  monotone, so this theorem does not cover them until the RQtol/n repair.
-/
import Epanet23Lean.S2_LowFlow
import Epanet23Lean.S4_Network

namespace Epanet23.Capstone
open Epanet23.LowFlow Epanet23.Network

theorem pipe_network_flows_unique (n : Net) (g : Nat → Rat → Rat) (kexp : Nat → Rat) (RQ : Rat)
    (hRQ : 0 < RQ) (hk : ∀ k, 0 < kexp k)
    (hg0 : ∀ k q, 0 ≤ q → 0 ≤ g k q)
    (hgz : ∀ k, g k 0 < RQ)
    (hgmono : ∀ k a b, 0 ≤ a → a ≤ b → g k a ≤ g k b)
    (demand Hfix H q H' q' : Nat → Rat)
    (s1 : IsSolution n (fun k => oddExt (pipeLoss (g k) RQ (kexp k))) demand Hfix H q)
    (s2 : IsSolution n (fun k => oddExt (pipeLoss (g k) RQ (kexp k))) demand Hfix H' q') :
    ∀ k, k < n.M → q k = q' k :=
  flows_unique n _ (fun k _ => oddExt_strictMono _ (pipeLoss_zero (g k) RQ (kexp k) (hgz k))
      (pipeLoss_strictMono (g k) RQ (kexp k) hRQ (hk k) (hg0 k) (hgmono k)))
    demand Hfix H q H' q' s1 s2

/-- The same network with stock power-function pumps fails the hypothesis:
    there is a flow window where the pump law decreases. -/
theorem stock_pump_breaks_hypothesis (g : Rat → Rat) (RQ k h0 qs : Rat)
    (hRQ : 0 < RQ) (hqs : 0 < qs) (hk0 : 0 < k) (hk1 : k < 1)
    (hgstrict : ∀ a b, 0 ≤ a → a < b → g a < g b) (hs : g qs = RQ) :
    ∃ q1, q1 < qs ∧ pumpLoss g RQ k h0 qs < pumpLoss g RQ k h0 q1 := by
  have w := pump_window_nonempty qs k hqs hk0 hk1
  refine ⟨qs * ((1 + k) / 2), w.2, ?_⟩
  have hnn : 0 ≤ qs * ((1 + k) / 2) := mul_nonneg' (Rat.le_of_lt hqs) (by grind)
  exact pump_not_monotone g RQ k h0 qs _ hRQ hgstrict hs w.1 w.2 hnn

end Epanet23.Capstone
