/-
  Stage 13 — Lagrangian pipe transport, EPANET 2.3 `qualroute.c`
  (evalnodeinflow, evalnodeoutflow, findnodequal; unchanged v2.3 → v2.3.5).

  evalnodeinflow drains volume v = |q|·Δt from a link's leading segments:
      while (v > 0.0) {
          seg = qual->FirstSeg[k];
          if (!seg) break;
          vseg = seg->v;  vseg = MIN(vseg, v);
          *volin += vseg;  *massin += vseg * seg->c;
          v -= vseg;
          if (v >= 0.0 && vseg >= seg->v) { ...drop the segment... }
          else seg->v -= vseg;
      }
  evalnodeoutflow pushes the node's water into the upstream end, merging it
  with the last segment when the concentrations are within Ctol:
      if (fabs(seg->c - c) < qual->Ctol) {
          seg->c = (seg->c*seg->v + c*v) / (seg->v + v);
          seg->v += v; }
      else addseg(pr, k, v, c);
  Junction quality: NodeQual = massin / volin.

  Results: the drain conserves volume and mass exactly, and takes exactly v
  whenever the link holds at least v. Merging conserves mass and moves each
  merged concentration by less than Ctol. Junction mixing cannot exceed the
  largest inflow concentration (no source).
-/
import Epanet23Lean.Basic

namespace Epanet23.Transport

abbrev Seg := Rat × Rat   -- (volume, concentration), leading segment first

def vol : List Seg → Rat
  | [] => 0
  | s :: r => s.1 + vol r

def mass : List Seg → Rat
  | [] => 0
  | s :: r => s.1 * s.2 + mass r

/-- evalnodeinflow's loop: returns (segments left, volin, massin). -/
def drain : List Seg → Rat → List Seg × Rat × Rat
  | [], _ => ([], 0, 0)
  | s :: r, v =>
    if v ≤ 0 then (s :: r, 0, 0)
    else if s.1 ≤ v then
      let res := drain r (v - s.1)
      (res.1, s.1 + res.2.1, s.1 * s.2 + res.2.2)
    else ((s.1 - v, s.2) :: r, v, v * s.2)

/-- Volume is conserved: drained + left = before. -/
theorem drain_vol (l : List Seg) (v : Rat) :
    (drain l v).2.1 + vol (drain l v).1 = vol l := by
  induction l generalizing v with
  | nil => simp [drain, vol]; grind
  | cons s r ih =>
    unfold drain
    by_cases h0 : v ≤ 0
    · simp [h0, vol]; grind
    · by_cases h1 : s.1 ≤ v
      · simp [h0, h1, vol]; have := ih (v - s.1); grind
      · simp [h0, h1, vol]; grind

/-- Mass is conserved: drained + left = before. -/
theorem drain_mass (l : List Seg) (v : Rat) :
    (drain l v).2.2 + mass (drain l v).1 = mass l := by
  induction l generalizing v with
  | nil => simp [drain, mass]; grind
  | cons s r ih =>
    unfold drain
    by_cases h0 : v ≤ 0
    · simp [h0, mass]; grind
    · by_cases h1 : s.1 ≤ v
      · simp [h0, h1, mass]; have := ih (v - s.1); grind
      · simp [h0, h1, mass]; grind

/-- If the link holds at least v, exactly v is delivered. -/
theorem drain_exact (l : List Seg) (v : Rat) (hv : 0 ≤ v) (henough : v ≤ vol l) :
    (drain l v).2.1 = v := by
  induction l generalizing v with
  | nil => simp [vol] at henough; simp [drain]; grind
  | cons s r ih =>
    unfold drain
    by_cases h0 : v ≤ 0
    · simp [h0]; grind
    · by_cases h1 : s.1 ≤ v
      · simp [h0, h1]
        have := ih (v - s.1) (by grind) (by simp [vol] at henough; grind)
        grind
      · simp [h0, h1]

/-- Topological processing pushes v into the upstream end before the
    downstream node drains v, so a link's stored volume is unchanged even when
    v exceeds the pipe volume. -/
theorem push_then_drain_keeps_volume (l : List Seg) (v c : Rat) (hv : 0 ≤ v) (hl : 0 ≤ vol l) :
    vol (drain (l ++ [(v, c)]) v).1 = vol l := by
  have hvol : ∀ m : List Seg, vol (m ++ [(v, c)]) = vol m + v := by
    intro m; induction m with
    | nil => simp [vol]; grind
    | cons s r ih => simp [vol, ih]; grind
  have e1 := drain_vol (l ++ [(v, c)]) v
  have e2 := drain_exact (l ++ [(v, c)]) v hv (by rw [hvol]; grind)
  rw [hvol] at e1; grind

/-- evalnodeoutflow merge: mass conserved. -/
theorem merge_mass (cs vs c v : Rat) (hpos : 0 < vs + v) :
    (cs * vs + c * v) / (vs + v) * (vs + v) = cs * vs + c * v := by
  have : vs + v ≠ 0 := by grind
  grind

/-- evalnodeoutflow merge: the merged concentration lies between the two, so
    it moves each by less than Ctol (the price of fewer segments). -/
theorem merge_within_ctol (cs vs c v Ctol : Rat) (hvs : 0 ≤ vs) (hv : 0 ≤ v)
    (hpos : 0 < vs + v) (hclose : cs - c < Ctol ∧ c - cs < Ctol) :
    let cm := (cs * vs + c * v) / (vs + v)
    (cm - cs < Ctol ∧ cs - cm < Ctol) ∧ (cm - c < Ctol ∧ c - cm < Ctol) := by
  intro cm
  have hi := one_div_pos' hpos
  have e1 : cm - cs = (c - cs) * v * (1 / (vs + v)) := by
    show (cs * vs + c * v) / (vs + v) - cs = _
    have : vs + v ≠ 0 := by grind
    grind
  have e2 : cm - c = (cs - c) * vs * (1 / (vs + v)) := by
    show (cs * vs + c * v) / (vs + v) - c = _
    have : vs + v ≠ 0 := by grind
    grind
  -- weights v/(vs+v) and vs/(vs+v) are in [0, 1]
  have w1 : v * (1 / (vs + v)) ≤ 1 := by
    have : v * (1 / (vs + v)) = 1 - vs * (1 / (vs + v)) := by
      have : vs + v ≠ 0 := by grind
      grind
    have := mul_nonneg' hvs (Rat.le_of_lt hi); grind
  have w2 : vs * (1 / (vs + v)) ≤ 1 := by
    have : vs * (1 / (vs + v)) = 1 - v * (1 / (vs + v)) := by
      have : vs + v ≠ 0 := by grind
      grind
    have := mul_nonneg' hv (Rat.le_of_lt hi); grind
  have n1 := mul_nonneg' hv (Rat.le_of_lt hi)
  have n2 := mul_nonneg' hvs (Rat.le_of_lt hi)
  -- |x·w| ≤ |x| for w ∈ [0,1]
  have bound : ∀ x w : Rat, 0 ≤ w → w ≤ 1 → x - 0 < Ctol → -x < Ctol → x * w < Ctol ∧ -(x * w) < Ctol := by
    intro x w hw0 hw1 hx1 hx2
    have hC : 0 < Ctol := by grind
    rcases (show 0 ≤ x ∨ x < 0 by grind) with hx | hx
    · have := mul_le_mul_left' hw1 hx
      have := mul_nonneg' hx hw0; constructor <;> grind
    · have hnx : 0 ≤ -x := by grind
      have := mul_le_mul_left' hw1 hnx
      have := mul_nonneg' hnx hw0; constructor <;> grind
  have b1 := bound (c - cs) (v * (1 / (vs + v))) n1 w1 (by grind) (by grind)
  have b2 := bound (cs - c) (vs * (1 / (vs + v))) n2 w2 (by grind) (by grind)
  have r1 : (c - cs) * v * (1 / (vs + v)) = (c - cs) * (v * (1 / (vs + v))) := by grind
  have r2 : (cs - c) * vs * (1 / (vs + v)) = (cs - c) * (vs * (1 / (vs + v))) := by grind
  constructor <;> constructor <;> grind

/-- Junction mixing (two inflows, no source): c = (v1·c1 + v2·c2)/(v1 + v2)
    never exceeds the larger inflow concentration. -/
theorem junction_no_overshoot (v1 c1 v2 c2 cmax : Rat) (h1 : 0 ≤ v1) (h2 : 0 ≤ v2)
    (hpos : 0 < v1 + v2) (hc1 : c1 ≤ cmax) (hc2 : c2 ≤ cmax) :
    (v1 * c1 + v2 * c2) / (v1 + v2) ≤ cmax := by
  have hi := one_div_pos' hpos
  have e : cmax - (v1 * c1 + v2 * c2) / (v1 + v2)
      = (v1 * (cmax - c1) + v2 * (cmax - c2)) * (1 / (v1 + v2)) := by
    have : v1 + v2 ≠ 0 := by grind
    grind
  have a := mul_nonneg' h1 (show 0 ≤ cmax - c1 by grind)
  have b := mul_nonneg' h2 (show 0 ≤ cmax - c2 by grind)
  have := mul_nonneg' (show 0 ≤ v1 * (cmax - c1) + v2 * (cmax - c2) by grind) (Rat.le_of_lt hi)
  grind

end Epanet23.Transport
