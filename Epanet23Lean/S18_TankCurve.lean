/-
  Stage 18 — Tank volume curves, EPANET 2.3 `hydraul.c` tankvolume /
  tankgrade and `project.c` interp.

  tankvolume interpolates volume from depth on the curve (X = depth,
  Y = volume); tankgrade inverts it by calling the same interp with the
  columns swapped:
      v = interp(curve->Npts, curve->X, curve->Y, y) ...   // tankvolume
      y = interp(curve->Npts, curve->Y, curve->X, v ...);  // tankgrade
  interp, as the code stands:
      if (xx <= x[0]) return (y[0]);
      for (k = 1; k <= m; k++)
          if (x[k] >= xx) { ...; return (y[k] - (x[k] - xx) * dy / dx); }
      return (y[m]);

  Results: when depth and volume both strictly increase along the curve,
  tankgrade(tankvolume(h)) = h for every depth on the curve, so tank levels
  and volumes stay in step. v2.3.5 checks only that depth increases
  (error 230), so a curve whose volume falls somewhere is accepted and
  breaks the round trip (worked case below: depth 3 → volume 150 → depth
  1.5). The dev branch adds validtankcurve (Nathan Suttie, 0ff929c, PR #941
  for issue #883, unreleased), which requires exactly the hypothesis used
  here.
-/
import Epanet23Lean.Basic

namespace Epanet23.TankCurve

abbrev Pt := Rat × Rat

/-- interp's loop from the bracket's left point p0 onwards
    (the dx < TINY branch cannot occur on a strictly increasing curve). -/
def walk (p0 : Pt) : List Pt → Rat → Rat
  | [], _ => p0.2
  | p1 :: ps, xx =>
    if p1.1 ≥ xx then p1.2 - (p1.1 - xx) * (p1.2 - p0.2) / (p1.1 - p0.1)
    else walk p1 ps xx

/-- interp(n, x, y, xx) on the points p0 :: ps. -/
def interp (p0 : Pt) (ps : List Pt) (xx : Rat) : Rat :=
  if xx ≤ p0.1 then p0.2 else walk p0 ps xx

def swap (p : Pt) : Pt := (p.2, p.1)

/-- Both coordinates strictly increase along the curve (validtankcurve). -/
def Inc : Pt → List Pt → Prop
  | _, [] => True
  | p, q :: qs => p.1 < q.1 ∧ p.2 < q.2 ∧ Inc q qs

def lastX : Pt → List Pt → Rat
  | p, [] => p.1
  | _, q :: qs => lastX q qs

/-- On a segment, the interpolated value lies strictly above the left end. -/
theorem seg_gt (p0 p1 : Pt) (h : Rat) (hx : p0.1 < p1.1) (hy : p0.2 < p1.2)
    (h0 : p0.1 < h) (h1 : h ≤ p1.1) :
    p0.2 < p1.2 - (p1.1 - h) * (p1.2 - p0.2) / (p1.1 - p0.1) ∧
    p1.2 - (p1.1 - h) * (p1.2 - p0.2) / (p1.1 - p0.1) ≤ p1.2 := by
  have hd : 0 < p1.1 - p0.1 := by grind
  have hi := one_div_pos' hd
  have e : p1.2 - (p1.1 - h) * (p1.2 - p0.2) / (p1.1 - p0.1)
      = p0.2 + (h - p0.1) * (p1.2 - p0.2) * (1 / (p1.1 - p0.1)) := by
    have : p1.1 - p0.1 ≠ 0 := by grind
    grind
  have e2 : p1.2 - (p1.2 - (p1.1 - h) * (p1.2 - p0.2) / (p1.1 - p0.1))
      = (p1.1 - h) * (p1.2 - p0.2) * (1 / (p1.1 - p0.1)) := by
    have : p1.1 - p0.1 ≠ 0 := by grind
    grind
  have a := mul_pos' (mul_pos' (show 0 < h - p0.1 by grind) (show 0 < p1.2 - p0.2 by grind)) hi
  have b := mul_nonneg' (mul_nonneg' (show 0 ≤ p1.1 - h by grind) (show 0 ≤ p1.2 - p0.2 by grind)) (Rat.le_of_lt hi)
  constructor <;> grind

/-- Past the left end, the walk returns a volume strictly above that end's. -/
theorem walk_gt (p0 : Pt) (ps : List Pt) (h : Rat) (hinc : Inc p0 ps)
    (h0 : p0.1 < h) (hl : h ≤ lastX p0 ps) : p0.2 < walk p0 ps h := by
  induction ps generalizing p0 with
  | nil => simp [lastX] at hl; grind
  | cons p1 ps ih =>
    obtain ⟨hx, hy, hrest⟩ := hinc
    simp only [walk]
    by_cases hb : p1.1 ≥ h
    · rw [ite_pos' hb]; exact (seg_gt p0 p1 h hx hy h0 hb).1
    · rw [ite_neg' hb]
      have := ih p1 hrest (by grind) (by simpa [lastX] using hl)
      grind

/-- The walk on the swapped curve undoes the walk on the curve. -/
theorem walk_roundtrip (p0 : Pt) (ps : List Pt) (h : Rat) (hinc : Inc p0 ps)
    (h0 : p0.1 < h) (hl : h ≤ lastX p0 ps) :
    walk (swap p0) (ps.map swap) (walk p0 ps h) = h := by
  induction ps generalizing p0 with
  | nil => simp [lastX] at hl; grind
  | cons p1 ps ih =>
    obtain ⟨hx, hy, hrest⟩ := hinc
    simp only [walk, List.map, swap]
    by_cases hb : p1.1 ≥ h
    · rw [ite_pos' hb]
      have s := seg_gt p0 p1 h hx hy h0 hb
      rw [ite_pos' s.2]
      have : p1.1 - p0.1 ≠ 0 := by grind
      have : p1.2 - p0.2 ≠ 0 := by grind
      grind
    · rw [ite_neg' hb]
      have g := walk_gt p1 ps h hrest (by grind) (by simpa [lastX] using hl)
      rw [ite_neg' (by grind)]
      exact ih p1 hrest (by grind) (by simpa [lastX] using hl)

/-- **Round trip.** On a curve with depth and volume both strictly
    increasing, tankgrade(tankvolume(h)) = h for every depth h on the curve. -/
theorem tank_roundtrip (p0 : Pt) (ps : List Pt) (h : Rat) (hinc : Inc p0 ps)
    (h0 : p0.1 ≤ h) (hl : h ≤ lastX p0 ps) :
    interp (swap p0) (ps.map swap) (interp p0 ps h) = h := by
  unfold interp
  rcases (show h = p0.1 ∨ p0.1 < h by grind) with he | hgt
  · subst he; simp [swap]
  · have g := walk_gt p0 ps h hinc hgt hl
    have e1 : (if h ≤ p0.1 then p0.2 else walk p0 ps h) = walk p0 ps h := ite_neg' (by grind)
    rw [e1]
    have hn : ¬ (walk p0 ps h ≤ (swap p0).1) := by
      show ¬ (walk p0 ps h ≤ p0.2); grind
    rw [ite_neg' hn]
    exact walk_roundtrip p0 ps h hinc hgt hl

/-- **What breaks without the dev-branch check.** A curve accepted by
    v2.3.5 whose volume falls between depth 2 and 4: depth 3 gives volume
    150, and tankgrade turns 150 back into depth 1.5. -/
example :
    interp (0, 0) [(2, 200), (4, 100), (6, 300)] 3 = 150 ∧
    interp (swap (0, 0)) ([(2, 200), (4, 100), (6, 300)].map swap) 150 = 3/2 := by
  simp only [interp, walk, swap, List.map]
  constructor <;> grind

end Epanet23.TankCurve
