/-
  Stage 10 — Custom (multi-point) pump curves, EPANET 2.3
  validate.c customcurvepump, hydcoeffs.c curvecoeff and pumpcoeff (CUSTOM).

  Every curve's x values are checked strictly increasing (validate.c, error
  230). A pump curve's heads are checked strictly decreasing (error 227):
      if (curve->Y[m] >= curve->Y[m - 1]) { ... return 227; }
  curvecoeff picks the segment bracketing q/setting (end segments are used
  to extrapolate) and returns its slope r and intercept h0:
      *r = (y[k2] - y[k1]) / (x[k2] - x[k1]);
      *h0 = y[k1] - (*r)*x[k1];
  pumpcoeff turns gain into loss and applies the speed setting s:
      pump->H0 = -h0;  pump->R = -r;
      hgrad = pump->R * setting;
      hloss = pump->H0 * SQR(setting) + hgrad * hyd->LinkFlow[k];

  Results: the segment lines agree at every shared knot (no step), each has a
  negative slope, the speed adjustment is exactly the affinity law
  H_s(q) = s²·H(q/s), and the head loss strictly increases with flow, across
  knots too. So custom pumps, unlike stock power-function pumps (Stage 2),
  satisfy the hypothesis of the uniqueness theorem (Stage 4).
-/
import Epanet23Lean.Basic

namespace Epanet23.PumpCurve

/-- Head on the line through (x1, y1), (x2, y2): h0 + r·q as curvecoeff builds it. -/
def segHead (x1 y1 x2 y2 q : Rat) : Rat :=
  let r := (y2 - y1) / (x2 - x1)
  (y1 - r * x1) + r * q

theorem segHead_at_ends (x1 y1 x2 y2 : Rat) (hx : x1 < x2) :
    segHead x1 y1 x2 y2 x1 = y1 ∧ segHead x1 y1 x2 y2 x2 = y2 := by
  unfold segHead
  have : x2 - x1 ≠ 0 := by grind
  constructor <;> grind

/-- Two neighbouring segments give the same head at their shared knot, so
    the piecewise curve has no step wherever the lookup switches segments. -/
theorem knots_agree (x0 y0 x1 y1 x2 y2 : Rat) (h01 : x0 < x1) (h12 : x1 < x2) :
    segHead x0 y0 x1 y1 x1 = segHead x1 y1 x2 y2 x1 := by
  rw [(segHead_at_ends x0 y0 x1 y1 h01).2, (segHead_at_ends x1 y1 x2 y2 h12).1]

/-- A validated segment (x1 < x2, y2 < y1) has strictly falling head,
    including when extrapolated beyond its ends. -/
theorem seg_strictly_falling (x1 y1 x2 y2 a b : Rat) (hx : x1 < x2) (hy : y2 < y1)
    (hab : a < b) : segHead x1 y1 x2 y2 b < segHead x1 y1 x2 y2 a := by
  unfold segHead
  have hd : 0 < x2 - x1 := by grind
  have hn : 0 < y1 - y2 := by grind
  -- r = -(y1 - y2)/(x2 - x1) < 0
  have key : (y1 - (y2 - y1) / (x2 - x1) * x1 + (y2 - y1) / (x2 - x1) * a)
           - (y1 - (y2 - y1) / (x2 - x1) * x1 + (y2 - y1) / (x2 - x1) * b)
           = (y1 - y2) * (b - a) * (1 / (x2 - x1)) := by
    have : x2 - x1 ≠ 0 := by grind
    grind
  have := mul_pos' (mul_pos' hn (show 0 < b - a by grind)) (one_div_pos' hd)
  grind

/-- Across a knot: a flow on the left segment has more head than a flow on
    the right segment. With knots_agree and seg_strictly_falling this chains
    segment by segment to the whole curve. -/
theorem falling_across_knot (x0 y0 x1 y1 x2 y2 a b : Rat)
    (h01 : x0 < x1) (h12 : x1 < x2) (hy01 : y1 < y0) (hy12 : y2 < y1)
    (ha : a ≤ x1) (hb : x1 ≤ b) (hab : a < b) :
    segHead x1 y1 x2 y2 b < segHead x0 y0 x1 y1 a := by
  have k := knots_agree x0 y0 x1 y1 x2 y2 h01 h12
  rcases (show a < x1 ∨ a = x1 by grind) with h | h
  · have e1 := seg_strictly_falling x0 y0 x1 y1 a x1 h01 hy01 h
    rcases (show x1 < b ∨ x1 = b by grind) with g | g
    · have e2 := seg_strictly_falling x1 y1 x2 y2 x1 b h12 hy12 g; grind
    · subst g; grind
  · have e2 := seg_strictly_falling x1 y1 x2 y2 x1 b h12 hy12 (by grind)
    rw [h]; grind

/-- pumpcoeff's speed-adjusted head loss is the affinity law:
    H0·s² + R·s·q = −s²·(curve head at q/s). -/
theorem speed_is_affinity_law (h0 r s q : Rat) (hs : s ≠ 0) :
    (-h0) * (s * s) + ((-r) * s) * q = -((s * s) * (h0 + r * (q / s))) := by
  grind

/-- Speed-adjusted head loss strictly increases with flow for s > 0. -/
theorem speed_loss_increasing (h0 r s a b : Rat) (hr : r < 0) (hs : 0 < s) (hab : a < b) :
    (-h0) * (s * s) + ((-r) * s) * a < (-h0) * (s * s) + ((-r) * s) * b := by
  have hRs : 0 < (-r) * s := mul_pos' (by grind) hs
  have := mul_lt_mul_right' hab hRs
  grind

end Epanet23.PumpCurve
