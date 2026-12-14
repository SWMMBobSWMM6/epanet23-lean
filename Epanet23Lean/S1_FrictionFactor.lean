/-
  Stage 1 — Darcy-Weisbach friction factor, EPANET 2.3 `hydcoeffs.c`

  Source (OpenWaterAnalytics/EPANET tag v2.3, hydcoeffs.c, frictionFactor, lines 737-784):

      double w = q / s;        // Re*Pi/4
      if ( w >= A1 ) {                       // Re >= 4000: Swamee-Jain
          y1 = A8 / pow(w, 0.9);
          y2 = e / 3.7 + y1;
          y3 = A9 * log(y2);
          f = 1.0 / (y3*y3);
          *dfdq = 1.8 * f * y1 * A9 / y2 / y3 / q;
      } else {                               // 2000 < Re < 4000: Dunlop cubic
          y2 = e / 3.7 + AB;
          y3 = A9 * log(y2);
          fa = 1.0 / (y3*y3);
          fb = (2.0 + AC / (y2*y3)) * fa;
          r = w / A2;
          x1 = 7.0 * fa - fb;
          x2 = 0.128 - 17.0 * fa + 2.5 * fb;
          x3 = -0.128 + 13.0 * fa - (fb + fb);
          x4 = 0.032 - 3.0 * fa + 0.5 *fb;
          f = x1 + r * (x2 + r * (x3 + r * x4));
          *dfdq = (x2 + r * (2.0 * x3 + r * 3.0 * x4)) / s / A2;
      }

  and DWpipecoeff (lines 714-729): laminar Hagen-Poiseuille when q <= A2*s (Re <= 2000),
      hgrad = 2.0 * r1 * q + dfdq * r * q * q      (r1 = f*r + ml)
  otherwise.

  Variable r = w / A2 = Re / 2000, so the transition zone is 1 ≤ r ≤ 2.
  Transcendental pieces (log, pow) are kept abstract: fa, fb, y1, y2, y3 are
  symbols, tied together only by the relations the C code writes down.
-/
import Epanet23Lean.Basic

namespace Epanet23.FrictionFactor

/-- Dunlop coefficients exactly as in the C code (0.128 = 16/125, 0.032 = 4/125). -/
def x1 (fa fb : Rat) : Rat := 7 * fa - fb
def x2 (fa fb : Rat) : Rat := 16/125 - 17 * fa + 5/2 * fb
def x3 (fa fb : Rat) : Rat := -16/125 + 13 * fa - (fb + fb)
def x4 (fa fb : Rat) : Rat := 4/125 - 3 * fa + 1/2 * fb

/-- f in the transition zone, Horner form as written in C. -/
def dunlop (fa fb r : Rat) : Rat :=
  x1 fa fb + r * (x2 fa fb + r * (x3 fa fb + r * x4 fa fb))

/-- df/dr in the transition zone: the C expression `(x2 + r*(2*x3 + r*3*x4))`
    (the C code then divides by s*A2 to turn d/dr into d/dq). -/
def dunlopSlope (fa fb r : Rat) : Rat :=
  x2 fa fb + r * (2 * x3 fa fb + r * 3 * x4 fa fb)

/-- The C slope expression really is the derivative of the C cubic
    (power-basis coefficients compared term by term). -/
theorem dunlopSlope_is_derivative (fa fb r : Rat) :
    dunlop fa fb r = x1 fa fb + x2 fa fb * r + x3 fa fb * r^2 + x4 fa fb * r^3 ∧
    dunlopSlope fa fb r = x2 fa fb + 2 * x3 fa fb * r + 3 * x4 fa fb * r^2 := by
  unfold dunlop dunlopSlope; constructor <;> grind

/-! ### The Re = 2000 joint (r = 1): Dunlop meets Hagen-Poiseuille

Laminar friction factor f = 64/Re = 64/(2000 r) = (4/125)/r, slope -(4/125)/r².
At r = 1 that is f = 0.032, slope = -0.032. -/

theorem dunlop_at_Re2000_value (fa fb : Rat) : dunlop fa fb 1 = 4/125 := by
  unfold dunlop x1 x2 x3 x4; grind

theorem dunlop_at_Re2000_slope (fa fb : Rat) : dunlopSlope fa fb 1 = -(4/125) := by
  unfold dunlopSlope x2 x3 x4; grind

/-- Laminar f = 64/Re written in r: f·r = 4/125, and its slope at r = 1 is -4/125.
    Both joint conditions hold for every pipe, whatever its roughness. -/
theorem laminar_matches_at_Re2000 (fa fb : Rat) :
    dunlop fa fb 1 * 1 = 4/125 ∧ dunlopSlope fa fb 1 = -(4/125) * 1 / (1 * 1) := by
  constructor
  · have := dunlop_at_Re2000_value fa fb; grind
  · have := dunlop_at_Re2000_slope fa fb; grind

/-! ### The Re = 4000 joint (r = 2): Dunlop meets Swamee-Jain -/

theorem dunlop_at_Re4000_value (fa fb : Rat) : dunlop fa fb 2 = fa := by
  unfold dunlop x1 x2 x3 x4; grind

theorem dunlop_at_Re4000_slope (fa fb : Rat) :
    dunlopSlope fa fb 2 = -fa + fb / 2 := by
  unfold dunlopSlope x2 x3 x4; grind

/-- Swamee-Jain derivative, chain rule done symbolically.
    f = 1/y3², y3 = A9·ln y2, y2 = e/3.7 + y1, y1 = A8·w^(-0.9).
    Given dy1/dq = -0.9·y1/q and d(ln y2)/dy2 = 1/y2 (supplied as hypotheses,
    since ln and pow are not in core Lean), df/dq equals the C expression
    1.8·f·y1·A9/y2/y3/q. -/
theorem swameeJain_dfdq_is_chain_rule
    (A9 y1 y2 y3 q f dy1 dlny2 dy3 df : Rat)
    (hq : q ≠ 0) (hy2 : y2 ≠ 0) (hy3 : y3 ≠ 0)
    (hf : f = 1 / (y3 * y3))
    (hdy1 : dy1 = -(9/10) * y1 / q)          -- d/dq of A8·(q/s)^(-0.9)
    (hdln : dlny2 = dy1 / y2)                  -- d/dq ln(e/3.7 + y1)
    (hdy3 : dy3 = A9 * dlny2)
    (hdf : df = -2 / (y3 * y3 * y3) * dy3) :   -- d/dq y3^(-2)
    df = 18/10 * f * y1 * A9 / y2 / y3 / q := by
  subst hf hdy1 hdln hdy3 hdf
  grind

/-- At Re = 4000 the Swamee-Jain slope (written in r, i.e. dfdq·q/r with r = 2)
    equals the Dunlop slope, provided the code's constants satisfy
    AC = 1.8·A9·AB (the source comment: AC = AA·AB, AA = -2·0.9·2/ln10 = 1.8·A9)
    and y1(w = A1) = AB (AB = 5.74/4000^0.9 = A8/A1^0.9).
    Those two constant relations are checked to double precision in the
    numeric cross-check (crosscheck/constants.py): errors 0 and 8.7e-19. -/
theorem slopes_match_at_Re4000
    (A9 AB AC y2 y3 fa fb : Rat)
    (hy2 : y2 ≠ 0) (hy3 : y3 ≠ 0)
    (hfb : fb = (2 + AC / (y2 * y3)) * fa)
    (hAC : AC = 18/10 * A9 * AB) :
    -- Swamee-Jain dfdq·(q/r) at r = 2, with y1 = AB and f = fa:
    dunlopSlope fa fb 2 = (18/10 * fa * AB * A9 / y2 / y3) / 2 := by
  rw [dunlop_at_Re4000_slope]
  subst hfb hAC
  grind

/-! ### The transition-zone gradient is positive

DWpipecoeff uses hgrad = 2·r1·q + dfdq·R·q², r1 = f·R + ml. With q = r·s·A2 and
dfdq = slope/(s·A2), the friction part is R·q·(2f + r·f'(r)). So the GGA matrix
entry 1/hgrad is finite and positive exactly when G(r) = 2f(r) + r·f'(r) > 0.

G is a cubic in r. Writing r = 1 + t, t ∈ [0,1], its Bernstein coefficients are
  4/125,  8fa/3 - fb/3 - 8/375,  23fa/3 - 5fb/6 - 32/375,  fb
which are all positive when fa ≥ 1/25 and 0 ≤ fb ≤ 2fa. -/

def G (fa fb r : Rat) : Rat := 2 * dunlop fa fb r + r * dunlopSlope fa fb r

/-- The Bernstein decomposition (a polynomial identity). -/
theorem G_bernstein (fa fb t : Rat) :
    G fa fb (1 + t) =
        (4/125)                          * ((1 - t) * (1 - t) * (1 - t))
      + 3 * (8*fa/3 - fb/3 - 8/375)      * (t * (1 - t) * (1 - t))
      + 3 * (23*fa/3 - 5*fb/6 - 32/375)  * (t * t * (1 - t))
      + fb                               * (t * t * t) := by
  unfold G dunlop dunlopSlope x1 x2 x3 x4; grind

/-- Positivity of the Darcy-Weisbach transition-zone gradient factor for every
    Reynolds number 2000 ≤ Re ≤ 4000, under two physical bounds:
      fa ≥ 1/25   (Swamee-Jain f at Re 4000 is ≥ 0.0405 for any roughness ≥ 0),
      0 < fb ≤ 2fa (AC < 0 and y2·y3 > 0 give fb ≤ 2fa; fb > 0 holds for
                    every relative roughness up to 3 — see crosscheck). -/
theorem G_pos (fa fb t : Rat) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hfa : 1/25 ≤ fa) (hfb0 : 0 < fb) (hfb2 : fb ≤ 2 * fa) :
    0 < G fa fb (1 + t) := by
  rw [G_bernstein]
  have hs : 0 ≤ 1 - t := by grind
  have b0 : 0 ≤ (1 - t) * (1 - t) * (1 - t) := mul_nonneg' (mul_nonneg' hs hs) hs
  have b1 : 0 ≤ t * (1 - t) * (1 - t) := mul_nonneg' (mul_nonneg' ht0 hs) hs
  have b2 : 0 ≤ t * t * (1 - t) := mul_nonneg' (mul_nonneg' ht0 ht0) hs
  have b3 : 0 ≤ t * t * t := mul_nonneg' (mul_nonneg' ht0 ht0) ht0
  have c1 : 0 < 3 * (8*fa/3 - fb/3 - 8/375) := by grind
  have c2 : 0 < 3 * (23*fa/3 - 5*fb/6 - 32/375) := by grind
  have p1 := mul_nonneg' (Rat.le_of_lt c1) b1
  have p2 := mul_nonneg' (Rat.le_of_lt c2) b2
  have p3 := mul_nonneg' (Rat.le_of_lt hfb0) b3
  -- the four Bernstein basis terms sum to 1, so at least one is positive;
  -- simplest: the first two dominate near t=0, the last two near t=1.
  rcases (show t ≤ 1/2 ∨ 1/2 < t by grind) with h | h
  · have hs2 : 1/2 ≤ 1 - t := by grind
    have hp : 0 < (1 - t) * (1 - t) * (1 - t) := by
      have : 0 < 1 - t := by grind
      exact mul_pos' (mul_pos' this this) this
    have := mul_pos' (show (0:Rat) < 4/125 by grind) hp
    grind
  · have htp : 0 < t := by grind
    rcases (show t < 1 ∨ t = 1 by grind) with h1 | h1
    · have : 0 < 1 - t := by grind
      have hp : 0 < t * t * (1 - t) := mul_pos' (mul_pos' htp htp) this
      have := mul_pos' c2 hp
      grind
    · subst h1
      -- at Re = 4000 every basis term but t³ vanishes: G = fb > 0
      grind

/-- The quantity DWpipecoeff actually stores: hgrad = 2·r1·q + dfdq·R·q².
    With q = r·s·A2 > 0, dfdq = slope/(s·A2), R > 0, ml ≥ 0, it equals
    R·q·G + 2·ml·q, so it is positive in the whole transition zone. -/
theorem DW_transition_hgrad_pos (fa fb t R ml s A2 : Rat)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hfa : 1/25 ≤ fa) (hfb0 : 0 < fb) (hfb2 : fb ≤ 2 * fa)
    (hR : 0 < R) (hml : 0 ≤ ml) (hs : 0 < s) (hA2 : 0 < A2) :
    let r := 1 + t
    let q := r * s * A2
    let f := dunlop fa fb r
    let dfdq := dunlopSlope fa fb r / s / A2
    let r1 := f * R + ml
    0 < 2 * r1 * q + dfdq * R * q * q := by
  intro r q f dfdq r1
  have hG := G_pos fa fb t ht0 ht1 hfa hfb0 hfb2
  have hr : 0 < r := by show 0 < 1 + t; grind
  have hq : 0 < q := mul_pos' (mul_pos' hr hs) hA2
  have hsA : s * A2 ≠ 0 := by have := mul_pos' hs hA2; grind
  have key : 2 * r1 * q + dfdq * R * q * q = R * q * G fa fb r + 2 * ml * q := by
    show 2 * (dunlop fa fb r * R + ml) * (r * s * A2)
        + dunlopSlope fa fb r / s / A2 * R * (r * s * A2) * (r * s * A2)
        = R * (r * s * A2) * G fa fb r + 2 * ml * (r * s * A2)
    unfold G
    have hs0 : s ≠ 0 := by grind
    have hA0 : A2 ≠ 0 := by grind
    grind
  rw [key]
  have h1 : 0 < R * q * G fa fb r := mul_pos' (mul_pos' hR hq) hG
  have h2 : 0 ≤ 2 * ml * q := mul_nonneg' (mul_nonneg' (by grind) hml) (Rat.le_of_lt hq)
  grind

/-! ### Laminar branch is the same law (Hagen-Poiseuille = 64/Re)

DWpipecoeff laminar: hloss = q·16π·s·R (no minor loss). Friction form:
hloss = f·R·q² with f = 64/Re, Re = 4w/π = 4q/(π s). Then f·R·q² = 16π s R q.
`piv` stands for π (any nonzero value). -/
theorem laminar_is_64_over_Re (piv s R q : Rat) (hp : piv ≠ 0) (hs : s ≠ 0) (hq : q ≠ 0) :
    let Re := 4 * q / (piv * s)
    (64 / Re) * R * q * q = q * (16 * piv * s * R) := by
  intro Re
  show 64 / (4 * q / (piv * s)) * R * q * q = q * (16 * piv * s * R)
  grind

end Epanet23.FrictionFactor
