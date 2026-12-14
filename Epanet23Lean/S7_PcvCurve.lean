/-
  Stage 7 — Positional control valve curve (PCV), EPANET 2.3 `hydcoeffs.c`

  pcvlosscoeff, v2.3 lines 205-213 (unchanged through v2.3.5):

      // s lies below first point of curve
      if (s < x[0])
          kvr = s / x[0] * y[0];
      // s lies above last point of curve
      else if (s > x[npts-1])
      {
          k2 = npts - 1;
          kvr = (s - x[k2]) / (1. -  x[k2]) * (1. - y[k2]) + y[k2];
      }

  x is % open and y is Kv/Kvo in %, with kvr divided by 100 only afterwards
  (line 230). The extrapolation is meant to run straight from the last curve
  point (x, y) to fully open (100 %, 100 %); it still aims at (1, 1), the
  fully-open point from when curves were fractions. At s >= 100 the function
  returns the fully open Km directly (line 189), so the valve jumps there.

  The EPANET dev branch (commit 8040ec6, Lew Rossman, 4 Oct 2026, "Code Review
  SIM Fixes") replaces 1. with 100.; the epanet-js Claude code review lists it as
  SIM-13. Not yet in a release. This stage proves the defect and the repair.
-/
import Epanet23Lean.Basic

namespace Epanet23.PcvCurve

/-- Stock v2.3–v2.3.5 extrapolation beyond the last curve point (x, y). -/
def stockExtrap (x y s : Rat) : Rat := (s - x) / (1 - x) * (1 - y) + y

/-- dev-branch repair: the line from (x, y) to (100, 100). -/
def fixedExtrap (x y s : Rat) : Rat := (s - x) / (100 - x) * (100 - y) + y

/-- Both versions start at the last curve point. -/
theorem both_start_at_last_point (x y : Rat) :
    stockExtrap x y x = y ∧ fixedExtrap x y x = y := by
  unfold stockExtrap fixedExtrap; constructor <;> grind

/-- The repair ends at fully open: kvr = 100 % at s = 100 %, which meets the
    `if (s >= 100.0) return kmo;` branch with no step. -/
theorem fixed_meets_fully_open (x y : Rat) (hx : x ≠ 100) :
    fixedExtrap x y 100 = 100 := by
  unfold fixedExtrap
  have : (100:Rat) - x ≠ 0 := by grind
  grind

/-- **Defect.** The stock line arrives at s = 100 short of 100 % by
    99·(x − y)/(x − 1) percentage points, so Kv/Kvo steps up at s = 100 %
    (zero only for a curve that ends on the diagonal, y = x). -/
theorem stock_gap_at_fully_open (x y : Rat) (hx : x ≠ 1) :
    100 - stockExtrap x y 100 = 99 * (x - y) / (x - 1) := by
  unfold stockExtrap
  have : (1:Rat) - x ≠ 0 := by grind
  have : x - 1 ≠ 0 := by grind
  grind

/-- For the usual valve curve (last point below the diagonal, y < x, with
    1 < x < 100), every setting between the last point and fully open gets a
    smaller Kv/Kvo from the stock code than from the intended line, so the
    valve is modelled more closed and its head loss too high
    (km = Kmo / kvr²). -/
theorem stock_below_fixed (x y s : Rat)
    (hx1 : 1 < x) (hx2 : x < 100) (hyx : y < x) (hs1 : x < s) :
    stockExtrap x y s < fixedExtrap x y s := by
  have key : fixedExtrap x y s - stockExtrap x y s
      = (s - x) * (99 * (x - y)) * (1 / ((100 - x) * (x - 1))) := by
    unfold stockExtrap fixedExtrap
    have : (1:Rat) - x ≠ 0 := by grind
    have : (100:Rat) - x ≠ 0 := by grind
    have : x - 1 ≠ 0 := by grind
    grind
  have a : 0 < s - x := by grind
  have b : 0 < 99 * (x - y) := by grind
  have c : 0 < 1 / ((100 - x) * (x - 1)) :=
    one_div_pos' (mul_pos' (by grind) (by grind))
  have := mul_pos' (mul_pos' a b) c
  grind

/-- Worked case from the review (SIM-13, valve V1): curve ends at (80, 50),
    setting 90 %. Intended Kv/Kvo is 75 %; the stock code gives 50 + 30·10/79. -/
example : fixedExtrap 80 50 90 = 75 := by unfold fixedExtrap; grind
example : stockExtrap 80 50 90 = 50 + 490 / 79 := by unfold stockExtrap; grind

/-- Loss coefficient km = Kmo/kvr² (line 235) falls as kvr rises, so the
    stock under-estimate of kvr is an over-estimate of head loss. -/
theorem km_decreasing (kmo k1 k2 : Rat) (hkmo : 0 < kmo) (h1 : 0 < k1) (h12 : k1 < k2) :
    kmo / (k2 * k2) < kmo / (k1 * k1) := by
  have h2 : 0 < k2 := by grind
  have p1 : k1 * k1 < k2 * k2 := by
    have e1 : k1 * k1 < k2 * k1 := mul_lt_mul_right' h12 h1
    have e2 : k2 * k1 < k2 * k2 := by have := mul_lt_mul_right' h12 h2; grind
    grind
  have q1 : 0 < k1 * k1 := mul_pos' h1 h1
  have q2 : 0 < k2 * k2 := mul_pos' h2 h2
  -- kmo/(k2²) < kmo/(k1²)  ⇔  kmo·k1² < kmo·k2²
  have i1 := one_div_pos' q1
  have i2 := one_div_pos' q2
  have hprod : 0 < (1 / (k1 * k1)) * (1 / (k2 * k2)) := mul_pos' i1 i2
  have e : kmo / (k1 * k1) - kmo / (k2 * k2)
      = kmo * (k2 * k2 - k1 * k1) * ((1 / (k1 * k1)) * (1 / (k2 * k2))) := by
    have : k1 * k1 ≠ 0 := by grind
    have : k2 * k2 ≠ 0 := by grind
    grind
  have := mul_pos' (mul_pos' hkmo (show 0 < k2 * k2 - k1 * k1 by grind)) hprod
  grind

end Epanet23.PcvCurve
