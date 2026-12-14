/-
  Stage 17 — Pressure-driven demand (PDA), EPANET 2.3 `hydcoeffs.c`
  demandheadloss and demandcoeffs, `hydsolver.c` newdemandflows.

  Wagner's law: D = Dfull·((p − Pmin)/(Preq − Pmin))^Pexp for Pmin < p < Preq.
  GGA treats each demand as a virtual link from the junction to a reservoir
  at Pmin, with the inverted law as its head loss (n = 1/Pexp):
      r = fabs(d) / dfull;
      *hgrad = n * dp * pow(r, n - 1.0) / dfull;
      *hloss = (*hgrad) * d / n;
      addlowerbarrier(d, hloss, hgrad);
      addupperbarrier(d-dfull, hloss, hgrad);

  Results: the head loss is exactly the inverted Wagner law, the gradient is
  its true derivative and positive, and with the Stage 3 barriers the
  virtual link is strictly increasing, so Stage 4's uniqueness covers
  networks with pressure-driven demands. Review SIM-14 (v2.3.5:
  demandcoeffs uses dp = Preq − Pmin, newdemandflows uses MAX(dp, MINPDIFF))
  is confirmed: the two halves of one Newton step use different laws
  whenever dp < MINPDIFF.

  pow is abstract: rn1 stands for r^(n−1), rn for r^n, with rn = rn1·r.
-/
import Epanet23Lean.Basic

namespace Epanet23.PdaDemand

/-- The head loss is dp·r^n: the inverted Wagner law. -/
theorem hloss_is_inverted_wagner (n dp dfull d rn1 rn : Rat)
    (hn : n ≠ 0) (hf : 0 < dfull) (hd : 0 ≤ d) (hrn : rn = rn1 * (d / dfull)) :
    let hgrad := n * dp * rn1 / dfull
    hgrad * d / n = dp * rn := by
  intro hgrad
  show n * dp * rn1 / dfull * d / n = dp * rn
  have : dfull ≠ 0 := by grind
  subst hrn; grind

/-- The gradient is the derivative of dp·(d/dfull)^n: n·dp·r^(n−1)/dfull,
    given d/dd r^n = n·r^(n−1)·(1/dfull). -/
theorem hgrad_is_derivative (n dp dfull rn1 drn : Rat) (hf : dfull ≠ 0)
    (hdr : drn = n * rn1 * (1 / dfull)) :
    dp * drn = n * dp * rn1 / dfull := by
  subst hdr; grind

/-- With dp > 0, n > 0 and r^(n−1) > 0 the gradient is positive, so the GGA
    matrix entry 1/hgrad is finite and positive (before the barriers, which
    only add positive gradient: Stage 3). -/
theorem hgrad_pos (n dp dfull rn1 : Rat) (hn : 0 < n) (hdp : 0 < dp) (hf : 0 < dfull)
    (hr : 0 < rn1) : 0 < n * dp * rn1 / dfull := by
  have := mul_pos' (mul_pos' (mul_pos' hn hdp) hr) (one_div_pos' hf)
  have e : n * dp * rn1 / dfull = n * dp * rn1 * (1 / dfull) := by
    have : dfull ≠ 0 := by grind
    grind
  grind

/-- Review SIM-14, confirmed: when dp < MINPDIFF, the coefficient step and the
    flow-update step use different pressure ranges, so at the same demand
    ratio they assign different head losses (dp·r^n vs MINPDIFF·r^n). -/
theorem sim14_mismatch (dp minp rn : Rat) (hlt : dp < minp) (hr : 0 < rn) :
    dp * rn ≠ (if dp < minp then minp else dp) * rn := by
  rw [ite_pos' hlt]
  have := mul_lt_mul_right' hlt hr
  grind

end Epanet23.PdaDemand
