/-
  Stage 19 — Wall reactions and Michaelis-Menten bulk kinetics,
  EPANET 2.3 `qualreact.c` (wallrate, bulkrate; v2.3 → v2.3.5).

  wallrate, zero order, as the code stands:
      kf = SGN(kw) * c * kf;              // Mass transfer rate
      kw = kw * SQR(pr->Ucf[ELEV]);       // Reaction rate
      if (fabs(kf) < fabs(kw)) kw = kf;   // Reaction mass transfer limited
      return (kw * 4.0 / d);
  bulkrate, Michaelis-Menten (negative order):
      c1 = qual->Climit + SGN(kb) * c;
      if (fabs(c1) < TINY) c1 = SGN(c1) * TINY;
      c = c / c1;
      ...
      if (c < 0) c = 0;
      return kb * c;
  with  #define SGN(x) (((x)<0) ? (-1) : (1))  and  TINY = 1e-6.

  Results:
  * Zero-order wall rate: same sign as kw, size min(|kw|, c·kf), so it is
    mass-transfer limited and vanishes as c → 0 (no negative chlorine).
  * Michaelis-Menten growth (kb > 0): rate kb·c/(CL + c), between 0 and kb
    and increasing in c — the classic saturating law.
  * Michaelis-Menten decay (kb < 0): rate kb·c/(CL − c), valid for c < CL as
    the convention requires (InfoWorks WS Pro documents the same form);
    for c > CL the clamp makes the rate 0. Observation, not a defect: at
    exactly c = CL the TINY guard turns the potential into CL/1e-6, so one
    step wipes the concentration out, while just above CL nothing decays.
    The documented precondition (CL above every concentration) excludes it.
-/
import Epanet23Lean.Basic

namespace Epanet23.WallAndMM

def sgn (x : Rat) : Rat := if x < 0 then -1 else 1

/-- wallrate's zero-order branch before the 4/d factor (kw already in
    internal units). -/
def wall0 (kw kf c : Rat) : Rat :=
  let kf' := sgn kw * c * kf
  if (if kf' < 0 then -kf' else kf') < (if kw < 0 then -kw else kw) then kf' else kw

/-- Same sign as kw, and never larger in size than either limit. -/
theorem wall0_limited (kw kf c : Rat) (hc : 0 ≤ c) (hkf : 0 ≤ kf) (hkw : kw ≠ 0) :
    (0 < kw → 0 ≤ wall0 kw kf c ∧ wall0 kw kf c ≤ kw ∧ wall0 kw kf c ≤ c * kf) ∧
    (kw < 0 → wall0 kw kf c ≤ 0 ∧ kw ≤ wall0 kw kf c ∧ -(c * kf) ≤ wall0 kw kf c) := by
  have hck : 0 ≤ c * kf := mul_nonneg' hc hkf
  unfold wall0 sgn
  constructor
  · intro hp
    have : ¬ kw < 0 := by grind
    simp only [this, ite_false]
    have e : (1:Rat) * c * kf = c * kf := by grind
    rw [e]
    have : ¬ c * kf < 0 := by grind
    simp only [this, ite_false]
    split <;> refine ⟨?_, ?_, ?_⟩ <;> grind
  · intro hn
    simp only [hn, ite_true]
    have e : (-1:Rat) * c * kf = -(c * kf) := by grind
    rw [e]
    by_cases hz : -(c * kf) < 0
    · simp only [hz, ite_true]
      split <;> refine ⟨?_, ?_, ?_⟩ <;> grind
    · simp only [hz, ite_false]
      split <;> refine ⟨?_, ?_, ?_⟩ <;> grind

/-- As the concentration goes to zero the wall rate goes to zero. -/
theorem wall0_zero_conc (kw kf : Rat) (hkw : kw ≠ 0) : wall0 kw kf 0 = 0 := by
  unfold wall0 sgn
  have h : ¬ ((0:Rat) < 0) := by grind
  have e1 : sgn kw * 0 * kf = 0 := by unfold sgn; grind
  by_cases hk : kw < 0 <;> simp [hk] <;> grind

/-! ### Michaelis-Menten -/

def TINY : Rat := 1 / 1000000

/-- bulkrate's MM potential (after the c < 0 clamp). -/
def mmPot (kb CL c : Rat) : Rat :=
  let c1 := CL + sgn kb * c
  let c1' := if (if c1 < 0 then -c1 else c1) < TINY then sgn c1 * TINY else c1
  let p := c / c1'
  if p < 0 then 0 else p

/-- Growth: potential c/(CL + c), in [0, 1) and increasing in c. -/
theorem mm_growth (kb CL c : Rat) (hkb : 0 < kb) (hCL : TINY ≤ CL) (hc : 0 ≤ c) :
    mmPot kb CL c = c / (CL + c) ∧ 0 ≤ mmPot kb CL c ∧ mmPot kb CL c < 1 := by
  have hs : sgn kb = 1 := by unfold sgn; grind
  have hpos : 0 < CL + c := by unfold TINY at hCL; grind
  have hbig : ¬ (CL + c < TINY) := by grind
  have hi := one_div_pos' hpos
  have e : c / (CL + c) = c * (1 / (CL + c)) := by
    have : CL + c ≠ 0 := by grind
    grind
  have nn : 0 ≤ c / (CL + c) := by rw [e]; exact mul_nonneg' hc (Rat.le_of_lt hi)
  have lt1 : c / (CL + c) < 1 := by
    have : 1 - c / (CL + c) = CL * (1 / (CL + c)) := by
      have : CL + c ≠ 0 := by grind
      grind
    have := mul_pos' (show 0 < CL by unfold TINY at hCL; grind) hi
    grind
  unfold mmPot
  simp only [hs]
  have e2 : CL + 1 * c = CL + c := by grind
  rw [e2]
  have hn : ¬ (CL + c < 0) := by grind
  simp only [hn, ite_false, hbig]
  have hp : ¬ (c / (CL + c) < 0) := by grind
  simp only [hp, ite_false]
  exact ⟨by simp, nn, lt1⟩

/-- Decay above the limit: the clamp stops the reaction (rate 0) whenever
    c exceeds CL by more than TINY. -/
theorem mm_decay_above_limit (kb CL c : Rat) (hkb : kb < 0) (hc : CL + TINY < c) (hc0 : 0 < c) :
    mmPot kb CL c = 0 := by
  have hs : sgn kb = -1 := by unfold sgn; grind
  have ht : (0:Rat) < TINY := by unfold TINY; grind
  unfold mmPot
  simp only [hs]
  have e : CL + -1 * c = CL - c := by grind
  rw [e]
  have hneg : CL - c < 0 := by grind
  have hbig : ¬ (-(CL - c) < TINY) := by grind
  simp only [hneg, ite_true, hbig, ite_false]
  have : c / (CL - c) < 0 := by
    have hi := one_div_pos' (show 0 < c - CL by grind)
    have : c / (CL - c) = -(c * (1 / (c - CL))) := by
      have : CL - c ≠ 0 := by grind
      have : c - CL ≠ 0 := by grind
      grind
    have := mul_pos' hc0 hi
    grind
  simp [this]

/-- At exactly c = CL the TINY guard makes the potential CL·10⁶: one Euler
    step drives the concentration to the zero clamp. -/
theorem mm_decay_at_limit (kb CL : Rat) (hkb : kb < 0) :
    mmPot kb CL CL = (if CL / TINY < 0 then 0 else CL / TINY) := by
  have hs : sgn kb = -1 := by unfold sgn; grind
  unfold mmPot
  simp only [hs]
  have e : CL + -1 * CL = 0 := by grind
  rw [e]
  have h0 : ¬ ((0:Rat) < 0) := by grind
  have ht : (0:Rat) < TINY := by unfold TINY; grind
  have hs0 : sgn 0 = 1 := by unfold sgn; grind
  simp only [h0, ite_false, ht, ite_true, hs0]
  have : (1:Rat) * TINY = TINY := by grind
  rw [this]

end Epanet23.WallAndMM
