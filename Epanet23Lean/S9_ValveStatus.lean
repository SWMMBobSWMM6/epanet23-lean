/-
  Stage 9 — PRV, PSV and FCV status logic, EPANET 2.3 `hydstatus.c`
  (prvstatus, psvstatus, fcvstatus; unchanged v2.3 → v2.3.5 → dev).

  prvstatus, as the code stands:
      hml = link->Km * SQR(hyd->LinkFlow[k]);        // head loss when fully open
      case ACTIVE:
          if (hyd->LinkFlow[k] < -hyd->Qtol)  status = CLOSED;
          else if (h1 - hml < hset - htol)     status = OPEN;
          else                                 status = ACTIVE;
      case OPEN:
          if (hyd->LinkFlow[k] < -hyd->Qtol)  status = CLOSED;
          else if (h2 >= hset + htol)          status = ACTIVE;
          else                                 status = OPEN;
      case CLOSED:
          if (h1 >= hset + htol && h2 < hset - htol)   status = ACTIVE;
          else if (h1 < hset - htol && h1 > h2 + htol) status = OPEN;
          else                                         status = CLOSED;
      case XPRESSURE:
          if (hyd->LinkFlow[k] < -hyd->Qtol) status = CLOSED;

  Question: can the status checks flip a valve OPEN → ACTIVE → OPEN (or back)
  on consistent heads? The status code assumes an open valve drops Km·q²
  (hml). The solver's open valve (valvecoeff) drops Km·q·|q|, or CSMALL·q
  when Km = 0. Call the difference δ. Result: with |δ| < 2·Htol there is no
  flip in either direction; the 2·Htol dead band absorbs it. With Km = 0,
  δ = 1e-6·q, so the band holds for q < 1000 cfs at the default Htol 0.0005 ft.
-/
import Epanet23Lean.Basic

namespace Epanet23.ValveStatus

inductive St where
  | OPEN | ACTIVE | CLOSED | XPRESSURE | XFCV
  deriving DecidableEq, Repr

/-- prvstatus, line for line. -/
def prv (s : St) (q qtol h1 h2 hset htol hml : Rat) : St :=
  match s with
  | .ACTIVE => if q < -qtol then .CLOSED else if h1 - hml < hset - htol then .OPEN else .ACTIVE
  | .OPEN   => if q < -qtol then .CLOSED else if h2 ≥ hset + htol then .ACTIVE else .OPEN
  | .CLOSED => if h1 ≥ hset + htol ∧ h2 < hset - htol then .ACTIVE
               else if h1 < hset - htol ∧ h1 > h2 + htol then .OPEN else .CLOSED
  | .XPRESSURE => if q < -qtol then .CLOSED else .XPRESSURE
  | other => other

/-- psvstatus, line for line. -/
def psv (s : St) (q qtol h1 h2 hset htol hml : Rat) : St :=
  match s with
  | .ACTIVE => if q < -qtol then .CLOSED else if h2 + hml > hset + htol then .OPEN else .ACTIVE
  | .OPEN   => if q < -qtol then .CLOSED else if h1 < hset - htol then .ACTIVE else .OPEN
  | .CLOSED => if h2 > hset + htol ∧ h1 > h2 + htol then .OPEN
               else if h1 ≥ hset + htol ∧ h1 > h2 + htol then .ACTIVE else .CLOSED
  | .XPRESSURE => if q < -qtol then .CLOSED else .XPRESSURE
  | other => other

/-! ### PRV -/

/-- Open → active, then on the active solution (h2 = hset) the active → open
    test cannot fire straight back, provided the open head loss differed from
    Km·q² by less than 2·Htol. -/
theorem prv_open_active_no_flip (q qtol h1 h2 hset htol hml δ : Rat)
    (hq : ¬ q < -qtol)
    (hopen : h2 = h1 - hml + δ) (hδ : δ < 2 * htol)
    (hfire : prv .OPEN q qtol h1 h2 hset htol hml = .ACTIVE) :
    prv .ACTIVE q qtol h1 hset hset htol hml = .ACTIVE := by
  simp only [prv, hq, ite_false] at hfire ⊢
  have hh : h2 ≥ hset + htol := by
    by_cases h : h2 ≥ hset + htol
    · exact h
    · simp [h] at hfire
  have : ¬ (h1 - hml < hset - htol) := by grind
  simp [this]

/-- Active → open, then on the open solution (h2 = h1 − hml + δ) the open →
    active test cannot fire straight back, provided δ < 2·Htol. -/
theorem prv_active_open_no_flip (q qtol h1 hset htol hml δ : Rat)
    (hq : ¬ q < -qtol) (hδ : δ < 2 * htol)
    (hfire : prv .ACTIVE q qtol h1 hset hset htol hml = .OPEN) :
    prv .OPEN q qtol h1 (h1 - hml + δ) hset htol hml = .OPEN := by
  simp only [prv, hq, ite_false] at hfire ⊢
  have hh : h1 - hml < hset - htol := by
    by_cases h : h1 - hml < hset - htol
    · exact h
    · simp [h] at hfire
  have : ¬ (h1 - hml + δ ≥ hset + htol) := by grind
  simp [this]

/-- The dead band is exactly what makes this work: with δ = 2·Htol the open
    head loss can sit right on both thresholds. -/
theorem prv_band_is_tight (h1 hml hset htol : Rat) :
    h1 - hml = hset - htol → h1 - hml + 2 * htol = hset + htol := by
  intro h; grind

/-- From CLOSED, the ACTIVE and OPEN tests can never both pass, so the order
    of the two `if`s does not matter (Htol ≥ 0). -/
theorem prv_closed_tests_exclusive (h1 h2 hset htol : Rat) (ht : 0 ≤ htol) :
    ¬ ((h1 ≥ hset + htol ∧ h2 < hset - htol) ∧ (h1 < hset - htol ∧ h1 > h2 + htol)) := by
  grind

/-- Reverse flow closes a PRV from every state that tests flow. -/
theorem prv_reverse_flow_closes (s : St) (q qtol h1 h2 hset htol hml : Rat)
    (hs : s = .ACTIVE ∨ s = .OPEN ∨ s = .XPRESSURE) (hq : q < -qtol) :
    prv s q qtol h1 h2 hset htol hml = .CLOSED := by
  rcases hs with h | h | h <;> subst h <;> simp [prv, hq]

/-! ### PSV (mirror image: holds the upstream head at hset) -/

theorem psv_open_active_no_flip (q qtol h1 h2 hset htol hml δ : Rat)
    (hq : ¬ q < -qtol)
    (hopen : h1 = h2 + hml + δ) (hδ : -δ < 2 * htol)
    (hfire : psv .OPEN q qtol h1 h2 hset htol hml = .ACTIVE) :
    psv .ACTIVE q qtol hset h2 hset htol hml = .ACTIVE := by
  simp only [psv, hq, ite_false] at hfire ⊢
  have hh : h1 < hset - htol := by
    by_cases h : h1 < hset - htol
    · exact h
    · simp [h] at hfire
  have : ¬ (h2 + hml > hset + htol) := by grind
  simp [this]

theorem psv_active_open_no_flip (q qtol h2 hset htol hml δ : Rat)
    (hq : ¬ q < -qtol) (hδ : -δ < 2 * htol)
    (hfire : psv .ACTIVE q qtol hset h2 hset htol hml = .OPEN) :
    psv .OPEN q qtol (h2 + hml + δ) h2 hset htol hml = .OPEN := by
  simp only [psv, hq, ite_false] at hfire ⊢
  have hh : h2 + hml > hset + htol := by
    by_cases h : h2 + hml > hset + htol
    · exact h
    · simp [h] at hfire
  have : ¬ (h2 + hml + δ < hset - htol) := by grind
  simp [this]

/-! ### FCV -/

/-- The two FCV tests are complementary on an open valve. In XFCV the valve
    is fully open, so h1 − h2 = Km·q². It goes ACTIVE when q ≥ setting. An
    ACTIVE valve at q = setting goes XFCV when (h1 − h2)/setting² < Km.
    At the same head drop exactly one of "become active" / "stay active"
    holds, so there is no flip either way (no dead band is needed). -/
theorem fcv_tests_complementary (Km q qset dh : Rat) (hK : 0 < Km)
    (hq : 0 ≤ q) (hs : 0 < qset) (hopen : dh = Km * (q * q)) :
    (q ≥ qset) ↔ ¬ (dh < Km * (qset * qset)) := by
  subst hopen
  constructor
  · intro h hlt
    have a : qset * qset ≤ q * q := by
      have e1 : qset * qset ≤ q * qset := mul_le_mul_right' h (Rat.le_of_lt hs)
      have e2 : q * qset ≤ q * q := mul_le_mul_left' h hq
      grind
    have := mul_le_mul_left' a (Rat.le_of_lt hK)
    grind
  · intro h
    rcases (show q ≥ qset ∨ q < qset by grind) with h1 | h1
    · exact h1
    · exfalso; apply h
      have a : q * q < qset * qset := by
        have e1 : q * q ≤ q * qset := mul_le_mul_left' (Rat.le_of_lt h1) hq
        have e2 : q * qset < qset * qset := mul_lt_mul_right' h1 hs
        grind
      have := mul_lt_mul_right' a hK
      grind

end Epanet23.ValveStatus
