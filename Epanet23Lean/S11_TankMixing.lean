/-
  Stage 11 — Tank water-quality mixing, EPANET 2.3 `qualreact.c`
  (tankmix1 = complete mix, tankmix2 = two-compartment; unchanged v2.3 → v2.3.5).

  tankmix1, as the code stands:
      vnew = seg->v + vin;
      if (vnew > 0.0) seg->c = (seg->c * seg->v + win) / vnew;
      seg->v += vnet;
      seg->v = MAX(0.0, seg->v);
      ...
      if (seg->v > tank->Vmax) {
          qual->MassBalance.outflow += ((seg->v) - tank->Vmax) * tank->C;
          seg->v = tank->Vmax; }

  vin = inflow volume, win = inflow mass, vnet = vin − vout over the step.
  Inflow is mixed in first and the outflow leaves at the mixed concentration.

  Results: each step conserves mass exactly (stored + outflow + overflow =
  old stored + inflow), as long as the outflow does not exceed what the tank
  holds. The MAX(0, ·) clamp is the only place mass can be created, and it acts
  only when the hydraulics over-drains the tank. The mixed concentration never
  leaves the range [min(c, cin), max(c, cin)] (no overshoot). tankmix2's two
  branches conserve mass too.
-/
import Epanet23Lean.Basic

namespace Epanet23.TankMixing

/-! ### Complete mix (MIX1) -/

/-- Mass balance of one MIX1 step without overflow:
    c'·V' + c'·vout = c·V + win, with V' = V + vin − vout. -/
theorem mix1_conserves (c V vin win vout : Rat) (hpos : 0 < V + vin) :
    let c' := (c * V + win) / (V + vin)
    c' * (V + vin - vout) + c' * vout = c * V + win := by
  intro c'
  show (c * V + win) / (V + vin) * (V + vin - vout) + (c * V + win) / (V + vin) * vout = c * V + win
  have : V + vin ≠ 0 := by grind
  grind

/-- With overflow above Vmax, the overflow mass booked to MassBalance.outflow
    closes the balance. -/
theorem mix1_overflow_conserves (c V vin win vout Vmax : Rat) (hpos : 0 < V + vin) :
    let c' := (c * V + win) / (V + vin)
    let Vn := V + vin - vout
    c' * Vmax + (Vn - Vmax) * c' + c' * vout = c * V + win := by
  intro c' Vn
  show (c * V + win) / (V + vin) * Vmax + ((V + vin - vout) - Vmax) * ((c * V + win) / (V + vin))
      + (c * V + win) / (V + vin) * vout = c * V + win
  have : V + vin ≠ 0 := by grind
  grind

/-- The MAX(0, ·) clamp: if the outflow exceeds V + vin, the step books
    c'·vout leaving while only c'·(V + vin) was there, creating c'·(vout − V − vin).
    (Zero exactly when the hydraulics never over-drains the tank.) -/
theorem mix1_clamp_creates_mass (c V vin win vout : Rat) (hpos : 0 < V + vin) :
    let c' := (c * V + win) / (V + vin)
    (c' * 0 + c' * vout) - (c * V + win) = c' * (vout - (V + vin)) := by
  intro c'
  show (c * V + win) / (V + vin) * 0 + (c * V + win) / (V + vin) * vout - (c * V + win)
      = (c * V + win) / (V + vin) * (vout - (V + vin))
  have : V + vin ≠ 0 := by grind
  grind

/-- No overshoot: with inflow concentration cin = win/vin, the mixed
    concentration lies between the old tank value and cin. -/
theorem mix1_between (c cin V vin : Rat) (hV : 0 ≤ V) (hvin : 0 < vin) :
    let c' := (c * V + cin * vin) / (V + vin)
    (c ≤ cin → c ≤ c' ∧ c' ≤ cin) ∧ (cin ≤ c → cin ≤ c' ∧ c' ≤ c) := by
  intro c'
  have hs : 0 < V + vin := by grind
  have hi := one_div_pos' hs
  have e1 : c' - c = (cin - c) * vin * (1 / (V + vin)) := by
    show (c * V + cin * vin) / (V + vin) - c = _
    have : V + vin ≠ 0 := by grind
    grind
  have e2 : cin - c' = (cin - c) * V * (1 / (V + vin)) := by
    show cin - (c * V + cin * vin) / (V + vin) = _
    have : V + vin ≠ 0 := by grind
    grind
  constructor
  · intro h
    have a := mul_nonneg' (mul_nonneg' (show 0 ≤ cin - c by grind) (Rat.le_of_lt hvin)) (Rat.le_of_lt hi)
    have b := mul_nonneg' (mul_nonneg' (show 0 ≤ cin - c by grind) hV) (Rat.le_of_lt hi)
    constructor <;> grind
  · intro h
    have a := mul_nonneg' (mul_nonneg' (show 0 ≤ c - cin by grind) (Rat.le_of_lt hvin)) (Rat.le_of_lt hi)
    have b := mul_nonneg' (mul_nonneg' (show 0 ≤ c - cin by grind) hV) (Rat.le_of_lt hi)
    have e1' : c - c' = (c - cin) * vin * (1 / (V + vin)) := by grind
    have e2' : c' - cin = (c - cin) * V * (1 / (V + vin)) := by grind
    constructor <;> grind

/-! ### Two-compartment (MIX2)

tankmix2, filling with transfer (vnet > 0, vt = Vm + vnet − vmz > 0):
    mixzone->c = (mixzone->c * mixzone->v + win) / (mixzone->v + vin);
    stagzone->c = (stagzone->c * stagzone->v + mixzone->c * vt) / (stagzone->v + vt);
    mixzone->v = vmz;  stagzone->v += vt;
emptying with transfer (vnet < 0, vt = MIN(stagzone->v, -vnet) > 0, mix zone full):
    mixzone->c = (mixzone->c * mixzone->v + win + stagzone->c * vt)
                 / (mixzone->v + vin + vt);
    stagzone->v -= vt;  mixzone->v = vmz + vt + vnet;
-/

/-- MIX2 filling: total mass in both zones plus the outflow equals the old
    total plus the inflow. -/
theorem mix2_filling_conserves (cm Vm cs Vs vin win vout vmz : Rat)
    (hm : 0 < Vm + vin) (hs : 0 < Vs + (Vm + (vin - vout) - vmz))
    (hvt : 0 < Vm + (vin - vout) - vmz) :
    let vt := Vm + (vin - vout) - vmz
    let cm' := (cm * Vm + win) / (Vm + vin)
    let cs' := (cs * Vs + cm' * vt) / (Vs + vt)
    cm' * vmz + cs' * (Vs + vt) + cm' * vout = cm * Vm + cs * Vs + win := by
  intro vt cm' cs'
  show (cm * Vm + win) / (Vm + vin) * vmz
      + (cs * Vs + (cm * Vm + win) / (Vm + vin) * (Vm + (vin - vout) - vmz))
          / (Vs + (Vm + (vin - vout) - vmz)) * (Vs + (Vm + (vin - vout) - vmz))
      + (cm * Vm + win) / (Vm + vin) * vout = cm * Vm + cs * Vs + win
  have : Vm + vin ≠ 0 := by grind
  have : Vs + (Vm + (vin - vout) - vmz) ≠ 0 := by grind
  grind

/-- MIX2 emptying (mix zone full, Vm = vmz): conserved, using the code's
    final mix volume vmz + vt + vnet. -/
theorem mix2_emptying_conserves (cm cs Vs vin win vout vmz vt : Rat)
    (hden : 0 < vmz + vin + vt) :
    let vnet := vin - vout
    let cm' := (cm * vmz + win + cs * vt) / (vmz + vin + vt)
    cm' * (vmz + vt + vnet) + cs * (Vs - vt) + cm' * vout = cm * vmz + cs * Vs + win := by
  intro vnet cm'
  show (cm * vmz + win + cs * vt) / (vmz + vin + vt) * (vmz + vt + (vin - vout))
      + cs * (Vs - vt) + (cm * vmz + win + cs * vt) / (vmz + vin + vt) * vout
      = cm * vmz + cs * Vs + win
  have : vmz + vin + vt ≠ 0 := by grind
  grind

/-- The emptying update relies on the invariant "stagnant zone non-empty ⇒
    mix zone full" (the code keeps it with `if (vmz - mixzone->v > 0.0)
    stagzone->v = 0.0;`). Without it, setting mixzone->v = vmz + vt + vnet
    would add vmz − Vm of water from nowhere. -/
theorem mix2_needs_full_mixzone (Vm vmz vt vnet : Rat) :
    (vmz + vt + vnet) - (Vm + vt + vnet) = vmz - Vm := by grind

end Epanet23.TankMixing
