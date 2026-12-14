/-
  Stage 8 — Tank full/empty snap, EPANET 2.3 `hydraul.c` tanklevels

  v2.3 through v2.3.5:

      dv = hyd->NodeDemand[n] * tstep;
      tank->V += dv;
      // Check if tank full/empty within next second
      if (tank->V + hyd->NodeDemand[n] >= tank->Vmax)
          tank->V = tank->Vmax;
      else if (tank->V - hyd->NodeDemand[n] <= tank->Vmin)
          tank->V = tank->Vmin;

  q = NodeDemand is the tank's net inflow (negative when draining), so V + q is
  the volume one second ahead. The "full" test uses it; the "empty" test uses
  V − q. Upstream status: reported as issue #936 and in the epanet-js Claude code
  review as SIM-01; fixed on dev by PR #940 (1 Oct 2026, `V + q <= Vmin`),
  not yet released. This stage confirms the defect and the repair in Lean.
-/
import Epanet23Lean.Basic

namespace Epanet23.TankLevels

/-- The stock empty test. -/
def stockEmpty (V q Vmin : Rat) : Prop := V - q ≤ Vmin
/-- The dev-branch empty test. -/
def fixedEmpty (V q Vmin : Rat) : Prop := V + q ≤ Vmin

/-- **Defect 1.** A draining tank still above empty is never snapped by the
    stock test, however close to empty it is. -/
theorem stock_never_snaps_draining (V q Vmin : Rat) (hq : q < 0) (hV : Vmin < V) :
    ¬ stockEmpty V q Vmin := by
  unfold stockEmpty; grind

/-- **Defect 2.** A *filling* tank within q of empty is snapped back to Vmin
    by the stock test, deleting up to q (one second of inflow) of water. -/
theorem stock_snaps_filling (V q Vmin : Rat) (hq : 0 < q) (hV : Vmin < V)
    (hnear : V ≤ Vmin + q) :
    stockEmpty V q Vmin ∧ 0 < V - Vmin ∧ V - Vmin ≤ q := by
  unfold stockEmpty; refine ⟨?_, ?_, ?_⟩ <;> grind

/-- The repair snaps a draining tank exactly when it would be empty within the
    next second, and the snap moves at most one second of flow. -/
theorem fixed_snap_bounded (V q Vmin : Rat) (hq : q < 0) (hV : Vmin ≤ V)
    (hs : fixedEmpty V q Vmin) : 0 ≤ V - Vmin ∧ V - Vmin ≤ -q := by
  unfold fixedEmpty at hs; constructor <;> grind

/-- The repair never snaps a filling tank that is above empty. -/
theorem fixed_never_snaps_filling (V q Vmin : Rat) (hq : 0 < q) (hV : Vmin < V) :
    ¬ fixedEmpty V q Vmin := by
  unfold fixedEmpty; grind

/-- The full test was always right: it snaps a filling tank only within one
    second of flow of full, and never a draining tank below full. -/
theorem full_test_sound (V q Vmax : Rat) :
    (0 < q → V < Vmax → V + q ≥ Vmax → 0 < Vmax - V ∧ Vmax - V ≤ q) ∧
    (q < 0 → V < Vmax → ¬ (V + q ≥ Vmax)) := by
  constructor
  · intro _ _ _; constructor <;> grind
  · intro _ _; grind

/-- The fixed empty test mirrors the full test: same one-second look-ahead,
    reflected. -/
theorem fixed_is_mirror_of_full (V q Vmin : Rat) :
    fixedEmpty V q Vmin ↔ (-V) + (-q) ≥ -Vmin := by
  unfold fixedEmpty; constructor <;> intro h <;> grind

end Epanet23.TankLevels
