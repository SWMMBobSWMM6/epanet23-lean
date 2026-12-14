/-
  Stage 21 — FIFO and LIFO tanks, EPANET 2.3 `qualreact.c` tankmix3 /
  tankmix4 (v2.3 → v2.3.5). Confirms review WQ-03.

  tankmix3 (FIFO), as the code stands:
      vout = vin - vnet;
      if (tank->V >= tank->Vmax && vnet > 0.0) vout = vin;
      ...
      if (tank->V >= tank->Vmax && vnet > 0.0)
          qual->MassBalance.outflow += vnet * tank->C;
  tankmix4 (LIFO) has the same `if (tank->V >= tank->Vmax)` overflow test.

  tank->V is the hydraulic solver's volume — at the end of the whole run
  when hydraulics are solved first (runepanet, EN_solveH then EN_solveQ),
  or at the end of the current hydraulic step when stepped together — not
  the volume the quality segments hold now. Results:
  * When the test is right (the tank really is full), the step conserves
    mass with the overflow booked as outflow.
  * When it is wrong (segments below full but tank->V ≥ Vmax, e.g. a tank
    that ends the run full), a filling step stores nothing and books
    vnet·C of incoming water as overflow. The mass balance still closes,
    because the lost water is called outflow, which is why the mass-balance
    ratio stays at 1.000 (as WQ-03 reports).
  The fix (WQ-03's patch, on dev as 306beb0) tests the segment volume.
-/
import Epanet23Lean.Basic

namespace Epanet23.FifoLifo

/-- Volume and mass stored after a FIFO step, plus what is booked as
    outflow and as overflow, for a tank whose segments all have
    concentration c (inflow concentration c too), so the bookkeeping is
    exact. `fullH` is the stock test tank->V ≥ Vmax. -/
structure Step where
  stored : Rat
  out    : Rat   -- volume leaving through links
  over   : Rat   -- volume booked to MassBalance.outflow as overflow

def fifoStep (fullH : Bool) (Vseg vin vnet : Rat) : Step :=
  if fullH ∧ 0 < vnet then
    -- vout = vin is withdrawn from the segments: vin − vnet leaves through
    -- the links and vnet is booked as overflow
    { stored := Vseg, out := vin - vnet, over := vnet }
  else
    { stored := Vseg + vnet, out := vin - vnet, over := 0 }

/-- Volume balance always closes: stored + out + over = old + in. -/
theorem fifo_volume_closes (fullH : Bool) (Vseg vin vnet : Rat) :
    let s := fifoStep fullH Vseg vin vnet
    s.stored + s.out + s.over = Vseg + vin := by
  intro s
  show (fifoStep fullH Vseg vin vnet).stored + (fifoStep fullH Vseg vin vnet).out
      + (fifoStep fullH Vseg vin vnet).over = Vseg + vin
  unfold fifoStep
  split <;> simp <;> grind

/-- WQ-03: with the stale hydraulic test saying "full" while the segments
    hold less than Vmax − vnet, the filling step stores nothing: vnet of
    water that fits is booked as overflow. -/
theorem fifo_stale_full_discards (Vseg vin vnet Vmax : Rat)
    (hfill : 0 < vnet) (hfits : Vseg + vnet ≤ Vmax) :
    let s := fifoStep true Vseg vin vnet
    s.stored = Vseg ∧ s.over = vnet ∧ Vseg + vnet ≤ Vmax := by
  intro s
  show (fifoStep true Vseg vin vnet).stored = Vseg ∧ (fifoStep true Vseg vin vnet).over = vnet ∧ _
  unfold fifoStep
  refine ⟨?_, ?_, hfits⟩ <;> simp [hfill]

/-- Testing the segment volume instead (the dev repair) stores the water
    whenever it fits. -/
theorem fifo_segment_test_stores (Vseg vin vnet Vmax : Rat)
    (hnot : ¬ (Vseg ≥ Vmax)) :
    let s := fifoStep (decide (Vseg ≥ Vmax)) Vseg vin vnet
    s.stored = Vseg + vnet ∧ s.over = 0 := by
  intro s
  show (fifoStep (decide (Vseg ≥ Vmax)) Vseg vin vnet).stored = Vseg + vnet ∧
       (fifoStep (decide (Vseg ≥ Vmax)) Vseg vin vnet).over = 0
  unfold fifoStep
  simp [hnot]

end Epanet23.FifoLifo
