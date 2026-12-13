import ProximityPrize.SubmissionLower.Band78A2_RescueTablesP1

set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala6978.Band78A2.RescueTables

open Koala6978.Band78.CaseI2Core (BookS2 Box BoxPair FastProf FastIvl fitsAnyBookS2)
open Koala6978.Band78A2.HelperForbid (forbidCutoff)
open Koala6978.Band78A2.RescueSrc (numCls clsSdReq numSolo)
open Koala6978.Band78A2.RescuePlans (StageId earlyAt normAt numEarly numNorm EarlyEntry NormalEntry)
open Koala6978.Band78A2.RescueSpecs (booksS2)
open Koala6978.Band78A2.LowWeight (lwFee)
open Koala6978.Band78A2.O2Small (smallCap)
open Koala6978.Band78A2.CaseI2Data (allPartitions nonaffMask slotsMaskOf)


def heavyKeyOk (am : ℕ) (useWD useDD idp : Bool) : Bool :=
  let sm := 31 - am
  let ivls := heavyIvls am useWD useDD idp
  ivls.all (fun iv =>
    let hasLW := ivls.any (fun lw => lw.isLW && lw.a == iv.a && lw.slo == iv.slo && lw.shi == iv.shi)
    choiceRecOk am useWD useDD hasLW iv) &&
  ([2, 3, 4, 5, 6, 7] : List ℕ).all (fun a =>
    let hmin := heavyMinOf a
    let smax := smaxMask sm a
    if Nat.ble hmin smax then
      (List.range (smax + 1 - hmin)).all (fun d =>
        let s := hmin + d
        if isDeepOf a s == idp then
          ivls.any (fun iv => !iv.isLW && iv.a == a && Nat.ble iv.slo s && Nat.ble s iv.shi)
        else true)
    else true)

private theorem heavy_all_ok_1 :
    ((List.range 15).map (· + 1)).all (fun am =>
      [false, true].all (fun uW =>
        [false, true].all (fun uD =>
          [false, true].all (fun idp =>
            if (heavyIvls am uW uD idp).isEmpty then (!uW && !uD) == false
            else heavyKeyOk am uW uD idp)))) = true := by decide +kernel

private theorem heavy_all_ok_2 :
    ((List.range 15).map (· + 16)).all (fun am =>
      [false, true].all (fun uW =>
        [false, true].all (fun uD =>
          [false, true].all (fun idp =>
            if (heavyIvls am uW uD idp).isEmpty then (!uW && !uD) == false
            else heavyKeyOk am uW uD idp)))) = true := by decide +kernel

theorem heavy_all_ok (am : ℕ) (uW uD idp : Bool) (h1 : 1 ≤ am) (h30 : am ≤ 30)
    (hne : (heavyIvls am uW uD idp).isEmpty = false) : heavyKeyOk am uW uD idp = true := by
  by_cases h15 : am ≤ 15
  · have hm : am ∈ ((List.range 15).map (· + 1)) := List.mem_map.mpr ⟨am - 1, List.mem_range.mpr (by omega), by omega⟩
    have h := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp heavy_all_ok_1 am hm) uW (by simp)) uD (by simp)) idp (by simp)
    simpa [hne] using h
  · have hm : am ∈ ((List.range 15).map (· + 16)) := List.mem_map.mpr ⟨am - 16, List.mem_range.mpr (by omega), by omega⟩
    have h := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp heavy_all_ok_2 am hm) uW (by simp)) uD (by simp)) idp (by simp)
    simpa [hne] using h


end Koala6978.Band78A2.RescueTables
