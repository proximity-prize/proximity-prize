import ProximityPrize.SubmissionLower.Band78A2_RescueTablesP5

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


-- Bridge linking ChoiceRec tables to CaseI2Data's zero-Mathlib FastIvl / FastProf tables!
def bestMatchBP (r : ChoiceRec) (dst : List ChoiceRec) : BoxPair :=
  if r.isLW then r.toBoxPair
  else
    let cands := dst.filter (fun d => !d.isLW && d.a == r.a && Nat.ble d.slo r.slo && Nat.ble r.shi d.shi)
    match cands with
    | [] => r.toBoxPair
    | x :: xs =>
      let score (d : ChoiceRec) : ℕ := d.f1 + 62000000000000 * d.e1 + 15500000000000 * d.v1
      (xs.foldl (fun best d => if score d < score best then d else best) x).toBoxPair

def mkFastIvl (r : ChoiceRec) (d10 d01 d11 : List ChoiceRec) : FastIvl :=
  ⟨r.a, r.slo, r.toBoxPair, bestMatchBP r d10, bestMatchBP r d01, bestMatchBP r d11⟩

theorem booksS2_eq : booksS2 = CaseI2Data.booksS2 := rfl


end Koala6978.Band78A2.RescueTables
