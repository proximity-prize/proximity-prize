import ProximityPrize.SubmissionLower.Band78A2_RescueTablesP4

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


def choiceFitsProf (sm : ℕ) (pid : ProfId) (iv : ChoiceRec) : Bool :=
  let (pc, dc, wc, oC, sC) := profParams pid
  let af := affFeeMask sm (profKillMask pid)
  fitsAnyBookS2 booksS2 pc dc wc oC sC (af + iv.f1) iv.e1 iv.v1 ||
  (iv.has2 && fitsAnyBookS2 booksS2 pc dc wc oC sC (af + iv.f2) iv.e2 iv.v2)

theorem caseI1_all_ok :
    ((List.range 30).map (· + 1)).all (fun sm =>
      let am := 31 - sm
      let fL := prunedProfs sm 0 0
      let fH := prunedProfs sm sm 0
      let fD := prunedProfs sm sm sm
      (lightPerA am false false).all (fun iv => fL.any (fun p => choiceFitsProf sm p iv)) &&
      (heavyIvls am false false false).all (fun iv => fH.any (fun p => choiceFitsProf sm p iv)) &&
      (heavyIvls am false false true).all (fun iv => fD.any (fun p => choiceFitsProf sm p iv))) = true := by decide +kernel


end Koala6978.Band78A2.RescueTables
