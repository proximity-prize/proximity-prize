import ProximityPrize.SubmissionLower.Band78A2_RescueTablesP6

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


theorem fastLight_eq :
    ((List.range 30).map (· + 1)).all (fun am =>
      let base := lightPerA am false false
      let d10 := if (lightPerA am true false).isEmpty then base else lightPerA am true false
      let d01 := if (lightPerA am false true).isEmpty then base else lightPerA am false true
      let d11 := if (lightPerA am true true).isEmpty then base else lightPerA am true true
      CaseI2Data.fastLight am == base.map (fun r => mkFastIvl r d10 d01 d11)) = true := by decide +kernel


end Koala6978.Band78A2.RescueTables
