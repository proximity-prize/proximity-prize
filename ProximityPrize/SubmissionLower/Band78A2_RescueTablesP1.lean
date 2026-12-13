import ProximityPrize.SubmissionLower.Band78A2_RescueTables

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


theorem light_all_ok :
    ((List.range 30).map (· + 1)).all (fun am =>
      [false, true].all (fun uW =>
        [false, true].all (fun uD =>
          if (lightPerA am uW uD).isEmpty then (!uW && !uD) == false
          else lightKeyOk am uW uD))) = true := by decide +kernel


end Koala6978.Band78A2.RescueTables
