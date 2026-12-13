import ProximityPrize.SubmissionLower.Band78A1_RescueTablesP8
import ProximityPrize.SubmissionLower.Jet4_Subcase2bBudgets

set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala6978.Band78A1.RescueTables

open Koala6978.Band78.CaseI2Core (BookS2 Box BoxPair FastProf FastIvl fitsAnyBookS2)
open Koala6978.Band78A1.HelperForbid (forbidCutoff)
open Koala6978.Band78A1.RescueSrc (numCls clsSdReq numSolo)
open Koala6978.Band78A1.RescuePlans (StageId earlyAt normAt numEarly numNorm EarlyEntry NormalEntry)
open Koala6978.Band78A1.RescueSpecs (booksS2)
open Koala6978.Band78A1.LowWeight (lwFee)
open Koala6978.Band78A1.O2Small (smallCap)
open Koala6978.Band78A1.CaseI2Data (allPartitions nonaffMask slotsMaskOf)

theorem fastProfs_eq :
    allPartitions.all (fun part =>
      let sm := nonaffMask part
      let lim := Nat.shiftLeft 1 part.length
      (List.range lim).all (fun hmask =>
        (List.range lim).all (fun dmask =>
          if !Nat.beq (Nat.land dmask hmask) dmask then true
          else
            let hv := slotsMaskOf part hmask
            let dp := slotsMaskOf part dmask
            CaseI2Data.fastProfs sm hv dp == (prunedProfs sm hv dp).map (mkFastProf sm)))) = true := by decide +kernel

end Koala6978.Band78A1.RescueTables
