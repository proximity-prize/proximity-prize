import ProximityPrize.SubmissionLower.Band78A2_RescueTablesP2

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


theorem branch1_ok :
    let (pc, dc, wc, oC, sC) := profParams .p_0_0_0_0_0
    fitsAnyBookS2 booksS2 pc dc wc oC sC (affFeeMask 0 0) 0 0 = true := by decide +kernel

structure CaseIIEntry where
  a : ℕ
  slo : ℕ
  shi : ℕ
  pid : ProfId
  k : ℕ
  idx : ℕ
  f : ℕ
  e : ℕ
  v : ℕ


end Koala6978.Band78A2.RescueTables
