import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeHigh
import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeRouter
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinBridgeOrdSources4_dab6cad9bcf81f3a
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinBridgeOrdCellBatch2_f53e7414b01d94f2
import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeOrdinaryClaimNearQuadratic19
import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeOrdinaryClaimNearCubic41
import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeOrdinaryClaimNearQuintic26
import ProximityPrize.SubmissionLower.CP_MidJoinStockHelper

set_option Elab.async false
set_option autoImplicit false

namespace Checkpoint.EarlyJoinBridge

open Finset Polynomial
open K1 (K I)
open K1_14 (L)
open K1_14_1 (PoleData CRTLift MarkResidues poleProduct nodeL)
open Lower6960 Research6966 Research6969
open Mid6971RescueGeometry (Family Model)

private theorem from_outcome {u : P1.Words} {deleted : Finset I}
    {M : Model u deleted} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (crt : CRTLift D)
    (lo : 2412≤M.overhead.toNat) (hi : M.overhead.toNat≤2432)
    (nodes : ∀j:I,(poleProduct D).eval (algebraMap K L (K1.node j))≠0)
    (res : ∀z∈Γ, MarkResidues D (M.label z) (F.scalar z))
    (out : EarlyJoinBridgePrefix.Outcome F crt) : Γ.card≤274779277239088019 := by
  cases out with
  | ordinary P => exact EarlyJoinBridgeOrdinaryClaimNear.count F crt P lo hi nodes res
  | quadratic19 P => exact EarlyJoinBridgeOrdinaryClaimNearQuadratic19.count F crt P lo hi nodes res
  | cubicWide P => exact EarlyJoinBridgeOrdinaryClaimNearCubic41.count F crt P lo hi nodes res
  | quinticMid P => exact EarlyJoinBridgeOrdinaryClaimNearQuintic26.count F crt P lo hi nodes res
  | normal i H prime slope degree caps seedExact P md rd =>
    rcases EarlyJoinBridgeNormalPacket.NormalCatalogue.reduce i P lo hi prime slope degree caps with
      done | ⟨f,G,project,hg,gp,gcap,control⟩
    · exact done
    · obtain ⟨N⟩ := PadeNativeQuotient.exists_native gp
      obtain ⟨physical⟩ := HelperPhysicalModel.exists_model crt (NativeWitnessBank.irreducible N gp)
        (by rw [NativeGraphMarks.slope_degree N gp]; decide)
      exact EarlyJoinBridgeHigh.high i ⟨u,deleted,M,Γ,F,D,crt,lo,hi,nodes,res,H,prime,slope,degree,caps,
        seedExact,P,md,rd,f,project,hg,G,N,gp,gcap,control,physical⟩

/-- Count the actual model family on the early interval using its native
CRT helper, both paid prefixes, and the paired terminal invoices. -/
theorem count {u : P1.Words} {deleted : Finset I} (M : P1.ModelAt 33775 u deleted)
    {Γ : Finset K} (F : P1.FamilyAt 179720 M Γ)
    (lo : 2412≤M.overhead) (hi : M.overhead≤2432) : Γ.card≤274779277239088019 := by
  classical
  obtain ⟨D,⟨crt⟩,regular,residue⟩ := Far6971PoleChart.of_family M F
  have left : 2412≤M.overhead.toNat := by omega
  have right : M.overhead.toNat≤2432 := by omega
  obtain ⟨out⟩ := EarlyJoinBridgePrefix.route F crt left right regular residue
  exact from_outcome F crt left right (fun i => by
    change (poleProduct D).eval (nodeL i)≠0
    rw [poleProduct,eval_mul]
    exact mul_ne_zero (regular 0 i) (regular 1 i)) residue out

#print axioms count

end Checkpoint.EarlyJoinBridge
