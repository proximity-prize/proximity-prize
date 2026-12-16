import ProximityPrize.SubmissionLower.MiddleHistory6990
import ProximityPrize.SubmissionLower.Tier6990
/- Six-tier bound using the gunjoh001 8991a39f Apache-2.0 directional proof,
   with new prices and orders for agreement 179526. -/
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 19000
set_option backward.isDefEq.respectTransparency false

namespace Koala6978.Band78A1.WideRows6990
noncomputable section

open Finset Polynomial
open K1 (I K p)
open K1_14 (FX Jet Shape jetAt)
open K1_14_1 (CRTLift PoleData MarkResidues nodeL evaluated evaluated_shape)
open K1_14_2 (Ambient toJet jetMarkHom UsesSeed)
open K1_14_2_2 (RowCaps Active dual FixedPart fixedOn orderOn)
open K1_14_2_2_2_1 (rowCaps_iff)
open K1_14_2_2R (chainCompatible)
open Lower6960.DifferentialContact (Native)
open Lower6960.Far6978RescueGeometry (Model Family word OnMark contact_at_mark)
open Lower6960.HelperPrefix (timesShape)
open Lower6960.PrefixRows (Prepared)
open Koala6978.ShaveS2Core (axisRowMap axisRowMap_caps axisLength)
open Koala6978.ShaveS2Weighted (axisRowMap_deg0_dvd)
open WideData (Ext)
open scoped Classical

variable {u : P1.Words} {deleted : Finset I} {M : Model u deleted} {Γ : Finset K}
  {F : Family M Γ} {D : PoleData M.overhead.toNat} {Crt : CRTLift D}


theorem Rows.axis_tier (R : Rows F Crt) (k : Fin 2) {S : Finset (Ideal Ambient)}
    (lo : 2390 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2619)
    (res : ∀ J ∈ S, R.Reserve (.inr k) J)
    (fixed : FixedPart (R.free (.inr k)) (shape (.inr k)))
    (live : ∀ J ∈ S, Active J ∧ dual J)
    (clean : ∀ J ∈ S, ¬ fixedOn fixed.equation J)
    (compat : ∀ J ∈ S, chainCompatible (R.free (.inr k)) (R.free (.inr k)) J)
    (left : ∀ J ∈ S, orderOn J (R.free (.inr k)) 226)
    (right : ∀ J ∈ S, orderOn J (R.helper 4) 62) :
    (∑ J ∈ S, axisLength k J) ≤ 4559 := by
  let i : Ext := .inr k
  let slot := R.slot (helperIndex i)
  have stage : Layer89.Stage S (R.free i) (Layer89.Ninety.Dir.sideBank Layer89.Ninety.AX6990.u 81298) :=
    Layer89.makeStage live (by decide) (slot.free_ne i) (slot.free_caps i)
      (shape_small i) fixed clean compat
  have width : Layer89.Ax.wid (R.free i) k ≤ TerminalReceipt6990.freeShape.U := by
    have bound := R.free_axis i k
    simpa [i,WideFree6990.axBox,WideFree6990.sideA,WideFree6990.sideB,WideData.axisOf,
      WideData.sideA,WideData.sideB,Oct86.byAxis,Layer89.Ax.wid] using bound

  have hold : Layer89.Ninety.Dir.AxHolds S (R.free i) Crt (word M)
      Layer89.Ninety.AX6990.u k 81298 62 Layer89.Ninety.AX6990.es (R.helper 4) := by
    refine ⟨?_,stage,slot.free_ne i,R.helper_fit 4 k,
      Layer89.lower_moving (slot.no_moving i) (copies_pos i),right,res⟩
    refine ⟨⟨0,0,0⟩,by simp [Layer89.Ninety.AX6990.es],1,WideHelper6990.bank_ok 4,
      lo,hi,by decide,one_ne_zero,isRelPrime_one_left,⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩,?_⟩
    intro U sub W lt Q mem
    simp
  exact hold.limit width ((rowCaps_iff ..).mp (slot.free_caps i)).2.1
    (by decide : 226 < K1.p) left (by decide) Layer89.Ninety.AX6990.result

#print axioms Rows.axis_tier
end
end Koala6978.Band78A1.WideRows6990
