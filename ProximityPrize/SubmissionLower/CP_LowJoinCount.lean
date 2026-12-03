import ProximityPrize.SubmissionLower.Z6970PlateauFastPath
import ProximityPrize.SubmissionLower.Z6970PlateauCertificate
import ProximityPrize.SubmissionLower.CP_LowJoinEndpointCore
import ProximityPrize.SubmissionLower.CP_LowJoinOrdinaryDefs
import ProximityPrize.SubmissionLower.CP_LowJoinSharedCount
set_option Elab.async false

-- merge9 module Z6970ExpandedHceilH2307Actual
section Merged_Z6970ExpandedHceilH2307Actual

set_option Elab.async false
set_option autoImplicit false

namespace ExpandedOrderH2307

theorem actual_hceil : 46355 * (21230822871131 - 1) < sourceRank :=
  hceil_of_plateau ExpandedPlateauSum6970.certified_plateau

end ExpandedOrderH2307

end Merged_Z6970ExpandedHceilH2307Actual

-- merge9 module CP_LowJoinLayerSupply
section Merged_CP_LowJoinLayerSupply

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 500000

namespace Checkpoint.LowJoinLayerSupply

private theorem shifted (d : Nat) (h : 984154794191231150 < 95009301295835942878-d) :
    984218486659844540 < 95009677818887599340-d := by omega

private theorem oldBase :
    3000*179730*427286700047+528262870825850-133378*1015009542543574 =
    95009301295835942878 := by decide

private theorem newBase :
    3000*179720*427286700047+528262870825850-133365*1015009542543574 =
    95009677818887599340 := by decide

private theorem oldFloor : 46355*(21230822871131-1)=984154794191231150 := by decide
private theorem newFloor : 46358*(21230822871131-1)=984218486659844540 := by decide

private theorem exposure (a d : Nat) :
    ExpandedWidePrimary6970.sourceRank a d =
      (3000*a*427286700047+528262870825850-d*1015009542543574)-262144*ExpandedWidePrimary6970.rankCharge := rfl

private theorem sourceOld : ExpandedOrderH2307.sourceRank =
    95009301295835942878-262144*ExpandedWidePrimary6970.rankCharge := by
  change ExpandedWidePrimary6970.sourceRank 179730 133378 = _
  exact (exposure 179730 133378).trans (congrArg (fun n => n-262144*ExpandedWidePrimary6970.rankCharge) oldBase)

private theorem sourceNew : ExpandedWidePrimary6970.sourceRank 179720 133365 =
    95009677818887599340-262144*ExpandedWidePrimary6970.rankCharge :=
  (exposure 179720 133365).trans (congrArg (fun n => n-262144*ExpandedWidePrimary6970.rankCharge) newBase)

private theorem oldType :
    (46355*(21230822871131-1) < ExpandedOrderH2307.sourceRank) =
    (984154794191231150 < 95009301295835942878-262144*ExpandedWidePrimary6970.rankCharge) :=
  congrArg₂ (fun u v : Nat => u < v) oldFloor sourceOld

private theorem newType :
    (46358*(21230822871131-1) < ExpandedWidePrimary6970.sourceRank 179720 133365) =
    (984218486659844540 < 95009677818887599340-262144*ExpandedWidePrimary6970.rankCharge) :=
  congrArg₂ (fun u v : Nat => u < v) newFloor sourceNew

/-- The changed agreement and degree still supply the promoted layer floor. -/
theorem actual :
    46358*(21230822871131-1) < ExpandedWidePrimary6970.sourceRank 179720 133365 :=
  Eq.mpr newType (shifted (262144*ExpandedWidePrimary6970.rankCharge)
    (Eq.mp oldType ExpandedOrderH2307.actual_hceil))

end Checkpoint.LowJoinLayerSupply

end Merged_CP_LowJoinLayerSupply

-- merge9 module CP_LowJoinCount
section Merged_CP_LowJoinCount

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2500000

namespace Checkpoint.LowJoin

open K1_13 (Shape Geom)
open PolynomialDifferential ReedSolomon.HiddenDerivative

/-- Join the actual low family to the geometry and arithmetic tariff certificates. -/
theorem family_with_tariffs {G : Shape → ℕ} {Gated : ℕ → Shape → Prop}
    {order : Height2307Allocation.Order} {bookRate : Height2307Bands.Band → Shape → Option ℕ}
    (gate : GateProof G Gated)
    (excluded : Height2307Allocation.Exclusions) (validOrder : Height2307Allocation.OrderValid order)
    (companion : LowJoinAllocation.Companion order bookRate)
    (table : LowJoinAllocation.PointTable order bookRate G Gated) (safe : LowJoinAllocation.ReserveSafe)
    {cap u del Γ} (M : P1.ModelAt cap u del) (F : P1.FamilyAt 179720 M Γ)
    (lo : 1 ≤ M.overhead) (hi : M.overhead ≤ 2294) :
    Γ.card ≤ 274779277239088019 := by
  obtain ⟨P,book,E,nonzero,box,active,weight,on,small,retained⟩ := actual_data M F lo hi
  have weightEq : differentialWeight (d:=3) 133365 =
      (fun v => v.elim 1 (fun i => 133365-i.val)) := by
    funext v
    cases v <;> rfl
  have hw : LowJoinOrder.TrueWeightLE P LowJoinWeight.anchorCutoff := by
    apply (LowJoinWeight.trueWeight_iff (D:=LowJoinWeight.anchorCutoff) P).mpr
    rw [←weightEq, ←differentialWeightedDegree]
    exact weight
  have rank : LowJoinOrder.layerWidth*(LowJoinInventory.layerNeed-1)<LowJoinOrder.sourceRank :=
    LowJoinLayerSupply.actual
  exact count_of_data gate (LowJoinSharedCount.actual rank) excluded validOrder companion table safe
    (messages_of_family M F hi) rank P nonzero box hw active on book E small retained

end Checkpoint.LowJoin

end Merged_CP_LowJoinCount
