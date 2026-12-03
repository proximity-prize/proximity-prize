import ProximityPrize.SubmissionLower.CP_Batch_LowJoinGatePackets0_6aab87f31f0f1dee
import ProximityPrize.SubmissionLower.CP_LowJoinEndpointCore
import ProximityPrize.SubmissionLower.CP_LowJoinCount
import ProximityPrize.SubmissionLower.CP_LowJoinOrdinaryGeometry
import ProximityPrize.SubmissionLower.CP_Batch_LowJoinCachedReserve_1f04f2fd1119ae19
import ProximityPrize.SubmissionLower.Z6970H2307PointOrderBuckets
import ProximityPrize.SubmissionLower.Z6970H2307PackedFast
set_option Elab.async false

-- merge9 module CP_LowJoinGateDispatch
section Merged_CP_LowJoinGateDispatch

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 25000
set_option maxHeartbeats 4400000

namespace LowJoinGateQuote
open P3 (K)
open K1_13 (Row shape)
open LowJoinOrdinaryPrices (Messages SmallFactor ProperCut)
open ExpandedGate6970.Numeric
open scoped Polynomial

private theorem price_for
    {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : Messages w Γ s)
    (hceil : LowJoinOrder.layerWidth * (LowJoinOrdinaryPrices.layerNeed-1) < LowJoinOrder.sourceRank)
    (hf : SmallFactor f) (hon : ∀ γ∈Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0<l) (cut : ProperCut f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (i : Packet) (hp : packetOK (data i) (shape f)) :
    Γ.card ≤ LowJoinGateQuote.quote (data i) (shape f) + LowJoinSharedPrice.additiveBase (shape f) l +
      LowJoinSharedThirdCut.preciseFee (shape f) l := by
  fin_cases i
  · change packetOK ExpandedGate6970.H2307Data000.G (shape f) at hp
    exact ExpandedGate6970.H2307Data000.newPrice hm hceil hf hon hl cut chars hp.1 hp.2
  · change packetOK ExpandedGate6970.H2307Data001.G (shape f) at hp
    exact ExpandedGate6970.H2307Data001.newPrice hm hceil hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data002.G (shape f) at hp
    exact ExpandedGate6970.H2307Data002.newPrice hm hceil hf hon hl cut chars hp.1 hp.2
  · change packetOK ExpandedGate6970.H2307Data003.G (shape f) at hp
    exact ExpandedGate6970.H2307Data003.newPrice hm hceil hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data004.G (shape f) at hp
    exact ExpandedGate6970.H2307Data004.newPrice hm hceil hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data005.G (shape f) at hp
    exact ExpandedGate6970.H2307Data005.newPrice hm hceil hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data006.G (shape f) at hp
    exact ExpandedGate6970.H2307Data006.newPrice hm hceil hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data007.G (shape f) at hp
    exact ExpandedGate6970.H2307Data007.newPrice hm hceil hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data008.G (shape f) at hp
    exact ExpandedGate6970.H2307Data008.newPrice hm hceil hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data009.G (shape f) at hp
    exact ExpandedGate6970.H2307Data009.newPrice hm hceil hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data010.G (shape f) at hp
    exact ExpandedGate6970.H2307Data010.newPrice hm hceil hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data011.G (shape f) at hp
    exact ExpandedGate6970.H2307Data011.newPrice hm hceil hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data012.G (shape f) at hp
    exact ExpandedGate6970.H2307Data012.newPrice hm hceil hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data013.G (shape f) at hp
    exact ExpandedGate6970.H2307Data013.newPrice hm hceil hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data014.G (shape f) at hp
    exact ExpandedGate6970.H2307Data014.newPrice hm hceil hf hon hl cut chars hp.1 hp.2
  · change packetOK ExpandedGate6970.H2307Data015.G (shape f) at hp
    exact ExpandedGate6970.H2307Data015.newPrice hm hceil hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data016.G (shape f) at hp
    exact ExpandedGate6970.H2307Data016.newPrice hm hceil hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data017.G (shape f) at hp
    exact ExpandedGate6970.H2307Data017.newPrice hm hceil hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data018.G (shape f) at hp
    exact ExpandedGate6970.H2307Data018.newPrice hm hceil hf hon hl cut chars hp.1 hp.2
  · change packetOK ExpandedGate6970.H2307Data019.G (shape f) at hp
    exact ExpandedGate6970.H2307Data019.newPrice hm hceil hf hon hl cut chars hp.1 hp.2
  · change packetOK ExpandedGate6970.H2307Data020.G (shape f) at hp
    exact ExpandedGate6970.H2307Data020.newPrice hm hceil hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data021.G (shape f) at hp
    exact ExpandedGate6970.H2307Data021.newPrice hm hceil hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data022.G (shape f) at hp
    exact ExpandedGate6970.H2307Data022.newPrice hm hceil hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data023.G (shape f) at hp
    exact ExpandedGate6970.H2307Data023.newPrice hm hceil hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data024.G (shape f) at hp
    exact ExpandedGate6970.H2307Data024.newPrice hm hceil hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data025.G (shape f) at hp
    exact ExpandedGate6970.H2307Data025.newPrice hm hceil hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data026.G (shape f) at hp
    exact ExpandedGate6970.H2307Data026.newPrice hm hceil hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data027.G (shape f) at hp
    exact ExpandedGate6970.H2307Data027.newPrice hm hceil hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data028.G (shape f) at hp
    exact ExpandedGate6970.H2307Data028.newPrice hm hceil hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data029.G (shape f) at hp
    exact ExpandedGate6970.H2307Data029.newPrice hm hceil hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data030.G (shape f) at hp
    exact ExpandedGate6970.H2307Data030.newPrice hm hceil hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data031.G (shape f) at hp
    exact ExpandedGate6970.H2307Data031.newPrice hm hceil hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data032.G (shape f) at hp
    exact ExpandedGate6970.H2307Data032.newPrice hm hceil hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data033.G (shape f) at hp
    exact ExpandedGate6970.H2307Data033.newPrice hm hceil hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data034.G (shape f) at hp
    exact ExpandedGate6970.H2307Data034.newPrice hm hceil hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data035.G (shape f) at hp
    exact ExpandedGate6970.H2307Data035.newPrice hm hceil hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data036.G (shape f) at hp
    exact ExpandedGate6970.H2307Data036.newPrice hm hceil hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data037.G (shape f) at hp
    exact ExpandedGate6970.H2307Data037.newPrice hm hceil hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data038.G (shape f) at hp
    exact ExpandedGate6970.H2307Data038.newPrice hm hceil hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data039.G (shape f) at hp
    exact ExpandedGate6970.H2307Data039.newPrice hm hceil hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data040.G (shape f) at hp
    exact ExpandedGate6970.H2307Data040.newPrice hm hceil hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data041.G (shape f) at hp
    exact ExpandedGate6970.H2307Data041.newPrice hm hceil hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data042.G (shape f) at hp
    exact ExpandedGate6970.H2307Data042.newPrice hm hceil hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data043.G (shape f) at hp
    exact ExpandedGate6970.H2307Data043.newPrice hm hceil hf hon hl cut chars hp.1 hp.2
  · change packetOK ExpandedGate6970.H2307Data044.G (shape f) at hp
    exact ExpandedGate6970.H2307Data044.newPrice hm hceil hf hon hl cut chars hp.1 hp.2
  · change packetOK ExpandedGate6970.H2307Data045.G (shape f) at hp
    exact ExpandedGate6970.H2307Data045.newPrice hm hceil hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data046.G (shape f) at hp
    exact ExpandedGate6970.H2307Data046.newPrice hm hceil hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data047.G (shape f) at hp
    exact ExpandedGate6970.H2307Data047.newPrice hm hceil hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data048.G (shape f) at hp
    exact ExpandedGate6970.H2307Data048.newPrice hm hceil hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data049.G (shape f) at hp
    exact ExpandedGate6970.H2307Data049.newPrice hm hceil hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data050.G (shape f) at hp
    exact ExpandedGate6970.H2307Data050.newPrice hm hceil hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data051.G (shape f) at hp
    exact ExpandedGate6970.H2307Data051.newPrice hm hceil hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data052.G (shape f) at hp
    exact ExpandedGate6970.H2307Data052.newPrice hm hceil hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data053.G (shape f) at hp
    exact ExpandedGate6970.H2307Data053.newPrice hm hceil hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data054.G (shape f) at hp
    exact ExpandedGate6970.H2307Data054.newPrice hm hceil hf hon hl cut chars hp.1 hp.2
  · change packetOK ExpandedGate6970.H2307Data055.G (shape f) at hp
    exact ExpandedGate6970.H2307Data055.newPrice hm hceil hf hon hl cut chars hp.1 hp.2
  · change packetOK ExpandedGate6970.H2307Data056.G (shape f) at hp
    exact ExpandedGate6970.H2307Data056.newPrice hm hceil hf hon hl cut chars hp.1 hp.2
  · change packetOK ExpandedGate6970.H2307Data057.G (shape f) at hp
    exact ExpandedGate6970.H2307Data057.newPrice hm hceil hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data058.G (shape f) at hp
    exact ExpandedGate6970.H2307Data058.newPrice hm hceil hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data059.G (shape f) at hp
    exact ExpandedGate6970.H2307Data059.newPrice hm hceil hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data060.G (shape f) at hp
    exact ExpandedGate6970.H2307Data060.newPrice hm hceil hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data061.G (shape f) at hp
    exact ExpandedGate6970.H2307Data061.newPrice hm hceil hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data062.G (shape f) at hp
    exact ExpandedGate6970.H2307Data062.newPrice hm hceil hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data063.G (shape f) at hp
    exact ExpandedGate6970.H2307Data063.newPrice hm hceil hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data064.G (shape f) at hp
    exact ExpandedGate6970.H2307Data064.newPrice hm hceil hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data065.G (shape f) at hp
    exact ExpandedGate6970.H2307Data065.newPrice hm hceil hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data066.G (shape f) at hp
    exact ExpandedGate6970.H2307Data066.newPrice hm hceil hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data067.G (shape f) at hp
    exact ExpandedGate6970.H2307Data067.newPrice hm hceil hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data068.G (shape f) at hp
    exact ExpandedGate6970.H2307Data068.newPrice hm hceil hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data069.G (shape f) at hp
    exact ExpandedGate6970.H2307Data069.newPrice hm hceil hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data070.G (shape f) at hp
    exact ExpandedGate6970.H2307Data070.newPrice hm hceil hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data071.G (shape f) at hp
    exact ExpandedGate6970.H2307Data071.newPrice hm hceil hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data072.G (shape f) at hp
    exact ExpandedGate6970.H2307Data072.newPrice hm hceil hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data073.G (shape f) at hp
    exact ExpandedGate6970.H2307Data073.newPrice hm hceil hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data074.G (shape f) at hp
    exact ExpandedGate6970.H2307Data074.newPrice hm hceil hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data075.G (shape f) at hp
    exact ExpandedGate6970.H2307Data075.newPrice hm hceil hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data076.G (shape f) at hp
    exact ExpandedGate6970.H2307Data076.newPrice hm hceil hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data077.G (shape f) at hp
    exact ExpandedGate6970.H2307Data077.newPrice hm hceil hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data078.G (shape f) at hp
    exact ExpandedGate6970.H2307Data078.newPrice hm hceil hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data079.G (shape f) at hp
    exact ExpandedGate6970.H2307Data079.newPrice hm hceil hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data080.G (shape f) at hp
    exact ExpandedGate6970.H2307Data080.newPrice hm hceil hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data081.G (shape f) at hp
    exact ExpandedGate6970.H2307Data081.newPrice hm hceil hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data082.G (shape f) at hp
    exact ExpandedGate6970.H2307Data082.newPrice hm hceil hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data083.G (shape f) at hp
    exact ExpandedGate6970.H2307Data083.newPrice hm hceil hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data084.G (shape f) at hp
    exact ExpandedGate6970.H2307Data084.newPrice hm hceil hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data085.G (shape f) at hp
    exact ExpandedGate6970.H2307Data085.newPrice hm hceil hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data086.G (shape f) at hp
    exact ExpandedGate6970.H2307Data086.newPrice hm hceil hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data087.G (shape f) at hp
    exact ExpandedGate6970.H2307Data087.newPrice hm hceil hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data088.G (shape f) at hp
    exact ExpandedGate6970.H2307Data088.newPrice hm hceil hf hon hl cut chars hp.1 hp.2
  · change packetOK ExpandedGate6970.H2307Data089.G (shape f) at hp
    exact ExpandedGate6970.H2307Data089.newPrice hm hceil hf hon hl cut chars hp.1 hp.2
  · change packetOK ExpandedGate6970.H2307Data090.G (shape f) at hp
    exact ExpandedGate6970.H2307Data090.newPrice hm hceil hf hon hl cut chars hp.1 hp.2
  · change packetOK ExpandedGate6970.H2307Data091.G (shape f) at hp
    exact ExpandedGate6970.H2307Data091.newPrice hm hceil hf hon hl cut chars hp.1 hp.2
  · change packetOK ExpandedGate6970.H2307Data092.G (shape f) at hp
    exact ExpandedGate6970.H2307Data092.newPrice hm hceil hf hon hl cut chars hp.1 hp.2

theorem proof
    (hceil : LowJoinOrder.layerWidth * (LowJoinOrdinaryPrices.layerNeed-1) < LowJoinOrder.sourceRank) :
    Checkpoint.LowJoin.GateProof G Gated := by
  intro w Γ s f l hm hf hon hl cut chars k h
  cases key : select (shape f) with
  | none => simp [Gated,key] at h
  | some i =>
    have hp : packetOK (data i) (shape f) := by simpa [Gated,key] using h
    have hprice := price_for hm hceil hf hon hl cut chars i hp
    simp only [LowJoinOrdinaryCount.gatePrice, G, key]
    omega

end LowJoinGateQuote


#print axioms LowJoinGateQuote.proof

end Merged_CP_LowJoinGateDispatch

-- merge9 module CP_LowJoinFamily
section Merged_CP_LowJoinFamily

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Checkpoint.LowJoin

/-- All geometric and physical dependencies on the actual 69.71
family, leaving the explicit numeric route certificate. -/
theorem family_with_points
    (table : LowJoinAllocation.PointTable LowJoinCompanion.order LowJoinCompanion.book
      LowJoinGateQuote.G LowJoinGateQuote.Gated)
    {cap u del Γ} (M : P1.ModelAt cap u del) (F : P1.FamilyAt 179720 M Γ)
    (lo : 1 ≤ M.overhead) (hi : M.overhead ≤ 2294) :
    Γ.card ≤ 274779277239088019 :=
  family_with_tariffs (LowJoinGateQuote.proof LowJoinLayerSupply.actual)
    Height2307Count6970.exclusions
    (fun k x _ _ => Height2307Orders.order_valid k x)
    LowJoinCompanion.sound table LowJoinReserve.safe M F lo hi

end Checkpoint.LowJoin

end Merged_CP_LowJoinFamily
