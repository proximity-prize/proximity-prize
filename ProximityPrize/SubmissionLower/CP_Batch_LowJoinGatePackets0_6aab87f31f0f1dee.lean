import ProximityPrize.SubmissionLower.CP_LowJoinPointCheck
import ProximityPrize.SubmissionLower.Bundle6970_5d3988ade891a7ea

/- Transported from Checkpoint.LowJoinGatePackets0. -/
section PackedOriginalSource



set_option Elab.async false

section Pack_Z6970H2307GateData000Price

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

namespace ExpandedGate6970.H2307Data000

open P3 (K)
open K1_13 (Row shape)
open Low6969GateCell
open Low6969GateBilinear (tpOf opOf)
open ExpandedGate6970.Numeric
open scoped Polynomial

theorem newPrice {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : LowJoinOrdinaryPrices.Messages w Γ s) (hceil : LowJoinOrder.layerWidth * (LowJoinOrdinaryPrices.layerNeed-1) < LowJoinOrder.sourceRank)
    (hf : LowJoinOrdinaryPrices.SmallFactor f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : LowJoinOrdinaryPrices.ProperCut f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true)
    (hth : thOK (LowJoinGateQuote.rayO (shape f)) (Gt.mat G) = true) :
    Γ.card ≤ LowJoinGateQuote.quote G (shape f) + LowJoinSharedPrice.additiveBase (shape f) l +
      LowJoinSharedThirdCut.preciseFee (shape f) l := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hcx : 3 * (shape f).t ≤ (shape f).j := (K1_13_7_1.shape_chamber f).2
  have hmatrix : ∀ i k, (opOf (K1_13.chart 133451 (hiS G).chamber) (K1_13.chart 133452 (hiS G).chamber)).ray i k = Gt.mat G i k := by decide +kernel
  have h := LowJoinGateCell.price_O_precise hm hceil hf hon hl cut chars hcx G ok rfl rfl
    (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩
    (K1_13.chart 133451 (hiS G).chamber) (K1_13.chart 133452 (hiS G).chamber)
    hmatrix
    (LowJoinGateQuote.numO G (shape f)) DEN (Ax (LowJoinGateQuote.numO G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, LowJoinGateQuote.rayO, LowJoinGateQuote.numO] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (LowJoinGateQuote.hsum_of lv n length (by decide) hsum)
  simpa [LowJoinGateQuote.quote, show G.lift = true from rfl] using h

end ExpandedGate6970.H2307Data000
end Pack_Z6970H2307GateData000Price

section Pack_Z6970H2307GateData001Price

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

namespace ExpandedGate6970.H2307Data001

open P3 (K)
open K1_13 (Row shape)
open Low6969GateCell
open Low6969GateBilinear (tpOf opOf)
open ExpandedGate6970.Numeric
open scoped Polynomial

theorem newPrice {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : LowJoinOrdinaryPrices.Messages w Γ s) (hceil : LowJoinOrder.layerWidth * (LowJoinOrdinaryPrices.layerNeed-1) < LowJoinOrder.sourceRank)
    (hf : LowJoinOrdinaryPrices.SmallFactor f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : LowJoinOrdinaryPrices.ProperCut f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (LowJoinGateQuote.rayT (shape f)) (Gt.mat G) = true) :
    Γ.card ≤ LowJoinGateQuote.quote G (shape f) + LowJoinSharedPrice.additiveBase (shape f) l +
      LowJoinSharedThirdCut.preciseFee (shape f) l := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133446 (LowJoinOrdinaryPrices.bentLift 133446 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133447 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := LowJoinGateCell.price_T_precise hm hceil hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ LowJoinGateQuote.kT 133446
    (LowJoinOrdinaryPrices.bentLift 133446 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133447 (hiS G)).2
    (LowJoinOrdinaryPrices.bentLift LowJoinGateQuote.kT (shape f)).2 (LowJoinOrdinaryPrices.bentLift (LowJoinGateQuote.kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (LowJoinGateQuote.numT G (shape f)) DEN (Ax (LowJoinGateQuote.numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, LowJoinGateQuote.rayT, LowJoinGateQuote.numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (LowJoinGateQuote.hsum_of lv n length (by decide) hsum)
  simpa [LowJoinGateQuote.quote, show G.lift = false from rfl] using h

end ExpandedGate6970.H2307Data001
end Pack_Z6970H2307GateData001Price

section Pack_Z6970H2307GateData002Price

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

namespace ExpandedGate6970.H2307Data002

open P3 (K)
open K1_13 (Row shape)
open Low6969GateCell
open Low6969GateBilinear (tpOf opOf)
open ExpandedGate6970.Numeric
open scoped Polynomial

theorem newPrice {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : LowJoinOrdinaryPrices.Messages w Γ s) (hceil : LowJoinOrder.layerWidth * (LowJoinOrdinaryPrices.layerNeed-1) < LowJoinOrder.sourceRank)
    (hf : LowJoinOrdinaryPrices.SmallFactor f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : LowJoinOrdinaryPrices.ProperCut f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true)
    (hth : thOK (LowJoinGateQuote.rayO (shape f)) (Gt.mat G) = true) :
    Γ.card ≤ LowJoinGateQuote.quote G (shape f) + LowJoinSharedPrice.additiveBase (shape f) l +
      LowJoinSharedThirdCut.preciseFee (shape f) l := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hcx : 3 * (shape f).t ≤ (shape f).j := (K1_13_7_1.shape_chamber f).2
  have hmatrix : ∀ i k, (opOf (K1_13.chart 133451 (hiS G).chamber) (K1_13.chart 133452 (hiS G).chamber)).ray i k = Gt.mat G i k := by decide +kernel
  have h := LowJoinGateCell.price_O_precise hm hceil hf hon hl cut chars hcx G ok rfl rfl
    (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩
    (K1_13.chart 133451 (hiS G).chamber) (K1_13.chart 133452 (hiS G).chamber)
    hmatrix
    (LowJoinGateQuote.numO G (shape f)) DEN (Ax (LowJoinGateQuote.numO G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, LowJoinGateQuote.rayO, LowJoinGateQuote.numO] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (LowJoinGateQuote.hsum_of lv n length (by decide) hsum)
  simpa [LowJoinGateQuote.quote, show G.lift = true from rfl] using h

end ExpandedGate6970.H2307Data002
end Pack_Z6970H2307GateData002Price

section Pack_Z6970H2307GateData003Price

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

namespace ExpandedGate6970.H2307Data003

open P3 (K)
open K1_13 (Row shape)
open Low6969GateCell
open Low6969GateBilinear (tpOf opOf)
open ExpandedGate6970.Numeric
open scoped Polynomial

theorem newPrice {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : LowJoinOrdinaryPrices.Messages w Γ s) (hceil : LowJoinOrder.layerWidth * (LowJoinOrdinaryPrices.layerNeed-1) < LowJoinOrder.sourceRank)
    (hf : LowJoinOrdinaryPrices.SmallFactor f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : LowJoinOrdinaryPrices.ProperCut f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (LowJoinGateQuote.rayT (shape f)) (Gt.mat G) = true) :
    Γ.card ≤ LowJoinGateQuote.quote G (shape f) + LowJoinSharedPrice.additiveBase (shape f) l +
      LowJoinSharedThirdCut.preciseFee (shape f) l := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133446 (LowJoinOrdinaryPrices.bentLift 133446 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133447 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := LowJoinGateCell.price_T_precise hm hceil hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ LowJoinGateQuote.kT 133446
    (LowJoinOrdinaryPrices.bentLift 133446 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133447 (hiS G)).2
    (LowJoinOrdinaryPrices.bentLift LowJoinGateQuote.kT (shape f)).2 (LowJoinOrdinaryPrices.bentLift (LowJoinGateQuote.kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (LowJoinGateQuote.numT G (shape f)) DEN (Ax (LowJoinGateQuote.numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, LowJoinGateQuote.rayT, LowJoinGateQuote.numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (LowJoinGateQuote.hsum_of lv n length (by decide) hsum)
  simpa [LowJoinGateQuote.quote, show G.lift = false from rfl] using h

end ExpandedGate6970.H2307Data003
end Pack_Z6970H2307GateData003Price

section Pack_Z6970H2307GateData004Price

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

namespace ExpandedGate6970.H2307Data004

open P3 (K)
open K1_13 (Row shape)
open Low6969GateCell
open Low6969GateBilinear (tpOf opOf)
open ExpandedGate6970.Numeric
open scoped Polynomial

theorem newPrice {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : LowJoinOrdinaryPrices.Messages w Γ s) (hceil : LowJoinOrder.layerWidth * (LowJoinOrdinaryPrices.layerNeed-1) < LowJoinOrder.sourceRank)
    (hf : LowJoinOrdinaryPrices.SmallFactor f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : LowJoinOrdinaryPrices.ProperCut f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (LowJoinGateQuote.rayT (shape f)) (Gt.mat G) = true) :
    Γ.card ≤ LowJoinGateQuote.quote G (shape f) + LowJoinSharedPrice.additiveBase (shape f) l +
      LowJoinSharedThirdCut.preciseFee (shape f) l := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133446 (LowJoinOrdinaryPrices.bentLift 133446 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133447 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := LowJoinGateCell.price_T_precise hm hceil hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ LowJoinGateQuote.kT 133446
    (LowJoinOrdinaryPrices.bentLift 133446 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133447 (hiS G)).2
    (LowJoinOrdinaryPrices.bentLift LowJoinGateQuote.kT (shape f)).2 (LowJoinOrdinaryPrices.bentLift (LowJoinGateQuote.kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (LowJoinGateQuote.numT G (shape f)) DEN (Ax (LowJoinGateQuote.numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, LowJoinGateQuote.rayT, LowJoinGateQuote.numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (LowJoinGateQuote.hsum_of lv n length (by decide) hsum)
  simpa [LowJoinGateQuote.quote, show G.lift = false from rfl] using h

end ExpandedGate6970.H2307Data004
end Pack_Z6970H2307GateData004Price

section Pack_Z6970H2307GateData005Price

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

namespace ExpandedGate6970.H2307Data005

open P3 (K)
open K1_13 (Row shape)
open Low6969GateCell
open Low6969GateBilinear (tpOf opOf)
open ExpandedGate6970.Numeric
open scoped Polynomial

theorem newPrice {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : LowJoinOrdinaryPrices.Messages w Γ s) (hceil : LowJoinOrder.layerWidth * (LowJoinOrdinaryPrices.layerNeed-1) < LowJoinOrder.sourceRank)
    (hf : LowJoinOrdinaryPrices.SmallFactor f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : LowJoinOrdinaryPrices.ProperCut f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (LowJoinGateQuote.rayT (shape f)) (Gt.mat G) = true) :
    Γ.card ≤ LowJoinGateQuote.quote G (shape f) + LowJoinSharedPrice.additiveBase (shape f) l +
      LowJoinSharedThirdCut.preciseFee (shape f) l := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133446 (LowJoinOrdinaryPrices.bentLift 133446 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133447 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := LowJoinGateCell.price_T_precise hm hceil hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ LowJoinGateQuote.kT 133446
    (LowJoinOrdinaryPrices.bentLift 133446 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133447 (hiS G)).2
    (LowJoinOrdinaryPrices.bentLift LowJoinGateQuote.kT (shape f)).2 (LowJoinOrdinaryPrices.bentLift (LowJoinGateQuote.kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (LowJoinGateQuote.numT G (shape f)) DEN (Ax (LowJoinGateQuote.numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, LowJoinGateQuote.rayT, LowJoinGateQuote.numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (LowJoinGateQuote.hsum_of lv n length (by decide) hsum)
  simpa [LowJoinGateQuote.quote, show G.lift = false from rfl] using h

end ExpandedGate6970.H2307Data005
end Pack_Z6970H2307GateData005Price

section Pack_Z6970H2307GateData006Price

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

namespace ExpandedGate6970.H2307Data006

open P3 (K)
open K1_13 (Row shape)
open Low6969GateCell
open Low6969GateBilinear (tpOf opOf)
open ExpandedGate6970.Numeric
open scoped Polynomial

theorem newPrice {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : LowJoinOrdinaryPrices.Messages w Γ s) (hceil : LowJoinOrder.layerWidth * (LowJoinOrdinaryPrices.layerNeed-1) < LowJoinOrder.sourceRank)
    (hf : LowJoinOrdinaryPrices.SmallFactor f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : LowJoinOrdinaryPrices.ProperCut f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (LowJoinGateQuote.rayT (shape f)) (Gt.mat G) = true) :
    Γ.card ≤ LowJoinGateQuote.quote G (shape f) + LowJoinSharedPrice.additiveBase (shape f) l +
      LowJoinSharedThirdCut.preciseFee (shape f) l := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133446 (LowJoinOrdinaryPrices.bentLift 133446 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133447 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := LowJoinGateCell.price_T_precise hm hceil hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ LowJoinGateQuote.kT 133446
    (LowJoinOrdinaryPrices.bentLift 133446 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133447 (hiS G)).2
    (LowJoinOrdinaryPrices.bentLift LowJoinGateQuote.kT (shape f)).2 (LowJoinOrdinaryPrices.bentLift (LowJoinGateQuote.kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (LowJoinGateQuote.numT G (shape f)) DEN (Ax (LowJoinGateQuote.numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, LowJoinGateQuote.rayT, LowJoinGateQuote.numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (LowJoinGateQuote.hsum_of lv n length (by decide) hsum)
  simpa [LowJoinGateQuote.quote, show G.lift = false from rfl] using h

end ExpandedGate6970.H2307Data006
end Pack_Z6970H2307GateData006Price

section Pack_Z6970H2307GateData007Price

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

namespace ExpandedGate6970.H2307Data007

open P3 (K)
open K1_13 (Row shape)
open Low6969GateCell
open Low6969GateBilinear (tpOf opOf)
open ExpandedGate6970.Numeric
open scoped Polynomial

theorem newPrice {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : LowJoinOrdinaryPrices.Messages w Γ s) (hceil : LowJoinOrder.layerWidth * (LowJoinOrdinaryPrices.layerNeed-1) < LowJoinOrder.sourceRank)
    (hf : LowJoinOrdinaryPrices.SmallFactor f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : LowJoinOrdinaryPrices.ProperCut f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (LowJoinGateQuote.rayT (shape f)) (Gt.mat G) = true) :
    Γ.card ≤ LowJoinGateQuote.quote G (shape f) + LowJoinSharedPrice.additiveBase (shape f) l +
      LowJoinSharedThirdCut.preciseFee (shape f) l := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133446 (LowJoinOrdinaryPrices.bentLift 133446 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133447 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := LowJoinGateCell.price_T_precise hm hceil hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ LowJoinGateQuote.kT 133446
    (LowJoinOrdinaryPrices.bentLift 133446 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133447 (hiS G)).2
    (LowJoinOrdinaryPrices.bentLift LowJoinGateQuote.kT (shape f)).2 (LowJoinOrdinaryPrices.bentLift (LowJoinGateQuote.kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (LowJoinGateQuote.numT G (shape f)) DEN (Ax (LowJoinGateQuote.numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, LowJoinGateQuote.rayT, LowJoinGateQuote.numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (LowJoinGateQuote.hsum_of lv n length (by decide) hsum)
  simpa [LowJoinGateQuote.quote, show G.lift = false from rfl] using h

end ExpandedGate6970.H2307Data007
end Pack_Z6970H2307GateData007Price

section Pack_Z6970H2307GateData008Price

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

namespace ExpandedGate6970.H2307Data008

open P3 (K)
open K1_13 (Row shape)
open Low6969GateCell
open Low6969GateBilinear (tpOf opOf)
open ExpandedGate6970.Numeric
open scoped Polynomial

theorem newPrice {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : LowJoinOrdinaryPrices.Messages w Γ s) (hceil : LowJoinOrder.layerWidth * (LowJoinOrdinaryPrices.layerNeed-1) < LowJoinOrder.sourceRank)
    (hf : LowJoinOrdinaryPrices.SmallFactor f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : LowJoinOrdinaryPrices.ProperCut f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (LowJoinGateQuote.rayT (shape f)) (Gt.mat G) = true) :
    Γ.card ≤ LowJoinGateQuote.quote G (shape f) + LowJoinSharedPrice.additiveBase (shape f) l +
      LowJoinSharedThirdCut.preciseFee (shape f) l := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133446 (LowJoinOrdinaryPrices.bentLift 133446 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133447 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := LowJoinGateCell.price_T_precise hm hceil hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ LowJoinGateQuote.kT 133446
    (LowJoinOrdinaryPrices.bentLift 133446 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133447 (hiS G)).2
    (LowJoinOrdinaryPrices.bentLift LowJoinGateQuote.kT (shape f)).2 (LowJoinOrdinaryPrices.bentLift (LowJoinGateQuote.kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (LowJoinGateQuote.numT G (shape f)) DEN (Ax (LowJoinGateQuote.numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, LowJoinGateQuote.rayT, LowJoinGateQuote.numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (LowJoinGateQuote.hsum_of lv n length (by decide) hsum)
  simpa [LowJoinGateQuote.quote, show G.lift = false from rfl] using h

end ExpandedGate6970.H2307Data008
end Pack_Z6970H2307GateData008Price

section Pack_Z6970H2307GateData009Price

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

namespace ExpandedGate6970.H2307Data009

open P3 (K)
open K1_13 (Row shape)
open Low6969GateCell
open Low6969GateBilinear (tpOf opOf)
open ExpandedGate6970.Numeric
open scoped Polynomial

theorem newPrice {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : LowJoinOrdinaryPrices.Messages w Γ s) (hceil : LowJoinOrder.layerWidth * (LowJoinOrdinaryPrices.layerNeed-1) < LowJoinOrder.sourceRank)
    (hf : LowJoinOrdinaryPrices.SmallFactor f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : LowJoinOrdinaryPrices.ProperCut f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (LowJoinGateQuote.rayT (shape f)) (Gt.mat G) = true) :
    Γ.card ≤ LowJoinGateQuote.quote G (shape f) + LowJoinSharedPrice.additiveBase (shape f) l +
      LowJoinSharedThirdCut.preciseFee (shape f) l := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133446 (LowJoinOrdinaryPrices.bentLift 133446 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133447 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := LowJoinGateCell.price_T_precise hm hceil hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ LowJoinGateQuote.kT 133446
    (LowJoinOrdinaryPrices.bentLift 133446 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133447 (hiS G)).2
    (LowJoinOrdinaryPrices.bentLift LowJoinGateQuote.kT (shape f)).2 (LowJoinOrdinaryPrices.bentLift (LowJoinGateQuote.kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (LowJoinGateQuote.numT G (shape f)) DEN (Ax (LowJoinGateQuote.numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, LowJoinGateQuote.rayT, LowJoinGateQuote.numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (LowJoinGateQuote.hsum_of lv n length (by decide) hsum)
  simpa [LowJoinGateQuote.quote, show G.lift = false from rfl] using h

end ExpandedGate6970.H2307Data009
end Pack_Z6970H2307GateData009Price

section Pack_Z6970H2307GateData010Price

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

namespace ExpandedGate6970.H2307Data010

open P3 (K)
open K1_13 (Row shape)
open Low6969GateCell
open Low6969GateBilinear (tpOf opOf)
open ExpandedGate6970.Numeric
open scoped Polynomial

theorem newPrice {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : LowJoinOrdinaryPrices.Messages w Γ s) (hceil : LowJoinOrder.layerWidth * (LowJoinOrdinaryPrices.layerNeed-1) < LowJoinOrder.sourceRank)
    (hf : LowJoinOrdinaryPrices.SmallFactor f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : LowJoinOrdinaryPrices.ProperCut f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (LowJoinGateQuote.rayT (shape f)) (Gt.mat G) = true) :
    Γ.card ≤ LowJoinGateQuote.quote G (shape f) + LowJoinSharedPrice.additiveBase (shape f) l +
      LowJoinSharedThirdCut.preciseFee (shape f) l := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133446 (LowJoinOrdinaryPrices.bentLift 133446 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133447 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := LowJoinGateCell.price_T_precise hm hceil hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ LowJoinGateQuote.kT 133446
    (LowJoinOrdinaryPrices.bentLift 133446 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133447 (hiS G)).2
    (LowJoinOrdinaryPrices.bentLift LowJoinGateQuote.kT (shape f)).2 (LowJoinOrdinaryPrices.bentLift (LowJoinGateQuote.kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (LowJoinGateQuote.numT G (shape f)) DEN (Ax (LowJoinGateQuote.numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, LowJoinGateQuote.rayT, LowJoinGateQuote.numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (LowJoinGateQuote.hsum_of lv n length (by decide) hsum)
  simpa [LowJoinGateQuote.quote, show G.lift = false from rfl] using h

end ExpandedGate6970.H2307Data010
end Pack_Z6970H2307GateData010Price

section Pack_Z6970H2307GateData011Price

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

namespace ExpandedGate6970.H2307Data011

open P3 (K)
open K1_13 (Row shape)
open Low6969GateCell
open Low6969GateBilinear (tpOf opOf)
open ExpandedGate6970.Numeric
open scoped Polynomial

theorem newPrice {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : LowJoinOrdinaryPrices.Messages w Γ s) (hceil : LowJoinOrder.layerWidth * (LowJoinOrdinaryPrices.layerNeed-1) < LowJoinOrder.sourceRank)
    (hf : LowJoinOrdinaryPrices.SmallFactor f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : LowJoinOrdinaryPrices.ProperCut f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (LowJoinGateQuote.rayT (shape f)) (Gt.mat G) = true) :
    Γ.card ≤ LowJoinGateQuote.quote G (shape f) + LowJoinSharedPrice.additiveBase (shape f) l +
      LowJoinSharedThirdCut.preciseFee (shape f) l := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133446 (LowJoinOrdinaryPrices.bentLift 133446 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133447 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := LowJoinGateCell.price_T_precise hm hceil hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ LowJoinGateQuote.kT 133446
    (LowJoinOrdinaryPrices.bentLift 133446 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133447 (hiS G)).2
    (LowJoinOrdinaryPrices.bentLift LowJoinGateQuote.kT (shape f)).2 (LowJoinOrdinaryPrices.bentLift (LowJoinGateQuote.kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (LowJoinGateQuote.numT G (shape f)) DEN (Ax (LowJoinGateQuote.numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, LowJoinGateQuote.rayT, LowJoinGateQuote.numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (LowJoinGateQuote.hsum_of lv n length (by decide) hsum)
  simpa [LowJoinGateQuote.quote, show G.lift = false from rfl] using h

end ExpandedGate6970.H2307Data011
end Pack_Z6970H2307GateData011Price

section Pack_Z6970H2307GateData012Price

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

namespace ExpandedGate6970.H2307Data012

open P3 (K)
open K1_13 (Row shape)
open Low6969GateCell
open Low6969GateBilinear (tpOf opOf)
open ExpandedGate6970.Numeric
open scoped Polynomial

theorem newPrice {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : LowJoinOrdinaryPrices.Messages w Γ s) (hceil : LowJoinOrder.layerWidth * (LowJoinOrdinaryPrices.layerNeed-1) < LowJoinOrder.sourceRank)
    (hf : LowJoinOrdinaryPrices.SmallFactor f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : LowJoinOrdinaryPrices.ProperCut f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (LowJoinGateQuote.rayT (shape f)) (Gt.mat G) = true) :
    Γ.card ≤ LowJoinGateQuote.quote G (shape f) + LowJoinSharedPrice.additiveBase (shape f) l +
      LowJoinSharedThirdCut.preciseFee (shape f) l := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133446 (LowJoinOrdinaryPrices.bentLift 133446 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133447 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := LowJoinGateCell.price_T_precise hm hceil hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ LowJoinGateQuote.kT 133446
    (LowJoinOrdinaryPrices.bentLift 133446 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133447 (hiS G)).2
    (LowJoinOrdinaryPrices.bentLift LowJoinGateQuote.kT (shape f)).2 (LowJoinOrdinaryPrices.bentLift (LowJoinGateQuote.kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (LowJoinGateQuote.numT G (shape f)) DEN (Ax (LowJoinGateQuote.numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, LowJoinGateQuote.rayT, LowJoinGateQuote.numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (LowJoinGateQuote.hsum_of lv n length (by decide) hsum)
  simpa [LowJoinGateQuote.quote, show G.lift = false from rfl] using h

end ExpandedGate6970.H2307Data012
end Pack_Z6970H2307GateData012Price

section Pack_Z6970H2307GateData013Price

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

namespace ExpandedGate6970.H2307Data013

open P3 (K)
open K1_13 (Row shape)
open Low6969GateCell
open Low6969GateBilinear (tpOf opOf)
open ExpandedGate6970.Numeric
open scoped Polynomial

theorem newPrice {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : LowJoinOrdinaryPrices.Messages w Γ s) (hceil : LowJoinOrder.layerWidth * (LowJoinOrdinaryPrices.layerNeed-1) < LowJoinOrder.sourceRank)
    (hf : LowJoinOrdinaryPrices.SmallFactor f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : LowJoinOrdinaryPrices.ProperCut f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (LowJoinGateQuote.rayT (shape f)) (Gt.mat G) = true) :
    Γ.card ≤ LowJoinGateQuote.quote G (shape f) + LowJoinSharedPrice.additiveBase (shape f) l +
      LowJoinSharedThirdCut.preciseFee (shape f) l := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133446 (LowJoinOrdinaryPrices.bentLift 133446 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133447 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := LowJoinGateCell.price_T_precise hm hceil hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ LowJoinGateQuote.kT 133446
    (LowJoinOrdinaryPrices.bentLift 133446 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133447 (hiS G)).2
    (LowJoinOrdinaryPrices.bentLift LowJoinGateQuote.kT (shape f)).2 (LowJoinOrdinaryPrices.bentLift (LowJoinGateQuote.kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (LowJoinGateQuote.numT G (shape f)) DEN (Ax (LowJoinGateQuote.numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, LowJoinGateQuote.rayT, LowJoinGateQuote.numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (LowJoinGateQuote.hsum_of lv n length (by decide) hsum)
  simpa [LowJoinGateQuote.quote, show G.lift = false from rfl] using h

end ExpandedGate6970.H2307Data013
end Pack_Z6970H2307GateData013Price

section Pack_Z6970H2307GateData014Price

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

namespace ExpandedGate6970.H2307Data014

open P3 (K)
open K1_13 (Row shape)
open Low6969GateCell
open Low6969GateBilinear (tpOf opOf)
open ExpandedGate6970.Numeric
open scoped Polynomial

theorem newPrice {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : LowJoinOrdinaryPrices.Messages w Γ s) (hceil : LowJoinOrder.layerWidth * (LowJoinOrdinaryPrices.layerNeed-1) < LowJoinOrder.sourceRank)
    (hf : LowJoinOrdinaryPrices.SmallFactor f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : LowJoinOrdinaryPrices.ProperCut f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true)
    (hth : thOK (LowJoinGateQuote.rayO (shape f)) (Gt.mat G) = true) :
    Γ.card ≤ LowJoinGateQuote.quote G (shape f) + LowJoinSharedPrice.additiveBase (shape f) l +
      LowJoinSharedThirdCut.preciseFee (shape f) l := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hcx : 3 * (shape f).t ≤ (shape f).j := (K1_13_7_1.shape_chamber f).2
  have hmatrix : ∀ i k, (opOf (K1_13.chart 133451 (hiS G).chamber) (K1_13.chart 133452 (hiS G).chamber)).ray i k = Gt.mat G i k := by decide +kernel
  have h := LowJoinGateCell.price_O_precise hm hceil hf hon hl cut chars hcx G ok rfl rfl
    (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩
    (K1_13.chart 133451 (hiS G).chamber) (K1_13.chart 133452 (hiS G).chamber)
    hmatrix
    (LowJoinGateQuote.numO G (shape f)) DEN (Ax (LowJoinGateQuote.numO G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, LowJoinGateQuote.rayO, LowJoinGateQuote.numO] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (LowJoinGateQuote.hsum_of lv n length (by decide) hsum)
  simpa [LowJoinGateQuote.quote, show G.lift = true from rfl] using h

end ExpandedGate6970.H2307Data014
end Pack_Z6970H2307GateData014Price

section Pack_Z6970H2307GateData015Price

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

namespace ExpandedGate6970.H2307Data015

open P3 (K)
open K1_13 (Row shape)
open Low6969GateCell
open Low6969GateBilinear (tpOf opOf)
open ExpandedGate6970.Numeric
open scoped Polynomial

theorem newPrice {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : LowJoinOrdinaryPrices.Messages w Γ s) (hceil : LowJoinOrder.layerWidth * (LowJoinOrdinaryPrices.layerNeed-1) < LowJoinOrder.sourceRank)
    (hf : LowJoinOrdinaryPrices.SmallFactor f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : LowJoinOrdinaryPrices.ProperCut f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (LowJoinGateQuote.rayT (shape f)) (Gt.mat G) = true) :
    Γ.card ≤ LowJoinGateQuote.quote G (shape f) + LowJoinSharedPrice.additiveBase (shape f) l +
      LowJoinSharedThirdCut.preciseFee (shape f) l := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133446 (LowJoinOrdinaryPrices.bentLift 133446 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133447 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := LowJoinGateCell.price_T_precise hm hceil hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ LowJoinGateQuote.kT 133446
    (LowJoinOrdinaryPrices.bentLift 133446 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133447 (hiS G)).2
    (LowJoinOrdinaryPrices.bentLift LowJoinGateQuote.kT (shape f)).2 (LowJoinOrdinaryPrices.bentLift (LowJoinGateQuote.kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (LowJoinGateQuote.numT G (shape f)) DEN (Ax (LowJoinGateQuote.numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, LowJoinGateQuote.rayT, LowJoinGateQuote.numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (LowJoinGateQuote.hsum_of lv n length (by decide) hsum)
  simpa [LowJoinGateQuote.quote, show G.lift = false from rfl] using h

end ExpandedGate6970.H2307Data015
end Pack_Z6970H2307GateData015Price

section Pack_Z6970H2307GateData016Price

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

namespace ExpandedGate6970.H2307Data016

open P3 (K)
open K1_13 (Row shape)
open Low6969GateCell
open Low6969GateBilinear (tpOf opOf)
open ExpandedGate6970.Numeric
open scoped Polynomial

theorem newPrice {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : LowJoinOrdinaryPrices.Messages w Γ s) (hceil : LowJoinOrder.layerWidth * (LowJoinOrdinaryPrices.layerNeed-1) < LowJoinOrder.sourceRank)
    (hf : LowJoinOrdinaryPrices.SmallFactor f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : LowJoinOrdinaryPrices.ProperCut f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (LowJoinGateQuote.rayT (shape f)) (Gt.mat G) = true) :
    Γ.card ≤ LowJoinGateQuote.quote G (shape f) + LowJoinSharedPrice.additiveBase (shape f) l +
      LowJoinSharedThirdCut.preciseFee (shape f) l := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133446 (LowJoinOrdinaryPrices.bentLift 133446 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133447 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := LowJoinGateCell.price_T_precise hm hceil hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ LowJoinGateQuote.kT 133446
    (LowJoinOrdinaryPrices.bentLift 133446 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133447 (hiS G)).2
    (LowJoinOrdinaryPrices.bentLift LowJoinGateQuote.kT (shape f)).2 (LowJoinOrdinaryPrices.bentLift (LowJoinGateQuote.kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (LowJoinGateQuote.numT G (shape f)) DEN (Ax (LowJoinGateQuote.numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, LowJoinGateQuote.rayT, LowJoinGateQuote.numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (LowJoinGateQuote.hsum_of lv n length (by decide) hsum)
  simpa [LowJoinGateQuote.quote, show G.lift = false from rfl] using h

end ExpandedGate6970.H2307Data016
end Pack_Z6970H2307GateData016Price

section Pack_Z6970H2307GateData017Price

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

namespace ExpandedGate6970.H2307Data017

open P3 (K)
open K1_13 (Row shape)
open Low6969GateCell
open Low6969GateBilinear (tpOf opOf)
open ExpandedGate6970.Numeric
open scoped Polynomial

theorem newPrice {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : LowJoinOrdinaryPrices.Messages w Γ s) (hceil : LowJoinOrder.layerWidth * (LowJoinOrdinaryPrices.layerNeed-1) < LowJoinOrder.sourceRank)
    (hf : LowJoinOrdinaryPrices.SmallFactor f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : LowJoinOrdinaryPrices.ProperCut f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (LowJoinGateQuote.rayT (shape f)) (Gt.mat G) = true) :
    Γ.card ≤ LowJoinGateQuote.quote G (shape f) + LowJoinSharedPrice.additiveBase (shape f) l +
      LowJoinSharedThirdCut.preciseFee (shape f) l := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133446 (LowJoinOrdinaryPrices.bentLift 133446 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133447 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := LowJoinGateCell.price_T_precise hm hceil hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ LowJoinGateQuote.kT 133446
    (LowJoinOrdinaryPrices.bentLift 133446 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133447 (hiS G)).2
    (LowJoinOrdinaryPrices.bentLift LowJoinGateQuote.kT (shape f)).2 (LowJoinOrdinaryPrices.bentLift (LowJoinGateQuote.kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (LowJoinGateQuote.numT G (shape f)) DEN (Ax (LowJoinGateQuote.numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, LowJoinGateQuote.rayT, LowJoinGateQuote.numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (LowJoinGateQuote.hsum_of lv n length (by decide) hsum)
  simpa [LowJoinGateQuote.quote, show G.lift = false from rfl] using h

end ExpandedGate6970.H2307Data017
end Pack_Z6970H2307GateData017Price

section Pack_Z6970H2307GateData018Price

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

namespace ExpandedGate6970.H2307Data018

open P3 (K)
open K1_13 (Row shape)
open Low6969GateCell
open Low6969GateBilinear (tpOf opOf)
open ExpandedGate6970.Numeric
open scoped Polynomial

theorem newPrice {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : LowJoinOrdinaryPrices.Messages w Γ s) (hceil : LowJoinOrder.layerWidth * (LowJoinOrdinaryPrices.layerNeed-1) < LowJoinOrder.sourceRank)
    (hf : LowJoinOrdinaryPrices.SmallFactor f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : LowJoinOrdinaryPrices.ProperCut f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true)
    (hth : thOK (LowJoinGateQuote.rayO (shape f)) (Gt.mat G) = true) :
    Γ.card ≤ LowJoinGateQuote.quote G (shape f) + LowJoinSharedPrice.additiveBase (shape f) l +
      LowJoinSharedThirdCut.preciseFee (shape f) l := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hcx : 3 * (shape f).t ≤ (shape f).j := (K1_13_7_1.shape_chamber f).2
  have hmatrix : ∀ i k, (opOf (K1_13.chart 133451 (hiS G).chamber) (K1_13.chart 133452 (hiS G).chamber)).ray i k = Gt.mat G i k := by decide +kernel
  have h := LowJoinGateCell.price_O_precise hm hceil hf hon hl cut chars hcx G ok rfl rfl
    (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩
    (K1_13.chart 133451 (hiS G).chamber) (K1_13.chart 133452 (hiS G).chamber)
    hmatrix
    (LowJoinGateQuote.numO G (shape f)) DEN (Ax (LowJoinGateQuote.numO G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, LowJoinGateQuote.rayO, LowJoinGateQuote.numO] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (LowJoinGateQuote.hsum_of lv n length (by decide) hsum)
  simpa [LowJoinGateQuote.quote, show G.lift = true from rfl] using h

end ExpandedGate6970.H2307Data018
end Pack_Z6970H2307GateData018Price

section Pack_Z6970H2307GateData019Price

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

namespace ExpandedGate6970.H2307Data019

open P3 (K)
open K1_13 (Row shape)
open Low6969GateCell
open Low6969GateBilinear (tpOf opOf)
open ExpandedGate6970.Numeric
open scoped Polynomial

theorem newPrice {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : LowJoinOrdinaryPrices.Messages w Γ s) (hceil : LowJoinOrder.layerWidth * (LowJoinOrdinaryPrices.layerNeed-1) < LowJoinOrder.sourceRank)
    (hf : LowJoinOrdinaryPrices.SmallFactor f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : LowJoinOrdinaryPrices.ProperCut f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true)
    (hth : thOK (LowJoinGateQuote.rayO (shape f)) (Gt.mat G) = true) :
    Γ.card ≤ LowJoinGateQuote.quote G (shape f) + LowJoinSharedPrice.additiveBase (shape f) l +
      LowJoinSharedThirdCut.preciseFee (shape f) l := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hcx : 3 * (shape f).t ≤ (shape f).j := (K1_13_7_1.shape_chamber f).2
  have hmatrix : ∀ i k, (opOf (K1_13.chart 133451 (hiS G).chamber) (K1_13.chart 133452 (hiS G).chamber)).ray i k = Gt.mat G i k := by decide +kernel
  have h := LowJoinGateCell.price_O_precise hm hceil hf hon hl cut chars hcx G ok rfl rfl
    (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩
    (K1_13.chart 133451 (hiS G).chamber) (K1_13.chart 133452 (hiS G).chamber)
    hmatrix
    (LowJoinGateQuote.numO G (shape f)) DEN (Ax (LowJoinGateQuote.numO G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, LowJoinGateQuote.rayO, LowJoinGateQuote.numO] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (LowJoinGateQuote.hsum_of lv n length (by decide) hsum)
  simpa [LowJoinGateQuote.quote, show G.lift = true from rfl] using h

end ExpandedGate6970.H2307Data019
end Pack_Z6970H2307GateData019Price

section Pack_Z6970H2307GateData020Price

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

namespace ExpandedGate6970.H2307Data020

open P3 (K)
open K1_13 (Row shape)
open Low6969GateCell
open Low6969GateBilinear (tpOf opOf)
open ExpandedGate6970.Numeric
open scoped Polynomial

theorem newPrice {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : LowJoinOrdinaryPrices.Messages w Γ s) (hceil : LowJoinOrder.layerWidth * (LowJoinOrdinaryPrices.layerNeed-1) < LowJoinOrder.sourceRank)
    (hf : LowJoinOrdinaryPrices.SmallFactor f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : LowJoinOrdinaryPrices.ProperCut f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (LowJoinGateQuote.rayT (shape f)) (Gt.mat G) = true) :
    Γ.card ≤ LowJoinGateQuote.quote G (shape f) + LowJoinSharedPrice.additiveBase (shape f) l +
      LowJoinSharedThirdCut.preciseFee (shape f) l := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133446 (LowJoinOrdinaryPrices.bentLift 133446 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133447 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := LowJoinGateCell.price_T_precise hm hceil hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ LowJoinGateQuote.kT 133446
    (LowJoinOrdinaryPrices.bentLift 133446 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133447 (hiS G)).2
    (LowJoinOrdinaryPrices.bentLift LowJoinGateQuote.kT (shape f)).2 (LowJoinOrdinaryPrices.bentLift (LowJoinGateQuote.kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (LowJoinGateQuote.numT G (shape f)) DEN (Ax (LowJoinGateQuote.numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, LowJoinGateQuote.rayT, LowJoinGateQuote.numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (LowJoinGateQuote.hsum_of lv n length (by decide) hsum)
  simpa [LowJoinGateQuote.quote, show G.lift = false from rfl] using h

end ExpandedGate6970.H2307Data020
end Pack_Z6970H2307GateData020Price

section Pack_Z6970H2307GateData021Price

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

namespace ExpandedGate6970.H2307Data021

open P3 (K)
open K1_13 (Row shape)
open Low6969GateCell
open Low6969GateBilinear (tpOf opOf)
open ExpandedGate6970.Numeric
open scoped Polynomial

theorem newPrice {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : LowJoinOrdinaryPrices.Messages w Γ s) (hceil : LowJoinOrder.layerWidth * (LowJoinOrdinaryPrices.layerNeed-1) < LowJoinOrder.sourceRank)
    (hf : LowJoinOrdinaryPrices.SmallFactor f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : LowJoinOrdinaryPrices.ProperCut f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (LowJoinGateQuote.rayT (shape f)) (Gt.mat G) = true) :
    Γ.card ≤ LowJoinGateQuote.quote G (shape f) + LowJoinSharedPrice.additiveBase (shape f) l +
      LowJoinSharedThirdCut.preciseFee (shape f) l := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133446 (LowJoinOrdinaryPrices.bentLift 133446 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133447 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := LowJoinGateCell.price_T_precise hm hceil hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ LowJoinGateQuote.kT 133446
    (LowJoinOrdinaryPrices.bentLift 133446 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133447 (hiS G)).2
    (LowJoinOrdinaryPrices.bentLift LowJoinGateQuote.kT (shape f)).2 (LowJoinOrdinaryPrices.bentLift (LowJoinGateQuote.kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (LowJoinGateQuote.numT G (shape f)) DEN (Ax (LowJoinGateQuote.numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, LowJoinGateQuote.rayT, LowJoinGateQuote.numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (LowJoinGateQuote.hsum_of lv n length (by decide) hsum)
  simpa [LowJoinGateQuote.quote, show G.lift = false from rfl] using h

end ExpandedGate6970.H2307Data021
end Pack_Z6970H2307GateData021Price

section Pack_Z6970H2307GateData022Price

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

namespace ExpandedGate6970.H2307Data022

open P3 (K)
open K1_13 (Row shape)
open Low6969GateCell
open Low6969GateBilinear (tpOf opOf)
open ExpandedGate6970.Numeric
open scoped Polynomial

theorem newPrice {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : LowJoinOrdinaryPrices.Messages w Γ s) (hceil : LowJoinOrder.layerWidth * (LowJoinOrdinaryPrices.layerNeed-1) < LowJoinOrder.sourceRank)
    (hf : LowJoinOrdinaryPrices.SmallFactor f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : LowJoinOrdinaryPrices.ProperCut f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (LowJoinGateQuote.rayT (shape f)) (Gt.mat G) = true) :
    Γ.card ≤ LowJoinGateQuote.quote G (shape f) + LowJoinSharedPrice.additiveBase (shape f) l +
      LowJoinSharedThirdCut.preciseFee (shape f) l := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133446 (LowJoinOrdinaryPrices.bentLift 133446 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133447 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := LowJoinGateCell.price_T_precise hm hceil hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ LowJoinGateQuote.kT 133446
    (LowJoinOrdinaryPrices.bentLift 133446 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133447 (hiS G)).2
    (LowJoinOrdinaryPrices.bentLift LowJoinGateQuote.kT (shape f)).2 (LowJoinOrdinaryPrices.bentLift (LowJoinGateQuote.kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (LowJoinGateQuote.numT G (shape f)) DEN (Ax (LowJoinGateQuote.numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, LowJoinGateQuote.rayT, LowJoinGateQuote.numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (LowJoinGateQuote.hsum_of lv n length (by decide) hsum)
  simpa [LowJoinGateQuote.quote, show G.lift = false from rfl] using h

end ExpandedGate6970.H2307Data022
end Pack_Z6970H2307GateData022Price

section Pack_Z6970H2307GateData023Price

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

namespace ExpandedGate6970.H2307Data023

open P3 (K)
open K1_13 (Row shape)
open Low6969GateCell
open Low6969GateBilinear (tpOf opOf)
open ExpandedGate6970.Numeric
open scoped Polynomial

theorem newPrice {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : LowJoinOrdinaryPrices.Messages w Γ s) (hceil : LowJoinOrder.layerWidth * (LowJoinOrdinaryPrices.layerNeed-1) < LowJoinOrder.sourceRank)
    (hf : LowJoinOrdinaryPrices.SmallFactor f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : LowJoinOrdinaryPrices.ProperCut f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (LowJoinGateQuote.rayT (shape f)) (Gt.mat G) = true) :
    Γ.card ≤ LowJoinGateQuote.quote G (shape f) + LowJoinSharedPrice.additiveBase (shape f) l +
      LowJoinSharedThirdCut.preciseFee (shape f) l := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133446 (LowJoinOrdinaryPrices.bentLift 133446 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133447 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := LowJoinGateCell.price_T_precise hm hceil hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ LowJoinGateQuote.kT 133446
    (LowJoinOrdinaryPrices.bentLift 133446 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133447 (hiS G)).2
    (LowJoinOrdinaryPrices.bentLift LowJoinGateQuote.kT (shape f)).2 (LowJoinOrdinaryPrices.bentLift (LowJoinGateQuote.kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (LowJoinGateQuote.numT G (shape f)) DEN (Ax (LowJoinGateQuote.numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, LowJoinGateQuote.rayT, LowJoinGateQuote.numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (LowJoinGateQuote.hsum_of lv n length (by decide) hsum)
  simpa [LowJoinGateQuote.quote, show G.lift = false from rfl] using h

end ExpandedGate6970.H2307Data023
end Pack_Z6970H2307GateData023Price

section Pack_Z6970H2307GateData024Price

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

namespace ExpandedGate6970.H2307Data024

open P3 (K)
open K1_13 (Row shape)
open Low6969GateCell
open Low6969GateBilinear (tpOf opOf)
open ExpandedGate6970.Numeric
open scoped Polynomial

theorem newPrice {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : LowJoinOrdinaryPrices.Messages w Γ s) (hceil : LowJoinOrder.layerWidth * (LowJoinOrdinaryPrices.layerNeed-1) < LowJoinOrder.sourceRank)
    (hf : LowJoinOrdinaryPrices.SmallFactor f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : LowJoinOrdinaryPrices.ProperCut f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (LowJoinGateQuote.rayT (shape f)) (Gt.mat G) = true) :
    Γ.card ≤ LowJoinGateQuote.quote G (shape f) + LowJoinSharedPrice.additiveBase (shape f) l +
      LowJoinSharedThirdCut.preciseFee (shape f) l := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133446 (LowJoinOrdinaryPrices.bentLift 133446 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133447 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := LowJoinGateCell.price_T_precise hm hceil hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ LowJoinGateQuote.kT 133446
    (LowJoinOrdinaryPrices.bentLift 133446 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133447 (hiS G)).2
    (LowJoinOrdinaryPrices.bentLift LowJoinGateQuote.kT (shape f)).2 (LowJoinOrdinaryPrices.bentLift (LowJoinGateQuote.kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (LowJoinGateQuote.numT G (shape f)) DEN (Ax (LowJoinGateQuote.numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, LowJoinGateQuote.rayT, LowJoinGateQuote.numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (LowJoinGateQuote.hsum_of lv n length (by decide) hsum)
  simpa [LowJoinGateQuote.quote, show G.lift = false from rfl] using h

end ExpandedGate6970.H2307Data024
end Pack_Z6970H2307GateData024Price

section Pack_Z6970H2307GateData025Price

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

namespace ExpandedGate6970.H2307Data025

open P3 (K)
open K1_13 (Row shape)
open Low6969GateCell
open Low6969GateBilinear (tpOf opOf)
open ExpandedGate6970.Numeric
open scoped Polynomial

theorem newPrice {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : LowJoinOrdinaryPrices.Messages w Γ s) (hceil : LowJoinOrder.layerWidth * (LowJoinOrdinaryPrices.layerNeed-1) < LowJoinOrder.sourceRank)
    (hf : LowJoinOrdinaryPrices.SmallFactor f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : LowJoinOrdinaryPrices.ProperCut f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (LowJoinGateQuote.rayT (shape f)) (Gt.mat G) = true) :
    Γ.card ≤ LowJoinGateQuote.quote G (shape f) + LowJoinSharedPrice.additiveBase (shape f) l +
      LowJoinSharedThirdCut.preciseFee (shape f) l := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133446 (LowJoinOrdinaryPrices.bentLift 133446 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133447 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := LowJoinGateCell.price_T_precise hm hceil hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ LowJoinGateQuote.kT 133446
    (LowJoinOrdinaryPrices.bentLift 133446 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133447 (hiS G)).2
    (LowJoinOrdinaryPrices.bentLift LowJoinGateQuote.kT (shape f)).2 (LowJoinOrdinaryPrices.bentLift (LowJoinGateQuote.kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (LowJoinGateQuote.numT G (shape f)) DEN (Ax (LowJoinGateQuote.numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, LowJoinGateQuote.rayT, LowJoinGateQuote.numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (LowJoinGateQuote.hsum_of lv n length (by decide) hsum)
  simpa [LowJoinGateQuote.quote, show G.lift = false from rfl] using h

end ExpandedGate6970.H2307Data025
end Pack_Z6970H2307GateData025Price

section Pack_Z6970H2307GateData026Price

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

namespace ExpandedGate6970.H2307Data026

open P3 (K)
open K1_13 (Row shape)
open Low6969GateCell
open Low6969GateBilinear (tpOf opOf)
open ExpandedGate6970.Numeric
open scoped Polynomial

theorem newPrice {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : LowJoinOrdinaryPrices.Messages w Γ s) (hceil : LowJoinOrder.layerWidth * (LowJoinOrdinaryPrices.layerNeed-1) < LowJoinOrder.sourceRank)
    (hf : LowJoinOrdinaryPrices.SmallFactor f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : LowJoinOrdinaryPrices.ProperCut f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (LowJoinGateQuote.rayT (shape f)) (Gt.mat G) = true) :
    Γ.card ≤ LowJoinGateQuote.quote G (shape f) + LowJoinSharedPrice.additiveBase (shape f) l +
      LowJoinSharedThirdCut.preciseFee (shape f) l := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133446 (LowJoinOrdinaryPrices.bentLift 133446 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133447 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := LowJoinGateCell.price_T_precise hm hceil hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ LowJoinGateQuote.kT 133446
    (LowJoinOrdinaryPrices.bentLift 133446 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133447 (hiS G)).2
    (LowJoinOrdinaryPrices.bentLift LowJoinGateQuote.kT (shape f)).2 (LowJoinOrdinaryPrices.bentLift (LowJoinGateQuote.kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (LowJoinGateQuote.numT G (shape f)) DEN (Ax (LowJoinGateQuote.numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, LowJoinGateQuote.rayT, LowJoinGateQuote.numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (LowJoinGateQuote.hsum_of lv n length (by decide) hsum)
  simpa [LowJoinGateQuote.quote, show G.lift = false from rfl] using h

end ExpandedGate6970.H2307Data026
end Pack_Z6970H2307GateData026Price

section Pack_Z6970H2307GateData027Price

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

namespace ExpandedGate6970.H2307Data027

open P3 (K)
open K1_13 (Row shape)
open Low6969GateCell
open Low6969GateBilinear (tpOf opOf)
open ExpandedGate6970.Numeric
open scoped Polynomial

theorem newPrice {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : LowJoinOrdinaryPrices.Messages w Γ s) (hceil : LowJoinOrder.layerWidth * (LowJoinOrdinaryPrices.layerNeed-1) < LowJoinOrder.sourceRank)
    (hf : LowJoinOrdinaryPrices.SmallFactor f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : LowJoinOrdinaryPrices.ProperCut f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (LowJoinGateQuote.rayT (shape f)) (Gt.mat G) = true) :
    Γ.card ≤ LowJoinGateQuote.quote G (shape f) + LowJoinSharedPrice.additiveBase (shape f) l +
      LowJoinSharedThirdCut.preciseFee (shape f) l := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133446 (LowJoinOrdinaryPrices.bentLift 133446 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133447 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := LowJoinGateCell.price_T_precise hm hceil hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ LowJoinGateQuote.kT 133446
    (LowJoinOrdinaryPrices.bentLift 133446 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133447 (hiS G)).2
    (LowJoinOrdinaryPrices.bentLift LowJoinGateQuote.kT (shape f)).2 (LowJoinOrdinaryPrices.bentLift (LowJoinGateQuote.kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (LowJoinGateQuote.numT G (shape f)) DEN (Ax (LowJoinGateQuote.numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, LowJoinGateQuote.rayT, LowJoinGateQuote.numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (LowJoinGateQuote.hsum_of lv n length (by decide) hsum)
  simpa [LowJoinGateQuote.quote, show G.lift = false from rfl] using h

end ExpandedGate6970.H2307Data027
end Pack_Z6970H2307GateData027Price

section Pack_Z6970H2307GateData028Price

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

namespace ExpandedGate6970.H2307Data028

open P3 (K)
open K1_13 (Row shape)
open Low6969GateCell
open Low6969GateBilinear (tpOf opOf)
open ExpandedGate6970.Numeric
open scoped Polynomial

theorem newPrice {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : LowJoinOrdinaryPrices.Messages w Γ s) (hceil : LowJoinOrder.layerWidth * (LowJoinOrdinaryPrices.layerNeed-1) < LowJoinOrder.sourceRank)
    (hf : LowJoinOrdinaryPrices.SmallFactor f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : LowJoinOrdinaryPrices.ProperCut f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (LowJoinGateQuote.rayT (shape f)) (Gt.mat G) = true) :
    Γ.card ≤ LowJoinGateQuote.quote G (shape f) + LowJoinSharedPrice.additiveBase (shape f) l +
      LowJoinSharedThirdCut.preciseFee (shape f) l := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133446 (LowJoinOrdinaryPrices.bentLift 133446 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133447 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := LowJoinGateCell.price_T_precise hm hceil hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ LowJoinGateQuote.kT 133446
    (LowJoinOrdinaryPrices.bentLift 133446 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133447 (hiS G)).2
    (LowJoinOrdinaryPrices.bentLift LowJoinGateQuote.kT (shape f)).2 (LowJoinOrdinaryPrices.bentLift (LowJoinGateQuote.kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (LowJoinGateQuote.numT G (shape f)) DEN (Ax (LowJoinGateQuote.numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, LowJoinGateQuote.rayT, LowJoinGateQuote.numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (LowJoinGateQuote.hsum_of lv n length (by decide) hsum)
  simpa [LowJoinGateQuote.quote, show G.lift = false from rfl] using h

end ExpandedGate6970.H2307Data028
end Pack_Z6970H2307GateData028Price

section Pack_Z6970H2307GateData029Price

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

namespace ExpandedGate6970.H2307Data029

open P3 (K)
open K1_13 (Row shape)
open Low6969GateCell
open Low6969GateBilinear (tpOf opOf)
open ExpandedGate6970.Numeric
open scoped Polynomial

theorem newPrice {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : LowJoinOrdinaryPrices.Messages w Γ s) (hceil : LowJoinOrder.layerWidth * (LowJoinOrdinaryPrices.layerNeed-1) < LowJoinOrder.sourceRank)
    (hf : LowJoinOrdinaryPrices.SmallFactor f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : LowJoinOrdinaryPrices.ProperCut f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (LowJoinGateQuote.rayT (shape f)) (Gt.mat G) = true) :
    Γ.card ≤ LowJoinGateQuote.quote G (shape f) + LowJoinSharedPrice.additiveBase (shape f) l +
      LowJoinSharedThirdCut.preciseFee (shape f) l := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133446 (LowJoinOrdinaryPrices.bentLift 133446 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133447 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := LowJoinGateCell.price_T_precise hm hceil hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ LowJoinGateQuote.kT 133446
    (LowJoinOrdinaryPrices.bentLift 133446 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133447 (hiS G)).2
    (LowJoinOrdinaryPrices.bentLift LowJoinGateQuote.kT (shape f)).2 (LowJoinOrdinaryPrices.bentLift (LowJoinGateQuote.kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (LowJoinGateQuote.numT G (shape f)) DEN (Ax (LowJoinGateQuote.numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, LowJoinGateQuote.rayT, LowJoinGateQuote.numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (LowJoinGateQuote.hsum_of lv n length (by decide) hsum)
  simpa [LowJoinGateQuote.quote, show G.lift = false from rfl] using h

end ExpandedGate6970.H2307Data029
end Pack_Z6970H2307GateData029Price

section Pack_Z6970H2307GateData030Price

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

namespace ExpandedGate6970.H2307Data030

open P3 (K)
open K1_13 (Row shape)
open Low6969GateCell
open Low6969GateBilinear (tpOf opOf)
open ExpandedGate6970.Numeric
open scoped Polynomial

theorem newPrice {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : LowJoinOrdinaryPrices.Messages w Γ s) (hceil : LowJoinOrder.layerWidth * (LowJoinOrdinaryPrices.layerNeed-1) < LowJoinOrder.sourceRank)
    (hf : LowJoinOrdinaryPrices.SmallFactor f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : LowJoinOrdinaryPrices.ProperCut f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (LowJoinGateQuote.rayT (shape f)) (Gt.mat G) = true) :
    Γ.card ≤ LowJoinGateQuote.quote G (shape f) + LowJoinSharedPrice.additiveBase (shape f) l +
      LowJoinSharedThirdCut.preciseFee (shape f) l := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133446 (LowJoinOrdinaryPrices.bentLift 133446 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133447 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := LowJoinGateCell.price_T_precise hm hceil hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ LowJoinGateQuote.kT 133446
    (LowJoinOrdinaryPrices.bentLift 133446 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133447 (hiS G)).2
    (LowJoinOrdinaryPrices.bentLift LowJoinGateQuote.kT (shape f)).2 (LowJoinOrdinaryPrices.bentLift (LowJoinGateQuote.kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (LowJoinGateQuote.numT G (shape f)) DEN (Ax (LowJoinGateQuote.numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, LowJoinGateQuote.rayT, LowJoinGateQuote.numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (LowJoinGateQuote.hsum_of lv n length (by decide) hsum)
  simpa [LowJoinGateQuote.quote, show G.lift = false from rfl] using h

end ExpandedGate6970.H2307Data030
end Pack_Z6970H2307GateData030Price

section Pack_Z6970H2307GateData031Price

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

namespace ExpandedGate6970.H2307Data031

open P3 (K)
open K1_13 (Row shape)
open Low6969GateCell
open Low6969GateBilinear (tpOf opOf)
open ExpandedGate6970.Numeric
open scoped Polynomial

theorem newPrice {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : LowJoinOrdinaryPrices.Messages w Γ s) (hceil : LowJoinOrder.layerWidth * (LowJoinOrdinaryPrices.layerNeed-1) < LowJoinOrder.sourceRank)
    (hf : LowJoinOrdinaryPrices.SmallFactor f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : LowJoinOrdinaryPrices.ProperCut f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (LowJoinGateQuote.rayT (shape f)) (Gt.mat G) = true) :
    Γ.card ≤ LowJoinGateQuote.quote G (shape f) + LowJoinSharedPrice.additiveBase (shape f) l +
      LowJoinSharedThirdCut.preciseFee (shape f) l := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133446 (LowJoinOrdinaryPrices.bentLift 133446 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133447 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := LowJoinGateCell.price_T_precise hm hceil hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ LowJoinGateQuote.kT 133446
    (LowJoinOrdinaryPrices.bentLift 133446 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133447 (hiS G)).2
    (LowJoinOrdinaryPrices.bentLift LowJoinGateQuote.kT (shape f)).2 (LowJoinOrdinaryPrices.bentLift (LowJoinGateQuote.kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (LowJoinGateQuote.numT G (shape f)) DEN (Ax (LowJoinGateQuote.numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, LowJoinGateQuote.rayT, LowJoinGateQuote.numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (LowJoinGateQuote.hsum_of lv n length (by decide) hsum)
  simpa [LowJoinGateQuote.quote, show G.lift = false from rfl] using h

end ExpandedGate6970.H2307Data031
end Pack_Z6970H2307GateData031Price


end PackedOriginalSource

/- Transported from Checkpoint.LowJoinGatePackets32. -/
section PackedOriginalSource



set_option Elab.async false

section Pack_Z6970H2307GateData032Price

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

namespace ExpandedGate6970.H2307Data032

open P3 (K)
open K1_13 (Row shape)
open Low6969GateCell
open Low6969GateBilinear (tpOf opOf)
open ExpandedGate6970.Numeric
open scoped Polynomial

theorem newPrice {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : LowJoinOrdinaryPrices.Messages w Γ s) (hceil : LowJoinOrder.layerWidth * (LowJoinOrdinaryPrices.layerNeed-1) < LowJoinOrder.sourceRank)
    (hf : LowJoinOrdinaryPrices.SmallFactor f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : LowJoinOrdinaryPrices.ProperCut f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (LowJoinGateQuote.rayT (shape f)) (Gt.mat G) = true) :
    Γ.card ≤ LowJoinGateQuote.quote G (shape f) + LowJoinSharedPrice.additiveBase (shape f) l +
      LowJoinSharedThirdCut.preciseFee (shape f) l := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133446 (LowJoinOrdinaryPrices.bentLift 133446 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133447 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := LowJoinGateCell.price_T_precise hm hceil hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ LowJoinGateQuote.kT 133446
    (LowJoinOrdinaryPrices.bentLift 133446 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133447 (hiS G)).2
    (LowJoinOrdinaryPrices.bentLift LowJoinGateQuote.kT (shape f)).2 (LowJoinOrdinaryPrices.bentLift (LowJoinGateQuote.kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (LowJoinGateQuote.numT G (shape f)) DEN (Ax (LowJoinGateQuote.numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, LowJoinGateQuote.rayT, LowJoinGateQuote.numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (LowJoinGateQuote.hsum_of lv n length (by decide) hsum)
  simpa [LowJoinGateQuote.quote, show G.lift = false from rfl] using h

end ExpandedGate6970.H2307Data032
end Pack_Z6970H2307GateData032Price

section Pack_Z6970H2307GateData033Price

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

namespace ExpandedGate6970.H2307Data033

open P3 (K)
open K1_13 (Row shape)
open Low6969GateCell
open Low6969GateBilinear (tpOf opOf)
open ExpandedGate6970.Numeric
open scoped Polynomial

theorem newPrice {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : LowJoinOrdinaryPrices.Messages w Γ s) (hceil : LowJoinOrder.layerWidth * (LowJoinOrdinaryPrices.layerNeed-1) < LowJoinOrder.sourceRank)
    (hf : LowJoinOrdinaryPrices.SmallFactor f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : LowJoinOrdinaryPrices.ProperCut f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (LowJoinGateQuote.rayT (shape f)) (Gt.mat G) = true) :
    Γ.card ≤ LowJoinGateQuote.quote G (shape f) + LowJoinSharedPrice.additiveBase (shape f) l +
      LowJoinSharedThirdCut.preciseFee (shape f) l := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133446 (LowJoinOrdinaryPrices.bentLift 133446 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133447 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := LowJoinGateCell.price_T_precise hm hceil hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ LowJoinGateQuote.kT 133446
    (LowJoinOrdinaryPrices.bentLift 133446 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133447 (hiS G)).2
    (LowJoinOrdinaryPrices.bentLift LowJoinGateQuote.kT (shape f)).2 (LowJoinOrdinaryPrices.bentLift (LowJoinGateQuote.kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (LowJoinGateQuote.numT G (shape f)) DEN (Ax (LowJoinGateQuote.numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, LowJoinGateQuote.rayT, LowJoinGateQuote.numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (LowJoinGateQuote.hsum_of lv n length (by decide) hsum)
  simpa [LowJoinGateQuote.quote, show G.lift = false from rfl] using h

end ExpandedGate6970.H2307Data033
end Pack_Z6970H2307GateData033Price

section Pack_Z6970H2307GateData034Price

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

namespace ExpandedGate6970.H2307Data034

open P3 (K)
open K1_13 (Row shape)
open Low6969GateCell
open Low6969GateBilinear (tpOf opOf)
open ExpandedGate6970.Numeric
open scoped Polynomial

theorem newPrice {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : LowJoinOrdinaryPrices.Messages w Γ s) (hceil : LowJoinOrder.layerWidth * (LowJoinOrdinaryPrices.layerNeed-1) < LowJoinOrder.sourceRank)
    (hf : LowJoinOrdinaryPrices.SmallFactor f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : LowJoinOrdinaryPrices.ProperCut f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (LowJoinGateQuote.rayT (shape f)) (Gt.mat G) = true) :
    Γ.card ≤ LowJoinGateQuote.quote G (shape f) + LowJoinSharedPrice.additiveBase (shape f) l +
      LowJoinSharedThirdCut.preciseFee (shape f) l := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133446 (LowJoinOrdinaryPrices.bentLift 133446 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133447 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := LowJoinGateCell.price_T_precise hm hceil hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ LowJoinGateQuote.kT 133446
    (LowJoinOrdinaryPrices.bentLift 133446 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133447 (hiS G)).2
    (LowJoinOrdinaryPrices.bentLift LowJoinGateQuote.kT (shape f)).2 (LowJoinOrdinaryPrices.bentLift (LowJoinGateQuote.kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (LowJoinGateQuote.numT G (shape f)) DEN (Ax (LowJoinGateQuote.numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, LowJoinGateQuote.rayT, LowJoinGateQuote.numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (LowJoinGateQuote.hsum_of lv n length (by decide) hsum)
  simpa [LowJoinGateQuote.quote, show G.lift = false from rfl] using h

end ExpandedGate6970.H2307Data034
end Pack_Z6970H2307GateData034Price

section Pack_Z6970H2307GateData035Price

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

namespace ExpandedGate6970.H2307Data035

open P3 (K)
open K1_13 (Row shape)
open Low6969GateCell
open Low6969GateBilinear (tpOf opOf)
open ExpandedGate6970.Numeric
open scoped Polynomial

theorem newPrice {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : LowJoinOrdinaryPrices.Messages w Γ s) (hceil : LowJoinOrder.layerWidth * (LowJoinOrdinaryPrices.layerNeed-1) < LowJoinOrder.sourceRank)
    (hf : LowJoinOrdinaryPrices.SmallFactor f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : LowJoinOrdinaryPrices.ProperCut f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (LowJoinGateQuote.rayT (shape f)) (Gt.mat G) = true) :
    Γ.card ≤ LowJoinGateQuote.quote G (shape f) + LowJoinSharedPrice.additiveBase (shape f) l +
      LowJoinSharedThirdCut.preciseFee (shape f) l := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133446 (LowJoinOrdinaryPrices.bentLift 133446 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133447 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := LowJoinGateCell.price_T_precise hm hceil hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ LowJoinGateQuote.kT 133446
    (LowJoinOrdinaryPrices.bentLift 133446 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133447 (hiS G)).2
    (LowJoinOrdinaryPrices.bentLift LowJoinGateQuote.kT (shape f)).2 (LowJoinOrdinaryPrices.bentLift (LowJoinGateQuote.kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (LowJoinGateQuote.numT G (shape f)) DEN (Ax (LowJoinGateQuote.numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, LowJoinGateQuote.rayT, LowJoinGateQuote.numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (LowJoinGateQuote.hsum_of lv n length (by decide) hsum)
  simpa [LowJoinGateQuote.quote, show G.lift = false from rfl] using h

end ExpandedGate6970.H2307Data035
end Pack_Z6970H2307GateData035Price

section Pack_Z6970H2307GateData036Price

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

namespace ExpandedGate6970.H2307Data036

open P3 (K)
open K1_13 (Row shape)
open Low6969GateCell
open Low6969GateBilinear (tpOf opOf)
open ExpandedGate6970.Numeric
open scoped Polynomial

theorem newPrice {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : LowJoinOrdinaryPrices.Messages w Γ s) (hceil : LowJoinOrder.layerWidth * (LowJoinOrdinaryPrices.layerNeed-1) < LowJoinOrder.sourceRank)
    (hf : LowJoinOrdinaryPrices.SmallFactor f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : LowJoinOrdinaryPrices.ProperCut f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (LowJoinGateQuote.rayT (shape f)) (Gt.mat G) = true) :
    Γ.card ≤ LowJoinGateQuote.quote G (shape f) + LowJoinSharedPrice.additiveBase (shape f) l +
      LowJoinSharedThirdCut.preciseFee (shape f) l := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133446 (LowJoinOrdinaryPrices.bentLift 133446 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133447 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := LowJoinGateCell.price_T_precise hm hceil hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ LowJoinGateQuote.kT 133446
    (LowJoinOrdinaryPrices.bentLift 133446 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133447 (hiS G)).2
    (LowJoinOrdinaryPrices.bentLift LowJoinGateQuote.kT (shape f)).2 (LowJoinOrdinaryPrices.bentLift (LowJoinGateQuote.kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (LowJoinGateQuote.numT G (shape f)) DEN (Ax (LowJoinGateQuote.numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, LowJoinGateQuote.rayT, LowJoinGateQuote.numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (LowJoinGateQuote.hsum_of lv n length (by decide) hsum)
  simpa [LowJoinGateQuote.quote, show G.lift = false from rfl] using h

end ExpandedGate6970.H2307Data036
end Pack_Z6970H2307GateData036Price

section Pack_Z6970H2307GateData037Price

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

namespace ExpandedGate6970.H2307Data037

open P3 (K)
open K1_13 (Row shape)
open Low6969GateCell
open Low6969GateBilinear (tpOf opOf)
open ExpandedGate6970.Numeric
open scoped Polynomial

theorem newPrice {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : LowJoinOrdinaryPrices.Messages w Γ s) (hceil : LowJoinOrder.layerWidth * (LowJoinOrdinaryPrices.layerNeed-1) < LowJoinOrder.sourceRank)
    (hf : LowJoinOrdinaryPrices.SmallFactor f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : LowJoinOrdinaryPrices.ProperCut f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (LowJoinGateQuote.rayT (shape f)) (Gt.mat G) = true) :
    Γ.card ≤ LowJoinGateQuote.quote G (shape f) + LowJoinSharedPrice.additiveBase (shape f) l +
      LowJoinSharedThirdCut.preciseFee (shape f) l := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133446 (LowJoinOrdinaryPrices.bentLift 133446 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133447 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := LowJoinGateCell.price_T_precise hm hceil hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ LowJoinGateQuote.kT 133446
    (LowJoinOrdinaryPrices.bentLift 133446 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133447 (hiS G)).2
    (LowJoinOrdinaryPrices.bentLift LowJoinGateQuote.kT (shape f)).2 (LowJoinOrdinaryPrices.bentLift (LowJoinGateQuote.kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (LowJoinGateQuote.numT G (shape f)) DEN (Ax (LowJoinGateQuote.numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, LowJoinGateQuote.rayT, LowJoinGateQuote.numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (LowJoinGateQuote.hsum_of lv n length (by decide) hsum)
  simpa [LowJoinGateQuote.quote, show G.lift = false from rfl] using h

end ExpandedGate6970.H2307Data037
end Pack_Z6970H2307GateData037Price

section Pack_Z6970H2307GateData038Price

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

namespace ExpandedGate6970.H2307Data038

open P3 (K)
open K1_13 (Row shape)
open Low6969GateCell
open Low6969GateBilinear (tpOf opOf)
open ExpandedGate6970.Numeric
open scoped Polynomial

theorem newPrice {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : LowJoinOrdinaryPrices.Messages w Γ s) (hceil : LowJoinOrder.layerWidth * (LowJoinOrdinaryPrices.layerNeed-1) < LowJoinOrder.sourceRank)
    (hf : LowJoinOrdinaryPrices.SmallFactor f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : LowJoinOrdinaryPrices.ProperCut f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (LowJoinGateQuote.rayT (shape f)) (Gt.mat G) = true) :
    Γ.card ≤ LowJoinGateQuote.quote G (shape f) + LowJoinSharedPrice.additiveBase (shape f) l +
      LowJoinSharedThirdCut.preciseFee (shape f) l := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133446 (LowJoinOrdinaryPrices.bentLift 133446 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133447 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := LowJoinGateCell.price_T_precise hm hceil hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ LowJoinGateQuote.kT 133446
    (LowJoinOrdinaryPrices.bentLift 133446 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133447 (hiS G)).2
    (LowJoinOrdinaryPrices.bentLift LowJoinGateQuote.kT (shape f)).2 (LowJoinOrdinaryPrices.bentLift (LowJoinGateQuote.kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (LowJoinGateQuote.numT G (shape f)) DEN (Ax (LowJoinGateQuote.numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, LowJoinGateQuote.rayT, LowJoinGateQuote.numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (LowJoinGateQuote.hsum_of lv n length (by decide) hsum)
  simpa [LowJoinGateQuote.quote, show G.lift = false from rfl] using h

end ExpandedGate6970.H2307Data038
end Pack_Z6970H2307GateData038Price

section Pack_Z6970H2307GateData039Price

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

namespace ExpandedGate6970.H2307Data039

open P3 (K)
open K1_13 (Row shape)
open Low6969GateCell
open Low6969GateBilinear (tpOf opOf)
open ExpandedGate6970.Numeric
open scoped Polynomial

theorem newPrice {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : LowJoinOrdinaryPrices.Messages w Γ s) (hceil : LowJoinOrder.layerWidth * (LowJoinOrdinaryPrices.layerNeed-1) < LowJoinOrder.sourceRank)
    (hf : LowJoinOrdinaryPrices.SmallFactor f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : LowJoinOrdinaryPrices.ProperCut f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (LowJoinGateQuote.rayT (shape f)) (Gt.mat G) = true) :
    Γ.card ≤ LowJoinGateQuote.quote G (shape f) + LowJoinSharedPrice.additiveBase (shape f) l +
      LowJoinSharedThirdCut.preciseFee (shape f) l := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133446 (LowJoinOrdinaryPrices.bentLift 133446 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133447 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := LowJoinGateCell.price_T_precise hm hceil hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ LowJoinGateQuote.kT 133446
    (LowJoinOrdinaryPrices.bentLift 133446 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133447 (hiS G)).2
    (LowJoinOrdinaryPrices.bentLift LowJoinGateQuote.kT (shape f)).2 (LowJoinOrdinaryPrices.bentLift (LowJoinGateQuote.kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (LowJoinGateQuote.numT G (shape f)) DEN (Ax (LowJoinGateQuote.numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, LowJoinGateQuote.rayT, LowJoinGateQuote.numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (LowJoinGateQuote.hsum_of lv n length (by decide) hsum)
  simpa [LowJoinGateQuote.quote, show G.lift = false from rfl] using h

end ExpandedGate6970.H2307Data039
end Pack_Z6970H2307GateData039Price

section Pack_Z6970H2307GateData040Price

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

namespace ExpandedGate6970.H2307Data040

open P3 (K)
open K1_13 (Row shape)
open Low6969GateCell
open Low6969GateBilinear (tpOf opOf)
open ExpandedGate6970.Numeric
open scoped Polynomial

theorem newPrice {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : LowJoinOrdinaryPrices.Messages w Γ s) (hceil : LowJoinOrder.layerWidth * (LowJoinOrdinaryPrices.layerNeed-1) < LowJoinOrder.sourceRank)
    (hf : LowJoinOrdinaryPrices.SmallFactor f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : LowJoinOrdinaryPrices.ProperCut f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (LowJoinGateQuote.rayT (shape f)) (Gt.mat G) = true) :
    Γ.card ≤ LowJoinGateQuote.quote G (shape f) + LowJoinSharedPrice.additiveBase (shape f) l +
      LowJoinSharedThirdCut.preciseFee (shape f) l := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133446 (LowJoinOrdinaryPrices.bentLift 133446 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133447 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := LowJoinGateCell.price_T_precise hm hceil hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ LowJoinGateQuote.kT 133446
    (LowJoinOrdinaryPrices.bentLift 133446 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133447 (hiS G)).2
    (LowJoinOrdinaryPrices.bentLift LowJoinGateQuote.kT (shape f)).2 (LowJoinOrdinaryPrices.bentLift (LowJoinGateQuote.kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (LowJoinGateQuote.numT G (shape f)) DEN (Ax (LowJoinGateQuote.numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, LowJoinGateQuote.rayT, LowJoinGateQuote.numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (LowJoinGateQuote.hsum_of lv n length (by decide) hsum)
  simpa [LowJoinGateQuote.quote, show G.lift = false from rfl] using h

end ExpandedGate6970.H2307Data040
end Pack_Z6970H2307GateData040Price

section Pack_Z6970H2307GateData041Price

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

namespace ExpandedGate6970.H2307Data041

open P3 (K)
open K1_13 (Row shape)
open Low6969GateCell
open Low6969GateBilinear (tpOf opOf)
open ExpandedGate6970.Numeric
open scoped Polynomial

theorem newPrice {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : LowJoinOrdinaryPrices.Messages w Γ s) (hceil : LowJoinOrder.layerWidth * (LowJoinOrdinaryPrices.layerNeed-1) < LowJoinOrder.sourceRank)
    (hf : LowJoinOrdinaryPrices.SmallFactor f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : LowJoinOrdinaryPrices.ProperCut f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (LowJoinGateQuote.rayT (shape f)) (Gt.mat G) = true) :
    Γ.card ≤ LowJoinGateQuote.quote G (shape f) + LowJoinSharedPrice.additiveBase (shape f) l +
      LowJoinSharedThirdCut.preciseFee (shape f) l := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133446 (LowJoinOrdinaryPrices.bentLift 133446 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133447 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := LowJoinGateCell.price_T_precise hm hceil hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ LowJoinGateQuote.kT 133446
    (LowJoinOrdinaryPrices.bentLift 133446 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133447 (hiS G)).2
    (LowJoinOrdinaryPrices.bentLift LowJoinGateQuote.kT (shape f)).2 (LowJoinOrdinaryPrices.bentLift (LowJoinGateQuote.kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (LowJoinGateQuote.numT G (shape f)) DEN (Ax (LowJoinGateQuote.numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, LowJoinGateQuote.rayT, LowJoinGateQuote.numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (LowJoinGateQuote.hsum_of lv n length (by decide) hsum)
  simpa [LowJoinGateQuote.quote, show G.lift = false from rfl] using h

end ExpandedGate6970.H2307Data041
end Pack_Z6970H2307GateData041Price

section Pack_Z6970H2307GateData042Price

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

namespace ExpandedGate6970.H2307Data042

open P3 (K)
open K1_13 (Row shape)
open Low6969GateCell
open Low6969GateBilinear (tpOf opOf)
open ExpandedGate6970.Numeric
open scoped Polynomial

theorem newPrice {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : LowJoinOrdinaryPrices.Messages w Γ s) (hceil : LowJoinOrder.layerWidth * (LowJoinOrdinaryPrices.layerNeed-1) < LowJoinOrder.sourceRank)
    (hf : LowJoinOrdinaryPrices.SmallFactor f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : LowJoinOrdinaryPrices.ProperCut f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (LowJoinGateQuote.rayT (shape f)) (Gt.mat G) = true) :
    Γ.card ≤ LowJoinGateQuote.quote G (shape f) + LowJoinSharedPrice.additiveBase (shape f) l +
      LowJoinSharedThirdCut.preciseFee (shape f) l := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133446 (LowJoinOrdinaryPrices.bentLift 133446 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133447 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := LowJoinGateCell.price_T_precise hm hceil hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ LowJoinGateQuote.kT 133446
    (LowJoinOrdinaryPrices.bentLift 133446 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133447 (hiS G)).2
    (LowJoinOrdinaryPrices.bentLift LowJoinGateQuote.kT (shape f)).2 (LowJoinOrdinaryPrices.bentLift (LowJoinGateQuote.kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (LowJoinGateQuote.numT G (shape f)) DEN (Ax (LowJoinGateQuote.numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, LowJoinGateQuote.rayT, LowJoinGateQuote.numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (LowJoinGateQuote.hsum_of lv n length (by decide) hsum)
  simpa [LowJoinGateQuote.quote, show G.lift = false from rfl] using h

end ExpandedGate6970.H2307Data042
end Pack_Z6970H2307GateData042Price

section Pack_Z6970H2307GateData043Price

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

namespace ExpandedGate6970.H2307Data043

open P3 (K)
open K1_13 (Row shape)
open Low6969GateCell
open Low6969GateBilinear (tpOf opOf)
open ExpandedGate6970.Numeric
open scoped Polynomial

theorem newPrice {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : LowJoinOrdinaryPrices.Messages w Γ s) (hceil : LowJoinOrder.layerWidth * (LowJoinOrdinaryPrices.layerNeed-1) < LowJoinOrder.sourceRank)
    (hf : LowJoinOrdinaryPrices.SmallFactor f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : LowJoinOrdinaryPrices.ProperCut f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true)
    (hth : thOK (LowJoinGateQuote.rayO (shape f)) (Gt.mat G) = true) :
    Γ.card ≤ LowJoinGateQuote.quote G (shape f) + LowJoinSharedPrice.additiveBase (shape f) l +
      LowJoinSharedThirdCut.preciseFee (shape f) l := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hcx : 3 * (shape f).t ≤ (shape f).j := (K1_13_7_1.shape_chamber f).2
  have hmatrix : ∀ i k, (opOf (K1_13.chart 133451 (hiS G).chamber) (K1_13.chart 133452 (hiS G).chamber)).ray i k = Gt.mat G i k := by decide +kernel
  have h := LowJoinGateCell.price_O_precise hm hceil hf hon hl cut chars hcx G ok rfl rfl
    (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩
    (K1_13.chart 133451 (hiS G).chamber) (K1_13.chart 133452 (hiS G).chamber)
    hmatrix
    (LowJoinGateQuote.numO G (shape f)) DEN (Ax (LowJoinGateQuote.numO G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, LowJoinGateQuote.rayO, LowJoinGateQuote.numO] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (LowJoinGateQuote.hsum_of lv n length (by decide) hsum)
  simpa [LowJoinGateQuote.quote, show G.lift = true from rfl] using h

end ExpandedGate6970.H2307Data043
end Pack_Z6970H2307GateData043Price

section Pack_Z6970H2307GateData044Price

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

namespace ExpandedGate6970.H2307Data044

open P3 (K)
open K1_13 (Row shape)
open Low6969GateCell
open Low6969GateBilinear (tpOf opOf)
open ExpandedGate6970.Numeric
open scoped Polynomial

theorem newPrice {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : LowJoinOrdinaryPrices.Messages w Γ s) (hceil : LowJoinOrder.layerWidth * (LowJoinOrdinaryPrices.layerNeed-1) < LowJoinOrder.sourceRank)
    (hf : LowJoinOrdinaryPrices.SmallFactor f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : LowJoinOrdinaryPrices.ProperCut f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true)
    (hth : thOK (LowJoinGateQuote.rayO (shape f)) (Gt.mat G) = true) :
    Γ.card ≤ LowJoinGateQuote.quote G (shape f) + LowJoinSharedPrice.additiveBase (shape f) l +
      LowJoinSharedThirdCut.preciseFee (shape f) l := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hcx : 3 * (shape f).t ≤ (shape f).j := (K1_13_7_1.shape_chamber f).2
  have hmatrix : ∀ i k, (opOf (K1_13.chart 133451 (hiS G).chamber) (K1_13.chart 133452 (hiS G).chamber)).ray i k = Gt.mat G i k := by decide +kernel
  have h := LowJoinGateCell.price_O_precise hm hceil hf hon hl cut chars hcx G ok rfl rfl
    (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩
    (K1_13.chart 133451 (hiS G).chamber) (K1_13.chart 133452 (hiS G).chamber)
    hmatrix
    (LowJoinGateQuote.numO G (shape f)) DEN (Ax (LowJoinGateQuote.numO G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, LowJoinGateQuote.rayO, LowJoinGateQuote.numO] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (LowJoinGateQuote.hsum_of lv n length (by decide) hsum)
  simpa [LowJoinGateQuote.quote, show G.lift = true from rfl] using h

end ExpandedGate6970.H2307Data044
end Pack_Z6970H2307GateData044Price

section Pack_Z6970H2307GateData045Price

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

namespace ExpandedGate6970.H2307Data045

open P3 (K)
open K1_13 (Row shape)
open Low6969GateCell
open Low6969GateBilinear (tpOf opOf)
open ExpandedGate6970.Numeric
open scoped Polynomial

theorem newPrice {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : LowJoinOrdinaryPrices.Messages w Γ s) (hceil : LowJoinOrder.layerWidth * (LowJoinOrdinaryPrices.layerNeed-1) < LowJoinOrder.sourceRank)
    (hf : LowJoinOrdinaryPrices.SmallFactor f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : LowJoinOrdinaryPrices.ProperCut f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (LowJoinGateQuote.rayT (shape f)) (Gt.mat G) = true) :
    Γ.card ≤ LowJoinGateQuote.quote G (shape f) + LowJoinSharedPrice.additiveBase (shape f) l +
      LowJoinSharedThirdCut.preciseFee (shape f) l := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133446 (LowJoinOrdinaryPrices.bentLift 133446 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133447 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := LowJoinGateCell.price_T_precise hm hceil hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ LowJoinGateQuote.kT 133446
    (LowJoinOrdinaryPrices.bentLift 133446 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133447 (hiS G)).2
    (LowJoinOrdinaryPrices.bentLift LowJoinGateQuote.kT (shape f)).2 (LowJoinOrdinaryPrices.bentLift (LowJoinGateQuote.kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (LowJoinGateQuote.numT G (shape f)) DEN (Ax (LowJoinGateQuote.numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, LowJoinGateQuote.rayT, LowJoinGateQuote.numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (LowJoinGateQuote.hsum_of lv n length (by decide) hsum)
  simpa [LowJoinGateQuote.quote, show G.lift = false from rfl] using h

end ExpandedGate6970.H2307Data045
end Pack_Z6970H2307GateData045Price

section Pack_Z6970H2307GateData046Price

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

namespace ExpandedGate6970.H2307Data046

open P3 (K)
open K1_13 (Row shape)
open Low6969GateCell
open Low6969GateBilinear (tpOf opOf)
open ExpandedGate6970.Numeric
open scoped Polynomial

theorem newPrice {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : LowJoinOrdinaryPrices.Messages w Γ s) (hceil : LowJoinOrder.layerWidth * (LowJoinOrdinaryPrices.layerNeed-1) < LowJoinOrder.sourceRank)
    (hf : LowJoinOrdinaryPrices.SmallFactor f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : LowJoinOrdinaryPrices.ProperCut f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (LowJoinGateQuote.rayT (shape f)) (Gt.mat G) = true) :
    Γ.card ≤ LowJoinGateQuote.quote G (shape f) + LowJoinSharedPrice.additiveBase (shape f) l +
      LowJoinSharedThirdCut.preciseFee (shape f) l := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133446 (LowJoinOrdinaryPrices.bentLift 133446 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133447 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := LowJoinGateCell.price_T_precise hm hceil hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ LowJoinGateQuote.kT 133446
    (LowJoinOrdinaryPrices.bentLift 133446 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133447 (hiS G)).2
    (LowJoinOrdinaryPrices.bentLift LowJoinGateQuote.kT (shape f)).2 (LowJoinOrdinaryPrices.bentLift (LowJoinGateQuote.kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (LowJoinGateQuote.numT G (shape f)) DEN (Ax (LowJoinGateQuote.numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, LowJoinGateQuote.rayT, LowJoinGateQuote.numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (LowJoinGateQuote.hsum_of lv n length (by decide) hsum)
  simpa [LowJoinGateQuote.quote, show G.lift = false from rfl] using h

end ExpandedGate6970.H2307Data046
end Pack_Z6970H2307GateData046Price

section Pack_Z6970H2307GateData047Price

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

namespace ExpandedGate6970.H2307Data047

open P3 (K)
open K1_13 (Row shape)
open Low6969GateCell
open Low6969GateBilinear (tpOf opOf)
open ExpandedGate6970.Numeric
open scoped Polynomial

theorem newPrice {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : LowJoinOrdinaryPrices.Messages w Γ s) (hceil : LowJoinOrder.layerWidth * (LowJoinOrdinaryPrices.layerNeed-1) < LowJoinOrder.sourceRank)
    (hf : LowJoinOrdinaryPrices.SmallFactor f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : LowJoinOrdinaryPrices.ProperCut f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (LowJoinGateQuote.rayT (shape f)) (Gt.mat G) = true) :
    Γ.card ≤ LowJoinGateQuote.quote G (shape f) + LowJoinSharedPrice.additiveBase (shape f) l +
      LowJoinSharedThirdCut.preciseFee (shape f) l := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133446 (LowJoinOrdinaryPrices.bentLift 133446 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133447 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := LowJoinGateCell.price_T_precise hm hceil hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ LowJoinGateQuote.kT 133446
    (LowJoinOrdinaryPrices.bentLift 133446 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133447 (hiS G)).2
    (LowJoinOrdinaryPrices.bentLift LowJoinGateQuote.kT (shape f)).2 (LowJoinOrdinaryPrices.bentLift (LowJoinGateQuote.kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (LowJoinGateQuote.numT G (shape f)) DEN (Ax (LowJoinGateQuote.numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, LowJoinGateQuote.rayT, LowJoinGateQuote.numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (LowJoinGateQuote.hsum_of lv n length (by decide) hsum)
  simpa [LowJoinGateQuote.quote, show G.lift = false from rfl] using h

end ExpandedGate6970.H2307Data047
end Pack_Z6970H2307GateData047Price

section Pack_Z6970H2307GateData048Price

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

namespace ExpandedGate6970.H2307Data048

open P3 (K)
open K1_13 (Row shape)
open Low6969GateCell
open Low6969GateBilinear (tpOf opOf)
open ExpandedGate6970.Numeric
open scoped Polynomial

theorem newPrice {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : LowJoinOrdinaryPrices.Messages w Γ s) (hceil : LowJoinOrder.layerWidth * (LowJoinOrdinaryPrices.layerNeed-1) < LowJoinOrder.sourceRank)
    (hf : LowJoinOrdinaryPrices.SmallFactor f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : LowJoinOrdinaryPrices.ProperCut f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (LowJoinGateQuote.rayT (shape f)) (Gt.mat G) = true) :
    Γ.card ≤ LowJoinGateQuote.quote G (shape f) + LowJoinSharedPrice.additiveBase (shape f) l +
      LowJoinSharedThirdCut.preciseFee (shape f) l := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133446 (LowJoinOrdinaryPrices.bentLift 133446 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133447 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := LowJoinGateCell.price_T_precise hm hceil hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ LowJoinGateQuote.kT 133446
    (LowJoinOrdinaryPrices.bentLift 133446 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133447 (hiS G)).2
    (LowJoinOrdinaryPrices.bentLift LowJoinGateQuote.kT (shape f)).2 (LowJoinOrdinaryPrices.bentLift (LowJoinGateQuote.kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (LowJoinGateQuote.numT G (shape f)) DEN (Ax (LowJoinGateQuote.numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, LowJoinGateQuote.rayT, LowJoinGateQuote.numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (LowJoinGateQuote.hsum_of lv n length (by decide) hsum)
  simpa [LowJoinGateQuote.quote, show G.lift = false from rfl] using h

end ExpandedGate6970.H2307Data048
end Pack_Z6970H2307GateData048Price

section Pack_Z6970H2307GateData049Price

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

namespace ExpandedGate6970.H2307Data049

open P3 (K)
open K1_13 (Row shape)
open Low6969GateCell
open Low6969GateBilinear (tpOf opOf)
open ExpandedGate6970.Numeric
open scoped Polynomial

theorem newPrice {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : LowJoinOrdinaryPrices.Messages w Γ s) (hceil : LowJoinOrder.layerWidth * (LowJoinOrdinaryPrices.layerNeed-1) < LowJoinOrder.sourceRank)
    (hf : LowJoinOrdinaryPrices.SmallFactor f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : LowJoinOrdinaryPrices.ProperCut f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (LowJoinGateQuote.rayT (shape f)) (Gt.mat G) = true) :
    Γ.card ≤ LowJoinGateQuote.quote G (shape f) + LowJoinSharedPrice.additiveBase (shape f) l +
      LowJoinSharedThirdCut.preciseFee (shape f) l := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133446 (LowJoinOrdinaryPrices.bentLift 133446 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133447 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := LowJoinGateCell.price_T_precise hm hceil hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ LowJoinGateQuote.kT 133446
    (LowJoinOrdinaryPrices.bentLift 133446 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133447 (hiS G)).2
    (LowJoinOrdinaryPrices.bentLift LowJoinGateQuote.kT (shape f)).2 (LowJoinOrdinaryPrices.bentLift (LowJoinGateQuote.kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (LowJoinGateQuote.numT G (shape f)) DEN (Ax (LowJoinGateQuote.numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, LowJoinGateQuote.rayT, LowJoinGateQuote.numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (LowJoinGateQuote.hsum_of lv n length (by decide) hsum)
  simpa [LowJoinGateQuote.quote, show G.lift = false from rfl] using h

end ExpandedGate6970.H2307Data049
end Pack_Z6970H2307GateData049Price

section Pack_Z6970H2307GateData050Price

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

namespace ExpandedGate6970.H2307Data050

open P3 (K)
open K1_13 (Row shape)
open Low6969GateCell
open Low6969GateBilinear (tpOf opOf)
open ExpandedGate6970.Numeric
open scoped Polynomial

theorem newPrice {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : LowJoinOrdinaryPrices.Messages w Γ s) (hceil : LowJoinOrder.layerWidth * (LowJoinOrdinaryPrices.layerNeed-1) < LowJoinOrder.sourceRank)
    (hf : LowJoinOrdinaryPrices.SmallFactor f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : LowJoinOrdinaryPrices.ProperCut f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (LowJoinGateQuote.rayT (shape f)) (Gt.mat G) = true) :
    Γ.card ≤ LowJoinGateQuote.quote G (shape f) + LowJoinSharedPrice.additiveBase (shape f) l +
      LowJoinSharedThirdCut.preciseFee (shape f) l := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133446 (LowJoinOrdinaryPrices.bentLift 133446 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133447 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := LowJoinGateCell.price_T_precise hm hceil hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ LowJoinGateQuote.kT 133446
    (LowJoinOrdinaryPrices.bentLift 133446 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133447 (hiS G)).2
    (LowJoinOrdinaryPrices.bentLift LowJoinGateQuote.kT (shape f)).2 (LowJoinOrdinaryPrices.bentLift (LowJoinGateQuote.kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (LowJoinGateQuote.numT G (shape f)) DEN (Ax (LowJoinGateQuote.numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, LowJoinGateQuote.rayT, LowJoinGateQuote.numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (LowJoinGateQuote.hsum_of lv n length (by decide) hsum)
  simpa [LowJoinGateQuote.quote, show G.lift = false from rfl] using h

end ExpandedGate6970.H2307Data050
end Pack_Z6970H2307GateData050Price

section Pack_Z6970H2307GateData051Price

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

namespace ExpandedGate6970.H2307Data051

open P3 (K)
open K1_13 (Row shape)
open Low6969GateCell
open Low6969GateBilinear (tpOf opOf)
open ExpandedGate6970.Numeric
open scoped Polynomial

theorem newPrice {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : LowJoinOrdinaryPrices.Messages w Γ s) (hceil : LowJoinOrder.layerWidth * (LowJoinOrdinaryPrices.layerNeed-1) < LowJoinOrder.sourceRank)
    (hf : LowJoinOrdinaryPrices.SmallFactor f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : LowJoinOrdinaryPrices.ProperCut f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (LowJoinGateQuote.rayT (shape f)) (Gt.mat G) = true) :
    Γ.card ≤ LowJoinGateQuote.quote G (shape f) + LowJoinSharedPrice.additiveBase (shape f) l +
      LowJoinSharedThirdCut.preciseFee (shape f) l := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133446 (LowJoinOrdinaryPrices.bentLift 133446 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133447 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := LowJoinGateCell.price_T_precise hm hceil hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ LowJoinGateQuote.kT 133446
    (LowJoinOrdinaryPrices.bentLift 133446 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133447 (hiS G)).2
    (LowJoinOrdinaryPrices.bentLift LowJoinGateQuote.kT (shape f)).2 (LowJoinOrdinaryPrices.bentLift (LowJoinGateQuote.kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (LowJoinGateQuote.numT G (shape f)) DEN (Ax (LowJoinGateQuote.numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, LowJoinGateQuote.rayT, LowJoinGateQuote.numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (LowJoinGateQuote.hsum_of lv n length (by decide) hsum)
  simpa [LowJoinGateQuote.quote, show G.lift = false from rfl] using h

end ExpandedGate6970.H2307Data051
end Pack_Z6970H2307GateData051Price

section Pack_Z6970H2307GateData052Price

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

namespace ExpandedGate6970.H2307Data052

open P3 (K)
open K1_13 (Row shape)
open Low6969GateCell
open Low6969GateBilinear (tpOf opOf)
open ExpandedGate6970.Numeric
open scoped Polynomial

theorem newPrice {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : LowJoinOrdinaryPrices.Messages w Γ s) (hceil : LowJoinOrder.layerWidth * (LowJoinOrdinaryPrices.layerNeed-1) < LowJoinOrder.sourceRank)
    (hf : LowJoinOrdinaryPrices.SmallFactor f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : LowJoinOrdinaryPrices.ProperCut f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (LowJoinGateQuote.rayT (shape f)) (Gt.mat G) = true) :
    Γ.card ≤ LowJoinGateQuote.quote G (shape f) + LowJoinSharedPrice.additiveBase (shape f) l +
      LowJoinSharedThirdCut.preciseFee (shape f) l := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133446 (LowJoinOrdinaryPrices.bentLift 133446 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133447 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := LowJoinGateCell.price_T_precise hm hceil hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ LowJoinGateQuote.kT 133446
    (LowJoinOrdinaryPrices.bentLift 133446 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133447 (hiS G)).2
    (LowJoinOrdinaryPrices.bentLift LowJoinGateQuote.kT (shape f)).2 (LowJoinOrdinaryPrices.bentLift (LowJoinGateQuote.kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (LowJoinGateQuote.numT G (shape f)) DEN (Ax (LowJoinGateQuote.numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, LowJoinGateQuote.rayT, LowJoinGateQuote.numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (LowJoinGateQuote.hsum_of lv n length (by decide) hsum)
  simpa [LowJoinGateQuote.quote, show G.lift = false from rfl] using h

end ExpandedGate6970.H2307Data052
end Pack_Z6970H2307GateData052Price

section Pack_Z6970H2307GateData053Price

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

namespace ExpandedGate6970.H2307Data053

open P3 (K)
open K1_13 (Row shape)
open Low6969GateCell
open Low6969GateBilinear (tpOf opOf)
open ExpandedGate6970.Numeric
open scoped Polynomial

theorem newPrice {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : LowJoinOrdinaryPrices.Messages w Γ s) (hceil : LowJoinOrder.layerWidth * (LowJoinOrdinaryPrices.layerNeed-1) < LowJoinOrder.sourceRank)
    (hf : LowJoinOrdinaryPrices.SmallFactor f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : LowJoinOrdinaryPrices.ProperCut f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (LowJoinGateQuote.rayT (shape f)) (Gt.mat G) = true) :
    Γ.card ≤ LowJoinGateQuote.quote G (shape f) + LowJoinSharedPrice.additiveBase (shape f) l +
      LowJoinSharedThirdCut.preciseFee (shape f) l := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133446 (LowJoinOrdinaryPrices.bentLift 133446 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133447 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := LowJoinGateCell.price_T_precise hm hceil hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ LowJoinGateQuote.kT 133446
    (LowJoinOrdinaryPrices.bentLift 133446 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133447 (hiS G)).2
    (LowJoinOrdinaryPrices.bentLift LowJoinGateQuote.kT (shape f)).2 (LowJoinOrdinaryPrices.bentLift (LowJoinGateQuote.kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (LowJoinGateQuote.numT G (shape f)) DEN (Ax (LowJoinGateQuote.numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, LowJoinGateQuote.rayT, LowJoinGateQuote.numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (LowJoinGateQuote.hsum_of lv n length (by decide) hsum)
  simpa [LowJoinGateQuote.quote, show G.lift = false from rfl] using h

end ExpandedGate6970.H2307Data053
end Pack_Z6970H2307GateData053Price

section Pack_Z6970H2307GateData054Price

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

namespace ExpandedGate6970.H2307Data054

open P3 (K)
open K1_13 (Row shape)
open Low6969GateCell
open Low6969GateBilinear (tpOf opOf)
open ExpandedGate6970.Numeric
open scoped Polynomial

theorem newPrice {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : LowJoinOrdinaryPrices.Messages w Γ s) (hceil : LowJoinOrder.layerWidth * (LowJoinOrdinaryPrices.layerNeed-1) < LowJoinOrder.sourceRank)
    (hf : LowJoinOrdinaryPrices.SmallFactor f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : LowJoinOrdinaryPrices.ProperCut f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true)
    (hth : thOK (LowJoinGateQuote.rayO (shape f)) (Gt.mat G) = true) :
    Γ.card ≤ LowJoinGateQuote.quote G (shape f) + LowJoinSharedPrice.additiveBase (shape f) l +
      LowJoinSharedThirdCut.preciseFee (shape f) l := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hcx : 3 * (shape f).t ≤ (shape f).j := (K1_13_7_1.shape_chamber f).2
  have hmatrix : ∀ i k, (opOf (K1_13.chart 133451 (hiS G).chamber) (K1_13.chart 133452 (hiS G).chamber)).ray i k = Gt.mat G i k := by decide +kernel
  have h := LowJoinGateCell.price_O_precise hm hceil hf hon hl cut chars hcx G ok rfl rfl
    (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩
    (K1_13.chart 133451 (hiS G).chamber) (K1_13.chart 133452 (hiS G).chamber)
    hmatrix
    (LowJoinGateQuote.numO G (shape f)) DEN (Ax (LowJoinGateQuote.numO G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, LowJoinGateQuote.rayO, LowJoinGateQuote.numO] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (LowJoinGateQuote.hsum_of lv n length (by decide) hsum)
  simpa [LowJoinGateQuote.quote, show G.lift = true from rfl] using h

end ExpandedGate6970.H2307Data054
end Pack_Z6970H2307GateData054Price

section Pack_Z6970H2307GateData055Price

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

namespace ExpandedGate6970.H2307Data055

open P3 (K)
open K1_13 (Row shape)
open Low6969GateCell
open Low6969GateBilinear (tpOf opOf)
open ExpandedGate6970.Numeric
open scoped Polynomial

theorem newPrice {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : LowJoinOrdinaryPrices.Messages w Γ s) (hceil : LowJoinOrder.layerWidth * (LowJoinOrdinaryPrices.layerNeed-1) < LowJoinOrder.sourceRank)
    (hf : LowJoinOrdinaryPrices.SmallFactor f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : LowJoinOrdinaryPrices.ProperCut f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true)
    (hth : thOK (LowJoinGateQuote.rayO (shape f)) (Gt.mat G) = true) :
    Γ.card ≤ LowJoinGateQuote.quote G (shape f) + LowJoinSharedPrice.additiveBase (shape f) l +
      LowJoinSharedThirdCut.preciseFee (shape f) l := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hcx : 3 * (shape f).t ≤ (shape f).j := (K1_13_7_1.shape_chamber f).2
  have hmatrix : ∀ i k, (opOf (K1_13.chart 133451 (hiS G).chamber) (K1_13.chart 133452 (hiS G).chamber)).ray i k = Gt.mat G i k := by decide +kernel
  have h := LowJoinGateCell.price_O_precise hm hceil hf hon hl cut chars hcx G ok rfl rfl
    (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩
    (K1_13.chart 133451 (hiS G).chamber) (K1_13.chart 133452 (hiS G).chamber)
    hmatrix
    (LowJoinGateQuote.numO G (shape f)) DEN (Ax (LowJoinGateQuote.numO G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, LowJoinGateQuote.rayO, LowJoinGateQuote.numO] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (LowJoinGateQuote.hsum_of lv n length (by decide) hsum)
  simpa [LowJoinGateQuote.quote, show G.lift = true from rfl] using h

end ExpandedGate6970.H2307Data055
end Pack_Z6970H2307GateData055Price

section Pack_Z6970H2307GateData056Price

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

namespace ExpandedGate6970.H2307Data056

open P3 (K)
open K1_13 (Row shape)
open Low6969GateCell
open Low6969GateBilinear (tpOf opOf)
open ExpandedGate6970.Numeric
open scoped Polynomial

theorem newPrice {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : LowJoinOrdinaryPrices.Messages w Γ s) (hceil : LowJoinOrder.layerWidth * (LowJoinOrdinaryPrices.layerNeed-1) < LowJoinOrder.sourceRank)
    (hf : LowJoinOrdinaryPrices.SmallFactor f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : LowJoinOrdinaryPrices.ProperCut f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true)
    (hth : thOK (LowJoinGateQuote.rayO (shape f)) (Gt.mat G) = true) :
    Γ.card ≤ LowJoinGateQuote.quote G (shape f) + LowJoinSharedPrice.additiveBase (shape f) l +
      LowJoinSharedThirdCut.preciseFee (shape f) l := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hcx : 3 * (shape f).t ≤ (shape f).j := (K1_13_7_1.shape_chamber f).2
  have hmatrix : ∀ i k, (opOf (K1_13.chart 133371 (hiS G).chamber) (K1_13.chart 133372 (hiS G).chamber)).ray i k = Gt.mat G i k := by decide +kernel
  have h := LowJoinGateCell.price_O_precise hm hceil hf hon hl cut chars hcx G ok rfl rfl
    (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩
    (K1_13.chart 133371 (hiS G).chamber) (K1_13.chart 133372 (hiS G).chamber)
    hmatrix
    (LowJoinGateQuote.numO G (shape f)) DEN (Ax (LowJoinGateQuote.numO G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, LowJoinGateQuote.rayO, LowJoinGateQuote.numO] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (LowJoinGateQuote.hsum_of lv n length (by decide) hsum)
  simpa [LowJoinGateQuote.quote, show G.lift = true from rfl] using h

end ExpandedGate6970.H2307Data056
end Pack_Z6970H2307GateData056Price

section Pack_Z6970H2307GateData057Price

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

namespace ExpandedGate6970.H2307Data057

open P3 (K)
open K1_13 (Row shape)
open Low6969GateCell
open Low6969GateBilinear (tpOf opOf)
open ExpandedGate6970.Numeric
open scoped Polynomial

theorem newPrice {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : LowJoinOrdinaryPrices.Messages w Γ s) (hceil : LowJoinOrder.layerWidth * (LowJoinOrdinaryPrices.layerNeed-1) < LowJoinOrder.sourceRank)
    (hf : LowJoinOrdinaryPrices.SmallFactor f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : LowJoinOrdinaryPrices.ProperCut f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (LowJoinGateQuote.rayT (shape f)) (Gt.mat G) = true) :
    Γ.card ≤ LowJoinGateQuote.quote G (shape f) + LowJoinSharedPrice.additiveBase (shape f) l +
      LowJoinSharedThirdCut.preciseFee (shape f) l := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133446 (LowJoinOrdinaryPrices.bentLift 133446 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133447 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := LowJoinGateCell.price_T_precise hm hceil hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ LowJoinGateQuote.kT 133446
    (LowJoinOrdinaryPrices.bentLift 133446 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133447 (hiS G)).2
    (LowJoinOrdinaryPrices.bentLift LowJoinGateQuote.kT (shape f)).2 (LowJoinOrdinaryPrices.bentLift (LowJoinGateQuote.kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (LowJoinGateQuote.numT G (shape f)) DEN (Ax (LowJoinGateQuote.numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, LowJoinGateQuote.rayT, LowJoinGateQuote.numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (LowJoinGateQuote.hsum_of lv n length (by decide) hsum)
  simpa [LowJoinGateQuote.quote, show G.lift = false from rfl] using h

end ExpandedGate6970.H2307Data057
end Pack_Z6970H2307GateData057Price

section Pack_Z6970H2307GateData058Price

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

namespace ExpandedGate6970.H2307Data058

open P3 (K)
open K1_13 (Row shape)
open Low6969GateCell
open Low6969GateBilinear (tpOf opOf)
open ExpandedGate6970.Numeric
open scoped Polynomial

theorem newPrice {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : LowJoinOrdinaryPrices.Messages w Γ s) (hceil : LowJoinOrder.layerWidth * (LowJoinOrdinaryPrices.layerNeed-1) < LowJoinOrder.sourceRank)
    (hf : LowJoinOrdinaryPrices.SmallFactor f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : LowJoinOrdinaryPrices.ProperCut f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (LowJoinGateQuote.rayT (shape f)) (Gt.mat G) = true) :
    Γ.card ≤ LowJoinGateQuote.quote G (shape f) + LowJoinSharedPrice.additiveBase (shape f) l +
      LowJoinSharedThirdCut.preciseFee (shape f) l := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133446 (LowJoinOrdinaryPrices.bentLift 133446 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133447 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := LowJoinGateCell.price_T_precise hm hceil hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ LowJoinGateQuote.kT 133446
    (LowJoinOrdinaryPrices.bentLift 133446 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133447 (hiS G)).2
    (LowJoinOrdinaryPrices.bentLift LowJoinGateQuote.kT (shape f)).2 (LowJoinOrdinaryPrices.bentLift (LowJoinGateQuote.kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (LowJoinGateQuote.numT G (shape f)) DEN (Ax (LowJoinGateQuote.numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, LowJoinGateQuote.rayT, LowJoinGateQuote.numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (LowJoinGateQuote.hsum_of lv n length (by decide) hsum)
  simpa [LowJoinGateQuote.quote, show G.lift = false from rfl] using h

end ExpandedGate6970.H2307Data058
end Pack_Z6970H2307GateData058Price

section Pack_Z6970H2307GateData059Price

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

namespace ExpandedGate6970.H2307Data059

open P3 (K)
open K1_13 (Row shape)
open Low6969GateCell
open Low6969GateBilinear (tpOf opOf)
open ExpandedGate6970.Numeric
open scoped Polynomial

theorem newPrice {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : LowJoinOrdinaryPrices.Messages w Γ s) (hceil : LowJoinOrder.layerWidth * (LowJoinOrdinaryPrices.layerNeed-1) < LowJoinOrder.sourceRank)
    (hf : LowJoinOrdinaryPrices.SmallFactor f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : LowJoinOrdinaryPrices.ProperCut f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (LowJoinGateQuote.rayT (shape f)) (Gt.mat G) = true) :
    Γ.card ≤ LowJoinGateQuote.quote G (shape f) + LowJoinSharedPrice.additiveBase (shape f) l +
      LowJoinSharedThirdCut.preciseFee (shape f) l := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133446 (LowJoinOrdinaryPrices.bentLift 133446 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133447 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := LowJoinGateCell.price_T_precise hm hceil hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ LowJoinGateQuote.kT 133446
    (LowJoinOrdinaryPrices.bentLift 133446 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133447 (hiS G)).2
    (LowJoinOrdinaryPrices.bentLift LowJoinGateQuote.kT (shape f)).2 (LowJoinOrdinaryPrices.bentLift (LowJoinGateQuote.kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (LowJoinGateQuote.numT G (shape f)) DEN (Ax (LowJoinGateQuote.numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, LowJoinGateQuote.rayT, LowJoinGateQuote.numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (LowJoinGateQuote.hsum_of lv n length (by decide) hsum)
  simpa [LowJoinGateQuote.quote, show G.lift = false from rfl] using h

end ExpandedGate6970.H2307Data059
end Pack_Z6970H2307GateData059Price

section Pack_Z6970H2307GateData060Price

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

namespace ExpandedGate6970.H2307Data060

open P3 (K)
open K1_13 (Row shape)
open Low6969GateCell
open Low6969GateBilinear (tpOf opOf)
open ExpandedGate6970.Numeric
open scoped Polynomial

theorem newPrice {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : LowJoinOrdinaryPrices.Messages w Γ s) (hceil : LowJoinOrder.layerWidth * (LowJoinOrdinaryPrices.layerNeed-1) < LowJoinOrder.sourceRank)
    (hf : LowJoinOrdinaryPrices.SmallFactor f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : LowJoinOrdinaryPrices.ProperCut f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (LowJoinGateQuote.rayT (shape f)) (Gt.mat G) = true) :
    Γ.card ≤ LowJoinGateQuote.quote G (shape f) + LowJoinSharedPrice.additiveBase (shape f) l +
      LowJoinSharedThirdCut.preciseFee (shape f) l := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133446 (LowJoinOrdinaryPrices.bentLift 133446 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133447 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := LowJoinGateCell.price_T_precise hm hceil hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ LowJoinGateQuote.kT 133446
    (LowJoinOrdinaryPrices.bentLift 133446 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133447 (hiS G)).2
    (LowJoinOrdinaryPrices.bentLift LowJoinGateQuote.kT (shape f)).2 (LowJoinOrdinaryPrices.bentLift (LowJoinGateQuote.kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (LowJoinGateQuote.numT G (shape f)) DEN (Ax (LowJoinGateQuote.numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, LowJoinGateQuote.rayT, LowJoinGateQuote.numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (LowJoinGateQuote.hsum_of lv n length (by decide) hsum)
  simpa [LowJoinGateQuote.quote, show G.lift = false from rfl] using h

end ExpandedGate6970.H2307Data060
end Pack_Z6970H2307GateData060Price

section Pack_Z6970H2307GateData061Price

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

namespace ExpandedGate6970.H2307Data061

open P3 (K)
open K1_13 (Row shape)
open Low6969GateCell
open Low6969GateBilinear (tpOf opOf)
open ExpandedGate6970.Numeric
open scoped Polynomial

theorem newPrice {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : LowJoinOrdinaryPrices.Messages w Γ s) (hceil : LowJoinOrder.layerWidth * (LowJoinOrdinaryPrices.layerNeed-1) < LowJoinOrder.sourceRank)
    (hf : LowJoinOrdinaryPrices.SmallFactor f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : LowJoinOrdinaryPrices.ProperCut f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (LowJoinGateQuote.rayT (shape f)) (Gt.mat G) = true) :
    Γ.card ≤ LowJoinGateQuote.quote G (shape f) + LowJoinSharedPrice.additiveBase (shape f) l +
      LowJoinSharedThirdCut.preciseFee (shape f) l := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133446 (LowJoinOrdinaryPrices.bentLift 133446 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133447 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := LowJoinGateCell.price_T_precise hm hceil hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ LowJoinGateQuote.kT 133446
    (LowJoinOrdinaryPrices.bentLift 133446 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133447 (hiS G)).2
    (LowJoinOrdinaryPrices.bentLift LowJoinGateQuote.kT (shape f)).2 (LowJoinOrdinaryPrices.bentLift (LowJoinGateQuote.kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (LowJoinGateQuote.numT G (shape f)) DEN (Ax (LowJoinGateQuote.numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, LowJoinGateQuote.rayT, LowJoinGateQuote.numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (LowJoinGateQuote.hsum_of lv n length (by decide) hsum)
  simpa [LowJoinGateQuote.quote, show G.lift = false from rfl] using h

end ExpandedGate6970.H2307Data061
end Pack_Z6970H2307GateData061Price

section Pack_Z6970H2307GateData062Price

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

namespace ExpandedGate6970.H2307Data062

open P3 (K)
open K1_13 (Row shape)
open Low6969GateCell
open Low6969GateBilinear (tpOf opOf)
open ExpandedGate6970.Numeric
open scoped Polynomial

theorem newPrice {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : LowJoinOrdinaryPrices.Messages w Γ s) (hceil : LowJoinOrder.layerWidth * (LowJoinOrdinaryPrices.layerNeed-1) < LowJoinOrder.sourceRank)
    (hf : LowJoinOrdinaryPrices.SmallFactor f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : LowJoinOrdinaryPrices.ProperCut f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (LowJoinGateQuote.rayT (shape f)) (Gt.mat G) = true) :
    Γ.card ≤ LowJoinGateQuote.quote G (shape f) + LowJoinSharedPrice.additiveBase (shape f) l +
      LowJoinSharedThirdCut.preciseFee (shape f) l := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133446 (LowJoinOrdinaryPrices.bentLift 133446 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133447 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := LowJoinGateCell.price_T_precise hm hceil hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ LowJoinGateQuote.kT 133446
    (LowJoinOrdinaryPrices.bentLift 133446 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133447 (hiS G)).2
    (LowJoinOrdinaryPrices.bentLift LowJoinGateQuote.kT (shape f)).2 (LowJoinOrdinaryPrices.bentLift (LowJoinGateQuote.kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (LowJoinGateQuote.numT G (shape f)) DEN (Ax (LowJoinGateQuote.numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, LowJoinGateQuote.rayT, LowJoinGateQuote.numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (LowJoinGateQuote.hsum_of lv n length (by decide) hsum)
  simpa [LowJoinGateQuote.quote, show G.lift = false from rfl] using h

end ExpandedGate6970.H2307Data062
end Pack_Z6970H2307GateData062Price

section Pack_Z6970H2307GateData063Price

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

namespace ExpandedGate6970.H2307Data063

open P3 (K)
open K1_13 (Row shape)
open Low6969GateCell
open Low6969GateBilinear (tpOf opOf)
open ExpandedGate6970.Numeric
open scoped Polynomial

theorem newPrice {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : LowJoinOrdinaryPrices.Messages w Γ s) (hceil : LowJoinOrder.layerWidth * (LowJoinOrdinaryPrices.layerNeed-1) < LowJoinOrder.sourceRank)
    (hf : LowJoinOrdinaryPrices.SmallFactor f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : LowJoinOrdinaryPrices.ProperCut f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (LowJoinGateQuote.rayT (shape f)) (Gt.mat G) = true) :
    Γ.card ≤ LowJoinGateQuote.quote G (shape f) + LowJoinSharedPrice.additiveBase (shape f) l +
      LowJoinSharedThirdCut.preciseFee (shape f) l := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133446 (LowJoinOrdinaryPrices.bentLift 133446 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133447 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := LowJoinGateCell.price_T_precise hm hceil hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ LowJoinGateQuote.kT 133446
    (LowJoinOrdinaryPrices.bentLift 133446 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133447 (hiS G)).2
    (LowJoinOrdinaryPrices.bentLift LowJoinGateQuote.kT (shape f)).2 (LowJoinOrdinaryPrices.bentLift (LowJoinGateQuote.kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (LowJoinGateQuote.numT G (shape f)) DEN (Ax (LowJoinGateQuote.numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, LowJoinGateQuote.rayT, LowJoinGateQuote.numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (LowJoinGateQuote.hsum_of lv n length (by decide) hsum)
  simpa [LowJoinGateQuote.quote, show G.lift = false from rfl] using h

end ExpandedGate6970.H2307Data063
end Pack_Z6970H2307GateData063Price


end PackedOriginalSource

/- Transported from Checkpoint.LowJoinGatePackets64. -/
section PackedOriginalSource



set_option Elab.async false

section Pack_Z6970H2307GateData064Price

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

namespace ExpandedGate6970.H2307Data064

open P3 (K)
open K1_13 (Row shape)
open Low6969GateCell
open Low6969GateBilinear (tpOf opOf)
open ExpandedGate6970.Numeric
open scoped Polynomial

theorem newPrice {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : LowJoinOrdinaryPrices.Messages w Γ s) (hceil : LowJoinOrder.layerWidth * (LowJoinOrdinaryPrices.layerNeed-1) < LowJoinOrder.sourceRank)
    (hf : LowJoinOrdinaryPrices.SmallFactor f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : LowJoinOrdinaryPrices.ProperCut f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (LowJoinGateQuote.rayT (shape f)) (Gt.mat G) = true) :
    Γ.card ≤ LowJoinGateQuote.quote G (shape f) + LowJoinSharedPrice.additiveBase (shape f) l +
      LowJoinSharedThirdCut.preciseFee (shape f) l := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133446 (LowJoinOrdinaryPrices.bentLift 133446 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133447 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := LowJoinGateCell.price_T_precise hm hceil hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ LowJoinGateQuote.kT 133446
    (LowJoinOrdinaryPrices.bentLift 133446 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133447 (hiS G)).2
    (LowJoinOrdinaryPrices.bentLift LowJoinGateQuote.kT (shape f)).2 (LowJoinOrdinaryPrices.bentLift (LowJoinGateQuote.kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (LowJoinGateQuote.numT G (shape f)) DEN (Ax (LowJoinGateQuote.numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, LowJoinGateQuote.rayT, LowJoinGateQuote.numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (LowJoinGateQuote.hsum_of lv n length (by decide) hsum)
  simpa [LowJoinGateQuote.quote, show G.lift = false from rfl] using h

end ExpandedGate6970.H2307Data064
end Pack_Z6970H2307GateData064Price

section Pack_Z6970H2307GateData065Price

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

namespace ExpandedGate6970.H2307Data065

open P3 (K)
open K1_13 (Row shape)
open Low6969GateCell
open Low6969GateBilinear (tpOf opOf)
open ExpandedGate6970.Numeric
open scoped Polynomial

theorem newPrice {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : LowJoinOrdinaryPrices.Messages w Γ s) (hceil : LowJoinOrder.layerWidth * (LowJoinOrdinaryPrices.layerNeed-1) < LowJoinOrder.sourceRank)
    (hf : LowJoinOrdinaryPrices.SmallFactor f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : LowJoinOrdinaryPrices.ProperCut f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (LowJoinGateQuote.rayT (shape f)) (Gt.mat G) = true) :
    Γ.card ≤ LowJoinGateQuote.quote G (shape f) + LowJoinSharedPrice.additiveBase (shape f) l +
      LowJoinSharedThirdCut.preciseFee (shape f) l := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133446 (LowJoinOrdinaryPrices.bentLift 133446 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133447 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := LowJoinGateCell.price_T_precise hm hceil hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ LowJoinGateQuote.kT 133446
    (LowJoinOrdinaryPrices.bentLift 133446 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133447 (hiS G)).2
    (LowJoinOrdinaryPrices.bentLift LowJoinGateQuote.kT (shape f)).2 (LowJoinOrdinaryPrices.bentLift (LowJoinGateQuote.kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (LowJoinGateQuote.numT G (shape f)) DEN (Ax (LowJoinGateQuote.numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, LowJoinGateQuote.rayT, LowJoinGateQuote.numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (LowJoinGateQuote.hsum_of lv n length (by decide) hsum)
  simpa [LowJoinGateQuote.quote, show G.lift = false from rfl] using h

end ExpandedGate6970.H2307Data065
end Pack_Z6970H2307GateData065Price

section Pack_Z6970H2307GateData066Price

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

namespace ExpandedGate6970.H2307Data066

open P3 (K)
open K1_13 (Row shape)
open Low6969GateCell
open Low6969GateBilinear (tpOf opOf)
open ExpandedGate6970.Numeric
open scoped Polynomial

theorem newPrice {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : LowJoinOrdinaryPrices.Messages w Γ s) (hceil : LowJoinOrder.layerWidth * (LowJoinOrdinaryPrices.layerNeed-1) < LowJoinOrder.sourceRank)
    (hf : LowJoinOrdinaryPrices.SmallFactor f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : LowJoinOrdinaryPrices.ProperCut f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (LowJoinGateQuote.rayT (shape f)) (Gt.mat G) = true) :
    Γ.card ≤ LowJoinGateQuote.quote G (shape f) + LowJoinSharedPrice.additiveBase (shape f) l +
      LowJoinSharedThirdCut.preciseFee (shape f) l := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133366 (LowJoinOrdinaryPrices.bentLift 133366 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133367 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := LowJoinGateCell.price_T_precise hm hceil hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ LowJoinGateQuote.kT 133366
    (LowJoinOrdinaryPrices.bentLift 133366 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133367 (hiS G)).2
    (LowJoinOrdinaryPrices.bentLift LowJoinGateQuote.kT (shape f)).2 (LowJoinOrdinaryPrices.bentLift (LowJoinGateQuote.kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (LowJoinGateQuote.numT G (shape f)) DEN (Ax (LowJoinGateQuote.numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, LowJoinGateQuote.rayT, LowJoinGateQuote.numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (LowJoinGateQuote.hsum_of lv n length (by decide) hsum)
  simpa [LowJoinGateQuote.quote, show G.lift = false from rfl] using h

end ExpandedGate6970.H2307Data066
end Pack_Z6970H2307GateData066Price

section Pack_Z6970H2307GateData067Price

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

namespace ExpandedGate6970.H2307Data067

open P3 (K)
open K1_13 (Row shape)
open Low6969GateCell
open Low6969GateBilinear (tpOf opOf)
open ExpandedGate6970.Numeric
open scoped Polynomial

theorem newPrice {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : LowJoinOrdinaryPrices.Messages w Γ s) (hceil : LowJoinOrder.layerWidth * (LowJoinOrdinaryPrices.layerNeed-1) < LowJoinOrder.sourceRank)
    (hf : LowJoinOrdinaryPrices.SmallFactor f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : LowJoinOrdinaryPrices.ProperCut f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (LowJoinGateQuote.rayT (shape f)) (Gt.mat G) = true) :
    Γ.card ≤ LowJoinGateQuote.quote G (shape f) + LowJoinSharedPrice.additiveBase (shape f) l +
      LowJoinSharedThirdCut.preciseFee (shape f) l := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133375 (LowJoinOrdinaryPrices.bentLift 133375 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133376 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := LowJoinGateCell.price_T_precise hm hceil hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ LowJoinGateQuote.kT 133375
    (LowJoinOrdinaryPrices.bentLift 133375 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133376 (hiS G)).2
    (LowJoinOrdinaryPrices.bentLift LowJoinGateQuote.kT (shape f)).2 (LowJoinOrdinaryPrices.bentLift (LowJoinGateQuote.kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (LowJoinGateQuote.numT G (shape f)) DEN (Ax (LowJoinGateQuote.numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, LowJoinGateQuote.rayT, LowJoinGateQuote.numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (LowJoinGateQuote.hsum_of lv n length (by decide) hsum)
  simpa [LowJoinGateQuote.quote, show G.lift = false from rfl] using h

end ExpandedGate6970.H2307Data067
end Pack_Z6970H2307GateData067Price

section Pack_Z6970H2307GateData068Price

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

namespace ExpandedGate6970.H2307Data068

open P3 (K)
open K1_13 (Row shape)
open Low6969GateCell
open Low6969GateBilinear (tpOf opOf)
open ExpandedGate6970.Numeric
open scoped Polynomial

theorem newPrice {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : LowJoinOrdinaryPrices.Messages w Γ s) (hceil : LowJoinOrder.layerWidth * (LowJoinOrdinaryPrices.layerNeed-1) < LowJoinOrder.sourceRank)
    (hf : LowJoinOrdinaryPrices.SmallFactor f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : LowJoinOrdinaryPrices.ProperCut f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (LowJoinGateQuote.rayT (shape f)) (Gt.mat G) = true) :
    Γ.card ≤ LowJoinGateQuote.quote G (shape f) + LowJoinSharedPrice.additiveBase (shape f) l +
      LowJoinSharedThirdCut.preciseFee (shape f) l := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133375 (LowJoinOrdinaryPrices.bentLift 133375 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133376 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := LowJoinGateCell.price_T_precise hm hceil hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ LowJoinGateQuote.kT 133375
    (LowJoinOrdinaryPrices.bentLift 133375 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133376 (hiS G)).2
    (LowJoinOrdinaryPrices.bentLift LowJoinGateQuote.kT (shape f)).2 (LowJoinOrdinaryPrices.bentLift (LowJoinGateQuote.kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (LowJoinGateQuote.numT G (shape f)) DEN (Ax (LowJoinGateQuote.numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, LowJoinGateQuote.rayT, LowJoinGateQuote.numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (LowJoinGateQuote.hsum_of lv n length (by decide) hsum)
  simpa [LowJoinGateQuote.quote, show G.lift = false from rfl] using h

end ExpandedGate6970.H2307Data068
end Pack_Z6970H2307GateData068Price

section Pack_Z6970H2307GateData069Price

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

namespace ExpandedGate6970.H2307Data069

open P3 (K)
open K1_13 (Row shape)
open Low6969GateCell
open Low6969GateBilinear (tpOf opOf)
open ExpandedGate6970.Numeric
open scoped Polynomial

theorem newPrice {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : LowJoinOrdinaryPrices.Messages w Γ s) (hceil : LowJoinOrder.layerWidth * (LowJoinOrdinaryPrices.layerNeed-1) < LowJoinOrder.sourceRank)
    (hf : LowJoinOrdinaryPrices.SmallFactor f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : LowJoinOrdinaryPrices.ProperCut f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (LowJoinGateQuote.rayT (shape f)) (Gt.mat G) = true) :
    Γ.card ≤ LowJoinGateQuote.quote G (shape f) + LowJoinSharedPrice.additiveBase (shape f) l +
      LowJoinSharedThirdCut.preciseFee (shape f) l := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133375 (LowJoinOrdinaryPrices.bentLift 133375 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133376 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := LowJoinGateCell.price_T_precise hm hceil hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ LowJoinGateQuote.kT 133375
    (LowJoinOrdinaryPrices.bentLift 133375 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133376 (hiS G)).2
    (LowJoinOrdinaryPrices.bentLift LowJoinGateQuote.kT (shape f)).2 (LowJoinOrdinaryPrices.bentLift (LowJoinGateQuote.kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (LowJoinGateQuote.numT G (shape f)) DEN (Ax (LowJoinGateQuote.numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, LowJoinGateQuote.rayT, LowJoinGateQuote.numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (LowJoinGateQuote.hsum_of lv n length (by decide) hsum)
  simpa [LowJoinGateQuote.quote, show G.lift = false from rfl] using h

end ExpandedGate6970.H2307Data069
end Pack_Z6970H2307GateData069Price

section Pack_Z6970H2307GateData070Price

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

namespace ExpandedGate6970.H2307Data070

open P3 (K)
open K1_13 (Row shape)
open Low6969GateCell
open Low6969GateBilinear (tpOf opOf)
open ExpandedGate6970.Numeric
open scoped Polynomial

theorem newPrice {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : LowJoinOrdinaryPrices.Messages w Γ s) (hceil : LowJoinOrder.layerWidth * (LowJoinOrdinaryPrices.layerNeed-1) < LowJoinOrder.sourceRank)
    (hf : LowJoinOrdinaryPrices.SmallFactor f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : LowJoinOrdinaryPrices.ProperCut f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (LowJoinGateQuote.rayT (shape f)) (Gt.mat G) = true) :
    Γ.card ≤ LowJoinGateQuote.quote G (shape f) + LowJoinSharedPrice.additiveBase (shape f) l +
      LowJoinSharedThirdCut.preciseFee (shape f) l := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133375 (LowJoinOrdinaryPrices.bentLift 133375 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133376 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := LowJoinGateCell.price_T_precise hm hceil hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ LowJoinGateQuote.kT 133375
    (LowJoinOrdinaryPrices.bentLift 133375 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133376 (hiS G)).2
    (LowJoinOrdinaryPrices.bentLift LowJoinGateQuote.kT (shape f)).2 (LowJoinOrdinaryPrices.bentLift (LowJoinGateQuote.kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (LowJoinGateQuote.numT G (shape f)) DEN (Ax (LowJoinGateQuote.numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, LowJoinGateQuote.rayT, LowJoinGateQuote.numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (LowJoinGateQuote.hsum_of lv n length (by decide) hsum)
  simpa [LowJoinGateQuote.quote, show G.lift = false from rfl] using h

end ExpandedGate6970.H2307Data070
end Pack_Z6970H2307GateData070Price

section Pack_Z6970H2307GateData071Price

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

namespace ExpandedGate6970.H2307Data071

open P3 (K)
open K1_13 (Row shape)
open Low6969GateCell
open Low6969GateBilinear (tpOf opOf)
open ExpandedGate6970.Numeric
open scoped Polynomial

theorem newPrice {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : LowJoinOrdinaryPrices.Messages w Γ s) (hceil : LowJoinOrder.layerWidth * (LowJoinOrdinaryPrices.layerNeed-1) < LowJoinOrder.sourceRank)
    (hf : LowJoinOrdinaryPrices.SmallFactor f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : LowJoinOrdinaryPrices.ProperCut f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (LowJoinGateQuote.rayT (shape f)) (Gt.mat G) = true) :
    Γ.card ≤ LowJoinGateQuote.quote G (shape f) + LowJoinSharedPrice.additiveBase (shape f) l +
      LowJoinSharedThirdCut.preciseFee (shape f) l := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133375 (LowJoinOrdinaryPrices.bentLift 133375 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133376 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := LowJoinGateCell.price_T_precise hm hceil hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ LowJoinGateQuote.kT 133375
    (LowJoinOrdinaryPrices.bentLift 133375 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133376 (hiS G)).2
    (LowJoinOrdinaryPrices.bentLift LowJoinGateQuote.kT (shape f)).2 (LowJoinOrdinaryPrices.bentLift (LowJoinGateQuote.kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (LowJoinGateQuote.numT G (shape f)) DEN (Ax (LowJoinGateQuote.numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, LowJoinGateQuote.rayT, LowJoinGateQuote.numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (LowJoinGateQuote.hsum_of lv n length (by decide) hsum)
  simpa [LowJoinGateQuote.quote, show G.lift = false from rfl] using h

end ExpandedGate6970.H2307Data071
end Pack_Z6970H2307GateData071Price

section Pack_Z6970H2307GateData072Price

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

namespace ExpandedGate6970.H2307Data072

open P3 (K)
open K1_13 (Row shape)
open Low6969GateCell
open Low6969GateBilinear (tpOf opOf)
open ExpandedGate6970.Numeric
open scoped Polynomial

theorem newPrice {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : LowJoinOrdinaryPrices.Messages w Γ s) (hceil : LowJoinOrder.layerWidth * (LowJoinOrdinaryPrices.layerNeed-1) < LowJoinOrder.sourceRank)
    (hf : LowJoinOrdinaryPrices.SmallFactor f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : LowJoinOrdinaryPrices.ProperCut f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (LowJoinGateQuote.rayT (shape f)) (Gt.mat G) = true) :
    Γ.card ≤ LowJoinGateQuote.quote G (shape f) + LowJoinSharedPrice.additiveBase (shape f) l +
      LowJoinSharedThirdCut.preciseFee (shape f) l := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133375 (LowJoinOrdinaryPrices.bentLift 133375 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133376 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := LowJoinGateCell.price_T_precise hm hceil hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ LowJoinGateQuote.kT 133375
    (LowJoinOrdinaryPrices.bentLift 133375 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133376 (hiS G)).2
    (LowJoinOrdinaryPrices.bentLift LowJoinGateQuote.kT (shape f)).2 (LowJoinOrdinaryPrices.bentLift (LowJoinGateQuote.kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (LowJoinGateQuote.numT G (shape f)) DEN (Ax (LowJoinGateQuote.numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, LowJoinGateQuote.rayT, LowJoinGateQuote.numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (LowJoinGateQuote.hsum_of lv n length (by decide) hsum)
  simpa [LowJoinGateQuote.quote, show G.lift = false from rfl] using h

end ExpandedGate6970.H2307Data072
end Pack_Z6970H2307GateData072Price

section Pack_Z6970H2307GateData073Price

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

namespace ExpandedGate6970.H2307Data073

open P3 (K)
open K1_13 (Row shape)
open Low6969GateCell
open Low6969GateBilinear (tpOf opOf)
open ExpandedGate6970.Numeric
open scoped Polynomial

theorem newPrice {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : LowJoinOrdinaryPrices.Messages w Γ s) (hceil : LowJoinOrder.layerWidth * (LowJoinOrdinaryPrices.layerNeed-1) < LowJoinOrder.sourceRank)
    (hf : LowJoinOrdinaryPrices.SmallFactor f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : LowJoinOrdinaryPrices.ProperCut f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (LowJoinGateQuote.rayT (shape f)) (Gt.mat G) = true) :
    Γ.card ≤ LowJoinGateQuote.quote G (shape f) + LowJoinSharedPrice.additiveBase (shape f) l +
      LowJoinSharedThirdCut.preciseFee (shape f) l := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133375 (LowJoinOrdinaryPrices.bentLift 133375 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133376 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := LowJoinGateCell.price_T_precise hm hceil hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ LowJoinGateQuote.kT 133375
    (LowJoinOrdinaryPrices.bentLift 133375 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133376 (hiS G)).2
    (LowJoinOrdinaryPrices.bentLift LowJoinGateQuote.kT (shape f)).2 (LowJoinOrdinaryPrices.bentLift (LowJoinGateQuote.kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (LowJoinGateQuote.numT G (shape f)) DEN (Ax (LowJoinGateQuote.numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, LowJoinGateQuote.rayT, LowJoinGateQuote.numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (LowJoinGateQuote.hsum_of lv n length (by decide) hsum)
  simpa [LowJoinGateQuote.quote, show G.lift = false from rfl] using h

end ExpandedGate6970.H2307Data073
end Pack_Z6970H2307GateData073Price

section Pack_Z6970H2307GateData074Price

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

namespace ExpandedGate6970.H2307Data074

open P3 (K)
open K1_13 (Row shape)
open Low6969GateCell
open Low6969GateBilinear (tpOf opOf)
open ExpandedGate6970.Numeric
open scoped Polynomial

theorem newPrice {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : LowJoinOrdinaryPrices.Messages w Γ s) (hceil : LowJoinOrder.layerWidth * (LowJoinOrdinaryPrices.layerNeed-1) < LowJoinOrder.sourceRank)
    (hf : LowJoinOrdinaryPrices.SmallFactor f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : LowJoinOrdinaryPrices.ProperCut f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (LowJoinGateQuote.rayT (shape f)) (Gt.mat G) = true) :
    Γ.card ≤ LowJoinGateQuote.quote G (shape f) + LowJoinSharedPrice.additiveBase (shape f) l +
      LowJoinSharedThirdCut.preciseFee (shape f) l := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133375 (LowJoinOrdinaryPrices.bentLift 133375 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133376 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := LowJoinGateCell.price_T_precise hm hceil hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ LowJoinGateQuote.kT 133375
    (LowJoinOrdinaryPrices.bentLift 133375 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133376 (hiS G)).2
    (LowJoinOrdinaryPrices.bentLift LowJoinGateQuote.kT (shape f)).2 (LowJoinOrdinaryPrices.bentLift (LowJoinGateQuote.kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (LowJoinGateQuote.numT G (shape f)) DEN (Ax (LowJoinGateQuote.numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, LowJoinGateQuote.rayT, LowJoinGateQuote.numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (LowJoinGateQuote.hsum_of lv n length (by decide) hsum)
  simpa [LowJoinGateQuote.quote, show G.lift = false from rfl] using h

end ExpandedGate6970.H2307Data074
end Pack_Z6970H2307GateData074Price

section Pack_Z6970H2307GateData075Price

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

namespace ExpandedGate6970.H2307Data075

open P3 (K)
open K1_13 (Row shape)
open Low6969GateCell
open Low6969GateBilinear (tpOf opOf)
open ExpandedGate6970.Numeric
open scoped Polynomial

theorem newPrice {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : LowJoinOrdinaryPrices.Messages w Γ s) (hceil : LowJoinOrder.layerWidth * (LowJoinOrdinaryPrices.layerNeed-1) < LowJoinOrder.sourceRank)
    (hf : LowJoinOrdinaryPrices.SmallFactor f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : LowJoinOrdinaryPrices.ProperCut f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (LowJoinGateQuote.rayT (shape f)) (Gt.mat G) = true) :
    Γ.card ≤ LowJoinGateQuote.quote G (shape f) + LowJoinSharedPrice.additiveBase (shape f) l +
      LowJoinSharedThirdCut.preciseFee (shape f) l := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133375 (LowJoinOrdinaryPrices.bentLift 133375 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133376 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := LowJoinGateCell.price_T_precise hm hceil hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ LowJoinGateQuote.kT 133375
    (LowJoinOrdinaryPrices.bentLift 133375 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133376 (hiS G)).2
    (LowJoinOrdinaryPrices.bentLift LowJoinGateQuote.kT (shape f)).2 (LowJoinOrdinaryPrices.bentLift (LowJoinGateQuote.kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (LowJoinGateQuote.numT G (shape f)) DEN (Ax (LowJoinGateQuote.numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, LowJoinGateQuote.rayT, LowJoinGateQuote.numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (LowJoinGateQuote.hsum_of lv n length (by decide) hsum)
  simpa [LowJoinGateQuote.quote, show G.lift = false from rfl] using h

end ExpandedGate6970.H2307Data075
end Pack_Z6970H2307GateData075Price

section Pack_Z6970H2307GateData076Price

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

namespace ExpandedGate6970.H2307Data076

open P3 (K)
open K1_13 (Row shape)
open Low6969GateCell
open Low6969GateBilinear (tpOf opOf)
open ExpandedGate6970.Numeric
open scoped Polynomial

theorem newPrice {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : LowJoinOrdinaryPrices.Messages w Γ s) (hceil : LowJoinOrder.layerWidth * (LowJoinOrdinaryPrices.layerNeed-1) < LowJoinOrder.sourceRank)
    (hf : LowJoinOrdinaryPrices.SmallFactor f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : LowJoinOrdinaryPrices.ProperCut f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (LowJoinGateQuote.rayT (shape f)) (Gt.mat G) = true) :
    Γ.card ≤ LowJoinGateQuote.quote G (shape f) + LowJoinSharedPrice.additiveBase (shape f) l +
      LowJoinSharedThirdCut.preciseFee (shape f) l := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133375 (LowJoinOrdinaryPrices.bentLift 133375 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133376 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := LowJoinGateCell.price_T_precise hm hceil hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ LowJoinGateQuote.kT 133375
    (LowJoinOrdinaryPrices.bentLift 133375 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133376 (hiS G)).2
    (LowJoinOrdinaryPrices.bentLift LowJoinGateQuote.kT (shape f)).2 (LowJoinOrdinaryPrices.bentLift (LowJoinGateQuote.kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (LowJoinGateQuote.numT G (shape f)) DEN (Ax (LowJoinGateQuote.numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, LowJoinGateQuote.rayT, LowJoinGateQuote.numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (LowJoinGateQuote.hsum_of lv n length (by decide) hsum)
  simpa [LowJoinGateQuote.quote, show G.lift = false from rfl] using h

end ExpandedGate6970.H2307Data076
end Pack_Z6970H2307GateData076Price

section Pack_Z6970H2307GateData077Price

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

namespace ExpandedGate6970.H2307Data077

open P3 (K)
open K1_13 (Row shape)
open Low6969GateCell
open Low6969GateBilinear (tpOf opOf)
open ExpandedGate6970.Numeric
open scoped Polynomial

theorem newPrice {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : LowJoinOrdinaryPrices.Messages w Γ s) (hceil : LowJoinOrder.layerWidth * (LowJoinOrdinaryPrices.layerNeed-1) < LowJoinOrder.sourceRank)
    (hf : LowJoinOrdinaryPrices.SmallFactor f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : LowJoinOrdinaryPrices.ProperCut f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (LowJoinGateQuote.rayT (shape f)) (Gt.mat G) = true) :
    Γ.card ≤ LowJoinGateQuote.quote G (shape f) + LowJoinSharedPrice.additiveBase (shape f) l +
      LowJoinSharedThirdCut.preciseFee (shape f) l := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133375 (LowJoinOrdinaryPrices.bentLift 133375 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133376 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := LowJoinGateCell.price_T_precise hm hceil hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ LowJoinGateQuote.kT 133375
    (LowJoinOrdinaryPrices.bentLift 133375 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133376 (hiS G)).2
    (LowJoinOrdinaryPrices.bentLift LowJoinGateQuote.kT (shape f)).2 (LowJoinOrdinaryPrices.bentLift (LowJoinGateQuote.kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (LowJoinGateQuote.numT G (shape f)) DEN (Ax (LowJoinGateQuote.numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, LowJoinGateQuote.rayT, LowJoinGateQuote.numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (LowJoinGateQuote.hsum_of lv n length (by decide) hsum)
  simpa [LowJoinGateQuote.quote, show G.lift = false from rfl] using h

end ExpandedGate6970.H2307Data077
end Pack_Z6970H2307GateData077Price

section Pack_Z6970H2307GateData078Price

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

namespace ExpandedGate6970.H2307Data078

open P3 (K)
open K1_13 (Row shape)
open Low6969GateCell
open Low6969GateBilinear (tpOf opOf)
open ExpandedGate6970.Numeric
open scoped Polynomial

theorem newPrice {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : LowJoinOrdinaryPrices.Messages w Γ s) (hceil : LowJoinOrder.layerWidth * (LowJoinOrdinaryPrices.layerNeed-1) < LowJoinOrder.sourceRank)
    (hf : LowJoinOrdinaryPrices.SmallFactor f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : LowJoinOrdinaryPrices.ProperCut f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (LowJoinGateQuote.rayT (shape f)) (Gt.mat G) = true) :
    Γ.card ≤ LowJoinGateQuote.quote G (shape f) + LowJoinSharedPrice.additiveBase (shape f) l +
      LowJoinSharedThirdCut.preciseFee (shape f) l := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133375 (LowJoinOrdinaryPrices.bentLift 133375 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133376 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := LowJoinGateCell.price_T_precise hm hceil hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ LowJoinGateQuote.kT 133375
    (LowJoinOrdinaryPrices.bentLift 133375 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133376 (hiS G)).2
    (LowJoinOrdinaryPrices.bentLift LowJoinGateQuote.kT (shape f)).2 (LowJoinOrdinaryPrices.bentLift (LowJoinGateQuote.kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (LowJoinGateQuote.numT G (shape f)) DEN (Ax (LowJoinGateQuote.numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, LowJoinGateQuote.rayT, LowJoinGateQuote.numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (LowJoinGateQuote.hsum_of lv n length (by decide) hsum)
  simpa [LowJoinGateQuote.quote, show G.lift = false from rfl] using h

end ExpandedGate6970.H2307Data078
end Pack_Z6970H2307GateData078Price

section Pack_Z6970H2307GateData079Price

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

namespace ExpandedGate6970.H2307Data079

open P3 (K)
open K1_13 (Row shape)
open Low6969GateCell
open Low6969GateBilinear (tpOf opOf)
open ExpandedGate6970.Numeric
open scoped Polynomial

theorem newPrice {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : LowJoinOrdinaryPrices.Messages w Γ s) (hceil : LowJoinOrder.layerWidth * (LowJoinOrdinaryPrices.layerNeed-1) < LowJoinOrder.sourceRank)
    (hf : LowJoinOrdinaryPrices.SmallFactor f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : LowJoinOrdinaryPrices.ProperCut f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (LowJoinGateQuote.rayT (shape f)) (Gt.mat G) = true) :
    Γ.card ≤ LowJoinGateQuote.quote G (shape f) + LowJoinSharedPrice.additiveBase (shape f) l +
      LowJoinSharedThirdCut.preciseFee (shape f) l := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133375 (LowJoinOrdinaryPrices.bentLift 133375 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133376 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := LowJoinGateCell.price_T_precise hm hceil hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ LowJoinGateQuote.kT 133375
    (LowJoinOrdinaryPrices.bentLift 133375 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133376 (hiS G)).2
    (LowJoinOrdinaryPrices.bentLift LowJoinGateQuote.kT (shape f)).2 (LowJoinOrdinaryPrices.bentLift (LowJoinGateQuote.kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (LowJoinGateQuote.numT G (shape f)) DEN (Ax (LowJoinGateQuote.numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, LowJoinGateQuote.rayT, LowJoinGateQuote.numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (LowJoinGateQuote.hsum_of lv n length (by decide) hsum)
  simpa [LowJoinGateQuote.quote, show G.lift = false from rfl] using h

end ExpandedGate6970.H2307Data079
end Pack_Z6970H2307GateData079Price

section Pack_Z6970H2307GateData080Price

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

namespace ExpandedGate6970.H2307Data080

open P3 (K)
open K1_13 (Row shape)
open Low6969GateCell
open Low6969GateBilinear (tpOf opOf)
open ExpandedGate6970.Numeric
open scoped Polynomial

theorem newPrice {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : LowJoinOrdinaryPrices.Messages w Γ s) (hceil : LowJoinOrder.layerWidth * (LowJoinOrdinaryPrices.layerNeed-1) < LowJoinOrder.sourceRank)
    (hf : LowJoinOrdinaryPrices.SmallFactor f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : LowJoinOrdinaryPrices.ProperCut f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (LowJoinGateQuote.rayT (shape f)) (Gt.mat G) = true) :
    Γ.card ≤ LowJoinGateQuote.quote G (shape f) + LowJoinSharedPrice.additiveBase (shape f) l +
      LowJoinSharedThirdCut.preciseFee (shape f) l := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133375 (LowJoinOrdinaryPrices.bentLift 133375 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133376 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := LowJoinGateCell.price_T_precise hm hceil hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ LowJoinGateQuote.kT 133375
    (LowJoinOrdinaryPrices.bentLift 133375 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133376 (hiS G)).2
    (LowJoinOrdinaryPrices.bentLift LowJoinGateQuote.kT (shape f)).2 (LowJoinOrdinaryPrices.bentLift (LowJoinGateQuote.kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (LowJoinGateQuote.numT G (shape f)) DEN (Ax (LowJoinGateQuote.numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, LowJoinGateQuote.rayT, LowJoinGateQuote.numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (LowJoinGateQuote.hsum_of lv n length (by decide) hsum)
  simpa [LowJoinGateQuote.quote, show G.lift = false from rfl] using h

end ExpandedGate6970.H2307Data080
end Pack_Z6970H2307GateData080Price

section Pack_Z6970H2307GateData081Price

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

namespace ExpandedGate6970.H2307Data081

open P3 (K)
open K1_13 (Row shape)
open Low6969GateCell
open Low6969GateBilinear (tpOf opOf)
open ExpandedGate6970.Numeric
open scoped Polynomial

theorem newPrice {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : LowJoinOrdinaryPrices.Messages w Γ s) (hceil : LowJoinOrder.layerWidth * (LowJoinOrdinaryPrices.layerNeed-1) < LowJoinOrder.sourceRank)
    (hf : LowJoinOrdinaryPrices.SmallFactor f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : LowJoinOrdinaryPrices.ProperCut f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (LowJoinGateQuote.rayT (shape f)) (Gt.mat G) = true) :
    Γ.card ≤ LowJoinGateQuote.quote G (shape f) + LowJoinSharedPrice.additiveBase (shape f) l +
      LowJoinSharedThirdCut.preciseFee (shape f) l := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133375 (LowJoinOrdinaryPrices.bentLift 133375 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133376 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := LowJoinGateCell.price_T_precise hm hceil hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ LowJoinGateQuote.kT 133375
    (LowJoinOrdinaryPrices.bentLift 133375 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133376 (hiS G)).2
    (LowJoinOrdinaryPrices.bentLift LowJoinGateQuote.kT (shape f)).2 (LowJoinOrdinaryPrices.bentLift (LowJoinGateQuote.kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (LowJoinGateQuote.numT G (shape f)) DEN (Ax (LowJoinGateQuote.numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, LowJoinGateQuote.rayT, LowJoinGateQuote.numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (LowJoinGateQuote.hsum_of lv n length (by decide) hsum)
  simpa [LowJoinGateQuote.quote, show G.lift = false from rfl] using h

end ExpandedGate6970.H2307Data081
end Pack_Z6970H2307GateData081Price

section Pack_Z6970H2307GateData082Price

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

namespace ExpandedGate6970.H2307Data082

open P3 (K)
open K1_13 (Row shape)
open Low6969GateCell
open Low6969GateBilinear (tpOf opOf)
open ExpandedGate6970.Numeric
open scoped Polynomial

theorem newPrice {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : LowJoinOrdinaryPrices.Messages w Γ s) (hceil : LowJoinOrder.layerWidth * (LowJoinOrdinaryPrices.layerNeed-1) < LowJoinOrder.sourceRank)
    (hf : LowJoinOrdinaryPrices.SmallFactor f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : LowJoinOrdinaryPrices.ProperCut f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (LowJoinGateQuote.rayT (shape f)) (Gt.mat G) = true) :
    Γ.card ≤ LowJoinGateQuote.quote G (shape f) + LowJoinSharedPrice.additiveBase (shape f) l +
      LowJoinSharedThirdCut.preciseFee (shape f) l := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133375 (LowJoinOrdinaryPrices.bentLift 133375 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133376 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := LowJoinGateCell.price_T_precise hm hceil hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ LowJoinGateQuote.kT 133375
    (LowJoinOrdinaryPrices.bentLift 133375 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133376 (hiS G)).2
    (LowJoinOrdinaryPrices.bentLift LowJoinGateQuote.kT (shape f)).2 (LowJoinOrdinaryPrices.bentLift (LowJoinGateQuote.kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (LowJoinGateQuote.numT G (shape f)) DEN (Ax (LowJoinGateQuote.numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, LowJoinGateQuote.rayT, LowJoinGateQuote.numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (LowJoinGateQuote.hsum_of lv n length (by decide) hsum)
  simpa [LowJoinGateQuote.quote, show G.lift = false from rfl] using h

end ExpandedGate6970.H2307Data082
end Pack_Z6970H2307GateData082Price

section Pack_Z6970H2307GateData083Price

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

namespace ExpandedGate6970.H2307Data083

open P3 (K)
open K1_13 (Row shape)
open Low6969GateCell
open Low6969GateBilinear (tpOf opOf)
open ExpandedGate6970.Numeric
open scoped Polynomial

theorem newPrice {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : LowJoinOrdinaryPrices.Messages w Γ s) (hceil : LowJoinOrder.layerWidth * (LowJoinOrdinaryPrices.layerNeed-1) < LowJoinOrder.sourceRank)
    (hf : LowJoinOrdinaryPrices.SmallFactor f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : LowJoinOrdinaryPrices.ProperCut f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (LowJoinGateQuote.rayT (shape f)) (Gt.mat G) = true) :
    Γ.card ≤ LowJoinGateQuote.quote G (shape f) + LowJoinSharedPrice.additiveBase (shape f) l +
      LowJoinSharedThirdCut.preciseFee (shape f) l := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133375 (LowJoinOrdinaryPrices.bentLift 133375 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133376 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := LowJoinGateCell.price_T_precise hm hceil hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ LowJoinGateQuote.kT 133375
    (LowJoinOrdinaryPrices.bentLift 133375 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133376 (hiS G)).2
    (LowJoinOrdinaryPrices.bentLift LowJoinGateQuote.kT (shape f)).2 (LowJoinOrdinaryPrices.bentLift (LowJoinGateQuote.kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (LowJoinGateQuote.numT G (shape f)) DEN (Ax (LowJoinGateQuote.numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, LowJoinGateQuote.rayT, LowJoinGateQuote.numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (LowJoinGateQuote.hsum_of lv n length (by decide) hsum)
  simpa [LowJoinGateQuote.quote, show G.lift = false from rfl] using h

end ExpandedGate6970.H2307Data083
end Pack_Z6970H2307GateData083Price

section Pack_Z6970H2307GateData084Price

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

namespace ExpandedGate6970.H2307Data084

open P3 (K)
open K1_13 (Row shape)
open Low6969GateCell
open Low6969GateBilinear (tpOf opOf)
open ExpandedGate6970.Numeric
open scoped Polynomial

theorem newPrice {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : LowJoinOrdinaryPrices.Messages w Γ s) (hceil : LowJoinOrder.layerWidth * (LowJoinOrdinaryPrices.layerNeed-1) < LowJoinOrder.sourceRank)
    (hf : LowJoinOrdinaryPrices.SmallFactor f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : LowJoinOrdinaryPrices.ProperCut f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (LowJoinGateQuote.rayT (shape f)) (Gt.mat G) = true) :
    Γ.card ≤ LowJoinGateQuote.quote G (shape f) + LowJoinSharedPrice.additiveBase (shape f) l +
      LowJoinSharedThirdCut.preciseFee (shape f) l := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133446 (LowJoinOrdinaryPrices.bentLift 133446 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133447 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := LowJoinGateCell.price_T_precise hm hceil hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ LowJoinGateQuote.kT 133446
    (LowJoinOrdinaryPrices.bentLift 133446 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133447 (hiS G)).2
    (LowJoinOrdinaryPrices.bentLift LowJoinGateQuote.kT (shape f)).2 (LowJoinOrdinaryPrices.bentLift (LowJoinGateQuote.kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (LowJoinGateQuote.numT G (shape f)) DEN (Ax (LowJoinGateQuote.numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, LowJoinGateQuote.rayT, LowJoinGateQuote.numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (LowJoinGateQuote.hsum_of lv n length (by decide) hsum)
  simpa [LowJoinGateQuote.quote, show G.lift = false from rfl] using h

end ExpandedGate6970.H2307Data084
end Pack_Z6970H2307GateData084Price

section Pack_Z6970H2307GateData085Price

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

namespace ExpandedGate6970.H2307Data085

open P3 (K)
open K1_13 (Row shape)
open Low6969GateCell
open Low6969GateBilinear (tpOf opOf)
open ExpandedGate6970.Numeric
open scoped Polynomial

theorem newPrice {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : LowJoinOrdinaryPrices.Messages w Γ s) (hceil : LowJoinOrder.layerWidth * (LowJoinOrdinaryPrices.layerNeed-1) < LowJoinOrder.sourceRank)
    (hf : LowJoinOrdinaryPrices.SmallFactor f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : LowJoinOrdinaryPrices.ProperCut f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (LowJoinGateQuote.rayT (shape f)) (Gt.mat G) = true) :
    Γ.card ≤ LowJoinGateQuote.quote G (shape f) + LowJoinSharedPrice.additiveBase (shape f) l +
      LowJoinSharedThirdCut.preciseFee (shape f) l := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133446 (LowJoinOrdinaryPrices.bentLift 133446 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133447 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := LowJoinGateCell.price_T_precise hm hceil hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ LowJoinGateQuote.kT 133446
    (LowJoinOrdinaryPrices.bentLift 133446 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133447 (hiS G)).2
    (LowJoinOrdinaryPrices.bentLift LowJoinGateQuote.kT (shape f)).2 (LowJoinOrdinaryPrices.bentLift (LowJoinGateQuote.kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (LowJoinGateQuote.numT G (shape f)) DEN (Ax (LowJoinGateQuote.numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, LowJoinGateQuote.rayT, LowJoinGateQuote.numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (LowJoinGateQuote.hsum_of lv n length (by decide) hsum)
  simpa [LowJoinGateQuote.quote, show G.lift = false from rfl] using h

end ExpandedGate6970.H2307Data085
end Pack_Z6970H2307GateData085Price

section Pack_Z6970H2307GateData086Price

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

namespace ExpandedGate6970.H2307Data086

open P3 (K)
open K1_13 (Row shape)
open Low6969GateCell
open Low6969GateBilinear (tpOf opOf)
open ExpandedGate6970.Numeric
open scoped Polynomial

theorem newPrice {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : LowJoinOrdinaryPrices.Messages w Γ s) (hceil : LowJoinOrder.layerWidth * (LowJoinOrdinaryPrices.layerNeed-1) < LowJoinOrder.sourceRank)
    (hf : LowJoinOrdinaryPrices.SmallFactor f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : LowJoinOrdinaryPrices.ProperCut f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (LowJoinGateQuote.rayT (shape f)) (Gt.mat G) = true) :
    Γ.card ≤ LowJoinGateQuote.quote G (shape f) + LowJoinSharedPrice.additiveBase (shape f) l +
      LowJoinSharedThirdCut.preciseFee (shape f) l := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133446 (LowJoinOrdinaryPrices.bentLift 133446 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133447 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := LowJoinGateCell.price_T_precise hm hceil hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ LowJoinGateQuote.kT 133446
    (LowJoinOrdinaryPrices.bentLift 133446 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133447 (hiS G)).2
    (LowJoinOrdinaryPrices.bentLift LowJoinGateQuote.kT (shape f)).2 (LowJoinOrdinaryPrices.bentLift (LowJoinGateQuote.kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (LowJoinGateQuote.numT G (shape f)) DEN (Ax (LowJoinGateQuote.numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, LowJoinGateQuote.rayT, LowJoinGateQuote.numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (LowJoinGateQuote.hsum_of lv n length (by decide) hsum)
  simpa [LowJoinGateQuote.quote, show G.lift = false from rfl] using h

end ExpandedGate6970.H2307Data086
end Pack_Z6970H2307GateData086Price

section Pack_Z6970H2307GateData087Price

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

namespace ExpandedGate6970.H2307Data087

open P3 (K)
open K1_13 (Row shape)
open Low6969GateCell
open Low6969GateBilinear (tpOf opOf)
open ExpandedGate6970.Numeric
open scoped Polynomial

theorem newPrice {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : LowJoinOrdinaryPrices.Messages w Γ s) (hceil : LowJoinOrder.layerWidth * (LowJoinOrdinaryPrices.layerNeed-1) < LowJoinOrder.sourceRank)
    (hf : LowJoinOrdinaryPrices.SmallFactor f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : LowJoinOrdinaryPrices.ProperCut f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (LowJoinGateQuote.rayT (shape f)) (Gt.mat G) = true) :
    Γ.card ≤ LowJoinGateQuote.quote G (shape f) + LowJoinSharedPrice.additiveBase (shape f) l +
      LowJoinSharedThirdCut.preciseFee (shape f) l := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133446 (LowJoinOrdinaryPrices.bentLift 133446 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133447 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := LowJoinGateCell.price_T_precise hm hceil hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ LowJoinGateQuote.kT 133446
    (LowJoinOrdinaryPrices.bentLift 133446 (hiS G)).2 (LowJoinOrdinaryPrices.bentLift 133447 (hiS G)).2
    (LowJoinOrdinaryPrices.bentLift LowJoinGateQuote.kT (shape f)).2 (LowJoinOrdinaryPrices.bentLift (LowJoinGateQuote.kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (LowJoinGateQuote.numT G (shape f)) DEN (Ax (LowJoinGateQuote.numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, LowJoinGateQuote.rayT, LowJoinGateQuote.numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (LowJoinGateQuote.hsum_of lv n length (by decide) hsum)
  simpa [LowJoinGateQuote.quote, show G.lift = false from rfl] using h

end ExpandedGate6970.H2307Data087
end Pack_Z6970H2307GateData087Price

section Pack_Z6970H2307GateData088Price

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

namespace ExpandedGate6970.H2307Data088

open P3 (K)
open K1_13 (Row shape)
open Low6969GateCell
open Low6969GateBilinear (tpOf opOf)
open ExpandedGate6970.Numeric
open scoped Polynomial

theorem newPrice {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : LowJoinOrdinaryPrices.Messages w Γ s) (hceil : LowJoinOrder.layerWidth * (LowJoinOrdinaryPrices.layerNeed-1) < LowJoinOrder.sourceRank)
    (hf : LowJoinOrdinaryPrices.SmallFactor f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : LowJoinOrdinaryPrices.ProperCut f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true)
    (hth : thOK (LowJoinGateQuote.rayO (shape f)) (Gt.mat G) = true) :
    Γ.card ≤ LowJoinGateQuote.quote G (shape f) + LowJoinSharedPrice.additiveBase (shape f) l +
      LowJoinSharedThirdCut.preciseFee (shape f) l := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hcx : 3 * (shape f).t ≤ (shape f).j := (K1_13_7_1.shape_chamber f).2
  have hmatrix : ∀ i k, (opOf (K1_13.chart 133451 (hiS G).chamber) (K1_13.chart 133452 (hiS G).chamber)).ray i k = Gt.mat G i k := by decide +kernel
  have h := LowJoinGateCell.price_O_precise hm hceil hf hon hl cut chars hcx G ok rfl rfl
    (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩
    (K1_13.chart 133451 (hiS G).chamber) (K1_13.chart 133452 (hiS G).chamber)
    hmatrix
    (LowJoinGateQuote.numO G (shape f)) DEN (Ax (LowJoinGateQuote.numO G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, LowJoinGateQuote.rayO, LowJoinGateQuote.numO] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (LowJoinGateQuote.hsum_of lv n length (by decide) hsum)
  simpa [LowJoinGateQuote.quote, show G.lift = true from rfl] using h

end ExpandedGate6970.H2307Data088
end Pack_Z6970H2307GateData088Price

section Pack_Z6970H2307GateData089Price

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

namespace ExpandedGate6970.H2307Data089

open P3 (K)
open K1_13 (Row shape)
open Low6969GateCell
open Low6969GateBilinear (tpOf opOf)
open ExpandedGate6970.Numeric
open scoped Polynomial

theorem newPrice {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : LowJoinOrdinaryPrices.Messages w Γ s) (hceil : LowJoinOrder.layerWidth * (LowJoinOrdinaryPrices.layerNeed-1) < LowJoinOrder.sourceRank)
    (hf : LowJoinOrdinaryPrices.SmallFactor f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : LowJoinOrdinaryPrices.ProperCut f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true)
    (hth : thOK (LowJoinGateQuote.rayO (shape f)) (Gt.mat G) = true) :
    Γ.card ≤ LowJoinGateQuote.quote G (shape f) + LowJoinSharedPrice.additiveBase (shape f) l +
      LowJoinSharedThirdCut.preciseFee (shape f) l := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hcx : 3 * (shape f).t ≤ (shape f).j := (K1_13_7_1.shape_chamber f).2
  have hmatrix : ∀ i k, (opOf (K1_13.chart 133451 (hiS G).chamber) (K1_13.chart 133452 (hiS G).chamber)).ray i k = Gt.mat G i k := by decide +kernel
  have h := LowJoinGateCell.price_O_precise hm hceil hf hon hl cut chars hcx G ok rfl rfl
    (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩
    (K1_13.chart 133451 (hiS G).chamber) (K1_13.chart 133452 (hiS G).chamber)
    hmatrix
    (LowJoinGateQuote.numO G (shape f)) DEN (Ax (LowJoinGateQuote.numO G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, LowJoinGateQuote.rayO, LowJoinGateQuote.numO] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (LowJoinGateQuote.hsum_of lv n length (by decide) hsum)
  simpa [LowJoinGateQuote.quote, show G.lift = true from rfl] using h

end ExpandedGate6970.H2307Data089
end Pack_Z6970H2307GateData089Price

section Pack_Z6970H2307GateData090Price

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

namespace ExpandedGate6970.H2307Data090

open P3 (K)
open K1_13 (Row shape)
open Low6969GateCell
open Low6969GateBilinear (tpOf opOf)
open ExpandedGate6970.Numeric
open scoped Polynomial

theorem newPrice {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : LowJoinOrdinaryPrices.Messages w Γ s) (hceil : LowJoinOrder.layerWidth * (LowJoinOrdinaryPrices.layerNeed-1) < LowJoinOrder.sourceRank)
    (hf : LowJoinOrdinaryPrices.SmallFactor f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : LowJoinOrdinaryPrices.ProperCut f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true)
    (hth : thOK (LowJoinGateQuote.rayO (shape f)) (Gt.mat G) = true) :
    Γ.card ≤ LowJoinGateQuote.quote G (shape f) + LowJoinSharedPrice.additiveBase (shape f) l +
      LowJoinSharedThirdCut.preciseFee (shape f) l := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hcx : 3 * (shape f).t ≤ (shape f).j := (K1_13_7_1.shape_chamber f).2
  have hmatrix : ∀ i k, (opOf (K1_13.chart 133451 (hiS G).chamber) (K1_13.chart 133452 (hiS G).chamber)).ray i k = Gt.mat G i k := by decide +kernel
  have h := LowJoinGateCell.price_O_precise hm hceil hf hon hl cut chars hcx G ok rfl rfl
    (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩
    (K1_13.chart 133451 (hiS G).chamber) (K1_13.chart 133452 (hiS G).chamber)
    hmatrix
    (LowJoinGateQuote.numO G (shape f)) DEN (Ax (LowJoinGateQuote.numO G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, LowJoinGateQuote.rayO, LowJoinGateQuote.numO] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (LowJoinGateQuote.hsum_of lv n length (by decide) hsum)
  simpa [LowJoinGateQuote.quote, show G.lift = true from rfl] using h

end ExpandedGate6970.H2307Data090
end Pack_Z6970H2307GateData090Price

section Pack_Z6970H2307GateData091Price

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

namespace ExpandedGate6970.H2307Data091

open P3 (K)
open K1_13 (Row shape)
open Low6969GateCell
open Low6969GateBilinear (tpOf opOf)
open ExpandedGate6970.Numeric
open scoped Polynomial

theorem newPrice {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : LowJoinOrdinaryPrices.Messages w Γ s) (hceil : LowJoinOrder.layerWidth * (LowJoinOrdinaryPrices.layerNeed-1) < LowJoinOrder.sourceRank)
    (hf : LowJoinOrdinaryPrices.SmallFactor f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : LowJoinOrdinaryPrices.ProperCut f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true)
    (hth : thOK (LowJoinGateQuote.rayO (shape f)) (Gt.mat G) = true) :
    Γ.card ≤ LowJoinGateQuote.quote G (shape f) + LowJoinSharedPrice.additiveBase (shape f) l +
      LowJoinSharedThirdCut.preciseFee (shape f) l := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hcx : 3 * (shape f).t ≤ (shape f).j := (K1_13_7_1.shape_chamber f).2
  have hmatrix : ∀ i k, (opOf (K1_13.chart 133451 (hiS G).chamber) (K1_13.chart 133452 (hiS G).chamber)).ray i k = Gt.mat G i k := by decide +kernel
  have h := LowJoinGateCell.price_O_precise hm hceil hf hon hl cut chars hcx G ok rfl rfl
    (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩
    (K1_13.chart 133451 (hiS G).chamber) (K1_13.chart 133452 (hiS G).chamber)
    hmatrix
    (LowJoinGateQuote.numO G (shape f)) DEN (Ax (LowJoinGateQuote.numO G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, LowJoinGateQuote.rayO, LowJoinGateQuote.numO] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (LowJoinGateQuote.hsum_of lv n length (by decide) hsum)
  simpa [LowJoinGateQuote.quote, show G.lift = true from rfl] using h

end ExpandedGate6970.H2307Data091
end Pack_Z6970H2307GateData091Price

section Pack_Z6970H2307GateData092Price

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

namespace ExpandedGate6970.H2307Data092

open P3 (K)
open K1_13 (Row shape)
open Low6969GateCell
open Low6969GateBilinear (tpOf opOf)
open ExpandedGate6970.Numeric
open scoped Polynomial

theorem newPrice {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : LowJoinOrdinaryPrices.Messages w Γ s) (hceil : LowJoinOrder.layerWidth * (LowJoinOrdinaryPrices.layerNeed-1) < LowJoinOrder.sourceRank)
    (hf : LowJoinOrdinaryPrices.SmallFactor f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : LowJoinOrdinaryPrices.ProperCut f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true)
    (hth : thOK (LowJoinGateQuote.rayO (shape f)) (Gt.mat G) = true) :
    Γ.card ≤ LowJoinGateQuote.quote G (shape f) + LowJoinSharedPrice.additiveBase (shape f) l +
      LowJoinSharedThirdCut.preciseFee (shape f) l := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hcx : 3 * (shape f).t ≤ (shape f).j := (K1_13_7_1.shape_chamber f).2
  have hmatrix : ∀ i k, (opOf (K1_13.chart 133451 (hiS G).chamber) (K1_13.chart 133452 (hiS G).chamber)).ray i k = Gt.mat G i k := by decide +kernel
  have h := LowJoinGateCell.price_O_precise hm hceil hf hon hl cut chars hcx G ok rfl rfl
    (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩
    (K1_13.chart 133451 (hiS G).chamber) (K1_13.chart 133452 (hiS G).chamber)
    hmatrix
    (LowJoinGateQuote.numO G (shape f)) DEN (Ax (LowJoinGateQuote.numO G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, LowJoinGateQuote.rayO, LowJoinGateQuote.numO] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (LowJoinGateQuote.hsum_of lv n length (by decide) hsum)
  simpa [LowJoinGateQuote.quote, show G.lift = true from rfl] using h

end ExpandedGate6970.H2307Data092
end Pack_Z6970H2307GateData092Price


end PackedOriginalSource
