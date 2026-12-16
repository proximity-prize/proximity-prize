import ProximityPrize.SubmissionLower.TopContent
import ProximityPrize.SubmissionLower.TopProduct
import ProximityPrize.SubmissionLower.TopBack

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxSynthPendingDepth 24
set_option backward.isDefEq.respectTransparency false

namespace Research6966.TopSlope
open Polynomial Finset
open K1_14 (Jet L Shape FX)
open K1_14_1 (SeedPoly SeedField Source RawSource PoleData CRTLift centerEval jetConstant
  atPhysical rawBlock forward poleProduct nodeL seedWeight coeffAt)
open K1_14_1_4 (doubleMap evalRaw centerBase)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open KoalaRect (rectEvaluated rectComplete)
open scoped Polynomial
noncomputable section
open PhysicalPrimitiveCoeffs (rawCoeff phys)
open K1_14_1_4 (Bounded bounded_mono bounded_add bounded_mul bounded_pow
  bounded_y bounded_jetConstant bounded_sum rawBlock_monic rawBlock_degree)
open RawPhysicalDegree (weight weight_product bounded_iff)

theorem scalarize_content {h : ℕ} {D : PoleData h} {Crt : CRTLift D} {F : Source}
    (nf : F ≠ 0) {γ : SeedField[X]} (div : jetConstant γ ∣ forward Crt F)
    {g : L[X]} (gm : g.Monic) (fac : γ = C γ.leadingCoeff * g.map (algebraMap L SeedField))
    (z : Fin 2 → L) :
    C g ∣ C (poleProduct D ^ depth F) * evalLead F z := by
  have hp := forward_content nf div
  rw [C_dvd_iff_dvd_coeff]
  intro i
  have hd := (C_dvd_iff_dvd_coeff _ _).mp hp i
  rw [coeff_C_mul,coeff_map] at hd
  have hd' : g.map (algebraMap L SeedField) ∣
      rawCoeff (phys (poleProduct D ^ depth F) * F.leadingCoeff.coeff i) := by
    rw [map_mul,raw_map,Polynomial.map_pow]
    exact dvd_trans (show g.map _ ∣ γ from ⟨C γ.leadingCoeff,by rw [mul_comm];exact fac⟩) hd
  have h := scalar_dvd gm z hd'
  rw [Polynomial.map_mul,scalar_map] at h
  rw [coeff_C_mul,evalLead,coeff_map]
  exact h

theorem repair_pole {h : ℕ} {D : PoleData h} {Crt : CRTLift D} {F : Source}
    (nf : F ≠ 0) {γ : SeedField[X]} (ny : γ ≠ 0) (div : jetConstant γ ∣ forward Crt F)
    {g : L[X]} (gm : g.Monic) (fac : γ = C γ.leadingCoeff * g.map (algebraMap L SeedField))
    (z : Fin 2 → L) {U : L[X]} (rel : poleProduct D ^ (2*depth F) = g*U) :
    jetConstant γ ∣ forward Crt (repair F z U) := by
  have hw := scalarize_content nf div gm fac z
  obtain ⟨V,eq⟩ := hw
  have hR : C U * (evalLead F z)^2 = C g * V^2 := by
    apply mul_left_cancel₀ (C_ne_zero.mpr gm.ne_zero)
    rw [← mul_assoc,← map_mul,← rel,Nat.mul_comm 2,pow_mul,map_pow,← mul_pow,eq,mul_pow]
    ring
  have eq' : forward Crt (jetConstant (phys g)) =
        jetConstant (g.map (algebraMap L SeedField)) := by
    rw [← raw_map]
    rw [K1_14_1_4.forward_apply]
    simp [K1_14_1_4.substitute,jetConstant];rfl
  have hr : repair F z U = jetConstant (phys g) * scalarRow (V^2) := by
    rw [repair,hR]
    simp only [scalarRow,Polynomial.map_mul,Polynomial.map_C,map_mul]; rfl
  rw [hr,map_mul,eq']
  apply dvd_mul_of_dvd_left
  apply _root_.map_dvd
  rw [fac]
  exact (associated_unit_mul_left _ _ (isUnit_C.mpr (leadingCoeff_ne_zero.mpr ny).isUnit)).dvd

theorem repair_height (h : ℕ) (F : Source) (z : Fin 2 → L) (U : L[X]) :
    height h (repair F z U) ≤ U.natDegree +
      2 * weight (131071+h) (131070+h) (C (F.leadingCoeff.map rawCoeff)) := by
  let u := 131071+h
  let v := 131070+h
  let W := weight u v (C (F.leadingCoeff.map rawCoeff))
  have first : Bounded u v U.natDegree (jetConstant (phys U)) :=
    bounded_jetConstant natDegree_map_le
  have last : Bounded u v W (scalarRow (evalLead F z)) := by
    intro j i n hn
    have j0 : j = 0 := by by_contra h';simp [scalarRow,coeff_C,h'] at hn
    subst j
    simp only [scalarRow,evalLead,coeff_C_zero,coeff_map,coe_mapRingHom] at hn
    have co : ((F.leadingCoeff.coeff i).coeff n) ≠ 0 := by
      intro eq;apply hn;rw [eq,map_zero,map_zero]
    have b : Bounded u v W (C (F.leadingCoeff.map rawCoeff)) :=
      (bounded_iff ..).mpr le_rfl
    refine b 0 i n ?_
    simp only [rawCoeff,coeff_C_zero,coeff_map,coe_mapRingHom]
    exact (map_ne_zero_iff _ (IsFractionRing.injective SeedPoly SeedField)).mpr co
  rw [height_iff,repair_eq,Nat.mul_comm 2]
  exact bounded_mul first (bounded_pow last _)

end
end Research6966.TopSlope
