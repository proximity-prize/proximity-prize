import ProximityPrize.SubmissionBinaryLower.ExteriorClean6411
import ProximityPrize.SubmissionBinaryLower.ExteriorRemainder6411
open Polynomial
namespace ProximityPrize.SubmissionBinaryLower.B6407MixedGradedShear
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402LocatorDivision
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {K L : Type} [Field K] [Field L] [CharP L 2]
local notation (priority := high) "X" => Polynomial.X

noncomputable def liftExterior6411 (e : K→+*L) :
    BiPoly (Polynomial K) →+* BiPoly (Polynomial L) :=
  Polynomial.mapRingHom (Polynomial.mapRingHom (Polynomial.mapRingHom e))

theorem exterior_divisor_descends6411 (e : K→+*L) (rho : K[X]) (hr : rho.Monic)
    (roots : Finset L) (split : rho.map e=∏ a∈roots,(X-C a)) (b : ℕ)
    (Q : BiPoly (Polynomial K))
    (div : ∀ a∈roots,fibre a^(2*b)∣liftExterior6411 e Q) :
    spatialEmbed6411 (rho^(2*b)) ∣ Q := by
  classical
  let χ : K[X]→+*L[X] := Polynomial.mapRingHom e
  have comm : χ.comp C = C.comp e := by ext u; simp [χ]
  have pp : spatialEmbed6411 ((rho.map e)^(2*b))=locator (Function.Embedding.refl L) roots b := by
    rw [split,←Finset.prod_pow]
    simp [spatialEmbed6411,locator,fibre]
  have mapped : spatialEmbed6411 ((rho.map e)^(2*b)) ∣ liftExterior6411 e Q := by
    rw [pp]
    apply Finset.prod_dvd_of_coprime
    · intro i _ j _ h
      have hu : IsUnit (i-j) := (sub_ne_zero.mpr h).isUnit
      have huu : IsUnit (C i-C j) := by rw [←map_sub]; exact hu.map C
      exact ((isCoprime_X_sub_C_of_isUnit_sub huu).map C).pow
    · exact div
  change C (((rho.map e)^(2*b)).map C) ∣ Q.map (Polynomial.mapRingHom χ) at mapped
  change C ((rho^(2*b)).map C) ∣ Q
  rw [C_dvd_iff_dvd_coeff] at mapped ⊢
  intro j
  apply (map_dvd_map χ (Polynomial.map_injective e e.injective) ((hr.pow _).map C)).mp
  have h := mapped j
  rw [coeff_map] at h
  have e1 : (((rho^(2*b)).map C).map χ) = (((rho.map e)^(2*b)).map C) := by
    rw [Polynomial.map_map,comm,←Polynomial.map_map,Polynomial.map_pow]
  rw [e1]
  exact h

#print axioms exterior_divisor_descends6411
end ProximityPrize.SubmissionBinaryLower.B6407MixedGradedShear
