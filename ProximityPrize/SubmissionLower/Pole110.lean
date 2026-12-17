import ProximityPrize.SubmissionLower.Budget110
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8000
set_option maxSynthPendingDepth 24
namespace Oct86.Physical110
noncomputable section
open Finset Polynomial
open K1 (I)
open K1_14 (L FX Jet Seeds Shape)
open K1_14_1
open Research6966
open Research6966.PhysicalPrimitiveCoeffs (phys)
open scoped Polynomial
local notation (priority := high) "X" => Polynomial.X
open K1_14_2_2_2_1 (jetDegree seedDegree jetDegree_le seedDegree_le jetDegree_mul seedDegree_mul)
open Research6966.PadeNativeQuotient (axis axis_le axis_mul)
open K1_14_1_4 (centerBase doubleMap)
open KoalaRect (rectComplete rectEvaluated seedSupport)

open Research6966.SourceW110 (weight bounded_iff weight_product)

theorem scalar_forward {h : ℕ} {D : PoleData h} (Crt : CRTLift D) :
    forward Crt (jetConstant (phys (poleProduct D))) = jetConstant (rawBlock D) := by
  let A := phys (poleProduct D)
  change Polynomial.eval₂ _ _ (C (C A)) = _
  rw [eval₂_C]
  change Polynomial.eval₂ _ _ (C A) = _
  rw [eval₂_C]
  change jetConstant ((A.map (algebraMap SeedPoly SeedField))) = (jetConstant (rawBlock D) : RawSource)
  unfold A phys rawBlock
  rw [coe_mapRingHom, Polynomial.map_map]
  rfl

theorem scalar_ne {p : L[X]} (pn : p ≠ 0) : phys p ≠ 0 := by
  exact (map_ne_zero_iff _ (show Function.Injective phys from
    Polynomial.map_injective _ (MvPolynomial.C_injective _ _))).mpr pn

theorem pole_ne {h : ℕ} (D : PoleData h) : poleProduct D ≠ 0 :=
  mul_ne_zero (D.monic 0).ne_zero (D.monic 1).ne_zero

theorem pole_deg {h : ℕ} (D : PoleData h) : (poleProduct D).natDegree = 2*h := by
  rw [poleProduct,natDegree_mul (D.monic 0).ne_zero (D.monic 1).ne_zero,D.degree,D.degree,two_mul]

def replacement {h : ℕ} (D : PoleData h) (p : L[X]) (d : ℕ) :=
  p^2 * (poleProduct D)^(2*d)

theorem replace_pole {h : ℕ} {D : PoleData h} (Crt : CRTLift D)
    {Q : Source} (s : Shape) (p : L[X]) (d : ℕ)
    (div : (jetConstant ((rawBlock D)^(s.B+s.J)) : RawSource) ∣
        (jetConstant ((rawBlock D)^(2*d)) : RawSource) * forward Crt Q) :
    jetConstant (phys (replacement D p d))*Q ∈ poleSpace Crt s := by
  change _ ∣ forward Crt _
  rw [replacement,map_mul phys,map_pow phys,map_pow phys,map_mul jetConstant,
    map_pow jetConstant,map_pow jetConstant,map_pow jetConstant,map_mul (forward Crt),map_mul (forward Crt),
    map_pow (forward Crt),map_pow (forward Crt),scalar_forward,mul_assoc]
  rw [map_pow,map_pow] at div
  exact dvd_mul_of_dvd_right div _

theorem replace_degree {h : ℕ} (D : PoleData h) {P : Source}
    (pn : P ≠ 0) (bd : ∀ j i : ℕ, P.natDegree < i+j → (P.coeff j).coeff i = 0)
    (u : Fin 2 → L) (lim : ((P.coeff P.natDegree).coeff 0).natDegree + 4*h*P.natDegree ≤
         (131070+h) * P.natDegree) :
    weight (k:=SeedPoly) (131071+h) (131070+h)
        (jetConstant (phys (replacement D (((P.coeff P.natDegree).coeff 0).map (MvPolynomial.eval u)) P.natDegree))) ≤
      weight (k:=SeedPoly) (131071+h) (131070+h) P := by
  apply le_trans (weight_scalar _ _ _)
  apply le_trans (Polynomial.natDegree_map_le)
  apply le_trans (natDegree_mul_le)
  rw [natDegree_pow,natDegree_pow,pole_deg]
  have np := Polynomial.natDegree_map_le (p := ((P.coeff P.natDegree).coeff 0)) (f := MvPolynomial.eval u)
  have pay := weight_top pn bd (131071+h) (131070+h)
  rw [show 2*P.natDegree*(2*h) = 4*h*P.natDegree by ring]
  omega

end
end Oct86.Physical110

