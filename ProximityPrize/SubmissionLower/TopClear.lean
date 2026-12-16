import ProximityPrize.SubmissionLower.TopModel
import ProximityPrize.SubmissionLower.Oct86Aux
import ProximityPrize.SubmissionLower.R6966ProofPhysicalHelperTariff
import ProximityPrize.SubmissionLower.R6966ProofHelperWeightCap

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
open K1_14_1_4 (rawBlock_monic rawBlock_degree substitute rawOrdinate rawVelocity)
open K1_14_1 (genericCoefficients crtPolynomial)
open PhysicalPrimitiveCoeffs (rawCoeff)

theorem prime_raw {F : Source} (pr : Prime F) (pos : 0 < F.natDegree) :
    Prime (doubleMap rawCoeff F) := by
  have inj : Function.Injective rawCoeff :=
    map_injective _ (IsFractionRing.injective SeedPoly SeedField)
  refine GlobalPrimitive.prime_image (doubleMap rawCoeff)
    (map_injective _ (map_injective _ inj)) (GlobalPrimitive.lift_clear _
       (GlobalPrimitive.lift_clear _ PhysicalPrimitiveCoeffs.raw_clears)) pr ?_
  intro h
  have eq := natDegree_eq_zero_of_isUnit h
  change (F.map (mapRingHom rawCoeff)).natDegree = 0 at eq
  rw [natDegree_map_eq_of_injective (map_injective _ inj)] at eq
  omega

theorem cancel_scalar {R : Type} [CommRing R] [IsDomain R] {F : R[X][X]}
    (pr : Prime F) (pos : 0 < F.natDegree) {g p : R} (gn : g ≠ 0)
    (hd : jetConstant g ∣ jetConstant p * F) : g ∣ p := by
  obtain ⟨Q,eq⟩ := hd
  have df : F ∣ jetConstant g * Q := eq ▸ dvd_mul_left _ _
  rcases pr.dvd_or_dvd df with bad|good
  · have wild := natDegree_le_of_dvd bad (C_ne_zero.mpr (C_ne_zero.mpr gn))
    simp [jetConstant] at wild;omega
  obtain ⟨A,rfl⟩ := good
  have e' : jetConstant p = jetConstant g * A := by
    apply mul_right_cancel₀ pr.ne_zero
    rw [eq];ring
  have c := congrArg (fun P : R[X][X] => (P.coeff 0).coeff 0) e'
  simp only [jetConstant,RingHom.comp_apply,coeff_C_mul,coeff_C_zero] at c
  exact ⟨_,c⟩

theorem evX {A T : Type} [CommRing A] [CommRing T] (f : A →+* T) (x : T) :
    eval₂RingHom f x Polynomial.X = x := by simp

theorem evC {A T : Type} [CommRing A] [CommRing T] (f : A →+* T) (x : T) (a : A) :
    eval₂RingHom f x (Polynomial.C a) = f a := by simp

theorem clear_eval {R : Type} [CommRing R] [IsDomain R]
    {K : Type} [Field K] (j : R →+* K) (inj : Function.Injective j)
    {B : Type} [CommRing B] (f : B →+* R) (y v P : R) (hp : P ≠ 0)
    (a : ℕ) (M : B[X][X])
    (hcap : ∀ b i, (M.coeff b).coeff i ≠ 0 → i+b ≤ a) :
    ∃ Q : R, j Q = j P ^ a * eval₂RingHom
      (eval₂RingHom (j.comp f) (j y / j P)) (j v / j P) M := by
  classical
  have pn := (map_ne_zero_iff _ inj).mpr hp
  let term (b i : ℕ) := f ((M.coeff b).coeff i) * y^i * v^b * P^(a-(i+b))
  refine ⟨∑ b ∈ M.support, ∑ i ∈ (M.coeff b).support, term b i, ?_⟩
  conv_rhs => rw [M.as_sum_support_C_mul_X_pow]
  rw [map_sum,map_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro b _
  rw [map_mul,map_pow,evX,evC]
  conv_rhs => rw [(M.coeff b).as_sum_support_C_mul_X_pow]
  rw [map_sum,map_sum,Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i hi
  have le := hcap b i (mem_support_iff.mp hi)
  simp only [term,map_mul,map_pow,evX,evC,RingHom.comp_apply]
  rw [show j P ^ a = j P ^ (a-(i+b)) * (j P ^ i * j P ^ b) by
    rw [← pow_add, ← pow_add, Nat.sub_add_cancel le]]
  rw [div_pow,div_pow]
  field_simp

end
end Research6966.TopSlope
