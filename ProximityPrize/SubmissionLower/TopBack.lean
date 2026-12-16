import ProximityPrize.SubmissionLower.TopClear
import ProximityPrize.SubmissionLower.TopTotal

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

private theorem inverse_dvd {B : Type} [CommRing B] [IsDomain B]
    (p f u d : B) (pn : p ≠ 0)
    (F M : B[X][X]) (γ : B) (gn : γ ≠ 0) (a : ℕ)
    (pr : Prime F) (pos : 0 < F.natDegree)
    (hcap : ∀ b i, (M.coeff b).coeff i ≠ 0 → i+b ≤ a)
    (image : substitute (RingHom.id B) (jetConstant p * C Polynomial.X + jetConstant f)
        (jetConstant p * Polynomial.X + jetConstant u * C Polynomial.X + jetConstant d) F =
        jetConstant γ * M) : γ ∣ p^(2*a) := by
  let j := algebraMap B[X][X] (FractionRing B[X][X])
  have inj := IsFractionRing.injective B[X][X] (FractionRing B[X][X])
  let P : B[X][X] := jetConstant p
  let A : B[X][X] := C Polynomial.X - jetConstant f
  let V : B[X][X] := P * (Polynomial.X-jetConstant d) - jetConstant u * A
  have hp : P ≠ 0 := C_ne_zero.mpr (C_ne_zero.mpr pn)
  have hj : j P ≠ 0 := (map_ne_zero_iff j inj).mpr hp
  let y := j (P*A) / j (P^2)
  let v := j V / j (P^2)
  let E := eval₂RingHom (eval₂RingHom (j.comp jetConstant) y) v
  have Ec (x : B) : E (jetConstant x) = j (jetConstant x) := by
    simp only [E,jetConstant,RingHom.comp_apply,evC]
  have Ey : E (C Polynomial.X) = y := by simp only [E,evC,evX]
  have Ev : E Polynomial.X = v := evX _ _
  let Q := substitute (RingHom.id B) (jetConstant p * C Polynomial.X + jetConstant f)
        (jetConstant p * Polynomial.X + jetConstant u * C Polynomial.X + jetConstant d)
  have inverse : E.comp Q = j := by
    apply Polynomial.ringHom_ext'
    · apply Polynomial.ringHom_ext
      · intro x
        change E (Q (jetConstant x)) = _
        have hq : Q (jetConstant x) = jetConstant x := by
          simp [Q,substitute,jetConstant]
        rw [hq, Ec]
        rfl
      · change E (Q (C Polynomial.X)) = j (C Polynomial.X)
        rw [show Q (C Polynomial.X) = P * C Polynomial.X + jetConstant f by
          simp only [Q,substitute,evC,evX]; rfl,map_add,map_mul,Ey,Ec f]
        have ep : E P = j P := Ec p
        rw [ep]
        unfold y
        rw [map_mul,map_pow]
        unfold A
        rw [map_sub]
        field_simp
        ring
    · change E (Q Polynomial.X) = j Polynomial.X
      rw [show Q Polynomial.X = P * Polynomial.X + jetConstant u * C Polynomial.X +
          jetConstant d by simp only [Q,substitute,evX]; rfl,
        map_add,map_add,map_mul,map_mul,Ev,Ey,Ec u,Ec d]
      have ep : E P = j P := Ec p
      rw [ep]
      unfold y v V A
      simp only [map_mul,map_pow,map_sub]
      field_simp
      ring
  have inv : j F = j (jetConstant γ) * E M := by
    have h := RingHom.congr_fun inverse F
    change E (Q F) = j F at h
    rw [show Q F = _ from image,map_mul,Ec] at h
    exact h.symm
  obtain ⟨m,hm⟩ := clear_eval j inj (jetConstant (R:=B)) (P*A) V (P^2) (pow_ne_zero _ hp) a M hcap
  apply cancel_scalar pr pos gn
  refine ⟨m,inj ?_⟩
  rw [map_mul,map_mul,inv,hm, map_pow jetConstant]
  change j (P^(2*a)) * (j (jetConstant γ) * E M) =
    j (jetConstant γ) * (j (P^2)^a * E M)
  rw [pow_mul,map_pow]
  ring

theorem gamma_dvd {h : ℕ} {D : PoleData h} {Crt : CRTLift D} {G : Jet}
    (M : HelperPhysicalModel.Model Crt G) (gn : G ≠ 0)
    {F : Source} (pr : Prime F) (hp : 0 < F.natDegree)
    {γ : Polynomial SeedField} (ny : γ ≠ 0)
    (image : forward Crt F = jetConstant γ * M.raw) :
    γ ∣ rawBlock D ^ (2 * jetDegree G) := by
  have inj := map_injective _ (IsFractionRing.injective SeedPoly SeedField)
  have pos : 0 < (doubleMap rawCoeff F).natDegree := by
    change 0 < (F.map (mapRingHom rawCoeff)).natDegree
    rwa [natDegree_map_eq_of_injective (map_injective _ inj)]
  apply inverse_dvd (rawBlock D) (crtPolynomial Crt) (rawBlock D).derivative
    (crtPolynomial Crt).derivative (rawBlock_monic D).ne_zero (doubleMap rawCoeff F)
    M.raw γ ny (jetDegree G) (prime_raw pr hp) pos (degree_cap M gn)
  change ((substitute (RingHom.id _) _ _).comp (doubleMap rawCoeff)) F = _
  rw [K1_14_1_4.substitute_map,RingHom.id_comp]
  exact image

end
end Research6966.TopSlope
