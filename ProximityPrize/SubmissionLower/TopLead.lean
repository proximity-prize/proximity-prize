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
private def innerEval {A B : Type*} [CommSemiring A] [CommSemiring B]
    (f : A →+* B) (y : (Polynomial B)) : (Polynomial A) →+* (Polynomial B) :=
  eval₂RingHom (C.comp f) y
private theorem innerEval_apply {A B : Type*} [CommSemiring A] [CommSemiring B]
    (f : A →+* B) (y : (Polynomial B)) (p : (Polynomial A)) :
    innerEval f y p = (p.map f).comp y := by
  change _ = (p.map f).eval₂ C y
  rw [eval₂_map]
  rfl
private theorem substitute_affine {A B : Type*} [CommSemiring A] [CommSemiring B]
    (f : A →+* B) (y : (Polynomial B)) (v : Polynomial (Polynomial B)) (P : Polynomial (Polynomial A)) :
    substitute f (C y) v P = (P.map (innerEval f y)).comp v := by
  change P.eval₂ (eval₂RingHom ((jetConstant (R := B)).comp f) (C y)) v =
    (P.map (innerEval f y)).eval₂ C v
  rw [eval₂_map]
  congr 1
  apply Polynomial.ringHom_ext <;> simp [innerEval, jetConstant]
private theorem affine_top {A B : Type*} [CommRing A] [CommRing B] [IsDomain B]
    (f : A →+* B) (hf : Function.Injective f) {a b : B} (ha : a ≠ 0)
    (c : (Polynomial B)) {P : Polynomial (Polynomial A)} (_hP : P ≠ 0) :
    let Q := substitute f (C (C a * Polynomial.X + C b)) (C (C a) * Polynomial.X + C c) P
    Q.coeff P.natDegree = (P.leadingCoeff.map f).comp (C a * Polynomial.X + C b) * C (a^P.natDegree) := by
  let y : (Polynomial B) := C a * Polynomial.X + C b
  let v : Polynomial (Polynomial B) := C (C a) * Polynomial.X + C c
  let ev := innerEval f y
  have ev_inj : Function.Injective ev := by
    apply (injective_iff_map_eq_zero ev).mpr
    intro p hp
    by_contra hn
    have hel : (p.map f).leadingCoeff ≠ 0 := by
      apply leadingCoeff_ne_zero.mpr
      intro hz
      apply hn
      exact map_injective f hf (by simpa only [Polynomial.map_zero] using hz)
    have he := leadingCoeff_comp (p := p.map f) (q := y) (by rw [show y.natDegree = 1 from natDegree_linear ha]; decide)
    rw [show (p.map f).comp y = ev p from (innerEval_apply f y p).symm, hp,
      leadingCoeff_zero, leadingCoeff_linear ha] at he
    exact (mul_ne_zero hel (pow_ne_zero _ ha)) he.symm
  have ha' : (C a : (Polynomial B)) ≠ 0 := C_ne_zero.mpr ha
  have hv : v.natDegree = 1 := natDegree_linear ha'
  have hlead : ((P.map ev).comp v).leadingCoeff = ev P.leadingCoeff * C (a^P.natDegree) := by
    rw [leadingCoeff_comp (by rw [hv]; decide), leadingCoeff_linear ha',
      leadingCoeff_map_of_injective ev_inj, natDegree_map_eq_of_injective ev_inj, map_pow]
  have hd : ((P.map ev).comp v).natDegree = P.natDegree := by
    rw [natDegree_comp, hv, mul_one, natDegree_map_eq_of_injective ev_inj]
  change (substitute f (C y) v P).coeff _ = _
  rw [substitute_affine]
  change ((P.map ev).comp v).coeff _ = _
  rw [← hd,coeff_natDegree,hlead]
  rw [hd,show ev P.leadingCoeff = _ from innerEval_apply f y P.leadingCoeff]

private theorem scale_coeff {R : Type} [CommRing R] (p : R[X]) (u : R) (i : ℕ) :
    (p.comp (C u * Polynomial.X)).coeff i = p.coeff i * u^i := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [add_comp,coeff_add,hp,hq,coeff_add,add_mul]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial,mul_comp,C_comp,X_pow_comp,mul_pow,
      ← C_pow,← mul_assoc,← C_mul,C_mul_X_pow_eq_monomial,C_mul_X_pow_eq_monomial,
      coeff_monomial,coeff_monomial,Finsupp.single_apply,Finsupp.single_apply]
    split
    · subst n;rfl
    · simp

def shifted {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (F : Source) :=
  taylor (crtPolynomial Crt) (F.leadingCoeff.map rawCoeff)

theorem top_formula {h : ℕ} {D : PoleData h} (Crt : CRTLift D)
    {F : Source} (fn : F ≠ 0) (i : ℕ) :
    ((forward Crt F).coeff F.natDegree).coeff i =
      (shifted Crt F).coeff i * rawBlock D ^ (i+F.natDegree) := by
  have ha := (rawBlock_monic D).ne_zero
  have hf : Function.Injective rawCoeff :=
    map_injective _ (IsFractionRing.injective SeedPoly SeedField)
  have top := affine_top rawCoeff hf ha (b:=crtPolynomial Crt)
    (C (rawBlock D).derivative * Polynomial.X + C (crtPolynomial Crt).derivative) fn
  have eq : forward Crt F =
      substitute rawCoeff (C (C (rawBlock D) * Polynomial.X + C (crtPolynomial Crt)))
        (C (C (rawBlock D)) * Polynomial.X +
         C (C (rawBlock D).derivative * Polynomial.X + C (crtPolynomial Crt).derivative)) F := by
    rw [K1_14_1_4.forward_apply]
    simp only [rawOrdinate,rawVelocity,jetConstant, RingHom.comp_apply,map_add,map_mul,
      add_assoc,K1_14_1_4.ordinate]
    rfl
  rw [eq,top,coeff_mul_C]
  have e : (F.leadingCoeff.map rawCoeff).comp (C (rawBlock D)*Polynomial.X+C (crtPolynomial Crt)) =
      (shifted Crt F).comp (C (rawBlock D)*Polynomial.X) := by
    rw [shifted,taylor_apply,comp_assoc,add_comp,X_comp,C_comp]
  rw [e,scale_coeff,pow_add,mul_assoc]

end
end Research6966.TopSlope
