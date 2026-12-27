import ProximityPrize.SubmissionLower.LiftJet
set_option Elab.async false
set_option linter.all false

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2600000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false

namespace Atlas71.Lift
noncomputable section
open Koala6971.Order2.Seal83 (RingDeriv liftDerivFrac liftDerivFrac_alg polyCoeffDeriv polyCoeffDeriv_coeff)
open K1 (I K p)
open K1_14 (L liftPoly)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift nodeL seedPair MarkResidues residueAt)
open Koala6971.Order2 (Source2 RawSource2 hasse2 hasse2_add hasse2_mul hasse2_C hasse2_map evalSeedAt)
open Koala7000.Plucker Koala7054.Contact
open scoped Classical

open K1_14_1 (seedInField)
variable {h : ℕ} {D : PoleData h} {z : K} {f : Polynomial K}

lemma seed_ne_zero (i : Fin 2) (Crt : CRTLift D) (hr : MarkResidues D z f) :
    seedInField i (Crt.denominator i) ≠ 0 := by
  let e : Polynomial L →+* SeedPoly := Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X i)
  have he : (algebraMap SeedPoly SeedField).comp e = (seedInField i).toRingHom := by
    apply Polynomial.ringHom_ext <;> simp [e,seedInField,Polynomial.aeval_def,
      RingHom.comp_apply,MvPolynomial.algebraMap_eq,IsScalarTower.algebraMap_apply L SeedPoly SeedField]
  have hev : (MvPolynomial.eval (seedPair z)).comp e = Polynomial.evalRingHom (seedPair z i) := by
    apply Polynomial.ringHom_ext <;> simp [e,RingHom.comp_apply]
  intro hn
  have hz : e (Crt.denominator i) = 0 := by
    apply IsFractionRing.injective SeedPoly SeedField
    rw [map_zero,← RingHom.comp_apply,he]
    exact hn
  apply Crt.regular i (seedPair z i) (hr i).1
  change Polynomial.evalRingHom (seedPair z i) (Crt.denominator i) = 0
  rw [← hev,RingHom.comp_apply,hz,map_zero]

abbrev vSeed (i : Fin 2) := scalar (MvPolynomial.X i)
lemma seed_relation (i : Fin 2) (Crt : CRTLift D) (hr : MarkResidues D z f) :
    block (D.block i) ∣
      (block (D.constant i)+vSeed i*block (D.slope i))*singleLift i Crt+
        vSeed i*block (D.offset i) := by
  let N := (Crt.numerator i).map (seedInField i).toRingHom
  let d := seedInField i (Crt.denominator i)
  let B := block (D.constant i)+vSeed i*block (D.slope i)
  have he : (seedInField i).toRingHom.comp Polynomial.C = algebraMap L SeedField :=
    RingHom.ext fun x => (seedInField i).commutes x
  have heX : (seedInField i).toRingHom Polynomial.X = algebraMap SeedPoly SeedField (MvPolynomial.X i) := by
    change seedInField i Polynomial.X = _
    simp [seedInField]
  have hc : block (D.block i) ∣ B*N+Polynomial.C d*vSeed i*block (D.offset i) := by
    obtain ⟨q,hq⟩ := Crt.congruence i
    refine ⟨q.map (seedInField i).toRingHom,?_⟩
    have hm := congrArg (Polynomial.map (seedInField i).toRingHom) hq
    simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_map,Polynomial.map_C,he,
      map_mul,heX] at hm
    exact hm
  have hd : d ≠ 0 := seed_ne_zero i Crt hr
  rw [singleLift,Polynomial.smul_eq_C_mul]
  have hm : B*(Polynomial.C d⁻¹*N)+vSeed i*block (D.offset i) =
      Polynomial.C d⁻¹*(B*N+Polynomial.C d*vSeed i*block (D.offset i)) := by
    rw [mul_add,← mul_assoc,← mul_assoc (Polynomial.C d⁻¹) _ (block (D.offset i)),
      ← mul_assoc (Polynomial.C d⁻¹) _ (vSeed i),← map_mul,inv_mul_cancel₀ hd,map_one]
    ring
  change block (D.block i) ∣ B*(Polynomial.C d⁻¹*N)+vSeed i*block (D.offset i)
  rw [hm]
  exact hc.mul_left _

lemma seed_diff (i : Fin 2) (Crt : CRTLift D) (hr : MarkResidues D z f) :
    block (D.block i) ∣
      (block (D.constant i)+vSeed i*block (D.slope i))^2*dS i (singleLift i Crt)+
        block (D.offset i)*block (D.constant i) := by
  have hc := seed_relation i Crt hr
  have hd : block (D.block i) ∣ dS i
      ((block (D.constant i)+vSeed i*block (D.slope i))*singleLift i Crt+
        vSeed i*block (D.offset i)) := by
    obtain ⟨q,hq⟩ := hc
    rw [hq,RingDeriv.leibniz,dS_block,mul_zero,add_zero]
    exact dvd_mul_right _ _
  have hv : dS i (vSeed i) = 1 := by
    rw [vSeed,scalar,dS,coeffDeriv_C,liftDerivFrac_alg]
    simp [seedD,partialD_val,MvPolynomial.pderiv_X]
  simp only [RingDeriv.map_add,RingDeriv.leibniz,dS_block,hv,mul_zero,mul_one,zero_add,add_zero] at hd
  let B := block (D.constant i)+vSeed i*block (D.slope i)
  convert dvd_sub (hd.mul_left B) (hc.mul_left (block (D.slope i))) using 1
  unfold B
  ring

lemma simple_match (i : Fin 2) (Crt : CRTLift D) (hr : MarkResidues D z f)
    (x : L) (hx : (D.block i).eval x = 0) (U : Polynomial L) :
    ∃ a : SeedPoly, block (Polynomial.X - Polynomial.C x) ∣
        block U - scalar a*dS i (singleLift i Crt) := by
  let J := algebraMap L SeedField
  let C := (D.constant i).eval x
  let O := (D.offset i).eval x
  let d := (D.slope i).eval x
  let B : SeedPoly := MvPolynomial.C C + MvPolynomial.X i*MvPolynomial.C d
  have hn : O*C ≠ 0 := by
    intro hn
    obtain ⟨q,r,hq⟩ := D.determinant i
    have he := congrArg (Polynomial.eval x) hq
    simp only [Polynomial.eval_add,Polynomial.eval_mul,hx,Polynomial.eval_one] at he
    change q.eval x*(O*C)+r.eval x*0=1 at he
    simp [hn] at he
  have hd := Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero (seed_diff i Crt hr)
    (show (block (D.block i)).eval (J x) = 0 by
      rw [block,Polynomial.eval_map_apply,hx,map_zero])
  let g := (dS i (singleLift i Crt)).eval (J x)
  have hb : (algebraMap SeedPoly SeedField B)^2*g = -(J (O*C)) := by
    apply eq_neg_of_add_eq_zero_left
    have hj (y : L) : algebraMap SeedPoly SeedField (MvPolynomial.C y) = J y := by
      rw [show J y = algebraMap L SeedField y by rfl,
        IsScalarTower.algebraMap_apply L SeedPoly SeedField,MvPolynomial.algebraMap_eq]
    simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,vSeed,scalar,
      Polynomial.eval_C,block,J,Polynomial.eval_map_apply] at hd
    simp only [B,map_add,map_mul,hj]
    exact hd
  refine ⟨MvPolynomial.C (-(U.eval x)/(O*C))*B^2,?_⟩
  rw [block,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,Polynomial.dvd_iff_isRoot,
    Polynomial.IsRoot.def,Polynomial.eval_sub,Polynomial.eval_mul,scalar,Polynomial.eval_C,
    block,Polynomial.eval_map_apply,map_mul,map_pow]
  have hj (y : L) : algebraMap SeedPoly SeedField (MvPolynomial.C y) = J y := by
    rw [show J y = algebraMap L SeedField y by rfl,
      IsScalarTower.algebraMap_apply L SeedPoly SeedField,MvPolynomial.algebraMap_eq]
  rw [hj,mul_assoc,hb,← map_neg,← map_mul,div_mul_eq_mul_div,neg_mul_neg,
    mul_div_cancel_right₀ _ hn,sub_self]

end
end Atlas71.Lift
