-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart236
import Mathlib.RingTheory.Localization.Algebra
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
section
section Merged_R6960CollisionTameCoefficientLine
set_option maxRecDepth 18000
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency.types false
namespace fAU.lBX
noncomputable section
open Polynomial LaurentPolynomial fAR Module
open scoped Polynomial BigOperators
variable(k:Type)[Field k]
abbrev mQ6:=(Polynomial (Polynomial k))
abbrev lQP:=FractionRing (mQ6 k)
abbrev mQ4:=FractionRing (Polynomial k)
abbrev mQ5:=(Polynomial (mQ4 k))
abbrev mQ7:Submonoid (mQ6 k):=(nonZeroDivisors (Polynomial k)).map Polynomial.C
attribute [local instance] Polynomial.algebra Polynomial.isLocalization
private theorem mQ8:mQ7 k≤nonZeroDivisors (mQ6 k):=by
 rintro _ ⟨a,ha,rfl⟩
 exact mem_nonZeroDivisors_iff_ne_zero.mpr (C_ne_zero.mpr (mem_nonZeroDivisors_iff_ne_zero.mp ha))
def mQ9:mQ5 k→+*lQP k:=
 IsLocalization.lift (M:=mQ7 k) (g:=algebraMap _ _) fun s=>
  IsUnit.mk0 _ ((map_ne_zero_iff _ (IsFractionRing.injective (mQ6 k) _)).mpr
   (mem_nonZeroDivisors_iff_ne_zero.mp (mQ8 k s.property)))
theorem mRc(a:mQ6 k):
  mQ9 k (algebraMap (mQ6 k) (mQ5 k) a)=algebraMap (mQ6 k) (lQP k) a:=
 IsLocalization.lift_eq _ _
theorem mRa:
  let:Algebra (mQ5 k) (lQP k):=(mQ9 k).toAlgebra
  IsFractionRing (mQ5 k) (lQP k):=by
 let:Algebra (mQ5 k) (lQP k):=(mQ9 k).toAlgebra
 let:IsScalarTower (mQ6 k) (mQ5 k) (lQP k):=
  IsScalarTower.of_algebraMap_eq (fun p=>(mRc k p).symm)
 exact IsFractionRing.isFractionRing_of_isDomain_of_isLocalization (mQ7 k) _ _
private theorem mRb:Function.Injective (mQ9 k):=by
 let:Algebra (mQ5 k) (lQP k):=(mQ9 k).toAlgebra
 let:IsFractionRing (mQ5 k) (lQP k):=mRa k
 exact IsFractionRing.injective _ _
private abbrev t:lQP k:=mQ9 k (Polynomial.X (R:=mQ4 k))
private theorem mRq:t k≠0:=(map_ne_zero_iff _ (mRb k)).mpr Polynomial.X_ne_zero
def mRf:Laurent (mQ4 k)→+*lQP k:=
 LaurentPolynomial.eval₂ ((mQ9 k).comp Polynomial.C) (Units.mk0 (t k) (mRq k))
theorem mRg:
  (mRf k).comp (fBi false).toRingHom=mQ9 k:=by
 apply Polynomial.ringHom_ext
 · intro a
   change mRf k (Polynomial.toLaurent (Polynomial.C a))=_
   rw[mRf,LaurentPolynomial.eval₂_toLaurent,Polynomial.eval₂_C]
   rfl
 · change mRf k (Polynomial.toLaurent (Polynomial.X (R:=mQ4 k)))=_
   rw[mRf,LaurentPolynomial.eval₂_toLaurent,Polynomial.eval₂_X]
   rfl
abbrev mRd:mQ5 k→+*lQP k:=
 Polynomial.eval₂RingHom ((mQ9 k).comp Polynomial.C) ((t k)⁻¹)
theorem mRh:
  (mRf k).comp (fBi true).toRingHom=mRd k:=by
 apply Polynomial.ringHom_ext
 · intro a
   change mRf k (invert (Polynomial.toLaurent (Polynomial.C a)))=_
   rw[Polynomial.toLaurent_C,invert_C,mRf,LaurentPolynomial.eval₂_C]
   exact(Polynomial.eval₂_C _ _).symm
 · change mRf k (invert (Polynomial.toLaurent (Polynomial.X (R:=mQ4 k))))=_
   rw[Polynomial.toLaurent_X,invert_T]
   have val:=LaurentPolynomial.eval₂_T_neg_n ((mQ9 k).comp Polynomial.C) (Units.mk0 (t k) (mRq k)) 1
   simpa only[mRf,mRd,Int.natCast_one,pow_one,Units.val_inv_eq_inv_val,
    Units.val_mk0,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_X] using val
theorem mRe:
  let:Algebra (mQ5 k) (lQP k):=(mRd k).toAlgebra
  IsFractionRing (mQ5 k) (lQP k):=by
 let J:=(mQ9 k).comp Polynomial.C
 let:Algebra (mQ4 k) (lQP k):=J.toAlgebra
 have finite_eval:Polynomial.eval₂RingHom J (t k)=mQ9 k:=
  Polynomial.ringHom_ext (fun _=>Polynomial.eval₂_C _ _) (Polynomial.eval₂_X _ _)
 have transcend:Transcendental (mQ4 k) (t k):=by
  apply transcendental_iff_injective.mpr
  change Function.Injective (Polynomial.eval₂RingHom J (t k))
  rw[finite_eval]
  exact mRb k
 have inv_transcend:Transcendental (mQ4 k) ((t k)⁻¹):=by
  simpa only[Transcendental,IsAlgebraic.inv_iff] using transcend
 have inj:Function.Injective (mRd k):=transcendental_iff_injective.mp inv_transcend
 have repr (a:lQP k):∃x y:mQ5 k,mQ9 k x/mQ9 k y=a:=by
  let:Algebra (mQ5 k) (lQP k):=(mQ9 k).toAlgebra
  let:IsFractionRing (mQ5 k) (lQP k):=mRa k
  obtain⟨x,y,_,eq⟩:=IsFractionRing.div_surjective (mQ5 k) a
  exact⟨x,y,eq⟩
 let:Algebra (mQ5 k) (lQP k):=(mRd k).toAlgebra
 let:FaithfulSMul (mQ5 k) (lQP k):=
  (faithfulSMul_iff_algebraMap_injective _ _).mpr inj
 apply IsFractionRing.of_field
 intro a
 obtain⟨x,y,eq⟩:=repr a
 let N:=max x.natDegree y.natDegree
 let:Invertible (t k):=invertibleOfNonzero (mRq k)
 have reflect (p:mQ5 k) (hp:p.natDegree≤N):
   mRd k (p.reflect N)=mQ9 k p*((t k)⁻¹)^N:=by
  have h:=Polynomial.eval₂_reflect_mul_pow J (t k) N p hp
  rw[invOf_eq_inv] at h
  change mRd k (p.reflect N)*(t k)^N=(Polynomial.eval₂RingHom J (t k)) p at h
  rw[finite_eval] at h
  apply mul_right_cancel₀ (pow_ne_zero N (mRq k))
  rw[h,mul_assoc,←mul_pow,inv_mul_cancel₀ (mRq k),one_pow,mul_one]
 refine⟨x.reflect N,y.reflect N,?_⟩
 change a=mRd k (x.reflect N)/mRd k (y.reflect N)
 rw[reflect x (le_max_left _ _),reflect y (le_max_right _ _),
  mul_div_mul_right _ _ (pow_ne_zero _ (inv_ne_zero (mRq k)))]
 exact eq.symm
variable{E:Type} [Field E][Algebra (mQ6 k) E][Algebra (lQP k) E]
 [IsScalarTower (mQ6 k) (lQP k) E]
 [FiniteDimensional (lQP k) E][Algebra.IsSeparable (lQP k) E]
end
end fAU.lBX
end Merged_R6960CollisionTameCoefficientLine
section Merged_R6960CollisionMarkedGenericFrames
set_option maxRecDepth 18000
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 95000
set_option backward.isDefEq.respectTransparency.types false
namespace fAU.fDk
noncomputable section
open a6C (L)
open fAW (fAK)
open fA0 fA6 fA7 fAZ
open Polynomial Module lBX fAR
open scoped Polynomial fAU.fAY
open fAU.fDk (mP4 mP1 mP7 mP5 mP6 mP2)
open fAU.lBX (mRc mRa mRg mRh mRe mRd mQ7)
attribute [local instance] Polynomial.algebra Polynomial.isLocalization
def mRj(j:Bool):FractionRing (Plane L)≃+*fAK:=
 IsFractionRing.ringEquivOfRingEquiv (K:=FractionRing (Plane L)) (L:=fAK)
  (fAU.fDk.mP4 j false)
private theorem mRk(j:Bool)(p:Plane L):
  mRj j (algebraMap (Plane L) (FractionRing (Plane L)) p)=
   fAU.fDk.mP1 j false p:=
 IsFractionRing.ringEquivOfRingEquiv_algebraMap _ _
def mRn(j b:Bool):mQ5 L→+*fAK:=
 (mRj j).toRingHom.comp ((mRf L).comp (fBi b).toRingHom)
private theorem mRo(j b:Bool):
  let:Algebra (mQ5 L) fAK:=(mRn j b).toAlgebra
  IsFractionRing (mQ5 L) fAK:=by
 let R:=mQ5 L
 let F:=FractionRing (Plane L)
 let g:=(mRf L).comp (fBi b).toRingHom
 let:Algebra R F:=g.toAlgebra
 let:Algebra R fAK:=(mRn j b).toAlgebra
 let:IsFractionRing R F:=by
  cases b
  · exact((congrArg (fun h:R→+*F=>@IsFractionRing R _ F _ h.toAlgebra)
     (fAU.lBX.mRg L)).symm ▸
      fAU.lBX.mRa L)
  · exact((congrArg (fun h:R→+*F=>@IsFractionRing R _ F _ h.toAlgebra)
     (fAU.lBX.mRh L)).symm ▸
      fAU.lBX.mRe L)
 let e:F≃ₐ[R]fAK:={ mRj j with commutes':=fun _=>rfl }
 exact IsFractionRing.of_algEquiv e
theorem mRp(j b:Bool)(p:Plane L):
  mRn j b (algebraMap (Plane L) (mQ5 L) p)=
   fAU.fDk.mP1 j b p:=by
 let A:=Plane L
 let R:=mQ5 L
 let F:=FractionRing A
 change ((mRj j).toRingHom.comp
  ((mRf L).comp (fBi b).toRingHom)) (algebraMap A R p)=_
 cases b with
 | false=>
  rw[fAU.lBX.mRg]
  change mRj j (mQ9 L (algebraMap A R p))=_
  rw[fAU.lBX.mRc,mRk]
 | true=>
  have map_eq:
    ((mRj j).toRingHom.comp (fAU.lBX.mRd L)).comp (algebraMap A R)=
     fAU.fDk.mP1 j true:=by
   apply Polynomial.ringHom_ext
   · intro a
     have scalar:fAU.fDk.mP1 j false (C a)=
       fAU.fDk.mP1 j true (C a):=by
      apply DFunLike.congr_fun
       (f:=(fAU.fDk.mP1 j false).comp C)
       (g:=(fAU.fDk.mP1 j true).comp C)
      apply Polynomial.ringHom_ext
      · exact fun c=>(fAU.fDk.mP5 j false c).trans
         (fAU.fDk.mP5 j true c).symm
      · exact(fAU.fDk.mP6 j false).trans
         (fAU.fDk.mP6 j true).symm
     change mRj j (fAU.lBX.mRd L
      ((C a:A).map (algebraMap (Polynomial L) (mQ4 L))))=_
     rw[map_C]
     change mRj j ((C (algebraMap (Polynomial L) (mQ4 L) a)).eval₂
      ((mQ9 L).comp C) ((mQ9 L Polynomial.X)⁻¹))=_
     rw[eval₂_C]
     change mRj j (mQ9 L (C (algebraMap (Polynomial L) (mQ4 L) a)))=_
     rw[show C (algebraMap (Polynomial L) (mQ4 L) a)=algebraMap A R (C a) from
      (map_C (algebraMap (Polynomial L) (mQ4 L))).symm]
     rw[fAU.lBX.mRc,mRk,scalar]
   · change mRj j (fAU.lBX.mRd L
      ((Polynomial.X:A).map (algebraMap (Polynomial L) (mQ4 L))))=_
     rw[map_X]
     change mRj j (Polynomial.X.eval₂ ((mQ9 L).comp C)
      ((mQ9 L Polynomial.X)⁻¹))=_
     rw[eval₂_X,map_inv₀]
     have rel:mRj j (mQ9 L Polynomial.X)=coordinate (!j):=by
      have idX:(Polynomial.X:R)=algebraMap A R (Polynomial.X:A):=(map_X _).symm
      rw[idX,fAU.lBX.mRc,mRk,
       fAU.fDk.mP7]
      rfl
     rw[rel,fAU.fDk.mP7]
     rfl
  rw[fAU.lBX.mRh]
  exact DFunLike.congr_fun map_eq p
variable{E:Type} [Field E][Algebra fAK E][FiniteDimensional fAK E]
 [Algebra.IsSeparable fAK E]
@[instance_reducible] def mRi (j:Bool):Algebra (Laurent (mQ4 L)) E:=
 (((algebraMap fAK E).comp (mRj j).toRingHom).comp (mRf L)).toAlgebra
theorem mRl(j b:Bool):
  let:Algebra (Laurent (mQ4 L)) E:=mRi j
  Nonempty (Basis (Fin (finrank fAK E)) (mQ5 L)
   (lCn (k:=mQ4 L) (E:=E) b)):=by
 let R:=mQ5 L
 let:Algebra (Laurent (mQ4 L)) E:=mRi j
 let:Algebra R fAK:=(mRn j b).toAlgebra
 let:SMul R fAK:=(inferInstance:Algebra R fAK).toSMul
 let:IsFractionRing R fAK:=mRo j b
 let:Algebra R E:=((algebraMap fAK E).comp (mRn j b)).toAlgebra
 let:IsScalarTower R fAK E:=IsScalarTower.of_algebraMap_eq fun _=>rfl
 let C:=integralClosure R E
 have inj:Function.Injective (algebraMap R E):=(algebraMap fAK E).injective.comp
  (IsFractionRing.injective R fAK)
 let:Module.IsTorsionFree R E:=Module.IsTorsionFree.of_smul_eq_zero fun a x eq=>by
  rw[Algebra.smul_def,mul_eq_zero] at eq
  exact eq.imp (fun h=>inj (h.trans (map_zero _).symm)) id
 let:Module.Finite R C:=IsIntegralClosure.finite R fAK E C
 let:Module.Free R C:=IsIntegralClosure.module_free R fAK E C
 have rank:finrank R C=finrank fAK E:=IsIntegralClosure.rank R fAK E C
 exact⟨Module.finBasisOfFinrankEq R C rank⟩
theorem mRm(j b:Bool)(δ:Plane L)
  (principal:mPX (E:=E) j b=Ideal.span {δ}):
  let:Algebra (Laurent (mQ4 L)) E:=mRi j
  ∀a:Basis (Fin (finrank fAK E)) (mQ5 L)
    (lCn (k:=mQ4 L) (E:=E) b),
   Associated (Algebra.traceMatrix (mQ5 L) a).det
    ((Bivariate.swap δ).map (algebraMap (Polynomial L) (mQ4 L))):=by
 let A:=Plane L
 let B:=A
 let F:=FractionRing A
 let R:=mQ5 L
 let:Algebra (Laurent (mQ4 L)) E:=mRi j
 let aA:Algebra A E:=mPh j b
 let:Algebra A E:=aA
 let:Algebra F E:=mPa j b
 let:SMul A F:=(inferInstance:Algebra A F).toSMul
 let tA:IsScalarTower A F E:=mPm j b
 let:FiniteDimensional F E:=Module.Finite.of_basis
  (mPb (E:=E) j b (Module.finBasis fAK E)).val
 let:Algebra.IsSeparable F E:=mPc j b
 let:Algebra B fAK:=(fAU.fDk.mP1 j b).toAlgebra
 let:SMul B fAK:=(inferInstance:Algebra B fAK).toSMul
 let:IsFractionRing B fAK:=fAU.fDk.mP2 j b
 let aB:Algebra B E:=((algebraMap fAK E).comp (fAU.fDk.mP1 j b)).toAlgebra
 let:Algebra B E:=aB
 let tB:IsScalarTower B fAK E:=IsScalarTower.of_algebraMap_eq fun _=>rfl
 let:IsScalarTower B fAK E:=tB
 let:Algebra R fAK:=(mRn j b).toAlgebra
 let:SMul R fAK:=(inferInstance:Algebra R fAK).toSMul
 let:IsFractionRing R fAK:=mRo j b
 let:Algebra R E:=((algebraMap fAK E).comp (mRn j b)).toAlgebra
 let:IsScalarTower R fAK E:=IsScalarTower.of_algebraMap_eq fun _=>rfl
 let:IsScalarTower B R fAK:=IsScalarTower.of_algebraMap_eq
  (R:=B) (S:=R) (A:=fAK) fun p=>(mRp j b p).symm
 let:IsScalarTower B R E:=IsScalarTower.of_algebraMap_eq (R:=B) (S:=R) (A:=E) fun p=>by
  change algebraMap fAK E (fAU.fDk.mP1 j b p)=
   algebraMap fAK E (mRn j b (algebraMap B R p))
  rw[mRp]
 let e:=Bivariate.swap.toRingEquiv (R:=L)
 have coord (p:A):algebraMap B fAK (e p)=mPj j b (algebraMap A F p):=by
  rw[mPk]
  change (oriented j b (Bivariate.swap (Bivariate.swap p)):fAK)=_
  rw[Bivariate.swap_swap_apply]
 have transport:=
  @lCv A B F fAK E
   inferInstance inferInstance inferInstance inferInstance
   inferInstance inferInstance inferInstance inferInstance
   inferInstance inferInstance inferInstance
   inferInstance inferInstance inferInstance inferInstance
   aA aB inferInstance inferInstance tA tB
   inferInstance inferInstance inferInstance inferInstance
   e (mPj j b) coord (fun _=>rfl)
 change (mPX (E:=E) j b).map e.toRingHom=
  lDh (A:=B) (E:=E) fAK at transport
 rw[principal,Ideal.map_span,Set.image_singleton] at transport
 have loc:=lDj (A:=B) (R:=R) (F:=fAK) (E:=E)
  (fAU.lBX.mQ7 L)
 rw[←transport,Ideal.map_span,Set.image_singleton] at loc
 dsimp only
 intro a
 let aa:Basis (Fin (finrank fAK E)) R (integralClosure R E):=a
 have basisDisc:lDh (A:=R) (E:=E) fAK=
   Ideal.span {(Algebra.traceMatrix R aa).det}:=
  lDi (A:=R) (E:=E) fAK aa
 rw[basisDisc] at loc
 exact Ideal.span_singleton_eq_span_singleton.mp loc.symm
end
end fAU.fDk
end Merged_R6960CollisionMarkedGenericFrames
end
