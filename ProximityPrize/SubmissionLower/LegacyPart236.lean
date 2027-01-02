-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart235
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
section
section Merged_R6960CollisionTameOverlapDiscriminant
set_option maxRecDepth 17000
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency.types false
namespace fAU.lBX
noncomputable section
open Polynomial LaurentPolynomial
open scoped Polynomial
variable(k:Type)[Field k]
abbrev mPV:=(Polynomial (Polynomial k))
abbrev mPU:=LaurentPolynomial (Polynomial k)
def mP8(s:Bool):mPV k→+*mPU k:=
 if s then invert.toRingEquiv.toRingHom.comp Polynomial.toLaurent else Polynomial.toLaurent
theorem mQc(s:Bool):
  let:Algebra (mPV k) (mPU k):=(mP8 k s).toAlgebra
  IsLocalization.Away (Polynomial.X:mPV k) (mPU k):=by
 let A:=mPV k
 let L:=mPU k
 let:Algebra A L:=(mP8 k s).toAlgebra
 have inj:Function.Injective (mP8 k s):=by
  cases s
  · exact Polynomial.toLaurent_injective
  · exact invert.injective.comp Polynomial.toLaurent_injective
 apply IsLocalization.Away.mk (Polynomial.X:A)
 · have image:mP8 k s (Polynomial.X:A)=T (if s then -1 else 1):=by
    cases s<;>simp[mP8,Polynomial.toLaurent_X]
   change IsUnit (mP8 k s (Polynomial.X:A))
   rw[image]
   exact isUnit_T _
 · intro u
   cases s with
   | false=>
    obtain⟨n,p,eq⟩:=LaurentPolynomial.exists_T_pow u
    refine⟨n,p,?_⟩
    change u*(mP8 k false (Polynomial.X:A))^n=mP8 k false p
    rw[←map_pow]
    change u*(Polynomial.X^n:A).toLaurent=p.toLaurent
    simpa only[Polynomial.toLaurent_X_pow] using eq.symm
   | true=>
    obtain⟨n,p,eq⟩:=LaurentPolynomial.exists_T_pow (invert u)
    refine⟨n,p,?_⟩
    change u*(mP8 k true (Polynomial.X:A))^n=mP8 k true p
    rw[←map_pow]
    change u*invert (Polynomial.X^n:A).toLaurent=invert p.toLaurent
    have h:=congrArg (invert (R:=(Polynomial k))) eq
    rw[map_mul,involutive_invert u,invert_T] at h
    simpa only[Polynomial.toLaurent_X_pow,invert_T] using h.symm
 · intro a b eq
   exact⟨0,by rw[inj eq]⟩
variable(F E:Type*)[Field F][Field E]
 [IsDomain (mPU k)][IsIntegrallyClosed (mPU k)][IsNoetherianRing (mPU k)]
 [Algebra (mPU k) F][IsFractionRing (mPU k) F]
 [Algebra (mPU k) E][Algebra F E][IsScalarTower (mPU k) F E]
 [FiniteDimensional F E][Algebra.IsSeparable F E]
omit [Field E] [Algebra (mPU k) E] [Algebra F E]
 [IsScalarTower (mPU k) F E][FiniteDimensional F E][Algebra.IsSeparable F E]
 [IsDomain (mPU k)][IsIntegrallyClosed (mPU k)][IsNoetherianRing (mPU k)] in
theorem mQb(s:Bool):
  let:Algebra (mPV k) F:=((algebraMap (mPU k) F).comp (mP8 k s)).toAlgebra
  IsFractionRing (mPV k) F:=by
 let A:=mPV k
 let R:=mPU k
 let:Algebra A R:=(mP8 k s).toAlgebra
 let:IsLocalization.Away (Polynomial.X:A) R:=mQc k s
 let:Algebra A F:=((algebraMap R F).comp (mP8 k s)).toAlgebra
 have injR:Function.Injective (mP8 k s):=by
  cases s
  · exact Polynomial.toLaurent_injective
  · exact invert.injective.comp Polynomial.toLaurent_injective
 have inj:Function.Injective (algebraMap A F):=(IsFractionRing.injective R F).comp injR
 let:FaithfulSMul A F:=(faithfulSMul_iff_algebraMap_injective _ _).mpr inj
 apply IsFractionRing.of_field
 intro z
 obtain⟨r,u,_,ratio⟩:=IsFractionRing.div_surjective R z
 obtain⟨n,a,ra⟩:=IsLocalization.Away.surj (Polynomial.X:A) r
 obtain⟨m,b,ub⟩:=IsLocalization.Away.surj (Polynomial.X:A) u
 let j:=algebraMap A R
 let h:=algebraMap R F
 let t:=j (Polynomial.X:A)
 have tn:h t≠0:=(map_ne_zero_iff _ inj).mpr X_ne_zero
 change r*t^n=j a at ra
 change u*t^m=j b at ub
 have ra':algebraMap A F (a*Polynomial.X^m)=h r*(h t)^(n+m):=by
  change h (j (a*Polynomial.X^m))=h r*(h t)^(n+m)
  rw[map_mul j,map_pow j]
  change h (j a*t^m)=_
  rw[←ra,map_mul h,map_mul h,map_pow h,map_pow h,mul_assoc,←pow_add]
 have ub':algebraMap A F (b*Polynomial.X^n)=h u*(h t)^(n+m):=by
  change h (j (b*Polynomial.X^n))=h u*(h t)^(n+m)
  rw[map_mul j,map_pow j]
  change h (j b*t^n)=_
  rw[←ub,map_mul h,map_mul h,map_pow h,map_pow h,mul_assoc,←pow_add,Nat.add_comm m n]
 refine⟨a*Polynomial.X^m,b*Polynomial.X^n,?_⟩
 rw[ra',ub',mul_div_mul_right _ _ (pow_ne_zero _ tn)]
 exact ratio.symm
def mP9(s:Bool):Ideal (mPV k):=by
 let A:=mPV k
 let R:=mPU k
 let:Algebra A R:=(mP8 k s).toAlgebra
 let:IsLocalization.Away (Polynomial.X:A) R:=mQc k s
 let:Algebra A F:=((algebraMap R F).comp (mP8 k s)).toAlgebra
 let:IsScalarTower A R F:=IsScalarTower.of_algebraMap_eq (R:=A) (S:=R) (A:=F) fun _=>rfl
 let:IsFractionRing A F:=mQb k F s
 let:Algebra A E:=((algebraMap R E).comp (mP8 k s)).toAlgebra
 let:IsScalarTower A F E:=IsScalarTower.of_algebraMap_eq (R:=A) (S:=F) (A:=E) fun a=>by
  change algebraMap R E (mP8 k s a)=algebraMap F E (algebraMap R F (mP8 k s a))
  exact IsScalarTower.algebraMap_apply R F E _
 exact lDh (A:=A) (E:=E) F
theorem mQa(s:Bool):
  (mP9 k F E s).map (mP8 k s)=
   lDh (A:=mPU k) (E:=E) F:=by
 let A:=mPV k
 let R:=mPU k
 let:Algebra A R:=(mP8 k s).toAlgebra
 let:IsLocalization.Away (Polynomial.X:A) R:=mQc k s
 let:Algebra A F:=((algebraMap R F).comp (mP8 k s)).toAlgebra
 let:IsScalarTower A R F:=IsScalarTower.of_algebraMap_eq (R:=A) (S:=R) (A:=F) fun _=>rfl
 let:IsFractionRing A F:=mQb k F s
 let:Algebra A E:=((algebraMap R E).comp (mP8 k s)).toAlgebra
 let:IsScalarTower A R E:=IsScalarTower.of_algebraMap_eq (R:=A) (S:=R) (A:=E) fun _=>rfl
 let:IsScalarTower A F E:=IsScalarTower.of_algebraMap_eq (R:=A) (S:=F) (A:=E) fun a=>by
  change algebraMap R E (mP8 k s a)=algebraMap F E (algebraMap R F (mP8 k s a))
  exact IsScalarTower.algebraMap_apply R F E _
 exact lDj (A:=A) (R:=R) (F:=F) (E:=E) (Submonoid.powers (Polynomial.X:A))
theorem mPW(δfin δinf:mPV k)
  (f:mP9 k F E false=Ideal.span {δfin})
  (i:mP9 k F E true=Ideal.span {δinf}):
  ∃(c:k) (m:ℤ),c≠0 ∧
   δfin.toLaurent=LaurentPolynomial.C (Polynomial.C c)*T m*invert δinf.toLaurent:=by
 have a:=mQa k F E false
 have b:=mQa k F E true
 rw[f,Ideal.map_span,Set.image_singleton] at a
 rw[i,Ideal.map_span,Set.image_singleton] at b
 exact lDx δfin δinf (a.trans b.symm)
end
end fAU.lBX
end Merged_R6960CollisionTameOverlapDiscriminant
section Merged_R6960CollisionMarkedPlaneOverlap
set_option maxRecDepth 18000
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 95000
set_option backward.isDefEq.respectTransparency.types false
namespace fAU.fDk
noncomputable section
open a6C (L)
open fAW (fAK)
open fA0 fA7 fA6 fAZ
open lBX Polynomial LaurentPolynomial Module
open scoped fAU.fAY Polynomial
open fAU.fA7 (fBY fBX fBW)
open fAU.lBX (mQc mQb)
def mP4(j b:Bool):Plane L≃+*fBf (reference j b):=
 Bivariate.swap.toRingEquiv.trans (oriented j b)
def mP1(j b:Bool):Plane L→+*fAK:=
 (fBf (reference j b)).subtype.comp (mP4 j b).toRingHom
private theorem mP3(j b:Bool):Function.Injective (mP1 j b):=
 Subtype.val_injective.comp (mP4 j b).injective
theorem mP7(j b:Bool):
  mP1 j b Polynomial.X=fBh b (coordinate (!j)):=by
 change ((oriented j b (Bivariate.swap Polynomial.X)):fAK)=_
 rw[Bivariate.swap_Y]
 exact fAU.fA7.fBX j b
theorem mP6(j b:Bool):
  mP1 j b (Polynomial.C Polynomial.X)=coordinate j:=by
 change ((oriented j b (Bivariate.swap (Polynomial.C Polynomial.X))):fAK)=_
 rw[Bivariate.swap_X]
 exact fAU.fA7.fBY j b
theorem mP5(j b:Bool)(c:L):
  mP1 j b (Polynomial.C (Polynomial.C c))=constants c:=by
 change ((oriented j b (Bivariate.swap (Polynomial.C (Polynomial.C c)))):fAK)=_
 rw[Bivariate.swap_C_C]
 exact fAU.fA7.fBW j b c
theorem mP2(j b:Bool):
  let:Algebra (Plane L) fAK:=(mP1 j b).toAlgebra
  IsFractionRing (Plane L) fAK:=by
 let:Algebra (Plane L) fAK:=(mP1 j b).toAlgebra
 exact IsFractionRing.of_ringEquiv_left (mP4 j b) (fun _=>rfl)
private def mQd(j:Bool):mPU L→+*fAK:=by
 let A:=Plane L
 let R:=mPU L
 let:Algebra A R:=(mP8 L false).toAlgebra
 let:IsLocalization.Away (Polynomial.X:A) R:=fAU.lBX.mQc L false
 apply IsLocalization.lift (M:=Submonoid.powers (Polynomial.X:A)) (g:=mP1 j false)
 intro u
 have une:(u:A)≠0:=by
  obtain⟨n,hn⟩:=u.property
  rw[←hn]
  exact pow_ne_zero _ Polynomial.X_ne_zero
 exact IsUnit.mk0 _ ((map_ne_zero_iff _ (mP3 j false)).mpr une)
private theorem mQg(j:Bool)(a:Plane L):
  mQd j a.toLaurent=mP1 j false a:=by
 let:Algebra (Plane L) (mPU L):=(mP8 L false).toAlgebra
 let:IsLocalization.Away (Polynomial.X:Plane L) (mPU L):=
  fAU.lBX.mQc L false
 exact IsLocalization.lift_eq _ _
private theorem mQf (j b:Bool) :
    (mQd j).comp (mP8 L b)=mP1 j b := by
  cases b with
  | false => exact RingHom.ext (mQg j)
  | true =>
    apply Polynomial.ringHom_ext
    · intro r
      change mQd j (invert ((Polynomial.C r).toLaurent))=mP1 j true (Polynomial.C r)
      rw [Polynomial.toLaurent_C,invert_C,←Polynomial.toLaurent_C,mQg]
      have eq : (mP1 j false).comp Polynomial.C=(mP1 j true).comp Polynomial.C :=
        Polynomial.ringHom_ext (fun c=>(mP5 j false c).trans (mP5 j true c).symm)
          ((mP6 j false).trans (mP6 j true).symm)
      exact DFunLike.congr_fun eq r
    · change mQd j (invert ((Polynomial.X:Plane L).toLaurent))=mP1 j true Polynomial.X
      rw [Polynomial.toLaurent_X,invert_T,mP7]
      have finite : mQd j (T 1)=coordinate (!j) := by
        rw [←Polynomial.toLaurent_X,mQg,mP7]
        rfl
      change mQd j (T (-1))=(coordinate (!j))⁻¹
      have rel : mQd j (T (-1))*coordinate (!j)=1 := by
        rw [←finite,←map_mul,←T_add]
        norm_num
      calc _ = (mQd j (T (-1))*coordinate (!j))*(coordinate (!j))⁻¹ := by
             rw [mul_assoc,mul_inv_cancel₀ (fBt _),mul_one]
           _ = _ := by rw [rel,one_mul]
private theorem mQe(j:Bool):
  let:Algebra (mPU L) fAK:=(mQd j).toAlgebra
  IsFractionRing (mPU L) fAK:=by
 let A:=Plane L
 let R:=mPU L
 let:Algebra A R:=(mP8 L false).toAlgebra
 let:Algebra A fAK:=(mP1 j false).toAlgebra
 let:IsFractionRing A fAK:=mP2 j false
 let:IsLocalization.Away (Polynomial.X:A) R:=fAU.lBX.mQc L false
 let:Algebra R fAK:=(mQd j).toAlgebra
 let:IsScalarTower A R fAK:=IsScalarTower.of_algebraMap_eq
  (R:=A) (S:=R) (A:=fAK) (fun x=>(mQg j x).symm)
 exact IsFractionRing.isFractionRing_of_isDomain_of_isLocalization (Submonoid.powers (Polynomial.X:A)) R fAK
variable{E:Type} [Field E][Algebra fAK E][FiniteDimensional fAK E]
 [Algebra.IsSeparable fAK E]
def mPX(j b:Bool):Ideal (Plane L):=
 let:Algebra (Plane L) E:=mPh j b
 let:Algebra (FractionRing (Plane L)) E:=mPa j b
 let:SMul (Plane L) (FractionRing (Plane L)):=
  (inferInstance:Algebra (Plane L) (FractionRing (Plane L))).toSMul
 let:IsScalarTower (Plane L) (FractionRing (Plane L)) E:=mPm j b
 let:FiniteDimensional (FractionRing (Plane L)) E:=Module.Finite.of_basis
  (mPb (E:=E) j b (Module.finBasis fAK E)).val
 let:Algebra.IsSeparable (FractionRing (Plane L)) E:=mPc j b
 lDh (A:=Plane L) (E:=E) (FractionRing (Plane L))
theorem mPY(b:Bool):mPX (E:=E) true b=mPH (E:=E) b:=rfl
theorem mPZ:
  (mPX (E:=E) true false).map Bivariate.swap.toRingHom =
   mPX (E:=E) false false:=by
 let A:=Plane L
 let F:=FractionRing A
 let e:=Bivariate.swap (R:=L)
 let T:=fBf (false,false)
 let t:A≃+*T:=oriented false false
 let s:A≃+*T:=oriented true false
 let D:=lDh (A:=T) (E:=E) fAK
 have compare (j:Bool):
   (mPX (E:=E) j false).map (oriented j false).toRingHom=
    lDh (A:=fBf (reference j false)) (E:=E) fAK:=by
  let:Algebra A E:=mPh j false
  let:Algebra F E:=mPa j false
  let:SMul A F:=(inferInstance:Algebra A F).toSMul
  let:IsScalarTower A F E:=mPm j false
  let:FiniteDimensional F E:=Module.Finite.of_basis
   (mPb (E:=E) j false (Module.finBasis fAK E)).val
  let:Algebra.IsSeparable F E:=mPc j false
  exact lCv (oriented j false) (mPj j false)
   (fun a=>(mPk j false a).symm) (fun _=>rfl)
 have left:(mPX (E:=E) true false).map s.toRingHom=D:=compare true
 have right:(mPX (E:=E) false false).map t.toRingHom=D:=compare false
 have both:((mPX (E:=E) true false).map e.toRingHom).map t.toRingHom=
   (mPX (E:=E) false false).map t.toRingHom:=by
  rw[right,Ideal.map_map]
  exact left
 have h:=congrArg (Ideal.comap t.toRingHom) both
 simpa only[Ideal.comap_map_of_bijective t.toRingHom t.bijective] using h
theorem mP0(j:Bool)(δf δi:Plane L)
  (f:mPX (E:=E) j false=Ideal.span {δf})
  (i:mPX (E:=E) j true=Ideal.span {δi}):
  ∃(c:L) (m:ℤ),c≠0 ∧
   (Bivariate.swap δf).toLaurent=LaurentPolynomial.C (Polynomial.C c)*T m*
    invert (Bivariate.swap δi).toLaurent:=by
 let A:=Plane L
 let R:=mPU L
 let F:=FractionRing A
 let:Algebra R fAK:=(mQd j).toAlgebra
 let:Algebra R E:=((algebraMap fAK E).comp (mQd j)).toAlgebra
 let:IsScalarTower R fAK E:=IsScalarTower.of_algebraMap_eq fun _=>rfl
 let:IsFractionRing R fAK:=mQe j
 let:IsNoetherianRing R:=by
  let:Algebra A R:=(mP8 L false).toAlgebra
  let:IsLocalization.Away (Polynomial.X:A) R:=fAU.lBX.mQc L false
  exact IsLocalization.isNoetherianRing (Submonoid.powers (Polynomial.X:A)) R inferInstance
 let:IsIntegrallyClosed R:=by
  let:Algebra A R:=(mP8 L false).toAlgebra
  let:IsLocalization.Away (Polynomial.X:A) R:=fAU.lBX.mQc L false
  exact isIntegrallyClosed_of_isLocalization R (Submonoid.powers (Polynomial.X:A)) (by
   rintro _ ⟨n,rfl⟩
   exact mem_nonZeroDivisors_iff_ne_zero.mpr (pow_ne_zero _ Polynomial.X_ne_zero))
 have transport (b:Bool):
  (mPX (E:=E) j b).map Bivariate.swap.toRingHom =
   mP9 L fAK E b:=by
  let aA:Algebra A E:=mPh j b
  let:Algebra A E:=aA
  let:Algebra F E:=mPa j b
  let:SMul A F:=(inferInstance:Algebra A F).toSMul
  let ta:IsScalarTower A F E:=mPm j b
  let:IsScalarTower A F E:=ta
  let:FiniteDimensional F E:=Module.Finite.of_basis
   (mPb (E:=E) j b (Module.finBasis fAK E)).val
  let:Algebra.IsSeparable F E:=mPc j b
  let:Algebra A fAK:=((mQd j).comp (mP8 L b)).toAlgebra
  let B:=A
  let aB:Algebra B E:=((algebraMap R E).comp (mP8 L b)).toAlgebra
  let:Algebra B E:=aB
  let:IsFractionRing B fAK:=fAU.lBX.mQb L fAK b
  let tb:IsScalarTower B fAK E:=IsScalarTower.of_algebraMap_eq
   (R:=B) (S:=fAK) (A:=E) fun _=>rfl
  have auP (x:A):algebraMap B fAK (Bivariate.swap x)=
    mPj j b (algebraMap A F x):=by
   change ((mQd j).comp (mP8 L b)) (Bivariate.swap x)=_
   rw[mQf,mPk]
   change ((oriented j b (Bivariate.swap (Bivariate.swap x))):fAK)=_
   rw[Bivariate.swap_swap_apply]
  exact @lCv A B F fAK E
   inferInstance inferInstance inferInstance inferInstance
   inferInstance inferInstance inferInstance inferInstance
   inferInstance inferInstance inferInstance
   inferInstance inferInstance inferInstance inferInstance
   aA aB inferInstance inferInstance ta tb
   inferInstance inferInstance inferInstance inferInstance
   Bivariate.swap.toRingEquiv (mPj j b) auP (fun _=>rfl)
 have df:=(transport false).symm.trans (congrArg (Ideal.map Bivariate.swap.toRingHom) f)
 have di:=(transport true).symm.trans (congrArg (Ideal.map Bivariate.swap.toRingHom) i)
 rw[Ideal.map_span,Set.image_singleton] at df di
 exact mPW L fAK E _ _ df di
end
end fAU.fDk
end Merged_R6960CollisionMarkedPlaneOverlap
end
