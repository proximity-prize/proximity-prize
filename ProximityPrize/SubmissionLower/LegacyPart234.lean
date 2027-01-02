-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart233
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.LocalizationLocalization
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
section
section ZMerged_R6960CollisionMarkedAxisLaurent
section Merged_R6960CollisionMarkedAxis
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 18000
set_option maxHeartbeats 3300000
set_option backward.isDefEq.respectTransparency.types false
namespace fAU.fDk
noncomputable section
open a6C (L)
open fAW (fAK)
open fA0 fAZ fAM fA6
open fA7 Polynomial
open scoped Polynomial fAU.fDk fAU.fA7 fAU.fAY
open fAU.fA7 (fBY fBW fBB fBy)
variable{E:Type} [Field E][Algebra fAK E]
@[instance_reducible] def mPh (j b:Bool):Algebra (Plane L) E:=
 ((algebraMap (fBf (reference j b)) E).comp (oriented j b).toRingHom).toAlgebra
def mPl(j b:Bool):
  let:Algebra (Plane L) E:=mPh j b
  Order L E ≃+* integralClosure (fBf (reference j b)) E:=by
 let:Algebra (Plane L) E:=mPh j b
 let A:=Plane L
 let T:=fBf (reference j b)
 let orient:=oriented j b
 let:Algebra A T:=orient.toRingHom.toAlgebra
 let:IsScalarTower A T E:=IsScalarTower.of_algebraMap_eq fun _=>rfl
 have ai:Algebra.IsIntegral A T:=⟨fun t=>by
  obtain⟨u,rfl⟩:=orient.surjective t
  exact isIntegral_algebraMap (x:=u)⟩
 let:Algebra.IsIntegral A T:=ai
 refine {
  toFun:=fun x=>⟨x,(x.property.tower_top (A:=T))⟩
  invFun:=fun x=>⟨x,isIntegral_trans (x:E) x.property⟩
  left_inv:=fun _=>rfl
  right_inv:=fun _=>rfl
  map_mul':=fun _ _=>rfl
  map_add':=fun _ _=>rfl }
local instance mPn (j:Bool) (z:L):CommRing (ajz E j z):=
 @Ideal.Quotient.commRing (Tor E) inferInstance (fBd E j z)
local instance mOA [Algebra (Plane L) E] (z:L):CommRing (Fiber E z):=
 @Ideal.Quotient.commRing (↥(Order L E)) ((Order L E).toCommRing) (fDX E z)
def mPe(j b:Bool)(z:L):
  let:Algebra (Plane L) E:=mPh j b
  Order L E→+* ajz E j z:=by
 let:Algebra (Plane L) E:=mPh j b
 let toTor:=(fBJ E (reference j b)).comp (mPl (E:=E) j b).toRingHom
 exact(Ideal.Quotient.mk (fBd E j z)).comp toTor
theorem mPg(j b:Bool)(z:L):
  let:Algebra (Plane L) E:=mPh j b
  ∀v:ajz E j z,
   (∃x:Order L E,mPe (E:=E) j b z x=v)↔v∈fBj E j z b:=by
 let:Algebra (Plane L) E:=mPh j b
 dsimp only
 intro v
 constructor
 · rintro ⟨x,rfl⟩
   let w:=mPl (E:=E) j b x
   exact⟨fBJ E (reference j b) w,w.property,rfl⟩
 · rintro ⟨u,hu,eq⟩
   let w:integralClosure (fBf (reference j b)) E:=⟨u,hu⟩
   refine⟨(mPl (E:=E) j b).symm w,?_⟩
   change red E j z (fBJ E (reference j b)
    (mPl j b ((mPl j b).symm w)))=v
   rw[RingEquiv.apply_symm_apply]
   exact eq
variable[FiniteDimensional fAK E]
theorem mPf(j b:Bool)(z:L)(nz:z≠0):
  let:Algebra (Plane L) E:=mPh j b
  RingHom.ker (mPe (E:=E) j b z)=fDX E z:=by
 let:Algebra (Plane L) E:=mPh j b
 let s:=reference j b
 let PlaneBase:=Plane L
 let A:=fBf s
 let B:=Order L E
 let B':=integralClosure A E
 let orient:=oriented j b
 let via:=mPl (E:=E) j b
 let dHP:PlaneBase:=Polynomial.X-C (C z)
 let a:=orient dHP
 have aval:(a:fAK)=divisor j z:=by
  change (orient (Polynomial.X-C (C z)):fAK)=_
  rw[map_sub]
  change ((orient Polynomial.X):fAK)-((orient (C (C z))):fAK)=_
  rw[fAU.fA7.fBY,fAU.fA7.fBW]
  rfl
 have an:a≠0:=(map_ne_zero_iff _ orient.injective).mpr (X_sub_C_ne_zero _)
 let:UniqueFactorizationMonoid A:=
  (fAY.fB0 s).toMulEquiv.uniqueFactorizationMonoid inferInstance
 have cop:IsRelPrime a (edge s (opposite s)):=by
  cases j
  · have cutval:fCp s z=a:=by
     apply Subtype.ext
     rw[fCq,aval]
     rw[show localFrame s false=1 from rfl,div_one]
    rw[←cutval]
    exact(IsRelPrime.mul_right_iff.mp (fEb s z 1 nz one_ne_zero)).1.symm
  · have cutval:fCr s z=a:=by
     apply Subtype.ext
     rw[fCs,aval]
     rw[show localFrame s true=1 from rfl,div_one]
    rw[←cutval]
    exact(IsRelPrime.mul_right_iff.mp (fEb s 1 z one_ne_zero nz)).2.symm
 have auA:fBJ E s (via (algebraMap PlaneBase B dHP))=cut E j z:=by
  apply Subtype.ext
  change algebraMap fAK E (a:fAK)=algebraMap fAK E (divisor j z)
  rw[aval]
 ext r
 change mPe (E:=E) j b z r=0↔r∈Ideal.span {algebraMap PlaneBase B dHP}
 rw[Ideal.mem_span_singleton]
 change red E j z (fBJ E s (via r))=0↔algebraMap PlaneBase B dHP∣r
 constructor
 · intro zero
   have hmem:fBJ E s (via r)∈Ideal.span {cut E j z}:=
    Ideal.Quotient.eq_zero_iff_mem.mp zero
   obtain⟨w,hw⟩:=Ideal.mem_span_singleton.mp hmem
   have value:(r:E)=algebraMap A E a*(w:E):=by
    have h:=congrArg (fun r:Tor E=>(r:E)) hw
    change (r:E)=algebraMap fAK E (divisor j z)*(w:E) at h
    change (r:E)= algebraMap fAK E (a:fAK)*(w:E)
    rwa[aval]
   obtain⟨n,hn⟩:=fBp s (w:E) w.property
   have reg:IsIntegral A (w:E):=by
    have reg_a:IsIntegral A (algebraMap A E a*(w:E)):=value ▸ (via r).property
    let g:=edge s (opposite s)
    have gn:g≠0:=fun eq=>fBx s (opposite s) (congrArg Subtype.val eq)
    exact fA0.fBI fAK an (pow_ne_zero _ gn) cop.pow_right
     _ reg_a (by rw[map_pow];exact hn)
   let w':B':=⟨w,reg⟩
   refine⟨via.symm w',Subtype.ext ?_⟩
   exact value
 · rintro ⟨q,rfl⟩
   change Ideal.Quotient.mk (fBd E j z)
    (fBJ E s (via (algebraMap PlaneBase B dHP*q)))=0
   rw[map_mul,map_mul,map_mul,auA]
   have eq:Ideal.Quotient.mk (fBd E j z) (cut E j z)=0:=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
   rw[eq,zero_mul]
private def mPq{B C:Type*} [CommRing B][CommRing C]
  (f:B→+*C)(I:Ideal B)(ker:RingHom.ker f=I):
  { h:(B⧸I)→+*C // Function.Injective h∧ ∀x:B,h (Ideal.Quotient.mk I x)=f x }:=by
 have kills (r:B) (hr:r∈I):f r=0:=by
  have mem:r∈RingHom.ker f:=by rw[ker];exact hr
  exact RingHom.mem_ker.mp mem
 exact⟨Ideal.Quotient.lift I f kills,
  RingHom.lift_injective_of_ker_le_ideal I kills (le_of_eq ker),
  fun _=>rfl⟩
def mO8(j b:Bool)(z:L)(nz:z≠0):
  let:Algebra (Plane L) E:=mPh j b
  let f:Order L E→+*ajz E j z:=mPe (E:=E) j b z
  { h:Fiber E z→+*ajz E j z // Function.Injective h ∧
    (∀r:Order L E,h (quotientMap E z r)=f r) ∧
    ∀v:ajz E j z,(∃x:Fiber E z,h x=v)↔v∈fBj E j z b }:=by
 let:Algebra (Plane L) E:=mPh j b
 let f:Order L E→+*ajz E j z:=mPe (E:=E) j b z
 let I:=fDX E z
 have ker:RingHom.ker f=I:=mPf j b z nz
 let q:=mPq (B:=Order L E) (C:=ajz E j z) f I ker
 have range (v:ajz E j z):(∃x:Fiber E z,q.val x=v)↔v∈fBj E j z b:=by
  rw[←mPg (E:=E) j b z v]
  constructor
  · rintro ⟨r,hr⟩
    obtain⟨u,rfl⟩:=Ideal.Quotient.mk_surjective r
    exact⟨u,(q.property.2 u).symm.trans hr⟩
  · rintro ⟨u,hu⟩
    exact⟨quotientMap E z u,(q.property.2 u).trans hu⟩
 exact⟨q.val,q.property.1,q.property.2,range⟩
theorem mO9(j b:Bool)(z:L)(nz:z≠0)(g:(Polynomial L)):
  let:Algebra (Plane L) E:=mPh j b
  let h:Fiber E z→+*ajz E j z:=(mO8 (E:=E) j b z nz).val
  h (af4 E z g)=fB7 E j z b g:=by
 let:Algebra (Plane L) E:=mPh j b
 let e:=mO8 (E:=E) j b z nz
 let s:=reference j b
 let A:=fBf s
 let orient:=oriented j b
 let u:=algebraMap (Plane L) (Order L E) (C g)
 change e.val (quotientMap E z u)=_
 rw[e.property.2.1]
 have he:mPl (E:=E) j b u=algebraMap A (integralClosure A E) (orient (C g)):=rfl
 change Ideal.Quotient.mk (fBd E j z) (fBJ E s (mPl j b u))=_
 rw[he]
 change Ideal.Quotient.mk (fBd E j z) (fAU.fA7.fBy E s (orient (C g)))=_
 rw[fAU.fA7.fBB]
 rfl
@[instance_reducible] def mOz (b:Bool):Algebra (Plane L) E:=
 mPh true b
abbrev mOB(b:Bool):=mPl (E:=E) true b
abbrev mOq(b:Bool) (z:L) (nz:z≠0):=
 mO8 (E:=E) true b z nz
theorem mOr(b:Bool)(z:L)(nz:z≠0)(g:(Polynomial L)):
  let:Algebra (Plane L) E:=mOz b
  let h:Fiber E z→+*ajz E true z:=(mOq (E:=E) b z nz).val
  h (af4 E z g)=fB7 E true z b g:=
 mO9 true b z nz g
end
end fAU.fDk
end Merged_R6960CollisionMarkedAxis
section Merged_R6960CollisionMarkedAxisLaurent
set_option maxRecDepth 18000
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 95000
set_option backward.isDefEq.respectTransparency.types false
namespace fAU.fDk
noncomputable section
open a6C (L)
open fAW (fAK)
open fA0 fA7 fAR Polynomial Algebra
open scoped fAU.fDk fAU.fA7 Polynomial TensorProduct
open fAU.fAR (lCl)
variable{E:Type} [Field E][Algebra fAK E][FiniteDimensional fAK E]
local instance mOD (z:L):CommRing (ajz E true z):=
 @Ideal.Quotient.commRing (Tor E) inferInstance (fBd E true z)
local instance mOs [Algebra (Plane L) E] (z:L):CommRing (Fiber E z):=
 @Ideal.Quotient.commRing (↥(Order L E)) ((Order L E).toCommRing) (fDX E z)
abbrev mOo(R Λ B U:Type*) [CommRing R] [CommRing Λ] [CommRing B]
  [CommRing U][Algebra R Λ][Algebra R B][Algebra Λ U](φ:B→+*U):=
 { e:(Λ ⊗[R] B) ≃ₐ[Λ] U // ∀v:B,e (1 ⊗ₜ[R] v)=φ v }
def mOy(b:Bool)(z:L)(nz:z≠0):
  let:Algebra (Plane L) E:=mOz b
  let φ:Fiber E z→+*ajz E true z:=(mOq (E:=E) b z nz).val
  let:Algebra (Polynomial L) (Laurent L):=(fBi b).toRingHom.toAlgebra
  let:Algebra (Polynomial L) (Fiber E z):=fDk.fDt z
  mOo (Polynomial L) (Laurent L) (Fiber E z) (ajz E true z) φ:=by
 let:Algebra (Plane L) E:=mOz b
 let R:=(Polynomial L)
 let Λ:=Laurent L
 let B:=Fiber E z
 let U:=ajz E true z
 let data:=mOq (E:=E) b z nz
 let φ:B→+*U:=data.val
 let:Algebra R Λ:=(fBi b).toRingHom.toAlgebra
 let:Algebra R B:=fDk.fDt z
 let two:Algebra B U:=φ.toAlgebra
 let:Algebra B U:=two
 let:SMul B U:=two.toSMul
 let:SMul R B:=(inferInstance:Algebra R B).toSMul
 let:Algebra R U:=((fBe E true z).comp (fBi b).toRingHom).toAlgebra
 let:IsScalarTower R Λ U:=IsScalarTower.of_algebraMap_eq fun _=>rfl
 have alo (f:R):φ (algebraMap R B f)=algebraMap R U f:=by
  change φ (af4 E z f)=((fBe E true z).comp (fBi b).toRingHom) f
  rw[mOr,fCe]
 let:IsScalarTower R B U:=IsScalarTower.of_algebraMap_eq fun f=>(alo f).symm
 let S:=Submonoid.powers (Polynomial.X:R)
 let f:B→ₗ[R]U:=(IsScalarTower.toAlgHom R B U).toLinearMap
 have lifts (w:U):∃n:ℕ,∃v:B,(fBi b (Polynomial.X:R))^n•w=f v:=by
  let orig:=fBR E true z b
  let:IsLocalizedModule S orig:=fBS E true z nz b
  obtain⟨⟨u,t⟩,rel⟩:=IsLocalizedModule.surj S orig w
  obtain⟨n,ne⟩:=t.property
  obtain⟨v,hv⟩:=(data.property.2.2 u.val).mpr u.property
  refine⟨n,v,?_⟩
  change (fBi b (t:R))•w=u.val at rel
  rw[←ne,map_pow,←hv] at rel
  exact rel
 let:IsLocalizedModule S f:=fBL b f
  (fun x y h=>data.property.1 h) lifts
 let:IsLocalization S Λ:=fAU.fAR.lCl b
 letI:IsLocalization (Algebra.algebraMapSubmonoid B S) U:=
  isLocalizedModule_iff_isLocalization.mp (inferInstance:IsLocalizedModule S f)
 let push:Algebra.IsPushout R B Λ U:=Algebra.isPushout_of_isLocalization S Λ B U
 letI:Algebra.IsPushout R Λ B U:=push.symm
 refine⟨Algebra.IsPushout.equiv R Λ B U,fun v=>?_⟩
 rw[Algebra.IsPushout.equiv_tmul,map_one,one_mul]
 rfl
end
end fAU.fDk
end Merged_R6960CollisionMarkedAxisLaurent
end ZMerged_R6960CollisionMarkedAxisLaurent
section ZMerged_R6960CollisionMarkedFibreNormalization
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency.types false
namespace fAU.fDk
noncomputable section
open Polynomial Module Algebra
open scoped Polynomial
variable{A K V:Type*} [CommRing A][IsDomain A][IsPrincipalIdealRing A]
 [Field K][Algebra A K][IsFractionRing A K]
 [CommRing V][Algebra A V][Algebra K V][IsScalarTower A K V]
 [FiniteDimensional K V]
private theorem mPy{L:Type*} [Field L][Algebra K L][FiniteDimensional K L]
  (p:ℕ)[CharP K p](small:finrank K L<p):Algebra.IsSeparable K L:=by
 constructor
 intro x
 have hx:IsIntegral K x:=Algebra.IsIntegral.isIntegral x
 exact(separable_iff_derivative_ne_zero (minpoly.irreducible hx)).mpr
  (fDl.mEn p _ (minpoly.natDegree_pos hx)
   ((minpoly.natDegree_le x).trans_lt small))
theorem mPu[IsReduced V](p:ℕ)[CharP K p]
  (small:finrank K V<p):Module.Finite A (integralClosure A V):=by
 classical
 let:IsArtinianRing V:=isArtinian_of_tower K (inferInstance:IsArtinian K V)
 let I:=MaximalSpectrum V
 let L (i:I):=V ⧸ i.asIdeal
 let:∀i:I,Field (L i):=fun i=>@Ideal.Quotient.field V _ i.asIdeal i.isMaximal
 let:∀i:I,Algebra K (L i):=fun i=>inferInstanceAs (Algebra K (V ⧸ i.asIdeal))
 let:∀i:I,Algebra A (L i):=fun i=>inferInstanceAs (Algebra A (V ⧸ i.asIdeal))
 let:∀i:I,IsScalarTower A K (L i):=fun i=>
  IsScalarTower.of_algebraMap_eq (R:=A) (S:=K) (A:=L i) fun a=>by
   change Ideal.Quotient.mk _ (algebraMap A V a)=Ideal.Quotient.mk _ (algebraMap K V (algebraMap A K a))
   rw[←IsScalarTower.algebraMap_apply A K V]
 let projK (i:I):V→ₗ[K]L i:=(IsScalarTower.toAlgHom K V (L i)).toLinearMap
 have surj (i:I):Function.Surjective (projK i):=Ideal.Quotient.mk_surjective
 let:∀i:I,FiniteDimensional K (L i):=fun i=>FiniteDimensional.of_surjective (projK i) (surj i)
 let:∀i:I,Algebra.IsSeparable K (L i):=fun i=>mPy p
  ((LinearMap.finrank_le_finrank_of_surjective (f:=projK i) (surj i)).trans_lt small)
 let:∀i:I,Module.Finite A (integralClosure A (L i)):=fun i=>
  IsIntegralClosure.finite A K (L i) (integralClosure A (L i))
 let proj (i:I):V→ₐ[A]L i:=IsScalarTower.toAlgHom A V (L i)
 let j:integralClosure A V →ₗ[A] (∀i:I,integralClosure A (L i)):={
  toFun:=fun v i=>⟨proj i (v:V),v.property.map (proj i)⟩
  map_add':=fun x y=>funext fun i=>Subtype.ext (map_add (proj i) _ _)
  map_smul':=fun a x=>funext fun i=>Subtype.ext ((proj i).toLinearMap.map_smul a (x:V)) }
 have ji:Function.Injective j:=by
  intro x y h
  apply Subtype.ext
  apply(IsArtinianRing.equivPi V).injective
  funext i
  exact congrArg Subtype.val (congrFun h i)
 exact Module.Finite.of_injective j ji
omit [IsPrincipalIdealRing A] in
theorem mO4(K:Type*)[Field K][Algebra A K][IsFractionRing A K]
  [Algebra K V][IsScalarTower A K V][FiniteDimensional K V]:
  IsLocalizedModule (nonZeroDivisors A) (integralClosure A V).val.toLinearMap:=by
 let j:=(integralClosure A V).val.toLinearMap
 constructor
 · intro r
   rw[Module.End.isUnit_iff]
   change Function.Bijective (fun x:V=>(r:A)•x)
   have rK:algebraMap A K (r:A)≠0:=
    (map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr (mem_nonZeroDivisors_iff_ne_zero.mp r.property)
   refine⟨?_,?_⟩
   · intro x y eq
     apply smul_right_injective V rK
     simpa only[IsScalarTower.algebraMap_smul K] using eq
   · intro y
     refine⟨(algebraMap A K (r:A))⁻¹•y,?_⟩
     change (r:A)•((algebraMap A K (r:A))⁻¹•y)=y
     calc
      _=(algebraMap A K (r:A))•((algebraMap A K (r:A))⁻¹•y):=
       (IsScalarTower.algebraMap_smul K _ _).symm
      _=y:=by rw[smul_smul,mul_inv_cancel₀ rK,one_smul]
 · intro x
   have:Algebra.IsAlgebraic A K:=IsLocalization.isAlgebraic K (nonZeroDivisors A)
   have:Algebra.IsAlgebraic A V:=Algebra.IsAlgebraic.trans A K V
   obtain⟨r,nz,h⟩:=(Algebra.IsAlgebraic.isAlgebraic (R:=A) x).exists_integral_multiple
   exact⟨⟨⟨r•x,h⟩,⟨r,mem_nonZeroDivisors_iff_ne_zero.mpr nz⟩⟩,rfl⟩
 · intro a b eq
   exact⟨1,congrArg (1 • ·) (Subtype.ext eq)⟩
theorem mPt[IsReduced V](p:ℕ)[CharP K p]
  (small:finrank K V<p):
  ∃(b:Basis (Fin (finrank K V)) A (integralClosure A V))
   (bk:Basis (Fin (finrank K V)) K V),∀i,bk i=(b i:V):=by
 let N:=integralClosure A V
 let:Module.Finite A N:=mPu (K:=K) p small
 let:Module.IsTorsionFree A V:=Module.IsTorsionFree.of_smul_eq_zero fun r x hx=>by
  by_cases h:r=0
  · exact Or.inl h
  · have nz:=(map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr h
    rw[←IsScalarTower.algebraMap_smul K] at hx
    exact Or.inr ((smul_eq_zero_iff_right nz).mp hx)
 let:Module.IsTorsionFree A N:=inferInstanceAs (Module.IsTorsionFree A (integralClosure A V))
 let j:=N.val.toLinearMap
 let:IsLocalizedModule (nonZeroDivisors A) j:=mO4 K
 let b:=Module.finBasis A N
 let bk:=b.ofIsLocalizedModule K (nonZeroDivisors A) j
 have rank:finrank A N=finrank K V:=by
  simpa only[Fintype.card_fin] using (finrank_eq_card_basis bk).symm
 refine⟨b.reindex (finCongr rank),bk.reindex (finCongr rank),fun i=>?_⟩
 rw[Basis.reindex_apply,Basis.reindex_apply,Basis.ofIsLocalizedModule_apply]
 rfl
end
end fAU.fDk
end ZMerged_R6960CollisionMarkedFibreNormalization
section ZMerged_R6960CollisionMarkedIndexSpecialization
section Merged_R6960CollisionMarkedFibreIndex
set_option maxRecDepth 18000
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency.types false
namespace fAU.fDk
noncomputable section
open Algebra Module Matrix Polynomial lBX
open scoped Matrix Polynomial BigOperators
variable{A K B V:Type*} [CommRing A][IsDomain A][IsPrincipalIdealRing A]
 [Field K][Algebra A K][IsFractionRing A K]
 [CommRing B][Algebra A B][CommRing V][IsReduced V][Algebra A V]
 [Algebra K V][IsScalarTower A K V][FiniteDimensional K V]
theorem mPs{I:Type*} [Fintype I][DecidableEq I]
  (p:ℕ)[CharP K p](small:finrank K V<p)
  (φ:B→ₐ[A]V)(b:Basis I A B)
  (bk:Basis I K V)(induced:∀i,bk i=φ (b i)):
  ∃(n:Basis I A (integralClosure A V)) (D:Matrix I I A),
   D.det≠0∧(traceMatrix A n).det≠0 ∧
   (∃lift:B→ₐ[A]integralClosure A V,
    (∀x,(lift x:V)=φ x)∧D=n.toMatrix (fun i=>lift (b i))) ∧
   traceMatrix A b=D.transpose*traceMatrix A n*D ∧
   (∀v:V,IsIntegral A v→∃u:B,φ u=algebraMap A V D.det*v):=by
 classical
 let N:=integralClosure A V
 let:Module.Finite A B:=Module.Finite.of_basis b
 let lift:B→ₐ[A]N:=φ.codRestrict N (fun x=>(Algebra.IsIntegral.isIntegral x).map φ)
 obtain⟨n0,nk0,h0⟩:=mPt (A:=A) p small
 let t:Fin (finrank K V) ≃ I:=(Fintype.equivFinOfCardEq (finrank_eq_card_basis bk).symm).symm
 let n:=n0.reindex t
 let nk:=nk0.reindex t
 have hn (i:I):nk i=(n i:V):=by
  rw[show nk i=nk0 (t.symm i) from Basis.reindex_apply _ _ _,
   show n i=n0 (t.symm i) from Basis.reindex_apply _ _ _]
  exact h0 _
 let D:Matrix I I A:=fun i j=>n.repr (lift (b j)) i
 let j:=algebraMap A K
 have expand (i:I):(∑l,j (D l i)•nk l)=bk i:=by
  calc
   _=(↑(∑l,D l i•n l:N):V):=by
    rw[show((∑l,D l i•n l:N):V)=∑l,((D l i•n l:N):V) from map_sum N.val _ _]
    apply Finset.sum_congr rfl
    intro l _
    rw[hn,Subalgebra.coe_smul,IsScalarTower.algebraMap_smul]
   _=(lift (b i):V):=congrArg Subtype.val (n.sum_repr (lift (b i)))
   _=_:=(induced i).symm
 have ae:D.map j=nk.toMatrix bk:=by
  apply Matrix.ext
  intro i l
  change j (D i l)=nk.repr (bk l) i
  rw[←expand l,nk.repr_sum_self]
 have an:(D.map j).det≠0:=by
  have h:(bk.toMatrix nk)*(D.map j)=1:=by rw[ae,Basis.toMatrix_mul_toMatrix_flip]
  exact Matrix.det_ne_zero_of_left_inverse h
 have dn:D.det≠0:=fun zero=>an (((RingHom.map_det j D).symm).trans (zero ▸ map_zero j))
 have map_b:(traceMatrix A b).map j=traceMatrix K bk:=
  fDY j b bk φ.toRingHom (fun a=>(φ.commutes a).trans (IsScalarTower.algebraMap_apply A K V a))
   (fun i=>(induced i).symm)
 have map_n:(traceMatrix A n).map j=traceMatrix K nk:=
  fDY j n nk N.val.toRingHom (fun a=>IsScalarTower.algebraMap_apply A K V a)
   (fun i=>(hn i).symm)
 have identity:traceMatrix A b=D.transpose*traceMatrix A n*D:=by
  apply Matrix.map_injective (f:=j) (IsFractionRing.injective A K)
  have joined:(D.transpose*traceMatrix A n*D).map j =
    D.transpose.map j*(traceMatrix A n).map j*D.map j:=by
   change j.mapMatrix (D.transpose*traceMatrix A n*D)=
    j.mapMatrix D.transpose*j.mapMatrix (traceMatrix A n)*j.mapMatrix D
   rw[map_mul,map_mul]
  change (traceMatrix A b).map j=(D.transpose*traceMatrix A n*D).map j
  rw[map_b,joined]
  have trans:D.transpose.map j=(D.map j).transpose:=rfl
  change lD5 (traceForm K V) bk=D.transpose.map j*(traceMatrix A n).map j*D.map j
  rw[trans,map_n]
  change lD5 (traceForm K V) bk=(D.map j).transpose*lD5 (traceForm K V) nk*(D.map j)
  rw[←lD6]
  exact congrArg (lD5 (traceForm K V)) (funext fun i=>(expand i).symm)
 have nn:(traceMatrix A n).det≠0:=by
  have nd:(traceForm K V).Nondegenerate:=by
   apply LinearMap.BilinForm.nondegenerate_iff_ker_eq_bot.mpr
   apply bot_unique
   intro x hx
   change x=0
   exact IsReduced.eq_zero x ((fAU.fCw.fDZ p small x).mp hx)
  have mat:traceMatrix K nk=(traceForm K V).toMatrix nk:=by
   apply Matrix.ext
   intro i l
   rw[traceMatrix_apply,LinearMap.BilinForm.toMatrix_apply]
  intro zero
  apply(LinearMap.BilinForm.nondegenerate_iff_det_ne_zero nk).mp nd
  rw[←mat,←map_n]
  change (j.mapMatrix (traceMatrix A n)).det=0
  rw[←RingHom.map_det]
  exact zero ▸ map_zero j
 refine⟨n,D,dn,nn,⟨lift,fun _=>rfl,rfl⟩,identity,?_⟩
 intro v hv
 let x:N:=⟨v,hv⟩
 let c:=D.adjugate *ᵥ n.equivFun x
 let u:=b.equivFun.symm c
 have ueq:u=∑i,c i•b i:=b.equivFun_symm_apply c
 have auA:n.equivFun (lift u)=D*ᵥc:=by
  rw[ueq,map_sum,map_sum]
  funext i
  simp only[Finset.sum_apply,Basis.equivFun_apply,Matrix.mulVec,dotProduct,D]
  apply Finset.sum_congr rfl
  intro l _
  have csmul:lift (c l•b l)=c l•lift (b l):=lift.toLinearMap.map_smul _ _
  rw[csmul,n.repr.map_smul,Finsupp.smul_apply,smul_eq_mul,mul_comm]
 have by_det:D*ᵥc=D.det•n.equivFun x:=by
  change D*ᵥ(D.adjugate*ᵥn.equivFun x)=_
  rw[Matrix.mulVec_mulVec,Matrix.mul_adjugate,Matrix.smul_mulVec,Matrix.one_mulVec]
 have lift_eq:lift u=D.det•x:=by
  apply n.equivFun.injective
  rw[auA,by_det,n.equivFun.map_smul]
 refine⟨u,?_⟩
 have h:=congrArg Subtype.val lift_eq
 rw[Subalgebra.coe_smul] at h
 change φ u=(D.det:A)•v at h
 simpa only[Algebra.smul_def] using h
omit [IsPrincipalIdealRing A] [IsReduced V] in
theorem mO0(v:V)(idem:v^2=v):IsIntegral A v:=by
 refine⟨Polynomial.X^2-Polynomial.X,monic_X_pow_sub (by rw[degree_X];norm_num),?_⟩
 simp[idem]
end
end fAU.fDk
end Merged_R6960CollisionMarkedFibreIndex
section Merged_R6960CollisionMarkedIndexSpecialization
section Merged_R6960BranchIndex
noncomputable section
namespace fAU.mOm
open Finset Polynomial Matrix
open scoped BigOperators Polynomial Matrix
open mJw
variable{K:Type} [Field K][DecidableEq K]
private theorem mPo(p:(Polynomial K))(a:K)(n:ℕ):
  (p^n).rootMultiplicity a=n*p.rootMultiplicity a:=by
 simp only[←Polynomial.count_roots,roots_pow,Multiset.count_nsmul]
theorem mPp{ι:Type*}(F:ι→(Polynomial K))(w:ι→ℕ)(S:Finset ι)
  (nz:∀i∈S,F i≠0)(x:K):
  (∏i∈S,(F i)^w i).rootMultiplicity x=∑i∈S,w i*(F i).rootMultiplicity x:=by
 classical
 induction S using Finset.induction_on with
 | empty=>simp
 | @insert i S ni ih=>
  have adu (j) (hj:j∈S):=nz j (mem_insert_of_mem hj)
  rw[prod_insert ni,sum_insert ni,rootMultiplicity_mul (mul_ne_zero
   (pow_ne_zero _ (nz i (mem_insert_self ..))) (prod_ne_zero_iff.mpr (fun j hj=>pow_ne_zero _ (adu j hj)))),
   mPo,ih adu]
theorem mO1 [IsAlgClosed K] {ι : Type*} [Fintype ι]
    (F : ι→Polynomial (Polynomial K)) (w : ι→ℕ) (positive : ∀ i,0<w i)
    (B : Polynomial (Polynomial K)) (prod : B=∏i,F i)
    (sep : (B.map (algebraMap (Polynomial K) (FractionRing (Polynomial K)))).Separable)
    (T : Finset K) (good : ∀ z∈T,B.map (evalRingHom z)≠0)
    (idx : K→(Polynomial K)) (supported : ∀ z∈T, ∀ x∈(idx z).roots,2≤(B.map (evalRingHom z)).rootMultiplicity x)
    (ddW : ∀ z∈T, idx z^2 ∣ ∏i, ((F i).map (evalRingHom z))^(w i))
    {s t : ℕ} (xcap : (∑ i,w i*(F i).natDegree)≤2*s)
    (zcap : (∑ i,w i*fDl.height (F i))≤2*t) :
    (∑ z∈T,(idx z).natDegree)≤8*s*t := by
  classical
  let f (z) (i) := (F i).map (evalRingHom z)
  let xs (z : K) := (idx z).roots.toFinset
  have point (z : K) (hz : z∈T) :
      2*(idx z).natDegree≤∑ i,w i*mKE (f z i) (B.map (evalRingHom z)) (xs z) := by
    have nonzero : (∏i,f z i)≠0 := by
      simpa only [prod,Polynomial.map_prod,f] using good z hz
    have nz (i : ι) := prod_ne_zero_iff.mp nonzero i (mem_univ i)
    have big : (∏i,(f z i)^w i)≠0 := prod_ne_zero_iff.mpr (fun i _=>pow_ne_zero _ (nz i))
    have dGy (x : K) (hx : x∈xs z) : 2*(idx z).rootMultiplicity x≤
        ∑i,w i*(if 2≤(B.map (evalRingHom z)).rootMultiplicity x then (f z i).rootMultiplicity x else 0) := by
      have h := (le_rootMultiplicity_iff big).mpr
        ((((idx z)^2).pow_rootMultiplicity_dvd x).trans (ddW z hz))
      rw [mPo,mPp _ _ _ (fun i _=>nz i)] at h
      simpa only [ite_eq_left (supported z hz x (Multiset.mem_toFinset.mp hx))] using h
    have deg : (∑ x∈xs z,(idx z).rootMultiplicity x)=(idx z).natDegree := by
      simp only [xs,←Polynomial.count_roots,Multiset.toFinset_sum_count_eq]
      exact (IsAlgClosed.splits _).natDegree_eq_card_roots.symm
    calc 2*(idx z).natDegree = ∑ x∈xs z,2*(idx z).rootMultiplicity x := by rw [←deg,mul_sum]
         _ ≤ _ := sum_le_sum dGy
         _ = _ := by rw [sum_comm]; simp only [mKE,mul_sum]
  have upper := atw F w positive B prod sep T xs good xcap zcap
  have total := sum_le_sum point
  rw [←mul_sum] at total
  have swap : (∑ z∈T,∑ i,w i*mKE (f z i) (B.map (evalRingHom z)) (xs z)) =
      ∑ i,w i*∑ z∈T,mKE (f z i) (B.map (evalRingHom z)) (xs z) := by
    rw [sum_comm]; simp only [mul_sum]
  rw [swap] at total
  have aKV := total.trans upper
  calc (∑ z∈T,(idx z).natDegree) ≤ (16*s*t)/2 := (Nat.le_div_iff_mul_le (by decide)).mpr
         (by simpa only [Nat.mul_comm _ 2] using aKV)
       _ = 8*s*t := by rw [show 16*s*t=8*s*t*2 by ring,Nat.mul_div_cancel _ (by decide)]
omit [DecidableEq K] in
theorem mO3{ι:Type*} [DecidableEq ι][Fintype ι](A D:Matrix ι ι (Polynomial K)):
  D.det^2∣(D.transpose*A*D).det:=by
 refine⟨A.det,?_⟩
 rw[det_mul,det_mul,det_transpose];ring
end fAU.mOm
end
end Merged_R6960BranchIndex
section Merged_R6960TraceIndex
noncomputable section
namespace fAU.mOp
open Polynomial Matrix Module
open scoped Polynomial Matrix
variable{K:Type} [Field K][DecidableEq K]
variable{ι:Type*} [Fintype ι][DecidableEq ι]
omit [DecidableEq K] in
private theorem mOV{M N:Type*} [AddCommGroup M][AddCommGroup N]
  [Module K M][Module K N](a:Basis ι K M)(b:Basis ι K N)(f:M→ₗ[K]N):
  Fintype.card ι-(LinearMap.toMatrix a b f).rank=Module.finrank K (LinearMap.ker f):=by
 have:FiniteDimensional K M:=Module.Finite.of_basis a
 have:FiniteDimensional K N:=Module.Finite.of_basis b
 rw[Matrix.rank_eq_finrank_range_toLin _ b a,Matrix.toLin_toMatrix,←Module.finrank_eq_card_basis a]
 have h:=f.finrank_range_add_finrank_ker
 omega
omit [DecidableEq K] in
private theorem mPB{A:Type*} [CommRing A][Algebra K A](a:Basis ι K A):
  Fintype.card ι-(Algebra.traceMatrix K a).rank=Module.finrank K (LinearMap.ker (Algebra.traceForm K A)):=by
 have eq:Algebra.traceMatrix K a=LinearMap.toMatrix a a.dualBasis (Algebra.traceForm K A):=by
  ext i j
  simp only[Algebra.traceMatrix_apply,LinearMap.toMatrix_apply,Basis.dualBasis_repr,
   Algebra.traceForm_apply,mul_comm (a i)]
 rw[eq];exact mOV _ _ _
theorem mO2{A B:Type*} [CommRing A][CommRing B]
  [Algebra K A][Algebra K B](a:Basis ι K A)(b:Basis ι K B)
  (p:ℕ)[CharP K p](small:Fintype.card ι<p)(φ:A→ₐ[K]B)(x:K)
  (D N:Matrix ι ι (Polynomial K))(dn:D.det≠0)(nn:N.det≠0)
  (mapD:(evalRingHom x).mapMatrix D=LinearMap.toMatrix a b φ.toLinearMap)
  (mapN:(evalRingHom x).mapMatrix N=Algebra.traceMatrix K b)
  (raw:(evalRingHom x).mapMatrix (D.transpose*N*D)=Algebra.traceMatrix K a):
  D.det.rootMultiplicity x≤(D.transpose*N*D).det.rootMultiplicity x-
   (Fintype.card ι-((evalRingHom x).mapMatrix (D.transpose*N*D)).rank):=by
 have:FiniteDimensional K A:=Module.Finite.of_basis a
 have:FiniteDimensional K B:=Module.Finite.of_basis b
 have rank:=fCw.lDF p
  ((Module.finrank_eq_card_basis a).trans_lt small) ((Module.finrank_eq_card_basis b).trans_lt small) φ
 have d:=ProximityPrize.mEd.mEb.mEl D x dn
 have n:=ProximityPrize.mEd.mEb.mEl N x nn
 rw[mapD,mOV] at d
 rw[mapN,mPB] at n
 have eq:(D.transpose*N*D).det=D.det^2*N.det:=by rw[det_mul,det_mul,det_transpose];ring
 rw[raw,eq,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ dn) nn),mPB]
 have pow:(D.det^2).rootMultiplicity x=2*D.det.rootMultiplicity x:=by
  simp only[←count_roots,roots_pow,Multiset.count_nsmul]
 omega
open mn4 (mEo)
theorem mPr {A F L : Type} [CommRing A] [Field F] [Field L]
    {m n : Type} [Fintype m] [Fintype n] (M : Matrix m n A)
    (mPz : A→+*F) (dIt : A→+*L) (inj : Function.Injective dIt) :
    (M.map mPz).rank≤(M.map dIt).rank := by
  classical
  let B:=M.map mPz
  obtain ⟨α,c,hc,sp,li⟩ := exists_linearIndependent' F B.col
  let : Finite α := Finite.of_injective c hc
  let : Fintype α := Fintype.ofFinite α
  have size : Fintype.card α=B.rank := by
    rw [←finrank_span_eq_card li,sp,←Matrix.rank_eq_finrank_span_cols]
  let S:=B.submatrix id c
  have independent : LinearIndependent F S.transpose.row := li
  obtain ⟨r,hr⟩ := mEo S.transpose independent
  let D := M.submatrix r c
  have nonzero : D.det≠0 := by
    intro hz
    apply hr
    change (D.map mPz).transpose.det=0
    rw [Matrix.det_transpose]
    change (mPz.mapMatrix D).det=0
    rw [←RingHom.map_det,hz,map_zero]
  have gd : (D.map dIt).det≠0 := by
    change (dIt.mapMatrix D).det≠0
    rw [←RingHom.map_det]
    exact (map_ne_zero_iff dIt inj).mpr nonzero
  calc (M.map mPz).rank = (D.map dIt).rank := by
         rw [Matrix.rank_of_det_ne_zero gd]; exact size.symm
       _ ≤ _ := Matrix.rank_submatrix_le (M.map dIt) r c
theorem mPD{A B:Type*} [CommRing A][CommRing B][Algebra K A][Algebra K B]
  {j:Type} [Fintype j][DecidableEq j](a:Basis j K A)(b:Basis j K B)
  (p:ℕ)[CharP K p](small:Fintype.card j<p)(φ:A→ₐ[K]B)(x:K)
  (D N:Matrix j j (Polynomial K))(dn:D.det≠0)(nn:N.det≠0)
  (mapD:(evalRingHom x).mapMatrix D=LinearMap.toMatrix a b φ.toLinearMap)
  (mapN:(evalRingHom x).mapMatrix N=Algebra.traceMatrix K b)
  (raw:(evalRingHom x).mapMatrix (D.transpose*N*D)=Algebra.traceMatrix K a)
  {S L:Type} [CommRing S][Field L](a6O:Matrix j j S)(spec:S→+*K)
  (gen:S→+*L)(inj:Function.Injective gen)
  (point:a6O.map spec=(evalRingHom x).mapMatrix (D.transpose*N*D))
  (acs:(D.transpose*N*D).det.rootMultiplicity x≤Fintype.card j-(a6O.map gen).rank):
  D.det.eval x≠0:=by
 have rank:=mPr a6O spec gen inj
 rw[point] at rank
 have index:=mO2 a b p small φ x D N dn nn mapD mapN raw
 intro zero
 have lower:1≤D.det.rootMultiplicity x:=(le_rootMultiplicity_iff dn).mpr
  (by rw[pow_one];exact dvd_iff_isRoot.mpr zero)
 omega
end fAU.mOp
end
end Merged_R6960TraceIndex
section Merged_R6960CollisionMarkedIndexSpecialization
set_option maxRecDepth 18000
set_option maxHeartbeats 2300000
set_option backward.isDefEq.respectTransparency.types false
namespace fAU.fDk
noncomputable section
open Algebra TensorProduct Module Matrix Polynomial
open scoped Matrix Polynomial TensorProduct
variable{R B N I:Type*}{k:Type} [CommRing R][Field k]
 [CommRing B][CommRing N][Algebra R B][Algebra R N]
 [Fintype I][DecidableEq I]
theorem mOT(j:R→+*k)
  (b:Basis I R B)(n:Basis I R N)(φ:B→ₐ[R]N):
  let:Algebra R k:=j.toAlgebra
  let a:=b.baseChange k
  let c:=n.baseChange k
  let ψ:=Algebra.TensorProduct.map (AlgHom.id k k) φ
  (n.toMatrix (fun i=>φ (b i))).map j=LinearMap.toMatrix a c ψ.toLinearMap ∧
  (traceMatrix R n).map j=traceMatrix k c ∧
  (traceMatrix R b).map j=traceMatrix k a:=by
 let:Algebra R k:=j.toAlgebra
 refine⟨?_,?_,?_⟩
 · apply Matrix.ext
   intro i l
   rw[Matrix.map_apply,Basis.toMatrix_apply,LinearMap.toMatrix_apply]
   change j (n.repr (φ (b l)) i)=(n.baseChange k).repr
    ((Algebra.TensorProduct.map (AlgHom.id k k) φ) (b.baseChange k l)) i
   rw[b.baseChange_apply k,Algebra.TensorProduct.map_tmul,AlgHom.id_apply,n.baseChange_repr_tmul k,
    Algebra.smul_def,mul_one]
   rfl
 · exact fDY j n (n.baseChange k)
    (Algebra.TensorProduct.includeRight (R:=R) (A:=k) (B:=N)).toRingHom
    (fun _=>Algebra.TensorProduct.includeRight.commutes _) (fun i=>(n.baseChange_apply k i).symm)
 · exact fDY j b (b.baseChange k)
    (Algebra.TensorProduct.includeRight (R:=R) (A:=k) (B:=B)).toRingHom
    (fun _=>Algebra.TensorProduct.includeRight.commutes _) (fun i=>(b.baseChange_apply k i).symm)
variable{B0 N0:Type} [CommRing B0][CommRing N0][Algebra (Polynomial k) B0][Algebra (Polynomial k) N0]
theorem mOU{J:Type} [Fintype J][DecidableEq J]
  (b:Basis J (Polynomial k) B0)(n:Basis J (Polynomial k) N0)(φ:B0→ₐ[(Polynomial k)]N0)
  (D:Matrix J J (Polynomial k))(coords:D=n.toMatrix (fun i=>φ (b i)))
  (dn:D.det≠0)(nn:(traceMatrix (Polynomial k) n).det≠0)
  (trace:traceMatrix (Polynomial k) b=D.transpose*traceMatrix (Polynomial k) n*D)
  (p:ℕ)[CharP k p](small:Fintype.card J<p)
  (x:k){A F:Type} [CommRing A][Field F]
  (a6O:Matrix J J A)(spec:A→+*k)(gen:A→+*F)(inj:Function.Injective gen)
  (point:a6O.map spec=(traceMatrix (Polynomial k) b).map (evalRingHom x))
  (acs:(traceMatrix (Polynomial k) b).det.rootMultiplicity x≤Fintype.card J-(a6O.map gen).rank):
  D.det.eval x≠0:=by
 classical
 let j:=evalRingHom x
 let:Algebra (Polynomial k) k:=j.toAlgebra
 obtain⟨dc,nc,bc⟩:=mOT j b n φ
 rw[←coords] at dc
 have raw:j.mapMatrix (D.transpose*traceMatrix (Polynomial k) n*D)=traceMatrix k (b.baseChange k):=
  trace ▸ bc
 exact mOp.mPD (b.baseChange k) (n.baseChange k) p small
  (Algebra.TensorProduct.map (AlgHom.id k k) φ) x D (traceMatrix (Polynomial k) n) dn nn dc nc raw
  a6O spec gen inj (trace ▸ point) (trace ▸ acs)
end
end fAU.fDk
end Merged_R6960CollisionMarkedIndexSpecialization
end Merged_R6960CollisionMarkedIndexSpecialization
end ZMerged_R6960CollisionMarkedIndexSpecialization
section ZMerged_R6960CollisionMarkedAxisField
section Merged_R6960CollisionMarkedCommonAxis
section Merged_R6960CollisionMarkedAxisGeneric
section Merged_R6960CollisionTameWeights
set_option maxRecDepth 17000
set_option maxHeartbeats 4200000
set_option backward.isDefEq.respectTransparency.types false
namespace fAU.lBX
noncomputable section
open Polynomial UniqueFactorizationMonoid
open scoped Polynomial BigOperators
variable{k:Type} [Field k][DecidableEq k]
def mOJ(δ:(Polynomial (Polynomial k))):Finset ((Polynomial (Polynomial k))):=(normalizedFactors δ).toFinset
def mOL(δ:(Polynomial (Polynomial k)))(i:mOJ δ):ℕ:=(normalizedFactors δ).count (i:(Polynomial (Polynomial k)))
def mOK(δ:(Polynomial (Polynomial k))):(Polynomial (Polynomial k)):= ∏i:mOJ δ,(i:(Polynomial (Polynomial k)))
theorem mON(δ:(Polynomial (Polynomial k)))(i:mOJ δ):0<mOL δ i:=
 Multiset.count_pos.mpr (Multiset.mem_toFinset.mp i.property)
theorem mOI(δ:(Polynomial (Polynomial k)))(i:mOJ δ):Prime (i:(Polynomial (Polynomial k))):=
 prime_of_normalized_factor _ (Multiset.mem_toFinset.mp i.property)
theorem mOP(δ:(Polynomial (Polynomial k)))(nz:δ≠0):
  Associated (∏i:mOJ δ,(i:(Polynomial (Polynomial k)))^mOL δ i) δ:=by
 unfold mOL
 rw[Finset.prod_coe_sort (mOJ δ) (fun p:(Polynomial (Polynomial k))=>p^(normalizedFactors δ).count p)]
 change Associated (∏p∈(normalizedFactors δ).toFinset,p^(normalizedFactors δ).count p) δ
 rw[←Finset.prod_multiset_count]
 exact prod_normalizedFactors nz
theorem mOO(δ:(Polynomial (Polynomial k)))(nz:δ≠0):
  (∑i:mOJ δ,mOL δ i*(i:(Polynomial (Polynomial k))).natDegree)=δ.natDegree ∧
  (∑i:mOJ δ,mOL δ i*fDl.height (i:(Polynomial (Polynomial k))))=
   fDl.height δ:=by
 have factor:=mOP δ nz
 constructor
 · have eq:=natDegree_eq_of_degree_eq (degree_eq_degree_of_associated factor)
   rw[natDegree_prod _ _ (fun i _=>pow_ne_zero _ (mOI δ i).ne_zero)] at eq
   simpa only[natDegree_pow] using eq
 · have eq:=factor.map Bivariate.swap.toRingHom
   have swap:Bivariate.swap (∏i:mOJ δ,(i:(Polynomial (Polynomial k)))^mOL δ i)=
     ∏i:mOJ δ,(Bivariate.swap (i:(Polynomial (Polynomial k))))^mOL δ i:=by
    rw[map_prod]
    simp only[map_pow]
   change Associated (Bivariate.swap (∏i:mOJ δ,(i:(Polynomial (Polynomial k)))^mOL δ i))
    (Bivariate.swap δ) at eq
   rw[swap] at eq
   have deg:=natDegree_eq_of_degree_eq (degree_eq_degree_of_associated eq)
   rw[natDegree_prod _ _ (fun i _=>pow_ne_zero _
    ((map_ne_zero_iff _ Bivariate.swap.injective).mpr (mOI δ i).ne_zero))] at deg
   simpa only[natDegree_pow,fDl.height] using deg
theorem mOM[IsAlgClosed k]
  (δ:(Polynomial (Polynomial k)))(nz:δ≠0)
  (sep:((mOK δ).map (algebraMap (Polynomial k) (FractionRing (Polynomial k)))).Separable)
  (T:Finset k)(good:∀z∈T,(mOK δ).map (evalRingHom z)≠0)
  (idx:k→(Polynomial k))(supported:∀z∈T,∀x∈(idx z).roots,
   2≤((mOK δ).map (evalRingHom z)).rootMultiplicity x)
  (ddW:∀z∈T,idx z^2∣δ.map (evalRingHom z))
  {s t:ℕ}(xcap:δ.natDegree≤2*s)(zcap:fDl.height δ≤2*t):
  (∑z∈T,(idx z).natDegree)≤8*s*t:=by
 let f:mOJ δ→(Polynomial (Polynomial k)):=Subtype.val
 have weights:=mOO δ nz
 refine mOm.mO1 f (mOL δ) (mON δ) (mOK δ) rfl
  sep T good idx supported ?_ (weights.1 ▸ xcap) (weights.2 ▸ zcap)
 intro z hz
 have factor:=(mOP δ nz).map (Polynomial.mapRingHom (evalRingHom z))
 change Associated ((∏i:mOJ δ,f i^mOL δ i).map (evalRingHom z))
  (δ.map (evalRingHom z)) at factor
 have dp:idx z^2∣(∏i:mOJ δ,f i^mOL δ i).map (evalRingHom z):=
  (ddW z hz).trans factor.dvd'
 simpa only[Polynomial.map_prod,Polynomial.map_pow] using dp
end
end fAU.lBX
end Merged_R6960CollisionTameWeights
section Merged_R6960CollisionTameTransverse
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency.types false
namespace fAU.lBX
noncomputable section
open Polynomial UniqueFactorizationMonoid Finset
open scoped Polynomial BigOperators
open fAU.mOm (mPp)
variable{k:Type} [Field k][DecidableEq k]
private theorem mPE{I:Type*} [Fintype I][DecidableEq I]
  (f:I→ℕ)(sum: ∑i,f i=1):
  ∃i,f i=1∧ ∀j≠i,f j=0:=by
 classical
 have pos:∃i,0<f i:=by
  by_contra! all
  have gone (i:I):f i=0:=by have q:=all i;omega
  simp only[gone,Finset.sum_const_zero,zero_ne_one] at sum
 obtain⟨i,hi⟩:=pos
 have le:f i≤1:=sum ▸ Finset.single_le_sum (f:=f) (fun _ _=>Nat.zero_le _) (Finset.mem_univ i)
 have eq:f i=1:=by omega
 have rem:=Finset.sum_erase_add Finset.univ f (Finset.mem_univ i)
 rw[sum,eq] at rem
 refine⟨i,eq,fun j ji=>?_⟩
 have mem:j∈(Finset.univ:Finset I).erase i:=Finset.mem_erase.mpr ⟨ji,Finset.mem_univ _⟩
 have jel:=Finset.single_le_sum (f:=f) (fun _ _=>Nat.zero_le _) mem
 omega
theorem mPw(δ:(Polynomial (Polynomial k)))(nz:δ≠0)(z x:k)
  (good:(mOK δ).map (evalRingHom z)≠0)
  (simple:((mOK δ).map (evalRingHom z)).rootMultiplicity x=1):
  ∃i:mOJ δ,(((i:(Polynomial (Polynomial k))).map (evalRingHom z)).rootMultiplicity x=1) ∧
   (δ.map (evalRingHom z)).rootMultiplicity x=mOL δ i ∧
   emultiplicity (i:(Polynomial (Polynomial k))) δ=(mOL δ i:ℕ∞):=by
 classical
 let f (i:mOJ δ):=(i:(Polynomial (Polynomial k))).map (evalRingHom z)
 let m (i:mOJ δ):=(f i).rootMultiplicity x
 have gn:(∏i,f i)≠0:=by
  simpa only[mOK,Polynomial.map_prod,f] using good
 have fn (i:mOJ δ):f i≠0:=prod_ne_zero_iff.mp gn _ (Finset.mem_univ _)
 have eq:(∑i,m i)=1:=by
  have h:=fAU.mOm.mPp f (fun _=>1) Finset.univ (fun i _=>fn i) x
  simp only[pow_one,one_mul] at h
  exact h.symm.trans (by simpa only[mOK,Polynomial.map_prod,f] using simple)
 obtain⟨i,hi,other⟩:=mPE m eq
 let W:= ∏j:mOJ δ,(f j)^mOL δ j
 have wn:W≠0:=prod_ne_zero_iff.mpr fun i _=>pow_ne_zero _ (fn i)
 have assoc:Associated W (δ.map (evalRingHom z)):=by
  have h:=(mOP δ nz).map (mapRingHom (evalRingHom z))
  simpa only[coe_mapRingHom,Polynomial.map_prod,Polynomial.map_pow,f,W] using h
 have δn:δ.map (evalRingHom z)≠0:=by
  intro zero
  exact wn (zero_dvd_iff.mp (zero ▸ assoc.dvd'))
 have mult_eq:(δ.map (evalRingHom z)).rootMultiplicity x=W.rootMultiplicity x:=by
  apply le_antisymm
  · exact(le_rootMultiplicity_iff wn).mpr (((δ.map (evalRingHom z)).pow_rootMultiplicity_dvd x).trans assoc.dvd')
  · exact(le_rootMultiplicity_iff δn).mpr ((W.pow_rootMultiplicity_dvd x).trans assoc.dvd)
 refine⟨i,hi,?_,?_⟩
 · rw[mult_eq,show W=∏j,(f j)^mOL δ j from rfl,
    fAU.mOm.mPp _ _ _ (fun j _=>fn j)]
   change (∑j,mOL δ j*m j)=mOL δ i
   rw[Finset.sum_eq_single i,hi,mul_one]
   · intro j _ ji
     rw[other j ji,mul_zero]
   · simp
 · have norm:normalize (i:(Polynomial (Polynomial k)))=(i:(Polynomial (Polynomial k))):=
    normalize_normalized_factor _ (Multiset.mem_toFinset.mp i.property)
   rw[emultiplicity_eq_count_normalizedFactors (mOI δ i).irreducible nz,norm]
   rfl
end
end fAU.lBX
end Merged_R6960CollisionTameTransverse
section Merged_R6960CollisionTameMarkedCorank
set_option maxRecDepth 18000
set_option maxHeartbeats 1750000
set_option backward.isDefEq.respectTransparency.types false
namespace fAU.lBX
noncomputable section
open Polynomial Module Matrix fA0
open scoped Polynomial Matrix BigOperators
variable{k E:Type} [Field k][DecidableEq k][Field E][Algebra (Plane k) E]
 [Algebra (FractionRing (Plane k)) E][IsScalarTower (Plane k) (FractionRing (Plane k)) E]
 [FiniteDimensional (FractionRing (Plane k)) E][Algebra.IsSeparable (FractionRing (Plane k)) E]
theorem mPx(δ:Plane k)(nz:δ≠0)
  (principal:lDh (A:=Plane k) (E:=E) (FractionRing (Plane k))=Ideal.span {δ})
  (z x:k)(good:(mOK (Bivariate.swap δ)).map (evalRingHom z)≠0)
  (simple:((mOK (Bivariate.swap δ)).map (evalRingHom z)).rootMultiplicity x=1)
  (p:ℕ)[CharP k p](small:finrank (FractionRing (Plane k)) E<p)
  (u:Fin (finrank (FractionRing (Plane k)) E)→Order k E)
  (f:(Fin (finrank (FractionRing (Plane k)) E)→Plane k)→ₗ[Plane k]Order k E)
  (sum:∀t,f t=∑i,t i•u i)(inj:Function.Injective f)
  (g:Plane k)(one:g.eval (C z)=1)(clear:∀w:Order k E,∃t,f t=g•w):
  let T:=lD5 (lCT (A:=Plane k) (E:=E) (FractionRing (Plane k))) u
  ∃(q:Plane k) (qp:Prime q),let P:=Ideal.span {q};
   letI:P.IsPrime:=(Ideal.span_singleton_prime qp.ne_zero).mpr qp;
   (q.eval (C z)).eval x=0 ∧
   ((T.det).eval (C z)).rootMultiplicity x=
    finrank (FractionRing (Plane k)) E-((T.map (Ideal.Quotient.mk P)).map (lB9 P)).rank:=by
 classical
 let A:=Plane k
 let F:=FractionRing A
 let n:=finrank F E
 let tr:=lCT (A:=A) (E:=E) F
 let T:=lD5 tr u
 let fBz:=evalRingHom (C z)
 have swappnz:Bivariate.swap δ≠0:=(map_ne_zero_iff _ Bivariate.swap.injective).mpr nz
 obtain⟨i,qorder,δorder,exponent⟩:=mPw (Bivariate.swap δ) swappnz z x good simple
 let q:A:=Bivariate.swap (i:Plane k)
 have qp:Prime q:=(MulEquiv.prime_iff Bivariate.swap.toMulEquiv).mpr (mOI (Bivariate.swap δ) i)
 let P:=Ideal.span {q}
 let:P.IsPrime:=(Ideal.span_singleton_prime qp.ne_zero).mpr qp
 have qroot:(q.eval (C z)).eval x=0:=by
  change IsRoot (q.eval (C z)) x
  apply(rootMultiplicity_pos'.mp ?_).2
  rw[show q.eval (C z)=(i:Plane k).map (evalRingHom z) from fA2.fDs _ _,qorder]
  decide
 have qout:g∉P:=by
  intro hgp
  have qdvd:q∣g:=Ideal.mem_span_singleton.mp hgp
  obtain⟨a,eq⟩:=map_dvd (evalRingHom x) (map_dvd fBz qdvd)
  change (g.eval (C z)).eval x=((q.eval (C z)).eval x)*a at eq
  rw[one,eval_one,qroot,zero_mul] at eq
  exact one_ne_zero eq
 have core:=lCd P q qp.irreducible rfl p small u f sum inj g qout clear
 have Dmem:T.det∈lDh (A:=A) (E:=E) F:=lCL tr u
 have δmem:δ∈lDh (A:=A) (E:=E) F:=by
  rw[principal];exact Ideal.subset_span (Set.mem_singleton δ)
 have trace_divides:T.det∣g^(2*n)*δ:=by
  have h:=lCK tr u g (fun w=>by
   obtain⟨v,hv⟩:=clear w
   exact⟨v,(sum v).symm.trans hv⟩) δ δmem
  simpa only[Fintype.card_fin] using h
 have δ_divides:δ∣T.det:=Ideal.mem_span_singleton.mp (principal ▸ Dmem)
 have g0:emultiplicity q g=0:=emultiplicity_eq_zero.mpr fun hv=>qout (Ideal.mem_span_singleton.mpr hv)
 have order_eq:emultiplicity q T.det=emultiplicity q δ:=by
  apply le_antisymm _ (emultiplicity_le_emultiplicity_of_dvd_right δ_divides)
  have h:=emultiplicity_le_emultiplicity_of_dvd_right (a:=q) trace_divides
  rw[emultiplicity_mul qp,emultiplicity_pow qp,g0,mul_zero,zero_add] at h
  exact h
 have sameExponent:emultiplicity q δ=(mOL (Bivariate.swap δ) i:ℕ∞):=calc
  _=emultiplicity q (Bivariate.swap (Bivariate.swap δ)):=
   congrArg (emultiplicity q) (Bivariate.swap_swap_apply δ).symm
  _=emultiplicity (i:Plane k) (Bivariate.swap δ):=emultiplicity_map_eq Bivariate.swap
  _=_:=exponent
 have idxEq:((mOL (Bivariate.swap δ) i):ℕ∞)=
   ((n-((T.map (Ideal.Quotient.mk P)).map (lB9 P)).rank:ℕ):ℕ∞):=
  sameExponent.symm.trans (order_eq.symm.trans core)
 have δeval:δ.eval (C z)=(Bivariate.swap δ).map (evalRingHom z):=by
  simpa only[Bivariate.swap_swap_apply] using fA2.fDs (Bivariate.swap δ) z
 have δpositive:0<(δ.eval (C z)).rootMultiplicity x:=by
  rw[δeval,δorder]
  exact mON _ _
 have δnonzero:=(rootMultiplicity_pos'.mp δpositive).1
 have eval_dvd:fBz T.det∣fBz δ:=by
  have d:=map_dvd fBz trace_divides
  rw[map_mul,map_pow,show fBz g=1 from one,one_pow,one_mul] at d
  exact d
 have eval_dvd':fBz δ∣fBz T.det:=map_dvd fBz δ_divides
 have tn:fBz T.det≠0:=fun zero=>δnonzero (zero_dvd_iff.mp (zero ▸ eval_dvd))
 have eq:(fBz T.det).rootMultiplicity x=(fBz δ).rootMultiplicity x:=
  le_antisymm ((le_rootMultiplicity_iff δnonzero).mpr ((fBz T.det).pow_rootMultiplicity_dvd x |>.trans eval_dvd))
   ((le_rootMultiplicity_iff tn).mpr ((fBz δ).pow_rootMultiplicity_dvd x |>.trans eval_dvd'))
 refine⟨q,qp,qroot,?_⟩
 change (fBz T.det).rootMultiplicity x=n-((T.map (Ideal.Quotient.mk P)).map (lB9 P)).rank
 rw[eq]
 change (δ.eval (C z)).rootMultiplicity x=_
 rw[δeval,δorder]
 exact ENat.natCast_inj.mp idxEq
end
end fAU.lBX
end Merged_R6960CollisionTameMarkedCorank
section Merged_R6960CollisionTameMarkedSupport
set_option maxRecDepth 17000
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency.types false
namespace fAU.lBX
noncomputable section
open Polynomial Module Matrix fA0
open scoped Polynomial Matrix BigOperators
variable{k E:Type} [Field k][DecidableEq k][Field E][Algebra (Plane k) E]
 [Algebra (FractionRing (Plane k)) E][IsScalarTower (Plane k) (FractionRing (Plane k)) E]
 [FiniteDimensional (FractionRing (Plane k)) E][Algebra.IsSeparable (FractionRing (Plane k)) E]
theorem mPC(δ:Plane k)(nz:δ≠0)
  (principal:lDh (A:=Plane k) (E:=E) (FractionRing (Plane k))=Ideal.span {δ})
  (z x:k)(good:(mOK (Bivariate.swap δ)).map (evalRingHom z)≠0)
  (simple:((mOK (Bivariate.swap δ)).map (evalRingHom z)).rootMultiplicity x=1)
  (p:ℕ)[CharP k p](small:finrank (FractionRing (Plane k)) E<p)
  (u:Fin (finrank (FractionRing (Plane k)) E)→Order k E)
  (f:(Fin (finrank (FractionRing (Plane k)) E)→Plane k)→ₗ[Plane k]Order k E)
  (sum:∀t,f t=∑i,t i•u i)(inj:Function.Injective f)
  (g:Plane k)(one:g.eval (C z)=1)(clear:∀w:Order k E,∃t,f t=g•w)
  (T:Matrix (Fin (finrank (FractionRing (Plane k)) E)) (Fin (finrank (FractionRing (Plane k)) E)) (Plane k))
  (coefficients:T=lD5 (lCT (A:=Plane k) (E:=E) (FractionRing (Plane k))) u):
  ∃(q:Plane k) (qp:Prime q),let P:=Ideal.span {q};
   letI:P.IsPrime:=(Ideal.span_singleton_prime qp.ne_zero).mpr qp;
   ∃point:Plane k ⧸ P→+*k,
    ((T.map (Ideal.Quotient.mk P)).map point)=(evalRingHom x).mapMatrix (T.map (evalRingHom (C z))) ∧
    ((T.map (evalRingHom (C z))).det).rootMultiplicity x≤
     finrank (FractionRing (Plane k)) E-((T.map (Ideal.Quotient.mk P)).map (lB9 P)).rank:=by
 classical
 let R:=Plane k
 let F:=FractionRing R
 have source:∃(q:R) (qp:Prime q),let P:=Ideal.span {q};
   letI:P.IsPrime:=(Ideal.span_singleton_prime qp.ne_zero).mpr qp;
   (q.eval (C z)).eval x=0 ∧
   (T.det.eval (C z)).rootMultiplicity x=finrank F E-((T.map (Ideal.Quotient.mk P)).map (lB9 P)).rank:=by
  rw[coefficients]
  exact mPx (E:=E) δ nz principal z x good simple p small u f sum inj g one clear
 obtain⟨q,qp,qroot,order⟩:=source
 let P:=Ideal.span {q}
 let:P.IsPrime:=(Ideal.span_singleton_prime qp.ne_zero).mpr qp
 let fpoint:R→+*k:=(evalRingHom x).comp (evalRingHom (C z))
 let point:R ⧸ P→+*k:=Ideal.Quotient.lift P fpoint (fun h hh=>by
  obtain⟨v,rfl⟩:=Ideal.mem_span_singleton.mp hh
  rw[map_mul,show fpoint q=0 from qroot,zero_mul])
 refine⟨q,qp,point,?_,?_⟩
 · apply Matrix.ext
   intro i j
   change point (Ideal.Quotient.mk P (T i j))=fpoint (T i j)
   exact Ideal.Quotient.lift_mk _ _ _
 · have detMap:(T.map (evalRingHom (C z))).det=T.det.eval (C z):=
    ((evalRingHom (C z)).map_det T).symm
   rw[detMap]
   exact le_of_eq order
end
end fAU.lBX
end Merged_R6960CollisionTameMarkedSupport
section Merged_R6960CollisionMarkedIndexSupport
set_option maxRecDepth 18000
set_option maxHeartbeats 6500000
set_option backward.isDefEq.respectTransparency.types false
namespace fAU.fDk
noncomputable section
open Algebra Polynomial Module Matrix fA0 lBX
open scoped Polynomial Matrix TensorProduct fAU.fDk
variable{k E:Type} [Field k][Field E][Algebra (Plane k) E]
 [Algebra (FractionRing (Plane k)) E][IsScalarTower (Plane k) (FractionRing (Plane k)) E]
 [FiniteDimensional (FractionRing (Plane k)) E][Algebra.IsSeparable (FractionRing (Plane k)) E]
local instance mPA (z:k):CommRing (Fiber E z):=
 @Ideal.Quotient.commRing (↥(Order k E)) ((Order k E).toCommRing) (fDX E z)
abbrev mOn(z:k):=(FractionRing (Polynomial k)) ⊗[(Polynomial k)] Fiber E z
theorem mOX(p:ℕ)[CharP k p][CharP (FractionRing (Polynomial k)) p]
  (small:finrank (FractionRing (Plane k)) E<p)
  (z:k)[IsReduced (mOn (E:=E) z)]
  (δ:Plane k)(nz:δ≠0)
  (principal:lDh (A:=Plane k) (E:=E) (FractionRing (Plane k))=Ideal.span {δ})
  [DecidableEq k]:
  (mOK (Bivariate.swap δ)).map (evalRingHom z)≠0 ∧
  ∃d:(Polynomial k),d≠0∧d^2∣δ.eval (C z) ∧
   (∀x∈d.roots,2≤((mOK (Bivariate.swap δ)).map (evalRingHom z)).rootMultiplicity x) ∧
   ∀v:mOn (E:=E) z,IsIntegral (Polynomial k) v →
    ∃u:Fiber E z,(1 ⊗ₜ[(Polynomial k)] u:mOn (E:=E) z)=algebraMap (Polynomial k) (mOn (E:=E) z) d*v:=by
 classical
 let A:=Plane k
 let R:=(Polynomial k)
 let K:=FractionRing R
 let F:=FractionRing A
 let V:=mOn (E:=E) z
 let I:=Fin (finrank (FractionRing (Plane k)) E)
 let:CommRing (integralClosure R V):=
  @Subalgebra.toCommRing R V _ _ (inferInstance:Algebra R V) (integralClosure R V)
 let:Algebra R (integralClosure R V):=(integralClosure R V).algebra'
 let j:=evalRingHom (C z)
 obtain⟨b,bf,u,g,red,gen,one,patch⟩:=lDM (E:=E) z
 let bk:Basis I K V:=b.baseChange K
 let:FiniteDimensional K V:=Module.Finite.of_basis bk
 have smallV:finrank K V<p:=by
  rw[finrank_eq_card_basis bk,Fintype.card_fin]
  exact small
 let φ:Fiber E z→ₐ[R]V:=Algebra.TensorProduct.includeRight
 obtain⟨n,D,dn,nn,⟨lift,lift_apply,coords⟩,trace,aNM⟩:=
  mPs (A:=R) (K:=K) p smallV φ b bk (b.baseChange_apply K)
 let tr:=lCT (A:=A) (E:=E) F
 let T:=lD5 tr u
 have reduce:T.map j=traceMatrix R b:=lCN z b bf u g red gen one patch
 have det_red:j T.det=(traceMatrix R b).det:=
  (RingHom.map_det j T).trans (congrArg Matrix.det reduce)
 have δmem:δ∈lDh (A:=A) (E:=E) F:=by
  rw[principal]
  exact Ideal.subset_span (Set.mem_singleton δ)
 have asp:T.det∣g^(2*Fintype.card I)*δ:=lCK tr u g patch δ δmem
 have trace_div:(traceMatrix R b).det∣j δ:=by
  have h:=map_dvd j asp
  rw[map_mul,map_pow,show j g=1 from one,one_pow,one_mul,det_red] at h
  exact h
 have square:D.det^2∣δ.eval (C z):=
  (trace ▸ mOm.mO3 (traceMatrix R n) D).trans trace_div
 let f:(I→A)→ₗ[A]Order k E:= ∑i,(LinearMap.proj i).smulRight (u i)
 have sum (t:I→A):f t=∑i,t i•u i:=by
  simp only[f,LinearMap.sum_apply,LinearMap.smulRight_apply,LinearMap.proj_apply]
  apply Finset.sum_congr (by ext i;simp)
  intro i _
  rfl
 have inj:Function.Injective f:=by
  apply(injective_iff_map_eq_zero f).mpr
  intro t ht
  have h:(Order k E).val (f t)=(Order k E).val 0:=
   congrArg (Order k E).val ht
  rw[sum,map_sum,map_zero] at h
  have hh:(∑i,algebraMap A F (t i)•bf i)=0:=by
   have kcB:(∑i,algebraMap A F (t i)•bf i)=∑i,((t i•u i:Order k E):E):=by
    apply Finset.sum_congr rfl
    intro i _
    rw[gen,Subalgebra.coe_smul,IsScalarTower.algebraMap_smul]
   rw[kcB]
   exact h
  funext i
  apply IsFractionRing.injective A F
  have ki:=congrArg (fun a:E=>bf.repr a i) hh
  rw[bf.repr_sum_self,map_zero,Finsupp.zero_apply] at ki
  exact ki.trans (map_zero _).symm
 have clear (x:Order k E):∃t,f t=g•x:=by
  obtain⟨t,ht⟩:=patch x
  exact⟨t,(sum t).trans ht⟩
 have actual_trace_nonzero:(traceMatrix R b).det≠0:=by
  rw[trace,det_mul,det_mul,det_transpose]
  exact mul_ne_zero (mul_ne_zero dn nn) dn
 have δ_div_T:δ∣T.det:=Ideal.mem_span_singleton.mp
  (principal ▸ lCL tr u)
 have δ_div_trace:j δ∣(traceMatrix R b).det:=det_red ▸ map_dvd j δ_div_T
 have nzδz:j δ≠0:=fun h=>actual_trace_nonzero (zero_dvd_iff.mp (h ▸ δ_div_trace))
 have good:(mOK (Bivariate.swap δ)).map (evalRingHom z)≠0:=by
  let δs:=Bivariate.swap δ
  let jz:Plane k→+*(Polynomial k):=Polynomial.mapRingHom (evalRingHom z)
  have nzs:δs≠0:=(map_ne_zero_iff Bivariate.swap.toRingHom Bivariate.swap.injective).mpr nz
  have compare:=(mOP δs nzs).map jz
  intro zero
  change jz (∏i:mOJ δs,(i:Plane k))=0 at zero
  rw[map_prod,Finset.prod_eq_zero_iff] at zero
  obtain⟨i,hi,iz⟩:=zero
  have wzero:jz (∏l:mOJ δs,(l:Plane k)^mOL δs l)=0:=by
   rw[map_prod]
   apply Finset.prod_eq_zero hi
   rw[map_pow,iz,zero_pow (mON δs i).ne']
  have bad:jz δs=0:=zero_dvd_iff.mp (wzero ▸ compare.dvd)
  apply nzδz
  change δ.eval (C z)=0
  change δs.map (evalRingHom z)=0 at bad
  rw[←fA2.fDs,Bivariate.swap_swap_apply] at bad
  exact bad
 have not_simple (x:k)
   (simple:((mOK (Bivariate.swap δ)).map (evalRingHom z)).rootMultiplicity x=1):
   D.det.eval x≠0:=by
  obtain⟨q,qp,v,agree,bound⟩:=mPC δ nz principal z x good simple
   p small u f sum inj g one clear T rfl
  let P:=Ideal.span {q}
  let:P.IsPrime:=(Ideal.span_singleton_prime qp.ne_zero).mpr qp
  rw[reduce] at agree bound
  have card:Fintype.card I=finrank F E:=Fintype.card_fin _
  have little:Fintype.card I<p:=card.symm ▸ small
  let a6O:Matrix I I (A ⧸ P):=T.map (Ideal.Quotient.mk P)
  have hb:(traceMatrix R b).det.rootMultiplicity x≤Fintype.card I-(a6O.map (lB9 P)).rank:=by
   rw[card]
   exact bound
  let residual:A ⧸ P→+*IsLocalRing.ResidueField (Localization.AtPrime P):=lB9 P
  have rg:Function.Injective residual:=lCa P
  have pt:a6O.map v=(traceMatrix R b).map (evalRingHom x):=agree
  refine mOU (k:=k) (B0:=Fiber E z) (N0:=integralClosure R V)
   (J:=I) (A:=A ⧸ P) (F:=IsLocalRing.ResidueField (Localization.AtPrime P))
   b n lift D coords dn nn trace p little x a6O v residual rg ?_ ?_
  · exact pt
  · exact hb
 refine⟨good,D.det,dn,square,?_,aNM⟩
 intro x hx
 have droot:D.det.eval x=0:=(mem_roots dn).mp hx
 have δroot:(j δ).eval x=0:=by
  obtain⟨a,ha⟩:=square
  change j δ=D.det^2*a at ha
  rw[ha,eval_mul,eval_pow,droot,zero_pow (by decide),zero_mul]
 let δs:=Bivariate.swap δ
 have nzs:δs≠0:=(map_ne_zero_iff Bivariate.swap.toRingHom Bivariate.swap.injective).mpr nz
 let e:Plane k→+*k:=(evalRingHom x).comp (evalRingHom (C z))
 have wt:=(mOP δs nzs).map (e.comp Bivariate.swap.toRingHom)
 have zprod:(e.comp Bivariate.swap.toRingHom) (∏i:mOJ δs,(i:Plane k)^mOL δs i)=0:=by
  apply zero_dvd_iff.mp
  rw[show(e.comp Bivariate.swap.toRingHom) δs=0 by
   change e (Bivariate.swap (Bivariate.swap δ))=0
   rw[Bivariate.swap_swap_apply]
   exact δroot] at wt
  exact wt.dvd'
 rw[map_prod,Finset.prod_eq_zero_iff] at zprod
 obtain⟨i,_,iz⟩:=zprod
 have factor_zero:(e.comp Bivariate.swap.toRingHom) (i:Plane k)=0:=by
  by_contra nonzero
  exact pow_ne_zero _ nonzero ((map_pow _ _ _).symm.trans iz)
 have br:((mOK δs).map (evalRingHom z)).eval x=0:=by
  rw[mOK,Polynomial.map_prod,eval_prod]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  change (((i:Plane k).map (evalRingHom z)).eval x)=0
  rw[←fA2.fDs]
  exact factor_zero
 have pos:=(rootMultiplicity_pos'.mpr ⟨good,br⟩:
  0<((mOK δs).map (evalRingHom z)).rootMultiplicity x)
 have ne:((mOK δs).map (evalRingHom z)).rootMultiplicity x≠1:=
  fun h=>not_simple x h droot
 change 2≤((mOK δs).map (evalRingHom z)).rootMultiplicity x
 omega
end
end fAU.fDk
end Merged_R6960CollisionMarkedIndexSupport
section Merged_R6960CollisionMarkedAxisGeneric
set_option maxRecDepth 18000
set_option maxHeartbeats 4100000
set_option synthInstance.maxHeartbeats 95000
set_option backward.isDefEq.respectTransparency.types false
namespace fAU.fDk
noncomputable section
open a6C (L)
open fAW (fAK)
open fA0 fA7 fAR Polynomial Algebra
open scoped fAU.fDk fAU.fA7 Polynomial TensorProduct
open fAU.fAR (lCl)
private theorem mO7
  (t:Submonoid.powers (Polynomial.X:(Polynomial L))):
  IsUnit (algebraMap (Polynomial L) (FractionRing (Polynomial L)) (t:(Polynomial L))):=by
 obtain⟨n,nt⟩:=t.property
 apply IsUnit.mk0
 apply(map_ne_zero_iff _ (IsFractionRing.injective (Polynomial L) (FractionRing (Polynomial L)))).mpr
 rw[←nt]
 exact pow_ne_zero _ Polynomial.X_ne_zero
@[instance_reducible] def mO5 (b:Bool):Algebra (Laurent L) (FractionRing (Polynomial L)):=
 let:Algebra (Polynomial L) (Laurent L):=(fBi b).toRingHom.toAlgebra
 let:IsLocalization.Away (Polynomial.X:(Polynomial L)) (Laurent L):=fAU.fAR.lCl b
 (IsLocalization.lift (M:=Submonoid.powers (Polynomial.X:(Polynomial L)))
  (g:=algebraMap (Polynomial L) (FractionRing (Polynomial L))) mO7).toAlgebra
theorem mO6(b:Bool)(a:(Polynomial L)):
  let:Algebra (Laurent L) (FractionRing (Polynomial L)):=mO5 b
  algebraMap (Laurent L) (FractionRing (Polynomial L)) (fBi b a)=
   algebraMap (Polynomial L) (FractionRing (Polynomial L)) a:=by
 let:Algebra (Polynomial L) (Laurent L):=(fBi b).toRingHom.toAlgebra
 let:IsLocalization.Away (Polynomial.X:(Polynomial L)) (Laurent L):=fAU.fAR.lCl b
 change IsLocalization.lift (M:=Submonoid.powers (Polynomial.X:(Polynomial L))) mO7
  (algebraMap (Polynomial L) (Laurent L) a)=_
 exact IsLocalization.lift_eq _ _
@[instance_reducible] def mPd (b:Bool):Algebra (Polynomial L) (FractionRing (Laurent L)):=
 ((algebraMap (Laurent L) (FractionRing (Laurent L))).comp (fBi b).toRingHom).toAlgebra
def mOQ(b:Bool):
  let:Algebra (Polynomial L) (FractionRing (Laurent L)):=mPd b
  FractionRing (Polynomial L) ≃ₐ[(Polynomial L)] FractionRing (Laurent L):=by
 let R:=(Polynomial L)
 let Λ:=Laurent L
 let K:=FractionRing R
 let F:=FractionRing Λ
 let:Algebra R F:=mPd b
 let:Algebra R Λ:=(fBi b).toRingHom.toAlgebra
 let:Algebra Λ K:=mO5 b
 let:SMul R K:=(inferInstance:Algebra R K).toSMul
 let:IsScalarTower R Λ K:=IsScalarTower.of_algebraMap_eq fun r=>(mO6 b r).symm
 let:IsLocalization.Away (Polynomial.X:R) Λ:=fAU.fAR.lCl b
 let:IsFractionRing Λ K:=IsFractionRing.isFractionRing_of_isDomain_of_isLocalization
  (Submonoid.powers (Polynomial.X:R)) Λ K
 let e:=IsLocalization.algEquiv (nonZeroDivisors Λ) K F
 refine { e.toRingEquiv with commutes':=fun r=>?_ }
 change e (algebraMap R K r)=algebraMap R F r
 rw[←mO6 b r,e.commutes]
 rfl
variable{E:Type} [Field E][Algebra fAK E][FiniteDimensional fAK E]
local instance mOZ (z:L):CommRing (ajz E true z):=
 @Ideal.Quotient.commRing (Tor E) inferInstance (fBd E true z)
local instance mOY [Algebra (Plane L) E] (z:L):CommRing (Fiber E z):=
 @Ideal.Quotient.commRing (↥(Order L E)) ((Order L E).toCommRing) (fDX E z)
abbrev mOl(z:L):=(FractionRing (Laurent L))⊗[Laurent L] ajz E true z
def mOw(b:Bool)(z:L)(nz:z≠0):
  let:Algebra (Plane L) E:=mOz b
  let φ:Fiber E z→+*ajz E true z:=(mOq (E:=E) b z nz).val
  { e:mOn (E:=E) z ≃+* mOl (E:=E) z //
    (∀v:Fiber E z,e (1 ⊗ₜ[(Polynomial L)] v)=1 ⊗ₜ[Laurent L] φ v) ∧
    ∀r:FractionRing (Polynomial L),e (r ⊗ₜ[(Polynomial L)] 1)=mOQ b r ⊗ₜ[Laurent L] 1 }:=by
 let:Algebra (Plane L) E:=mOz b
 let R:=(Polynomial L)
 let Λ:=Laurent L
 let K:=FractionRing R
 let F:=FractionRing Λ
 let B:=Fiber E z
 let U:=ajz E true z
 let:Algebra R Λ:=(fBi b).toRingHom.toAlgebra
 let:Algebra R B:=fDk.fDt z
 let:Algebra R F:=mPd b
 let:Module R Λ:=(inferInstance:Algebra R Λ).toModule
 let:Module R B:=(inferInstance:Algebra R B).toModule
 let:Module R F:=(inferInstance:Algebra R F).toModule
 let:Module Λ F:=(inferInstance:Algebra Λ F).toModule
 let:SMul R Λ:=(inferInstance:Algebra R Λ).toSMul
 let:SMul Λ F:=(inferInstance:Algebra Λ F).toSMul
 let:SMul R F:=(inferInstance:Algebra R F).toSMul
 let:IsScalarTower R Λ F:=IsScalarTower.of_algebraMap_eq fun _=>rfl
 let:IsScalarTower R R F:=IsScalarTower.of_algebraMap_eq (R:=R) (S:=R) (A:=F) fun _=>by
  rw[Algebra.algebraMap_self,RingHom.id_apply]
 let φ:=(mOq (E:=E) b z nz).val
 let first:(K⊗[R] B) ≃ₐ[R] (F⊗[R] B):=
  Algebra.TensorProduct.congr (mOQ b) (AlgEquiv.refl (R:=R) (A₁:=B))
 let:CommRing (Λ⊗[R] B):=Algebra.TensorProduct.instCommRing (R:=R) (A:=Λ) (B:=B)
 let:Algebra Λ (Λ⊗[R] B):=
  Algebra.TensorProduct.leftAlgebra (R:=R) (S:=Λ) (A:=Λ) (B:=B)
 let:Module Λ (Λ⊗[R] B):=(inferInstance:Algebra Λ (Λ⊗[R] B)).toModule
 let middle:=(Algebra.TensorProduct.cancelBaseChange R Λ F F B).symm
 let fCk:=mOy (E:=E) b z nz
 let last:(F⊗[Λ] (Λ⊗[R] B))≃ₐ[F](F⊗[Λ] U):=
  Algebra.TensorProduct.congr (AlgEquiv.refl (R:=F) (A₁:=F)) fCk.val
 have first_tmul (r:K) (v:B):first (r ⊗ₜ[R] v)=mOQ b r ⊗ₜ[R] v:=by
  dsimp only[first]
  rw[Algebra.TensorProduct.congr_apply,Algebra.TensorProduct.map_tmul]
  rfl
 refine⟨first.toRingEquiv.trans (middle.toRingEquiv.trans last.toRingEquiv),?_,?_⟩
 · intro v
   change last (middle (first (1 ⊗ₜ[R] v)))=_
   rw[first_tmul,map_one,Algebra.TensorProduct.cancelBaseChange_symm_tmul]
   change (1:F) ⊗ₜ[Λ] fCk.val (1 ⊗ₜ[R] v)=_
   rw[fCk.property]
 · intro r
   change last (middle (first (r ⊗ₜ[R] (1:B))))=_
   rw[first_tmul,Algebra.TensorProduct.cancelBaseChange_symm_tmul]
   change (mOQ b r) ⊗ₜ[Λ] fCk.val (1 ⊗ₜ[R] (1:B))=_
   rw[fCk.property,map_one]
end
end fAU.fDk
end Merged_R6960CollisionMarkedAxisGeneric
end Merged_R6960CollisionMarkedAxisGeneric
section Merged_R6960CollisionMarkedCommonAxis
section Merged_R6960CollisionMarkedAxisSection
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 18000
set_option maxHeartbeats 2100000
set_option backward.isDefEq.respectTransparency.types false
namespace fAU.fDk
noncomputable section
open a6C (L)
open fAW (fAK)
open fA7 fA6 fAN
open fD7 fDn
variable{E:Type} [Field E][Algebra fAK E]
local instance mPv (z:L):CommRing (ajz E true z):=
 @Ideal.Quotient.commRing (Tor E) inferInstance (fBd E true z)
def mOG(z:L):(ajz E true z)ˣ:=
 Units.map (Ideal.Quotient.mk (fBd E true z)).toMonoidHom (fCo E false)
theorem mOW(a:ℕ)(z:L)(v:ajz E true z)
  (finite:v∈fBj E true z false)
  (infinity:((↑(mOG (E:=E) z)⁻¹:ajz E true z)^a)*v∈fBj E true z true):
  fD5 (E:=E) a z v:=by
 intro b
 cases b
 · obtain⟨u,reg,val⟩:=finite
   refine⟨u,reg,?_⟩
   have eq:fEs E (reference true false)=1:=by
    apply Subtype.ext
    change algebraMap fAK E (localFrame (reference true false) false)=1
    rw[show localFrame (reference true false) false=1 from rfl,map_one]
   rw[eq,one_pow,one_mul]
   exact val
 · obtain⟨u,reg,val⟩:=infinity
   refine⟨u,reg,?_⟩
   have eq:fEs E (reference true true)=(fCo E false:Tor E):=rfl
   rw[eq]
   change Ideal.Quotient.mk (fBd E true z) (((fCo E false:Tor E)^a)*u)=v
   rw[map_mul,map_pow]
   have q:Ideal.Quotient.mk (fBd E true z) (fCo E false:Tor E)=
     (mOG (E:=E) z:ajz E true z):=rfl
   rw[q,show Ideal.Quotient.mk (fBd E true z) u=((↑(mOG (E:=E) z)⁻¹:ajz E true z)^a)*v from val,
    ←mul_assoc,←mul_pow,Units.mul_inv,one_pow,one_mul]
end
end fAU.fDk
end Merged_R6960CollisionMarkedAxisSection
section Merged_R6960CollisionMarkedCommonAxis
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 18000
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency.types false
namespace fAU.fDk
noncomputable section
open a6C (L)
open fAW (fAK)
open fA0 fA7 fAR Polynomial Algebra Module
open scoped fAU.fDk fAU.fA7 Polynomial TensorProduct
variable{E:Type} [Field E][Algebra fAK E]
local instance mOS (z:L):CommRing (ajz E true z):=
 @Ideal.Quotient.commRing (Tor E) inferInstance (fBd E true z)
local instance mOR [Algebra (Plane L) E] (z:L):CommRing (Fiber E z):=
 @Ideal.Quotient.commRing (↥(Order L E)) ((Order L E).toCommRing) (fDX E z)
def mOE(z:L):ajz E true z→+*mOl (E:=E) z:=
 (Algebra.TensorProduct.includeRight (R:=Laurent L) (A:=FractionRing (Laurent L))
  (B:=ajz E true z)).toRingHom
theorem mOF[FiniteDimensional fAK E][Algebra.IsSeparable fAK E]
  (z:L)(nz:z≠0):Function.Injective (mOE (E:=E) z):=by
 let U:=ajz E true z
 let B:=fBj E true z false
 let Λ:=Laurent L
 let F:=FractionRing Λ
 let:Module.Free (Polynomial L) B:=fBo E true z false
 let A:=Module.Free.chooseBasis (Polynomial L) B
 let b:=fC5 false A (fBR E true z false) (fBS E true z nz false)
 let bk:=b.baseChange F
 intro v w eq
 apply b.repr.injective
 apply Finsupp.ext
 intro i
 have h:=congrArg (fun a:F⊗[Λ] U=>bk.repr a i) eq
 change (b.baseChange F).repr ((1:F) ⊗ₜ[Λ] v) i=(b.baseChange F).repr ((1:F) ⊗ₜ[Λ] w) i at h
 rw[Basis.baseChange_repr_tmul,Basis.baseChange_repr_tmul,
  Algebra.smul_def,Algebra.smul_def,mul_one,mul_one] at h
 exact IsFractionRing.injective Λ F h
theorem mOH(b:Bool)(z:L)(h:(Polynomial L)):
  fB7 E true z b h=h.eval₂ (algebraMap L (ajz E true z))
   (if b then ↑(mOG (E:=E) z)⁻¹ else ↑(mOG (E:=E) z)):=by
 let U:=ajz E true z
 let π:Tor E→+*U:=Ideal.Quotient.mk (fBd E true z)
 let a:U:=if b then ↑(mOG (E:=E) z)⁻¹ else ↑(mOG (E:=E) z)
 let ev:=eval₂RingHom (algebraMap L U) a
 have identity:fB7 E true z b=ev:=by
  apply Polynomial.ringHom_ext
  · intro c
    change π (a6O E true b (C c))=ev (C c)
    rw[show a6O E true b (C c)=algebraMap L (Tor E) c from eval₂_C _ _,show ev (C c)=algebraMap L U c from eval₂_C _ _]
    rfl
  · rw[show ev Polynomial.X=a from eval₂_X _ _]
    change π (a6O E true b Polynomial.X)=a
    rw[show a6O E true b Polynomial.X=fCj E false b from eval₂_X _ _]
    cases b<;>rfl
 exact DFunLike.congr_fun identity h
theorem mOx[FiniteDimensional fAK E]
  (b:Bool)(z:L)(nz:z≠0)(h:(Polynomial L)):
  let:Algebra (Plane L) E:=mOz b
  let V:=mOn (E:=E) z
  let g:V≃+*mOl (E:=E) z:=(mOw (E:=E) b z nz).val
  g (algebraMap (Polynomial L) V h)=mOE (E:=E) z (fB7 E true z b h):=by
 let:Algebra (Plane L) E:=mOz b
 let B:=Fiber E z
 let V:=mOn (E:=E) z
 let g:=mOw (E:=E) b z nz
 let f:=mOq (E:=E) b z nz
 have j:algebraMap (Polynomial L) V h=(1 ⊗ₜ[(Polynomial L)] (algebraMap (Polynomial L) B h):V):=
  (Algebra.TensorProduct.includeRight (R:=(Polynomial L)) (A:=FractionRing (Polynomial L)) (B:=B)).commutes h |>.symm
 change g.val (algebraMap (Polynomial L) V h)=mOE (E:=E) z (fB7 E true z b h)
 rw[j,g.property.1]
 change mOE (E:=E) z (f.val (af4 E z h))=_
 rw[mOr]
end
end fAU.fDk
end Merged_R6960CollisionMarkedCommonAxis
end Merged_R6960CollisionMarkedCommonAxis
end Merged_R6960CollisionMarkedCommonAxis
section Merged_R6960CollisionMarkedAxisField
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 18000
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency.types false
namespace fAU.fDk
noncomputable section
open a6C (L)
open fAW (fAK)
open fA0 fAZ fA7 Module
open scoped fAU.fAY
def mPj(j b:Bool):FractionRing (Plane L) ≃+* fAK:=
 IsFractionRing.ringEquivOfRingEquiv (K:=FractionRing (Plane L)) (L:=fAK) (oriented j b)
theorem mPk(j b:Bool)(x:Plane L):
  mPj j b (algebraMap (Plane L) (FractionRing (Plane L)) x)=
   ((oriented j b x):fAK):=
 IsFractionRing.ringEquivOfRingEquiv_algebraMap _ _
variable{E:Type} [Field E][Algebra fAK E]
@[instance_reducible] def mPa (j b:Bool):Algebra (FractionRing (Plane L)) E:=
 ((algebraMap fAK E).comp (mPj j b).toRingHom).toAlgebra
theorem mPm(j b:Bool):
  let:Algebra (Plane L) E:=mPh j b
  let:Algebra (FractionRing (Plane L)) E:=mPa j b
  let:SMul (Plane L) (FractionRing (Plane L)):=
   (inferInstance:Algebra (Plane L) (FractionRing (Plane L))).toSMul
  IsScalarTower (Plane L) (FractionRing (Plane L)) E:=by
 let:Algebra (Plane L) E:=mPh j b
 let:Algebra (FractionRing (Plane L)) E:=mPa j b
 let:SMul (Plane L) (FractionRing (Plane L)):=
  (inferInstance:Algebra (Plane L) (FractionRing (Plane L))).toSMul
 dsimp only
 apply IsScalarTower.of_algebraMap_eq
 intro x
 change algebraMap fAK E ((oriented j b x):fAK)=
  algebraMap fAK E (mPj j b (algebraMap (Plane L) (FractionRing (Plane L)) x))
 rw[mPk]
def mPb{I:Type*}(j b:Bool)(v:Basis I fAK E):
  let:Algebra (FractionRing (Plane L)) E:=mPa j b
  {w:Basis I (FractionRing (Plane L)) E // ∀i,w i=v i}:=by
 let:Algebra (FractionRing (Plane L)) E:=mPa j b
 let e:=mPj j b
 have smul (r:fAK) (x:E):e.symm r•x=r•x:=by
  rw[Algebra.smul_def,Algebra.smul_def]
  change algebraMap fAK E (e (e.symm r))*x=algebraMap fAK E r*x
  rw[e.apply_symm_apply]
 exact⟨v.mapCoeffs e.symm smul,fun i=>v.mapCoeffs_apply e.symm smul i⟩
theorem mPc[Algebra.IsSeparable fAK E](j b:Bool):
  let:Algebra (FractionRing (Plane L)) E:=mPa j b
  Algebra.IsSeparable (FractionRing (Plane L)) E:=by
 let:Algebra (FractionRing (Plane L)) E:=mPa j b
 let e:=mPj j b
 apply Algebra.IsSeparable.of_equiv_equiv e.symm (RingEquiv.refl E)
 apply RingHom.ext
 intro r
 change algebraMap fAK E (e (e.symm r))=algebraMap fAK E r
 rw[e.apply_symm_apply]
@[instance_reducible] def mOt (b:Bool):Algebra (FractionRing (Plane L)) E:=
 mPa true b
theorem mOC(b:Bool):
  let:Algebra (Plane L) E:=mOz b
  let:Algebra (FractionRing (Plane L)) E:=mOt b
  let:SMul (Plane L) (FractionRing (Plane L)):=
   (inferInstance:Algebra (Plane L) (FractionRing (Plane L))).toSMul
  IsScalarTower (Plane L) (FractionRing (Plane L)) E:=
 mPm true b
abbrev mOu{I:Type*} (b:Bool) (v:Basis I fAK E):=
 mPb (E:=E) true b v
theorem mOv[Algebra.IsSeparable fAK E](b:Bool):
  let:Algebra (FractionRing (Plane L)) E:=mOt b
  Algebra.IsSeparable (FractionRing (Plane L)) E:=
 mPc true b
end
end fAU.fDk
end Merged_R6960CollisionMarkedAxisField
end ZMerged_R6960CollisionMarkedAxisField
end
