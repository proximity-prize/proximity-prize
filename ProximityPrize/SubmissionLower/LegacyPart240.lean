-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart238
import ProximityPrize.SubmissionLower.LegacyPart239
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
section
section Merged_R6960CollisionMarkedGenericMeasure
section Merged_R6960CollisionMarkedLineTrace
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 18000
set_option maxHeartbeats 3400000
set_option backward.isDefEq.respectTransparency.types false
namespace fAU.fDk
noncomputable section
open a6C (L)
open fAW (fAK)
open fA0 fA7 fA6 fAR lBX
open Polynomial Module Algebra Matrix
open scoped fAU.fDk fAU.fA7 Polynomial Matrix TensorProduct
open fAU.fA7 (fC9 fCH fDj)
open fAU.fA7 (fDe)
variable{E:Type} [Field E][Algebra fAK E][FiniteDimensional fAK E]
local instance mS1 (j:Bool) (z:L):CommRing (ajz E j z):=
 @Ideal.Quotient.commRing (Tor E) inferInstance (fBd E j z)
local instance mS2 [Algebra (Plane L) E] (z:L):CommRing (Fiber E z):=
 @Ideal.Quotient.commRing (↥(Order L E)) ((Order L E).toCommRing) (fDX E z)
abbrev mSh(j b:Bool) (z:L):Subring (ajz E j z):=
 (fC0 E j z b).toSubring
@[instance_reducible] def mSf (j b:Bool) (z:L) (_nz:z≠0):
  Algebra (Polynomial L) (mSh (E:=E) j b z):=
 fC2 E j z b
def mSi(j b:Bool)(z:L)(nz:z≠0):
  let:Algebra (Plane L) E:=mPh j b
  let:Algebra (Polynomial L) (mSh (E:=E) j b z):=mSf j b z nz
  Fiber E z ≃ₐ[(Polynomial L)] mSh (E:=E) j b z:=by
 let:Algebra (Plane L) E:=mPh j b
 let C:=mSh (E:=E) j b z
 let:Algebra (Polynomial L) C:=mSf j b z nz
 let d:=mO8 (E:=E) j b z nz
 let f:=d.val.codRestrict C fun x=>(d.property.2.2 _).mp ⟨x,rfl⟩
 let g:Fiber E z→ₐ[(Polynomial L)] C:={
  f with
  commutes':=fun p=>Subtype.ext (mO9 j b z nz p) }
 exact AlgEquiv.ofBijective g
  ⟨fun _ _ h=>d.property.1 (congrArg Subtype.val h),
   fun v=>by
    obtain⟨u,hu⟩:=(d.property.2.2 _).mpr v.property
    exact⟨u,Subtype.ext hu⟩⟩
def mSg(j b:Bool)(z:L)(nz:z≠0):
  let:Algebra (Polynomial L) (mSh (E:=E) j b z):=mSf j b z nz
  fBj E j z b ≃ₗ[(Polynomial L)] mSh (E:=E) j b z:=by
 let:Algebra (Polynomial L) (mSh (E:=E) j b z):=mSf j b z nz
 exact {
  toFun:=fun v=>⟨v.val,v.property⟩
  invFun:=fun v=>⟨v.val,v.property⟩
  left_inv:=fun _=>rfl
  right_inv:=fun _=>rfl
  map_add':=fun _ _=>rfl
  map_smul':=fun _ _=>rfl }
private theorem mS3{R S:Type*} [CommRing R][IsDomain R][CommRing S]
  [Algebra R S]{m n:ℕ}(a:Basis (Fin m) R S)(b:Basis (Fin n) R S):
  Associated (traceMatrix R a).det (traceMatrix R b).det:=by
 classical
 have eq:m=n:=by
  have am:=finrank_eq_card_basis a
  have bm:=finrank_eq_card_basis b
  simpa only[Fintype.card_fin] using am.symm.trans bm
 subst n
 apply Ideal.span_singleton_eq_span_singleton.mp
 have h:=(lCJ (traceForm R S) a).symm.trans (lCJ (traceForm R S) b)
 exact h
theorem mSO(j b:Bool)(z:L)(nz:z≠0){m:ℕ}
  (bf:Basis (Fin m) (Polynomial L) (fBj E j z b))(δ:Plane L)
  (principal:let:Algebra (Plane L) E:=mPh j b
   let:Algebra (FractionRing (Plane L)) E:=mPa j b
   let:SMul (Plane L) (FractionRing (Plane L)):=
    (inferInstance:Algebra (Plane L) (FractionRing (Plane L))).toSMul
   let:IsScalarTower (Plane L) (FractionRing (Plane L)) E:=mPm j b
   let:FiniteDimensional (FractionRing (Plane L)) E:=Module.Finite.of_basis
    (mPb (E:=E) j b (Module.finBasis fAK E)).val
   ∀[Algebra.IsSeparable (FractionRing (Plane L)) E],
    lDh (A:=Plane L) (E:=E) (FractionRing (Plane L))=Ideal.span {δ})
  [Algebra.IsSeparable fAK E]:
  let:Algebra (Polynomial L) (mSh (E:=E) j b z):=mSf j b z nz
  Associated (traceMatrix (Polynomial L) (bf.map (mSg j b z nz))).det (δ.eval (C z)):=by
 let:Algebra (Plane L) E:=mPh j b
 let:Algebra (FractionRing (Plane L)) E:=mPa j b
 let:SMul (Plane L) (FractionRing (Plane L)):=
  (inferInstance:Algebra (Plane L) (FractionRing (Plane L))).toSMul
 let:IsScalarTower (Plane L) (FractionRing (Plane L)) E:=mPm j b
 let:FiniteDimensional (FractionRing (Plane L)) E:=Module.Finite.of_basis
  (mPb (E:=E) j b (Module.finBasis fAK E)).val
 let:Algebra.IsSeparable (FractionRing (Plane L)) E:=mPc j b
 let:Algebra (Polynomial L) (mSh (E:=E) j b z):=mSf j b z nz
 let bf':=bf.map (mSg j b z nz)
 let g:=mSi (E:=E) j b z nz
 obtain⟨u,assoc⟩:=lCx (E:=E) δ principal z
 let v:=u.map g.toLinearEquiv
 have auP:traceMatrix (Polynomial L) u=traceMatrix (Polynomial L) v:=by
  have eq:=fDY (RingHom.id (Polynomial L)) u v g.toRingHom
   (fun a=>g.commutes a) (fun i=>(Basis.map_apply u g.toLinearEquiv i).symm)
  apply Matrix.ext
  intro i l
  exact congrFun (congrFun eq i) l
 change Associated (traceMatrix (Polynomial L) bf').det (δ.eval (C z))
 exact(mS3 bf' v).trans ((congrArg Matrix.det auP) ▸ assoc)
omit [FiniteDimensional fAK E] in
private theorem mS0(j b:Bool)(z:L)(nz:z≠0)
  [Algebra (Polynomial L) (mSh (E:=E) j b z)]
  (f:fAL (k:=L) b (mSh (E:=E) j b z) (ajz E j z))
  (value:∀u,f u=u.val):fAP b f:=by
 apply fBL b f (fun x y h=>Subtype.ext ((value x).symm.trans (h.trans (value y))))
 intro x
 let S:=Submonoid.powers (Polynomial.X:(Polynomial L))
 let:Module (Polynomial L) (ajz E j z):=Module.compHom _ (fBi (k:=L) b).toRingHom
 let g:=fBR E j z b
 let:IsLocalizedModule S g:=fBS E j z nz b
 obtain⟨⟨u,w⟩,eq⟩:=IsLocalizedModule.surj S g x
 obtain⟨n,hn⟩:=w.property
 refine⟨n,⟨u.val,u.property⟩,?_⟩
 change (fBi b (w:(Polynomial L)))•x=u.val at eq
 rw[←hn,map_pow] at eq
 exact eq.trans (value _).symm
omit [FiniteDimensional fAK E] in
theorem mSQ(j:Bool)(z:L)(nz:z≠0){m:ℕ}
  (bf:Basis (Fin m) (Polynomial L) (fBj E j z false))
  (bi:Basis (Fin m) (Polynomial L) (fBj E j z true)):
  let:Algebra (Polynomial L) (mSh (E:=E) j false z):=mSf j false z nz
  let:Algebra (Polynomial L) (mSh (E:=E) j true z):=mSf j true z nz
  let df:=(traceMatrix (Polynomial L) (bf.map (mSg j false z nz))).det
  let di:=(traceMatrix (Polynomial L) (bi.map (mSg j true z nz))).det
  LaurentPolynomial.invert di.toLaurent =
   (transition E j z nz bf bi).det^2*df.toLaurent:=by
 let df:=mSh (E:=E) j false z
 let di:=mSh (E:=E) j true z
 let:Algebra (Polynomial L) df:=mSf j false z nz
 let:Algebra (Polynomial L) di:=mSf j true z nz
 let e:=mSg (E:=E) j false z nz
 let r:=mSg (E:=E) j true z nz
 let af:=bf.map e
 let ai:=bi.map r
 let ff:fAL (k:=L) false df (ajz E j z):=
  (fBR E j z false).comp e.symm.toLinearMap
 let fi:fAL (k:=L) true di (ajz E j z):=
  (fBR E j z true).comp r.symm.toLinearMap
 have of (u:df):ff u=u.val:=rfl
 have oi (u:di):fi u=u.val:=rfl
 let lf:=mS0 j false z nz ff of
 let li:=mS0 j true z nz fi oi
 have cmpf:fC5 false af ff lf =
   fC5 false bf (fBR E j z false) (fBS E j z nz false):=by
  apply DFunLike.ext
  intro i
  rw[lC8,lC8]
  change (fBR E j z false) (e.symm (af i))=_
  rw[show af i=e (bf i) from Basis.map_apply bf e i,LinearEquiv.symm_apply_apply]
 have cmpi:fC5 true ai fi li =
   fC5 true bi (fBR E j z true) (fBS E j z nz true):=by
  apply DFunLike.ext
  intro i
  rw[lC8,lC8]
  change (fBR E j z true) (r.symm (ai i))=_
  rw[show ai i=r (bi i) from Basis.map_apply bi r i,LinearEquiv.symm_apply_apply]
 have trans:fCS af ai ff fi lf li=transition E j z nz bf bi:=by
  unfold transition fCS
  rw[cmpf,cmpi]
 have eq:=lCH af ai ff fi lf li df.subtype di.subtype of oi
 rw[trans] at eq
 exact eq
private theorem mS4{k U V:Type*} [Field k][CommRing U]
  [CommRing V][Algebra (Polynomial k) U][Algebra k V][IsReduced V][FiniteDimensional k V]
  {m:ℕ}(p:ℕ)[CharP k p](small:finrank k V<p)(x:k)
  (b:Basis (Fin m) (Polynomial k) U)(F:U→+*V)(onto:Function.Surjective F)
  (scalar:∀r:(Polynomial k),F (algebraMap (Polynomial k) U r)=algebraMap k V (r.eval x))
  (kernel:∀u:U,F u=0→algebraMap (Polynomial k) U (Polynomial.X-Polynomial.C x)∣u):
  (traceMatrix (Polynomial k) b).det≠0:=by
 classical
 let basis (i:Fin m):=F (b i)
 have gd1: ⊤≤Submodule.span k (Set.range basis):=by
  intro w _
  obtain⟨u,rfl⟩:=onto w
  rw[←b.sum_repr u,map_sum]
  apply Submodule.sum_mem
  intro i _
  rw[Algebra.smul_def,map_mul,scalar,←Algebra.smul_def]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)
 have lin:LinearIndependent k basis:=by
  apply Fintype.linearIndependent_iff.mpr
  intro w zero i
  let y:U:= ∑j,Polynomial.C (w j)•b j
  have hz:F y=0:=by
   unfold y
   rw[map_sum]
   apply Eq.trans _ zero
   apply Finset.sum_congr rfl
   intro l _
   rw[Algebra.smul_def,map_mul,scalar,←Algebra.smul_def]
   change (Polynomial.C (w l)).eval x•basis l=w l•basis l
   rw[eval_C]
  obtain⟨v,clear⟩:=kernel y hz
  have y_eq:y=(Polynomial.X-Polynomial.C x)•v:=by
   rwa[Algebra.smul_def]
  have repr:=congrArg (fun t:U=>b.repr t i) y_eq
  dsimp only[y] at repr
  rw[b.repr_sum_self,b.repr.map_smul,Finsupp.smul_apply,smul_eq_mul] at repr
  have ev:=congrArg (eval x) repr
  rw[eval_C,eval_mul,eval_sub,eval_X,eval_C,sub_self,zero_mul] at ev
  exact ev
 let bc:Basis (Fin m) k V:=Basis.mk lin gd1
 have a9j (i:Fin m):F (b i)=bc i:=by
  exact(congrFun (Basis.coe_mk lin gd1) i).symm
 let spec:=evalRingHom x
 have trace:(traceMatrix (Polynomial k) b).map spec=traceMatrix k bc:=
  fDY spec b bc F scalar a9j
 have nd:(traceForm k V).Nondegenerate:=by
  apply LinearMap.BilinForm.nondegenerate_iff_ker_eq_bot.mpr
  apply bot_unique
  intro v hv
  change v=0
  exact IsReduced.eq_zero _ ((fCw.fDZ p small v).mp hv)
 have mat:traceMatrix k bc=(traceForm k V).toMatrix bc:=by
  apply Matrix.ext
  intro i l
  rw[traceMatrix_apply,LinearMap.BilinForm.toMatrix_apply]
 intro zero
 apply(LinearMap.BilinForm.nondegenerate_iff_det_ne_zero bc).mp nd
 rw[←mat,←trace]
 change (spec.mapMatrix (traceMatrix (Polynomial k) b)).det=0
 rw[←RingHom.map_det,zero,map_zero]
section
attribute [local irreducible] Module.finrank
omit [FiniteDimensional fAK E] in
theorem mSP(j:Bool)(x z:L)(nx:x≠0)(nz:z≠0)
  [IsReduced (fAO E x z)][FiniteDimensional L (fAO E x z)]
  {m:ℕ}(p:ℕ)[CharP L p](small:finrank L (fAO E x z)<p)
  (bf:Basis (Fin m) (Polynomial L) (fBj E j (fCx j x z) false)):
  let:Algebra (Polynomial L) (mSh (E:=E) j false (fCx j x z)):=
   mSf j false (fCx j x z) (by cases j<;>assumption)
  (traceMatrix (Polynomial L) (bf.map (mSg j false (fCx j x z) (by cases j<;>assumption)))).det≠0:=by
 let c:=fCx j x z
 have nc:c≠0:=by cases j<;>assumption
 let V:=fAO E x z
 let U:=mSh (E:=E) j false c
 let:Algebra (Polynomial L) U:=mSf j false c nc
 let aeX:=mSg (E:=E) j false c nc
 let b:=bf.map aeX
 let F:U→+*V:=(fAU.fA7.fC9 E j x z).toRingHom.comp U.subtype
 have scalar (r:(Polynomial L)):F (algebraMap (Polynomial L) U r)=algebraMap L V (r.eval (fCx (!j) x z)):=
  fAU.fA7.fDe E j x z r
 have onto:Function.Surjective F:=by
  intro w
  obtain⟨u,hu⟩:=fDb E j x z nx nz w
  refine⟨aeX u,?_⟩
  change fAU.fA7.fC9 E j x z u.val=w
  rw[fAU.fA7.fCH]
  exact hu
 have kernel (u:U) (hu:F u=0):
   algebraMap (Polynomial L) U (Polynomial.X-Polynomial.C (fCx (!j) x z))∣u:=
  fAU.fA7.fDj E j x z nx nz u hu
 exact mS4 (k:=L) (U:=U) (V:=V) p small
  (fCx (!j) x z) b F onto scalar kernel
end
end
end fAU.fDk
end Merged_R6960CollisionMarkedLineTrace
section Merged_R6960CollisionMarkedMeasuredSum
set_option maxRecDepth 18000
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 95000
set_option backward.isDefEq.respectTransparency.types false
namespace fAU.fDk
noncomputable section
open a6C (L)
open fAW (fAK)
open fA0 fA7 fA6 fAR lBX
open Polynomial LaurentPolynomial Module Algebra Matrix Finset
open scoped fAU.fDk fAU.fA7 Polynomial Matrix
private theorem mSe{k:Type} [CommRing k](P:(Polynomial k))(n:ℕ):
  P.toLaurent.coeff (n:ℤ)=P.coeff n:=by
 rw[LaurentPolynomial.coeff_toLaurent]
 exact Finsupp.mapDomain_apply_of_injective Nat.castEmbedding.injective _ _
theorem mSv{k:Type} [Field k](A B:(Polynomial (Polynomial k)))(an:A≠0)
  (u:k)(un:u≠0)(m:ℤ)
  (glue:A.toLaurent=LaurentPolynomial.C (Polynomial.C u)*T m*invert B.toLaurent):
  fDl.height B≤fDl.height A:=by
 obtain⟨_,bd⟩:=mQ0 A B an u un m glue
 have cdeg (n:ℕ):(B.coeff n).natDegree≤fDl.height A:=by
  by_cases h:(n:ℤ)≤m
  · let j:=(m-(n:ℤ)).toNat
    have js:(j:ℤ)=m-(n:ℤ):=Int.toNat_of_nonneg (sub_nonneg.mpr h)
    have r:=congrArg (fun P:LaurentPolynomial (Polynomial k)=>P.coeff (j:ℤ)) glue
    rw[mSe,←single_eq_C_mul_T,
     AddMonoidAlgebra.coeff_single_mul_eq_mul_coeff ((j:ℤ)-m) (by intro v _;omega),
     invert_apply,show -((j:ℤ)-m)=(n:ℤ) by omega,mSe] at r
    have eq:=congrArg Polynomial.natDegree r
    rw[natDegree_C_mul_of_isUnit (IsUnit.mk0 u un)] at eq
    exact eq ▸ fDl.mEh A j
  · have s:B.natDegree<n:=by omega
    rw[coeff_eq_zero_of_natDegree_lt s,natDegree_zero]
    exact Nat.zero_le _
 change (Bivariate.swap B).natDegree≤fDl.height A
 apply natDegree_le_iff_coeff_eq_zero.mpr
 intro n high
 apply Polynomial.ext
 intro i
 rw[fDl.mEi,coeff_eq_zero_of_natDegree_lt ((cdeg i).trans_lt high),coeff_zero]
variable{E:Type} [Field E][Algebra fAK E][FiniteDimensional fAK E]
 [Algebra.IsSeparable fAK E]
local instance mSk (x z:L):CommRing (fAO E x z):=
 @Ideal.Quotient.commRing (Tor E) inferInstance (fBd E false x⊔fBd E true z)
theorem mSj(j b:Bool):
  ∃δ:Plane L,δ≠0∧mPX (E:=E) j b=Ideal.span {δ}:=by
 let A:=Plane L
 let F:=FractionRing A
 let:Algebra A E:=mPh j b
 let:Algebra F E:=mPa j b
 let:SMul A F:=(inferInstance:Algebra A F).toSMul
 let:IsScalarTower A F E:=mPm j b
 let:FiniteDimensional F E:=Module.Finite.of_basis
  (mPb (E:=E) j b (Module.finBasis fAK E)).val
 let:Algebra.IsSeparable F E:=mPc j b
 have hn:=lDk (A:=A) (E:=E) (F:=F)
 obtain⟨δ,hδ⟩:=lDv (k:=L) (E:=E)
 refine⟨δ,?_,hδ⟩
 intro zero
 apply hn
 rw[hδ,zero]
 change Ideal.span ({0}:Set A)=⊥
 exact Ideal.span_singleton_zero
theorem mSu(j:Bool)(x z:L)(nx:x≠0)(nz:z≠0)
  [IsReduced (fAO E x z)][FiniteDimensional L (fAO E x z)]
  (p:ℕ)[CharP L p](small:finrank L (fAO E x z)<p){n:ℕ}
  (bf:Basis (Fin n) (Polynomial L) (fBj E j (fCx j x z) false))
  (bi:Basis (Fin n) (Polynomial L) (fBj E j (fCx j x z) true))
  (s:ℕ)(measure:(transition E j (fCx j x z) (by cases j<;>assumption) bf bi).det.degree=
   ((-(s:ℤ):ℤ):WithBot ℤ))
  (δf δi:Plane L)(nf:δf≠0)
  (df:mPX (E:=E) j false=Ideal.span {δf})
  (di:mPX (E:=E) j true=Ideal.span {δi}):
  (fDl.height δf≤2*s∧fDl.height δi≤2*s) ∧
  ∃u:L,u≠0∧(Bivariate.swap δf).toLaurent=
   LaurentPolynomial.C (Polynomial.C u)*T (2*(s:ℤ))*invert (Bivariate.swap δi).toLaurent:=by
 let c:=fCx j x z
 have nc:c≠0:=by cases j<;>assumption
 let:Algebra (Polynomial L) (mSh (E:=E) j false c):=mSf j false c nc
 let:Algebra (Polynomial L) (mSh (E:=E) j true c):=mSf j true c nc
 let f:=(traceMatrix (Polynomial L) (bf.map (mSg (E:=E) j false c nc))).det
 let i:=(traceMatrix (Polynomial L) (bi.map (mSg (E:=E) j true c nc))).det
 let A:=Bivariate.swap δf
 let B:=Bivariate.swap δi
 have an:A≠0:=(map_ne_zero_iff Bivariate.swap.toRingHom Bivariate.swap.injective).mpr nf
 have af':Associated f (δf.eval (Polynomial.C c)):=
  mSO j false c nc bf δf (by intro _;exact df)
 have ai':Associated i (δi.eval (Polynomial.C c)):=
  mSO j true c nc bi δi (by intro _;exact di)
 have hswap (δ:Plane L):δ.eval (Polynomial.C c)=(Bivariate.swap δ).map (evalRingHom c):=by
  simpa only[Bivariate.swap_swap_apply] using fA2.fDs (Bivariate.swap δ) c
 have af:Associated f (A.map (evalRingHom c)):=hswap δf ▸ af'
 have ai:Associated i (B.map (evalRingHom c)):=hswap δi ▸ ai'
 have fn:f≠0:=mSP j x z nx nz p small bf
 have good:A.map (evalRingHom c)≠0:=fun z=>fn (zero_dvd_iff.mp (z ▸ af.dvd'))
 obtain⟨u,m,un,glue⟩:=mP0 j δf δi df di
 let G:=(transition E j c nc bf bi).det
 have unit:IsUnit G:=(Matrix.isUnit_iff_isUnit_det _).mp
  (fCT bf bi (fBR E j c false) (fBR E j c true)
   (fBS E j c nc false) (fBS E j c nc true))
 have trace:invert i.toLaurent=G^2*f.toLaurent:=mSQ j c nc bf bi
 have bio:=mQZ A B an u un m glue c good f i af ai G unit trace s measure
 obtain⟨d,dd,eq⟩:=lDu A B u un m glue (evalRingHom c)
  good f i af ai G unit trace
 have de:=WithBot.coe_injective (dd.symm.trans measure)
 have mx:m=2*(s:ℤ):=by omega
 exact⟨bio,u,un,mx ▸ glue⟩
theorem mRv(x z:L)(nx:x≠0)(nz:z≠0)
  [IsReduced (fAO E x z)][FiniteDimensional L (fAO E x z)]
  (p:ℕ)[CharP L p](small:finrank L (fAO E x z)<p)
  {m n:ℕ}(xf:Basis (Fin m) (Polynomial L) (fBj E false x false))
  (xi:Basis (Fin m) (Polynomial L) (fBj E false x true))
  (zf:Basis (Fin n) (Polynomial L) (fBj E true z false))
  (zi:Basis (Fin n) (Polynomial L) (fBj E true z true))
  (s t:ℕ)
  (ds:(transition E true z nz zf zi).det.degree=((-(s:ℤ):ℤ):WithBot ℤ))
  (dt:(transition E false x nx xf xi).det.degree=((-(t:ℤ):ℤ):WithBot ℤ)):
  ∃δf δi:Plane L,δf≠0∧δi≠0 ∧
   mPH (E:=E) false=Ideal.span {δf} ∧
   mPH (E:=E) true=Ideal.span {δi} ∧
   fDl.height δf≤2*s∧δf.natDegree≤2*t ∧
   ((Bivariate.swap δi).trailingCoeff).natDegree≤2*t:=by
 classical
 obtain⟨δf,nf,df⟩:=mSj (E:=E) true false
 obtain⟨δi,ni,di⟩:=mSj (E:=E) true true
 obtain⟨δt,_,dti⟩:=mSj (E:=E) false true
 have swap:mPX (E:=E) false false=Ideal.span {Bivariate.swap δf}:=by
  rw[←mPZ,df,Ideal.map_span,Set.image_singleton]
  rfl
 have xcap:=(mSu true x z nx nz p small zf zi s ds δf δi nf df di).1.1
 have nzswap:Bivariate.swap δf≠0:=
  (map_ne_zero_iff Bivariate.swap.toRingHom Bivariate.swap.injective).mpr nf
 have zcap:=(mSu false x z nx nz p small xf xi t dt _ δt nzswap swap dti).1.1
 change (Bivariate.swap (Bivariate.swap δf)).natDegree≤2*t at zcap
 rw[Bivariate.swap_swap_apply] at zcap
 obtain⟨u,l,un,glue⟩:=mP0 true δf δi df di
 have zi_le:=mSv _ _ nzswap u un l glue
 change (Bivariate.swap (Bivariate.swap δi)).natDegree≤(Bivariate.swap (Bivariate.swap δf)).natDegree at zi_le
 rw[Bivariate.swap_swap_apply,Bivariate.swap_swap_apply] at zi_le
 have cap:=(mPL δi ni).2.1
 exact⟨δf,δi,nf,ni,(mPY false).symm.trans df,
  (mPY true).symm.trans di,xcap,zcap,(cap.trans zi_le).trans zcap⟩
end
end fAU.fDk
end Merged_R6960CollisionMarkedMeasuredSum
section Merged_R6960CollisionMarkedGenericMeasure
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 18000
set_option maxHeartbeats 4400000
set_option backward.isDefEq.respectTransparency.types false
namespace fAU.fDk
noncomputable section
open a6C (L)
open fAW (fAK)
open fA0 fA7 fAR lBX
open LaurentPolynomial Polynomial Module Matrix
open scoped Polynomial fAU.fA7 Matrix
variable{E:Type} [Field E][Algebra fAK E][FiniteDimensional fAK E]
 [Algebra.IsSeparable fAK E]
local instance mRZ (x z:L):CommRing (fAO E x z):=
 @Ideal.Quotient.commRing (Tor E) inferInstance (fBd E false x⊔fBd E true z)
theorem mR3(j:Bool)(x z:L)(nx:x≠0)(nz:z≠0)
  [IsReduced (fAO E x z)][FiniteDimensional L (fAO E x z)]
  (p:ℕ)[CharP L p](small:finrank L (fAO E x z)<p){n:ℕ}
  (bf:Basis (Fin n) (Polynomial L) (fBj E j (fCx j x z) false))
  (bi:Basis (Fin n) (Polynomial L) (fBj E j (fCx j x z) true))
  (s:ℕ)(measure:(transition E j (fCx j x z) (by cases j<;>assumption) bf bi).det.degree=
   ((-(s:ℤ):ℤ):WithBot ℤ)):
  let:Algebra (Laurent (mQ4 L)) E:=mRi j
  ∃(f:Basis (Fin (finrank fAK E)) (mQ5 L)
    (lCn (k:=mQ4 L) (E:=E) false))
   (i:Basis (Fin (finrank fAK E)) (mQ5 L)
    (lCn (k:=mQ4 L) (E:=E) true)),
   (lDm f i).det.degree=((-(s:ℤ):ℤ):WithBot ℤ):=by
 let:Algebra (Laurent (mQ4 L)) E:=mRi j
 obtain⟨δf,nf,pf⟩:=mSj (E:=E) j false
 obtain⟨δi,_,pi⟩:=mSj (E:=E) j true
 obtain⟨_,u,un,glue⟩:=mSu j x z nx nz p small bf bi s measure δf δi nf pf pi
 obtain⟨f⟩:=mRl (E:=E) j false
 obtain⟨i⟩:=mRl (E:=E) j true
 let R:=mQ5 L
 let K:=mQ4 L
 let A:=Bivariate.swap δf
 let B:=Bivariate.swap δi
 let spec:=algebraMap (Polynomial L) K
 have an:A≠0:=(map_ne_zero_iff Bivariate.swap.toRingHom Bivariate.swap.injective).mpr nf
 have nonzero:A.map spec≠0:=
  (map_ne_zero_iff (Polynomial.mapRingHom spec)
   (Polynomial.map_injective _ (IsFractionRing.injective _ _))).mpr an
 have af:=mRm j false δf pf f
 have ai:=mRm j true δi pi i
 let G:=(lDm f i).det
 have unit:IsUnit G:=(Matrix.isUnit_iff_isUnit_det _).mp (lDo f i)
 have trace:=lDs f i
 obtain⟨d,dd,eq⟩:=lDu A B u un (2*(s:ℤ)) glue
  spec nonzero _ _ af ai G unit trace
 have de:d=-(s:ℤ):=by omega
 exact⟨f,i,de ▸ dd⟩
end
end fAU.fDk
end Merged_R6960CollisionMarkedGenericMeasure
end Merged_R6960CollisionMarkedGenericMeasure
section Merged_R6960HornerScalar
section Merged_R6960HornerIntegral
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency.types false
namespace fAU.mRr
noncomputable section
open Polynomial
open scoped Polynomial BigOperators
variable{A E:Type*} [CommRing A][Field E]
def mR8(p:(Polynomial A))(d:ℕ):(Polynomial A):=Polynomial.X*(p /ₘ (Polynomial.X^d))
def mR7(ι:A →+* E)(p:(Polynomial A))(d:ℕ)(y:E):E:=
 (mR8 p d).eval₂ ι y
theorem mR9(ι:A →+* E)(p:(Polynomial A))(d:ℕ)(y:E):
  mR7 ι p d y=y*(p /ₘ (Polynomial.X^d)).eval₂ ι y:=by
 rw[mR7,mR8,eval₂_mul,eval₂_X]
private theorem mSE[Nontrivial A](p:(Polynomial A)){d:ℕ}(pos:0<d):
  (p %ₘ (Polynomial.X^d)).natDegree<d:=by
 have nz:(Polynomial.X:(Polynomial A))^d≠1:=by
  intro h
  have deg:=congrArg natDegree h
  rw[natDegree_X_pow,natDegree_one] at deg
  omega
 simpa only[natDegree_X_pow] using natDegree_modByMonic_lt p (monic_X_pow d) nz
private theorem mRy(ι:A →+* E)(p:(Polynomial A)){d:ℕ}(pos:0<d)(y:E)
  (yn:y≠0)(root:p.eval₂ ι y=0):
  mR7 ι p d y=-((p %ₘ (Polynomial.X^d)).reflect (d-1)).eval₂ ι y⁻¹:=by
 let:Nontrivial A:=ι.domain_nontrivial
 let r:=p %ₘ (Polynomial.X^d)
 let q:=p /ₘ (Polynomial.X^d)
 have qr:r.eval₂ ι y+y^d*q.eval₂ ι y=0:=by
  have h:=congrArg (fun f:(Polynomial A)=>f.eval₂ ι y) (modByMonic_add_div p (Polynomial.X^d))
  rw[eval₂_add,eval₂_mul,eval₂_X_pow,root] at h
  exact h
 let:Invertible y:=invertibleOfNonzero yn
 have rd:r.natDegree≤d-1:=by
  change (p %ₘ (Polynomial.X^d)).natDegree≤d-1
  have lt:=mSE p pos
  omega
 have ref:=eval₂_reflect_mul_pow ι y (d-1) r rd
 rw[invOf_eq_inv] at ref
 have split:y^d=y^(d-1)*y:=by
  rw[←pow_succ,Nat.sub_add_cancel pos]
 apply mul_right_cancel₀ (pow_ne_zero (d-1) yn)
 calc
  mR7 ι p d y*y^(d-1)=y^d*q.eval₂ ι y:=by
   rw[mR9,split]
   change y*q.eval₂ ι y*y^(d-1)=_
   ring
  _= -r.eval₂ ι y:=by linear_combination qr
  _= -((r.reflect (d-1)).eval₂ ι y⁻¹)*y^(d-1):=by rw[neg_mul,ref]
private theorem mRU(V:ValuationSubring E)(ι:A →+* E)
  (coeffs:∀a,ι a∈V){y:E}(hy:y∈V)(p:(Polynomial A)):p.eval₂ ι y∈V:=by
 rw[eval₂_eq_sum]
 exact V.toSubring.sum_mem fun i _=>V.toSubring.mul_mem (coeffs (p.coeff i)) (V.toSubring.pow_mem hy i)
theorem mSa[Algebra A E](p:(Polynomial A)){d:ℕ}(pos:0<d)(y:E)
  (root:p.eval₂ (algebraMap A E) y=0):
  IsIntegral A (mR7 (algebraMap A E) p d y):=by
 change mR7 (algebraMap A E) p d y∈(integralClosure A E).toSubring
 rw[Subring.eq_iInf_of_isIntegrallyClosedIn (R:=(integralClosure A E).toSubring),Subring.mem_iInf]
 rintro ⟨V,contains⟩
 have coeffs (a:A):algebraMap A E a∈V:=contains (show IsIntegral A (algebraMap A E a) from isIntegral_algebraMap)
 by_cases yn:y=0
 · simp only[mR9,yn,zero_mul]
   exact V.zero_mem
 rcases V.mem_or_inv_mem y with hy|hy
 · exact mRU V (algebraMap A E) coeffs hy _
 · rw[mRy (algebraMap A E) p pos y yn root]
   exact V.toSubring.neg_mem (mRU V (algebraMap A E) coeffs hy _)
theorem mRF[Nontrivial A](p:(Polynomial A)){d:ℕ}(pos:0<d)(j:ℕ):
  (p /ₘ (Polynomial.X^d)).coeff j=p.coeff (d+j):=by
 have rzero:(p %ₘ (Polynomial.X^d)).coeff (d+j)=0:=
  coeff_eq_zero_of_natDegree_lt ((mSE p pos).trans_le (Nat.le_add_right _ _))
 have eq:=congrArg (fun f:(Polynomial A)=>f.coeff (d+j)) (modByMonic_add_div p (Polynomial.X^d))
 rw[coeff_add,rzero,zero_add,Nat.add_comm d j,coeff_X_pow_mul] at eq
 simpa only[Nat.add_comm j d] using eq
end
end fAU.mRr
end Merged_R6960HornerIntegral
section Merged_R6960HornerScalar
set_option maxHeartbeats 4600000
set_option backward.isDefEq.respectTransparency.types false
namespace fAU.mRr
noncomputable section
open Polynomial
open scoped Polynomial BigOperators
section TwoCharts
variable{k E:Type*} [Field k][Field E][Algebra (RatFunc k) E]
def mRs(ι:(Polynomial k) →+* E)(u:E):Prop:= @IsIntegral (Polynomial k) E _ _ ι.toAlgebra u
abbrev mRW:(Polynomial k) →+* E:=(algebraMap (RatFunc k) E).comp (algebraMap (Polynomial k) (RatFunc k))
abbrev mSc:(Polynomial k) →+* E:=(algebraMap (RatFunc k) E).comp (fAW.mJv k)
private theorem mSb{A F:Type*} [CommRing A][Nontrivial A][CommRing F]
  (p q:(Polynomial A))(j qj:A→+* F)(s:F)
  (scale:∀n,qj (q.coeff n)=s*j (p.coeff n)){d:ℕ}(pos:0<d):
  (mR8 q d).map qj=C s*(mR8 p d).map j:=by
 apply Polynomial.ext
 intro n
 cases n with
 | zero=>simp only[coeff_C_mul,coeff_map,mR8,coeff_X_mul_zero,map_zero,mul_zero]
 | succ n=>
  simp only[coeff_C_mul,coeff_map,mR8,coeff_X_mul,mRF _ pos]
  exact scale (d+n)
private theorem mRV{A F:Type*} [CommRing A][CommRing F][Algebra F E]
  (p:(Polynomial A))(j:A→+* F)(y:E):
  aeval y (p.map j)=p.eval₂ ((algebraMap F E).comp j) y:=by
 rw[aeval_def,eval₂_map]
theorem mSI(p:(Polynomial (Polynomial k)))(v:ℕ)
  (width:∀j,(p.coeff j).natDegree≤v){d:ℕ}(pos:0<d)(y:E)
  (root:aeval y (p.map (algebraMap (Polynomial k) (RatFunc k)))=0):
  mRs (mRW (k:=k) (E:=E)) (mR7 mRW p d y) ∧
  mRs (mSc (k:=k) (E:=E))
   ((algebraMap (RatFunc k) E (RatFunc.X⁻¹))^v*mR7 mRW p d y):=by
 let j:=algebraMap (Polynomial k) (RatFunc k)
 let j':=fAW.mJv k
 let s:RatFunc k:=(RatFunc.X⁻¹)^v
 let q:=fAW.mOg p v 0
 have scale (n:ℕ):j' (q.coeff n)=s*j (p.coeff n):=by
  unfold q
  rw[fAW.mKB,zero_mul,Nat.sub_zero,fAW.mNk _ _ (width n)]
  exact mul_comm _ _
 have mapQ:q.map j'=C s*p.map j:=by
  ext n
  rw[coeff_map,coeff_C_mul,coeff_map,scale]
 have qroot:q.eval₂ (mSc (k:=k) (E:=E)) y=0:=by
  rw[←mRV q j',mapQ,map_mul,root,mul_zero]
 have relation:mR7 mSc q d y=(algebraMap (RatFunc k) E s)*mR7 mRW p d y:=by
  rw[mR7,mR7,←mRV _ j',←mRV _ j,
   mSb p q j j' s scale pos,map_mul,aeval_C]
 refine⟨?_,?_⟩
 · let:Algebra (Polynomial k) E:=(mRW (k:=k) (E:=E)).toAlgebra
   exact mSa p pos y (by rw[mRV p j] at root;exact root)
 · let:Algebra (Polynomial k) E:=(mSc (k:=k) (E:=E)).toAlgebra
   rw[show(algebraMap (RatFunc k) E (RatFunc.X⁻¹))^v=algebraMap (RatFunc k) E s from (map_pow _ _ _).symm,
    ←relation]
   exact mSa q pos y qroot
end TwoCharts
section Independence
variable{A F E:Type*} [CommRing A][Nontrivial A][Field F][Field E][Algebra F E]
def mSK(p:(Polynomial A))(i:Fin p.natDegree):(Polynomial A):=
 if i.val=0 then 1 else mR8 p (p.natDegree-i.val+1)
private theorem mSL(p:(Polynomial A))(i:Fin p.natDegree):
  (mSK p i).natDegree=i.val∧mSK p i≠0:=by
 by_cases zero:i.val=0
 · simp[mSK,zero]
 have ne:p≠0:=by
  intro h
  have small:=i.isLt
  have hz:p.natDegree=0:=(congrArg natDegree h).trans natDegree_zero
  omega
 let d:=p.natDegree-i.val+1
 have pos:0<d:=by change 0<_+1;omega
 have form:mSK p i=mR8 p d:=by simp only[mSK,zero,ite_false,d]
 have aGe:(mSK p i).coeff i.val≠0:=by
  obtain⟨j,eq⟩:=Nat.exists_eq_succ_of_ne_zero zero
  rw[form,mR8,eq,coeff_X_mul,mRF _ pos]
  have sum:d+j=p.natDegree:=by
   change p.natDegree-i.val+1+j=p.natDegree
   have hi:=i.isLt
   omega
  rw[sum,coeff_natDegree]
  exact leadingCoeff_ne_zero.mpr ne
 refine⟨le_antisymm ?_ (le_natDegree_of_ne_zero aGe),?_⟩
 · apply natDegree_le_iff_coeff_eq_zero.mpr
   intro n nbig
   obtain⟨j,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega:n≠0)
   rw[form,mR8,coeff_X_mul,mRF _ pos]
   apply coeff_eq_zero_of_natDegree_lt
   have hi:=i.isLt
   change p.natDegree<p.natDegree-i.val+1+j
   omega
 · exact fun eq=>aGe (by rw[eq,coeff_zero])
theorem mSM(ι:A→+* F)(inj:Function.Injective ι)(p:(Polynomial A))
  (y:E)(degree:(minpoly F y).natDegree=p.natDegree):
  LinearIndependent F (fun i:Fin p.natDegree=>aeval y ((mSK p i).map ι)):=by
 classical
 apply Fintype.linearIndependent_iff.mpr
 intro g zero i
 by_contra ni
 let Q:= ∑j,g j•(mSK p j).map ι
 have qeval:aeval y Q=0:=by simpa only[Q,map_sum,map_smul] using zero
 have epos:0<p.natDegree:=i.isLt.pos
 have mapdegree (j:Fin p.natDegree):((mSK p j).map ι).natDegree=j.val:=by
  rw[natDegree_map_eq_of_injective inj,(mSL p j).1]
 have qb:Q.natDegree≤p.natDegree-1:=by
  apply natDegree_sum_le_of_forall_le
  intro j _
  exact(natDegree_smul_le _ _).trans (by rw[mapdegree];have hj:=j.isLt;omega)
 have qzero:Q=0:=by
  by_contra nq
  have dq:=natDegree_le_of_dvd (minpoly.dvd F y qeval) nq
  omega
 let S:=Finset.univ.filter fun j:Fin p.natDegree=>g j≠0
 have hS:S.Nonempty:=⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ni⟩⟩
 let m:=S.max' hS
 have hm:m∈S:=Finset.max'_mem _ _
 have cm:g m≠0:=(Finset.mem_filter.mp hm).2
 have aGe:(((mSK p m).map ι).coeff m.val)≠0:=by
  rw[←mapdegree m,coeff_natDegree]
  exact leadingCoeff_ne_zero.mpr ((Polynomial.map_ne_zero_iff inj).mpr (mSL p m).2)
 have bad:=congrArg (fun f:(Polynomial F)=>f.coeff m.val) qzero
 unfold Q at bad
 rw[Polynomial.finsetSum_coeff,Finset.sum_eq_single m,Polynomial.coeff_smul,smul_eq_mul,coeff_zero] at bad
 · exact(mul_ne_zero cm aGe) bad
 · intro j _ jm
   by_cases h:g j=0
   · rw[h,zero_smul,coeff_zero]
   · have jle:j≤m:=Finset.le_max' S j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
     have jlt:j.val<m.val:=lt_of_le_of_ne jle (Fin.val_injective.ne jm)
     rw[Polynomial.coeff_smul,coeff_eq_zero_of_natDegree_lt (mapdegree j |>.trans_lt jlt),smul_zero]
 · simp
end Independence
end
end fAU.mRr
end Merged_R6960HornerScalar
end Merged_R6960HornerScalar
section Merged_R6960HornerNative
section Merged_R6960HornerDeterminant
set_option maxHeartbeats 3700000
set_option backward.isDefEq.respectTransparency.types false
namespace fAU.mRr
noncomputable section
open Polynomial LaurentPolynomial
open fAR (Laurent lCP)
open scoped Polynomial BigOperators
variable{k ι:Type*} [Field k][Fintype ι][DecidableEq ι]
omit [Fintype ι] in
private theorem mSw(s:Finset ι)(n:ι→ℤ):
  (∏i∈s,(T (n i):Laurent k))=T (∑i∈s,n i):=by
 classical
 induction s using Finset.induction_on with
 | empty=>simp
 | insert j s hj ih=>rw[Finset.prod_insert hj,Finset.sum_insert hj,ih,T_add]
private theorem mRE(c:k)(p:Laurent k)(i:ℤ):
  (LaurentPolynomial.C c*p).coeff i=c*p.coeff i:=by
 rw[←single_eq_C,AddMonoidAlgebra.coeff_single_zero_mul]
theorem mRR(G:Matrix ι ι (Laurent k))(unit:IsUnit G)
  (P Q:Matrix ι ι (Polynomial k))(width:ι→ℕ)(independent:P.det≠0)
  (join:P.map (Polynomial.toLaurent (R:=k))=G*(Q.map (lCP (k:=k))) *
   Matrix.diagonal (fun i=>T (R:=k) (width i:ℤ))):
  ∃d:ℤ,G.det.degree=(d:WithBot ℤ)∧ -d≤∑i,(width i:ℤ):=by
 let D:ℤ:= ∑i,(width i:ℤ)
 obtain⟨c,d,cn,dc⟩:=fAR.lD9 G.det ((Matrix.isUnit_iff_isUnit_det G).mp unit)
 have lhs:(P.map (Polynomial.toLaurent (R:=k))).det=P.det.toLaurent:=
  (RingHom.map_det (Polynomial.toLaurent (R:=k)) P).symm
 have rhs:(Q.map (lCP (k:=k))).det=lCP Q.det:=
  ((lCP (k:=k)).toRingHom.map_det Q).symm
 have det:=congrArg Matrix.det join
 rw[lhs,Matrix.det_mul,Matrix.det_mul,rhs,Matrix.det_diagonal,mSw,dc] at det
 have eq:P.det.toLaurent=LaurentPolynomial.C c*(T (d+D)*lCP Q.det):=calc
  _=(LaurentPolynomial.C c*T d)*lCP Q.det*T D:=det
  _=_:=by rw[T_add];ring
 let n:ℤ:=P.det.natDegree
 have coeff:P.det.toLaurent.coeff n≠0:=Finsupp.mem_support_iff.mp (by
  rw[support_coeff_toLaurent]
  exact Finset.mem_map.mpr ⟨_,natDegree_mem_support_of_nonzero independent,rfl⟩)
 have bounded:lCP Q.det∈AddMonoidAlgebra.supported k k (Set.Iic (0:ℤ)):=by
  change lCP Q.det∈AddMonoidAlgebra.supported k k (Set.Iic ((0:ℕ):ℤ))
  rw[←fAR.lDH 0]
  exact⟨Q.det,by rw[fAR.lDQ,Nat.cast_zero,T_zero,one_mul]⟩
 refine⟨d,by rw[dc,degree_C_mul_T _ _ cn],?_⟩
 change -d≤D
 by_contra bad
 have aN9:¬n-(d+D)∈Set.Iic (0:ℤ):=by
  change ¬n-(d+D)≤0
  have nn:0≤n:=Int.natCast_nonneg _
  omega
 have aCv:=AddMonoidAlgebra.mem_supported'.mp bounded _ aN9
 rw[eq,mRE,fAR.lzh,aCv,mul_zero] at coeff
 exact coeff rfl
end
end fAU.mRr
end Merged_R6960HornerDeterminant
section Merged_R6960HornerNative
set_option maxRecDepth 18000
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency.types false
namespace fAU.mRr
noncomputable section
open Polynomial LaurentPolynomial Module
open fAR
open scoped Polynomial BigOperators Matrix
variable{k:Type*} [Field k]
def mSz:Laurent k →+* RatFunc k:=
 LaurentPolynomial.eval₂ RatFunc.C (Units.mk0 RatFunc.X RatFunc.X_ne_zero)
@[simp] theorem mSB (n:ℕ):
  mSz (T (n:ℤ):Laurent k)=(RatFunc.X:RatFunc k)^n:=
 LaurentPolynomial.eval₂_T_n _ _ n
theorem mSC:
  (mSz (k:=k)).comp (fBi false).toRingHom=algebraMap (Polynomial k) (RatFunc k):=by
 apply RingHom.ext
 intro p
 change mSz p.toLaurent=algebraMap (Polynomial k) (RatFunc k) p
 rw[mSz,LaurentPolynomial.eval₂_toLaurent]
 exact RatFunc.aeval_X_left_eq_algebraMap p
theorem mSD:
  (mSz (k:=k)).comp (fBi true).toRingHom=fAW.mJv k:=by
 apply Polynomial.ringHom_ext
 · intro c
   change mSz (lCP (Polynomial.C c))=fAW.mJv k (Polynomial.C c)
   rw[fBH,Polynomial.toLaurent_C,invert_C,mSz,LaurentPolynomial.eval₂_C]
   exact(Polynomial.aeval_C _ _).symm
 · change mSz (lCP (Polynomial.X:(Polynomial k)))=fAW.mJv k (Polynomial.X:(Polynomial k))
   rw[fBH,Polynomial.toLaurent_X,invert_T]
   have neg:=LaurentPolynomial.eval₂_T_neg_n (RatFunc.C:k→+*RatFunc k)
    (Units.mk0 (RatFunc.X:RatFunc k) RatFunc.X_ne_zero) 1
   have atNeg:mSz (T (R:=k) (-1))=(RatFunc.X:RatFunc k)⁻¹:=by
    simpa only[mSz,Int.natCast_one,pow_one,Units.val_inv_eq_inv_val,Units.val_mk0] using neg
   rw[atNeg]
   exact(Polynomial.aeval_X _).symm
variable{E:Type*} [Field E][Algebra (RatFunc k) E]
scoped instance mSA : Algebra (Laurent k) E :=
 ((algebraMap (RatFunc k) E).comp mSz).toAlgebra
private theorem mRA(q:(Polynomial k)):
  algebraMap (Laurent k) E (fBi false q)=mRW q:=
 congrArg (algebraMap (RatFunc k) E) (RingHom.congr_fun mSC q)
private theorem mRC(q:(Polynomial k)):
  algebraMap (Laurent k) E (fBi true q)=mSc q:=
 congrArg (algebraMap (RatFunc k) E) (RingHom.congr_fun mSD q)
theorem mRX:
  ((algebraMap (Laurent k) E).comp (fBi false).toRingHom).toAlgebra =
   (mRW (k:=k) (E:=E)).toAlgebra:=
 congrArg RingHom.toAlgebra (RingHom.ext mRA)
private theorem mSd:
  ((algebraMap (Laurent k) E).comp (fBi true).toRingHom).toAlgebra =
   (mSc (k:=k) (E:=E)).toAlgebra:=
 congrArg RingHom.toAlgebra (RingHom.ext mRC)
private theorem mSJ{ι:Type*} [Fintype ι][DecidableEq ι]
  (bf:Basis ι (Polynomial k) (lCn (k:=k) (E:=E) false))
  (x:ι→lCn (k:=k) (E:=E) false)
  (independent:LinearIndependent (RatFunc k) (fun i=>(x i:E))):(lCm bf x).det≠0:=by
 let j:=algebraMap (Polynomial k) (RatFunc k)
 let P:=lCm bf x
 let M:=P.map j
 let B:=Pi.basisFun (RatFunc k) ι
 let synth:=B.constr (RatFunc k) (fun i=>(bf i:E))
 let sections:=B.constr (RatFunc k) (fun i=>(x i:E))
 let A:=(lCn (k:=k) (E:=E) false)
 let:Algebra (Polynomial k) E:=((algebraMap (Laurent k) E).comp (fBi false).toRingHom).toAlgebra
 have expansion (i:ι):(∑u,j (P u i)•(bf u:E))=(x i:E):=by
  have eq:=bf.equivFun.symm_apply_apply (x i)
  rw[Basis.equivFun_symm_apply,Basis.equivFun_apply] at eq
  have mapEq:=congrArg (A.val.toRingHom) eq
  rw[map_sum] at mapEq
  refine(Finset.sum_congr rfl fun u _=>?_).trans mapEq
  change j (P u i)•(bf u:E)=(↑(bf.repr (x i) u•bf u):E)
  rw[Algebra.smul_def,Algebra.smul_def]
  change mRW (bf.repr (x i) u)*(bf u:E)=
   algebraMap (Laurent k) E (fBi false (bf.repr (x i) u))*(bf u:E)
  rw[mRA]
 have composition:synth.comp (Matrix.toLin' M)=sections:=by
  apply B.ext
  intro i
  change synth (Matrix.toLin' M (B i))=sections (B i)
  rw[show B i=Pi.single i 1 from Pi.basisFun_apply _ _ i,Matrix.toLin'_apply,Matrix.mulVec_single_one]
  rw[show Pi.single i (1:RatFunc k)=B i from (Pi.basisFun_apply _ _ i).symm]
  change B.constr (RatFunc k) (fun j=>(bf j:E)) (M.col i)=_
  rw[Basis.constr_basis,Basis.constr_apply_fintype]
  exact expansion i
 have inv:Function.Injective (Matrix.toLin' M):=by
  apply(injective_iff_map_eq_zero _).mpr
  intro v hv
  have h:=congrArg synth hv
  rw[map_zero,←LinearMap.comp_apply,composition] at h
  change B.constr (RatFunc k) (fun i=>(x i:E)) v=0 at h
  rw[Basis.constr_apply_fintype] at h
  have sum:(∑i,v i•(x i:E))=0:=h
  exact funext fun i=>Fintype.linearIndependent_iff.mp independent v sum i
 have nonzero:=((Matrix.isUnit_iff_isUnit_det M).mp (Matrix.mulVec_injective_iff_isUnit.mp inv)).ne_zero
 intro z
 apply nonzero
 rw[show M.det=j P.det from (RingHom.map_det j P).symm,z,map_zero]
theorem mRu(p:(Polynomial (Polynomial k)))(v:ℕ)(ep:0<p.natDegree)
  (width:∀j,(p.coeff j).natDegree≤v)(y:E)
  (root:aeval y (p.map (algebraMap (Polynomial k) (RatFunc k)))=0)
  (degree:(minpoly (RatFunc k) y).natDegree=p.natDegree)
  (bf:Basis (Fin p.natDegree) (Polynomial k) (lCn (k:=k) (E:=E) false))
  (bi:Basis (Fin p.natDegree) (Polynomial k) (lCn (k:=k) (E:=E) true)):
  ∃d:ℤ,(lDm bf bi).det.degree=(d:WithBot ℤ) ∧
   -d≤((p.natDegree-1:ℕ):ℤ)*(v:ℤ):=by
 classical
 let j:=algebraMap (Polynomial k) (RatFunc k)
 let Xinf:=algebraMap (RatFunc k) E (RatFunc.X⁻¹)
 let sec (i:Fin p.natDegree):=aeval y ((mSK p i).map j)
 let w (i:Fin p.natDegree):ℕ:=if i.val=0 then 0 else v
 have intf (i:Fin p.natDegree):mRs (mRW (k:=k) (E:=E)) (sec i):=by
  by_cases h0:i.val=0
  · have eq1:sec i=1:=by simp[sec,mSK,h0]
    rw[eq1]
    let:Algebra (Polynomial k) E:=(mRW (k:=k) (E:=E)).toAlgebra
    exact isIntegral_one
  · let d:=p.natDegree-i.val+1
    have dpos:0<d:=by dsimp[d];omega
    have eq:sec i=mR7 mRW p d y:=by
     simp[sec,mSK,h0,d,mR7,aeval_def,eval₂_map,j]
    rw[eq]
    exact(mSI p v width dpos y root).1
 have inti (i:Fin p.natDegree):mRs (mSc (k:=k) (E:=E)) (Xinf^(w i)*sec i):=by
  by_cases h0:i.val=0
  · have eq1:Xinf^(w i)*sec i=1:=by simp[sec,w,mSK,h0]
    rw[eq1]
    let:Algebra (Polynomial k) E:=(mSc (k:=k) (E:=E)).toAlgebra
    exact isIntegral_one
  · let d:=p.natDegree-i.val+1
    have dpos:0<d:=by dsimp[d];omega
    have eq:sec i=mR7 mRW p d y:=by
     simp[sec,mSK,h0,d,mR7,aeval_def,eval₂_map,j]
    rw[eq,show w i=v by simp[w,h0]]
    exact(mSI p v width dpos y root).2
 let x (i:Fin p.natDegree):lCn (k:=k) (E:=E) false:=⟨sec i,by
  change @IsIntegral (Polynomial k) E _ _ (((algebraMap (Laurent k) E).comp (fBi false).toRingHom).toAlgebra) _
  rw[mRX]
  exact intf i⟩
 let z (i:Fin p.natDegree):lCn (k:=k) (E:=E) true:=⟨Xinf^(w i)*sec i,by
  change @IsIntegral (Polynomial k) E _ _ (((algebraMap (Laurent k) E).comp (fBi true).toRingHom).toAlgebra) _
  rw[mSd]
  exact inti i⟩
 have agree (i:Fin p.natDegree):(x i:E)=algebraMap (Laurent k) E (T (w i:ℤ))*(z i:E):=by
  change sec i=algebraMap (RatFunc k) E (mSz (T (w i:ℤ)))*(Xinf^(w i)*sec i)
  rw[mSB,map_pow,←mul_assoc,←mul_pow]
  change sec i=(algebraMap (RatFunc k) E (RatFunc.X:RatFunc k)*algebraMap (RatFunc k) E (RatFunc.X⁻¹))^(w i)*sec i
  rw[←map_mul,mul_inv_cancel₀ RatFunc.X_ne_zero,map_one,one_pow,one_mul]
 have det:(lCm bf x).det≠0:=mSJ bf x
  (mSM j (IsFractionRing.injective (Polynomial k) (RatFunc k)) p y degree)
 obtain⟨d,hd,bd⟩:=mRR _ (lDo bf bi) _ _ w det
  (lDq bf bi x z w agree)
 let j0:Fin p.natDegree:=⟨0,ep⟩
 have sum: ∑i:Fin p.natDegree,(w i:ℤ)=((p.natDegree-1:ℕ):ℤ)*(v:ℤ):=by
  have subtract:(∑i:Fin p.natDegree,(w i:ℤ))=
    (∑_:Fin p.natDegree,(v:ℤ))-(∑i:Fin p.natDegree,if i=j0 then (v:ℤ) else 0):=by
   rw[←Finset.sum_sub_distrib]
   apply Finset.sum_congr rfl
   intro i _
   have eq:i=j0↔i.val=0:=Fin.ext_iff
   by_cases h:i.val=0<;>simp[w,h,eq]
  rw[subtract,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
   Int.natCast_sub (by omega:1≤p.natDegree)]
  simp only[Finset.sum_ite_eq',Finset.mem_univ,ite_true,Int.natCast_one]
  ring
 exact⟨d,hd,by rwa[sum] at bd⟩
end
end fAU.mRr
end Merged_R6960HornerNative
end Merged_R6960HornerNative
section Merged_R6960MarkedGenericRuling
section Merged_R6960LineEulerCrossing
set_option maxHeartbeats 4300000
set_option backward.isDefEq.respectTransparency.types false
namespace fAU.fAR
noncomputable section
open LaurentPolynomial Module
open scoped Polynomial BigOperators
variable{k ι:Type*} [Field k][Fintype ι][DecidableEq ι]
def mRH(G:Matrix ι ι (Laurent k)):H0 G →ₗ[k] (ι→k):=
 LinearMap.pi fun i=>(Finsupp.lapply (0:ℤ)).comp ((AddMonoidAlgebra.coeffLinearEquiv k).toLinearMap.comp
  ((LinearMap.proj i).comp (fCL k ι⊓fDi G).subtype))
@[simp] theorem mRI (G:Matrix ι ι (Laurent k)) (v:H0 G) (i:ι):
  mRH G v i=(v.1 i).coeff 0:=rfl
def mSm(G:Matrix ι ι (Laurent k)):Matrix ι ι (Laurent k):=
 (T (R:=k) (-1))•G
private def mSR(m:ℤ):(ι→Laurent k) →ₗ[k] ι→Laurent k:=
 LinearMap.pi fun i=>(LinearMap.mul k (Laurent k) (T m)).comp (LinearMap.proj i)
omit [Fintype ι] [DecidableEq ι] in
private theorem mSS(m:ℤ)(w:ι→Laurent k)(i:ι):
  mSR m w i=T m*w i:=rfl
omit [Fintype ι] [DecidableEq ι] in
private theorem mST(m:ℤ)(w:ι→Laurent k):
  mSR (-m) (mSR m w)=w:=by
 funext i
 rw[mSS,mSS,←mul_assoc,←T_add,neg_add_cancel,T_zero,one_mul]
private theorem mSW(m:ℤ)(G:Matrix ι ι (Laurent k)):
  fDi ((T (R:=k) m)•G)=(fDi G).map (mSR m):=by
 have eval (x:ι→Laurent k):Matrix.toLin' ((T (R:=k) m)•G) x=mSR m (Matrix.toLin' G x):=by
  funext i
  rw[Matrix.toLin'_apply,mSS,Matrix.toLin'_apply]
  change (∑j,((T (R:=k) m)•G) i j*x j)=T m * ∑j,G i j*x j
  rw[Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _=>by simp only[Matrix.smul_apply,smul_eq_mul,mul_assoc]
 ext w
 constructor
 · rintro ⟨x,hx,rfl⟩
   exact⟨Matrix.toLin' G x,⟨x,hx,rfl⟩,(eval x).symm⟩
 · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
   exact⟨x,hx,eval x⟩
omit [Fintype ι] [DecidableEq ι] in
private theorem mSV{w:ι→Laurent k}(hw:w∈fCL k ι):
  mSR 1 w∈fCL k ι:=by
 intro i hi
 apply AddMonoidAlgebra.mem_supported'.mpr
 intro n hn
 rw[mSS,lzh]
 apply(AddMonoidAlgebra.mem_supported'.mp (hw i hi))
 change ¬0≤n at hn
 change ¬0≤n-1
 omega
omit [Fintype ι] [DecidableEq ι] in
private theorem mSU{w:ι→Laurent k}(hw:w∈fCL k ι)
  (zero:∀i,(w i).coeff 0=0):mSR (-1) w∈fCL k ι:=by
 intro i hi
 apply AddMonoidAlgebra.mem_supported'.mpr
 intro n hn
 rw[mSS,lzh]
 change ¬0≤n at hn
 by_cases eq:n=-1
 · simpa only[eq,sub_self] using zero i
 · exact(AddMonoidAlgebra.mem_supported'.mp (hw i hi)) _ (by change ¬0≤n-(-1);omega)
def mRJ(G:Matrix ι ι (Laurent k)):H0 (mSm G) ≃ₗ[k] (mRH G).ker:=by
 have shift:fDi (mSm G)=(fDi G).map (mSR (-1)):=
  mSW (-1) G
 let mapIn:H0 (mSm G) →ₗ[k] (ι→Laurent k):=
  (mSR 1).comp (fCL k ι⊓fDi (mSm G)).subtype
 have inH0 (w:H0 (mSm G)):mapIn w∈fCL k ι⊓fDi G:=by
  refine⟨mSV w.property.1,?_⟩
  have hw:(w:ι→Laurent k)∈(fDi G).map (mSR (-1)):=shift ▸ w.property.2
  obtain⟨v,hv,h⟩:=hw
  have inverse:=mST (-1) v
  change mSR 1 (mSR (-1) v)=v at inverse
  change mSR 1 (w:ι→Laurent k)∈fDi G
  rw[←h,inverse]
  exact hv
 let toH0:=mapIn.codRestrict (fCL k ι⊓fDi G) inH0
 have toKer (w:H0 (mSm G)):toH0 w∈(mRH G).ker:=by
  apply LinearMap.mem_ker.mpr
  funext i
  change (mSR 1 (w:ι→Laurent k) i).coeff 0=0
  rw[mSS,lzh]
  exact(AddMonoidAlgebra.mem_supported'.mp (w.property.1 i (Set.mem_univ _))) _ (by decide)
 let toKernel:=toH0.codRestrict (mRH G).ker toKer
 refine LinearEquiv.ofBijective toKernel ⟨?_,?_⟩
 · intro x y eq
   have auP:mSR 1 (x:ι→Laurent k)=mSR 1 (y:ι→Laurent k):=
    congrArg (fun w:(mRH G).ker=>(w.1:ι→Laurent k)) eq
   exact Subtype.ext (by simpa only[mST] using congrArg (mSR (-1)) auP)
 · intro x
   let w:ι→Laurent k:=mSR (-1) (x.1:ι→Laurent k)
   have zero (i:ι):((x.1:ι→Laurent k) i).coeff 0=0:=
    congrFun (LinearMap.mem_ker.mp x.property) i
   have h:w∈fCL k ι⊓fDi (mSm G):=by
    refine⟨mSU x.1.property.1 zero,?_⟩
    rw[shift]
    exact⟨_,x.1.property.2,rfl⟩
   refine⟨⟨w,h⟩,Subtype.ext (Subtype.ext ?_)⟩
   exact mST (-1) (x.1:ι→Laurent k)
private theorem mSn(G:Matrix ι ι (Laurent k))(unit:IsUnit G):
  IsUnit (mSm G)∧ ∃d:ℤ,G.det.degree=(d:WithBot ℤ) ∧
   (mSm G).det.degree=((d-Fintype.card ι:ℤ):WithBot ℤ):=by
 have ud:=(Matrix.isUnit_iff_isUnit_det G).mp unit
 have ut:IsUnit (T (R:=k) (-1)):=isUnit_of_invertible _
 refine⟨(Matrix.isUnit_iff_isUnit_det _).mpr ?_,?_⟩
 · rw[mSm,Matrix.det_smul]
   exact(ut.pow _).mul ud
 · obtain⟨c,d,nonzero,eq⟩:=lD9 G.det ud
   have twist:(mSm G).det=LaurentPolynomial.C c*T (d-Fintype.card ι):=by
    rw[mSm,Matrix.det_smul,eq,T_pow,mul_left_comm,←T_add]
    congr 2
    omega
   exact⟨d,by rw[eq,degree_C_mul_T _ _ nonzero],by rw[twist,degree_C_mul_T _ _ nonzero]⟩
theorem mRK(G:Matrix ι ι (Laurent k))(unit:IsUnit G):
  (finrank k (H1 (mSm G)):ℤ)-(finrank k (H1 G):ℤ)=
   (Fintype.card ι:ℤ)-(finrank k (mRH G).range:ℤ):=by
 obtain⟨twist_unit,d,deg,ddeg⟩:=mSn G unit
 obtain⟨finite,_,m,hm,chi⟩:=fCG G unit
 obtain⟨_,_,n,hn,chi'⟩:=fCG (mSm G) twist_unit
 have meq:m=d:=WithBot.coe_inj.mp (hm.symm.trans deg)
 have neq:n=d-Fintype.card ι:=WithBot.coe_inj.mp (hn.symm.trans ddeg)
 have rank:=LinearMap.finrank_range_add_finrank_ker (mRH G)
 rw[←(mRJ G).finrank_eq] at rank
 omega
end
end fAU.fAR
end Merged_R6960LineEulerCrossing
section Merged_R6960MarkedVerticalRank
noncomputable section
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000
namespace fAU.fDn
open fAR LaurentPolynomial Module Matrix Submodule Polynomial
open scoped Polynomial Matrix BigOperators
variable{k J:Type*} [Field k][Fintype J][DecidableEq J]
def twist(i:ℤ)(G:Matrix J J (Laurent k)):=(T (R:=k) i)•G
private theorem mS5(i:ℤ){G:Matrix J J (Laurent k)}(unit:IsUnit G):IsUnit (twist i G):=by
 rw[Matrix.isUnit_iff_isUnit_det,twist,Matrix.det_smul]
 exact((isUnit_T i).pow _).mul ((Matrix.isUnit_iff_isUnit_det _).mp unit)
private theorem mSl(i:ℤ)(G:Matrix J J (Laurent k)):mSm (twist i G)=twist (i-1) G:=by
 rw[mSm,twist,smul_smul,←T_add]
 rw[show -1+i=i-1 by omega];rfl
private theorem mS6(A:Matrix J J (Polynomial k)){v:J→Laurent k}(hv:v∈lEc k J 0):
  (A.map (lCP (k:=k)))*ᵥv∈lEc k J 0:=by
 rw[←lDI] at hv ⊢
 obtain⟨p,rfl⟩:=hv
 refine⟨A*ᵥp,funext (fun i=>?_)⟩
 simp only[lDT,Nat.cast_zero,T_zero,one_mul,Matrix.mulVec,dotProduct,map_sum,map_mul,Matrix.map_apply]
private theorem inclusion(G:Matrix J J (Laurent k)):
  fDi (mSm G)≤fDi G:=by
 rintro _ ⟨v,hv,rfl⟩
 let A:Matrix J J (Polynomial k):=(Polynomial.X:(Polynomial k))•(1:Matrix J J (Polynomial k))
 have mat:A.map (lCP (k:=k))=T (R:=k) (-1)•(1:Matrix J J (Laurent k)):=by
  ext i j;by_cases eq:i=j<;>simp[A,Matrix.map_apply,Matrix.one_apply,eq,fBH,invert_T,smul_eq_mul]
 have trans:mSm G=G*(A.map (lCP (k:=k))):=by rw[mat,mul_smul_comm,mul_one];rfl
 refine⟨_,mS6 A hv,?_⟩
 change G*ᵥ(_*ᵥv)=(mSm G)*ᵥv
 rw[Matrix.mulVec_mulVec,trans]
private theorem rank_mono(G:Matrix J J (Laurent k)):
  finrank k (mRH (mSm G)).range≤finrank k (mRH G).range:=by
 have le:(mRH (mSm G)).range≤(mRH G).range:=by
  rintro _ ⟨v,rfl⟩;exact⟨⟨v,⟨v.property.1,inclusion G v.property.2⟩⟩,rfl⟩
 exact Submodule.finrank_mono le
private theorem mR6(G:Matrix J J (Laurent k))(unit:IsUnit G):
  ∃N:ℕ,finrank k (H1 (twist (N:ℤ) G))=0:=by
 obtain⟨g,hg⟩:=unit
 obtain⟨N,A,clear⟩:=lCr (↑g⁻¹:Matrix J J (Laurent k))
 have prod:twist N G*A.map (lCP (k:=k))=1:=by
  rw[twist,smul_mul_assoc,←mul_smul_comm,←clear,←hg,Units.mul_inv]
 have le:lEc k J 0≤fDi (twist N G):=by
  intro v hv
  refine⟨_,mS6 A hv,?_⟩
  change (twist (N:ℤ) G)*ᵥ(_*ᵥv)=v
  rw[Matrix.mulVec_mulVec,prod,Matrix.one_mulVec]
 have top:fCL k J⊔fDi (twist N G)=⊤ :=
  top_unique ((lCA (k:=k) (ι:=J) 0) ▸ sup_le_sup_left le _)
 refine⟨N,?_⟩
 change finrank k ((J→Laurent k) ⧸ (fCL k J⊔fDi _))=0
 rw[top];exact Module.finrank_zero_of_subsingleton
private theorem countdown(h q:ℕ→ℕ)(step:∀n,h n=h (n+1)+q n)(avs:Antitone q)
  (last:∃N,h N=0):h (h 0)=0:=by
 have mono:Antitone h:=antitone_nat_of_succ_le (fun n=>by have :=step n;omega)
 have positive (n) (hn:0<h n):0<q n:=by
  by_contra! no
  have aAn (m): h (n+m)=h n:=by
   induction m with
   | zero=>simp
   | succ m ih=>
    have s:=step (n+m)
    have cut:=avs (show n≤n+m by omega)
    change h (n+m+1)=h n
    omega
  obtain⟨N,zero⟩:=last
  have z:=mono (show N≤n+N by omega)
  rw[zero,aAn] at z;omega
 have bound (n):h n≤h 0-n:=by
  induction n with
  | zero=>simp
  | succ n ih=>
   have st:=step n
   by_cases nz:0<h n
   · have:=positive n nz;omega
   · omega
 have:=bound (h 0);omega
theorem mS7(G:Matrix J J (Laurent k))(unit:IsUnit G)(s:ℕ)
  (deg:G.det.degree=((-(s:ℤ):ℤ):WithBot ℤ))(inj:Function.Injective (mRH G)):
  finrank k (H1 (twist ((s:ℤ)-1) G))=0 ∧
   finrank k (H0 (twist ((s:ℤ)-1) G))+s=Fintype.card J*s:=by
 let h (n:ℕ):=finrank k (H1 (twist ((n:ℤ)-1) G))
 let q (n:ℕ):=Fintype.card J-finrank k (mRH (twist (n:ℤ) G)).range
 have st (n:ℕ):h n=h (n+1)+q n:=by
  have r:=mRK (twist (n:ℤ) G) (mS5 _ unit)
  rw[mSl] at r
  have le:=Submodule.finrank_le (mRH (twist (n:ℤ) G)).range
  rw[Module.finrank_pi] at le
  dsimp only[h,q]
  rw[show((n+1:ℕ):ℤ)-1=(n:ℤ) by omega]
  omega
 have decr:Antitone q:=antitone_nat_of_succ_le (by
  intro (n:ℕ)
  have r:=rank_mono (twist ((n+1:ℕ):ℤ) G)
  rw[mSl,show((n+1:ℕ):ℤ)-1=(n:ℤ) by omega] at r
  exact Nat.sub_le_sub_left r _)
 obtain⟨N,last⟩:=mR6 G unit
 have z:=countdown h q st decr ⟨N+1,by dsimp only[h];rwa[show((N+1:ℕ):ℤ)-1=(N:ℤ) by omega]⟩
 obtain⟨f0,f1,d,ed,chi⟩:=fCG G unit
 have old:=mRK G unit
 have rank:=LinearMap.finrank_range_of_inj inj
 have g0:twist 0 G=G:=by simp[twist]
 have neg:twist (-1) G=mSm G:=rfl
 have nd:=WithBot.coe_injective (ed.symm.trans deg)
 have start:h 0=s:=by
  change finrank k (H1 (mSm G))=s
  omega
 rw[start] at z
 change finrank k (H1 (twist ((s:ℤ)-1) G))=0 at z
 refine⟨z,?_⟩
 obtain⟨_,_,v,ev,idx⟩:=fCG (twist ((s:ℤ)-1) G) (mS5 _ unit)
 obtain⟨c,p,cn,repr⟩:=lD9 G.det ((Matrix.isUnit_iff_isUnit_det G).mp unit)
 have pval:p= -(s:ℤ):=WithBot.coe_injective ((degree_C_mul_T _ _ cn).symm.trans (repr ▸ deg))
 have dt:(twist ((s:ℤ)-1) G).det=LaurentPolynomial.C c*T (((s:ℤ)-1)*Fintype.card J+p):=by
  rw[twist,Matrix.det_smul,repr,T_pow,mul_left_comm,←T_add];congr 2<;>ring
 rw[dt,degree_C_mul_T _ _ cn] at ev
 have ev':((s:ℤ)-1)*Fintype.card J+p=v:=WithBot.coe_injective ev
 rw[z,Nat.cast_zero,sub_zero,←ev',pval] at idx
 exact_mod_cast (show(finrank k (H0 (twist ((s:ℤ)-1) G)):ℤ)+s=(Fintype.card J:ℤ)*s by rw[idx];ring)
end fAU.fDn
end
end Merged_R6960MarkedVerticalRank
section Merged_R6960MarkedVerticalCharts
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
namespace fAU.fDn
open fAR mRr LaurentPolynomial Polynomial Module Matrix Algebra
open scoped Polynomial Matrix BigOperators fAU.mRr
open fAU.fAR (lCj lCk)
open fAU.mRr (mRX)
variable{k E J:Type} [Field k][Field E][Algebra (RatFunc k) E][Fintype J][DecidableEq J]
local notation "jF" => algebraMap (RatFunc k) E
local notation "Tr" => lDX (k:=k) (E:=E)
local notation "Ord" => lCn (k:=k) (E:=E)
private theorem mRD(s:Bool)(b:Basis J (Polynomial k) (Ord s))(v:J→Laurent k):
  v∈fAU.fAR.lCj s↔ ∃x:Ord s,(lC4 s b).equivFun (lCo s x)=v:=by
 rw[fAU.fAR.lCk];constructor
 · rintro ⟨p,hp⟩;refine⟨b.equivFun.symm p,funext fun i=>?_⟩
   rw[Basis.equivFun_apply,lC7,←Basis.equivFun_apply,LinearEquiv.apply_symm_apply,hp]
 · rintro ⟨x,rfl⟩;exact⟨b.equivFun x,fun i=>by rw[Basis.equivFun_apply,Basis.equivFun_apply,lC7]⟩
variable(bf:Basis J (Polynomial k) (lCn (k:=k) (E:=E) false)) (bi:Basis J (Polynomial k) (lCn (k:=k) (E:=E) true))
def decode(bf:Basis J (Polynomial k) (lCn (k:=k) (E:=E) false)) (v:J→Laurent k):E:=
 ((lC4 (k:=k) (E:=E) false bf).equivFun.symm v).val
theorem mRO:Function.Injective (decode bf):=Subtype.val_injective.comp (lC4 false bf).equivFun.symm.injective
theorem mRM(v:J→Laurent k):v∈fCL k J↔decode bf v∈Ord false:=by
 rw[show fCL k J=fAU.fAR.lCj false from rfl,mRD false bf]
 constructor
 · rintro ⟨x,rfl⟩;unfold decode;rw[LinearEquiv.symm_apply_apply];exact x.property
 · intro h
   refine⟨⟨decode bf v,h⟩,?_⟩
   exact(congrArg (lC4 false bf).equivFun
    (show lCo false ⟨decode bf v,h⟩=(lC4 false bf).equivFun.symm v from Subtype.ext rfl)).trans
    ((lC4 false bf).equivFun.apply_symm_apply v)
private theorem mSX(a:ℤ):algebraMap (Laurent k) E (T a)=(jF RatFunc.X)^a:=by
 change jF (LaurentPolynomial.eval₂ RatFunc.C (Units.mk0 RatFunc.X RatFunc.X_ne_zero) (T a))=_
 rw[LaurentPolynomial.eval₂_T,Units.val_zpow_eq_zpow_val,map_zpow₀];rfl
theorem mRN(a:ℤ)(v:J→Laurent k):
  v∈fDi (twist a (lDm bf bi))↔
  (jF RatFunc.X)^(-a)*decode bf v∈Ord true:=by
 let bf':=(lC4 false bf).equivFun
 let bi':=(lC4 true bi).equivFun
 let G:=lDm bf bi
 have Xn:(jF RatFunc.X:E)≠0:=(map_ne_zero_iff _ (algebraMap (RatFunc k) E).injective).mpr RatFunc.X_ne_zero
 have trans (w:J→Laurent k):decode bf (twist a G *ᵥw)=(jF RatFunc.X)^a*((bi'.symm w:Tr):E):=by
  rw[twist,Matrix.smul_mulVec,lDn]
  change ((bf'.symm (T a•bf' (bi'.symm w)):Tr):E)=_
  rw[map_smul,LinearEquiv.symm_apply_apply,Subalgebra.coe_smul,Algebra.smul_def,mSX]
 constructor
 · rintro ⟨w,hw,rfl⟩
   obtain⟨u,eq⟩:=(mRD true bi w).mp hw
   change (jF RatFunc.X)^(-a)*decode bf (twist a G *ᵥ w)∈_
   rw[trans,←mul_assoc,←zpow_add₀ Xn,neg_add_cancel,zpow_zero,one_mul]
   change ((bi'.symm w:Tr):E)∈_
   rw[←eq,show bi'.symm ((lC4 true bi).equivFun (lCo true u))=lCo true u from bi'.symm_apply_apply _]
   exact u.property
 · intro h
   let u:Ord true:=⟨_,h⟩
   let w:=bi' (lCo true u)
   refine⟨w,(mRD true bi w).mpr ⟨u,rfl⟩,mRO bf ?_⟩
   change decode bf (twist a G *ᵥw)=_
   rw[trans,show bi'.symm w=lCo true u from bi'.symm_apply_apply _]
   change (jF RatFunc.X)^a*((jF RatFunc.X)^(-a)*decode bf v)=_
   rw[←mul_assoc,←zpow_add₀ Xn,add_neg_cancel,zpow_zero,one_mul]
theorem mSo[DecidableEq (RatFunc k)][FiniteDimensional (RatFunc k) E]
  (v:H0 (mSm (lDm bf bi))):v=0:=by
 letI:Algebra (Polynomial k) E:=((algebraMap (RatFunc k) E).comp (algebraMap (Polynomial k) (RatFunc k))).toAlgebra
 letI:IsScalarTower (Polynomial k) (RatFunc k) E:=IsScalarTower.of_algebraMap_eq (fun _=>rfl)
 let V:=mJO.mJG k
 letI:Algebra V E:=((algebraMap (RatFunc k) E).comp V.subtype).toAlgebra
 letI:IsScalarTower V (RatFunc k) E:=IsScalarTower.of_algebraMap_eq (fun _=>rfl)
 have fin:decode bf v.val∈Ord false:=(mRM bf _).mp v.property.1
 have inf:= (mRN bf bi (-1) v.val).mp v.property.2
 simp only[neg_neg,zpow_one] at inf
 have ifin:IsIntegral (Polynomial k) (decode bf v.val):=by
  obtain⟨p,mon,eq⟩:=fin
  refine⟨p,mon,?_⟩
  change p.eval₂ ((algebraMap (RatFunc k) E).comp (algebraMap (Polynomial k) (RatFunc k))) _=0
  change p.eval₂ ((algebraMap (Laurent k) E).comp (fBi false).toRingHom) _=0 at eq
  exact(show((algebraMap (Laurent k) E).comp (fBi false).toRingHom)=
    ((algebraMap (RatFunc k) E).comp (algebraMap (Polynomial k) (RatFunc k))) from
   RingHom.ext (fun r=>congrArg (algebraMap (RatFunc k) E) (RingHom.congr_fun mRr.mSC r))) ▸ eq
 have iinf:IsIntegral V (jF RatFunc.X*decode bf v.val):=by
  obtain⟨p,mon,root⟩:=inf
  refine⟨p.map (fAW.mLR k),mon.map _,?_⟩
  rw[eval₂_map]
  change p.eval₂ ((algebraMap V E).comp (fAW.mLR k)) _=0
  have eq:(algebraMap V E).comp (fAW.mLR k)=
    (algebraMap (Laurent k) E).comp (fBi true).toRingHom:=
   RingHom.ext (fun r=>(congrArg (algebraMap (RatFunc k) E) (RingHom.congr_fun mRr.mSD r)).symm)
  rw[eq];exact root
 have zero:=mJC.mMp _ ifin iinf
 apply Subtype.ext;apply mRO bf
 simpa[decode] using zero
set_option synthInstance.maxHeartbeats 200000 in
theorem mSp[DecidableEq (RatFunc k)][FiniteDimensional (RatFunc k) E]
  (s:ℕ)(deg:(lDm bf bi).det.degree=((-(s:ℤ):ℤ):WithBot ℤ)):
  finrank k (H0 (twist ((s:ℤ)-1) (lDm bf bi)))+s=Fintype.card J*s:=by
 apply(mS7 _ (lDo bf bi) s deg _).2
 apply LinearMap.ker_eq_bot.mp;apply LinearMap.ker_eq_bot'.mpr
 intro u hu
 let w:(mRH (lDm bf bi)).ker:=⟨u,hu⟩
 have e:=mRJ (lDm bf bi)
 have zero:=mSo bf bi (e.symm w)
 have iz:=congrArg e zero
 rw[LinearEquiv.apply_symm_apply,map_zero] at iz
 exact congrArg Subtype.val iz
end fAU.fDn
end
end Merged_R6960MarkedVerticalCharts
section Merged_R6960MarkedVerticalFunctions
set_option synthInstance.maxHeartbeats 200000
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000
namespace fAU.fDn
open fAR mRr LaurentPolynomial Polynomial Module Matrix Algebra Submodule
open scoped Polynomial Matrix BigOperators fAU.mRr
variable{k E J:Type} [Field k][Field E][Algebra (RatFunc k) E][Algebra k E][IsScalarTower k (RatFunc k) E]
 [Fintype J][DecidableEq J]
local notation "Ord" => lCn (k:=k) (E:=E)
local notation "jF" => algebraMap (RatFunc k) E
def mRL(bf:Basis J (Polynomial k) (Ord false)):(J→Laurent k)→ₗ[k]E where
 toFun:=decode bf
 map_add' x y:=congrArg Subtype.val ((lC4 false bf).equivFun.symm.map_add x y)
 map_smul' a v:=by
  rw[show a•v=(LaurentPolynomial.C a)•v from funext (fun i=>LaurentPolynomial.smul_eq_C_mul a (v i))]
  change ((lC4 false bf).equivFun.symm ((LaurentPolynomial.C a)•v)).val=_
  rw[map_smul,Subalgebra.coe_smul,Algebra.smul_def,Algebra.smul_def]
  change jF (mSz (LaurentPolynomial.C a))*_=(algebraMap k E a)*_
  rw[mSz,LaurentPolynomial.eval₂_C,IsScalarTower.algebraMap_apply k (RatFunc k) E]
  rfl
theorem mRP(bf:Basis J (Polynomial k) (Ord false))(bi:Basis J (Polynomial k) (Ord true))
  (a:ℤ)(v:E):
  (∃u:H0 (twist a (lDm bf bi)),decode bf u.val=v)↔
   v∈Ord false∧(jF RatFunc.X)^(-a)*v∈Ord true:=by
 constructor
 · rintro ⟨u,rfl⟩;exact⟨(mRM bf _).mp u.property.1,(mRN bf bi a _).mp u.property.2⟩
 · rintro ⟨hf,hi⟩
   let w:Ord false:=⟨v,hf⟩
   let u:=(lC4 false bf).equivFun (lCo false w)
   have value:decode bf u=v:=by unfold decode;rw[show(lC4 false bf).equivFun.symm u=lCo false w
    from (lC4 false bf).equivFun.symm_apply_apply _];rfl
   exact⟨⟨u,(mRM bf u).mpr (value.symm ▸ hf),(mRN bf bi a u).mpr (value.symm ▸ hi)⟩,value⟩
theorem mSY(bf:Basis J (Polynomial k) (Ord false))(bi:Basis J (Polynomial k) (Ord true))
  (a:ℤ){I:Type}(v:I→E)(h:∀i,v i∈Ord false∧(jF RatFunc.X)^(-a)*v i∈Ord true):
  finrank k (span k (Set.range v))≤finrank k (H0 (twist a (lDm bf bi))):=by
 let G:=twist a (lDm bf bi)
 let U:=fCL k J⊓fDi G
 let d:= (mRL bf).domRestrict U
 have fd:= (fCG G (by
  rw[Matrix.isUnit_iff_isUnit_det,show G.det=(T (R:=k) a)^Fintype.card J*(lDm bf bi).det from Matrix.det_smul ..]
  exact((isUnit_T a).pow _).mul ((Matrix.isUnit_iff_isUnit_det _).mp (lDo bf bi)))).1
 have:FiniteDimensional k U:=fd
 have le:span k (Set.range v)≤d.range:=span_le.mpr (fun _ ⟨i,eq⟩=>eq ▸ (mRP bf bi a _).mpr (h i))
 exact(Submodule.finrank_mono le).trans (LinearMap.finrank_range_le d)
end fAU.fDn
end
end Merged_R6960MarkedVerticalFunctions
section Merged_R6960MarkedGenericRuling
set_option synthInstance.maxHeartbeats 200000
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1550000
namespace fAU.fDn
open a6C (L)
open fAW (Scalar fAK)
open fAR mRr fAZ fA7 fA6 fD7
open Polynomial LaurentPolynomial Algebra Module Submodule Finset
open scoped Polynomial BigOperators fAU.mRr fAU.fDn
local instance mSH:DecidableEq Scalar:=Classical.decEq _
local instance mSF:DecidableEq fAK:=Classical.decEq _
local instance (priority:=2300) mSG:Algebra Scalar fAK:=RatFunc.instAlgebraOfPolynomial Scalar Scalar
variable{E J:Type} [Field E][Algebra fAK E]
local notation "λx" => (algebraMap (Laurent Scalar) E)
local notation "aE" => algebraMap fAK E
local notation "Ord" => lCn (k:=Scalar) (E:=E)
private theorem mRz(b:Bool)(c:Scalar):
  aE (RatFunc.C c)∈Ord b:=by
 let j:(Polynomial Scalar)→+*E:= (algebraMap (Laurent Scalar) E).comp (fBi b).toRingHom
 have co:j (Polynomial.C c)=aE (RatFunc.C c):=by
  have cc:fBi b (Polynomial.C c)=LaurentPolynomial.C c:=by
   cases b<;>simp[fBi,fBH,Polynomial.toLaurent_C,invert_C]
  change aE (mSz (fBi b (Polynomial.C c)))=_
  rw[cc,mSz,LaurentPolynomial.eval₂_C]
 letI:=j.toAlgebra
 exact co ▸ (isIntegral_algebraMap (A:=E) (x:=Polynomial.C c))
private theorem mRB(b:Bool)(p:fBf (b,false)):
  aE (p:fAK)∈Ord b:=by
 letI:Algebra (Polynomial Scalar) E:=((algebraMap (Laurent Scalar) E).comp (fBi b).toRingHom).toAlgebra
 let A:Subring fAK:=(Ord b).toSubring.comap (algebraMap fAK E)
 have le:fBf (b,false)≤A:=by
  apply Subring.closure_le.mpr
  rintro _ (⟨r,rfl⟩ | eq | eq)
  · exact mRz (E:=E) b (inner r)
  · change _=fBh b RatFunc.X at eq;subst_vars
    let j:(Polynomial Scalar)→+*E:= (algebraMap (Laurent Scalar) E).comp (fBi b).toRingHom
    letI:=j.toAlgebra
    have x:j Polynomial.X=aE (fBh b RatFunc.X):=by
     change aE (mSz (fBi b Polynomial.X))=_
     apply congrArg (algebraMap fAK E)
     cases b
     · exact(RingHom.congr_fun mRr.mSC _).trans RatFunc.algebraMap_X
     · exact(RingHom.congr_fun mRr.mSD _).trans (aeval_X _)
    change aE (fBh b RatFunc.X)∈Ord b
    rw[←x];exact isIntegral_algebraMap (A:=E) (x:=(Polynomial.X:(Polynomial Scalar)))
  · change _=fBh false fCc at eq;subst_vars
    exact mRz (E:=E) b _
 exact le p.property
private theorem mRT(b:Bool){v:E}(reg:IsIntegral (fBf (b,false)) v):
  v∈Ord b:=by
 let j:(Polynomial Scalar)→+*E:=(algebraMap (Laurent Scalar) E).comp (fBi b).toRingHom
 letI:=j.toAlgebra
 let R:=Ord b
 let l:(fBf (b,false))→+*R:=((algebraMap (fBf (b,false)) E).codRestrict R.toSubring (mRB b))
 obtain⟨p,mon,root⟩:=reg
 have overR:IsIntegral R v:=⟨p.map l,mon.map _,by rw[eval₂_map];exact root⟩
 exact isIntegral_trans _ overR
private theorem mSN(T:Finset L)(b:Bool):
  mQk E T (b,false)=aE (RatFunc.C ((algebraMap (Polynomial L) Scalar) (∏z∈T,(Polynomial.X-Polynomial.C z)))):=by
 classical
 rw[mQk,map_prod,map_prod,map_prod]
 apply Finset.prod_congr rfl;intro z _
 change aE (fCr (b,false) z:fAK)=_
 rw[fCs,show localFrame (b,false) true=1 from rfl,div_one]
 change aE (fCc-constants z)=_
 simp only[map_sub];rfl
theorem mR4(i:ℕ)(T:Finset L)(v:E)(regular:aga E i T v):
  v∈Ord false∧(aE RatFunc.X)^(-(i:ℤ))*v∈Ord true:=by
 classical
 let d:=(algebraMap (Polynomial L) Scalar) (∏z∈T,(Polynomial.X-Polynomial.C z))
 have dn:d≠0:=(map_ne_zero_iff _ (IsFractionRing.injective (Polynomial L) Scalar)).mpr
  (Finset.prod_ne_zero_iff.mpr (fun z _=>X_sub_C_ne_zero z))
 have both (b:Bool):(fr (b,false):E)⁻¹^i*v∈Ord b:=by
  letI:Algebra (Polynomial Scalar) E:=((algebraMap (Laurent Scalar) E).comp (fBi b).toRingHom).toAlgebra
  have h:=regular (b,false)
  change IsIntegral _ ((fr (b,false):E)⁻¹^i*(mQk E T (b,false)*v)) at h
  rw[mSN,mul_left_comm] at h
  have src:=mRT b h
  have result:=(Ord b).mul_mem (mRz b d⁻¹) src
  change aE (RatFunc.C d⁻¹)*(aE (RatFunc.C d)*_ )∈_ at result
  rwa[←mul_assoc,←map_mul,←map_mul,inv_mul_cancel₀ dn,map_one,map_one,one_mul] at result
 constructor
 · simpa[fr,localFrame,fBc] using both false
 · rw[zpow_neg,zpow_natCast,←inv_pow];exact both true
theorem mRw[FiniteDimensional fAK E][Fintype J][DecidableEq J]
  (bf:Basis J (Polynomial Scalar) (Ord false))(bi:Basis J (Polynomial Scalar) (Ord true))
  (s:ℕ)(positive:0<s)(deg:(lDm bf bi).det.degree=((-(s:ℤ):ℤ):WithBot ℤ))
  (U:Finset L)(m:ℕ)(v:Fin m→E)(regular:∀j,aga E (s-1) U (v j)):
  finrank Scalar (span Scalar (Set.range v))+s≤Fintype.card J*s:=by
 have sub:=mSY bf bi ((s-1:ℕ):ℤ) v (fun j=>mR4 (s-1) U _ (regular j))
 rw[show((s-1:ℕ):ℤ)=(s:ℤ)-1 by omega] at sub
 exact(Nat.add_le_add_right sub s).trans_eq (mSp bf bi s deg)
end fAU.fDn
end
end Merged_R6960MarkedGenericRuling
end Merged_R6960MarkedGenericRuling
section Merged_R6960MarkedZeroDegree
set_option synthInstance.maxHeartbeats 200000
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000
namespace fAU.fDn
open fAR mRr LaurentPolynomial Polynomial Module Matrix Algebra Submodule
open scoped Polynomial Matrix BigOperators fAU.mRr
variable{k E J:Type} [Field k][Field E][Algebra (RatFunc k) E][Algebra k E][IsScalarTower k (RatFunc k) E]
 [Fintype J][DecidableEq J][FiniteDimensional (RatFunc k) E][DecidableEq (RatFunc k)]
local notation "Ord" => lCn (k:=k) (E:=E)
private theorem mR5(bf:Basis J (Polynomial k) (Ord false))(bi:Basis J (Polynomial k) (Ord true))
  {v:E}(f:v∈Ord false)(h:v∈Ord true):IsIntegral k v:=by
 by_contra no
 have tr:Transcendental k v:=fun alg=>no alg.isIntegral
 let G:=twist 0 (lDm bf bi)
 let N:=finrank k (H0 G)+1
 let powers (n:Fin N):E:=v^n.val
 have poly:LinearIndependent k (fun n:Fin N=>(Polynomial.X:(Polynomial k))^n.val):=by
  have t:LinearIndependent k (fun a:ℕ=>(Polynomial.X:(Polynomial k))^a) :=by
   simpa only[Polynomial.coe_basisMonomials,Polynomial.X_pow_eq_monomial] using (Polynomial.basisMonomials k).linearIndependent
  exact t.comp Fin.val Fin.val_injective
 have inds:LinearIndependent k powers:=by
  have I:=poly.map' (aeval v).toLinearMap (LinearMap.ker_eq_bot_of_injective (transcendental_iff_injective.mp tr))
  simpa only[Function.comp_def,AlgHom.toLinearMap_apply,map_pow,aeval_X,powers] using I
 have count:=mSY bf bi 0 powers (by
  intro j
  refine⟨?_,?_⟩
  · letI:Algebra (Polynomial k) E:=((algebraMap (Laurent k) E).comp (fBi false).toRingHom).toAlgebra
    exact(Ord false).pow_mem f _
  · letI:Algebra (Polynomial k) E:=((algebraMap (Laurent k) E).comp (fBi true).toRingHom).toAlgebra
    rw[neg_zero,zpow_zero,one_mul];exact(Ord true).pow_mem h _)
 rw[finrank_span_eq_card inds,Fintype.card_fin] at count
 exact Nat.not_succ_le_self _ count
private theorem zero_coeff(f:(Polynomial k)):f.toLaurent.coeff (0:ℤ)=f.eval 0:=by
 rw[←Polynomial.coeff_zero_eq_eval_zero,LaurentPolynomial.coeff_toLaurent]
 exact Finsupp.mapDomain_apply_of_injective Nat.castEmbedding.injective _ 0
theorem mRG(bf:Basis J (Polynomial k) (Ord false))(bi:Basis J (Polynomial k) (Ord true))
  (deg:(lDm bf bi).det.degree=(0:WithBot ℤ)):
  ∃w:J→E,LinearIndependent (RatFunc k) w∧ ∀j,IsIntegral k (w j):=by
 classical
 let G:=lDm bf bi
 obtain⟨fd,_,d,ed,chi⟩:=lDp bf bi
 have dz:d=0:=WithBot.coe_injective (ed.symm.trans deg)
 have inj:Function.Injective (mRH G):=by
  apply LinearMap.ker_eq_bot.mp;apply LinearMap.ker_eq_bot'.mpr
  intro u hu
  let ker:(mRH G).ker:=⟨u,hu⟩
  let eq:=mRJ G
  have z:=congrArg eq (mSo bf bi (eq.symm ker))
  rw[LinearEquiv.apply_symm_apply,map_zero] at z;exact congrArg Subtype.val z
 have bound:=LinearMap.finrank_le_finrank_of_injective inj
 rw[Module.finrank_pi] at bound
 have size:finrank k (H0 G)=Fintype.card J:=by
  change (finrank k (H0 G):ℤ)-(finrank k (H1 G):ℤ)=_ at chi;omega
 let B:Basis J k (H0 G):=(Module.finBasisOfFinrankEq k _ size).reindex (Fintype.equivFin J).symm
 let u (i:J):Ord false:=⟨decode bf (B i).val,(mRM bf _).mp (B i).property.1⟩
 let M:=lCm bf u
 have coord (i j:J):(M i j).toLaurent=(B j).val i:=by
  have eq: lCo false (u j)=(lC4 false bf).equivFun.symm (B j).val:=Subtype.ext rfl
  rw[show(M i j).toLaurent=(lC4 false bf).equivFun (lCo false (u j)) i from
   (lC7 false bf (u j) i).symm,eq,LinearEquiv.apply_symm_apply]
 have cmp:(M.map (evalRingHom 0)).col=(mRH G)∘B:=by
  funext i j;change (M j i).eval 0=((B i).val j).coeff 0
  rw[←zero_coeff,coord]
 have indep:LinearIndependent k (M.map (evalRingHom 0)).col:=
  cmp ▸ B.linearIndependent.map' _ (LinearMap.ker_eq_bot_of_injective inj)
 have mn:M.det≠0:=by
  have n:=((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_cols_iff_isUnit.mp indep)).ne_zero
  intro z;apply n;rw[←show(evalRingHom (0:k)) M.det=(M.map (evalRingHom 0)).det from RingHom.map_det _ _,z,map_zero]
 let jpoly: (Polynomial k)→+*E:=(algebraMap (Laurent k) E).comp (fBi false).toRingHom
 letI:=jpoly.toAlgebra
 letI:IsScalarTower (Polynomial k) (RatFunc k) E:=IsScalarTower.of_algebraMap_eq (fun r=>
  congrArg (algebraMap (RatFunc k) E) (RingHom.congr_fun mRr.mSC r))
 have iu:LinearIndependent (Polynomial k) u:=by
  apply Fintype.linearIndependent_iff.mpr
  intro a h i
  have eq:M*ᵥa=0:=by
   funext t
   have st:=congrArg (fun x:Ord false=>bf.repr x t) h
   simpa only[map_sum,map_smul,map_zero,Finsupp.finsetSum_apply,Finsupp.smul_apply,
    smul_eq_mul,Finsupp.zero_apply,Matrix.mulVec,dotProduct,M,lCm,mul_comm,Pi.zero_apply] using st
  exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero mn eq) i
 let w (j:J):E:=(u j:E)
 have iw:LinearIndependent (Polynomial k) w:=iu.map' (Ord false).val.toLinearMap
  (LinearMap.ker_eq_bot_of_injective Subtype.val_injective)
 refine⟨w,(LinearIndependent.iff_fractionRing (Polynomial k) (RatFunc k)).mp iw,fun i=>?_⟩
 have g0:twist 0 G=G:=by simp[twist]
 have hi: (B i).val∈fDi (twist 0 G):=g0.symm ▸ (B i).property.2
 apply mR5 bf bi (u i).property
 simpa only[neg_zero,zpow_zero,one_mul] using (mRN bf bi 0 _).mp hi
end fAU.fDn
end
end Merged_R6960MarkedZeroDegree
section Merged_R6960MarkedConstantDescent
set_option synthInstance.maxHeartbeats 200000
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1650000
namespace fAU.fDn
open Polynomial Algebra Module Finset
open scoped Polynomial BigOperators
theorem mSZ{k F A H E I:Type} [Field k][Field F][Field A][Field H]
  [Field E][Algebra k F][Algebra F E][Algebra k E][IsScalarTower k F E][IsAlgClosed A][Fintype I]
  (j:F→+*H)(t:k→+*A)(n:A→+*H)(co:∀a,j (algebraMap k F a)=n (t a))
  (q:(Polynomial F))(ir:Irreducible q)(b:PowerBasis F E)(root:aeval b.gen q=0)
  (w:Basis I F E)(ints:∀i,IsIntegral k (w i)):(q.map j).Splits:=by
 classical
 let p:=q.map j
 let Ω:=p.SplittingField
 let inc:=algebraMap H Ω
 let h:=inc.comp j
 letI:Algebra F Ω:=h.toAlgebra
 apply Polynomial.Splits.of_splits_map_of_injective inc.injective (SplittingField.splits p)
 intro r hr
 have qr:(q.map j).eval₂ inc r=0:=by
  have hroot:=(Polynomial.mem_roots'.mp hr).2
  rwa[Polynomial.IsRoot,Polynomial.eval_map] at hroot
 have py:q.eval₂ h r=0:=by rwa[eval₂_map] at qr
 have sm:aeval r (minpoly F b.gen)=0:=by
  rw[←minpoly.eq_of_irreducible ir root,aeval_def,eval₂_mul]
  exact mul_eq_zero_of_left py _
 let ψ:=b.lift r sm
 have cf: (inc.comp n).comp t=ψ.toRingHom.comp (algebraMap k E):=by
  ext a
  change inc (n (t a))=ψ (algebraMap k E a)
  rw[IsScalarTower.algebraMap_apply k F E,ψ.commutes,←co];rfl
 have bk3 (i:I):ψ (w i)∈inc.range:=by
  obtain⟨u,um,uz⟩:=ints i
  have rt:((u.map t).map (inc.comp n)).IsRoot (ψ (w i)):=by
   rw[Polynomial.IsRoot,Polynomial.eval_map,eval₂_map,cf]
   exact(Polynomial.hom_eval₂ u (algebraMap k E) ψ.toRingHom (w i)).symm.trans
    ((congrArg ψ.toRingHom uz).trans (map_zero _))
  obtain⟨a,eq⟩:=(IsAlgClosed.splits (u.map t)).mem_range_of_isRoot ((um.map _).ne_zero) rt
  exact⟨n a,eq⟩
 rw[←b.lift_gen r sm,←w.sum_repr b.gen,map_sum]
 apply inc.range.sum_mem;intro i _
 rw[Algebra.smul_def,map_mul,ψ.commutes]
 exact inc.range.mul_mem ⟨j (w.repr b.gen i),rfl⟩ (bk3 i)
open a6C (L)
open fAW (Scalar fAK)
open mJL (Fn Seed toSeed mJE)
open fA2 (view ordinate Curve)
open scoped fAU.fDn
local instance (priority:=2200) mRQ:Algebra Scalar fAK:=RatFunc.instAlgebraOfPolynomial Scalar Scalar
def mR0:fAK≃+*Fn Scalar:=(IsLocalization.algEquiv (nonZeroDivisors (Polynomial Scalar)) fAK (Fn Scalar)).toRingEquiv
theorem mRt{E I:Type} [Field E][Algebra fAK E][Fintype I][Nonempty I]
  (P:fDl.fDq)(ir:Irreducible P)(pos:0<P.natDegree)(b:PowerBasis fAK E)
  (root:aeval b.gen ((toSeed P).map (algebraMap (Polynomial Scalar) fAK))=0)
  (w:I→E)(li:LinearIndependent fAK w)(size:Fintype.card I=finrank fAK E)
  (ints:∀i,IsIntegral Scalar (w i)):mJE P:=by
 let A:=AlgebraicClosure Scalar
 let c:=mJL.mM5 (F:=Scalar) (E:=A)
 let j:=c.comp mR0.toRingHom
 let n: A→+*Fn A:=(mJL.incl A).comp Polynomial.C
 let B:=basisOfLinearIndependentOfCardEqFinrank li size
 have bEq (i:I):B i=w i:=congrFun (coe_basisOfLinearIndependentOfCardEqFinrank li size) i
 have dSF (p:(Polynomial Scalar)):mR0 (algebraMap (Polynomial Scalar) fAK p)=mJL.incl Scalar p:=
  (IsLocalization.algEquiv (nonZeroDivisors (Polynomial Scalar)) fAK (Fn Scalar)).commutes p
 have mapEq:j.comp (algebraMap (Polynomial Scalar) fAK)=mJL.base (F:=Scalar) (E:=A):=by
  apply RingHom.ext;intro p
  change c (mR0 ((algebraMap (Polynomial Scalar) fAK) p))=_
  rw[dSF];exact mJL.mM6 p
 have co (a:Scalar):j (algebraMap Scalar fAK a)=n (algebraMap Scalar A a):=by
  change j (RatFunc.C a)=_
  rw[←RatFunc.algebraMap_C]
  have eq:=DFunLike.congr_fun mapEq (Polynomial.C a)
  exact eq.trans (congrArg (mJL.incl A) (Polynomial.map_C (algebraMap Scalar A)))
 have pi:=mJL.toSeed_irreducible ir pos
 have qp:Irreducible ((toSeed P).map (algebraMap (Polynomial Scalar) fAK)):=
  (pi.isPrimitive (by rw[mJL.toSeed_degree];omega)).irreducible_iff_irreducible_map_fraction_map.mp pi
 have split:=mSZ j (algebraMap Scalar A) n co _ qp b root B (fun i=>bEq i ▸ ints i)
 rw[Polynomial.map_map,mapEq] at split
 exact split
end fAU.fDn
end
end Merged_R6960MarkedConstantDescent
section Merged_R6960MarkedVerticalProfile
section Merged_R6960CollisionMarkedGenericCoordinates
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 18000
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency.types false
namespace fAU.fDk
noncomputable section
open a6C (L)
open fAW (Scalar fAK)
open fAZ fA6
open fDn (mNV mNY mNZ mNW)
open Polynomial lBX fAR
open scoped Polynomial
open fAU.fAR (lCl)
open fAU.fDk (mRn mRp)
open fAU.fDk (mP1 mP5 mP7 mP6)
private def mSq(j:Bool):fAK→+*fAK:=
 if j then RingHom.id _ else mNV.toRingHom
private theorem mSr(j:Bool)(r:L):
  mSq j (constants r)=constants r:=by
 cases j
 · exact mNW r
 · rfl
private theorem mSt(j:Bool):mSq j fCc=coordinate j:=by
 cases j
 · exact mNZ
 · rfl
private theorem mSs(j:Bool):mSq j RatFunc.X=coordinate (!j):=by
 cases j
 · exact mNY
 · rfl
private theorem mRS(j:Bool):
  (fAU.fDk.mRn j false).comp Polynomial.C=
   (mSq j).comp RatFunc.C:=by
 let U:=(Polynomial L)
 let A:=mQ6 L
 let R:=mQ5 L
 let d:=algebraMap U Scalar
 have poly:(fAU.fDk.mP1 j false).comp Polynomial.C=
   ((mSq j).comp RatFunc.C).comp d:=by
  apply Polynomial.ringHom_ext
  · intro r
    change fAU.fDk.mP1 j false (Polynomial.C (Polynomial.C r))=
     mSq j (constants r)
    rw[fAU.fDk.mP5,mSr]
  · change fAU.fDk.mP1 j false (Polynomial.C Polynomial.X)=
     mSq j fCc
    rw[fAU.fDk.mP6,mSt]
 apply IsFractionRing.ringHom_ext (A:=U)
 intro a
 change fAU.fDk.mRn j false (Polynomial.C (d a))=
  mSq j (RatFunc.C (d a))
 have h:(Polynomial.C (d a):R)=(Polynomial.C a:A).map d:=(map_C d).symm
 rw[h]
 have q:=fAU.fDk.mRp j false (Polynomial.C a)
 have e:=DFunLike.congr_fun poly a
 exact q.trans e
theorem mRY(j:Bool):
  (mRj j).toRingHom.comp (mRf L)=
   (mSq j).comp (mRr.mSz (k:=Scalar)):=by
 let A:=mQ5 L
 let R:=Laurent Scalar
 let S:=Submonoid.powers (Polynomial.X:A)
 let:Algebra A R:=(fBi (k:=Scalar) false).toRingHom.toAlgebra
 let:IsLocalization S R:=fAU.fAR.lCl false
 apply IsLocalization.ringHom_ext S
 apply Polynomial.ringHom_ext
 · intro r
   change (fAU.fDk.mRn j false) (Polynomial.C r)=
    mSq j (mRr.mSz (fBi false (Polynomial.C r)))
   rw[show mRr.mSz (fBi false (Polynomial.C r))=
    algebraMap (Polynomial Scalar) fAK (Polynomial.C r) from
     DFunLike.congr_fun mRr.mSC _,RatFunc.algebraMap_C]
   exact DFunLike.congr_fun (mRS j) r
 · change (fAU.fDk.mRn j false) (Polynomial.X:A)=
    mSq j (mRr.mSz (fBi false (Polynomial.X:A)))
   rw[show mRr.mSz (fBi false (Polynomial.X:A))=
    algebraMap (Polynomial Scalar) fAK Polynomial.X from
     DFunLike.congr_fun mRr.mSC _,RatFunc.algebraMap_X,mSs]
   have hx:=fAU.fDk.mRp j false (Polynomial.X:mQ6 L)
   change fAU.fDk.mRn j false
    ((Polynomial.X:mQ6 L).map (algebraMap (Polynomial L) Scalar))=_ at hx
   rw[map_X,fAU.fDk.mP7] at hx
   exact hx
variable{E:Type} [Field E][Algebra fAK E]
theorem mR2:
  mRi (E:=E) true=mRr.mSA (k:=Scalar) (E:=E):=by
 unfold mRi mRr.mSA
 apply congrArg RingHom.toAlgebra
 apply RingHom.ext
 intro r
 exact congrArg (algebraMap fAK E) (DFunLike.congr_fun (mRY true) r)
theorem mR1:
  mRi (E:=E) false=
   (((algebraMap fAK E).comp mNV.toRingHom).comp
    (mRr.mSz (k:=Scalar))).toAlgebra:=by
 unfold mRi
 apply congrArg RingHom.toAlgebra
 apply RingHom.ext
 intro r
 exact congrArg (algebraMap fAK E) (DFunLike.congr_fun (mRY false) r)
end
end fAU.fDk
end Merged_R6960CollisionMarkedGenericCoordinates
end Merged_R6960MarkedVerticalProfile
section Merged_R6960MarkedAllLabels
section Merged_R6960MarkedAllLabels
set_option synthInstance.maxHeartbeats 200000
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace fAU.fDn
open a6C (L)
open fAW (fAK Scalar)
open fD7 fA7 fDk fA0 Polynomial Finset Module Submodule
open scoped Polynomial BigOperators fAU.fDn fAU.fA7
variable{E:Type} [Field E][Algebra fAK E][FiniteDimensional fAK E][Algebra.IsSeparable fAK E]
theorem mRx[DecidableEq L](p:ℕ)[CharP L p][CharP Scalar p](P:fDl.fDq)
  (pn:fDH P≠0)(lo:3≤P.natDegree)(hi:P.natDegree<p)(v:ℕ)(vp:0<v)
  (b:PowerBasis fAK E)(dim:b.dim=P.natDegree)
  (root:let:Algebra (Plane L) E:=mOz false;aeval b.gen (fDH P)=0)
  (s t:ℕ)(positive:0<s)(tame:2*s<p)(alZ:t≤(P.natDegree-1)*v)(agK:ajS E (s-1) (s+s*t))
  (δf δi:Plane L)(nf:δf≠0)(ni:δi≠0)
  (df:mPH (E:=E) false=Ideal.span {δf}) (di:mPH (E:=E) true=Ideal.span {δi})
  (xc:fDl.height δf≤2*s)(zc:δf.natDegree≤2*t)(tail:((Bivariate.swap δi).trailingCoeff).natDegree≤2*t)
  (S:Finset L)(word:L→ Polynomial L)(aqL:∀z∈S,fA2.fDo P z (word z))
  (vertical:∀(U:Finset L)(m:ℕ)(v:Fin m→E),(∀j,aga E (s-1) U (v j))→
   finrank Scalar (span Scalar (Set.range v))+s≤P.natDegree*s):
  S.card≤rate P.natDegree*v+(P.natDegree-1)*P.natDegree:=by
 classical
 let B:=(Bivariate.swap δi).trailingCoeff
 have bn:B≠0:=trailingCoeff_nonzero_iff_nonzero.mpr ((map_ne_zero_iff _ Bivariate.swap.injective).mpr ni)
 let D:=(Polynomial.X:(Polynomial L))*B
 have dn:D≠0:=mul_ne_zero Polynomial.X_ne_zero bn
 let bad:=D.roots.toFinset
 let U:=S\bad
 have valid (z:L) (hz:z∈U):z≠0∧B.eval z≠0:=by
  have no:= (Finset.mem_sdiff.mp hz).2
  have noeval:D.eval z≠0:=fun h=>no (Multiset.mem_toFinset.mpr ((mem_roots dn).mpr h))
  rw[show D=Polynomial.X*B from rfl,eval_mul,eval_X] at noeval
  exact mul_ne_zero_iff.mp noeval
 have good:=mQO (E:=E) p P pn (by omega) hi b dim root s t positive tame agK δf δi nf ni df di xc zc U
  (fun z hz=>(valid z hz).1) word (fun z hz=>aqL z (Finset.mem_sdiff.mp hz).1)
  (fun z hz=>(valid z hz).2) (vertical U)
 have exceptions:bad.card≤1+2*t:=
  (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (by
   rw[show D=Polynomial.X*B from rfl,natDegree_mul Polynomial.X_ne_zero bn,natDegree_X]
   exact Nat.add_le_add_left tail 1))
 have ae1:S.card≤9*P.natDegree*t+P.natDegree*(P.natDegree-1)+(1+2*t):=
  Finset.card_le_card_sdiff_add_card.trans (Nat.add_le_add good exceptions)
 let e:=P.natDegree
 have base:1≤(2*e-1)*v:=Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (by dsimp[e];omega) vp.ne')
 have mSy:rate e=(9*e+2)*(e-1)+(2*e-1):=by unfold rate;omega
 have charge:9*e*t+e*(e-1)+(1+2*t)=(9*e+2)*t+1+(e-1)*e:=by ring
 change S.card≤rate e*v+(e-1)*e
 change S.card≤9*e*t+e*(e-1)+(1+2*t) at ae1
 rw[charge] at ae1
 rw[mSy,Nat.add_mul,Nat.mul_assoc]
 exact ae1.trans (Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left _ alZ) base) _)
end fAU.fDn
end
end Merged_R6960MarkedAllLabels
end Merged_R6960MarkedAllLabels
section Merged_R6960MarkedProtocol
section Merged_R6960CollisionMarkedRootTransport
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 18000
set_option maxHeartbeats 2300000
set_option backward.isDefEq.respectTransparency.types false
namespace fAU.fDk
noncomputable section
open a6C (L)
open fAW (Scalar fAK)
open fA0 fA7 fAY Polynomial
open scoped Polynomial fAU.fAW
open fAU.fAY (mML)
variable{E:Type} [Field E][Algebra fAK E]
theorem mSx(P:fDl.fDq)(α:E)
  (root:aeval α ((mJL.toSeed P).map (algebraMap (Polynomial Scalar) fAK))=0):
  let:Algebra (Plane L) E:=mOz false
  aeval α (fDH P)=0:=by
 let A:=Plane L
 let:Algebra A E:=mOz false
 let i:=Polynomial.mapRingHom (algebraMap (Polynomial L) Scalar)
 let j:=algebraMap (Polynomial Scalar) fAK
 let k:=algebraMap fAK E
 have co:(algebraMap A E).comp (Bivariate.swap (R:=L)).toRingHom=
   (k.comp j).comp i:=by
  apply RingHom.ext
  intro p
  change k ((oriented true false (Bivariate.swap p)):fAK)=k (j (i p))
  have x:((oriented true false (Bivariate.swap p)):fAK)=
    fB1 (false,false) p:=by
   change fB1 (false,false) (Bivariate.swap (Bivariate.swap p))=_
   rw[Bivariate.swap_swap_apply]
  rw[x,fAU.fAY.mML]
  rfl
 change (P.map Bivariate.swap.toRingHom).eval₂ (algebraMap A E) α=0
 rw[eval₂_map,co]
 change ((P.map i).map j).eval₂ k α=0 at root
 rw[eval₂_map,eval₂_map] at root
 exact root
end
end fAU.fDk
end Merged_R6960CollisionMarkedRootTransport
end Merged_R6960MarkedProtocol
end
