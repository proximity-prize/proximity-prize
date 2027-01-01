import ProximityPrize.SubmissionLower.SliceChartBase
import ProximityPrize.SubmissionLower.SliceBox
set_option linter.all false

set_option Elab.async false

set_option autoImplicit false
section
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
section
set_option autoImplicit true
section
set_option maxHeartbeats 800000
namespace K1_14_2_4_1_4
noncomputable section
open K1 K1_14 K1_14_2 K1_14_2_4 K1_14_2_4_1
open scoped Polynomial
variable{C₀:ConstantSeeds} [Fact (Irreducible C₀)]{J:Ideal RootAmbient}{g n:ℕ}
theorem baseEmbedding_injective{R:PrimitiveRoot C₀ J g}(A:CoefficientChart R n):
  Function.Injective (baseEmbedding (C₀:=C₀) A):=
 Ideal.kerLiftAlg_injective _
theorem originalEmbedding_injective(R:PrimitiveRoot C₀ J g):
  Function.Injective (originalEmbedding (C₀:=C₀) R):=by
 apply(injective_iff_map_eq_zero (originalEmbedding (C₀:=C₀) R)).mpr
 intro a ha
 obtain⟨f,rfl⟩:=Ideal.Quotient.mk_surjective a
 change AdjoinRoot.mk (rootPolynomial (C₀:=C₀) R) (genericRootMap C₀ f)=0 at ha
 apply Ideal.Quotient.eq_zero_iff_mem.mpr
 rw[R.contraction]
 exact(Ideal.Quotient.eq_zero_iff_mem (I:=Ideal.span {rootPolynomial (C₀:=C₀) R})).mp ha
theorem imageEmbedding_injective{R:PrimitiveRoot C₀ J g}(A:CoefficientChart R n):
  Function.Injective (imageEmbedding (C₀:=C₀) A):=by
 apply(injective_iff_map_eq_zero (imageEmbedding (C₀:=C₀) A)).mpr
 intro a ha
 obtain⟨f,rfl⟩:=Ideal.Quotient.mk_surjective a
 change AdjoinRoot.mk (rootPolynomial (C₀:=C₀) R) (chartRootMap (C₀:=C₀) A f)=0 at ha
 exact Ideal.Quotient.eq_zero_iff_mem.mpr
  ((Ideal.Quotient.eq_zero_iff_mem (I:=Ideal.span {rootPolynomial (C₀:=C₀) R})).mp ha)
scoped instance baseDomain {R : PrimitiveRoot C₀ J g} (A : CoefficientChart R n) :
  IsDomain (BaseRing (C₀:=C₀) A):=
 Function.Injective.isDomain _ (baseEmbedding_injective A)
theorem root_degree(R:PrimitiveRoot C₀ J g):
  Module.finrank (ConstantSeedX C₀) (RootField (C₀:=C₀) R)=g:=by
 change Module.finrank (ConstantSeedX C₀)
  ((Polynomial (ConstantSeedX C₀)) ⧸ Ideal.span {rootPolynomial (C₀:=C₀) R})=g
 rw[finrank_quotient_span_eq_natDegree]
 exact(Polynomial.natDegree_map_eq_of_injective
  (IsFractionRing.injective (Polynomial (ConstantSeedField C₀)) (ConstantSeedX C₀)) R.equation).trans R.degree
scoped instance rootFinite (R : PrimitiveRoot C₀ J g) :
  Module.Finite (ConstantSeedX C₀) (RootField (C₀:=C₀) R):=
 (AdjoinRoot.powerBasis R.irreducible.ne_zero).finite
private theorem mem_from_fractionRing{D F E:Type} [CommRing D][IsDomain D]
  [Field F][Field E][Algebra D F][IsFractionRing D F]
  (f:F →+* E)(S:Subfield E)(h:∀d,f (algebraMap D F d)∈S)(x:F):
  f x∈S:=by
 obtain⟨a,b,_,rfl⟩:=IsFractionRing.div_surjective D x
 rw[map_div₀]
 exact S.div_mem (h a) (h b)
private theorem extendX_C(C₀:ConstantSeeds)[Fact (Irreducible C₀)](a:L):
  extendX C₀ (algebraMap L FX a)=insertConstant C₀ (constToSeed C₀ a):=by
 rw[IsScalarTower.algebraMap_apply L (Polynomial L) FX]
 unfold extendX IsFractionRing.map
 rw[IsLocalization.map_eq]
 simp[insertConstant,insertX]
private theorem extendX_X(C₀:ConstantSeeds)[Fact (Irreducible C₀)]:
  extendX C₀ (algebraMap (Polynomial L) FX Polynomial.X)=insertX C₀ Polynomial.X:=by
 unfold extendX IsFractionRing.map
 rw[IsLocalization.map_eq]
 simp[insertX]
private theorem mem_seedField{E:Type} [Field E](f:ConstantSeedX C₀ →+* E)
  (S:Subfield E)(hfx:∀x,f (extendX C₀ x)∈S)
  (hseed:∀i,f (insertConstant C₀ (seedCoordinate C₀ i))∈S)
  (x:ConstantSeedX C₀):f x∈S:=by
 refine mem_from_fractionRing (D:=(Polynomial (ConstantSeedField C₀))) f S (fun q=> ?_) x
 change (f.comp (insertX C₀)) q∈S
 have hconst (a:ConstantSeedField C₀):(f.comp (insertConstant C₀)) a∈S:=by
  refine mem_from_fractionRing (D:=ConstantSeedRing C₀) (f.comp (insertConstant C₀)) S (fun b=> ?_) a
  obtain⟨q,rfl⟩:=Ideal.Quotient.mk_surjective b
  let e:=(f.comp (insertConstant C₀)).comp
   ((algebraMap (ConstantSeedRing C₀) (ConstantSeedField C₀)).comp
    (Ideal.Quotient.mk (constantIdeal C₀)))
  change e q∈S
  induction q using MvPolynomial.induction_on with
  | C a=>
   change f (insertConstant C₀ (constToSeed C₀ a))∈S
   rw[←extendX_C]
   exact hfx _
  | add p q hp hq=>exact(map_add e p q).symm ▸ S.add_mem hp hq
  | mul_X p i hp=>
   rw[map_mul]
   exact S.mul_mem hp (hseed i)
 induction q using Polynomial.induction_on' with
 | add p q hp hq=>exact(map_add (f.comp (insertX C₀)) p q).symm ▸ S.add_mem hp hq
 | monomial i a=>
  rw[←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow]
  exact S.mul_mem (hconst a) (S.pow_mem (by
   change f (insertX C₀ Polynomial.X)∈S
   rw[←extendX_X]
   exact hfx _) _)
private def fractionExtension {D M : Type} [CommRing D] [IsDomain D] [Field M]
    (f : D →+* M) (hf : Function.Injective f) :
    let _ := f.toAlgebra
    FractionRing D →ₐ[D] M := by
  let _ : Algebra D M := f.toAlgebra
  exact { toRingHom := IsFractionRing.lift (g := f) hf
          commutes' := IsFractionRing.lift_algebraMap (K := FractionRing D) (g := f) hf }
private theorem fractionExtension_apply{D M:Type} [CommRing D][IsDomain D][Field M]
  (f:D →+* M)(hf:Function.Injective f)(x:D):
  fractionExtension f hf (algebraMap D (FractionRing D) x)=f x:=
 IsFractionRing.lift_algebraMap (K:=FractionRing D) (g:=f) hf x
private theorem fractionRing_of_generators{D M:Type} [CommRing D][IsDomain D][Field M]
  (f:D →+* M)(hf:Function.Injective f)
  (h:∀S:Subfield M,(∀x:D,f x∈S)→ ∀x:M,x∈S):
  let _:=f.toAlgebra
  IsFractionRing D M:=by
 let _:Algebra D M:=f.toAlgebra
 let φ:FractionRing D →ₐ[D] M:=fractionExtension f hf
 have hφ:Function.Surjective φ:=by
  intro z
  exact h φ.toRingHom.fieldRange
   (fun x=>⟨algebraMap D (FractionRing D) x,fractionExtension_apply f hf x⟩) z
 exact IsFractionRing.of_algEquiv (AlgEquiv.ofBijective φ ⟨φ.injective,hφ⟩)
private theorem tower_of_embedding{k A B:Type} [Field k][CommRing A][CommRing B]
  [Algebra k A][Algebra k B](f:A →ₐ[k] B):
  @IsScalarTower k A B inferInstance f.toRingHom.toAlgebra.toSMul inferInstance:=by
 let _:Algebra A B:=f.toRingHom.toAlgebra
 exact IsScalarTower.of_algebraMap_eq fun x=>(f.commutes x).symm
abbrev baseAlgebra{R:PrimitiveRoot C₀ J g} (A:CoefficientChart R n):
  Algebra (BaseRing (C₀:=C₀) A) (ConstantSeedX C₀):=(baseEmbedding (C₀:=C₀) A).toRingHom.toAlgebra
theorem baseTower{R:PrimitiveRoot C₀ J g}(A:CoefficientChart R n):
  @IsScalarTower FX (BaseRing (C₀:=C₀) A) (ConstantSeedX C₀)
   (inferInstance:Algebra FX (BaseRing (C₀:=C₀) A)).toSMul (baseAlgebra A).toSMul
   (seedXAlgebra C₀).toSMul:=
 tower_of_embedding (k:=FX) (A:=BaseRing (C₀:=C₀) A) (B:=ConstantSeedX C₀) (baseEmbedding (C₀:=C₀) A)
theorem baseEmbedding_mk{R:PrimitiveRoot C₀ J g}(A:CoefficientChart R n)
  (f:ChartBaseRing n):
  baseEmbedding (C₀:=C₀) A (Ideal.Quotient.mk (chartBase (C₀:=C₀) A) f)=chartBaseMap (C₀:=C₀) A f:=rfl
theorem baseFractionRing{R:PrimitiveRoot C₀ J g}(A:CoefficientChart R n):
  let _:=baseAlgebra A
  IsFractionRing (BaseRing (C₀:=C₀) A) (ConstantSeedX C₀):=by
 let m:BaseRing (C₀:=C₀) A →+* ConstantSeedX C₀:=(baseEmbedding (C₀:=C₀) A).toRingHom
 have hm:Function.Injective m:=baseEmbedding_injective A
 refine fractionRing_of_generators (D:=BaseRing (C₀:=C₀) A) (M:=ConstantSeedX C₀) m hm ?_
 intro S hS x
 have hmem (b:BaseRing (C₀:=C₀) A):baseEmbedding (C₀:=C₀) A b∈S:=hS b
 change (RingHom.id (ConstantSeedX C₀)) x∈S
 apply mem_seedField (C₀:=C₀) (RingHom.id _) S _ _ x
 · intro a
   simpa[baseEmbedding_mk,chartBaseMap] using
    hmem (Ideal.Quotient.mk (chartBase (C₀:=C₀) A) (MvPolynomial.C a))
 · intro i
   simpa[baseEmbedding_mk,chartBaseMap] using
    hmem (Ideal.Quotient.mk (chartBase (C₀:=C₀) A) (MvPolynomial.X (Sum.inl i)))
theorem originalDomain(R:PrimitiveRoot C₀ J g):IsDomain (RootAmbient ⧸ J):=
 Function.Injective.isDomain _ (originalEmbedding_injective R)
abbrev originalAlgebra(R:PrimitiveRoot C₀ J g):
  Algebra (RootAmbient ⧸ J) (RootField (C₀:=C₀) R):=(originalEmbedding (C₀:=C₀) R).toRingHom.toAlgebra
theorem originalFractionRing(R:PrimitiveRoot C₀ J g):
  let _:=originalAlgebra R
  IsFractionRing (RootAmbient ⧸ J) (RootField (C₀:=C₀) R):=by
 let B:=RootAmbient ⧸ J
 let E:=RootField (C₀:=C₀) R
 have:IsDomain B:=originalDomain R
 let m:B →+* E:=(originalEmbedding (C₀:=C₀) R).toRingHom
 have hm:Function.Injective m:=originalEmbedding_injective R
 refine fractionRing_of_generators (D:=B) (M:=E) m hm ?_
 intro S hS z
 have hmem (x:B):originalEmbedding (C₀:=C₀) R x∈S:=hS x
 have hconstants (x:ConstantSeedX C₀):AdjoinRoot.of (rootPolynomial (C₀:=C₀) R) x∈S:=by
  apply mem_seedField (AdjoinRoot.of (rootPolynomial (C₀:=C₀) R)) S _ _ x
  · intro a
    simpa[originalEmbedding,genericRootMap] using
     hmem (Ideal.Quotient.mk J (MvPolynomial.C a))
  · intro i
    fin_cases i
    · simpa[originalEmbedding,genericRootMap] using
       hmem (Ideal.Quotient.mk J (MvPolynomial.X (0:Fin 3)))
    · simpa[originalEmbedding,genericRootMap] using
       hmem (Ideal.Quotient.mk J (MvPolynomial.X (1:Fin 3)))
 have hY:AdjoinRoot.mk (rootPolynomial (C₀:=C₀) R) Polynomial.X∈S:=by
  simpa[originalEmbedding,genericRootMap] using
   hmem (Ideal.Quotient.mk J (MvPolynomial.X (2:Fin 3)))
 obtain⟨q,rfl⟩:=AdjoinRoot.mk_surjective z
 change AdjoinRoot.mk (rootPolynomial (C₀:=C₀) R) q∈S
 induction q using Polynomial.induction_on' with
 | add p q hp hq=>exact(map_add (AdjoinRoot.mk (rootPolynomial (C₀:=C₀) R)) p q).symm ▸ S.add_mem hp hq
 | monomial i a=>
  rw[←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,AdjoinRoot.mk_C]
  exact S.mul_mem (hconstants a) (S.pow_mem hY i)
private theorem trdeg_eq_of_finite_embedding{k A B:Type} [Field k][CommRing A]
  [CommRing B][IsDomain A][IsDomain B][Algebra k A][Algebra k B]
  (f:A →ₐ[k] B)(hi:Function.Injective f)(hf:f.Finite):
  Algebra.trdeg k B=Algebra.trdeg k A:=by
 let _:Algebra A B:=f.toRingHom.toAlgebra
 have:IsScalarTower k A B:=IsScalarTower.of_algebraMap_eq fun x=>(f.commutes x).symm
 have:FaithfulSMul A B:=(faithfulSMul_iff_algebraMap_injective A B).mpr hi
 have:Module.Finite A B:=hf
 have:Algebra.IsAlgebraic A B:=Algebra.IsIntegral.isAlgebraic
 rw[←trdeg_add_eq k A (A:=B),trdeg_eq_zero (R:=A) (A:=B),add_zero]
private theorem trdeg_eq_hilbert_degree{k σ:Type} [Field k][Finite σ]
  (I:Ideal (MvPolynomial σ k))[I.IsPrime]:
  Algebra.trdeg k (MvPolynomial σ k ⧸ I) =
   ((MvPolynomial.affineHilbertPolynomial I).natDegree:Cardinal):=by
 let B:=MvPolynomial σ k ⧸ I
 obtain⟨d,f,hfinj,hf⟩:=exists_finite_inj_algHom_of_fg k B
 rw[trdeg_eq_of_finite_embedding f hfinj hf,
  MvPolynomial.natDegree_affineHilbertPolynomial_eq_card_of_finite_of_injective f hf hfinj,
  Nat.card_fin]
 simp[MvPolynomial.trdeg_of_isDomain]
theorem image_dimension{R:PrimitiveRoot C₀ J g}(A:CoefficientChart R n)
  (hd:(MvPolynomial.affineHilbertPolynomial (chartBase (C₀:=C₀) A)).natDegree≤1):
  (MvPolynomial.affineHilbertPolynomial (chartSource (C₀:=C₀) A)).natDegree≤1:=by
 let B:=BaseRing (C₀:=C₀) A
 let F:=ConstantSeedX C₀
 let E:=RootField (C₀:=C₀) R
 have:(chartBase (C₀:=C₀) A).IsPrime:=RingHom.ker_isPrime (chartBaseMap (C₀:=C₀) A)
 have:(chartSource (C₀:=C₀) A).IsPrime:=(Ideal.Quotient.isDomain_iff_prime (chartSource (C₀:=C₀) A)).mp
  (Function.Injective.isDomain _ (imageEmbedding_injective A))
 let _:Algebra B F:=baseAlgebra A
 let _:SMul B F:=(baseAlgebra A).toSMul
 let _:SMul FX B:=(inferInstance:Algebra FX B).toSMul
 let _:SMul FX F:=(seedXAlgebra C₀).toSMul
 have:IsScalarTower FX B F:=baseTower A
 have:IsFractionRing B F:=baseFractionRing A
 have:FaithfulSMul B F:=(faithfulSMul_iff_algebraMap_injective B F).mpr (baseEmbedding_injective A)
 have:FaithfulSMul FX F:=(faithfulSMul_iff_algebraMap_injective FX F).mpr (extendX C₀).injective
 have:Algebra.IsAlgebraic B F:=IsLocalization.isAlgebraic F (nonZeroDivisors B)
 have:Module.Finite F E:=rootFinite R
 have:Algebra.IsAlgebraic F E:=Algebra.IsAlgebraic.of_finite F E
 have h:Algebra.trdeg FX (SourceRing n ⧸ chartSource (C₀:=C₀) A)≤Algebra.trdeg FX E:=
  trdeg_le_of_injective (imageEmbedding (C₀:=C₀) A) (imageEmbedding_injective A)
 rw[←trdeg_add_eq FX F (A:=E), ←trdeg_add_eq FX B (A:=F),
  trdeg_eq_zero (R:=B) (A:=F),trdeg_eq_zero (R:=F) (A:=E),
  add_zero,add_zero,trdeg_eq_hilbert_degree (chartSource (C₀:=C₀) A),
  show Algebra.trdeg FX B=Algebra.trdeg FX (ChartBaseRing n ⧸ chartBase (C₀:=C₀) A) from rfl,
  trdeg_eq_hilbert_degree (chartBase (C₀:=C₀) A)] at h
 have h':(MvPolynomial.affineHilbertPolynomial (chartSource (C₀:=C₀) A)).natDegree ≤
   (MvPolynomial.affineHilbertPolynomial (chartBase (C₀:=C₀) A)).natDegree:=by exact_mod_cast h
 exact h'.trans hd
end
end K1_14_2_4_1_4
end
section
namespace K1_14_2_4_1_4
noncomputable section
open K1 K1_14 K1_14_2 K1_14_2_4 K1_14_2_4_1
open scoped TensorProduct
theorem lengthBound_of_injective{k U V:Type} [Field k][AddCommGroup U][Module k U]
  [AddCommGroup V][Module k V](f:U →ₗ[k] V)(hf:Function.Injective f){d:ℕ}
  (h:LengthBound k V d):LengthBound k U d:=by
 have:=h.1
 exact⟨FiniteDimensional.of_injective f hf,(f.finrank_le_finrank_of_injective hf).trans h.2⟩
theorem fibre_le_of_injective{k ι A B:Type} [Field k][CommRing A][CommRing B]
  [Algebra k A][Algebra k B](offset:ι)(u:MvPolynomial (Other offset) A)
  (f:A →ₐ[k] B)(hf:Function.Injective f){d:ℕ}
  (h:LengthBound (CutField k ι) (GenericFibre k offset (MvPolynomial.map f.toRingHom u)) d):
  LengthBound (CutField k ι) (GenericFibre k offset u) d:=by
 classical
 let T:=MvPolynomial ι k
 let F:=CutField k ι
 let v:=MvPolynomial.map f.toRingHom u
 let _:=offsetAlgebra (k:=k) offset u
 let _:=offsetAlgebra (k:=k) offset v
 have heq:(MvPolynomial.map f.toRingHom).comp (offsetMap (k:=k) offset u) =
   offsetMap (k:=k) offset v:=by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp[offsetMap,RingHom.comp_apply]
  · intro i
    by_cases hi:i= offset
    · simp[offsetMap,hi,v]
    · simp[offsetMap,hi]
 let f':MvPolynomial (Other offset) A →ₐ[T] MvPolynomial (Other offset) B:=
  { toRingHom:=MvPolynomial.map f.toRingHom
    commutes' a:=DFunLike.congr_fun heq a }
 let fL:=TensorProduct.AlgebraTensorModule.lTensor F F f'.toLinearMap
 have:Module.Flat T F:=IsLocalization.flat F (nonZeroDivisors T)
 have hInj:Function.Injective fL:=
  Module.Flat.lTensor_preserves_injective_linearMap f'.toLinearMap (MvPolynomial.map_injective _ hf)
 exact lengthBound_of_injective fL hInj h
theorem cutAtOffset_parameterForm{k σ:Type} [Field k]{n:ℕ}(x:Fin n→σ):
  cutAtOffset (none:Option (Fin n)) (parameterForm fun i=>(MvPolynomial.X (x i):MvPolynomial σ k)) =
   (∑i:Fin n,MvPolynomial.C (genericVariable (k:=k) (some i))*MvPolynomial.X (x i)) -
    MvPolynomial.C (genericVariable (k:=k) (none:Option (Fin n))):=by
 classical
 simp[cutAtOffset,parameterForm,map_sum,map_mul]
theorem cutAtOffset_ordinate{k ι σ:Type} [Field k](offset:ι)(x:σ):
  cutAtOffset offset (MvPolynomial.C (MvPolynomial.X x:MvPolynomial σ k)) =
   MvPolynomial.X x-MvPolynomial.C (genericVariable (k:=k) offset):=by
 simp[cutAtOffset]
end
end K1_14_2_4_1_4
end
section
namespace K1_14_2_4_1_3_3
noncomputable section
open K1_14 K1_14_2 K1_14_2_4 K1_14_2_4_1 K1_14_2_4_1_2
open scoped Polynomial
variable{C₀:ConstantSeeds} [Fact (Irreducible C₀)]{J:Ideal RootAmbient}{g n:ℕ}
def rootBase(R:PrimitiveRoot C₀ J g):FX →+* RootField (C₀:=C₀) R:=
 (AdjoinRoot.of (rootEquation (C₀:=C₀) R)).comp (extendX C₀)
def rootOrdinate(R:PrimitiveRoot C₀ J g):RootField (C₀:=C₀) R:=
 AdjoinRoot.root (rootEquation (C₀:=C₀) R)
def coefficientRoot{R:PrimitiveRoot C₀ J g}(A:CoefficientChart R n):
  letI:Algebra FX (RootField (C₀:=C₀) R):=(rootBase R).toAlgebra
  IntermediateField FX (RootField (C₀:=C₀) R):=
 letI:Algebra FX (RootField (C₀:=C₀) R):=(rootBase R).toAlgebra
 IntermediateField.adjoin FX
  (Set.range (fun i=>seedInRoot (C₀:=C₀) R (A.coordinate i)) ∪ {rootOrdinate R})
abbrev CoefficientRootField{R:PrimitiveRoot C₀ J g} (A:CoefficientChart R n):=
 ↥(coefficientRoot A)
def coefficientRootInclusion{R:PrimitiveRoot C₀ J g}(A:CoefficientChart R n):
  CoefficientRootField A →+* RootField (C₀:=C₀) R:=
 letI:Algebra FX (RootField (C₀:=C₀) R):=(rootBase R).toAlgebra
 (coefficientRoot A).val.toRingHom
def coefficientBase{R:PrimitiveRoot C₀ J g}(A:CoefficientChart R n):
  FX →+* CoefficientRootField A:=
 letI:Algebra FX (RootField (C₀:=C₀) R):=(rootBase R).toAlgebra
 algebraMap FX (CoefficientRootField A)
def coefficientOrdinate{R:PrimitiveRoot C₀ J g}(A:CoefficientChart R n):
  CoefficientRootField A:=by
 letI:Algebra FX (RootField (C₀:=C₀) R):=(rootBase R).toAlgebra
 exact⟨rootOrdinate R,IntermediateField.subset_adjoin FX _
  (Set.mem_union_right _ (Set.mem_singleton _))⟩
abbrev SpareField(E:Type) [Field E]:=FractionRing (Polynomial E)
def spareConstant(E:Type)[Field E]:E →+* SpareField E:=
 (algebraMap (Polynomial E) (SpareField E)).comp Polynomial.C
def spareVariable(E:Type)[Field E]:SpareField E:=
 algebraMap (Polynomial E) (SpareField E) Polynomial.X
def mapSpare{E F:Type} [Field E][Field F](i:E →+* F):
  SpareField E →+* SpareField F:=
 IsFractionRing.map (j:=Polynomial.mapRingHom i) (Polynomial.map_injective i i.injective)
@[simp] theorem mapSpare_constant {E F:Type} [Field E] [Field F] (i:E →+* F) (x:E):
  mapSpare i (spareConstant E x)=spareConstant F (i x):=by
 unfold mapSpare spareConstant IsFractionRing.map
 simp only[RingHom.comp_apply,IsLocalization.map_eq,Polynomial.coe_mapRingHom,
  Polynomial.map_C]
@[simp] theorem mapSpare_variable {E F:Type} [Field E] [Field F] (i:E →+* F):
  mapSpare i (spareVariable E)=spareVariable F:=by
 unfold mapSpare spareVariable IsFractionRing.map
 simp only[IsLocalization.map_eq,Polynomial.coe_mapRingHom,Polynomial.map_X]
def IsOrdinateMap{E:Type} [Field E](i:FX →+* E)(y:E)
  (b:SeedField →+* SpareField E):Prop:=
 (∀a,b (algebraMap FX SeedField a)=spareConstant E (i a)) ∧
 b (K1_14_2.generic 1)=spareConstant E y ∧
 b (K1_14_2.generic 0)=spareVariable E
def fieldDegree{E F:Type} [Field E][Field F](i:E →+* F):ℕ:=
 letI:Algebra E F:=i.toAlgebra
 Module.finrank E F
end
end K1_14_2_4_1_3_3
end
section
set_option maxHeartbeats 2000000
namespace K1_14_2_4_1_4
noncomputable section
open K1 K1_14 K1_14_2 K1_14_2_4 K1_14_2_4_1
def c1:Prop:=
 ∀(k ι σ:Type) [Field k] (offset:ι) (I:Ideal (MvPolynomial σ k))
  (u:MvPolynomial (Other offset) (MvPolynomial σ k))(d:ℕ),
  LengthBound (CutField k ι) (PresentedSection offset I u) d↔
  LengthBound (CutField k ι)
   (GenericFibre k offset (MvPolynomial.map (Ideal.Quotient.mk I) u)) d
def c2:Prop:=
 ∀(k ι A B E:Type) [Field k] [CommRing A] [IsDomain A] [Field B] [Field E]
  [Algebra k A][Algebra k B][Algebra k E][Algebra B E][Module.Finite B E]
  (base:A →ₐ[k] B)(cover:B →ₐ[k] E),
  (let _:=base.toRingHom.toAlgebra;IsFractionRing A B) →
  (∀x,cover x=algebraMap B E x) →
  ∀(offset:ι) (u:MvPolynomial (Other offset) A) (d:ℕ),
  LengthBound (CutField k ι) (GenericFibre k offset u) d →
  LengthBound (CutField k ι)
   (GenericFibre k offset (MvPolynomial.map (cover.toRingHom.comp base.toRingHom) u))
   (Module.finrank B E*d)
def c3:Prop:=
 ∀(k ι ι' A:Type) [Field k] [CommRing A] [Algebra k A]
  (offset:ι)(offset':ι')(y:A)(d:ℕ),
  LengthBound (CutField k ι) (GenericFibre k offset (MvPolynomial.C y)) d →
  LengthBound (CutField k ι') (GenericFibre k offset' (MvPolynomial.C y)) d
private theorem section_length_congr{F σ:Type} [Field F](I:Ideal (MvPolynomial σ F))
  {u v:MvPolynomial σ F}{d:ℕ}(e:u=v)
  (h:LengthBound F (MvPolynomial σ F ⧸ (I⊔Ideal.span {u})) d):
  LengthBound F (MvPolynomial σ F ⧸ (I⊔Ideal.span {v})) d:=by
 subst v
 exact h
private theorem fibre_length_congr{k ι A:Type} [Field k][CommRing A][Algebra k A]
  {offset:ι}{u v:MvPolynomial (Other offset) A}{d:ℕ}(e:u=v)
  (h:LengthBound (CutField k ι) (GenericFibre k offset u) d):
  LengthBound (CutField k ι) (GenericFibre k offset v) d:=by
 subst v
 exact h
private theorem lengthBound_mono{F M:Type} [Field F][AddCommGroup M][Module F M]{a b:ℕ}
  (h:LengthBound F M a)(hab:a≤b):LengthBound F M b:=
 ⟨h.1,h.2.trans hab⟩
private theorem image_section_bound(h1:c1){k ι σ E:Type} [Field k][CommRing E]
  [Algebra k E](offset:ι)(I:Ideal (MvPolynomial σ k))
  (u:MvPolynomial (Other offset) (MvPolynomial σ k))
  (f:(MvPolynomial σ k ⧸ I) →ₐ[k] E)(hf:Function.Injective f)
  {v:MvPolynomial (Other offset) E}{d:ℕ}
  (heq:v=MvPolynomial.map f.toRingHom (MvPolynomial.map (Ideal.Quotient.mk I) u))
  (h:LengthBound (CutField k ι) (GenericFibre k offset v) d):
  LengthBound (CutField k ι) (PresentedSection offset I u) d:=by
 apply(h1 k ι σ offset I u d).mpr
 exact fibre_le_of_injective offset _ f hf (fibre_length_congr heq h)
private theorem parameter_extension_bound(h1:c1)(h2:c2){k ι σ B E:Type}
  [Field k][Field B][Field E][Algebra k B][Algebra k E]
  [Algebra B E][Module.Finite B E](offset:ι)(I:Ideal (MvPolynomial σ k))
  [IsDomain (MvPolynomial σ k ⧸ I)](base:(MvPolynomial σ k ⧸ I) →ₐ[k] B)
  (cover:B →ₐ[k] E)(hfrac:let _:=base.toRingHom.toAlgebra
   IsFractionRing (MvPolynomial σ k ⧸ I) B)
  (hcover:∀x,cover x=algebraMap B E x)
  (u:MvPolynomial (Other offset) (MvPolynomial σ k)){d:ℕ}
  (h:LengthBound (CutField k ι) (PresentedSection offset I u) d):
  LengthBound (CutField k ι)
   (GenericFibre k offset (MvPolynomial.map (cover.toRingHom.comp base.toRingHom)
    (MvPolynomial.map (Ideal.Quotient.mk I) u))) (Module.finrank B E*d):=by
 exact h2 k ι (MvPolynomial σ k ⧸ I) B E base cover hfrac hcover offset
  (MvPolynomial.map (Ideal.Quotient.mk I) u) d ((h1 k ι σ offset I u d).mp h)
private def baseParameterForm(n:ℕ):
  MvPolynomial (Other (none:Option (Fin n))) (ChartBaseRing n):=
 parameterForm fun i=>MvPolynomial.X (Sum.inr i)
private theorem base_parameter_presented{n H:ℕ}(B:Ideal (ChartBaseRing n))
  (h:BaseHeight B H):
  LengthBound (SliceField n) (PresentedSection (none:Option (Fin n)) B (baseParameterForm n)) H:=by
 have hb:cutAtOffset (none:Option (Fin n)) (baseParameterForm n)=baseCut n:=
  cutAtOffset_parameterForm (k:=FX) (n:=n) Sum.inr
 have hs:LengthBound (SliceField n) (BaseSection B) H:=⟨h.finite,h.length⟩
 exact section_length_congr (F:=SliceField n) (σ:=Fin 2 ⊕ Fin n)
  (Ideal.map (MvPolynomial.map (algebraMap FX (SliceField n))) B) hb.symm hs
variable{C₀:ConstantSeeds} [Fact (Irreducible C₀)]{J:Ideal RootAmbient}{g n:ℕ}
variable{R:PrimitiveRoot C₀ J g}
private theorem parameter_bound(h1:c1)(h2:c2)(A:CoefficientChart R n){H:ℕ}
  (h:BaseHeight (chartBase (C₀:=C₀) A) H):
  LengthBound (SliceField n) (SectionRing (chartSource (C₀:=C₀) A) (parameterCut n)) (g*H):=by
 classical
 let B:=BaseRing (C₀:=C₀) A
 let F:=ConstantSeedX C₀
 let E:=RootField (C₀:=C₀) R
 have:IsDomain B:=baseDomain A
 have:Module.Finite F E:=rootFinite R
 let cover:F →ₐ[FX] E:=
  { toRingHom:=AdjoinRoot.of (rootPolynomial (C₀:=C₀) R)
    commutes' a:=(DFunLike.congr_fun (AdjoinRoot.algebraMap_eq' FX (f:=rootPolynomial (C₀:=C₀) R)).symm a) }
 have hcover (a:F):cover a=algebraMap F E a:=rfl
 let offset:Option (Fin n):=none
 let ui:MvPolynomial (Other offset) (SourceRing n):=
  parameterForm fun i=>MvPolynomial.X (some i)
 let ubq:MvPolynomial (Other offset) B:=
  MvPolynomial.map (R:=ChartBaseRing n) (S₁:=B)
   (Ideal.Quotient.mk (chartBase (C₀:=C₀) A)) (baseParameterForm n)
 let uiq:MvPolynomial (Other offset) (SourceRing n ⧸ chartSource (C₀:=C₀) A):=
  MvPolynomial.map (R:=SourceRing n) (S₁:=SourceRing n ⧸ chartSource (C₀:=C₀) A)
   (Ideal.Quotient.mk (chartSource (C₀:=C₀) A)) ui
 have hbase:=base_parameter_presented (chartBase (C₀:=C₀) A) h
 have hE:=parameter_extension_bound h1 h2 (k:=FX) (ι:=Option (Fin n))
  (σ:=Fin 2 ⊕ Fin n) (B:=F) (E:=E) offset (chartBase (C₀:=C₀) A) (baseEmbedding (C₀:=C₀) A) cover
  (baseFractionRing A) hcover (baseParameterForm n) hbase
 have hmap:MvPolynomial.map (cover.toRingHom.comp (baseEmbedding (C₀:=C₀) A).toRingHom) ubq =
   MvPolynomial.map (imageEmbedding (C₀:=C₀) A).toRingHom uiq:=by
  simp only[ubq,uiq,baseParameterForm,ui,parameterForm,map_sum,map_mul,
   MvPolynomial.map_X,MvPolynomial.map_C]
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg (fun a:E=>
   (MvPolynomial.X ⟨some i,Option.some_ne_none i⟩:MvPolynomial (Other offset) E) *
    MvPolynomial.C a)
  change algebraMap F E (baseEmbedding (C₀:=C₀) A (Ideal.Quotient.mk (chartBase (C₀:=C₀) A) (MvPolynomial.X (Sum.inr i)))) =
   imageEmbedding (C₀:=C₀) A (Ideal.Quotient.mk (chartSource (C₀:=C₀) A) (MvPolynomial.X (some i)))
  simp[imageEmbedding,baseEmbedding_mk,chartRootMap,chartBaseMap]
  exact DFunLike.congr_fun (AdjoinRoot.algebraMap_eq (f:=rootPolynomial (C₀:=C₀) R))
   (insertConstant C₀ (A.coordinate i))
 have hi:=image_section_bound h1 offset (chartSource (C₀:=C₀) A) ui (imageEmbedding (C₀:=C₀) A)
  (imageEmbedding_injective A) hmap hE
 have hc:cutAtOffset offset ui=parameterCut n:=cutAtOffset_parameterForm some
 exact section_length_congr _ hc (lengthBound_mono hi (Nat.mul_le_mul_right H (root_degree R).le))
private theorem ordinate_bound(h1:c1)(h2:c2)(h3:c3)(A:CoefficientChart R n)
  {H:ℕ}(hf:Module.Finite SeedField (RootYSection J))
  (hd:Module.finrank SeedField (RootYSection J)≤H):
  LengthBound (SliceField n) (SectionRing (chartSource (C₀:=C₀) A) (ordinateCut n)) H:=by
 let B:=RootAmbient ⧸ J
 let E:=RootField (C₀:=C₀) R
 have:IsDomain B:=originalDomain R
 let cover:=AlgHom.id FX E
 have hcover (a:E):cover a=algebraMap E E a:=rfl
 let offset:Option (Fin n):=none
 let y:B:=Ideal.Quotient.mk J (MvPolynomial.X (2:Fin 3))
 let v:RootAmbient:=MvPolynomial.X 2
 let w:SourceRing n:=MvPolynomial.X none
 let wi:MvPolynomial (Other offset) (SourceRing n ⧸ chartSource (C₀:=C₀) A):=
  MvPolynomial.map (R:=SourceRing n) (S₁:=SourceRing n ⧸ chartSource (C₀:=C₀) A)
   (Ideal.Quotient.mk (chartSource (C₀:=C₀) A)) (MvPolynomial.C w)
 have hroot:LengthBound SeedField (PresentedSection (1:Fin 2) J (MvPolynomial.C v)) H:=by
  have hc:cutAtOffset (1:Fin 2) (MvPolynomial.C v)=ySection (2:Fin 3):=
   cutAtOffset_ordinate 1 2
  have hs:LengthBound SeedField (RootYSection J) H:=⟨hf,hd⟩
  exact section_length_congr (Ideal.map (MvPolynomial.map (algebraMap FX SeedField)) J) hc.symm hs
 have hB:LengthBound SeedField (GenericFibre FX (1:Fin 2) (MvPolynomial.C y)) H:=
  fibre_length_congr (MvPolynomial.map_C _ v)
   ((h1 FX (Fin 2) (Fin 3) 1 J (MvPolynomial.C v) H).mp hroot)
 have hB':=h3 FX (Fin 2) (Option (Fin n)) B 1 offset y H hB
 have hE:=h2 FX (Option (Fin n)) B E E (originalEmbedding (C₀:=C₀) R) cover (originalFractionRing R)
  hcover offset (MvPolynomial.C y) H hB'
 have hy:(cover.toRingHom.comp (originalEmbedding (C₀:=C₀) R).toRingHom) y =
   (imageEmbedding (C₀:=C₀) A).toRingHom (Ideal.Quotient.mk (chartSource (C₀:=C₀) A) w):=by
  change originalEmbedding (C₀:=C₀) R y=imageEmbedding (C₀:=C₀) A (Ideal.Quotient.mk (chartSource (C₀:=C₀) A) w)
  simp[imageEmbedding,originalEmbedding,chartRootMap,genericRootMap,y,w]
 have heq:MvPolynomial.map (cover.toRingHom.comp (originalEmbedding (C₀:=C₀) R).toRingHom) (MvPolynomial.C y) =
   MvPolynomial.map (imageEmbedding (C₀:=C₀) A).toRingHom wi:=by
  simp only[wi,MvPolynomial.map_C,hy]
 have hi:=image_section_bound h1 offset (chartSource (C₀:=C₀) A) (MvPolynomial.C w) (imageEmbedding (C₀:=C₀) A)
  (imageEmbedding_injective A) heq hE
 have hc:cutAtOffset offset (MvPolynomial.C w)= ordinateCut n:=cutAtOffset_ordinate offset none
 exact section_length_congr _ hc (lengthBound_mono hi (by rw[Module.finrank_self,one_mul]))
theorem of_children(h1:c1)(h2:c2)(h3:c3):K1_14_2_4_1.c4:=by
 intro C₀ hC₀ J g H n R A hbase hfinite hlength
 have hp:=parameter_bound h1 h2 A hbase
 have hy:=ordinate_bound h1 h2 h3 A hfinite hlength
 exact⟨image_dimension A hbase.dimension,⟨hp.1,hp.2,hy.1,hy.2⟩⟩
end
end K1_14_2_4_1_4
end
section
namespace K1_14_2_4_1_3_3_3
noncomputable section
open K1_14_2_4_1_3_3
open scoped Polynomial RatFunc
attribute [local instance] Polynomial.algebra
theorem mapSpare_polynomial{E F:Type} [Field E][Field F]
  (f:E →+* F)(p:(Polynomial E)):
  mapSpare f (algebraMap (Polynomial E) (SpareField E) p) =
   algebraMap (Polynomial F) (SpareField F) (p.map f):=
 by
  unfold mapSpare IsFractionRing.map
  rw[IsLocalization.map_eq]
  rfl
theorem mapSpare_comp{E F G:Type} [Field E][Field F][Field G]
  (f:E →+* F)(h:F →+* G):
  (mapSpare h).comp (mapSpare f)=mapSpare (h.comp f):=by
 apply IsFractionRing.ringHom_ext (A:=(Polynomial E))
 intro p
 simp only[RingHom.comp_apply,mapSpare_polynomial,Polynomial.map_map]
theorem degree_mapSpare{E F:Type} [Field E][Field F](f:E →+* F):
  fieldDegree (mapSpare f)=fieldDegree f:=by
 let:Algebra E F:=f.toAlgebra
 let:Algebra (SpareField E) (SpareField F):=(mapSpare f).toAlgebra
 let e:=FractionRing.algEquiv (Polynomial E) (RatFunc E)
 let e':=FractionRing.algEquiv (Polynomial F) (RatFunc F)
 have h:(algebraMap (RatFunc E) (RatFunc F)).comp e.toRingHom =
   e'.toRingHom.comp (mapSpare f):=by
  apply IsFractionRing.ringHom_ext (A:=(Polynomial E))
  intro p
  simp only[RingHom.comp_apply,mapSpare_polynomial]
  change algebraMap (RatFunc E) (RatFunc F) (e (algebraMap (Polynomial E) (SpareField E) p)) =
   e' (algebraMap (Polynomial F) (SpareField F) (p.map f))
  rw[e.commutes,e'.commutes, ←IsScalarTower.algebraMap_apply (Polynomial E) (RatFunc E) (RatFunc F),
   IsScalarTower.algebraMap_apply (Polynomial E) (Polynomial F) (RatFunc F)]
  rfl
 calc
  fieldDegree (mapSpare f)=Module.finrank (RatFunc E) (RatFunc F):=
   Algebra.finrank_eq_of_equiv_equiv e.toRingEquiv e'.toRingEquiv h
  _=Module.finrank (Polynomial E) (Polynomial F):=IsFractionRing.finrank_eq (Polynomial E) (RatFunc E) (Polynomial F) (RatFunc F)
  _=fieldDegree f:=congrArg Cardinal.toNat (rank_polynomial_polynomial E F)
theorem degree_algebraMap{E F:Type} [Field E][Field F][Algebra E F]:
  fieldDegree (algebraMap E F)=Module.finrank E F:=by
 unfold fieldDegree
 rw[toAlgebra_algebraMap]
theorem degree_comp{E F G:Type} [Field E][Field F][Field G]
  (f:E →+* F)(h:F →+* G):
  fieldDegree f*fieldDegree h=fieldDegree (h.comp f):=by
 let:Algebra E F:=f.toAlgebra
 let:Algebra F G:=h.toAlgebra
 let:Algebra E G:=(h.comp f).toAlgebra
 let:IsScalarTower E F G:=
  IsScalarTower.of_algebraMap_eq (R:=E) (S:=F) (A:=G) fun _=>rfl
 exact Module.finrank_mul_finrank E F G
end
end K1_14_2_4_1_3_3_3
end
section
namespace K1_14_2_4_1_4_1
open K1_14_2_4_1_4
open scoped TensorProduct
noncomputable section
variable{k ι σ:Type} [Field k]
local notation "F" => CutField k ι
local notation "P" => MvPolynomial ι k
local notation "A" => MvPolynomial σ k
local notation "V" => MvPolynomial σ F
private abbrev extendCoeffs:A →+* V:=
 MvPolynomial.map (algebraMap k F)
private theorem map_cut(offset:ι)(u:MvPolynomial (Other offset) A)
  {D:Type} [CommRing D][Algebra F D](f:V →ₐ[F] D):
  f (cutAtOffset offset u) =
   MvPolynomial.eval₂Hom (f.toRingHom.comp extendCoeffs)
    (fun i=>algebraMap F D (genericVariable i.val)) u -
    algebraMap F D (genericVariable offset):=by
 rw[cutAtOffset,map_sub,MvPolynomial.algHom_C]
 change f.toRingHom (MvPolynomial.eval₂Hom extendCoeffs
  (fun i=>MvPolynomial.C (genericVariable i.val)) u)-_=_
 rw[MvPolynomial.map_eval₂Hom]
 have hX:(fun i:Other offset=>f.toRingHom (MvPolynomial.C (genericVariable (k:=k) i.val))) =
   (fun i=>algebraMap F D (genericVariable i.val)):=funext fun i=>f.commutes _
 rw[hX]
set_option maxHeartbeats 1000000 in
private def sectionEquiv(offset:ι)(I:Ideal A)(u:MvPolynomial (Other offset) A):
  PresentedSection offset I u ≃ₐ[F]
   GenericFibre k offset (MvPolynomial.map (Ideal.Quotient.mk I) u):=by
 classical
 let v:=MvPolynomial.map (Ideal.Quotient.mk I) u
 let B:=MvPolynomial (Other offset) (A ⧸ I)
 letI:=offsetAlgebra (k:=k) offset v
 letI:Module P B:=Algebra.toModule
 let T:=GenericFibre k offset v
 let J:=I.map extendCoeffs⊔Ideal.span {cutAtOffset offset u}
 let S:=V ⧸ J
 let q:V →ₐ[F] S:=Ideal.Quotient.mkₐ F J
 let r:B →ₐ[P] T:=Algebra.TensorProduct.includeRight
 let j:A →+* T:=r.toRingHom.comp (MvPolynomial.C.comp (Ideal.Quotient.mk I))
 let f:V →ₐ[F] T:=MvPolynomial.aeval (fun s=>j (MvPolynomial.X s))
 have offset_C (a:k):
   offsetMap (k:=k) offset v (MvPolynomial.C a) =
    MvPolynomial.C (Ideal.Quotient.mk I (MvPolynomial.C a)):=by
  rw[offsetMap,MvPolynomial.eval₂Hom_C]
  rfl
 have offset_X (i:Other offset):
   offsetMap (k:=k) offset v (MvPolynomial.X i.val)=MvPolynomial.X i:=by
  rw[offsetMap,MvPolynomial.eval₂Hom_X',dite_eq_right i.property]
 have offset_self:offsetMap (k:=k) offset v (MvPolynomial.X offset)=v:=by
  rw[offsetMap,MvPolynomial.eval₂Hom_X',dite_eq_left rfl]
 have scalar_relation (p:P):
   r (offsetMap (k:=k) offset v p)=algebraMap F T (algebraMap P F p):=
  r.commutes p
 have other_relation (i:Other offset):
   r (MvPolynomial.X i)=algebraMap F T (genericVariable i.val):=by
  have h:=scalar_relation (MvPolynomial.X i.val)
  rw[offset_X] at h
  exact h
 have offset_relation:r v=algebraMap F T (genericVariable offset):=by
  have h:=scalar_relation (MvPolynomial.X offset)
  rw[offset_self] at h
  exact h
 have f_coeff:f.toRingHom.comp extendCoeffs=j:=by
  apply MvPolynomial.ringHom_ext
  · intro a
    change f (extendCoeffs (MvPolynomial.C a)) =
     r (MvPolynomial.C (Ideal.Quotient.mk I (MvPolynomial.C a)))
    rw[extendCoeffs,MvPolynomial.map_C,MvPolynomial.algHom_C]
    have h:=scalar_relation (MvPolynomial.C a)
    rw[offset_C] at h
    exact h.symm
  · intro s
    change f (extendCoeffs (MvPolynomial.X s))=j (MvPolynomial.X s)
    rw[extendCoeffs,MvPolynomial.map_X]
    exact MvPolynomial.aeval_X _ _
 have f_u:MvPolynomial.eval₂Hom j (fun i=>algebraMap F T (genericVariable i.val)) u=r v:=by
  dsimp only[v]
  rw[MvPolynomial.map_eq_eval₂Hom_C_comp]
  change _=r.toRingHom (MvPolynomial.eval₂Hom _ _ u)
  rw[MvPolynomial.map_eval₂Hom]
  change _=MvPolynomial.eval₂Hom j (fun i=>r (MvPolynomial.X i)) u
  simp_rw [other_relation]
 have f_cut:f (cutAtOffset offset u)=0:=by
  rw[map_cut,f_coeff,f_u,offset_relation,sub_self]
 have f_kills:J≤RingHom.ker f.toRingHom:=by
  apply sup_le
  · apply(Ideal.map_le_iff_le_comap).mpr
    intro a ha
    have h:f.toRingHom (extendCoeffs a)=j a:=DFunLike.congr_fun f_coeff a
    change f.toRingHom (extendCoeffs a)=0
    rw[h]
    have hz:Ideal.Quotient.mk I a=0:=Ideal.Quotient.eq_zero_iff_mem.mpr ha
    simp only[j,RingHom.comp_apply,hz,map_zero]
  · apply Ideal.span_le.mpr
    intro a ha
    rw[Set.mem_singleton_iff] at ha
    subst a
    exact RingHom.mem_ker.mpr f_cut
 let forward:S →ₐ[F] T:=Ideal.Quotient.liftₐ J f fun a ha=>
  RingHom.mem_ker.mp (f_kills ha)
 have forward_mk (p:V):forward (q p)=f p:=rfl
 have q_kills (a:A) (ha:a∈I):(q.toRingHom.comp extendCoeffs) a=0:=
  Ideal.Quotient.eq_zero_iff_mem.mpr
   ((show I.map extendCoeffs≤J from le_sup_left) (Ideal.mem_map_of_mem _ ha))
 let j':(A ⧸ I) →+* S:=Ideal.Quotient.lift I (q.toRingHom.comp extendCoeffs) q_kills
 let g₀:B →+* S:=MvPolynomial.eval₂Hom j'
  (fun i=>algebraMap F S (genericVariable i.val))
 have j'_mk (a:A):j' (Ideal.Quotient.mk I a)=(q.toRingHom.comp extendCoeffs) a:=rfl
 have g_C (a:A):g₀ (MvPolynomial.C (Ideal.Quotient.mk I a))=q (extendCoeffs a):=
  (MvPolynomial.eval₂Hom_C _ _ _).trans (j'_mk a)
 have g_X (i:Other offset):
   g₀ (MvPolynomial.X i)=algebraMap F S (genericVariable i.val):=
  MvPolynomial.eval₂Hom_X' _ _ _
 have g_offset:g₀ v=algebraMap F S (genericVariable offset):=by
  have h:q (cutAtOffset offset u)=0:=
   Ideal.Quotient.eq_zero_iff_mem.mpr
    ((show Ideal.span {cutAtOffset offset u}≤J from le_sup_right)
     (Ideal.subset_span (by simp)))
  have hq:=map_cut (D:=S) offset u q
  rw[hq,sub_eq_zero] at h
  have hj:j'.comp (Ideal.Quotient.mk I)=q.toRingHom.comp extendCoeffs:=
   RingHom.ext j'_mk
  change MvPolynomial.eval₂Hom j'
   (fun i:Other offset=>algebraMap F S (genericVariable i.val))
   (MvPolynomial.map (Ideal.Quotient.mk I) u)=_
  rw[MvPolynomial.eval₂Hom_map_hom (S₂:=S),hj]
  exact h
 have g_scalar:g₀.comp (offsetMap (k:=k) offset v) =
   (algebraMap F S).comp (algebraMap P F):=by
  apply MvPolynomial.ringHom_ext
  · intro a
    change g₀ (offsetMap (k:=k) offset v (MvPolynomial.C a)) =
     algebraMap F S (algebraMap P F (MvPolynomial.C a))
    rw[offset_C,g_C,extendCoeffs,MvPolynomial.map_C,MvPolynomial.algHom_C]
    rfl
  · intro i
    change g₀ (offsetMap (k:=k) offset v (MvPolynomial.X i)) =
     algebraMap F S (genericVariable i)
    by_cases hi:i= offset
    · subst i
      rw[offset_self]
      exact g_offset
    · rw[offset_X (⟨i,hi⟩:Other offset)]
      exact g_X ⟨i,hi⟩
 let scalarMap:P →+* S:=(algebraMap F S).comp (algebraMap P F)
 letI scalarAlgebra:Algebra P S:=scalarMap.toAlgebra' fun c x=>by
  exact mul_comm (scalarMap c) x
 letI:SMul P S:=scalarAlgebra.toSMul
 letI:IsScalarTower P F S:=
  IsScalarTower.of_algebraMap_eq' (R:=P) (S:=F) (show algebraMap P S=scalarMap from rfl)
 let g:B →ₐ[P] S:=⟨g₀,DFunLike.congr_fun g_scalar⟩
 let back:T →ₐ[F] S:=AlgHom.liftEquiv P F B S g
 have back_right (b:B):back (r b)=g₀ b:=by
  change (AlgHom.liftEquiv P F B S g) (1 ⊗ₜ[P] b)=g b
  simp only[AlgHom.liftEquiv_tmul,one_smul]
 refine AlgEquiv.ofAlgHom forward back ?_ ?_
 · apply AlgHom.coe_ringHom_injective
   apply Algebra.TensorProduct.ringHom_ext (R:=P)
   · apply RingHom.ext
     intro a
     change forward (back (algebraMap F T a))=algebraMap F T a
     rw[back.commutes,forward.commutes]
   · apply MvPolynomial.ringHom_ext
     · intro a
       obtain⟨a,rfl⟩:=Ideal.Quotient.mk_surjective a
       change forward (back (r (MvPolynomial.C (Ideal.Quotient.mk I a)))) =
        r (MvPolynomial.C (Ideal.Quotient.mk I a))
       rw[back_right,g_C,forward_mk]
       exact DFunLike.congr_fun f_coeff a
     · intro i
       change forward (back (r (MvPolynomial.X i)))=r (MvPolynomial.X i)
       rw[back_right,g_X,forward.commutes,other_relation]
 · apply Ideal.Quotient.algHom_ext F
   apply MvPolynomial.algHom_ext
   intro s
   change back (forward (q (MvPolynomial.X s)))=q (MvPolynomial.X s)
   rw[forward_mk]
   change back (MvPolynomial.aeval (fun s=>j (MvPolynomial.X s)) (MvPolynomial.X s))=_
   rw[MvPolynomial.aeval_X]
   change back (r (MvPolynomial.C (Ideal.Quotient.mk I (MvPolynomial.X s))))=_
   rw[back_right,g_C,extendCoeffs,MvPolynomial.map_X]
theorem proof:K1_14_2_4_1_4.c1:=by
 intro k ι σ _ offset I u d
 let e:=(sectionEquiv offset I u).toLinearEquiv
 simp only[LengthBound,Module.Finite.equiv_iff e,e.finrank_eq]
end
end K1_14_2_4_1_4_1
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxSynthPendingDepth 8
namespace K1_14_2_4_1_4_3
open K1_14_2_4_1_4
open scoped TensorProduct
noncomputable section
private abbrev ordinateAlgebra{k A:Type} [Field k][CommRing A][Algebra k A]
  (y:A):Algebra (Polynomial k) A:=
 (Polynomial.aeval y:Polynomial k →ₐ[k] A).toRingHom.toAlgebra
private abbrev offsetPolynomial{k ι:Type} [Field k](offset:ι):
  Polynomial k →ₐ[k] MvPolynomial ι k:=
 Polynomial.aeval (MvPolynomial.X offset)
private abbrev offsetPolynomialAlgebra{k ι:Type} [Field k](offset:ι):
  Algebra (Polynomial k) (MvPolynomial ι k):=
 (offsetPolynomial offset).toRingHom.toAlgebra
private theorem offsetMap_C{k ι A:Type} [Field k][CommRing A][Algebra k A]
  (offset:ι)(y:A)(a:k):
  offsetMap offset (MvPolynomial.C y) (MvPolynomial.C a) =
   MvPolynomial.C (algebraMap k A a):=by
 classical
 simp[offsetMap]
private theorem offsetMap_offset{k ι A:Type} [Field k][CommRing A][Algebra k A]
  (offset:ι)(y:A):
  offsetMap (k:=k) offset (MvPolynomial.C y) (MvPolynomial.X offset)=MvPolynomial.C y:=by
 classical
 simp[offsetMap]
private theorem offsetMap_other{k ι A:Type} [Field k][CommRing A][Algebra k A]
  (offset:ι)(y:A)(i:Other offset):
  offsetMap (k:=k) offset (MvPolynomial.C y) (MvPolynomial.X i.val)=MvPolynomial.X i:=by
 classical
 simp[offsetMap,i.property]
private def polynomialFibreEquiv{k ι A:Type} [Field k][CommRing A][Algebra k A]
  (offset:ι)(y:A):
  letI:=offsetPolynomialAlgebra (k:=k) offset
  letI:=ordinateAlgebra (k:=k) y
  letI:=offsetAlgebra (k:=k) offset (MvPolynomial.C y)
  MvPolynomial (Other offset) A ≃ₐ[MvPolynomial ι k] MvPolynomial ι k ⊗[Polynomial k] A:=by
 classical
 let S:=Polynomial k
 let T:=MvPolynomial ι k
 let U:=MvPolynomial (Other offset) A
 letI:Algebra S T:=offsetPolynomialAlgebra offset
 letI:Algebra S A:=ordinateAlgebra y
 letI:Algebra T U:=offsetAlgebra offset (MvPolynomial.C y)
 let V:=T ⊗[S] A
 letI:Algebra S U:=Algebra.restrictScalars S T U
 let:=IsScalarTower.of_algebraMap_eq (R:=S) (S:=T) (A:=U) fun _=>rfl
 let right:A →ₐ[S] V:=Algebra.TensorProduct.includeRight
 let left:T →ₐ[T] V:=Algebra.TensorProduct.includeLeft
 let eval:U →+* V:=
  MvPolynomial.eval₂Hom right.toRingHom (fun i=>left (MvPolynomial.X i.val))
 have balance (p:S):right (Polynomial.aeval y p)=left (offsetPolynomial offset p):=
  right.commutes p
 have forwardCommutes:eval.comp (offsetMap offset (MvPolynomial.C y))=left.toRingHom:=by
  apply MvPolynomial.ringHom_ext
  · intro a
    change eval (offsetMap (k:=k) offset (MvPolynomial.C y) (MvPolynomial.C a)) =
     left (MvPolynomial.C a)
    rw[offsetMap_C]
    calc
     eval (MvPolynomial.C (algebraMap k A a))=right (algebraMap k A a):=
      MvPolynomial.eval₂Hom_C _ _ _
     _=left (MvPolynomial.C a):=by
      simpa only[Polynomial.aeval_C,MvPolynomial.algebraMap_eq] using balance (Polynomial.C a)
  · intro i
    by_cases hi:i= offset
    · subst i
      change eval (offsetMap (k:=k) offset (MvPolynomial.C y) (MvPolynomial.X offset)) =
       left (MvPolynomial.X offset)
      rw[offsetMap_offset]
      calc
       eval (MvPolynomial.C y)=right y:=MvPolynomial.eval₂Hom_C _ _ _
       _=left (MvPolynomial.X offset):=by
        simpa only[Polynomial.aeval_X,offsetPolynomial] using balance Polynomial.X
    · change eval (offsetMap (k:=k) offset (MvPolynomial.C y) (MvPolynomial.X i)) =
       left (MvPolynomial.X i)
      rw[offsetMap_other offset y ⟨i,hi⟩]
      exact MvPolynomial.eval₂Hom_X' _ _ _
 let forward:U →ₐ[T] V:=
  { toRingHom:=eval
    commutes' a:=DFunLike.congr_fun forwardCommutes a }
 have coordCommutes:MvPolynomial.C.comp (algebraMap S A)=algebraMap S U:=by
  apply Polynomial.ringHom_ext
  · intro a
    change MvPolynomial.C (Polynomial.aeval y (Polynomial.C a)) =
     offsetMap offset (MvPolynomial.C y) (offsetPolynomial offset (Polynomial.C a))
    rw[Polynomial.aeval_C,offsetPolynomial,Polynomial.aeval_C,MvPolynomial.algebraMap_eq,
     offsetMap_C]
  · change MvPolynomial.C (Polynomial.aeval y Polynomial.X) =
     offsetMap offset (MvPolynomial.C y) (offsetPolynomial offset Polynomial.X)
    rw[Polynomial.aeval_X,offsetPolynomial,Polynomial.aeval_X,offsetMap_offset]
 let coord:A →ₐ[S] U:=
  { toRingHom:=MvPolynomial.C
    commutes' p:=DFunLike.congr_fun coordCommutes p }
 let backward:V →ₐ[T] U:=
  Algebra.TensorProduct.lift (Algebra.ofId T U) coord (fun _ _=>mul_comm _ _)
 have backward_left (p:T):backward (p ⊗ₜ[S] (1:A))=algebraMap T U p:=
  (Algebra.TensorProduct.lift_tmul (Algebra.ofId T U) coord (fun _ _=>mul_comm _ _) p 1).trans
   (by rw[map_one,mul_one];rfl)
 have backward_right (a:A):backward ((1:T) ⊗ₜ[S] a)=MvPolynomial.C a:=
  (Algebra.TensorProduct.lift_tmul (Algebra.ofId T U) coord (fun _ _=>mul_comm _ _) 1 a).trans
   (by rw[map_one,one_mul];rfl)
 refine AlgEquiv.ofAlgHom forward backward ?_ ?_
 · apply AlgHom.coe_ringHom_injective
   apply Algebra.TensorProduct.ringHom_ext
   · apply RingHom.ext
     intro p
     change forward (backward (p ⊗ₜ[S] (1:A)))=p ⊗ₜ[S] (1:A)
     rw[backward_left]
     exact forward.commutes p
   · apply RingHom.ext
     intro a
     change forward (backward ((1:T) ⊗ₜ[S] a))=right a
     rw[backward_right]
     exact MvPolynomial.eval₂Hom_C _ _ _
 · apply AlgHom.coe_ringHom_injective
   apply MvPolynomial.ringHom_ext
   · intro a
     change backward (eval (MvPolynomial.C a))=MvPolynomial.C a
     rw[show eval (MvPolynomial.C a)=right a from MvPolynomial.eval₂Hom_C _ _ _]
     exact backward_right a
   · intro i
     change backward (eval (MvPolynomial.X i))=MvPolynomial.X i
     rw[show eval (MvPolynomial.X i)=left (MvPolynomial.X i.val) from
      MvPolynomial.eval₂Hom_X' _ _ _]
     change backward (algebraMap T V (MvPolynomial.X i.val))=MvPolynomial.X i
     rw[AlgHom.commutes]
     exact offsetMap_other offset y i
private abbrev ordinateField(k:Type)[Field k]:=FractionRing (Polynomial k)
private abbrev OrdinateFibre{k A:Type} [Field k][CommRing A][Algebra k A](y:A):=
 letI:=ordinateAlgebra (k:=k) y
 ordinateField k ⊗[Polynomial k] A
private def extendFibre{S T U A K F:Type}
  [CommRing S][CommRing T][CommRing U][CommRing A][Field K][Field F]
  [Algebra S A][Algebra S T][Algebra T U][Algebra T F][Algebra S F]
  [Algebra S K][Algebra K F][IsScalarTower S T F][IsScalarTower S K F]
  (e:U ≃ₐ[T] T ⊗[S] A):(F ⊗[T] U) ≃ₗ[F] F ⊗[K] (K ⊗[S] A):=
 ((Algebra.TensorProduct.congr (AlgEquiv.refl:F ≃ₐ[F] F) e).trans
  ((Algebra.TensorProduct.cancelBaseChange S T F F A).trans
   (Algebra.TensorProduct.cancelBaseChange S K F F A).symm)).toLinearEquiv
private theorem lengthBound_extend{K F M N:Type} [Field K][Field F][Algebra K F]
  [AddCommGroup M][Module K M][AddCommGroup N][Module F N]
  (e:N ≃ₗ[F] F ⊗[K] M)(d:ℕ):LengthBound F N d↔LengthBound K M d:=by
 have hr:=e.finrank_eq.trans (Module.finrank_baseChange (R:=F) (S:=K) (M':=M))
 constructor
 · intro h
   let:Module.Finite F N:=h.1
   let:Module.Finite F (F ⊗[K] M):=Module.Finite.equiv e
   exact⟨Module.Finite.of_finite_tensorProduct_of_faithfullyFlat F,hr.symm.trans_le h.2⟩
 · intro h
   let:Module.Finite K M:=h.1
   exact⟨Module.Finite.equiv e.symm,hr.trans_le h.2⟩
private abbrev offsetToCut{k ι:Type} [Field k](offset:ι):
  Polynomial k →+* CutField k ι:=
 (algebraMap (MvPolynomial ι k) (CutField k ι)).comp (offsetPolynomial offset).toRingHom
private theorem offsetToCut_injective{k ι:Type} [Field k](offset:ι):
  Function.Injective (offsetToCut (k:=k) offset):=
 (IsFractionRing.injective (MvPolynomial ι k) (CutField k ι)).comp
  (transcendental_iff_injective.mp (MvPolynomial.transcendental_X k offset))
private abbrev offsetFractionAlgebra{k ι:Type} [Field k](offset:ι):
  Algebra (ordinateField k) (CutField k ι):=
 (IsFractionRing.lift (K:=ordinateField k) (g:=offsetToCut offset)
  (offsetToCut_injective offset)).toAlgebra
private theorem lengthBound_ordinate{k ι A:Type} [Field k][CommRing A][Algebra k A]
  (offset:ι)(y:A)(d:ℕ):
  LengthBound (CutField k ι) (GenericFibre k offset (MvPolynomial.C y)) d↔
   LengthBound (ordinateField k) (OrdinateFibre (k:=k) y) d:=by
 let S:=Polynomial k
 let T:=MvPolynomial ι k
 let F:=CutField k ι
 let K:=ordinateField k
 let U:=MvPolynomial (Other offset) A
 let sT:Algebra S T:=offsetPolynomialAlgebra offset
 let sA:Algebra S A:=ordinateAlgebra y
 let tU:Algebra T U:=offsetAlgebra offset (MvPolynomial.C y)
 let sF:Algebra S F:=(offsetToCut offset).toAlgebra
 let kF:Algebra K F:=offsetFractionAlgebra offset
 let towerSTF:= @IsScalarTower.of_algebraMap_eq S T F _ _ _ sT inferInstance sF fun _=>rfl
 let towerSKF:= @IsScalarTower.of_algebraMap_eq S K F _ _ _ inferInstance kF sF fun p=>
  (IsFractionRing.lift_algebraMap (K:=K) (offsetToCut_injective (k:=k) offset) p).symm
 let e:= @extendFibre S T U A K F _ _ _ _ _ _ sA sT tU inferInstance sF
  inferInstance kF towerSTF towerSKF (polynomialFibreEquiv (k:=k) offset y)
 exact @lengthBound_extend K F (OrdinateFibre (k:=k) y) (GenericFibre k offset (MvPolynomial.C y))
  _ _ kF _ _ _ _ e d
theorem proof:K1_14_2_4_1_4.c3:=by
 intro k ι ι' A _ _ _ offset offset' y d h
 exact(lengthBound_ordinate (k:=k) offset' y d).mpr
  ((lengthBound_ordinate (k:=k) offset y d).mp h)
end
end K1_14_2_4_1_4_3
end
section
namespace K1_14_2_4_1_4_2
open K1_14_2_4_1_4
open scoped TensorProduct nonZeroDivisors
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
private theorem units_in_finite_tensor{T F P:Type} [CommRing T][IsDomain T]
  [Field F][Algebra T F][IsFractionRing T F][CommRing P][IsDomain P][Algebra T P]
  [Module.Finite F (F ⊗[T] P)](p:P)(hp:p≠0):
  IsUnit (1 ⊗ₜ[T] p:F ⊗[T] P):=by
 let W:=F ⊗[T] P
 let:Algebra P W:=Algebra.TensorProduct.rightAlgebra
 let M:=Algebra.algebraMapSubmonoid P T⁰
 let:IsLocalization M W:=IsLocalization.tensorRight F T⁰
 change IsUnit (algebraMap P W p)
 by_cases hinj:Function.Injective (algebraMap T P)
 · have hreg:M≤P⁰:=by
    rintro _ ⟨t,ht,rfl⟩
    exact mem_nonZeroDivisors_iff_ne_zero.mpr
     ((map_ne_zero_iff _ hinj).2 (nonZeroDivisors.ne_zero ht))
   let:IsDomain W:=IsLocalization.isDomain_of_le_nonZeroDivisors W hreg
   have hp':algebraMap P W p≠0:=
    (map_ne_zero_iff _ (IsLocalization.injective W hreg)).2 hp
   exact isUnit_iff_exists_inv.mpr
    ((IsField.of_isDomain_of_finite F W).mul_inv_cancel hp')
 · rw[injective_iff_map_eq_zero] at hinj
   push Not at hinj
   obtain⟨t,ht,hne⟩:=hinj
   have hzero:(0:P)∈M:=⟨t,mem_nonZeroDivisors_iff_ne_zero.mpr hne,ht⟩
   let:Unique W:=IsLocalization.uniqueOfZeroMem hzero
   rw[Subsingleton.elim (algebraMap P W p) 1]
   exact isUnit_one
private theorem tensor_localization_le{T F P Q:Type} [CommRing T][IsDomain T]
  [Field F][Algebra T F][IsFractionRing T F][CommRing P][IsDomain P][Algebra T P]
  [CommRing Q][Algebra T Q][Algebra P Q][IsScalarTower T P Q]
  (N:Submonoid P)[IsLocalization N Q](hN:N≤P⁰){d:ℕ}
  (h:LengthBound F (F ⊗[T] P) d):LengthBound F (F ⊗[T] Q) d:=by
 let:Module.Finite F (F ⊗[T] P):=h.1
 let f:(F ⊗[T] P) →ₐ[F] (F ⊗[T] Q):=
  Algebra.TensorProduct.map (AlgHom.id F F) (IsScalarTower.toAlgHom T P Q)
 have hf (a:F) (p:P):f (a ⊗ₜ[T] p)=a ⊗ₜ[T] algebraMap P Q p:=rfl
 have hright (q:Q):(1 ⊗ₜ[T] q:F ⊗[T] Q)∈f.range:=by
  obtain⟨⟨p,m⟩,hpm⟩:=IsLocalization.surj N q
  change q*algebraMap P Q (m:P)=algebraMap P Q p at hpm
  obtain⟨v,hv⟩:=isUnit_iff_exists_inv.mp
   (units_in_finite_tensor (T:=T) (F:=F) (m:P) (nonZeroDivisors.ne_zero (hN m.2)))
  refine⟨(1 ⊗ₜ[T] p)*v, ?_⟩
  calc
   f ((1 ⊗ₜ[T] p)*v)=(1 ⊗ₜ[T] algebraMap P Q p)*f v:=by rw[map_mul,hf]
   _=((1 ⊗ₜ[T] q)*f (1 ⊗ₜ[T] (m:P)))*f v:=by
    rw[hf,Algebra.TensorProduct.tmul_mul_tmul,one_mul,hpm]
   _=1 ⊗ₜ[T] q:=by rw[mul_assoc, ←map_mul,hv,map_one,mul_one]
 have hsurj:Function.Surjective f:=by
  intro z
  change z∈f.range
  induction z using TensorProduct.inductionOn with
  | tmul a q=>
   rw[←one_mul q, ←mul_one a, ←Algebra.TensorProduct.tmul_mul_tmul]
   refine f.range.mul_mem ⟨a ⊗ₜ[T] 1, ?_⟩ (hright q)
   change f (a ⊗ₜ[T] 1)=a ⊗ₜ[T] 1
   rw[hf,map_one]
  | add a b ha hb=>exact f.range.add_mem ha hb
 exact⟨Module.Finite.of_surjective f.toLinearMap hsurj,
  (LinearMap.finrank_le_finrank_of_surjective (f:=f.toLinearMap) hsurj).trans h.2⟩
private theorem offset_map_natural{k ι A B:Type} [Field k][CommRing A][CommRing B]
  [Algebra k A][Algebra k B](offset:ι)(u:MvPolynomial (Other offset) A)
  (f:A →ₐ[k] B):
  (MvPolynomial.map f.toRingHom).comp (offsetMap (k:=k) offset u) =
   offsetMap (k:=k) offset (MvPolynomial.map f.toRingHom u):=by
 classical
 apply MvPolynomial.ringHom_ext
 · intro a
   simp[offsetMap,RingHom.comp_apply]
 · intro i
   by_cases hi:i= offset
   · simp[offsetMap,hi]
   · simp[offsetMap,hi]
private theorem fraction_bound{k ι A B:Type} [Field k][CommRing A][IsDomain A]
  [Field B][Algebra k A][Algebra k B](base:A →ₐ[k] B)
  (hfrac:let _:=base.toRingHom.toAlgebra;IsFractionRing A B)
  (offset:ι)(u:MvPolynomial (Other offset) A){d:ℕ}
  (h:LengthBound (CutField k ι) (GenericFibre k offset u) d):
  LengthBound (CutField k ι) (GenericFibre k offset (MvPolynomial.map base.toRingHom u)) d:=by
 let:Algebra A B:=base.toRingHom.toAlgebra
 let:IsFractionRing A B:=hfrac
 let T:=MvPolynomial ι k
 let P:=MvPolynomial (Other offset) A
 let Q:=MvPolynomial (Other offset) B
 let:Algebra T P:=offsetAlgebra (k:=k) offset u
 let:Algebra T Q:=offsetAlgebra (k:=k) offset (MvPolynomial.map base.toRingHom u)
 let:Algebra P Q:=MvPolynomial.algebraMvPolynomial
 let:IsScalarTower T P Q:=IsScalarTower.of_algebraMap_eq fun t=>
  (RingHom.congr_fun (offset_map_natural offset u base) t).symm
 let N:Submonoid P:=A⁰.map MvPolynomial.C
 let:IsLocalization N Q:=MvPolynomial.isLocalization A⁰ B
 have hN:N≤P⁰:=by
  rintro _ ⟨a,ha,rfl⟩
  exact mem_nonZeroDivisors_iff_ne_zero.mpr
   ((map_ne_zero_iff _ (MvPolynomial.C_injective (Other offset) A)).2
    (nonZeroDivisors.ne_zero ha))
 exact tensor_localization_le N hN h
private theorem lengthBound_of_copies{F U W:Type} [Field F]
  [AddCommGroup U][AddCommGroup W][Module F U][Module F W]{n d:ℕ}
  (e:W ≃ₗ[F] (Fin n→U))(h:LengthBound F U d):LengthBound F W (n*d):=by
 let:Module.Finite F U:=h.1
 refine⟨Module.Finite.equiv e.symm, ?_⟩
 rw[e.finrank_eq,Module.finrank_pi_fintype]
 simpa only[Finset.sum_const,Finset.card_univ,Fintype.card_fin,Nat.nsmul_eq_mul] using
  Nat.mul_le_mul_left n h.2
private theorem extension_bound{k ι B E:Type} [Field k][Field B][Field E]
  [Algebra k B][Algebra k E][Algebra B E][Module.Finite B E]
  (cover:B →ₐ[k] E)(hcover:∀b,cover b=algebraMap B E b)
  (offset:ι)(v:MvPolynomial (Other offset) B){d:ℕ}
  (h:LengthBound (CutField k ι) (GenericFibre k offset v) d):
  LengthBound (CutField k ι) (GenericFibre k offset (MvPolynomial.map cover.toRingHom v))
   (Module.finrank B E*d):=by
 let F:=CutField k ι
 let T:=MvPolynomial ι k
 let P:=MvPolynomial (Other offset) B
 let Q:=MvPolynomial (Other offset) E
 let:Algebra T P:=offsetAlgebra (k:=k) offset v
 let:Algebra T Q:=offsetAlgebra (k:=k) offset (MvPolynomial.map cover.toRingHom v)
 let:Algebra P Q:=MvPolynomial.algebraMvPolynomial
 have hmap:cover.toRingHom=algebraMap B E:=RingHom.ext hcover
 let:IsScalarTower T P Q:=IsScalarTower.of_algebraMap_eq fun t=>by
  have heq:=RingHom.congr_fun (offset_map_natural (k:=k) offset v cover) t
  change offsetMap (k:=k) offset (MvPolynomial.map cover.toRingHom v) t =
   MvPolynomial.map (algebraMap B E) (offsetMap (k:=k) offset v t)
  rw[←hmap]
  exact heq.symm
 let n:=Module.finrank B E
 let e₀:Q ≃ₗ[P] (Fin n→ P):=
  (Algebra.IsPushout.equiv B P E Q).symm.toLinearEquiv.trans
   (Algebra.TensorProduct.equivPiOfFiniteBasis P (Module.finBasis B E))
 let e:(F ⊗[T] Q) ≃ₗ[F] (Fin n→F ⊗[T] P):=
  ((e₀.restrictScalars T).baseChange T F _ _).trans (TensorProduct.piRight T F F _)
 exact lengthBound_of_copies e h
theorem proof:K1_14_2_4_1_4.c2:=by
 intro k ι A B E _ _ _ _ _ _ _ _ _ _ base cover hfrac hcover offset u d h
 have hb:=fraction_bound base hfrac offset u h
 have he:=extension_bound cover hcover offset _ hb
 rwa[MvPolynomial.map_map] at he
end
end K1_14_2_4_1_4_2
end
end
end
section
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
section
set_option autoImplicit true
namespace K1_14_2_4_1_2
noncomputable section
section
open K1 K1_14 K1_14_2 K1_14_2_4 K1_14_2_4_1
section
open scoped Polynomial BigOperators
set_option maxHeartbeats 800000
variable{C₀:ConstantSeeds} [Fact (Irreducible C₀)]{J:Ideal RootAmbient}{g:ℕ}
variable(R:PrimitiveRoot C₀ J g)
def width:ℕ:=
 (Finset.univ.sup fun j:Fin (g+1)=>(R.equation.coeff j).natDegree)+1
abbrev size:=(g+1)*width R
def coeff(i:Fin (size R)):ConstantSeedField C₀:=
 let jk:=finProdFinEquiv.symm i
 (R.equation.coeff jk.1).coeff jk.2
private theorem coeff_natDegree_lt(j:Fin (g+1)):
  (R.equation.coeff j).natDegree<width R:=
 Nat.lt_succ_of_le (Finset.le_sup (f:=fun i:Fin (g+1)=>
  (R.equation.coeff i).natDegree) (Finset.mem_univ j))
theorem coeff_nonzero:∃i,coeff R i≠0:=by
 have hR:R.equation≠0:=by
  intro h
  exact R.irreducible.ne_zero (by simp[h])
 let j:Fin (g+1):=⟨R.equation.natDegree,by rw[R.degree];omega⟩
 let k:Fin (width R):=⟨(R.equation.coeff j).natDegree,coeff_natDegree_lt R j⟩
 refine⟨finProdFinEquiv (j,k), ?_⟩
 simpa[coeff,j,k,Polynomial.coeff_natDegree] using
  Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hR)
private def tuplePolynomial{F:Type*} [Semiring F]{n:ℕ}(v:Fin n→F):(Polynomial F):=
 ∑i:Fin n,Polynomial.monomial (i:ℕ) (v i)
private theorem tupleCoeff{F:Type*} [Semiring F]{n:ℕ}(v:Fin n→F)(k:ℕ):
  (tuplePolynomial v).coeff k=if h:k<n then v ⟨k,h⟩ else 0:=by
 rw[tuplePolynomial,Polynomial.finsetSum_coeff]
 split_ifs with h
 · refine(Finset.sum_eq_single (⟨k,h⟩:Fin n) ?_ (fun hn=>(hn (Finset.mem_univ _)).elim)).trans ?_
   · intro b _ hb
     exact Polynomial.coeff_monomial_of_ne _ (fun he=>hb (Fin.ext he.symm))
   · exact Polynomial.coeff_monomial_same _ _
 · exact Finset.sum_eq_zero (fun b _=>
    Polynomial.coeff_monomial_of_ne _ (fun he=>h (he.symm ▸ b.isLt)))
private theorem tupleCoeff_lt{F:Type*} [Semiring F]{n:ℕ}(v:Fin n→F)
  {k:ℕ}(h:k<n):(tuplePolynomial v).coeff k=v ⟨k,h⟩:=by
 rw[tupleCoeff,dite_eq_left h]
private theorem tupleCoeff_ge{F:Type*} [Semiring F]{n:ℕ}(v:Fin n→F)
  {k:ℕ}(h:n≤k):(tuplePolynomial v).coeff k=0:=by
 rw[tupleCoeff,dite_eq_right (Nat.not_lt.mpr h)]
private def chartEquation:FamilyEquation (size R):=
 tuplePolynomial (n:=g+1) fun j=>
  tuplePolynomial (n:=width R) fun k=>MvPolynomial.X (finProdFinEquiv (j,k))
private theorem chartEquation_degree:FamilyDegree (chartEquation R) g:=by
 refine⟨Polynomial.natDegree_le_iff_coeff_eq_zero.mpr (fun _ h=>tupleCoeff_ge _ h), ?_⟩
 intro j k
 unfold chartEquation
 by_cases hj:j<g+1
 · rw[tupleCoeff_lt _ hj]
   by_cases hk:k<width R
   · simp[tupleCoeff_lt _ hk]
   · simp[tupleCoeff_ge _ (Nat.le_of_not_gt hk)]
 · simp[tupleCoeff_ge _ (Nat.le_of_not_gt hj)]
def chartDenominator(ℓ:Fin (size R)→ L):ConstantSeedField C₀:=
 ∑i,constToSeed C₀ (ℓ i)*coeff R i
def makeChart(ℓ:Fin (size R)→ L)(h:chartDenominator R ℓ≠0):
  CoefficientChart R (size R) where
 coordinate i:=coeff R i/chartDenominator R ℓ
 scale:=Units.mk0 (chartDenominator R ℓ)⁻¹ (inv_ne_zero h)
 equation:=chartEquation R
 degree:=chartEquation_degree R
 generic_eq:=by
  apply Polynomial.ext
  intro j
  apply Polynomial.ext
  intro k
  simp only[Polynomial.coeff_map,Polynomial.coe_mapRingHom,Polynomial.coeff_C_mul,
   Units.val_mk0]
  by_cases hj:j<g+1
  · let j':Fin (g+1):=⟨j,hj⟩
    rw[chartEquation,tupleCoeff_lt _ hj]
    by_cases hk:k<width R
    · rw[tupleCoeff_lt _ hk]
      rw[MvPolynomial.eval₂Hom_X']
      simp only[coeff,Equiv.symm_apply_apply,div_eq_mul_inv]
      exact mul_comm _ _
    · rw[tupleCoeff_ge _ (Nat.le_of_not_gt hk),
       Polynomial.coeff_eq_zero_of_natDegree_lt
        ((coeff_natDegree_lt R j').trans_le (Nat.le_of_not_gt hk))]
      rw[map_zero,mul_zero]
  · have hr:R.equation.coeff j=0:=
     Polynomial.coeff_eq_zero_of_natDegree_lt (by rw[R.degree];omega)
    rw[chartEquation,tupleCoeff_ge _ (Nat.le_of_not_gt hj),
     Polynomial.coeff_zero,map_zero,hr,Polynomial.coeff_zero,mul_zero]
 coordinates_are_coefficients:=by
  intro i
  let jk:=(finProdFinEquiv (m:=g+1) (n:=width R)).symm i
  refine⟨jk.1,jk.2, ?_⟩
  simp only[coeff,jk,div_eq_mul_inv,Polynomial.coeff_C_mul,Units.val_mk0]
  exact mul_comm _ _
 normalized:=by
  refine⟨ℓ, ?_⟩
  simp_rw [←mul_div_assoc]
  rw[←Finset.sum_div]
  exact div_self h
private theorem exists_pivot{F:Type*} [Field F](V:ValuationSubring F)
  {n:ℕ}(a:Fin n→F)(ha:∃i,a i≠0):
  ∃j,a j≠0∧ ∀i,a i/a j∈V:=by
 classical
 obtain⟨i,hi⟩:=ha
 obtain⟨j, -,hj⟩:=Finset.exists_max_image Finset.univ (fun i=>V.valuation (a i))
  ⟨i,Finset.mem_univ _⟩
 have hpos:=(Valuation.pos_iff V.valuation).2 hi
 have hjpos:=hpos.trans_le (hj i (Finset.mem_univ i))
 have hjn:a j≠0:=(Valuation.pos_iff V.valuation).1 hjpos
 refine⟨j,hjn,fun i=>(V.valuation_le_one_iff _).1 ?_⟩
 rw[map_div₀,div_le_iff₀ hjpos,one_mul]
 exact hj i (Finset.mem_univ i)
private theorem tupleEval{F:Type*} [CommSemiring F]{n:ℕ}
  (a:Fin n→F)(x:F):
  (tuplePolynomial a).eval x= ∑i:Fin n,x^(i:ℕ)*a i:=by
 rw[tuplePolynomial,Polynomial.eval_finsetSum]
 simp[Polynomial.eval_monomial,mul_comm]
private theorem tuple_ne_zero{F:Type*} [Semiring F]{n:ℕ}
  (a:Fin n→F)(ha:∃i,a i≠0):tuplePolynomial a≠0:=by
 obtain⟨i,hi⟩:=ha
 intro h
 have hc:=congrArg (fun p:(Polynomial F)=>p.coeff i) h
 exact hi (by simpa only[tupleCoeff_lt _ i.isLt,Polynomial.coeff_zero]
  using hc)
private theorem linearForm{ι:Type*} [Finite ι]{n:ℕ}
  (a:Fin n→ ConstantSeedField C₀)(ha:∃i,a i≠0)
  (b:ι→Fin n→ L)(hb:∀j, ∃i,b j i≠0):
  ∃ℓ:Fin n→ L,(∑i,constToSeed C₀ (ℓ i)*a i)≠0 ∧
   ∀j,(∑i,ℓ i*b j i)≠0:=by
 have hF:∀ᶠ x:L in Filter.cofinite,
   (tuplePolynomial a).eval (constToSeed C₀ x)≠0:=by
  have hf:=((Polynomial.finite_setOfPred_isRoot (tuple_ne_zero a ha)).preimage
   (constToSeed C₀).injective.injOn).compl_mem_cofinite
  exact Filter.Eventually.mono hf (fun _ h=>by
   simpa only[Set.mem_preimage,Set.mem_ofPred_eq,Polynomial.IsRoot] using h)
 have hL:∀ᶠ x:L in Filter.cofinite, ∀j,
   (tuplePolynomial (b j)).eval x≠0:=
  Filter.eventually_all.2 fun j=>Polynomial.eventually_eval_ne_zero_cofinite
   (tuple_ne_zero (b j) (hb j))
 obtain⟨x,hx,hy⟩:=(hF.and hL).exists
 refine⟨fun i=>x^(i:ℕ), ?_, ?_⟩
 · rw[tupleEval] at hx
   simpa only[map_pow] using hx
 · intro j
   rw[←tupleEval]
   exact hy j
theorem commonChart{ι:Type*} [Finite ι](z:ι→K)(S:ι→(Polynomial K))
  (M:∀j,MarkLift (C₀:=C₀) R (z j) (S j))(hM:∀j,(M j).ConstantResidues):
  ∃A:CoefficientChart R (size R),
   ∀j i,seedInRoot (C₀:=C₀) R (A.coordinate i)∈(M j).V:=by
 classical
 let a (i:Fin (size R)):=seedInRoot (C₀:=C₀) R (coeff R i)
 have ha:∃i,a i≠0:=by
  obtain⟨i,hi⟩:=coeff_nonzero R
  exact⟨i,(map_ne_zero (seedInRoot (C₀:=C₀) R)).2 hi⟩
 choose pivot hp hv using fun j=>exists_pivot (M j).V a ha
 let u (j:ι) (i:Fin (size R)):(M j).V:=⟨a i/a (pivot j),hv j i⟩
 have hu (j:ι) (i:Fin (size R)):
   ∃k:L,IsLocalRing.residue (M j).V (u j i) =
    IsLocalRing.residue (M j).V ((M j).constant k):=by
  have he:seedInRoot (C₀:=C₀) R (coeff R i/coeff R (pivot j))=a i/a (pivot j):=by
   simp[a]
  obtain⟨k,hk⟩:=hM j (coeff R i/coeff R (pivot j)) (by rw[he];exact hv j i)
  have hsub:u j i=⟨seedInRoot (C₀:=C₀) R (coeff R i/coeff R (pivot j)),
    by rw[he];exact hv j i⟩:=Subtype.ext he.symm
  exact⟨k,hsub ▸ hk⟩
 choose b hb using hu
 have hb₀ (j:ι):∃i,b j i≠0:=by
  refine⟨pivot j, ?_⟩
  have hu1:u j (pivot j)=1:=Subtype.ext (div_self (hp j))
  intro hzero
  simpa[hzero,hu1] using hb j (pivot j)
 obtain⟨ℓ,hℓ,hℓb⟩:=linearForm (coeff R) (coeff_nonzero R) b hb₀
 refine⟨makeChart R ℓ hℓ, ?_⟩
 intro j i
 let d:(M j).V:= ∑k,(M j).constant (ℓ k)*u j k
 have hd:IsUnit d:=by
  apply(IsLocalRing.residue_ne_zero_iff_isUnit _).mp
  have he:=(map_ne_zero ((IsLocalRing.residue (M j).V).comp (M j).constant)).2 (hℓb j)
  letI:AddMonoidHomClass (↥(M j).V →+* IsLocalRing.ResidueField ↥(M j).V) ↥(M j).V (IsLocalRing.ResidueField ↥(M j).V):=RingHomClass.toAddMonoidHomClass
  letI:MonoidHomClass (↥(M j).V →+* IsLocalRing.ResidueField ↥(M j).V) ↥(M j).V (IsLocalRing.ResidueField ↥(M j).V):=RingHomClass.toMonoidHomClass
  simpa[d,hb j,map_sum,map_mul,RingHom.comp_apply] using he
 have hconst (k:L):((M j).constant k:RootField (C₀:=C₀) R) =
   seedInRoot (C₀:=C₀) R (constToSeed C₀ k):=by
  change ((M j).V.toSubring.subtype.comp (M j).ambient)
   (MvPolynomial.C (algebraMap L FX k))=_
  rw[(M j).generic_eq]
  simp only[generic,RingHom.comp_apply,genericRootMap,MvPolynomial.eval₂Hom_C,
   AdjoinRoot.mk_C]
  change AdjoinRoot.of (rootEquation (C₀:=C₀) R) (extendX C₀ (algebraMap L FX k))=_
  unfold seedInRoot
  rw[RingHom.comp_apply]
  congr 1
  rw[IsScalarTower.algebraMap_apply L (Polynomial L) FX]
  unfold extendX IsFractionRing.map
  rw[IsLocalization.map_eq]
  simp[insertConstant,insertX]
 have hdval:(d:RootField (C₀:=C₀) R)=seedInRoot (C₀:=C₀) R (chartDenominator R ℓ)/a (pivot j):=by
  change (M j).V.toSubring.subtype d=_
  letI:AddMonoidHomClass (↥(M j).V →+* RootField (C₀:=C₀) R) ↥(M j).V (RootField (C₀:=C₀) R):=RingHomClass.toAddMonoidHomClass
  letI:MonoidHomClass (↥(M j).V →+* RootField (C₀:=C₀) R) ↥(M j).V (RootField (C₀:=C₀) R):=RingHomClass.toMonoidHomClass
  simp only[d,chartDenominator,map_sum,map_mul,Finset.sum_div,mul_div_assoc]
  exact Finset.sum_congr rfl (fun k _=>congrArg₂ (· * ·) (hconst (ℓ k)) rfl)
 have hdv:=((M j).V.valuation_eq_one_iff d).1 hd
 rw[hdval] at hdv
 have hcancel:seedInRoot (C₀:=C₀) R ((makeChart R ℓ hℓ).coordinate i) =
   (a i/a (pivot j))/(seedInRoot (C₀:=C₀) R (chartDenominator R ℓ)/a (pivot j)):=by
  change seedInRoot (C₀:=C₀) R (coeff R i/chartDenominator R ℓ)=_
  rw[map_div₀]
  exact(div_div_div_cancel_right₀ (hp j) _ _).symm
 apply((M j).V.valuation_le_one_iff _).1
 rw[hcancel,map_div₀,hdv,div_one]
 exact(M j).V.valuation_le_one (u j i)
end
section
open scoped Polynomial
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
variable{C₀:ConstantSeeds} [Fact (Irreducible C₀)]{J:Ideal RootAmbient}{g:ℕ}
variable{R:PrimitiveRoot C₀ J g}
private def abscissa:FX:=algebraMap (Polynomial L) FX Polynomial.X
private theorem extend_abscissa:extendX C₀ abscissa=insertX C₀ Polynomial.X:=by
 unfold extendX abscissa IsFractionRing.map
 rw[IsLocalization.map_eq]
 simp[insertX]
private theorem extend_constant(a:L):
  extendX C₀ (algebraMap L FX a)=insertConstant C₀ (constToSeed C₀ a):=by
 rw[IsScalarTower.algebraMap_apply L (Polynomial L) FX]
 unfold extendX IsFractionRing.map
 rw[IsLocalization.map_eq]
 simp[insertConstant,insertX]
private def parameterMap(n:ℕ):ParameterRing n →+* SourceRing n:=
 MvPolynomial.eval₂Hom (MvPolynomial.C.comp (algebraMap L FX))
  (fun i=>MvPolynomial.X (some i))
private def equationInSource{n:ℕ}(A:CoefficientChart R n):SourceRing n:=
 A.equation.eval₂ (Polynomial.eval₂RingHom (parameterMap n) (MvPolynomial.C abscissa))
  (MvPolynomial.X none)
private theorem equation_mem_source{n:ℕ}(A:CoefficientChart R n):
  equationInSource A∈chartSource (C₀:=C₀) A:=by
 let F:=ConstantSeedX C₀
 let e:=MvPolynomial.eval₂Hom (constToSeed C₀) A.coordinate
 have hp:(chartRootMap (C₀:=C₀) A).comp (parameterMap n) =
   (Polynomial.C:F →+* (Polynomial F)).comp ((insertConstant C₀).comp e):=by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp[parameterMap,chartRootMap,extend_constant,e]
  · intro i
    simp[parameterMap,chartRootMap,e]
 have hx:(chartRootMap (C₀:=C₀) A).comp (Polynomial.eval₂RingHom (parameterMap n)
   (MvPolynomial.C abscissa)) =
   (Polynomial.C:F →+* (Polynomial F)).comp ((insertX C₀).comp (Polynomial.mapRingHom e)):=by
  apply Polynomial.ringHom_ext
  · intro a
    simpa[insertConstant] using RingHom.congr_fun hp a
  · simp[chartRootMap,extend_abscissa]
 change chartRootMap (C₀:=C₀) A (equationInSource A)∈Ideal.span {rootEquation (C₀:=C₀) R}
 rw[equationInSource,Polynomial.hom_eval₂,hx]
 have hy:chartRootMap (C₀:=C₀) A (MvPolynomial.X none)=Polynomial.X:=by simp[chartRootMap]
 rw[hy]
 change (A.equation.map ((insertX C₀).comp (Polynomial.mapRingHom e)))∈_
 rw[←Polynomial.map_map,A.generic_eq,Polynomial.map_mul,Polynomial.map_C]
 exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))
private theorem equation_eval_mark{n:ℕ}(A:CoefficientChart R n)
  (t:Fin n→ L)(S:(Polynomial K)):
  MvPolynomial.eval (markedPoint t S) (equationInSource A) =
   algebraMap (Polynomial L) FX ((specialize A.equation t).eval (liftPoly S)):=by
 let e:=MvPolynomial.eval t
 have hp:(MvPolynomial.eval (markedPoint t S)).comp (parameterMap n) =
   (algebraMap L FX).comp e:=by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp[parameterMap,e]
  · intro i
    simp[parameterMap,markedPoint,e]
 have hx:(MvPolynomial.eval (markedPoint t S)).comp
   (Polynomial.eval₂RingHom (parameterMap n) (MvPolynomial.C abscissa)) =
   (algebraMap (Polynomial L) FX).comp (Polynomial.mapRingHom e):=by
  apply Polynomial.ringHom_ext
  · intro a
    simp only[RingHom.comp_apply,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,
     Polynomial.coe_mapRingHom,Polynomial.map_C]
    rw[←RingHom.comp_apply,hp,RingHom.comp_apply,IsScalarTower.algebraMap_apply L (Polynomial L) FX]
    rfl
  · simp[abscissa]
 rw[equationInSource,Polynomial.hom_eval₂,hx,MvPolynomial.eval_X,markedPoint,atX]
 rw[specialize,Polynomial.eval_map,Polynomial.hom_eval₂]
section Lift
variable{z:K}{S:(Polynomial K)}(M:MarkLift (C₀:=C₀) R z S)
local notation "res" => IsLocalRing.residue M.V
local notation "inc" => M.V.toSubring.subtype
private def seedLift(i:Fin 2):M.V:=
 M.ambient (MvPolynomial.X (Fin.castLE (by decide:2≤3) i))
private def ordinateLift:M.V:=M.ambient (MvPolynomial.X 2)
private theorem generic_fx(x:FX):
  inc (M.fx x)=AdjoinRoot.of (rootEquation (C₀:=C₀) R) (extendX C₀ x):=by
 change ((inc).comp M.ambient) (MvPolynomial.C x)=_
 rw[M.generic_eq]
 simp[generic,genericRootMap]
private theorem generic_seed(i:Fin 2):
  inc (seedLift M i)=seedInRoot (C₀:=C₀) R (seedCoordinate C₀ i):=by
 change ((inc).comp M.ambient) (MvPolynomial.X (Fin.castLE (by decide:2≤3) i))=_
 rw[M.generic_eq]
 fin_cases i<;>simp[generic,genericRootMap,seedInRoot]
private theorem generic_y:inc (ordinateLift M)=AdjoinRoot.root (rootEquation (C₀:=C₀) R):=by
 change ((inc).comp M.ambient) (MvPolynomial.X 2)=_
 rw[M.generic_eq]
 simp[generic,genericRootMap]
private theorem seedVector(a b y:FX)(i:Fin 2):
  (![a,b,y]:Fin 3→FX) (Fin.castLE (by decide:2≤3) i)= ![a,b] i:=by
 fin_cases i<;>rfl
private theorem marked_seed(i:Fin 2):
  res (seedLift M i)=((res).comp M.fx)
   (![seedEmbedding z,(seedEmbedding z)^p] i):=by
 change ((res).comp M.ambient) (MvPolynomial.X (Fin.castLE (by decide:2≤3) i))=_
 rw[M.marked_eq]
 simp only[RingHom.comp_apply,rootMarkHom,MvPolynomial.eval_X]
 change res (M.fx (![seedEmbedding z,(seedEmbedding z)^p,atX S]
  (Fin.castLE (by decide:2≤3) i))) =
  res (M.fx (![seedEmbedding z,(seedEmbedding z)^p] i))
 rw[seedVector]
private theorem marked_y:res (ordinateLift M)=((res).comp M.fx) (atX S):=by
 change ((res).comp M.ambient) (MvPolynomial.X 2)=_
 rw[M.marked_eq]
 simp[rootMarkHom,MarkLift.fx]
private theorem eval_eq_zero{F E Q O σ:Type*} [Field F][Field E]
  [CommRing Q][CommRing O](inj:O →+* Q)(hi:Function.Injective inj)
  (r:O →+* E)(k:F →+* E)(u:MvPolynomial σ F →+* O)
  (pt:σ→F)(he:r.comp u=k.comp (MvPolynomial.eval pt))
  (f:MvPolynomial σ F)(hf:(inj.comp u) f=0):
  MvPolynomial.eval pt f=0:=by
 have hz:u f=0:=hi (by simpa only[RingHom.comp_apply,map_zero] using hf)
 apply k.injective
 simpa only[RingHom.comp_apply,hz,map_zero] using (RingHom.congr_fun he f).symm
variable{n:ℕ}(A:CoefficientChart R n)
variable(q:Fin n→M.V)(t:Fin n→ L)
private theorem baseMark_mem
  (hg:∀i,inc (q i)=seedInRoot (C₀:=C₀) R (A.coordinate i))
  (ht:∀i,res (q i)=res (M.constant (t i))):
  baseMark z t∈MvPolynomial.zeroLocus FX (chartBase (C₀:=C₀) A):=by
 let ev:=MvPolynomial.eval₂Hom M.fx (Sum.elim (seedLift M) q)
 have hgen:(inc).comp ev=(AdjoinRoot.of (rootEquation (C₀:=C₀) R)).comp (chartBaseMap (C₀:=C₀) A):=by
  apply MvPolynomial.ringHom_ext
  · intro x
    simpa[ev,chartBaseMap] using generic_fx M x
  · intro i
    cases i with
    | inl j=>simpa[ev,chartBaseMap,seedInRoot] using generic_seed M j
    | inr j=>simpa[ev,chartBaseMap,seedInRoot] using hg j
 have hmark:(res).comp ev=((res).comp M.fx).comp (MvPolynomial.eval (baseMark z t)):=by
  apply MvPolynomial.ringHom_ext
  · intro x
    simp[ev]
  · intro i
    cases i with
    | inl j=>simpa[ev,baseMark] using marked_seed M j
    | inr j=>simpa[ev,MarkLift.constant,baseMark] using ht j
 apply MvPolynomial.mem_zeroLocus_iff_le_ker_aeval.mpr
 intro f hf
 change MvPolynomial.eval (baseMark z t) f=0
 apply eval_eq_zero inc Subtype.val_injective res _ ev _ hmark
 rw[hgen,RingHom.comp_apply,show chartBaseMap (C₀:=C₀) A f=0 from hf,map_zero]
private theorem sourceMark_mem
  (hg:∀i,inc (q i)=seedInRoot (C₀:=C₀) R (A.coordinate i))
  (ht:∀i,res (q i)=res (M.constant (t i))):
  markedPoint t S∈MvPolynomial.zeroLocus FX (chartSource (C₀:=C₀) A):=by
 let ev:=MvPolynomial.eval₂Hom M.fx (fun i:Option (Fin n)=>i.elim (ordinateLift M) q)
 have hgen:(inc).comp ev=(AdjoinRoot.mk (rootEquation (C₀:=C₀) R)).comp (chartRootMap (C₀:=C₀) A):=by
  apply MvPolynomial.ringHom_ext
  · intro x
    simpa[ev,chartRootMap] using generic_fx M x
  · intro i
    cases i with
    | none=>simpa[ev,chartRootMap] using generic_y M
    | some j=>simpa[ev,chartRootMap,seedInRoot] using hg j
 have hmark:(res).comp ev=((res).comp M.fx).comp (MvPolynomial.eval (markedPoint t S)):=by
  apply MvPolynomial.ringHom_ext
  · intro x
    simp[ev]
  · intro i
    cases i with
    | none=>simpa[ev,markedPoint] using marked_y M
    | some j=>simpa[ev,MarkLift.constant,markedPoint] using ht j
 apply MvPolynomial.mem_zeroLocus_iff_le_ker_aeval.mpr
 intro f hf
 change MvPolynomial.eval (markedPoint t S) f=0
 apply eval_eq_zero inc Subtype.val_injective res _ ev _ hmark
 rw[hgen,RingHom.comp_apply]
 exact AdjoinRoot.mk_eq_zero.mpr (Ideal.mem_span_singleton.mp hf)
end Lift
theorem specializeChart{n:ℕ}(A:CoefficientChart R n)
  {z:K}{S:(Polynomial K)}(M:MarkLift (C₀:=C₀) R z S) (hM:M.ConstantResidues)
  (hreg:∀i,seedInRoot (C₀:=C₀) R (A.coordinate i)∈M.V):
  ∃t:Fin n→ L,
   baseMark z t∈MvPolynomial.zeroLocus FX (chartBase (C₀:=C₀) A) ∧
   markedPoint t S∈MvPolynomial.zeroLocus FX (chartSource (C₀:=C₀) A) ∧
   (specialize A.equation t).eval (liftPoly S)=0:=by
 classical
 let q (i:Fin n):M.V:=⟨seedInRoot (C₀:=C₀) R (A.coordinate i),hreg i⟩
 choose t ht using fun i=>hM (A.coordinate i) (hreg i)
 have hbase:=baseMark_mem M A q t (fun _=>rfl) ht
 have hsource:=sourceMark_mem M A q t (fun _=>rfl) ht
 refine⟨t,hbase,hsource, ?_⟩
 apply IsFractionRing.injective (Polynomial L) FX
 rw[map_zero, ←equation_eval_mark A t S]
 have he:=(MvPolynomial.mem_zeroLocus_iff_le_ker_aeval.mp hsource) (equation_mem_source A)
 exact he
end
end
section
open K1 K1_14 K1_14_2 K1_14_2_4_1
open scoped Polynomial
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
variable{C₀:ConstantSeeds} [Fact (Irreducible C₀)]{J:Ideal RootAmbient}{g:ℕ}
variable(R:PrimitiveRoot C₀ J g)
theorem ker_generic:RingHom.ker (generic (C₀:=C₀) R)=J:=by
 refine Eq.trans ?_ R.contraction.symm
 ext f
 change AdjoinRoot.mk (rootEquation (C₀:=C₀) R) (genericRootMap C₀ f)=0↔
  genericRootMap C₀ f∈Ideal.span {rootEquation (C₀:=C₀) R}
 rw[AdjoinRoot.mk_eq_zero,Ideal.mem_span_singleton]
private theorem liftEvaluation{A F E:Type*} [CommRing A][Field F][Field E]
  (j:A →+* F)(m:A →+* E)(s:E →+* A)
  (hm:RingHom.ker j≤RingHom.ker m)(hs:m.comp s=RingHom.id E):
  ∃(V:ValuationSubring F) (a:A →+* V),
   V.toSubring.subtype.comp a=j ∧
   (IsLocalRing.residue V).comp a=((IsLocalRing.residue V).comp (a.comp s)).comp m:=by
 let B:=j.range
 let q:A →+* B:=j.rangeRestrict
 let e:A ⧸ RingHom.ker j →+* E:=Ideal.Quotient.lift _ m hm
 let mB:B →+* E:=e.comp j.quotientKerEquivRange.symm.toRingHom
 have hq (f:A):mB (q f)=m f:=by
  change e (j.quotientKerEquivRange.symm (j.rangeRestrict f))=_
  rw[RingHom.quotientKerEquivRange,RingEquiv.symm_trans_apply,
   RingHom.quotientKerEquivOfSurjective_symm_apply j.rangeRestrict_surjective,
   Ideal.quotEquivOfEq_symm,Ideal.quotEquivOfEq_mk]
  rfl
 obtain⟨V,hBV,hnon⟩:=(RingHom.ker mB).image_subset_nonunits_valuationSubring
  (RingHom.ker_ne_top mB)
 let a:A →+* V:=j.codRestrict V.toSubring (fun f=>hBV ⟨f,rfl⟩)
 refine⟨V,a,rfl, ?_⟩
 apply RingHom.ext
 intro f
 let b:A:=f-s (m f)
 have hb:q b∈RingHom.ker mB:=by
  change mB (q b)=0
  rw[hq]
  simp only[b,map_sub, ←RingHom.comp_apply m s,hs,RingHom.id_apply,sub_self]
 have hv:a b∈IsLocalRing.maximalIdeal V:=
  V.coe_mem_nonunits_iff.mp (hnon ⟨q b,hb,rfl⟩)
 have hz:=(IsLocalRing.residue_eq_zero_iff _).2 hv
 simpa only[b,map_sub,sub_eq_zero,RingHom.comp_apply] using hz
theorem exists_markLift{z:K}{S:(Polynomial K)}(hm:OnRoot J z S):
  Nonempty (MarkLift (C₀:=C₀) R z S):=by
 have hk:RingHom.ker (generic (C₀:=C₀) R)≤RingHom.ker (rootMarkHom z S):=
  (ker_generic R).symm ▸ hm
 have hc:(rootMarkHom z S).comp MvPolynomial.C=RingHom.id FX:=by
  apply RingHom.ext
  intro x
  simp[rootMarkHom]
 obtain⟨V,a,hgen,hmark⟩:=
  liftEvaluation (generic (C₀:=C₀) R) (rootMarkHom z S) MvPolynomial.C hk hc
 exact⟨⟨V,a,hgen,hmark⟩⟩
end
section
open K1 K1_14 K1_14_2 K1_14_2_4 K1_14_2_4_1
open scoped Polynomial
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
def c1:Prop:=
 ∀(C₀:ConstantSeeds) [Fact (Irreducible C₀)],
  letI:Algebra L (ConstantSeedField C₀):=(constToSeed C₀).toAlgebra
  ∃i:Fin 2,IsTranscendenceBasis L (fun _:Unit=>seedCoordinate C₀ i)
def c2:Prop:=
 ∀(C₀:ConstantSeeds) [Fact (Irreducible C₀)] (J:Ideal RootAmbient) (g:ℕ)
  (R:PrimitiveRoot C₀ J g)(z:K)(S:(Polynomial K))(M:MarkLift (C₀:=C₀) R z S) (i:Fin 2),
  letI:Algebra L (ConstantSeedField C₀):=(constToSeed C₀).toAlgebra
  IsTranscendenceBasis L (fun _:Unit=>seedCoordinate C₀ i) →
  M.ConstantResidues
theorem of_children(h1:c1)(h2:c2):K1_14_2_4_1.c2:=by
 classical
 intro C₀ _ J g R T z s hmark
 obtain⟨i,hi⟩:=h1 C₀
 let I:= ↥(T:Set K)
 let M (j:I):MarkLift (C₀:=C₀) R (z j) (s j):=
  Classical.choice (exists_markLift R (hmark j j.property))
 have hM (j:I):(M j).ConstantResidues:=h2 C₀ J g R (z j) (s j) (M j) i hi
 obtain⟨A,hreg⟩:=commonChart R (z ∘ (Subtype.val:I→K)) (s ∘ Subtype.val) M hM
 choose t ht using fun j:I=>specializeChart A (M j) (hM j) (hreg j)
 let p (γ:K):=if hγ:γ∈T then t ⟨γ,hγ⟩ else fun _=>0
 refine⟨size R,A,p, ?_, ?_, ?_⟩
 · intro γ hγ
   simpa only[p,dite_eq_left hγ] using (ht ⟨γ,hγ⟩).1
 · intro γ hγ
   simpa only[p,dite_eq_left hγ] using (ht ⟨γ,hγ⟩).2.1
 · intro γ hγ
   simpa only[p,dite_eq_left hγ] using (ht ⟨γ,hγ⟩).2.2
end
end
end K1_14_2_4_1_2
section
namespace K1_14_2_4_1_2_2
noncomputable section
open K1 K1_14 K1_14_2 K1_14_2_4_1 K1_14_2_4_1_2
open scoped Polynomial
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
private theorem residue_isAlgebraic{k F E:Type} [Field k][Field F][Field E]
  [Algebra k F](f:F →+* E)(V:ValuationSubring E)(c:k →+* V)
  (hc:∀b,(c b:E)=f (algebraMap k F b))
  {t d:F}(ht:IsTranscendenceBasis k (fun _:Unit=>t))
  (hd:d≠0)(u:V)(hu:(u:E)=f d)(hu0:IsLocalRing.residue V u=0)
  (a:F)(x:V)(hx:(x:E)=f a):
  letI:Algebra k (IsLocalRing.ResidueField V):=
   ((IsLocalRing.residue V).comp c).toAlgebra
  IsAlgebraic k (IsLocalRing.residue V x):=by
 classical
 let res:=IsLocalRing.residue V
 let _:Algebra k (IsLocalRing.ResidueField V):=(res.comp c).toAlgebra
 by_contra htr
 have hres (q:(Polynomial k)) (hq:q≠0):res (q.eval₂ c x)≠0:=by
  rw[Polynomial.hom_eval₂]
  exact fun h=>hq ((transcendental_iff.mp htr) q h)
 have hinc:V.toSubring.subtype.comp c=f.comp (algebraMap k F):=
  RingHom.ext hc
 have hval (q:(Polynomial k)):
   V.toSubring.subtype (q.eval₂ c x)=f (Polynomial.aeval a q):=by
  rw[Polynomial.hom_eval₂,hinc,show V.toSubring.subtype x=f a from hx,
   Polynomial.aeval_def,Polynomial.hom_eval₂]
 have ha:Transcendental k a:=transcendental_iff.mpr fun q hq=>by
  by_contra hq0
  have he:q.eval₂ c x=0:=by
   apply V.toSubring.subtype_injective
   rw[hval,hq,map_zero,map_zero]
  exact hres q hq0 (by rw[he,map_zero])
 have haBasis:IsTranscendenceBasis k (fun _:Unit=>a):=
  ((algebraicIndependent_singleton_iff ()).mpr ha).isTranscendenceBasis_of_trdeg_le_of_finite
   ht.cardinalMk_eq_trdeg.ge
 let A:=Algebra.adjoin k (Set.range (fun _:Unit=>a))
 have halg:Algebra.IsAlgebraic A F:=haBasis.isAlgebraic
 have hrange:Set.range (fun _:Unit=>a)={a}:=by simp
 let v:=V.valuation.comap f
 let _:v.IsTrivialOn A:=by
  constructor
  intro b hb
  have hmem:(b:F)∈Algebra.adjoin k ({a}:Set F):=by
   rw[←hrange]
   exact b.property
  obtain⟨q,hq⟩:=Algebra.adjoin_mem_exists_aeval k a hmem
  have hq0:q≠0:=by
   intro h
   apply hb
   apply Subtype.ext
   simpa[h] using hq.symm
  have hunit:=(IsLocalRing.residue_ne_zero_iff_isUnit (q.eval₂ c x)).mp (hres q hq0)
  change V.valuation (f (b:F))=1
  rw[←hq, ←hval]
  exact(V.valuation_eq_one_iff _).mp hunit
 have hdv:v d≠1:=by
  intro h
  have he:V.valuation (u:E)=1:=by
   rw[hu]
   exact h
  exact(IsLocalRing.residue_ne_zero_iff_isUnit u).mpr
   ((V.valuation_eq_one_iff u).mpr he) hu0
 exact(v.transcendental_of_ne_one _ d hd hdv) (halg.isAlgebraic d)
private theorem residue_eq_constant{k E:Type} [Field k][IsAlgClosed k][Field E]
  [Algebra k E]{x:E}(hx:IsAlgebraic k x):∃b:k,x=algebraMap k E b:=by
 let A:=IntermediateField.adjoin k ({x}:Set E)
 let _:Algebra.IsAlgebraic k A:=IntermediateField.isAlgebraic_adjoin_simple hx.isIntegral
 have hA:A= ⊥ := IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic A
 have hxA:x∈A:=IntermediateField.subset_adjoin k _ (Set.mem_singleton x)
 rw[hA] at hxA
 obtain⟨b,hb⟩:=IntermediateField.mem_bot.mp hxA
 exact⟨b,hb.symm⟩
variable{C₀:ConstantSeeds} [Fact (Irreducible C₀)]{J:Ideal RootAmbient}{g:ℕ}
variable{R:PrimitiveRoot C₀ J g}{z:K}{S:(Polynomial K)}(M:MarkLift (C₀:=C₀) R z S)
private theorem generic_constant(b:L):
  (M.constant b:RootField (C₀:=C₀) R)=seedInRoot (C₀:=C₀) R (constToSeed C₀ b):=by
 change (M.V.toSubring.subtype.comp M.ambient) (MvPolynomial.C (algebraMap L FX b))=_
 rw[M.generic_eq]
 simp only[K1_14_2_4_1_2.generic,RingHom.comp_apply,genericRootMap,MvPolynomial.eval₂Hom_C,
  AdjoinRoot.mk_C]
 change AdjoinRoot.of (rootEquation (C₀:=C₀) R) (extendX C₀ (algebraMap L FX b))=_
 unfold seedInRoot
 rw[RingHom.comp_apply]
 congr 1
 rw[IsScalarTower.algebraMap_apply L (Polynomial L) FX]
 unfold extendX IsFractionRing.map
 rw[IsLocalization.map_eq]
 simp[insertConstant,insertX]
private def seedVariable(i:Fin 2):RootAmbient:=
 MvPolynomial.X (Fin.castLE (by decide:2≤3) i)
private theorem generic_coordinate(i:Fin 2):
  (M.ambient (seedVariable i):RootField (C₀:=C₀) R)=seedInRoot (C₀:=C₀) R (seedCoordinate C₀ i):=by
 change (M.V.toSubring.subtype.comp M.ambient) (seedVariable i)=_
 rw[M.generic_eq]
 fin_cases i<;>simp[seedVariable,K1_14_2_4_1_2.generic,genericRootMap,seedInRoot]
private def markedConstant(z:K)(i:Fin 2):L:=
 ![algebraMap K L z,(algebraMap K L z)^p] i
private theorem seedEmbedding_eq(z:K):
  seedEmbedding z=algebraMap L FX (algebraMap K L z):=by
 rw[IsScalarTower.algebraMap_apply L (Polynomial L) FX]
 rfl
private theorem markVector(a:L)(e:ℕ)(y:FX)(i:Fin 2):
  (![algebraMap L FX a,(algebraMap L FX a)^e,y]:Fin 3→FX)
   (Fin.castLE (by decide:2≤3) i)=algebraMap L FX (![a,a^e] i):=by
 fin_cases i
 · rfl
 · exact(map_pow (algebraMap L FX) a e).symm
private theorem marked_coordinate(i:Fin 2):
  IsLocalRing.residue M.V (M.ambient (seedVariable i)) =
   IsLocalRing.residue M.V (M.constant (markedConstant z i)):=by
 change ((IsLocalRing.residue M.V).comp M.ambient) (seedVariable i)=_
 rw[M.marked_eq]
 simp only[seedVariable,RingHom.comp_apply,rootMarkHom,MvPolynomial.eval_X]
 change IsLocalRing.residue M.V (M.fx (![seedEmbedding z,(seedEmbedding z)^p,atX S]
  (Fin.castLE (by decide:2≤3) i))) =
  IsLocalRing.residue M.V (M.fx (algebraMap L FX (markedConstant z i)))
 rw[seedEmbedding_eq,markVector]
 rfl
theorem proof:K1_14_2_4_1_2.c2:=by
 intro C₀ _ J g R z S M i
 let _:Algebra L (ConstantSeedField C₀):=(constToSeed C₀).toAlgebra
 intro hi a ha
 let t:=seedCoordinate C₀ i
 let b:=markedConstant z i
 let d:=t-algebraMap L (ConstantSeedField C₀) b
 have hd:d≠0:=by
  have htr:Transcendental L t:=hi.1.transcendental ()
  intro h
  refine htr ⟨Polynomial.X-Polynomial.C b,Polynomial.X_sub_C_ne_zero b, ?_⟩
  simpa using h
 let u:M.V:=M.ambient (seedVariable i)-M.constant b
 have hu:(u:RootField (C₀:=C₀) R)=seedInRoot (C₀:=C₀) R d:=by
  change (M.ambient (seedVariable i):RootField (C₀:=C₀) R)-(M.constant b:RootField (C₀:=C₀) R)=_
  simp only[generic_coordinate,generic_constant,d,t,map_sub]
  rfl
 have hu0:IsLocalRing.residue M.V u=0:=by
  change IsLocalRing.residue M.V (M.ambient (seedVariable i)-M.constant b)=0
  rw[RingHom.map_sub,marked_coordinate,sub_self]
 let x:M.V:=⟨seedInRoot (C₀:=C₀) R a,ha⟩
 let _:Algebra L (IsLocalRing.ResidueField M.V):=
  ((IsLocalRing.residue M.V).comp M.constant).toAlgebra
 have hx:=residue_isAlgebraic (seedInRoot (C₀:=C₀) R) M.V M.constant (generic_constant M)
  hi hd u hu hu0 a x rfl
 exact residue_eq_constant hx
end
end K1_14_2_4_1_2_2
end
section
namespace K1_14_2_4_1_2_1
noncomputable section
open K1_14 K1_14_2_4_1
open MvPolynomial
local instance seedAlgebra (C₀:ConstantSeeds):Algebra L (ConstantSeedField C₀):=
 (constToSeed C₀).toAlgebra
variable(C₀:ConstantSeeds)
private theorem seed_aeval(f:ConstantSeeds):
  aeval (seedCoordinate C₀) f =
   algebraMap (ConstantSeedRing C₀) (ConstantSeedField C₀)
    (Ideal.Quotient.mk (constantIdeal C₀) f):=by
 let q:ConstantSeeds →ₐ[L] ConstantSeedField C₀:=
  ⟨(algebraMap (ConstantSeedRing C₀) (ConstantSeedField C₀)).comp
   (Ideal.Quotient.mk (constantIdeal C₀)),fun _=>rfl⟩
 have hq:aeval (seedCoordinate C₀)=q:=
  MvPolynomial.algHom_ext fun i=>aeval_X (seedCoordinate C₀) i
 exact DFunLike.congr_fun hq f
private theorem seed_aeval_eq_zero(f:ConstantSeeds):
  aeval (seedCoordinate C₀) f=0↔C₀∣f:=by
 rw[seed_aeval]
 rw[map_eq_zero_iff _ (IsFractionRing.injective (ConstantSeedRing C₀) (ConstantSeedField C₀)),
  Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton]
variable[hC:Fact (Irreducible C₀)]
private theorem independent_coordinate{i j:Fin 2}(hij:i≠j)(hj:j∈C₀.vars):
  AlgebraicIndependent L (fun _:Unit=>seedCoordinate C₀ i):=by
 classical
 refine algebraicIndependent_iff.mpr fun f hf=> ?_
 let r:Unit→Fin 2:=fun _=>i
 have hz:aeval (seedCoordinate C₀) (rename r f)=0:=by
  rw[aeval_rename]
  exact hf
 obtain⟨g,hg⟩:=(seed_aeval_eq_zero C₀ _).mp hz
 by_contra hf0
 have hr:rename r f≠0:=by
  intro h
  apply hf0
  apply rename_injective r (Function.injective_of_subsingleton _)
  simpa only[map_zero] using h
 have hg0:g≠0:=by
  intro h
  exact hr (by simp[hg,h])
 have hd:(rename r f).degreeOf j=0:=by
  by_contra hd
  obtain⟨a,_,ha⟩:=mem_vars_rename r f (mem_vars_iff_degreeOf_ne_zero.mpr hd)
  exact hij ha
 rw[hg,degreeOf_mul_eq hC.out.ne_zero hg0] at hd
 exact(mem_vars_iff_degreeOf_ne_zero.mp hj) (Nat.eq_zero_of_add_eq_zero_right hd)
private theorem algebraic_of_coordinates
  (A:Subalgebra L (ConstantSeedField C₀))
  (h:∀i,IsAlgebraic A (seedCoordinate C₀ i)):
  Algebra.IsAlgebraic A (ConstantSeedField C₀):=by
 have hle:Algebra.adjoin L (Set.range (seedCoordinate C₀)) ≤
   (Subalgebra.algebraicClosure A (ConstantSeedField C₀)).restrictScalars L:=by
  refine Algebra.adjoin_le ?_
  rintro _ ⟨i,rfl⟩
  exact h i
 have him (a:ConstantSeedRing C₀):
   IsAlgebraic A (algebraMap (ConstantSeedRing C₀) (ConstantSeedField C₀) a):=by
  obtain⟨f,rfl⟩:=Ideal.Quotient.mk_surjective (I:=constantIdeal C₀) a
  apply hle
  rw[Algebra.adjoin_range_eq_range_aeval]
  exact⟨f,seed_aeval C₀ f⟩
 refine⟨fun x=> ?_⟩
 obtain⟨r,s,_,rfl⟩:=IsFractionRing.div_surjective (ConstantSeedRing C₀) x
 rw[div_eq_mul_inv]
 exact(him r).mul (him s).inv
theorem proof:K1_14_2_4_1_2.c1:=by
 classical
 intro C₀ hC
 have hvars:C₀.vars.Nonempty:=by
  by_contra h
  have hconst:=vars_eq_empty_iff_eq_C.mp (Finset.not_nonempty_iff_eq_empty.mp h)
  have hcoeff:C₀.coeff 0≠0:=by
   intro he
   exact hC.out.ne_zero (by simpa only[he,map_zero] using hconst)
  exact hC.out.not_isUnit (hconst ▸ (isUnit_iff_ne_zero.mpr hcoeff).map MvPolynomial.C)
 obtain⟨j,hj⟩:=hvars
 let i:=j.succAbove (0:Fin 1)
 have hcover (k:Fin 2):k=i∨k=j:=by
  by_cases hk:k=j
  · exact Or.inr hk
  · obtain⟨l,rfl⟩:=Fin.exists_succAbove_eq hk
    exact Or.inl (congrArg j.succAbove (Subsingleton.elim l 0))
 let x:Unit→ ConstantSeedField C₀:=fun _=>seedCoordinate C₀ i
 have hi:AlgebraicIndependent L x:=independent_coordinate C₀ (j.succAbove_ne 0) hj
 refine⟨i,hi.isTranscendenceBasis_iff_isAlgebraic.mpr ?_⟩
 let A:=Algebra.adjoin L (Set.range x)
 change Algebra.IsAlgebraic A (ConstantSeedField C₀)
 have hjalg:IsAlgebraic A (seedCoordinate C₀ j):=by
  by_contra h
  have hind:=(hi.option_iff_transcendental (seedCoordinate C₀ j)).mpr h
  let e:Fin 2 ≃ Option Unit:=
   (finSuccEquiv' j).trans (Equiv.optionCongr (Equiv.ofUnique (Fin 1) Unit))
  have hindices:(fun o:Option Unit=>o.elim (seedCoordinate C₀ j) x) ∘ e =
    seedCoordinate C₀:=by
   funext k
   rcases hcover k with rfl | rfl
   · simp[e,i,x,finSuccEquiv'_succAbove]
   · simp[e,finSuccEquiv'_at]
  have hpair:AlgebraicIndependent L (seedCoordinate C₀):=
   hindices ▸ hind.comp e e.injective
  exact hC.out.ne_zero (hpair.eq_zero_of_aeval_eq_zero C₀
   ((seed_aeval_eq_zero C₀ C₀).mpr (dvd_refl C₀)))
 apply algebraic_of_coordinates C₀ A
 intro k
 rcases hcover k with rfl | rfl
 · exact isAlgebraic_algebraMap (⟨seedCoordinate C₀ i,Algebra.subset_adjoin ⟨(),rfl⟩⟩:A)
 · exact hjalg
end
end K1_14_2_4_1_2_1
end
end
end
section
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
end
