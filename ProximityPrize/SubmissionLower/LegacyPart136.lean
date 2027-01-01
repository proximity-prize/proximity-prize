import ProximityPrize.SubmissionLower.SliceBox
set_option autoImplicit false
section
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
section
namespace K1_14_2_4_1
noncomputable section
open K1 K1_14 K1_14_2 K1_14_2_4
open scoped Polynomial BigOperators
private def abscissa:FX:=algebraMap (Polynomial L) FX Polynomial.X
private def coefficientsAtX(n:ℕ):(Polynomial (ParameterRing n)) →+* ParameterGeometry n:=
 Polynomial.eval₂RingHom (MvPolynomial.map (algebraMap L FX)) (MvPolynomial.C abscissa)
def equationAtX{n:ℕ}(f:FamilyEquation n):(Polynomial (ParameterGeometry n)):=
 f.map (coefficientsAtX n)
def chartResultant{n:ℕ}(f:FamilyEquation n)(g:ℕ):ParameterGeometry n:=
 (equationAtX f).resultant (equationAtX f).derivative g (g-1)
private theorem coefficient_degree{n:ℕ}{f:FamilyEquation n}{g:ℕ}
  (hf:FamilyDegree f g)(j:ℕ):((equationAtX f).coeff j).totalDegree≤1:=by
 rw[equationAtX,Polynomial.coeff_map,(f.coeff j).as_sum_range_C_mul_X_pow,map_sum]
 apply MvPolynomial.totalDegree_finsetSum_le
 intro i _
 rw[map_mul,map_pow]
 simp only[coefficientsAtX,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,
  Polynomial.eval₂_X]
 rw[←map_pow MvPolynomial.C]
 have hm:(MvPolynomial.map (algebraMap L FX) ((f.coeff j).coeff i)).totalDegree ≤
   ((f.coeff j).coeff i).totalDegree:=by
  unfold MvPolynomial.totalDegree
  exact Finset.sup_mono (MvPolynomial.support_map_subset (algebraMap L FX) ((f.coeff j).coeff i))
 exact(MvPolynomial.totalDegree_mul _ _).trans (by
  rw[MvPolynomial.totalDegree_C,add_zero]
  exact hm.trans (hf.2 j i))
theorem chartResultant_degree{n:ℕ}{f:FamilyEquation n}{g:ℕ}
  (hf:FamilyDegree f g)(hg:0<g):(chartResultant f g).totalDegree≤taylorPower g:=by
 classical
 let F:=equationAtX f
 have hd (i:ℕ):(F.derivative.coeff i).totalDegree≤1:=by
  have hcast:((i:ParameterGeometry n)+1)=MvPolynomial.C ((i:FX)+1):=by simp
  rw[Polynomial.coeff_derivative,hcast]
  exact(MvPolynomial.totalDegree_mul _ _).trans (by
   simpa only[MvPolynomial.totalDegree_C,add_zero] using coefficient_degree hf (i+1))
 let M:=Polynomial.sylvester F F.derivative g (g-1)
 have hentry (i j:Fin (g+(g-1))):(M i j).totalDegree≤1:=by
  cases j using Fin.addCases with
  | left j=>
   simp only[M,Polynomial.sylvester,Matrix.of_apply,Fin.addCases_left]
   split_ifs
   · exact hd _
   · simp
  | right j=>
   simp only[M,Polynomial.sylvester,Matrix.of_apply,Fin.addCases_right]
   split_ifs
   · exact coefficient_degree hf _
   · simp
 change M.det.totalDegree≤_
 rw[Matrix.det_apply']
 apply MvPolynomial.totalDegree_finsetSum_le
 intro σ _
 have hsign:((Equiv.Perm.sign σ:ℤ):ParameterGeometry n) =
   MvPolynomial.C ((Equiv.Perm.sign σ:ℤ):FX):=by simp
 rw[hsign]
 refine(MvPolynomial.totalDegree_mul _ _).trans ?_
 rw[MvPolynomial.totalDegree_C,zero_add]
 refine(MvPolynomial.totalDegree_finsetProd _ _).trans ?_
 calc
  _≤ ∑_:Fin (g+(g-1)),1:=Finset.sum_le_sum (fun i _=>hentry (σ i) i)
  _=taylorPower g:=by simp[taylorPower];omega
private theorem embed_abscissa(C₀:ConstantSeeds)[Fact (Irreducible C₀)]:
  extendX C₀ abscissa=insertX C₀ Polynomial.X:=by
 unfold extendX abscissa IsFractionRing.map
 rw[IsLocalization.map_eq]
 simp[insertX]
private theorem embed_constant(C₀:ConstantSeeds)[Fact (Irreducible C₀)](a:L):
  extendX C₀ (algebraMap L FX a)=insertConstant C₀ (constToSeed C₀ a):=by
 rw[IsScalarTower.algebraMap_apply L (Polynomial L) FX]
 unfold extendX IsFractionRing.map
 rw[IsLocalization.map_eq]
 simp[insertConstant,insertX]
theorem chartEvaluation{C₀:ConstantSeeds} [Fact (Irreducible C₀)] {J g n}
  {R:PrimitiveRoot C₀ J g}(A:CoefficientChart R n):
  ((chartBaseMap A).comp (parameterInclusion n)).comp (coefficientsAtX n) =
   (insertX C₀).comp
    (Polynomial.mapRingHom (MvPolynomial.eval₂Hom (constToSeed C₀) A.coordinate)):=by
 apply Polynomial.ringHom_ext
 · have hc:((chartBaseMap A).comp (parameterInclusion n)).comp
     (MvPolynomial.map (algebraMap L FX)) =
     (insertConstant C₀).comp (MvPolynomial.eval₂Hom (constToSeed C₀) A.coordinate):=by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp[chartBaseMap,parameterInclusion,embed_constant]
    · intro i
      simp[chartBaseMap,parameterInclusion]
   intro a
   simpa only[RingHom.comp_apply,coefficientsAtX,Polynomial.coe_eval₂RingHom,
    Polynomial.eval₂_C,Polynomial.coe_mapRingHom,Polynomial.map_C,insertConstant] using
    DFunLike.congr_fun hc a
 · simpa[coefficientsAtX,chartBaseMap,parameterInclusion] using embed_abscissa C₀
private def parameterEval{n:ℕ}(t:Fin n→ L):ParameterGeometry n →+* FX:=
 MvPolynomial.eval (algebraMap L FX ∘ t)
private theorem liftEvaluation{n:ℕ}(t:Fin n→ L):
  (parameterEval t).comp (coefficientsAtX n) =
   (algebraMap (Polynomial L) FX).comp (Polynomial.mapRingHom (MvPolynomial.eval t)):=by
 apply Polynomial.ringHom_ext
 · have hc:(parameterEval t).comp (MvPolynomial.map (algebraMap L FX)) =
     (algebraMap L FX).comp (MvPolynomial.eval t):=by
    apply MvPolynomial.ringHom_ext<;>simp[parameterEval]
   intro a
   simp only[RingHom.comp_apply,coefficientsAtX,Polynomial.coe_eval₂RingHom,
    Polynomial.eval₂_C,Polynomial.coe_mapRingHom,Polynomial.map_C]
   calc
    _=algebraMap L FX (MvPolynomial.eval t a):=DFunLike.congr_fun hc a
    _=_:=by rw[IsScalarTower.algebraMap_apply L (Polynomial L) FX];rfl
 · simp[parameterEval,coefficientsAtX,abscissa]
theorem resultant_at_mark{n:ℕ}(f:FamilyEquation n)(g:ℕ)(z:K)(t:Fin n→ L):
  MvPolynomial.aeval (baseMark z t) (parameterInclusion n (chartResultant f g)) =
   parameterEval t (chartResultant f g):=by
 change MvPolynomial.eval (baseMark z t) (MvPolynomial.rename Sum.inr (chartResultant f g))=_
 rw[MvPolynomial.eval_rename]
 rfl
theorem simple_of_resultant{n:ℕ}{f:FamilyEquation n}{g:ℕ}
  (hf:FamilyDegree f g)(hg:0<g){z:K}{t:Fin n→ L}{S:(Polynomial K)}
  (hr:(specialize f t).eval (liftPoly S)=0)
  (hres:MvPolynomial.aeval (baseMark z t) (parameterInclusion n (chartResultant f g))≠0):
  (specialize f t).derivative.eval (liftPoly S)≠0:=by
 rw[resultant_at_mark] at hres
 have hmap:(equationAtX f).map (parameterEval t) =
   (specialize f t).map (algebraMap (Polynomial L) FX):=by
  rw[equationAtX,specialize,Polynomial.map_map,Polynomial.map_map,liftEvaluation]
 have hdeg:(equationAtX f).natDegree≤g:=Polynomial.natDegree_map_le.trans hf.1
 have hroot:((equationAtX f).map (parameterEval t)).eval (atX S)=0:=by
  rw[hmap,atX,Polynomial.eval_map_apply,hr,map_zero]
 have hsimple:=Polynomial.eval_derivative_map_ne_zero_of_resultant_derivative_padded_ne_zero
  (parameterEval t) (equationAtX f) hdeg hg hres _ hroot
 intro h
 apply hsimple
 rw[hmap,Polynomial.derivative_map,atX,Polynomial.eval_map_apply,h,map_zero]
end
end K1_14_2_4_1
end
namespace K1_14_2_4_1_3
noncomputable section
section
open K1_14 K1_14_2 K1_14_2_4 K1_14_2_4_1
open scoped BigOperators Polynomial
def coefficientIdeal{C₀:ConstantSeeds} [Fact (Irreducible C₀)] {J g n}
  {R:PrimitiveRoot C₀ J g}(A:CoefficientChart R n):Ideal (ParameterRing n):=
 RingHom.ker (MvPolynomial.eval₂Hom (constToSeed C₀) A.coordinate)
def seedDegree{C₀:ConstantSeeds} [Fact (Irreducible C₀)] {J g n}
  {R:PrimitiveRoot C₀ J g}(A:CoefficientChart R n):ℕ:=
 letI:Algebra L (ConstantSeedField C₀):=(constToSeed C₀).toAlgebra
 let F:=IntermediateField.adjoin L (Set.range A.coordinate)
 Module.finrank F (ConstantSeedField C₀)
abbrev extendedIdeal{k σ:Type*} [Field k] (E:Type*) [Field E] [Algebra k E]
  (I:Ideal (MvPolynomial σ k)):Ideal (MvPolynomial σ E):=
 I.map (MvPolynomial.map (algebraMap k E))
abbrev cutQuotient{k σ:Type*} [Field k] (I:Ideal (MvPolynomial σ k))
  (f:MvPolynomial σ k):=
 MvPolynomial σ k ⧸ (I⊔Ideal.span {f})
def coefficientCut(n:ℕ):MvPolynomial (Fin n) (SliceField n):=
 (∑i:Fin n,MvPolynomial.C (sliceVariable (some i))*MvPolynomial.X i) -
  MvPolynomial.C (sliceVariable (n:=n) none)
def ordinateForm{n:ℕ}(f:FamilyEquation n):MvPolynomial (Fin n) SeedField:=
 (equationAtX f).eval₂ (MvPolynomial.map (algebraMap FX SeedField))
  (MvPolynomial.C (generic 1))
abbrev CoefficientSection{C₀:ConstantSeeds} [Fact (Irreducible C₀)] {J g n}
  {R:PrimitiveRoot C₀ J g}(A:CoefficientChart R n):=
 cutQuotient (extendedIdeal (SliceField n) (coefficientIdeal A)) (coefficientCut n)
abbrev OrdinateSection{C₀:ConstantSeeds} [Fact (Irreducible C₀)] {J g n}
  {R:PrimitiveRoot C₀ J g}(A:CoefficientChart R n):=
 cutQuotient (extendedIdeal SeedField (coefficientIdeal A)) (ordinateForm A.equation)
structure RegularLinearCut{k σ:Type*} [Field k] (I:Ideal (MvPolynomial σ k))
  (f:MvPolynomial σ k):Prop where
 degree:f.totalDegree≤1
 regular:IsLeftRegular (Ideal.Quotient.mk I f)
 boundary:∃N:ℕ, ∀d:ℕ,N≤d →
  ∀x∈MvPolynomial.quotientDegreeLE I (d+1),
   Ideal.Quotient.mk I f*x∈MvPolynomial.quotientDegreeLE I (d+1) →
    x∈MvPolynomial.quotientDegreeLE I d
theorem coefficient_representation{C₀:ConstantSeeds} [Fact (Irreducible C₀)] {J g n}
  {R:PrimitiveRoot C₀ J g}(A:CoefficientChart R n)(i:Fin n):
  ∃j k,(A.equation.coeff j).coeff k-MvPolynomial.X i∈coefficientIdeal A:=by
 obtain⟨j,k,hi⟩:=A.coordinates_are_coefficients i
 refine⟨j,k, ?_⟩
 have h:=congrArg (fun F:(Polynomial ((Polynomial (ConstantSeedField C₀))))=>(F.coeff j).coeff k)
  A.generic_eq
 simp only[Polynomial.coeff_map,Polynomial.coe_mapRingHom] at h
 change MvPolynomial.eval₂Hom (constToSeed C₀) A.coordinate
  ((A.equation.coeff j).coeff k-MvPolynomial.X i)=0
 rw[map_sub,MvPolynomial.eval₂Hom_X']
 exact sub_eq_zero.mpr (h.trans hi.symm)
theorem coefficient_normalization{C₀:ConstantSeeds} [Fact (Irreducible C₀)] {J g n}
  {R:PrimitiveRoot C₀ J g}(A:CoefficientChart R n):
  ∃ℓ:Fin n→ L,
   (∑i,MvPolynomial.C (ℓ i)*MvPolynomial.X i)-1∈coefficientIdeal A:=by
 obtain⟨ℓ,hℓ⟩:=A.normalized
 refine⟨ℓ, ?_⟩
 change MvPolynomial.eval₂Hom (constToSeed C₀) A.coordinate
  ((∑i,MvPolynomial.C (ℓ i)*MvPolynomial.X i)-1)=0
 simp only[map_sub,map_sum,map_mul,MvPolynomial.eval₂Hom_C,MvPolynomial.eval₂Hom_X',
  map_one,sub_eq_zero]
 exact hℓ
end
section
open Algebra MvPolynomial K1_14 K1_14_2_4 K1_14_2_4_1
open scoped Polynomial
private theorem dim_of_field{k σ E:Type} [Field k][Finite σ][Field E][Algebra k E]
  (f:MvPolynomial σ k →ₐ[k] E)(hE:trdeg k E≤1):
  (affineHilbertPolynomial (RingHom.ker f.toRingHom)).natDegree≤1:=by
 let I:=RingHom.ker f.toRingHom
 let:I.IsPrime:=RingHom.ker_isPrime f.toRingHom
 let ι:(MvPolynomial σ k ⧸ I) →ₐ[k] E:=
  ⟨RingHom.kerLift f.toRingHom,fun r=>f.commutes r⟩
 have hi:Function.Injective ι:=RingHom.kerLift_injective f.toRingHom
 obtain⟨d,u,hu,hfin⟩:=exists_finite_inj_algHom_of_fg k (MvPolynomial σ k ⧸ I)
 have h:=(trdeg_le_of_injective (ι.comp u) (hi.comp hu)).trans hE
 rw[MvPolynomial.trdeg_of_isDomain,Cardinal.lift_id,Cardinal.mk_fin] at h
 rw[natDegree_affineHilbertPolynomial_eq_card_of_finite_of_injective u hfin hu,Nat.card_fin]
 exact_mod_cast h
private theorem trdeg_fraction(k B:Type)[Field k][CommRing B][IsDomain B]
  [Algebra k B]:trdeg k (FractionRing B)=trdeg k B:=by
 let:Algebra.IsAlgebraic B (FractionRing B):=
  (IsFractionRing.comap_isAlgebraic_iff (K:=FractionRing B)).mpr inferInstance
 rw[←trdeg_add_eq k B,trdeg_eq_zero (R:=B),add_zero]
private theorem trdeg_of_normalization{k B:Type} [Field k][CommRing B][IsDomain B]
  [Algebra k B]{d:ℕ}(u:MvPolynomial (Fin d) k →ₐ[k] B)
  (hu:Function.Injective u)(hfin:u.Finite):trdeg k B=d:=by
 let P:=MvPolynomial (Fin d) k
 let:Algebra P B:=u.toRingHom.toAlgebra
 let:IsScalarTower k P B:=IsScalarTower.of_algHom u
 let:FaithfulSMul P B:=(faithfulSMul_iff_algebraMap_injective P B).mpr hu
 let:Module.Finite P B:=hfin
 rw[←trdeg_add_eq k P,trdeg_eq_zero (R:=P),add_zero,
  MvPolynomial.trdeg_of_isDomain,Cardinal.lift_id,Cardinal.mk_fin]
private theorem seed_trdeg(C₀:ConstantSeeds) [hC:Fact (Irreducible C₀)]:
  trdeg L (ConstantSeedField C₀)≤1:=by
 let B:=ConstantSeedRing C₀
 obtain⟨d,u,hu,hfin⟩:=exists_finite_inj_algHom_of_fg L B
 have hdim:(affineHilbertPolynomial (constantIdeal C₀)).natDegree≤1:=by
  simpa using natDegree_affineHilbertPolynomial_le_of_mem (I:=constantIdeal C₀)
   hC.out.ne_zero (Ideal.mem_span_singleton_self C₀)
 rw[natDegree_affineHilbertPolynomial_eq_card_of_finite_of_injective u hfin hu,
  Nat.card_fin] at hdim
 rw[trdeg_fraction L B,trdeg_of_normalization u hu hfin]
 exact_mod_cast hdim
private theorem extend_constant(C₀:ConstantSeeds)[Fact (Irreducible C₀)](a:L):
  extendX C₀ (algebraMap L FX a)=algebraMap L (ConstantSeedX C₀) a:=by
 rw[IsScalarTower.algebraMap_apply L (Polynomial L) FX]
 unfold extendX IsFractionRing.map
 rw[IsLocalization.map_eq]
 rw[IsScalarTower.algebraMap_apply L (Polynomial (ConstantSeedField C₀)) (ConstantSeedX C₀)]
 simp only[Polynomial.coe_mapRingHom,Polynomial.algebraMap_apply,Polynomial.map_C]
 rfl
private theorem graph_dim{k F E Q σ:Type} [Field k][Field F][Field E][Field Q]
  [Finite σ][Algebra k F][Algebra k E][Algebra k Q][Algebra E Q]
  [IsScalarTower k E Q](i:F →ₐ[k] Q)(f:MvPolynomial σ F →+* Q)
  (hf:∀a,f (MvPolynomial.C a)=i a)
  (hF:trdeg k F=1)(hQ:trdeg E Q=1)(hE:trdeg k E≤1):
  (affineHilbertPolynomial (RingHom.ker f)).natDegree≤1:=by
 let:Algebra F Q:=i.toRingHom.toAlgebra
 let:IsScalarTower k F Q:=IsScalarTower.of_algHom i
 let φ:MvPolynomial σ F →ₐ[F] Q:=⟨f,hf⟩
 apply dim_of_field φ
 apply(Cardinal.add_le_add_iff_of_lt_aleph0 (γ:=1) (by simp)).mp
 calc
  trdeg F Q+1=trdeg k Q:=by rw[add_comm, ←hF,trdeg_add_eq k F]
  _=trdeg k E+1:=by rw[←trdeg_add_eq k E,hQ]
  _≤1+1:=add_le_add_left hE 1
theorem chart_dimension{C₀:ConstantSeeds} [Fact (Irreducible C₀)] {J g n}
  {R:PrimitiveRoot C₀ J g}(A:CoefficientChart R n):
  (affineHilbertPolynomial (chartBase A)).natDegree≤1 ∧
   (affineHilbertPolynomial (coefficientIdeal A)).natDegree≤1:=by
 let E:=ConstantSeedField C₀
 let Q:=ConstantSeedX C₀
 have hFX:trdeg L FX=1:=(trdeg_fraction L (Polynomial L)).trans Polynomial.trdeg_of_isDomain
 have hX:trdeg E Q=1:=(trdeg_fraction E (Polynomial E)).trans Polynomial.trdeg_of_isDomain
 let i:FX →ₐ[L] Q:=⟨extendX C₀,extend_constant C₀⟩
 let u:ParameterRing n →ₐ[L] E:=
  ⟨MvPolynomial.eval₂Hom (constToSeed C₀) A.coordinate,MvPolynomial.eval₂Hom_C _ _⟩
 exact⟨graph_dim i (chartBaseMap A) (MvPolynomial.eval₂Hom_C _ _) hFX hX (seed_trdeg C₀),
  dim_of_field u (seed_trdeg C₀)⟩
end
section
open MvPolynomial
variable{k σ:Type*} [Field k]
private theorem strict_mul{I:Ideal (MvPolynomial σ k)}{f:MvPolynomial σ k}
  (h:RegularLinearCut I f):
  ∃N:ℕ, ∀d:ℕ,N≤d→ ∀x:MvPolynomial σ k ⧸ I,
   Ideal.Quotient.mk I f*x∈quotientDegreeLE I (d+1) →
    x∈quotientDegreeLE I d:=by
 obtain⟨N,hN⟩:=h.boundary
 refine⟨N, ?_⟩
 intro d hd x hfx
 have shrink:∀r,x∈quotientDegreeLE I (d+r)→x∈quotientDegreeLE I d:=by
  intro r
  induction r with
  | zero=>exact id
  | succ r ih=>
    intro hx
    apply ih
    exact hN (d+r) (by omega) x hx
     (quotientDegreeLE_mono I (by omega) hfx)
 obtain⟨r,hr⟩:=exists_mem_quotientDegreeLE I x
 exact shrink r (quotientDegreeLE_mono I (by omega) hr)
variable[Finite σ]
private theorem hilbertFunction_cut{I:Ideal (MvPolynomial σ k)}{f:MvPolynomial σ k}
  (h:RegularLinearCut I f){d:ℕ}
  (hs:∀x:MvPolynomial σ k ⧸ I,
   Ideal.Quotient.mk I f*x∈quotientDegreeLE I (d+1) →
    x∈quotientDegreeLE I d):
  affineHilbertFunction (I⊔Ideal.span {f}) (d+1)+affineHilbertFunction I d =
   affineHilbertFunction I (d+1):=by
 let J:=I⊔Ideal.span {f}
 have hIJ:I≤J:=le_sup_left
 let U:=quotientDegreeLE I d
 let V:=quotientDegreeLE I (d+1)
 let W:=quotientDegreeLE J (d+1)
 let π:V →ₗ[k] W:=
  ((Ideal.Quotient.factorₐ k hIJ).toLinearMap.domRestrict V).codRestrict W (fun z=>by
   obtain⟨p,hp,hz⟩:=mem_quotientDegreeLE.mp z.property
   change Ideal.Quotient.factor hIJ z.val∈W
   rw[←hz,Ideal.Quotient.factor_mk]
   exact mk_mem_quotientDegreeLE hp)
 let μ:U →ₗ[k] V:=
  ((LinearMap.mulLeft k (Ideal.Quotient.mk I f)).domRestrict U).codRestrict V (fun x=>by
   change Ideal.Quotient.mk I f*x.val∈V
   have hm:=mul_mem_quotientDegreeLE (mk_mem_quotientDegreeLE (I:=I) h.degree) x.property
   simpa only[V,Nat.add_comm 1 d] using hm)
 have hπ:Function.Surjective π:=by
  intro z
  obtain⟨p,hp,hz⟩:=mem_quotientDegreeLE.mp z.property
  exact⟨⟨Ideal.Quotient.mk I p,mk_mem_quotientDegreeLE hp⟩,Subtype.ext hz⟩
 have hμ:Function.Injective μ:=by
  intro x y hxy
  exact Subtype.ext (h.regular (congrArg (fun z:V=>z.val) hxy))
 have hexact:LinearMap.range μ=LinearMap.ker π:=by
  ext z
  constructor
  · rintro ⟨x,rfl⟩
    rw[LinearMap.mem_ker]
    apply Subtype.ext
    change Ideal.Quotient.factor hIJ (Ideal.Quotient.mk I f*x.val)=0
    rw[map_mul,Ideal.Quotient.factor_mk,Ideal.Quotient.eq_zero_iff_mem.mpr
     (Ideal.mem_sup_right (Ideal.mem_span_singleton_self f)),zero_mul]
  · intro hz
    obtain⟨p,hp,hpz⟩:=mem_quotientDegreeLE.mp z.property
    have hz':=congrArg (fun w:W=>w.val) (LinearMap.mem_ker.mp hz)
    change Ideal.Quotient.factor hIJ z.val=0 at hz'
    rw[←hpz,Ideal.Quotient.factor_mk] at hz'
    have hm:p∈Ideal.span {f}⊔I:=sup_comm I (Ideal.span {f}) ▸
     (Ideal.Quotient.eq_zero_iff_mem.mp hz':p∈J)
    obtain⟨a,b,hb,he⟩:=Ideal.mem_span_singleton_sup.mp hm
    have he':Ideal.Quotient.mk I f*Ideal.Quotient.mk I a=z.val:=by
     rw[←hpz, ←he,map_add,map_mul,Ideal.Quotient.eq_zero_iff_mem.mpr hb,add_zero,
      mul_comm]
    have ha:Ideal.Quotient.mk I a∈U:=hs _ (he'.symm ▸ z.property)
    exact⟨⟨Ideal.Quotient.mk I a,ha⟩,Subtype.ext he'⟩
 have hrank:=π.finrank_range_add_finrank_ker
 rw[LinearMap.range_eq_top.mpr hπ,finrank_top, ←hexact,
  LinearMap.finrank_range_of_inj hμ] at hrank
 exact hrank
theorem length_of_regularLinearCut{I:Ideal (MvPolynomial σ k)}{f:MvPolynomial σ k}
  (hdim:(affineHilbertPolynomial I).natDegree≤1)(h:RegularLinearCut I f):
  Module.Finite k (cutQuotient I f) ∧
   (Module.finrank k (cutQuotient I f):ℚ)=(affineHilbertPolynomial I).coeff 1:=by
 let J:=I⊔Ideal.span {f}
 have hJdim:(affineHilbertPolynomial J).natDegree ≤
   (affineHilbertPolynomial I).natDegree-1:=
  (principalCut_natDegree_affineHilbertPolynomial_le_and_coeff_le h.regular h.degree).1
 have hfinite:Module.Finite k (cutQuotient I f):=
  (natDegree_affineHilbertPolynomial_eq_zero_iff (I:=J)).mp (by omega)
 let:Module.Finite k (MvPolynomial σ k ⧸ J):=hfinite
 refine⟨hfinite, ?_⟩
 obtain⟨N,hN⟩:=strict_mul h
 obtain⟨N₁,hN₁⟩:=exists_eval_affineHilbertPolynomial I
 obtain⟨N₂,hN₂⟩:=exists_affineHilbertFunction_eq_finrank J
 let d:=N+N₁+N₂
 have hd:N≤d:=by dsimp[d];omega
 have hd₁:N₁≤d:=by dsimp[d];omega
 have hd₂:N₂≤d+1:=by dsimp[d];omega
 have hsum:=hilbertFunction_cut h (hN d hd)
 rw[show I⊔Ideal.span {f}=J from rfl,hN₂ _ hd₂] at hsum
 have hsumQ:(Module.finrank k (cutQuotient I f):ℚ) +
   (affineHilbertPolynomial I).eval (d:ℚ) =
   (affineHilbertPolynomial I).eval ((d+1:ℕ):ℚ):=by
  rw[hN₁ d hd₁,hN₁ (d+1) (by omega)]
  exact_mod_cast hsum
 have he (x:ℚ):(affineHilbertPolynomial I).eval x =
   (affineHilbertPolynomial I).coeff 1*x+(affineHilbertPolynomial I).coeff 0:=by
  nth_rw 1 [Polynomial.eq_X_add_C_of_natDegree_le_one hdim]
  simp
 simp only[he,Nat.cast_add,Nat.cast_one,mul_add,mul_one] at hsumQ
 linarith
end
end
end K1_14_2_4_1_3
section
set_option autoImplicit false
namespace K1_14_2_4_1_5
noncomputable section
open K1 K1_14 K1_14_2_4_1 MvPolynomial
section
open scoped TensorProduct
private theorem interpolate{F A ι:Type} [Field F][CommRing A][Algebra F A]
  [Fintype ι][DecidableEq ι](f:ι→ A →ₐ[F] F)(hf:Function.Injective f):
  ∃r:ι→ A, ∀i j,f j (r i)=if i=j then 1 else 0:=by
 classical
 have hsep (i j:ι):∃x:A,f i x=1∧(i≠j→f j x=0):=by
  by_cases h:i=j
  · exact⟨1,map_one _,fun hn=>(hn h).elim⟩
  · have hd:∃y:A,f i y≠f j y:=by
     by_contra! hn
     exact h (hf (AlgHom.ext hn))
    obtain⟨y,hy⟩:=hd
    let d:=f i y-f j y
    have hd₀:d≠0:=sub_ne_zero.mpr hy
    refine⟨algebraMap F A d⁻¹*(y-algebraMap F A (f j y)), ?_, ?_⟩
    · simpa only[map_mul,map_sub,AlgHom.commutes,Algebra.algebraMap_self_apply] using
       inv_mul_cancel₀ hd₀
    · intro _
      simp
 choose s hs using hsep
 refine⟨fun i=> ∏k∈Finset.univ.erase i,s i k, ?_⟩
 intro i j
 rw[map_prod]
 split_ifs with hij
 · subst j
   exact Finset.prod_eq_one fun k _=>(hs i k).1
 · exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hij,Finset.mem_univ j⟩)
    ((hs i j).2 hij)
private theorem independent_powers{F A ι:Type} [Field F][CommRing A][Algebra F A]
  [IsDomain A][Fintype ι][DecidableEq ι](f:ι→ A →ₐ[F] F)(r:ι→ A)
  (hr:∀i j,f j (r i)=if i=j then 1 else 0)
  (a:A)(ha:a≠0)(hf:∀i,f i a=0)(k:ℕ):
  LinearIndependent F (fun ij:Fin (k+1)×ι=>a^(ij.1:ℕ)*r ij.2):=by
 induction k with
 | zero=>
  refine Fintype.linearIndependent_iff.mpr fun c hc ⟨i,j⟩=> ?_
  have hi:i=0:=Fin.eq_zero _
  subst i
  have hh:=congrArg (f j) hc
  simpa[Fintype.sum_prod_type,hr,eq_comm] using hh
 | succ k ih=>
  refine Fintype.linearIndependent_iff.mpr fun c hc ⟨i,j⟩=> ?_
  have hsplit:
    (∑u:ι,c (0,u)•r u) +
      a*(∑ij:Fin (k+1)×ι,c (ij.1.succ,ij.2)•(a^(ij.1:ℕ)*r ij.2))=0:=by
   rw[Fintype.sum_prod_type,Fin.sum_univ_succ] at hc
   simpa only[Fintype.sum_prod_type,Fin.val_zero,Fin.val_succ,pow_zero,one_mul,
    pow_succ',Finset.mul_sum,mul_smul_comm,mul_assoc] using hc
  have hc₀ (u:ι):c (0,u)=0:=by
   have hh:=congrArg (f u) hsplit
   simpa[hf,hr,eq_comm] using hh
  have htail:(∑ij:Fin (k+1)×ι,
    c (ij.1.succ,ij.2)•(a^(ij.1:ℕ)*r ij.2))=0:=by
   have hz:=hsplit
   simp only[hc₀,zero_smul,Finset.sum_const_zero,zero_add] at hz
   exact(mul_eq_zero.mp hz).resolve_left ha
  refine Fin.cases (hc₀ j) (fun i=> ?_) i
  exact Fintype.linearIndependent_iff.mp ih (fun ij=>c (ij.1.succ,ij.2)) htail (i,j)
theorem exists_independent_mark_powers{n:ℕ}(B:Ideal (ChartBaseRing n))[B.IsPrime]
  (q:ParameterGeometry n)(hq:parameterInclusion n q∉B)
  (V:Finset K)(pt:K→Fin 2 ⊕ Fin n→FX)(hinj:Set.InjOn pt (V:Set K))
  (hpt:∀γ∈V,pt γ∈zeroLocus FX B∧aeval (pt γ) (parameterInclusion n q)=0):
  ∃r:(↥V)→Base B, ∀k,
   LinearIndependent (SlopeField n) (fun ij:Fin (k+1)×(↥V)=>
    extendBase B ((Ideal.Quotient.mk B (parameterInclusion n q))^(ij.1:ℕ)*r ij.2)):=by
 classical
 let pts:(↥V)→zeroLocus FX B:=fun i=>⟨pt i.1,(hpt i.1 i.2).1⟩
 let e:=zeroLocusPointHom B ∘ pts
 have he:Function.Injective e:=(zeroLocusPointHom_injective B).comp (fun i j h=>
  Subtype.ext (hinj i.2 j.2 (congrArg Subtype.val h)))
 obtain⟨r,hr⟩:=interpolate e he
 refine⟨r,fun k=> ?_⟩
 let a:=Ideal.Quotient.mk B (parameterInclusion n q)
 have ha:a≠0:=mt Ideal.Quotient.eq_zero_iff_mem.mp hq
 have hz (i:(↥V)):e i a=0:=(hpt i.1 i.2).2
 exact Module.Flat.linearIndependent_one_tmul (S:=SlopeField n)
  (independent_powers e r hr a ha hz k)
theorem parameterEval_map{n:ℕ}(B:Ideal (ChartBaseRing n))(q:ParameterGeometry n):
  parameterEval B (MvPolynomial.map (algebraMap FX (SlopeField n)) q) =
   extendBase B (Ideal.Quotient.mk B (parameterInclusion n q)):=by
 let f:ParameterGeometry n →+* ExtendedBase B:=
  (parameterEval B).toRingHom.comp (MvPolynomial.map (algebraMap FX (SlopeField n)))
 let g:ParameterGeometry n →+* ExtendedBase B:=
  (extendBase B).toRingHom.comp ((Ideal.Quotient.mk B).comp (parameterInclusion n))
 have h:f=g:=by
  apply MvPolynomial.ringHom_ext
  · intro x
    change parameterEval B (MvPolynomial.map (algebraMap FX (SlopeField n)) (MvPolynomial.C x)) =
     extendBase B (Ideal.Quotient.mk B (MvPolynomial.rename Sum.inr (MvPolynomial.C x)))
    rw[MvPolynomial.map_C,MvPolynomial.rename_C,parameterEval,MvPolynomial.aeval_C]
    change algebraMap (SlopeField n) (ExtendedBase B) (algebraMap FX (SlopeField n) x) =
     extendBase B (algebraMap FX (Base B) x)
    rw[AlgHom.commutes]
    rfl
  · intro i
    change parameterEval B (MvPolynomial.map (algebraMap FX (SlopeField n))
     (MvPolynomial.X i)) =
     extendBase B (Ideal.Quotient.mk B (MvPolynomial.rename Sum.inr (MvPolynomial.X i)))
    rw[MvPolynomial.map_X,MvPolynomial.rename_X,parameterEval,MvPolynomial.aeval_X]
 exact DFunLike.congr_fun h q
theorem parameterClass_mem{n d:ℕ}(B:Ideal (ChartBaseRing n))(q:ParameterGeometry n)
  (h:q.totalDegree≤d):
  extendBase B (Ideal.Quotient.mk B (parameterInclusion n q))∈parameterDegreeLE B d:=by
 refine⟨MvPolynomial.map (algebraMap FX (SlopeField n)) q, ?_,parameterEval_map B q⟩
 exact(mem_restrictTotalDegree _ _ _).2 (le_trans (by
  rw[totalDegree_eq,totalDegree_eq]
  exact Finset.sup_mono (support_map_subset _ _)) h)
theorem map_powerSpan_le{F A:Type} [Field F][CommRing A][Algebra F A]
  (a b:A){W U:Submodule F A}(h:W.map (LinearMap.mulLeft F b)≤U)(k:ℕ):
  (powerSpan a W k).map (LinearMap.mulLeft F b)≤powerSpan a U k:=by
 induction k with
 | zero=>exact h
 | succ k ih=>
  change (W⊔(powerSpan a W k).map (LinearMap.mulLeft F a)).map (LinearMap.mulLeft F b) ≤
   U⊔(powerSpan a U k).map (LinearMap.mulLeft F a)
  rw[Submodule.map_sup, ←Submodule.map_comp]
  refine sup_le (h.trans le_sup_left) ?_
  rw[show(LinearMap.mulLeft F b).comp (LinearMap.mulLeft F a) =
    (LinearMap.mulLeft F a).comp (LinearMap.mulLeft F b) by
   ext y
   exact mul_left_comm b a y,Submodule.map_comp]
  exact(Submodule.map_mono ih).trans le_sup_right
end
section
def c1:Prop:=
 ∀(n:ℕ) (B:Ideal (ChartBaseRing n)),B.IsPrime →
  (affineHilbertPolynomial B).natDegree≤1 →
  ∃D:ℕ, ∀k:ℕ,parameterDegreeLE B (D+k) ≤
   powerSpan (F:=SlopeField n) (genericLinear B) (parameterDegreeLE B D) k
def c2:Prop:=
 ∀(n H:ℕ) (B:Ideal (ChartBaseRing n)),B.IsPrime→BaseHeight B H →
  ∀W:Submodule (SlopeField n) (ExtendedBase B),Module.Finite (SlopeField n) W →
  ∃C:ℕ, ∀k:ℕ,
   Module.finrank (SlopeField n) (powerSpan (F:=SlopeField n) (genericLinear B) W k)≤C+k*H
set_option maxHeartbeats 1000000 in
theorem of_children(h₁:c1)(h₂:c2):K1_14_2_4_1.c5:=by
 classical
 intro n H B hB hH q hq V pt hinj hpt
 let:B.IsPrime:=hB
 obtain⟨D,hD⟩:=h₁ n B hB hH.dimension
 obtain⟨r,hr⟩:=exists_independent_mark_powers B q hq V pt hinj hpt
 let mulMark (j: ↥V):ExtendedBase B →ₗ[SlopeField n] ExtendedBase B:=
  LinearMap.mulLeft (SlopeField n) (extendBase B (r j))
 let pieces (j: ↥V):Submodule (SlopeField n) (ExtendedBase B):=
  (parameterDegreeLE B D).map (mulMark j)
 let W:=iSup pieces
 have piece_finite (j: ↥V):Module.Finite (SlopeField n) (pieces j):=by
  dsimp only[pieces]
  infer_instance
 let:∀j,Module.Finite (SlopeField n) (pieces j):=piece_finite
 let:Module.Finite (SlopeField n) W:=Submodule.finite_iSup pieces
 obtain⟨C,hC⟩:=h₂ n H B hB hH W inferInstance
 have hcount (k:ℕ):(k+1)*V.card≤C+(k*q.totalDegree)*H:=by
  let S:=powerSpan (F:=SlopeField n) (genericLinear B) W (k*q.totalDegree)
  let v (ij:Fin (k+1)×(↥V)):=
   extendBase B ((Ideal.Quotient.mk B (parameterInclusion n q))^(ij.1:ℕ)*r ij.2)
  have hmem (ij:Fin (k+1)×(↥V)):v ij∈S:=by
   obtain⟨i,j⟩:=ij
   have hdeg:(q^(i:ℕ)).totalDegree≤D+k*q.totalDegree:=
    ((totalDegree_pow q (i:ℕ)).trans
     (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ i.isLt))).trans (Nat.le_add_left _ _)
   have hp:=hD (k*q.totalDegree) (parameterClass_mem B _ hdeg)
   have hj:pieces j≤W:=le_iSup pieces j
   have hm:(powerSpan (F:=SlopeField n) (genericLinear B) (parameterDegreeLE B D)
     (k*q.totalDegree)).map (mulMark j)≤S:=
    map_powerSpan_le (F:=SlopeField n) (A:=ExtendedBase B) (genericLinear B)
     (extendBase B (r j)) (W:=parameterDegreeLE B D) (U:=W) hj (k*q.totalDegree)
   apply hm
   refine Submodule.mem_map.mpr ⟨_,hp, ?_⟩
   simp only[mulMark,v,LinearMap.mulLeft_apply,map_mul,map_pow]
   exact mul_comm _ _
  let w:Fin (k+1)×(↥V)→ S:=fun ij=>⟨v ij,hmem ij⟩
  have hw:LinearIndependent (SlopeField n) w:=
   LinearIndependent.of_comp S.subtype (hr k)
  have h:=hw.fintype_card_le_finrank
  exact(by simpa[S,Fintype.card_prod] using h.trans (hC (k*q.totalDegree)))
 by_contra! hn
 have hbad:=Nat.mul_le_mul_left (C+1) (Nat.succ_le_of_lt hn)
 have ht:=hbad.trans (hcount C)
 rw[Nat.mul_succ,Nat.mul_assoc,Nat.succ_mul C (q.totalDegree*H)] at ht
 omega
end
end
end K1_14_2_4_1_5
section
namespace K1_14_2_4_1_5_2
open scoped Polynomial
noncomputable abbrev polynomialAction{F A:Type} [Field F][CommRing A][Algebra F A]
  (a:A):Algebra (Polynomial F) A:=(Polynomial.aeval (R:=F) a).toRingHom.toAlgebra
end K1_14_2_4_1_5_2
end
section
set_option maxHeartbeats 600000
set_option maxSynthPendingDepth 8
set_option backward.isDefEq.respectTransparency false
namespace K1_14_2_4_1_5_2
noncomputable section
open K1_14 K1_14_2_4 K1_14_2_4_1 K1_14_2_4_1_5
open scoped Polynomial TensorProduct
private def slopeInclusion(n:ℕ):ParameterGeometry n →+* SourceRing n:=
 (MvPolynomial.rename some).toRingHom
private def slopeToSlice(n:ℕ):SlopeField n →+* SliceField n:=
 IsFractionRing.lift (K:=SlopeField n) (g:=(algebraMap (SourceRing n) (SliceField n)).comp (slopeInclusion n))
  ((IsFractionRing.injective (SourceRing n) (SliceField n)).comp (MvPolynomial.rename_injective _ (Option.some_injective (Fin n))))
def offsetEval(n:ℕ):(Polynomial (SlopeField n)) →+* SliceField n:=
 Polynomial.eval₂RingHom (slopeToSlice n) (sliceVariable (n:=n) none)
abbrev offsetAlgebra(n:ℕ):Algebra (Polynomial (SlopeField n)) (SliceField n):=
 (offsetEval n).toAlgebra
attribute [local instance] offsetAlgebra
local instance (priority:=2000) offsetModule (n:ℕ):
  Module (Polynomial (SlopeField n)) (SliceField n):=
 @Algebra.toModule _ _ _ _ (offsetAlgebra n)
private def sourceToPolynomial(n:ℕ):SourceRing n →+* (Polynomial (SlopeField n)):=
 (Polynomial.mapRingHom (algebraMap (ParameterGeometry n) (SlopeField n))).comp
  (MvPolynomial.optionEquivLeft FX (Fin n)).toRingEquiv.toRingHom
private theorem sourceToPolynomial_injective(n:ℕ):
  Function.Injective (sourceToPolynomial n):=
 (Polynomial.map_injective _ (IsFractionRing.injective _ _)).comp
  (MvPolynomial.optionEquivLeft FX (Fin n)).injective
private theorem offset_source(n:ℕ):
  (offsetEval n).comp (sourceToPolynomial n)=algebraMap (SourceRing n) (SliceField n):=by
 apply MvPolynomial.ringHom_ext
 · intro c
   simp[sourceToPolynomial,offsetEval,slopeToSlice,slopeInclusion,
    RingHom.comp_apply,IsFractionRing.lift_algebraMap]
 · intro i
   cases i<;>simp[sourceToPolynomial,offsetEval,slopeToSlice,slopeInclusion,
    RingHom.comp_apply,IsFractionRing.lift_algebraMap,sliceVariable]
private def sliceToFraction(n:ℕ):SliceField n →+* FractionRing (Polynomial (SlopeField n)):=
 IsFractionRing.lift (K:=SliceField n)
  (g:=(algebraMap (Polynomial (SlopeField n)) (FractionRing (Polynomial (SlopeField n)))).comp
   (sourceToPolynomial n))
  ((IsFractionRing.injective (Polynomial (SlopeField n)) (FractionRing (Polynomial (SlopeField n)))).comp
   (sourceToPolynomial_injective n))
private theorem offset_injective(n:ℕ):Function.Injective (offsetEval n):=by
 let m:=algebraMap (Polynomial (SlopeField n)) (FractionRing (Polynomial (SlopeField n)))
 have he:(sliceToFraction n).comp (offsetEval n)=m:=by
  apply Polynomial.ringHom_ext
  · have hc:(sliceToFraction n).comp (slopeToSlice n)=m.comp Polynomial.C:=by
     apply IsFractionRing.ringHom_ext (A:=ParameterGeometry n)
     intro c
     simp only[RingHom.comp_apply,slopeToSlice,IsFractionRing.lift_algebraMap,
      sliceToFraction]
     change m (sourceToPolynomial n (MvPolynomial.rename some c)) =
      m (Polynomial.C (algebraMap (ParameterGeometry n) (SlopeField n) c))
     have h:(MvPolynomial.optionEquivLeft FX (Fin n)) (MvPolynomial.rename some c) =
       Polynomial.C c:=by
      have hcomp:(MvPolynomial.optionEquivLeft FX (Fin n)).toAlgHom.comp
        (MvPolynomial.rename some)=Polynomial.CAlgHom (R:=FX):=by
       apply MvPolynomial.algHom_ext
       intro i
       simp
      exact DFunLike.congr_fun hcomp c
     change m (Polynomial.map (algebraMap (ParameterGeometry n) (SlopeField n))
      (MvPolynomial.optionEquivLeft FX (Fin n) (MvPolynomial.rename some c)))=_
     rw[h,Polynomial.map_C]
    intro c
    simpa[offsetEval,RingHom.comp_apply] using DFunLike.congr_fun hc c
  · simp only[RingHom.comp_apply,offsetEval,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_X,
     sliceVariable,sliceToFraction,IsFractionRing.lift_algebraMap]
    change m (Polynomial.map (algebraMap (ParameterGeometry n) (SlopeField n))
     (MvPolynomial.optionEquivLeft FX (Fin n) (MvPolynomial.X none)))=m Polynomial.X
    rw[MvPolynomial.optionEquivLeft_X_none,Polynomial.map_X]
 intro x y h
 have h':=congrArg (sliceToFraction n) h
 change ((sliceToFraction n).comp (offsetEval n)) x =
  ((sliceToFraction n).comp (offsetEval n)) y at h'
 rw[he] at h'
 exact IsFractionRing.injective (Polynomial (SlopeField n)) (FractionRing (Polynomial (SlopeField n))) h'
private theorem fractionField_of_fractions{R E:Type} [CommRing R][Field E]
  (f:R →+* E)(hf:Function.Injective f)
  (h:∀z:E, ∃x y:R,z=f x/f y):
  @IsFractionRing R _ E _ f.toAlgebra:=by
 let:Algebra R E:=f.toAlgebra
 let:FaithfulSMul R E:=(faithfulSMul_iff_algebraMap_injective R E).mpr hf
 exact IsFractionRing.of_field R E h
theorem offset_isFractionRing(n:ℕ):
  @IsFractionRing (Polynomial (SlopeField n)) _ (SliceField n) _ (offsetAlgebra n):=by
 apply fractionField_of_fractions (offsetEval n) (offset_injective n)
 intro x
 obtain⟨r,s,_,rfl⟩:=IsFractionRing.div_surjective (SourceRing n) x
 use sourceToPolynomial n r,sourceToPolynomial n s
 change _=((offsetEval n).comp (sourceToPolynomial n)) r /
  ((offsetEval n).comp (sourceToPolynomial n)) s
 rw[offset_source]
theorem offsetEval_X(n:ℕ):offsetEval n Polynomial.X=sliceVariable (n:=n) none:=
 Polynomial.eval₂_X _ _
private theorem slopeToSlice_some{n:ℕ}(i:Fin n):
  slopeToSlice n (algebraMap (ParameterGeometry n) (SlopeField n) (MvPolynomial.X i)) =
   sliceVariable (some i):=by
 simp[slopeToSlice,slopeInclusion,IsFractionRing.lift_algebraMap,sliceVariable]
private theorem slopeToSlice_commutes(n:ℕ)(x:FX):
  slopeToSlice n (algebraMap FX (SlopeField n) x)=algebraMap FX (SliceField n) x:=by
 change slopeToSlice n (algebraMap (ParameterGeometry n) (SlopeField n) (MvPolynomial.C x)) =
  algebraMap (SourceRing n) (SliceField n) (MvPolynomial.C x)
 simp[slopeToSlice,slopeInclusion,IsFractionRing.lift_algebraMap]
local instance {n:ℕ} (B:Ideal (ChartBaseRing n)):
  Algebra (Polynomial (SlopeField n)) (ExtendedBase B):=
 polynomialAction (genericLinear B)
local instance (priority:=2000) graphModule {n:ℕ} (B:Ideal (ChartBaseRing n)):
  Module (Polynomial (SlopeField n)) (ExtendedBase B):=
 @Algebra.toModule _ _ _ _
  (show Algebra (Polynomial (SlopeField n)) (ExtendedBase B) from polynomialAction (genericLinear B))
abbrev LocalizedBase{n:ℕ} (B:Ideal (ChartBaseRing n)):=
 SliceField n ⊗[(Polynomial (SlopeField n))] ExtendedBase B
private abbrev coordInto{n:ℕ}(B:Ideal (ChartBaseRing n)):
  Base B →+* LocalizedBase B:=
 (Algebra.TensorProduct.includeRight (A:=SliceField n)).toRingHom.comp
  (extendBase B).toRingHom
private theorem scalarInto{n:ℕ}(B:Ideal (ChartBaseRing n))(c:SlopeField n):
  (1:SliceField n) ⊗ₜ[(Polynomial (SlopeField n))] algebraMap (SlopeField n) (ExtendedBase B) c =
   algebraMap (SliceField n) (LocalizedBase B) (slopeToSlice n c):=by
 have h:=Algebra.TensorProduct.tmul_one_eq_one_tmul
  (A:=SliceField n) (B:=ExtendedBase B) (Polynomial.C c)
 change offsetEval n (Polynomial.C c) ⊗ₜ[(Polynomial (SlopeField n))] (1:ExtendedBase B) =
  1 ⊗ₜ[(Polynomial (SlopeField n))] Polynomial.aeval (genericLinear B) (Polynomial.C c) at h
 rw[offsetEval,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,Polynomial.aeval_C] at h
 exact h.symm
private abbrev sectionIdeal{n:ℕ}(B:Ideal (ChartBaseRing n)):
  Ideal (MvPolynomial (Fin 2 ⊕ Fin n) (SliceField n)):=
 B.map (MvPolynomial.map (algebraMap FX (SliceField n)))⊔Ideal.span {baseCut n}
private def sectionEval{n:ℕ}(B:Ideal (ChartBaseRing n)):
  MvPolynomial (Fin 2 ⊕ Fin n) (SliceField n) →ₐ[SliceField n] LocalizedBase B:=
 MvPolynomial.aeval (fun i=>coordInto B (Ideal.Quotient.mk B (MvPolynomial.X i)))
private theorem sectionEval_map{n:ℕ}(B:Ideal (ChartBaseRing n)):
  (sectionEval B).toRingHom.comp (MvPolynomial.map (algebraMap FX (SliceField n))) =
   (coordInto B).comp (Ideal.Quotient.mk B):=by
 apply MvPolynomial.ringHom_ext
 · intro c
   change sectionEval B (MvPolynomial.map (algebraMap FX (SliceField n)) (MvPolynomial.C c)) =
    coordInto B (Ideal.Quotient.mk B (MvPolynomial.C c))
   have hc:Ideal.Quotient.mk B (MvPolynomial.C c)=algebraMap FX (Base B) c:=rfl
   rw[MvPolynomial.map_C,hc]
   change sectionEval B (MvPolynomial.C (algebraMap FX (SliceField n) c)) =
    (1:SliceField n) ⊗ₜ[(Polynomial (SlopeField n))] extendBase B (algebraMap FX (Base B) c)
   have hscalar:extendBase B (algebraMap FX (Base B) c) =
     algebraMap (SlopeField n) (ExtendedBase B) (algebraMap FX (SlopeField n) c):=by
    exact(Algebra.TensorProduct.tmul_one_eq_one_tmul
     (A:=SlopeField n) (B:=Base B) c).symm
   rw[sectionEval,MvPolynomial.aeval_C,hscalar,scalarInto,slopeToSlice_commutes]
 · intro i
   change sectionEval B (MvPolynomial.map (algebraMap FX (SliceField n)) (MvPolynomial.X i)) =
    coordInto B (Ideal.Quotient.mk B (MvPolynomial.X i))
   rw[MvPolynomial.map_X]
   exact MvPolynomial.aeval_X _ _
private theorem sectionEval_cut{n:ℕ}(B:Ideal (ChartBaseRing n)):
  sectionEval B (baseCut n)=0:=by
 let incl:ExtendedBase B →ₐ[(Polynomial (SlopeField n))] LocalizedBase B:=
  Algebra.TensorProduct.includeRight
 have h₀:incl (genericLinear B) =
   algebraMap (SliceField n) (LocalizedBase B) (sliceVariable (n:=n) none):=by
  have h:=Algebra.TensorProduct.tmul_one_eq_one_tmul
   (A:=SliceField n) (B:=ExtendedBase B) (Polynomial.X:(Polynomial (SlopeField n)))
  change (offsetEval n Polynomial.X) ⊗ₜ[(Polynomial (SlopeField n))] (1:ExtendedBase B) =
   1 ⊗ₜ[(Polynomial (SlopeField n))] Polynomial.aeval (genericLinear B) Polynomial.X at h
  rw[offsetEval_X,Polynomial.aeval_X] at h
  exact h.symm
 have hi (i:Fin n):
   incl (algebraMap (SlopeField n) (ExtendedBase B)
    (algebraMap (ParameterGeometry n) (SlopeField n) (MvPolynomial.X i))) =
   algebraMap (SliceField n) (LocalizedBase B) (sliceVariable (some i)):=by
  rw[←slopeToSlice_some i]
  exact scalarInto B _
 simp only[baseCut,sectionEval,map_sub,map_sum,map_mul,
  MvPolynomial.aeval_C,MvPolynomial.aeval_X]
 apply sub_eq_zero.mpr
 rw[←h₀]
 change _=incl (∑i:Fin n,
  (algebraMap (ParameterGeometry n) (SlopeField n) (MvPolynomial.X i)) •
   extendBase B (Ideal.Quotient.mk B (MvPolynomial.X (Sum.inr i))))
 rw[map_sum]
 simp only[Algebra.smul_def,map_mul,hi]
 rfl
def sectionToLocalized{n:ℕ}(B:Ideal (ChartBaseRing n)):
  BaseSection B →ₐ[SliceField n] LocalizedBase B:=
 Ideal.Quotient.liftₐ (sectionIdeal B) (sectionEval B) <| by
  change sectionIdeal B≤RingHom.ker (sectionEval B).toRingHom
  refine sup_le (Ideal.map_le_iff_le_comap.mpr ?_) (Ideal.span_le.mpr ?_)
  · intro p hp
    change ((sectionEval B).toRingHom.comp (MvPolynomial.map
     (algebraMap FX (SliceField n)))) p=0
    rw[sectionEval_map]
    simp[Ideal.Quotient.eq_zero_iff_mem.mpr hp]
  · intro p hp
    obtain rfl:=Set.mem_singleton_iff.mp hp
    exact sectionEval_cut B
theorem sectionToLocalized_surjective{n:ℕ}(B:Ideal (ChartBaseRing n)):
  Function.Surjective (sectionToLocalized B):=by
 let f:=sectionToLocalized B
 let incl:ExtendedBase B →ₐ[(Polynomial (SlopeField n))] LocalizedBase B:=
  Algebra.TensorProduct.includeRight
 have hcoord (b:Base B):coordInto B b∈f.range:=by
  obtain⟨p,rfl⟩:=Ideal.Quotient.mk_surjective b
  refine⟨Ideal.Quotient.mk (sectionIdeal B)
   (MvPolynomial.map (algebraMap FX (SliceField n)) p), ?_⟩
  exact DFunLike.congr_fun (sectionEval_map B) p
 have hincl (x:ExtendedBase B):incl x∈f.range:=by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy=>rw[map_add];exact f.range.add_mem hx hy
  | tmul c b=>
   have h:(c ⊗ₜ[FX] b:ExtendedBase B) =
     algebraMap (SlopeField n) (ExtendedBase B) c*extendBase B b:=by
    change _=(c ⊗ₜ[FX] (1:Base B))*(1 ⊗ₜ[FX] b)
    simp only[Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]
   rw[h,map_mul]
   apply f.range.mul_mem _ (hcoord b)
   rw[show incl (algebraMap (SlopeField n) (ExtendedBase B) c)=_ from scalarInto B c]
   exact f.range.algebraMap_mem _
 intro z
 change z∈f.range
 induction z using TensorProduct.inductionOn with
 | add x y hx hy=>exact f.range.add_mem hx hy
 | tmul s x=>
  have h:(s ⊗ₜ[(Polynomial (SlopeField n))] x:LocalizedBase B) =
    algebraMap (SliceField n) (LocalizedBase B) s*incl x:=by
   change _=(s ⊗ₜ[(Polynomial (SlopeField n))] (1:ExtendedBase B)) *
    (1 ⊗ₜ[(Polynomial (SlopeField n))] x)
   simp only[Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]
  rw[h]
  exact f.range.mul_mem (f.range.algebraMap_mem _) (hincl x)
end
end K1_14_2_4_1_5_2
end
section
namespace K1_14_6_1
noncomputable section
open K1 K1_14
open scoped Polynomial
private abbrev Dual:=TrivSqZeroExt FX FX
private abbrev incl:=algebraMap (Polynomial L) FX
private def polyJet:(Polynomial L) →+* Dual where
 toFun g:=(incl g,incl g.derivative)
 map_zero':=by apply TrivSqZeroExt.ext<;>simp
 map_one':=by apply TrivSqZeroExt.ext<;>simp
 map_add' g h:=by
  apply TrivSqZeroExt.ext
  · change incl (g+h)=incl g+incl h
    exact map_add _ _ _
  · change incl ((g+h).derivative)=incl g.derivative+incl h.derivative
    rw[map_add,map_add]
 map_mul' g h:=by
  apply TrivSqZeroExt.ext
  · change incl (g*h)=incl g*incl h
    exact map_mul _ _ _
  · change incl ((g*h).derivative) =
     incl g*incl h.derivative+incl g.derivative*incl h
    rw[Polynomial.derivative_mul,map_add,map_mul,map_mul,add_comm]
private theorem polyJet_fst(g:(Polynomial L)):(polyJet g).fst=incl g:=rfl
def rationalJet:FX →+* Dual:=
 IsLocalization.lift (M:=nonZeroDivisors (Polynomial L)) (g:=polyJet)
  (fun g=>TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr
   (isUnit_iff_ne_zero.mpr (by
    rw[polyJet_fst]
    simpa only[map_zero] using (IsFractionRing.injective (Polynomial L) FX).ne (mem_nonZeroDivisors_iff_ne_zero.mp g.2))))
theorem rationalJet_incl(g:(Polynomial L)):rationalJet (incl g)=polyJet g:=by
 exact IsLocalization.lift_eq _ _
private theorem rationalJet_fst(a:FX):(rationalJet a).fst=a:=by
 have h:(TrivSqZeroExt.fstHom FX FX FX).toRingHom.comp rationalJet=RingHom.id FX:=by
  apply IsLocalization.ringHom_ext (nonZeroDivisors (Polynomial L))
  apply RingHom.ext
  intro g
  exact congrArg TrivSqZeroExt.fst (rationalJet_incl g)
 exact RingHom.congr_fun h a
def Dx:FX →+ FX:=
 (TrivSqZeroExt.sndHom (R:=FX) (M:=FX)).toAddMonoidHom.comp rationalJet.toAddMonoidHom
theorem Dx_mul(a b:FX):Dx (a*b)=a*Dx b+Dx a*b:=by
 change (rationalJet (a*b)).snd=_
 rw[map_mul]
 change (rationalJet a).fst*Dx b+Dx a*(rationalJet b).fst=_
 rw[rationalJet_fst,rationalJet_fst]
theorem Dx_atX(g:(Polynomial K)):Dx (atX g)=atX g.derivative:=by
 change (rationalJet (incl (liftPoly g))).snd=_
 rw[rationalJet_incl]
 change incl (liftPoly g).derivative=incl (liftPoly g.derivative)
 rw[liftPoly,Polynomial.derivative_map,liftPoly]
theorem Dx_pow(a:FX)(n:ℕ):Dx (a^n)=(n:FX)*a^(n-1)*Dx a:=by
 cases n with
 | zero=>
  change (rationalJet (a^0)).snd=_
  simp
 | succ n=>
  induction n with
  | zero=>simp
  | succ n ih=>
   rw[pow_succ a (n+1),Dx_mul,ih]
   push_cast
   simp only[pow_succ a n]
   ring
open MvPolynomial
end
end K1_14_6_1
end
section
namespace K1_14_2_4_1_5_2
noncomputable section
open K1_14_2_4_1_5
open scoped Polynomial TensorProduct
variable{F A:Type} [Field F][CommRing A][Algebra F A]
private def boundedProducts{ι:Type}(a:A)(w:ι→ A)(d:ℕ):
  Submodule F A:=
 Submodule.span F (Set.range fun ij:Fin d×ι=>a^(ij.1:ℕ)*w ij.2)
private instance {ι:Type} [Finite ι](a:A)(w:ι→ A)(d:ℕ):
  Module.Finite F (boundedProducts (F:=F) a w d):=
 Module.Finite.span_of_finite F (Set.finite_range _)
private theorem eval_mem_bounded{ι:Type}(a:A)(w:ι→ A)
  {d:ℕ}(i:ι)(p:(Polynomial F))(hp:p.degree<d):
  Polynomial.aeval a p*w i∈boundedProducts (F:=F) a w d:=by
 let L:Polynomial.degreeLT F d →ₗ[F] A:=
  (LinearMap.mulRight F (w i)).comp
   ((Polynomial.aeval a).toLinearMap.comp (Polynomial.degreeLT F d).subtype)
 let x:Polynomial.degreeLT F d:=⟨p,Polynomial.mem_degreeLT.mpr hp⟩
 change L x∈boundedProducts (F:=F) a w d
 rw[←(Polynomial.degreeLT.basis F d).sum_repr x,map_sum]
 apply Submodule.sum_mem
 intro j _
 rw[map_smul]
 apply Submodule.smul_mem
 apply Submodule.subset_span
 refine⟨⟨j,i⟩, ?_⟩
 simp[L]
private theorem powerSpan_le_bounded{ι:Type}(a:A)(w:ι→ A)
  (W:Submodule F A)(hW:W=Submodule.span F (Set.range w))(k:ℕ):
  powerSpan a W k≤boundedProducts a w (k+1):=by
 have hbase (d:ℕ) (hd:0<d):W≤boundedProducts a w d:=by
  rw[hW]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  apply Submodule.subset_span
  exact⟨⟨⟨0,hd⟩,i⟩,by simp⟩
 induction k with
 | zero=>exact hbase 1 (by decide)
 | succ k ih=>
  change W⊔(powerSpan a W k).map (LinearMap.mulLeft F a)≤boundedProducts a w (k+1+1)
  refine sup_le (hbase _ (by omega)) ((Submodule.map_mono ih).trans ?_)
  apply Submodule.map_le_iff_le_comap.mpr
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨j,i⟩,rfl⟩
  change a*(a^(j:ℕ)*w i)∈boundedProducts (F:=F) a w (k+1+1)
  rw[←mul_assoc, ←pow_succ']
  apply Submodule.subset_span
  exact⟨⟨j.succ,i⟩,rfl⟩
private theorem growth_of_relations(a:A)(W:Submodule F A)
  {m r:ℕ}(w:Fin m→ A)(v:Fin r→ A)
  (hW:W=Submodule.span F (Set.range w))
  (b:(Polynomial F))(hb:b≠0)(q:Fin m→Fin r→(Polynomial F))
  (hrel:∀i,Polynomial.aeval a b*w i= ∑j,Polynomial.aeval a (q i j)*v j):
  ∃C:ℕ, ∀k:ℕ,Module.finrank F (powerSpan a W k)≤C+k*r:=by
 classical
 let D:=Finset.univ.sup (fun ij:Fin m×Fin r=>(q ij.1 ij.2).natDegree)
 have hD (i:Fin m) (j:Fin r):(q i j).natDegree≤D:=
  Finset.le_sup (s:=Finset.univ) (f:=fun ij:Fin m×Fin r=>(q ij.1 ij.2).natDegree)
   (Finset.mem_univ (i,j))
 refine⟨(b.natDegree+1)*m+(D+1)*r,fun k=> ?_⟩
 let U:=boundedProducts (F:=F) a w (b.natDegree+1)
 let V:=boundedProducts (F:=F) a v (k+D+1)
 have hUV:boundedProducts a w (k+1)≤U⊔V:=by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨l,i⟩,rfl⟩
  let p:(Polynomial F):=Polynomial.X^(l:ℕ)
  have hrem:(p%b).degree<b.natDegree+1:=
   (Polynomial.degree_mod_lt p hb).trans (Polynomial.degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_self _))
  have hl:(p/b).natDegree≤k:=Polynomial.natDegree_le_of_degree_le
   ((Polynomial.degree_div_le p b).trans
    (Polynomial.degree_X_pow_le _ |>.trans (by exact_mod_cast Nat.le_of_lt_succ l.isLt)))
  have hquot (j:Fin r):(p/b*q i j).degree<k+D+1:=by
   have h:=(Polynomial.natDegree_mul_le (p:=p/b) (q:=q i j)).trans
    (Nat.add_le_add hl (hD i j))
   exact(Polynomial.degree_le_of_natDegree_le h).trans_lt (by exact_mod_cast Nat.lt_succ_self _)
  have hsplit:a^(l:ℕ)*w i =
    (∑j,Polynomial.aeval a (p/b*q i j)*v j) +
     Polynomial.aeval a (p%b)*w i:=by
   have h:=congrArg (fun x:(Polynomial F)=>Polynomial.aeval a x*w i)
    (EuclideanDomain.div_add_mod p b).symm
   change Polynomial.aeval a p*w i=_ at h
   rw[Polynomial.aeval_X_pow] at h
   simp only[map_add,map_mul,add_mul] at h ⊢
   rw[h,mul_comm (Polynomial.aeval a b) (Polynomial.aeval a (p/b)),
    mul_assoc,hrel i,Finset.mul_sum]
   simp only[mul_assoc]
  change a^(l:ℕ)*w i∈U⊔V
  rw[hsplit]
  exact(U⊔V).add_mem
   ((show V≤U⊔V from le_sup_right) (V.sum_mem fun j _=>eval_mem_bounded a v j _ (hquot j)))
   ((show U≤U⊔V from le_sup_left) (eval_mem_bounded a w i _ hrem))
 have bound (d e:ℕ) (u:Fin e→ A):
   Module.finrank F (boundedProducts (F:=F) a u d)≤d*e:=by
  let gen:Fin d×Fin e→ A:=fun ij=>a^(ij.1:ℕ)*u ij.2
  change (Set.range gen).finrank F≤d*e
  have hc:Fintype.card (Fin d×Fin e)=d*e:=by simp[Fintype.card_prod]
  exact hc ▸ finrank_range_le_card (R:=F) gen
 have h:=(Submodule.finrank_mono ((powerSpan_le_bounded a w W hW k).trans hUV)).trans
  ((Submodule.finrank_add_le_finrank_add_finrank U V).trans (Nat.add_le_add (bound _ _ w) (bound _ _ v)))
 simpa only[Nat.add_mul,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using h
theorem growth_of_localized(a:A)(W:Submodule F A)[Module.Finite F W]
  (E:Type)[Field E][Algebra (Polynomial F) E][IsFractionRing (Polynomial F) E]
  (hfinite:letI:Algebra (Polynomial F) A:=polynomialAction a;Module.Finite E (E ⊗[(Polynomial F)] A)):
  letI:Algebra (Polynomial F) A:=polynomialAction a
  ∃C:ℕ, ∀k:ℕ,Module.finrank F (powerSpan a W k) ≤
   C+k*Module.finrank E (E ⊗[(Polynomial F)] A):=by
 classical
 let:Algebra (Polynomial F) A:=polynomialAction a
 let:Module.Finite E (E ⊗[(Polynomial F)] A):=hfinite
 let R:=(Polynomial F)
 let S:=nonZeroDivisors R
 let T:=E ⊗[R] A
 let f:A →ₗ[R] T:=TensorProduct.mk R E A 1
 let:IsLocalizedModule S f:=IsLocalization.tensorProduct_isLocalizedModule S E
 let bW:=Module.finBasis F W
 let w:=W.subtype ∘ bW
 have hW:W=Submodule.span F (Set.range w):=by
  rw[show Set.range w=W.subtype '' Set.range bW from Set.range_comp _ _,
   ←Submodule.map_span,bW.span_eq,Submodule.map_subtype_top]
 let bT:=Module.finBasis E T
 obtain⟨s,hs⟩:=IsLocalizedModule.exist_integer_multiples_of_finite S f bT
 choose v hv using hs
 let c (ij:Fin (Module.finrank F W)×Fin (Module.finrank E T)):=
  bT.repr (f (w ij.1)) ij.2
 obtain⟨d,hd⟩:=IsLocalization.exist_integer_multiples_of_finite S c
 choose g hg using hd
 have hlift (i:Fin (Module.finrank F W)):
   f ((s.val*d.val)•w i)=f (∑j,g (i,j)•v j):=by
  calc
   _=s.val•(d.val•f (w i)):=by rw[map_smul,mul_smul]
   _=s.val•(d.val • ∑j,c (i,j)•bT j):=by rw[←bT.sum_repr (f (w i))]
   _= ∑j,g (i,j)•f (v j):=by
    rw[Finset.smul_sum,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw[←smul_assoc d.val (c (i,j)) (bT j), ←hg (i,j),algebraMap_smul E,
     smul_comm s.val (g (i,j)), ←hv j]
   _=_:=by simp
 choose t ht using fun i=>IsLocalizedModule.exists_of_eq (S:=S) (f:=f) (hlift i)
 let e:= ∏i,t i
 let b:=e.val*(s.val*d.val)
 have hb:b≠0:=mem_nonZeroDivisors_iff_ne_zero.mp
  (show b∈S from mul_mem e.property (mul_mem s.property d.property))
 refine growth_of_relations a W w v hW b hb (fun i j=>e.val*g (i,j)) ?_
 intro i
 change b•w i= ∑j,(e.val*g (i,j))•v j
 have he (x:A):e.val•x=(∏j∈Finset.univ.erase i,t j).val•(t i).val•x:=by
  rw[←mul_smul]
  congr 1
  exact congrArg Subtype.val (Finset.prod_erase_mul Finset.univ t (Finset.mem_univ i)).symm
 rw[show b=e.val*(s.val*d.val) from rfl,mul_smul]
 simp only[mul_smul, ←Finset.smul_sum]
 rw[he,he]
 exact congrArg _ (by simpa only[Submonoid.smul_def,mul_smul] using ht i)
end
end K1_14_2_4_1_5_2
end
section
namespace K1_14_6_1
noncomputable section
open K1 K1_14 MvPolynomial
open scoped Polynomial BigOperators
local notation "Y" => MvPolynomial.X (R := FX) (none : Option (Fin 2))
local notation "Pdy" => pderiv (R := FX) (none : Option (Fin 2))
abbrev derivativeAt(S:(Polynomial K)) (n:ℕ):FX:=
 atX (((Polynomial.derivative (R:=K))^[n]) S)
end
end K1_14_6_1
end
namespace K1_14_2_4_2
noncomputable section
section
open K1 K1_14 K1_14_2_4 K1_14_6_1 MvPolynomial
open scoped Polynomial
variable{n:ℕ}
abbrev markEval(t:Fin n→ L) (S:(Polynomial K)):SourceRing n →+* FX:=
 MvPolynomial.eval (markedPoint t S)
abbrev ordinate:SourceRing n:=MvPolynomial.X none
abbrev separant(P:SourceRing n):SourceRing n:=pderiv none P
private theorem Dx_constant(a:L):Dx (algebraMap L FX a)=0:=by
 let:CharP FX p:=charP_of_injective_ringHom seedEmbedding.injective p
 obtain⟨b,rfl⟩:=IsAlgClosed.exists_pow_nat_eq a (n:=p) (by decide)
 rw[map_pow,Dx_pow,CharP.cast_eq_zero FX p,zero_mul,zero_mul]
def partialX:SourceRing n →+ SourceRing n:=
 AddMonoidAlgebra.coeffAddEquiv.symm.toAddMonoidHom.comp
  ((Finsupp.mapRange.addMonoidHom Dx).comp AddMonoidAlgebra.coeffAddEquiv.toAddMonoidHom)
theorem coeff_partialX(P:SourceRing n)(m:Option (Fin n) →₀ ℕ):
  (partialX P).coeff m=Dx (P.coeff m):=rfl
private theorem partialX_C(a:FX):partialX (C a:SourceRing n)=C (Dx a):=by
 classical
 ext m
 by_cases h:(0:Option (Fin n) →₀ ℕ)=m<;>simp[coeff_partialX,coeff_C,h]
private theorem partialX_mul_X(Q:SourceRing n)(i:Option (Fin n)):
  partialX (Q*MvPolynomial.X i)=partialX Q*MvPolynomial.X i:=by
 classical
 ext m
 simp only[coeff_partialX,coeff_mul_X']
 split<;>simp
private theorem Dx_eval(t:Fin n→ L)(S:(Polynomial K))(P:SourceRing n):
  Dx (markEval t S P)=markEval t S (partialX P) +
   atX S.derivative*markEval t S (separant P):=by
 classical
 let ev:=markEval t S
 change Dx (ev P)=ev (partialX P)+atX S.derivative*ev (pderiv none P)
 induction P using MvPolynomial.induction_on with
 | C a=>simp[ev,partialX_C]
 | add P Q hP hQ=>
  simp only[map_add,hP,hQ,mul_add]
  ring
 | mul_X P i hP=>
  have hi:Dx (markedPoint t S i) =
    atX S.derivative*ev (pderiv none (MvPolynomial.X i)):=by
   cases i with
   | none=>simp[markedPoint,ev,Dx_atX]
   | some j=>simp[markedPoint,ev,pderiv_X,Dx_constant]
  simp only[map_mul,Dx_mul,hP,partialX_mul_X,pderiv_mul,map_add]
  rw[show ev (MvPolynomial.X i)=markedPoint t S i by simp[ev],hi]
  ring
def tangent(f P:SourceRing n):SourceRing n:=
 separant f*partialX P-partialX f*separant P
def cleared(f:SourceRing n):ℕ→ SourceRing n
 | 0=> -partialX f
 | i+1=>separant f*tangent f (cleared f i) -
   C ((2*i+1:ℕ):FX)*tangent f (separant f)*cleared f i
private theorem eval_tangent(f P:SourceRing n)(t:Fin n→ L)(S:(Polynomial K))
  (hf:markEval t S f=0):
  markEval t S (tangent f P)=markEval t S (separant f)*Dx (markEval t S P):=by
 have h:=Dx_eval t S f
 rw[hf,map_zero] at h
 rw[Dx_eval,tangent,map_sub,map_mul,map_mul]
 linear_combination -markEval t S (separant P)*(Eq.symm h)
private theorem cleared_product_rule(m:ℕ)(a v:FX):
  a*(a*Dx (a^m*v))-(m:FX)*(a*Dx a)*(a^m*v) =
   a^(m+2)*Dx v:=by
 cases m with
 | zero=>simp[pow_two,mul_assoc]
 | succ m=>
  rw[Dx_mul,Dx_pow,Nat.succ_sub_one,pow_add a (m+1) 2,pow_succ' a m]
  ring
theorem eval_cleared(f:SourceRing n)(t:Fin n→ L)(S:(Polynomial K))
  (hf:markEval t S f=0)(i:ℕ):
  markEval t S (cleared f i)=markEval t S (separant f)^(2*i+1)*derivativeAt S (i+1):=by
 induction i with
 | zero=>
  have h:=Dx_eval t S f
  rw[hf,map_zero] at h
  simp only[cleared,map_neg,Nat.mul_zero,Nat.zero_add,pow_one]
  change -markEval t S (partialX f)=markEval t S (separant f)*atX S.derivative
  linear_combination -(Eq.symm h)
 | succ i ih=>
  rw[cleared,map_sub,map_mul,map_mul,map_mul,eval_C,eval_tangent _ _ _ _ hf,
   eval_tangent _ _ _ _ hf,ih,cleared_product_rule,
   show 2*(i+1)+1=2*i+1+2 by omega,Dx_atX]
  congr 1
  exact congrArg atX (Function.iterate_succ_apply' _ _ _).symm
end
section
open K1 K1_14 K1_14_2_4 MvPolynomial
open scoped Polynomial BigOperators
variable{n:ℕ}
private abbrev incl:=algebraMap (Polynomial L) FX
abbrev center:FX:=incl Polynomial.X
private def atCenter(n:ℕ):Polynomial (ParameterRing n) →+* MvPolynomial (Fin n) FX:=
 Polynomial.eval₂RingHom (MvPolynomial.map (algebraMap L FX)) (C center)
abbrev flatten(f:FamilyEquation n):SourceRing n:=
 (optionEquivLeft FX (Fin n)).symm (f.map (atCenter n))
private theorem eval_atCenter(t:Fin n→ L):
  (MvPolynomial.eval (fun j=>algebraMap L FX (t j))).comp (atCenter n) =
   incl.comp (Polynomial.mapRingHom (MvPolynomial.eval t)):=by
 apply Polynomial.ringHom_ext
 · intro q
   change MvPolynomial.eval (fun j=>algebraMap L FX (t j))
    ((Polynomial.C q).eval₂ (MvPolynomial.map (algebraMap L FX)) (C center)) =
     incl ((Polynomial.C q).map (MvPolynomial.eval t))
   rw[Polynomial.eval₂_C,Polynomial.map_C,MvPolynomial.eval_map]
   exact(MvPolynomial.eval₂_comp (algebraMap L FX) t q).symm.trans
    (IsScalarTower.algebraMap_apply L (Polynomial L) FX _)
 · change MvPolynomial.eval (fun j=>algebraMap L FX (t j))
    (Polynomial.X.eval₂ (MvPolynomial.map (algebraMap L FX)) (C center)) =
     incl (Polynomial.X.map (MvPolynomial.eval t))
   rw[Polynomial.eval₂_X,eval_C,Polynomial.map_X]
theorem eval_flatten(t:Fin n→ L)(S:(Polynomial K))(f:FamilyEquation n):
  markEval t S (flatten f)=incl ((specialize f t).eval (liftPoly S)):=by
 change MvPolynomial.eval (markedPoint t S) (flatten f)=_
 rw[show markedPoint t S=fun i=>i.elim (atX S) (fun j=>algebraMap L FX (t j)) by
  funext i
  cases i<;>rfl]
 rw[optionEquivLeft_elim_eval,AlgEquiv.apply_symm_apply,Polynomial.eval_map,
  Polynomial.eval₂_map,eval_atCenter,specialize,Polynomial.eval_map,Polynomial.hom_eval₂]
 rfl
theorem eval_separant(t:Fin n→ L)(S:(Polynomial K))(f:FamilyEquation n):
  markEval t S (separant (flatten f)) =
   incl ((specialize f t).derivative.eval (liftPoly S)):=by
 have h:separant (flatten f)=flatten f.derivative:=by
  apply(optionEquivLeft FX (Fin n)).injective
  rw[optionEquivLeft_pderiv_none,AlgEquiv.apply_symm_apply,AlgEquiv.apply_symm_apply,
   Polynomial.derivative_map]
 rw[h,eval_flatten,specialize,specialize,Polynomial.derivative_map]
abbrev box(n a b:ℕ):=restrictBidegree (Fin n) FX a b
private theorem atCenter_degree(P:Polynomial (ParameterRing n))
  (hP:∀j,(P.coeff j).totalDegree≤1):(atCenter n P).totalDegree≤1:=by
 change (P.eval₂ (MvPolynomial.map (algebraMap L FX)) (C center)).totalDegree≤1
 rw[Polynomial.eval₂_eq_sum_range]
 refine(totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _=> ?_)
 refine(totalDegree_mul _ _).trans ?_
 rw[←map_pow (C:FX →+* MvPolynomial (Fin n) FX),totalDegree_C,add_zero]
 refine le_trans ?_ (hP j)
 exact Finset.sup_mono (support_map_subset (algebraMap L FX) (P.coeff j))
theorem flatten_bound{f:FamilyEquation n}{g:ℕ}(hf:FamilyDegree f g):
  flatten f∈box n g 1:=by
 rw[mem_restrictBidegree]
 intro m hm
 have hc:m.some∈((f.map (atCenter n)).coeff (m none)).support:=by
  rw[MvPolynomial.mem_support_iff] at hm ⊢
  have h:=optionEquivLeft_coeff_coeff FX (flatten f) (m none) m.some
  simp only[AlgEquiv.apply_symm_apply,Finsupp.optionElim_some] at h
  exact h.trans_ne hm
 have hc':(f.map (atCenter n)).coeff (m none)≠0:=by
  intro h
  simp[h] at hc
 refine⟨(Polynomial.le_natDegree_of_ne_zero hc').trans (Polynomial.natDegree_map_le.trans hf.1),
  (le_totalDegree hc).trans ?_⟩
 rw[Polynomial.coeff_map]
 exact atCenter_degree _ (hf.2 (m none))
private theorem partialX_bound{P:SourceRing n}{a b:ℕ}
  (hP:P∈box n a b):partialX P∈box n a b:=by
 rw[mem_restrictBidegree] at hP ⊢
 intro m hm
 apply hP m
 contrapose! hm
 rw[notMem_support_iff] at hm ⊢
 rw[coeff_partialX,hm,map_zero]
theorem separant_bound{P:SourceRing n}{a b:ℕ}
  (hP:P∈box n a b):separant P∈box n (a-1) b:=by
 rw[mem_restrictBidegree_iff_weightedTotalDegree_le] at hP ⊢
 exact⟨(weightedTotalDegree_pderiv_le_sub _ _ _).trans (Nat.sub_le_sub_right hP.1 1),
  (weightedTotalDegree_pderiv_le _ _ _).trans hP.2⟩
private theorem tangent_bound{f P:SourceRing n}{g b a c:ℕ}
  (hf:f∈box n g b)(hP:P∈box n a c)(hg:0<g):
  tangent f P∈box n (a+(g-1)) (c+b):=by
 have h1:=mul_mem_restrictBidegree (separant_bound hf) (partialX_bound hP)
 unfold tangent
 apply(box _ _ _).sub_mem
 · simpa only[Nat.add_comm] using h1
 · by_cases ha:a=0
   · have hzero:P.degreeOf none=0:=by
      apply Nat.eq_zero_of_le_zero
      apply degreeOf_le_iff.mpr
      intro m hm
      simpa only[ha] using ((mem_restrictBidegree.mp hP) m hm).1
     rw[show separant P=0 from pderiv_eq_zero_of_degreeOf_eq_zero hzero,mul_zero]
     exact(box _ _ _).zero_mem
   · have h2:=mul_mem_restrictBidegree (partialX_bound hf) (separant_bound hP)
     rwa[show g+(a-1)=a+(g-1) by omega,Nat.add_comm b c] at h2
theorem cleared_bound{f:SourceRing n}{g b:ℕ}(hg:0<g)
  (hf:f∈box n g b)(i:ℕ):
  cleared f i∈box n (1+(2*i+1)*(g-1)) ((2*i+1)*b):=by
 induction i with
 | zero=>
  have h:=(box _ _ _).neg_mem (partialX_bound hf)
  simpa only[cleared,Nat.mul_zero,Nat.zero_add,Nat.one_mul,show 1+(g-1)=g by omega]
   using h
 | succ i ih=>
  have ha:=separant_bound hf
  have h1:=mul_mem_restrictBidegree ha (tangent_bound hf ih hg)
  have h2:=mul_mem_restrictBidegree (tangent_bound hf ha hg) ih
  have h2':=(box _ _ _).smul_mem (((2*i+1:ℕ):FX)) h2
  rw[cleared]
  apply(box _ _ _).sub_mem
  · convert h1 using 2<;>ring
  · rw[mul_assoc, ←MvPolynomial.smul_eq_C_mul]
    convert h2' using 2<;>ring
theorem box_pow{P:SourceRing n}{a b:ℕ}(hP:P∈box n a b)(i:ℕ):
  P^i∈box n (i*a) (i*b):=by
 induction i with
 | zero=>
  simp only[pow_zero,Nat.zero_mul,mem_restrictBidegree]
  simp[support_one]
 | succ i ih=>
  simpa only[pow_succ,Nat.succ_mul] using mul_mem_restrictBidegree ih hP
theorem ordinate_mem:ordinate (n:=n)∈box n 1 0:=by
 classical
 rw[mem_restrictBidegree,MvPolynomial.support_X]
 intro m hm
 rw[Finset.mem_singleton] at hm
 subst m
 simp
end
end
end K1_14_2_4_2
section
namespace K1_14_2_4_1_5_2
open K1_14_2_4 K1_14_2_4_1 K1_14_2_4_1_5
open scoped Polynomial
theorem proof:K1_14_2_4_1_5.c2:=by
 intro n H B _ hH W hW
 let:Algebra (Polynomial (SlopeField n)) (ExtendedBase B):=polynomialAction (genericLinear B)
 let:Algebra (Polynomial (SlopeField n)) (SliceField n):=offsetAlgebra n
 let:=offset_isFractionRing n
 let:=hH.finite
 let:=hW
 let f:=(sectionToLocalized B).toLinearMap
 have hf:Function.Surjective f:=sectionToLocalized_surjective B
 have hfinite:Module.Finite (SliceField n) (LocalizedBase B):=Module.Finite.of_surjective f hf
 have hlen:Module.finrank (SliceField n) (LocalizedBase B)≤H:=
  (LinearMap.finrank_le_finrank_of_surjective hf).trans hH.length
 obtain⟨C,hC⟩:=growth_of_localized (genericLinear B) W (SliceField n) hfinite
 exact⟨C,fun k=>(hC k).trans (Nat.add_le_add_left (Nat.mul_le_mul_left k hlen) C)⟩
end K1_14_2_4_1_5_2
end
section
namespace K1_14_2_3
noncomputable section
open K1 K1_14 K1_14_2 Polynomial
def rootImage(I:Ideal Ambient):Ideal RootAmbient:=I.comap rootIncl
def seedImage(I:Ideal Ambient):Ideal Seeds:=(rootImage I).comap rootSeeds
def constantCoefficients:L →+* FX:=
 (algebraMap (Polynomial L) FX).comp (Polynomial.C:L →+* (Polynomial L))
def DefinedOverConstants(P:Ideal Seeds):Prop:=
 ∃C:MvPolynomial (Fin 2) L,Irreducible C ∧
  P=Ideal.span {MvPolynomial.map constantCoefficients C}
def SeedSlice(I:Ideal Ambient):Prop:=
 I.IsPrime∧ringKrullDim (CoordinateRing I)=1 ∧
 Module.Finite SeedField (JetSeedSection I) ∧
 0<Module.finrank SeedField (JetSeedSection I)
def seedLength(I:Ideal Ambient):ℕ:=Module.finrank SeedField (JetSeedSection I)
def yLength(I:Ideal Ambient):ℕ:=Module.finrank SeedField (JetYSection I)
end
end K1_14_2_3
end
end
end
end
end
section
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
end
