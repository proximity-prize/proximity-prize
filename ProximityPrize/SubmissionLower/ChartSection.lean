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
namespace dHy
noncomputable section
open K1 a6C dHs dHt dHu
open scoped Polynomial
variable{C₀:dHo} [Fact (Irreducible C₀)]{J:Ideal dHH}{g n:ℕ}
theorem dHQ{R:dHG C₀ J g}(A:dHj R n):
  Function.Injective (baseEmbedding (C₀:=C₀) A):=
 Ideal.kerLiftAlg_injective _
theorem dJa(R:dHG C₀ J g):
  Function.Injective (dI9 (C₀:=C₀) R):=by
 apply(injective_iff_map_eq_zero (dI9 (C₀:=C₀) R)).mpr
 intro a ha
 obtain⟨f,rfl⟩:=Ideal.Quotient.mk_surjective a
 change AdjoinRoot.mk (dJl (C₀:=C₀) R) (dIu C₀ f)=0 at ha
 apply Ideal.Quotient.eq_zero_iff_mem.mpr
 rw[R.contraction]
 exact(Ideal.Quotient.eq_zero_iff_mem (I:=Ideal.span {dJl (C₀:=C₀) R})).mp ha
theorem dIy{R:dHG C₀ J g}(A:dHj R n):
  Function.Injective (dIx (C₀:=C₀) A):=by
 apply(injective_iff_map_eq_zero (dIx (C₀:=C₀) A)).mpr
 intro a ha
 obtain⟨f,rfl⟩:=Ideal.Quotient.mk_surjective a
 change AdjoinRoot.mk (dJl (C₀:=C₀) R) (dHY (C₀:=C₀) A f)=0 at ha
 exact Ideal.Quotient.eq_zero_iff_mem.mpr
  ((Ideal.Quotient.eq_zero_iff_mem (I:=Ideal.span {dJl (C₀:=C₀) R})).mp ha)
scoped instance baseDomain {R : dHG C₀ J g} (A : dHj R n) :
  IsDomain (dHg (C₀:=C₀) A):=
 Function.Injective.isDomain _ (dHQ A)
theorem dJm(R:dHG C₀ J g):
  Module.finrank (dHn C₀) (dHI (C₀:=C₀) R)=g:=by
 change Module.finrank (dHn C₀)
  ((Polynomial (dHn C₀)) ⧸ Ideal.span {dJl (C₀:=C₀) R})=g
 rw[finrank_quotient_span_eq_natDegree]
 exact(Polynomial.natDegree_map_eq_of_injective
  (IsFractionRing.injective (Polynomial (dHl C₀)) (dHn C₀)) R.equation).trans R.degree
scoped instance dJj (R : dHG C₀ J g) :
  Module.Finite (dHn C₀) (dHI (C₀:=C₀) R):=
 (AdjoinRoot.powerBasis R.irreducible.ne_zero).finite
private theorem dIO{D F E:Type} [CommRing D][IsDomain D]
  [Field F][Field E][Algebra D F][IsFractionRing D F]
  (f:F →+* E)(S:Subfield E)(h:∀d,f (algebraMap D F d)∈S)(x:F):
  f x∈S:=by
 obtain⟨a,b,_,rfl⟩:=IsFractionRing.div_surjective D x
 rw[map_div₀]
 exact S.div_mem (h a) (h b)
private theorem dIj(C₀:dHo)[Fact (Irreducible C₀)](a:L):
  dIi C₀ (algebraMap L FX a)=dIB C₀ (dH9 C₀ a):=by
 rw[IsScalarTower.algebraMap_apply L (Polynomial L) FX]
 unfold dIi IsFractionRing.map
 rw[IsLocalization.map_eq]
 simp[dIB,dIC]
private theorem dIk(C₀:dHo)[Fact (Irreducible C₀)]:
  dIi C₀ (algebraMap (Polynomial L) FX Polynomial.X)=dIC C₀ Polynomial.X:=by
 unfold dIi IsFractionRing.map
 rw[IsLocalization.map_eq]
 simp[dIC]
private theorem dIP{E:Type} [Field E](f:dHn C₀ →+* E)
  (S:Subfield E)(hfx:∀x,f (dIi C₀ x)∈S)
  (hseed:∀i,f (dIB C₀ (dJq C₀ i))∈S)
  (x:dHn C₀):f x∈S:=by
 refine dIO (D:=(Polynomial (dHl C₀))) f S (fun q=> ?_) x
 change (f.comp (dIC C₀)) q∈S
 have hconst (a:dHl C₀):(f.comp (dIB C₀)) a∈S:=by
  refine dIO (D:=dHm C₀) (f.comp (dIB C₀)) S (fun b=> ?_) a
  obtain⟨q,rfl⟩:=Ideal.Quotient.mk_surjective b
  let e:=(f.comp (dIB C₀)).comp
   ((algebraMap (dHm C₀) (dHl C₀)).comp
    (Ideal.Quotient.mk (dIa C₀)))
  change e q∈S
  induction q using MvPolynomial.induction_on with
  | C a=>
   change f (dIB C₀ (dH9 C₀ a))∈S
   rw[←dIj]
   exact hfx _
  | add p q hp hq=>exact(map_add e p q).symm ▸ S.add_mem hp hq
  | mul_X p i hp=>
   rw[map_mul]
   exact S.mul_mem hp (hseed i)
 induction q using Polynomial.induction_on' with
 | add p q hp hq=>exact(map_add (f.comp (dIC C₀)) p q).symm ▸ S.add_mem hp hq
 | monomial i a=>
  rw[←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow]
  exact S.mul_mem (hconst a) (S.pow_mem (by
   change f (dIC C₀ Polynomial.X)∈S
   rw[←dIk]
   exact hfx _) _)
private def dIp {D M : Type} [CommRing D] [IsDomain D] [Field M]
    (f : D →+* M) (hf : Function.Injective f) :
    let _ := f.toAlgebra
    FractionRing D →ₐ[D] M := by
  let _ : Algebra D M := f.toAlgebra
  exact { toRingHom := IsFractionRing.lift (g := f) hf
          commutes' := IsFractionRing.lift_algebraMap (K := FractionRing D) (g := f) hf }
private theorem dIq{D M:Type} [CommRing D][IsDomain D][Field M]
  (f:D →+* M)(hf:Function.Injective f)(x:D):
  dIp f hf (algebraMap D (FractionRing D) x)=f x:=
 IsFractionRing.lift_algebraMap (K:=FractionRing D) (g:=f) hf x
private theorem dIr{D M:Type} [CommRing D][IsDomain D][Field M]
  (f:D →+* M)(hf:Function.Injective f)
  (h:∀S:Subfield M,(∀x:D,f x∈S)→ ∀x:M,x∈S):
  let _:=f.toAlgebra
  IsFractionRing D M:=by
 let _:Algebra D M:=f.toAlgebra
 let φ:FractionRing D →ₐ[D] M:=dIp f hf
 have hφ:Function.Surjective φ:=by
  intro z
  exact h φ.toRingHom.fieldRange
   (fun x=>⟨algebraMap D (FractionRing D) x,dIq f hf x⟩) z
 exact IsFractionRing.of_algEquiv (AlgEquiv.ofBijective φ ⟨φ.injective,hφ⟩)
private theorem dJw{k A B:Type} [Field k][CommRing A][CommRing B]
  [Algebra k A][Algebra k B](f:A →ₐ[k] B):
  @IsScalarTower k A B inferInstance f.toRingHom.toAlgebra.toSMul inferInstance:=by
 let _:Algebra A B:=f.toRingHom.toAlgebra
 exact IsScalarTower.of_algebraMap_eq fun x=>(f.commutes x).symm
abbrev dHO{R:dHG C₀ J g} (A:dHj R n):
  Algebra (dHg (C₀:=C₀) A) (dHn C₀):=(baseEmbedding (C₀:=C₀) A).toRingHom.toAlgebra
theorem dHU{R:dHG C₀ J g}(A:dHj R n):
  @IsScalarTower FX (dHg (C₀:=C₀) A) (dHn C₀)
   (inferInstance:Algebra FX (dHg (C₀:=C₀) A)).toSMul (dHO A).toSMul
   (dJs C₀).toSMul:=
 dJw (k:=FX) (A:=dHg (C₀:=C₀) A) (B:=dHn C₀) (baseEmbedding (C₀:=C₀) A)
theorem dHR{R:dHG C₀ J g}(A:dHj R n)
  (f:dHi n):
  baseEmbedding (C₀:=C₀) A (Ideal.Quotient.mk (dHW (C₀:=C₀) A) f)=dHX (C₀:=C₀) A f:=rfl
theorem dHS{R:dHG C₀ J g}(A:dHj R n):
  let _:=dHO A
  IsFractionRing (dHg (C₀:=C₀) A) (dHn C₀):=by
 let m:dHg (C₀:=C₀) A →+* dHn C₀:=(baseEmbedding (C₀:=C₀) A).toRingHom
 have hm:Function.Injective m:=dHQ A
 refine dIr (D:=dHg (C₀:=C₀) A) (M:=dHn C₀) m hm ?_
 intro S hS x
 have hmem (b:dHg (C₀:=C₀) A):baseEmbedding (C₀:=C₀) A b∈S:=hS b
 change (RingHom.id (dHn C₀)) x∈S
 apply dIP (C₀:=C₀) (RingHom.id _) S _ _ x
 · intro a
   simpa[dHR,dHX] using
    hmem (Ideal.Quotient.mk (dHW (C₀:=C₀) A) (MvPolynomial.C a))
 · intro i
   simpa[dHR,dHX] using
    hmem (Ideal.Quotient.mk (dHW (C₀:=C₀) A) (MvPolynomial.X (Sum.inl i)))
theorem dI8(R:dHG C₀ J g):IsDomain (dHH ⧸ J):=
 Function.Injective.isDomain _ (dJa R)
abbrev dI7(R:dHG C₀ J g):
  Algebra (dHH ⧸ J) (dHI (C₀:=C₀) R):=(dI9 (C₀:=C₀) R).toRingHom.toAlgebra
theorem dJb(R:dHG C₀ J g):
  let _:=dI7 R
  IsFractionRing (dHH ⧸ J) (dHI (C₀:=C₀) R):=by
 let B:=dHH ⧸ J
 let E:=dHI (C₀:=C₀) R
 have:IsDomain B:=dI8 R
 let m:B →+* E:=(dI9 (C₀:=C₀) R).toRingHom
 have hm:Function.Injective m:=dJa R
 refine dIr (D:=B) (M:=E) m hm ?_
 intro S hS z
 have hmem (x:B):dI9 (C₀:=C₀) R x∈S:=hS x
 have hconstants (x:dHn C₀):AdjoinRoot.of (dJl (C₀:=C₀) R) x∈S:=by
  apply dIP (AdjoinRoot.of (dJl (C₀:=C₀) R)) S _ _ x
  · intro a
    simpa[dI9,dIu] using
     hmem (Ideal.Quotient.mk J (MvPolynomial.C a))
  · intro i
    fin_cases i
    · simpa[dI9,dIu] using
       hmem (Ideal.Quotient.mk J (MvPolynomial.X (0:Fin 3)))
    · simpa[dI9,dIu] using
       hmem (Ideal.Quotient.mk J (MvPolynomial.X (1:Fin 3)))
 have hY:AdjoinRoot.mk (dJl (C₀:=C₀) R) Polynomial.X∈S:=by
  simpa[dI9,dIu] using
   hmem (Ideal.Quotient.mk J (MvPolynomial.X (2:Fin 3)))
 obtain⟨q,rfl⟩:=AdjoinRoot.mk_surjective z
 change AdjoinRoot.mk (dJl (C₀:=C₀) R) q∈S
 induction q using Polynomial.induction_on' with
 | add p q hp hq=>exact(map_add (AdjoinRoot.mk (dJl (C₀:=C₀) R)) p q).symm ▸ S.add_mem hp hq
 | monomial i a=>
  rw[←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,AdjoinRoot.mk_C]
  exact S.mul_mem (hconstants a) (S.pow_mem hY i)
private theorem dJy{k A B:Type} [Field k][CommRing A]
  [CommRing B][IsDomain A][IsDomain B][Algebra k A][Algebra k B]
  (f:A →ₐ[k] B)(hi:Function.Injective f)(hf:f.Finite):
  Algebra.trdeg k B=Algebra.trdeg k A:=by
 let _:Algebra A B:=f.toRingHom.toAlgebra
 have:IsScalarTower k A B:=IsScalarTower.of_algebraMap_eq fun x=>(f.commutes x).symm
 have:FaithfulSMul A B:=(faithfulSMul_iff_algebraMap_injective A B).mpr hi
 have:Module.Finite A B:=hf
 have:Algebra.IsAlgebraic A B:=Algebra.IsIntegral.isAlgebraic
 rw[←trdeg_add_eq k A (A:=B),trdeg_eq_zero (R:=A) (A:=B),add_zero]
private theorem dJx{k σ:Type} [Field k][Finite σ]
  (I:Ideal (MvPolynomial σ k))[I.IsPrime]:
  Algebra.trdeg k (MvPolynomial σ k ⧸ I) =
   ((MvPolynomial.affineHilbertPolynomial I).natDegree:Cardinal):=by
 let B:=MvPolynomial σ k ⧸ I
 obtain⟨d,f,hfinj,hf⟩:=exists_finite_inj_algHom_of_fg k B
 rw[dJy f hfinj hf,
  MvPolynomial.natDegree_affineHilbertPolynomial_eq_card_of_finite_of_injective f hf hfinj,
  Nat.card_fin]
 simp[MvPolynomial.trdeg_of_isDomain]
theorem dIz{R:dHG C₀ J g}(A:dHj R n)
  (hd:(MvPolynomial.affineHilbertPolynomial (dHW (C₀:=C₀) A)).natDegree≤1):
  (MvPolynomial.affineHilbertPolynomial (dHZ (C₀:=C₀) A)).natDegree≤1:=by
 let B:=dHg (C₀:=C₀) A
 let F:=dHn C₀
 let E:=dHI (C₀:=C₀) R
 have:(dHW (C₀:=C₀) A).IsPrime:=RingHom.ker_isPrime (dHX (C₀:=C₀) A)
 have:(dHZ (C₀:=C₀) A).IsPrime:=(Ideal.Quotient.isDomain_iff_prime (dHZ (C₀:=C₀) A)).mp
  (Function.Injective.isDomain _ (dIy A))
 let _:Algebra B F:=dHO A
 let _:SMul B F:=(dHO A).toSMul
 let _:SMul FX B:=(inferInstance:Algebra FX B).toSMul
 let _:SMul FX F:=(dJs C₀).toSMul
 have:IsScalarTower FX B F:=dHU A
 have:IsFractionRing B F:=dHS A
 have:FaithfulSMul B F:=(faithfulSMul_iff_algebraMap_injective B F).mpr (dHQ A)
 have:FaithfulSMul FX F:=(faithfulSMul_iff_algebraMap_injective FX F).mpr (dIi C₀).injective
 have:Algebra.IsAlgebraic B F:=IsLocalization.isAlgebraic F (nonZeroDivisors B)
 have:Module.Finite F E:=dJj R
 have:Algebra.IsAlgebraic F E:=Algebra.IsAlgebraic.of_finite F E
 have h:Algebra.trdeg FX (SourceRing n ⧸ dHZ (C₀:=C₀) A)≤Algebra.trdeg FX E:=
  trdeg_le_of_injective (dIx (C₀:=C₀) A) (dIy A)
 rw[←trdeg_add_eq FX F (A:=E), ←trdeg_add_eq FX B (A:=F),
  trdeg_eq_zero (R:=B) (A:=F),trdeg_eq_zero (R:=F) (A:=E),
  add_zero,add_zero,dJx (dHZ (C₀:=C₀) A),
  show Algebra.trdeg FX B=Algebra.trdeg FX (dHi n ⧸ dHW (C₀:=C₀) A) from rfl,
  dJx (dHW (C₀:=C₀) A)] at h
 have h':(MvPolynomial.affineHilbertPolynomial (dHZ (C₀:=C₀) A)).natDegree ≤
   (MvPolynomial.affineHilbertPolynomial (dHW (C₀:=C₀) A)).natDegree:=by exact_mod_cast h
 exact h'.trans hd
end
end dHy
end
section
namespace dHy
noncomputable section
open K1 a6C dHs dHt dHu
open scoped TensorProduct
theorem dIG{k U V:Type} [Field k][AddCommGroup U][Module k U]
  [AddCommGroup V][Module k V](f:U →ₗ[k] V)(hf:Function.Injective f){d:ℕ}
  (h:dHC k V d):dHC k U d:=by
 have:=h.1
 exact⟨FiniteDimensional.of_injective f hf,(f.finrank_le_finrank_of_injective hf).trans h.2⟩
theorem dIm{k ι A B:Type} [Field k][CommRing A][CommRing B]
  [Algebra k A][Algebra k B](offset:ι)(u:MvPolynomial (dHE offset) A)
  (f:A →ₐ[k] B)(hf:Function.Injective f){d:ℕ}
  (h:dHC (dHp k ι) (dHq k offset (MvPolynomial.map f.toRingHom u)) d):
  dHC (dHp k ι) (dHq k offset u) d:=by
 classical
 let T:=MvPolynomial ι k
 let F:=dHp k ι
 let v:=MvPolynomial.map f.toRingHom u
 let _:=dIR (k:=k) offset u
 let _:=dIR (k:=k) offset v
 have heq:(MvPolynomial.map f.toRingHom).comp (dIT (k:=k) offset u) =
   dIT (k:=k) offset v:=by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp[dIT,RingHom.comp_apply]
  · intro i
    by_cases hi:i= offset
    · simp[dIT,hi,v]
    · simp[dIT,hi]
 let f':MvPolynomial (dHE offset) A →ₐ[T] MvPolynomial (dHE offset) B:=
  { toRingHom:=MvPolynomial.map f.toRingHom
    commutes' a:=DFunLike.congr_fun heq a }
 let fL:=TensorProduct.AlgebraTensorModule.lTensor F F f'.toLinearMap
 have:Module.Flat T F:=IsLocalization.flat F (nonZeroDivisors T)
 have hInj:Function.Injective fL:=
  Module.Flat.lTensor_preserves_injective_linearMap f'.toLinearMap (MvPolynomial.map_injective _ hf)
 exact dIG fL hInj h
theorem dId{k σ:Type} [Field k]{n:ℕ}(x:Fin n→σ):
  dIb (none:Option (Fin n)) (dJd fun i=>(MvPolynomial.X (x i):MvPolynomial σ k)) =
   (∑i:Fin n,MvPolynomial.C (dIv (k:=k) (some i))*MvPolynomial.X (x i)) -
    MvPolynomial.C (dIv (k:=k) (none:Option (Fin n))):=by
 classical
 simp[dIb,dJd,map_sum,map_mul]
theorem dIc{k ι σ:Type} [Field k](offset:ι)(x:σ):
  dIb offset (MvPolynomial.C (MvPolynomial.X x:MvPolynomial σ k)) =
   MvPolynomial.X x-MvPolynomial.C (dIv (k:=k) offset):=by
 simp[dIb]
end
end dHy
end
section
namespace dHw
noncomputable section
open a6C dHs dHt dHu dHv
open scoped Polynomial
variable{C₀:dHo} [Fact (Irreducible C₀)]{J:Ideal dHH}{g n:ℕ}
def dJh(R:dHG C₀ J g):FX →+* dHI (C₀:=C₀) R:=
 (AdjoinRoot.of (dJi (C₀:=C₀) R)).comp (dIi C₀)
def dJk(R:dHG C₀ J g):dHI (C₀:=C₀) R:=
 AdjoinRoot.root (dJi (C₀:=C₀) R)
def dH7{R:dHG C₀ J g}(A:dHj R n):
  letI:Algebra FX (dHI (C₀:=C₀) R):=(dJh R).toAlgebra
  IntermediateField FX (dHI (C₀:=C₀) R):=
 letI:Algebra FX (dHI (C₀:=C₀) R):=(dJh R).toAlgebra
 IntermediateField.adjoin FX
  (Set.range (fun i=>dJr (C₀:=C₀) R (A.coordinate i)) ∪ {dJk R})
abbrev dHk{R:dHG C₀ J g} (A:dHj R n):=
 ↥(dH7 A)
def dH8{R:dHG C₀ J g}(A:dHj R n):
  dHk A →+* dHI (C₀:=C₀) R:=
 letI:Algebra FX (dHI (C₀:=C₀) R):=(dJh R).toAlgebra
 (dH7 A).val.toRingHom
def dH5{R:dHG C₀ J g}(A:dHj R n):
  FX →+* dHk A:=
 letI:Algebra FX (dHI (C₀:=C₀) R):=(dJh R).toAlgebra
 algebraMap FX (dHk A)
def dH6{R:dHG C₀ J g}(A:dHj R n):
  dHk A:=by
 letI:Algebra FX (dHI (C₀:=C₀) R):=(dJh R).toAlgebra
 exact⟨dJk R,IntermediateField.subset_adjoin FX _
  (Set.mem_union_right _ (Set.mem_singleton _))⟩
abbrev dHN(E:Type) [Field E]:=FractionRing (Polynomial E)
def dJt(E:Type)[Field E]:E →+* dHN E:=
 (algebraMap (Polynomial E) (dHN E)).comp Polynomial.C
def dJu(E:Type)[Field E]:dHN E:=
 algebraMap (Polynomial E) (dHN E) Polynomial.X
def dII{E F:Type} [Field E][Field F](i:E →+* F):
  dHN E →+* dHN F:=
 IsFractionRing.map (j:=Polynomial.mapRingHom i) (Polynomial.map_injective i i.injective)
@[simp] theorem dIK {E F:Type} [Field E] [Field F] (i:E →+* F) (x:E):
  dII i (dJt E x)=dJt F (i x):=by
 unfold dII dJt IsFractionRing.map
 simp only[RingHom.comp_apply,IsLocalization.map_eq,Polynomial.coe_mapRingHom,
  Polynomial.map_C]
@[simp] theorem dIM {E F:Type} [Field E] [Field F] (i:E →+* F):
  dII i (dJu E)=dJu F:=by
 unfold dII dJu IsFractionRing.map
 simp only[IsLocalization.map_eq,Polynomial.coe_mapRingHom,Polynomial.map_X]
def dHr{E:Type} [Field E](i:FX →+* E)(y:E)
  (b:SeedField →+* dHN E):Prop:=
 (∀a,b (algebraMap FX SeedField a)=dJt E (i a)) ∧
 b (dHs.dIt 1)=dJt E y ∧
 b (dHs.dIt 0)=dJu E
def dIo{E F:Type} [Field E][Field F](i:E →+* F):ℕ:=
 letI:Algebra E F:=i.toAlgebra
 Module.finrank E F
end
end dHw
end
section
set_option maxHeartbeats 2000000
namespace dHy
noncomputable section
open K1 a6C dHs dHt dHu
def c1:Prop:=
 ∀(k ι σ:Type) [Field k] (offset:ι) (I:Ideal (MvPolynomial σ k))
  (u:MvPolynomial (dHE offset) (MvPolynomial σ k))(d:ℕ),
  dHC (dHp k ι) (dHF offset I u) d↔
  dHC (dHp k ι)
   (dHq k offset (MvPolynomial.map (Ideal.Quotient.mk I) u)) d
def c2:Prop:=
 ∀(k ι A B E:Type) [Field k] [CommRing A] [IsDomain A] [Field B] [Field E]
  [Algebra k A][Algebra k B][Algebra k E][Algebra B E][Module.Finite B E]
  (base:A →ₐ[k] B)(cover:B →ₐ[k] E),
  (let _:=base.toRingHom.toAlgebra;IsFractionRing A B) →
  (∀x,cover x=algebraMap B E x) →
  ∀(offset:ι) (u:MvPolynomial (dHE offset) A) (d:ℕ),
  dHC (dHp k ι) (dHq k offset u) d →
  dHC (dHp k ι)
   (dHq k offset (MvPolynomial.map (cover.toRingHom.comp base.toRingHom) u))
   (Module.finrank B E*d)
def c3:Prop:=
 ∀(k ι ι' A:Type) [Field k] [CommRing A] [Algebra k A]
  (offset:ι)(offset':ι')(y:A)(d:ℕ),
  dHC (dHp k ι) (dHq k offset (MvPolynomial.C y)) d →
  dHC (dHp k ι') (dHq k offset' (MvPolynomial.C y)) d
private theorem dJp{F σ:Type} [Field F](I:Ideal (MvPolynomial σ F))
  {u v:MvPolynomial σ F}{d:ℕ}(e:u=v)
  (h:dHC F (MvPolynomial σ F ⧸ (I⊔Ideal.span {u})) d):
  dHC F (MvPolynomial σ F ⧸ (I⊔Ideal.span {v})) d:=by
 subst v
 exact h
private theorem dIn{k ι A:Type} [Field k][CommRing A][Algebra k A]
  {offset:ι}{u v:MvPolynomial (dHE offset) A}{d:ℕ}(e:u=v)
  (h:dHC (dHp k ι) (dHq k offset u) d):
  dHC (dHp k ι) (dHq k offset v) d:=by
 subst v
 exact h
private theorem dIE{F M:Type} [Field F][AddCommGroup M][Module F M]{a b:ℕ}
  (h:dHC F M a)(hab:a≤b):dHC F M b:=
 ⟨h.1,h.2.trans hab⟩
private theorem dIA(h1:c1){k ι σ E:Type} [Field k][CommRing E]
  [Algebra k E](offset:ι)(I:Ideal (MvPolynomial σ k))
  (u:MvPolynomial (dHE offset) (MvPolynomial σ k))
  (f:(MvPolynomial σ k ⧸ I) →ₐ[k] E)(hf:Function.Injective f)
  {v:MvPolynomial (dHE offset) E}{d:ℕ}
  (heq:v=MvPolynomial.map f.toRingHom (MvPolynomial.map (Ideal.Quotient.mk I) u))
  (h:dHC (dHp k ι) (dHq k offset v) d):
  dHC (dHp k ι) (dHF offset I u) d:=by
 apply(h1 k ι σ offset I u d).mpr
 exact dIm offset _ f hf (dIn heq h)
private theorem dJf(h1:c1)(h2:c2){k ι σ B E:Type}
  [Field k][Field B][Field E][Algebra k B][Algebra k E]
  [Algebra B E][Module.Finite B E](offset:ι)(I:Ideal (MvPolynomial σ k))
  [IsDomain (MvPolynomial σ k ⧸ I)](base:(MvPolynomial σ k ⧸ I) →ₐ[k] B)
  (cover:B →ₐ[k] E)(dIw:let _:=base.toRingHom.toAlgebra
   IsFractionRing (MvPolynomial σ k ⧸ I) B)
  (hcover:∀x,cover x=algebraMap B E x)
  (u:MvPolynomial (dHE offset) (MvPolynomial σ k)){d:ℕ}
  (h:dHC (dHp k ι) (dHF offset I u) d):
  dHC (dHp k ι)
   (dHq k offset (MvPolynomial.map (cover.toRingHom.comp base.toRingHom)
    (MvPolynomial.map (Ideal.Quotient.mk I) u))) (Module.finrank B E*d):=by
 exact h2 k ι (MvPolynomial σ k ⧸ I) B E base cover dIw hcover offset
  (MvPolynomial.map (Ideal.Quotient.mk I) u) d ((h1 k ι σ offset I u d).mp h)
private def dHT(n:ℕ):
  MvPolynomial (dHE (none:Option (Fin n))) (dHi n):=
 dJd fun i=>MvPolynomial.X (Sum.inr i)
private theorem dHV{n H:ℕ}(B:Ideal (dHi n))
  (h:dHf B H):
  dHC (dHM n) (dHF (none:Option (Fin n)) B (dHT n)) H:=by
 have hb:dIb (none:Option (Fin n)) (dHT n)=dHP n:=
  dId (k:=FX) (n:=n) Sum.inr
 have hs:dHC (dHM n) (dHh B) H:=⟨h.finite,h.length⟩
 exact dJp (F:=dHM n) (σ:=Fin 2 ⊕ Fin n)
  (Ideal.map (MvPolynomial.map (algebraMap FX (dHM n))) B) hb.symm hs
variable{C₀:dHo} [Fact (Irreducible C₀)]{J:Ideal dHH}{g n:ℕ}
variable{R:dHG C₀ J g}
private theorem dJe(h1:c1)(h2:c2)(A:dHj R n){H:ℕ}
  (h:dHf (dHW (C₀:=C₀) A) H):
  dHC (dHM n) (dHK (dHZ (C₀:=C₀) A) (dJc n)) (g*H):=by
 classical
 let B:=dHg (C₀:=C₀) A
 let F:=dHn C₀
 let E:=dHI (C₀:=C₀) R
 have:IsDomain B:=baseDomain A
 have:Module.Finite F E:=dJj R
 let cover:F →ₐ[FX] E:=
  { toRingHom:=AdjoinRoot.of (dJl (C₀:=C₀) R)
    commutes' a:=(DFunLike.congr_fun (AdjoinRoot.algebraMap_eq' FX (f:=dJl (C₀:=C₀) R)).symm a) }
 have hcover (a:F):cover a=algebraMap F E a:=rfl
 let offset:Option (Fin n):=none
 let ui:MvPolynomial (dHE offset) (SourceRing n):=
  dJd fun i=>MvPolynomial.X (some i)
 let ubq:MvPolynomial (dHE offset) B:=
  MvPolynomial.map (R:=dHi n) (S₁:=B)
   (Ideal.Quotient.mk (dHW (C₀:=C₀) A)) (dHT n)
 let uiq:MvPolynomial (dHE offset) (SourceRing n ⧸ dHZ (C₀:=C₀) A):=
  MvPolynomial.map (R:=SourceRing n) (S₁:=SourceRing n ⧸ dHZ (C₀:=C₀) A)
   (Ideal.Quotient.mk (dHZ (C₀:=C₀) A)) ui
 have hbase:=dHV (dHW (C₀:=C₀) A) h
 have hE:=dJf h1 h2 (k:=FX) (ι:=Option (Fin n))
  (σ:=Fin 2 ⊕ Fin n) (B:=F) (E:=E) offset (dHW (C₀:=C₀) A) (baseEmbedding (C₀:=C₀) A) cover
  (dHS A) hcover (dHT n) hbase
 have hmap:MvPolynomial.map (cover.toRingHom.comp (baseEmbedding (C₀:=C₀) A).toRingHom) ubq =
   MvPolynomial.map (dIx (C₀:=C₀) A).toRingHom uiq:=by
  simp only[ubq,uiq,dHT,ui,dJd,map_sum,map_mul,
   MvPolynomial.map_X,MvPolynomial.map_C]
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg (fun a:E=>
   (MvPolynomial.X ⟨some i,Option.some_ne_none i⟩:MvPolynomial (dHE offset) E) *
    MvPolynomial.C a)
  change algebraMap F E (baseEmbedding (C₀:=C₀) A (Ideal.Quotient.mk (dHW (C₀:=C₀) A) (MvPolynomial.X (Sum.inr i)))) =
   dIx (C₀:=C₀) A (Ideal.Quotient.mk (dHZ (C₀:=C₀) A) (MvPolynomial.X (some i)))
  simp[dIx,dHR,dHY,dHX]
  exact DFunLike.congr_fun (AdjoinRoot.algebraMap_eq (f:=dJl (C₀:=C₀) R))
   (dIB C₀ (A.coordinate i))
 have hi:=dIA h1 offset (dHZ (C₀:=C₀) A) ui (dIx (C₀:=C₀) A)
  (dIy A) hmap hE
 have hc:dIb offset ui=dJc n:=dId some
 exact dJp _ hc (dIE hi (Nat.mul_le_mul_right H (dJm R).le))
private theorem dI6(h1:c1)(h2:c2)(h3:c3)(A:dHj R n)
  {H:ℕ}(hf:Module.Finite SeedField (dHJ J))
  (hd:Module.finrank SeedField (dHJ J)≤H):
  dHC (dHM n) (dHK (dHZ (C₀:=C₀) A) (dI4 n)) H:=by
 let B:=dHH ⧸ J
 let E:=dHI (C₀:=C₀) R
 have:IsDomain B:=dI8 R
 let cover:=AlgHom.id FX E
 have hcover (a:E):cover a=algebraMap E E a:=rfl
 let offset:Option (Fin n):=none
 let y:B:=Ideal.Quotient.mk J (MvPolynomial.X (2:Fin 3))
 let v:dHH:=MvPolynomial.X 2
 let w:SourceRing n:=MvPolynomial.X none
 let wi:MvPolynomial (dHE offset) (SourceRing n ⧸ dHZ (C₀:=C₀) A):=
  MvPolynomial.map (R:=SourceRing n) (S₁:=SourceRing n ⧸ dHZ (C₀:=C₀) A)
   (Ideal.Quotient.mk (dHZ (C₀:=C₀) A)) (MvPolynomial.C w)
 have hroot:dHC SeedField (dHF (1:Fin 2) J (MvPolynomial.C v)) H:=by
  have hc:dIb (1:Fin 2) (MvPolynomial.C v)=dJA (2:Fin 3):=
   dIc 1 2
  have hs:dHC SeedField (dHJ J) H:=⟨hf,hd⟩
  exact dJp (Ideal.map (MvPolynomial.map (algebraMap FX SeedField)) J) hc.symm hs
 have hB:dHC SeedField (dHq FX (1:Fin 2) (MvPolynomial.C y)) H:=
  dIn (MvPolynomial.map_C _ v)
   ((h1 FX (Fin 2) (Fin 3) 1 J (MvPolynomial.C v) H).mp hroot)
 have hB':=h3 FX (Fin 2) (Option (Fin n)) B 1 offset y H hB
 have hE:=h2 FX (Option (Fin n)) B E E (dI9 (C₀:=C₀) R) cover (dJb R)
  hcover offset (MvPolynomial.C y) H hB'
 have hy:(cover.toRingHom.comp (dI9 (C₀:=C₀) R).toRingHom) y =
   (dIx (C₀:=C₀) A).toRingHom (Ideal.Quotient.mk (dHZ (C₀:=C₀) A) w):=by
  change dI9 (C₀:=C₀) R y=dIx (C₀:=C₀) A (Ideal.Quotient.mk (dHZ (C₀:=C₀) A) w)
  simp[dIx,dI9,dHY,dIu,y,w]
 have heq:MvPolynomial.map (cover.toRingHom.comp (dI9 (C₀:=C₀) R).toRingHom) (MvPolynomial.C y) =
   MvPolynomial.map (dIx (C₀:=C₀) A).toRingHom wi:=by
  simp only[wi,MvPolynomial.map_C,hy]
 have hi:=dIA h1 offset (dHZ (C₀:=C₀) A) (MvPolynomial.C w) (dIx (C₀:=C₀) A)
  (dIy A) heq hE
 have hc:dIb offset (MvPolynomial.C w)=dI4 n:=dIc offset none
 exact dJp _ hc (dIE hi (by rw[Module.finrank_self,one_mul]))
theorem dIQ(h1:c1)(h2:c2)(h3:c3):dHu.c4:=by
 intro C₀ hC₀ J g H n R A hbase hfinite hlength
 have hp:=dJe h1 h2 A hbase
 have hy:=dI6 h1 h2 h3 A hfinite hlength
 exact⟨dIz A hbase.dimension,⟨hp.1,hp.2,hy.1,hy.2⟩⟩
end
end dHy
end
section
namespace dHx
noncomputable section
open dHw
open scoped Polynomial RatFunc
attribute [local instance] Polynomial.algebra
theorem dIL{E F:Type} [Field E][Field F]
  (f:E →+* F)(p:(Polynomial E)):
  dII f (algebraMap (Polynomial E) (dHN E) p) =
   algebraMap (Polynomial F) (dHN F) (p.map f):=
 by
  unfold dII IsFractionRing.map
  rw[IsLocalization.map_eq]
  rfl
theorem dIJ{E F G:Type} [Field E][Field F][Field G]
  (f:E →+* F)(h:F →+* G):
  (dII h).comp (dII f)=dII (h.comp f):=by
 apply IsFractionRing.ringHom_ext (A:=(Polynomial E))
 intro p
 simp only[RingHom.comp_apply,dIL,Polynomial.map_map]
theorem dIf{E F:Type} [Field E][Field F](f:E →+* F):
  dIo (dII f)=dIo f:=by
 let:Algebra E F:=f.toAlgebra
 let:Algebra (dHN E) (dHN F):=(dII f).toAlgebra
 let e:=FractionRing.algEquiv (Polynomial E) (RatFunc E)
 let e':=FractionRing.algEquiv (Polynomial F) (RatFunc F)
 have h:(algebraMap (RatFunc E) (RatFunc F)).comp e.toRingHom =
   e'.toRingHom.comp (dII f):=by
  apply IsFractionRing.ringHom_ext (A:=(Polynomial E))
  intro p
  simp only[RingHom.comp_apply,dIL]
  change algebraMap (RatFunc E) (RatFunc F) (e (algebraMap (Polynomial E) (dHN E) p)) =
   e' (algebraMap (Polynomial F) (dHN F) (p.map f))
  rw[e.commutes,e'.commutes, ←IsScalarTower.algebraMap_apply (Polynomial E) (RatFunc E) (RatFunc F),
   IsScalarTower.algebraMap_apply (Polynomial E) (Polynomial F) (RatFunc F)]
  rfl
 calc
  dIo (dII f)=Module.finrank (RatFunc E) (RatFunc F):=
   Algebra.finrank_eq_of_equiv_equiv e.toRingEquiv e'.toRingEquiv h
  _=Module.finrank (Polynomial E) (Polynomial F):=IsFractionRing.finrank_eq (Polynomial E) (RatFunc E) (Polynomial F) (RatFunc F)
  _=dIo f:=congrArg Cardinal.toNat (rank_polynomial_polynomial E F)
theorem dIe{E F:Type} [Field E][Field F][Algebra E F]:
  dIo (algebraMap E F)=Module.finrank E F:=by
 unfold dIo
 rw[toAlgebra_algebraMap]
theorem degree_comp{E F G:Type} [Field E][Field F][Field G]
  (f:E →+* F)(h:F →+* G):
  dIo f*dIo h=dIo (h.comp f):=by
 let:Algebra E F:=f.toAlgebra
 let:Algebra F G:=h.toAlgebra
 let:Algebra E G:=(h.comp f).toAlgebra
 let:IsScalarTower E F G:=
  IsScalarTower.of_algebraMap_eq (R:=E) (S:=F) (A:=G) fun _=>rfl
 exact Module.finrank_mul_finrank E F G
end
end dHx
end
section
namespace dHz
open dHy
open scoped TensorProduct
noncomputable section
variable{k ι σ:Type} [Field k]
local notation "F" => dHp k ι
local notation "P" => MvPolynomial ι k
local notation "A" => MvPolynomial σ k
local notation "V" => MvPolynomial σ F
private abbrev dIg:A →+* V:=
 MvPolynomial.map (algebraMap k F)
private theorem dIN(offset:ι)(u:MvPolynomial (dHE offset) A)
  {D:Type} [CommRing D][Algebra F D](f:V →ₐ[F] D):
  f (dIb offset u) =
   MvPolynomial.eval₂Hom (f.toRingHom.comp dIg)
    (fun i=>algebraMap F D (dIv i.val)) u -
    algebraMap F D (dIv offset):=by
 rw[dIb,map_sub,MvPolynomial.algHom_C]
 change f.toRingHom (MvPolynomial.eval₂Hom dIg
  (fun i=>MvPolynomial.C (dIv i.val)) u)-_=_
 rw[MvPolynomial.map_eval₂Hom]
 have hX:(fun i:dHE offset=>f.toRingHom (MvPolynomial.C (dIv (k:=k) i.val))) =
   (fun i=>algebraMap F D (dIv i.val)):=funext fun i=>f.commutes _
 rw[hX]
set_option maxHeartbeats 1000000 in
private def dJo(offset:ι)(I:Ideal A)(u:MvPolynomial (dHE offset) A):
  dHF offset I u ≃ₐ[F]
   dHq k offset (MvPolynomial.map (Ideal.Quotient.mk I) u):=by
 classical
 let v:=MvPolynomial.map (Ideal.Quotient.mk I) u
 let B:=MvPolynomial (dHE offset) (A ⧸ I)
 letI:=dIR (k:=k) offset v
 letI:Module P B:=Algebra.toModule
 let T:=dHq k offset v
 let J:=I.map dIg⊔Ideal.span {dIb offset u}
 let S:=V ⧸ J
 let q:V →ₐ[F] S:=Ideal.Quotient.mkₐ F J
 let r:B →ₐ[P] T:=Algebra.TensorProduct.includeRight
 let j:A →+* T:=r.toRingHom.comp (MvPolynomial.C.comp (Ideal.Quotient.mk I))
 let f:V →ₐ[F] T:=MvPolynomial.aeval (fun s=>j (MvPolynomial.X s))
 have offset_C (a:k):
   dIT (k:=k) offset v (MvPolynomial.C a) =
    MvPolynomial.C (Ideal.Quotient.mk I (MvPolynomial.C a)):=by
  rw[dIT,MvPolynomial.eval₂Hom_C]
  rfl
 have dI1 (i:dHE offset):
   dIT (k:=k) offset v (MvPolynomial.X i.val)=MvPolynomial.X i:=by
  rw[dIT,MvPolynomial.eval₂Hom_X',dite_eq_right i.property]
 have offset_self:dIT (k:=k) offset v (MvPolynomial.X offset)=v:=by
  rw[dIT,MvPolynomial.eval₂Hom_X',dite_eq_left rfl]
 have scalar_relation (p:P):
   r (dIT (k:=k) offset v p)=algebraMap F T (algebraMap P F p):=
  r.commutes p
 have other_relation (i:dHE offset):
   r (MvPolynomial.X i)=algebraMap F T (dIv i.val):=by
  have h:=scalar_relation (MvPolynomial.X i.val)
  rw[dI1] at h
  exact h
 have offset_relation:r v=algebraMap F T (dIv offset):=by
  have h:=scalar_relation (MvPolynomial.X offset)
  rw[offset_self] at h
  exact h
 have f_coeff:f.toRingHom.comp dIg=j:=by
  apply MvPolynomial.ringHom_ext
  · intro a
    change f (dIg (MvPolynomial.C a)) =
     r (MvPolynomial.C (Ideal.Quotient.mk I (MvPolynomial.C a)))
    rw[dIg,MvPolynomial.map_C,MvPolynomial.algHom_C]
    have h:=scalar_relation (MvPolynomial.C a)
    rw[offset_C] at h
    exact h.symm
  · intro s
    change f (dIg (MvPolynomial.X s))=j (MvPolynomial.X s)
    rw[dIg,MvPolynomial.map_X]
    exact MvPolynomial.aeval_X _ _
 have f_u:MvPolynomial.eval₂Hom j (fun i=>algebraMap F T (dIv i.val)) u=r v:=by
  dsimp only[v]
  rw[MvPolynomial.map_eq_eval₂Hom_C_comp]
  change _=r.toRingHom (MvPolynomial.eval₂Hom _ _ u)
  rw[MvPolynomial.map_eval₂Hom]
  change _=MvPolynomial.eval₂Hom j (fun i=>r (MvPolynomial.X i)) u
  simp_rw [other_relation]
 have f_cut:f (dIb offset u)=0:=by
  rw[dIN,f_coeff,f_u,offset_relation,sub_self]
 have f_kills:J≤RingHom.ker f.toRingHom:=by
  apply sup_le
  · apply(Ideal.map_le_iff_le_comap).mpr
    intro a ha
    have h:f.toRingHom (dIg a)=j a:=DFunLike.congr_fun f_coeff a
    change f.toRingHom (dIg a)=0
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
 have q_kills (a:A) (ha:a∈I):(q.toRingHom.comp dIg) a=0:=
  Ideal.Quotient.eq_zero_iff_mem.mpr
   ((show I.map dIg≤J from le_sup_left) (Ideal.mem_map_of_mem _ ha))
 let j':(A ⧸ I) →+* S:=Ideal.Quotient.lift I (q.toRingHom.comp dIg) q_kills
 let g₀:B →+* S:=MvPolynomial.eval₂Hom j'
  (fun i=>algebraMap F S (dIv i.val))
 have j'_mk (a:A):j' (Ideal.Quotient.mk I a)=(q.toRingHom.comp dIg) a:=rfl
 have g_C (a:A):g₀ (MvPolynomial.C (Ideal.Quotient.mk I a))=q (dIg a):=
  (MvPolynomial.eval₂Hom_C _ _ _).trans (j'_mk a)
 have g_X (i:dHE offset):
   g₀ (MvPolynomial.X i)=algebraMap F S (dIv i.val):=
  MvPolynomial.eval₂Hom_X' _ _ _
 have g_offset:g₀ v=algebraMap F S (dIv offset):=by
  have h:q (dIb offset u)=0:=
   Ideal.Quotient.eq_zero_iff_mem.mpr
    ((show Ideal.span {dIb offset u}≤J from le_sup_right)
     (Ideal.subset_span (by simp)))
  have hq:=dIN (D:=S) offset u q
  rw[hq,sub_eq_zero] at h
  have hj:j'.comp (Ideal.Quotient.mk I)=q.toRingHom.comp dIg:=
   RingHom.ext j'_mk
  change MvPolynomial.eval₂Hom j'
   (fun i:dHE offset=>algebraMap F S (dIv i.val))
   (MvPolynomial.map (Ideal.Quotient.mk I) u)=_
  rw[MvPolynomial.eval₂Hom_map_hom (S₂:=S),hj]
  exact h
 have g_scalar:g₀.comp (dIT (k:=k) offset v) =
   (algebraMap F S).comp (algebraMap P F):=by
  apply MvPolynomial.ringHom_ext
  · intro a
    change g₀ (dIT (k:=k) offset v (MvPolynomial.C a)) =
     algebraMap F S (algebraMap P F (MvPolynomial.C a))
    rw[offset_C,g_C,dIg,MvPolynomial.map_C,MvPolynomial.algHom_C]
    rfl
  · intro i
    change g₀ (dIT (k:=k) offset v (MvPolynomial.X i)) =
     algebraMap F S (dIv i)
    by_cases hi:i= offset
    · subst i
      rw[offset_self]
      exact g_offset
    · rw[dI1 (⟨i,hi⟩:dHE offset)]
      exact g_X ⟨i,hi⟩
 let dJn:P →+* S:=(algebraMap F S).comp (algebraMap P F)
 letI scalarAlgebra:Algebra P S:=dJn.toAlgebra' fun c x=>by
  exact mul_comm (dJn c) x
 letI:SMul P S:=scalarAlgebra.toSMul
 letI:IsScalarTower P F S:=
  IsScalarTower.of_algebraMap_eq' (R:=P) (S:=F) (show algebraMap P S=dJn from rfl)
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
   rw[back_right,g_C,dIg,MvPolynomial.map_X]
theorem proof:dHy.c1:=by
 intro k ι σ _ offset I u d
 let e:=(dJo offset I u).toLinearEquiv
 simp only[dHC,Module.Finite.equiv_iff e,e.finrank_eq]
end
end dHz
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxSynthPendingDepth 8
namespace dHB
open dHy
open scoped TensorProduct
noncomputable section
private abbrev dI3{k A:Type} [Field k][CommRing A][Algebra k A]
  (y:A):Algebra (Polynomial k) A:=
 (Polynomial.aeval y:Polynomial k →ₐ[k] A).toRingHom.toAlgebra
private abbrev dIX{k ι:Type} [Field k](offset:ι):
  Polynomial k →ₐ[k] MvPolynomial ι k:=
 Polynomial.aeval (MvPolynomial.X offset)
private abbrev dIY{k ι:Type} [Field k](offset:ι):
  Algebra (Polynomial k) (MvPolynomial ι k):=
 (dIX offset).toRingHom.toAlgebra
private theorem dIU{k ι A:Type} [Field k][CommRing A][Algebra k A]
  (offset:ι)(y:A)(a:k):
  dIT offset (MvPolynomial.C y) (MvPolynomial.C a) =
   MvPolynomial.C (algebraMap k A a):=by
 classical
 simp[dIT]
private theorem dIV{k ι A:Type} [Field k][CommRing A][Algebra k A]
  (offset:ι)(y:A):
  dIT (k:=k) offset (MvPolynomial.C y) (MvPolynomial.X offset)=MvPolynomial.C y:=by
 classical
 simp[dIT]
private theorem dIW{k ι A:Type} [Field k][CommRing A][Algebra k A]
  (offset:ι)(y:A)(i:dHE offset):
  dIT (k:=k) offset (MvPolynomial.C y) (MvPolynomial.X i.val)=MvPolynomial.X i:=by
 classical
 simp[dIT,i.property]
private def dJg{k ι A:Type} [Field k][CommRing A][Algebra k A]
  (offset:ι)(y:A):
  letI:=dIY (k:=k) offset
  letI:=dI3 (k:=k) y
  letI:=dIR (k:=k) offset (MvPolynomial.C y)
  MvPolynomial (dHE offset) A ≃ₐ[MvPolynomial ι k] MvPolynomial ι k ⊗[Polynomial k] A:=by
 classical
 let S:=Polynomial k
 let T:=MvPolynomial ι k
 let U:=MvPolynomial (dHE offset) A
 letI:Algebra S T:=dIY offset
 letI:Algebra S A:=dI3 y
 letI:Algebra T U:=dIR offset (MvPolynomial.C y)
 let V:=T ⊗[S] A
 letI:Algebra S U:=Algebra.restrictScalars S T U
 let:=IsScalarTower.of_algebraMap_eq (R:=S) (S:=T) (A:=U) fun _=>rfl
 let right:A →ₐ[S] V:=Algebra.TensorProduct.includeRight
 let left:T →ₐ[T] V:=Algebra.TensorProduct.includeLeft
 let eval:U →+* V:=
  MvPolynomial.eval₂Hom right.toRingHom (fun i=>left (MvPolynomial.X i.val))
 have balance (p:S):right (Polynomial.aeval y p)=left (dIX offset p):=
  right.commutes p
 have forwardCommutes:eval.comp (dIT offset (MvPolynomial.C y))=left.toRingHom:=by
  apply MvPolynomial.ringHom_ext
  · intro a
    change eval (dIT (k:=k) offset (MvPolynomial.C y) (MvPolynomial.C a)) =
     left (MvPolynomial.C a)
    rw[dIU]
    calc
     eval (MvPolynomial.C (algebraMap k A a))=right (algebraMap k A a):=
      MvPolynomial.eval₂Hom_C _ _ _
     _=left (MvPolynomial.C a):=by
      simpa only[Polynomial.aeval_C,MvPolynomial.algebraMap_eq] using balance (Polynomial.C a)
  · intro i
    by_cases hi:i= offset
    · subst i
      change eval (dIT (k:=k) offset (MvPolynomial.C y) (MvPolynomial.X offset)) =
       left (MvPolynomial.X offset)
      rw[dIV]
      calc
       eval (MvPolynomial.C y)=right y:=MvPolynomial.eval₂Hom_C _ _ _
       _=left (MvPolynomial.X offset):=by
        simpa only[Polynomial.aeval_X,dIX] using balance Polynomial.X
    · change eval (dIT (k:=k) offset (MvPolynomial.C y) (MvPolynomial.X i)) =
       left (MvPolynomial.X i)
      rw[dIW offset y ⟨i,hi⟩]
      exact MvPolynomial.eval₂Hom_X' _ _ _
 let forward:U →ₐ[T] V:=
  { toRingHom:=eval
    commutes' a:=DFunLike.congr_fun forwardCommutes a }
 have coordCommutes:MvPolynomial.C.comp (algebraMap S A)=algebraMap S U:=by
  apply Polynomial.ringHom_ext
  · intro a
    change MvPolynomial.C (Polynomial.aeval y (Polynomial.C a)) =
     dIT offset (MvPolynomial.C y) (dIX offset (Polynomial.C a))
    rw[Polynomial.aeval_C,dIX,Polynomial.aeval_C,MvPolynomial.algebraMap_eq,
     dIU]
  · change MvPolynomial.C (Polynomial.aeval y Polynomial.X) =
     dIT offset (MvPolynomial.C y) (dIX offset Polynomial.X)
    rw[Polynomial.aeval_X,dIX,Polynomial.aeval_X,dIV]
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
     exact dIW offset y i
private abbrev dI5(k:Type)[Field k]:=FractionRing (Polynomial k)
private abbrev dHD{k A:Type} [Field k][CommRing A][Algebra k A](y:A):=
 letI:=dI3 (k:=k) y
 dI5 k ⊗[Polynomial k] A
private def dIh{S T U A K F:Type}
  [CommRing S][CommRing T][CommRing U][CommRing A][Field K][Field F]
  [Algebra S A][Algebra S T][Algebra T U][Algebra T F][Algebra S F]
  [Algebra S K][Algebra K F][IsScalarTower S T F][IsScalarTower S K F]
  (e:U ≃ₐ[T] T ⊗[S] A):(F ⊗[T] U) ≃ₗ[F] F ⊗[K] (K ⊗[S] A):=
 ((Algebra.TensorProduct.congr (AlgEquiv.refl:F ≃ₐ[F] F) e).trans
  ((Algebra.TensorProduct.cancelBaseChange S T F F A).trans
   (Algebra.TensorProduct.cancelBaseChange S K F F A).symm)).toLinearEquiv
private theorem dID{K F M N:Type} [Field K][Field F][Algebra K F]
  [AddCommGroup M][Module K M][AddCommGroup N][Module F N]
  (e:N ≃ₗ[F] F ⊗[K] M)(d:ℕ):dHC F N d↔dHC K M d:=by
 have hr:=e.finrank_eq.trans (Module.finrank_baseChange (R:=F) (S:=K) (M':=M))
 constructor
 · intro h
   let:Module.Finite F N:=h.1
   let:Module.Finite F (F ⊗[K] M):=Module.Finite.equiv e
   exact⟨Module.Finite.of_finite_tensorProduct_of_faithfullyFlat F,hr.symm.trans_le h.2⟩
 · intro h
   let:Module.Finite K M:=h.1
   exact⟨Module.Finite.equiv e.symm,hr.trans_le h.2⟩
private abbrev dIZ{k ι:Type} [Field k](offset:ι):
  Polynomial k →+* dHp k ι:=
 (algebraMap (MvPolynomial ι k) (dHp k ι)).comp (dIX offset).toRingHom
private theorem dI0{k ι:Type} [Field k](offset:ι):
  Function.Injective (dIZ (k:=k) offset):=
 (IsFractionRing.injective (MvPolynomial ι k) (dHp k ι)).comp
  (transcendental_iff_injective.mp (MvPolynomial.transcendental_X k offset))
private abbrev dIS{k ι:Type} [Field k](offset:ι):
  Algebra (dI5 k) (dHp k ι):=
 (IsFractionRing.lift (K:=dI5 k) (g:=dIZ offset)
  (dI0 offset)).toAlgebra
private theorem dIH{k ι A:Type} [Field k][CommRing A][Algebra k A]
  (offset:ι)(y:A)(d:ℕ):
  dHC (dHp k ι) (dHq k offset (MvPolynomial.C y)) d↔
   dHC (dI5 k) (dHD (k:=k) y) d:=by
 let S:=Polynomial k
 let T:=MvPolynomial ι k
 let F:=dHp k ι
 let K:=dI5 k
 let U:=MvPolynomial (dHE offset) A
 let sT:Algebra S T:=dIY offset
 let sA:Algebra S A:=dI3 y
 let tU:Algebra T U:=dIR offset (MvPolynomial.C y)
 let sF:Algebra S F:=(dIZ offset).toAlgebra
 let kF:Algebra K F:=dIS offset
 let towerSTF:= @IsScalarTower.of_algebraMap_eq S T F _ _ _ sT inferInstance sF fun _=>rfl
 let towerSKF:= @IsScalarTower.of_algebraMap_eq S K F _ _ _ inferInstance kF sF fun p=>
  (IsFractionRing.lift_algebraMap (K:=K) (dI0 (k:=k) offset) p).symm
 let e:= @dIh S T U A K F _ _ _ _ _ _ sA sT tU inferInstance sF
  inferInstance kF towerSTF towerSKF (dJg (k:=k) offset y)
 exact @dID K F (dHD (k:=k) y) (dHq k offset (MvPolynomial.C y))
  _ _ kF _ _ _ _ e d
theorem proof:dHy.c3:=by
 intro k ι ι' A _ _ _ offset offset' y d h
 exact(dIH (k:=k) offset' y d).mpr
  ((dIH (k:=k) offset y d).mp h)
end
end dHB
end
section
namespace dHA
open dHy
open scoped TensorProduct nonZeroDivisors
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
private theorem dJz{T F P:Type} [CommRing T][IsDomain T]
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
private theorem dJv{T F P Q:Type} [CommRing T][IsDomain T]
  [Field F][Algebra T F][IsFractionRing T F][CommRing P][IsDomain P][Algebra T P]
  [CommRing Q][Algebra T Q][Algebra P Q][IsScalarTower T P Q]
  (N:Submonoid P)[IsLocalization N Q](hN:N≤P⁰){d:ℕ}
  (h:dHC F (F ⊗[T] P) d):dHC F (F ⊗[T] Q) d:=by
 let:Module.Finite F (F ⊗[T] P):=h.1
 let f:(F ⊗[T] P) →ₐ[F] (F ⊗[T] Q):=
  Algebra.TensorProduct.map (AlgHom.id F F) (IsScalarTower.toAlgHom T P Q)
 have hf (a:F) (p:P):f (a ⊗ₜ[T] p)=a ⊗ₜ[T] algebraMap P Q p:=rfl
 have hright (q:Q):(1 ⊗ₜ[T] q:F ⊗[T] Q)∈f.range:=by
  obtain⟨⟨p,m⟩,hpm⟩:=IsLocalization.surj N q
  change q*algebraMap P Q (m:P)=algebraMap P Q p at hpm
  obtain⟨v,hv⟩:=isUnit_iff_exists_inv.mp
   (dJz (T:=T) (F:=F) (m:P) (nonZeroDivisors.ne_zero (hN m.2)))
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
private theorem dI2{k ι A B:Type} [Field k][CommRing A][CommRing B]
  [Algebra k A][Algebra k B](offset:ι)(u:MvPolynomial (dHE offset) A)
  (f:A →ₐ[k] B):
  (MvPolynomial.map f.toRingHom).comp (dIT (k:=k) offset u) =
   dIT (k:=k) offset (MvPolynomial.map f.toRingHom u):=by
 classical
 apply MvPolynomial.ringHom_ext
 · intro a
   simp[dIT,RingHom.comp_apply]
 · intro i
   by_cases hi:i= offset
   · simp[dIT,hi]
   · simp[dIT,hi]
private theorem dIs{k ι A B:Type} [Field k][CommRing A][IsDomain A]
  [Field B][Algebra k A][Algebra k B](base:A →ₐ[k] B)
  (dIw:let _:=base.toRingHom.toAlgebra;IsFractionRing A B)
  (offset:ι)(u:MvPolynomial (dHE offset) A){d:ℕ}
  (h:dHC (dHp k ι) (dHq k offset u) d):
  dHC (dHp k ι) (dHq k offset (MvPolynomial.map base.toRingHom u)) d:=by
 let:Algebra A B:=base.toRingHom.toAlgebra
 let:IsFractionRing A B:=dIw
 let T:=MvPolynomial ι k
 let P:=MvPolynomial (dHE offset) A
 let Q:=MvPolynomial (dHE offset) B
 let:Algebra T P:=dIR (k:=k) offset u
 let:Algebra T Q:=dIR (k:=k) offset (MvPolynomial.map base.toRingHom u)
 let:Algebra P Q:=MvPolynomial.algebraMvPolynomial
 let:IsScalarTower T P Q:=IsScalarTower.of_algebraMap_eq fun t=>
  (RingHom.congr_fun (dI2 offset u base) t).symm
 let N:Submonoid P:=A⁰.map MvPolynomial.C
 let:IsLocalization N Q:=MvPolynomial.isLocalization A⁰ B
 have hN:N≤P⁰:=by
  rintro _ ⟨a,ha,rfl⟩
  exact mem_nonZeroDivisors_iff_ne_zero.mpr
   ((map_ne_zero_iff _ (MvPolynomial.C_injective (dHE offset) A)).2
    (nonZeroDivisors.ne_zero ha))
 exact dJv N hN h
private theorem dIF{F U W:Type} [Field F]
  [AddCommGroup U][AddCommGroup W][Module F U][Module F W]{n d:ℕ}
  (e:W ≃ₗ[F] (Fin n→U))(h:dHC F U d):dHC F W (n*d):=by
 let:Module.Finite F U:=h.1
 refine⟨Module.Finite.equiv e.symm, ?_⟩
 rw[e.finrank_eq,Module.finrank_pi_fintype]
 simpa only[Finset.sum_const,Finset.card_univ,Fintype.card_fin,Nat.nsmul_eq_mul] using
  Nat.mul_le_mul_left n h.2
private theorem dIl{k ι B E:Type} [Field k][Field B][Field E]
  [Algebra k B][Algebra k E][Algebra B E][Module.Finite B E]
  (cover:B →ₐ[k] E)(hcover:∀b,cover b=algebraMap B E b)
  (offset:ι)(v:MvPolynomial (dHE offset) B){d:ℕ}
  (h:dHC (dHp k ι) (dHq k offset v) d):
  dHC (dHp k ι) (dHq k offset (MvPolynomial.map cover.toRingHom v))
   (Module.finrank B E*d):=by
 let F:=dHp k ι
 let T:=MvPolynomial ι k
 let P:=MvPolynomial (dHE offset) B
 let Q:=MvPolynomial (dHE offset) E
 let:Algebra T P:=dIR (k:=k) offset v
 let:Algebra T Q:=dIR (k:=k) offset (MvPolynomial.map cover.toRingHom v)
 let:Algebra P Q:=MvPolynomial.algebraMvPolynomial
 have hmap:cover.toRingHom=algebraMap B E:=RingHom.ext hcover
 let:IsScalarTower T P Q:=IsScalarTower.of_algebraMap_eq fun t=>by
  have heq:=RingHom.congr_fun (dI2 (k:=k) offset v cover) t
  change dIT (k:=k) offset (MvPolynomial.map cover.toRingHom v) t =
   MvPolynomial.map (algebraMap B E) (dIT (k:=k) offset v t)
  rw[←hmap]
  exact heq.symm
 let n:=Module.finrank B E
 let e₀:Q ≃ₗ[P] (Fin n→ P):=
  (Algebra.IsPushout.equiv B P E Q).symm.toLinearEquiv.trans
   (Algebra.TensorProduct.equivPiOfFiniteBasis P (Module.finBasis B E))
 let e:(F ⊗[T] Q) ≃ₗ[F] (Fin n→F ⊗[T] P):=
  ((e₀.restrictScalars T).baseChange T F _ _).trans (TensorProduct.piRight T F F _)
 exact dIF e h
theorem proof:dHy.c2:=by
 intro k ι A B E _ _ _ _ _ _ _ _ _ _ base cover dIw hcover offset u d h
 have hb:=dIs base dIw offset u h
 have he:=dIl cover hcover offset _ hb
 rwa[MvPolynomial.map_map] at he
end
end dHA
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
namespace dHu
noncomputable section
open K1 a6C dHs dHt
open scoped Polynomial BigOperators
private def dJ2:FX:=algebraMap (Polynomial L) FX Polynomial.X
private def dKk(n:ℕ):(Polynomial (dJX n)) →+* dJW n:=
 Polynomial.eval₂RingHom (MvPolynomial.map (algebraMap L FX)) (MvPolynomial.C dJ2)
def dKt{n:ℕ}(f:dJL n):(Polynomial (dJW n)):=
 f.map (dKk n)
def dJ9{n:ℕ}(f:dJL n)(g:ℕ):dJW n:=
 (dKt f).resultant (dKt f).derivative g (g-1)
private theorem dKh{n:ℕ}{f:dJL n}{g:ℕ}
  (hf:dJK f g)(j:ℕ):((dKt f).coeff j).totalDegree≤1:=by
 rw[dKt,Polynomial.coeff_map,(f.coeff j).as_sum_range_C_mul_X_pow,map_sum]
 apply MvPolynomial.totalDegree_finsetSum_le
 intro i _
 rw[map_mul,map_pow]
 simp only[dKk,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,
  Polynomial.eval₂_X]
 rw[←map_pow MvPolynomial.C]
 have hm:(MvPolynomial.map (algebraMap L FX) ((f.coeff j).coeff i)).totalDegree ≤
   ((f.coeff j).coeff i).totalDegree:=by
  unfold MvPolynomial.totalDegree
  exact Finset.sup_mono (MvPolynomial.support_map_subset (algebraMap L FX) ((f.coeff j).coeff i))
 exact(MvPolynomial.totalDegree_mul _ _).trans (by
  rw[MvPolynomial.totalDegree_C,add_zero]
  exact hm.trans (hf.2 j i))
theorem dKa{n:ℕ}{f:dJL n}{g:ℕ}
  (hf:dJK f g)(hg:0<g):(dJ9 f g).totalDegree≤dLJ g:=by
 classical
 let F:=dKt f
 have hd (i:ℕ):(F.derivative.coeff i).totalDegree≤1:=by
  have hcast:((i:dJW n)+1)=MvPolynomial.C ((i:FX)+1):=by simp
  rw[Polynomial.coeff_derivative,hcast]
  exact(MvPolynomial.totalDegree_mul _ _).trans (by
   simpa only[MvPolynomial.totalDegree_C,add_zero] using dKh hf (i+1))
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
   · exact dKh hf _
   · simp
 change M.det.totalDegree≤_
 rw[Matrix.det_apply']
 apply MvPolynomial.totalDegree_finsetSum_le
 intro σ _
 have hsign:((Equiv.Perm.sign σ:ℤ):dJW n) =
   MvPolynomial.C ((Equiv.Perm.sign σ:ℤ):FX):=by simp
 rw[hsign]
 refine(MvPolynomial.totalDegree_mul _ _).trans ?_
 rw[MvPolynomial.totalDegree_C,zero_add]
 refine(MvPolynomial.totalDegree_finsetProd _ _).trans ?_
 calc
  _≤ ∑_:Fin (g+(g-1)),1:=Finset.sum_le_sum (fun i _=>hentry (σ i) i)
  _=dLJ g:=by simp[dLJ];omega
private theorem dKr(C₀:dHo)[Fact (Irreducible C₀)]:
  dIi C₀ dJ2=dIC C₀ Polynomial.X:=by
 unfold dIi dJ2 IsFractionRing.map
 rw[IsLocalization.map_eq]
 simp[dIC]
private theorem dKs(C₀:dHo)[Fact (Irreducible C₀)](a:L):
  dIi C₀ (algebraMap L FX a)=dIB C₀ (dH9 C₀ a):=by
 rw[IsScalarTower.algebraMap_apply L (Polynomial L) FX]
 unfold dIi IsFractionRing.map
 rw[IsLocalization.map_eq]
 simp[dIB,dIC]
theorem dJ8{C₀:dHo} [Fact (Irreducible C₀)] {J g n}
  {R:dHG C₀ J g}(A:dHj R n):
  ((dHX A).comp (dK5 n)).comp (dKk n) =
   (dIC C₀).comp
    (Polynomial.mapRingHom (MvPolynomial.eval₂Hom (dH9 C₀) A.coordinate)):=by
 apply Polynomial.ringHom_ext
 · have hc:((dHX A).comp (dK5 n)).comp
     (MvPolynomial.map (algebraMap L FX)) =
     (dIB C₀).comp (MvPolynomial.eval₂Hom (dH9 C₀) A.coordinate):=by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp[dHX,dK5,dKs]
    · intro i
      simp[dHX,dK5]
   intro a
   simpa only[RingHom.comp_apply,dKk,Polynomial.coe_eval₂RingHom,
    Polynomial.eval₂_C,Polynomial.coe_mapRingHom,Polynomial.map_C,dIB] using
    DFunLike.congr_fun hc a
 · simpa[dKk,dHX,dK5] using dKr C₀
private def dK3{n:ℕ}(t:Fin n→ L):dJW n →+* FX:=
 MvPolynomial.eval (algebraMap L FX ∘ t)
private theorem dKO{n:ℕ}(t:Fin n→ L):
  (dK3 t).comp (dKk n) =
   (algebraMap (Polynomial L) FX).comp (Polynomial.mapRingHom (MvPolynomial.eval t)):=by
 apply Polynomial.ringHom_ext
 · have hc:(dK3 t).comp (MvPolynomial.map (algebraMap L FX)) =
     (algebraMap L FX).comp (MvPolynomial.eval t):=by
    apply MvPolynomial.ringHom_ext<;>simp[dK3]
   intro a
   simp only[RingHom.comp_apply,dKk,Polynomial.coe_eval₂RingHom,
    Polynomial.eval₂_C,Polynomial.coe_mapRingHom,Polynomial.map_C]
   calc
    _=algebraMap L FX (MvPolynomial.eval t a):=DFunLike.congr_fun hc a
    _=_:=by rw[IsScalarTower.algebraMap_apply L (Polynomial L) FX];rfl
 · simp[dK3,dKk,dJ2]
theorem dLi{n:ℕ}(f:dJL n)(g:ℕ)(z:K)(t:Fin n→ L):
  MvPolynomial.aeval (dJ5 z t) (dK5 n (dJ9 f g)) =
   dK3 t (dJ9 f g):=by
 change MvPolynomial.eval (dJ5 z t) (MvPolynomial.rename Sum.inr (dJ9 f g))=_
 rw[MvPolynomial.eval_rename]
 rfl
theorem dLy{n:ℕ}{f:dJL n}{g:ℕ}
  (hf:dJK f g)(hg:0<g){z:K}{t:Fin n→ L}{S:(Polynomial K)}
  (hr:(specialize f t).eval (a7X S)=0)
  (hres:MvPolynomial.aeval (dJ5 z t) (dK5 n (dJ9 f g))≠0):
  (specialize f t).derivative.eval (a7X S)≠0:=by
 rw[dLi] at hres
 have hmap:(dKt f).map (dK3 t) =
   (specialize f t).map (algebraMap (Polynomial L) FX):=by
  rw[dKt,specialize,Polynomial.map_map,Polynomial.map_map,dKO]
 have hdeg:(dKt f).natDegree≤g:=Polynomial.natDegree_map_le.trans hf.1
 have hroot:((dKt f).map (dK3 t)).eval (atX S)=0:=by
  rw[hmap,atX,Polynomial.eval_map_apply,hr,map_zero]
 have hsimple:=Polynomial.eval_derivative_map_ne_zero_of_resultant_derivative_padded_ne_zero
  (dK3 t) (dKt f) hdeg hg hres _ hroot
 intro h
 apply hsimple
 rw[hmap,Polynomial.derivative_map,atX,Polynomial.eval_map_apply,h,map_zero]
end
end dHu
end
namespace dJP
noncomputable section
section
open a6C dHs dHt dHu
open scoped BigOperators Polynomial
def dKg{C₀:dHo} [Fact (Irreducible C₀)] {J g n}
  {R:dHG C₀ J g}(A:dHj R n):Ideal (dJX n):=
 RingHom.ker (MvPolynomial.eval₂Hom (dH9 C₀) A.coordinate)
def a8L{C₀:dHo} [Fact (Irreducible C₀)] {J g n}
  {R:dHG C₀ J g}(A:dHj R n):ℕ:=
 letI:Algebra L (dHl C₀):=(dH9 C₀).toAlgebra
 let F:=IntermediateField.adjoin L (Set.range A.coordinate)
 Module.finrank F (dHl C₀)
abbrev extendedIdeal{k σ:Type*} [Field k] (E:Type*) [Field E] [Algebra k E]
  (I:Ideal (MvPolynomial σ k)):Ideal (MvPolynomial σ E):=
 I.map (MvPolynomial.map (algebraMap k E))
abbrev dKo{k σ:Type*} [Field k] (I:Ideal (MvPolynomial σ k))
  (f:MvPolynomial σ k):=
 MvPolynomial σ k ⧸ (I⊔Ideal.span {f})
def dKf(n:ℕ):MvPolynomial (Fin n) (dHM n):=
 (∑i:Fin n,MvPolynomial.C (dLA (some i))*MvPolynomial.X i) -
  MvPolynomial.C (dLA (n:=n) none)
def dKZ{n:ℕ}(f:dJL n):MvPolynomial (Fin n) SeedField:=
 (dKt f).eval₂ (MvPolynomial.map (algebraMap FX SeedField))
  (MvPolynomial.C (dIt 1))
abbrev dJC{C₀:dHo} [Fact (Irreducible C₀)] {J g n}
  {R:dHG C₀ J g}(A:dHj R n):=
 dKo (extendedIdeal (dHM n) (dKg A)) (dKf n)
abbrev dJV{C₀:dHo} [Fact (Irreducible C₀)] {J g n}
  {R:dHG C₀ J g}(A:dHj R n):=
 dKo (extendedIdeal SeedField (dKg A)) (dKZ A.equation)
structure dJY{k σ:Type*} [Field k] (I:Ideal (MvPolynomial σ k))
  (f:MvPolynomial σ k):Prop where
 degree:f.totalDegree≤1
 regular:IsLeftRegular (Ideal.Quotient.mk I f)
 boundary:∃N:ℕ, ∀d:ℕ,N≤d →
  ∀x∈MvPolynomial.quotientDegreeLE I (d+1),
   Ideal.Quotient.mk I f*x∈MvPolynomial.quotientDegreeLE I (d+1) →
    x∈MvPolynomial.quotientDegreeLE I d
theorem dKj{C₀:dHo} [Fact (Irreducible C₀)] {J g n}
  {R:dHG C₀ J g}(A:dHj R n)(i:Fin n):
  ∃j k,(A.equation.coeff j).coeff k-MvPolynomial.X i∈dKg A:=by
 obtain⟨j,k,hi⟩:=A.dKn i
 refine⟨j,k, ?_⟩
 have h:=congrArg (fun F:(Polynomial ((Polynomial (dHl C₀))))=>(F.coeff j).coeff k)
  A.dKG
 simp only[Polynomial.coeff_map,Polynomial.coe_mapRingHom] at h
 change MvPolynomial.eval₂Hom (dH9 C₀) A.coordinate
  ((A.equation.coeff j).coeff k-MvPolynomial.X i)=0
 rw[map_sub,MvPolynomial.eval₂Hom_X']
 exact sub_eq_zero.mpr (h.trans hi.symm)
theorem dKi{C₀:dHo} [Fact (Irreducible C₀)] {J g n}
  {R:dHG C₀ J g}(A:dHj R n):
  ∃ℓ:Fin n→ L,
   (∑i,MvPolynomial.C (ℓ i)*MvPolynomial.X i)-1∈dKg A:=by
 obtain⟨ℓ,hℓ⟩:=A.normalized
 refine⟨ℓ, ?_⟩
 change MvPolynomial.eval₂Hom (dH9 C₀) A.coordinate
  ((∑i,MvPolynomial.C (ℓ i)*MvPolynomial.X i)-1)=0
 simp only[map_sub,map_sum,map_mul,MvPolynomial.eval₂Hom_C,MvPolynomial.eval₂Hom_X',
  map_one,sub_eq_zero]
 exact hℓ
end
section
open Algebra MvPolynomial a6C dHt dHu
open scoped Polynomial
private theorem dKq{k σ E:Type} [Field k][Finite σ][Field E][Algebra k E]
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
private theorem dLK(k B:Type)[Field k][CommRing B][IsDomain B]
  [Algebra k B]:trdeg k (FractionRing B)=trdeg k B:=by
 let:Algebra.IsAlgebraic B (FractionRing B):=
  (IsFractionRing.comap_isAlgebraic_iff (K:=FractionRing B)).mpr inferInstance
 rw[←trdeg_add_eq k B,trdeg_eq_zero (R:=B),add_zero]
private theorem dLL{k B:Type} [Field k][CommRing B][IsDomain B]
  [Algebra k B]{d:ℕ}(u:MvPolynomial (Fin d) k →ₐ[k] B)
  (hu:Function.Injective u)(hfin:u.Finite):trdeg k B=d:=by
 let P:=MvPolynomial (Fin d) k
 let:Algebra P B:=u.toRingHom.toAlgebra
 let:IsScalarTower k P B:=IsScalarTower.of_algHom u
 let:FaithfulSMul P B:=(faithfulSMul_iff_algebraMap_injective P B).mpr hu
 let:Module.Finite P B:=hfin
 rw[←trdeg_add_eq k P,trdeg_eq_zero (R:=P),add_zero,
  MvPolynomial.trdeg_of_isDomain,Cardinal.lift_id,Cardinal.mk_fin]
private theorem dLw(C₀:dHo) [hC:Fact (Irreducible C₀)]:
  trdeg L (dHl C₀)≤1:=by
 let B:=dHm C₀
 obtain⟨d,u,hu,hfin⟩:=exists_finite_inj_algHom_of_fg L B
 have hdim:(affineHilbertPolynomial (dIa C₀)).natDegree≤1:=by
  simpa using natDegree_affineHilbertPolynomial_le_of_mem (I:=dIa C₀)
   hC.out.ne_zero (Ideal.mem_span_singleton_self C₀)
 rw[natDegree_affineHilbertPolynomial_eq_card_of_finite_of_injective u hfin hu,
  Nat.card_fin] at hdim
 rw[dLK L B,dLL u hu hfin]
 exact_mod_cast hdim
private theorem dKC(C₀:dHo)[Fact (Irreducible C₀)](a:L):
  dIi C₀ (algebraMap L FX a)=algebraMap L (dHn C₀) a:=by
 rw[IsScalarTower.algebraMap_apply L (Polynomial L) FX]
 unfold dIi IsFractionRing.map
 rw[IsLocalization.map_eq]
 rw[IsScalarTower.algebraMap_apply L (Polynomial (dHl C₀)) (dHn C₀)]
 simp only[Polynomial.coe_mapRingHom,Polynomial.algebraMap_apply,Polynomial.map_C]
 rfl
private theorem dKI{k F E Q σ:Type} [Field k][Field F][Field E][Field Q]
  [Finite σ][Algebra k F][Algebra k E][Algebra k Q][Algebra E Q]
  [IsScalarTower k E Q](i:F →ₐ[k] Q)(f:MvPolynomial σ F →+* Q)
  (hf:∀a,f (MvPolynomial.C a)=i a)
  (hF:trdeg k F=1)(hQ:trdeg E Q=1)(hE:trdeg k E≤1):
  (affineHilbertPolynomial (RingHom.ker f)).natDegree≤1:=by
 let:Algebra F Q:=i.toRingHom.toAlgebra
 let:IsScalarTower k F Q:=IsScalarTower.of_algHom i
 let φ:MvPolynomial σ F →ₐ[F] Q:=⟨f,hf⟩
 apply dKq φ
 apply(Cardinal.add_le_add_iff_of_lt_aleph0 (γ:=1) (by simp)).mp
 calc
  trdeg F Q+1=trdeg k Q:=by rw[add_comm, ←hF,trdeg_add_eq k F]
  _=trdeg k E+1:=by rw[←trdeg_add_eq k E,hQ]
  _≤1+1:=add_le_add_left hE 1
theorem dKb{C₀:dHo} [Fact (Irreducible C₀)] {J g n}
  {R:dHG C₀ J g}(A:dHj R n):
  (affineHilbertPolynomial (dHW A)).natDegree≤1 ∧
   (affineHilbertPolynomial (dKg A)).natDegree≤1:=by
 let E:=dHl C₀
 let Q:=dHn C₀
 have hFX:trdeg L FX=1:=(dLK L (Polynomial L)).trans Polynomial.trdeg_of_isDomain
 have hX:trdeg E Q=1:=(dLK E (Polynomial E)).trans Polynomial.trdeg_of_isDomain
 let i:FX →ₐ[L] Q:=⟨dIi C₀,dKC C₀⟩
 let u:dJX n →ₐ[L] E:=
  ⟨MvPolynomial.eval₂Hom (dH9 C₀) A.coordinate,MvPolynomial.eval₂Hom_C _ _⟩
 exact⟨dKI i (dHX A) (MvPolynomial.eval₂Hom_C _ _) hFX hX (dLw C₀),
  dKq u (dLw C₀)⟩
end
section
open MvPolynomial
variable{k σ:Type*} [Field k]
private theorem dLH{I:Ideal (MvPolynomial σ k)}{f:MvPolynomial σ k}
  (h:dJY I f):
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
private theorem dKL{I:Ideal (MvPolynomial σ k)}{f:MvPolynomial σ k}
  (h:dJY I f){d:ℕ}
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
theorem dKN{I:Ideal (MvPolynomial σ k)}{f:MvPolynomial σ k}
  (hdim:(affineHilbertPolynomial I).natDegree≤1)(h:dJY I f):
  Module.Finite k (dKo I f) ∧
   (Module.finrank k (dKo I f):ℚ)=(affineHilbertPolynomial I).coeff 1:=by
 let J:=I⊔Ideal.span {f}
 have hJdim:(affineHilbertPolynomial J).natDegree ≤
   (affineHilbertPolynomial I).natDegree-1:=
  (principalCut_natDegree_affineHilbertPolynomial_le_and_coeff_le h.regular h.degree).1
 have hfinite:Module.Finite k (dKo I f):=
  (natDegree_affineHilbertPolynomial_eq_zero_iff (I:=J)).mp (by omega)
 let:Module.Finite k (MvPolynomial σ k ⧸ J):=hfinite
 refine⟨hfinite, ?_⟩
 obtain⟨N,hN⟩:=dLH h
 obtain⟨N₁,hN₁⟩:=exists_eval_affineHilbertPolynomial I
 obtain⟨N₂,hN₂⟩:=exists_affineHilbertFunction_eq_finrank J
 let d:=N+N₁+N₂
 have hd:N≤d:=by dsimp[d];omega
 have hd₁:N₁≤d:=by dsimp[d];omega
 have hd₂:N₂≤d+1:=by dsimp[d];omega
 have hsum:=dKL h (hN d hd)
 rw[show I⊔Ideal.span {f}=J from rfl,hN₂ _ hd₂] at hsum
 have hsumQ:(Module.finrank k (dKo I f):ℚ) +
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
end dJP
section
set_option autoImplicit false
namespace dJQ
noncomputable section
open K1 a6C dHu MvPolynomial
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
private theorem dKM{F A ι:Type} [Field F][CommRing A][Algebra F A]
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
theorem dKA{n:ℕ}(B:Ideal (dHi n))[B.IsPrime]
  (q:dJW n)(hq:dK5 n q∉B)
  (V:Finset K)(pt:K→Fin 2 ⊕ Fin n→FX)(hinj:Set.InjOn pt (V:Set K))
  (hpt:∀γ∈V,pt γ∈zeroLocus FX B∧aeval (pt γ) (dK5 n q)=0):
  ∃r:(↥V)→Base B, ∀k,
   LinearIndependent (dJ1 n) (fun ij:Fin (k+1)×(↥V)=>
    dKB B ((Ideal.Quotient.mk B (dK5 n q))^(ij.1:ℕ)*r ij.2)):=by
 classical
 let pts:(↥V)→zeroLocus FX B:=fun i=>⟨pt i.1,(hpt i.1 i.2).1⟩
 let e:=zeroLocusPointHom B ∘ pts
 have he:Function.Injective e:=(zeroLocusPointHom_injective B).comp (fun i j h=>
  Subtype.ext (hinj i.2 j.2 (congrArg Subtype.val h)))
 obtain⟨r,hr⟩:=interpolate e he
 refine⟨r,fun k=> ?_⟩
 let a:=Ideal.Quotient.mk B (dK5 n q)
 have ha:a≠0:=mt Ideal.Quotient.eq_zero_iff_mem.mp hq
 have hz (i:(↥V)):e i a=0:=(hpt i.1 i.2).2
 exact Module.Flat.linearIndependent_one_tmul (S:=dJ1 n)
  (dKM e r hr a ha hz k)
theorem dK4{n:ℕ}(B:Ideal (dHi n))(q:dJW n):
  dK3 B (MvPolynomial.map (algebraMap FX (dJ1 n)) q) =
   dKB B (Ideal.Quotient.mk B (dK5 n q)):=by
 let f:dJW n →+* dJJ B:=
  (dK3 B).toRingHom.comp (MvPolynomial.map (algebraMap FX (dJ1 n)))
 let g:dJW n →+* dJJ B:=
  (dKB B).toRingHom.comp ((Ideal.Quotient.mk B).comp (dK5 n))
 have h:f=g:=by
  apply MvPolynomial.ringHom_ext
  · intro x
    change dK3 B (MvPolynomial.map (algebraMap FX (dJ1 n)) (MvPolynomial.C x)) =
     dKB B (Ideal.Quotient.mk B (MvPolynomial.rename Sum.inr (MvPolynomial.C x)))
    rw[MvPolynomial.map_C,MvPolynomial.rename_C,dK3,MvPolynomial.aeval_C]
    change algebraMap (dJ1 n) (dJJ B) (algebraMap FX (dJ1 n) x) =
     dKB B (algebraMap FX (Base B) x)
    rw[AlgHom.commutes]
    rfl
  · intro i
    change dK3 B (MvPolynomial.map (algebraMap FX (dJ1 n))
     (MvPolynomial.X i)) =
     dKB B (Ideal.Quotient.mk B (MvPolynomial.rename Sum.inr (MvPolynomial.X i)))
    rw[MvPolynomial.map_X,MvPolynomial.rename_X,dK3,MvPolynomial.aeval_X]
 exact DFunLike.congr_fun h q
theorem dK1{n d:ℕ}(B:Ideal (dHi n))(q:dJW n)
  (h:q.totalDegree≤d):
  dKB B (Ideal.Quotient.mk B (dK5 n q))∈dK2 B d:=by
 refine⟨MvPolynomial.map (algebraMap FX (dJ1 n)) q, ?_,dK4 B q⟩
 exact(mem_restrictTotalDegree _ _ _).2 (le_trans (by
  rw[totalDegree_eq,totalDegree_eq]
  exact Finset.sup_mono (support_map_subset _ _)) h)
theorem dKP{F A:Type} [Field F][CommRing A][Algebra F A]
  (a b:A){W U:Submodule F A}(h:W.map (LinearMap.mulLeft F b)≤U)(k:ℕ):
  (dLd a W k).map (LinearMap.mulLeft F b)≤dLd a U k:=by
 induction k with
 | zero=>exact h
 | succ k ih=>
  change (W⊔(dLd a W k).map (LinearMap.mulLeft F a)).map (LinearMap.mulLeft F b) ≤
   U⊔(dLd a U k).map (LinearMap.mulLeft F a)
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
 ∀(n:ℕ) (B:Ideal (dHi n)),B.IsPrime →
  (affineHilbertPolynomial B).natDegree≤1 →
  ∃D:ℕ, ∀k:ℕ,dK2 B (D+k) ≤
   dLd (F:=dJ1 n) (dKF B) (dK2 B D) k
def c2:Prop:=
 ∀(n H:ℕ) (B:Ideal (dHi n)),B.IsPrime→dHf B H →
  ∀W:Submodule (dJ1 n) (dJJ B),Module.Finite (dJ1 n) W →
  ∃C:ℕ, ∀k:ℕ,
   Module.finrank (dJ1 n) (dLd (F:=dJ1 n) (dKF B) W k)≤C+k*H
set_option maxHeartbeats 1000000 in
theorem dIQ(h₁:c1)(h₂:c2):dHu.c5:=by
 classical
 intro n H B hB hH q hq V pt hinj hpt
 let:B.IsPrime:=hB
 obtain⟨D,hD⟩:=h₁ n B hB hH.dimension
 obtain⟨r,hr⟩:=dKA B q hq V pt hinj hpt
 let mulMark (j: ↥V):dJJ B →ₗ[dJ1 n] dJJ B:=
  LinearMap.mulLeft (dJ1 n) (dKB B (r j))
 let dK9 (j: ↥V):Submodule (dJ1 n) (dJJ B):=
  (dK2 B D).map (mulMark j)
 let W:=iSup dK9
 have piece_finite (j: ↥V):Module.Finite (dJ1 n) (dK9 j):=by
  dsimp only[dK9]
  infer_instance
 let:∀j,Module.Finite (dJ1 n) (dK9 j):=piece_finite
 let:Module.Finite (dJ1 n) W:=Submodule.finite_iSup dK9
 obtain⟨C,hC⟩:=h₂ n H B hB hH W inferInstance
 have hcount (k:ℕ):(k+1)*V.card≤C+(k*q.totalDegree)*H:=by
  let S:=dLd (F:=dJ1 n) (dKF B) W (k*q.totalDegree)
  let v (ij:Fin (k+1)×(↥V)):=
   dKB B ((Ideal.Quotient.mk B (dK5 n q))^(ij.1:ℕ)*r ij.2)
  have hmem (ij:Fin (k+1)×(↥V)):v ij∈S:=by
   obtain⟨i,j⟩:=ij
   have hdeg:(q^(i:ℕ)).totalDegree≤D+k*q.totalDegree:=
    ((totalDegree_pow q (i:ℕ)).trans
     (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ i.isLt))).trans (Nat.le_add_left _ _)
   have hp:=hD (k*q.totalDegree) (dK1 B _ hdeg)
   have hj:dK9 j≤W:=le_iSup dK9 j
   have hm:(dLd (F:=dJ1 n) (dKF B) (dK2 B D)
     (k*q.totalDegree)).map (mulMark j)≤S:=
    dKP (F:=dJ1 n) (A:=dJJ B) (dKF B)
     (dKB B (r j)) (W:=dK2 B D) (U:=W) hj (k*q.totalDegree)
   apply hm
   refine Submodule.mem_map.mpr ⟨_,hp, ?_⟩
   simp only[mulMark,v,LinearMap.mulLeft_apply,map_mul,map_pow]
   exact mul_comm _ _
  let w:Fin (k+1)×(↥V)→ S:=fun ij=>⟨v ij,hmem ij⟩
  have hw:LinearIndependent (dJ1 n) w:=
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
end dJQ
section
namespace dJR
open scoped Polynomial
noncomputable abbrev dLc{F A:Type} [Field F][CommRing A][Algebra F A]
  (a:A):Algebra (Polynomial F) A:=(Polynomial.aeval (R:=F) a).toRingHom.toAlgebra
end dJR
end
section
set_option maxHeartbeats 600000
set_option maxSynthPendingDepth 8
set_option backward.isDefEq.respectTransparency false
namespace dJR
noncomputable section
open a6C dHt dHu dJQ
open scoped Polynomial TensorProduct
private def dLB(n:ℕ):dJW n →+* SourceRing n:=
 (MvPolynomial.rename some).toRingHom
private def dLC(n:ℕ):dJ1 n →+* dHM n:=
 IsFractionRing.lift (K:=dJ1 n) (g:=(algebraMap (SourceRing n) (dHM n)).comp (dLB n))
  ((IsFractionRing.injective (SourceRing n) (dHM n)).comp (MvPolynomial.rename_injective _ (Option.some_injective (Fin n))))
def dKS(n:ℕ):(Polynomial (dJ1 n)) →+* dHM n:=
 Polynomial.eval₂RingHom (dLC n) (dLA (n:=n) none)
abbrev dIR(n:ℕ):Algebra (Polynomial (dJ1 n)) (dHM n):=
 (dKS n).toAlgebra
attribute [local instance] dIR
local instance (priority:=2000) dKU (n:ℕ):
  Module (Polynomial (dJ1 n)) (dHM n):=
 @Algebra.toModule _ _ _ _ (dIR n)
private def dLF(n:ℕ):SourceRing n →+* (Polynomial (dJ1 n)):=
 (Polynomial.mapRingHom (algebraMap (dJW n) (dJ1 n))).comp
  (MvPolynomial.optionEquivLeft FX (Fin n)).toRingEquiv.toRingHom
private theorem dLG(n:ℕ):
  Function.Injective (dLF n):=
 (Polynomial.map_injective _ (IsFractionRing.injective _ _)).comp
  (MvPolynomial.optionEquivLeft FX (Fin n)).injective
private theorem dKX(n:ℕ):
  (dKS n).comp (dLF n)=algebraMap (SourceRing n) (dHM n):=by
 apply MvPolynomial.ringHom_ext
 · intro c
   simp[dLF,dKS,dLC,dLB,
    RingHom.comp_apply,IsFractionRing.lift_algebraMap]
 · intro i
   cases i<;>simp[dLF,dKS,dLC,dLB,
    RingHom.comp_apply,IsFractionRing.lift_algebraMap,dLA]
private def dLz(n:ℕ):dHM n →+* FractionRing (Polynomial (dJ1 n)):=
 IsFractionRing.lift (K:=dHM n)
  (g:=(algebraMap (Polynomial (dJ1 n)) (FractionRing (Polynomial (dJ1 n)))).comp
   (dLF n))
  ((IsFractionRing.injective (Polynomial (dJ1 n)) (FractionRing (Polynomial (dJ1 n)))).comp
   (dLG n))
private theorem dKV(n:ℕ):Function.Injective (dKS n):=by
 let m:=algebraMap (Polynomial (dJ1 n)) (FractionRing (Polynomial (dJ1 n)))
 have he:(dLz n).comp (dKS n)=m:=by
  apply Polynomial.ringHom_ext
  · have hc:(dLz n).comp (dLC n)=m.comp Polynomial.C:=by
     apply IsFractionRing.ringHom_ext (A:=dJW n)
     intro c
     simp only[RingHom.comp_apply,dLC,IsFractionRing.lift_algebraMap,
      dLz]
     change m (dLF n (MvPolynomial.rename some c)) =
      m (Polynomial.C (algebraMap (dJW n) (dJ1 n) c))
     have h:(MvPolynomial.optionEquivLeft FX (Fin n)) (MvPolynomial.rename some c) =
       Polynomial.C c:=by
      have hcomp:(MvPolynomial.optionEquivLeft FX (Fin n)).toAlgHom.comp
        (MvPolynomial.rename some)=Polynomial.CAlgHom (R:=FX):=by
       apply MvPolynomial.algHom_ext
       intro i
       simp
      exact DFunLike.congr_fun hcomp c
     change m (Polynomial.map (algebraMap (dJW n) (dJ1 n))
      (MvPolynomial.optionEquivLeft FX (Fin n) (MvPolynomial.rename some c)))=_
     rw[h,Polynomial.map_C]
    intro c
    simpa[dKS,RingHom.comp_apply] using DFunLike.congr_fun hc c
  · simp only[RingHom.comp_apply,dKS,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_X,
     dLA,dLz,IsFractionRing.lift_algebraMap]
    change m (Polynomial.map (algebraMap (dJW n) (dJ1 n))
     (MvPolynomial.optionEquivLeft FX (Fin n) (MvPolynomial.X none)))=m Polynomial.X
    rw[MvPolynomial.optionEquivLeft_X_none,Polynomial.map_X]
 intro x y h
 have h':=congrArg (dLz n) h
 change ((dLz n).comp (dKS n)) x =
  ((dLz n).comp (dKS n)) y at h'
 rw[he] at h'
 exact IsFractionRing.injective (Polynomial (dJ1 n)) (FractionRing (Polynomial (dJ1 n))) h'
private theorem dKE{R E:Type} [CommRing R][Field E]
  (f:R →+* E)(hf:Function.Injective f)
  (h:∀z:E, ∃x y:R,z=f x/f y):
  @IsFractionRing R _ E _ f.toAlgebra:=by
 let:Algebra R E:=f.toAlgebra
 let:FaithfulSMul R E:=(faithfulSMul_iff_algebraMap_injective R E).mpr hf
 exact IsFractionRing.of_field R E h
theorem dKW(n:ℕ):
  @IsFractionRing (Polynomial (dJ1 n)) _ (dHM n) _ (dIR n):=by
 apply dKE (dKS n) (dKV n)
 intro x
 obtain⟨r,s,_,rfl⟩:=IsFractionRing.div_surjective (SourceRing n) x
 use dLF n r,dLF n s
 change _=((dKS n).comp (dLF n)) r /
  ((dKS n).comp (dLF n)) s
 rw[dKX]
theorem dKT(n:ℕ):dKS n Polynomial.X=dLA (n:=n) none:=
 Polynomial.eval₂_X _ _
private theorem dLE{n:ℕ}(i:Fin n):
  dLC n (algebraMap (dJW n) (dJ1 n) (MvPolynomial.X i)) =
   dLA (some i):=by
 simp[dLC,dLB,IsFractionRing.lift_algebraMap,dLA]
private theorem dLD(n:ℕ)(x:FX):
  dLC n (algebraMap FX (dJ1 n) x)=algebraMap FX (dHM n) x:=by
 change dLC n (algebraMap (dJW n) (dJ1 n) (MvPolynomial.C x)) =
  algebraMap (SourceRing n) (dHM n) (MvPolynomial.C x)
 simp[dLC,dLB,IsFractionRing.lift_algebraMap]
local instance {n:ℕ} (B:Ideal (dHi n)):
  Algebra (Polynomial (dJ1 n)) (dJJ B):=
 dLc (dKF B)
local instance (priority:=2000) dKH {n:ℕ} (B:Ideal (dHi n)):
  Module (Polynomial (dJ1 n)) (dJJ B):=
 @Algebra.toModule _ _ _ _
  (show Algebra (Polynomial (dJ1 n)) (dJJ B) from dLc (dKF B))
abbrev dJU{n:ℕ} (B:Ideal (dHi n)):=
 dHM n ⊗[(Polynomial (dJ1 n))] dJJ B
private abbrev dKm{n:ℕ}(B:Ideal (dHi n)):
  Base B →+* dJU B:=
 (Algebra.TensorProduct.includeRight (A:=dHM n)).toRingHom.comp
  (dKB B).toRingHom
private theorem dLm{n:ℕ}(B:Ideal (dHi n))(c:dJ1 n):
  (1:dHM n) ⊗ₜ[(Polynomial (dJ1 n))] algebraMap (dJ1 n) (dJJ B) c =
   algebraMap (dHM n) (dJU B) (dLC n c):=by
 have h:=Algebra.TensorProduct.tmul_one_eq_one_tmul
  (A:=dHM n) (B:=dJJ B) (Polynomial.C c)
 change dKS n (Polynomial.C c) ⊗ₜ[(Polynomial (dJ1 n))] (1:dJJ B) =
  1 ⊗ₜ[(Polynomial (dJ1 n))] Polynomial.aeval (dKF B) (Polynomial.C c) at h
 rw[dKS,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,Polynomial.aeval_C] at h
 exact h.symm
private abbrev dLq{n:ℕ}(B:Ideal (dHi n)):
  Ideal (MvPolynomial (Fin 2 ⊕ Fin n) (dHM n)):=
 B.map (MvPolynomial.map (algebraMap FX (dHM n)))⊔Ideal.span {dHP n}
private def dLn{n:ℕ}(B:Ideal (dHi n)):
  MvPolynomial (Fin 2 ⊕ Fin n) (dHM n) →ₐ[dHM n] dJU B:=
 MvPolynomial.aeval (fun i=>dKm B (Ideal.Quotient.mk B (MvPolynomial.X i)))
private theorem dLp{n:ℕ}(B:Ideal (dHi n)):
  (dLn B).toRingHom.comp (MvPolynomial.map (algebraMap FX (dHM n))) =
   (dKm B).comp (Ideal.Quotient.mk B):=by
 apply MvPolynomial.ringHom_ext
 · intro c
   change dLn B (MvPolynomial.map (algebraMap FX (dHM n)) (MvPolynomial.C c)) =
    dKm B (Ideal.Quotient.mk B (MvPolynomial.C c))
   have hc:Ideal.Quotient.mk B (MvPolynomial.C c)=algebraMap FX (Base B) c:=rfl
   rw[MvPolynomial.map_C,hc]
   change dLn B (MvPolynomial.C (algebraMap FX (dHM n) c)) =
    (1:dHM n) ⊗ₜ[(Polynomial (dJ1 n))] dKB B (algebraMap FX (Base B) c)
   have hscalar:dKB B (algebraMap FX (Base B) c) =
     algebraMap (dJ1 n) (dJJ B) (algebraMap FX (dJ1 n) c):=by
    exact(Algebra.TensorProduct.tmul_one_eq_one_tmul
     (A:=dJ1 n) (B:=Base B) c).symm
   rw[dLn,MvPolynomial.aeval_C,hscalar,dLm,dLD]
 · intro i
   change dLn B (MvPolynomial.map (algebraMap FX (dHM n)) (MvPolynomial.X i)) =
    dKm B (Ideal.Quotient.mk B (MvPolynomial.X i))
   rw[MvPolynomial.map_X]
   exact MvPolynomial.aeval_X _ _
private theorem dLo{n:ℕ}(B:Ideal (dHi n)):
  dLn B (dHP n)=0:=by
 let incl:dJJ B →ₐ[(Polynomial (dJ1 n))] dJU B:=
  Algebra.TensorProduct.includeRight
 have h₀:incl (dKF B) =
   algebraMap (dHM n) (dJU B) (dLA (n:=n) none):=by
  have h:=Algebra.TensorProduct.tmul_one_eq_one_tmul
   (A:=dHM n) (B:=dJJ B) (Polynomial.X:(Polynomial (dJ1 n)))
  change (dKS n Polynomial.X) ⊗ₜ[(Polynomial (dJ1 n))] (1:dJJ B) =
   1 ⊗ₜ[(Polynomial (dJ1 n))] Polynomial.aeval (dKF B) Polynomial.X at h
  rw[dKT,Polynomial.aeval_X] at h
  exact h.symm
 have hi (i:Fin n):
   incl (algebraMap (dJ1 n) (dJJ B)
    (algebraMap (dJW n) (dJ1 n) (MvPolynomial.X i))) =
   algebraMap (dHM n) (dJU B) (dLA (some i)):=by
  rw[←dLE i]
  exact dLm B _
 simp only[dHP,dLn,map_sub,map_sum,map_mul,
  MvPolynomial.aeval_C,MvPolynomial.aeval_X]
 apply sub_eq_zero.mpr
 rw[←h₀]
 change _=incl (∑i:Fin n,
  (algebraMap (dJW n) (dJ1 n) (MvPolynomial.X i)) •
   dKB B (Ideal.Quotient.mk B (MvPolynomial.X (Sum.inr i))))
 rw[map_sum]
 simp only[Algebra.smul_def,map_mul,hi]
 rfl
def dLr{n:ℕ}(B:Ideal (dHi n)):
  dHh B →ₐ[dHM n] dJU B:=
 Ideal.Quotient.liftₐ (dLq B) (dLn B) <| by
  change dLq B≤RingHom.ker (dLn B).toRingHom
  refine sup_le (Ideal.map_le_iff_le_comap.mpr ?_) (Ideal.span_le.mpr ?_)
  · intro p hp
    change ((dLn B).toRingHom.comp (MvPolynomial.map
     (algebraMap FX (dHM n)))) p=0
    rw[dLp]
    simp[Ideal.Quotient.eq_zero_iff_mem.mpr hp]
  · intro p hp
    obtain rfl:=Set.mem_singleton_iff.mp hp
    exact dLo B
theorem dLs{n:ℕ}(B:Ideal (dHi n)):
  Function.Surjective (dLr B):=by
 let f:=dLr B
 let incl:dJJ B →ₐ[(Polynomial (dJ1 n))] dJU B:=
  Algebra.TensorProduct.includeRight
 have hcoord (b:Base B):dKm B b∈f.range:=by
  obtain⟨p,rfl⟩:=Ideal.Quotient.mk_surjective b
  refine⟨Ideal.Quotient.mk (dLq B)
   (MvPolynomial.map (algebraMap FX (dHM n)) p), ?_⟩
  exact DFunLike.congr_fun (dLp B) p
 have hincl (x:dJJ B):incl x∈f.range:=by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy=>rw[map_add];exact f.range.add_mem hx hy
  | tmul c b=>
   have h:(c ⊗ₜ[FX] b:dJJ B) =
     algebraMap (dJ1 n) (dJJ B) c*dKB B b:=by
    change _=(c ⊗ₜ[FX] (1:Base B))*(1 ⊗ₜ[FX] b)
    simp only[Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]
   rw[h,map_mul]
   apply f.range.mul_mem _ (hcoord b)
   rw[show incl (algebraMap (dJ1 n) (dJJ B) c)=_ from dLm B c]
   exact f.range.algebraMap_mem _
 intro z
 change z∈f.range
 induction z using TensorProduct.inductionOn with
 | add x y hx hy=>exact f.range.add_mem hx hy
 | tmul s x=>
  have h:(s ⊗ₜ[(Polynomial (dJ1 n))] x:dJU B) =
    algebraMap (dHM n) (dJU B) s*incl x:=by
   change _=(s ⊗ₜ[(Polynomial (dJ1 n))] (1:dJJ B)) *
    (1 ⊗ₜ[(Polynomial (dJ1 n))] x)
   simp only[Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]
  rw[h]
  exact f.range.mul_mem (f.range.algebraMap_mem _) (hincl x)
end
end dJR
end
section
namespace dJT
noncomputable section
open K1 a6C
open scoped Polynomial
private abbrev Dual:=TrivSqZeroExt FX FX
private abbrev incl:=algebraMap (Polynomial L) FX
private def dLa:(Polynomial L) →+* Dual where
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
private theorem dLb(g:(Polynomial L)):(dLa g).fst=incl g:=rfl
def dLf:FX →+* Dual:=
 IsLocalization.lift (M:=nonZeroDivisors (Polynomial L)) (g:=dLa)
  (fun g=>TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr
   (isUnit_iff_ne_zero.mpr (by
    rw[dLb]
    simpa only[map_zero] using (IsFractionRing.injective (Polynomial L) FX).ne (mem_nonZeroDivisors_iff_ne_zero.mp g.2))))
theorem dLh(g:(Polynomial L)):dLf (incl g)=dLa g:=by
 exact IsLocalization.lift_eq _ _
private theorem dLg(a:FX):(dLf a).fst=a:=by
 have h:(TrivSqZeroExt.fstHom FX FX FX).toRingHom.comp dLf=RingHom.id FX:=by
  apply IsLocalization.ringHom_ext (nonZeroDivisors (Polynomial L))
  apply RingHom.ext
  intro g
  exact congrArg TrivSqZeroExt.fst (dLh g)
 exact RingHom.congr_fun h a
def Dx:FX →+ FX:=
 (TrivSqZeroExt.sndHom (R:=FX) (M:=FX)).toAddMonoidHom.comp dLf.toAddMonoidHom
theorem dJH(a b:FX):Dx (a*b)=a*Dx b+Dx a*b:=by
 change (dLf (a*b)).snd=_
 rw[map_mul]
 change (dLf a).fst*Dx b+Dx a*(dLf b).fst=_
 rw[dLg,dLg]
theorem dJE(g:(Polynomial K)):Dx (atX g)=atX g.derivative:=by
 change (dLf (incl (a7X g))).snd=_
 rw[dLh]
 change incl (a7X g).derivative=incl (a7X g.derivative)
 rw[a7X,Polynomial.derivative_map,a7X]
theorem dJI(a:FX)(n:ℕ):Dx (a^n)=(n:FX)*a^(n-1)*Dx a:=by
 cases n with
 | zero=>
  change (dLf (a^0)).snd=_
  simp
 | succ n=>
  induction n with
  | zero=>simp
  | succ n ih=>
   rw[pow_succ a (n+1),dJH,ih]
   push_cast
   simp only[pow_succ a n]
   ring
open MvPolynomial
end
end dJT
end
section
namespace dJR
noncomputable section
open dJQ
open scoped Polynomial TensorProduct
variable{F A:Type} [Field F][CommRing A][Algebra F A]
private def dJ6{ι:Type}(a:A)(w:ι→ A)(d:ℕ):
  Submodule F A:=
 Submodule.span F (Set.range fun ij:Fin d×ι=>a^(ij.1:ℕ)*w ij.2)
private instance {ι:Type} [Finite ι](a:A)(w:ι→ A)(d:ℕ):
  Module.Finite F (dJ6 (F:=F) a w d):=
 Module.Finite.span_of_finite F (Set.finite_range _)
private theorem dKx{ι:Type}(a:A)(w:ι→ A)
  {d:ℕ}(i:ι)(p:(Polynomial F))(hp:p.degree<d):
  Polynomial.aeval a p*w i∈dJ6 (F:=F) a w d:=by
 let L:Polynomial.degreeLT F d →ₗ[F] A:=
  (LinearMap.mulRight F (w i)).comp
   ((Polynomial.aeval a).toLinearMap.comp (Polynomial.degreeLT F d).subtype)
 let x:Polynomial.degreeLT F d:=⟨p,Polynomial.mem_degreeLT.mpr hp⟩
 change L x∈dJ6 (F:=F) a w d
 rw[←(Polynomial.degreeLT.basis F d).sum_repr x,map_sum]
 apply Submodule.sum_mem
 intro j _
 rw[map_smul]
 apply Submodule.smul_mem
 apply Submodule.subset_span
 refine⟨⟨j,i⟩, ?_⟩
 simp[L]
private theorem dLe{ι:Type}(a:A)(w:ι→ A)
  (W:Submodule F A)(hW:W=Submodule.span F (Set.range w))(k:ℕ):
  dLd a W k≤dJ6 a w (k+1):=by
 have hbase (d:ℕ) (hd:0<d):W≤dJ6 a w d:=by
  rw[hW]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  apply Submodule.subset_span
  exact⟨⟨⟨0,hd⟩,i⟩,by simp⟩
 induction k with
 | zero=>exact hbase 1 (by decide)
 | succ k ih=>
  change W⊔(dLd a W k).map (LinearMap.mulLeft F a)≤dJ6 a w (k+1+1)
  refine sup_le (hbase _ (by omega)) ((Submodule.map_mono ih).trans ?_)
  apply Submodule.map_le_iff_le_comap.mpr
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨j,i⟩,rfl⟩
  change a*(a^(j:ℕ)*w i)∈dJ6 (F:=F) a w (k+1+1)
  rw[←mul_assoc, ←pow_succ']
  apply Submodule.subset_span
  exact⟨⟨j.succ,i⟩,rfl⟩
private theorem dKK(a:A)(W:Submodule F A)
  {m r:ℕ}(w:Fin m→ A)(v:Fin r→ A)
  (hW:W=Submodule.span F (Set.range w))
  (b:(Polynomial F))(hb:b≠0)(q:Fin m→Fin r→(Polynomial F))
  (hrel:∀i,Polynomial.aeval a b*w i= ∑j,Polynomial.aeval a (q i j)*v j):
  ∃C:ℕ, ∀k:ℕ,Module.finrank F (dLd a W k)≤C+k*r:=by
 classical
 let D:=Finset.univ.sup (fun ij:Fin m×Fin r=>(q ij.1 ij.2).natDegree)
 have hD (i:Fin m) (j:Fin r):(q i j).natDegree≤D:=
  Finset.le_sup (s:=Finset.univ) (f:=fun ij:Fin m×Fin r=>(q ij.1 ij.2).natDegree)
   (Finset.mem_univ (i,j))
 refine⟨(b.natDegree+1)*m+(D+1)*r,fun k=> ?_⟩
 let U:=dJ6 (F:=F) a w (b.natDegree+1)
 let V:=dJ6 (F:=F) a v (k+D+1)
 have hUV:dJ6 a w (k+1)≤U⊔V:=by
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
   ((show V≤U⊔V from le_sup_right) (V.sum_mem fun j _=>dKx a v j _ (hquot j)))
   ((show U≤U⊔V from le_sup_left) (dKx a w i _ hrem))
 have bound (d e:ℕ) (u:Fin e→ A):
   Module.finrank F (dJ6 (F:=F) a u d)≤d*e:=by
  let gen:Fin d×Fin e→ A:=fun ij=>a^(ij.1:ℕ)*u ij.2
  change (Set.range gen).finrank F≤d*e
  have hc:Fintype.card (Fin d×Fin e)=d*e:=by simp[Fintype.card_prod]
  exact hc ▸ finrank_range_le_card (R:=F) gen
 have h:=(Submodule.finrank_mono ((dLe a w W hW k).trans hUV)).trans
  ((Submodule.finrank_add_le_finrank_add_finrank U V).trans (Nat.add_le_add (bound _ _ w) (bound _ _ v)))
 simpa only[Nat.add_mul,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using h
theorem dKJ(a:A)(W:Submodule F A)[Module.Finite F W]
  (E:Type)[Field E][Algebra (Polynomial F) E][IsFractionRing (Polynomial F) E]
  (hfinite:letI:Algebra (Polynomial F) A:=dLc a;Module.Finite E (E ⊗[(Polynomial F)] A)):
  letI:Algebra (Polynomial F) A:=dLc a
  ∃C:ℕ, ∀k:ℕ,Module.finrank F (dLd a W k) ≤
   C+k*Module.finrank E (E ⊗[(Polynomial F)] A):=by
 classical
 let:Algebra (Polynomial F) A:=dLc a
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
 refine dKK a W w v hW b hb (fun i j=>e.val*g (i,j)) ?_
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
end dJR
end
section
namespace dJT
noncomputable section
open K1 a6C MvPolynomial
open scoped Polynomial BigOperators
local notation "Y" => MvPolynomial.X (R := FX) (none : Option (Fin 2))
local notation "Pdy" => pderiv (R := FX) (none : Option (Fin 2))
abbrev dKp(S:(Polynomial K)) (n:ℕ):FX:=
 atX (((Polynomial.derivative (R:=K))^[n]) S)
end
end dJT
end
namespace dJS
noncomputable section
section
open K1 a6C dHt dJT MvPolynomial
open scoped Polynomial
variable{n:ℕ}
abbrev dKQ(t:Fin n→ L) (S:(Polynomial K)):SourceRing n →+* FX:=
 MvPolynomial.eval (dKR t S)
abbrev ordinate:SourceRing n:=MvPolynomial.X none
abbrev separant(P:SourceRing n):SourceRing n:=pderiv none P
private theorem dJF(a:L):Dx (algebraMap L FX a)=0:=by
 let:CharP FX p:=charP_of_injective_ringHom dLt.injective p
 obtain⟨b,rfl⟩:=IsAlgClosed.exists_pow_nat_eq a (n:=p) (by decide)
 rw[map_pow,dJI,CharP.cast_eq_zero FX p,zero_mul,zero_mul]
def bdb:SourceRing n →+ SourceRing n:=
 AddMonoidAlgebra.coeffAddEquiv.symm.toAddMonoidHom.comp
  ((Finsupp.mapRange.addMonoidHom Dx).comp AddMonoidAlgebra.coeffAddEquiv.toAddMonoidHom)
theorem dKe(P:SourceRing n)(m:Option (Fin n) →₀ ℕ):
  (bdb P).coeff m=Dx (P.coeff m):=rfl
private theorem dK6(a:FX):bdb (C a:SourceRing n)=C (Dx a):=by
 classical
 ext m
 by_cases h:(0:Option (Fin n) →₀ ℕ)=m<;>simp[dKe,coeff_C,h]
private theorem dK8(Q:SourceRing n)(i:Option (Fin n)):
  bdb (Q*MvPolynomial.X i)=bdb Q*MvPolynomial.X i:=by
 classical
 ext m
 simp only[dKe,coeff_mul_X']
 split<;>simp
private theorem dJG(t:Fin n→ L)(S:(Polynomial K))(P:SourceRing n):
  Dx (dKQ t S P)=dKQ t S (bdb P) +
   atX S.derivative*dKQ t S (separant P):=by
 classical
 let ev:=dKQ t S
 change Dx (ev P)=ev (bdb P)+atX S.derivative*ev (pderiv none P)
 induction P using MvPolynomial.induction_on with
 | C a=>simp[ev,dK6]
 | add P Q hP hQ=>
  simp only[map_add,hP,hQ,mul_add]
  ring
 | mul_X P i hP=>
  have hi:Dx (dKR t S i) =
    atX S.derivative*ev (pderiv none (MvPolynomial.X i)):=by
   cases i with
   | none=>simp[dKR,ev,dJE]
   | some j=>simp[dKR,ev,pderiv_X,dJF]
  simp only[map_mul,dJH,hP,dK8,pderiv_mul,map_add]
  rw[show ev (MvPolynomial.X i)=dKR t S i by simp[ev],hi]
  ring
def tangent(f P:SourceRing n):SourceRing n:=
 separant f*bdb P-bdb f*separant P
def asp(f:SourceRing n):ℕ→ SourceRing n
 | 0=> -bdb f
 | i+1=>separant f*tangent f (asp f i) -
   C ((2*i+1:ℕ):FX)*tangent f (separant f)*asp f i
private theorem dKz(f P:SourceRing n)(t:Fin n→ L)(S:(Polynomial K))
  (hf:dKQ t S f=0):
  dKQ t S (tangent f P)=dKQ t S (separant f)*Dx (dKQ t S P):=by
 have h:=dJG t S f
 rw[hf,map_zero] at h
 rw[dJG,tangent,map_sub,map_mul,map_mul]
 linear_combination -dKQ t S (separant P)*(Eq.symm h)
private theorem dKd(m:ℕ)(a v:FX):
  a*(a*Dx (a^m*v))-(m:FX)*(a*Dx a)*(a^m*v) =
   a^(m+2)*Dx v:=by
 cases m with
 | zero=>simp[pow_two,mul_assoc]
 | succ m=>
  rw[dJH,dJI,Nat.succ_sub_one,pow_add a (m+1) 2,pow_succ' a m]
  ring
theorem dKv(f:SourceRing n)(t:Fin n→ L)(S:(Polynomial K))
  (hf:dKQ t S f=0)(i:ℕ):
  dKQ t S (asp f i)=dKQ t S (separant f)^(2*i+1)*dKp S (i+1):=by
 induction i with
 | zero=>
  have h:=dJG t S f
  rw[hf,map_zero] at h
  simp only[asp,map_neg,Nat.mul_zero,Nat.zero_add,pow_one]
  change -dKQ t S (bdb f)=dKQ t S (separant f)*atX S.derivative
  linear_combination -(Eq.symm h)
 | succ i ih=>
  rw[asp,map_sub,map_mul,map_mul,map_mul,eval_C,dKz _ _ _ _ hf,
   dKz _ _ _ _ hf,ih,dKd,
   show 2*(i+1)+1=2*i+1+2 by omega,dJE]
  congr 1
  exact congrArg atX (Function.iterate_succ_apply' _ _ _).symm
end
section
open K1 a6C dHt MvPolynomial
open scoped Polynomial BigOperators
variable{n:ℕ}
private abbrev incl:=algebraMap (Polynomial L) FX
abbrev center:FX:=incl Polynomial.X
private def dJ3(n:ℕ):Polynomial (dJX n) →+* MvPolynomial (Fin n) FX:=
 Polynomial.eval₂RingHom (MvPolynomial.map (algebraMap L FX)) (C center)
abbrev flatten(f:dJL n):SourceRing n:=
 (optionEquivLeft FX (Fin n)).symm (f.map (dJ3 n))
private theorem dKu(t:Fin n→ L):
  (MvPolynomial.eval (fun j=>algebraMap L FX (t j))).comp (dJ3 n) =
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
theorem dKw(t:Fin n→ L)(S:(Polynomial K))(f:dJL n):
  dKQ t S (flatten f)=incl ((specialize f t).eval (a7X S)):=by
 change MvPolynomial.eval (dKR t S) (flatten f)=_
 rw[show dKR t S=fun i=>i.elim (atX S) (fun j=>algebraMap L FX (t j)) by
  funext i
  cases i<;>rfl]
 rw[optionEquivLeft_elim_eval,AlgEquiv.apply_symm_apply,Polynomial.eval_map,
  Polynomial.eval₂_map,dKu,specialize,Polynomial.eval_map,Polynomial.hom_eval₂]
 rfl
theorem dKy(t:Fin n→ L)(S:(Polynomial K))(f:dJL n):
  dKQ t S (separant (flatten f)) =
   incl ((specialize f t).derivative.eval (a7X S)):=by
 have h:separant (flatten f)=flatten f.derivative:=by
  apply(optionEquivLeft FX (Fin n)).injective
  rw[optionEquivLeft_pderiv_none,AlgEquiv.apply_symm_apply,AlgEquiv.apply_symm_apply,
   Polynomial.derivative_map]
 rw[h,dKw,specialize,specialize,Polynomial.derivative_map]
abbrev box(n a b:ℕ):=restrictBidegree (Fin n) FX a b
private theorem dJ4(P:Polynomial (dJX n))
  (hP:∀j,(P.coeff j).totalDegree≤1):(dJ3 n P).totalDegree≤1:=by
 change (P.eval₂ (MvPolynomial.map (algebraMap L FX)) (C center)).totalDegree≤1
 rw[Polynomial.eval₂_eq_sum_range]
 refine(totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _=> ?_)
 refine(totalDegree_mul _ _).trans ?_
 rw[←map_pow (C:FX →+* MvPolynomial (Fin n) FX),totalDegree_C,add_zero]
 refine le_trans ?_ (hP j)
 exact Finset.sup_mono (support_map_subset (algebraMap L FX) (P.coeff j))
theorem dKD{f:dJL n}{g:ℕ}(hf:dJK f g):
  flatten f∈box n g 1:=by
 rw[mem_restrictBidegree]
 intro m hm
 have hc:m.some∈((f.map (dJ3 n)).coeff (m none)).support:=by
  rw[MvPolynomial.mem_support_iff] at hm ⊢
  have h:=optionEquivLeft_coeff_coeff FX (flatten f) (m none) m.some
  simp only[AlgEquiv.apply_symm_apply,Finsupp.optionElim_some] at h
  exact h.trans_ne hm
 have hc':(f.map (dJ3 n)).coeff (m none)≠0:=by
  intro h
  simp[h] at hc
 refine⟨(Polynomial.le_natDegree_of_ne_zero hc').trans (Polynomial.natDegree_map_le.trans hf.1),
  (le_totalDegree hc).trans ?_⟩
 rw[Polynomial.coeff_map]
 exact dJ4 _ (hf.2 (m none))
private theorem dK7{P:SourceRing n}{a b:ℕ}
  (hP:P∈box n a b):bdb P∈box n a b:=by
 rw[mem_restrictBidegree] at hP ⊢
 intro m hm
 apply hP m
 contrapose! hm
 rw[notMem_support_iff] at hm ⊢
 rw[dKe,hm,map_zero]
theorem dLx{P:SourceRing n}{a b:ℕ}
  (hP:P∈box n a b):separant P∈box n (a-1) b:=by
 rw[mem_restrictBidegree_iff_weightedTotalDegree_le] at hP ⊢
 exact⟨(weightedTotalDegree_pderiv_le_sub _ _ _).trans (Nat.sub_le_sub_right hP.1 1),
  (weightedTotalDegree_pderiv_le _ _ _).trans hP.2⟩
private theorem dLI{f P:SourceRing n}{g b a c:ℕ}
  (hf:f∈box n g b)(hP:P∈box n a c)(hg:0<g):
  tangent f P∈box n (a+(g-1)) (c+b):=by
 have h1:=mul_mem_restrictBidegree (dLx hf) (dK7 hP)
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
   · have h2:=mul_mem_restrictBidegree (dK7 hf) (dLx hP)
     rwa[show g+(a-1)=a+(g-1) by omega,Nat.add_comm b c] at h2
theorem dKc{f:SourceRing n}{g b:ℕ}(hg:0<g)
  (hf:f∈box n g b)(i:ℕ):
  asp f i∈box n (1+(2*i+1)*(g-1)) ((2*i+1)*b):=by
 induction i with
 | zero=>
  have h:=(box _ _ _).neg_mem (dK7 hf)
  simpa only[asp,Nat.mul_zero,Nat.zero_add,Nat.one_mul,show 1+(g-1)=g by omega]
   using h
 | succ i ih=>
  have ha:=dLx hf
  have h1:=mul_mem_restrictBidegree ha (dLI hf ih hg)
  have h2:=mul_mem_restrictBidegree (dLI hf ha hg) ih
  have h2':=(box _ _ _).smul_mem (((2*i+1:ℕ):FX)) h2
  rw[asp]
  apply(box _ _ _).sub_mem
  · convert h1 using 2<;>ring
  · rw[mul_assoc, ←MvPolynomial.smul_eq_C_mul]
    convert h2' using 2<;>ring
theorem dJ7{P:SourceRing n}{a b:ℕ}(hP:P∈box n a b)(i:ℕ):
  P^i∈box n (i*a) (i*b):=by
 induction i with
 | zero=>
  simp only[pow_zero,Nat.zero_mul,mem_restrictBidegree]
  simp[support_one]
 | succ i ih=>
  simpa only[pow_succ,Nat.succ_mul] using mul_mem_restrictBidegree ih hP
theorem dK0:ordinate (n:=n)∈box n 1 0:=by
 classical
 rw[mem_restrictBidegree,MvPolynomial.support_X]
 intro m hm
 rw[Finset.mem_singleton] at hm
 subst m
 simp
end
end
end dJS
section
namespace dJR
open dHt dHu dJQ
open scoped Polynomial
theorem proof:dJQ.c2:=by
 intro n H B _ hH W hW
 let:Algebra (Polynomial (dJ1 n)) (dJJ B):=dLc (dKF B)
 let:Algebra (Polynomial (dJ1 n)) (dHM n):=dIR n
 let:=dKW n
 let:=hH.finite
 let:=hW
 let f:=(dLr B).toLinearMap
 have hf:Function.Surjective f:=dLs B
 have hfinite:Module.Finite (dHM n) (dJU B):=Module.Finite.of_surjective f hf
 have hlen:Module.finrank (dHM n) (dJU B)≤H:=
  (LinearMap.finrank_le_finrank_of_surjective hf).trans hH.length
 obtain⟨C,hC⟩:=dKJ (dKF B) W (dHM n) hfinite
 exact⟨C,fun k=>(hC k).trans (Nat.add_le_add_left (Nat.mul_le_mul_left k hlen) C)⟩
end dJR
end
section
namespace dJO
noncomputable section
open K1 a6C dHs Polynomial
def dLj(I:Ideal dJB):Ideal dHH:=I.comap dLk
def dLu(I:Ideal dJB):Ideal Seeds:=(dLj I).comap dLl
def dKl:L →+* FX:=
 (algebraMap (Polynomial L) FX).comp (Polynomial.C:L →+* (Polynomial L))
def dJD(P:Ideal Seeds):Prop:=
 ∃C:MvPolynomial (Fin 2) L,Irreducible C ∧
  P=Ideal.span {MvPolynomial.map dKl C}
def dJZ(I:Ideal dJB):Prop:=
 I.IsPrime∧ringKrullDim (CoordinateRing I)=1 ∧
 Module.Finite SeedField (dJM I) ∧
 0<Module.finrank SeedField (dJM I)
def dLv(I:Ideal dJB):ℕ:=Module.finrank SeedField (dJM I)
def dLM(I:Ideal dJB):ℕ:=Module.finrank SeedField (dJN I)
end
end dJO
end
end
end
end
