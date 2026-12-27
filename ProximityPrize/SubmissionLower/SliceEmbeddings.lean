-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.SliceParameterRing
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
open scoped Polynomial
def c1 : Prop :=
  ∀ (C₀ : ConstantSeeds) [Fact (Irreducible C₀)] (J : Ideal RootAmbient) (g : ℕ),
    J.IsPrime → J.comap rootSeeds = seedEquation C₀ →
    Module.Finite SeedField (RootSeedSection J) →
    Module.finrank SeedField (RootSeedSection J) = C₀.totalDegree * g → 0 < g →
    Nonempty (PrimitiveRoot C₀ J g)
def c2 : Prop :=
  ∀ (C₀ : ConstantSeeds) [Fact (Irreducible C₀)] (J : Ideal RootAmbient) (g : ℕ)
    (R : PrimitiveRoot C₀ J g) (T : Finset K) (z : K → K) (s : K → (Polynomial K)),
    (∀ γ ∈ T, OnRoot J (z γ) (s γ)) →
    ∃ (n : ℕ) (A : CoefficientChart R n) (t : K → Fin n → L),
      (∀ γ ∈ T, baseMark (z γ) (t γ) ∈ MvPolynomial.zeroLocus FX (chartBase (C₀ := C₀) A)) ∧
      (∀ γ ∈ T, markedPoint (t γ) (s γ) ∈ MvPolynomial.zeroLocus FX (chartSource (C₀ := C₀) A)) ∧
      (∀ γ ∈ T, (specialize A.equation (t γ)).eval (liftPoly (s γ)) = 0)
def c3 : Prop :=
  ∀ (C₀ : ConstantSeeds) [Fact (Irreducible C₀)] (J : Ideal RootAmbient) (g H n : ℕ)
    (R : PrimitiveRoot C₀ J g) (A : CoefficientChart R n),
    0 < g → Module.Finite SeedField (RootYSection J) →
    Module.finrank SeedField (RootYSection J) ≤ H → BaseHeight (chartBase (C₀ := C₀) A) H
def c4 : Prop :=
  ∀ (C₀ : ConstantSeeds) [Fact (Irreducible C₀)] (J : Ideal RootAmbient) (g H n : ℕ)
    (R : PrimitiveRoot C₀ J g) (A : CoefficientChart R n),
    BaseHeight (chartBase (C₀ := C₀) A) H → Module.Finite SeedField (RootYSection J) →
    Module.finrank SeedField (RootYSection J) ≤ H →
    (MvPolynomial.affineHilbertPolynomial (chartSource (C₀ := C₀) A)).natDegree ≤ 1 ∧
    SliceBounds (chartSource (C₀ := C₀) A) (g * H) H
def c5 : Prop :=
  ∀ (n H : ℕ) (B : Ideal (ChartBaseRing n)), B.IsPrime → BaseHeight B H →
    ∀ (q : ParameterGeometry n), parameterInclusion n q ∉ B →
    ∀ (V : Finset K) (pt : K → Fin 2 ⊕ Fin n → FX), Set.InjOn pt (V : Set K) →
      (∀ γ ∈ V, pt γ ∈ MvPolynomial.zeroLocus FX B ∧
        MvPolynomial.aeval (pt γ) (parameterInclusion n q) = 0) →
      V.card ≤ q.totalDegree * H
end
end K1_14_2_4_1
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace K1_14_2_4_1_4
noncomputable section
open K1 K1_14 K1_14_2 K1_14_2_4 K1_14_2_4_1
open scoped Polynomial
variable {C₀ : ConstantSeeds} [Fact (Irreducible C₀)] {J : Ideal RootAmbient} {g n : ℕ}
abbrev rootPolynomial (R : PrimitiveRoot C₀ J g) := R.equation.map (insertX C₀)
abbrev RootField (R : PrimitiveRoot C₀ J g) := AdjoinRoot (rootPolynomial (C₀ := C₀) R)
instance (R : PrimitiveRoot C₀ J g) : Fact (Irreducible (rootPolynomial (C₀ := C₀) R)) :=
  ⟨R.irreducible⟩
scoped instance seedXAlgebra (C₀ : ConstantSeeds) [Fact (Irreducible C₀)] :
    Algebra FX (ConstantSeedX C₀) := (extendX C₀).toAlgebra
abbrev BaseRing {R : PrimitiveRoot C₀ J g} (A : CoefficientChart R n) :=
  ChartBaseRing n ⧸ chartBase (C₀ := C₀) A
def baseEmbedding {R : PrimitiveRoot C₀ J g} (A : CoefficientChart R n) :
    BaseRing (C₀ := C₀) A →ₐ[FX] ConstantSeedX C₀ :=
  Ideal.kerLiftAlg {
    toRingHom := chartBaseMap (C₀ := C₀) A
    commutes' a := MvPolynomial.eval₂Hom_C _ _ a }
def originalEmbedding (R : PrimitiveRoot C₀ J g) :
    (RootAmbient ⧸ J) →ₐ[FX] RootField (C₀ := C₀) R :=
  Ideal.Quotient.liftₐ J
    { toRingHom := (AdjoinRoot.mk (rootPolynomial (C₀ := C₀) R)).comp (genericRootMap C₀)
      commutes' a := by
        change ((AdjoinRoot.mk (rootPolynomial (C₀ := C₀) R)).comp (genericRootMap C₀)) (MvPolynomial.C a) =
          algebraMap FX (RootField (C₀ := C₀) R) a
        rw [RingHom.comp_apply, genericRootMap, MvPolynomial.eval₂Hom_C,
          RingHom.comp_apply, AdjoinRoot.mk_C]
        exact DFunLike.congr_fun (AdjoinRoot.algebraMap_eq' FX (f := rootPolynomial (C₀ := C₀) R)).symm a }
    (fun f hf => by
      rw [R.contraction] at hf
      exact (Ideal.Quotient.eq_zero_iff_mem (I := Ideal.span {rootPolynomial (C₀ := C₀) R})).mpr hf)
def imageEmbedding {R : PrimitiveRoot C₀ J g} (A : CoefficientChart R n) :
    (SourceRing n ⧸ chartSource (C₀ := C₀) A) →ₐ[FX] RootField (C₀ := C₀) R :=
  Ideal.Quotient.liftₐ (chartSource (C₀ := C₀) A)
    { toRingHom := (AdjoinRoot.mk (rootPolynomial (C₀ := C₀) R)).comp (chartRootMap (C₀ := C₀) A)
      commutes' a := by
        change ((AdjoinRoot.mk (rootPolynomial (C₀ := C₀) R)).comp (chartRootMap (C₀ := C₀) A)) (MvPolynomial.C a) =
          algebraMap FX (RootField (C₀ := C₀) R) a
        rw [RingHom.comp_apply, chartRootMap, MvPolynomial.eval₂Hom_C,
          RingHom.comp_apply, AdjoinRoot.mk_C]
        exact DFunLike.congr_fun (AdjoinRoot.algebraMap_eq' FX (f := rootPolynomial (C₀ := C₀) R)).symm a }
    (fun _ hf => (Ideal.Quotient.eq_zero_iff_mem (I := Ideal.span {rootPolynomial (C₀ := C₀) R})).mpr hf)
open scoped TensorProduct
abbrev Other {ι : Type} (offset : ι) := {i : ι // i ≠ offset}
abbrev CutField (k ι : Type) [Field k] := FractionRing (MvPolynomial ι k)
def genericVariable {k ι : Type} [Field k] (i : ι) : CutField k ι :=
  algebraMap (MvPolynomial ι k) (CutField k ι) (MvPolynomial.X i)
def offsetMap {k ι A : Type} [Field k] [CommRing A] [Algebra k A]
    (offset : ι) (u : MvPolynomial (Other offset) A) :
    MvPolynomial ι k →+* MvPolynomial (Other offset) A := by
  classical
  exact MvPolynomial.eval₂Hom (MvPolynomial.C.comp (algebraMap k A))
    (fun i => if hi : i = offset then u else MvPolynomial.X ⟨i, hi⟩)
abbrev offsetAlgebra {k ι A : Type} [Field k] [CommRing A] [Algebra k A]
    (offset : ι) (u : MvPolynomial (Other offset) A) :
    Algebra (MvPolynomial ι k) (MvPolynomial (Other offset) A) :=
  (offsetMap (k := k) offset u).toAlgebra
abbrev GenericFibre (k : Type) [Field k] {ι A : Type} [CommRing A] [Algebra k A]
    (offset : ι) (u : MvPolynomial (Other offset) A) :=
  letI := offsetAlgebra (k := k) offset u
  CutField k ι ⊗[MvPolynomial ι k] MvPolynomial (Other offset) A
def cutAtOffset {k ι σ : Type} [Field k] (offset : ι)
    (u : MvPolynomial (Other offset) (MvPolynomial σ k)) :
    MvPolynomial σ (CutField k ι) :=
  MvPolynomial.eval₂Hom (MvPolynomial.map (algebraMap k (CutField k ι)))
      (fun i => MvPolynomial.C (genericVariable i.val)) u -
    MvPolynomial.C (genericVariable offset)
abbrev PresentedSection {k ι σ : Type} [Field k] (offset : ι)
    (I : Ideal (MvPolynomial σ k)) (u : MvPolynomial (Other offset) (MvPolynomial σ k)) :=
  MvPolynomial σ (CutField k ι) ⧸
    (I.map (MvPolynomial.map (algebraMap k (CutField k ι))) ⊔ Ideal.span {cutAtOffset offset u})
def parameterForm {n : ℕ} {A : Type} [CommRing A] (x : Fin n → A) :
    MvPolynomial (Other (none : Option (Fin n))) A :=
  ∑ i, MvPolynomial.X ⟨some i, Option.some_ne_none i⟩ * MvPolynomial.C (x i)
def LengthBound (F M : Type) [Field F] [AddCommGroup M] [Module F M] (d : ℕ) : Prop :=
  Module.Finite F M ∧ Module.finrank F M ≤ d
end
end K1_14_2_4_1_4
end
end
