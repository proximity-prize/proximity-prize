-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart030
import ProximityPrize.SubmissionLower.LegacyPart114
import Mathlib.RingTheory.Valuation.LocalSubring
import ArkLib.Data.Finset.PairwiseIntersection
import Mathlib.Algebra.AffineMonoid.Basic
import Mathlib.Algebra.Order.Monoid.Prod
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.BoxIntegral.UnitPartition
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.Convex.Visible
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Finsupp.Interval
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Data.Sym.NatCard
import Mathlib.LinearAlgebra.TensorProduct.Free
import Mathlib.RingTheory.Finiteness.Descent
import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.RingTheory.Ideal.IsPrincipalPowQuotient
import Mathlib.RingTheory.KrullDimension.LocalRing
import Mathlib.RingTheory.RingHom.Unramified
import Mathlib.RingTheory.Spectrum.Prime.Homeomorph
import Mathlib.Topology.Algebra.MvPolynomial
import ArkLib.ToMathlib.LinearAlgebra.FiniteDimensional
set_option linter.all false
set_option Elab.async false

namespace FastLocInstances
noncomputable section
instance (priority := 2000) fastLocCommSemiring {R : Type*} [CommRing R] (M : Submonoid R) :
    CommSemiring (Localization M) := (inferInstance : CommRing (Localization M)).toCommSemiring
instance (priority := 2000) fastLocRing {R : Type*} [CommRing R] (M : Submonoid R) :
    Ring (Localization M) := (inferInstance : CommRing (Localization M)).toRing
instance (priority := 2000) fastLocSemiring {R : Type*} [CommRing R] (M : Submonoid R) :
    Semiring (Localization M) := (inferInstance : CommRing (Localization M)).toCommSemiring.toSemiring
instance (priority := 2000) fastLocAddCommGroup {R : Type*} [CommRing R] (M : Submonoid R) :
    AddCommGroup (Localization M) := (inferInstance : CommRing (Localization M)).toAddCommGroup
instance (priority := 2000) fastLocAddGroup {R : Type*} [CommRing R] (M : Submonoid R) :
    AddGroup (Localization M) := (inferInstance : CommRing (Localization M)).toAddCommGroup.toAddGroup
instance (priority := 2000) fastLocAddCommMonoid {R : Type*} [CommRing R] (M : Submonoid R) :
    AddCommMonoid (Localization M) := (inferInstance : CommRing (Localization M)).toAddCommGroup.toAddCommMonoid
instance (priority := 2000) fastLocAdd {R : Type*} [CommRing R] (M : Submonoid R) :
    Add (Localization M) := (inferInstance : CommRing (Localization M)).toAdd
instance (priority := 2000) fastLocMul {R : Type*} [CommRing R] (M : Submonoid R) :
    Mul (Localization M) := (inferInstance : CommRing (Localization M)).toMul
instance (priority := 2000) fastLocSub {R : Type*} [CommRing R] (M : Submonoid R) :
    Sub (Localization M) := (inferInstance : CommRing (Localization M)).toSub
instance (priority := 2000) fastLocNeg {R : Type*} [CommRing R] (M : Submonoid R) :
    Neg (Localization M) := (inferInstance : CommRing (Localization M)).toNeg
instance (priority := 2100) fastFracCommRing (R : Type*) [CommRing R] :
    CommRing (FractionRing R) := inferInstance
instance (priority := 2100) fastFracCommSemiring (R : Type*) [CommRing R] :
    CommSemiring (FractionRing R) := (inferInstance : CommRing (FractionRing R)).toCommSemiring
instance (priority := 2100) fastFracRing (R : Type*) [CommRing R] :
    Ring (FractionRing R) := (inferInstance : CommRing (FractionRing R)).toRing
instance (priority := 2100) fastFracSemiring (R : Type*) [CommRing R] :
    Semiring (FractionRing R) := (inferInstance : CommRing (FractionRing R)).toCommSemiring.toSemiring
instance (priority := 2100) fastFracAddCommGroup (R : Type*) [CommRing R] :
    AddCommGroup (FractionRing R) := (inferInstance : CommRing (FractionRing R)).toAddCommGroup
instance (priority := 2100) fastFracAddGroup (R : Type*) [CommRing R] :
    AddGroup (FractionRing R) := (inferInstance : CommRing (FractionRing R)).toAddCommGroup.toAddGroup
instance (priority := 2100) fastFracAddCommMonoid (R : Type*) [CommRing R] :
    AddCommMonoid (FractionRing R) := (inferInstance : CommRing (FractionRing R)).toAddCommGroup.toAddCommMonoid
instance (priority := 2100) fastFracAdd (R : Type*) [CommRing R] :
    Add (FractionRing R) := (inferInstance : CommRing (FractionRing R)).toAdd
instance (priority := 2100) fastFracMul (R : Type*) [CommRing R] :
    Mul (FractionRing R) := (inferInstance : CommRing (FractionRing R)).toMul
end
end FastLocInstances
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit true
section
namespace K1_14_2_4
noncomputable section
open K1 K1_14 Polynomial
open scoped BigOperators
abbrev ParameterRing (n : ℕ) := MvPolynomial (Fin n) L
abbrev FamilyEquation (n : ℕ) := Polynomial (Polynomial (ParameterRing n))
abbrev SourceRing (n : ℕ) := MvPolynomial (Option (Fin n)) FX
def specialize {n : ℕ} (f : FamilyEquation n) (t : Fin n → L) :
    Polynomial (Polynomial L) :=
  f.map (Polynomial.mapRingHom (MvPolynomial.eval t))
def FamilyDegree {n : ℕ} (f : FamilyEquation n) (g : ℕ) : Prop :=
  f.natDegree ≤ g ∧ ∀ i j, ((f.coeff i).coeff j).totalDegree ≤ 1
def markedPoint {n : ℕ} (t : Fin n → L) (S : (Polynomial K)) : Option (Fin n) → FX
  | none => atX S
  | some j => algebraMap L FX (t j)
def taylorPower (d : ℕ) : ℕ := 2 * d - 1
def ordinateBound (d g : ℕ) : ℕ := 1 + taylorPower d * (g - 1)
abbrev SliceField (n : ℕ) := FractionRing (SourceRing n)
abbrev SliceAmbient (n : ℕ) := MvPolynomial (Option (Fin n)) (SliceField n)
def sliceVariable {n : ℕ} (i : Option (Fin n)) : SliceField n :=
  algebraMap (SourceRing n) (SliceField n) (MvPolynomial.X i)
def parameterCut (n : ℕ) : SliceAmbient n :=
  (∑ j : Fin n, MvPolynomial.C (sliceVariable (some j)) * MvPolynomial.X (some j)) -
    MvPolynomial.C (sliceVariable (n := n) none)
def ordinateCut (n : ℕ) : SliceAmbient n :=
  MvPolynomial.X none - MvPolynomial.C (sliceVariable (n := n) none)
abbrev SectionRing {n : ℕ} (J : Ideal (SourceRing n)) (q : SliceAmbient n) :=
  SliceAmbient n ⧸
    (J.map (MvPolynomial.map (algebraMap FX (SliceField n))) ⊔ Ideal.span {q})
structure SliceBounds {n : ℕ} (J : Ideal (SourceRing n)) (Dparam Dy : ℕ) : Prop where
  parameter_finite : Module.Finite (SliceField n) (SectionRing J (parameterCut n))
  parameter_length : Module.finrank (SliceField n) (SectionRing J (parameterCut n)) ≤ Dparam
  ordinate_finite : Module.Finite (SliceField n) (SectionRing J (ordinateCut n))
  ordinate_length : Module.finrank (SliceField n) (SectionRing J (ordinateCut n)) ≤ Dy
structure RegularChart (U : Finset K) (s : K → (Polynomial K)) (g H n : ℕ) where
  equation : FamilyEquation n
  equation_degree : FamilyDegree equation g
  parameter : K → Fin n → L
  source : Ideal (SourceRing n)
  source_prime : source.IsPrime
  source_dim : (MvPolynomial.affineHilbertPolynomial source).natDegree ≤ 1
  slices : SliceBounds source (g * H) H
  lies_on : ∀ γ ∈ U, markedPoint (parameter γ) (s γ) ∈ MvPolynomial.zeroLocus FX source
  root : ∀ γ ∈ U, (specialize equation (parameter γ)).eval (liftPoly (s γ)) = 0
  simple : ∀ γ ∈ U, (specialize equation (parameter γ)).derivative.eval (liftPoly (s γ)) ≠ 0
structure TaylorForms (n a b : ℕ) where
  denominator : SourceRing n
  numerator : K → SourceRing n
  denominator_bound : denominator ∈ MvPolynomial.restrictBidegree (Fin n) FX a b
  numerator_bound : ∀ x, numerator x ∈ MvPolynomial.restrictBidegree (Fin n) FX a b
def TaylorForms.Recovers {n a b : ℕ} (C : TaylorForms n a b)
    (t : Fin n → L) (S : (Polynomial K)) : Prop :=
  let ev := MvPolynomial.aeval (markedPoint t S)
  ev C.denominator ≠ 0 ∧
    ∀ x, ev (C.numerator x) = ev C.denominator * seedEmbedding (S.eval x)
abbrev LinearRing (n a b : ℕ) :=
  MvPolynomial (MvPolynomial.bidegreeExponents (Fin n) a b) FX
def linearIdeal {n : ℕ} (a b : ℕ) (J : Ideal (SourceRing n)) :
    Ideal (LinearRing n a b) :=
  J.comap (MvPolynomial.bidegreeMap (Fin n) FX a b)
end
end K1_14_2_4
end
section
namespace K1_14_2_4_1
noncomputable section
open K1 K1_14 K1_14_2 K1_14_2_4
open scoped Polynomial BigOperators
abbrev ConstantSeeds := MvPolynomial (Fin 2) L
abbrev constantIdeal (C₀ : ConstantSeeds) : Ideal ConstantSeeds := Ideal.span {C₀}
instance (C₀ : ConstantSeeds) [h : Fact (Irreducible C₀)] : (constantIdeal C₀).IsPrime :=
  (Ideal.span_singleton_prime h.out.ne_zero).mpr
    (UniqueFactorizationMonoid.irreducible_iff_prime.mp h.out)
abbrev ConstantSeedRing (C₀ : ConstantSeeds) := ConstantSeeds ⧸ constantIdeal C₀
abbrev ConstantSeedField (C₀ : ConstantSeeds) := FractionRing (ConstantSeedRing C₀)
abbrev ConstantSeedX (C₀ : ConstantSeeds) := FractionRing (Polynomial (ConstantSeedField C₀))
def constToSeed (C₀ : ConstantSeeds) : L →+* ConstantSeedField C₀ :=
  (algebraMap (ConstantSeedRing C₀) (ConstantSeedField C₀)).comp
    ((Ideal.Quotient.mk (constantIdeal C₀)).comp MvPolynomial.C)
def seedCoordinate (C₀ : ConstantSeeds) (i : Fin 2) : ConstantSeedField C₀ :=
  algebraMap (ConstantSeedRing C₀) (ConstantSeedField C₀)
    (Ideal.Quotient.mk (constantIdeal C₀) (MvPolynomial.X i))
def insertX (C₀ : ConstantSeeds) : (Polynomial (ConstantSeedField C₀)) →+* ConstantSeedX C₀ :=
  algebraMap _ _
def insertConstant (C₀ : ConstantSeeds) : ConstantSeedField C₀ →+* ConstantSeedX C₀ :=
  (insertX C₀).comp Polynomial.C
def extendX (C₀ : ConstantSeeds) [Fact (Irreducible C₀)] : FX →+* ConstantSeedX C₀ :=
  IsFractionRing.map (j := Polynomial.mapRingHom (constToSeed C₀))
    (Polynomial.map_injective (constToSeed C₀) (constToSeed C₀).injective)
def seedEquation (C₀ : ConstantSeeds) : Ideal Seeds :=
  Ideal.span {MvPolynomial.map ((algebraMap (Polynomial L) FX).comp (Polynomial.C : L →+* (Polynomial L))) C₀}
def genericRootMap (C₀ : ConstantSeeds) [Fact (Irreducible C₀)] :
    RootAmbient →+* (Polynomial (ConstantSeedX C₀)) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp (extendX C₀))
    ![Polynomial.C (insertConstant C₀ (seedCoordinate C₀ 0)),
      Polynomial.C (insertConstant C₀ (seedCoordinate C₀ 1)), Polynomial.X]
structure PrimitiveRoot (C₀ : ConstantSeeds) [Fact (Irreducible C₀)]
    (J : Ideal RootAmbient) (g : ℕ) where
  equation : (Polynomial ((Polynomial (ConstantSeedField C₀))))
  primitive : equation.IsPrimitive
  degree : equation.natDegree = g
  irreducible : Irreducible (equation.map (insertX C₀))
  contraction : J = (Ideal.span {equation.map (insertX C₀)}).comap (genericRootMap C₀)
structure CoefficientChart {C₀ : ConstantSeeds} [Fact (Irreducible C₀)]
    {J : Ideal RootAmbient} {g : ℕ} (R : PrimitiveRoot C₀ J g) (n : ℕ) where
  coordinate : Fin n → ConstantSeedField C₀
  scale : (ConstantSeedField C₀)ˣ
  equation : FamilyEquation n
  degree : FamilyDegree equation g
  generic_eq : equation.map
      (Polynomial.mapRingHom (MvPolynomial.eval₂Hom (constToSeed C₀) coordinate)) =
    Polynomial.C (Polynomial.C (scale : ConstantSeedField C₀)) * R.equation
  coordinates_are_coefficients : ∀ i, ∃ j k,
    coordinate i = ((Polynomial.C (Polynomial.C (scale : ConstantSeedField C₀)) *
      R.equation).coeff j).coeff k
  normalized : ∃ ℓ : Fin n → L, (∑ i, constToSeed C₀ (ℓ i) * coordinate i) = 1
abbrev ChartBaseRing (n : ℕ) := MvPolynomial (Fin 2 ⊕ Fin n) FX
abbrev ParameterGeometry (n : ℕ) := MvPolynomial (Fin n) FX
def parameterInclusion (n : ℕ) : ParameterGeometry n →+* ChartBaseRing n :=
  (MvPolynomial.rename Sum.inr).toRingHom
def chartBaseMap {C₀ : ConstantSeeds} [Fact (Irreducible C₀)] {J g n}
    {R : PrimitiveRoot C₀ J g} (A : CoefficientChart R n) :
    ChartBaseRing n →+* ConstantSeedX C₀ :=
  MvPolynomial.eval₂Hom (extendX C₀)
    (Sum.elim (insertConstant C₀ ∘ seedCoordinate C₀) (insertConstant C₀ ∘ A.coordinate))
def chartBase {C₀ : ConstantSeeds} [Fact (Irreducible C₀)] {J g n}
    {R : PrimitiveRoot C₀ J g} (A : CoefficientChart R n) : Ideal (ChartBaseRing n) :=
  RingHom.ker (chartBaseMap A)
def chartRootMap {C₀ : ConstantSeeds} [Fact (Irreducible C₀)] {J g n}
    {R : PrimitiveRoot C₀ J g} (A : CoefficientChart R n) :
    SourceRing n →+* (Polynomial (ConstantSeedX C₀)) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp (extendX C₀))
    (fun i => i.elim Polynomial.X (Polynomial.C ∘ insertConstant C₀ ∘ A.coordinate))
def chartSource {C₀ : ConstantSeeds} [Fact (Irreducible C₀)] {J g n}
    {R : PrimitiveRoot C₀ J g} (A : CoefficientChart R n) : Ideal (SourceRing n) :=
  (Ideal.span {R.equation.map (insertX C₀)}).comap (chartRootMap A)
def baseMark {n : ℕ} (z : K) (t : Fin n → L) : Fin 2 ⊕ Fin n → FX :=
  Sum.elim ![seedEmbedding z, (seedEmbedding z) ^ p] (fun i => algebraMap L FX (t i))
def baseCut (n : ℕ) : MvPolynomial (Fin 2 ⊕ Fin n) (SliceField n) :=
  (∑ i : Fin n, MvPolynomial.C (sliceVariable (some i)) * MvPolynomial.X (Sum.inr i)) -
    MvPolynomial.C (sliceVariable (n := n) none)
abbrev BaseSection {n : ℕ} (B : Ideal (ChartBaseRing n)) :=
  MvPolynomial (Fin 2 ⊕ Fin n) (SliceField n) ⧸
    (B.map (MvPolynomial.map (algebraMap FX (SliceField n))) ⊔ Ideal.span {baseCut n})
structure BaseHeight {n : ℕ} (B : Ideal (ChartBaseRing n)) (H : ℕ) : Prop where
  dimension : (MvPolynomial.affineHilbertPolynomial B).natDegree ≤ 1
  finite : Module.Finite (SliceField n) (BaseSection B)
  length : Module.finrank (SliceField n) (BaseSection B) ≤ H
end
end K1_14_2_4_1
end
end
