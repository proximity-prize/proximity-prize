import ProximityPrize.SubmissionLower.LegacyPart030
import ProximityPrize.SubmissionLower.LegacyPart115
import ArkLib.Data.CodingTheory.HiddenDerivative.Parameters.FirstOrder.AgreementCounting
import ArkLib.Data.CodingTheory.ReedSolomon.MutualCorrelatedAgreement.Johnson.Agreement
import ArkLib.Data.Finset.PairwiseIntersection
import ArkLib.Data.Polynomial.ClassicalWronskian
import ArkLib.Data.Polynomial.ResultantSpecialization
import ArkLib.ToMathlib.LinearAlgebra.FiniteDimensional
import Mathlib.Algebra.AffineMonoid.Basic
import Mathlib.Algebra.Algebra.Subalgebra.Tower
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Order.Monoid.Prod
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Algebra.TrivSqZeroExt.Ideal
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
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.FieldTheory.PolynomialGaloisGroup
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.FieldTheory.RatFunc.Valuation
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.FieldTheory.SeparableDegree
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Matrix.Nonsingular
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.LinearAlgebra.TensorProduct.Free
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.NumberTheory.FunctionField
import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.AdicCompletion.RingHom
import Mathlib.RingTheory.Adjoin.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Conductor
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Ramification
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.DedekindDomain.PID
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Derivation.MapCoeffs
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.Discriminant
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.RingTheory.Finiteness.Descent
import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.FractionalIdeal.Operations
import Mathlib.RingTheory.HopkinsLevitzki
import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.Height
import Mathlib.RingTheory.Ideal.IsPrincipalPowQuotient
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.Ideal.Norm.RelNorm
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.IntegralClosure.GoingDown
import Mathlib.RingTheory.IntegralClosure.IntegralRestrict
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.RingTheory.KrullDimension.LocalRing
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.KrullDimension.Regular
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Instances
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.Localization.Module
import Mathlib.RingTheory.Localization.NormTrace
import Mathlib.RingTheory.Localization.NumDen
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.Noetherian.Defs
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.OrderOfVanishing.Noetherian
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Ideal
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.RamificationInertia.Basic
import Mathlib.RingTheory.Regular.Free
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.RingHom.Unramified
import Mathlib.RingTheory.RootsOfUnity.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.Spectrum.Maximal.Localization
import Mathlib.RingTheory.Spectrum.Prime.Homeomorph
import Mathlib.RingTheory.Trace.Basic
import Mathlib.RingTheory.Trace.Quotient
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import Mathlib.RingTheory.Valuation.Basic
import Mathlib.RingTheory.Valuation.Discrete.Basic
import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.MvPolynomial
import ArkLib.ToMathlib.RingTheory.MvPolynomial.StandardMonomials

set_option linter.all false
set_option Elab.async false

section UnitLegacyPart137
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
section Merged_Pack_K1_14_2_2Split
set_option autoImplicit true
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 8
set_option maxHeartbeats 1500000
namespace K1_14_2_2
noncomputable section
open K1 K1_14 K1_14_2 Polynomial
open scoped Classical
def c1 : Prop :=
  ∀ P s, P ≠ 0 → RowCaps P s → Nonempty (FixedPart P s)
end
end K1_14_2_2
end
end Merged_Pack_K1_14_2_2Split
section Merged_Pack_K1_14_2_2_4Split
set_option autoImplicit true
section
set_option backward.isDefEq.respectTransparency false
namespace K1_14_2_2_4
noncomputable section
open K1 K1_14 K1_14_2 K1_14_2_2 Polynomial
def seedDegree (H : Equation) : ℕ :=
  H.support.sup fun j => (H.coeff j).totalDegree
def residualShape (s : Shape) (x z : ℕ) : Shape :=
  ⟨s.m, s.B - z, min s.J (s.B - z), s.U - x⟩
def HighOn (H : Equation) (r : ℕ) (I : Ideal Ambient) : Prop :=
  ∃ f : Equation, Irreducible f ∧ 0 < f.natDegree ∧ f ^ r ∣ H ∧ toJet (C f) ∈ I
def highScale (r : ℕ) (k : Fin 4) : ℕ :=
  ![r, r, r ^ 2, r ^ 2] k
def highCap (x z : ℕ) (k : Fin 4) : ℕ :=
  ![z, x, 2 * x * z, x * x] k
def pairCap (s t : Shape) (k : Fin 4) : ℕ :=
  ![s.B * t.J + t.B * s.J - s.J * t.J, s.U * t.J + t.U * s.J,
    s.U * t.B + t.U * s.B, s.U * t.U] k
def localLength (P Q : Jet) (I : Ideal Ambient) (hp : I.IsPrime) : ℕ∞ :=
  letI : I.IsPrime := hp
  let R := Localization.AtPrime I
  letI : CommRing R := inferInstanceAs (CommRing (Localization.AtPrime I))
  let J : Ideal Ambient := Ideal.span {toJet P, toJet Q}
  let A : Ideal R := J.map (algebraMap Ambient R)
  Module.length R (R ⧸ (A : Submodule R R))
end
end K1_14_2_2_4
end
section
set_option maxHeartbeats 1000000
namespace K1_14_2_2_4
noncomputable section
open K1 K1_14 K1_14_2 K1_14_2_2 Polynomial
open scoped Classical BigOperators
def c3 : Prop :=
  ∀ (H : Equation) (P : Jet) (I : Ideal Ambient) (m r : ℕ),
    H ≠ 0 → seedDegree H < p → H.natDegree < p →
    Active I → 0 < r → r ≤ m → ¬ HighOn H r I →
    orderOn I (C H * P) m → orderOn I P (m + 1 - r)
def c4 : Prop :=
  ∀ (P Q : Jet) (I : Ideal Ambient) (hI : Active I) (n : ℕ),
    0 < n → orderOn I P n → orderOn I Q n →
    ((if dual I then n ^ 2 else n : ℕ) : ℕ∞) ≤ localLength P Q I hI.prime
def c5 : Prop :=
  ∀ (P Q : Jet) (s t : Shape) (S : Finset (Ideal Ambient)) (k : Fin 4) (d : ℕ),
    P ≠ 0 → Q ≠ 0 → IsRelPrime (toJet P) (toJet Q) →
    s.J ≤ s.B → t.J ≤ t.B → RowCaps P s → RowCaps Q t → 0 < d →
    (∀ I ∈ S, ∃ hI : Active I,
      sectionDegree I k ≠ 0 → (d : ℕ∞) ≤ localLength P Q I hI.prime) →
    d * mass S k ≤ pairCap s t k
theorem cancel_fixed {I : Ideal Ambient} (hp : I.IsPrime) (G : ODE) (P : Jet)
    (m : ℕ) (hG : ¬ fixedOn G I) (ho : orderOn I (fixedIncl G * P) m) :
    orderOn I P m := by
  obtain ⟨a, ha, h⟩ := ho
  refine ⟨a * toJet (fixedIncl G), fun hn => (hp.mem_or_mem hn).elim ha hG, ?_⟩
  simpa only [map_mul, mul_assoc] using h
end
end K1_14_2_2_4
end
end Merged_Pack_K1_14_2_2_4Split
section Merged_Fast049
set_option autoImplicit true
section
namespace K1_14_2_2_7
noncomputable section
open K1_14 K1_14_2 K1_14_2_2
open scoped Classical
def cutComponents (I : Ideal Ambient) (P : Jet) : Finset (Ideal Ambient) :=
  (I ⊔ Ideal.span {toJet P}).minimalPrimesFinset
def ConstantSeed (Q : Ideal Ambient) : Prop :=
  ∀ i : Fin 2, IsAlgebraic FX
    (Ideal.Quotient.mk Q (MvPolynomial.X (Fin.castLE (by decide : 2 ≤ 4) i)))
def movingComponents (I : Ideal Ambient) (P : Jet) : Finset (Ideal Ambient) :=
  (cutComponents I P).filter fun Q => ¬ ConstantSeed Q
def constantComponents (I : Ideal Ambient) (P : Jet) : Finset (Ideal Ambient) :=
  (cutComponents I P).filter ConstantSeed
end
end K1_14_2_2_7
end
end Merged_Fast049
end
end UnitLegacyPart137

section UnitLegacyPart138
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit true
section
namespace K1_14_2_2_2
noncomputable section
open K1 K1_14 K1_14_2 K1_14_2_2 K1_14_3_2
open scoped BigOperators
structure FiniteSections (I : Ideal Ambient) : Prop where
  seeds : Module.Finite SeedField (OverSeeds I)
  ordinate : Module.Finite SectionField (OverOrdinate I)
  mixed : Module.Finite SectionField (OverMixed I)
  jets : Module.Finite SeedField (OverJets I)
def ComponentsOn (P Q : Jet) (S : Finset (Ideal Ambient)) : Prop :=
  ∀ I ∈ S, I.IsPrime ∧ ringKrullDim (CoordinateRing I) = 2 ∧ toJet P ∈ I ∧ toJet Q ∈ I
def residualBudget (s t : Shape) : Fin 4 → ℕ :=
  ![s.B*t.J + t.B*s.J - s.J*t.J,
    s.U*t.J + t.U*s.J, s.U*t.B + t.U*s.B, s.U*t.U]
def ordinaryBudget (x y : ℕ) : Fin 4 → ℕ := ![y, x, 2*x*y, x*x]
end
end K1_14_2_2_2
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 8
set_option maxHeartbeats 1200000
namespace K1_14_2_2_2
noncomputable section
open K1 K1_14 K1_14_2 K1_14_2_2 K1_14_3_2 Polynomial
open scoped BigOperators Classical
theorem length_le_mass {S : Finset (Ideal Ambient)} {I : Ideal Ambient} (hI : I ∈ S)
    (k : Fin 4) : sectionDegree I k ≤ mass S k :=
  Finset.single_le_sum (f := fun J => sectionDegree J k) (fun _ _ => Nat.zero_le _) hI
private theorem eval_ordinate (z : K) (R : (Polynomial K)) (f : (Polynomial FX)) :
    jetMarkHom z R (ordinateIncl f) = f.eval (atX R) := by
  have hC : (jetMarkHom z R).comp MvPolynomial.C = RingHom.id FX :=
    RingHom.ext fun c => by simp [jetMarkHom]
  have hY : jetMarkHom z R (MvPolynomial.X 2) = atX R := by simp [jetMarkHom]
  change jetMarkHom z R (f.eval₂ MvPolynomial.C (MvPolynomial.X 2)) = f.eval (atX R)
  rw [Polynomial.hom_eval₂, hC, hY, Polynomial.eval₂_id]
theorem ordinate_eq {I : Ideal Ambient} (hI : I.IsPrime)
    (hn : ¬ Function.Injective ((Ideal.Quotient.mk I).comp ordinateIncl))
    {z z' : K} {R R' : (Polynomial K)} (h : OnJet I z R) (h' : OnJet I z' R') : atX R = atX R' := by
  let : I.IsPrime := hI
  let φ := (Ideal.Quotient.mk I).comp ordinateIncl
  let J := RingHom.ker φ
  have hJ : J.IsMaximal :=
    (RingHom.ker_isPrime φ).isMaximal_of_ne_bot
      (fun eq => hn ((RingHom.injective_iff_ker_eq_bot φ).mpr eq))
  have heval {w : K} {S : (Polynomial K)} (hS : OnJet I w S) :
      J ≤ RingHom.ker (evalRingHom (atX S)) := by
    intro f hf
    have hm : ordinateIncl f ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp (RingHom.mem_ker.mp hf)
    exact RingHom.mem_ker.mpr ((eval_ordinate w S f).symm.trans (RingHom.mem_ker.mp (hS hm)))
  have heq := hJ.eq_of_le (RingHom.ker_ne_top _) (heval h)
  have hlin : (Polynomial.X (R := FX) - Polynomial.C (atX R)) ∈ J := by
    rw [heq]
    apply RingHom.mem_ker.mpr
    simp
  have hv := RingHom.mem_ker.mp (heval h' hlin)
  simpa [sub_eq_zero, eq_comm] using hv
end
end K1_14_2_2_2
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 8
set_option maxHeartbeats 1200000
namespace K1_14_2_2_2
noncomputable section
open K1 K1_14 K1_14_2 K1_14_2_2 K1_14_3_2 Polynomial
open scoped BigOperators Classical
def c3 : Prop :=
  ∀ P Q : Jet, ProperPair P Q →
    ∃ S : Finset (Ideal Ambient), ComponentsOn P Q S ∧
      ∀ z R, jetAt P z R = 0 → jetAt Q z R = 0 → ∃ I ∈ S, OnJet I z R
def c4 : Prop :=
  ∀ P Q : Jet, ProperPair P Q → ∀ s t,
    s.J ≤ s.B → t.J ≤ t.B → RowCaps P s → RowCaps Q t →
    ∀ S, ComponentsOn P Q S →
      (∀ I ∈ S, FiniteSections I) ∧ Fits S (residualBudget s t)
def c6 : Prop :=
  ∀ I : Ideal Ambient, I.IsPrime → ringKrullDim (CoordinateRing I) = 2 →
    FiniteSections I → sectionDegree I 0 = 0 →
    ∃ C : K1_14_3.SeedCover, C.curve.totalDegree ≤ sectionDegree I 2 ∧
      C.points.card ≤ sectionDegree I 3 ∧ ∀ z R, OnJet I z R → C.Covers z
end
end K1_14_2_2_2
end
section
namespace K1_14_2_2_2_5
noncomputable section
open K1_14 K1_14_2 K1_14_2_2 Polynomial
open K1_14_3 (Slice)
abbrev SliceField : Slice → Type
  | .seed | .jets => SeedField
  | .ordinate | .mixed => SectionField
instance (s : Slice) : Field (SliceField s) := by
  cases s <;> infer_instance
abbrev Plane (F : Type) [Field F] := MvPolynomial (Fin 2) F
def lineElim (mixed : Bool) : SectionAmbient →ₐ[SectionField] Plane SectionField :=
  MvPolynomial.aeval
    ![MvPolynomial.C (sliceParameter 2) - MvPolynomial.C (sliceParameter 0) * MvPolynomial.X 0,
      MvPolynomial.X 0,
      MvPolynomial.C (sliceParameter 3) -
        MvPolynomial.C (if mixed then sliceParameter 1 else 0) * MvPolynomial.X 1,
      MvPolynomial.X 1]
def sliceEval : (s : Slice) → Ambient →+* Plane (SliceField s)
  | .seed => mapGenericSeed
  | .ordinate => (lineElim false).toRingHom.comp sectionBase
  | .mixed => (lineElim true).toRingHom.comp sectionBase
  | .jets => mapGenericJets
abbrev SliceQuotient (s : Slice) (I : Ideal Ambient) :=
  CoordinateRing (I.map (sliceEval s))
end
end K1_14_2_2_2_5
end
section
set_option autoImplicit false
namespace K1_14_2_2_2_4
noncomputable section
open K1 K1_14 K1_14_2 K1_14_2_2
open K1_14_3 (Slice)
def SliceField : Slice → Type
  | .seed | .jets => SeedField
  | .ordinate | .mixed => SectionField
instance (s : Slice) : Field (SliceField s) := by
  cases s <;> unfold SliceField <;> infer_instance
def coefficients (s : Slice) : FX →+* SliceField s :=
  match s with
  | .seed | .jets => algebraMap FX SeedField
  | .ordinate | .mixed => algebraMap FX SectionField
abbrev Plane (F : Type) [Field F] := MvPolynomial (Fin 2) F
def seedCoordinates (s : Slice) : Fin 2 → Plane (SliceField s) :=
  match s with
  | .seed => fun i => MvPolynomial.C (generic i)
  | .ordinate | .mixed =>
    ![MvPolynomial.C (sliceParameter 2) - MvPolynomial.C (sliceParameter 0) * MvPolynomial.X 0,
      MvPolynomial.X 0]
  | .jets => MvPolynomial.X
def ordinateCoordinate (s : Slice) : Plane (SliceField s) :=
  match s with
  | .seed => MvPolynomial.X 0
  | .ordinate => MvPolynomial.C (sliceParameter 3)
  | .mixed => MvPolynomial.C (sliceParameter 3) - MvPolynomial.C (sliceParameter 1) * MvPolynomial.X 1
  | .jets => MvPolynomial.C (generic 0)
def derivativeCoordinate (s : Slice) : Plane (SliceField s) :=
  match s with
  | .jets => MvPolynomial.C (generic 1)
  | .seed | .ordinate | .mixed => MvPolynomial.X 1
def coordinates (s : Slice) : Fin 4 → Plane (SliceField s) :=
  ![seedCoordinates s 0, seedCoordinates s 1, ordinateCoordinate s, derivativeCoordinate s]
def planeMap (s : Slice) : Ambient →+* Plane (SliceField s) :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp (coefficients s)) (coordinates s)
def rowMap (s : Slice) : Jet →+* Plane (SliceField s) := (planeMap s).comp toJet
def PrimeTransport (s : Slice) : Prop :=
  ∀ I : Ideal Ambient, I.IsPrime →
    I.map (planeMap s) = ⊤ ∨
      (I.map (planeMap s)).IsPrime ∧ (I.map (planeMap s)).comap (planeMap s) = I
structure PlaneProper {F : Type} [Field F] (P Q : Plane F) : Prop where
  left_ne : P ≠ 0
  right_ne : Q ≠ 0
  no_common : ∀ D : Plane F, Irreducible D → D ∣ P → ¬ D ∣ Q
def PlaneCaps (s : Slice) (d : Shape) (P : Plane (SliceField s)) : Prop :=
  match s with
  | .seed => P.totalDegree ≤ d.B ∧ P.degreeOf 1 ≤ d.J
  | .ordinate => P.degreeOf 0 ≤ d.U ∧ P.degreeOf 1 ≤ d.J
  | .mixed => P.degreeOf 0 ≤ d.U ∧ P.degreeOf 1 ≤ d.B
  | .jets => P.totalDegree ≤ d.U
abbrev PairQuotient {F : Type} [Field F] (P Q : Plane F) :=
  Plane F ⧸ Ideal.span ({P, Q} : Set (Plane F))
def ColengthAtMost {F : Type} [Field F] (P Q : Plane F) (n : ℕ) : Prop :=
  Module.Finite F (PairQuotient P Q) ∧ Module.finrank F (PairQuotient P Q) ≤ n
end
end K1_14_2_2_2_4
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 8
namespace K1_14_2_2_2_5
noncomputable section
open K1_14 K1_14_2 K1_14_2_2 K1_14_2_2_2 Polynomial
open K1_14_3 (Slice)
open scoped BigOperators
private def lineCut (mixed : Bool) : Ideal SectionAmbient :=
  Ideal.span {sectionSeedLine, (if mixed then sectionJetLine else
    MvPolynomial.X 2 - MvPolynomial.C (sliceParameter 3))}
private def freeIncl : Plane SectionField →ₐ[SectionField] SectionAmbient :=
  MvPolynomial.rename ![1, 3]
private theorem lineElim_surjective (mixed : Bool) : Function.Surjective (lineElim mixed) := by
  have h : (lineElim mixed).comp freeIncl = AlgHom.id _ _ := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [lineElim, freeIncl]
  intro q
  exact ⟨freeIncl q, DFunLike.congr_fun h q⟩
private theorem lineElim_ker (mixed : Bool) :
    RingHom.ker (lineElim mixed).toRingHom = lineCut mixed := by
  let π := Ideal.Quotient.mkₐ SectionField (lineCut mixed)
  have hconst (a : SectionField) :
      π (MvPolynomial.C a) = algebraMap SectionField (SectionAmbient ⧸ lineCut mixed) a :=
    π.commutes a
  have hseed : π sectionSeedLine = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have hjet : π (if mixed then sectionJetLine else
      MvPolynomial.X 2 - MvPolynomial.C (sliceParameter 3)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have h : (π.comp freeIncl).comp (lineElim mixed) = π := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · simp [lineElim, freeIncl]
      simp only [sectionSeedLine, map_sub, map_add, map_mul, hconst] at hseed
      linear_combination -hseed
    · simp [lineElim, freeIncl]
    · cases mixed <;> simp [lineElim, freeIncl]
      · simp only [Bool.false_eq_true, ite_false, map_sub, hconst] at hjet
        linear_combination -hjet
      · simp only [ite_true, sectionJetLine, map_sub, map_add, map_mul, hconst] at hjet
        linear_combination -hjet
    · simp [lineElim, freeIncl]
  apply le_antisymm
  · intro q hq
    have hq' : lineElim mixed q = 0 := hq
    have he := DFunLike.congr_fun h q
    simp only [AlgHom.comp_apply, hq', map_zero] at he
    exact Ideal.Quotient.eq_zero_iff_mem.mp he.symm
  · apply Ideal.span_le.mpr
    intro q hq
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
    rcases hq with rfl | rfl
    · change lineElim mixed sectionSeedLine = 0
      simp [sectionSeedLine, lineElim]
    · change lineElim mixed (if mixed then sectionJetLine else _) = 0
      cases mixed <;> simp [sectionJetLine, lineElim]
private def lineQuotientEquiv (mixed : Bool) (I : Ideal Ambient) :
    CoordinateRing (I.map sectionBase ⊔ lineCut mixed) ≃ₐ[SectionField]
      CoordinateRing (I.map ((lineElim mixed).toRingHom.comp sectionBase)) := by
  let e := lineElim mixed
  let J := I.map sectionBase
  let J' := J.map e.toRingHom
  have he : Function.Surjective e.toRingHom := lineElim_surjective mixed
  have hh : J'.comap e.toRingHom = J ⊔ lineCut mixed := by
    change (J.map e.toRingHom).comap e.toRingHom = _
    rw [Ideal.comap_map_of_surjective _ he, ← RingHom.ker_eq_comap_bot]
    exact congrArg (J ⊔ ·) (lineElim_ker mixed)
  let g := Ideal.quotientMapₐ J' e hh.ge
  have hg : Function.Bijective g := ⟨Ideal.quotientMap_injective' (H := hh.ge) hh.le,
    Ideal.quotientMap_surjective (H := hh.ge) he⟩
  change CoordinateRing (J ⊔ lineCut mixed) ≃ₐ[SectionField]
    CoordinateRing (I.map (e.toRingHom.comp sectionBase))
  rw [← Ideal.map_map]
  exact AlgEquiv.ofBijective g hg
def ordinateEquiv (I : Ideal Ambient) :
    OverOrdinate I ≃ₐ[SectionField] SliceQuotient .ordinate I :=
  lineQuotientEquiv false I
def mixedEquiv (I : Ideal Ambient) :
    OverMixed I ≃ₐ[SectionField] SliceQuotient .mixed I :=
  lineQuotientEquiv true I
end
end K1_14_2_2_2_5
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 16
set_option maxHeartbeats 1000000
namespace K1_14_2_2_2_4
noncomputable section
open K1 K1_14 K1_14_2 K1_14_3_2 Polynomial
open K1_14_3 (Slice)
theorem toJet_seed (A : Seeds) : toJet (C (C A)) = rootIncl (rootSeeds A) := by
  simp [toJet, toRoot]
theorem toJet_ordinate : toJet (C (Polynomial.X (R := Seeds))) = MvPolynomial.X 2 := by
  simp [toJet, toRoot, rootIncl]
theorem toJet_derivative : toJet (Polynomial.X (R := Equation)) = MvPolynomial.X 3 := by
  simp [toJet]
private def fromAmbient : Ambient →+* Jet :=
  MvPolynomial.eval₂Hom (C.comp (C.comp MvPolynomial.C))
    ![C (C (MvPolynomial.X 0)), C (C (MvPolynomial.X 1)), C Polynomial.X, Polynomial.X]
private theorem fromAmbient_seed :
    fromAmbient.comp (rootIncl.comp rootSeeds) =
      (C : Equation →+* Jet).comp (C : Seeds →+* Equation) := by
  apply MvPolynomial.ringHom_ext
  · intro c
    simp [fromAmbient, rootIncl, rootSeeds]
  · intro i
    fin_cases i <;> simp [fromAmbient, rootIncl, rootSeeds]
private theorem left_inverse : fromAmbient.comp toJet = RingHom.id Jet := by
  apply Polynomial.ringHom_ext
  · intro A
    change ((fromAmbient.comp toJet).comp (C : Equation →+* Jet)) A = (C : Equation →+* Jet) A
    suffices h : (fromAmbient.comp toJet).comp (C : Equation →+* Jet) = C from
      RingHom.congr_fun h A
    apply Polynomial.ringHom_ext
    · intro B
      change fromAmbient (toJet (C (C B))) = C (C B)
      rw [toJet_seed]
      exact RingHom.congr_fun fromAmbient_seed B
    · simp [RingHom.comp_apply, toJet_ordinate, fromAmbient]
  · simp [RingHom.comp_apply, toJet_derivative, fromAmbient]
private theorem right_inverse : toJet.comp fromAmbient = RingHom.id Ambient := by
  apply MvPolynomial.ringHom_ext
  · intro c
    simp [fromAmbient, toJet_seed, rootIncl, rootSeeds]
  · intro i
    fin_cases i <;> simp [fromAmbient, toJet_seed, toJet_ordinate, toJet_derivative,
      rootIncl, rootSeeds]
private def jetEquiv : Jet ≃+* Ambient :=
  { toJet with
    invFun := fromAmbient
    left_inv := RingHom.congr_fun left_inverse
    right_inv := RingHom.congr_fun right_inverse }
private theorem transport_injective {A T : Type} [CommRing A] [IsDomain A]
    [CommRing T] [Nontrivial T] (g : A →+* T)
    (ht : ∀ I : Ideal A, I.IsPrime →
      I.map g = ⊤ ∨ (I.map g).IsPrime ∧ (I.map g).comap g = I) :
    Function.Injective g := by
  have h := ht ⊥ Ideal.isPrime_bot
  rw [Ideal.map_bot] at h
  exact (RingHom.injective_iff_ker_eq_bot g).mpr (h.resolve_left bot_ne_top).2
private theorem map_proper {R A T : Type}
    [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    [CommRing A] [IsDomain A] [UniqueFactorizationMonoid A]
    [CommRing T] [IsDomain T] [UniqueFactorizationMonoid T]
    (e : R ≃+* A) (g : A →+* T)
    (ht : ∀ I : Ideal A, I.IsPrime →
      I.map g = ⊤ ∨ (I.map g).IsPrime ∧ (I.map g).comap g = I)
    (P Q : R) (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hcop : ∀ a : R, Irreducible a → a ∣ P → ¬ a ∣ Q) :
    let f := g.comp e.toRingHom
    f P ≠ 0 ∧ f Q ≠ 0 ∧ ∀ D : T, Irreducible D → D ∣ f P → ¬ D ∣ f Q := by
  let f := g.comp e.toRingHom
  change f P ≠ 0 ∧ f Q ≠ 0 ∧ ∀ D : T, Irreducible D → D ∣ f P → ¬ D ∣ f Q
  have hf : Function.Injective f := (transport_injective g ht).comp e.injective
  refine ⟨(map_ne_zero_iff f hf).mpr hP, (map_ne_zero_iff f hf).mpr hQ, ?_⟩
  intro D hD hdP hdQ
  have hprime := hD.prime
  have hex : ∀ B : R, B ≠ 0 → D ∣ f B → ∃ a : R, Irreducible a ∧ a ∣ B ∧ D ∣ f a := by
    intro B
    induction B using WfDvdMonoid.induction_on_irreducible with
    | zero => simp
    | unit B hB =>
      intro _ h
      exact (hD.not_isUnit (isUnit_of_dvd_unit h (hB.map f))).elim
    | mul B a hB ha ih =>
      intro _ h
      rw [map_mul] at h
      rcases hprime.dvd_mul.mp h with h | h
      · exact ⟨a, ha, dvd_mul_right a B, h⟩
      · obtain ⟨b, hb, hba, hbd⟩ := ih hB h
        exact ⟨b, hb, hba.trans ⟨a, mul_comm a B⟩, hbd⟩
  obtain ⟨a, ha, haP, hDa⟩ := hex P hP hdP
  have ha' : Irreducible (e a) := ha.map e.toMulEquiv
  let I : Ideal A := Ideal.span {e a}
  have hI : I.IsPrime := Ideal.isPrime_span_singleton_of_prime ha'.prime
  have hspan : I.map g = Ideal.span {f a} := by
    change (Ideal.span {e a}).map g = _
    rw [Ideal.map_span, Set.image_singleton]
    rfl
  have hnt : I.map g ≠ ⊤ := by
    rw [hspan]
    exact fun h => hD.not_isUnit (isUnit_of_dvd_unit hDa (Ideal.span_singleton_eq_top.mp h))
  have htrans := (ht I hI).resolve_left hnt
  have hJ : (Ideal.span {f a}).IsPrime := hspan ▸ htrans.1
  have hfa : f a ≠ 0 := (map_ne_zero_iff f hf).mpr ha.ne_zero
  have haf : Prime (f a) := (Ideal.span_singleton_prime hfa).mp hJ
  have had : f a ∣ D := (hD.associated_of_dvd haf.irreducible hDa).dvd'
  have hQmem : e Q ∈ I := by
    rw [← htrans.2]
    change f Q ∈ I.map g
    rw [hspan, Ideal.mem_span_singleton]
    exact had.trans hdQ
  have hdiv : e a ∣ e Q := Ideal.mem_span_singleton.mp hQmem
  exact hcop a ha haP ((map_dvd_iff e).mp hdiv)
theorem rowMap_proper (s : Slice) (ht : PrimeTransport s) (P Q : Jet)
    (hp : ProperPair P Q) : PlaneProper (rowMap s P) (rowMap s Q) := by
  let : CommRing Equation := @AddMonoidAlgebra.commRing Seeds ℕ inferInstance _
  let : CommRing Jet := @AddMonoidAlgebra.commRing Equation ℕ inferInstance _
  let : UniqueFactorizationMonoid FX := PrincipalIdealRing.to_uniqueFactorizationMonoid
  let : UniqueFactorizationMonoid Ambient := MvPolynomial.uniqueFactorizationMonoid (Fin 4)
  let : UniqueFactorizationMonoid Seeds := MvPolynomial.uniqueFactorizationMonoid (Fin 2)
  let : UniqueFactorizationMonoid (Plane (SliceField s)) :=
    MvPolynomial.uniqueFactorizationMonoid (Fin 2)
  obtain ⟨hP, hQ, hcop⟩ :=
    map_proper jetEquiv (planeMap s) ht P Q hp.left_ne hp.right_ne hp.no_common
  exact ⟨hP, hQ, hcop⟩
end
end K1_14_2_2_2_4
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace K1_14_2_2_2_4
noncomputable section
open K1 K1_14 K1_14_2 K1_14_2_2 Polynomial
open K1_14_3 (Slice)
open scoped BigOperators
private abbrev baseMap (s : Slice) :=
  (MvPolynomial.C : SliceField s →+* Plane (SliceField s)).comp (coefficients s)
private theorem eval_seed (s : Slice) (A : Seeds) :
    rowMap s (C (C A)) = MvPolynomial.eval₂Hom (baseMap s) (seedCoordinates s) A := by
  have h : (planeMap s).comp (rootIncl.comp rootSeeds) =
      MvPolynomial.eval₂Hom (baseMap s) (seedCoordinates s) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [rootSeeds, rootIncl, planeMap, MvPolynomial.eval₂Hom_C]
    · intro i
      fin_cases i <;> simp [rootSeeds, rootIncl, planeMap, coordinates, MvPolynomial.eval₂Hom_X']
  change planeMap s (toJet (C (C A))) = _
  rw [toJet_seed]
  exact RingHom.congr_fun h A
private theorem eval_y (s : Slice) :
    rowMap s (C (Polynomial.X (R := Seeds))) = ordinateCoordinate s := by
  simp [rowMap, toJet_ordinate, planeMap, coordinates]
private theorem eval_v (s : Slice) :
    rowMap s (Polynomial.X (R := Equation)) = derivativeCoordinate s := by
  simp [rowMap, toJet_derivative, planeMap, coordinates]
private theorem sum_degree_le {F ι : Type} [Field F] (D : Plane F → ℕ)
    (h0 : D 0 = 0) (hadd : ∀ f g, D (f + g) ≤ max (D f) (D g))
    (T : Finset ι) (a : ι → Plane F) (N : ℕ) (h : ∀ i ∈ T, D (a i) ≤ N) :
    D (∑ i ∈ T, a i) ≤ N := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [h0]
  | @insert i T hi ih =>
    rw [Finset.sum_insert hi]
    exact (hadd _ _).trans (max_le (h i (Finset.mem_insert_self _ _))
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj))))
private theorem degree_bound (s : Slice) (P : Jet) (d : Shape) (h : RowCaps P d)
    (D : Plane (SliceField s) → ℕ) (h0 : D 0 = 0) (h1 : D 1 = 0)
    (hadd : ∀ f g, D (f + g) ≤ max (D f) (D g))
    (hmul : ∀ f g, D (f * g) ≤ D f + D g)
    (hpow : ∀ f n, D (f ^ n) ≤ n * D f)
    (hconst : ∀ a : SliceField s, D (MvPolynomial.C a) = 0)
    (u e j N : ℕ)
    (hu : ∀ i, D (seedCoordinates s i) ≤ u)
    (he : D (ordinateCoordinate s) ≤ e) (hj : D (derivativeCoordinate s) ≤ j)
    (hN : ∀ v y, y + v ≤ d.B → v ≤ d.J → d.U * u + y * e + v * j ≤ N) :
    D (rowMap s P) ≤ N := by
  classical
  have hseed (A : Seeds) : D (rowMap s (C (C A))) ≤ A.totalDegree * u := by
    rw [eval_seed]
    conv_lhs => rw [A.as_sum]
    rw [map_sum]
    apply sum_degree_le D h0 hadd
    intro m hm
    rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_monomial]
    apply (hmul _ _).trans
    rw [show baseMap s (A.coeff m) =
      MvPolynomial.C (coefficients s (A.coeff m)) from rfl, hconst, zero_add]
    unfold Finsupp.prod
    refine (m.support.apply_prod_le_sum_apply D (by rw [h1]) hmul).trans ?_
    calc
      _ ≤ ∑ i ∈ m.support, m i * u :=
        Finset.sum_le_sum fun i _ => (hpow _ _).trans (Nat.mul_le_mul_left _ (hu i))
      _ = m.degree * u := by rw [← Finset.sum_mul, Finsupp.degree_apply]
      _ ≤ _ := Nat.mul_le_mul_right u (MvPolynomial.le_totalDegree hm)
  conv_lhs => rw [P.as_sum_support_C_mul_X_pow]
  rw [map_sum]
  apply sum_degree_le D h0 hadd
  intro v hv
  rw [map_mul, map_pow, eval_v]
  refine (hmul _ _).trans ?_
  have hv' := (hpow (derivativeCoordinate s) v).trans (Nat.mul_le_mul_left v hj)
  have hc : D (rowMap s (C (P.coeff v))) ≤ N - v * j := by
    conv_lhs => rw [(P.coeff v).as_sum_support_C_mul_X_pow]
    rw [map_sum, map_sum]
    apply sum_degree_le D h0 hadd
    intro y hy
    rw [map_mul, map_mul, map_pow, map_pow, eval_y]
    have hrow := h v y (mem_support_iff.mp hy)
    have hs := (hseed ((P.coeff v).coeff y)).trans (Nat.mul_le_mul_right u hrow.2.2)
    have ht := (hpow (ordinateCoordinate s) y).trans (Nat.mul_le_mul_left y he)
    have hn := hN v y hrow.1 hrow.2.1
    exact (hmul _ _).trans (by omega)
  obtain ⟨y, hy⟩ := support_nonempty.mpr (mem_support_iff.mp hv)
  have hrow := h v y (mem_support_iff.mp hy)
  have hn := hN v y hrow.1 hrow.2.1
  omega
private theorem totalDegree_bound (s : Slice) (P : Jet) (d : Shape) (h : RowCaps P d)
    (u e j N : ℕ)
    (hu : ∀ i, (seedCoordinates s i).totalDegree ≤ u)
    (he : (ordinateCoordinate s).totalDegree ≤ e) (hj : (derivativeCoordinate s).totalDegree ≤ j)
    (hN : ∀ v y, y + v ≤ d.B → v ≤ d.J → d.U * u + y * e + v * j ≤ N) :
    (rowMap s P).totalDegree ≤ N :=
  degree_bound s P d h MvPolynomial.totalDegree MvPolynomial.totalDegree_zero
    MvPolynomial.totalDegree_one MvPolynomial.totalDegree_add MvPolynomial.totalDegree_mul
    MvPolynomial.totalDegree_pow MvPolynomial.totalDegree_C u e j N hu he hj hN
private theorem degreeOf_bound (i : Fin 2) (s : Slice) (P : Jet) (d : Shape) (h : RowCaps P d)
    (u e j N : ℕ)
    (hu : ∀ a, (seedCoordinates s a).degreeOf i ≤ u)
    (he : (ordinateCoordinate s).degreeOf i ≤ e) (hj : (derivativeCoordinate s).degreeOf i ≤ j)
    (hN : ∀ v y, y + v ≤ d.B → v ≤ d.J → d.U * u + y * e + v * j ≤ N) :
    (rowMap s P).degreeOf i ≤ N :=
  degree_bound s P d h (MvPolynomial.degreeOf i) (MvPolynomial.degreeOf_zero i)
    (MvPolynomial.degreeOf_one i) (MvPolynomial.degreeOf_add_le i) (MvPolynomial.degreeOf_mul_le i)
    (MvPolynomial.degreeOf_pow_le i) (fun a => MvPolynomial.degreeOf_C a i) u e j N hu he hj hN
private theorem seed_line_total :
    (MvPolynomial.C (sliceParameter 2) -
      MvPolynomial.C (sliceParameter 0) * MvPolynomial.X (0 : Fin 2)).totalDegree ≤ 1 :=
  (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp)
    ((MvPolynomial.totalDegree_mul _ _).trans (by simp)))
private theorem ordinate_line_degree :
    (MvPolynomial.C (sliceParameter 3) -
      MvPolynomial.C (sliceParameter 1) * MvPolynomial.X (1 : Fin 2)).totalDegree ≤ 1 :=
  (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp)
    ((MvPolynomial.totalDegree_mul _ _).trans (by simp)))
theorem rowMap_caps (s : Slice) (P : Jet) (d : Shape) (h : RowCaps P d) :
    PlaneCaps s d (rowMap s P) := by
  classical
  have seed_deg0 : ∀ i, (seedCoordinates .ordinate i).degreeOf 0 ≤ 1 := by
    rw [Fin.forall_fin_two]
    constructor
    · apply (MvPolynomial.degreeOf_le_totalDegree _ _).trans
      simpa only [seedCoordinates, Matrix.cons_val_zero] using seed_line_total
    · simp [seedCoordinates]
  have seed_deg1 : ∀ i, (seedCoordinates .ordinate i).degreeOf 1 ≤ 0 := by
    rw [Fin.forall_fin_two]
    constructor
    · change (MvPolynomial.C (sliceParameter 2) -
          MvPolynomial.C (sliceParameter 0) * MvPolynomial.X (0 : Fin 2)).degreeOf 1 ≤ 0
      apply (MvPolynomial.degreeOf_sub_le _ _ _).trans
      apply max_le
      · simp
      · exact (MvPolynomial.degreeOf_mul_le _ _ _).trans (by simp [MvPolynomial.degreeOf_X])
    · simp [seedCoordinates, MvPolynomial.degreeOf_X]
  have ordinate_deg0 : (ordinateCoordinate .mixed).degreeOf 0 ≤ 0 := by
    change (MvPolynomial.C (sliceParameter 3) -
      MvPolynomial.C (sliceParameter 1) * MvPolynomial.X (1 : Fin 2)).degreeOf 0 ≤ 0
    apply (MvPolynomial.degreeOf_sub_le _ _ _).trans
    apply max_le
    · simp
    · exact (MvPolynomial.degreeOf_mul_le _ _ _).trans (by simp [MvPolynomial.degreeOf_X])
  cases s
  · refine ⟨totalDegree_bound .seed P d h 0 1 1 d.B ?_ (by simp [ordinateCoordinate])
        (by simp [derivativeCoordinate]) (by intro v y hB hJ; omega),
      degreeOf_bound 1 .seed P d h 0 0 1 d.J ?_
        (by simp [ordinateCoordinate, MvPolynomial.degreeOf_X])
        (by simp [derivativeCoordinate]) (by intro v y hB hJ; omega)⟩
    all_goals intro i; fin_cases i <;> simp [seedCoordinates]
  · exact ⟨degreeOf_bound 0 .ordinate P d h 1 0 0 d.U seed_deg0
        (by simp [ordinateCoordinate]) (by simp [derivativeCoordinate, MvPolynomial.degreeOf_X])
        (by intro v y hB hJ; omega),
      degreeOf_bound 1 .ordinate P d h 0 0 1 d.J seed_deg1
        (by simp [ordinateCoordinate]) (by simp [derivativeCoordinate]) (by intro v y hB hJ; omega)⟩
  · exact ⟨degreeOf_bound 0 .mixed P d h 1 0 0 d.U seed_deg0 ordinate_deg0
        (by simp [derivativeCoordinate, MvPolynomial.degreeOf_X]) (by intro v y hB hJ; omega),
      degreeOf_bound 1 .mixed P d h 0 1 1 d.B seed_deg1
        ((MvPolynomial.degreeOf_le_totalDegree _ _).trans
          (by simpa only [ordinateCoordinate] using ordinate_line_degree))
        (by simp [derivativeCoordinate]) (by intro v y hB hJ; omega)⟩
  · exact totalDegree_bound .jets P d h 1 0 0 d.U (by simp [seedCoordinates])
      (by simp [ordinateCoordinate]) (by simp [derivativeCoordinate]) (by intro v y hB hJ; omega)
end
end K1_14_2_2_2_4
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace K1_14_2_2_2_4
noncomputable section
open K1 K1_14 K1_14_2 K1_14_2_2
section LinearCuts
variable {k : Type} [CommRing k]
private abbrev Four (F : Type) [CommSemiring F] := MvPolynomial (Fin 4) F
private def cutValues (a b u v : k) : Fin 4 → MvPolynomial (Fin 2) k :=
  ![MvPolynomial.C u - MvPolynomial.C a * MvPolynomial.X 0, MvPolynomial.X 0,
    MvPolynomial.C v - MvPolynomial.C b * MvPolynomial.X 1, MvPolynomial.X 1]
private def cutMap (a b u v : k) : Four k →ₐ[k] MvPolynomial (Fin 2) k :=
  MvPolynomial.aeval (cutValues a b u v)
private def seedEquation (a u : k) : Four k :=
  MvPolynomial.X (0 : Fin 4) + MvPolynomial.C a * MvPolynomial.X 1 - MvPolynomial.C u
private def jetEquation (b v : k) : Four k :=
  MvPolynomial.X (2 : Fin 4) + MvPolynomial.C b * MvPolynomial.X 3 - MvPolynomial.C v
private def lineIdeal (a b u v : k) : Ideal (Four k) :=
  Ideal.span {seedEquation a u, jetEquation b v}
private theorem cut_surjective (a b u v : k) : Function.Surjective (cutMap a b u v) := by
  let restore : MvPolynomial (Fin 2) k →ₐ[k] Four k := MvPolynomial.aeval ![MvPolynomial.X 1, MvPolynomial.X 3]
  have h : (cutMap a b u v).comp restore = AlgHom.id k _ := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [cutMap, cutValues, restore]
  intro f
  exact ⟨restore f, AlgHom.congr_fun h f⟩
private theorem cut_ker (a b u v : k) :
    RingHom.ker (cutMap a b u v).toRingHom = lineIdeal a b u v := by
  let q := Ideal.Quotient.mkₐ k (lineIdeal a b u v)
  let restore : MvPolynomial (Fin 2) k →ₐ[k] (Four k ⧸ lineIdeal a b u v) :=
    MvPolynomial.aeval ![q (MvPolynomial.X 1), q (MvPolynomial.X 3)]
  have hs : q (seedEquation a u) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_insert _ _))
  have hj : q (jetEquation b v) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  have h : restore.comp (cutMap a b u v) = q := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, cutMap, MvPolynomial.aeval_X]
    fin_cases i
    · rw [show cutValues a b u v (⟨0, by decide⟩ : Fin 4) =
        MvPolynomial.C u - MvPolynomial.C a * MvPolynomial.X 0 from rfl]
      simp only [map_sub, map_mul, restore, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
        Matrix.cons_val_zero]
      apply sub_eq_iff_eq_add.mpr
      symm
      apply sub_eq_zero.mp
      change q (MvPolynomial.X (0 : Fin 4)) + _ - _ = 0
      simpa only [seedEquation, map_sub, map_add, map_mul, ← MvPolynomial.algebraMap_eq,
        AlgHom.commutes] using hs
    · rw [show cutValues a b u v (⟨1, by decide⟩ : Fin 4) = MvPolynomial.X 0 from rfl]
      simp [restore]
    · rw [show cutValues a b u v (⟨2, by decide⟩ : Fin 4) =
        MvPolynomial.C v - MvPolynomial.C b * MvPolynomial.X 1 from rfl]
      simp only [map_sub, map_mul, restore, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
        Matrix.cons_val_one, Matrix.cons_val_zero]
      apply sub_eq_iff_eq_add.mpr
      symm
      apply sub_eq_zero.mp
      change q (MvPolynomial.X (2 : Fin 4)) + _ - _ = 0
      simpa only [jetEquation, map_sub, map_add, map_mul, ← MvPolynomial.algebraMap_eq,
        AlgHom.commutes] using hj
    · rw [show cutValues a b u v (⟨3, by decide⟩ : Fin 4) = MvPolynomial.X 1 from rfl]
      simp [restore]
  apply le_antisymm
  · intro x hx
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    have hx' := AlgHom.congr_fun h x
    have hx0 : cutMap a b u v x = 0 := RingHom.mem_ker.mp hx
    rw [AlgHom.comp_apply, hx0, map_zero] at hx'
    exact hx'.symm
  · apply Ideal.span_le.mpr
    intro x hx
    apply RingHom.mem_ker.mpr
    rcases (Set.mem_insert_iff.mp hx) with rfl | hx
    · simp [cutMap, cutValues, seedEquation, ← MvPolynomial.algebraMap_eq]
    · obtain rfl := Set.mem_singleton_iff.mp hx
      simp [cutMap, cutValues, jetEquation, ← MvPolynomial.algebraMap_eq]
private def cutEquiv {F : Type} [CommRing F] (g : F →+* k)
    (I : Ideal (MvPolynomial (Fin 4) F)) (a b u v : k) :
    (Four k ⧸ (I.map (MvPolynomial.map g) ⊔ lineIdeal a b u v)) ≃ₐ[k]
      (MvPolynomial (Fin 2) k ⧸ I.map ((cutMap a b u v).toRingHom.comp (MvPolynomial.map g))) := by
  let cut := cutMap a b u v
  let J := I.map (cut.toRingHom.comp (MvPolynomial.map g))
  have h : I.map (MvPolynomial.map g) ⊔ lineIdeal a b u v = J.comap cut.toRingHom := by
    unfold J
    rw [← Ideal.map_map, Ideal.comap_map_of_surjective cut.toRingHom (cut_surjective a b u v)]
    exact congrArg (I.map (MvPolynomial.map g) ⊔ ·) (cut_ker a b u v).symm
  let f := Ideal.quotientMapₐ J cut h.le
  exact AlgEquiv.ofBijective f
    ⟨Ideal.quotientMap_injective' (H := h.le) h.ge,
      Ideal.quotientMap_surjective (H := h.le) (cut_surjective a b u v)⟩
private theorem cut_on_map {F : Type} [CommRing F] (g : F →+* k) (a b u v : k) :
    (cutMap a b u v).toRingHom.comp (MvPolynomial.map g) =
      MvPolynomial.eval₂Hom (MvPolynomial.C.comp g) (cutValues a b u v) := by
  apply RingHom.ext
  intro p
  change MvPolynomial.aeval (cutValues a b u v) (MvPolynomial.map g p) = _
  rw [MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.eval₂Hom_map_hom, MvPolynomial.algebraMap_eq]
end LinearCuts
def ordinateEquiv (I : Ideal Ambient) :
    OverOrdinate I ≃ₐ[SectionField] (Plane SectionField ⧸ I.map (planeMap .ordinate)) := by
  have hcoords : cutValues (sliceParameter 0) (0 : SectionField)
      (sliceParameter 2) (sliceParameter 3) = coordinates .ordinate := by
    funext i
    fin_cases i
    · rfl
    · rfl
    · change MvPolynomial.C (sliceParameter 3) -
        MvPolynomial.C (0 : SectionField) * MvPolynomial.X (1 : Fin 2) =
          MvPolynomial.C (sliceParameter 3)
      simp
    · rfl
  have hmap : (cutMap (sliceParameter 0) 0 (sliceParameter 2) (sliceParameter 3)).toRingHom.comp
      (MvPolynomial.map (algebraMap FX SectionField)) = planeMap .ordinate := by
    rw [cut_on_map, hcoords]
    rfl
  rw [← hmap]
  have hline : jetEquation (0 : SectionField) (sliceParameter 3) =
      MvPolynomial.X (2 : Fin 4) - MvPolynomial.C (sliceParameter 3) := by
    simp [jetEquation, MvPolynomial.C_0]
  have hsrc : I.map sectionBase ⊔ Ideal.span
      {sectionSeedLine, MvPolynomial.X 2 - MvPolynomial.C (sliceParameter 3)} =
      I.map (MvPolynomial.map (algebraMap FX SectionField)) ⊔
        lineIdeal (sliceParameter 0) 0 (sliceParameter 2) (sliceParameter 3) := by
    unfold lineIdeal
    rw [hline]
    rfl
  exact (Ideal.quotientEquivAlgOfEq SectionField hsrc).trans
    (cutEquiv (algebraMap FX SectionField) I (sliceParameter 0) 0 (sliceParameter 2)
      (sliceParameter 3))
def mixedEquiv (I : Ideal Ambient) :
    OverMixed I ≃ₐ[SectionField] (Plane SectionField ⧸ I.map (planeMap .mixed)) := by
  have hcoords : cutValues (sliceParameter 0) (sliceParameter 1)
      (sliceParameter 2) (sliceParameter 3) = coordinates .mixed := by
    funext i
    fin_cases i <;> rfl
  have hmap : (cutMap (sliceParameter 0) (sliceParameter 1) (sliceParameter 2)
      (sliceParameter 3)).toRingHom.comp (MvPolynomial.map (algebraMap FX SectionField)) =
      planeMap .mixed := by
    rw [cut_on_map, hcoords]
    rfl
  rw [← hmap]
  exact cutEquiv (algebraMap FX SectionField) I (sliceParameter 0) (sliceParameter 1)
    (sliceParameter 2) (sliceParameter 3)
end
end K1_14_2_2_2_4
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace K1_14_2_2_2_4
noncomputable section
open K1_14 K1_14_2 K1_14_2_2_2
open K1_14_3 (Slice)
open scoped BigOperators
private theorem sum_quotient_le {k R ι : Type} [Field k] [CommRing R] [Algebra k R]
    (L : Ideal R) (J : ι → Ideal R) (qs : Finset ι) [Module.Finite k (R ⧸ L)]
    (hcont : ∀ q ∈ qs, L ≤ J q)
    (hprime : ∀ q ∈ qs, J q = ⊤ ∨ (J q).IsPrime)
    (hdisjoint : ∀ q ∈ qs, ∀ r ∈ qs, J q ≠ ⊤ → J r ≠ ⊤ → J q = J r → q = r) :
    (∑ q ∈ qs, Module.finrank k (R ⧸ J q)) ≤ Module.finrank k (R ⧸ L) := by
  classical
  let T := qs.filter fun q => J q ≠ ⊤
  let J' : T → Ideal R := fun q => J q
  have hT (q : T) : (q : ι) ∈ qs := (Finset.mem_filter.mp q.property).1
  have hne (q : T) : J q ≠ ⊤ := (Finset.mem_filter.mp q.property).2
  have hle (q : T) : L ≤ J q := hcont q (hT q)
  let (q : T) : Module.Finite k (R ⧸ J' q) :=
    Module.Finite.of_surjective (Ideal.Quotient.factorₐ k (hle q)).toLinearMap
      (Ideal.Quotient.factor_surjective (hle q))
  have hJM (q : T) : (J q).IsMaximal := by
    let : (J' q).IsPrime := (hprime q (hT q)).resolve_left (hne q)
    let : IsArtinianRing (R ⧸ J' q) := IsArtinianRing.of_finite k _
    exact Ideal.Quotient.maximal_of_isField (J' q) (IsArtinianRing.isField_of_isDomain _)
  have hcop : Pairwise fun q r => IsCoprime (J' q) (J' r) := by
    intro q r hqr
    apply Ideal.isCoprime_iff_sup_eq.mpr
    apply (hJM q).coprime_of_ne
    · exact hJM r
    · exact fun h => hqr (Subtype.ext (hdisjoint q (hT q) r (hT r) (hne q) (hne r) h))
  let f : R ⧸ L →ₗ[k] ∀ q : T, R ⧸ J' q :=
    LinearMap.pi fun q => (Ideal.Quotient.factorₐ k (hle q)).toLinearMap
  have hsurj : Function.Surjective f := by
    intro x
    obtain ⟨y, hy⟩ := Ideal.quotientInfToPiQuotient_surj hcop x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
    refine ⟨Ideal.Quotient.mk L a, ?_⟩
    funext q
    exact congrFun hy q
  have hd := LinearMap.finrank_le_finrank_of_surjective hsurj
  rw [Module.finrank_pi_fintype] at hd
  change (∑ q : T, Module.finrank k (R ⧸ J q)) ≤ _ at hd
  rw [Finset.sum_coe_sort T (fun q => Module.finrank k (R ⧸ J q))] at hd
  change (∑ q ∈ qs.filter (fun q => J q ≠ ⊤), Module.finrank k (R ⧸ J q)) ≤ _ at hd
  rw [Finset.sum_filter] at hd
  convert hd using 1
  symm
  apply Finset.sum_congr rfl
  intro q _
  by_cases h : J q = ⊤
  · let : Subsingleton (R ⧸ J q) := Ideal.Quotient.subsingleton_iff.mpr h
    have hzero : Module.finrank k (R ⧸ J q) = 0 := Module.finrank_eq_zero_of_subsingleton k _
    simp only [hzero, ite_self]
  · simp [h]
abbrev ComponentQuotient (s : Slice) (I : Ideal Ambient) :=
  Plane (SliceField s) ⧸ I.map (planeMap s)
abbrev ComponentFinite (s : Slice) (I : Ideal Ambient) :=
  Module.Finite (SliceField s) (ComponentQuotient s I)
def componentLength (s : Slice) (I : Ideal Ambient) : ℕ :=
  Module.finrank (SliceField s) (ComponentQuotient s I)
theorem plane_lengths (s : Slice) (P Q : Jet) (S : Finset (Ideal Ambient))
    (hS : ComponentsOn P Q S) (ht : PrimeTransport s) (n : ℕ)
    (hB : ColengthAtMost (rowMap s P) (rowMap s Q) n) :
    (∀ I ∈ S, ComponentFinite s I) ∧ (∑ I ∈ S, componentLength s I) ≤ n := by
  let L := Ideal.span ({rowMap s P, rowMap s Q} : Set (Plane (SliceField s)))
  let J (I : Ideal Ambient) := I.map (planeMap s)
  let : Module.Finite (SliceField s) (Plane (SliceField s) ⧸ L) := hB.1
  have hcont (I : Ideal Ambient) (hi : I ∈ S) : L ≤ J I := by
    change Ideal.span ({rowMap s P, rowMap s Q} : Set (Plane (SliceField s))) ≤ J I
    rw [Ideal.span_insert, sup_le_iff]
    exact ⟨(Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_map_of_mem _ (hS I hi).2.2.1),
      (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_map_of_mem _ (hS I hi).2.2.2)⟩
  refine ⟨fun I hi => Module.Finite.of_surjective
    (Ideal.Quotient.factorₐ (SliceField s) (hcont I hi)).toLinearMap
    (Ideal.Quotient.factor_surjective (hcont I hi)), ?_⟩
  refine (sum_quotient_le L J S hcont (fun I hi => (ht I (hS I hi).1).imp_right And.left) ?_)
    |>.trans hB.2
  intro I hi I' hi' hn hn' heq
  rw [← ((ht I (hS I hi).1).resolve_left hn).2,
    ← ((ht I' (hS I' hi').1).resolve_left hn').2, show I.map (planeMap s) = I'.map (planeMap s) from heq]
end
end K1_14_2_2_2_4
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace K1_14_2_2_2_4
noncomputable section
open K1 K1_14 K1_14_2
theorem seed_planeMap : planeMap .seed = mapGenericSeed := rfl
theorem jets_planeMap : planeMap .jets = mapGenericJets := rfl
attribute [local instance] MvPolynomial.algebraMvPolynomial
private abbrev Iterated := MvPolynomial (Fin 2) Seeds
private def chart (e : Fin 4 ≃ Fin 2 ⊕ Fin 2) : Ambient ≃+* Iterated :=
  ((MvPolynomial.renameEquiv FX e).trans
    (MvPolynomial.sumAlgEquiv FX (Fin 2) (Fin 2))).toRingEquiv
private theorem chart_map (e : Fin 4 ≃ Fin 2 ⊕ Fin 2) :
    (algebraMap Iterated FibreRing).comp (chart e).toRingHom =
      MvPolynomial.eval₂Hom (MvPolynomial.C.comp (algebraMap FX SeedField))
        (Sum.elim MvPolynomial.X (fun i => MvPolynomial.C (generic i)) ∘ e) := by
  apply MvPolynomial.ringHom_ext
  · intro c
    simp [chart]
    rfl
  · intro i
    rw [RingHom.comp_apply, MvPolynomial.eval₂Hom_X', Function.comp_apply]
    change algebraMap Iterated FibreRing
      (MvPolynomial.sumAlgEquiv FX (Fin 2) (Fin 2)
        (MvPolynomial.renameEquiv FX e (MvPolynomial.X i))) = _
    rw [MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X, MvPolynomial.algebraMap_def]
    cases e i <;> simp [generic]
private theorem localize_plane (e : Fin 4 ≃ Fin 2 ⊕ Fin 2)
    (I : Ideal Ambient) (hI : I.IsPrime) :
    let f := (algebraMap Iterated FibreRing).comp (chart e).toRingHom
    I.map f = ⊤ ∨ (I.map f).IsPrime ∧ (I.map f).comap f = I := by
  dsimp only
  let S : Submonoid Iterated := (nonZeroDivisors Seeds).map MvPolynomial.C
  let J := I.map (chart e).toRingHom
  rw [← Ideal.map_map]
  by_cases ht : J.map (algebraMap Iterated FibreRing) = ⊤
  · exact Or.inl ht
  have hJ : J.IsPrime := by
    change (I.map (chart e : Ambient →+* Iterated)).IsPrime
    rw [Ideal.map_comap_of_equiv (chart e)]
    exact hI.comap _
  have hd := (IsLocalization.map_algebraMap_ne_top_iff_disjoint S FibreRing J).mp ht
  refine Or.inr ⟨IsLocalization.isPrime_of_isPrime_disjoint S FibreRing J hJ hd, ?_⟩
  rw [← Ideal.comap_comap]
  have hcontract : (J.map (algebraMap Iterated FibreRing)).comap (algebraMap Iterated FibreRing) = J :=
    IsLocalization.under_map_of_isPrime_disjoint S FibreRing hJ hd
  change ((J.map (algebraMap Iterated FibreRing)).comap (algebraMap Iterated FibreRing)).comap
    (chart e).toRingHom = I
  rw [hcontract]
  exact Ideal.comap_map_of_bijective _ (chart e).bijective
theorem seed_transport : PrimeTransport .seed := by
  intro I hI
  rw [seed_planeMap]
  let e : Fin 4 ≃ Fin 2 ⊕ Fin 2 := (finSumFinEquiv (m := 2) (n := 2)).symm.trans (Equiv.sumComm (Fin 2) (Fin 2))
  have h : (algebraMap Iterated FibreRing).comp (chart e).toRingHom = mapGenericSeed := by
    rw [chart_map]
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [mapGenericSeed]
    · intro i
      simp only [mapGenericSeed, MvPolynomial.eval₂Hom_X', Function.comp_apply]
      fin_cases i <;> rfl
  exact h ▸ localize_plane e I hI
theorem jets_transport : PrimeTransport .jets := by
  intro I hI
  rw [jets_planeMap]
  let e : Fin 4 ≃ Fin 2 ⊕ Fin 2 := (finSumFinEquiv (m := 2) (n := 2)).symm
  have h : (algebraMap Iterated FibreRing).comp (chart e).toRingHom = mapGenericJets := by
    rw [chart_map]
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [mapGenericJets]
    · intro i
      simp only [mapGenericJets, MvPolynomial.eval₂Hom_X', Function.comp_apply]
      fin_cases i <;> rfl
  exact h ▸ localize_plane e I hI
end
end K1_14_2_2_2_4
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace K1_14_2_2_2_4
noncomputable section
open K1_14 K1_14_2 K1_14_2_2 K1_14_2_2_2
open K1_14_3 (Slice)
open scoped BigOperators
def c1 : Prop := PrimeTransport .ordinate ∧ PrimeTransport .mixed
def c2 : Prop :=
  ∀ (F : Type) [Field F] (P Q : Plane F) (b j c k : ℕ),
    j ≤ b → k ≤ c → PlaneProper P Q →
    P.totalDegree ≤ b → P.degreeOf 1 ≤ j → Q.totalDegree ≤ c → Q.degreeOf 1 ≤ k →
    ColengthAtMost P Q (b*k + c*j - j*k)
def c3 : Prop :=
  ∀ (F : Type) [Field F] (P Q : Plane F) (u j v k : ℕ),
    PlaneProper P Q →
    P.degreeOf 0 ≤ u → P.degreeOf 1 ≤ j → Q.degreeOf 0 ≤ v → Q.degreeOf 1 ≤ k →
    ColengthAtMost P Q (u*k + v*j)
private theorem quotient_properties {F : Type} [CommRing F]
    (I : Ideal (MvPolynomial (Fin 4) F)) (J : Ideal (MvPolynomial (Fin 2) F))
    (e : (MvPolynomial (Fin 4) F ⧸ I) ≃ₐ[F] (MvPolynomial (Fin 2) F ⧸ J)) :
    (Module.Finite F (MvPolynomial (Fin 2) F ⧸ J) →
      Module.Finite F (MvPolynomial (Fin 4) F ⧸ I)) ∧
    Module.finrank F (MvPolynomial (Fin 4) F ⧸ I) =
      Module.finrank F (MvPolynomial (Fin 2) F ⧸ J) := by
  refine ⟨?_, e.toLinearEquiv.finrank_eq⟩
  intro h
  let : Module.Finite F (MvPolynomial (Fin 2) F ⧸ J) := h
  exact Module.Finite.of_surjective e.symm.toLinearEquiv.toLinearMap e.symm.surjective
private theorem seed_rank (I : Ideal Ambient) :
    Module.finrank SeedField (OverSeeds I) = componentLength .seed I := rfl
private theorem ordinate_rank (I : Ideal Ambient) :
    Module.finrank SectionField (OverOrdinate I) = componentLength .ordinate I := by
  have h := (quotient_properties (F := SectionField) _ _ (ordinateEquiv I)).2
  exact h
private theorem mixed_rank (I : Ideal Ambient) :
    Module.finrank SectionField (OverMixed I) = componentLength .mixed I := by
  have h := (quotient_properties (F := SectionField) _ _ (mixedEquiv I)).2
  exact h
private theorem jets_rank (I : Ideal Ambient) :
    Module.finrank SeedField (OverJets I) = componentLength .jets I := rfl
private theorem ordinate_finite (I : Ideal Ambient) (h : ComponentFinite .ordinate I) :
    Module.Finite SectionField (OverOrdinate I) := by
  have hf := (quotient_properties (F := SectionField) _ _ (ordinateEquiv I)).1
  exact hf h
private theorem mixed_finite (I : Ideal Ambient) (h : ComponentFinite .mixed I) :
    Module.Finite SectionField (OverMixed I) := by
  have hf := (quotient_properties (F := SectionField) _ _ (mixedEquiv I)).1
  exact hf h
theorem of_children (h1 : c1) (h2 : c2) (h3 : c3) : K1_14_2_2_2.c4 := by
  intro P Q hp s t hs ht hP hQ S hS
  have hcap (k : Slice) (R : Jet) (d : Shape) (hR : RowCaps R d) := rowMap_caps k R d hR
  have hseed := plane_lengths .seed P Q S hS seed_transport _
    (h2 (SliceField .seed) _ _ s.B s.J t.B t.J hs ht (rowMap_proper .seed seed_transport P Q hp)
      (hcap .seed P s hP).1 (hcap .seed P s hP).2
      (hcap .seed Q t hQ).1 (hcap .seed Q t hQ).2)
  have hord := plane_lengths .ordinate P Q S hS h1.1 _
    (h3 (SliceField .ordinate) _ _ s.U s.J t.U t.J (rowMap_proper .ordinate h1.1 P Q hp)
      (hcap .ordinate P s hP).1 (hcap .ordinate P s hP).2
      (hcap .ordinate Q t hQ).1 (hcap .ordinate Q t hQ).2)
  have hmix := plane_lengths .mixed P Q S hS h1.2 _
    (h3 (SliceField .mixed) _ _ s.U s.B t.U t.B (rowMap_proper .mixed h1.2 P Q hp)
      (hcap .mixed P s hP).1 (hcap .mixed P s hP).2
      (hcap .mixed Q t hQ).1 (hcap .mixed Q t hQ).2)
  have hjcap (R : Jet) (d : Shape) (hR : RowCaps R d) :
      (rowMap .jets R).totalDegree ≤ d.U := hcap .jets R d hR
  have hj : ColengthAtMost (rowMap .jets P) (rowMap .jets Q) (s.U * t.U) := by
    have h := h2 (SliceField .jets) _ _ s.U s.U t.U t.U le_rfl le_rfl (rowMap_proper .jets jets_transport P Q hp)
      (hjcap P s hP) ((MvPolynomial.degreeOf_le_totalDegree _ _).trans (hjcap P s hP))
      (hjcap Q t hQ) ((MvPolynomial.degreeOf_le_totalDegree _ _).trans (hjcap Q t hQ))
    rw [Nat.mul_comm t.U s.U, Nat.add_sub_cancel] at h
    exact h
  have hjets := plane_lengths .jets P Q S hS jets_transport _ hj
  constructor
  · intro I hI
    exact ⟨hseed.1 I hI, ordinate_finite I (hord.1 I hI), mixed_finite I (hmix.1 I hI),
      hjets.1 I hI⟩
  intro i
  fin_cases i
  · change (∑ I ∈ S, Module.finrank SeedField (OverSeeds I)) ≤ s.B*t.J + t.B*s.J - s.J*t.J
    simpa only [seed_rank] using hseed.2
  · change (∑ I ∈ S, Module.finrank SectionField (OverOrdinate I)) ≤ s.U*t.J + t.U*s.J
    simpa only [ordinate_rank] using hord.2
  · change (∑ I ∈ S, Module.finrank SectionField (OverMixed I)) ≤ s.U*t.B + t.U*s.B
    simpa only [mixed_rank] using hmix.2
  · change (∑ I ∈ S, Module.finrank SeedField (OverJets I)) ≤ s.U*t.U
    simpa only [jets_rank] using hjets.2
end
end K1_14_2_2_2_4
end
section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace K1_14_2_2_2_4_1
noncomputable section
open K1_14 K1_14_2 K1_14_2_2 K1_14_2_2_2_4 MvPolynomial
attribute [local instance] MvPolynomial.algebraMvPolynomial
private abbrev Indices := Fin 2 ⊕ Fin 4
private abbrev Coefficients := MvPolynomial (Fin 4) FX
private abbrev Extended := MvPolynomial (Fin 2) Ambient
private abbrev Flat := MvPolynomial Indices FX
private abbrev Target := Plane SectionField
private abbrev nest : Flat ≃ₐ[FX] Extended := sumAlgEquiv FX (Fin 2) (Fin 4)
private def shifted (op : Flat → Flat → Flat) (a b : FX) : Fin 4 → Flat :=
  ![op (MvPolynomial.X (.inr 0)) (C a * MvPolynomial.X (.inl 0) * MvPolynomial.X (.inr 1)),
    MvPolynomial.X (.inr 1),
    op (MvPolynomial.X (.inr 2)) (C b * MvPolynomial.X (.inl 1) * MvPolynomial.X (.inr 3)),
    MvPolynomial.X (.inr 3)]
private def shearMap (op : Flat → Flat → Flat) (a b : FX) : Flat →ₐ[FX] Flat :=
  aeval (Sum.elim (fun i => MvPolynomial.X (.inl i)) (shifted op a b))
private def shear (a b : FX) : Flat ≃ₐ[FX] Flat := by
  refine AlgEquiv.ofAlgHom (shearMap (· - ·) a b) (shearMap (· + ·) a b) ?_ ?_
  · apply algHom_ext
    rintro (i | i)
    · simp [shearMap]
    · fin_cases i <;> simp [shearMap, shifted, algebraMap_eq]
  · apply algHom_ext
    rintro (i | i)
    · simp [shearMap]
    · fin_cases i <;> simp [shearMap, shifted, algebraMap_eq]
private def indices : Indices ≃ Indices where
  toFun := Sum.elim ![Sum.inr 0, Sum.inr 1] ![Sum.inr 2, Sum.inl 0, Sum.inr 3, Sum.inl 1]
  invFun := Sum.elim ![Sum.inr 1, Sum.inr 3] ![Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inr 2]
  left_inv := by rintro (i | i) <;> fin_cases i <;> rfl
  right_inv := by rintro (i | i) <;> fin_cases i <;> rfl
private def regroup : Flat ≃ₐ[FX] Extended :=
  (renameEquiv FX indices).trans nest
private def chart (b : FX) : Extended ≃+* Extended :=
  ((nest.symm.trans (shear 1 b)).trans regroup).toRingEquiv
private def finish : Flat →+* Target :=
  (algebraMap Extended Target).comp regroup.toRingEquiv.toRingHom
private theorem finish_X (i : Indices) :
    finish (MvPolynomial.X i) = Sum.elim MvPolynomial.X (fun j => C (sliceParameter j)) (indices i) := by
  change algebraMap Extended Target (nest (renameEquiv FX indices (MvPolynomial.X i))) = _
  rw [renameEquiv_apply, rename_X, MvPolynomial.algebraMap_def]
  cases indices i <;> simp [sliceParameter]
private theorem finish_C (c : FX) : finish (C c) = C (algebraMap FX SectionField c) := by
  change algebraMap Extended Target (nest (renameEquiv FX indices (C c))) = _
  rw [renameEquiv_apply, rename_C, sumAlgEquiv_C_inl, MvPolynomial.algebraMap_def, map_C]
  rfl
private def lineMap (b : FX) : Ambient →+* Target :=
  ((algebraMap Extended Target).comp (chart b).toRingHom).comp C
private theorem lineMap_eval (b : FX) :
    lineMap b = eval₂Hom (C.comp (algebraMap FX SectionField))
      (![C (sliceParameter 2) - C (sliceParameter 0) * MvPolynomial.X 0, MvPolynomial.X 0,
         C (sliceParameter 3) - C (algebraMap FX SectionField b) * C (sliceParameter 1) * MvPolynomial.X 1,
         MvPolynomial.X 1] : Fin 4 → Target) := by
  apply MvPolynomial.ringHom_ext
  · intro c
    change finish (shear 1 b (nest.symm (C (C c)))) = _
    rw [sumAlgEquiv_symm_C_C]
    change finish (shearMap (· - ·) 1 b (C c)) = _
    rw [show shearMap (· - ·) 1 b (C c) = C c by simp [algebraMap_eq]]
    rw [finish_C, eval₂Hom_C, RingHom.comp_apply]
  · intro i
    change finish (shear 1 b (nest.symm (C (MvPolynomial.X i)))) = _
    rw [sumAlgEquiv_symm_C_X]
    change finish (shearMap (· - ·) 1 b (MvPolynomial.X (.inr i))) = _
    rw [shearMap, aeval_X, Sum.elim_inr, eval₂Hom_X']
    fin_cases i <;> simp [shifted, finish_X, finish_C, indices]
private theorem ordinate_lineMap : lineMap 0 = planeMap .ordinate := by
  change lineMap 0 = eval₂Hom (C.comp (algebraMap FX SectionField))
    (coordinates .ordinate : Fin 4 → Target)
  rw [lineMap_eval]
  apply congrArg (eval₂Hom (C.comp (algebraMap FX SectionField)))
  funext i
  fin_cases i <;> simp [coordinates, seedCoordinates, ordinateCoordinate, derivativeCoordinate] <;> rfl
private theorem mixed_lineMap : lineMap 1 = planeMap .mixed := by
  change lineMap 1 = eval₂Hom (C.comp (algebraMap FX SectionField))
    (coordinates .mixed : Fin 4 → Target)
  rw [lineMap_eval]
  apply congrArg (eval₂Hom (C.comp (algebraMap FX SectionField)))
  funext i
  fin_cases i <;> simp [coordinates, seedCoordinates, ordinateCoordinate, derivativeCoordinate]
private theorem polynomial_prime {R σ : Type} [CommRing R] (I : Ideal R) (hI : I.IsPrime) :
    (I.map (C : R →+* MvPolynomial σ R)).IsPrime := by
  let : I.IsPrime := hI
  let q : MvPolynomial σ R →+* MvPolynomial σ (R ⧸ I) :=
    MvPolynomial.map (Ideal.Quotient.mk I)
  have hq : RingHom.ker q = I.map C := by
    dsimp only [q]
    rw [MvPolynomial.ker_map, Ideal.mk_ker]
  rw [← hq]
  exact RingHom.ker_isPrime q
private theorem line_transport (b : FX) (I : Ideal Ambient) (hI : I.IsPrime) :
    I.map (lineMap b) = ⊤ ∨
      (I.map (lineMap b)).IsPrime ∧ (I.map (lineMap b)).comap (lineMap b) = I := by
  let C₀ : Ambient →+* Extended := C
  let e := chart b
  let L := algebraMap Extended Target
  let E := I.map C₀
  let J := E.map e.toRingHom
  let S : Submonoid Extended := (nonZeroDivisors Coefficients).map C
  have hE : E.IsPrime := polynomial_prime I hI
  have hEback : E.comap C₀ = I := by
    ext p
    constructor
    · intro hp
      change C p ∈ I.map C₀ at hp
      simpa using (MvPolynomial.mem_map_C_iff.mp hp 0)
    · exact Ideal.mem_map_of_mem C₀
  have hJ : J.IsPrime := by
    change (E.map (e : Extended →+* Extended)).IsPrime
    rw [Ideal.map_comap_of_equiv e]
    exact hE.comap _
  have hmap : I.map (lineMap b) = J.map L := by
    change I.map ((L.comp e.toRingHom).comp C₀) = _
    rw [← Ideal.map_map, ← Ideal.map_map]
  rw [hmap]
  by_cases ht : J.map L = ⊤
  · exact Or.inl ht
  have hd := (IsLocalization.map_algebraMap_ne_top_iff_disjoint S Target J).mp ht
  refine Or.inr ⟨IsLocalization.isPrime_of_isPrime_disjoint S Target J hJ hd, ?_⟩
  have hback : (J.map L).comap L = J :=
    IsLocalization.under_map_of_isPrime_disjoint S Target hJ hd
  change (J.map L).comap ((L.comp e.toRingHom).comp C₀) = I
  rw [← Ideal.comap_comap, ← Ideal.comap_comap, hback]
  have heback : J.comap e.toRingHom = E := Ideal.comap_map_of_bijective _ e.bijective
  rw [heback, hEback]
theorem proof : K1_14_2_2_2_4.c1 := by
  constructor
  · intro I hI
    rw [← ordinate_lineMap]
    exact line_transport 0 I hI
  · intro I hI
    rw [← mixed_lineMap]
    exact line_transport 1 I hI
end
end K1_14_2_2_2_4_1
end
section
set_option backward.isDefEq.respectTransparency false
namespace K1_14_2_2_2_3
noncomputable section
open K1_14 K1_14_2 K1_14_3_2
open scoped BigOperators
private def lastEquiv (F : Type*) [CommRing F] (n : ℕ) :
    Polynomial (MvPolynomial (Fin n) F) ≃+* MvPolynomial (Fin (n + 1)) F :=
  (MvPolynomial.optionEquivLeft F (Fin n)).symm.toRingEquiv.trans
    (MvPolynomial.renameEquiv F (finSuccEquivLast (n := n)).symm).toRingEquiv
private theorem lastEquiv_X (F : Type*) [CommRing F] (n : ℕ) :
    lastEquiv F n Polynomial.X = MvPolynomial.X (Fin.last n) := by
  change MvPolynomial.rename _ ((MvPolynomial.optionEquivLeft F (Fin n)).symm Polynomial.X) = _
  simp
private theorem lastEquiv_C (F : Type*) [CommRing F] (n : ℕ)
    (a : MvPolynomial (Fin n) F) :
    lastEquiv F n (Polynomial.C a) = MvPolynomial.rename Fin.castSucc a := by
  have h : (MvPolynomial.optionEquivLeft F (Fin n)).symm (Polynomial.C a) =
      MvPolynomial.rename some a := by
    change (Polynomial.aevalTower (MvPolynomial.rename some) (MvPolynomial.X none))
      (Polynomial.C a) = _
    simp
  change MvPolynomial.rename _
    ((MvPolynomial.optionEquivLeft F (Fin n)).symm (Polynomial.C a)) = _
  have he : (finSuccEquivLast (n := n)).symm ∘ some = Fin.castSucc := by
    funext i
    simp
  rw [h, MvPolynomial.rename_rename, he]
private theorem castLE_succ (n : ℕ) :
    (Fin.castLE (Nat.le_succ n) : Fin n → Fin (n + 1)) = Fin.castSucc := by
  funext i
  apply Fin.ext
  rfl
def jetEquiv : Jet ≃+* Ambient :=
  (Polynomial.mapEquiv (lastEquiv FX 2)).trans (lastEquiv FX 3)
theorem jetEquiv_apply (P : Jet) : jetEquiv P = toJet P := by
  have hroot : (lastEquiv FX 2).toRingHom = toRoot := by
    apply Polynomial.ringHom_ext
    · intro a
      simpa [toRoot, rootSeeds, castLE_succ] using lastEquiv_C FX 2 a
    · simpa [toRoot, Polynomial.coe_eval₂RingHom] using lastEquiv_X FX 2
  have hjet : jetEquiv.toRingHom = toJet := by
    apply Polynomial.ringHom_ext
    · intro a
      change lastEquiv FX 3 ((Polynomial.C a).map (lastEquiv FX 2).toRingHom) =
        toJet (Polynomial.C a)
      rw [Polynomial.map_C, lastEquiv_C, hroot]
      simp [toJet, rootIncl, castLE_succ]
    · change lastEquiv FX 3 (Polynomial.X.map (lastEquiv FX 2).toRingHom) =
        toJet Polynomial.X
      rw [Polynomial.map_X, lastEquiv_X]
      simp [toJet]
  exact RingHom.congr_fun hjet P
private theorem maximal_height (F : Type*) [Field F] (n : ℕ)
    (m : Ideal (MvPolynomial (Fin n) F)) [m.IsMaximal] : m.height = n := by
  induction n with
  | zero =>
    have hd : ringKrullDim (MvPolynomial (Fin 0) F) = 0 := by
      rw [ringKrullDim_eq_of_ringEquiv (MvPolynomial.isEmptyRingEquiv F (Fin 0)),
        ringKrullDim_eq_zero_of_field]
    have h := Ideal.height_le_ringKrullDim_of_isPrime (I := m)
    rw [hd] at h
    exact le_antisymm (by exact_mod_cast h) (by simp)
  | succ n ih =>
    let e := (MvPolynomial.finSuccEquiv F n).toRingEquiv
    let M := m.map e
    have : M.IsMaximal := Ideal.map_isMaximal_of_equiv e
    let p := M.comap (Polynomial.C : MvPolynomial (Fin n) F →+* _)
    have : p.IsMaximal :=
      Polynomial.isMaximal_comap_C_of_isJacobsonRing M
    have : M.LiesOver p := ⟨rfl⟩
    rw [← e.height_map m, Polynomial.height_eq_height_add_one p M, ih p]
    simp
private theorem isolating_maximal {R : Type*} [CommRing R] [IsNoetherianRing R]
    [IsJacobsonRing R] {J I : Ideal R} (hI : I ∈ J.minimalPrimes) :
    ∃ m : Ideal R, m.IsMaximal ∧ I ≤ m ∧
      ∀ q ∈ J.minimalPrimes, q ≤ m → q = I := by
  classical
  let fmin := J.finite_minimalPrimes_of_isNoetherianRing
  let s := fmin.toFinset.erase I
  have hs (q : s) : ∃ x : R, x ∈ q.val ∧ x ∉ I := by
    obtain ⟨hne, hq⟩ := Finset.mem_erase.mp q.property
    have hmin : q.val ∈ J.minimalPrimes := fmin.mem_toFinset.mp hq
    by_contra! h
    exact hne (le_antisymm h (hI.2 hmin.1 h))
  choose f hf hfi using hs
  let x : R := ∏ q : s, f q
  have : I.IsPrime := hI.isPrime
  have hxI : x ∉ I := by
    intro hx
    obtain ⟨q, _, hq⟩ := Ideal.IsPrime.prod_mem_iff.mp hx
    exact hfi q hq
  have hrad : I.jacobson = I := (isJacobsonRing_iff_prime_eq.mp inferInstance) _ hI.isPrime
  have hm : ∃ m : Ideal R, m.IsMaximal ∧ I ≤ m ∧ x ∉ m := by
    by_contra! h
    apply hxI
    rw [← hrad, Ideal.jacobson, Ideal.mem_sInf]
    intro m hm
    exact h m hm.2 hm.1
  obtain ⟨m, hm, hIm, hxm⟩ := hm
  refine ⟨m, hm, hIm, fun q hq hqm => ?_⟩
  by_contra hne
  let i : s := ⟨q, Finset.mem_erase.mpr ⟨hne, fmin.mem_toFinset.mpr hq⟩⟩
  exact hxm (hqm (q.mem_of_dvd (Finset.dvd_prod_of_mem f (Finset.mem_univ i)) (hf i)))
private theorem quotient_dim_lower {a b : Ambient} {I : Ideal Ambient}
    (hI : I ∈ (Ideal.span {a, b}).minimalPrimes) :
    2 ≤ ringKrullDim (CoordinateRing I) := by
  classical
  let J : Ideal Ambient := Ideal.span {a, b}
  obtain ⟨m, hm, hIm, honly⟩ := isolating_maximal hI
  have : m.IsPrime := hm.isPrime
  have hJm : J ≤ m := hI.le.trans hIm
  let M : Ideal (Ambient ⧸ J) := m.map (Ideal.Quotient.mk J)
  let m' : PrimeSpectrum (Ambient ⧸ J) :=
    ⟨M, Ideal.isPrime_map_quotientMk_of_isPrime hJm⟩
  have henc : ({a, b} : Set Ambient).encard ≤ 2 := by
    simpa [one_add_one_eq_two] using Set.encard_insert_le ({b} : Set Ambient) a
  have hmheight : m.height = (4 : ℕ∞) := by
    simpa only [Nat.cast_ofNat] using maximal_height FX 4 m
  have hquot : (4 : ℕ∞) ≤ Ideal.height (R := Ambient ⧸ J) M + 2 := by
    rw [← hmheight]
    exact (Ideal.height_le_height_add_encard_of_subset {a, b}
      (show ({a, b} : Set Ambient) ⊆ m from Ideal.span_le.mp hJm)).trans
        (add_le_add le_rfl henc)
  have htall : 1 < Order.height m' := by
    rw [← PrimeSpectrum.height_eq_orderHeight (R := Ambient ⧸ J) m']
    by_contra! h
    have hbad : (4 : ℕ∞) ≤ 1 + 2 := hquot.trans (add_le_add h le_rfl)
    exact (by decide : ¬ (4 : ℕ∞) ≤ 1 + 2) hbad
  obtain ⟨q, p, hpq, hqm⟩ := Order.one_lt_height_iff.mp htall
  let e := J.primeSpectrumQuotientOrderIsoZeroLocus
  have hm' : (e m').val.asIdeal = m := by
    change (m.map (Ideal.Quotient.mk J)).comap (Ideal.Quotient.mk J) = m
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
      ← RingHom.ker_eq_comap_bot, J.mk_ker,
      sup_eq_left.mpr hJm]
  have habove (r : PrimeSpectrum (Ambient ⧸ J)) (hr : r ≤ m') :
      I ≤ (e r).val.asIdeal := by
    have hrm : (e r).val.asIdeal ≤ m := hm' ▸ e.monotone hr
    have : (e r).val.asIdeal.IsPrime := (e r).val.isPrime
    obtain ⟨u, hu, hule⟩ := Ideal.exists_minimalPrimes_le
      (show J ≤ (e r).val.asIdeal from (e r).property)
    exact honly u hu (hule.trans hrm) ▸ hule
  let liftPrime (r : PrimeSpectrum (Ambient ⧸ J)) (hr : r ≤ m') :
      PrimeSpectrum (CoordinateRing I) :=
    I.primeSpectrumQuotientOrderIsoZeroLocus.symm ⟨(e r).val, habove r hr⟩
  have hmono {r t : PrimeSpectrum (Ambient ⧸ J)} {hr : r ≤ m'} {ht : t ≤ m'}
      (hlt : r < t) : liftPrime r hr < liftPrime t ht :=
    I.primeSpectrumQuotientOrderIsoZeroLocus.symm.strictMono (e.strictMono hlt)
  let p₀ := liftPrime p (hpq.trans hqm).le
  let p₁ := liftPrime q hqm.le
  let p₂ := liftPrime m' le_rfl
  have h₀₁ : p₀ < p₁ := hmono (hr := (hpq.trans hqm).le) (ht := hqm.le) hpq
  have h₁₂ : p₁ < p₂ := hmono (hr := hqm.le) (ht := le_rfl) hqm
  have htall' : 1 < Order.height p₂ :=
    Order.one_lt_height_iff.mpr ⟨p₁, p₀, h₀₁, h₁₂⟩
  have htwo : (2 : ℕ∞) ≤ Order.height p₂ := by
    simpa only [one_add_one_eq_two] using (ENat.add_one_le_iff ENat.one_ne_top).mpr htall'
  exact (WithBot.coe_le_coe.mpr htwo).trans (Order.height_le_krullDim p₂)
private theorem quotient_dim_upper {a b : Ambient} (ha : a ≠ 0)
    (hcop : ∀ D : Ambient, Irreducible D → D ∣ a → ¬ D ∣ b)
    {I : Ideal Ambient} [I.IsPrime] (haI : a ∈ I) (hbI : b ∈ I) :
    ringKrullDim (CoordinateRing I) ≤ 2 := by
  have hI₀ : I ≠ ⊥ := fun h => ha (by simpa [h] using haI)
  obtain ⟨D, hD, hprime⟩ := Ideal.IsPrime.exists_mem_prime_of_ne_bot ‹I.IsPrime› hI₀
  let T : Ideal Ambient := Ideal.span {D}
  have : T.IsPrime := (Ideal.span_singleton_prime hprime.ne_zero).mpr hprime
  have hT₀ : (⊥ : Ideal Ambient) < T :=
    bot_lt_iff_ne_bot.mpr (fun h => hprime.ne_zero (Ideal.span_singleton_eq_bot.mp h))
  have hTI : T < I := by
    refine lt_of_le_of_ne ((Ideal.span_singleton_le_iff_mem I).mpr hD) ?_
    intro he
    exact hcop D hprime.irreducible
      (Ideal.mem_span_singleton.mp (he ▸ haI : a ∈ T))
      (Ideal.mem_span_singleton.mp (he ▸ hbI : b ∈ T))
  have hd : ringKrullDim Ambient = 4 := by simp [Ambient, ringKrullDim_eq_zero_of_field]
  have hbound : ringKrullDim (CoordinateRing I) + 2 ≤ 4 := by
    calc
      _ = (ringKrullDim (CoordinateRing I) + 1) + 1 := by rw [add_assoc]; norm_num
      _ ≤ ringKrullDim (CoordinateRing T) + 1 :=
        add_le_add (Ideal.ringKrullDim_quotient_succ_le_of_lt hTI) le_rfl
      _ ≤ ringKrullDim (Ambient ⧸ (⊥ : Ideal Ambient)) :=
        Ideal.ringKrullDim_quotient_succ_le_of_lt hT₀
      _ = 4 := (RingEquiv.quotientBot Ambient).ringKrullDim.trans hd
  exact (ENat.WithBot.add_le_add_natCast_right_iff (c := 2)).mp
    (by simpa only [Nat.cast_ofNat, show (2 : WithBot ℕ∞) + 2 = 4 by decide] using hbound)
theorem proof : K1_14_2_2_2.c3 := by
  classical
  intro P Q h
  let a := toJet P
  let b := toJet Q
  have ha : a ≠ 0 := by
    rw [show a = jetEquiv P from (jetEquiv_apply P).symm]
    exact map_ne_zero_iff jetEquiv jetEquiv.injective |>.mpr h.left_ne
  have hcop (D : Ambient) (hD : Irreducible D) (hDa : D ∣ a) : ¬ D ∣ b := by
    obtain ⟨d, rfl⟩ := jetEquiv.surjective D
    rw [show a = jetEquiv P from (jetEquiv_apply P).symm, map_dvd_iff] at hDa
    rw [show b = jetEquiv Q from (jetEquiv_apply Q).symm, map_dvd_iff]
    exact h.no_common d ((MulEquiv.irreducible_iff jetEquiv).mp hD) hDa
  let J : Ideal Ambient := Ideal.span {a, b}
  let fmin := J.finite_minimalPrimes_of_isNoetherianRing
  let S := fmin.toFinset
  refine ⟨S, ?_, ?_⟩
  · intro I hI
    have hmin : I ∈ J.minimalPrimes := fmin.mem_toFinset.mp hI
    have : I.IsPrime := hmin.isPrime
    have haI : a ∈ I := hmin.le (Ideal.subset_span (by simp))
    have hbI : b ∈ I := hmin.le (Ideal.subset_span (by simp))
    exact ⟨hmin.isPrime, le_antisymm (quotient_dim_upper ha hcop haI hbI)
      (quotient_dim_lower hmin), haI, hbI⟩
  · intro z R hP hQ
    let e := jetMarkHom z R
    have : (RingHom.ker e).IsPrime := RingHom.ker_isPrime e
    have hJ : J ≤ RingHom.ker e := by
      refine Ideal.span_le.mpr ?_
      intro g hg
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with rfl | rfl
      · exact (eval_toJet z R P).trans hP
      · exact (eval_toJet z R Q).trans hQ
    obtain ⟨I, hI, hIe⟩ := Ideal.exists_minimalPrimes_le hJ
    exact ⟨I, fmin.mem_toFinset.mpr hI, hIe⟩
end
end K1_14_2_2_2_3
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 8
namespace K1_14_2_2_2_1
noncomputable section
open K1_14 K1_14_2_2 K1_14_3_2 Polynomial
private def jetVariables : Jet →+* MvPolynomial (Fin 2) Seeds :=
  (MvPolynomial.finSuccEquiv Seeds 1).symm.toRingHom.comp
    (Polynomial.mapRingHom (MvPolynomial.uniqueAlgEquiv Seeds (Fin 1)).symm.toRingHom)
private theorem coeff_jetVariables (P : Jet) (d : Fin 2 →₀ ℕ) :
    (jetVariables P).coeff d = (P.coeff (d 0)).coeff (d 1) := by
  let Q := P.map (MvPolynomial.uniqueAlgEquiv Seeds (Fin 1)).symm.toRingHom
  change ((MvPolynomial.finSuccEquiv Seeds 1).symm Q).coeff d = _
  rw [← Finsupp.cons_tail d, ← MvPolynomial.finSuccEquiv_coeff_coeff,
    AlgEquiv.apply_symm_apply]
  simp only [Q, Polynomial.coeff_map]
  change ((MvPolynomial.uniqueAlgEquiv Seeds (Fin 1)).symm (P.coeff (d 0))).coeff d.tail = _
  rw [MvPolynomial.coeff_uniqueAlgEquiv_symm]
  rfl
private theorem jetVariables_injective : Function.Injective jetVariables :=
  (MvPolynomial.finSuccEquiv Seeds 1).symm.injective.comp
    (Polynomial.map_injective _ (MvPolynomial.uniqueAlgEquiv Seeds (Fin 1)).symm.injective)
def seedVariables : Jet →+* MvPolynomial (Fin 2) (MvPolynomial (Fin 2) FX) :=
  (MvPolynomial.commAlgEquiv FX (Fin 2) (Fin 2)).toRingHom.comp jetVariables
theorem coeff_seedVariables (P : Jet) (e d : Fin 2 →₀ ℕ) :
    ((seedVariables P).coeff e).coeff d = ((P.coeff (d 0)).coeff (d 1)).coeff e := by
  rw [← coeff_jetVariables]
  change ((MvPolynomial.commAlgEquiv FX (Fin 2) (Fin 2) (jetVariables P)).coeff e).coeff d =
    ((jetVariables P).coeff d).coeff e
  simp [MvPolynomial.commAlgEquiv, AddMonoidAlgebra.commAlgEquiv,
    AddMonoidAlgebra.curryAlgEquiv, AddMonoidAlgebra.curryRingEquiv,
    AddMonoidAlgebra.curryAddEquiv, AddMonoidAlgebra.coeff_domCongr]
theorem seedVariables_injective : Function.Injective seedVariables :=
  (MvPolynomial.commAlgEquiv FX (Fin 2) (Fin 2)).injective.comp jetVariables_injective
def jetDegree (P : Jet) : ℕ := (jetVariables P).totalDegree
def seedDegree (P : Jet) : ℕ := (seedVariables P).totalDegree
theorem jetDegree_mul {P Q : Jet} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    jetDegree (P * Q) = jetDegree P + jetDegree Q := by
  unfold jetDegree
  rw [map_mul, MvPolynomial.totalDegree_mul_of_isDomain
    ((map_ne_zero_iff _ jetVariables_injective).mpr hP)
    ((map_ne_zero_iff _ jetVariables_injective).mpr hQ)]
theorem seedDegree_mul {P Q : Jet} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    seedDegree (P * Q) = seedDegree P + seedDegree Q := by
  unfold seedDegree
  rw [map_mul, MvPolynomial.totalDegree_mul_of_isDomain
    ((map_ne_zero_iff _ seedVariables_injective).mpr hP)
    ((map_ne_zero_iff _ seedVariables_injective).mpr hQ)]
private theorem sum_exponents (d : Fin 2 →₀ ℕ) : (d.sum fun _ e => e) = d 1 + d 0 := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two, Nat.add_comm]
theorem jetDegree_le (P : Jet) (b : ℕ) :
    jetDegree P ≤ b ↔ ∀ j i, (P.coeff j).coeff i ≠ 0 → i+j ≤ b := by
  constructor
  · intro h j i hji
    let d : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![j, i]
    have hd : d ∈ (jetVariables P).support := by
      rw [MvPolynomial.mem_support_iff, coeff_jetVariables]
      exact hji
    have hsum := (MvPolynomial.le_totalDegree hd).trans h
    rw [sum_exponents] at hsum
    exact hsum
  · intro h
    apply Finset.sup_le
    intro d hd
    rw [sum_exponents]
    rw [MvPolynomial.mem_support_iff, coeff_jetVariables] at hd
    exact h _ _ hd
theorem seedDegree_le (P : Jet) (u : ℕ) :
    seedDegree P ≤ u ↔ ∀ j i, ((P.coeff j).coeff i).totalDegree ≤ u := by
  constructor
  · intro h j i
    apply Finset.sup_le
    intro e he
    apply (MvPolynomial.le_totalDegree (p := seedVariables P) ?_).trans h
    apply MvPolynomial.mem_support_iff.mpr
    intro hz
    let d : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![j, i]
    have hzero := congrArg (fun a : MvPolynomial (Fin 2) FX => a.coeff d) hz
    rw [coeff_seedVariables, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hzero
    exact (MvPolynomial.mem_support_iff.mp he) hzero
  · intro h
    apply Finset.sup_le
    intro e he
    obtain ⟨d, hd⟩ : ∃ d, ((seedVariables P).coeff e).coeff d ≠ 0 := by
      by_contra! hz
      apply MvPolynomial.mem_support_iff.mp he
      ext d
      rw [hz, AddMonoidAlgebra.coeff_zero]
      rfl
    rw [coeff_seedVariables] at hd
    exact (MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hd)).trans (h _ _)
theorem rowCaps_iff (P : Jet) (s : K1_14.Shape) :
    RowCaps P s ↔ jetDegree P ≤ s.B ∧ P.natDegree ≤ s.J ∧ seedDegree P ≤ s.U := by
  rw [jetDegree_le, seedDegree_le]
  constructor
  · intro h
    refine ⟨fun j i hji => (h j i hji).1, natDegree_le_iff_coeff_eq_zero.mpr ?_, ?_⟩
    · intro j hj
      apply Polynomial.ext
      intro i
      rw [coeff_zero]
      by_contra hi
      exact (Nat.not_le_of_lt hj) (h j i hi).2.1
    · intro j i
      by_cases hz : (P.coeff j).coeff i = 0
      · simp [hz]
      · exact (h j i hz).2.2
  · rintro ⟨hB, hJ, hU⟩ j i hi
    have hj : P.coeff j ≠ 0 := by intro hz; simp [hz] at hi
    exact ⟨hB j i hi, (le_natDegree_of_ne_zero hj).trans hJ, hU j i⟩
theorem jetDegree_C (f : Equation) : jetDegree (C f) = f.natDegree := by
  apply le_antisymm
  · apply (jetDegree_le _ _).mpr
    intro j i hi
    cases j with
    | zero => simpa using le_natDegree_of_ne_zero (by simpa using hi : f.coeff i ≠ 0)
    | succ j => simp at hi
  · by_cases hf : f = 0
    · simp [hf]
    · have hc : ((C f : Jet).coeff 0).coeff f.natDegree ≠ 0 := by
        simpa [coeff_natDegree] using leadingCoeff_ne_zero.mpr hf
      simpa using (jetDegree_le _ _).mp le_rfl 0 f.natDegree hc
theorem seedDegree_C (f : Equation) : seedDegree (C f) = ordinarySeedDegree f := by
  apply le_antisymm
  · apply (seedDegree_le _ _).mpr
    intro j i
    cases j with
    | zero =>
      simp only [coeff_C_zero]
      by_cases hi : f.coeff i = 0
      · simp [hi]
      · exact Finset.le_sup (f := fun y => (f.coeff y).totalDegree) (mem_support_iff.mpr hi)
    | succ j => simp
  · apply Finset.sup_le
    intro i _
    simpa using (seedDegree_le (C f) _).mp le_rfl 0 i
theorem seedDegree_seed (a : Seeds) : seedDegree (C (C a)) = a.totalDegree := by
  rw [seedDegree_C]
  by_cases ha : a = 0
  · simp [ha, ordinarySeedDegree]
  · simp [ordinarySeedDegree, support_C ha]
end
end K1_14_2_2_2_1
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 8
namespace K1_14_2_2_2_1
noncomputable section
open K1_14 K1_14_2 K1_14_2_2 K1_14_3_2 Polynomial
theorem extractSeed (P : Jet) (hP : P ≠ 0) :
    ∃ (a : Seeds) (R : Jet), P = C (C a) * R ∧
      ∀ b : Seeds, C (C b) ∣ R → IsUnit b := by
  classical
  revert hP
  refine (wellFounded_dvdNotUnit (α := Jet)).induction
    (C := fun P => P ≠ 0 → ∃ (a : Seeds) (R : Jet), P = C (C a) * R ∧
      ∀ b : Seeds, C (C b) ∣ R → IsUnit b) P ?_
  intro P ih hP
  by_cases h : ∃ b : Seeds, ¬ IsUnit b ∧ C (C b) ∣ P
  · obtain ⟨b, hb, Q, hQ⟩ := h
    have hQ0 : Q ≠ 0 := fun hz => hP (by simpa [hz] using hQ)
    have hlt : DvdNotUnit Q P :=
      ⟨hQ0, C (C b), fun hu => hb (isUnit_C.mp (isUnit_C.mp hu)), hQ.trans (mul_comm _ _)⟩
    obtain ⟨a, R, hR, hstrip⟩ := ih Q hlt hQ0
    exact ⟨b*a, R, by rw [C_mul, C_mul, mul_assoc, ← hR, ← hQ], hstrip⟩
  · exact ⟨1, P, by simp, fun b hb => by by_contra hu; exact h ⟨b, hu, hb⟩⟩
theorem exists_fixedIncl (D : Jet) (h : ¬ UsesSeed D) : ∃ G : ODE, D = fixedIncl G := by
  let e : Seeds →+* FX := MvPolynomial.eval (fun _ => 0)
  refine ⟨D.map (Polynomial.mapRingHom e), ?_⟩
  apply Polynomial.ext
  intro j
  apply Polynomial.ext
  intro i
  simp only [fixedIncl, K1_14_3.fixedEmbedding, Polynomial.coe_mapRingHom, coeff_map]
  have hzero : ((D.coeff j).coeff i).totalDegree = 0 :=
    Nat.eq_zero_of_not_pos (fun hp => h ⟨j,i,hp⟩)
  obtain hc := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hzero
  rw [hc]
  simp [e]
end
end K1_14_2_2_2_1
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 8
namespace K1_14_2_2_2_1
noncomputable section
open K1 K1_14 K1_14_2 K1_14_2_2 K1_14_2_2_2 K1_14_3_2 Polynomial
open scoped BigOperators
theorem divisor_caps {P R : Jet} {s : Shape} (hP : P ≠ 0)
    (h : RowCaps P s) (hd : R ∣ P) : RowCaps R s := by
  obtain ⟨V, hV⟩ := hd
  have hmul : R * V ≠ 0 := hV ▸ hP
  obtain ⟨hb, hj, hu⟩ := (rowCaps_iff P s).mp h
  rw [hV, jetDegree_mul (left_ne_zero_of_mul hmul) (right_ne_zero_of_mul hmul)] at hb
  rw [hV, natDegree_mul (left_ne_zero_of_mul hmul) (right_ne_zero_of_mul hmul)] at hj
  rw [hV, seedDegree_mul (left_ne_zero_of_mul hmul) (right_ne_zero_of_mul hmul)] at hu
  exact (rowCaps_iff R s).mpr ⟨by omega, by omega, by omega⟩
theorem seedContent_cap {P : Jet} {a : Seeds} {s : Shape}
    (hP : P ≠ 0) (h : RowCaps P s) (hd : C (C a) ∣ P) : a.totalDegree ≤ s.U := by
  have hu := ((rowCaps_iff _ _).mp (divisor_caps hP h hd)).2.2
  rwa [seedDegree_seed] at hu
end
end K1_14_2_2_2_1
end
section
namespace K1_14_3R
noncomputable section
open K1 K1_14 K1_14_3 Polynomial
def chainCutter (g : ClearedEquation) : Jet :=
  C (liftEquation (clearedDx g)) +
    Polynomial.X (R := Equation) * C (liftEquation g.derivative)
end
end K1_14_3R
end
section
set_option maxSynthPendingDepth 8
namespace K1_14_3R
noncomputable section
open K1 K1_14 K1_14_3 Polynomial
theorem fixed_of_no_seed (G : Jet) (hn : ¬ K1_14_2.UsesSeed G) :
    G ∈ Set.range fixedEmbedding := by
  let ev := MvPolynomial.eval (fun _ : Fin 2 => (0 : FX))
  refine ⟨G.map (Polynomial.mapRingHom ev), ?_⟩
  ext j y e
  have hd : ((G.coeff j).coeff y).totalDegree = 0 :=
    Nat.eq_zero_of_not_pos fun hp => hn ⟨j, y, hp⟩
  have he := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hd
  have hid : MvPolynomial.C (ev ((G.coeff j).coeff y)) = (G.coeff j).coeff y := by
    conv_lhs => rw [he]
    simpa [ev] using he.symm
  exact congrArg (fun a : Seeds => a.coeff e)
    (by simpa only [fixedEmbedding, Polynomial.coe_mapRingHom, coeff_map] using hid :
      (((fixedEmbedding (G.map (Polynomial.mapRingHom ev))).coeff j).coeff y) =
        (G.coeff j).coeff y)
end
end K1_14_3R
end
section
set_option maxSynthPendingDepth 8
set_option backward.isDefEq.respectTransparency false
namespace K1_14_3R
noncomputable section
open K1 K1_14 K1_14_3 Polynomial
open scoped BigOperators
private def seedValues (z : K) : Fin 2 → L :=
  ![algebraMap K L z, (algebraMap K L z) ^ p]
private def specializeSeeds (z : K) : ClearedSeeds →+* (Polynomial L) :=
  MvPolynomial.eval (fun i => C (seedValues z i))
private theorem specialize_monomial (z : K) (e : Fin 2 →₀ ℕ) (a : (Polynomial L)) :
    specializeSeeds z (MvPolynomial.monomial e a) =
      a * C (e.prod fun i n => seedValues z i ^ n) := by
  simp [specializeSeeds, MvPolynomial.eval_monomial, Finsupp.prod, map_prod, map_pow]
private theorem specialize_dxSeed (z : K) (c : ClearedSeeds) :
    specializeSeeds z (∑ e ∈ c.support, MvPolynomial.monomial e (c.coeff e).derivative) =
      (specializeSeeds z c).derivative := by
  conv_rhs => rw [c.as_sum]
  simp only [map_sum, specialize_monomial, derivative_mul, derivative_C,
    mul_zero, add_zero]
private theorem specialize_chain (g : ClearedEquation) (z : K) (T : (Polynomial L)) :
    (g.eval₂ (specializeSeeds z) T).derivative =
      (clearedDx g).eval₂ (specializeSeeds z) T +
        T.derivative * g.derivative.eval₂ (specializeSeeds z) T := by
  conv_lhs => rw [eval₂_eq_sum]
  rw [clearedDx, derivative_apply g]
  simp only [eval₂_sum, eval₂_monomial, eval₂_mul, eval₂_C, eval₂_X_pow,
    map_mul, map_natCast, specialize_dxSeed]
  simp only [Polynomial.sum, derivative_sum,
    derivative_mul, derivative_pow, Finset.sum_add_distrib, Finset.mul_sum]
  apply congrArg (_ + ·)
  apply Finset.sum_congr rfl
  intro j hj
  simp only [eval₂_natCast, map_natCast]
  ring
private theorem specialize_lift (g : ClearedEquation) (z : K) (S : (Polynomial K)) :
    atMark (liftEquation g) z S =
      algebraMap (Polynomial L) FX (g.eval₂ (specializeSeeds z) (liftPoly S)) := by
  unfold atMark liftEquation atX
  rw [coe_mapRingHom, eval₂_map, hom_eval₂]
  congr 1
  apply MvPolynomial.ringHom_ext
  · intro c
    simp [specializeSeeds, graphEval]
  · intro i
    fin_cases i <;> simp [specializeSeeds, graphEval, seedValues, seedEmbedding]
theorem chainCutter_zero {f : Equation} {g : ClearedEquation} {a : (Polynomial L)}
    (ha : IsClearing f g a) {z : K} {S : (Polynomial K)} (hzero : atMark f z S = 0) :
    jetAt (chainCutter g) z S = 0 := by
  have hg : atMark (liftEquation g) z S = 0 := by
    rw [ha.2]
    simpa [atMark, eval₂_mul] using
      mul_eq_zero_of_right ((graphEval z) (MvPolynomial.C (algebraMap (Polynomial L) FX a))) hzero
  rw [specialize_lift] at hg
  have ht : g.eval₂ (specializeSeeds z) (liftPoly S) = 0 :=
    (IsFractionRing.injective (Polynomial L) FX) (by simpa only [map_zero] using hg)
  have hd := specialize_chain g z (liftPoly S)
  rw [ht, derivative_zero] at hd
  have hn := congrArg (algebraMap (Polynomial L) FX) hd.symm
  rw [map_add, map_mul, map_zero, ← specialize_lift, ← specialize_lift] at hn
  simpa only [chainCutter, jetAt, eval₂_add, eval₂_mul, eval₂_C, eval₂_X,
    coe_eval₂RingHom, atMark, atX, liftPoly, derivative_map] using hn
end
end K1_14_3R
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 8
set_option maxHeartbeats 600000
namespace K1_14_3R
noncomputable section
open K1 K1_14 K1_14_3 Polynomial
open scoped BigOperators
private def asSeedPoly : Equation →+* MvPolynomial (Fin 2) (Polynomial FX) :=
  eval₂RingHom (MvPolynomial.map C) (MvPolynomial.C (Polynomial.X (R := FX)))
private theorem asSeedPoly_coeff (f : Equation) (e : Fin 2 →₀ ℕ) (y : ℕ) :
    ((asSeedPoly f).coeff e).coeff y = (f.coeff y).coeff e := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_add, hf, hg]
  | monomial n c =>
    simp only [asSeedPoly, coe_eval₂RingHom, eval₂_monomial, ← map_pow]
    rw [mul_comm, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map, mul_comm,
      C_mul_X_pow_eq_monomial, coeff_monomial, Finsupp.single_apply, coeff_monomial, Finsupp.single_apply]
    split <;> simp
private theorem total_asSeedPoly_le (f : Equation) (U : ℕ)
    (hs : ∀ y, (f.coeff y).totalDegree ≤ U) : (asSeedPoly f).totalDegree ≤ U := by
  apply Finset.sup_le
  intro e he
  obtain ⟨y, hy⟩ : ∃ y, ((asSeedPoly f).coeff e).coeff y ≠ 0 := by
    by_contra! hz
    exact (MvPolynomial.mem_support_iff.mp he) (Polynomial.ext (by simpa using hz))
  rw [asSeedPoly_coeff] at hy
  exact (MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hy)).trans (hs y)
private theorem seed_cap_of_dvd {f A : Equation} (hdiv : f ∣ A) (hn : A ≠ 0)
    {U : ℕ} (hA : ∀ y, (A.coeff y).totalDegree ≤ U) (y : ℕ) :
    (f.coeff y).totalDegree ≤ U := by
  have hn' : asSeedPoly A ≠ 0 := by
    intro hz
    apply hn
    ext n e
    simp [← asSeedPoly_coeff A e n, hz]
  have h := (MvPolynomial.totalDegree_le_of_dvd_of_isDomain (map_dvd asSeedPoly hdiv) hn').trans
    (total_asSeedPoly_le A U hA)
  apply Finset.sup_le
  intro e he
  apply (MvPolynomial.le_totalDegree (p := asSeedPoly f) ?_).trans h
  apply MvPolynomial.mem_support_iff.mpr
  intro hz
  exact (MvPolynomial.mem_support_iff.mp he) (by rw [← asSeedPoly_coeff, hz, coeff_zero])
private def liftSeed : ClearedSeeds →+* Seeds := MvPolynomial.map (algebraMap (Polynomial L) FX)
private theorem liftSeed_injective : Function.Injective liftSeed :=
  MvPolynomial.map_injective _ (IsFractionRing.injective (Polynomial L) FX)
private theorem liftSeed_degree (b : ClearedSeeds) :
    (liftSeed b).totalDegree = b.totalDegree := by
  unfold liftSeed MvPolynomial.totalDegree
  rw [MvPolynomial.support_map_of_injective _ (IsFractionRing.injective (Polynomial L) FX)]
private theorem lift_coeff (g : ClearedEquation) (y : ℕ) :
    (liftEquation g).coeff y = liftSeed (g.coeff y) := coeff_map _ _
private theorem clearing_coeff {f : Equation} {g : ClearedEquation} {a : (Polynomial L)}
    (ha : IsClearing f g a) (y : ℕ) :
    liftSeed (g.coeff y) = MvPolynomial.C (algebraMap (Polynomial L) FX a) * f.coeff y := by
  rw [← lift_coeff, ha.2, coeff_C_mul]
private def dxSeed (b : ClearedSeeds) : ClearedSeeds :=
  ∑ e ∈ b.support, MvPolynomial.monomial e (b.coeff e).derivative
private theorem dxSeed_degree (b : ClearedSeeds) : (dxSeed b).totalDegree ≤ b.totalDegree :=
  MvPolynomial.totalDegree_finsetSum_le fun _ he =>
    (MvPolynomial.totalDegree_monomial_le _ _).trans (MvPolynomial.le_totalDegree he)
private theorem dx_coeff (g : ClearedEquation) (y : ℕ) :
    (clearedDx g).coeff y = dxSeed (g.coeff y) := by
  classical
  unfold clearedDx
  rw [coeff_sum, Polynomial.sum_def, Finset.sum_eq_single y]
  · simp [dxSeed]
  · intro j _ hj
    exact coeff_monomial_of_ne _ (Ne.symm hj)
  · intro hy
    have hzero : g.coeff y = 0 := by simpa [Polynomial.mem_support_iff] using hy
    simp [hzero]
private theorem lift_derivative {f : Equation} {g : ClearedEquation} {a : (Polynomial L)}
    (ha : IsClearing f g a) :
    liftEquation g.derivative = C (MvPolynomial.C (algebraMap (Polynomial L) FX a)) * f.derivative := by
  have hmap : liftEquation g.derivative = (liftEquation g).derivative :=
    (derivative_map g liftSeed).symm
  rw [hmap, ha.2, derivative_mul, derivative_C, zero_mul, zero_add]
private theorem degree_scalar (x : FX) (b : Seeds) :
    (MvPolynomial.C x * b).totalDegree ≤ b.totalDegree := by
  simpa using MvPolynomial.totalDegree_mul (MvPolynomial.C x) b
theorem chainCutter_caps_of_dvd {s : Shape} {Q : Jet} (hQ : Q ≠ 0)
    (hc : RowCaps Q s) (hj : 1 ≤ s.J) {f : Equation} (hf : C f ∣ Q)
    {g : ClearedEquation} {a : (Polynomial L)} (ha : IsClearing f g a) :
    RowCaps (chainCutter g) s := by
  have hn := leadingCoeff_ne_zero.mpr hQ
  have hfQ : f ∣ Q.leadingCoeff := (C_dvd_iff_dvd_coeff _ _).mp hf Q.natDegree
  have ht : (Q.coeff Q.natDegree).coeff Q.leadingCoeff.natDegree ≠ 0 := by
    rw [coeff_natDegree, coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr hn
  have hy : f.natDegree ≤ s.B := (natDegree_le_of_dvd hfQ hn).trans
    ((Nat.le_add_right _ _).trans (hc _ _ ht).1)
  have hu (y : ℕ) : (f.coeff y).totalDegree ≤ s.U := by
    apply seed_cap_of_dvd hfQ hn _ y
    intro j
    by_cases hz : (Q.coeff Q.natDegree).coeff j = 0
    · simpa only [← coeff_natDegree, hz, MvPolynomial.totalDegree_zero] using Nat.zero_le s.U
    · exact (hc _ _ hz).2.2
  intro v y hv
  cases v with
  | zero =>
    simp only [chainCutter, coeff_add, coeff_C_zero, coeff_X_mul_zero, add_zero,
      lift_coeff, dx_coeff] at hv ⊢
    have hfy : f.coeff y ≠ 0 := by
      intro hz
      have hg : g.coeff y = 0 := liftSeed_injective (by simp [clearing_coeff ha y, hz])
      exact hv (by simp [hg, dxSeed])
    refine ⟨(le_natDegree_of_ne_zero hfy).trans hy, Nat.zero_le _, ?_⟩
    rw [liftSeed_degree]
    refine (dxSeed_degree _).trans ?_
    rw [← liftSeed_degree, clearing_coeff ha y]
    exact (degree_scalar _ _).trans (hu y)
  | succ v =>
    simp only [chainCutter, coeff_add, coeff_C_succ, coeff_X_mul, zero_add] at hv ⊢
    cases v with
    | zero =>
      rw [coeff_C_zero, lift_derivative ha, coeff_C_mul] at hv ⊢
      have hdy : f.derivative.coeff y ≠ 0 := fun hz => hv (by simp [hz])
      have hdegree := le_natDegree_of_ne_zero hdy
      have hpos : f.natDegree ≠ 0 := by
        intro hz
        exact hdy (by rw [eq_C_of_natDegree_eq_zero hz, derivative_C, coeff_zero])
      have hlt := natDegree_derivative_lt hpos
      refine ⟨by omega, hj, (degree_scalar _ _).trans ?_⟩
      rw [coeff_derivative]
      have hcast : (↑y + 1 : Seeds) = MvPolynomial.C (↑y + 1 : FX) := by simp
      rw [hcast, mul_comm]
      exact (degree_scalar _ _).trans (hu (y+1))
    | succ v => simp [coeff_C_succ] at hv
attribute [local instance] MvPolynomial.algebraMvPolynomial Polynomial.algebra
  Polynomial.isLocalization in
private theorem exists_clearing (f : Equation) : ∃ g a, IsClearing f g a := by
  let D := (nonZeroDivisors ((Polynomial L))).map (MvPolynomial.C : (Polynomial L) →+* ClearedSeeds)
  obtain ⟨⟨g, ⟨_, d, hd, rfl⟩⟩, he⟩ := IsLocalization.surj (D.map C) f
  obtain ⟨a, ha, rfl⟩ := hd
  refine ⟨g, a, mem_nonZeroDivisors_iff_ne_zero.mp ha, ?_⟩
  change f * liftEquation (C (MvPolynomial.C a)) = liftEquation g at he
  simpa [liftEquation, mul_comm] using he.symm
private theorem derivative_nonzero {f : Equation} (hd : 0 < f.natDegree)
    (hp : f.natDegree < p) (hf : f ≠ 0) : f.derivative ≠ 0 := by
  let _ : CharP FX p := charP_of_injective_algebraMap (IsFractionRing.injective (Polynomial L) FX) p
  let _ : CharP Seeds p := charP_of_injective_ringHom (f := (MvPolynomial.C : FX →+* Seeds))
    (MvPolynomial.C_injective (Fin 2) FX) p
  have hc : (f.natDegree : Seeds) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff Seeds p]
    exact fun h => (not_le_of_gt hp) (Nat.le_of_dvd hd h)
  intro hzero
  have h := congrArg (fun A : Equation => A.coeff (f.natDegree - 1)) hzero
  have hs : f.natDegree - 1 + 1 = f.natDegree := by omega
  rw [coeff_zero, coeff_derivative, ← Nat.cast_succ, Nat.succ_eq_add_one, hs, coeff_natDegree] at h
  exact mul_ne_zero (leadingCoeff_ne_zero.mpr hf) hc h
theorem chainCutter_proper {f : Equation} (hi : Irreducible f) (hd : 0 < f.natDegree)
    (hp : f.natDegree < p) {g : ClearedEquation} {a : (Polynomial L)} (ha : IsClearing f g a) :
    K1_14_3_2.ProperPair (C f) (chainCutter g) := by
  have hC : (C f : Jet) ≠ 0 := C_ne_zero.mpr hi.ne_zero
  have ha' : algebraMap (Polynomial L) FX a ≠ 0 := by
    intro hz
    exact ha.1 ((IsFractionRing.injective (Polynomial L) FX) (by simpa only [map_zero] using hz))
  have hu : IsUnit (C (MvPolynomial.C (algebraMap (Polynomial L) FX a)) : Equation) :=
    ((isUnit_iff_ne_zero.mpr ha').map (MvPolynomial.C : FX →+* Seeds)).map
      (C : Seeds →+* Equation)
  have hder := derivative_nonzero hd hp hi.ne_zero
  have hCutter : (chainCutter g).coeff 1 = liftEquation g.derivative := by
    simp [chainCutter]
  have hder' : liftEquation g.derivative ≠ 0 := by
    rw [lift_derivative ha]
    exact mul_ne_zero hu.ne_zero hder
  have hOrd : IsRelPrime f (liftEquation g.derivative) := by
    apply hi.isRelPrime_iff_not_dvd.mpr
    rw [lift_derivative ha, hu.dvd_mul_left]
    exact fun hf => (not_le_of_gt (natDegree_derivative_lt hd.ne')) (natDegree_le_of_dvd hf hder)
  refine ⟨hC, fun h => hder' (hCutter.symm.trans (by simp [h])), ?_⟩
  intro D hD hleft hright
  have hdeg : D.natDegree ≤ 0 := by simpa using natDegree_le_of_dvd hleft hC
  have heq := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hdeg)
  rw [heq] at hleft hright
  have h0 : D.coeff 0 ∣ f := by simpa using (C_dvd_iff_dvd_coeff _ _).mp hleft 0
  have h1 := (C_dvd_iff_dvd_coeff _ _).mp hright 1
  rw [hCutter] at h1
  apply hD.not_isUnit
  rw [heq]
  exact (hOrd h0 h1).map (C : Equation →+* Jet)
theorem ordinary_graph (f : Equation) (hi : Irreducible f) (hd : 0 < f.natDegree)
    (hp : f.natDegree < p) :
    ∃ g a, IsClearing f g a ∧ K1_14_3_2.ProperPair (C f) (chainCutter g) ∧
      ∀ z S, atMark f z S = 0 → jetAt (chainCutter g) z S = 0 := by
  obtain ⟨g, a, ha⟩ := exists_clearing f
  exact ⟨g, a, ha, chainCutter_proper hi hd hp ha, fun _ _ => chainCutter_zero ha⟩
end
end K1_14_3R
end
section
namespace K1_14_2_2R
noncomputable section
open K1 K1_14 K1_14_2 K1_14_2_2 Polynomial
def chainCompatible (P Q : Jet) (I : Ideal Ambient) : Prop :=
  ∀ f : Equation, Irreducible f → 0 < f.natDegree → C f ∣ P → C f ∣ Q →
    toJet (C f) ∈ I → ∀ g a, K1_14_3.IsClearing f g a →
      toJet (K1_14_3R.chainCutter g) ∈ I
end
end K1_14_2_2R
end
end
end UnitLegacyPart138
