import ProximityPrize.SubmissionLower.LegacyPart030
import ProximityPrize.SubmissionLower.LegacyPart114
import ArkLib.Data.CodingTheory.HiddenDerivative.Parameters.FirstOrder.AgreementCounting
import ArkLib.Data.CodingTheory.ReedSolomon.MutualCorrelatedAgreement.Johnson.Agreement
import ArkLib.Data.Finset.PairwiseIntersection
import ArkLib.Data.MvPolynomial.WeightAtMost
import ArkLib.Data.Polynomial.ClassicalWronskian
import ArkLib.Data.Polynomial.ResultantSpecialization
import ArkLib.ToMathlib.LinearAlgebra.FiniteDimensional
import ArkLib.ToMathlib.Polynomial.HasseTaylor.Shift
import ArkLib.ToMathlib.RingTheory.MvPolynomial.AffineDegree
import ArkLib.ToMathlib.RingTheory.MvPolynomial.AffineHilbertPolynomial
import ArkLib.ToMathlib.RingTheory.MvPolynomial.CoefficientEvaluation
import ArkLib.ToMathlib.RingTheory.MvPolynomial.MonomialMap
import ArkLib.ToMathlib.RingTheory.MvPolynomial.StandardMonomials
import Mathlib.Algebra.AffineMonoid.Basic
import Mathlib.Algebra.Algebra.Subalgebra.Tower
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.EuclideanDomain.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.Order.Monoid.Prod
import Mathlib.Algebra.Order.Sub.Prod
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
import Mathlib.Algebra.TrivSqZeroExt.Basic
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
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Data.Sym.NatCard
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Minpoly.Field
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
import Mathlib.LinearAlgebra.FreeModule.Norm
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
import Mathlib.NumberTheory.RatFunc.Ostrowski
import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.AdicCompletion.RingHom
import Mathlib.RingTheory.Adjoin.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Artinian.Algebra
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
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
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
import Mathlib.Tactic.ClearExcept
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Algebra.Squarefree.Basic
import ProximityPrize.SubmissionLower.LegacyPart156

set_option linter.all false
set_option Elab.async false

section UnitLegacyPart182
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option maxHeartbeats 1600000
namespace RetainedShortening
open K1 Polynomial
open scoped Polynomial
structure Word (A d : ℕ) (w : I → K) (s : K → (Polynomial K)) (T : Finset K) : Prop where
  distinct : Set.InjOn s (T : Set K)
  degree : ∀ z ∈ T, (s z).natDegree ≤ d
  hits : ∀ z ∈ T, ∃ B : Finset I, A ≤ B.card ∧ ∀ i ∈ B, (s z).eval (node i) = w i
end RetainedShortening
namespace CurvatureVotes
noncomputable section
open K1 Finset Polynomial RetainedShortening
open scoped BigOperators
def VoteScale (A d k : ℕ) : Prop :=
  262144≤k*(A-d) ∨ (k=5 ∧ 4*262144≤25*(A-d))
private theorem side_product {h m L n : ℕ} (total : h+m=n) (room : 2*L≤n) (hit : h≤L) :
    h*m≤L*(n-L) := by
  obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le hit
  obtain ⟨y,hy⟩ := Nat.exists_eq_add_of_le (by omega : L≤m)
  have hn : n-L=h+y := by omega
  rw [hn,hy,hx]
  nlinarith [Nat.zero_le (x*y)]
theorem minority_count {A d w s T} (W : Word A d w s T) {L k : ℕ}
    (hd : d<A) (scale : VoteScale A d k)
    (minor : ∀ i : I,
      (T.filter fun z => (s z).eval (node i)=w i).card≤L ∨
      (T.filter fun z => (s z).eval (node i)≠w i).card≤L) :
    T.card≤k*L+1 := by
  classical
  let H (z : K) (i : I) := (s z).eval (node i)=w i
  let hits (z : K) := univ.filter (H z)
  have many (z) (hz : z∈T) : A≤(hits z).card := by
    obtain ⟨B,hB,hw⟩ := W.hits z hz
    exact hB.trans (card_le_card fun i hi => mem_filter.mpr ⟨mem_univ _,hw i hi⟩)
  have pair (z) (hz : z∈T) (y) (hy : y∈T) (ne : z≠y) :
      A-d ≤ (hits z \ hits y).card := by
    have nd : s z-s y ≠ 0 := sub_ne_zero.mpr fun h => ne (W.distinct hz hy h)
    have same := FrobeniusLocator.Strata.root_nodes_card_le node
      ProximityPrize.Benchmark.IRSProfile.domain.injective (s z-s y) nd (hits z ∩ hits y) (by
        intro i hi
        have hz' : (s z).eval (node i)=w i := (mem_filter.mp (mem_inter.mp hi).1).2
        have hy' : (s y).eval (node i)=w i := (mem_filter.mp (mem_inter.mp hi).2).2
        simp [eval_sub,hz',hy'])
    have deg := (natDegree_sub_le _ _).trans (max_le (W.degree _ hz) (W.degree _ hy))
    have split := card_sdiff_add_card_inter (hits z) (hits y)
    have h := many z hz
    omega
  let count (z y : K) := ∑ i : I, (if H z i then 1 else 0)*(if H y i then 0 else 1 : ℕ)
  have cv (z y) : count z y = (hits z \ hits y).card := by
    have eq : hits z \ hits y = univ.filter fun i => H z i ∧ ¬ H y i := by
      ext i; simp [hits]
    rw [eq,card_filter]
    apply sum_congr rfl
    intro i _
    by_cases hz : H z i <;> by_cases hy : H y i <;> simp [hz,hy]
  have row (z) (hz : z∈T) : (T.card-1)*(A-d) ≤ ∑ y∈T,count z y := by
    calc
      _ = ∑ _y∈T.erase z, (A-d) := by simp [card_erase_of_mem hz]
      _ ≤ ∑ y∈T.erase z,count z y := sum_le_sum fun y hy => (pair z hz y
        (mem_of_mem_erase hy) (ne_of_mem_erase hy).symm).trans_eq (cv z y).symm
      _ ≤ _ := sum_le_sum_of_subset (erase_subset _ _)
  have upper (i : I) : (∑ z∈T, if H z i then 1 else 0) *
        (∑ y∈T, if H y i then 0 else 1 : ℕ) ≤ T.card*L := by
    have hc := card_le_card (filter_subset (fun z => H z i) T)
    have mc := card_le_card (filter_subset (fun z => ¬ H z i) T)
    rcases minor i with h|h
    · change (T.filter fun z => H z i).card≤L at h
      rw [card_filter] at h mc
      simp only [ite_not] at mc
      simpa only [Nat.mul_comm T.card] using Nat.mul_le_mul h mc
    · change (T.filter fun z => ¬H z i).card≤L at h
      rw [card_filter] at h hc
      simp only [ite_not] at h
      exact Nat.mul_le_mul hc h
  have full (C : ℕ) (hu : ∀ i : I, (∑ z∈T, if H z i then 1 else 0) *
        (∑ y∈T, if H y i then 0 else 1 : ℕ) ≤ C) :
        T.card*((T.card-1)*(A-d)) ≤ 262144*C := calc
    _ = ∑ _z∈T, (T.card-1)*(A-d) := by simp
    _ ≤ ∑ z∈T, ∑ y∈T, count z y := sum_le_sum row
    _ = ∑ i : I, (∑ z∈T, if H z i then 1 else 0) *
        (∑ y∈T, if H y i then 0 else 1 : ℕ) := by
      unfold count
      simp_rw [show ∀ z, (∑ y∈T, ∑ i : I, (if H z i then 1 else 0)*
          (if H y i then 0 else 1 : ℕ)) = _ from fun z => sum_comm]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul_sum]
    _ ≤ ∑ _i : I, C := sum_le_sum fun i _ => hu i
    _ = _ := by simp
  rcases scale with scale | ⟨rfl,scale⟩
  ·
    by_cases empty : T.card=0
    · omega
    have h := (full _ upper).trans (Nat.mul_le_mul_right (T.card*L) scale)
    have rearranged : T.card*((T.card-1)*(A-d)) ≤ T.card*((k*L)*(A-d)) := by
      simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h
    have step := Nat.le_of_mul_le_mul_left rearranged (by omega : 0<T.card)
    have last := Nat.le_of_mul_le_mul_right step (by omega : 0<A-d)
    omega
  · by_contra! bad
    have hr : 2*L≤T.card := by omega
    have hu (i : I) : (∑ z∈T, if H z i then 1 else 0) *
        (∑ y∈T, if H y i then 0 else 1 : ℕ) ≤ L*(T.card-L) := by
      let h := T.filter fun z => H z i
      let m := T.filter fun z => ¬H z i
      have eqn : h.card + m.card=T.card := by
        dsimp [h,m]; exact card_filter_add_card_filter_not ..
      have side : h.card*m.card≤L*(T.card-L) := by
        rcases minor i with hit|miss
        · exact side_product eqn hr hit
        · rw [Nat.mul_comm]
          exact side_product ((Nat.add_comm ..).trans eqn) hr miss
      simpa only [h,m,card_filter,ite_not] using side
    have counted := full _ hu
    let t := T.card-(5*L+2)
    have eqn : T.card=5*L+2+t := by dsimp [t]; omega
    have lt : 25*(L*(T.card-L)) < 4*(T.card*(T.card-1)) := by
      rw [show T.card-L=4*L+2+t by omega,show T.card-1=5*L+1+t by omega,eqn]
      nlinarith [Nat.zero_le (L*t),Nat.zero_le (t*t)]
    have left := Nat.mul_lt_mul_of_pos_right lt (by omega : 0<A-d)
    have right := Nat.mul_le_mul_right (L*(T.card-L)) scale
    nlinarith only [left,right,Nat.mul_le_mul_left 4 counted]
end
end CurvatureVotes
namespace ProximityPrize.SubmissionLower.MatrixRootMultiplicity
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K] [DecidableEq K]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
theorem pow_card_dvd_det_of_eval_columns_eq_zero
    (M : Matrix ι ι (Polynomial K)) (alpha : K) (columns : Finset ι)
    (hzero : ∀ j ∈ columns, ∀ i, (M i j).eval alpha = 0) :
    (Polynomial.X - Polynomial.C alpha) ^ columns.card ∣ M.det := by
  classical
  rw [Matrix.det_apply']
  apply Finset.dvd_sum
  intro permutation _
  have hpart :
      (∏ j ∈ columns, (Polynomial.X - Polynomial.C alpha)) ∣
        ∏ j ∈ columns, M (permutation j) j := by
    apply Finset.prod_dvd_prod_of_dvd
    intro j hj
    exact Polynomial.dvd_iff_isRoot.mpr (hzero j hj (permutation j))
  have hfull :
      (∏ j ∈ columns, M (permutation j) j) ∣
        ∏ j : ι, M (permutation j) j :=
    Finset.prod_dvd_prod_of_subset columns Finset.univ
      (fun j => M (permutation j) j) (Finset.subset_univ columns)
  have hproduct :
      (Polynomial.X - Polynomial.C alpha) ^ columns.card ∣
        ∏ j : ι, M (permutation j) j := by
    simpa using hpart.trans hfull
  exact dvd_mul_of_dvd_right hproduct _
theorem pow_corank_dvd_det
    (M : Matrix ι ι (Polynomial K)) (alpha : K) :
    (Polynomial.X - Polynomial.C alpha) ^
        (Fintype.card ι - ((Polynomial.evalRingHom alpha).mapMatrix M).rank) ∣
      M.det := by
  classical
  let evalMatrix : Matrix ι ι (Polynomial K) →+* Matrix ι ι K :=
    (Polynomial.evalRingHom alpha).mapMatrix
  let constMatrix : Matrix ι ι K →+* Matrix ι ι (Polynomial K) :=
    (Polynomial.C : K →+* Polynomial K).mapMatrix
  let evaluated : Matrix ι ι K := evalMatrix M
  obtain ⟨V, U, e, hV, hU, hnormal⟩ := Matrix.exists_rank_normal_form evaluated
  let transformed : Matrix ι ι (Polynomial K) := constMatrix V * M * constMatrix U
  have heval_const (B : Matrix ι ι K) : evalMatrix (constMatrix B) = B := by
    ext i j
    simp [evalMatrix, constMatrix, RingHom.mapMatrix_apply, Matrix.map_apply]
  have heval : evalMatrix transformed =
      (Matrix.fromBlocks 1 0 0 0).submatrix e e := by
    change evalMatrix (constMatrix V * M * constMatrix U) = _
    rw [map_mul, map_mul, heval_const, heval_const]
    exact hnormal
  let zeroEmbedding : Fin (Fintype.card ι - evaluated.rank) ↪ ι := {
    toFun := fun j => e.symm (Sum.inr j)
    inj' := by
      intro i j hij
      exact Sum.inr.inj (e.symm.injective hij)
  }
  let zeroColumns : Finset ι := Finset.univ.map zeroEmbedding
  have hcard : zeroColumns.card = Fintype.card ι - evaluated.rank := by
    simp [zeroColumns]
  have hzero : ∀ j ∈ zeroColumns, ∀ i, (transformed i j).eval alpha = 0 := by
    intro j hj i
    obtain ⟨j0, _, rfl⟩ := Finset.mem_map.mp hj
    change evalMatrix transformed i (e.symm (Sum.inr j0)) = 0
    rw [heval]
    simp only [Matrix.submatrix_apply, Equiv.apply_symm_apply]
    cases e i <;> rfl
  have hVdet : IsUnit (constMatrix V).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (hV.map constMatrix)
  have hUdet : IsUnit (constMatrix U).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (hU.map constMatrix)
  have hdiv := pow_card_dvd_det_of_eval_columns_eq_zero
    transformed alpha zeroColumns hzero
  rw [hcard] at hdiv
  change (Polynomial.X - Polynomial.C alpha) ^
      (Fintype.card ι - evaluated.rank) ∣
        (constMatrix V * M * constMatrix U).det at hdiv
  rw [Matrix.det_mul, Matrix.det_mul] at hdiv
  exact hVdet.dvd_mul_left.mp (hUdet.dvd_mul_right.mp hdiv)
theorem corank_le_rootMultiplicity_det
    (M : Matrix ι ι (Polynomial K)) (alpha : K) (hdet : M.det ≠ 0) :
    Fintype.card ι - ((Polynomial.evalRingHom alpha).mapMatrix M).rank ≤
      M.det.rootMultiplicity alpha := by
  exact (Polynomial.le_rootMultiplicity_iff hdet).mpr
    (pow_corank_dvd_det M alpha)
theorem sum_rootMultiplicity_le_natDegree
    (P : Polynomial K) (points : Finset K) :
    (∑ alpha ∈ points, P.rootMultiplicity alpha) ≤ P.natDegree := by
  classical
  have hselected :
      (∑ alpha ∈ points, Multiset.count alpha P.roots) ≤ P.roots.card := by
    let all := points ∪ P.roots.toFinset
    calc
      (∑ alpha ∈ points, Multiset.count alpha P.roots) ≤
          ∑ alpha ∈ all, Multiset.count alpha P.roots :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_union_left) (by simp)
      _ = ∑ alpha ∈ P.roots.toFinset, Multiset.count alpha P.roots := by
        symm
        apply Finset.sum_subset (Finset.subset_union_right)
        intro alpha _ hnot
        exact Multiset.count_eq_zero.mpr (by simpa using hnot)
      _ = P.roots.card := Multiset.toFinset_sum_count_eq P.roots
  calc
    (∑ alpha ∈ points, P.rootMultiplicity alpha) =
        ∑ alpha ∈ points, Multiset.count alpha P.roots := by
      apply Finset.sum_congr rfl
      intro alpha _
      exact (Polynomial.count_roots P).symm
    _ ≤ P.roots.card := hselected
    _ ≤ P.natDegree := Polynomial.card_roots' P
theorem sylvester_corank_le_rootMultiplicity_resultant
    (P Q : Polynomial (Polynomial K)) (m n : ℕ) (alpha : K)
    (hresultant : Polynomial.resultant P Q m n ≠ 0) :
    m + n - (Polynomial.sylvester
      (P.map (Polynomial.evalRingHom alpha))
      (Q.map (Polynomial.evalRingHom alpha)) m n).rank ≤
      (Polynomial.resultant P Q m n).rootMultiplicity alpha := by
  simpa only [Fintype.card_fin, Polynomial.resultant,
    ← Polynomial.sylvester_map_map] using
    corank_le_rootMultiplicity_det (Polynomial.sylvester P Q m n) alpha hresultant
theorem sum_sylvester_coranks_le_resultant_natDegree
    (P Q : Polynomial (Polynomial K)) (m n : ℕ) (points : Finset K)
    (hresultant : Polynomial.resultant P Q m n ≠ 0) :
    (∑ alpha ∈ points, (m + n - (Polynomial.sylvester
      (P.map (Polynomial.evalRingHom alpha))
      (Q.map (Polynomial.evalRingHom alpha)) m n).rank)) ≤
      (Polynomial.resultant P Q m n).natDegree := by
  calc
    _ ≤ ∑ alpha ∈ points, (Polynomial.resultant P Q m n).rootMultiplicity alpha :=
      Finset.sum_le_sum fun alpha _ =>
        sylvester_corank_le_rootMultiplicity_resultant P Q m n alpha hresultant
    _ ≤ (Polynomial.resultant P Q m n).natDegree :=
      sum_rootMultiplicity_le_natDegree (Polynomial.resultant P Q m n) points
end
end ProximityPrize.SubmissionLower.MatrixRootMultiplicity
noncomputable section
namespace CurvatureSquares
open Polynomial Finset
open scoped Polynomial BigOperators
open ProximityPrize.SubmissionLower.MatrixRootMultiplicity
def mulBox {L : Type} [Field L] (h : (Polynomial L)) (k n : ℕ)
    (fit : h≠0 → h.natDegree+k≤n) : degreeLT L k →ₗ[L] degreeLT L n where
  toFun u := ⟨h*(u:(Polynomial L)),by
    by_cases zero : h=0
    · simp [zero]
    by_cases uz : (u:(Polynomial L))=0
    · simp [uz]
    have hu := (natDegree_lt_iff_degree_lt uz).mpr (mem_degreeLT.mp u.2)
    apply mem_degreeLT.mpr
    apply (natDegree_lt_iff_degree_lt (mul_ne_zero zero uz)).mp
    rw [natDegree_mul zero uz]; have := fit zero; omega⟩
  map_add' a b := by ext1; exact mul_add ..
  map_smul' a b := by ext1; exact mul_smul_comm ..
theorem cofactor_corank {L : Type} [Field L] [DecidableEq L] (h t : (Polynomial L)) {r e : ℕ}
    (hr : 0<r) (dt : t.natDegree≤e) (fit : (h^2*t).natDegree≤r) :
    (r-e+1)/2 ≤ r+(r-1)-(sylvester (h^2*t) (h^2*t).derivative r (r-1)).rank := by
  classical
  let f:=h^2*t
  let g:=f.derivative
  by_cases zero : f=0
  · change _≤r+(r-1)-(sylvester f f.derivative r (r-1)).rank
    have hz : sylvester (0:(Polynomial L)) 0 r (r-1)=0 := by
      ext i j; cases j using Fin.addCases <;> simp [sylvester]
    rw [zero,derivative_zero,hz,Matrix.rank_zero]; omega
  have hn : h≠0 := fun h => zero (by simp [f,h])
  have tn : t≠0 := fun h => zero (by simp [f,h])
  let D:=h*t
  have dn : D≠0 := mul_ne_zero hn tn
  have df : f.natDegree=2*h.natDegree+t.natDegree := by
    rw [show f=h^2*t from rfl,natDegree_mul (pow_ne_zero _ hn) tn,natDegree_pow]
  have dD : D.natDegree=h.natDegree+t.natDegree := natDegree_mul hn tn
  let s:=D.natDegree
  let k:=r-s
  have ds : f.natDegree≤r := fit
  have gd : g.natDegree≤r-1 := (natDegree_derivative_le f).trans (Nat.sub_le_sub_right ds 1)
  have divides : h∣g := by
    refine ⟨2*h.derivative*t+h*t.derivative,?_⟩
    dsimp [f,g]; rw [derivative_mul,pow_two,derivative_mul]; ring
  obtain ⟨a,da⟩:=divides
  let S:=sylvesterMap f g ds gd
  let U:=mulBox D k r (fun _ => by dsimp [k,s]; omega)
  let V:=mulBox (-a) k (r-1) (fun ne => by
    have an : a≠0 := fun hz => ne (by simp [hz])
    have eq := natDegree_mul hn an
    rw [←da] at eq
    have gt : f.natDegree≠0 := by
      intro zz
      have zf : g=0 := by change f.derivative=0; conv_lhs => rw [eq_C_of_natDegree_eq_zero zz,derivative_C]
      exact (mul_ne_zero hn an) (da ▸ zf)
    have lt := natDegree_derivative_lt gt
    change g.natDegree<f.natDegree at lt
    rw [natDegree_neg]; dsimp [k,s]; omega)
  let lift:=U.prod V
  have inKer (u : degreeLT L k) : lift u∈LinearMap.ker S := by
    apply LinearMap.mem_ker.mpr
    apply Subtype.ext
    change f*((-a)*(u:(Polynomial L)))+g*(D*(u:(Polynomial L)))=0
    rw [da]; dsimp [f,D]; ring
  let Kmap:=lift.codRestrict (LinearMap.ker S) inKer
  have inject : Function.Injective Kmap := by
    intro x y hxy
    apply Subtype.ext
    exact mul_left_cancel₀ dn (congrArg (fun v : LinearMap.ker S => (v.val.1 : (Polynomial L))) hxy)
  have : FiniteDimensional L (degreeLT L r) := Module.Finite.of_basis (degreeLT.basis L r)
  have : FiniteDimensional L (degreeLT L (r-1)) := Module.Finite.of_basis (degreeLT.basis L (r-1))
  have hk := LinearMap.finrank_le_finrank_of_injective (f:=Kmap) inject
  have dim (q : ℕ) : Module.finrank L (degreeLT L q)=q := by
    simpa using Module.finrank_eq_card_basis (degreeLT.basis L q)
  rw [dim] at hk
  have rank := S.finrank_range_add_finrank_ker
  rw [Module.finrank_prod,dim,dim] at rank
  have eq : (sylvester f g r (r-1)).rank=Module.finrank L (LinearMap.range S) := by
    let dom := ((degreeLT.basis L r).prod (degreeLT.basis L (r-1))).reindex finSumFinEquiv
    rw [Matrix.rank_eq_finrank_range_toLin _ (degreeLT.basis L _) dom,
      ← toMatrix_sylvesterMap' f g ds gd, Matrix.toLin_toMatrix]
  change _ ≤ r+(r-1)-(sylvester f g r (r-1)).rank
  rw [eq]; dsimp [k,s] at hk; omega
theorem square_corank {L : Type} [Field L] [DecidableEq L] (h : (Polynomial L)) {r : ℕ}
    (hr : 0<r) (fit : (h^2).natDegree≤r) :
    (r+1)/2 ≤ r+(r-1)-(sylvester (h^2) (h^2).derivative r (r-1)).rank := by
  simpa using cofactor_corank (e:=0) h 1 hr (by simp) (by simpa using fit)
theorem square_fibres {L : Type} [Field L] [DecidableEq L]
    (Q : Polynomial (Polynomial L)) {r v : ℕ} (hr : 0<r) (d : Q.natDegree≤r)
    (seed : ∀ i,(Q.coeff i).natDegree≤v)
    (sep : Q.resultant Q.derivative r (r-1)≠0) (T : Finset L)
    (square : ∀ z∈T, ∃ h:(Polynomial L), Q.map (evalRingHom z)=h^2) :
    T.card≤4*v := by
  have each (z) (hz : z∈T) : (r+1)/2 ≤ r+(r-1)-
      (sylvester (Q.map (evalRingHom z)) (Q.derivative.map (evalRingHom z)) r (r-1)).rank := by
    obtain ⟨h,hh⟩ := square z hz
    have fit : (h^2).natDegree≤r := by rw [← hh]; exact natDegree_map_le.trans d
    have hcor := square_corank h hr fit
    rw [← hh,derivative_map] at hcor
    exact hcor
  have bound := Finset.sum_le_sum each
  simp only [sum_const,nsmul_eq_mul] at bound
  have upper := sum_sylvester_coranks_le_resultant_natDegree Q Q.derivative r (r-1) T sep
  have fee := Polynomial.natDegree_resultant_le_of_coeff_natDegree_le Q Q.derivative r (r-1) v v seed (fun i => by
    rw [coeff_derivative, mul_comm]
    rw [show ((i:(Polynomial L))+1)=C ((i:L)+1) by simp]
    exact (natDegree_C_mul_le ..).trans (seed _))
  have hh : T.card*((r+1)/2) ≤ r*v+(r-1)*v := (bound.trans upper).trans (fee.trans_eq (Nat.add_comm ..))
  have ceil : r≤2*((r+1)/2) := by omega
  have less : r-1≤r := Nat.sub_le _ _
  have a := Nat.mul_le_mul_left T.card ceil
  have b := Nat.mul_le_mul_right v less
  have rr : T.card*r≤4*v*r := by nlinarith only [a,b,hh]
  exact Nat.le_of_mul_le_mul_right rr hr
end CurvatureSquares
end
noncomputable section
namespace CurvatureSquares
open K1 K1_14 Polynomial Finset RetainedShortening CurvatureVotes
open scoped BigOperators Polynomial Classical
variable {F : Type} [Field F]
abbrev Bi (F : Type) [Field F] := Polynomial (Polynomial F)
def height (Q : Bi F) : ℕ := (Bivariate.swap Q).natDegree
theorem coeff_swap {R : Type} [CommRing R] (Q : Polynomial (Polynomial R)) (i j : ℕ) :
    ((Bivariate.swap Q).coeff i).coeff j=(Q.coeff j).coeff i := by
  induction Q using Polynomial.induction_on' with
  | add f g hf hg => simp [hf,hg]
  | monomial n a =>
    rw [Bivariate.swap_monomial,coeff_mul_C,coeff_map,C_mul_X_pow_eq_monomial]
    by_cases h : n=j <;> simp [coeff_monomial,h]
theorem coeff_height (Q : Bi F) (i : ℕ) : (Q.coeff i).natDegree≤height Q := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [← coeff_swap Q, coeff_eq_zero_of_natDegree_lt hj, coeff_zero]
private theorem factor_height {A B : Bi F} (hn : A*B≠0) :
    height (A*B)=height A+height B := by
  have hA := left_ne_zero_of_mul hn
  have hB := right_ne_zero_of_mul hn
  unfold height
  rw [map_mul,natDegree_mul ((map_ne_zero_iff _ Bivariate.swap.injective).mpr hA)
    ((map_ne_zero_iff _ Bivariate.swap.injective).mpr hB)]
private theorem square_div {L : Type} [Field L] {x y : (Polynomial L)} (h : x^2 ∣ y^2) : x ∣ y :=
  (IsIntegrallyClosed.pow_dvd_pow_iff (by decide : (2:ℕ)≠0)).mp h
private theorem cancel_sq {L : Type} [Field L] [IsAlgClosed L]
    (c : L) (h w q : (Polynomial L)) (hc : c≠0) (hh : h≠0)
    (eq : C c*h^2*q=w^2) : ∃ s:(Polynomial L), q=s^2 := by
  obtain ⟨r,rc⟩ := IsAlgClosed.exists_pow_nat_eq (k:=L) c (n:=2) (by decide)
  have rn : r≠0 := by intro hz; simp [hz] at rc; exact hc rc.symm
  let D := C r*h
  have dn : D≠0 := mul_ne_zero (C_ne_zero.mpr rn) hh
  have sqD : D^2=C c*h^2 := by
    exact (mul_pow (C r) h 2).trans (by rw [← C_pow,rc])
  have he : D^2*q=w^2 := by rw [sqD]; exact eq
  have dv : D^2∣w^2 := ⟨q,he.symm⟩
  have divides : D∣w := square_div dv
  obtain ⟨v,hv⟩ := divides
  refine ⟨v,?_⟩
  have eq2 : D^2*q=D^2*v^2 := he.trans ((congrArg (fun x:(Polynomial L) => x^2) hv).trans (mul_pow D v 2))
  exact mul_left_cancel₀ (pow_ne_zero _ dn) eq2
theorem squareclass_count {L : Type} [Field L] [IsAlgClosed L] [DecidableEq L]
    (D H R : Bi L) (c : (Polynomial L)) (hn : D≠0) (fac : D=C c*H^2*R)
    (hr : 0<R.natDegree) (sep : R.resultant R.derivative R.natDegree (R.natDegree-1)≠0)
    (T : Finset L) (marks : ∀ z∈T,∃ w:(Polynomial L),D.map (evalRingHom z)=w^2) :
    T.card≤4*height D := by
  classical
  have prod : C c*H^2*R≠0 := fac ▸ hn
  have hch := left_ne_zero_of_mul prod
  have hc : c≠0 := fun h => by simp [h] at hch
  have hH : H≠0 := fun h => by simp [h] at hch
  have qne : H.coeff H.natDegree≠0 := by rw [coeff_natDegree]; exact leadingCoeff_ne_zero.mpr hH
  let B := c*H.leadingCoeff
  have Bne : B≠0 := mul_ne_zero hc (by rwa [coeff_natDegree] at qne)
  let E := T.filter fun z => B.eval z=0
  have exc : E.card≤c.natDegree+height H := by
    have sub : E⊆B.roots.toFinset := by
      intro z hz
      exact Multiset.mem_toFinset.mpr ((mem_roots Bne).mpr (mem_filter.mp hz).2)
    have card := (card_le_card sub).trans ((Multiset.toFinset_card_le ..).trans (card_roots' B))
    have ch := coeff_height H H.natDegree
    rw [coeff_natDegree] at ch
    exact card.trans ((natDegree_mul_le (p:=c) (q:=H.leadingCoeff)).trans (Nat.add_le_add_left ch _))
  have reg := square_fibres R hr le_rfl (coeff_height R) sep (T \ E) (by
    intro z hz
    have hmem := (mem_sdiff.mp hz).1
    have be : B.eval z≠0 := fun h => (mem_sdiff.mp hz).2 (mem_filter.mpr ⟨hmem,h⟩)
    have cg : c.eval z≠0 ∧ H.leadingCoeff.eval z≠0 := by simpa [B] using be
    have hh : H.map (evalRingHom z)≠0 := by
      intro h
      have h' := congrArg (fun q:(Polynomial L) => q.coeff H.natDegree) h
      exact cg.2 (by simpa only [coeff_map,coeff_zero,coeff_natDegree,coe_evalRingHom] using h')
    obtain ⟨w,ew⟩ := marks z hmem
    rw [fac,Polynomial.map_mul,Polynomial.map_mul,Polynomial.map_pow,map_C] at ew
    exact cancel_sq _ _ w _ cg.1 hh ew)
  have hsq := factor_height (A:=H) (B:=H) (mul_ne_zero hH hH)
  rw [← pow_two] at hsq
  have tot : height D=c.natDegree+(height H+height H)+height R := by
    rw [fac,factor_height prod,factor_height hch,hsq]
    simp [height,Bivariate.swap_C,natDegree_map_eq_of_injective C_injective]
  have hcard := card_sdiff_add_card_eq_card (filter_subset (fun z => B.eval z=0) T)
  change (T \ E).card+E.card=T.card at hcard
  omega
theorem root_count {ι : Type*} {S : Finset ι} {z : ι→F} (inj : Set.InjOn z (S:Set ι))
    (q : (Polynomial F)) (nz : q≠0) (van : ∀ i∈S,q.eval (z i)=0) : S.card ≤ q.natDegree := by
  classical
  have sub : S.image z⊆q.roots.toFinset := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact Multiset.mem_toFinset.mpr ((mem_roots nz).mpr (van _ hi))
  exact (card_image_of_injOn inj).symm ▸ (card_le_card sub).trans
    ((Multiset.toFinset_card_le ..).trans (card_roots' q))
theorem separable_kernel {L : Type} [Field L] (Q : Bi L) (sf : Squarefree Q)
    (tame : ∀ q : Bi L, Irreducible q → q∣Q → 0<q.natDegree → q.derivative≠0) :
    (Q.map (algebraMap (Polynomial L) (FractionRing (Polynomial L)))).Separable := by
  classical
  let ι:=algebraMap (Polynomial L) (FractionRing (Polynomial L))
  have inj : Function.Injective ι := IsFractionRing.injective _ _
  induction Q using WfDvdMonoid.induction_on_irreducible with
  | zero => exact False.elim (sf.ne_zero rfl)
  | unit u hu =>
    simpa using (separable_one (R:=FractionRing (Polynomial L))).unit_mul (hu.map (mapRingHom ι))
  | mul a q ha hq ih =>
    have facts := squarefree_mul_iff.mp sf
    have other := ih facts.2.2 (fun f irr dv => tame f irr (dv.trans (dvd_mul_left ..)))
    rw [Polynomial.map_mul]
    by_cases h0 : q.natDegree=0
    · have cc:=eq_C_of_natDegree_eq_zero h0
      have cpos : q.coeff 0≠0 := fun h => hq.ne_zero (by rw [cc,h,map_zero])
      rw [cc,map_C]
      exact other.unit_mul (isUnit_C.mpr ((map_ne_zero_iff _ inj).mpr cpos).isUnit)
    · have hp := hq.isPrimitive h0
      have ir := (hp.irreducible_iff_irreducible_map_fraction_map (K:=FractionRing (Polynomial L))).mp hq
      have deriv := tame q hq (dvd_mul_right ..) (Nat.pos_of_ne_zero h0)
      have sep : (q.map ι).Separable := (separable_iff_derivative_ne_zero ir).mpr (by
        rw [derivative_map]; exact (Polynomial.map_ne_zero_iff inj).mpr deriv)
      apply sep.mul other
      apply ir.coprime_iff_not_dvd.mpr
      intro divides
      have dv := hp.dvd_of_fraction_map_dvd_fraction_map divides
      exact hq.not_isUnit (facts.1 dvd_rfl dv)
theorem kernel_test {L : Type} [Field L] (disc : Bi L) :
    ∃ H R : Bi L, disc=H^2*R ∧ Squarefree R ∧
      (R.natDegree=0 ∨ (0<R.natDegree ∧ R.resultant R.derivative R.natDegree (R.natDegree-1)≠0) ∨
        ∃ q:Bi L, Irreducible q ∧ q∣R ∧ 0<q.natDegree ∧ q.derivative=0) := by
  classical
  obtain ⟨H,R,fac,sf⟩ := exists_sq_mul_squarefree disc
  refine ⟨H,R,fac.symm,sf,?_⟩
  by_cases h0 : R.natDegree=0
  · exact Or.inl h0
  right
  by_cases tame : ∀ q:Bi L, Irreducible q → q∣R → 0<q.natDegree → q.derivative≠0
  · left
    refine ⟨Nat.pos_of_ne_zero h0,?_⟩
    let ι:=algebraMap (Polynomial L) (FractionRing (Polynomial L))
    have inj : Function.Injective ι:=IsFractionRing.injective _ _
    have sep:=separable_kernel R sf tame
    have hres:=Polynomial.resultant_derivative_ne_zero_of_separable _ sep
    rw [natDegree_map_eq_of_injective inj,derivative_map,Polynomial.resultant_map_map] at hres
    exact fun h => hres (by rw [h,map_zero])
  · push Not at tame
    exact Or.inr tame
abbrev Ordinate := Polynomial (Bi K1_14.L)
def xView : Ordinate →+* Ordinate := Bivariate.swap.toRingHom
def zView : Ordinate →+* Ordinate :=
  Bivariate.swap.toRingHom.comp (mapRingHom Bivariate.swap.toRingHom)
theorem zView_inj : Function.Injective zView :=
  Bivariate.swap.injective.comp (Polynomial.map_injective _ Bivariate.swap.injective)
private theorem inner_degree {R : Type} [CommRing R] (Q : Polynomial (Polynomial R)) (i : ℕ) :
    (Q.coeff i).natDegree ≤ (Bivariate.swap Q).natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [← coeff_swap Q,coeff_eq_zero_of_natDegree_lt hj,coeff_zero]
theorem coeff_caps (Q : Ordinate) (i : ℕ) :
    (Q.coeff i).natDegree≤(xView Q).natDegree ∧ height (Q.coeff i)≤(zView Q).natDegree := by
  refine ⟨inner_degree Q i,?_⟩
  have h:=inner_degree (Q.map (Bivariate.swap (R:=K1_14.L)).toRingHom) i
  rw [coeff_map] at h
  exact h
def ordEval (z : K1_14.L) (y : (Polynomial K1_14.L)) : Ordinate →+* (Polynomial K1_14.L) :=
  eval₂RingHom (mapRingHom (evalRingHom z)) y
private theorem native_quad (f : Ordinate) (hf : f.natDegree=2) :
    f=C (f.coeff 2)*Polynomial.X^2+C (f.coeff 1)*Polynomial.X+C (f.coeff 0) := by
  have e:=f.as_sum_range_C_mul_X_pow' (n:=3) (by omega)
  simp only [sum_range_succ,sum_range_zero,zero_add,pow_zero,pow_one,mul_one] at e
  exact e.trans (by ac_rfl)
private theorem no_square (f : Ordinate) (irr : Irreducible f) (hf : f.natDegree=2)
    (two : (2:Bi L)≠0) (h : Bi L) :
    f.coeff 1^2-4*f.coeff 2*f.coeff 0≠h^2 := by
  intro sqr
  let a:=f.coeff 2
  let b:=f.coeff 1
  have an : a≠0 := by simpa [a,← hf] using leadingCoeff_ne_zero.mpr irr.ne_zero
  let B : Ordinate:=C (2*a)*Polynomial.X+C b
  have identity : (B-C h)*(B+C h) = f*C (4*a) := by
    conv_rhs => rw [native_quad f hf]
    have he:=congrArg (C : Bi L→+*Ordinate) sqr
    simp only [map_sub,map_pow,map_mul,map_ofNat] at he
    rw [show (B-C h)*(B+C h)=B^2-(C h)^2 by ring,←he]
    dsimp only [B,a,b]
    simp only [map_mul,map_ofNat]
    ring
  have pr : Prime f:=UniqueFactorizationMonoid.irreducible_iff_prime.mp irr
  have div:=pr.dvd_mul.mp (show f∣(B-C h)*(B+C h) from ⟨C (4*a),identity⟩)
  have deg (t : Bi L) : (C (2*a)*Polynomial.X+C t).natDegree=1 := by
    exact natDegree_linear (mul_ne_zero two an)
  rcases div with d|d
  · have e : B-C h=C (2*a)*Polynomial.X+C (b-h) := by simp [B,map_sub]; ring
    rw [e] at d
    have one:=deg (b-h)
    have ne : C (2*a)*Polynomial.X+C (b-h)≠0 := fun Hz => by rw [Hz,natDegree_zero] at one; contradiction
    have := natDegree_le_of_dvd d ne
    omega
  · have e : B+C h=C (2*a)*Polynomial.X+C (b+h) := by simp [B,map_add,add_assoc]
    rw [e] at d
    have one:=deg (b+h)
    have ne : C (2*a)*Polynomial.X+C (b+h)≠0 := fun Hz => by rw [Hz,natDegree_zero] at one; contradiction
    have := natDegree_le_of_dvd d ne
    omega
theorem node_ne (f : Ordinate) (irr : Irreducible f) (pos : 0<f.natDegree) (x : L) :
    f.map (evalRingHom (C x))≠0 := by
  intro zero
  let q : Bi L:=Polynomial.X-C (C x)
  have d : C q∣f := (C_dvd_iff_dvd_coeff ..).mpr (fun i => by
    change Polynomial.X-C (C x)∣f.coeff i
    apply (dvd_iff_isRoot (p:=f.coeff i)).mpr
    have hz:=congrArg (fun g:Polynomial (Polynomial L) => g.coeff i) zero
    change (f.coeff i).eval (C x)=0
    simpa only [coeff_map,coe_evalRingHom,coeff_zero] using hz)
  obtain ⟨g,eqn⟩:=d
  have nu : ¬IsUnit (C q : Ordinate) := by
    intro u
    have z:=natDegree_eq_zero_of_isUnit (isUnit_C.mp u)
    simp [q] at z
  have gu:=(irr.isUnit_or_isUnit eqn).resolve_left nu
  have h:=natDegree_mul_le (p:=C q) (q:=g)
  rw [←eqn,natDegree_C,natDegree_eq_zero_of_isUnit gu] at h
  omega
theorem node_height (q : Bi L) (x : L) : (q.eval (C x)).natDegree≤height q := by
  rw [eval_eq_sum,sum_def]
  apply (natDegree_sum_le ..).trans
  apply Finset.sup_le
  intro i _
  change ((q.coeff i)*C x^i).natDegree≤_
  rw [← C_pow]
  exact (natDegree_mul_C_le ..).trans (coeff_height q i)
theorem node_eval (q : Bi L) (x z : L) :
    (q.eval (C x)).eval z=(q.map (evalRingHom z)).eval x := by
  have e:=eval₂_hom (p:=q) (evalRingHom z) (C x)
  simpa only [coe_evalRingHom,eval_C,eval_map] using e.symm
theorem irreducible_constant_node {A d w s T} (W : Word A d w s T)
    (φ : K →+* L) (z : K→L) (inj : Set.InjOn z (T:Set K)) {k : ℕ}
    (hd : d<A) (scale : VoteScale A d k) (f : Ordinate) (irr : Irreducible f)
    (hf : f.natDegree=2) (two : (2:Bi L)≠0) (c : (Polynomial L)) (h : Bi L)
    (disc : f.coeff 1^2-4*f.coeff 2*f.coeff 0=C c*h^2)
    (marks : ∀ γ∈T,ordEval (z γ) ((s γ).map φ) f=0) :
    T.card≤k*(zView f).natDegree+1 := by
  classical
  have ns : ¬∃ t:(Polynomial L),c=t^2 := by
    rintro ⟨t,ht⟩
    apply no_square f irr hf two (C t*h)
    rw [disc,ht,map_pow,mul_pow]
  apply minority_count W hd scale
  intro i
  let x:=φ (node i)
  let a:=C (φ (w i))
  let g (n:ℕ):=(f.coeff n).eval (C x)
  let q:=g 2*a^2+g 1*a+g 0
  have height_g (n:ℕ) : (g n).natDegree≤(zView f).natDegree :=
    (node_height ..).trans (coeff_caps f n).2
  have qd : q.natDegree≤(zView f).natDegree := by
    change (g 2*C (φ (w i))^2+g 1*C (φ (w i))+g 0).natDegree≤_
    rw [←C_pow]
    exact (natDegree_add_le ..).trans (max_le ((natDegree_add_le ..).trans
      (max_le ((natDegree_mul_C_le ..).trans (height_g 2)) ((natDegree_mul_C_le ..).trans (height_g 1)))) (height_g 0))
  have eqn (γ) (mem : γ∈T) : (g 2).eval (z γ)*(φ ((s γ).eval (node i)))^2+
      (g 1).eval (z γ)*(φ ((s γ).eval (node i)))+(g 0).eval (z γ)=0 := by
    have e:=marks γ mem
    rw [native_quad f hf] at e
    simp only [map_add,map_mul,map_pow,ordEval,coe_eval₂RingHom,eval₂_C,eval₂_X] at e
    have atx:=congrArg (eval x) e
    simpa only [g,node_eval,eval_add,eval_mul,eval_pow,eval_zero,eval_map_apply,x,
      coe_mapRingHom] using atx
  by_cases proper : q≠0
  · left
    apply (root_count (inj.mono (filter_subset _ _)) q proper _).trans qd
    intro γ mem
    obtain ⟨hm,hit⟩:=mem_filter.mp mem
    simpa [q,a,hit] using eqn γ hm
  · have zero : q=0:=not_ne_iff.mp proper
    have dx := congrArg (eval (C x)) disc
    simp only [eval_sub,eval_pow,eval_mul,eval_ofNat,eval_C] at dx
    change g 1^2-4*g 2*g 0=c*(h.eval (C x))^2 at dx
    have sq : (2*g 2*a+g 1)^2=c*(h.eval (C x))^2 := by
      change g 2*a^2+g 1*a+g 0=0 at zero
      linear_combination dx + 4*g 2*zero
    have hzero : h.eval (C x)=0 := by
      by_contra hn
      have dv : (h.eval (C x))^2∣(2*g 2*a+g 1)^2 := ⟨c,by rw [sq,mul_comm]⟩
      obtain ⟨t,ht⟩:=(IsIntegrallyClosed.pow_dvd_pow_iff (by decide : (2:ℕ)≠0)).mp dv
      apply ns
      exact ⟨t,mul_left_cancel₀ (pow_ne_zero 2 hn) (by rw [←mul_pow,←ht,sq,mul_comm])⟩
    have root : 2*g 2*a+g 1=0 := by simpa [hzero] using sq
    have gn : g 2≠0 := by
      intro h2
      have h1 : g 1=0 := by simpa [h2] using root
      have h0 : g 0=0 := by simpa [q,h2,h1] using zero
      apply node_ne f irr (by omega) x
      rw [native_quad f hf]
      change (f.coeff 2).eval (C x)=0 at h2
      change (f.coeff 1).eval (C x)=0 at h1
      change (f.coeff 0).eval (C x)=0 at h0
      simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,map_C,map_X,coe_evalRingHom,
        h2,h1,h0,map_zero,zero_mul,zero_add]
    right
    apply (root_count (inj.mono (filter_subset _ _)) (g 2) gn _).trans (height_g 2)
    intro γ mem
    obtain ⟨hm,miss⟩:=mem_filter.mp mem
    have e:=eqn γ hm
    have ez:=congrArg (eval (z γ)) zero
    have er:=congrArg (eval (z γ)) root
    simp only [q,a,eval_add,eval_mul,eval_pow,eval_C,eval_ofNat,eval_zero] at ez er
    have val : (g 2).eval (z γ)*(φ ((s γ).eval (node i))-φ (w i))^2=0 := by
      linear_combination e - ez - (φ ((s γ).eval (node i))-φ (w i))*er
    exact (mul_eq_zero.mp val).resolve_right (pow_ne_zero _ (sub_ne_zero.mpr (φ.injective.ne miss)))
theorem irreducible_quadratic_chart {A d w s T} (W : Word A d w s T)
    (φ : K →+* L) (z : K→L) (inj : Set.InjOn z (T:Set K)) {k : ℕ}
    (hd : d<A) (scale : VoteScale A d k) (f : Ordinate) (irr : Irreducible f)
    (hf : f.natDegree=2) (two : (2:Bi L)≠0)
    (marks : ∀ γ∈T,ordEval (z γ) ((s γ).map φ) f=0) :
    T.card≤max 8 k*(zView f).natDegree+1 ∨
      let Δ:=f.coeff 1^2-4*f.coeff 2*f.coeff 0
      Δ≠0 ∧ ∃ H R q : Bi L, Δ=H^2*R ∧ Squarefree R ∧ Irreducible q ∧ q∣R ∧
        0<q.natDegree ∧ q.derivative=0 := by
  classical
  let Δ:=f.coeff 1^2-4*f.coeff 2*f.coeff 0
  have nz : Δ≠0 := by simpa [Δ] using no_square f irr hf two 0
  obtain ⟨H,R,fac,sf,test⟩:=kernel_test Δ
  rcases test with vert|sep|wild
  · left
    have eqn : Δ=C (R.coeff 0)*H^2 := by
      calc Δ = H^2*R := fac
           _ = C (R.coeff 0)*H^2 := by conv_lhs => rw [eq_C_of_natDegree_eq_zero vert]; rw [mul_comm]
    have h:=irreducible_constant_node W φ z inj hd scale f irr hf two _ _ eqn marks
    exact h.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (le_max_right 8 k)) 1)
  · left
    have weight : height Δ≤2*(zView f).natDegree := by
      unfold Δ height
      simp only [map_sub,map_pow,map_mul,map_ofNat]
      apply (natDegree_sub_le ..).trans
      apply max_le
      · rw [natDegree_pow]; have := (coeff_caps f 1).2; unfold height at this; omega
      · have a:=natDegree_mul_le (p:=(4:Bi L)*Bivariate.swap (f.coeff 2)) (q:=Bivariate.swap (f.coeff 0))
        have b:=natDegree_mul_le (p:=(4:Bi L)) (q:=Bivariate.swap (f.coeff 2))
        rw [natDegree_ofNat] at b
        have h2:=(coeff_caps f 2).2
        have h0:=(coeff_caps f 0).2
        unfold height at h2 h0
        omega
    have count:=squareclass_count Δ H R 1 nz (by simpa using fac) sep.1 sep.2 (T.image z) (by
      intro x hx
      obtain ⟨γ,hγ,rfl⟩:=mem_image.mp hx
      let m:=evalRingHom (z γ)
      let y:=(s γ).map φ
      have e:=marks γ hγ
      rw [native_quad f hf] at e
      simp only [map_add,map_mul,map_pow,ordEval,coe_eval₂RingHom,eval₂_C,eval₂_X,coe_mapRingHom] at e
      refine ⟨2*((f.coeff 2).map m)*y+(f.coeff 1).map m,?_⟩
      simp only [Δ,Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_mul,Polynomial.map_ofNat]
      dsimp only [m,y]
      linear_combination -4*((f.coeff 2).map (evalRingHom (z γ)))*e)
    rw [card_image_of_injOn inj] at count
    exact (count.trans (Nat.mul_le_mul_left 4 weight)).trans (by
      have h:=Nat.mul_le_mul_right (zView f).natDegree (le_max_left 8 k)
      omega)
  · exact Or.inr ⟨nz,H,R,wild.choose,fac,sf,wild.choose_spec⟩
theorem irreducible_linear_node {A d w s T} (W : Word A d w s T)
    (φ : K →+* L) (z : K→L) (inj : Set.InjOn z (T:Set K)) {k : ℕ}
    (hd : d<A) (scale : VoteScale A d k) (f : Ordinate) (irr : Irreducible f)
    (hf : f.natDegree=1) (marks : ∀ γ∈T,ordEval (z γ) ((s γ).map φ) f=0) :
    T.card≤k*(zView f).natDegree+1 := by
  classical
  apply minority_count W hd scale
  intro i
  let x:=φ (node i)
  let g (n:ℕ):=(f.coeff n).eval (C x)
  let q:=g 1*C (φ (w i))+g 0
  have cap (n:ℕ) : (g n).natDegree≤(zView f).natDegree := (node_height ..).trans (coeff_caps f n).2
  have eqn (γ) (hm : γ∈T) : (g 1).eval (z γ)*φ ((s γ).eval (node i))+(g 0).eval (z γ)=0 := by
    have e:=marks γ hm
    rw [eq_X_add_C_of_natDegree_le_one hf.le] at e
    simp only [map_add,map_mul,ordEval,coe_eval₂RingHom,eval₂_C,eval₂_X,coe_mapRingHom] at e
    simpa only [g,node_eval,eval_add,eval_mul,eval_zero,x,eval_map_apply] using congrArg (eval x) e
  by_cases proper : q≠0
  · left
    apply (root_count (inj.mono (filter_subset _ _)) q proper _).trans
        ((natDegree_add_le ..).trans (max_le ((natDegree_mul_C_le ..).trans (cap 1)) (cap 0)))
    intro γ mem
    obtain ⟨hm,hit⟩:=mem_filter.mp mem
    simpa [q,hit] using eqn γ hm
  · right
    have zero:=not_ne_iff.mp proper
    have nz : g 1≠0 := by
      intro ho
      have hz : g 0=0 := by simpa [q,ho] using zero
      apply node_ne f irr (by omega) x
      rw [eq_X_add_C_of_natDegree_le_one hf.le]
      change (f.coeff 1).eval (C x)=0 at ho
      change (f.coeff 0).eval (C x)=0 at hz
      simp only [Polynomial.map_add,Polynomial.map_mul,map_C,map_X,coe_evalRingHom,
        ho,hz,map_zero,zero_mul,zero_add]
    apply (root_count (inj.mono (filter_subset _ _)) (g 1) nz _).trans (cap 1)
    intro γ mem
    obtain ⟨hm,miss⟩:=mem_filter.mp mem
    have ez:=congrArg (eval (z γ)) zero
    simp only [q,eval_add,eval_mul,eval_C,eval_zero] at ez
    have h : (g 1).eval (z γ)*(φ ((s γ).eval (node i))-φ (w i))=0 := by
      linear_combination eqn γ hm - ez
    exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr (φ.injective.ne miss))
variable {E : Type*} [Field E]
theorem derivative_ne_zero_of_natDegree_pos_lt_char
    (p : ℕ) [CharP E p] (f : (Polynomial E))
    (hpos : 0 < f.natDegree) (hlt : f.natDegree < p) : f.derivative ≠ 0 := by
  intro hzero
  have hf : f ≠ 0 := by
    intro heq
    simp [heq] at hpos
  have hn : f.natDegree - 1 + 1 = f.natDegree := by omega
  have hcoeff : f.coeff f.natDegree * (f.natDegree : E) = 0 := by
    have heq := congrArg (fun q : (Polynomial E) ↦ q.coeff (f.natDegree - 1)) hzero
    simpa only [coeff_derivative, coeff_zero, ← Nat.cast_add_one, hn] using heq
  have hlead : f.coeff f.natDegree ≠ 0 := by
    simpa only [coeff_natDegree] using leadingCoeff_ne_zero.mpr hf
  have hcast : (f.natDegree : E) ≠ 0 := by
    intro hz
    have hdiv : p ∣ f.natDegree := (CharP.cast_eq_zero_iff E p _).mp hz
    have hd : f.natDegree = 0 := Nat.eq_zero_of_dvd_of_lt hdiv hlt
    omega
  exact (mul_ne_zero hlead hcast) hcoeff
theorem degree_two_count {A d w s T} (W : Word A d w s T)
    (φ : K →+* K1_14.L) (z : K→K1_14.L) (inj : Set.InjOn z (T:Set K)) {k : ℕ}
    (hd : d<A) (scale : VoteScale A d k)
    (F : Ordinate) (irr : Irreducible F) (deg : F.natDegree=2) (tame : 2*(xView F).natDegree<p)
    (marks : ∀ γ∈T,ordEval (z γ) ((s γ).map φ) F=0) :
    T.card≤max 8 k*(zView F).natDegree+2 := by
  have two : (2:K1_14.L)≠0 := by
    have h : ((2:ℕ):K)≠0 := fun a => (by decide : ¬p∣2) ((CharP.cast_eq_zero_iff K p 2).mp a)
    have hn : (2:K)≠0 := by exact_mod_cast h
    simpa only [map_ofNat,map_zero] using φ.injective.ne hn
  have large : (2:Bi K1_14.L)≠0 := by
    simpa only [map_ofNat] using (C_ne_zero.mpr (C_ne_zero.mpr two))
  have alt:=irreducible_quadratic_chart W φ z inj hd scale F irr deg large marks
  apply (alt.resolve_right ?_).trans (by omega)
  rintro ⟨nonzero,H,R,q,fac,_,_,div,pos,dzero⟩
  have small := natDegree_le_of_dvd (div.trans (fac ▸ dvd_mul_left ..)) nonzero
  have bound : (F.coeff 1^2-4*F.coeff 2*F.coeff 0).natDegree≤2*(xView F).natDegree := by
    apply (natDegree_sub_le ..).trans
    apply max_le
    · rw [natDegree_pow]; have := (coeff_caps F 1).1; omega
    · have h:=natDegree_mul_le (p:=(4:Bi K1_14.L)*F.coeff 2) (q:=F.coeff 0)
      have h':=natDegree_mul_le (p:=(4:Bi K1_14.L)) (q:=F.coeff 2)
      rw [natDegree_ofNat] at h'
      have := (coeff_caps F 2).1; have := (coeff_caps F 0).1; omega
  let ι:=algebraMap (Polynomial K1_14.L) (FractionRing (Polynomial K1_14.L))
  let : CharP (FractionRing (Polynomial K1_14.L)) p := charP_of_injective_ringHom
    ((ι.comp Polynomial.C).comp φ).injective p
  have eq:= natDegree_map_eq_of_injective (IsFractionRing.injective (Polynomial K1_14.L) (FractionRing (Polynomial K1_14.L))) q
  exact derivative_ne_zero_of_natDegree_pos_lt_char p (q.map ι)
    (eq ▸ pos) (eq ▸ (small.trans bound).trans_lt tame) (by rw [derivative_map,dzero,Polynomial.map_zero])
end CurvatureSquares
end
end

/- A full minor and a reduced polynomial row basis over a fraction field.
These statements are shared by the axis bound and the two pole estimates. -/
section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
noncomputable section
namespace P1_7_1_1
abbrev OneSeedFrac (F : Type) [Field F] := FractionRing (Polynomial F)
end P1_7_1_1
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace P1_7_1_1_2
noncomputable section
open Polynomial Matrix
open scoped Polynomial BigOperators
variable {F ι κ : Type} [Field F] [Fintype ι] [DecidableEq ι] [Fintype κ]
local notation "K" => P1_7_1_1.OneSeedFrac F
local notation "φ" => algebraMap (Polynomial F) K
private theorem clear_denominators (M : Matrix ι κ K) (e : ι ↪ κ)
    (he : (M.submatrix id e).det ≠ 0) :
    ∃ (A : Matrix ι κ (Polynomial F)) (b : K), b ≠ 0 ∧ A.map φ = b • M ∧
      (A.submatrix id e).det ≠ 0 := by
  classical
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors (Polynomial F)) (fun p : ι × κ => M p.1 p.2)
  choose a ha using hb
  let A : Matrix ι κ (Polynomial F) := fun i j => a (i, j)
  have hmap : A.map φ = φ b • M := by
    apply Matrix.ext
    intro i j
    change φ (a (i, j)) = φ b * M i j
    simpa only [Algebra.smul_def] using ha (i, j)
  have hb0 : φ b ≠ 0 :=
    fun h => (nonZeroDivisors.ne_zero b.property)
      (IsFractionRing.injective (Polynomial F) K (h.trans (map_zero φ).symm))
  refine ⟨A, φ b, hb0, hmap, ?_⟩
  intro h
  have hdet : φ (A.submatrix id e).det = (φ b • M.submatrix id e).det := by
    rw [RingHom.map_det]
    exact congrArg Matrix.det (congrArg (fun B : Matrix ι κ K => B.submatrix id e) hmap)
  rw [h, map_zero, Matrix.det_smul] at hdet
  exact (mul_ne_zero (pow_ne_zero _ hb0) he) hdet.symm
theorem exists_split_rows (M : Matrix ι κ K)
    (hM : ∃ e : ι ↪ κ, (M.submatrix id e).det ≠ 0) :
    ∃ (Q : Matrix ι κ (Polynomial F)) (T : Matrix κ ι (Polynomial F)) (L : Matrix ι ι K),
      Q * T = 1 ∧ M = L * Q.map φ := by
  classical
  obtain ⟨e, he⟩ := hM
  obtain ⟨A, b, hb, hA, hminor⟩ := clear_denominators M e he
  let N := LinearMap.range A.vecMulLinear
  have hAi : Function.Injective A.vecMulLinear := by
    intro x y hxy
    apply Matrix.vecMul_injective_iff.mpr (Matrix.linearIndependent_rows_of_det_ne_zero hminor)
    exact funext fun j => congrFun hxy (e j)
  have hN : Module.finrank (Polynomial F) N = Fintype.card ι := by
    rw [LinearMap.finrank_range_of_inj hAi, Module.finrank_pi]
  obtain ⟨n, S⟩ := N.smithNormalForm (Pi.basisFun (Polynomial F) κ)
  let re : ι ≃ Fin n := Fintype.equivOfCardEq (by
    rw [← Module.finrank_eq_card_basis S.bN, hN])
  let Q : Matrix ι κ (Polynomial F) := fun i => S.bM (S.f (re i))
  let T : Matrix κ ι (Polynomial F) := fun j i => S.bM.coord (S.f (re i)) (Pi.single j 1)
  have hQT : Q * T = 1 := by
    apply Matrix.ext
    intro i j
    have hsum : (∑ k : κ, Q i k • (Pi.single k 1 : κ → (Polynomial F))) = Q i := by
      funext k
      simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, mul_ite]
    have hcoord := congrArg (S.bM.coord (S.f (re j))) hsum
    simp only [map_sum, map_smul, smul_eq_mul] at hcoord
    change (∑ k : κ, Q i k * S.bM.coord (S.f (re j)) (Pi.single k 1)) = _
    rw [hcoord]
    change S.bM.coord (S.f (re j)) (S.bM (S.f (re i))) = _
    simp only [Module.Basis.coord_apply, Module.Basis.repr_self_apply, Matrix.one_apply,
      EmbeddingLike.apply_eq_iff_eq]
  have hrow (i : ι) : A i ∈ N := by
    refine ⟨Pi.single i 1, ?_⟩
    exact Matrix.single_one_vecMul i A
  let W : Matrix ι ι (Polynomial F) := fun i j => S.bN.repr ⟨A i, hrow i⟩ (re j) * S.a (re j)
  have hW : W * Q = A := by
    apply Matrix.ext
    intro i j
    have hsum := S.bN.sum_repr ⟨A i, hrow i⟩
    let l : N →ₗ[(Polynomial F)] (Polynomial F) := (LinearMap.proj j).comp N.subtype
    have hc := congrArg l hsum
    rw [Matrix.mul_apply, ← Equiv.sum_comp re.symm]
    simpa only [l, map_sum, map_smul, LinearMap.comp_apply, LinearMap.proj_apply,
      Submodule.subtype_apply, W, Q, S.snf, Equiv.apply_symm_apply, ← mul_assoc,
      Pi.smul_apply, smul_eq_mul] using hc
  refine ⟨Q, T, b⁻¹ • W.map φ, hQT, ?_⟩
  have h := congrArg (fun B : Matrix ι κ (Polynomial F) => B.map φ) hW
  rw [Matrix.map_mul, hA] at h
  rw [Matrix.smul_mul, h, smul_smul, inv_mul_cancel₀ hb, one_smul]
end
end P1_7_1_1_2
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace P1_7_1_1_2
noncomputable section
open Polynomial Matrix
open scoped Polynomial BigOperators
variable {F ι κ : Type} [Field F] [Fintype ι] [DecidableEq ι] [Fintype κ]
local notation "K" => P1_7_1_1.OneSeedFrac F
local notation "φ" => algebraMap (Polynomial F) K
def leadingRows (Q : Matrix ι κ (Polynomial F)) (d : ι → ℕ) : Matrix ι κ F :=
  fun i j => (Q i j).coeff (d i)
omit [Fintype ι] in
private theorem no_zero_row {Q : Matrix ι κ (Polynomial F)} {T : Matrix κ ι (Polynomial F)}
    (h : Q * T = 1) (p : ι) : Q p ≠ 0 := by
  intro hp
  have hpp := congrFun (congrFun h p) p
  rw [Matrix.mul_apply, hp] at hpp
  simp at hpp
private theorem reduce_step (Q : Matrix ι κ (Polynomial F)) (T : Matrix κ ι (Polynomial F)) (d : ι → ℕ)
    (hQT : Q * T = 1) (hdeg : ∀ r u, (Q r u).natDegree ≤ d r)
    (hbad : ¬ LinearIndependent F (leadingRows Q d).row) :
    ∃ (E : Matrix ι ι (Polynomial F)) (d' : ι → ℕ), IsUnit E.det ∧
      (∀ r u, ((E * Q) r u).natDegree ≤ d' r) ∧ (∑ r, d' r) < ∑ r, d r := by
  classical
  rw [Fintype.linearIndependent_iff] at hbad
  push Not at hbad
  obtain ⟨a, ha, i, hi⟩ := hbad
  let s := Finset.univ.filter (fun i => a i ≠ 0)
  have hs : s.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  obtain ⟨p, hp, hmax⟩ := s.exists_max_image d hs
  have hap : a p ≠ 0 := (Finset.mem_filter.mp hp).2
  have hle (r : ι) (hr : a r ≠ 0) : d r ≤ d p :=
    hmax r (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩)
  let c (r : ι) : (Polynomial F) := C (a r) * (Polynomial.X (R := F)) ^ (d p - d r)
  let E := (1 : Matrix ι ι (Polynomial F)).updateRow p c
  have hc : c p = C (a p) := by simp [c]
  have hE : IsUnit E.det := by
    have hrow : (∑ k, c k • (1 : Matrix ι ι (Polynomial F)) k) = c := by
      rw [← Matrix.vecMul_eq_sum, Matrix.vecMul_one]
    change IsUnit ((1 : Matrix ι ι (Polynomial F)).updateRow p c).det
    rw [← hrow, Matrix.det_updateRow_sum, Matrix.det_one, smul_eq_mul, mul_one, hc]
    exact (isUnit_iff_ne_zero.mpr hap).map C
  have hform : E * Q = Q.updateRow p (∑ r, c r • Q r) := by
    change (1 : Matrix ι ι (Polynomial F)).updateRow p c * Q = _
    rw [Matrix.updateRow_mul, Matrix.one_mul, Matrix.vecMul_eq_sum]
  have hbound (u : κ) : ((E * Q) p u).natDegree ≤ d p := by
    rw [hform, Matrix.updateRow_self, Finset.sum_apply]
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro r _
    by_cases hz : a r = 0
    · simp [c, hz]
    · have hr := hle r hz
      change ((C (a r) * (Polynomial.X (R := F)) ^ (d p - d r)) * Q r u).natDegree ≤ _
      rw [mul_assoc]
      have hm : ((Polynomial.X (R := F)) ^ (d p - d r) * Q r u).natDegree ≤
          (d p - d r) + d r :=
        Polynomial.natDegree_mul_le_of_le (Polynomial.natDegree_X_pow_le _) (hdeg r u)
      exact (Polynomial.natDegree_C_mul_le _ _).trans (hm.trans (by omega))
  have hcoeff (u : κ) : ((E * Q) p u).coeff (d p) = 0 := by
    rw [hform, Matrix.updateRow_self, Finset.sum_apply, Polynomial.finsetSum_coeff]
    have hA := congrFun ha u
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hA
    rw [← hA]
    apply Finset.sum_congr rfl
    intro r _
    change ((C (a r) * (Polynomial.X (R := F)) ^ (d p - d r)) * Q r u).coeff (d p) =
      a r * (Q r u).coeff (d r)
    rw [mul_assoc, Polynomial.coeff_C_mul]
    by_cases hz : a r = 0
    · simp [hz]
    · congr 1
      have hr := hle r hz
      have heq : d r + (d p - d r) = d p := by omega
      exact (congrArg (((Polynomial.X (R := F)) ^ (d p - d r) * Q r u).coeff) heq.symm).trans
        (Polynomial.coeff_X_pow_mul _ _ _)
  have hpos : 0 < d p := by
    by_contra! hp0
    have heq : d p = 0 := Nat.eq_zero_of_le_zero hp0
    have hright : (E * Q) * (T * E⁻¹) = 1 := by
      rw [Matrix.mul_assoc E, ← Matrix.mul_assoc Q, hQT, Matrix.one_mul,
        Matrix.mul_nonsing_inv _ hE]
    apply no_zero_row hright p
    funext u
    have hdeg0 : ((E * Q) p u).natDegree ≤ 0 := heq ▸ hbound u
    have hz : ((E * Q) p u).coeff 0 = 0 := heq ▸ hcoeff u
    change ((E * Q) p u) = 0
    rw [Polynomial.eq_C_of_natDegree_le_zero hdeg0, hz, map_zero]
  let d' := Function.update d p (d p - 1)
  refine ⟨E, d', hE, ?_, ?_⟩
  · intro r u
    by_cases hr : r = p
    · subst r
      change ((E * Q) p u).natDegree ≤ Function.update d p (d p - 1) p
      rw [Function.update_self]
      exact Polynomial.natDegree_le_pred (hbound u) (hcoeff u)
    · rw [hform, Matrix.updateRow_ne hr]
      change (Q r u).natDegree ≤ Function.update d p (d p - 1) r
      rw [Function.update_of_ne hr]
      exact hdeg r u
  · apply Finset.sum_lt_sum
    · intro r _
      by_cases hr : r = p
      · simp [d', hr]
      · simp [d', Function.update_of_ne hr]
    · exact ⟨p, Finset.mem_univ p, by simpa [d'] using Nat.sub_lt hpos (by decide : 0 < 1)⟩
theorem exists_reduced_rows (M : Matrix ι κ K)
    (hM : ∃ (Q : Matrix ι κ (Polynomial F)) (T : Matrix κ ι (Polynomial F)) (L : Matrix ι ι K),
      Q * T = 1 ∧ M = L * Q.map φ) :
    ∃ (Q : Matrix ι κ (Polynomial F)) (T : Matrix κ ι (Polynomial F)) (L : Matrix ι ι K) (d : ι → ℕ),
      Q * T = 1 ∧ M = L * Q.map φ ∧
      (∀ r u, (Q r u).natDegree ≤ d r) ∧ LinearIndependent F (leadingRows Q d).row := by
  classical
  let P (n : ℕ) :=
    ∃ (Q : Matrix ι κ (Polynomial F)) (T : Matrix κ ι (Polynomial F)) (L : Matrix ι ι K) (d : ι → ℕ),
      Q * T = 1 ∧ M = L * Q.map φ ∧ (∀ r u, (Q r u).natDegree ≤ d r) ∧ (∑ r, d r) = n
  have hP : ∃ n, P n := by
    obtain ⟨Q, T, L, hQT, hL⟩ := hM
    let d (i : ι) := Finset.univ.sup (fun u : κ => (Q i u).natDegree)
    exact ⟨_, Q, T, L, d, hQT, hL, fun r u => Finset.le_sup (f := fun v : κ => (Q r v).natDegree) (Finset.mem_univ u), rfl⟩
  obtain ⟨Q, T, L, d, hQT, hL, hdeg, hn⟩ := Nat.find_spec hP
  refine ⟨Q, T, L, d, hQT, hL, hdeg, ?_⟩
  by_contra hbad
  obtain ⟨E, d', hE, hdeg', hlt⟩ := reduce_step Q T d hQT hdeg hbad
  let V := E⁻¹
  have hEV : E * V = 1 := Matrix.mul_nonsing_inv _ hE
  have hVE : V * E = 1 := Matrix.nonsing_inv_mul _ hE
  have hnew : P (∑ i, d' i) := by
    refine ⟨E * Q, T * V, L * V.map φ, d', ?_, ?_, hdeg', rfl⟩
    · rw [Matrix.mul_assoc E, ← Matrix.mul_assoc Q, hQT, Matrix.one_mul, hEV]
    · rw [Matrix.map_mul, Matrix.mul_assoc L, ← Matrix.mul_assoc (V.map φ),
        ← Matrix.map_mul, hVE, Matrix.map_one _ (map_zero φ) (map_one φ),
        Matrix.one_mul, hL]
  exact (not_lt_of_ge (Nat.find_min' hP hnew)) (hn ▸ hlt)
end
end P1_7_1_1_2
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace P1_7_1_1_2
noncomputable section
open Polynomial Matrix
open scoped Polynomial BigOperators
variable {F ι κ : Type} [Field F] [Fintype ι] [DecidableEq ι] [Fintype κ]
local notation "K" => P1_7_1_1.OneSeedFrac F
local notation "φ" => algebraMap (Polynomial F) K
omit [Fintype ι] in
private theorem coeff_weighted_prod {s : Finset ι} (p : ι → (Polynomial F)) (d : ι → ℕ)
    (h : ∀ i ∈ s, (p i).natDegree ≤ d i) :
    (∏ i ∈ s, p i).coeff (∑ i ∈ s, d i) = ∏ i ∈ s, (p i).coeff (d i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Finset.prod_insert hi,
      Polynomial.coeff_mul_add_eq_of_natDegree_le (h i (Finset.mem_insert_self _ _))]
    · exact congrArg ((p i).coeff (d i) * ·) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
    · exact (Polynomial.natDegree_prod_le _ _).trans
        (Finset.sum_le_sum fun j hj => h j (Finset.mem_insert_of_mem hj))
theorem exists_full_minor (B : Matrix ι κ F) (hB : LinearIndependent F B.row) :
    ∃ e : ι ↪ κ, (B.submatrix id e).det ≠ 0 := by
  classical
  have hr : B.rank = Fintype.card ι := by
    rw [Matrix.rank_eq_finrank_span_row, finrank_span_eq_card hB]
  obtain ⟨α, a, ha, hspan, hli⟩ := exists_linearIndependent' F B.col
  let : Finite α := Finite.of_injective a ha
  let : Fintype α := Fintype.ofFinite α
  have hc : Fintype.card ι = Fintype.card α := by
    rw [← finrank_span_eq_card hli, hspan, ← Matrix.rank_eq_finrank_span_cols, hr]
  let u := Fintype.equivOfCardEq hc
  let e : ι ↪ κ := u.toEmbedding.trans ⟨a, ha⟩
  have hli' : LinearIndependent F (B.submatrix id e).col := hli.comp u u.injective
  exact ⟨e, ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.linearIndependent_cols_iff_isUnit.mp hli')).ne_zero⟩
theorem exists_minor_of_degree_sum (Q : Matrix ι κ (Polynomial F)) (d : ι → ℕ)
    (hdeg : ∀ r u, (Q r u).natDegree ≤ d r)
    (hlead : LinearIndependent F (leadingRows Q d).row) :
    ∃ e : ι ↪ κ, (Q.submatrix id e).det ≠ 0 ∧ (∑ r, d r) ≤ (Q.submatrix id e).det.natDegree := by
  obtain ⟨e, he⟩ := exists_full_minor (leadingRows Q d) hlead
  have hcoeff :
      (Q.submatrix id e).det.coeff (∑ r, d r) = ((leadingRows Q d).submatrix id e).det := by
    rw [← Matrix.det_transpose (Q.submatrix id e), ← Matrix.det_transpose ((leadingRows Q d).submatrix id e),
      Matrix.det_apply', Matrix.det_apply', Polynomial.finsetSum_coeff]
    apply Finset.sum_congr rfl
    intro σ _
    rw [← map_intCast (C : F →+* (Polynomial F)), Polynomial.coeff_C_mul]
    simp only [Matrix.transpose_apply, Matrix.submatrix_apply, id_eq, leadingRows]
    rw [coeff_weighted_prod _ d (fun i _ => hdeg i (e (σ i)))]
  have hne : (Q.submatrix id e).det.coeff (∑ r, d r) ≠ 0 := hcoeff.trans_ne he
  exact ⟨e, fun hz => hne (by rw [hz, Polynomial.coeff_zero]), Polynomial.le_natDegree_of_ne_zero hne⟩
end
end P1_7_1_1_2
end
end
end UnitLegacyPart182

section UnitLegacyPart161
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
section Merged_UpperBranch5
section Merged_UpperBranch5
set_option autoImplicit true
section
namespace P1_7_5
open K1_14 (Shape slots shapeSum)
def kept (U v g r : ℕ) : ℕ :=
  if r ≤ g then slots U (r*v) else 0
end P1_7_5
end
section
namespace P1_7_5
open Finset
open K1_14 (Shape shapeSum slots triangle)
open K1_14_4 (slots_antitone sum_slot_drops sum_interval power_threshold)
theorem position_sum (top step t j U v g : ℕ) (hj : j ≤ t) (hs : 0 < step) :
    (∑ W ∈ range top, if t ≤ W+j then
      kept U v g (1+(top-1-W)/step-j) else 0) +
    ((∑ a ∈ range g, (slots U (a*v) - slots U ((a+1)*v)) * (top+j-t-step*(j+a))) +
      slots U (g*v) * (top+j-t-step*(j+g))) =
    triangle U * (top+j-t) := by
  let A := kept U v g
  let L W := 1+(top-1-W)/step-j
  have hmono : Antitone A := by
    intro a b hab
    by_cases hb : b ≤ g
    · simpa only [A, kept, ite_eq_left hb, ite_eq_left (hab.trans hb)] using
        slots_antitone U (Nat.mul_le_mul_right v hab)
    · simp [A, kept, hb]
  have hmin (l : ℕ) : A (min (g+1) l) = A l := by
    by_cases hl : l ≤ g+1
    · rw [min_eq_right hl]
    · rw [min_eq_left (by omega)]
      simp [A, kept, show ¬ g+1 ≤ g by omega, show ¬ l ≤ g by omega]
  have hsplit :
      (∑ a ∈ range (g+1), (A a - A (a+1)) * (top+j-t-step*(j+a))) =
        (∑ a ∈ range g, (slots U (a*v) - slots U ((a+1)*v)) * (top+j-t-step*(j+a))) +
        slots U (g*v) * (top+j-t-step*(j+g)) := by
    rw [sum_range_succ]
    congr 1
    · apply sum_congr rfl
      intro a ha
      simp [A, kept, (mem_range.mp ha).le, Nat.succ_le_of_lt (mem_range.mp ha)]
    · simp [A, kept, show ¬ g+1 ≤ g by omega]
  rw [← hsplit]
  change (∑ W ∈ range top, if t ≤ W+j then A (L W) else 0) + _ = _
  have hzero : A 0 = triangle U := by simp [A, kept, slots]
  rw [← hzero]
  simp_rw [← sum_interval top j t _ _ hj]
  rw [sum_comm (s := range (g+1)), ← sum_add_distrib]
  have hbase := sum_interval top j t 0 (A 0) hj
  rw [Nat.sub_zero] at hbase
  rw [← hbase]
  apply sum_congr rfl
  intro W hW
  have hWt := mem_range.mp hW
  by_cases h : t ≤ W+j
  · simp only [h, true_and, Nat.add_zero, hWt, ite_true]
    have hsum := sum_slot_drops A hmono (g+1) (L W)
    rw [hmin, add_comm] at hsum
    rw [← hsum]
    congr 1
    apply sum_congr rfl
    intro a _
    simp only [show a < L W ↔ W+step*(j+a) < top from power_threshold _ _ _ _ _ hWt hs]
  · simp [h]
end P1_7_5
end
end Merged_UpperBranch5
end Merged_UpperBranch5
section Merged_KoalaRectPoleBalance
section Merged_UpperBranch1
set_option autoImplicit true
section
namespace P1_7_1
open K1_14 (Shape shapeSum)
open scoped BigOperators
def poleRows (s : Shape) : ℕ :=
  shapeSum s (fun q _ => s.B + s.J - q)
def nodeRows (s : Shape) : ℕ :=
  262144 * shapeSum s (fun q j => s.m + min q s.J - (q + 2*j))
def columnCount (B J t q : ℕ) : ℕ :=
  let low := J - t
  let high := min J (B + 2*J - 1 - t)
  min q high + 1 - low
def pivotCount (B J t q : ℕ) : ℕ :=
  min (columnCount B J t q) (B + 2*J - (t + q))
def largestGradeSum (B J t R : ℕ) : ℕ :=
  (Finset.range (B+1)).inf' Finset.nonempty_range_add_one fun k =>
    R*k + ∑ q ∈ Finset.range (B+1), (q-k) * columnCount B J t q
def offsetMoment (B J t : ℕ) : ℕ :=
  let R := ∑ q ∈ Finset.range (B+1), pivotCount B J t q
  largestGradeSum B J t R - ∑ q ∈ Finset.range (B+1), q * pivotCount B J t q
def groupedPoleMoment (B J : ℕ) : ℕ :=
  ∑ t ∈ Finset.range (B+2*J), offsetMoment B J t
end P1_7_1
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 16
namespace P1_7_1
noncomputable section
open K1 (I)
open K1_14 (L FX Shape)
open K1_14_1 Polynomial
open scoped Polynomial BigOperators
open K1_14_1_8 (leading_forward)
open K1_14_1_8 (boundaryMap boundary_rank_le strict_of_ker ker_step_le)
theorem zero_of_strict_cutoff {h} (hhi : h ≤ 131070) {D : PoleData h}
    (Crt : CRTLift D) (s : Shape) (P : Source) (hp : P ∈ poleSpace Crt s)
    (hs : ∀ j i a e, coeffAt P j i a e ≠ 0 →
      a+(i+j)*(131071+h) < (s.B+s.J)*(2*h)+j) : P = 0 := by
  by_contra hP
  let j := P.natDegree
  let i := P.leadingCoeff.natDegree
  let g := P.leadingCoeff.leadingCoeff
  have hg : g ≠ 0 := leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr hP)
  obtain ⟨e, he⟩ : ∃ e, g.leadingCoeff.coeff e ≠ 0 := by
    by_contra! hh
    exact (leadingCoeff_ne_zero.mpr hg) (MvPolynomial.eq_zero_iff.mpr hh)
  have hcoeff : coeffAt P j i g.natDegree e ≠ 0 := by
    simpa [coeffAt, j, i, g, coeff_natDegree] using he
  have hlt := hs j i g.natDegree e hcoeff
  let H := rawBlock D
  have hm : H.Monic := ((D.monic 0).mul (D.monic 1)).map _
  have hd : H.natDegree = 2*h := K1_14_1_4.rawBlock_degree D
  have hinj : Function.Injective (algebraMap SeedPoly SeedField) :=
    IsFractionRing.injective SeedPoly SeedField
  have hg' : genericCoefficients g ≠ 0 := Polynomial.map_ne_zero_iff hinj |>.2 hg
  have hdeg : (genericCoefficients g).natDegree = g.natDegree := Polynomial.natDegree_map_eq_of_injective hinj g
  obtain ⟨Q, hQ⟩ := hp
  have hdvd : H^(s.B+s.J) ∣ genericCoefficients g * H^(i+j) := by
    refine ⟨(Q.coeff j).coeff i, ?_⟩
    have hc := congrArg (fun R : RawSource => (R.coeff j).coeff i) hQ
    change ((forward Crt P).coeff j).coeff i = _ at hc
    have hlead := leading_forward Crt P
    dsimp only at hlead
    rw [show j = P.natDegree from rfl, show i = P.leadingCoeff.natDegree from rfl, hlead] at hc
    simpa only [jetConstant, RingHom.comp_apply, coeff_C_mul, H, i, j, g] using hc
  have hlo := natDegree_le_of_dvd hdvd (mul_ne_zero hg' (pow_ne_zero _ hm.ne_zero))
  rw [natDegree_mul hg' (pow_ne_zero _ hm.ne_zero), hdeg, natDegree_pow, natDegree_pow, hd] at hlo
  have hweights : (i+j)*(131071+h) = (i+j)*(2*h) + (i+j)*(131071-h) := by
    rw [← Nat.mul_add]
    congr 1
    omega
  have hj : j ≤ (i+j)*(131071-h) := (Nat.le_add_left j i).trans
    (by simpa using Nat.mul_le_mul_left (i+j) (show 1 ≤ 131071-h by omega))
  rw [hweights] at hlt
  omega
private theorem ker_zero {h} (hhi : h ≤ 131070) {D : PoleData h} (Crt : CRTLift D)
    (word : I → L) (s : Shape) : (boundaryMap Crt word s 0).ker = ⊥ := by
  apply bot_unique
  intro P hP
  rw [Submodule.mem_bot]
  apply Subtype.ext
  apply zero_of_strict_cutoff hhi Crt s P P.property.2
  intro j i a e hn
  simpa only [zero_add] using strict_of_ker ⟨P, hP⟩ hn
theorem telescope {h : ℕ} (hraw : h ≤ 131070) {D : PoleData h}
    (Crt : CRTLift D) (word : I → L) (s : Shape) (W : ℕ) :
    Module.finrank L (complete Crt word s W) ≤
      ∑ t ∈ Finset.range (W+1), Module.finrank FX (evaluated Crt word s t) := by
  induction W with
  | zero =>
    have hr := (boundaryMap Crt word s 0).finrank_range_add_finrank_ker
    rw [ker_zero hraw Crt word s, finrank_bot, add_zero] at hr
    simpa [← hr] using boundary_rank_le Crt word s 0
  | succ W ih =>
    rw [Finset.sum_range_succ]
    have hr := (boundaryMap Crt word s (W+1)).finrank_range_add_finrank_ker
    have ha := boundary_rank_le Crt word s (W+1)
    have hb := ker_step_le Crt word s W
    omega
end
end P1_7_1
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 16
namespace P1_7_1
noncomputable section
open Polynomial
open K1_14 (L FX Shape liftPoly triangle)
open K1_14_1 K1_14_1_7 K1_14_1_7_3
open P1 (K I)
open scoped BigOperators Polynomial
open K1_14_1_7 (poleTest_of_local)
open P0_10_1_1 (regular_deformation)
def c1 : Prop :=
  ∀ (F : Type) [Field F] [CharP F K1.p] (s : Shape),
    s.B < K1.p →
    ∀ (H : (Polynomial F)) (lift : (Polynomial (SeedFrac F)))
      (α : F) (side : Fin 2) (a b c : F),
      H.eval α = 0 → H.derivative.eval α ≠ 0 → b ≠ 0 →
      lift.eval (algebraMap F (SeedFrac F) α) = residue side a b c →
      ∃ d : Fin (poleRows s) → ℕ,
        (∑ r, d r) ≤ groupedPoleMoment s.B s.J ∧
        ∃ tests : Fin (poleRows s) → TrueSource F →ₗ[F] Seed F,
          (∀ r P, Shaped s P → SeedWindow s.U (d r) side (tests r P)) ∧
          ∀ P, Shaped s P → (∀ r, tests r P = 0) →
            (jetConstant ((Polynomial.X (R := SeedFrac F) -
                Polynomial.C (algebraMap F (SeedFrac F) α)) ^ (s.B+s.J)) :
              JetPolys (SeedFrac F)) ∣ forward H lift P
private abbrev ScalarRow {h : ℕ} (s : Shape) (d : Fin (2*h) → Fin (poleRows s) → ℕ) :=
  Σ t : Fin (2*h), Σ r : Fin (poleRows s), Fin (triangle s.U + (s.U+1)*d t r)
private theorem scalarRow_card_le {h : ℕ} (s : Shape)
    (d : Fin (2*h) → Fin (poleRows s) → ℕ) (hd : ∀ t, (∑ r, d t r) ≤ groupedPoleMoment s.B s.J) :
    Fintype.card (ScalarRow s d) ≤ poleCredit h s + 2*h*(s.U+1)*groupedPoleMoment s.B s.J := by
  classical
  simp only [ScalarRow, Fintype.card_sigma, Fintype.card_fin]
  calc
    (∑ t : Fin (2*h), ∑ r : Fin (poleRows s), (triangle s.U + (s.U+1)*d t r)) ≤
        ∑ _ : Fin (2*h), (poleRows s * triangle s.U + (s.U+1)*groupedPoleMoment s.B s.J) := by
      apply Finset.sum_le_sum
      intro t _
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (hd t)) _
    _ = poleCredit h s + 2*h*(s.U+1)*groupedPoleMoment s.B s.J := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      change (2*h)*(poleRows s * triangle s.U + (s.U+1)*groupedPoleMoment s.B s.J) = _
      unfold poleCredit poleRows
      ring
private theorem simple_rank_le (hlocal : c1)
    {F ι : Type} [Field F] [CharP F K1.p] [Fintype ι] {h : ℕ}
    {H : (Polynomial F)} {lift : (Polynomial (SeedFrac F))}
    (G : SimplePoles h H lift) (s : Shape) (hs : s.B < K1.p) (P : ι → TrueSource F)
    (hP : ∀ k, Shaped s (P k)) {n : ℕ} (M : Matrix (Fin n) ι F)
    (hM : ∀ v, M.mulVec v = 0 ↔ PoleTest s H lift (Fintype.linearCombination F P v)) :
    M.rank ≤ poleCredit h s + 2*h*(s.U+1)*groupedPoleMoment s.B s.J := by
  classical
  have ht (t : Fin (2*h)) := hlocal F s hs H lift (G.root t) (G.side t) (G.a t) (G.b t) (G.c t)
    (G.vanishes t) (G.simple t) (G.b_ne t) (G.centre t)
  choose d hd tests hwindow htest using ht
  have hread (t : Fin (2*h)) (r : Fin (poleRows s)) := seedWindow_read F s.U (d t r) (G.side t)
  choose read hread using hread
  let f : (ι → F) →ₗ[F] (ScalarRow s d → F) :=
    LinearMap.pi fun r =>
      ((LinearMap.proj r.2.2).comp (read r.1 r.2.1)).comp
        ((tests r.1 r.2.1).comp (Fintype.linearCombination F P))
  have hker : LinearMap.ker f ≤ LinearMap.ker M.mulVecLin := by
    intro v hv
    apply LinearMap.mem_ker.mpr
    apply (hM v).mpr
    apply poleTest_of_local s G
    intro t
    have hv' := shaped_combination hP v
    apply htest t _ hv'
    intro r
    apply hread t r _ (hwindow t r _ hv')
    funext k
    exact congrFun (LinearMap.mem_ker.mp hv) ⟨t, r, k⟩
  have hn := Submodule.finrank_mono hker
  have hr : Module.finrank F (LinearMap.range f) ≤
      poleCredit h s + 2*h*(s.U+1)*groupedPoleMoment s.B s.J := by
    refine (LinearMap.range f).finrank_le.trans ?_
    rw [Module.finrank_pi]
    exact scalarRow_card_le s d hd
  have hf := f.finrank_range_add_finrank_ker
  have hm := M.mulVecLin.finrank_range_add_finrank_ker
  unfold Matrix.rank
  omega
theorem pole_bound (hlocal : c1) {h : ℕ} (hpos : 0 < h) (hchar : h < K1.p)
    {D : PoleData h} (Crt : CRTLift D) (word : I → L) (s : Shape) (hs : s.B < K1.p) (W : ℕ) :
    Module.finrank L (contacted h word s W) ≤
      poleCredit h s + 2*h*(s.U+1)*groupedPoleMoment s.B s.J +
        Module.finrank L (complete Crt word s W) := by
  classical
  obtain ⟨E⟩ := regular_deformation hpos hchar D Crt
  let A := contacted h word s W
  let _ : Module.Finite L A := contacted_finite h word s W
  let d := Module.finrank L A
  let basis := Module.finBasis L A
  let P : Fin d → Source := fun k => basis k
  have hP (k : Fin d) : Shaped s (P k) := contacted_shaped (basis k).property
  obtain ⟨n, M, hspecial, hg⟩ := K1_14_1_7_4.proof E s (Fin d) P hP
  let embed := genericPoint.comp (Polynomial.C (R := L))
  let _ : CharP L K1.p := charP_of_injective_ringHom (algebraMap K L).injective K1.p
  let _ : CharP GenericField K1.p :=
    charP_of_injective_ringHom (f := embed) (generic_injective.comp Polynomial.C_injective) K1.p
  have hgen := simple_rank_le hlocal E.genericPoles s hs _
    (fun k => shaped_map embed (hP k)) _ hg
  have hrank := (specialization_rank_le M).trans hgen
  let f := (M.map specialPoint).mulVecLin
  have hf : ∀ v : Fin d → L,
      Fintype.linearCombination L P v = ((basis.equivFun.symm v : A) : Source) := by
    intro v
    rw [Fintype.linearCombination_apply, Module.Basis.equivFun_symm_apply]
    symm
    simpa only [map_smul, Submodule.subtype_apply, P] using
      map_sum A.subtype (fun k => v k • basis k) Finset.univ
  have hk (v : LinearMap.ker f) :
      ((basis.equivFun.symm (v : Fin d → L) : A) : Source) ∈ complete Crt word s W := by
    have hv := (hspecial v.val).mp (LinearMap.mem_ker.mp v.property)
    rw [hf] at hv
    exact ⟨(basis.equivFun.symm v.val).property, hv⟩
  let g : LinearMap.ker f →ₗ[L] complete Crt word s W :=
    LinearMap.codRestrict _ ((A.subtype.comp basis.equivFun.symm.toLinearMap).comp
      (LinearMap.ker f).subtype) hk
  let _ : Module.Finite L (complete Crt word s W) :=
    Module.Finite.of_injective (Submodule.inclusion inf_le_left)
      (Submodule.inclusion_injective _)
  have hginj : Function.Injective g := by
    intro v w hvw
    apply Subtype.ext
    apply basis.equivFun.symm.injective
    apply Subtype.ext
    exact congrArg (fun x : complete Crt word s W => (x : Source)) hvw
  have hkd := LinearMap.finrank_le_finrank_of_injective hginj
  have hdf := f.finrank_range_add_finrank_ker
  rw [Module.finrank_pi, Fintype.card_fin] at hdf
  change Module.finrank L (LinearMap.range f) ≤ _ at hrank
  change d ≤ _
  omega
end
end P1_7_1
end
section
set_option autoImplicit false
namespace P1_7_1_1
noncomputable section
open Polynomial
open K1_14 (Shape)
open K1_14_1_7 K1_14_1_7_2
open P1_7_1 (columnCount pivotCount)
open scoped BigOperators Polynomial
abbrev Offset (s : Shape) := Fin (s.B + 2*s.J)
def firstJet (s : Shape) (t : Offset s) : ℕ := s.J - t.val
def outputLength (s : Shape) (t : Offset s) (q : Grade s) : ℕ :=
  s.B + 2*s.J - (t.val + q.val)
abbrev Column (s : Shape) (t : Offset s) :=
  Σ q : Grade s, Fin (columnCount s.B s.J t.val q.val)
abbrev Pivot (s : Shape) (t : Offset s) :=
  Σ q : Grade s, Fin (pivotCount s.B s.J t.val q.val)
def columnJet {s : Shape} {t : Offset s} (u : Column s t) : ℕ :=
  firstJet s t + u.2.val
def columnOrder {s : Shape} {t : Offset s} (u : Column s t) : ℕ :=
  t.val + columnJet u - s.J
def pascal {R : Type} [Semiring R] (l n h : ℕ) :
    Matrix (Fin (min n h)) (Fin n) R :=
  fun i j => ((l + j.val).choose i.val : R)
def PascalSpans (F : Type) [Field F] (l n h : ℕ) : Prop :=
  ∀ i < h, ∃ w : Fin (min n h) → F, ∀ j : Fin n,
    ((l + j.val).choose i : F) = ∑ r, w r * pascal l n h r j
def PascalMinor (F : Type) [Field F] (l n h : ℕ) : Prop :=
  ∃ e : Fin (min n h) ↪ Fin n,
    ((pascal (R := F) l n h).submatrix id e).det ≠ 0
def poleMatrix {R : Type} [CommSemiring R] (s : Shape) (t : Offset s) (z : R) :
    Matrix (Pivot s t) (Column s t) R :=
  fun r u =>
    let j := columnJet u
    if r.1.val ≤ u.1.val ∧ j ≤ r.1.val then
      ((j.choose r.2.val : R) * ((u.1.val - j).choose (r.1.val - j) : R)) *
        z ^ (u.1.val - r.1.val)
    else 0
def input {F : Type} [Field F] (α : F) {s : Shape} {t : Offset s} (u : Column s t) :
    TrueSource F →ₗ[F] Seed F :=
  inputTaylorCoeff α (columnJet u) (u.1.val - columnJet u) (columnOrder u)
def oneResidue {F : Type} [Field F] (a b c : F) : OneSeedFrac F :=
  let z := algebraMap (Polynomial F) (OneSeedFrac F) Polynomial.X
  algebraMap F (OneSeedFrac F) a * z /
    (algebraMap F (OneSeedFrac F) b + algebraMap F (OneSeedFrac F) c * z)
def BoundedMinors {F ι κ : Type} [Field F] [Fintype ι] [DecidableEq ι]
    (M : Matrix ι κ (OneSeedFrac F)) (D : ℕ) : Prop :=
  (∃ e : ι ↪ κ, (M.submatrix id e).det ≠ 0) ∧
  ∃ scale : OneSeedFrac F, scale ≠ 0 ∧
    ∀ e : ι ↪ κ, ∃ g : (Polynomial F), g.natDegree ≤ D ∧
      algebraMap (Polynomial F) (OneSeedFrac F) g = scale * (M.submatrix id e).det
end
end P1_7_1_1
end
section
set_option autoImplicit false
namespace P1_7_1_1
noncomputable section
open K1_14 (Shape shapeSum)
open K1_14_1_7 (Grade GradeSlot LocalRow)
open P1_7_1 (columnCount pivotCount poleRows groupedPoleMoment)
open scoped BigOperators
theorem jet_bounds (s : Shape) (t : Offset s) (q : Grade s) (i : ℕ)
    (hi : i < columnCount s.B s.J t.val q.val) :
    firstJet s t + i ≤ min q.val s.J ∧
      t.val + (firstJet s t + i) - s.J < s.B + s.J := by
  change i < min q.val (min s.J (s.B + 2*s.J - 1 - t.val)) + 1 -
    (s.J - t.val) at hi
  have hq : min q.val (min s.J (s.B + 2*s.J - 1 - t.val)) ≤ q.val := min_le_left ..
  have hj := (min_le_right q.val _).trans (min_le_left s.J (s.B + 2*s.J - 1 - t.val))
  have ht := (min_le_right q.val _).trans (min_le_right s.J (s.B + 2*s.J - 1 - t.val))
  have htl : t.val < s.B + 2*s.J := t.isLt
  unfold firstJet
  rw [le_min_iff]
  omega
private abbrev AllPivots (s : Shape) := Σ t : Offset s, Pivot s t
private abbrev AllLocalRows (s : Shape) := Σ q : Grade s, LocalRow s q.val
private def toLocal (s : Shape) (r : AllPivots s) : AllLocalRows s :=
  let t := r.1
  let q := r.2.1
  let i := r.2.2.val
  let j := firstJet s t + i
  let x := t.val + j - s.J
  have hi : i < min (columnCount s.B s.J t.val q.val) (outputLength s t q) := r.2.2.isLt
  have hj := (jet_bounds s t q i (hi.trans_le (min_le_left ..))).1
  have hrow : x < s.B + s.J - q.val := by
    have h := hi.trans_le (min_le_right _ _)
    have hjJ := hj.trans (min_le_right _ _)
    have hq := q.isLt
    dsimp [x, j, firstJet, outputLength] at *
    omega
  ⟨q, ⟨x, hrow⟩, ⟨j, Nat.lt_succ_of_le hj⟩⟩
private theorem toLocal_injective (s : Shape) : Function.Injective (toLocal s) := by
  rintro ⟨t, q, i⟩ ⟨t', q', i'⟩ h
  have hq : q = q' := congrArg Sigma.fst h
  have hx := congrArg (fun y : AllLocalRows s => y.2.1.val) h
  have hj := congrArg (fun y : AllLocalRows s => y.2.2.val) h
  change t.val + (firstJet s t + i.val) - s.J =
    t'.val + (firstJet s t' + i'.val) - s.J at hx
  change firstJet s t + i.val = firstJet s t' + i'.val at hj
  have ht : t = t' := by
    apply Fin.ext
    unfold firstJet at hx hj
    omega
  subst t'
  subst q'
  have hi : i = i' := Fin.ext (by omega)
  subst i'
  rfl
private theorem toLocal_surjective (s : Shape) : Function.Surjective (toLocal s) := by
  rintro ⟨q, x, j⟩
  have hq := q.isLt
  have hx := x.isLt
  have hj : j.val ≤ min q.val s.J := Nat.lt_succ_iff.mp j.isLt
  have hjq := hj.trans (min_le_left _ _)
  have hjJ := hj.trans (min_le_right _ _)
  let t : Offset s := ⟨x.val + s.J - j.val, by omega⟩
  have ht : t.val + j.val = x.val + s.J := by dsimp [t]; omega
  have hfirst : firstJet s t ≤ j.val := by unfold firstJet; omega
  let i := j.val - firstJet s t
  have hji : firstJet s t + i = j.val := by dsimp [i]; omega
  have hhigh : j.val ≤ s.B + 2*s.J - 1 - t.val := by omega
  have hcol : i < columnCount s.B s.J t.val q.val := by
    unfold columnCount
    change i < min q.val (min s.J (s.B + 2*s.J - 1 - t.val)) + 1 - firstJet s t
    have hmin := le_min hjq (le_min hjJ hhigh)
    omega
  have hrow : i < outputLength s t q := by
    unfold outputLength
    unfold firstJet at hji
    omega
  let r : AllPivots s := ⟨t, q, ⟨i, lt_min hcol hrow⟩⟩
  refine ⟨r, Sigma.ext rfl (heq_of_eq (Prod.ext (Fin.ext ?_) (Fin.ext ?_)))⟩
  · change t.val + (firstJet s t + i) - s.J = x.val
    omega
  · exact hji
private theorem allPivots_card (s : Shape) :
    Fintype.card (AllPivots s) = poleRows s := by
  classical
  rw [Fintype.card_congr (Equiv.ofBijective _ ⟨toLocal_injective s, toLocal_surjective s⟩)]
  simp only [AllLocalRows, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin,
    poleRows, shapeSum]
  rw [Fin.sum_univ_eq_sum_range (fun q => (s.B + s.J - q) * (min q s.J + 1)) (s.B+1)]
  apply Finset.sum_congr rfl
  intro q _
  simp [Nat.mul_comm]
def rowIndex (s : Shape) : Fin (poleRows s) ≃ AllPivots s :=
  (Fintype.equivFinOfCardEq (allPivots_card s)).symm
theorem rowIndex_sum (s : Shape) (d : ∀ t : Offset s, Pivot s t → ℕ)
    (hd : ∀ t, (∑ r, d t r) ≤ P1_7_1.offsetMoment s.B s.J t.val) :
    (∑ k, d (rowIndex s k).1 (rowIndex s k).2) ≤ groupedPoleMoment s.B s.J := by
  calc
    _ = ∑ k : AllPivots s, d k.1 k.2 :=
      Fintype.sum_equiv (rowIndex s) _ _ (fun _ => rfl)
    _ = ∑ t : Offset s, ∑ r, d t r := Fintype.sum_sigma _
    _ ≤ ∑ t : Offset s, P1_7_1.offsetMoment s.B s.J t.val :=
      Finset.sum_le_sum fun t _ => hd t
    _ = _ := Fin.sum_univ_eq_sum_range _ _
end
end P1_7_1_1
end
section
set_option autoImplicit false
namespace P1_7_1_1
noncomputable section
open Matrix
open scoped BigOperators Matrix
private def consecutive {R : Type} [Semiring R] (l m : ℕ) : Matrix (Fin m) (Fin m) R :=
  fun i j => ((l + j.val).choose i.val : R)
private theorem consecutive_det {R : Type} [CommRing R] (l m : ℕ) :
    (consecutive (R := R) l m).det = 1 := by
  let L : Matrix (Fin m) (Fin m) R := fun i k =>
    if k.val ≤ i.val then (l.choose (i.val - k.val) : R) else 0
  let U : Matrix (Fin m) (Fin m) R := fun k j => (j.val.choose k.val : R)
  have hLU : consecutive l m = L * U := by
    ext i j
    rw [Matrix.mul_apply]
    change ((l + j.val).choose i.val : R) =
      ∑ k : Fin m,
        (if k.val ≤ i.val then (l.choose (i.val - k.val) : R) else 0) *
          (j.val.choose k.val : R)
    rw [Nat.add_comm l j.val, Nat.add_choose_eq,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Nat.cast_sum,
      Fin.sum_univ_eq_sum_range (fun k =>
        (if k ≤ i.val then (l.choose (i.val - k) : R) else 0) * (j.val.choose k : R)) m]
    calc
      _ = ∑ k ∈ Finset.range (i.val + 1),
          (if k ≤ i.val then (l.choose (i.val - k) : R) else 0) * (j.val.choose k : R) := by
        apply Finset.sum_congr rfl
        intro k hk
        simp [Nat.lt_succ_iff.mp (Finset.mem_range.mp hk), mul_comm]
      _ = _ := by
        apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt i.isLt))
        intro k _ hk
        have hki : ¬ k ≤ i.val := fun h => hk (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
        simp [hki]
  have hL : L.IsLowerTriangular := by
    intro i k hik
    change (if k.val ≤ i.val then (l.choose (i.val - k.val) : R) else 0) = 0
    exact ite_eq_right (not_le_of_gt (show i.val < k.val from hik))
  have hU : U.IsUpperTriangular := by
    intro i j hij
    change (j.val.choose i.val : R) = 0
    rw [Nat.choose_eq_zero_of_lt (show j.val < i.val from hij), Nat.cast_zero]
  rw [hLU, Matrix.det_mul, Matrix.det_of_isLowerTriangular L hL, Matrix.det_of_isUpperTriangular hU]
  simp [L, U]
theorem pascal_minor (F : Type) [Field F] (l n h : ℕ) : PascalMinor F l n h := by
  let e : Fin (min n h) ↪ Fin n := Fin.castLEEmb (min_le_left n h)
  refine ⟨e, ?_⟩
  change (consecutive (R := F) l (min n h)).det ≠ 0
  rw [consecutive_det]
  exact one_ne_zero
theorem pascal_spans (F : Type) [Field F] (l n h : ℕ) : PascalSpans F l n h := by
  classical
  intro i hi
  unfold pascal
  by_cases hle : h ≤ n
  · rw [min_eq_right hle]
    let k : Fin h := ⟨i, hi⟩
    refine ⟨fun r => if r = k then 1 else 0, fun j => ?_⟩
    rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ k)]
    · simp [k]
    · intro r _ hne
      simp [hne]
  · rw [min_eq_left (le_of_not_ge hle)]
    let B := consecutive (R := F) l n
    have hB : B.det = 1 := consecutive_det l n
    let : Invertible B := B.invertibleOfIsUnitDet (hB.symm ▸ isUnit_one)
    let v : Fin n → F := fun j => ((l + j.val).choose i : F)
    refine ⟨v ᵥ* ⅟B, fun j => ?_⟩
    change v j = ((v ᵥ* ⅟B) ᵥ* B) j
    rw [Matrix.vecMul_vecMul, invOf_mul_self, Matrix.vecMul_one]
end
end P1_7_1_1
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace P1_7_1_1
noncomputable section
open Polynomial Matrix
open K1_14 (Shape)
open K1_14_1_7 (Grade)
open P1_7_1 (columnCount pivotCount largestGradeSum offsetMoment)
open scoped BigOperators Matrix Polynomial
private def minorGrade {s : Shape} {t : Offset s} (e : Pivot s t ↪ Column s t) : ℕ :=
  (∑ r, (e r).1.val) - ∑ r : Pivot s t, r.1.val
private theorem minorGrade_le {s : Shape} {t : Offset s} (e : Pivot s t ↪ Column s t) :
    minorGrade e ≤ offsetMoment s.B s.J t.val := by
  classical
  have hpivot : (∑ r : Pivot s t, r.1.val) =
      ∑ q ∈ Finset.range (s.B+1), q * pivotCount s.B s.J t.val q := by
    simp only [Pivot, Fintype.sum_sigma, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_id]
    rw [Fin.sum_univ_eq_sum_range (fun q => pivotCount s.B s.J t.val q * q) (s.B+1)]
    simp only [Nat.mul_comm (pivotCount s.B s.J t.val _) _]
  unfold minorGrade offsetMoment
  rw [hpivot]
  apply Nat.sub_le_sub_right
  unfold largestGradeSum
  apply Finset.le_inf'
  intro k _
  have hexcess :
      (∑ r, ((e r).1.val - k)) ≤ ∑ u : Column s t, (u.1.val - k) := by
    calc
      _ = ∑ u ∈ Finset.univ.map e, (u.1.val - k) :=
        (Finset.sum_map (Finset.univ : Finset (Pivot s t)) e (fun u => u.1.val - k)).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by
        intros
        positivity)
  calc
    (∑ r, (e r).1.val) ≤ ∑ r, (k + ((e r).1.val - k)) :=
      Finset.sum_le_sum fun r _ => by omega
    _ ≤ Fintype.card (Pivot s t) * k + ∑ u : Column s t, (u.1.val - k) := by
      rw [Finset.sum_add_distrib]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact Nat.add_le_add_left hexcess _
    _ = _ := by
      simp only [Pivot, Column, Fintype.sum_sigma, Fintype.card_sigma, Fintype.card_fin,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id]
      rw [Fin.sum_univ_eq_sum_range (fun q => pivotCount s.B s.J t.val q) (s.B+1),
        Fin.sum_univ_eq_sum_range (fun q => columnCount s.B s.J t.val q * (q-k)) (s.B+1)]
      simp only [Nat.mul_comm (columnCount s.B s.J t.val _) (_ - _)]
private theorem minor_power {R : Type} [CommRing R] {s : Shape} {t : Offset s}
    (e : Pivot s t ↪ Column s t) (z : R) :
    ((poleMatrix s t z).submatrix id e).det =
      ((poleMatrix s t (1 : R)).submatrix id e).det * z ^ minorGrade e := by
  classical
  rw [Matrix.det_apply', Matrix.det_apply', Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro σ _
  simp only [Matrix.submatrix_apply, id_eq, mul_assoc]
  congr 1
  by_cases hgood : ∀ i, (σ i).1.val ≤ (e i).1.val
  · have he (i : Pivot s t) :
        poleMatrix s t z (σ i) (e i) = poleMatrix s t (1 : R) (σ i) (e i) *
          z ^ ((e i).1.val - (σ i).1.val) := by
      by_cases hj : columnJet (e i) ≤ (σ i).1.val <;> simp [poleMatrix, hgood i, hj]
    have hw : (∑ i, ((e i).1.val - (σ i).1.val)) = minorGrade e := by
      rw [Finset.sum_tsub_distrib _ (fun i _ => hgood i), minorGrade,
        Equiv.sum_comp σ (fun r : Pivot s t => r.1.val)]
    simp only [he, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hw]
  · push Not at hgood
    obtain ⟨i, hi⟩ := hgood
    have hz (v : R) : poleMatrix s t v (σ i) (e i) = 0 := by
      simp [poleMatrix, not_le_of_gt hi]
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (hz z),
      Finset.prod_eq_zero (Finset.mem_univ i) (hz 1), zero_mul]
private theorem nonzero_minor {R : Type} [Field R] (s : Shape) (t : Offset s) (z : R) :
    ∃ e : Pivot s t ↪ Column s t, ((poleMatrix s t z).submatrix id e).det ≠ 0 := by
  classical
  have h (q : Grade s) := pascal_minor R (firstJet s t) (columnCount s.B s.J t.val q.val)
    (outputLength s t q)
  choose eq hEq using h
  let e : Pivot s t ↪ Column s t := ⟨fun r => ⟨r.1, eq r.1 r.2⟩, by
    rintro ⟨q, i⟩ ⟨q', j⟩ hh
    have hq : q = q' := congrArg Sigma.fst hh
    subst q'
    have heq : eq q i = eq q j := eq_of_heq ((Sigma.mk.inj_iff.mp hh).2)
    exact congrArg (Sigma.mk q) ((eq q).injective heq)⟩
  let A := (poleMatrix s t z).submatrix id e
  have htri : A.BlockTriangular (fun r => r.1) := by
    intro i j hij
    change poleMatrix s t z i (e j) = 0
    have hlt : (e j).1.val < i.1.val := hij
    simp [poleMatrix, not_le_of_gt hlt]
  refine ⟨e, ?_⟩
  change A.det ≠ 0
  rw [htri.det_fintype]
  apply Finset.prod_ne_zero_iff.mpr
  intro q _
  let f : Fin (pivotCount s.B s.J t.val q.val) ≃ {r : Pivot s t // r.1 = q} :=
    Equiv.ofBijective (fun j => ⟨⟨q, j⟩, rfl⟩) (by
      constructor
      · intro i j hh
        exact eq_of_heq ((Sigma.mk.inj_iff.mp (congrArg Subtype.val hh)).2)
      · rintro ⟨⟨q', j⟩, hq⟩
        change q' = q at hq
        subst q'
        exact ⟨j, rfl⟩)
  rw [← Matrix.det_submatrix_equiv_self f]
  have hblock : ((A.toSquareBlock (fun r => r.1) q).submatrix f f) =
      (pascal (R := R) (firstJet s t) (columnCount s.B s.J t.val q.val)
        (outputLength s t q)).submatrix id (eq q) := by
    ext i j
    have hj := ((jet_bounds s t q (eq q j).val (eq q j).isLt).1).trans (min_le_left _ _)
    change poleMatrix s t z ⟨q, i⟩ ⟨q, eq q j⟩ =
      ((firstJet s t + (eq q j).val).choose i.val : R)
    simp [poleMatrix, columnJet, hj]
  rw [hblock]
  exact hEq q
set_option maxHeartbeats 600000 in
theorem bounded_pole_minors (F : Type) [Field F] (s : Shape) (t : Offset s) (a b c : F)
    (hb : b ≠ 0) :
    BoundedMinors (poleMatrix s t (oneResidue a b c)) (offsetMoment s.B s.J t.val) := by
  let δ := offsetMoment s.B s.J t.val
  let N : (Polynomial F) := C a * Polynomial.X
  let D : (Polynomial F) := C b + C c * Polynomial.X
  let f := algebraMap (Polynomial F) (OneSeedFrac F)
  have hc (u : F) : f (C u) = algebraMap F (OneSeedFrac F) u :=
    (IsScalarTower.algebraMap_apply F (Polynomial F) (OneSeedFrac F) u).symm
  have hD : D ≠ 0 := by
    intro hz
    apply hb
    simpa [D] using congrArg (fun p : (Polynomial F) => p.coeff 0) hz
  have hDf : f D ≠ 0 := by
    simpa only [f, map_zero] using (IsFractionRing.injective (Polynomial F) (OneSeedFrac F)).ne hD
  have hz : oneResidue a b c = f N / f D := by
    simp only [oneResidue, N, D, map_mul, map_add, hc]
    rfl
  have hNdeg : N.natDegree ≤ 1 :=
    (Polynomial.natDegree_mul_le (p := C a) (q := Polynomial.X)).trans (by simp)
  have hDdeg : D.natDegree ≤ 1 := by
    unfold D
    rw [Polynomial.natDegree_C_add]
    exact Polynomial.natDegree_mul_le.trans (by simp)
  refine ⟨nonzero_minor s t _, f D ^ δ, pow_ne_zero _ hDf, ?_⟩
  intro e
  let d := minorGrade e
  let m := ((poleMatrix s t (1 : F)).submatrix id e).det
  have hd : d ≤ δ := minorGrade_le e
  let g := C m * N ^ d * D ^ (δ-d)
  refine ⟨g, ?_, ?_⟩
  · have hNd : (N ^ d).natDegree ≤ d :=
      Polynomial.natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left d hNdeg)
    have hDd : (D ^ (δ-d)).natDegree ≤ δ-d :=
      Polynomial.natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left (δ-d) hDdeg)
    have hg := Polynomial.natDegree_mul_le (p := C m * N ^ d) (q := D ^ (δ-d))
    have hm := Polynomial.natDegree_mul_le (p := C m) (q := N ^ d)
    rw [Polynomial.natDegree_C, zero_add] at hm
    change (C m * N ^ d * D ^ (δ-d)).natDegree ≤ δ
    omega
  · have hmapped : ((poleMatrix s t (1 : F)).submatrix id e).map (algebraMap F (OneSeedFrac F)) =
        (poleMatrix s t (1 : OneSeedFrac F)).submatrix id e := by
      ext i j
      simp only [Matrix.map_apply, Matrix.submatrix_apply, poleMatrix, apply_ite, map_zero,
        map_mul, map_natCast, map_pow, map_one]
      split_ifs <;> rfl
    have hm : f (C m) = ((poleMatrix s t (1 : OneSeedFrac F)).submatrix id e).det := by
      rw [hc]
      change (algebraMap F (OneSeedFrac F)) ((poleMatrix s t (1 : F)).submatrix id e).det = _
      rw [RingHom.map_det]
      exact congrArg Matrix.det hmapped
    have hpow : f D ^ δ * (f N / f D) ^ d = f N ^ d * f D ^ (δ-d) := by
      calc
        _ = f N ^ d * (f D ^ δ / f D ^ d) := by rw [div_pow]; ring
        _ = _ := by
          congr 1
          apply (div_eq_iff (pow_ne_zero _ hDf)).2
          rw [← pow_add, Nat.sub_add_cancel hd]
    rw [minor_power, hz]
    change f (C m * N ^ d * D ^ (δ-d)) =
      f D ^ δ * (((poleMatrix s t (1 : OneSeedFrac F)).submatrix id e).det * (f N / f D) ^ d)
    rw [map_mul, map_mul, map_pow, map_pow, hm, mul_left_comm (f D ^ δ), hpow]
    ac_rfl
end
end P1_7_1_1
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace P1_7_1_1
noncomputable section
open Polynomial Matrix
open K1_14 (Shape)
open K1_14_1 (otherBlock)
open K1_14_1_7 K1_14_1_7_2
open scoped BigOperators Matrix Polynomial
open K1_14_1_7_2 (taylor_seed_degree seedWeight_add window_sum)
private def seedMap (F : Type) [Field F] (side : Fin 2) : (Polynomial F) →+* SeedFrac F :=
  (algebraMap (Seed F) (SeedFrac F)).comp (Polynomial.toMvPolynomial side).toRingHom
private def fractionSeedMap (F : Type) [Field F] (side : Fin 2) :
    OneSeedFrac F →+* SeedFrac F :=
  IsFractionRing.lift (g := seedMap F side)
    ((IsFractionRing.injective (Seed F) (SeedFrac F)).comp
      (Polynomial.toMvPolynomial_injective side))
private theorem fractionSeedMap_polynomial {F : Type} [Field F] (side : Fin 2) (g : (Polynomial F)) :
    fractionSeedMap F side (algebraMap (Polynomial F) (OneSeedFrac F) g) =
      algebraMap (Seed F) (SeedFrac F) (g.toMvPolynomial side) := by
  rw [fractionSeedMap, IsFractionRing.lift_algebraMap]
  rfl
private theorem fractionSeedMap_scalar {F : Type} [Field F] (side : Fin 2) (a : F) :
    fractionSeedMap F side (algebraMap F (OneSeedFrac F) a) =
      algebraMap F (SeedFrac F) a := by
  rw [IsScalarTower.algebraMap_apply F (Polynomial F) (OneSeedFrac F), fractionSeedMap_polynomial]
  change algebraMap (Seed F) (SeedFrac F) ((Polynomial.C a).toMvPolynomial side) = _
  rw [Polynomial.toMvPolynomial_C]
  exact (IsScalarTower.algebraMap_apply F (Seed F) (SeedFrac F) a).symm
private theorem fractionSeedMap_residue {F : Type} [Field F] (side : Fin 2) (a b c : F) :
    fractionSeedMap F side (oneResidue a b c) = residue side a b c := by
  simp only [oneResidue, residue, map_div₀, map_add, map_mul, fractionSeedMap_scalar,
    fractionSeedMap_polynomial, Polynomial.toMvPolynomial_X]
def polynomialTest {F : Type} [Field F] {s : Shape} {t : Offset s}
    (α : F) (side : Fin 2) (v : Column s t → (Polynomial F)) : TrueSource F →ₗ[F] Seed F :=
  ∑ u, (v u).toMvPolynomial side • input α u
theorem polynomialTest_apply {F : Type} [Field F] {s : Shape} {t : Offset s}
    (α : F) (side : Fin 2) (v : Column s t → (Polynomial F)) (P : TrueSource F) :
    polynomialTest α side v P = ∑ u, (v u).toMvPolynomial side * input α u P := by
  simp only [polynomialTest, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
theorem side_degrees {F : Type} [Field F] (side : Fin 2) (p : (Polynomial F)) :
    (p.toMvPolynomial side).degreeOf (otherBlock side) ≤ 0 ∧
    (p.toMvPolynomial side).totalDegree ≤ p.natDegree := by
  classical
  have hsum : p.toMvPolynomial side =
      ∑ k ∈ p.support, MvPolynomial.C (p.coeff k) * MvPolynomial.X side ^ k := by
    conv_lhs => rw [p.as_sum_support_C_mul_X_pow]
    simp only [map_sum, map_mul, map_pow, Polynomial.toMvPolynomial_C,
      Polynomial.toMvPolynomial_X]
  have hne : otherBlock side ≠ side := by fin_cases side <;> decide
  rw [hsum]
  constructor
  · refine (MvPolynomial.degreeOf_sum_le _ _ _).trans (Finset.sup_le fun k _ => ?_)
    refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
    simpa [MvPolynomial.degreeOf_X_of_ne hne] using
      MvPolynomial.degreeOf_pow_le (otherBlock side) (MvPolynomial.X (R := F) side) k
  · apply MvPolynomial.totalDegree_finsetSum_le
    intro k hk
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact ((MvPolynomial.totalDegree_pow (MvPolynomial.X (R := F) side) k).trans
      (by simp)).trans (Polynomial.le_natDegree_of_mem_supp k hk)
theorem polynomialTest_window {F : Type} [Field F] {s : Shape} {t : Offset s}
    (α : F) (side : Fin 2) (v : Column s t → (Polynomial F)) {d : ℕ}
    (hd : ∀ u, (v u).natDegree ≤ d) {P : TrueSource F} (hP : Shaped s P) :
    SeedWindow s.U d side (polynomialTest α side v P) := by
  rw [polynomialTest_apply]
  apply window_sum
  intro u
  let f := (v u).toMvPolynomial side
  let g := input α u P
  have hf := side_degrees side (v u)
  have hg : g.totalDegree ≤ s.U := taylor_seed_degree s α P hP _ _ _
  have hother : (f * g).degreeOf (otherBlock side) ≤ s.U := by
    refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
    exact (Nat.add_le_add hf.1 ((MvPolynomial.degreeOf_le_totalDegree g _).trans hg)).trans_eq
      (Nat.zero_add _)
  have htotal : (f * g).totalDegree ≤ s.U + d :=
    (MvPolynomial.totalDegree_mul _ _).trans
      ((Nat.add_le_add (hf.2.trans (hd u)) hg).trans_eq (Nat.add_comm _ _))
  intro e he
  have hMem : e ∈ (f * g).support := MvPolynomial.mem_support_iff.mpr he
  refine ⟨(MvPolynomial.le_degreeOf_of_mem_support _ hMem).trans hother, ?_⟩
  rw [← seedWeight_add side e]
  exact (show K1_14_1.seedWeight e ≤ _ from MvPolynomial.le_totalDegree hMem).trans htotal
theorem polynomialTests_to_poleMatrix {F : Type} [Field F] {s : Shape} (t : Offset s)
    (α : F) (side : Fin 2) (a b c : F) (P : TrueSource F)
    (Q : Matrix (Pivot s t) (Column s t) (Polynomial F))
    (L : Matrix (Pivot s t) (Pivot s t) (OneSeedFrac F))
    (hL : poleMatrix s t (oneResidue a b c) = L * Q.map (algebraMap (Polynomial F) (OneSeedFrac F)))
    (hz : ∀ r, polynomialTest α side (Q r) P = 0) :
    poleMatrix s t (residue side a b c) *ᵥ
      (fun u => algebraMap (Seed F) (SeedFrac F) (input α u P)) = 0 := by
  let f := fractionSeedMap F side
  let V : Column s t → SeedFrac F := fun u => algebraMap (Seed F) (SeedFrac F) (input α u P)
  let Q' : Matrix (Pivot s t) (Column s t) (SeedFrac F) := Q.map (seedMap F side)
  have hM : (poleMatrix s t (oneResidue a b c)).map f = poleMatrix s t (residue side a b c) := by
    ext r u
    simp only [Matrix.map_apply, poleMatrix, f, apply_ite, map_zero, map_mul, map_natCast,
      map_pow, fractionSeedMap_residue]
    split_ifs <;> rfl
  have hQ : (Q.map (algebraMap (Polynomial F) (OneSeedFrac F))).map f = Q' := by
    ext r u
    exact fractionSeedMap_polynomial side (Q r u)
  have hV : Q' *ᵥ V = 0 := by
    funext r
    change (∑ u, algebraMap (Seed F) (SeedFrac F) ((Q r u).toMvPolynomial side) *
      algebraMap (Seed F) (SeedFrac F) (input α u P)) = 0
    have hh := congrArg (algebraMap (Seed F) (SeedFrac F)) (hz r)
    simpa only [polynomialTest_apply, map_sum, map_mul, map_zero] using hh
  change poleMatrix s t (residue side a b c) *ᵥ V = 0
  rw [← hM, hL, Matrix.map_mul, hQ, ← Matrix.mulVec_mulVec, hV, Matrix.mulVec_zero]
end
end P1_7_1_1
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace P1_7_1_1
noncomputable section
open Polynomial Matrix
open K1_14 (Shape)
open K1_14_1_7 K1_14_1_7_2
open P1_7_1 (columnCount)
open scoped BigOperators Matrix Polynomial
def c1 : Prop :=
  ∀ (F : Type) [Field F] (s : Shape) (α : F) (z : SeedFrac F),
    (∀ (t : Offset s) (q : Grade s),
      PascalSpans (SeedFrac F) (firstJet s t) (columnCount s.B s.J t.val q.val)
        (outputLength s t q)) →
    ∀ P : TrueSource F, Shaped s P →
      (∀ t : Offset s, poleMatrix s t z *ᵥ
        (fun u => algebraMap (Seed F) (SeedFrac F) (input α u P)) = 0) →
      ∀ (q : Grade s) (k : GradeSlot s q.val),
        (Polynomial.X (R := SeedFrac F)) ^ (s.B+s.J) ∣
          zeroGrade s q.val (localSlots s α z P q) k
def c2 : Prop :=
  ∀ (F ι κ : Type) [Field F] [Fintype ι] [DecidableEq ι] [Fintype κ]
    (M : Matrix ι κ (OneSeedFrac F)) (D : ℕ), BoundedMinors M D →
    ∃ (Q : Matrix ι κ (Polynomial F)) (L : Matrix ι ι (OneSeedFrac F)) (d : ι → ℕ),
      M = L * Q.map (algebraMap (Polynomial F) (OneSeedFrac F)) ∧
      (∀ r u, (Q r u).natDegree ≤ d r) ∧ (∑ r, d r) ≤ D
theorem of_children (hLocal : c1) (hBasis : c2) :
    P1_7_1.c1 := by
  classical
  intro F _ _ s _ H lift α side a b c hH _ hb hz
  have hRows (t : Offset s) :=
    hBasis F (Pivot s t) (Column s t) _ _ (bounded_pole_minors F s t a b c hb)
  choose Q L d hL hdeg hsum using hRows
  let tests (t : Offset s) (r : Pivot s t) := polynomialTest α side (Q t r)
  let e := rowIndex s
  refine ⟨fun k => d (e k).1 (e k).2, rowIndex_sum s d hsum,
    fun k => tests (e k).1 (e k).2, ?_, ?_⟩
  · intro k P hP
    exact polynomialTest_window α side _ (hdeg _ _) hP
  · intro P hP hzero
    have ht (t : Offset s) (r : Pivot s t) : tests t r P = 0 := by
      let testAt (k : Σ t : Offset s, Pivot s t) := tests k.1 k.2 P
      have hk : testAt (e (e.symm ⟨t, r⟩)) = 0 := hzero (e.symm ⟨t, r⟩)
      rw [e.apply_symm_apply] at hk
      exact hk
    let z := residue side a b c
    have hslots := hLocal F s α z
      (fun t q => pascal_spans (SeedFrac F) (firstJet s t)
        (columnCount s.B s.J t.val q.val) (outputLength s t q)) P hP
      (fun t => polynomialTests_to_poleMatrix t α side a b c P (Q t) (L t) (hL t) (ht t))
    have hd := K1_14_1_7_2_2.proof F s (localSlots s α z P) hslots
    rw [← K1_14_1_7_2_1.proof F s α z P hP] at hd
    exact transfer_dvd H lift α z (s.B+s.J) P hH hz
      (linear_pole_dvd α z (s.B+s.J) P hd)
end
end P1_7_1_1
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace P1_7_1_1_1
noncomputable section
open Polynomial Matrix
open K1_14 (Shape)
open K1_14_1_7 K1_14_1_7_2 P1_7_1_1
open P1_7_1 (columnCount pivotCount)
open scoped BigOperators Matrix Polynomial
open K1_14_1_7_1 (coeff_zeroGrade)
private abbrev JetIndex (s : Shape) (t : Offset s) (q : Grade s) :=
  Fin (columnCount s.B s.J t.val q.val)
private theorem sum_embedding {A D M : Type} [Fintype A] [Fintype D] [AddCommMonoid M]
    (e : A ↪ D) (f : D → M) (h : ∀ d, (∀ a, e a ≠ d) → f d = 0) :
    ∑ d, f d = ∑ a, f (e a) := by
  classical
  rw [← Finset.sum_map Finset.univ e]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro d _ hd
  exact h d fun a ha => hd (Finset.mem_map.mpr ⟨a, Finset.mem_univ _, ha⟩)
private theorem column_index (s : Shape) (t : Offset s) (q : Grade s) (j : ℕ)
    (hj : j ≤ min q.val s.J) (hfirst : firstJet s t ≤ j)
    (hx : t.val + j - s.J < s.B + s.J) :
    j - firstJet s t < columnCount s.B s.J t.val q.val := by
  have ht := t.isLt
  have hhigh : j ≤ s.B + 2*s.J - 1 - t.val := by omega
  have hmin := le_min (hj.trans (min_le_left _ _))
    (le_min (hj.trans (min_le_right _ _)) hhigh)
  change j - firstJet s t < min q.val (min s.J (s.B + 2*s.J - 1 - t.val)) + 1 -
    firstJet s t
  omega
private theorem columnCount_le (s : Shape) (t : Offset s) {q q' : Grade s}
    (h : q.val ≤ q'.val) :
    columnCount s.B s.J t.val q.val ≤ columnCount s.B s.J t.val q'.val := by
  unfold columnCount
  exact Nat.sub_le_sub_right (Nat.add_le_add_right (min_le_min_right _ h) 1) _
private def gradeShift (s : Shape) (q : Grade s) : Shift s q ↪ Grade s where
  toFun p := ⟨q.val + p.val, by
    have hq := q.isLt
    have hp := p.isLt
    omega⟩
  inj' _ _ h := Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))
private def slotEmbedding (s : Shape) (t : Offset s) (q : Grade s) :
    JetIndex s t q ↪ GradeSlot s q.val where
  toFun a := ⟨firstJet s t + a.val,
    Nat.lt_succ_of_le (jet_bounds s t q a.val a.isLt).1⟩
  inj' _ _ h := Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))
private def translatedCoeff {F : Type} [Field F] {s : Shape}
    (α : F) (z : SeedFrac F) (P : TrueSource F) (q : Grade s) (j x : ℕ) : SeedFrac F :=
  ∑ p : Shift s q,
    (((q.val - j + p.val).choose (q.val - j) : SeedFrac F) * z ^ p.val) *
      algebraMap (Seed F) (SeedFrac F) (inputTaylorCoeff α j (q.val - j + p.val) x P)
private theorem localSlots_coeff {F : Type} [Field F] (s : Shape)
    (α : F) (z : SeedFrac F) (P : TrueSource F) (q : Grade s) (j : GradeSlot s q.val)
    (x : ℕ) :
    (localSlots s α z P q j).coeff x = translatedCoeff α z P q j.val x := by
  simp only [localSlots, finsetSum_coeff, coeff_C_mul, coeff_map, inputOrdinate,
    translatedCoeff, inputTaylorCoeff_apply]
private theorem pivot_read {F : Type} [Field F] (s : Shape) (t : Offset s)
    (α : F) (z : SeedFrac F) (P : TrueSource F) (q : Grade s)
    (i : Fin (pivotCount s.B s.J t.val q.val)) :
    (poleMatrix s t z *ᵥ
        (fun u => algebraMap (Seed F) (SeedFrac F) (input α u P))) ⟨q, i⟩ =
      ∑ a : JetIndex s t q, ((firstJet s t + a.val).choose i.val : SeedFrac F) *
        translatedCoeff α z P q (firstJet s t + a.val)
          (t.val + (firstJet s t + a.val) - s.J) := by
  classical
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sigma]
  let f (q' : Grade s) (a : JetIndex s t q') :=
    poleMatrix s t z ⟨q, i⟩ ⟨q', a⟩ *
      algebraMap (Seed F) (SeedFrac F) (input α ⟨q', a⟩ P)
  change (∑ q', ∑ a, f q' a) = _
  rw [sum_embedding (gradeShift s q) (fun q' => ∑ a, f q' a)]
  · simp only [translatedCoeff, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p _
    let q' := gradeShift s q p
    have hqq : q.val ≤ q'.val := Nat.le_add_right _ _
    let e : JetIndex s t q ↪ JetIndex s t q' :=
      Fin.castLEEmb (columnCount_le s t hqq)
    change (∑ a, f q' a) = _
    rw [sum_embedding e (f q')]
    · apply Finset.sum_congr rfl
      intro a _
      let j := firstJet s t + a.val
      have hj : j ≤ q.val := (jet_bounds s t q a.val a.isLt).1.trans (min_le_left _ _)
      have hp : q'.val - q.val = p.val := by
        change q.val + p.val - q.val = p.val
        omega
      have hOrd : q'.val - j = q.val - j + p.val := by
        change q.val + p.val - j = q.val - j + p.val
        omega
      change (if q.val ≤ q'.val ∧ j ≤ q.val then
        ((j.choose i.val : SeedFrac F) * ((q'.val - j).choose (q.val - j) : SeedFrac F)) *
          z ^ (q'.val - q.val) else 0) *
          algebraMap (Seed F) (SeedFrac F)
            (inputTaylorCoeff α j (q'.val - j) (t.val + j - s.J) P) = _
      rw [ite_eq_left ⟨hqq, hj⟩, hp, hOrd]
      simp only [j, mul_assoc]
    · intro a ha
      have hj : ¬ firstJet s t + a.val ≤ q.val := by
        intro hj
        have hb := jet_bounds s t q' a.val a.isLt
        have hi := column_index s t q (firstJet s t + a.val)
          (le_min hj (hb.1.trans (min_le_right _ _))) (Nat.le_add_right _ _) hb.2
        have ha' : a.val < columnCount s.B s.J t.val q.val := by omega
        exact ha ⟨a.val, ha'⟩ (Fin.ext rfl)
      simp [f, poleMatrix, columnJet, hj]
  · intro q' h
    have hl : ¬ q.val ≤ q'.val := by
      intro hqq
      have hq' := q'.isLt
      let p : Shift s q := ⟨q'.val - q.val, by omega⟩
      exact h p (Fin.ext (by change q.val + (q'.val - q.val) = q'.val; omega))
    apply Finset.sum_eq_zero
    intro a _
    have hz : poleMatrix s t z ⟨q, i⟩ ⟨q', a⟩ = 0 := by
      unfold poleMatrix
      exact ite_eq_right (fun h => hl h.1)
    simp only [f, hz, zero_mul]
private theorem coeff_read {F : Type} [Field F] (s : Shape) (t : Offset s)
    (α : F) (z : SeedFrac F) (P : TrueSource F) (q : Grade s)
    (k : GradeSlot s q.val) (l : ℕ) (hl : l < s.B + s.J)
    (ht : t.val + q.val + k.val = l + s.J) :
    (zeroGrade s q.val (localSlots s α z P q) k).coeff l =
      ∑ a : JetIndex s t q, ((firstJet s t + a.val).choose k.val : SeedFrac F) *
        translatedCoeff α z P q (firstJet s t + a.val)
          (t.val + (firstJet s t + a.val) - s.J) := by
  classical
  rw [coeff_zeroGrade, sum_embedding (slotEmbedding s t q)]
  · apply Finset.sum_congr rfl
    intro a _
    let j := firstJet s t + a.val
    have hj := (jet_bounds s t q a.val a.isLt).1.trans (min_le_left _ _)
    have hshift : q.val - j + k.val ≤ l := by
      have hfirst : s.J ≤ t.val + j := by
        dsimp [j, firstJet]
        omega
      omega
    have hx : l - (q.val - j + k.val) = t.val + j - s.J := by omega
    change (if k.val ≤ j ∧ q.val - j + k.val ≤ l then
      (j.choose k.val : SeedFrac F) * (localSlots s α z P q (slotEmbedding s t q a)).coeff
        (l - (q.val - j + k.val)) else 0) = _
    by_cases hk : k.val ≤ j
    · rw [ite_eq_left ⟨hk, hshift⟩, hx, localSlots_coeff]
      rfl
    · change _ = (j.choose k.val : SeedFrac F) *
        translatedCoeff α z P q j (t.val + j - s.J)
      rw [ite_eq_right (fun h => hk h.1), Nat.choose_eq_zero_of_lt (lt_of_not_ge hk),
        Nat.cast_zero, zero_mul]
  · intro j hj
    split_ifs with h
    · exfalso
      have hjmin : j.val ≤ min q.val s.J := Nat.lt_succ_iff.mp j.isLt
      have hjq := hjmin.trans (min_le_left _ _)
      have hshift := h.2
      have hfirst : firstJet s t ≤ j.val := by unfold firstJet; omega
      have hx : t.val + j.val - s.J < s.B + s.J := by omega
      let a : JetIndex s t q := ⟨j.val - firstJet s t, column_index s t q j.val hjmin hfirst hx⟩
      apply hj a
      apply Fin.ext
      change firstJet s t + (j.val - firstJet s t) = j.val
      omega
    · rfl
private theorem pascal_sum_zero {E : Type} [Field E] {a n h : ℕ}
    (hs : PascalSpans E a n h) (v : Fin n → E)
    (hv : ∀ r, (∑ j, pascal a n h r j * v j) = 0) (k : ℕ) (hk : k < h) :
    (∑ j : Fin n, ((a + j.val).choose k : E) * v j) = 0 := by
  obtain ⟨w, hw⟩ := hs k hk
  simp only [hw, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, hv, mul_zero, Finset.sum_const_zero]
theorem proof : P1_7_1_1.c1 := by
  intro F _ s α z hs P _ hm q k
  apply Polynomial.X_pow_dvd_iff.mpr
  intro l hl
  by_cases ht : q.val + k.val ≤ l + s.J
  · let t : Offset s := ⟨l + s.J - (q.val + k.val), by omega⟩
    have ht' : t.val + q.val + k.val = l + s.J := by dsimp [t]; omega
    have hk : k.val < outputLength s t q := by unfold outputLength; omega
    rw [coeff_read s t α z P q k l hl ht']
    let v (j : JetIndex s t q) :=
      translatedCoeff α z P q (firstJet s t + j.val) (t.val + (firstJet s t + j.val) - s.J)
    apply pascal_sum_zero (hs t q) v _ k.val hk
    intro r
    have hr := congrFun (hm t) (⟨q, r⟩ : Pivot s t)
    rw [pivot_read] at hr
    exact hr
  · rw [coeff_zeroGrade]
    apply Finset.sum_eq_zero
    intro j _
    have hj : j.val ≤ min q.val s.J := Nat.lt_succ_iff.mp j.isLt
    have hjq := hj.trans (min_le_left _ _)
    have hjJ := hj.trans (min_le_right _ _)
    have hn : ¬ q.val - j.val + k.val ≤ l := by omega
    simp [hn]
end
end P1_7_1_1_1
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace P1_7_1_1_2
noncomputable section
open Polynomial Matrix
open scoped Polynomial BigOperators
variable {F ι κ : Type} [Field F] [Fintype ι] [DecidableEq ι] [Fintype κ]
local notation "K" => P1_7_1_1.OneSeedFrac F
local notation "φ" => algebraMap (Polynomial F) K
private theorem det_rectangular_mul {R : Type} [CommRing R]
    (Q : Matrix ι κ R) (T : Matrix κ ι R) :
    (Q * T).det = ∑ f : ι → κ, (∏ j, T (f j) j) * (Q.submatrix id f).det := by
  classical
  calc
    (Q * T).det = ∑ f : ι → κ, ∑ σ : Equiv.Perm ι,
        (↑↑(Equiv.Perm.sign σ) : R) * ∏ i, Q (σ i) (f i) * T (f i) i := by
      simp only [Matrix.det_apply', Matrix.mul_apply, Finset.prod_univ_sum,
        Finset.mul_sum, Fintype.piFinset_univ]
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro f _
      simp only [Matrix.det_apply', Finset.mul_sum, Matrix.submatrix_apply, id_eq,
        Finset.prod_mul_distrib, mul_comm, mul_assoc]
private theorem scale_polynomial (Q : Matrix ι κ (Polynomial F)) (T : Matrix κ ι (Polynomial F))
    (hQT : Q * T = 1) (t : K)
    (h : ∀ f : ι → κ, ∃ g : (Polynomial F), φ g = t * φ (Q.submatrix id f).det) :
    ∃ g : (Polynomial F), φ g = t := by
  classical
  choose g hg using h
  refine ⟨∑ f : ι → κ, (∏ j, T (f j) j) * g f, ?_⟩
  have hh := det_rectangular_mul Q T
  rw [hQT, Matrix.det_one] at hh
  have he := congrArg φ hh
  simp only [map_one, map_sum, map_mul] at he
  simp only [map_sum, map_mul, hg]
  calc
    _ = t * ∑ f : ι → κ, φ (∏ j, T (f j) j) * φ (Q.submatrix id f).det := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun f _ => mul_left_comm _ _ _
    _ = t := by rw [← he, mul_one]
theorem minor_degree_le (M : Matrix ι κ K) (D : ℕ)
    (Q : Matrix ι κ (Polynomial F)) (T : Matrix κ ι (Polynomial F)) (L : Matrix ι ι K)
    (hQT : Q * T = 1) (hM : M = L * Q.map φ) (hb : P1_7_1_1.BoundedMinors M D)
    (e : ι ↪ κ) (he : (Q.submatrix id e).det ≠ 0) :
    (Q.submatrix id e).det.natDegree ≤ D := by
  classical
  obtain ⟨⟨e₀, he₀⟩, scale, hscale, hminors⟩ := hb
  have hdet (f : ι → κ) :
      (M.submatrix id f).det = L.det * φ (Q.submatrix id f).det := by
    rw [hM, Matrix.submatrix_mul _ _ id id f Function.bijective_id,
      Matrix.submatrix_id_id, Matrix.det_mul, RingHom.map_det]
    rfl
  have hL : L.det ≠ 0 := by
    intro hz
    exact he₀ (by rw [hdet, hz, zero_mul])
  have hall (f : ι → κ) : ∃ g : (Polynomial F), φ g = (scale * L.det) * φ (Q.submatrix id f).det := by
    by_cases hf : Function.Injective f
    · let e' : ι ↪ κ := ⟨f, hf⟩
      obtain ⟨g, _, hg⟩ := hminors e'
      change φ g = scale * (M.submatrix id f).det at hg
      rw [hdet, ← mul_assoc] at hg
      exact ⟨g, hg⟩
    · obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.mp hf
      have hz : (Q.submatrix id f).det = 0 :=
        Matrix.det_zero_of_column_eq hne (fun u => congrArg (Q u) hij)
      exact ⟨0, by rw [hz, map_zero, mul_zero]⟩
  obtain ⟨p, hp⟩ := scale_polynomial Q T hQT (scale * L.det) hall
  have hp0 : p ≠ 0 := by
    intro hz
    exact (mul_ne_zero hscale hL) (by rw [← hp, hz, map_zero])
  obtain ⟨g, hg, hge⟩ := hminors e
  have hmul : g = p * (Q.submatrix id e).det := by
    apply IsFractionRing.injective (Polynomial F) K
    rw [hge, hdet, map_mul, hp, mul_assoc]
  rw [hmul, Polynomial.natDegree_mul hp0 he] at hg
  exact (Nat.le_add_left _ _).trans hg
end
end P1_7_1_1_2
end
section
set_option autoImplicit false
namespace P1_7_1_1_2
open scoped BigOperators
theorem proof : P1_7_1_1.c2 := by
  intro F ι κ _ _ _ _ M D hM
  obtain ⟨Q, T, L, d, hQT, hL, hdeg, hlead⟩ :=
    exists_reduced_rows M (exists_split_rows M hM.1)
  obtain ⟨e, he, hd⟩ := exists_minor_of_degree_sum Q d hdeg hlead
  exact ⟨Q, L, d, hL, hdeg, hd.trans (minor_degree_le M D Q T L hQT hL hM e he)⟩
end P1_7_1_1_2
end
section
namespace P1_7_1_2
open Finset
open K1_14 (Shape shapeSum)
open P1_7_1 (nodeRows)
open scoped BigOperators
open K1_14_5 (shape_sum_flip)
private def atNode (m J q j : ℕ) : ℕ := m + min q J - (q + 2*j)
private def twiceGrade (k i : ℕ) : ℕ :=
  k*(k+1) + (6*k+2)*i + 8*i*i
def sixPerNode (k J : ℕ) : ℕ :=
  3*(J+1)*k*(k+1) + 3*(3*k+1)*J*(J+1) + 4*J*(J+1)*(2*J+1)
private theorem twice_descending (d : ℕ) :
    2 * (∑ i ∈ range d, (d-i)) = d*(d+1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [sum_range_succ']
    simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero, mul_add, ih]
    ring
private theorem three_grade_sum (k J : ℕ) :
    3 * (∑ i ∈ range (J+1), twiceGrade k i) = sixPerNode k J := by
  induction J with
  | zero => simp [twiceGrade, sixPerNode, mul_assoc]
  | succ J ih =>
    rw [sum_range_succ, mul_add, ih]
    unfold twiceGrade sixPerNode
    ring
private theorem twice_at_derivative {m B J j : ℕ} (hm : 2*J ≤ m)
    (hB : m+J ≤ B+1) (hj : j ≤ J) :
    2 * (∑ q ∈ Ico j (B+1), atNode m J q j) = twiceGrade (m-2*J) (J-j) := by
  let d := m - 2*j
  have hhead : (∑ q ∈ Ico j J, atNode m J q j) = (J-j)*d := by
    calc
      _ = ∑ _q ∈ Ico j J, d := by
        apply sum_congr rfl
        intro q hq
        unfold atNode
        rw [min_eq_left (mem_Ico.mp hq).2.le]
        dsimp [d]
        omega
      _ = _ := by simp [Nat.card_Ico]
  have htail : (∑ q ∈ Ico J (B+1), atNode m J q j) =
      ∑ i ∈ range d, (d-i) := by
    rw [sum_Ico_eq_sum_range]
    calc
      _ = ∑ i ∈ range (B+1-J), (d-i) := by
        apply sum_congr rfl
        intro i _
        unfold atNode
        rw [min_eq_right (by omega : J ≤ J+i)]
        dsimp [d]
        omega
      _ = _ := by
        symm
        apply sum_subset (range_mono (show d ≤ B+1-J by dsimp [d]; omega))
        intro i _ hi
        have hdi : d ≤ i := by simpa only [mem_range, not_lt] using hi
        exact Nat.sub_eq_zero_of_le hdi
  rw [← sum_Ico_consecutive (atNode m J · j) hj (show J ≤ B+1 by omega),
    hhead, htail, mul_add, twice_descending]
  have hd : d = (m-2*J) + 2*(J-j) := by dsimp [d]; omega
  rw [hd]
  unfold twiceGrade
  ring
theorem six_nodeRows (s : Shape) (hm : 2*s.J ≤ s.m) (hB : s.m+s.J ≤ s.B+1) :
    6 * nodeRows s = 262144 * sixPerNode (s.m-2*s.J) s.J := by
  change 6 * (262144 * shapeSum s (fun q j => atNode s.m s.J q j)) = _
  unfold shapeSum
  rw [shape_sum_flip]
  let f (j : ℕ) := ∑ q ∈ Ico j (s.B+1), atNode s.m s.J q j
  let k := s.m-2*s.J
  change 6 * (262144 * (∑ j ∈ range (s.J+1), f j)) = 262144 * sixPerNode k s.J
  calc
    _ = 262144 * (3 * (2 * ∑ j ∈ range (s.J+1), f j)) := by ring
    _ = 262144 * (3 * ∑ j ∈ range (s.J+1), twiceGrade k (s.J-j)) := by
      rw [mul_sum]
      refine congrArg (fun n : ℕ => 262144 * (3*n)) (sum_congr rfl fun j hj => ?_)
      exact twice_at_derivative hm hB (Nat.lt_succ_iff.mp (mem_range.mp hj))
    _ = _ := by
      have hreflect : (∑ j ∈ range (s.J+1), twiceGrade k (s.J-j)) =
          ∑ j ∈ range (s.J+1), twiceGrade k j := by
        simpa only [Nat.add_sub_cancel] using sum_range_reflect (twiceGrade k) (s.J+1)
      rw [hreflect, three_grade_sum]
end P1_7_1_2
end
section
namespace P1_7_1_3
open P1_7 (Bank)
def ramp (a q : ℕ) : ℕ := q + 1 - a
def low (J t : ℕ) : ℕ := J - t
def high (B J t : ℕ) : ℕ := min J (B + 2*J - 1 - t)
def width (B J t : ℕ) : ℕ := high B J t + 1 - low J t
def edge (B J t : ℕ) : ℕ := B + 2*J - t
def peak (B J t : ℕ) : ℕ :=
  min (width B J t) ((edge B J t - low J t + 1) / 2)
def productSum6 (n a b : ℕ) : ℕ :=
  6*n*a*b + 3*(a+b)*n*(n-1) + n*(n-1)*(2*(n-1)+1)
def rampCount6 (N a : ℕ) : ℕ :=
  let n := N-a
  3*n*(n+1)
def rampWeight6 (N a : ℕ) : ℕ := productSum6 (N-a) a 1
def rampExcess6 (N k a : ℕ) : ℕ :=
  let s := max (k+1) a
  productSum6 (N-s) (s-k) (s+1-a)
def pivotVolume6 (B J t : ℕ) (stat : ℕ → ℕ) : ℕ :=
  let a := low J t
  let e := edge B J t
  let h := peak B J t
  stat a + stat (e+1) - (stat (a+h) + stat (e+1-h))
def columnVolume6 (B J t : ℕ) (stat : ℕ → ℕ) : ℕ :=
  let a := low J t
  stat a - stat (a + width B J t)
def pivotRank6 (B J t : ℕ) : ℕ := pivotVolume6 B J t (rampCount6 (B+1))
def pivotWeight6 (B J t : ℕ) : ℕ := pivotVolume6 B J t (rampWeight6 (B+1))
def excess6 (B J t k : ℕ) : ℕ := columnVolume6 B J t (rampExcess6 (B+1) k)
def triangularCut (omitted : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | fuel+1, lo, hi =>
    if lo+1 < hi then
      let mid := (lo+hi)/2
      if mid*(mid+1) ≤ 2*omitted then triangularCut omitted fuel mid hi
      else triangularCut omitted fuel lo mid
    else lo
def threshold (B J t : ℕ) : ℕ :=
  let R := pivotRank6 B J t / 6
  let w := width B J t
  let h := high B J t
  if R ≤ w * (B+1-h) then B - (R-1)/w else
    let omitted := columnVolume6 B J t (rampCount6 (B+1)) / 6 - R
    min B (low J t + triangularCut omitted 16 0 (w+1))
def offsetEstimate (B J t : ℕ) : ℕ :=
  let k := threshold B J t
  (pivotRank6 B J t * k + excess6 B J t k - pivotWeight6 B J t) / 6
def evaluate (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => evaluate f n + f n
def blockEstimate (B J start length : ℕ) : ℕ :=
  evaluate (fun i => offsetEstimate B J (start+i)) length
def momentEstimate (B J : ℕ) : ℕ := blockEstimate B J J (B+J)
end P1_7_1_3
end
section
namespace P1_7_1_3
open Finset P1_7_1
private theorem product_sum (n a b : ℕ) :
    6 * (∑ i ∈ range n, (a+i)*(b+i)) = productSum6 n a b := by
  induction n with
  | zero => simp [productSum6]
  | succ n ih =>
    rw [sum_range_succ, Nat.mul_add, ih]
    cases n with
    | zero => simp [productSum6, Nat.mul_assoc]
    | succ m => simp only [productSum6, Nat.succ_sub_one]; ring
private theorem count_sum (n : ℕ) :
    6 * (∑ i ∈ range n, (i+1)) = 3*n*(n+1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, Nat.mul_add, ih]; ring
theorem sum_after (f : ℕ → ℕ) (N s : ℕ) (hz : ∀ q < s, f q = 0) :
    (∑ q ∈ range N, f q) = ∑ i ∈ range (N-s), f (s+i) := by
  by_cases h : s ≤ N
  · conv_lhs => rw [← Nat.add_sub_of_le h, sum_range_add]
    rw [sum_eq_zero (fun q hq => hz q (mem_range.mp hq)), zero_add]
  · rw [Nat.sub_eq_zero_of_le (by omega : N ≤ s), sum_range_zero]
    exact sum_eq_zero fun q hq => hz q (by have := mem_range.mp hq; omega)
theorem ramp_count (N a : ℕ) :
    6 * (∑ q ∈ range N, ramp a q) = rampCount6 N a := by
  rw [sum_after (ramp a) N a (fun q hq => by unfold ramp; omega)]
  unfold rampCount6
  rw [← count_sum]
  congr 1
  exact sum_congr rfl fun i _ => by unfold ramp; omega
private theorem ramp_weight (N a : ℕ) :
    6 * (∑ q ∈ range N, q * ramp a q) = rampWeight6 N a := by
  rw [sum_after (fun q => q * ramp a q) N a
    (fun q hq => by rw [show ramp a q = 0 by unfold ramp; omega, mul_zero])]
  unfold rampWeight6
  rw [← product_sum]
  congr 1
  exact sum_congr rfl fun i _ => by
    rw [show ramp a (a+i) = 1+i by unfold ramp; omega]
private theorem ramp_excess (N k a : ℕ) :
    6 * (∑ q ∈ range N, (q-k) * ramp a q) = rampExcess6 N k a := by
  let s := max (k+1) a
  have hs₁ : k+1 ≤ s := le_max_left _ _
  have hs₂ : a ≤ s := le_max_right _ _
  have hz (q : ℕ) (hq : q < s) : (q-k) * ramp a q = 0 := by
    by_cases h : q ≤ k
    · rw [Nat.sub_eq_zero_of_le h, zero_mul]
    · rw [show ramp a q = 0 by dsimp [s, ramp] at *; omega, mul_zero]
  rw [sum_after _ N s hz]
  change _ = productSum6 (N-s) (s-k) (s+1-a)
  rw [← product_sum]
  congr 1
  exact sum_congr rfl fun i _ => by
    rw [show s+i-k = s-k+i by omega, show ramp a (s+i) = s+1-a+i by unfold ramp; omega]
private theorem column_row (B J t q : ℕ) :
    columnCount B J t q + ramp (low J t + width B J t) q = ramp (low J t) q := by
  unfold columnCount ramp width low high
  dsimp only
  omega
private theorem pivot_row (B J t q : ℕ) :
    pivotCount B J t q + ramp (low J t + peak B J t) q +
      ramp (edge B J t + 1 - peak B J t) q =
        ramp (low J t) q + ramp (edge B J t + 1) q := by
  have hc := column_row B J t q
  let a := low J t
  let e := edge B J t
  let w := width B J t
  let h := peak B J t
  change columnCount B J t q + ramp (a+w) q = ramp a q at hc
  have hae : a ≤ e := by dsimp [a, e, low, edge]; omega
  have hh : h = min w ((e-a+1)/2) := rfl
  have hp : pivotCount B J t q = min (columnCount B J t q) (e-q) := by
    unfold pivotCount
    rw [show B + 2*J - (t+q) = e-q by dsimp [e, edge]; omega]
  change pivotCount B J t q + ramp (a+h) q + ramp (e+1-h) q =
    ramp a q + ramp (e+1) q
  simp only [ramp] at hc ⊢
  by_cases hq : q < a+h
  · omega
  · by_cases hq' : q < e+1-h
    · omega
    · omega
private theorem pivot_volume (B J t : ℕ) (f stat : ℕ → ℕ)
    (hs : ∀ a, stat a = 6 * (∑ q ∈ range (B+1), f q * ramp a q)) :
    6 * (∑ q ∈ range (B+1), f q * pivotCount B J t q) = pivotVolume6 B J t stat := by
  unfold pivotVolume6
  simp only [hs]
  have heq :
      (∑ q ∈ range (B+1), (f q * pivotCount B J t q + f q * ramp (low J t + peak B J t) q +
        f q * ramp (edge B J t + 1 - peak B J t) q)) =
      ∑ q ∈ range (B+1), (f q * ramp (low J t) q + f q * ramp (edge B J t + 1) q) := by
    apply sum_congr rfl
    intro q _
    simp only [← Nat.mul_add, pivot_row]
  simp only [sum_add_distrib] at heq
  omega
theorem column_volume (B J t : ℕ) (f stat : ℕ → ℕ)
    (hs : ∀ a, stat a = 6 * (∑ q ∈ range (B+1), f q * ramp a q)) :
    6 * (∑ q ∈ range (B+1), f q * columnCount B J t q) = columnVolume6 B J t stat := by
  unfold columnVolume6
  simp only [hs]
  have heq :
      (∑ q ∈ range (B+1), (f q * columnCount B J t q + f q * ramp (low J t + width B J t) q)) =
      ∑ q ∈ range (B+1), f q * ramp (low J t) q := by
    apply sum_congr rfl
    intro q _
    rw [← Nat.mul_add, column_row]
  simp only [sum_add_distrib] at heq
  omega
theorem pivot_rank (B J t : ℕ) :
    6 * (∑ q ∈ range (B+1), pivotCount B J t q) = pivotRank6 B J t := by
  simpa only [one_mul, pivotRank6] using
    pivot_volume B J t (fun _ => 1) (rampCount6 (B+1))
      (fun a => by simpa only [one_mul] using (ramp_count (B+1) a).symm)
theorem pivot_weight (B J t : ℕ) :
    6 * (∑ q ∈ range (B+1), q * pivotCount B J t q) = pivotWeight6 B J t :=
  pivot_volume B J t id (rampWeight6 (B+1)) (fun a => (ramp_weight (B+1) a).symm)
theorem column_excess (B J t k : ℕ) :
    6 * (∑ q ∈ range (B+1), (q-k) * columnCount B J t q) = excess6 B J t k :=
  column_volume B J t (fun q => q-k) (rampExcess6 (B+1) k)
    (fun a => (ramp_excess (B+1) k a).symm)
private theorem threshold_le (B J t : ℕ) : threshold B J t ≤ B := by
  dsimp only [threshold]
  split
  · exact Nat.sub_le _ _
  · exact min_le_left _ _
theorem offset_bound (B J t : ℕ) : offsetMoment B J t ≤ offsetEstimate B J t := by
  let k := threshold B J t
  let R := ∑ q ∈ range (B+1), pivotCount B J t q
  let W := ∑ q ∈ range (B+1), q * pivotCount B J t q
  let E := ∑ q ∈ range (B+1), (q-k) * columnCount B J t q
  have hk : k ∈ range (B+1) := mem_range.mpr (Nat.lt_succ_of_le (threshold_le B J t))
  have htop : largestGradeSum B J t R ≤ R*k + E := by
    unfold largestGradeSum
    exact inf'_le _ hk
  change largestGradeSum B J t R - W ≤
    (pivotRank6 B J t * k + excess6 B J t k - pivotWeight6 B J t) / 6
  rw [← pivot_rank, ← pivot_weight, ← column_excess]
  change largestGradeSum B J t R - W ≤ (6*R*k + 6*E - 6*W) / 6
  rw [Nat.mul_assoc, ← Nat.mul_add, ← Nat.mul_sub_left_distrib, Nat.mul_div_cancel_left _ (by decide)]
  exact Nat.sub_le_sub_right htop W
theorem evaluate_eq (f : ℕ → ℕ) (n : ℕ) : evaluate f n = ∑ t ∈ range n, f t := by
  induction n with
  | zero => simp [evaluate]
  | succ n ih => rw [evaluate, sum_range_succ, ih]
private theorem offset_zero (B J t : ℕ) (ht : t < J) : offsetMoment B J t = 0 := by
  have hp (q : ℕ) (hq : q ∈ range (B+1)) : pivotCount B J t q = columnCount B J t q := by
    have hq' := mem_range.mp hq
    have hc : columnCount B J t q ≤ t+1 := by
      dsimp only [columnCount]
      omega
    exact min_eq_left (hc.trans (by omega))
  unfold offsetMoment
  dsimp only
  apply Nat.sub_eq_zero_of_le
  calc
    _ ≤ (∑ q ∈ range (B+1), pivotCount B J t q)*0 +
        ∑ q ∈ range (B+1), (q-0) * columnCount B J t q := by
      unfold largestGradeSum
      exact inf'_le _ (mem_range.mpr (Nat.zero_lt_succ B))
    _ = _ := by
      simp only [mul_zero, Nat.sub_zero, zero_add]
      exact sum_congr rfl fun q hq => congrArg (q * ·) (hp q hq).symm
theorem grouped_bound (B J : ℕ) : groupedPoleMoment B J ≤ momentEstimate B J := by
  rw [momentEstimate, blockEstimate, evaluate_eq, groupedPoleMoment,
    show B+2*J = J+(B+J) by omega, sum_range_add,
    sum_eq_zero (fun t ht => offset_zero B J t (mem_range.mp ht)), zero_add]
  exact sum_le_sum fun t _ => offset_bound B J (J+t)
theorem evaluate_append {f : ℕ → ℕ} {a b n x y z : ℕ}
    (ha : evaluate f a = x) (hb : evaluate (fun t => f (a+t)) b = y)
    (hn : a+b = n) (hz : x+y = z) : evaluate f n = z := by
  rw [← hn, ← hz]
  have h := sum_range_add f a b
  simp only [← evaluate_eq] at h
  exact h.trans (congrArg₂ (· + ·) ha hb)
theorem block_append {B J start next a b n x y z : ℕ}
    (ha : blockEstimate B J start a = x) (hb : blockEstimate B J next b = y)
    (hs : start+a = next) (hn : a+b = n) (hz : x+y = z) :
    blockEstimate B J start n = z := by
  unfold blockEstimate at *
  rw [← hs] at hb
  exact evaluate_append ha (by simpa only [Nat.add_assoc] using hb) hn hz
end P1_7_1_3
end
section
namespace P1_7_1_3_2
open P1_7_1_3 (blockEstimate block_append momentEstimate)
def CheckedBlocks (B J : ℕ) : ℕ → List (ℕ × ℕ) → Prop
  | _, [] => True
  | start, (length, total) :: rest =>
    blockEstimate B J start length = total ∧ CheckedBlocks B J (start + length) rest
private theorem block_total {B J : ℕ} (blocks : List (ℕ × ℕ)) (start : ℕ)
    (checked : CheckedBlocks B J start blocks) :
    blockEstimate B J start (blocks.map Prod.fst).sum = (blocks.map Prod.snd).sum := by
  induction blocks generalizing start with
  | nil => rfl
  | cons head tail ih =>
    obtain ⟨length, total⟩ := head
    exact block_append checked.1 (ih _ checked.2) rfl rfl rfl
theorem moment_from_blocks {B J total : ℕ} (blocks : List (ℕ × ℕ))
    (checked : CheckedBlocks B J J blocks)
    (length_eq : (blocks.map Prod.fst).sum = B + J)
    (total_eq : (blocks.map Prod.snd).sum = total) :
    momentEstimate B J = total := by
  rw [momentEstimate, ← length_eq, ← total_eq]
  exact block_total blocks J checked
end P1_7_1_3_2
end
end Merged_UpperBranch1
section Merged_KoalaRectPoleBalance
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 16
namespace KoalaRectPole
noncomputable section
open Polynomial
open K1_14_1 K1_14_1_7 K1_14_1_7_3
open scoped BigOperators Polynomial
open K1_14_1_7_3 (deriv_eval_ne_zero other_eval_ne_zero constant_eval_ne_zero generic_den generic_centre)
def Balanced {F : Type} [Field F] {h : ℕ} {H : (Polynomial F)} {lift : (Polynomial (SeedFrac F))}
    (G : SimplePoles h H lift) : Prop :=
  ∃ e : Fin (2*h) ≃ Fin 2 × Fin h, ∀ t, G.side t = (e t).1
private theorem balanced_simple_poles {h : ℕ} (hlo : 0 < h) (hhi : h < K1.p) (D : PoleData h)
    (lift : (Polynomial (SeedFrac GenericField)))
    (hcentre : ∀ i α, (genericBlock D i).eval α = 0 →
      ((D.constant i).map constGeneric).eval α ≠ 0 →
      lift.eval (algebraMap GenericField (SeedFrac GenericField) α) =
        residue i (-((D.offset i).map constGeneric).eval α)
          (((D.constant i).map constGeneric).eval α) (((D.slope i).map constGeneric).eval α)) :
    ∃ G : SimplePoles h ((movingProduct D).map genericPoint) lift, Balanced G := by
  classical
  let H := (movingProduct D).map genericPoint
  have hblocks : H = genericBlock D 0 * genericBlock D 1 := by
    simp only [H, movingProduct, Polynomial.map_mul]
  have hmonic (i : Fin 2) : (genericBlock D i).Monic := (movingBlock_degree hlo D i).monic.map _
  have hdegree (i : Fin 2) : (genericBlock D i).natDegree = h :=
    ((movingBlock_degree hlo D i).monic.natDegree_map _).trans (movingBlock_degree hlo D i).natDegree_eq
  have hsep (i : Fin 2) : (genericBlock D i).Separable := by
    apply (isCoprime_iff_aeval_ne_zero_of_isAlgClosed GenericField GenericField _ _).mpr
    intro α
    by_cases he : (genericBlock D i).eval α = 0
    · exact Or.inr (by simpa using deriv_eval_ne_zero hlo hhi D i he)
    · exact Or.inl (by simpa using he)
  let roots (i : Fin 2) := (genericBlock D i).roots.toFinset
  have hcard (i : Fin 2) : Fintype.card (roots i) = h := by
    rw [Fintype.card_coe, Multiset.toFinset_card_of_nodup (nodup_roots (hsep i)),
      ← (IsAlgClosed.splits (genericBlock D i)).natDegree_eq_card_roots, hdegree]
  let e (i : Fin 2) : Fin h ≃ ↥(roots i) := (Fintype.equivFinOfCardEq (hcard i)).symm
  let α (i : Fin 2) (k : Fin h) : GenericField := (e i k).val
  have hroot (i : Fin 2) (k : Fin h) : (genericBlock D i).eval (α i k) = 0 :=
    (mem_roots (hmonic i).ne_zero).mp (Multiset.mem_toFinset.mp (e i k).property)
  let index : Fin (2*h) ≃ Fin 2 × Fin h := finProdFinEquiv.symm
  let side (t : Fin (2*h)) := (index t).1
  let root (t : Fin (2*h)) := α (side t) (index t).2
  have hinj : Function.Injective root := by
    intro t u htu
    apply index.injective
    have hs : side t = side u := by
      by_contra hne
      have he : side u = otherBlock (side t) := by
        generalize side t = i at hne ⊢
        generalize side u = j at hne ⊢
        fin_cases i <;> fin_cases j <;> simp_all [otherBlock]
      have ht := other_eval_ne_zero hlo D (side t) (hroot (side t) (index t).2)
      change (genericBlock D (otherBlock (side t))).eval (root t) ≠ 0 at ht
      rw [htu, ← he] at ht
      exact ht (hroot (side u) (index u).2)
    refine Prod.ext hs ?_
    apply (e (side t)).injective
    apply Subtype.ext
    change α (side t) (index t).2 = α (side t) (index u).2
    exact htu.trans (by change α (side u) (index u).2 = _; rw [hs])
  have hprod (i : Fin 2) : genericBlock D i = ∏ k, (Polynomial.X - C (α i k)) := by
    rw [(e i).prod_comp (fun x => Polynomial.X - C x.val)]
    rw [Finset.prod_coe_sort (roots i) (fun x => Polynomial.X - C x)]
    have he : (roots i).val = (genericBlock D i).roots :=
      (Multiset.toFinset_val _).trans (nodup_roots (hsep i)).dedup
    simpa only [Finset.prod, he] using (IsAlgClosed.splits (genericBlock D i)).eq_prod_roots_of_monic (hmonic i)
  have hvan (t : Fin (2*h)) : H.eval (root t) = 0 := by
    have he := hroot (side t) (index t).2
    change (genericBlock D (side t)).eval (root t) = 0 at he
    rw [hblocks, eval_mul]
    rcases (show ∀ i : Fin 2, i = 0 ∨ i = 1 by decide) (side t) with hz | hz
    · rw [hz] at he
      rw [he, zero_mul]
    · rw [hz] at he
      rw [he, mul_zero]
  have hsimple (t : Fin (2*h)) : H.derivative.eval (root t) ≠ 0 := by
    have he := hroot (side t) (index t).2
    change (genericBlock D (side t)).eval (root t) = 0 at he
    have hn := deriv_eval_ne_zero hlo hhi D (side t) he
    have ho := other_eval_ne_zero hlo D (side t) he
    rw [hblocks, derivative_mul, eval_add, eval_mul, eval_mul]
    rcases (show ∀ i : Fin 2, i = 0 ∨ i = 1 by decide) (side t) with hz | hz
    · rw [hz] at he hn ho
      change (genericBlock D 1).eval (root t) ≠ 0 at ho
      rw [he, zero_mul, add_zero]
      exact mul_ne_zero hn ho
    · rw [hz] at he hn ho
      change (genericBlock D 0).eval (root t) ≠ 0 at ho
      rw [he, mul_zero, zero_add]
      exact mul_ne_zero ho hn
  have hfac : H = ∏ t, (Polynomial.X - C (root t)) := by
    have h2 : ∏ t, ((Polynomial.X : Polynomial GenericField) - C (root t)) =
        ∏ p : Fin 2 × Fin h, ((Polynomial.X : Polynomial GenericField) - C (α p.1 p.2)) :=
      Fintype.prod_equiv index _ _ (fun t => rfl)
    rw [h2, Fintype.prod_prod_type, Fin.prod_univ_two, hblocks, hprod 0, hprod 1]
    try rfl
  let G : SimplePoles h H lift := {
    root := root
    side := side
    a := fun t => -((D.offset (side t)).map constGeneric).eval (root t)
    b := fun t => ((D.constant (side t)).map constGeneric).eval (root t)
    c := fun t => ((D.slope (side t)).map constGeneric).eval (root t)
    distinct := hinj
    factorization := hfac
    vanishes := hvan
    simple := hsimple
    b_ne := fun t => constant_eval_ne_zero hlo D (side t) (hroot (side t) (index t).2)
    centre := fun t => hcentre _ _ (hroot (side t) (index t).2)
      (constant_eval_ne_zero hlo D (side t) (hroot (side t) (index t).2)) }
  exact ⟨G, index, fun _ => rfl⟩
theorem balanced_deformation {h : ℕ} (hh : 0 < h) (hp : h < K1.p)
    (D : PoleData h) (Crt : CRTLift D) :
    ∃ E : RegularDeformation D Crt, Balanced E.genericPoles := by
  let B : ∀ i, BlockLift D Crt i := blockLift hh D Crt
  let den := (B 0).den * (B 1).den
  let num := C (B 1).den * (B 0).num + C (B 0).den * (B 1).num
  have hden : specialSeed den ≠ 0 := by
    dsimp only [den]
    rw [map_mul]
    exact mul_ne_zero (B 0).specialDen (B 1).specialDen
  have hmonic : (movingProduct D).Monic :=
    (movingBlock_degree hh D 0).monic.mul (movingBlock_degree hh D 1).monic
  obtain ⟨G, hG⟩ := balanced_simple_poles hh hp D (liftAt genericPoint num den) (by
    intro i α hr hb
    dsimp only [num, den]
    rw [liftAt_add _ _ _ _ _ (generic_den (B 0).specialDen) (generic_den (B 1).specialDen)]
    simpa only [Fin.sum_univ_two] using generic_centre B i α hr hb)
  refine ⟨⟨movingProduct D, num, den, hmonic, ?_, hden, ?_, generic_den hden, G⟩, hG⟩
  · rw [movingProduct, Polynomial.map_mul, movingBlock_spec, movingBlock_spec, poleProduct]
  · dsimp only [num, den]
    rw [liftAt_add _ _ _ _ _ (B 0).specialDen (B 1).specialDen,
      (B 0).specialLift, (B 1).specialLift, crtPolynomial, Fin.sum_univ_two]
end
end KoalaRectPole
end Merged_KoalaRectPoleBalance
end Merged_KoalaRectPoleBalance
section Merged_KoalaRectCutoff
section Merged_KoalaRectPosition
section Merged_KoalaRectSource
namespace KoalaRect
noncomputable section
open Polynomial K1_14 K1_14_1 K1_14_1_7
open K1 (I)
open scoped BigOperators
open K1_14_1 (centerCoeff centerCoeff_eval)
def rectShaped {F : Type} [Field F] (U : Fin 2 → ℕ) (P : TrueSource F) : Prop :=
  ∀ j i a e, sourceCoeff P j i a e ≠ 0 → ∀ z, e z ≤ U z
def seedSupport {F : Type} [Field F] (U : Fin 2 → ℕ) : Submodule F (TrueSource F) where
  carrier := {P | rectShaped U P}
  zero_mem' := by simp [rectShaped, sourceCoeff]
  add_mem' := by
    intro P Q hP hQ j i a e hne z
    by_contra hb
    have hP0 : sourceCoeff P j i a e = 0 := by
      by_contra hz
      exact hb (hP j i a e hz z)
    have hQ0 : sourceCoeff Q j i a e = 0 := by
      by_contra hz
      exact hb (hQ j i a e hz z)
    apply hne
    change ((((P + Q).coeff j).coeff i).coeff a).coeff e = 0
    simp only [Polynomial.coeff_add, AddMonoidAlgebra.coeff_add]
    change sourceCoeff P j i a e + sourceCoeff Q j i a e = 0
    rw [hP0, hQ0, add_zero]
  smul_mem' := by
    intro c P hP j i a e hne z
    apply hP j i a e _ z
    intro hz
    apply hne
    simp [sourceCoeff, Polynomial.coeff_smul, show (((P.coeff j).coeff i).coeff a).coeff e = 0 from hz]
abbrev rectAmbient (h : ℕ) (s : Shape) (W : ℕ) (U : Fin 2 → ℕ) : Submodule L Source :=
  ambient h s W ⊓ seedSupport U
abbrev rectContacted (h : ℕ) (word : I → L) (s : Shape) (W : ℕ) (U : Fin 2 → ℕ) : Submodule L Source :=
  contacted h word s W ⊓ seedSupport U
abbrev rectComplete {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : I → L)
    (s : Shape) (W : ℕ) (U : Fin 2 → ℕ) : Submodule L Source :=
  complete Crt word s W ⊓ seedSupport U
def rectEvaluated {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : I → L)
    (s : Shape) (W : ℕ) (U : Fin 2 → ℕ) : Submodule FX Jet :=
  Submodule.span FX (centerEval '' (rectComplete Crt word s W U : Set Source))
theorem rectEvaluated_le {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : I → L)
    (s : Shape) (W : ℕ) (U : Fin 2 → ℕ) : rectEvaluated Crt word s W U ≤ evaluated Crt word s W :=
  Submodule.span_mono (Set.image_mono inf_le_left)
theorem rectEvaluated_axis {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : I → L)
    {s : Shape} {W : ℕ} {U : Fin 2 → ℕ} {P : Jet} (hP : P ∈ rectEvaluated Crt word s W U)
    (j i : ℕ) (z : Fin 2) : ((P.coeff j).coeff i).degreeOf z ≤ U z := by
  classical
  rw [MvPolynomial.degreeOf_eq_sup]
  apply Finset.sup_le
  intro e he
  by_contra hb
  have hsub : rectEvaluated Crt word s W U ≤ LinearMap.ker (centerCoeff j i e) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨Q, hQ, rfl⟩
    apply LinearMap.mem_ker.mpr
    apply centerCoeff_eval
    intro a
    by_contra hz
    exact hb (hQ.2 j i a e hz z)
  exact (MvPolynomial.mem_support_iff.mp he) (LinearMap.mem_ker.mp (hsub hP))
abbrev AxisIndex (U : Fin 2 → ℕ) := ∀ z : Fin 2, Fin (U z + 1)
def axisExponent {U : Fin 2 → ℕ} (e : AxisIndex U) : Fin 2 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun z => (e z).val)
@[simp] theorem axisExponent_apply {U : Fin 2 → ℕ} (e : AxisIndex U) (z : Fin 2) :
    axisExponent e z = (e z).val := by simp [axisExponent]
def area (U : Fin 2 → ℕ) := (U 0 + 1) * (U 1 + 1)
theorem axis_card (U : Fin 2 → ℕ) : Fintype.card (AxisIndex U) = area U := by
  simp [AxisIndex, Fintype.card_pi, Fin.prod_univ_two, area]
theorem exists_axisIndex {U : Fin 2 → ℕ} (e : Fin 2 →₀ ℕ) (he : ∀ z, e z ≤ U z) :
    ∃ a : AxisIndex U, axisExponent a = e :=
  ⟨fun z => ⟨e z, Nat.lt_succ_of_le (he z)⟩, by ext z; simp⟩
theorem axisExponent_injective (U : Fin 2 → ℕ) : Function.Injective (axisExponent (U := U)) := by
  intro a b h
  funext z
  apply Fin.ext
  simpa using congrArg (fun e : Fin 2 →₀ ℕ => e z) h
open K1_14_1_5 (trueWidth lt_trueWidth_iff trueWidth_eq_add seedWeight_eq Exponents monomialAt coeffAt_monomialAt)
private abbrev RectIndex (h : ℕ) (s : Shape) (W : ℕ) (U : Fin 2 → ℕ) :=
  Σ q : Fin (s.B + 1), Σ j : Fin (min q.val s.J + 1),
    Fin (trueWidth h s W q.val j.val) × AxisIndex U
private def rectExponents {h : ℕ} {s : Shape} {W : ℕ} {U : Fin 2 → ℕ}
    (k : RectIndex h s W U) : Exponents :=
  (k.2.1.val, k.1.val - k.2.1.val, k.2.2.1.val, axisExponent k.2.2.2)
private theorem rectExponents_injective (h : ℕ) (s : Shape) (W : ℕ) (U : Fin 2 → ℕ) :
    Function.Injective (rectExponents (h := h) (s := s) (W := W) (U := U)) := by
  rintro ⟨q, j, a, b⟩ ⟨q', j', a', b'⟩ he
  obtain ⟨hj, hi, ha, hb⟩ : j.val = j'.val ∧ q.val - j.val = q'.val - j'.val ∧
      a.val = a'.val ∧ axisExponent b = axisExponent b' := by simpa [rectExponents] using he
  have hqj := (Nat.le_of_lt_succ j.isLt).trans (min_le_left _ _)
  have hq'j' := (Nat.le_of_lt_succ j'.isLt).trans (min_le_left _ _)
  have hq : q = q' := Fin.ext (by omega)
  subst q'
  have hje : j = j' := Fin.ext hj
  subst j'
  have hae : a = a' := Fin.ext ha
  subst a'
  have hbe := axisExponent_injective U hb
  subst b'
  rfl
private theorem rectExponents_exists {h : ℕ} {s : Shape} {W j i a : ℕ}
    {U : Fin 2 → ℕ} {e : Fin 2 →₀ ℕ} (hE : trueEligible h s W j i a e)
    (hU : ∀ z, e z ≤ U z) : ∃ k : RectIndex h s W U, rectExponents k = (j, i, a, e) := by
  obtain ⟨hq, hj, _, ha⟩ := hE
  obtain ⟨b, hb⟩ := exists_axisIndex e hU
  let q : Fin (s.B + 1) := ⟨i + j, by omega⟩
  let v : Fin (min q.val s.J + 1) := ⟨j, Nat.lt_succ_of_le (le_min (by dsimp [q]; omega) hj)⟩
  let x : Fin (trueWidth h s W q.val v.val) := ⟨a, (lt_trueWidth_iff h s W _ _ _).mpr ha⟩
  exact ⟨⟨q, v, x, b⟩, by simp [rectExponents, q, v, x, hb]⟩
private def rectMonomial {h : ℕ} {s : Shape} {W : ℕ} {U : Fin 2 → ℕ}
    (hbox : U 0 + U 1 ≤ s.U) (k : RectIndex h s W U) : rectAmbient h s W U := by
  refine ⟨monomialAt (rectExponents k), ?_, ?_⟩
  · intro j i a e he
    rw [coeffAt_monomialAt (rectExponents k) (j,i,a,e), ite_eq_right]
    intro hEq
    apply he
    change trueEligible h s W (j,i,a,e).1 (j,i,a,e).2.1 (j,i,a,e).2.2.1 (j,i,a,e).2.2.2
    rw [← hEq]
    rcases k with ⟨q, v, x, b⟩
    have hq := q.isLt
    have hv := v.isLt
    have hvq := min_le_left q.val s.J
    have hvJ := min_le_right q.val s.J
    have hvq' : q.val - v.val + v.val = q.val := by omega
    have hboxv := Nat.add_le_add (Nat.le_of_lt_succ (b 0).isLt) (Nat.le_of_lt_succ (b 1).isLt)
    simp only [rectExponents, trueEligible, hvq', seedWeight_eq, axisExponent_apply]
    exact ⟨by omega, by omega, hboxv.trans hbox, (lt_trueWidth_iff h s W _ _ _).mp x.isLt⟩
  · intro j i a e hz z
    change coeffAt _ j i a e ≠ 0 at hz
    rw [coeffAt_monomialAt (rectExponents k) (j,i,a,e)] at hz
    split_ifs at hz with he
    · change (j,i,a,e).2.2.2 z ≤ U z
      rw [← he]
      exact Nat.le_of_lt_succ (k.2.2.2 z).isLt
    · exact (hz rfl).elim
private def rectCoordinates (h : ℕ) (s : Shape) (W : ℕ) (U : Fin 2 → ℕ) :
    rectAmbient h s W U →ₗ[L] (RectIndex h s W U → L) where
  toFun P k := coeffAt P (rectExponents k).1 (rectExponents k).2.1
    (rectExponents k).2.2.1 (rectExponents k).2.2.2
  map_add' P Q := by funext k; simp [coeffAt]
  map_smul' c P := by funext k; simp [coeffAt, Polynomial.coeff_smul]
private def rectCoordinateEquiv (h : ℕ) (s : Shape) (W : ℕ) (U : Fin 2 → ℕ)
    (hbox : U 0 + U 1 ≤ s.U) : rectAmbient h s W U ≃ₗ[L] (RectIndex h s W U → L) := by
  classical
  refine LinearEquiv.ofBijective (rectCoordinates h s W U) ⟨?_, ?_⟩
  · intro P Q hPQ
    apply Subtype.ext
    apply Polynomial.ext
    intro j
    apply Polynomial.ext
    intro i
    apply Polynomial.ext
    intro a
    apply MvPolynomial.ext
    intro e
    change coeffAt P j i a e = coeffAt Q j i a e
    by_cases he : trueEligible h s W j i a e
    · by_cases hb : ∀ z, e z ≤ U z
      · obtain ⟨k, hk⟩ := rectExponents_exists he hb
        have hval := congrFun hPQ k
        change coeffAt P (rectExponents k).1 (rectExponents k).2.1 (rectExponents k).2.2.1
          (rectExponents k).2.2.2 = coeffAt Q (rectExponents k).1 (rectExponents k).2.1
            (rectExponents k).2.2.1 (rectExponents k).2.2.2 at hval
        simpa only [hk] using hval
      · have hzero (R : rectAmbient h s W U) : coeffAt R j i a e = 0 := by
          by_contra hne
          exact hb (R.property.2 j i a e hne)
        rw [hzero P, hzero Q]
    · exact (P.property.1 j i a e he).trans (Q.property.1 j i a e he).symm
  · intro f
    refine ⟨∑ k, f k • rectMonomial hbox k, ?_⟩
    funext d
    have hmono (k : RectIndex h s W U) : rectCoordinates h s W U (rectMonomial hbox k) d =
        if k = d then 1 else 0 := by
      change coeffAt (monomialAt (rectExponents k)) (rectExponents d).1 (rectExponents d).2.1
        (rectExponents d).2.2.1 (rectExponents d).2.2.2 = _
      simp only [coeffAt_monomialAt, (rectExponents_injective h s W U).eq_iff]
    rw [map_sum]
    simp [Finset.sum_apply, hmono, mul_ite]
theorem rectAmbient_finrank (h : ℕ) (s : Shape) (W : ℕ) (U : Fin 2 → ℕ)
    (hbox : U 0 + U 1 ≤ s.U) :
    Module.finrank L (rectAmbient h s W U) = area U * shapeSum s (trueWidth h s W) := by
  rw [(rectCoordinateEquiv h s W U hbox).finrank_eq, Module.finrank_pi]
  unfold RectIndex shapeSum
  simp only [Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin, axis_card, Finset.mul_sum]
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro q _
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j _
  exact Nat.mul_comm _ _
end
end KoalaRect
end Merged_KoalaRectSource
section Merged_KoalaRectCharge
namespace KoalaRect
open K1_14 (Shape shapeSum)
def rectSlots (U d : Fin 2 → ℕ) (r : ℕ) : ℕ :=
  (U 0 + 1 - r*d 0) * (U 1 + 1 - r*d 1)
def rectGain (A h : ℕ) (s : Shape) (E : ℕ) (U d : Fin 2 → ℕ) : ℕ :=
  shapeSum s fun q j =>
    let g := (q-j)/E
    let x := s.m*A+j - q*(131071-h)
    let c := rectSlots U d
    (∑ a ∈ Finset.range g, (c a - c (a+1)) * (x - 2*h*(j+a))) +
      c g * (x - 2*h*(j+g))
def rectDebit (h nodes moment : ℕ) (U : Fin 2 → ℕ) : ℕ :=
  area U * nodes + h*(U 0+U 1+2)*moment
theorem rectSlots_zero (U d : Fin 2 → ℕ) : rectSlots U d 0 = area U := by
  simp [rectSlots, area]
theorem rectSlots_antitone (U d : Fin 2 → ℕ) : Antitone (rectSlots U d) :=
  fun _ _ h => Nat.mul_le_mul (Nat.sub_le_sub_left (Nat.mul_le_mul_right _ h) _)
    (Nat.sub_le_sub_left (Nat.mul_le_mul_right _ h) _)
end KoalaRect
end Merged_KoalaRectCharge
section Merged_KoalaRectPosition
namespace KoalaRect
open Finset
open K1_14 (Shape shapeSum)
open K1_14_4 (gradeWidth)
open scoped BigOperators
open K1_14_4 (sum_slot_drops sum_interval power_threshold shapeSum_swap)
def rectPower (A h : ℕ) (s : Shape) (W : ℕ) : ℕ := 1 + (s.m*A-1-W)/(2*h)
def rectKept (U d : Fin 2 → ℕ) (g r : ℕ) : ℕ := if r ≤ g then rectSlots U d r else 0
def rectCapacity (A h : ℕ) (s : Shape) (E : ℕ) (U d : Fin 2 → ℕ) (W : ℕ) : ℕ :=
  shapeSum s fun q j =>
    if q*(131071-h) ≤ W+j then rectKept U d ((q-j)/E) (rectPower A h s W-j) else 0
def rectGrade (A h : ℕ) (s : Shape) (E : ℕ) (U d : Fin 2 → ℕ) (W j : ℕ) : ℕ :=
  let r := rectPower A h s W-j
  (gradeWidth (131071-h) s.B W j-r*E)*rectSlots U d r
private theorem rectGrade_sum (k B W j r E : ℕ) (U d : Fin 2 → ℕ) (hk : 0 < k) (he : 0 < E) :
    (gradeWidth k B W j-r*E)*rectSlots U d r =
      ∑ q ∈ Ico j (B+1), if q*k ≤ W+j then rectKept U d ((q-j)/E) r else 0 := by
  have hq (q : ℕ) : q*k ≤ W+j ↔ q < (W+j)/k + 1 := by
    rw [Nat.lt_succ_iff, Nat.le_div_iff_mul_le hk]
  have hr (q : ℕ) : r ≤ (q-j)/E ↔ r*E ≤ q-j := Nat.le_div_iff_mul_le he
  have hI : (Ico j (B+1)).filter (fun q => q*k ≤ W+j ∧ r ≤ (q-j)/E) =
      Ico (j+r*E) (min (B+1) ((W+j)/k+1)) := by
    ext q
    simp only [mem_filter, mem_Ico, hq, hr, lt_min_iff]
    omega
  simp_rw [rectKept, ← ite_and]
  rw [← sum_filter, hI, sum_const, Nat.nsmul_eq_mul, Nat.card_Ico, gradeWidth, Nat.sub_sub]
theorem rectCapacity_eq (A h : ℕ) (s : Shape) (E : ℕ) (U d : Fin 2 → ℕ) (W : ℕ)
    (hk : 0 < 131071-h) (he : 0 < E) :
    (∑ j ∈ range (s.J+1), rectGrade A h s E U d W j) = rectCapacity A h s E U d W := by
  rw [rectCapacity, ← shapeSum_swap]
  exact sum_congr rfl fun j _ => rectGrade_sum _ _ _ _ _ _ _ _ hk he
private theorem rectPosition_sum (top step t j g : ℕ) (U d : Fin 2 → ℕ)
    (hj : j ≤ t) (hs : 0 < step) :
    (∑ W ∈ range top, if t ≤ W+j then rectKept U d g (1+(top-1-W)/step-j) else 0) +
    ((∑ a ∈ range g, (rectSlots U d a - rectSlots U d (a+1)) * (top+j-t-step*(j+a))) +
      rectSlots U d g * (top+j-t-step*(j+g))) =
    area U * (top+j-t) := by
  let C := rectKept U d g
  let L W := 1+(top-1-W)/step-j
  have hmono : Antitone C := by
    intro a b hab
    by_cases hb : b ≤ g
    · simpa only [C, rectKept, ite_eq_left hb, ite_eq_left (hab.trans hb)] using
        rectSlots_antitone U d hab
    · simp [C, rectKept, hb]
  have hmin (l : ℕ) : C (min (g+1) l) = C l := by
    by_cases hl : l ≤ g+1
    · rw [min_eq_right hl]
    · rw [min_eq_left (by omega)]
      simp [C, rectKept, show ¬ g+1 ≤ g by omega, show ¬ l ≤ g by omega]
  have hsplit :
      (∑ a ∈ range (g+1), (C a - C (a+1)) * (top+j-t-step*(j+a))) =
        (∑ a ∈ range g, (rectSlots U d a - rectSlots U d (a+1)) * (top+j-t-step*(j+a))) +
        rectSlots U d g * (top+j-t-step*(j+g)) := by
    rw [sum_range_succ]
    congr 1
    · apply sum_congr rfl
      intro a ha
      simp [C, rectKept, (mem_range.mp ha).le, Nat.succ_le_of_lt (mem_range.mp ha)]
    · simp [C, rectKept, show ¬ g+1 ≤ g by omega]
  rw [← hsplit]
  change (∑ W ∈ range top, if t ≤ W+j then C (L W) else 0) + _ = _
  have hzero : C 0 = area U := by simp [C, rectKept, rectSlots_zero]
  rw [← hzero]
  simp_rw [← sum_interval top j t _ _ hj]
  rw [sum_comm (s := range (g+1)), ← sum_add_distrib]
  have hbase := sum_interval top j t 0 (C 0) hj
  rw [Nat.sub_zero] at hbase
  rw [← hbase]
  apply sum_congr rfl
  intro W hW
  have hWt := mem_range.mp hW
  by_cases h : t ≤ W+j
  · simp only [h, true_and, Nat.add_zero, hWt, ite_true]
    have hsum := sum_slot_drops C hmono (g+1) (L W)
    rw [hmin, add_comm] at hsum
    rw [← hsum]
    congr 1
    apply sum_congr rfl
    intro a _
    simp only [show a < L W ↔ W+step*(j+a) < top from power_threshold _ _ _ _ _ hWt hs]
  · simp [h]
theorem rectCapacity_total (A h : ℕ) (s : Shape) (E : ℕ) (U d : Fin 2 → ℕ)
    (hh : 0 < 2*h) (hk : 1 ≤ 131071-h) :
    (∑ W ∈ range (s.m*A), rectCapacity A h s E U d W) + rectGain A h s E U d =
      area U * shapeSum s (fun q j => s.m*A+j-q*(131071-h)) := by
  have hswap (F : ℕ → ℕ → ℕ → ℕ) :
      (∑ W ∈ range (s.m*A), shapeSum s (F W)) =
        shapeSum s (fun q j => ∑ W ∈ range (s.m*A), F W q j) := by
    unfold shapeSum
    rw [sum_comm]
    apply sum_congr rfl
    intro q _
    rw [sum_comm]
  simp only [rectCapacity, rectGain]
  rw [hswap]
  simp only [shapeSum, ← sum_add_distrib, mul_sum]
  apply sum_congr rfl
  intro q _
  apply sum_congr rfl
  intro j hj
  have hjq : j ≤ q := (Nat.le_of_lt_succ (mem_range.mp hj)).trans (min_le_left _ _)
  have hq : q ≤ q*(131071-h) := by simpa using Nat.mul_le_mul_left q hk
  exact rectPosition_sum (s.m*A) (2*h) (q*(131071-h)) j ((q-j)/E) U d (hjq.trans hq) hh
end KoalaRect
end Merged_KoalaRectPosition
end Merged_KoalaRectPosition
section Merged_KoalaRectCutoff
section Merged_KoalaRectQuotient
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace KoalaRect
noncomputable section
open Polynomial MvPolynomial
open K1_14 (FX Equation)
open Cardinal
open K1_14_4 (seedView seedView_coeff flatten)
def axisDegree (f : Equation) (z : Fin 2) : ℕ := (seedView f).degreeOf z
theorem axisDegree_le_iff (f : Equation) (z : Fin 2) (u : ℕ) :
    axisDegree f z ≤ u ↔ ∀ i : ℕ, (f.coeff i).degreeOf z ≤ u := by
  unfold axisDegree
  constructor
  · intro h i
    apply MvPolynomial.degreeOf_le_iff.mpr
    intro d hd
    have hs : d ∈ (seedView f).support := by
      rw [MvPolynomial.mem_support_iff] at hd ⊢
      intro hz
      apply hd
      rw [← seedView_coeff, hz, Polynomial.coeff_zero]
    exact (MvPolynomial.degreeOf_le_iff.mp h) d hs
  · intro h
    apply MvPolynomial.degreeOf_le_iff.mpr
    intro d hd
    obtain ⟨i, hi⟩ := Polynomial.support_nonempty.mpr (MvPolynomial.mem_support_iff.mp hd)
    apply (MvPolynomial.degreeOf_le_iff.mp (h i)) d
    rwa [MvPolynomial.mem_support_iff, ← seedView_coeff, ← Polynomial.mem_support_iff]
theorem axisDegree_mul {f g : Equation} (hf : f ≠ 0) (hg : g ≠ 0) (z : Fin 2) :
    axisDegree (f * g) z = axisDegree f z + axisDegree g z := by
  unfold axisDegree
  rw [map_mul, MvPolynomial.degreeOf_mul_eq (by simpa using hf) (by simpa using hg)]
theorem axisDegree_pow {f : Equation} (hf : f ≠ 0) (n : ℕ) (z : Fin 2) :
    axisDegree (f ^ n) z = n * axisDegree f z := by
  induction n with
  | zero => simp [axisDegree]
  | succ n ih => rw [pow_succ, axisDegree_mul (pow_ne_zero _ hf) hf, ih, Nat.succ_mul]
private abbrev QuotientSlots (a : ℕ) (u : Fin 2 → ℕ) := Fin a × (∀ z : Fin 2, Fin (u z))
private def quotientExponent {a : ℕ} {u : Fin 2 → ℕ} (k : QuotientSlots a u) :
    Option (Fin 2) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun z => z.elim k.1.val (fun i => (k.2 i).val))
private def quotientSupport (a : ℕ) (u : Fin 2 → ℕ) : Finset (Option (Fin 2) →₀ ℕ) :=
  Finset.univ.image (quotientExponent (a := a) (u := u))
private theorem flatten_mem_quotientSupport {q : Equation} {a : ℕ} {u : Fin 2 → ℕ}
    (hy : q.natDegree < a) (hu : ∀ z, axisDegree q z < u z) :
    flatten q ∈ restrictSupport FX (↑(quotientSupport a u) : Set (Option (Fin 2) →₀ ℕ)) := by
  apply (MvPolynomial.mem_restrictSupport_iff FX).mpr
  intro m hm
  have hc : ((seedView q).coeff m.some).coeff (m none) ≠ 0 := by
    change ((optionEquivRight FX (Fin 2) (flatten q)).coeff m.some).coeff (m none) ≠ 0
    rw [optionEquivRight_coeff_coeff, Finsupp.optionElim_some]
    exact MvPolynomial.mem_support_iff.mp hm
  have hs : m.some ∈ (seedView q).support :=
    MvPolynomial.mem_support_iff.mpr (fun hz => hc (by rw [hz, Polynomial.coeff_zero]))
  have hq : (q.coeff (m none)).coeff m.some ≠ 0 := by rwa [← seedView_coeff]
  have hmY : m none < a := (Polynomial.le_natDegree_of_ne_zero (fun hz => hq (by simp [hz]))).trans_lt hy
  have hmU (z : Fin 2) : m (some z) < u z :=
    (MvPolynomial.le_degreeOf_of_mem_support z hs).trans_lt (hu z)
  let k : QuotientSlots a u := ⟨⟨m none, hmY⟩, fun z => ⟨m (some z), hmU z⟩⟩
  change m ∈ quotientSupport a u
  refine Finset.mem_image.mpr ⟨k, Finset.mem_univ _, ?_⟩
  ext z
  cases z <;> simp [quotientExponent, k]
theorem rank_rect_multiples_le (C : Submodule FX Equation) {g : Equation} (hg : g ≠ 0)
    {a yspent : ℕ} {U spent : Fin 2 → ℕ} (hyspent : yspent ≤ g.natDegree)
    (hspent : ∀ z, spent z ≤ axisDegree g z)
    (hC : ∀ c ∈ C, c ≠ 0 → c.natDegree < a ∧
      (∀ i z, (c.coeff i).degreeOf z ≤ U z) ∧ g ∣ c) :
    Module.rank FX C ≤ (↑((a - yspent) * (U 0 + 1 - spent 0) * (U 1 + 1 - spent 1)) : Cardinal) := by
  classical
  let u (z : Fin 2) := U z + 1 - spent z
  let S := quotientSupport (a - yspent) u
  let B := restrictSupport FX (↑S : Set (Option (Fin 2) →₀ ℕ))
  let _ : Module.Finite FX B := restrictSupport_finite S.finite_toSet
  let m : B →ₗ[FX] Equation :=
    (LinearMap.mulLeft FX g).comp (flatten.symm.toLinearMap.comp B.subtype)
  have hm : C ≤ LinearMap.range m := by
    intro c hc
    by_cases hn : c = 0
    · rw [hn]
      exact (LinearMap.range m).zero_mem
    · obtain ⟨hY, hU, q, rfl⟩ := hC c hc hn
      have hq : q ≠ 0 := right_ne_zero_of_mul hn
      have hqY : q.natDegree < a - yspent := by
        rw [Polynomial.natDegree_mul hg hq] at hY
        omega
      have hqU (z : Fin 2) : axisDegree q z < u z := by
        have hu := (axisDegree_le_iff (g * q) z (U z)).mpr (fun i => hU i z)
        rw [axisDegree_mul hg hq] at hu
        have hs := hspent z
        dsimp [u]
        omega
      refine ⟨⟨flatten q, flatten_mem_quotientSupport hqY hqU⟩, ?_⟩
      change g * flatten.symm (flatten q) = g * q
      rw [AlgEquiv.symm_apply_apply]
  have hB : Module.finrank FX B ≤ (a - yspent) * (U 0 + 1 - spent 0) * (U 1 + 1 - spent 1) := by
    rw [MvPolynomial.finrank_restrictSupport_finset]
    calc
      S.card ≤ Fintype.card (QuotientSlots (a - yspent) u) := by
        simpa only [S, quotientSupport, Finset.card_univ] using
          (Finset.card_image_le (s := (Finset.univ : Finset (QuotientSlots (a - yspent) u)))
            (f := quotientExponent))
      _ = _ := by
        simp only [QuotientSlots, Fintype.card_prod, Fintype.card_pi, Fintype.card_fin, Fin.prod_univ_two, u]
        rw [Nat.mul_assoc]
  calc
    _ ≤ Module.rank FX (LinearMap.range m) := Submodule.rank_mono hm
    _ ≤ Module.rank FX B := rank_range_le m
    _ ≤ _ := by rw [← Module.finrank_eq_rank]; exact_mod_cast hB
end
end KoalaRect
end Merged_KoalaRectQuotient
section Merged_KoalaRectCutoff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace KoalaRect
noncomputable section
open Finset Polynomial
open K1_14 (FX Jet Equation Shape)
open K1_14_3 (RowCaps)
open K1_14_4 (gradeWidth)
open K1_14_4 (gradeMap mem_filtered finrank_le_grades)
open scoped BigOperators
theorem rectContact_finrank_le (step B J k E W : ℕ) (U d : Fin 2 → ℕ)
    (V : Submodule FX Jet) {f : Equation} (hf : f ≠ 0) (hE : E ≤ f.natDegree)
    (hk : 0 < step)
    (hrow : ∀ {P : Jet}, P ∈ V → P ≠ 0 →
      P.leadingCoeff.natDegree + P.natDegree ≤ B ∧ P.natDegree ≤ J)
    (haxis : ∀ P ∈ V, ∀ j i z, ((P.coeff j).coeff i).degreeOf z ≤ U z)
    (hlead : ∀ P ∈ V, P ≠ 0 →
      (P.leadingCoeff.natDegree + P.natDegree)*step ≤ W+P.natDegree)
    (hdvd : ∀ P ∈ V, P ≠ 0 → f ^ (k-P.natDegree) ∣ P.leadingCoeff)
    (hslots : ∀ r, rectSlots U (axisDegree f) r ≤ rectSlots U d r) :
    Module.finrank FX V ≤ ∑ j∈range (J+1),
      (gradeWidth step B W j-(k-j)*E)*rectSlots U d (k-j) := by
  refine finrank_le_grades (F := FX) (A := Equation) V (fun j=>(gradeWidth step B W j - (k-j)*E)*rectSlots U d (k-j))
    (J+1) ?_ ?_
  · intro j
    let r := k-j
    have hmul := rank_rect_multiples_le (gradeMap (F := FX) (A := Equation) V j).range
      (g := f^r) (pow_ne_zero r hf)
      (a := gradeWidth step B W j) (yspent := r*E)
      (U := U) (spent := fun z => r*axisDegree f z)
      (by rw [Polynomial.natDegree_pow]; exact Nat.mul_le_mul_left _ hE)
      (fun z => by rw [axisDegree_pow hf]) ?_
    · apply hmul.trans
      rw [Nat.mul_assoc]
      change (↑((gradeWidth step B W j-r*E)*rectSlots U (axisDegree f) r) : Cardinal) ≤
        ↑((gradeWidth step B W j-r*E)*rectSlots U d r)
      exact_mod_cast Nat.mul_le_mul_left (gradeWidth step B W j-r*E) (hslots r)
    · rintro c ⟨⟨P, hP⟩, rfl⟩ hc
      change P.coeff j ≠ 0 at hc
      obtain ⟨hpV, hd⟩ := mem_filtered.mp hP
      have hn : P ≠ 0 := by
        intro hz
        exact hc (by simp [hz])
      have hj : P.natDegree = j :=
        le_antisymm (Nat.le_of_lt_succ ((natDegree_lt_iff_degree_lt hn).2 hd))
          (le_natDegree_of_ne_zero hc)
      obtain ⟨hB, _⟩ := hrow hpV hn
      have hwidth := hlead P hpV hn
      have hdiv := hdvd P hpV hn
      rw [hj] at hB hwidth hdiv
      change (P.coeff j).natDegree < _ ∧ (∀ i z, ((P.coeff j).coeff i).degreeOf z ≤ U z) ∧
        f^r ∣ P.coeff j
      refine ⟨?_, haxis P hpV j, ?_⟩
      · rw [← hj, coeff_natDegree, hj]
        have hle := (Nat.le_div_iff_mul_le hk).2 hwidth
        unfold gradeWidth
        omega
      · rwa [← hj, coeff_natDegree]
  · intro P hp
    by_cases hn : P = 0
    · simp [hn]
    · exact (natDegree_lt_iff_degree_lt hn).1 (Nat.lt_succ_of_le (hrow hp hn).2)
theorem rectCutoff_finrank_le (A h : ℕ) (s : Shape) (E W : ℕ) (U d : Fin 2 → ℕ)
    (V : Submodule FX Jet) {f : Equation} (hf : f ≠ 0) (hE : E ≤ f.natDegree)
    (hk : 0 < 131071-h) (he : 0 < E)
    (hsupport : ∀ P ∈ V, RowCaps P s)
    (haxis : ∀ P ∈ V, ∀ j i z, ((P.coeff j).coeff i).degreeOf z ≤ U z)
    (hlead : ∀ P ∈ V, P ≠ 0 →
      (P.leadingCoeff.natDegree + P.natDegree)*(131071-h) ≤ W+P.natDegree)
    (hdvd : ∀ P ∈ V, P ≠ 0 → f ^ (rectPower A h s W-P.natDegree) ∣ P.leadingCoeff)
    (hslots : ∀ r, rectSlots U (axisDegree f) r ≤ rectSlots U d r) :
    Module.finrank FX V ≤ rectCapacity A h s E U d W := by
  have hrow {P : Jet} (hP : P ∈ V) (hn : P ≠ 0) :
      P.leadingCoeff.natDegree + P.natDegree ≤ s.B ∧ P.natDegree ≤ s.J := by
    have hn' : (P.coeff P.natDegree).coeff P.leadingCoeff.natDegree ≠ 0 := by
      rw [coeff_natDegree, coeff_natDegree]
      exact leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr hn)
    exact ⟨(hsupport P hP _ _ hn').1, (hsupport P hP _ _ hn').2.1⟩
  rw [← rectCapacity_eq _ _ _ _ _ _ _ hk he]
  exact rectContact_finrank_le _ _ _ _ _ _ U d V hf hE hk hrow haxis hlead hdvd hslots
end
end KoalaRect
end Merged_KoalaRectCutoff
end Merged_KoalaRectCutoff
end Merged_KoalaRectCutoff
section Merged_KoalaRectRank
section Merged_KoalaRectPhysical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxSynthPendingDepth 16
set_option autoImplicit false
namespace KoalaRect
noncomputable section
open Polynomial K1_14 K1_14_1 K1_14_1_6
open K1 (I)
open scoped BigOperators
open K1_14_1_6 (Low cut localGen high_gen mul_add_pow_mem mul_shift_pow_mem collect_adapted move_v shiftedY mem_of_monomials product_eq_monomial seed_scalar seedC sx sy sv physical_x physical_y physical_v physical_seed)
private abbrev RectGen (s : Shape) (U : Fin 2 → ℕ) :=
  (Σ q : Fin (s.B+1), Σ k : Fin (min q.val s.J+1),
    Fin (s.m + min q.val s.J - (q.val + 2*k.val))) × AxisIndex U
private theorem rectGen_card (s : Shape) (U : Fin 2 → ℕ) :
    Fintype.card (RectGen s U) = shapeSum s (fun q k => s.m + min q s.J - (q + 2*k)) * area U := by
  unfold RectGen
  rw [Fintype.card_prod, axis_card, shapeSum]
  congr 1
  simp only [Fintype.card_sigma, Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range
    (fun q : ℕ => ∑ k : Fin (min q s.J+1), (s.m + min q s.J - (q + 2*k.val)))]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  exact Fin.sum_univ_eq_sum_range (fun k => s.m + min q s.J - (q + 2*k)) (min q s.J+1)
private def rectGenerators (s : Shape) (U : Fin 2 → ℕ) (i : RectGen s U) : Low s.m → L :=
  cut s (localGen i.1.1.val (min i.1.1.val s.J) i.1.2.1.val i.1.2.2.val (axisExponent i.2))
private def rectSpan (s : Shape) (U : Fin 2 → ℕ) : Submodule L (Low s.m → L) :=
  Submodule.span L (Set.range (rectGenerators s U))
private abbrev rectPreimage (s : Shape) (U : Fin 2 → ℕ) : Submodule L Source :=
  (rectSpan s U).comap (cut s)
private theorem rect_gen_mem (s : Shape) (U : Fin 2 → ℕ) (q k a : ℕ) (e : Fin 2 →₀ ℕ)
    (hq : q ≤ s.B) (hk : k ≤ min q s.J) (he : ∀ z, e z ≤ U z) :
    localGen q (min q s.J) k a e ∈ rectPreimage s U := by
  change cut s _ ∈ rectSpan s U
  have hd : min q s.J ≤ q := min_le_left _ _
  by_cases ha : a < s.m + min q s.J - (q+2*k)
  · obtain ⟨i, rfl⟩ := exists_axisIndex e he
    exact Submodule.subset_span
      ⟨(⟨⟨q, Nat.lt_succ_of_le hq⟩, ⟨⟨k, Nat.lt_succ_of_le hk⟩, ⟨a, ha⟩⟩⟩, i), rfl⟩
  · rw [LinearMap.mem_ker.mp (high_gen s q (min q s.J) k a e (by omega))]
    exact (rectSpan s U).zero_mem
private theorem shifted_rect_mem (s : Shape) (U : Fin 2 → ℕ) (a b j : ℕ) (e : Fin 2 →₀ ℕ)
    (hq : b+j ≤ s.B) (hj : j ≤ s.J) (he : ∀ z, e z ≤ U z) :
    K1_14_1_6.seedC (MvPolynomial.monomial e 1) * K1_14_1_6.sx^a * shiftedY^b * K1_14_1_6.sv^j ∈ rectPreimage s U := by
  let q := b+j
  let d := min q s.J
  have hd : d ≤ q := min_le_left _ _
  have hjd : j ≤ d := le_min (Nat.le_add_left _ _) hj
  let p := K1_14_1_6.seedC (MvPolynomial.monomial e 1) * K1_14_1_6.sx^a * K1_14_1_6.sv^j * shiftedY^(q-d)
  have hpow : shiftedY^b = shiftedY^(q-d) * shiftedY^(d-j) := by
    rw [← pow_add, show q-d+(d-j) = b by dsimp only [q] at *; omega]
  have hexpand : p * (K1_14_1_6.sy + K1_14_1_6.sx*K1_14_1_6.sv)^(d-j) ∈ rectPreimage s U := by
    apply mul_add_pow_mem
    intro k hk
    have hV : d-k = j+(d-j-k) := by omega
    have hgen := rect_gen_mem s U q k (a+(d-j-k)) e hq (by omega) he
    change localGen q d k (a+(d-j-k)) e ∈ _ at hgen
    rw [localGen, hV] at hgen
    dsimp only [p]
    rw [collect_adapted]
    exact hgen
  dsimp only [p] at hexpand
  change (K1_14_1_6.seedC (MvPolynomial.monomial e 1) * K1_14_1_6.sx^a * K1_14_1_6.sv^j * shiftedY^(q-d)) *
    shiftedY^(d-j) ∈ rectPreimage s U at hexpand
  rw [move_v (K1_14_1_6.seedC (MvPolynomial.monomial e 1) * K1_14_1_6.sx^a), mul_assoc
    (K1_14_1_6.seedC (MvPolynomial.monomial e 1) * K1_14_1_6.sx^a), ← hpow] at hexpand
  exact hexpand
private theorem translated_rect_mem (s : Shape) (U : Fin 2 → ℕ) (x r : L) (a b j : ℕ)
    (e : Fin 2 →₀ ℕ) (hq : b+j ≤ s.B) (hj : j ≤ s.J) (he : ∀ z, e z ≤ U z) :
    K1_14_1_6.seedC (MvPolynomial.monomial e 1) * (K1_14_1_6.sx + algebraMap L Source x)^a *
      (shiftedY + algebraMap L Source r)^b * K1_14_1_6.sv^j ∈ rectPreimage s U := by
  let p := K1_14_1_6.seedC (MvPolynomial.monomial e 1) * K1_14_1_6.sv^j
  have h : (p * (shiftedY + algebraMap L Source r)^b) *
      (K1_14_1_6.sx + algebraMap L Source x)^a ∈ rectPreimage s U := by
    apply mul_shift_pow_mem
    intro t _
    have h' : (p * K1_14_1_6.sx^t) * (shiftedY + algebraMap L Source r)^b ∈ rectPreimage s U := by
      apply mul_shift_pow_mem
      intro k hk
      dsimp only [p]
      rw [move_v]
      exact shifted_rect_mem s U t k j e (by omega) hj he
    rw [mul_right_comm]
    exact h'
  rw [mul_right_comm p] at h
  dsimp only [p] at h
  rw [move_v] at h
  exact h
private theorem atPhysical_rect (h : ℕ) (s : Shape) (W : ℕ) (U : Fin 2 → ℕ) (x r : L)
    (P : rectAmbient h s W U) : cut s (atPhysical x r P.val) ∈ rectSpan s U := by
  change P.val ∈ (rectPreimage s U).comap (atPhysical x r).toLinearMap
  apply mem_of_monomials
  intro j b a e hne
  have hel : trueEligible h s W j b a e := by
    by_contra hn
    exact hne (P.property.1 j b a e hn)
  obtain ⟨hq, hj, _, _⟩ := hel
  have he := P.property.2 j b a e hne
  change atPhysical x r _ ∈ rectPreimage s U
  rw [← product_eq_monomial, seed_scalar, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, map_smul]
  apply (rectPreimage s U).smul_mem
  simp only [map_mul, map_pow, K1_14_1_6.physical_x, K1_14_1_6.physical_y, K1_14_1_6.physical_v, K1_14_1_6.physical_seed]
  exact translated_rect_mem s U x r a b j e hq hj he
theorem rectPhysical_bound (h : ℕ) (word : I → L) (s : Shape) (W : ℕ) (U : Fin 2 → ℕ) :
    Module.finrank L (rectAmbient h s W U) ≤
      area U * P1_7_1.nodeRows s + Module.finrank L (rectContacted h word s W U) := by
  classical
  by_cases hzero : Module.finrank L (rectAmbient h s W U) = 0
  · simp [hzero]
  let _ : Module.Finite L (rectAmbient h s W U) :=
    Module.finite_of_finrank_pos (Nat.pos_of_ne_zero hzero)
  let _ : Module.Finite L (rectSpan s U) := Module.Finite.span_of_finite L (Set.finite_range _)
  let f : rectAmbient h s W U →ₗ[L] (I → rectSpan s U) :=
    LinearMap.pi fun i => LinearMap.codRestrict (rectSpan s U)
      (((cut s).comp (atPhysical (nodeL i) (word i)).toLinearMap).domRestrict (rectAmbient h s W U))
      (atPhysical_rect h s W U (nodeL i) (word i))
  let g : LinearMap.ker f →ₗ[L] rectContacted h word s W U :=
    LinearMap.codRestrict _ ((rectAmbient h s W U).subtype.comp (LinearMap.ker f).subtype) (by
      intro P
      refine ⟨⟨P.val.property.1, ?_⟩, P.val.property.2⟩
      intro i a b j e hab
      have hz := LinearMap.mem_ker.mp P.property
      exact congrArg (fun t : I → rectSpan s U => (t i).val (Low.mk j b a e hab)) hz)
  have hg : Function.Injective g := by
    intro P Q hPQ
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun R : rectContacted h word s W U => R.val) hPQ
  have hle : rectContacted h word s W U ≤ rectAmbient h s W U :=
    fun _ hP => ⟨hP.1.1, hP.2⟩
  let _ : Module.Finite L (rectContacted h word s W U) :=
    Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
  have hk := LinearMap.finrank_le_finrank_of_injective hg
  have hn := f.finrank_range_add_finrank_ker
  have hspan : Module.finrank L (rectSpan s U) ≤ Fintype.card (RectGen s U) :=
    finrank_range_le_card (R := L) (rectGenerators s U)
  have htarget : Module.finrank L (I → rectSpan s U) ≤ area U * P1_7_1.nodeRows s := by
    rw [Module.finrank_pi_fintype]
    apply (Finset.sum_le_sum (fun (_ : I) _ => hspan)).trans_eq
    rw [rectGen_card, Finset.sum_const, Finset.card_univ, ProximityPrize.Benchmark.IRSProfile.card_index,
      smul_eq_mul, P1_7_1.nodeRows]
    ac_rfl
  have hr := (LinearMap.range f).finrank_le.trans htarget
  omega
end
end KoalaRect
end Merged_KoalaRectPhysical
section Merged_KoalaRectRank
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 16
namespace KoalaRect
noncomputable section
open K1_14 K1_14_1 K1_14_1_8
open K1 (I)
open scoped BigOperators Polynomial
open K1_14_1_8 (Position boundaryMap sourceCoord boundaryDegree sourceCoord_degree jetCoords coords_center independent_at_fraction strict_of_ker completeFinite)
open K1_14_1_5 (trueWidth trueWidth_eq_add)
open P1_7_1 (zero_of_strict_cutoff)
private def rectInclusion {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : I → L)
    (s : Shape) (W : ℕ) (U : Fin 2 → ℕ) : rectComplete Crt word s W U →ₗ[L] complete Crt word s W :=
  Submodule.inclusion inf_le_left
private instance rectCompleteFinite {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : I → L)
    (s : Shape) (W : ℕ) (U : Fin 2 → ℕ) : Module.Finite L (rectComplete Crt word s W U) := by
  let _ : Module.Finite L (complete Crt word s W) := completeFinite Crt word s W
  exact Module.Finite.of_injective (rectInclusion Crt word s W U)
    (Submodule.inclusion_injective inf_le_left)
private def rectBoundary {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : I → L)
    (s : Shape) (W : ℕ) (U : Fin 2 → ℕ) : rectComplete Crt word s W U →ₗ[L] (Position → L) :=
  (boundaryMap Crt word s W).comp (rectInclusion Crt word s W U)
private theorem rectBoundary_rank {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : I → L)
    (s : Shape) (W : ℕ) (U : Fin 2 → ℕ) :
    Module.finrank L (rectBoundary Crt word s W U).range ≤
      Module.finrank FX (rectEvaluated Crt word s W U) := by
  classical
  let R := rectEvaluated Crt word s W U
  have : Module.Finite FX R := by
    change Module.Finite FX (Submodule.span FX ((rectComplete Crt word s W U).map centerEval.toLinearMap : Set Jet))
    exact Module.Finite.of_fg ((Module.Finite.iff_fg.mp inferInstance).span (A := FX))
  let F := rectBoundary Crt word s W U
  let b := Module.finBasis L F.range
  have hex (k : Fin (Module.finrank L F.range)) :
      ∃ P : rectComplete Crt word s W U, F P = (b k : Position → L) := (b k).property
  choose P hP using hex
  have hli : LinearIndependent L (fun k t =>
      (sourceCoord (P k : Source) t).coeff (boundaryDegree h s W t)) := by
    change LinearIndependent L (F ∘ P)
    have heq : F ∘ P = fun k => ((b k : F.range) : Position → L) := funext hP
    rw [heq]
    exact b.linearIndependent.map' F.range.subtype F.range.ker_subtype
  have heval : LinearIndependent FX (fun k => centerEval (P k : Source)) := by
    apply LinearIndependent.of_comp jetCoords
    have hf : jetCoords ∘ (fun k => centerEval (P k : Source)) =
        fun k t => algebraMap (Polynomial L) FX (sourceCoord (P k : Source) t) :=
      funext fun k => funext fun t => coords_center (P k : Source) t
    rw [hf]
    exact independent_at_fraction (fun k => sourceCoord (P k : Source))
      (boundaryDegree h s W) (fun k => sourceCoord_degree (rectInclusion Crt word s W U (P k))) hli
  let u (k : Fin (Module.finrank L F.range)) : R :=
    ⟨centerEval (P k : Source), Submodule.subset_span ⟨_, (P k).property, rfl⟩⟩
  have hu : LinearIndependent FX u := LinearIndependent.of_comp R.subtype heval
  simpa [F, R] using hu.fintype_card_le_finrank
private theorem rectStrict {h : ℕ} {D : PoleData h} {Crt : CRTLift D} {word : I → L}
    {s : Shape} {W : ℕ} {U : Fin 2 → ℕ} (P : (rectBoundary Crt word s W U).ker)
    {j i a : ℕ} {e : Fin 2 →₀ ℕ} (hn : coeffAt (P.1 : Source) j i a e ≠ 0) :
    a + (i+j)*(131071+h) < W+(s.B+s.J)*(2*h)+j := by
  let q : (boundaryMap Crt word s W).ker :=
    ⟨rectInclusion Crt word s W U P.1, LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp P.property)⟩
  exact strict_of_ker q hn
theorem rectTelescope {h : ℕ} (hraw : h ≤ 131070) {D : PoleData h}
    (Crt : CRTLift D) (word : I → L) (s : Shape) (W : ℕ) (U : Fin 2 → ℕ) :
    Module.finrank L (rectComplete Crt word s W U) ≤
      ∑ t ∈ Finset.range (W+1), Module.finrank FX (rectEvaluated Crt word s t U) := by
  induction W with
  | zero =>
    let F := rectBoundary Crt word s 0 U
    have hker : F.ker = ⊥ := by
      apply bot_unique
      intro P hP
      rw [Submodule.mem_bot]
      apply Subtype.ext
      apply zero_of_strict_cutoff hraw Crt s (P : Source) P.property.1.2
      intro j i a e hn
      simpa only [zero_add] using rectStrict (⟨P, hP⟩ : F.ker) hn
    have hr := F.finrank_range_add_finrank_ker
    rw [hker, finrank_bot, add_zero] at hr
    simpa [← hr, F] using rectBoundary_rank Crt word s 0 U
  | succ W ih =>
    rw [Finset.sum_range_succ]
    let F := rectBoundary Crt word s (W+1) U
    have hmem (P : F.ker) : (P.1 : Source) ∈ rectComplete Crt word s W U := by
      refine ⟨⟨⟨?_, P.1.property.1.1.2⟩, P.1.property.1.2⟩, P.1.property.2⟩
      intro j i a e hb
      by_contra hn
      have he : trueEligible h s (W+1) j i a e := by
        by_contra hh
        exact hn (P.1.property.1.1.1 j i a e hh)
      have hl := rectStrict P hn
      exact hb ⟨he.1, he.2.1, he.2.2.1, by omega⟩
    let f := ((rectComplete Crt word s (W+1) U).subtype.comp F.ker.subtype).codRestrict _ hmem
    have hfound : Function.Injective f := by
      intro P Q he
      apply Subtype.ext
      apply Subtype.ext
      exact congrArg (fun x : rectComplete Crt word s W U => (x : Source)) he
    have hker := LinearMap.finrank_le_finrank_of_injective hfound
    have hr := F.finrank_range_add_finrank_ker
    have ha := rectBoundary_rank Crt word s (W+1) U
    change Module.finrank L F.range ≤ _ at ha
    omega
theorem rectAmbient_volume (h : ℕ) (s : Shape) (W : ℕ) (U : Fin 2 → ℕ)
    (hraw : h ≤ 131071) (hbox : U 0 + U 1 ≤ s.U) (hw : rawWidthCond h s W) :
    Module.finrank L (rectAmbient h s W U) =
      area U * shapeSum s (fun q j => W+1+j - q*(131071-h)) +
        2*h*area U*P1_7_1.poleRows s := by
  rw [rectAmbient_finrank _ _ _ _ hbox]
  have hsum : shapeSum s (trueWidth h s W) =
      shapeSum s (fun q j => W+1+j - q*(131071-h)) + 2*h*P1_7_1.poleRows s := by
    unfold P1_7_1.poleRows shapeSum
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro q hq
    apply Finset.sum_congr rfl
    intro j hj
    exact trueWidth_eq_add hraw hw (by simpa using hq) (by simpa using hj)
  rw [hsum]
  ring
end
end KoalaRect
end Merged_KoalaRectRank
end Merged_KoalaRectRank
section Merged_FrontCore82258Model
section Merged_HighCore82258Data
set_option autoImplicit true
set_option maxRecDepth 18000
namespace HighCore82258
abbrev Bank := P1_7.Bank
abbrev Stage := P1_7.Stage
open K1_14 (Shape shapeSum triangle slots)
end HighCore82258
end Merged_HighCore82258Data
end Merged_FrontCore82258Model
section Merged_HighCore82258Source
section Merged_GoldBranch7N1
set_option autoImplicit true
section
namespace P3_7_1
open P1_7 (Bank)
open P1_7_1 (nodeRows groupedPoleMoment)
open P1_7_1_2 (six_nodeRows sixPerNode)
open P1_7_1_3 (momentEstimate grouped_bound)
structure BankOK (t : Bank) : Prop where
  nodes : nodeRows t.shape = t.nodeRows
  moment : groupedPoleMoment t.shape.B t.shape.J ≤ t.poleMoment ∧ t.shape.B < K1.p
theorem checked (t : Bank) {m B J N M : ℕ}
    (hm : t.shape.m = m) (hB : t.shape.B = B) (hJ : t.shape.J = J)
    (hN : t.nodeRows = N) (hM : t.poleMoment = M)
    (hmJ : 2*J ≤ m) (hJB : m+J ≤ B+1)
    (hnode : 262144 * sixPerNode (m-2*J) J = 6*N)
    (hchar : B < K1.p) (hbound : momentEstimate B J = M) : BankOK t := by
  have h := six_nodeRows t.shape (by rw [hm, hJ]; exact hmJ) (by rw [hm, hJ, hB]; exact hJB)
  rw [hm, hJ, hnode, ← hN] at h
  refine ⟨by omega, ?_⟩
  rw [hB, hJ, hM]
  exact ⟨(grouped_bound _ _).trans hbound.le, hchar⟩
end P3_7_1
end
end Merged_GoldBranch7N1
end Merged_HighCore82258Source
end

section
section Merged_KoalaRectAxes
namespace KoalaRectAxes
open KoalaRect (area rectDebit rectGain rectSlots)
open K1_14 (Shape)
def swap (u : Fin 2 → ℕ) : Fin 2 → ℕ := ![u 1, u 0]
@[simp] theorem swap_zero (u : Fin 2 → ℕ) : swap u 0 = u 1 := rfl
@[simp] theorem swap_one (u : Fin 2 → ℕ) : swap u 1 = u 0 := rfl
theorem slots_swap (u d : Fin 2 → ℕ) (r : ℕ) :
    rectSlots (swap u) (swap d) r = rectSlots u d r := by
  simp only [rectSlots, swap_zero, swap_one]
  exact Nat.mul_comm _ _
theorem debit_swap (h nodes moment : ℕ) (u : Fin 2 → ℕ) :
    rectDebit h nodes moment (swap u) = rectDebit h nodes moment u := by
  simp only [rectDebit, area, swap_zero, swap_one]
  ring
theorem gain_swap (A h : ℕ) (s : Shape) (E : ℕ) (u d : Fin 2 → ℕ) :
    rectGain A h s E (swap u) (swap d) = rectGain A h s E u d := by
  simp only [rectGain, slots_swap]
end KoalaRectAxes
end Merged_KoalaRectAxes
end
end UnitLegacyPart161

section UnitLegacyPart162
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit true
section
namespace P1_7_6
open Finset
open K1_14 (Shape triangle)
open P1_7 (Bank debit)
def linearEnd (base step bound cap : ℕ) : ℕ :=
  if base < bound then
    if step = 0 then cap else min cap ((bound - 1 - base)/step + 1)
  else 0
structure Quad where
  constant : ℤ
  linear : ℤ
  square : ℤ
def Quad.eval (p : Quad) (a : ℤ) : ℤ :=
  p.constant + p.linear*a + p.square*a*a
def Quad.ofLines (x y z w : ℤ) : Quad :=
  ⟨x*z, x*w+y*z, y*w⟩
def prefixProduct (p q : Quad) (n : ℕ) : ℤ :=
  let x : ℤ := n
  let t := x*(x-1)
  let u := t*(2*x-1)
  60*x*(p.constant*q.constant) +
    30*t*(p.constant*q.linear+p.linear*q.constant) +
    10*u*(p.constant*q.square+p.linear*q.linear+p.square*q.constant) +
    15*t*t*(p.linear*q.square+p.square*q.linear) +
    2*u*(3*t-1)*(p.square*q.square)
def intervalProduct (p q : Quad) (L R : ℕ) : ℤ :=
  if L < R then prefixProduct p q R - prefixProduct p q L else 0
def seedEnd (s : Shape) (v d R : ℕ) : ℕ :=
  if v = 0 then R else min R (s.U/v+1-d)
def yStart (E d t : ℕ) := t+E*d
end P1_7_6
end
section
namespace P1_7_6
open Finset
open K1_14 (Shape shapeSum slots)
open P1_7 (Bank debit)
theorem rise_of_convex {f : ℕ → ℤ} {lo h : ℕ}
    (hc : ∀ n < h, f (n+1) + f (n+1) ≤ f n + f (n+2))
    (hl : lo ≤ h) (hf : f lo ≤ f (lo+1)) :
    f lo ≤ f h ∧ f h ≤ f (h+1) := by
  induction h with
  | zero =>
    have he : lo = 0 := by omega
    subst lo
    exact ⟨le_rfl, hf⟩
  | succ h ih =>
    rcases Nat.lt_or_eq_of_le hl with hlt | he
    · obtain ⟨hh, hs⟩ := ih (fun n hn => hc n (by omega)) (by omega)
      have ht := hc h (by omega)
      exact ⟨hh.trans hs, by rw [show h+1+1 = h+2 by omega]; omega⟩
    · subst lo
      exact ⟨le_rfl, hf⟩
end P1_7_6
end
section
namespace P1_7_6
open Finset
open K1_14 (Shape shapeSum slots triangle)
theorem slots_anti (U : ℕ) : Antitone (slots U) := by
  intro a b hab
  unfold slots
  split_ifs with ha hb hb
  · apply Nat.div_le_div_right
    exact Nat.mul_le_mul (by omega) (by omega)
  all_goals omega
theorem sum_range_guard {f : ℕ → ℤ} (L R : ℕ)
    (hz : ∀ a, R ≤ a → a < L → f a = 0) :
    ∑ a ∈ range L, f a = ∑ a ∈ range R, if a < L then f a else 0 := by
  have hf : (range R).filter (· < L) = range (min L R) := by
    ext a
    simp only [mem_range, mem_filter, lt_min_iff]
    tauto
  rw [← sum_filter, hf]
  symm
  apply sum_subset (range_mono (min_le_left _ _))
  intro a ha hnot
  simp only [mem_range, lt_min_iff] at ha hnot
  exact hz a (by omega) ha
theorem diagonal (J R : ℕ) (f : ℕ → ℕ → ℤ) :
    (∑ j ∈ range (J+1), ∑ a ∈ range (R+1), f j a) =
      ∑ t ∈ range (J+R+1), ∑ a ∈ Ico (t-J) (min t R+1), f (t-a) a := by
  calc
    _ = ∑ a ∈ range (R+1), ∑ j ∈ range (J+1), f j a := sum_comm
    _ = ∑ a ∈ range (R+1), ∑ t ∈ Ico a (a+(J+1)), f (t-a) a := by
      apply sum_congr rfl
      intro a _
      rw [sum_Ico_eq_sum_range]
      simp
    _ = ∑ a ∈ range (R+1), ∑ t ∈ range (J+R+1),
        if a ≤ t ∧ t-a ≤ J then f (t-a) a else 0 := by
      apply sum_congr rfl
      intro a ha
      have ha' := mem_range.mp ha
      rw [← sum_filter]
      congr 1
      ext t
      simp only [mem_Ico, mem_filter, mem_range]
      omega
    _ = ∑ t ∈ range (J+R+1), ∑ a ∈ range (R+1),
        if a ≤ t ∧ t-a ≤ J then f (t-a) a else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro t _
      rw [← sum_filter]
      congr 1
      ext a
      simp only [mem_Ico, mem_filter, mem_range, Nat.lt_succ_iff, le_min_iff]
      omega
end P1_7_6
end
section
namespace P1_7_6
open Finset
open K1_14 (Shape)
open K1_14_2_1 (twice_sum_linear)
theorem lt_linearEnd (base step bound cap i : ℕ) :
    i < linearEnd base step bound cap ↔ i < cap ∧ base + step*i < bound := by
  unfold linearEnd
  by_cases hb : base < bound
  · rw [ite_eq_left hb]
    by_cases hs : step = 0
    · simp [hs, hb]
    · rw [ite_eq_right hs, lt_min_iff, Nat.lt_succ_iff,
        Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hs), Nat.mul_comm i step]
      omega
  · rw [ite_eq_right hb]
    omega
end P1_7_6
end
section
namespace P1_7_6
open Finset
theorem Quad.eval_ofLines (x y z w a : ℤ) :
    (Quad.ofLines x y z w).eval a = (x+y*a)*(z+w*a) := by
  unfold Quad.ofLines Quad.eval
  dsimp only
  ring
private theorem prefix_eq (p q : Quad) (n : ℕ) :
    60 * (∑ a ∈ range n, p.eval a * q.eval a) = prefixProduct p q n := by
  induction n with
  | zero => simp [prefixProduct]
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih]
    simp only [prefixProduct, Quad.eval, Nat.cast_succ]
    ring
theorem intervalProduct_eq (p q : Quad) (L R : ℕ) :
    60 * (∑ a ∈ Ico L R, p.eval a * q.eval a) = intervalProduct p q L R := by
  unfold intervalProduct
  by_cases h : L < R
  · rw [ite_eq_left h, sum_Ico_eq_sub _ h.le, mul_sub, prefix_eq, prefix_eq]
  · rw [ite_eq_right h, Ico_eq_empty_of_le (Nat.le_of_not_gt h), sum_empty, mul_zero]
end P1_7_6
end
section
namespace P1_7_6_4
open Finset
open P1_7_6 (Quad)
structure Line where
  base : ℤ
  slope : ℤ
def Line.at (l : Line) (a : ℤ) : ℤ := l.base+l.slope*a
def Line.sub (l r : Line) : Line := ⟨l.base-r.base,l.slope-r.slope⟩
def Line.addConst (l : Line) (c : ℤ) : Line := ⟨l.base+c,l.slope⟩
def Line.scale (l : Line) (c : ℤ) : Line := ⟨c*l.base,c*l.slope⟩
def Line.shift (l r : Line) (c : ℤ) : Line := ⟨l.base+c*r.base,l.slope+c*r.slope⟩
structure Cubic where
  c0 : ℤ
  c1 : ℤ
  c2 : ℤ
  c3 : ℤ
def Cubic.at (p : Cubic) (a : ℤ) : ℤ := p.c0+p.c1*a+p.c2*a^2+p.c3*a^3
def Cubic.lines (x y z : Line) : Cubic :=
  let q := Quad.ofLines x.base x.slope y.base y.slope
  ⟨q.constant*z.base, q.constant*z.slope+q.linear*z.base,
    q.linear*z.slope+q.square*z.base, q.square*z.slope⟩
theorem Cubic.lines_at (x y z : Line) (a : ℤ) :
    (Cubic.lines x y z).at a = x.at a * y.at a * z.at a := by
  simp only [Cubic.lines, Cubic.at, Quad.ofLines, Line.at]
  ring
def windowCubic (L R xLine yLine : Line) (b d : ℤ) : Cubic :=
  let n := R.sub L
  let x := xLine.shift L b
  let y := yLine.shift L d
  let m := n.addConst (-1)
  let w := (n.scale 2).addConst (-1)
  let f := Cubic.lines n x y
  let g := Cubic.lines n m (x.scale d |>.shift y b)
  let k := Cubic.lines n m w
  ⟨6*f.c0+3*g.c0+b*d*k.c0, 6*f.c1+3*g.c1+b*d*k.c1,
    6*f.c2+3*g.c2+b*d*k.c2, 6*f.c3+3*g.c3+b*d*k.c3⟩
private theorem windowCubic_at (L R xLine yLine : Line) (b d a : ℤ) :
    (windowCubic L R xLine yLine b d).at a =
      let n := R.at a-L.at a
      let x := xLine.at a+b*L.at a
      let y := yLine.at a+d*L.at a
      6*n*x*y+3*n*(n-1)*(d*x+b*y)+b*d*n*(n-1)*(2*n-1) := by
  simp only [windowCubic, Cubic.at]
  let f := Cubic.lines (R.sub L) (xLine.shift L b) (yLine.shift L d)
  let g := Cubic.lines (R.sub L) ((R.sub L).addConst (-1))
    (((xLine.shift L b).scale d).shift (yLine.shift L d) b)
  let k := Cubic.lines (R.sub L) ((R.sub L).addConst (-1)) (((R.sub L).scale 2).addConst (-1))
  change (6*f.c0+3*g.c0+b*d*k.c0) + (6*f.c1+3*g.c1+b*d*k.c1)*a +
    (6*f.c2+3*g.c2+b*d*k.c2)*a^2 + (6*f.c3+3*g.c3+b*d*k.c3)*a^3 = _
  trans 6*f.at a+3*g.at a+b*d*k.at a
  · unfold Cubic.at
    ring
  simp only [f, g, k, Cubic.lines_at, Line.at, Line.sub, Line.shift, Line.addConst, Line.scale]
  ring
private theorem linePair_range (x y b d : ℤ) (n : ℕ) :
    6*(∑ t ∈ range n, (x+b*t)*(y+d*t)) =
      6*(n : ℤ)*x*y+3*n*(n-1)*(d*x+b*y)+b*d*n*(n-1)*(2*n-1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih, Nat.cast_succ]
    ring
theorem windowCubic_eq (L R xLine yLine : Line) (b d a : ℤ) (l r : ℕ)
    (hl : L.at a = l) (hr : R.at a = r) (hle : l ≤ r) :
    (windowCubic L R xLine yLine b d).at a =
      6*(∑ t ∈ Ico l r, (xLine.at a+b*t)*(yLine.at a+d*t)) := by
  rw [windowCubic_at, hl, hr, sum_Ico_eq_sum_range]
  have hs : (∑ t ∈ range (r-l), (xLine.at a+b*(↑(l+t) : ℤ))*(yLine.at a+d*(↑(l+t) : ℤ))) =
      ∑ t ∈ range (r-l), ((xLine.at a+b*l)+b*t)*((yLine.at a+d*l)+d*t) := by
    apply sum_congr rfl
    intro t _
    push_cast
    ring
  rw [hs, linePair_range, Nat.cast_sub hle]
def prefixCubic (p : Quad) (q : Cubic) (n : ℕ) : ℤ :=
  let x : ℤ := n
  let t := x*(x-1)
  let u := t*(2*x-1)
  60*x*(p.constant*q.c0) +
    30*t*(p.constant*q.c1+p.linear*q.c0) +
    10*u*(p.constant*q.c2+p.linear*q.c1+p.square*q.c0) +
    15*t*t*(p.constant*q.c3+p.linear*q.c2+p.square*q.c1) +
    2*u*(3*t-1)*(p.linear*q.c3+p.square*q.c2) +
    5*t*t*(2*t-1)*(p.square*q.c3)
theorem prefix_eq (p : Quad) (q : Cubic) (n : ℕ) :
    prefixCubic p q n = 60*(∑ a ∈ range n, p.eval a * q.at a) := by
  induction n with
  | zero => simp [prefixCubic]
  | succ n ih =>
    rw [sum_range_succ, mul_add, ← ih]
    simp only [prefixCubic, Quad.eval, Cubic.at, Nat.cast_succ]
    ring
end P1_7_6_4
end
section
namespace P1_7_6_4
open Finset
open K1_14 (Shape)
open P1_7_6
structure Core where
  column : ℕ
  offset : ℕ
  step : ℕ
  cap : ℕ
  seed : Quad
  countLine : Line
  widthLine : Line
  widthSlope : ℤ
def Core.term (C : Core) (a t : ℕ) : ℤ :=
  (C.countLine.at a-t)*(C.widthLine.at a+C.widthSlope*t)
def Core.slice (C : Core) (x c a : ℕ) : Finset ℕ :=
  Ico (a+c) (min x (C.column-(C.offset+C.step*a)))
def Core.nonemptyEnd (C : Core) (x c : ℕ) : ℕ :=
  linearEnd (c+C.offset) (C.step+1) C.column (min C.cap (x-c))
def Core.switchEnd (C : Core) (x c : ℕ) : ℕ :=
  linearEnd (x+C.offset) C.step (C.column+1) (C.nonemptyEnd x c)
private theorem lt_nonemptyEnd (C : Core) (x c a : ℕ) :
    a < C.nonemptyEnd x c ↔ a < C.cap ∧ a+c < min x (C.column-(C.offset+C.step*a)) := by
  rw [Core.nonemptyEnd, lt_linearEnd, lt_min_iff, lt_min_iff, Nat.add_mul, Nat.one_mul]
  omega
private theorem lt_switchEnd (C : Core) (x c a : ℕ) :
    a < C.switchEnd x c ↔ a < C.nonemptyEnd x c ∧ x+C.offset+C.step*a ≤ C.column := by
  rw [Core.switchEnd, lt_linearEnd, Nat.lt_succ_iff]
def cubicInterval (p : Quad) (q : Cubic) (l r : ℕ) : ℤ :=
  if l < r then prefixCubic p q r - if l = 0 then 0 else prefixCubic p q l else 0
private theorem cubicInterval_eq (p : Quad) (q : Cubic) (l r : ℕ) :
    cubicInterval p q l r = 60*(∑ a ∈ Ico l r, p.eval a*q.at a) := by
  unfold cubicInterval
  by_cases h : l < r
  · rw [ite_eq_left h, sum_Ico_eq_sub _ h.le, mul_sub, ← prefix_eq, ← prefix_eq]
    split
    · subst l
      simp [prefixCubic]
    · rfl
  · rw [ite_eq_right h, Ico_eq_empty_of_le (by omega), sum_empty, mul_zero]
def Core.window (C : Core) (x c : ℕ) : ℤ :=
  let b := C.switchEnd x c
  let n := C.nonemptyEnd x c
  let L : Line := ⟨c,1⟩
  let fixed : Line := ⟨x,0⟩
  let falling : Line := ⟨(C.column : ℤ)-C.offset,-(C.step : ℤ)⟩
  let f := fun R => windowCubic L R C.countLine C.widthLine (-1) C.widthSlope
  cubicInterval C.seed (f fixed) 0 b + cubicInterval C.seed (f falling) b n
theorem Core.window_eq (C : Core) (x c : ℕ) :
    C.window x c = 360*(∑ a ∈ range C.cap, C.seed.eval a * ∑ t ∈ C.slice x c a, C.term a t) := by
  let n := C.nonemptyEnd x c
  let b := C.switchEnd x c
  let f := fun a : ℕ => C.seed.eval a * ∑ t ∈ C.slice x c a, C.term a t
  have hb : b ≤ n := Nat.le_of_not_gt fun h => (Nat.lt_irrefl _) ((lt_switchEnd C x c n).mp h).1
  have hn : n ≤ C.cap := Nat.le_of_not_gt fun h => (Nat.lt_irrefl _) ((lt_nonemptyEnd C x c C.cap).mp h).1
  have hs : (∑ a ∈ range n, f a) = ∑ a ∈ range C.cap, f a := by
    apply sum_subset (range_subset_range.mpr hn)
    intro a ha ha'
    have ha := mem_range.mp ha
    have hz : min x (C.column-(C.offset+C.step*a)) ≤ a+c := by
      by_contra! h
      exact ha' (mem_range.mpr ((lt_nonemptyEnd C x c a).mpr ⟨ha,h⟩))
    simp [f, Core.slice, Ico_eq_empty_of_le hz]
  rw [← hs, ← sum_range_add_sum_Ico f hb, mul_add]
  simp only [Core.window, ← Nat.Ico_zero_eq_range b, cubicInterval_eq]
  change 60*(∑ a ∈ Ico 0 b, _) + 60*(∑ a ∈ Ico b n, _) =
    360*(∑ a ∈ Ico 0 b, f a) + 360*(∑ a ∈ Ico b n, f a)
  have hmul : (360 : ℤ) = 60*6 := rfl
  rw [hmul]
  simp only [mul_assoc, mul_sum]
  congr 1
  · apply sum_congr rfl
    intro a ha
    have hab := (mem_Ico.mp ha).2
    obtain ⟨han,hfix⟩ := (lt_switchEnd C x c a).mp hab
    have hav := ((lt_nonemptyEnd C x c a).mp han).2
    rw [show min x (C.column-(C.offset+C.step*a)) = x by omega] at hav
    have hv := windowCubic_eq ⟨(c : ℤ),1⟩ ⟨(x : ℤ),0⟩ C.countLine C.widthLine (-1)
      C.widthSlope a (a+c) x (by simp [Line.at, add_comm]) (by simp [Line.at]) hav.le
    rw [hv]
    simp only [f, Core.slice, min_eq_left (by omega : x ≤ C.column-(C.offset+C.step*a)), Core.term]
    simp only [neg_one_mul, ← sub_eq_add_neg]
    ring
  · apply sum_congr rfl
    intro a ha
    obtain ⟨ha₁,ha₂⟩ := mem_Ico.mp ha
    have hav := ((lt_nonemptyEnd C x c a).mp ha₂).2
    have hfall : C.column-(C.offset+C.step*a) ≤ x := by
      by_contra! h
      exact (not_lt_of_ge ha₁) ((lt_switchEnd C x c a).mpr ⟨ha₂,by omega⟩)
    have hle : C.offset+C.step*a ≤ C.column := by omega
    rw [min_eq_right hfall] at hav
    have hv := windowCubic_eq ⟨(c : ℤ),1⟩
      ⟨(C.column : ℤ)-C.offset,-(C.step : ℤ)⟩ C.countLine C.widthLine (-1)
      C.widthSlope a (a+c) (C.column-(C.offset+C.step*a))
      (by simp [Line.at, add_comm])
      (by simp only [Line.at, Nat.cast_sub hle, Nat.cast_add, Nat.cast_mul]; ring) hav.le
    rw [hv]
    simp only [f, Core.slice, min_eq_right hfall, Core.term]
    simp only [neg_one_mul, ← sub_eq_add_neg]
    ring
theorem Core.prefix_eq (C : Core) (x J : ℕ) :
    C.window x 0 - C.window x (J+1) =
      360*(∑ t ∈ range x, ∑ a ∈ range C.cap,
        if a ≤ t ∧ t < a+(J+1) ∧ t+(C.offset+C.step*a) < C.column
        then C.seed.eval a*C.term a t else 0) := by
  rw [Core.window_eq, Core.window_eq, ← mul_sub, sum_comm (s := range x), ← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro a _
  have hfilter (c : ℕ) :
      C.slice x c a = (range x).filter
        (fun t => a+c ≤ t ∧ t+(C.offset+C.step*a) < C.column) := by
    ext t
    simp only [Core.slice, mem_Ico, lt_min_iff, mem_filter, mem_range]
    omega
  simp_rw [hfilter, mul_sum, sum_filter, ← sum_sub_distrib]
  apply sum_congr rfl
  intro t _
  by_cases hl : a ≤ t <;> by_cases hu : t < a+(J+1) <;>
    by_cases hk : t+(C.offset+C.step*a) < C.column <;>
    have hu' : a+(J+1) ≤ t ↔ ¬t < a+(J+1) := by omega
  all_goals omega
end P1_7_6_4
end
section
namespace P1_7_6
open Finset
open K1_14 (Shape slots triangle)
open P1_7 (debit)
theorem lt_seedEnd (s : Shape) (v d R a : ℕ) :
    a < seedEnd s v d R ↔ a < R ∧ (a+d)*v ≤ s.U := by
  unfold seedEnd
  by_cases hv : v = 0
  · simp [hv]
  · rw [ite_eq_right hv, lt_min_iff, ← Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hv)]
    omega
theorem yStart_eq (E d t a : ℕ) (he : 0 < E) (ha : a ≤ t) :
    t-a+E*(a+d) = yStart E d t + (E-1)*a := by
  apply Int.ofNat_inj.mp
  simp only [yStart, Nat.cast_add, Nat.cast_mul, Nat.cast_sub ha, Nat.cast_sub he, Nat.cast_one]
  ring
theorem sum_clipped {f g : ℕ → ℤ} {L R T : ℕ}
    (hr : ∀ a, a < T → a < R)
    (hz : ∀ a ∈ Ico L R, T ≤ a → f a = 0)
    (he : ∀ a ∈ Ico L T, f a = g a) :
    (∑ a ∈ Ico L R, f a) = ∑ a ∈ Ico L T, g a := by
  calc
    _ = ∑ a ∈ Ico L T, f a := by
      symm
      apply sum_subset
      · intro a ha
        exact mem_Ico.mpr ⟨(mem_Ico.mp ha).1, hr a (mem_Ico.mp ha).2⟩
      · intro a ha hn
        exact hz a ha (le_of_not_gt fun h => hn (mem_Ico.mpr ⟨(mem_Ico.mp ha).1,h⟩))
    _ = _ := sum_congr rfl he
end P1_7_6
end
section
namespace P1_7_6_4
open Finset
open K1_14 (Shape)
open P1_7_6
open P1_7_6 (lt_seedEnd)
def diagonalCore (C : Core) (J t : ℕ) : ℤ :=
  ∑ a ∈ range C.cap,
    if a ≤ t ∧ t < a+(J+1) ∧ t+(C.offset+C.step*a) < C.column
    then C.seed.eval a*C.term a t else 0
def corePrefix (C : Core) (J x : ℕ) : ℤ := C.window x 0 - C.window x (J+1)
end P1_7_6_4
end
end
end UnitLegacyPart162
