-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart003
import ArkLib.Data.Polynomial.SpecializationAvoidance
import ArkLib.ToMathlib.LinearAlgebra.Matrix.Rank
import ArkLib.ToMathlib.RingTheory.MvPolynomial.AffineHilbertBidegree
import ArkLib.ToMathlib.RingTheory.MvPolynomial.AffineHilbertCappedDegree
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.FieldTheory.PurelyInseparable.Exponent
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.Depth.Rees
import Mathlib.RingTheory.Ideal.HasGoingUp
import Mathlib.RingTheory.LocalRing.Length
import Mathlib.RingTheory.LocalRing.Quotient
import Mathlib.RingTheory.Polynomial.Radical
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import Mathlib.RingTheory.Smooth.Field

set_option Elab.async false

section
set_option autoImplicit true
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace K1_14_2_2_7_4_4_6
noncomputable section
open scoped nonZeroDivisors
theorem finite_quotient {F B : Type} [Field F] [CommRing B] [IsDedekindDomain B]
    [Algebra F B] [Algebra.FiniteType F B] (J : Ideal B) (hJ : J ≠ ⊥) :
    Module.Finite F (B ⧸ J) := by
  apply (Module.finite_iff_krullDimLE_zero F (B ⧸ J)).2
  apply Ideal.krullDimLE_zero_quotient_iff_forall_minimalPrimes_isMaximal.2
  intro P hP
  exact hP.1.1.isMaximal (ne_bot_of_le_ne_bot hJ hP.1.2)
private theorem rank_quot_map {F M N : Type} [Field F] [AddCommGroup M] [Module F M]
    [AddCommGroup N] [Module F N] (g : M →ₗ[F] N) (hg : Function.Injective g)
    (U : Submodule F M) :
    Module.rank F (N ⧸ U.map g) = Module.rank F (N ⧸ g.range) + Module.rank F (M ⧸ U) := by
  let e : M ≃ₗ[F] g.range := LinearEquiv.ofInjective g hg
  let eq : (M ⧸ U) ≃ₗ[F] (↥g.range ⧸ U.map g.rangeRestrict) :=
    Submodule.Quotient.equiv U _ e rfl
  rw [LinearMap.rank_quot_submodule_map_eq, ← eq.rank_eq]
variable {F A : Type} [Field F] [CommRing A] [IsDomain A] [Algebra F A]
local notation "K" => FractionRing A
local notation "B" => integralClosure A (FractionRing A)
private theorem range_mul_span {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    (b : S) : (Algebra.lmul R S b).range = (Ideal.span {b} : Ideal S).restrictScalars R := by
  ext x
  change (∃ y, b * y = x) ↔ x ∈ Ideal.span {b}
  rw [Ideal.mem_span_singleton]
  exact exists_congr fun _ => eq_comm
private theorem conductor [Module.Finite A B] :
    ∃ d : A, d ≠ 0 ∧ ∀ b : B, d • b ∈ (Algebra.linearMap A B).range := by
  obtain ⟨s, hs⟩ := (Module.Finite.fg_top (R := A) (M := B))
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors A) s
    (algebraMap B K)
  refine ⟨d, mem_nonZeroDivisors_iff_ne_zero.mp d.property, ?_⟩
  let m : B →ₗ[A] B := d.val • LinearMap.id
  have hle : Submodule.span A (↑s : Set B) ≤ (Algebra.linearMap A B).range.comap m := by
    apply Submodule.span_le.2
    intro b hb
    obtain ⟨a, ha⟩ := hd b hb
    refine ⟨a, Subtype.ext ?_⟩
    change algebraMap A K a = algebraMap B K (d.val • b)
    simpa only [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply A B K] using ha
  rw [hs] at hle
  exact fun b => hle (Submodule.mem_top (x := b))
set_option maxHeartbeats 1000000 in
theorem compare_normalization [Algebra.FiniteType F A] [Module.Finite A B]
    [IsDedekindDomain B] (a : A) (ha : a ≠ 0) :
    Module.Finite F (A ⧸ Ideal.span {a}) ∧
      Module.finrank F (A ⧸ Ideal.span {a}) =
        Module.finrank F (B ⧸ Ideal.span {algebraMap A B a}) := by
  let : Algebra.FiniteType F B := Algebra.FiniteType.trans ‹Algebra.FiniteType F A› inferInstance
  let i : A →ₗ[F] B := (Algebra.algHom F A B).toLinearMap
  have hi : Function.Injective i := by
    intro x y h
    exact IsFractionRing.injective A K (congrArg Subtype.val h)
  let U := i.range
  let b := algebraMap A B a
  have hb : b ≠ 0 := fun he => ha (hi (he.trans (map_zero _).symm))
  let g := Algebra.lmul F B b
  have hg : Function.Injective g := fun x y h => mul_left_cancel₀ hb h
  let P := (Ideal.span {a} : Ideal A).restrictScalars F
  have hmap : P.map i = U.map g := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton.mp (show y ∈ Ideal.span {a} from hy)
      exact ⟨i z, ⟨z, rfl⟩, (map_mul (algebraMap A B) a z).symm⟩
    · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
      exact ⟨a * z, Ideal.mem_span_singleton.mpr ⟨z, rfl⟩, map_mul (algebraMap A B) a z⟩
  obtain ⟨d, hd, hdcon⟩ := conductor (A := A)
  let u := Algebra.lmul F B (algebraMap A B d)
  have hu : u.range ≤ U := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨y, hy⟩ := hdcon x
    exact ⟨y, hy.trans (Algebra.smul_def d x)⟩
  have hdB : algebraMap A B d ≠ 0 := fun he => hd (hi (he.trans (map_zero _).symm))
  have hfd : Module.Finite F (B ⧸ Ideal.span {algebraMap A B d}) :=
    finite_quotient _ (by simpa only [ne_eq, Ideal.span_singleton_eq_bot] using hdB)
  have : Module.Finite F (B ⧸ u.range) := by
    rw [show u.range = (Ideal.span {algebraMap A B d} : Ideal B).restrictScalars F
      from range_mul_span _]
    exact hfd
  have : Module.Finite F (B ⧸ U) :=
    Module.Finite.of_surjective (Submodule.factor hu) (Submodule.factor_surjective hu)
  have hfb : Module.Finite F (B ⧸ Ideal.span {b}) :=
    finite_quotient _ (by simpa only [ne_eq, Ideal.span_singleton_eq_bot] using hb)
  have : Module.Finite F (B ⧸ g.range) := by
    rw [show g.range = (Ideal.span {b} : Ideal B).restrictScalars F from range_mul_span _]
    exact hfb
  have h₁ := rank_quot_map i hi P
  have h₂ := rank_quot_map g hg U
  rw [hmap, h₂] at h₁
  have : Module.Finite F (A ⧸ P) := by
    apply (Module.rank_lt_aleph0_iff).mp
    apply (Cardinal.add_lt_aleph0_iff.mp (_ :
      Module.rank F (B ⧸ U) + Module.rank F (A ⧸ P) < Cardinal.aleph0)).2
    rw [← h₁]
    exact Cardinal.add_lt_aleph0 (Module.rank_lt_aleph0 F _) (Module.rank_lt_aleph0 F _)
  refine ⟨‹Module.Finite F (A ⧸ P)›, ?_⟩
  have he := congrArg Cardinal.toNat h₁
  rw [Cardinal.toNat_add (Module.rank_lt_aleph0 F _) (Module.rank_lt_aleph0 F _),
    Cardinal.toNat_add (Module.rank_lt_aleph0 F _) (Module.rank_lt_aleph0 F _)] at he
  have he' : Module.finrank F (B ⧸ g.range) + Module.finrank F (B ⧸ U) =
      Module.finrank F (B ⧸ U) + Module.finrank F (A ⧸ P) := he
  have hr : Module.finrank F (A ⧸ P) = Module.finrank F (B ⧸ g.range) := by omega
  rw [show g.range = (Ideal.span {b} : Ideal B).restrictScalars F from range_mul_span _] at hr
  exact hr
end
end K1_14_2_2_7_4_4_6
end
section
namespace FrobeniusLocator
noncomputable section
open Polynomial Finset Matrix
open scoped BigOperators
variable {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι]
def locator (x : ι → F) (S : Finset ι) : (Polynomial F) :=
  ∏ i ∈ S, (X - C (x i))
theorem locator_monic (x : ι → F) (S : Finset ι) : (locator x S).Monic :=
  Polynomial.monic_prod_of_monic S _ (fun _ _ => monic_X_sub_C _)
theorem locator_natDegree (x : ι → F) (S : Finset ι) :
    (locator x S).natDegree = S.card := by
  rw [locator, Polynomial.natDegree_prod_of_monic S _ (fun _ _ => monic_X_sub_C _)]
  simp
theorem locator_eval_zero (x : ι → F) (S : Finset ι) (i : ι) (hi : i ∈ S) :
    (locator x S).eval (x i) = 0 := by
  simp only [locator, eval_prod, eval_sub, eval_X, eval_C]
  exact Finset.prod_eq_zero hi (sub_self _)
variable (p : ℕ) [ExpChar F p]
end
end FrobeniusLocator
end
section
set_option backward.isDefEq.respectTransparency false
namespace FrobeniusLocator
noncomputable section
open Polynomial Finset Matrix
open scoped BigOperators
variable {F : Type*} [Field F]
local instance decidableMinorDegree (P : Prop) : Decidable P := Classical.propDecidable P
theorem natDegree_det_le_row_sum {c : Type*} [Fintype c] [DecidableEq c]
    (M : Matrix c c (Polynomial F)) (d : c → ℕ) (hM : ∀ i j, (M i j).natDegree ≤ d i) :
    M.det.natDegree ≤ ∑ i, d i := by
  rw [Matrix.det_apply]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro σ _
  have hs : (Equiv.Perm.sign σ • ∏ i, M (σ i) i).natDegree =
      (∏ i, M (σ i) i).natDegree := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
    · rw [h, one_smul]
    · rw [h, Units.neg_smul, one_smul, natDegree_neg]
  rw [hs]
  calc
    _ ≤ ∑ i, (M (σ i) i).natDegree := Polynomial.natDegree_prod_le _ _
    _ ≤ ∑ i, d (σ i) := Finset.sum_le_sum (fun i _ => hM (σ i) i)
    _ = ∑ i, d i := Equiv.sum_comp σ d
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
end
end FrobeniusLocator
end
section
namespace FrobeniusLocator
noncomputable section
open Polynomial Finset
variable {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι]
def ExtendsOn (x : ι → F) (w : ι → F) (k : ℕ) (S : Finset ι) : Prop :=
  ∃ P : (Polynomial F), P.degree < k ∧ ∀ i ∈ S, P.eval (x i) = w i
end
end FrobeniusLocator
end
end
