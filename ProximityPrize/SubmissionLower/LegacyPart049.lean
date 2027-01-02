-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart030
import Mathlib.Algebra.Algebra.Subalgebra.Tower
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.FieldTheory.RatFunc.Valuation
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.FieldTheory.SeparableDegree
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.NumberTheory.FunctionField
import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.AdicCompletion.RingHom
import Mathlib.RingTheory.Adjoin.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Conductor
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Ramification
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.Discriminant
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.HopkinsLevitzki
import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.Height
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.Ideal.Norm.RelNorm
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.IntegralClosure.GoingDown
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.KrullDimension.Regular
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.Localization.NormTrace
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.OrderOfVanishing.Noetherian
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Ideal
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.RamificationInertia.Basic
import Mathlib.RingTheory.Regular.Free
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.RootsOfUnity.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.RingTheory.Trace.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import Mathlib.RingTheory.Valuation.Basic
import Mathlib.RingTheory.Valuation.Discrete.Basic
import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.Noetherian.Defs
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
namespace lln
set_option autoImplicit false
noncomputable section
section Laur2Charts
variable (C : Type*) [Field C]
abbrev llb := AddMonoidAlgebra C (ℤ × ℤ)
def mon (i j : ℤ) : llb C := AddMonoidAlgebra.single (i, j) (1 : C)
variable {C}
lemma lnu : mon C 0 0 = 1 := rfl
lemma lnr (i₁ j₁ i₂ j₂ : ℤ) : mon C i₁ j₁ * mon C i₂ j₂ = mon C (i₁ + i₂) (j₁ + j₂) := by
  unfold mon
  rw [AddMonoidAlgebra.single_mul_single, one_mul]
  rfl
lemma lnt (i j : ℤ) (n : ℕ) : (mon C i j) ^ n = mon C (n * i) (n * j) := by
  induction n with
  | zero => simp [lnu]
  | succ k ih =>
    rw [pow_succ, ih, lnr]
    congr 1 <;> push_cast <;> ring
lemma lns (i j : ℤ) : mon C i j * mon C (-i) (-j) = 1 := by
  rw [lnr, add_neg_cancel, add_neg_cancel, lnu]
lemma lnv (f : llb C) (i j a b : ℤ) :
    (mon C i j * f).coeff (a, b) = f.coeff (a - i, b - j) := by
  unfold mon
  rw [AddMonoidAlgebra.coeff_single_mul_eq_mul_coeff (m₂ := (a - i, b - j)) (fun x _ => by
    constructor
    · intro h; ext
      · have := congr_arg Prod.fst h; dsimp at this; omega
      · have := congr_arg Prod.snd h; dsimp at this; omega
    · rintro rfl; ext <;> dsimp <;> omega), one_mul]
def lmS (P : ℤ × ℤ → Prop) [DecidablePred P] (f : llb C) : llb C :=
  AddMonoidAlgebra.ofCoeff (f.coeff.filter P)
@[simp]
lemma lmT (P : ℤ × ℤ → Prop) [DecidablePred P] (f : llb C) (p : ℤ × ℤ) :
    (lmS P f).coeff p = if P p then f.coeff p else 0 := by
  change (f.coeff.filter P) p = _
  exact Finsupp.filter_apply P f.coeff p
def llK (P : ℤ × ℤ → Prop) (h0 : P (0, 0))
    (hadd : ∀ p q, P p → P q → P (p + q)) : Subalgebra C (llb C) where
  carrier := {f : llb C | ∀ p ∈ f.coeff.support, P p}
  mul_mem' := by
    intro f g hf hg p hp
    have hmem := AddMonoidAlgebra.support_coeff_mul_subset f g hp
    rw [Finset.mem_add] at hmem
    obtain ⟨x, hx, y, hy, rfl⟩ := hmem
    exact hadd x y (hf x hx) (hg y hy)
  one_mem' := by
    intro p hp
    have h1 : (1 : llb C).coeff = Finsupp.single (0, 0) (1 : C) := rfl
    rw [h1] at hp
    have : p = (0, 0) := Finset.mem_singleton.mp (Finsupp.support_single_subset hp)
    rwa [this]
  add_mem' := by
    intro f g hf hg p hp
    rcases Finset.mem_union.mp (Finsupp.support_add hp) with h | h
    · exact hf p h
    · exact hg p h
  zero_mem' := by intro p hp; simp at hp
  algebraMap_mem' := fun c p hp => by
    have h1 : (algebraMap C (llb C) c).coeff = Finsupp.single (0, 0) c := rfl
    rw [h1] at hp
    have : p = (0, 0) := Finset.mem_singleton.mp (Finsupp.support_single_subset hp)
    rwa [this]
variable (C)
def A0 : Subalgebra C (llb C) :=
  llK (fun p => 0 ≤ p.1 ∧ 0 ≤ p.2) ⟨le_rfl, le_rfl⟩
    (fun _ _ hp hq => ⟨add_nonneg hp.1 hq.1, add_nonneg hp.2 hq.2⟩)
def A1 : Subalgebra C (llb C) :=
  llK (fun p => p.1 + p.2 ≤ 0 ∧ 0 ≤ p.2) ⟨by omega, le_rfl⟩
    (fun _ _ hp hq => ⟨by dsimp; omega, add_nonneg hp.2 hq.2⟩)
def A2 : Subalgebra C (llb C) :=
  llK (fun p => p.1 + p.2 ≤ 0 ∧ 0 ≤ p.1) ⟨by omega, le_rfl⟩
    (fun _ _ hp hq => ⟨by dsimp; omega, add_nonneg hp.2 hq.2⟩)
def A01 : Subalgebra C (llb C) :=
  llK (fun p => 0 ≤ p.2) le_rfl (fun _ _ hp hq => add_nonneg hp hq)
def A02 : Subalgebra C (llb C) :=
  llK (fun p => 0 ≤ p.1) le_rfl (fun _ _ hp hq => add_nonneg hp hq)
def A12 : Subalgebra C (llb C) :=
  llK (fun p => p.1 + p.2 ≤ 0) (by omega) (fun _ _ hp hq => by dsimp; omega)
variable {C}
lemma lnl {i j : ℤ} (hi : 0 ≤ i) (hj : 0 ≤ j) : mon C i j ∈ A0 C := by
  intro p hp
  have : p = (i, j) := Finset.mem_singleton.mp (Finsupp.support_single_subset hp)
  rw [this]; exact ⟨hi, hj⟩
lemma lno {i j : ℤ} (hij : i + j ≤ 0) (hj : 0 ≤ j) : mon C i j ∈ A1 C := by
  intro p hp
  have : p = (i, j) := Finset.mem_singleton.mp (Finsupp.support_single_subset hp)
  rw [this]; exact ⟨hij, hj⟩
lemma lnq {i j : ℤ} (hij : i + j ≤ 0) (hi : 0 ≤ i) : mon C i j ∈ A2 C := by
  intro p hp
  have : p = (i, j) := Finset.mem_singleton.mp (Finsupp.support_single_subset hp)
  rw [this]; exact ⟨hij, hi⟩
lemma lnm {i j : ℤ} (hj : 0 ≤ j) : mon C i j ∈ A01 C := by
  intro p hp
  have : p = (i, j) := Finset.mem_singleton.mp (Finsupp.support_single_subset hp)
  rw [this]; exact hj
lemma lnn {i j : ℤ} (hi : 0 ≤ i) : mon C i j ∈ A02 C := by
  intro p hp
  have : p = (i, j) := Finset.mem_singleton.mp (Finsupp.support_single_subset hp)
  rw [this]; exact hi
lemma lnp {i j : ℤ} (hij : i + j ≤ 0) : mon C i j ∈ A12 C := by
  intro p hp
  have : p = (i, j) := Finset.mem_singleton.mp (Finsupp.support_single_subset hp)
  rw [this]; exact hij
def uA0 : A0 C := ⟨mon C 1 0, lnl (by omega) le_rfl⟩
def vA0 : A0 C := ⟨mon C 0 1, lnl le_rfl (by omega)⟩
def ln2 : A1 C := ⟨mon C (-1) 0, lno (by omega) le_rfl⟩
def lob : A1 C := ⟨mon C (-1) 1, lno (by omega) (by omega)⟩
def ln8 : A2 C := ⟨mon C 0 (-1), lnq (by omega) le_rfl⟩
def ln6 : A2 C := ⟨mon C 1 (-1), lnq (by omega) (by omega)⟩
def ln7 : A01 C := ⟨mon C 0 1, lnm (by omega)⟩
def ln1 : A02 C := ⟨mon C 1 0, lnn (by omega)⟩
def ln3 : A12 C := ⟨mon C (-1) 0, lnp (by omega)⟩
lemma lkL : A0 C ≤ A01 C := fun _ hf p hp => (hf p hp).2
lemma lkO : A1 C ≤ A01 C := fun _ hf p hp => (hf p hp).2
lemma lkM : A0 C ≤ A02 C := fun _ hf p hp => (hf p hp).1
lemma lkR : A2 C ≤ A02 C := fun _ hf p hp => (hf p hp).2
lemma lkP : A1 C ≤ A12 C := fun _ hf p hp => (hf p hp).1
lemma lkS : A2 C ≤ A12 C := fun _ hf p hp => (hf p hp).1
def lmu : A0 C →ₐ[C] A01 C := Subalgebra.inclusion lkL
def lmx : A1 C →ₐ[C] A01 C := Subalgebra.inclusion lkO
def lmv : A0 C →ₐ[C] A02 C := Subalgebra.inclusion lkM
def lmz : A2 C →ₐ[C] A02 C := Subalgebra.inclusion lkR
def lmy : A1 C →ₐ[C] A12 C := Subalgebra.inclusion lkP
def lmA : A2 C →ₐ[C] A12 C := Subalgebra.inclusion lkS
def lms : A01 C →ₐ[C] llb C := (A01 C).val
def lmt : A02 C →ₐ[C] llb C := (A02 C).val
def lmw : A12 C →ₐ[C] llb C := (A12 C).val
def ln4 : (A01 C)ˣ :=
  ⟨⟨mon C 1 0, lnm le_rfl⟩, ⟨mon C (-1) 0, lnm le_rfl⟩,
    Subtype.ext (lns 1 0), Subtype.ext (by change mon C (-1) 0 * mon C 1 0 = 1; rw [lnr]; simp [lnu])⟩
def loa : (A02 C)ˣ :=
  ⟨⟨mon C 0 1, lnn le_rfl⟩, ⟨mon C 0 (-1), lnn le_rfl⟩,
    Subtype.ext (lns 0 1), Subtype.ext (by change mon C 0 (-1) * mon C 0 1 = 1; rw [lnr]; simp [lnu])⟩
def lod : (A12 C)ˣ :=
  ⟨⟨mon C (-1) 1, lnp (by omega)⟩, ⟨mon C 1 (-1), lnp (by omega)⟩,
    Subtype.ext (by change mon C (-1) 1 * mon C 1 (-1) = 1; rw [lnr]; simp [lnu]),
    Subtype.ext (by change mon C 1 (-1) * mon C (-1) 1 = 1; rw [lnr]; simp [lnu])⟩
def ln5 : (llb C)ˣ :=
  ⟨mon C 1 0, mon C (-1) 0, lns 1 0, by rw [lnr]; simp [lnu]⟩
def ln9 : (llb C)ˣ :=
  ⟨mon C 0 1, mon C 0 (-1), lns 0 1, by rw [lnr]; simp [lnu]⟩
lemma lkK : A0 C = Algebra.adjoin C ({mon C 1 0, mon C 0 1} : Set (llb C)) := by
  apply le_antisymm
  · intro f hf
    rw [← AddMonoidAlgebra.sum_coeff_single f, Finsupp.sum]
    refine (Algebra.adjoin C _).sum_mem fun p hp => ?_
    have ⟨h1, h2⟩ := hf p hp
    have hsmul : AddMonoidAlgebra.single p (f.coeff p) =
        algebraMap C (llb C) (f.coeff p) * (mon C 1 0 ^ p.1.toNat * mon C 0 1 ^ p.2.toNat) := by
      rw [lnt, lnt, lnr]
      have h1' : (p.1.toNat : ℤ) = p.1 := Int.toNat_of_nonneg h1
      have h2' : (p.2.toNat : ℤ) = p.2 := Int.toNat_of_nonneg h2
      simp only [mul_one, mul_zero, add_zero, zero_add, h1', h2']
      change AddMonoidAlgebra.single p (f.coeff p) =
        AddMonoidAlgebra.single (0, 0) (f.coeff p) * AddMonoidAlgebra.single (p.1, p.2) 1
      rw [AddMonoidAlgebra.single_mul_single, mul_one]
      congr 1; ext <;> simp
    rw [hsmul]
    exact (Algebra.adjoin C _).mul_mem ((Algebra.adjoin C _).algebraMap_mem _)
      ((Algebra.adjoin C _).mul_mem
        ((Algebra.adjoin C _).toSubring.pow_mem (Algebra.subset_adjoin (Set.mem_insert _ _)) _)
        ((Algebra.adjoin C _).toSubring.pow_mem (Algebra.subset_adjoin (Set.mem_insert_of_mem _ rfl)) _))
  · refine Algebra.adjoin_le ?_
    rintro _ (rfl | rfl)
    · exact lnl (by omega) le_rfl
    · exact lnl le_rfl (by omega)
lemma lkN : A1 C = Algebra.adjoin C ({mon C (-1) 0, mon C (-1) 1} : Set (llb C)) := by
  apply le_antisymm
  · intro f hf
    rw [← AddMonoidAlgebra.sum_coeff_single f, Finsupp.sum]
    refine (Algebra.adjoin C _).sum_mem fun p hp => ?_
    have ⟨h1, h2⟩ := hf p hp
    let a := (-(p.1 + p.2)).toNat
    let b := p.2.toNat
    have ha : (a : ℤ) = -(p.1 + p.2) := Int.toNat_of_nonneg (by omega)
    have hb : (b : ℤ) = p.2 := Int.toNat_of_nonneg h2
    have hsmul : AddMonoidAlgebra.single p (f.coeff p) =
        algebraMap C (llb C) (f.coeff p) * (mon C (-1) 0 ^ a * mon C (-1) 1 ^ b) := by
      rw [lnt, lnt, lnr]
      have hfst : (a : ℤ) * (-1) + (b : ℤ) * (-1) = p.1 := by rw [ha, hb]; omega
      have hsnd : (a : ℤ) * 0 + (b : ℤ) * 1 = p.2 := by rw [hb]; omega
      rw [hfst, hsnd]
      change AddMonoidAlgebra.single p (f.coeff p) =
        AddMonoidAlgebra.single (0, 0) (f.coeff p) * AddMonoidAlgebra.single (p.1, p.2) 1
      rw [AddMonoidAlgebra.single_mul_single, mul_one]
      congr 1; ext <;> simp
    rw [hsmul]
    exact (Algebra.adjoin C _).mul_mem ((Algebra.adjoin C _).algebraMap_mem _)
      ((Algebra.adjoin C _).mul_mem
        ((Algebra.adjoin C _).toSubring.pow_mem (Algebra.subset_adjoin (Set.mem_insert _ _)) _)
        ((Algebra.adjoin C _).toSubring.pow_mem (Algebra.subset_adjoin (Set.mem_insert_of_mem _ rfl)) _))
  · refine Algebra.adjoin_le ?_
    rintro _ (rfl | rfl)
    · exact lno (by omega) le_rfl
    · exact lno (by omega) (by omega)
lemma lkQ : A2 C = Algebra.adjoin C ({mon C 0 (-1), mon C 1 (-1)} : Set (llb C)) := by
  apply le_antisymm
  · intro f hf
    rw [← AddMonoidAlgebra.sum_coeff_single f, Finsupp.sum]
    refine (Algebra.adjoin C _).sum_mem fun p hp => ?_
    have ⟨h1, h2⟩ := hf p hp
    let a := (-(p.1 + p.2)).toNat
    let b := p.1.toNat
    have ha : (a : ℤ) = -(p.1 + p.2) := Int.toNat_of_nonneg (by omega)
    have hb : (b : ℤ) = p.1 := Int.toNat_of_nonneg h2
    have hsmul : AddMonoidAlgebra.single p (f.coeff p) =
        algebraMap C (llb C) (f.coeff p) * (mon C 0 (-1) ^ a * mon C 1 (-1) ^ b) := by
      rw [lnt, lnt, lnr]
      have hfst : (a : ℤ) * 0 + (b : ℤ) * 1 = p.1 := by rw [hb]; omega
      have hsnd : (a : ℤ) * (-1) + (b : ℤ) * (-1) = p.2 := by rw [ha, hb]; omega
      rw [hfst, hsnd]
      change AddMonoidAlgebra.single p (f.coeff p) =
        AddMonoidAlgebra.single (0, 0) (f.coeff p) * AddMonoidAlgebra.single (p.1, p.2) 1
      rw [AddMonoidAlgebra.single_mul_single, mul_one]
      congr 1; ext <;> simp
    rw [hsmul]
    exact (Algebra.adjoin C _).mul_mem ((Algebra.adjoin C _).algebraMap_mem _)
      ((Algebra.adjoin C _).mul_mem
        ((Algebra.adjoin C _).toSubring.pow_mem (Algebra.subset_adjoin (Set.mem_insert _ _)) _)
        ((Algebra.adjoin C _).toSubring.pow_mem (Algebra.subset_adjoin (Set.mem_insert_of_mem _ rfl)) _))
  · refine Algebra.adjoin_le ?_
    rintro _ (rfl | rfl)
    · exact lnq (by omega) le_rfl
    · exact lnq (by omega) (by omega)
instance lmI : Algebra.FiniteType C (A0 C) := by
  rw [lkK]; exact Algebra.FiniteType.adjoin_of_finite (Set.toFinite _)
instance lmJ : Algebra.FiniteType C (A1 C) := by
  rw [lkN]; exact Algebra.FiniteType.adjoin_of_finite (Set.toFinite _)
instance lmK : Algebra.FiniteType C (A2 C) := by
  rw [lkQ]; exact Algebra.FiniteType.adjoin_of_finite (Set.toFinite _)
instance lmL : IsNoetherianRing (A0 C) := Algebra.FiniteType.isNoetherianRing C (A0 C)
instance lmM : IsNoetherianRing (A1 C) := Algebra.FiniteType.isNoetherianRing C (A1 C)
instance lmN : IsNoetherianRing (A2 C) := Algebra.FiniteType.isNoetherianRing C (A2 C)
end Laur2Charts
section P2CohDef
structure lla {R S : Type*} [CommRing R] [CommRing S]
    {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module S N]
    (i : R →+* S) (s : R) (f : M → N) : Prop where
  map_smul : ∀ (a : R) (x : M), f (a • x) = i a • f x
  surj : ∀ y : N, ∃ (n : ℕ) (x : M), f x = (i s) ^ n • y
  ker : ∀ x : M, f x = 0 → ∃ n : ℕ, s ^ n • x = 0
structure llo.{u, v} (C : Type u) [Field C] where
  M0 : Type v
  M1 : Type v
  M2 : Type v
  M01 : Type v
  M02 : Type v
  M12 : Type v
  llc : Type v
  [ag0 : AddCommGroup M0]
  [ag1 : AddCommGroup M1]
  [ag2 : AddCommGroup M2]
  [lls : AddCommGroup M01]
  [llu : AddCommGroup M02]
  [llv : AddCommGroup M12]
  [llt : AddCommGroup llc]
  [lnd : Module C M0]
  [lni : Module C M1]
  [lnk : Module C M2]
  [lnf : Module C M01]
  [lnh : Module C M02]
  [lnj : Module C M12]
  [lng : Module C llc]
  [lm6 : Module (A0 C) M0]
  [lna : Module (A1 C) M1]
  [lnc : Module (A2 C) M2]
  [lm7 : Module (A01 C) M01]
  [lm9 : Module (A02 C) M02]
  [lnb : Module (A12 C) M12]
  [lm8 : Module (llb C) llc]
  [lnU : IsScalarTower C (A0 C) M0]
  [lnY : IsScalarTower C (A1 C) M1]
  [ln0 : IsScalarTower C (A2 C) M2]
  [lnV : IsScalarTower C (A01 C) M01]
  [lnX : IsScalarTower C (A02 C) M02]
  [lnZ : IsScalarTower C (A12 C) M12]
  [lnW : IsScalarTower C (llb C) llc]
  [lmd : Module.Finite (A0 C) M0]
  [lme : Module.Finite (A1 C) M1]
  [lmf : Module.Finite (A2 C) M2]
  lnz : M0 →ₗ[C] M01
  lnC : M1 →ₗ[C] M01
  lnA : M0 →ₗ[C] M02
  lnE : M2 →ₗ[C] M02
  lnD : M1 →ₗ[C] M12
  lnF : M2 →ₗ[C] M12
  lnx : M01 →ₗ[C] llc
  lny : M02 →ₗ[C] llc
  lnB : M12 →ₗ[C] llc
  lmZ : lla (lmu (C := C)).toRingHom uA0 lnz
  lm2 : lla (lmx (C := C)).toRingHom ln2 lnC
  lm0 : lla (lmv (C := C)).toRingHom vA0 lnA
  lm4 : lla (lmz (C := C)).toRingHom ln8 lnE
  lm3 : lla (lmy (C := C)).toRingHom lob lnD
  lm5 : lla (lmA (C := C)).toRingHom ln6 lnF
  lmX : lla (lms (C := C)).toRingHom ln7 lnx
  lmY : lla (lmt (C := C)).toRingHom ln1 lny
  lm1 : lla (lmw (C := C)).toRingHom ln3 lnB
  llx : ∀ x : M0, lnx (lnz x) = lny (lnA x)
  llC : ∀ x : M1, lnx (lnC x) = lnB (lnD x)
  llG : ∀ x : M2, lny (lnE x) = lnB (lnF x)
attribute [instance] llo.ag0 llo.ag1 llo.ag2 llo.lls llo.llu llo.llv llo.llt
  llo.lnd llo.lni llo.lnk llo.lnf llo.lnh llo.lnj llo.lng
  llo.lm6 llo.lna llo.lnc llo.lm7 llo.lm9 llo.lnb llo.lm8
  llo.lnU llo.lnY llo.ln0 llo.lnV llo.lnX llo.lnZ llo.lnW
  llo.lmd llo.lme llo.lmf
namespace llo
variable {C : Type*} [Field C]
structure Hom (F G : llo C) where
  f0 : F.M0 →ₗ[A0 C] G.M0
  f1 : F.M1 →ₗ[A1 C] G.M1
  f2 : F.M2 →ₗ[A2 C] G.M2
  f01 : F.M01 →ₗ[A01 C] G.M01
  f02 : F.M02 →ₗ[A02 C] G.M02
  f12 : F.M12 →ₗ[A12 C] G.M12
  lmc : F.llc →ₗ[llb C] G.llc
  llA : ∀ x, f01 (F.lnz x) = G.lnz (f0 x)
  llE : ∀ x, f01 (F.lnC x) = G.lnC (f1 x)
  llB : ∀ x, f02 (F.lnA x) = G.lnA (f0 x)
  llH : ∀ x, f02 (F.lnE x) = G.lnE (f2 x)
  llF : ∀ x, f12 (F.lnD x) = G.lnD (f1 x)
  llI : ∀ x, f12 (F.lnF x) = G.lnF (f2 x)
  lly : ∀ x, lmc (F.lnx x) = G.lnx (f01 x)
  llz : ∀ x, lmc (F.lny x) = G.lny (f02 x)
  llD : ∀ x, lmc (F.lnB x) = G.lnB (f12 x)
structure Hom.Surjective {F G : llo C} (φ : Hom F G) : Prop where
  s0 : Function.Surjective φ.f0
  s1 : Function.Surjective φ.f1
  s2 : Function.Surjective φ.f2
  s01 : Function.Surjective φ.f01
  s02 : Function.Surjective φ.f02
  s12 : Function.Surjective φ.f12
  lnH : Function.Surjective φ.lmc
lemma lnS {R S : Type*} [CommRing R] [CommRing S]
    {M₁ M₂ N₁ N₂ : Type*} [AddCommGroup M₁] [AddCommGroup M₂] [AddCommGroup N₁] [AddCommGroup N₂]
    [Module R M₁] [Module R M₂] [Module S N₁] [Module S N₂]
    {i : R →+* S} {s : R} (his : IsUnit (i s))
    {r₁ : M₁ → N₁} {r₂ : M₂ → N₂}
    (_h1 : lla i s r₁) (h2 : lla i s r₂)
    {fM : M₁ →ₗ[R] M₂} {fN : N₁ →ₗ[S] N₂}
    (hcomm : ∀ x, fN (r₁ x) = r₂ (fM x))
    (hsurj : Function.Surjective fM) :
    Function.Surjective fN := by
  intro y
  obtain ⟨n, x₂, hx₂⟩ := h2.surj y
  obtain ⟨x₁, rfl⟩ := hsurj x₂
  obtain ⟨us, hus⟩ := his
  refine ⟨((us⁻¹ : Sˣ) : S) ^ n • r₁ x₁, ?_⟩
  rw [map_smul, hcomm, hx₂, smul_smul, ← mul_pow, ← hus, Units.inv_mul, one_pow, one_smul]
lemma Hom.lnT {F G : llo C} (φ : Hom F G)
    (h0 : Function.Surjective φ.f0) (h1 : Function.Surjective φ.f1) (h2 : Function.Surjective φ.f2) :
    φ.Surjective := by
  have h01 : Function.Surjective φ.f01 :=
    lnS (ln4 (C := C)).isUnit F.lmZ G.lmZ φ.llA h0
  have h02 : Function.Surjective φ.f02 :=
    lnS (loa (C := C)).isUnit F.lm0 G.lm0 φ.llB h0
  have h12 : Function.Surjective φ.f12 :=
    lnS (lod (C := C)).isUnit F.lm3 G.lm3 φ.llF h1
  have h012 : Function.Surjective φ.lmc :=
    lnS (ln9 (C := C)).isUnit F.lmX G.lmX φ.lly h01
  exact ⟨h0, h1, h2, h01, h02, h12, h012⟩
private def lmQ {C R S : Type*} [Field C] [CommRing R] [CommRing S]
    {M₁ M₂ N₁ N₂ : Type*} [AddCommGroup M₁] [AddCommGroup M₂] [AddCommGroup N₁] [AddCommGroup N₂]
    [Module C M₁] [Module C M₂] [Module C N₁] [Module C N₂]
    [Module R M₁] [Module R M₂] [Module S N₁] [Module S N₂]
    [Algebra C R] [Algebra C S]
    [IsScalarTower C R M₁] [IsScalarTower C S N₁]
    (r₁ : M₁ →ₗ[C] N₁) (r₂ : M₂ →ₗ[C] N₂)
    (fM : M₁ →ₗ[R] M₂) (fN : N₁ →ₗ[S] N₂)
    (hcomm : ∀ x, fN (r₁ x) = r₂ (fM x)) :
    LinearMap.ker fM →ₗ[C] LinearMap.ker fN where
  toFun x := ⟨r₁ x.1, by rw [LinearMap.mem_ker, hcomm, LinearMap.mem_ker.mp x.2, map_zero]⟩
  map_add' x y := Subtype.ext (map_add r₁ x.1 y.1)
  map_smul' c x := Subtype.ext (map_smul r₁ c x.1)
lemma lmR {C R S : Type*} [Field C] [CommRing R] [CommRing S]
    {M₁ M₂ N₁ N₂ : Type*} [AddCommGroup M₁] [AddCommGroup M₂] [AddCommGroup N₁] [AddCommGroup N₂]
    [Module C M₁] [Module C M₂] [Module C N₁] [Module C N₂]
    [Module R M₁] [Module R M₂] [Module S N₁] [Module S N₂]
    [Algebra C R] [Algebra C S]
    [IsScalarTower C R M₁] [IsScalarTower C S N₁]
    {i : R →+* S} {s : R}
    {r₁ : M₁ →ₗ[C] N₁} {r₂ : M₂ →ₗ[C] N₂}
    (h1 : lla i s r₁) (h2 : lla i s r₂)
    {fM : M₁ →ₗ[R] M₂} {fN : N₁ →ₗ[S] N₂}
    (hcomm : ∀ x, fN (r₁ x) = r₂ (fM x)) :
    lla i s (lmQ r₁ r₂ fM fN hcomm) := by
  refine ⟨fun a x => Subtype.ext (h1.map_smul a x.1), fun y => ?_, fun x hx => ?_⟩
  · obtain ⟨n, x, hx⟩ := h1.surj y.1
    have h0 : r₂ (fM x) = 0 := by rw [← hcomm, hx, map_smul, LinearMap.mem_ker.mp y.2, smul_zero]
    obtain ⟨m, hm⟩ := h2.ker (fM x) h0
    refine ⟨m + n, ⟨s ^ m • x, by rw [LinearMap.mem_ker, map_smul, hm]⟩, Subtype.ext ?_⟩
    change r₁ (s ^ m • x) = (i s) ^ (m + n) • y.1
    rw [h1.map_smul, map_pow, hx, smul_smul, ← pow_add]
  · obtain ⟨n, hn⟩ := h1.ker x.1 (congr_arg Subtype.val hx)
    exact ⟨n, Subtype.ext hn⟩
def lmO {F G : llo C} (φ : Hom F G) : llo C where
  M0 := LinearMap.ker φ.f0
  M1 := LinearMap.ker φ.f1
  M2 := LinearMap.ker φ.f2
  M01 := LinearMap.ker φ.f01
  M02 := LinearMap.ker φ.f02
  M12 := LinearMap.ker φ.f12
  llc := LinearMap.ker φ.lmc
  lmd := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian (LinearMap.ker φ.f0))
  lme := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian (LinearMap.ker φ.f1))
  lmf := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian (LinearMap.ker φ.f2))
  lnz := lmQ F.lnz G.lnz φ.f0 φ.f01 φ.llA
  lnC := lmQ F.lnC G.lnC φ.f1 φ.f01 φ.llE
  lnA := lmQ F.lnA G.lnA φ.f0 φ.f02 φ.llB
  lnE := lmQ F.lnE G.lnE φ.f2 φ.f02 φ.llH
  lnD := lmQ F.lnD G.lnD φ.f1 φ.f12 φ.llF
  lnF := lmQ F.lnF G.lnF φ.f2 φ.f12 φ.llI
  lnx := lmQ F.lnx G.lnx φ.f01 φ.lmc φ.lly
  lny := lmQ F.lny G.lny φ.f02 φ.lmc φ.llz
  lnB := lmQ F.lnB G.lnB φ.f12 φ.lmc φ.llD
  lmZ := lmR F.lmZ G.lmZ φ.llA
  lm2 := lmR F.lm2 G.lm2 φ.llE
  lm0 := lmR F.lm0 G.lm0 φ.llB
  lm4 := lmR F.lm4 G.lm4 φ.llH
  lm3 := lmR F.lm3 G.lm3 φ.llF
  lm5 := lmR F.lm5 G.lm5 φ.llI
  lmX := lmR F.lmX G.lmX φ.lly
  lmY := lmR F.lmY G.lmY φ.llz
  lm1 := lmR F.lm1 G.lm1 φ.llD
  llx := fun x => Subtype.ext (F.llx x.1)
  llC := fun x => Subtype.ext (F.llC x.1)
  llG := fun x => Subtype.ext (F.llG x.1)
def lmP {F G : llo C} (φ : Hom F G) : Hom (lmO φ) F where
  f0 := (LinearMap.ker φ.f0).subtype
  f1 := (LinearMap.ker φ.f1).subtype
  f2 := (LinearMap.ker φ.f2).subtype
  f01 := (LinearMap.ker φ.f01).subtype
  f02 := (LinearMap.ker φ.f02).subtype
  f12 := (LinearMap.ker φ.f12).subtype
  lmc := (LinearMap.ker φ.lmc).subtype
  llA := fun _ => rfl
  llE := fun _ => rfl
  llB := fun _ => rfl
  llH := fun _ => rfl
  llF := fun _ => rfl
  llI := fun _ => rfl
  lly := fun _ => rfl
  llz := fun _ => rfl
  llD := fun _ => rfl
structure SES (A B D : llo C) where
  ι : Hom A B
  π : Hom B D
  lmB : Function.Injective ι.f0
  lmF : Function.Injective ι.f1
  lmH : Function.Injective ι.f2
  lmC : Function.Injective ι.f01
  lmE : Function.Injective ι.f02
  lmG : Function.Injective ι.f12
  lmD : Function.Injective ι.lmc
  lnL : Function.Surjective π.f0
  lnP : Function.Surjective π.f1
  lnR : Function.Surjective π.f2
  lnM : Function.Surjective π.f01
  lnO : Function.Surjective π.f02
  lnQ : Function.Surjective π.f12
  lnN : Function.Surjective π.lmc
  llX : ∀ x, π.f0 x = 0 ↔ x ∈ Set.range ι.f0
  ll1 : ∀ x, π.f1 x = 0 ↔ x ∈ Set.range ι.f1
  ll3 : ∀ x, π.f2 x = 0 ↔ x ∈ Set.range ι.f2
  llY : ∀ x, π.f01 x = 0 ↔ x ∈ Set.range ι.f01
  ll0 : ∀ x, π.f02 x = 0 ↔ x ∈ Set.range ι.f02
  ll2 : ∀ x, π.f12 x = 0 ↔ x ∈ Set.range ι.f12
  llZ : ∀ x, π.lmc x = 0 ↔ x ∈ Set.range ι.lmc
def lnI {F G : llo C} (φ : Hom F G) (hφ : φ.Surjective) : SES (lmO φ) F G where
  ι := lmP φ
  π := φ
  lmB := Subtype.val_injective
  lmF := Subtype.val_injective
  lmH := Subtype.val_injective
  lmC := Subtype.val_injective
  lmE := Subtype.val_injective
  lmG := Subtype.val_injective
  lmD := Subtype.val_injective
  lnL := hφ.s0
  lnP := hφ.s1
  lnR := hφ.s2
  lnM := hφ.s01
  lnO := hφ.s02
  lnQ := hφ.s12
  lnN := hφ.lnH
  llX := fun x => ⟨fun h => ⟨⟨x, h⟩, rfl⟩, fun ⟨y, hy⟩ => hy ▸ y.2⟩
  ll1 := fun x => ⟨fun h => ⟨⟨x, h⟩, rfl⟩, fun ⟨y, hy⟩ => hy ▸ y.2⟩
  ll3 := fun x => ⟨fun h => ⟨⟨x, h⟩, rfl⟩, fun ⟨y, hy⟩ => hy ▸ y.2⟩
  llY := fun x => ⟨fun h => ⟨⟨x, h⟩, rfl⟩, fun ⟨y, hy⟩ => hy ▸ y.2⟩
  ll0 := fun x => ⟨fun h => ⟨⟨x, h⟩, rfl⟩, fun ⟨y, hy⟩ => hy ▸ y.2⟩
  ll2 := fun x => ⟨fun h => ⟨⟨x, h⟩, rfl⟩, fun ⟨y, hy⟩ => hy ▸ y.2⟩
  llZ := fun x => ⟨fun h => ⟨⟨x, h⟩, rfl⟩, fun ⟨y, hy⟩ => hy ▸ y.2⟩
end llo
end P2CohDef
section CechComplex
variable {C : Type*} [Field C]
namespace llo
abbrev C0 (F : llo C) := F.M0 × F.M1 × F.M2
abbrev C1 (F : llo C) := F.M01 × F.M02 × F.M12
abbrev C2 (F : llo C) := F.llc
def d0 (F : llo C) : C0 F →ₗ[C] C1 F where
  toFun x := (F.lnC x.2.1 - F.lnz x.1, F.lnE x.2.2 - F.lnA x.1, F.lnF x.2.2 - F.lnD x.2.1)
  map_add' x y := by
    ext <;> dsimp <;> simp only [map_add] <;> abel
  map_smul' c x := by
    ext <;> dsimp <;> simp only [map_smul, smul_sub]
def d1 (F : llo C) : C1 F →ₗ[C] C2 F where
  toFun y := F.lnB y.2.2 - F.lny y.2.1 + F.lnx y.1
  map_add' x y := by
    dsimp; simp only [map_add]; abel
  map_smul' c x := by
    dsimp; simp only [map_smul, smul_add, smul_sub]
lemma llN (F : llo C) (x : C0 F) : d1 F (d0 F x) = 0 := by
  dsimp [d0, d1]
  simp only [map_sub, ← F.llx, ← F.llC, ← F.llG]
  abel
abbrev H0 (F : llo C) := LinearMap.ker (d0 F)
def B1 (F : llo C) : Submodule C (LinearMap.ker (d1 F)) :=
  (LinearMap.range (d0 F)).comap (LinearMap.ker (d1 F)).subtype
abbrev H1 (F : llo C) := LinearMap.ker (d1 F) ⧸ B1 F
abbrev H2 (F : llo C) := C2 F ⧸ LinearMap.range (d1 F)
def lkV {F G : llo C} (φ : Hom F G) : C0 F →ₗ[C] C0 G where
  toFun x := (φ.f0 x.1, φ.f1 x.2.1, φ.f2 x.2.2)
  map_add' _ _ := by ext <;> simp
  map_smul' c x := by
    ext
    · exact (φ.f0.restrictScalars C).map_smul c x.1
    · exact (φ.f1.restrictScalars C).map_smul c x.2.1
    · exact (φ.f2.restrictScalars C).map_smul c x.2.2
def lkZ {F G : llo C} (φ : Hom F G) : C1 F →ₗ[C] C1 G where
  toFun y := (φ.f01 y.1, φ.f02 y.2.1, φ.f12 y.2.2)
  map_add' _ _ := by ext <;> simp
  map_smul' c y := by
    ext
    · exact (φ.f01.restrictScalars C).map_smul c y.1
    · exact (φ.f02.restrictScalars C).map_smul c y.2.1
    · exact (φ.f12.restrictScalars C).map_smul c y.2.2
def lk4 {F G : llo C} (φ : Hom F G) : C2 F →ₗ[C] C2 G :=
  φ.lmc.restrictScalars C
lemma lk0 {F G : llo C} (φ : Hom F G) (x : C0 F) :
    lkZ φ (d0 F x) = d0 G (lkV φ x) := by
  ext <;> dsimp [lkV, lkZ, d0]
  · rw [map_sub, φ.llE, φ.llA]
  · rw [map_sub, φ.llH, φ.llB]
  · rw [map_sub, φ.llI, φ.llF]
lemma lk5 {F G : llo C} (φ : Hom F G) (y : C1 F) :
    lk4 φ (d1 F y) = d1 G (lkZ φ y) := by
  dsimp [lkZ, lk4, d1]
  rw [map_add, map_sub, φ.llD, φ.llz, φ.lly]
def lk7 {F G : llo C} (φ : Hom F G) : H0 F →ₗ[C] H0 G where
  toFun x := ⟨lkV φ x.1, by rw [LinearMap.mem_ker, ← lk0, LinearMap.mem_ker.mp x.2, map_zero]⟩
  map_add' x y := Subtype.ext (map_add (lkV φ) x.1 y.1)
  map_smul' c x := Subtype.ext (map_smul (lkV φ) c x.1)
def llq {F G : llo C} (φ : Hom F G) : LinearMap.ker (d1 F) →ₗ[C] LinearMap.ker (d1 G) where
  toFun y := ⟨lkZ φ y.1, by rw [LinearMap.mem_ker, ← lk5, LinearMap.mem_ker.mp y.2, map_zero]⟩
  map_add' x y := Subtype.ext (map_add (lkZ φ) x.1 y.1)
  map_smul' c x := Subtype.ext (map_smul (lkZ φ) c x.1)
def lk8 {F G : llo C} (φ : Hom F G) : H1 F →ₗ[C] H1 G :=
  Submodule.mapQ (B1 F) (B1 G) (llq φ) (by
    rintro y ⟨x, hx⟩
    refine ⟨lkV φ x, ?_⟩
    change d0 G (lkV φ x) = lkZ φ y.1
    rw [← lk0, hx]; rfl)
def lk9 {F G : llo C} (φ : Hom F G) : H2 F →ₗ[C] H2 G :=
  Submodule.mapQ (LinearMap.range (d1 F)) (LinearMap.range (d1 G)) (lk4 φ) (by
    rintro _ ⟨y, rfl⟩
    exact ⟨lkZ φ y, (lk5 φ y).symm⟩)
section LongExact
variable {A B D : llo C} (E : SES A B D)
lemma lkU : Function.Injective (lkV E.ι) := fun x y h => by
  ext
  · exact E.lmB (congr_arg Prod.fst h)
  · exact E.lmF (congr_arg (fun p => p.2.1) h)
  · exact E.lmH (congr_arg (fun p => p.2.2) h)
lemma lkY : Function.Injective (lkZ E.ι) := fun x y h => by
  ext
  · exact E.lmC (congr_arg Prod.fst h)
  · exact E.lmE (congr_arg (fun p => p.2.1) h)
  · exact E.lmG (congr_arg (fun p => p.2.2) h)
lemma lk3 : Function.Injective (lk4 E.ι) := E.lmD
lemma lkW : Function.Surjective (lkV E.π) := fun z => by
  obtain ⟨x0, hx0⟩ := E.lnL z.1
  obtain ⟨x1, hx1⟩ := E.lnP z.2.1
  obtain ⟨x2, hx2⟩ := E.lnR z.2.2
  exact ⟨(x0, x1, x2), by ext <;> assumption⟩
lemma lk1 : Function.Surjective (lkZ E.π) := fun z => by
  obtain ⟨x01, hx01⟩ := E.lnM z.1
  obtain ⟨x02, hx02⟩ := E.lnO z.2.1
  obtain ⟨x12, hx12⟩ := E.lnQ z.2.2
  exact ⟨(x01, x02, x12), by ext <;> assumption⟩
lemma lk6 : Function.Surjective (lk4 E.π) := E.lnN
lemma lkT (x : C0 B) : lkV E.π x = 0 ↔ x ∈ Set.range (lkV E.ι) := by
  constructor
  · intro h
    obtain ⟨a0, ha0⟩ := (E.llX x.1).mp (congr_arg Prod.fst h)
    obtain ⟨a1, ha1⟩ := (E.ll1 x.2.1).mp (congr_arg (fun p => p.2.1) h)
    obtain ⟨a2, ha2⟩ := (E.ll3 x.2.2).mp (congr_arg (fun p => p.2.2) h)
    exact ⟨(a0, a1, a2), by ext <;> assumption⟩
  · rintro ⟨a, rfl⟩
    ext
    · exact (E.llX _).mpr ⟨a.1, rfl⟩
    · exact (E.ll1 _).mpr ⟨a.2.1, rfl⟩
    · exact (E.ll3 _).mpr ⟨a.2.2, rfl⟩
lemma lkX (y : C1 B) : lkZ E.π y = 0 ↔ y ∈ Set.range (lkZ E.ι) := by
  constructor
  · intro h
    obtain ⟨a01, ha01⟩ := (E.llY y.1).mp (congr_arg Prod.fst h)
    obtain ⟨a02, ha02⟩ := (E.ll0 y.2.1).mp (congr_arg (fun p => p.2.1) h)
    obtain ⟨a12, ha12⟩ := (E.ll2 y.2.2).mp (congr_arg (fun p => p.2.2) h)
    exact ⟨(a01, a02, a12), by ext <;> assumption⟩
  · rintro ⟨a, rfl⟩
    ext
    · exact (E.llY _).mpr ⟨a.1, rfl⟩
    · exact (E.ll0 _).mpr ⟨a.2.1, rfl⟩
    · exact (E.ll2 _).mpr ⟨a.2.2, rfl⟩
lemma lk2 (z : C2 B) : lk4 E.π z = 0 ↔ z ∈ Set.range (lk4 E.ι) := E.llZ z
private lemma llQ (z : H0 D) :
    ∃ a : LinearMap.ker (d1 A), ∃ b : C0 B, lkV E.π b = z.1 ∧ lkZ E.ι a.1 = d0 B b := by
  obtain ⟨b, hb⟩ := lkW E z.1
  have hπd : lkZ E.π (d0 B b) = 0 := by rw [lk0, hb, LinearMap.mem_ker.mp z.2]
  obtain ⟨a, ha⟩ := (lkX E _).mp hπd
  have hda : d1 A a = 0 := lk3 E (by rw [map_zero, lk5, ha, llN])
  exact ⟨⟨a, hda⟩, b, hb, ha⟩
private lemma llR {z : H0 D} {a₁ a₂ : LinearMap.ker (d1 A)} {b₁ b₂ : C0 B}
    (hb₁ : lkV E.π b₁ = z.1) (ha₁ : lkZ E.ι a₁.1 = d0 B b₁)
    (hb₂ : lkV E.π b₂ = z.1) (ha₂ : lkZ E.ι a₂.1 = d0 B b₂) :
    Submodule.Quotient.mk (p := B1 A) a₁ = Submodule.Quotient.mk (p := B1 A) a₂ := by
  rw [Submodule.Quotient.eq]
  have hdiff : lkV E.π (b₁ - b₂) = 0 := by rw [map_sub, hb₁, hb₂, sub_self]
  obtain ⟨c, hc⟩ := (lkT E _).mp hdiff
  refine ⟨c, lkY E ?_⟩
  change lkZ E.ι (d0 A c) = lkZ E.ι (a₁.1 - a₂.1)
  rw [lk0, hc, map_sub, map_sub, ha₁, ha₂]
def llO : H0 D →ₗ[C] H1 A where
  toFun z := Submodule.Quotient.mk (p := B1 A) (llQ E z).choose
  map_add' z₁ z₂ := by
    obtain ⟨b₁, hb₁, ha₁⟩ := (llQ E z₁).choose_spec
    obtain ⟨b₂, hb₂, ha₂⟩ := (llQ E z₂).choose_spec
    obtain ⟨b₁₂, hb₁₂, ha₁₂⟩ := (llQ E (z₁ + z₂)).choose_spec
    rw [← Submodule.Quotient.mk_add]
    exact llR E (b₂ := b₁ + b₂) hb₁₂ ha₁₂ (by rw [map_add, hb₁, hb₂]; rfl) (by
      change lkZ E.ι ((llQ E z₁).choose.1 + (llQ E z₂).choose.1) = _
      rw [map_add, map_add, ha₁, ha₂])
  map_smul' c z := by
    obtain ⟨b, hb, ha⟩ := (llQ E z).choose_spec
    obtain ⟨bc, hbc, hac⟩ := (llQ E (c • z)).choose_spec
    dsimp only [RingHom.id_apply]
    rw [← Submodule.Quotient.mk_smul]
    exact llR E (b₂ := c • b) hbc hac (by rw [map_smul, hb]; rfl) (by
      change lkZ E.ι (c • (llQ E z).choose.1) = _
      rw [map_smul, map_smul, ha])
lemma llP {z : H0 D} {a : LinearMap.ker (d1 A)} {b : C0 B}
    (hb : lkV E.π b = z.1) (ha : lkZ E.ι a.1 = d0 B b) :
    llO E z = Submodule.Quotient.mk (p := B1 A) a := by
  obtain ⟨b₀, hb₀, ha₀⟩ := (llQ E z).choose_spec
  exact llR E hb₀ ha₀ hb ha
private lemma llV (z : LinearMap.ker (d1 D)) :
    ∃ a : C2 A, ∃ b : C1 B, lkZ E.π b = z.1 ∧ lk4 E.ι a = d1 B b := by
  obtain ⟨b, hb⟩ := lk1 E z.1
  have hπd : lk4 E.π (d1 B b) = 0 := by rw [lk5, hb, LinearMap.mem_ker.mp z.2]
  obtain ⟨a, ha⟩ := (lk2 E _).mp hπd
  exact ⟨a, b, hb, ha⟩
private lemma llW {z₁ z₂ : LinearMap.ker (d1 D)} (hz : z₁ - z₂ ∈ B1 D)
    {a₁ a₂ : C2 A} {b₁ b₂ : C1 B}
    (hb₁ : lkZ E.π b₁ = z₁.1) (ha₁ : lk4 E.ι a₁ = d1 B b₁)
    (hb₂ : lkZ E.π b₂ = z₂.1) (ha₂ : lk4 E.ι a₂ = d1 B b₂) :
    Submodule.Quotient.mk (p := LinearMap.range (d1 A)) a₁ =
      Submodule.Quotient.mk (p := LinearMap.range (d1 A)) a₂ := by
  rw [Submodule.Quotient.eq]
  obtain ⟨wD, hwD⟩ := hz
  obtain ⟨wB, hwB⟩ := lkW E wD
  have hdiff : lkZ E.π (b₁ - b₂ - d0 B wB) = 0 := by
    rw [map_sub, map_sub, hb₁, hb₂, lk0, hwB]
    change z₁.1 - z₂.1 - d0 D wD = 0
    rw [hwD]; exact sub_self _
  obtain ⟨c, hc⟩ := (lkX E _).mp hdiff
  refine ⟨c, lk3 E ?_⟩
  rw [lk5, hc, map_sub, map_sub, llN, sub_zero, map_sub, ha₁, ha₂]
private def llU : LinearMap.ker (d1 D) →ₗ[C] H2 A where
  toFun z := Submodule.Quotient.mk (p := LinearMap.range (d1 A)) (llV E z).choose
  map_add' z₁ z₂ := by
    obtain ⟨b₁, hb₁, ha₁⟩ := (llV E z₁).choose_spec
    obtain ⟨b₂, hb₂, ha₂⟩ := (llV E z₂).choose_spec
    obtain ⟨b₁₂, hb₁₂, ha₁₂⟩ := (llV E (z₁ + z₂)).choose_spec
    rw [← Submodule.Quotient.mk_add]
    exact llW E (b₂ := b₁ + b₂) (by rw [sub_self]; exact (B1 D).zero_mem) hb₁₂ ha₁₂
      (by rw [map_add, hb₁, hb₂]; rfl) (by rw [map_add, map_add, ha₁, ha₂])
  map_smul' c z := by
    obtain ⟨b, hb, ha⟩ := (llV E z).choose_spec
    obtain ⟨bc, hbc, hac⟩ := (llV E (c • z)).choose_spec
    dsimp only [RingHom.id_apply]
    rw [← Submodule.Quotient.mk_smul]
    exact llW E (b₂ := c • b) (by rw [sub_self]; exact (B1 D).zero_mem) hbc hac
      (by rw [map_smul, hb]; rfl) (by rw [map_smul, map_smul, ha])
def llS : H1 D →ₗ[C] H2 A :=
  Submodule.liftQ (B1 D) (llU E) (by
    intro z hz
    obtain ⟨b, hb, ha⟩ := (llV E z).choose_spec
    have h0 := llW E (z₁ := z) (z₂ := 0) (a₂ := 0) (b₂ := 0)
      (by simpa using hz) hb ha (map_zero _) (by simp)
    exact (LinearMap.mem_ker (f := llU E)).mpr (by simpa [llU] using h0))
lemma llT {z : LinearMap.ker (d1 D)} {a : C2 A} {b : C1 B}
    (hb : lkZ E.π b = z.1) (ha : lk4 E.ι a = d1 B b) :
    llS E (Submodule.Quotient.mk z) = Submodule.Quotient.mk a := by
  change Submodule.Quotient.mk (llV E z).choose = Submodule.Quotient.mk a
  obtain ⟨b₀, hb₀, ha₀⟩ := (llV E z).choose_spec
  exact llW E (by rw [sub_self]; exact (B1 D).zero_mem) hb₀ ha₀ hb ha
lemma H0_ι_inj : Function.Injective (lk7 E.ι) := fun _x _y h =>
  Subtype.ext (lkU E (congr_arg Subtype.val h))
lemma ll4 : LinearMap.ker (lk7 E.π) = LinearMap.range (lk7 E.ι) := by
  ext x; simp only [LinearMap.mem_ker, LinearMap.mem_range]
  constructor
  · intro h
    obtain ⟨a, ha⟩ := (lkT E x.1).mp (congr_arg Subtype.val h)
    have ha0 : d0 A a = 0 := lkY E (by rw [map_zero, lk0, ha, LinearMap.mem_ker.mp x.2])
    exact ⟨⟨a, ha0⟩, Subtype.ext ha⟩
  · rintro ⟨a, rfl⟩
    exact Subtype.ext ((lkT E _).mpr ⟨a.1, rfl⟩)
lemma ll5 : LinearMap.ker (llO E) = LinearMap.range (lk7 E.π) := by
  ext z; simp only [LinearMap.mem_ker, LinearMap.mem_range]
  constructor
  · intro h
    obtain ⟨b, hb, ha⟩ := (llQ E z).choose_spec
    have hmem : (llQ E z).choose ∈ B1 A := (Submodule.Quotient.mk_eq_zero (B1 A)).mp h
    obtain ⟨a0, ha0⟩ := hmem
    refine ⟨⟨b - lkV E.ι a0, ?_⟩, Subtype.ext ?_⟩
    · rw [LinearMap.mem_ker, map_sub, ← lk0, ← ha]
      have ha0' : d0 A a0 = (llQ E z).choose.1 := ha0
      rw [ha0', sub_self]
    · change lkV E.π (b - lkV E.ι a0) = z.1
      rw [map_sub, hb, (lkT E _).mpr ⟨a0, rfl⟩, sub_zero]
  · rintro ⟨b, rfl⟩
    rw [llP E (a := 0) (b := b.1) rfl (by rw [ZeroMemClass.coe_zero, map_zero, LinearMap.mem_ker.mp b.2])]
    rfl
lemma ll6 : LinearMap.ker (lk8 E.ι) = LinearMap.range (llO E) := by
  ext q; obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  simp only [LinearMap.mem_ker, LinearMap.mem_range]
  constructor
  · intro h
    have hmem : llq E.ι a ∈ B1 B := (Submodule.Quotient.mk_eq_zero (B1 B)).mp h
    obtain ⟨b, hb⟩ := hmem
    have hdz : d0 D (lkV E.π b) = 0 := by
      rw [← lk0, hb]
      exact (lkX E _).mpr ⟨a.1, rfl⟩
    exact ⟨⟨lkV E.π b, hdz⟩, llP E rfl hb.symm⟩
  · rintro ⟨z, hz⟩
    obtain ⟨b, hb, ha⟩ := (llQ E z).choose_spec
    rw [← hz]
    change Submodule.Quotient.mk (llq E.ι (llQ E z).choose) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    exact ⟨b, ha.symm⟩
lemma ll7 : LinearMap.ker (lk8 E.π) = LinearMap.range (lk8 E.ι) := by
  ext q; obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  simp only [LinearMap.mem_ker, LinearMap.mem_range]
  constructor
  · intro h
    have hmem : llq E.π b ∈ B1 D := (Submodule.Quotient.mk_eq_zero (B1 D)).mp h
    obtain ⟨wD, hwD⟩ := hmem
    obtain ⟨wB, hwB⟩ := lkW E wD
    have hπ0 : lkZ E.π (b.1 - d0 B wB) = 0 := by
      rw [map_sub, lk0, hwB, hwD]; exact sub_self _
    obtain ⟨a, ha⟩ := (lkX E _).mp hπ0
    have hda : d1 A a = 0 := lk3 E (by rw [map_zero, lk5, ha, map_sub, LinearMap.mem_ker.mp b.2, llN, sub_self])
    refine ⟨Submodule.Quotient.mk ⟨a, hda⟩, ?_⟩
    change Submodule.Quotient.mk (llq E.ι ⟨a, hda⟩) = Submodule.Quotient.mk b
    rw [Submodule.Quotient.eq]
    refine ⟨-wB, ?_⟩
    change d0 B (-wB) = lkZ E.ι a - b.1
    rw [ha, map_neg]; abel
  · rintro ⟨qA, hqA⟩
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ qA
    rw [← hqA]
    change Submodule.Quotient.mk (llq E.π (llq E.ι a)) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    exact ⟨0, by rw [map_zero]; exact ((lkX E _).mpr ⟨a.1, rfl⟩).symm⟩
lemma ll8 : LinearMap.ker (llS E) = LinearMap.range (lk8 E.π) := by
  ext q; obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  simp only [LinearMap.mem_ker, LinearMap.mem_range]
  constructor
  · intro h
    obtain ⟨b, hb, ha⟩ := (llV E z).choose_spec
    have hmem : (llV E z).choose ∈ LinearMap.range (d1 A) :=
      (Submodule.Quotient.mk_eq_zero _).mp h
    obtain ⟨a1, ha1⟩ := hmem
    have hdb : d1 B (b - lkZ E.ι a1) = 0 := by
      rw [map_sub, ← lk5, ha1, ha, sub_self]
    refine ⟨Submodule.Quotient.mk ⟨b - lkZ E.ι a1, hdb⟩, ?_⟩
    change Submodule.Quotient.mk (llq E.π ⟨b - lkZ E.ι a1, hdb⟩) = Submodule.Quotient.mk z
    congr 1; apply Subtype.ext
    change lkZ E.π (b - lkZ E.ι a1) = z.1
    rw [map_sub, hb, (lkX E _).mpr ⟨a1, rfl⟩, sub_zero]
  · rintro ⟨qB, hqB⟩
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ qB
    rw [← hqB]
    change llS E (Submodule.Quotient.mk (llq E.π b)) = 0
    rw [llT E (a := 0) (b := b.1) rfl (by rw [map_zero, LinearMap.mem_ker.mp b.2])]
    rfl
lemma ll9 : LinearMap.ker (lk9 E.ι) = LinearMap.range (llS E) := by
  ext q; obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  simp only [LinearMap.mem_ker, LinearMap.mem_range]
  constructor
  · intro h
    have hmem : lk4 E.ι a ∈ LinearMap.range (d1 B) := (Submodule.Quotient.mk_eq_zero _).mp h
    obtain ⟨b, hb⟩ := hmem
    have hdz : d1 D (lkZ E.π b) = 0 := by rw [← lk5, hb]; exact (lk2 E _).mpr ⟨a, rfl⟩
    exact ⟨Submodule.Quotient.mk ⟨lkZ E.π b, hdz⟩, llT E rfl hb.symm⟩
  · rintro ⟨qD, hqD⟩
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ qD
    obtain ⟨b, hb, ha⟩ := (llV E z).choose_spec
    rw [← hqD]
    change Submodule.Quotient.mk (lk4 E.ι (llV E z).choose) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    exact ⟨b, ha.symm⟩
lemma lma : LinearMap.ker (lk9 E.π) = LinearMap.range (lk9 E.ι) := by
  ext q; obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  simp only [LinearMap.mem_ker, LinearMap.mem_range]
  constructor
  · intro h
    have hmem : lk4 E.π b ∈ LinearMap.range (d1 D) := (Submodule.Quotient.mk_eq_zero _).mp h
    obtain ⟨wD, hwD⟩ := hmem
    obtain ⟨wB, hwB⟩ := lk1 E wD
    have hπ0 : lk4 E.π (b - d1 B wB) = 0 := by rw [map_sub, lk5, hwB, hwD, sub_self]
    obtain ⟨a, ha⟩ := (lk2 E _).mp hπ0
    refine ⟨Submodule.Quotient.mk a, ?_⟩
    change Submodule.Quotient.mk (lk4 E.ι a) = Submodule.Quotient.mk b
    rw [Submodule.Quotient.eq]
    exact ⟨-wB, by rw [ha, map_neg]; abel⟩
  · rintro ⟨qA, hqA⟩
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ qA
    rw [← hqA]
    change Submodule.Quotient.mk (lk4 E.π (lk4 E.ι a)) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    exact ⟨0, by rw [map_zero]; exact ((lk2 E _).mpr ⟨a, rfl⟩).symm⟩
lemma H2_π_surj : Function.Surjective (lk9 E.π) := by
  intro q; obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  obtain ⟨b, rfl⟩ := lk6 E z
  exact ⟨Submodule.Quotient.mk b, rfl⟩
lemma lmq {U V W : Type*} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [Module C U] [Module C V] [Module C W] [FiniteDimensional C U] [FiniteDimensional C W]
    (f : U →ₗ[C] V) (g : V →ₗ[C] W) (hex : LinearMap.ker g = LinearMap.range f) :
    FiniteDimensional C V := by
  have hsurj : Function.Surjective f.rangeRestrict := fun ⟨_, x, hx⟩ => ⟨x, Subtype.ext hx⟩
  have : FiniteDimensional C (LinearMap.ker g) := by
    rw [hex]; exact Module.Finite.of_surjective f.rangeRestrict hsurj
  have : FiniteDimensional C (V ⧸ LinearMap.ker g) :=
    FiniteDimensional.of_injective (Submodule.liftQ (LinearMap.ker g) g le_rfl)
      (LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot (LinearMap.ker g) g le_rfl le_rfl))
  exact Module.Finite.of_submodule_quotient (LinearMap.ker g)
def chi (F : llo C) : ℤ :=
  (Module.finrank C (H0 F) : ℤ) - (Module.finrank C (H1 F) : ℤ) + (Module.finrank C (H2 F) : ℤ)
private lemma lnG {U V : Type*} [AddCommGroup U] [AddCommGroup V]
    [Module C U] [Module C V] [FiniteDimensional C U] (f : U →ₗ[C] V) :
    (Module.finrank C (LinearMap.range f) : ℤ) + (Module.finrank C (LinearMap.ker f) : ℤ) =
      (Module.finrank C U : ℤ) := by
  exact_mod_cast LinearMap.finrank_range_add_finrank_ker f
theorem llw (E : SES A B D)
    [FiniteDimensional C (H0 A)] [FiniteDimensional C (H1 A)] [FiniteDimensional C (H2 A)]
    [FiniteDimensional C (H0 B)] [FiniteDimensional C (H1 B)] [FiniteDimensional C (H2 B)]
    [FiniteDimensional C (H0 D)] [FiniteDimensional C (H1 D)] [FiniteDimensional C (H2 D)] :
    chi B = chi A + chi D := by
  have h1 := lnG (lk7 E.ι)
  have h2 := lnG (lk7 E.π)
  have h3 := lnG (llO E)
  have h4 := lnG (lk8 E.ι)
  have h5 := lnG (lk8 E.π)
  have h6 := lnG (llS E)
  have h7 := lnG (lk9 E.ι)
  have h8 := lnG (lk9 E.π)
  have hk1 : Module.finrank C (LinearMap.ker (lk7 E.ι)) = 0 := by
    rw [LinearMap.ker_eq_bot.mpr (H0_ι_inj E)]; exact finrank_bot C _
  have hr8 : Module.finrank C (LinearMap.range (lk9 E.π)) = Module.finrank C (H2 D) := by
    rw [LinearMap.range_eq_top.mpr (H2_π_surj E)]; exact finrank_top C _
  rw [hk1, Nat.cast_zero, add_zero] at h1
  rw [ll4 E] at h2
  rw [ll5 E] at h3
  rw [ll6 E] at h4
  rw [ll7 E] at h5
  rw [ll8 E] at h6
  rw [ll9 E] at h7
  rw [lma E, hr8] at h8
  unfold chi
  omega
end LongExact
end llo
end CechComplex
section SerreFiniteness
variable {C : Type*} [Field C]
def llJ {C : Type*} [Field C] (A : Subalgebra C (llb C)) (P Q : ℤ × ℤ → Prop)
    (hA : ∀ a ∈ A, ∀ p ∈ a.coeff.support, P p)
    (hact : ∀ p q, P p → Q q → Q (p + q)) :
    Submodule A (llb C) where
  carrier := {f : llb C | ∀ p ∈ f.coeff.support, Q p}
  add_mem' := fun hf hg p hp => (Finset.mem_union.mp (Finsupp.support_add hp)).elim (hf p) (hg p)
  zero_mem' := fun p hp => by simp at hp
  smul_mem' := fun a f hf p hp => by
    have hmem := AddMonoidAlgebra.support_coeff_mul_subset a.1 f hp
    rw [Finset.mem_add] at hmem
    obtain ⟨x, hx, y, hy, rfl⟩ := hmem
    exact hact x y (hA a.1 a.2 x hx) (hf y hy)
private abbrev lld (C : Type*) [Field C] : Submodule (A0 C) (llb C) :=
  llJ (A0 C) (fun p => 0 ≤ p.1 ∧ 0 ≤ p.2) (fun p => 0 ≤ p.1 ∧ 0 ≤ p.2)
    (fun _ ha => ha) (fun _ _ hp hq => ⟨add_nonneg hp.1 hq.1, add_nonneg hp.2 hq.2⟩)
private abbrev llg (C : Type*) [Field C] (m : ℤ) : Submodule (A1 C) (llb C) :=
  llJ (A1 C) (fun p => p.1 + p.2 ≤ 0 ∧ 0 ≤ p.2) (fun p => p.1 + p.2 ≤ m ∧ 0 ≤ p.2)
    (fun _ ha => ha) (fun _ _ hp hq => ⟨by dsimp; omega, add_nonneg hp.2 hq.2⟩)
private abbrev lli (C : Type*) [Field C] (m : ℤ) : Submodule (A2 C) (llb C) :=
  llJ (A2 C) (fun p => p.1 + p.2 ≤ 0 ∧ 0 ≤ p.1) (fun p => p.1 + p.2 ≤ m ∧ 0 ≤ p.1)
    (fun _ ha => ha) (fun _ _ hp hq => ⟨by dsimp; omega, add_nonneg hp.2 hq.2⟩)
private abbrev lle (C : Type*) [Field C] : Submodule (A01 C) (llb C) :=
  llJ (A01 C) (fun p => 0 ≤ p.2) (fun p => 0 ≤ p.2)
    (fun _ ha => ha) (fun _ _ => add_nonneg)
private abbrev llf (C : Type*) [Field C] : Submodule (A02 C) (llb C) :=
  llJ (A02 C) (fun p => 0 ≤ p.1) (fun p => 0 ≤ p.1)
    (fun _ ha => ha) (fun _ _ => add_nonneg)
private abbrev llh (C : Type*) [Field C] (m : ℤ) : Submodule (A12 C) (llb C) :=
  llJ (A12 C) (fun p => p.1 + p.2 ≤ 0) (fun p => p.1 + p.2 ≤ m)
    (fun _ ha => ha) (fun _ _ hp hq => by dsimp; omega)
private lemma llL {R S : Subalgebra C (llb C)} (hRS : R ≤ S)
    {M : Submodule R (llb C)} {N : Submodule S (llb C)} (hMN : ∀ x : M, x.1 ∈ N)
    (a b : ℤ) (hs : mon C a b ∈ R)
    (hsurj : ∀ y : N, ∃ n : ℕ, mon C ((n : ℤ) * a) ((n : ℤ) * b) * y.1 ∈ M) :
    lla (Subalgebra.inclusion hRS).toRingHom ⟨mon C a b, hs⟩
      (fun x : M => (⟨x.1, hMN x⟩ : N)) := by
  refine ⟨fun _ _ => rfl, fun y => ?_, fun x hx => ⟨0, by
    rw [pow_zero, one_smul]; exact Subtype.ext (congr_arg (Subtype.val : N → llb C) hx)⟩⟩
  obtain ⟨n, hn⟩ := hsurj y
  refine ⟨n, ⟨mon C ((n : ℤ) * a) ((n : ℤ) * b) * y.1, hn⟩, Subtype.ext ?_⟩
  change mon C ((n : ℤ) * a) ((n : ℤ) * b) * y.1 = (mon C a b) ^ n * y.1
  rw [lnt]
private lemma llM {R : Subalgebra C (llb C)}
    {M : Submodule R (llb C)}
    (a b : ℤ) (hs : mon C a b ∈ R)
    (hsurj : ∀ y : llb C, ∃ n : ℕ, mon C ((n : ℤ) * a) ((n : ℤ) * b) * y ∈ M) :
    lla R.val.toRingHom ⟨mon C a b, hs⟩ (fun x : M => x.1) := by
  refine ⟨fun _ _ => rfl, fun y => ?_, fun x hx => ⟨0, by rw [pow_zero, one_smul]; exact Subtype.ext hx⟩⟩
  obtain ⟨n, hn⟩ := hsurj y
  refine ⟨n, ⟨mon C ((n : ℤ) * a) ((n : ℤ) * b) * y, hn⟩, ?_⟩
  change mon C ((n : ℤ) * a) ((n : ℤ) * b) * y = (mon C a b) ^ n * y
  rw [lnt]
private lemma llk (C : Type*) [Field C] : Module.Finite (A0 C) (lld C) := by
  refine Module.Finite.of_surjective (LinearMap.toSpanSingleton (A0 C) (lld C)
    ⟨mon C 0 0, fun p hp => by
      have := Finset.mem_singleton.mp (Finsupp.support_single_subset hp); rw [this]; exact ⟨le_rfl, le_rfl⟩⟩) ?_
  intro x; exact ⟨⟨x.1, x.2⟩, Subtype.ext (by change x.1 * 1 = x.1; exact mul_one x.1)⟩
private lemma lll (C : Type*) [Field C] (m : ℤ) : Module.Finite (A1 C) (llg C m) := by
  refine Module.Finite.of_surjective (LinearMap.toSpanSingleton (A1 C) (llg C m)
    ⟨mon C m 0, fun p hp => by
      have := Finset.mem_singleton.mp (Finsupp.support_single_subset hp); rw [this]; exact ⟨by omega, le_rfl⟩⟩) ?_
  intro x
  have hmem : mon C (-m) 0 * x.1 ∈ A1 C := by
    intro p hp
    have h1 := Finsupp.mem_support_iff.mp hp
    rw [lnv] at h1
    have h2 := x.2 (p.1 - (-m), p.2 - 0) (Finsupp.mem_support_iff.mpr h1)
    dsimp at h2; exact ⟨by omega, by omega⟩
  exact ⟨⟨mon C (-m) 0 * x.1, hmem⟩, Subtype.ext (by
    change (mon C (-m) 0 * x.1) * mon C m 0 = x.1
    rw [mul_comm (mon C (-m) 0), mul_assoc, lnr]; simp [lnu])⟩
private lemma llm (C : Type*) [Field C] (m : ℤ) : Module.Finite (A2 C) (lli C m) := by
  refine Module.Finite.of_surjective (LinearMap.toSpanSingleton (A2 C) (lli C m)
    ⟨mon C 0 m, fun p hp => by
      have := Finset.mem_singleton.mp (Finsupp.support_single_subset hp); rw [this]; exact ⟨by omega, le_rfl⟩⟩) ?_
  intro x
  have hmem : mon C 0 (-m) * x.1 ∈ A2 C := by
    intro p hp
    have h1 := Finsupp.mem_support_iff.mp hp
    rw [lnv] at h1
    have h2 := x.2 (p.1 - 0, p.2 - (-m)) (Finsupp.mem_support_iff.mpr h1)
    dsimp at h2; exact ⟨by omega, by omega⟩
  exact ⟨⟨mon C 0 (-m) * x.1, hmem⟩, Subtype.ext (by
    change (mon C 0 (-m) * x.1) * mon C 0 m = x.1
    rw [mul_comm (mon C 0 (-m)), mul_assoc, lnr]; simp [lnu])⟩
def llj (C : Type*) [Field C] (m : ℤ) : llo C where
  M0 := lld C
  M1 := llg C m
  M2 := lli C m
  M01 := lle C
  M02 := llf C
  M12 := llh C m
  llc := llb C
  lmd := llk C
  lme := lll C m
  lmf := llm C m
  lnz :=   { toFun := fun x => ⟨x.1, fun p hp => (x.2 p hp).2⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  lnC :=   { toFun := fun x => ⟨x.1, fun p hp => (x.2 p hp).2⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  lnA :=   { toFun := fun x => ⟨x.1, fun p hp => (x.2 p hp).1⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  lnE :=   { toFun := fun x => ⟨x.1, fun p hp => (x.2 p hp).2⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  lnD :=   { toFun := fun x => ⟨x.1, fun p hp => (x.2 p hp).1⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  lnF :=   { toFun := fun x => ⟨x.1, fun p hp => (x.2 p hp).1⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  lnx :=     { toFun := fun x => x.1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  lny :=     { toFun := fun x => x.1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  lnB :=     { toFun := fun x => x.1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  lmZ := llL lkL (fun x p hp => (x.2 p hp).2) 1 0 (uA0 (C := C)).2 (fun y => by
    let n : ℕ := y.1.coeff.support.sup fun p => (-p.1).toNat
    refine ⟨n, fun p hp => ?_⟩
    have h1 := Finsupp.mem_support_iff.mp hp; rw [lnv] at h1
    have hmem := Finsupp.mem_support_iff.mpr h1
    have hle : (-(p.1 - (n : ℤ) * 1)).toNat ≤ n := Finset.le_sup (f := fun q : ℤ × ℤ => (-q.1).toNat) hmem
    have hy2 := y.2 _ hmem; dsimp at hy2 ⊢; exact ⟨by omega, by omega⟩)
  lm2 := llL lkO (fun x p hp => (x.2 p hp).2) (-1) 0 (ln2 (C := C)).2 (fun y => by
    let n : ℕ := y.1.coeff.support.sup fun p => (p.1 + p.2 - m).toNat
    refine ⟨n, fun p hp => ?_⟩
    have h1 := Finsupp.mem_support_iff.mp hp; rw [lnv] at h1
    have hmem := Finsupp.mem_support_iff.mpr h1
    have hle : ((p.1 - (n : ℤ) * (-1)) + (p.2 - (n : ℤ) * 0) - m).toNat ≤ n :=
      Finset.le_sup (f := fun q : ℤ × ℤ => (q.1 + q.2 - m).toNat) hmem
    have hy2 := y.2 _ hmem; dsimp at hy2 ⊢; exact ⟨by omega, by omega⟩)
  lm0 := llL lkM (fun x p hp => (x.2 p hp).1) 0 1 (vA0 (C := C)).2 (fun y => by
    let n : ℕ := y.1.coeff.support.sup fun p => (-p.2).toNat
    refine ⟨n, fun p hp => ?_⟩
    have h1 := Finsupp.mem_support_iff.mp hp; rw [lnv] at h1
    have hmem := Finsupp.mem_support_iff.mpr h1
    have hle : (-(p.2 - (n : ℤ) * 1)).toNat ≤ n := Finset.le_sup (f := fun q : ℤ × ℤ => (-q.2).toNat) hmem
    have hy2 := y.2 _ hmem; dsimp at hy2 ⊢; exact ⟨by omega, by omega⟩)
  lm4 := llL lkR (fun x p hp => (x.2 p hp).2) 0 (-1) (ln8 (C := C)).2 (fun y => by
    let n : ℕ := y.1.coeff.support.sup fun p => (p.1 + p.2 - m).toNat
    refine ⟨n, fun p hp => ?_⟩
    have h1 := Finsupp.mem_support_iff.mp hp; rw [lnv] at h1
    have hmem := Finsupp.mem_support_iff.mpr h1
    have hle : ((p.1 - (n : ℤ) * 0) + (p.2 - (n : ℤ) * (-1)) - m).toNat ≤ n :=
      Finset.le_sup (f := fun q : ℤ × ℤ => (q.1 + q.2 - m).toNat) hmem
    have hy2 := y.2 _ hmem; dsimp at hy2 ⊢; exact ⟨by omega, by omega⟩)
  lm3 := llL lkP (fun x p hp => (x.2 p hp).1) (-1) 1 (lob (C := C)).2 (fun y => by
    let n : ℕ := y.1.coeff.support.sup fun p => (-p.2).toNat
    refine ⟨n, fun p hp => ?_⟩
    have h1 := Finsupp.mem_support_iff.mp hp; rw [lnv] at h1
    have hmem := Finsupp.mem_support_iff.mpr h1
    have hle : (-(p.2 - (n : ℤ) * 1)).toNat ≤ n := Finset.le_sup (f := fun q : ℤ × ℤ => (-q.2).toNat) hmem
    have hy2 := y.2 _ hmem; dsimp at hy2 ⊢; exact ⟨by omega, by omega⟩)
  lm5 := llL lkS (fun x p hp => (x.2 p hp).1) 1 (-1) (ln6 (C := C)).2 (fun y => by
    let n : ℕ := y.1.coeff.support.sup fun p => (-p.1).toNat
    refine ⟨n, fun p hp => ?_⟩
    have h1 := Finsupp.mem_support_iff.mp hp; rw [lnv] at h1
    have hmem := Finsupp.mem_support_iff.mpr h1
    have hle : (-(p.1 - (n : ℤ) * 1)).toNat ≤ n := Finset.le_sup (f := fun q : ℤ × ℤ => (-q.1).toNat) hmem
    have hy2 := y.2 _ hmem; dsimp at hy2 ⊢; exact ⟨by omega, by omega⟩)
  lmX := llM 0 1 (ln7 (C := C)).2 (fun y => by
    let n : ℕ := y.coeff.support.sup fun p => (-p.2).toNat
    refine ⟨n, fun p hp => ?_⟩
    have h1 := Finsupp.mem_support_iff.mp hp; rw [lnv] at h1
    have hmem := Finsupp.mem_support_iff.mpr h1
    have hle : (-(p.2 - (n : ℤ) * 1)).toNat ≤ n := Finset.le_sup (f := fun q : ℤ × ℤ => (-q.2).toNat) hmem
    dsimp at hle ⊢; omega)
  lmY := llM 1 0 (ln1 (C := C)).2 (fun y => by
    let n : ℕ := y.coeff.support.sup fun p => (-p.1).toNat
    refine ⟨n, fun p hp => ?_⟩
    have h1 := Finsupp.mem_support_iff.mp hp; rw [lnv] at h1
    have hmem := Finsupp.mem_support_iff.mpr h1
    have hle : (-(p.1 - (n : ℤ) * 1)).toNat ≤ n := Finset.le_sup (f := fun q : ℤ × ℤ => (-q.1).toNat) hmem
    dsimp at hle ⊢; omega)
  lm1 := llM (-1) 0 (ln3 (C := C)).2 (fun y => by
    let n : ℕ := y.coeff.support.sup fun p => (p.1 + p.2 - m).toNat
    refine ⟨n, fun p hp => ?_⟩
    have h1 := Finsupp.mem_support_iff.mp hp; rw [lnv] at h1
    have hmem := Finsupp.mem_support_iff.mpr h1
    have hle : ((p.1 - (n : ℤ) * (-1)) + (p.2 - (n : ℤ) * 0) - m).toNat ≤ n :=
      Finset.le_sup (f := fun q : ℤ × ℤ => (q.1 + q.2 - m).toNat) hmem
    dsimp at hle ⊢; omega)
  llx := fun _ => rfl
  llC := fun _ => rfl
  llG := fun _ => rfl
theorem lmi (m : ℤ) : FiniteDimensional C (llo.H0 (llj C m)) := by
  let S : Finset (ℤ × ℤ) :=
    (Finset.Icc 0 m) ×ˢ (Finset.Icc 0 m)
  let ev : llo.H0 (llj C m) →ₗ[C] (S → C) :=
    { toFun := fun x p => x.1.1.1.coeff p.1
      map_add' := fun x y => funext fun p => by change (x.1.1.1 + y.1.1.1).coeff p.1 = _; simp
      map_smul' := fun c x => funext fun p => by change (c • x.1.1.1).coeff p.1 = _; simp }
  refine FiniteDimensional.of_injective ev fun x y hxy => ?_
  have heq0 : x.1.1.1 = y.1.1.1 := by
    apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro p
    have hx_ker := LinearMap.mem_ker.mp x.2
    have hy_ker := LinearMap.mem_ker.mp y.2
    have hx01 : x.1.2.1.1 = x.1.1.1 := sub_eq_zero.mp (congr_arg (fun q => q.1.1) hx_ker)
    have hy01 : y.1.2.1.1 = y.1.1.1 := sub_eq_zero.mp (congr_arg (fun q => q.1.1) hy_ker)
    by_cases hp : p ∈ S
    · exact congr_fun hxy ⟨p, hp⟩
    · have hx0 : x.1.1.1.coeff p = 0 := by
        by_contra hne
        have hmem := Finsupp.mem_support_iff.mpr hne
        have h0 := x.1.1.2 p hmem
        have h1 := x.1.2.1.2 p (by rwa [hx01])
        exact hp (Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨h0.1, by omega⟩, Finset.mem_Icc.mpr ⟨h0.2, by omega⟩⟩)
      have hy0 : y.1.1.1.coeff p = 0 := by
        by_contra hne
        have hmem := Finsupp.mem_support_iff.mpr hne
        have h0 := y.1.1.2 p hmem
        have h1 := y.1.2.1.2 p (by rwa [hy01])
        exact hp (Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨h0.1, by omega⟩, Finset.mem_Icc.mpr ⟨h0.2, by omega⟩⟩)
      rw [hx0, hy0]
  have hx_ker := LinearMap.mem_ker.mp x.2
  have hy_ker := LinearMap.mem_ker.mp y.2
  have hx01 : x.1.2.1.1 = x.1.1.1 := sub_eq_zero.mp (congr_arg (fun q => q.1.1) hx_ker)
  have hx02 : x.1.2.2.1 = x.1.1.1 := sub_eq_zero.mp (congr_arg (fun q => q.2.1.1) hx_ker)
  have hy01 : y.1.2.1.1 = y.1.1.1 := sub_eq_zero.mp (congr_arg (fun q => q.1.1) hy_ker)
  have hy02 : y.1.2.2.1 = y.1.1.1 := sub_eq_zero.mp (congr_arg (fun q => q.2.1.1) hy_ker)
  apply Subtype.ext
  ext : 1
  · exact Subtype.ext heq0
  · ext : 1
    · exact Subtype.ext (by rw [hx01, hy01, heq0])
    · exact Subtype.ext (by rw [hx02, hy02, heq0])
theorem lnJ (m : ℤ) : Subsingleton (llo.H1 (llj C m)) := by
  refine ⟨fun q₁ q₂ => ?_⟩
  suffices h0 : ∀ q : llo.H1 (llj C m), q = 0 by rw [h0 q₁, h0 q₂]
  intro q
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [Submodule.Quotient.mk_eq_zero]
  have hcoc : y.1.2.2.1 - y.1.2.1.1 + y.1.1.1 = 0 := LinearMap.mem_ker.mp y.2
  let g0 : (llj C m).M0 := ⟨-(lmS (fun p => 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ m < p.1 + p.2) y.1.1.1), fun p hp => by
    have h := Finsupp.mem_support_iff.mp hp
    rw [AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply, neg_ne_zero, lmT] at h
    split_ifs at h with hc
    · exact ⟨hc.1, hc.2.1⟩
    · exact absurd rfl h⟩
  let g1 : (llj C m).M1 := ⟨lmS (fun p => p.1 + p.2 ≤ m ∧ 0 ≤ p.2) y.1.1.1, fun p hp => by
    have h := Finsupp.mem_support_iff.mp hp
    rw [lmT] at h
    split_ifs at h with hc
    · exact hc
    · exact absurd rfl h⟩
  let g2 : (llj C m).M2 := ⟨lmS (fun p => p.1 + p.2 ≤ m ∧ 0 ≤ p.1) y.1.2.1.1, fun p hp => by
    have h := Finsupp.mem_support_iff.mp hp
    rw [lmT] at h
    split_ifs at h with hc
    · exact hc
    · exact absurd rfl h⟩
  have hcoc_p : ∀ p : ℤ × ℤ, y.1.2.2.1.coeff p - y.1.2.1.1.coeff p + y.1.1.1.coeff p = 0 := fun p => by
    have := congr_arg (fun f : llb C => f.coeff p) hcoc; simpa using this
  have h01_supp : ∀ p : ℤ × ℤ, ¬ (0 ≤ p.2) → y.1.1.1.coeff p = 0 := fun p h => by
    by_contra hne; exact h (y.1.1.2 p (Finsupp.mem_support_iff.mpr hne))
  have h02_supp : ∀ p : ℤ × ℤ, ¬ (0 ≤ p.1) → y.1.2.1.1.coeff p = 0 := fun p h => by
    by_contra hne; exact h (y.1.2.1.2 p (Finsupp.mem_support_iff.mpr hne))
  have h12_supp : ∀ p : ℤ × ℤ, ¬ (p.1 + p.2 ≤ m) → y.1.2.2.1.coeff p = 0 := fun p h => by
    by_contra hne; exact h (y.1.2.2.2 p (Finsupp.mem_support_iff.mpr hne))
  refine ⟨(g0, g1, g2), ?_⟩
  ext : 1
  · apply Subtype.ext; apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro p
    change g1.1.coeff p - g0.1.coeff p = y.1.1.1.coeff p
    have hc := hcoc_p p
    simp only [g0, g1, AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply, lmT]
    by_cases ha : 0 ≤ p.1 <;> by_cases hb : 0 ≤ p.2 <;> by_cases hcm : p.1 + p.2 ≤ m
    · simp only [ha, hb, hcm, and_self, ↓reduceIte, show ¬ (m < p.1 + p.2) by omega, and_false, neg_zero, sub_zero]
    · have hlt : m < p.1 + p.2 := by omega
      simp only [ha, hb, hcm, hlt, and_self, false_and, ↓reduceIte, sub_neg_eq_add, zero_add]
    · have h0 := h01_supp p hb
      simp [hb, h0]
    · have h0 := h01_supp p hb
      simp only [hb, and_false, false_and, ↓reduceIte, neg_zero, sub_zero, h0]
    · simp only [ha, hb, hcm, and_self, false_and, ↓reduceIte, neg_zero, sub_zero]
    · have h02 := h02_supp p ha
      have h12 := h12_supp p hcm
      have h01 : y.1.1.1.coeff p = 0 := by rw [h02, h12] at hc; simpa using hc
      simp only [ha, hcm, false_and, ↓reduceIte, neg_zero, sub_zero, h01]
    · have h0 := h01_supp p hb
      simp [hb, h0]
    · have h0 := h01_supp p hb
      simp only [hb, and_false, false_and, ↓reduceIte, neg_zero, sub_zero, h0]
  · ext : 1
    · apply Subtype.ext; apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro p
      change g2.1.coeff p - g0.1.coeff p = y.1.2.1.1.coeff p
      have hc := hcoc_p p
      simp only [g0, g2, AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply, lmT]
      by_cases ha : 0 ≤ p.1 <;> by_cases hb : 0 ≤ p.2 <;> by_cases hcm : p.1 + p.2 ≤ m
      · simp only [ha, hb, hcm, and_self, ↓reduceIte, show ¬ (m < p.1 + p.2) by omega, and_false, neg_zero, sub_zero]
      · have hlt : m < p.1 + p.2 := by omega
        have h12 := h12_supp p hcm
        have heq : y.1.1.1.coeff p = y.1.2.1.1.coeff p := by rw [h12, zero_sub, neg_add_eq_zero] at hc; exact hc.symm
        simp only [ha, hb, hcm, hlt, and_self, false_and, ↓reduceIte, sub_neg_eq_add, zero_add, heq]
      · simp only [ha, hb, hcm, and_self, false_and, and_false, ↓reduceIte, neg_zero, sub_zero]
      · have h01 := h01_supp p hb
        have h12 := h12_supp p hcm
        have h02 : y.1.2.1.1.coeff p = 0 := by rw [h01, h12] at hc; simpa using hc
        simp only [hb, hcm, false_and, and_false, ↓reduceIte, neg_zero, sub_zero, h02]
      · have h0 := h02_supp p ha
        simp only [ha, and_false, false_and, ↓reduceIte, neg_zero, sub_zero, h0]
      · have h0 := h02_supp p ha
        simp only [ha, and_false, false_and, ↓reduceIte, neg_zero, sub_zero, h0]
      · have h0 := h02_supp p ha
        simp only [ha, and_false, false_and, ↓reduceIte, neg_zero, sub_zero, h0]
      · have h0 := h02_supp p ha
        simp only [ha, and_false, false_and, ↓reduceIte, neg_zero, sub_zero, h0]
    · apply Subtype.ext; apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro p
      change g2.1.coeff p - g1.1.coeff p = y.1.2.2.1.coeff p
      have hc := hcoc_p p
      simp only [g1, g2, lmT]
      by_cases ha : 0 ≤ p.1 <;> by_cases hb : 0 ≤ p.2 <;> by_cases hcm : p.1 + p.2 ≤ m
      · have heq : y.1.2.1.1.coeff p - y.1.1.1.coeff p = y.1.2.2.1.coeff p := by
          have : y.1.2.2.1.coeff p = y.1.2.1.1.coeff p - y.1.1.1.coeff p :=
            eq_sub_of_add_eq (sub_eq_zero.mp (by rw [← hc]; ring))
          exact this.symm
        simp only [ha, hb, hcm, and_self, ↓reduceIte, heq]
      · have h12 := h12_supp p hcm
        simp only [hcm, false_and, ↓reduceIte, sub_zero, h12]
      · have h01 := h01_supp p hb
        have heq : y.1.2.1.1.coeff p = y.1.2.2.1.coeff p := by rw [h01, add_zero, sub_eq_zero] at hc; exact hc.symm
        simp only [ha, hb, hcm, and_self, and_false, ↓reduceIte, sub_zero, heq]
      · have h12 := h12_supp p hcm
        simp only [hcm, false_and, ↓reduceIte, sub_zero, h12]
      · have h02 := h02_supp p ha
        have heq : -y.1.1.1.coeff p = y.1.2.2.1.coeff p := by rw [h02, sub_zero] at hc; exact (eq_neg_of_add_eq_zero_left hc).symm
        simp only [ha, hb, hcm, and_self, and_false, ↓reduceIte, zero_sub, heq]
      · have h12 := h12_supp p hcm
        simp only [hcm, false_and, ↓reduceIte, sub_zero, h12]
      · have h01 := h01_supp p hb
        have h02 := h02_supp p ha
        have h12 : y.1.2.2.1.coeff p = 0 := by rw [h01, h02] at hc; simpa using hc
        simp only [ha, hb, and_false, ↓reduceIte, sub_zero, h12]
      · have h12 := h12_supp p hcm
        simp only [hcm, false_and, ↓reduceIte, sub_zero, h12]
theorem lmo (m : ℤ) : FiniteDimensional C (llo.H2 (llj C m)) := by
  let S : Finset (ℤ × ℤ) := (Finset.Icc (m + 2) (-1)) ×ˢ (Finset.Icc (m + 2) (-1))
  let ψ : (S → C) →ₗ[C] (llj C m).C2 :=
    { toFun := fun c => (∑ p : S, AddMonoidAlgebra.single p.1 (c p) : llb C)
      map_add' := fun c₁ c₂ => by
        change (∑ p : S, AddMonoidAlgebra.single p.1 ((c₁ + c₂) p) : llb C) =
          (∑ p : S, AddMonoidAlgebra.single p.1 (c₁ p)) + (∑ p : S, AddMonoidAlgebra.single p.1 (c₂ p))
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ => AddMonoidAlgebra.single_add _ _ _
      map_smul' := fun r c => by
        change (∑ p : S, AddMonoidAlgebra.single p.1 ((r • c) p) : llb C) =
          r • (∑ p : S, AddMonoidAlgebra.single p.1 (c p))
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun p _ => by rw [Pi.smul_apply, AddMonoidAlgebra.smul_single] }
  let φ : (S → C) →ₗ[C] llo.H2 (llj C m) :=
    (Submodule.mkQ (LinearMap.range (llo.d1 (llj C m)))).comp ψ
  refine Module.Finite.of_surjective φ fun q => ?_
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  let z' : llb C := z
  refine ⟨fun p => z'.coeff p.1, ?_⟩
  change Submodule.Quotient.mk (ψ fun p => z'.coeff p.1) = Submodule.Quotient.mk z
  rw [Submodule.Quotient.eq]
  let r : llb C := (∑ p : S, AddMonoidAlgebra.single p.1 (z'.coeff p.1)) - z'
  have hr_bad : ∀ p : ℤ × ℤ, p.1 < 0 → p.2 < 0 → m < p.1 + p.2 → r.coeff p = 0 := fun p h1 h2 h3 => by
    have hpS : p ∈ S := Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
      Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
    change (∑ q : S, AddMonoidAlgebra.single q.1 (z'.coeff q.1)).coeff p - z'.coeff p = 0
    have hsum : (∑ q : S, AddMonoidAlgebra.single q.1 (z'.coeff q.1)).coeff p =
        ∑ q : S, (AddMonoidAlgebra.single q.1 (z'.coeff q.1)).coeff p := by
      rw [AddMonoidAlgebra.coeff_sum]; exact map_sum (Finsupp.applyAddHom p) _ _
    rw [hsum, Finset.sum_eq_single (⟨p, hpS⟩ : S)
      (fun q _ hne => by
        change (Finsupp.single q.1 (z'.coeff q.1)) p = 0
        rw [Finsupp.single_apply]
        simp [show q.1 ≠ p from fun h => hne (Subtype.ext h)])
      (fun h => absurd (Finset.mem_univ _) h)]
    change (Finsupp.single p (z'.coeff p)) p - z'.coeff p = 0
    rw [Finsupp.single_eq_same, sub_self]
  let y01 : (llj C m).M01 := ⟨lmS (fun p => 0 ≤ p.2) r, fun p hp => by
    have h := Finsupp.mem_support_iff.mp hp; rw [lmT] at h
    split_ifs at h with hc; exact hc; exact absurd rfl h⟩
  let y02 : (llj C m).M02 := ⟨-(lmS (fun p => p.2 < 0 ∧ 0 ≤ p.1) r), fun p hp => by
    have h := Finsupp.mem_support_iff.mp hp
    rw [AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply, neg_ne_zero, lmT] at h
    split_ifs at h with hc; exact hc.2; exact absurd rfl h⟩
  let y12 : (llj C m).M12 := ⟨lmS (fun p => p.2 < 0 ∧ p.1 < 0 ∧ p.1 + p.2 ≤ m) r, fun p hp => by
    have h := Finsupp.mem_support_iff.mp hp; rw [lmT] at h
    split_ifs at h with hc; exact hc.2.2; exact absurd rfl h⟩
  refine ⟨(y01, y02, y12), ?_⟩
  change (y12.1 - y02.1 + y01.1 : llb C) = r
  apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro p
  change y12.1.coeff p - y02.1.coeff p + y01.1.coeff p = r.coeff p
  simp only [y01, y02, y12, AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply, lmT]
  by_cases h2 : 0 ≤ p.2
  · have h2' : ¬ (p.2 < 0) := by omega
    simp only [h2, h2', false_and, ↓reduceIte, neg_zero, sub_zero, zero_add]
  · have h2' : p.2 < 0 := by omega
    by_cases h1 : 0 ≤ p.1
    · have h1' : ¬ (p.1 < 0) := by omega
      simp only [h2, h2', h1, h1', and_self, false_and, and_false, ↓reduceIte, sub_neg_eq_add, zero_add, add_zero]
    · have h1' : p.1 < 0 := by omega
      by_cases h3 : p.1 + p.2 ≤ m
      · simp only [h2, h2', h1, h1', h3, and_self, and_false, ↓reduceIte, neg_zero, sub_zero, add_zero]
      · have h3' : m < p.1 + p.2 := by omega
        simp only [h2, h2', h1, h1', h3, and_false, ↓reduceIte, neg_zero, sub_zero, add_zero, hr_bad p h1' h2' h3']
private lemma lnw {R S : Type*} [CommRing R] [CommRing S]
    {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module S N]
    {i : R →+* S} {s : R} {f : M → N} (hf : lla i s f) (n : ℕ) :
    lla i s (fun (x : Fin n → M) j => f (x j)) := by
  classical
  refine ⟨fun a x => funext fun j => hf.map_smul a (x j), fun y => ?_, fun x hx => ?_⟩
  · choose k x' hx' using fun j => hf.surj (y j)
    let N := Finset.univ.sup k
    refine ⟨N, fun j => s ^ (N - k j) • x' j, funext fun j => ?_⟩
    change f (s ^ (N - k j) • x' j) = (i s) ^ N • y j
    have hle : k j ≤ N := Finset.le_sup (Finset.mem_univ j)
    rw [hf.map_smul, map_pow, hx' j, smul_smul, ← pow_add, Nat.sub_add_cancel hle]
  · choose k hk using fun j => hf.ker (x j) (congr_fun hx j)
    let N := Finset.univ.sup k
    refine ⟨N, funext fun j => ?_⟩
    change s ^ N • x j = 0
    have hle : k j ≤ N := Finset.le_sup (Finset.mem_univ j)
    rw [← Nat.sub_add_cancel hle, pow_add, mul_smul, hk j, smul_zero]
def lmg (C : Type*) [Field C] (n : ℕ) (m : ℤ) : llo C where
  M0 := Fin n → (llj C m).M0
  M1 := Fin n → (llj C m).M1
  M2 := Fin n → (llj C m).M2
  M01 := Fin n → (llj C m).M01
  M02 := Fin n → (llj C m).M02
  M12 := Fin n → (llj C m).M12
  llc := Fin n → (llj C m).llc
  lnz :=   { toFun := fun x i => (llj C m).lnz (x i), map_add' := fun _ _ => funext fun _ => map_add _ _ _,
             map_smul' := fun c x => funext fun i => (llj C m).lnz.map_smul c (x i) }
  lnC :=   { toFun := fun x i => (llj C m).lnC (x i), map_add' := fun _ _ => funext fun _ => map_add _ _ _,
             map_smul' := fun c x => funext fun i => (llj C m).lnC.map_smul c (x i) }
  lnA :=   { toFun := fun x i => (llj C m).lnA (x i), map_add' := fun _ _ => funext fun _ => map_add _ _ _,
             map_smul' := fun c x => funext fun i => (llj C m).lnA.map_smul c (x i) }
  lnE :=   { toFun := fun x i => (llj C m).lnE (x i), map_add' := fun _ _ => funext fun _ => map_add _ _ _,
             map_smul' := fun c x => funext fun i => (llj C m).lnE.map_smul c (x i) }
  lnD :=   { toFun := fun x i => (llj C m).lnD (x i), map_add' := fun _ _ => funext fun _ => map_add _ _ _,
             map_smul' := fun c x => funext fun i => (llj C m).lnD.map_smul c (x i) }
  lnF :=   { toFun := fun x i => (llj C m).lnF (x i), map_add' := fun _ _ => funext fun _ => map_add _ _ _,
             map_smul' := fun c x => funext fun i => (llj C m).lnF.map_smul c (x i) }
  lnx :=     { toFun := fun x i => (llj C m).lnx (x i), map_add' := fun _ _ => funext fun _ => map_add _ _ _,
               map_smul' := fun c x => funext fun i => (llj C m).lnx.map_smul c (x i) }
  lny :=     { toFun := fun x i => (llj C m).lny (x i), map_add' := fun _ _ => funext fun _ => map_add _ _ _,
               map_smul' := fun c x => funext fun i => (llj C m).lny.map_smul c (x i) }
  lnB :=     { toFun := fun x i => (llj C m).lnB (x i), map_add' := fun _ _ => funext fun _ => map_add _ _ _,
               map_smul' := fun c x => funext fun i => (llj C m).lnB.map_smul c (x i) }
  lmZ := lnw (llj C m).lmZ n
  lm2 := lnw (llj C m).lm2 n
  lm0 := lnw (llj C m).lm0 n
  lm4 := lnw (llj C m).lm4 n
  lm3 := lnw (llj C m).lm3 n
  lm5 := lnw (llj C m).lm5 n
  lmX := lnw (llj C m).lmX n
  lmY := lnw (llj C m).lmY n
  lm1 := lnw (llj C m).lm1 n
  llx := fun x => funext fun i => (llj C m).llx (x i)
  llC := fun x => funext fun i => (llj C m).llC (x i)
  llG := fun x => funext fun i => (llj C m).llG (x i)
lemma lmj (n : ℕ) (m : ℤ) : FiniteDimensional C (llo.H0 (lmg C n m)) := by
  have := lmi (C := C) m
  let get0 : (lmg C n m).M0 → (Fin n → (llj C m).M0) := id
  let get1 : (lmg C n m).M1 → (Fin n → (llj C m).M1) := id
  let get2 : (lmg C n m).M2 → (Fin n → (llj C m).M2) := id
  let φ : llo.H0 (lmg C n m) →ₗ[C] (Fin n → llo.H0 (llj C m)) :=
    { toFun := fun x i => ⟨(get0 x.1.1 i, get1 x.1.2.1 i, get2 x.1.2.2 i), by
        have h := LinearMap.mem_ker.mp x.2
        have h1 : (llj C m).lnC (get1 x.1.2.1 i) - (llj C m).lnz (get0 x.1.1 i) = 0 :=
          congr_fun (congr_arg Prod.fst h : (fun j => (llj C m).lnC (get1 x.1.2.1 j) - (llj C m).lnz (get0 x.1.1 j)) = 0) i
        have h2 : (llj C m).lnE (get2 x.1.2.2 i) - (llj C m).lnA (get0 x.1.1 i) = 0 :=
          congr_fun (congr_arg (fun p => p.2.1) h : (fun j => (llj C m).lnE (get2 x.1.2.2 j) - (llj C m).lnA (get0 x.1.1 j)) = 0) i
        have h3 : (llj C m).lnF (get2 x.1.2.2 i) - (llj C m).lnD (get1 x.1.2.1 i) = 0 :=
          congr_fun (congr_arg (fun p => p.2.2) h : (fun j => (llj C m).lnF (get2 x.1.2.2 j) - (llj C m).lnD (get1 x.1.2.1 j)) = 0) i
        exact Prod.ext h1 (Prod.ext h2 h3)⟩
      map_add' := fun _ _ => funext fun _ => rfl
      map_smul' := fun _ _ => funext fun _ => rfl }
  refine FiniteDimensional.of_injective φ fun x y h => Subtype.ext ?_
  refine Prod.ext (funext fun i => congr_arg (fun z => z.1.1) (congr_fun h i))
    (Prod.ext (funext fun i => congr_arg (fun z => z.1.2.1) (congr_fun h i))
      (funext fun i => congr_arg (fun z => z.1.2.2) (congr_fun h i)))
lemma lmm (n : ℕ) (m : ℤ) : FiniteDimensional C (llo.H1 (lmg C n m)) := by
  have hsub : Subsingleton (llo.H1 (lmg C n m)) := ⟨fun q₁ q₂ => by
    suffices h0 : ∀ q : llo.H1 (lmg C n m), q = 0 by rw [h0 q₁, h0 q₂]
    intro q; obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [Submodule.Quotient.mk_eq_zero]
    let y01 : Fin n → (llj C m).M01 := y.1.1
    let y02 : Fin n → (llj C m).M02 := y.1.2.1
    let y12 : Fin n → (llj C m).M12 := y.1.2.2
    have hcoord : ∀ i : Fin n, ∃ x : llo.C0 (llj C m), llo.d0 (llj C m) x = (y01 i, y02 i, y12 i) := fun i => by
      have hyi : llo.d1 (llj C m) (y01 i, y02 i, y12 i) = 0 :=
        congr_fun (LinearMap.mem_ker.mp y.2 : (fun j => llo.d1 (llj C m) (y01 j, y02 j, y12 j)) = 0) i
      have h0 := (lnJ (C := C) m).elim
        (Submodule.Quotient.mk (p := llo.B1 (llj C m)) ⟨(y01 i, y02 i, y12 i), hyi⟩) 0
      exact (Submodule.Quotient.mk_eq_zero _).mp h0
    choose xi hxi using hcoord
    refine ⟨((fun i => (xi i).1 : (lmg C n m).M0), (fun i => (xi i).2.1 : (lmg C n m).M1),
      (fun i => (xi i).2.2 : (lmg C n m).M2)), ?_⟩
    exact Prod.ext (funext fun i => congr_arg Prod.fst (hxi i))
      (Prod.ext (funext fun i => congr_arg (fun p => p.2.1) (hxi i))
        (funext fun i => congr_arg (fun p => p.2.2) (hxi i)))⟩
  exact Module.Finite.of_surjective (0 : (Fin 0 → C) →ₗ[C] llo.H1 (lmg C n m))
    fun x => ⟨0, hsub.elim _ x⟩
lemma lmp (n : ℕ) (m : ℤ) : FiniteDimensional C (llo.H2 (lmg C n m)) := by
  have := lmo (C := C) m
  let get2 : (lmg C n m).C2 → (Fin n → (llj C m).C2) := id
  let φ : llo.H2 (lmg C n m) →ₗ[C] (Fin n → llo.H2 (llj C m)) :=
    Submodule.liftQ _
      { toFun := fun z i => Submodule.Quotient.mk (get2 z i)
        map_add' := fun _ _ => funext fun _ => rfl
        map_smul' := fun _ _ => funext fun _ => rfl }
      (by
        rintro _ ⟨y, rfl⟩
        let y01 : Fin n → (llj C m).M01 := y.1
        let y02 : Fin n → (llj C m).M02 := y.2.1
        let y12 : Fin n → (llj C m).M12 := y.2.2
        exact funext fun i => (Submodule.Quotient.mk_eq_zero _).mpr ⟨(y01 i, y02 i, y12 i), rfl⟩)
  refine FiniteDimensional.of_injective φ fun q₁ q₂ h => ?_
  obtain ⟨z₁, rfl⟩ := Submodule.Quotient.mk_surjective _ q₁
  obtain ⟨z₂, rfl⟩ := Submodule.Quotient.mk_surjective _ q₂
  rw [Submodule.Quotient.eq]
  have hcoord : ∀ i : Fin n, ∃ y : llo.C1 (llj C m), llo.d1 (llj C m) y = get2 z₁ i - get2 z₂ i := fun i =>
    (Submodule.Quotient.eq (p := LinearMap.range (llo.d1 (llj C m)))).mp (congr_fun h i)
  choose yi hyi using hcoord
  exact ⟨((fun i => (yi i).1 : (lmg C n m).M01), (fun i => (yi i).2.1 : (lmg C n m).M02),
    (fun i => (yi i).2.2 : (lmg C n m).M12)), funext hyi⟩
def lmr {F : llo C} (k : ℕ) (s0 : F.M0) (s1 : F.M1) (s2 : F.M2)
    (h01 : F.lnC s1 = ((ln4 (C := C))⁻¹ : (A01 C)ˣ).1 ^ k • F.lnz s0)
    (h02 : F.lnE s2 = ((loa (C := C))⁻¹ : (A02 C)ˣ).1 ^ k • F.lnA s0)
    (h12 : F.lnD s1 = (lod (C := C)).1 ^ k • F.lnF s2) :
    llo.Hom (llj C (-(k : ℤ))) F where
  f0 := { toFun := fun a => (⟨a.1, a.2⟩ : A0 C) • s0
          map_add' := fun a b => add_smul (⟨a.1, a.2⟩ : A0 C) ⟨b.1, b.2⟩ s0
          map_smul' := fun r a => mul_smul r ⟨a.1, a.2⟩ s0 }
  f1 := { toFun := fun a => (⟨mon C (k : ℤ) 0 * a.1, by
              intro p hp
              have h1 := Finsupp.mem_support_iff.mp hp
              rw [lnv] at h1
              have h2 := a.2 _ (Finsupp.mem_support_iff.mpr h1)
              dsimp at h2; exact ⟨by omega, by omega⟩⟩ : A1 C) • s1
          map_add' := fun a b => by
            rw [← add_smul]; congr 1; apply Subtype.ext
            change mon C (k : ℤ) 0 * (a.1 + b.1) = mon C (k : ℤ) 0 * a.1 + mon C (k : ℤ) 0 * b.1
            exact mul_add _ _ _
          map_smul' := fun r a => by
            dsimp only [RingHom.id_apply]; rw [← mul_smul]; congr 1; apply Subtype.ext
            change mon C (k : ℤ) 0 * (r.1 * a.1) = r.1 * (mon C (k : ℤ) 0 * a.1); ring }
  f2 := { toFun := fun a => (⟨mon C 0 (k : ℤ) * a.1, by
              intro p hp
              have h1 := Finsupp.mem_support_iff.mp hp
              rw [lnv] at h1
              have h2 := a.2 _ (Finsupp.mem_support_iff.mpr h1)
              dsimp at h2; exact ⟨by omega, by omega⟩⟩ : A2 C) • s2
          map_add' := fun a b => by
            rw [← add_smul]; congr 1; apply Subtype.ext
            change mon C 0 (k : ℤ) * (a.1 + b.1) = mon C 0 (k : ℤ) * a.1 + mon C 0 (k : ℤ) * b.1
            exact mul_add _ _ _
          map_smul' := fun r a => by
            dsimp only [RingHom.id_apply]; rw [← mul_smul]; congr 1; apply Subtype.ext
            change mon C 0 (k : ℤ) * (r.1 * a.1) = r.1 * (mon C 0 (k : ℤ) * a.1); ring }
  f01 := { toFun := fun a => (⟨a.1, a.2⟩ : A01 C) • F.lnz s0
           map_add' := fun a b => add_smul (⟨a.1, a.2⟩ : A01 C) ⟨b.1, b.2⟩ _
           map_smul' := fun r a => mul_smul r ⟨a.1, a.2⟩ _ }
  f02 := { toFun := fun a => (⟨a.1, a.2⟩ : A02 C) • F.lnA s0
           map_add' := fun a b => add_smul (⟨a.1, a.2⟩ : A02 C) ⟨b.1, b.2⟩ _
           map_smul' := fun r a => mul_smul r ⟨a.1, a.2⟩ _ }
  f12 := { toFun := fun a => (⟨mon C (k : ℤ) 0 * a.1, by
              intro p hp
              have h1 := Finsupp.mem_support_iff.mp hp
              rw [lnv] at h1
              have h2 := a.2 _ (Finsupp.mem_support_iff.mpr h1)
              dsimp at h2; omega⟩ : A12 C) • F.lnD s1
           map_add' := fun a b => by
             rw [← add_smul]; congr 1; apply Subtype.ext
             change mon C (k : ℤ) 0 * (a.1 + b.1) = mon C (k : ℤ) 0 * a.1 + mon C (k : ℤ) 0 * b.1
             exact mul_add _ _ _
           map_smul' := fun r a => by
             dsimp only [RingHom.id_apply]; rw [← mul_smul]; congr 1; apply Subtype.ext
             change mon C (k : ℤ) 0 * (r.1 * a.1) = r.1 * (mon C (k : ℤ) 0 * a.1); ring }
  lmc :=  { toFun := fun a => (id a : llb C) • F.lnx (F.lnz s0)
            map_add' := fun a b => add_smul (id a : llb C) (id b : llb C) _
            map_smul' := fun r a => mul_smul r (id a : llb C) _ }
  llA := fun a => by
    change (⟨a.1, _⟩ : A01 C) • F.lnz s0 = F.lnz ((⟨a.1, a.2⟩ : A0 C) • s0)
    rw [F.lmZ.map_smul]; rfl
  llE := fun a => by
    change (⟨a.1, _⟩ : A01 C) • F.lnz s0 = F.lnC ((⟨mon C (k : ℤ) 0 * a.1, _⟩ : A1 C) • s1)
    rw [F.lm2.map_smul, h01, smul_smul]
    congr 1; apply Subtype.ext
    change a.1 = (mon C (k : ℤ) 0 * a.1) * (mon C (-1) 0) ^ k
    rw [lnt, mul_comm (mon C (k : ℤ) 0), mul_assoc]
    have h1 : mon C (k : ℤ) 0 * mon C ((k : ℤ) * (-1)) ((k : ℤ) * 0) = 1 := by
      rw [lnr]; simp [lnu]
    rw [h1, mul_one]
  llB := fun a => by
    change (⟨a.1, _⟩ : A02 C) • F.lnA s0 = F.lnA ((⟨a.1, a.2⟩ : A0 C) • s0)
    rw [F.lm0.map_smul]; rfl
  llH := fun a => by
    change (⟨a.1, _⟩ : A02 C) • F.lnA s0 = F.lnE ((⟨mon C 0 (k : ℤ) * a.1, _⟩ : A2 C) • s2)
    rw [F.lm4.map_smul, h02, smul_smul]
    congr 1; apply Subtype.ext
    change a.1 = (mon C 0 (k : ℤ) * a.1) * (mon C 0 (-1)) ^ k
    rw [lnt, mul_comm (mon C 0 (k : ℤ)), mul_assoc]
    have h1 : mon C 0 (k : ℤ) * mon C ((k : ℤ) * 0) ((k : ℤ) * (-1)) = 1 := by
      rw [lnr]; simp [lnu]
    rw [h1, mul_one]
  llF := fun a => by
    change (⟨mon C (k : ℤ) 0 * a.1, _⟩ : A12 C) • F.lnD s1 =
      F.lnD ((⟨mon C (k : ℤ) 0 * a.1, _⟩ : A1 C) • s1)
    rw [F.lm3.map_smul]; rfl
  llI := fun a => by
    change (⟨mon C (k : ℤ) 0 * a.1, _⟩ : A12 C) • F.lnD s1 =
      F.lnF ((⟨mon C 0 (k : ℤ) * a.1, _⟩ : A2 C) • s2)
    rw [F.lm5.map_smul, h12, smul_smul]
    congr 1; apply Subtype.ext
    change (mon C (k : ℤ) 0 * a.1) * (mon C (-1) 1) ^ k = mon C 0 (k : ℤ) * a.1
    rw [lnt, mul_comm (mon C (k : ℤ) 0), mul_assoc]
    have h1 : mon C (k : ℤ) 0 * mon C ((k : ℤ) * (-1)) ((k : ℤ) * 1) = mon C 0 (k : ℤ) := by
      rw [lnr]; simp
    rw [h1, mul_comm]
  lly := fun a => by
    change a.1 • F.lnx (F.lnz s0) = F.lnx ((⟨a.1, a.2⟩ : A01 C) • F.lnz s0)
    rw [F.lmX.map_smul]; rfl
  llz := fun a => by
    change a.1 • F.lnx (F.lnz s0) = F.lny ((⟨a.1, a.2⟩ : A02 C) • F.lnA s0)
    rw [F.lmY.map_smul, ← F.llx]; rfl
  llD := fun a => by
    change a.1 • F.lnx (F.lnz s0) = F.lnB ((⟨mon C (k : ℤ) 0 * a.1, _⟩ : A12 C) • F.lnD s1)
    rw [F.lm1.map_smul, ← F.llC, h01, F.lmX.map_smul, smul_smul]
    congr 1
    change a.1 = (mon C (k : ℤ) 0 * a.1) * (mon C (-1) 0) ^ k
    rw [lnt, mul_comm (mon C (k : ℤ) 0), mul_assoc]
    have h1 : mon C (k : ℤ) 0 * mon C ((k : ℤ) * (-1)) ((k : ℤ) * 0) = 1 := by
      rw [lnr]; simp [lnu]
    rw [h1, mul_one]
private lemma lmU (F : llo C) (g : F.M0) :
    ∃ (k : ℕ) (s1 : F.M1) (s2 : F.M2),
      F.lnC s1 = ((ln4 (C := C))⁻¹ : (A01 C)ˣ).1 ^ k • F.lnz g ∧
      F.lnE s2 = ((loa (C := C))⁻¹ : (A02 C)ˣ).1 ^ k • F.lnA g ∧
      F.lnD s1 = (lod (C := C)).1 ^ k • F.lnF s2 := by
  obtain ⟨n1, x1, hx1⟩ := F.lm2.surj (F.lnz g)
  obtain ⟨n2, x2, hx2⟩ := F.lm4.surj (F.lnA g)
  let k0 := max n1 n2
  let y1 : F.M1 := (ln2 (C := C)) ^ (k0 - n1) • x1
  let y2 : F.M2 := (ln8 (C := C)) ^ (k0 - n2) • x2
  have hy1 : F.lnC y1 = ((ln4 (C := C))⁻¹ : (A01 C)ˣ).1 ^ k0 • F.lnz g := by
    rw [F.lm2.map_smul, map_pow, hx1, smul_smul, ← pow_add, Nat.sub_add_cancel (le_max_left n1 n2)]; rfl
  have hy2 : F.lnE y2 = ((loa (C := C))⁻¹ : (A02 C)ˣ).1 ^ k0 • F.lnA g := by
    rw [F.lm4.map_smul, map_pow, hx2, smul_smul, ← pow_add, Nat.sub_add_cancel (le_max_right n1 n2)]; rfl
  have hdiff0 : F.lnB (F.lnD y1 - (lod (C := C)).1 ^ k0 • F.lnF y2) = 0 := by
    rw [map_sub, ← F.llC, F.lm1.map_smul, ← F.llG, hy1, hy2,
      F.lmX.map_smul, F.lmY.map_smul, ← F.llx, smul_smul]
    suffices heq : lms.toRingHom (((ln4 (C := C))⁻¹ : (A01 C)ˣ).1 ^ k0) =
        lmw.toRingHom ((lod (C := C)).1 ^ k0) * lmt.toRingHom (((loa (C := C))⁻¹ : (A02 C)ˣ).1 ^ k0) by
      rw [heq, sub_self]
    change (mon C (-1) 0) ^ k0 = (mon C (-1) 1) ^ k0 * (mon C 0 (-1)) ^ k0
    rw [← mul_pow, lnr]; simp
  obtain ⟨m, hm⟩ := F.lm1.ker _ hdiff0
  refine ⟨k0 + m, (ln2 (C := C)) ^ m • y1, (ln8 (C := C)) ^ m • y2, ?_, ?_, ?_⟩
  · rw [F.lm2.map_smul, map_pow, hy1, smul_smul]
    congr 1; apply Subtype.ext; change (mon C (-1) 0) ^ m * (mon C (-1) 0) ^ k0 = (mon C (-1) 0) ^ (k0 + m)
    rw [← pow_add, add_comm]
  · rw [F.lm4.map_smul, map_pow, hy2, smul_smul]
    congr 1; apply Subtype.ext; change (mon C 0 (-1)) ^ m * (mon C 0 (-1)) ^ k0 = (mon C 0 (-1)) ^ (k0 + m)
    rw [← pow_add, add_comm]
  · rw [F.lm3.map_smul, F.lm5.map_smul, smul_smul]
    have hsm : (lmy.toRingHom ((ln2 (C := C)) ^ m)) • F.lnD y1 = (ln3 (C := C)) ^ m • F.lnD y1 := by
      congr 1
    rw [hsm]
    have hm' : (ln3 (C := C)) ^ m • F.lnD y1 = ((ln3 (C := C)) ^ m * (lod (C := C)).1 ^ k0) • F.lnF y2 := by
      rw [smul_sub, sub_eq_zero, smul_smul] at hm; exact hm
    rw [hm']; congr 1; apply Subtype.ext
    change (mon C (-1) 0) ^ m * (mon C (-1) 1) ^ k0 = (mon C (-1) 1) ^ (k0 + m) * (mon C 0 (-1)) ^ m
    rw [lnt, lnt, lnt, lnt, lnr, lnr]; congr 1 <;> push_cast <;> ring
private lemma lmV (F : llo C) (g : F.M1) :
    ∃ (k : ℕ) (s0 : F.M0) (s2 : F.M2),
      F.lnC g = ((ln4 (C := C))⁻¹ : (A01 C)ˣ).1 ^ k • F.lnz s0 ∧
      F.lnE s2 = ((loa (C := C))⁻¹ : (A02 C)ˣ).1 ^ k • F.lnA s0 ∧
      F.lnD g = (lod (C := C)).1 ^ k • F.lnF s2 := by
  obtain ⟨n0, x0, hx0⟩ := F.lmZ.surj (F.lnC g)
  obtain ⟨n2, x2, hx2⟩ := F.lm5.surj (F.lnD g)
  let k0 := max n0 n2
  let y0 : F.M0 := (uA0 (C := C)) ^ (k0 - n0) • x0
  let y2 : F.M2 := (ln6 (C := C)) ^ (k0 - n2) • x2
  have hy0 : F.lnz y0 = (ln4 (C := C)).1 ^ k0 • F.lnC g := by
    rw [F.lmZ.map_smul, map_pow, hx0, smul_smul]
    congr 1; apply Subtype.ext; change (mon C 1 0) ^ (k0 - n0) * (mon C 1 0) ^ n0 = (mon C 1 0) ^ k0
    rw [← pow_add, Nat.sub_add_cancel (le_max_left n0 n2)]
  have hy2 : F.lnF y2 = ((lod (C := C))⁻¹ : (A12 C)ˣ).1 ^ k0 • F.lnD g := by
    rw [F.lm5.map_smul, map_pow, hx2, smul_smul]
    congr 1; apply Subtype.ext; change (mon C 1 (-1)) ^ (k0 - n2) * (mon C 1 (-1)) ^ n2 = (mon C 1 (-1)) ^ k0
    rw [← pow_add, Nat.sub_add_cancel (le_max_right n0 n2)]
  have hdiff0 : F.lny (F.lnE y2 - ((loa (C := C))⁻¹ : (A02 C)ˣ).1 ^ k0 • F.lnA y0) = 0 := by
    rw [map_sub, F.llG, hy2, F.lm1.map_smul, ← F.llC, F.lmY.map_smul, ← F.llx, hy0,
      F.lmX.map_smul, smul_smul]
    suffices heq : lmw.toRingHom (((lod (C := C))⁻¹ : (A12 C)ˣ).1 ^ k0) =
        lmt.toRingHom (((loa (C := C))⁻¹ : (A02 C)ˣ).1 ^ k0) * lms.toRingHom ((ln4 (C := C)).1 ^ k0) by
      rw [heq, sub_self]
    change (mon C 1 (-1)) ^ k0 = (mon C 0 (-1)) ^ k0 * (mon C 1 0) ^ k0
    rw [← mul_pow, lnr]; simp
  obtain ⟨m, hm⟩ := F.lmY.ker _ hdiff0
  refine ⟨k0 + m, (uA0 (C := C)) ^ m • y0, (ln6 (C := C)) ^ m • y2, ?_, ?_, ?_⟩
  · rw [F.lmZ.map_smul, map_pow, hy0, smul_smul, smul_smul]
    have h1 : (((ln4 (C := C))⁻¹ : (A01 C)ˣ).1 ^ (k0 + m) * (lmu.toRingHom (uA0 (C := C))) ^ m) * (ln4 (C := C)).1 ^ k0 = 1 := by
      apply Subtype.ext; change ((mon C (-1) 0) ^ (k0 + m) * (mon C 1 0) ^ m) * (mon C 1 0) ^ k0 = 1
      rw [mul_assoc, ← pow_add, add_comm m k0, ← mul_pow, lnr]; simp [lnu]
    rw [h1, one_smul]
  · rw [F.lm4.map_smul, F.lm0.map_smul, smul_smul]
    have hsm : lmz.toRingHom ((ln6 (C := C)) ^ m) = (ln1 (C := C)) ^ m * ((loa (C := C))⁻¹ : (A02 C)ˣ).1 ^ m := by
      apply Subtype.ext; change (mon C 1 (-1)) ^ m = (mon C 1 0) ^ m * (mon C 0 (-1)) ^ m
      rw [← mul_pow, lnr]; simp
    rw [hsm, mul_comm ((ln1 (C := C)) ^ m), mul_smul]
    have hm' : (ln1 (C := C)) ^ m • F.lnE y2 = ((ln1 (C := C)) ^ m * ((loa (C := C))⁻¹ : (A02 C)ˣ).1 ^ k0) • F.lnA y0 := by
      rw [smul_sub, sub_eq_zero, smul_smul] at hm; exact hm
    rw [hm', smul_smul]; congr 1; apply Subtype.ext
    change (mon C 0 (-1)) ^ m * ((mon C 1 0) ^ m * (mon C 0 (-1)) ^ k0) =
      (mon C 0 (-1)) ^ (k0 + m) * (mon C 1 0) ^ m
    rw [pow_add]; ring
  · rw [F.lm5.map_smul, map_pow, hy2, smul_smul, smul_smul]
    have h1 : ((lod (C := C)).1 ^ (k0 + m) * lmA.toRingHom (ln6 (C := C)) ^ m) * ((lod (C := C))⁻¹ : (A12 C)ˣ).1 ^ k0 = 1 := by
      apply Subtype.ext; change ((mon C (-1) 1) ^ (k0 + m) * (mon C 1 (-1)) ^ m) * (mon C 1 (-1)) ^ k0 = 1
      rw [mul_assoc, ← pow_add, add_comm m k0, ← mul_pow, lnr]; simp [lnu]
    rw [h1, one_smul]
private lemma lmW (F : llo C) (g : F.M2) :
    ∃ (k : ℕ) (s0 : F.M0) (s1 : F.M1),
      F.lnC s1 = ((ln4 (C := C))⁻¹ : (A01 C)ˣ).1 ^ k • F.lnz s0 ∧
      F.lnE g = ((loa (C := C))⁻¹ : (A02 C)ˣ).1 ^ k • F.lnA s0 ∧
      F.lnD s1 = (lod (C := C)).1 ^ k • F.lnF g := by
  obtain ⟨n0, x0, hx0⟩ := F.lm0.surj (F.lnE g)
  obtain ⟨n1, x1, hx1⟩ := F.lm3.surj (F.lnF g)
  let k0 := max n0 n1
  let y0 : F.M0 := (vA0 (C := C)) ^ (k0 - n0) • x0
  let y1 : F.M1 := (lob (C := C)) ^ (k0 - n1) • x1
  have hy0 : F.lnA y0 = (loa (C := C)).1 ^ k0 • F.lnE g := by
    rw [F.lm0.map_smul, map_pow, hx0, smul_smul]
    congr 1; apply Subtype.ext; change (mon C 0 1) ^ (k0 - n0) * (mon C 0 1) ^ n0 = (mon C 0 1) ^ k0
    rw [← pow_add, Nat.sub_add_cancel (le_max_left n0 n1)]
  have hy1 : F.lnD y1 = (lod (C := C)).1 ^ k0 • F.lnF g := by
    rw [F.lm3.map_smul, map_pow, hx1, smul_smul]
    congr 1; apply Subtype.ext; change (mon C (-1) 1) ^ (k0 - n1) * (mon C (-1) 1) ^ n1 = (mon C (-1) 1) ^ k0
    rw [← pow_add, Nat.sub_add_cancel (le_max_right n0 n1)]
  have hdiff0 : F.lnx (F.lnC y1 - ((ln4 (C := C))⁻¹ : (A01 C)ˣ).1 ^ k0 • F.lnz y0) = 0 := by
    rw [map_sub, F.llC, hy1, F.lm1.map_smul, ← F.llG, F.lmX.map_smul, F.llx, hy0,
      F.lmY.map_smul, smul_smul]
    suffices heq : lmw.toRingHom ((lod (C := C)).1 ^ k0) =
        lms.toRingHom (((ln4 (C := C))⁻¹ : (A01 C)ˣ).1 ^ k0) * lmt.toRingHom ((loa (C := C)).1 ^ k0) by
      rw [heq, sub_self]
    change (mon C (-1) 1) ^ k0 = (mon C (-1) 0) ^ k0 * (mon C 0 1) ^ k0
    rw [← mul_pow, lnr]; simp
  obtain ⟨m, hm⟩ := F.lmX.ker _ hdiff0
  refine ⟨k0 + m, (vA0 (C := C)) ^ m • y0, (lob (C := C)) ^ m • y1, ?_, ?_, ?_⟩
  · rw [F.lm2.map_smul, F.lmZ.map_smul, smul_smul]
    have hsm : lmx.toRingHom ((lob (C := C)) ^ m) = (ln7 (C := C)) ^ m * ((ln4 (C := C))⁻¹ : (A01 C)ˣ).1 ^ m := by
      apply Subtype.ext; change (mon C (-1) 1) ^ m = (mon C 0 1) ^ m * (mon C (-1) 0) ^ m
      rw [← mul_pow, lnr]; simp
    rw [hsm, mul_comm ((ln7 (C := C)) ^ m), mul_smul]
    have hm' : (ln7 (C := C)) ^ m • F.lnC y1 = ((ln7 (C := C)) ^ m * ((ln4 (C := C))⁻¹ : (A01 C)ˣ).1 ^ k0) • F.lnz y0 := by
      rw [smul_sub, sub_eq_zero, smul_smul] at hm; exact hm
    rw [hm', smul_smul]; congr 1; apply Subtype.ext
    change (mon C (-1) 0) ^ m * ((mon C 0 1) ^ m * (mon C (-1) 0) ^ k0) =
      (mon C (-1) 0) ^ (k0 + m) * (mon C 0 1) ^ m
    rw [pow_add]; ring
  · rw [F.lm0.map_smul, map_pow, hy0, smul_smul, smul_smul]
    have h1 : (((loa (C := C))⁻¹ : (A02 C)ˣ).1 ^ (k0 + m) * (lmv.toRingHom (vA0 (C := C))) ^ m) * (loa (C := C)).1 ^ k0 = 1 := by
      apply Subtype.ext; change ((mon C 0 (-1)) ^ (k0 + m) * (mon C 0 1) ^ m) * (mon C 0 1) ^ k0 = 1
      rw [mul_assoc, ← pow_add, add_comm m k0, ← mul_pow, lnr]; simp [lnu]
    rw [h1, one_smul]
  · rw [F.lm3.map_smul, map_pow, hy1, smul_smul]
    congr 1; apply Subtype.ext; change (mon C (-1) 1) ^ m * (mon C (-1) 1) ^ k0 = (mon C (-1) 1) ^ (k0 + m)
    rw [← pow_add, add_comm]
def lnK {F : llo C} {n : ℕ} {k : ℕ} (φ : Fin n → llo.Hom (llj C (-(k : ℤ))) F) :
    llo.Hom (lmg C n (-(k : ℤ))) F where
  f0 := { toFun := fun x => ∑ i, (φ i).f0 ((x : Fin n → (llj C (-(k : ℤ))).M0) i)
          map_add' := fun x y => by
            change ∑ i, (φ i).f0 ((x : Fin n → _) i + (y : Fin n → _) i) = _
            simp only [map_add, Finset.sum_add_distrib]
          map_smul' := fun r x => by
            change ∑ i, (φ i).f0 (r • (x : Fin n → _) i) = r • ∑ i, (φ i).f0 ((x : Fin n → _) i)
            simp only [map_smul, Finset.smul_sum] }
  f1 := { toFun := fun x => ∑ i, (φ i).f1 ((x : Fin n → (llj C (-(k : ℤ))).M1) i)
          map_add' := fun x y => by
            change ∑ i, (φ i).f1 ((x : Fin n → _) i + (y : Fin n → _) i) = _
            simp only [map_add, Finset.sum_add_distrib]
          map_smul' := fun r x => by
            change ∑ i, (φ i).f1 (r • (x : Fin n → _) i) = r • ∑ i, (φ i).f1 ((x : Fin n → _) i)
            simp only [map_smul, Finset.smul_sum] }
  f2 := { toFun := fun x => ∑ i, (φ i).f2 ((x : Fin n → (llj C (-(k : ℤ))).M2) i)
          map_add' := fun x y => by
            change ∑ i, (φ i).f2 ((x : Fin n → _) i + (y : Fin n → _) i) = _
            simp only [map_add, Finset.sum_add_distrib]
          map_smul' := fun r x => by
            change ∑ i, (φ i).f2 (r • (x : Fin n → _) i) = r • ∑ i, (φ i).f2 ((x : Fin n → _) i)
            simp only [map_smul, Finset.smul_sum] }
  f01 := { toFun := fun x => ∑ i, (φ i).f01 ((x : Fin n → (llj C (-(k : ℤ))).M01) i)
           map_add' := fun x y => by
             change ∑ i, (φ i).f01 ((x : Fin n → _) i + (y : Fin n → _) i) = _
             simp only [map_add, Finset.sum_add_distrib]
           map_smul' := fun r x => by
             change ∑ i, (φ i).f01 (r • (x : Fin n → _) i) = r • ∑ i, (φ i).f01 ((x : Fin n → _) i)
             simp only [map_smul, Finset.smul_sum] }
  f02 := { toFun := fun x => ∑ i, (φ i).f02 ((x : Fin n → (llj C (-(k : ℤ))).M02) i)
           map_add' := fun x y => by
             change ∑ i, (φ i).f02 ((x : Fin n → _) i + (y : Fin n → _) i) = _
             simp only [map_add, Finset.sum_add_distrib]
           map_smul' := fun r x => by
             change ∑ i, (φ i).f02 (r • (x : Fin n → _) i) = r • ∑ i, (φ i).f02 ((x : Fin n → _) i)
             simp only [map_smul, Finset.smul_sum] }
  f12 := { toFun := fun x => ∑ i, (φ i).f12 ((x : Fin n → (llj C (-(k : ℤ))).M12) i)
           map_add' := fun x y => by
             change ∑ i, (φ i).f12 ((x : Fin n → _) i + (y : Fin n → _) i) = _
             simp only [map_add, Finset.sum_add_distrib]
           map_smul' := fun r x => by
             change ∑ i, (φ i).f12 (r • (x : Fin n → _) i) = r • ∑ i, (φ i).f12 ((x : Fin n → _) i)
             simp only [map_smul, Finset.smul_sum] }
  lmc :=  { toFun := fun x => ∑ i, (φ i).lmc ((x : Fin n → (llj C (-(k : ℤ))).llc) i)
            map_add' := fun x y => by
              change ∑ i, (φ i).lmc ((x : Fin n → _) i + (y : Fin n → _) i) = _
              simp only [map_add, Finset.sum_add_distrib]
            map_smul' := fun r x => by
              change ∑ i, (φ i).lmc (r • (x : Fin n → _) i) = r • ∑ i, (φ i).lmc ((x : Fin n → _) i)
              simp only [map_smul, Finset.smul_sum] }
  llA := fun x => by
    change ∑ i, (φ i).f01 ((llj C (-(k : ℤ))).lnz ((x : Fin n → (llj C (-(k : ℤ))).M0) i)) =
      F.lnz (∑ i, (φ i).f0 ((x : Fin n → (llj C (-(k : ℤ))).M0) i))
    rw [map_sum]; exact Finset.sum_congr rfl fun i _ => (φ i).llA _
  llE := fun x => by
    change ∑ i, (φ i).f01 ((llj C (-(k : ℤ))).lnC ((x : Fin n → (llj C (-(k : ℤ))).M1) i)) =
      F.lnC (∑ i, (φ i).f1 ((x : Fin n → (llj C (-(k : ℤ))).M1) i))
    rw [map_sum]; exact Finset.sum_congr rfl fun i _ => (φ i).llE _
  llB := fun x => by
    change ∑ i, (φ i).f02 ((llj C (-(k : ℤ))).lnA ((x : Fin n → (llj C (-(k : ℤ))).M0) i)) =
      F.lnA (∑ i, (φ i).f0 ((x : Fin n → (llj C (-(k : ℤ))).M0) i))
    rw [map_sum]; exact Finset.sum_congr rfl fun i _ => (φ i).llB _
  llH := fun x => by
    change ∑ i, (φ i).f02 ((llj C (-(k : ℤ))).lnE ((x : Fin n → (llj C (-(k : ℤ))).M2) i)) =
      F.lnE (∑ i, (φ i).f2 ((x : Fin n → (llj C (-(k : ℤ))).M2) i))
    rw [map_sum]; exact Finset.sum_congr rfl fun i _ => (φ i).llH _
  llF := fun x => by
    change ∑ i, (φ i).f12 ((llj C (-(k : ℤ))).lnD ((x : Fin n → (llj C (-(k : ℤ))).M1) i)) =
      F.lnD (∑ i, (φ i).f1 ((x : Fin n → (llj C (-(k : ℤ))).M1) i))
    rw [map_sum]; exact Finset.sum_congr rfl fun i _ => (φ i).llF _
  llI := fun x => by
    change ∑ i, (φ i).f12 ((llj C (-(k : ℤ))).lnF ((x : Fin n → (llj C (-(k : ℤ))).M2) i)) =
      F.lnF (∑ i, (φ i).f2 ((x : Fin n → (llj C (-(k : ℤ))).M2) i))
    rw [map_sum]; exact Finset.sum_congr rfl fun i _ => (φ i).llI _
  lly := fun x => by
    change ∑ i, (φ i).lmc ((llj C (-(k : ℤ))).lnx ((x : Fin n → (llj C (-(k : ℤ))).M01) i)) =
      F.lnx (∑ i, (φ i).f01 ((x : Fin n → (llj C (-(k : ℤ))).M01) i))
    rw [map_sum]; exact Finset.sum_congr rfl fun i _ => (φ i).lly _
  llz := fun x => by
    change ∑ i, (φ i).lmc ((llj C (-(k : ℤ))).lny ((x : Fin n → (llj C (-(k : ℤ))).M02) i)) =
      F.lny (∑ i, (φ i).f02 ((x : Fin n → (llj C (-(k : ℤ))).M02) i))
    rw [map_sum]; exact Finset.sum_congr rfl fun i _ => (φ i).llz _
  llD := fun x => by
    change ∑ i, (φ i).lmc ((llj C (-(k : ℤ))).lnB ((x : Fin n → (llj C (-(k : ℤ))).M12) i)) =
      F.lnB (∑ i, (φ i).f12 ((x : Fin n → (llj C (-(k : ℤ))).M12) i))
    rw [map_sum]; exact Finset.sum_congr rfl fun i _ => (φ i).llD _
theorem lmb (F : llo C) :
    ∃ (n k : ℕ) (φ : llo.Hom (lmg C n (-(k : ℤ))) F), φ.Surjective := by
  classical
  obtain ⟨n0, g0, hg0⟩ := Module.Finite.exists_fin (R := A0 C) (M := F.M0)
  obtain ⟨n1, g1, hg1⟩ := Module.Finite.exists_fin (R := A1 C) (M := F.M1)
  obtain ⟨n2, g2, hg2⟩ := Module.Finite.exists_fin (R := A2 C) (M := F.M2)
  choose k0 s01 s02 h0_01 h0_02 h0_12 using fun i => lmU F (g0 i)
  choose k1 s10 s12 h1_01 h1_02 h1_12 using fun i => lmV F (g1 i)
  choose k2 s20 s21 h2_01 h2_02 h2_12 using fun i => lmW F (g2 i)
  let K0 := Finset.univ.sup k0
  let K1 := Finset.univ.sup k1
  let K2 := Finset.univ.sup k2
  let K := max K0 (max K1 K2)
  let φ0 : Fin n0 → llo.Hom (llj C (-(K : ℤ))) F := fun i =>
    let d := K - k0 i
    have hK : k0 i + d = K := Nat.add_sub_cancel' (le_trans (Finset.le_sup (Finset.mem_univ i)) (le_max_left _ _))
    lmr K (g0 i) ((ln2 (C := C)) ^ d • s01 i) ((ln8 (C := C)) ^ d • s02 i)
      (by rw [F.lm2.map_smul, map_pow, h0_01 i, smul_smul]
          congr 1; apply Subtype.ext; change (mon C (-1) 0) ^ d * (mon C (-1) 0) ^ (k0 i) = (mon C (-1) 0) ^ K
          rw [← pow_add, add_comm, hK])
      (by rw [F.lm4.map_smul, map_pow, h0_02 i, smul_smul]
          congr 1; apply Subtype.ext; change (mon C 0 (-1)) ^ d * (mon C 0 (-1)) ^ (k0 i) = (mon C 0 (-1)) ^ K
          rw [← pow_add, add_comm, hK])
      (by rw [F.lm3.map_smul, F.lm5.map_smul, h0_12 i, smul_smul, smul_smul]
          congr 1; apply Subtype.ext
          change (mon C (-1) 0) ^ d * (mon C (-1) 1) ^ (k0 i) = (mon C (-1) 1) ^ K * (mon C 0 (-1)) ^ d
          rw [← hK, lnt, lnt, lnt, lnt, lnr, lnr]; congr 1 <;> push_cast <;> ring)
  let φ1 : Fin n1 → llo.Hom (llj C (-(K : ℤ))) F := fun i =>
    let d := K - k1 i
    have hK : k1 i + d = K := Nat.add_sub_cancel' (le_trans (Finset.le_sup (Finset.mem_univ i))
      (le_trans (le_max_left _ _) (le_max_right _ _)))
    lmr K ((uA0 (C := C)) ^ d • s10 i) (g1 i) ((ln6 (C := C)) ^ d • s12 i)
      (by rw [F.lmZ.map_smul, map_pow, smul_smul, ← hK, pow_add]
          have h1 : (((ln4 (C := C))⁻¹ : (A01 C)ˣ).1 ^ (k1 i) *
              ((ln4 (C := C))⁻¹ : (A01 C)ˣ).1 ^ d) * (lmu.toRingHom (uA0 (C := C))) ^ d =
              ((ln4 (C := C))⁻¹ : (A01 C)ˣ).1 ^ (k1 i) := by
            apply Subtype.ext; change ((mon C (-1) 0) ^ k1 i * (mon C (-1) 0) ^ d) * (mon C 1 0) ^ d = (mon C (-1) 0) ^ k1 i
            rw [mul_assoc, ← mul_pow, lnr]; simp [lnu]
          rw [h1]; exact h1_01 i)
      (by rw [F.lm4.map_smul, F.lm0.map_smul, h1_02 i, smul_smul, smul_smul]
          congr 1; apply Subtype.ext
          change (mon C 1 (-1)) ^ d * (mon C 0 (-1)) ^ k1 i = (mon C 0 (-1)) ^ K * (mon C 1 0) ^ d
          rw [← hK, lnt, lnt, lnt, lnt, lnr, lnr]; congr 1 <;> push_cast <;> ring)
      (by rw [F.lm5.map_smul, map_pow, smul_smul, ← hK, pow_add]
          have h1 : ((lod (C := C)).1 ^ k1 i * (lod (C := C)).1 ^ d) * (lmA.toRingHom (ln6 (C := C))) ^ d =
              (lod (C := C)).1 ^ k1 i := by
            apply Subtype.ext; change ((mon C (-1) 1) ^ k1 i * (mon C (-1) 1) ^ d) * (mon C 1 (-1)) ^ d = (mon C (-1) 1) ^ k1 i
            rw [mul_assoc, ← mul_pow, lnr]; simp [lnu]
          rw [h1]; exact h1_12 i)
  let φ2 : Fin n2 → llo.Hom (llj C (-(K : ℤ))) F := fun i =>
    let d := K - k2 i
    have hK : k2 i + d = K := Nat.add_sub_cancel' (le_trans (Finset.le_sup (Finset.mem_univ i))
      (le_trans (le_max_right _ _) (le_max_right _ _)))
    lmr K ((vA0 (C := C)) ^ d • s20 i) ((lob (C := C)) ^ d • s21 i) (g2 i)
      (by rw [F.lm2.map_smul, F.lmZ.map_smul, h2_01 i, smul_smul, smul_smul]
          congr 1; apply Subtype.ext
          change (mon C (-1) 1) ^ d * (mon C (-1) 0) ^ k2 i = (mon C (-1) 0) ^ K * (mon C 0 1) ^ d
          rw [← hK, lnt, lnt, lnt, lnt, lnr, lnr]; congr 1 <;> push_cast <;> ring)
      (by rw [F.lm0.map_smul, map_pow, smul_smul, ← hK, pow_add]
          have h1 : (((loa (C := C))⁻¹ : (A02 C)ˣ).1 ^ k2 i *
              ((loa (C := C))⁻¹ : (A02 C)ˣ).1 ^ d) * (lmv.toRingHom (vA0 (C := C))) ^ d =
              ((loa (C := C))⁻¹ : (A02 C)ˣ).1 ^ k2 i := by
            apply Subtype.ext; change ((mon C 0 (-1)) ^ k2 i * (mon C 0 (-1)) ^ d) * (mon C 0 1) ^ d = (mon C 0 (-1)) ^ k2 i
            rw [mul_assoc, ← mul_pow, lnr]; simp [lnu]
          rw [h1]; exact h2_02 i)
      (by rw [F.lm3.map_smul, map_pow, h2_12 i, smul_smul]
          congr 1; apply Subtype.ext; change (mon C (-1) 1) ^ d * (mon C (-1) 1) ^ (k2 i) = (mon C (-1) 1) ^ K
          rw [← pow_add, add_comm, hK])
  let φall : Fin (n0 + n1 + n2) → llo.Hom (llj C (-(K : ℤ))) F :=
    Fin.addCases (Fin.addCases φ0 φ1) φ2
  let Φ := lnK φall
  refine ⟨n0 + n1 + n2, K, Φ, Φ.lnT ?_ ?_ ?_⟩
  ·
    have hgen : ∀ i : Fin n0, g0 i ∈ LinearMap.range Φ.f0 := fun i => by
      let idx : Fin (n0 + n1 + n2) := Fin.castAdd n2 (Fin.castAdd n1 i)
      let e0 : (llj C (-(K : ℤ))).M0 := ⟨mon C 0 0, fun p hp => by
        have := Finset.mem_singleton.mp (Finsupp.support_single_subset hp); rw [this]; exact ⟨le_rfl, le_rfl⟩⟩
      let e : Fin (n0 + n1 + n2) → (llj C (-(K : ℤ))).M0 := fun j => if j = idx then e0 else 0
      refine ⟨e, ?_⟩
      change ∑ j, (φall j).f0 (e j) = g0 i
      rw [Finset.sum_eq_single idx (fun j _ hne => by simp only [e, hne, ↓reduceIte, map_zero])
        (fun h => absurd (Finset.mem_univ _) h)]
      simp only [e, ↓reduceIte, φall, idx, Fin.addCases_left]
      change (1 : A0 C) • g0 i = g0 i; exact one_smul _ _
    intro y
    have hy : y ∈ Submodule.span (A0 C) (Set.range g0) := by rw [hg0]; trivial
    exact Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hgen i) hy
  ·
    have hgen : ∀ i : Fin n1, g1 i ∈ LinearMap.range Φ.f1 := fun i => by
      let idx : Fin (n0 + n1 + n2) := Fin.castAdd n2 (Fin.natAdd n0 i)
      let e1 : (llj C (-(K : ℤ))).M1 := ⟨mon C (-(K : ℤ)) 0, fun p hp => by
        have := Finset.mem_singleton.mp (Finsupp.support_single_subset hp); rw [this]; exact ⟨by omega, le_rfl⟩⟩
      let e : Fin (n0 + n1 + n2) → (llj C (-(K : ℤ))).M1 := fun j => if j = idx then e1 else 0
      refine ⟨e, ?_⟩
      change ∑ j, (φall j).f1 (e j) = g1 i
      rw [Finset.sum_eq_single idx (fun j _ hne => by simp only [e, hne, ↓reduceIte, map_zero])
        (fun h => absurd (Finset.mem_univ _) h)]
      simp only [e, ↓reduceIte, φall, idx, Fin.addCases_left, Fin.addCases_right]
      convert one_smul (A1 C) (g1 i)
      change (⟨mon C (K : ℤ) 0 * mon C (-(K : ℤ)) 0, _⟩ : A1 C) • g1 i = (1 : A1 C) • g1 i
      congr 1; apply Subtype.ext; change mon C (K : ℤ) 0 * mon C (-(K : ℤ)) 0 = 1; rw [lnr]; simp [lnu]
    intro y
    have hy : y ∈ Submodule.span (A1 C) (Set.range g1) := by rw [hg1]; trivial
    exact Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hgen i) hy
  ·
    have hgen : ∀ i : Fin n2, g2 i ∈ LinearMap.range Φ.f2 := fun i => by
      let idx : Fin (n0 + n1 + n2) := Fin.natAdd (n0 + n1) i
      let e2 : (llj C (-(K : ℤ))).M2 := ⟨mon C 0 (-(K : ℤ)), fun p hp => by
        have := Finset.mem_singleton.mp (Finsupp.support_single_subset hp); rw [this]; exact ⟨by omega, le_rfl⟩⟩
      let e : Fin (n0 + n1 + n2) → (llj C (-(K : ℤ))).M2 := fun j => if j = idx then e2 else 0
      refine ⟨e, ?_⟩
      change ∑ j, (φall j).f2 (e j) = g2 i
      rw [Finset.sum_eq_single idx (fun j _ hne => by simp only [e, hne, ↓reduceIte, map_zero])
        (fun h => absurd (Finset.mem_univ _) h)]
      simp only [e, ↓reduceIte, φall, idx, Fin.addCases_right]
      convert one_smul (A2 C) (g2 i)
      change (⟨mon C 0 (K : ℤ) * mon C 0 (-(K : ℤ)), _⟩ : A2 C) • g2 i = (1 : A2 C) • g2 i
      congr 1; apply Subtype.ext; change mon C 0 (K : ℤ) * mon C 0 (-(K : ℤ)) = 1; rw [lnr]; simp [lnu]
    intro y
    have hy : y ∈ Submodule.span (A2 C) (Set.range g2) := by rw [hg2]; trivial
    exact Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hgen i) hy
theorem lmn (F : llo C) : FiniteDimensional C (llo.H2 F) := by
  obtain ⟨n, k, φ, hφ⟩ := lmb F
  let E := llo.lnI φ hφ
  have := lmp (C := C) n (-(k : ℤ))
  exact Module.Finite.of_surjective (llo.lk9 E.π) (llo.H2_π_surj E)
theorem lml (F : llo C) : FiniteDimensional C (llo.H1 F) := by
  obtain ⟨n, k, φ, hφ⟩ := lmb F
  let E := llo.lnI φ hφ
  have := lmm (C := C) n (-(k : ℤ))
  have := lmn (llo.lmO φ)
  exact llo.lmq (llo.lk8 E.π) (llo.llS E) (llo.ll8 E)
theorem lmh (F : llo C) : FiniteDimensional C (llo.H0 F) := by
  obtain ⟨n, k, φ, hφ⟩ := lmb F
  let E := llo.lnI φ hφ
  have := lmj (C := C) n (-(k : ℤ))
  have := lml (llo.lmO φ)
  exact llo.lmq (llo.lk7 E.π) (llo.llO E) (llo.ll5 E)
theorem llw {A B D : llo C} (E : llo.SES A B D) :
    llo.chi B = llo.chi A + llo.chi D := by
  have := lmh A; have := lml A; have := lmn A
  have := lmh B; have := lml B; have := lmn B
  have := lmh D; have := lml D; have := lmn D
  exact llo.llw E
end SerreFiniteness
end
end lln
