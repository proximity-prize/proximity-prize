import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Data.Int.Interval
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.Noetherian.Defs

set_option Elab.async false
set_option autoImplicit false

/-!
# Concrete 3-Chart Cech Cohomology & Serre Finiteness on `ℙ²` (`P2CechCore7000.lean`)

Provides a completely elementary, zero-syzygy, zero-category-theory formalization of:
1. The 2-variable Laurent algebra `Laur2 C = AddMonoidAlgebra C (ℤ × ℤ)` and the 7 chart
   subalgebras `A0, A1, A2, A01, A02, A12, A012` of the standard affine cover `{U₀, U₁, U₂}`
   of `ℙ²_C`, with `IsNoetherianRing (A0 C)`, `IsNoetherianRing (A1 C)`, `IsNoetherianRing (A2 C)`.
2. Concrete 3-chart coherent sheaves `P2Coh C` with single-element away-localization axioms
   `IsAwayLoc`, morphisms `P2Coh.Hom`, kernels `kerCoh`, and short exact sequences `P2Coh.SES`.
3. The 3-term Cech complex `C⁰ → C¹ → C²`, cohomology `H⁰, H¹, H²`, the 9-term long exact
   sequence of a short exact sequence, 2-out-of-3 finite-dimensionality, and additivity of
   Euler characteristic `χ(F) = h⁰(F) - h¹(F) + h²(F)`.
4. Explicit monomial cohomology of `O_P2 C m` (`H¹(O(m)) = 0`, `FiniteDimensional C (H⁰(O(m)))`,
   `FiniteDimensional C (H²(O(m)))`) via direct case analysis on the 8 truth-value combinations
   of `(i ≥ 0, j ≥ 0, i + j ≤ m)`.
5. Serre twisting surjection `⊕ O(-k) ↠ F` and 15-line descending-induction Serre finiteness
   `∀ F : P2Coh C, FiniteDimensional C (H⁰ F) ∧ FiniteDimensional C (H¹ F) ∧ FiniteDimensional C (H² F)`.
-/

namespace P2CechCore7000

noncomputable section

/-! ## Section 1: Laurent Algebra `Laur2 C` & Standard 7 Chart Subalgebras of `ℙ²` -/

section Laur2Charts

variable (C : Type*) [Field C]

/-- The 2-variable Laurent polynomial algebra `C[u, u⁻¹, v, v⁻¹] = AddMonoidAlgebra C (ℤ × ℤ)`. -/
abbrev Laur2 := AddMonoidAlgebra C (ℤ × ℤ)

/-- The monomial `u^i v^j ∈ Laur2 C`. -/
def mon (i j : ℤ) : Laur2 C := AddMonoidAlgebra.single (i, j) (1 : C)

variable {C}

lemma mon_zero_zero : mon C 0 0 = 1 := rfl

lemma mon_mul (i₁ j₁ i₂ j₂ : ℤ) : mon C i₁ j₁ * mon C i₂ j₂ = mon C (i₁ + i₂) (j₁ + j₂) := by
  unfold mon
  rw [AddMonoidAlgebra.single_mul_single, one_mul]
  rfl

lemma mon_pow (i j : ℤ) (n : ℕ) : (mon C i j) ^ n = mon C (n * i) (n * j) := by
  induction n with
  | zero => simp [mon_zero_zero]
  | succ k ih =>
    rw [pow_succ, ih, mon_mul]
    congr 1 <;> push_cast <;> ring

lemma mon_mul_neg (i j : ℤ) : mon C i j * mon C (-i) (-j) = 1 := by
  rw [mon_mul, add_neg_cancel, add_neg_cancel, mon_zero_zero]

lemma isUnit_mon (i j : ℤ) : IsUnit (mon C i j) :=
  isUnit_iff_exists_inv.mpr ⟨mon C (-i) (-j), mon_mul_neg i j⟩

lemma mon_ne_zero (i j : ℤ) : mon C i j ≠ 0 := (isUnit_mon i j).ne_zero

lemma mul_mon_coeff (f : Laur2 C) (i j a b : ℤ) :
    (mon C i j * f).coeff (a, b) = f.coeff (a - i, b - j) := by
  unfold mon
  rw [AddMonoidAlgebra.coeff_single_mul_eq_mul_coeff (m₂ := (a - i, b - j)) (fun x _ => by
    constructor
    · intro h; ext
      · have := congr_arg Prod.fst h; dsimp at this; omega
      · have := congr_arg Prod.snd h; dsimp at this; omega
    · rintro rfl; ext <;> dsimp <;> omega), one_mul]

/-- Filter coefficients of `f : Laur2 C` by a decidable predicate on exponents `ℤ × ℤ`. -/
def laurFilter (P : ℤ × ℤ → Prop) [DecidablePred P] (f : Laur2 C) : Laur2 C :=
  AddMonoidAlgebra.ofCoeff (f.coeff.filter P)

@[simp]
lemma laurFilter_coeff (P : ℤ × ℤ → Prop) [DecidablePred P] (f : Laur2 C) (p : ℤ × ℤ) :
    (laurFilter P f).coeff p = if P p then f.coeff p else 0 := by
  change (f.coeff.filter P) p = _
  exact Finsupp.filter_apply P f.coeff p

/-- Subalgebra of `Laur2 C` supported on an additive submonoid predicate `P : ℤ × ℤ → Prop`. -/
def coneSubalg (P : ℤ × ℤ → Prop) (h0 : P (0, 0))
    (hadd : ∀ p q, P p → P q → P (p + q)) : Subalgebra C (Laur2 C) where
  carrier := {f : Laur2 C | ∀ p ∈ f.coeff.support, P p}
  mul_mem' := by
    intro f g hf hg p hp
    have hmem := AddMonoidAlgebra.support_coeff_mul_subset f g hp
    rw [Finset.mem_add] at hmem
    obtain ⟨x, hx, y, hy, rfl⟩ := hmem
    exact hadd x y (hf x hx) (hg y hy)
  one_mem' := by
    intro p hp
    have h1 : (1 : Laur2 C).coeff = Finsupp.single (0, 0) (1 : C) := rfl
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
    have h1 : (algebraMap C (Laur2 C) c).coeff = Finsupp.single (0, 0) c := rfl
    rw [h1] at hp
    have : p = (0, 0) := Finset.mem_singleton.mp (Finsupp.support_single_subset hp)
    rwa [this]

variable (C)

/-- Chart `U₀`: `A0 = C[u, v]` (`i ≥ 0, j ≥ 0`). -/
def A0 : Subalgebra C (Laur2 C) :=
  coneSubalg (fun p => 0 ≤ p.1 ∧ 0 ≤ p.2) ⟨le_rfl, le_rfl⟩
    (fun _ _ hp hq => ⟨add_nonneg hp.1 hq.1, add_nonneg hp.2 hq.2⟩)

/-- Chart `U₁`: `A1 = C[u⁻¹, v/u]` (`i + j ≤ 0, j ≥ 0`). -/
def A1 : Subalgebra C (Laur2 C) :=
  coneSubalg (fun p => p.1 + p.2 ≤ 0 ∧ 0 ≤ p.2) ⟨by omega, le_rfl⟩
    (fun _ _ hp hq => ⟨by dsimp; omega, add_nonneg hp.2 hq.2⟩)

/-- Chart `U₂`: `A2 = C[v⁻¹, u/v]` (`i + j ≤ 0, i ≥ 0`). -/
def A2 : Subalgebra C (Laur2 C) :=
  coneSubalg (fun p => p.1 + p.2 ≤ 0 ∧ 0 ≤ p.1) ⟨by omega, le_rfl⟩
    (fun _ _ hp hq => ⟨by dsimp; omega, add_nonneg hp.2 hq.2⟩)

/-- Overlap `U₀ ∩ U₁`: `A01 = C[u, u⁻¹, v]` (`j ≥ 0`). -/
def A01 : Subalgebra C (Laur2 C) :=
  coneSubalg (fun p => 0 ≤ p.2) le_rfl (fun _ _ hp hq => add_nonneg hp hq)

/-- Overlap `U₀ ∩ U₂`: `A02 = C[u, v, v⁻¹]` (`i ≥ 0`). -/
def A02 : Subalgebra C (Laur2 C) :=
  coneSubalg (fun p => 0 ≤ p.1) le_rfl (fun _ _ hp hq => add_nonneg hp hq)

/-- Overlap `U₁ ∩ U₂`: `A12 = C[u⁻¹, v/u, u/v]` (`i + j ≤ 0`). -/
def A12 : Subalgebra C (Laur2 C) :=
  coneSubalg (fun p => p.1 + p.2 ≤ 0) (by omega) (fun _ _ hp hq => by dsimp; omega)

variable {C}

lemma mon_mem_A0 {i j : ℤ} (hi : 0 ≤ i) (hj : 0 ≤ j) : mon C i j ∈ A0 C := by
  intro p hp
  have : p = (i, j) := Finset.mem_singleton.mp (Finsupp.support_single_subset hp)
  rw [this]; exact ⟨hi, hj⟩

lemma mon_mem_A1 {i j : ℤ} (hij : i + j ≤ 0) (hj : 0 ≤ j) : mon C i j ∈ A1 C := by
  intro p hp
  have : p = (i, j) := Finset.mem_singleton.mp (Finsupp.support_single_subset hp)
  rw [this]; exact ⟨hij, hj⟩

lemma mon_mem_A2 {i j : ℤ} (hij : i + j ≤ 0) (hi : 0 ≤ i) : mon C i j ∈ A2 C := by
  intro p hp
  have : p = (i, j) := Finset.mem_singleton.mp (Finsupp.support_single_subset hp)
  rw [this]; exact ⟨hij, hi⟩

lemma mon_mem_A01 {i j : ℤ} (hj : 0 ≤ j) : mon C i j ∈ A01 C := by
  intro p hp
  have : p = (i, j) := Finset.mem_singleton.mp (Finsupp.support_single_subset hp)
  rw [this]; exact hj

lemma mon_mem_A02 {i j : ℤ} (hi : 0 ≤ i) : mon C i j ∈ A02 C := by
  intro p hp
  have : p = (i, j) := Finset.mem_singleton.mp (Finsupp.support_single_subset hp)
  rw [this]; exact hi

lemma mon_mem_A12 {i j : ℤ} (hij : i + j ≤ 0) : mon C i j ∈ A12 C := by
  intro p hp
  have : p = (i, j) := Finset.mem_singleton.mp (Finsupp.support_single_subset hp)
  rw [this]; exact hij

-- Standard transition elements on the 3 charts and 3 overlaps
def uA0 : A0 C := ⟨mon C 1 0, mon_mem_A0 (by omega) le_rfl⟩
def vA0 : A0 C := ⟨mon C 0 1, mon_mem_A0 le_rfl (by omega)⟩
def uInvA1 : A1 C := ⟨mon C (-1) 0, mon_mem_A1 (by omega) le_rfl⟩
def vuA1 : A1 C := ⟨mon C (-1) 1, mon_mem_A1 (by omega) (by omega)⟩
def vInvA2 : A2 C := ⟨mon C 0 (-1), mon_mem_A2 (by omega) le_rfl⟩
def uvA2 : A2 C := ⟨mon C 1 (-1), mon_mem_A2 (by omega) (by omega)⟩
def vA01 : A01 C := ⟨mon C 0 1, mon_mem_A01 (by omega)⟩
def uA02 : A02 C := ⟨mon C 1 0, mon_mem_A02 (by omega)⟩
def uInvA12 : A12 C := ⟨mon C (-1) 0, mon_mem_A12 (by omega)⟩

-- Subalgebra inclusions among the 7 charts
lemma A0_le_A01 : A0 C ≤ A01 C := fun _ hf p hp => (hf p hp).2
lemma A1_le_A01 : A1 C ≤ A01 C := fun _ hf p hp => (hf p hp).2
lemma A0_le_A02 : A0 C ≤ A02 C := fun _ hf p hp => (hf p hp).1
lemma A2_le_A02 : A2 C ≤ A02 C := fun _ hf p hp => (hf p hp).2
lemma A1_le_A12 : A1 C ≤ A12 C := fun _ hf p hp => (hf p hp).1
lemma A2_le_A12 : A2 C ≤ A12 C := fun _ hf p hp => (hf p hp).1

def inc0_01 : A0 C →ₐ[C] A01 C := Subalgebra.inclusion A0_le_A01
def inc1_01 : A1 C →ₐ[C] A01 C := Subalgebra.inclusion A1_le_A01
def inc0_02 : A0 C →ₐ[C] A02 C := Subalgebra.inclusion A0_le_A02
def inc2_02 : A2 C →ₐ[C] A02 C := Subalgebra.inclusion A2_le_A02
def inc1_12 : A1 C →ₐ[C] A12 C := Subalgebra.inclusion A1_le_A12
def inc2_12 : A2 C →ₐ[C] A12 C := Subalgebra.inclusion A2_le_A12
def inc01_012 : A01 C →ₐ[C] Laur2 C := (A01 C).val
def inc02_012 : A02 C →ₐ[C] Laur2 C := (A02 C).val
def inc12_012 : A12 C →ₐ[C] Laur2 C := (A12 C).val

-- Units on pairwise overlaps
def uUnit01 : (A01 C)ˣ :=
  ⟨⟨mon C 1 0, mon_mem_A01 le_rfl⟩, ⟨mon C (-1) 0, mon_mem_A01 le_rfl⟩,
    Subtype.ext (mon_mul_neg 1 0), Subtype.ext (by change mon C (-1) 0 * mon C 1 0 = 1; rw [mon_mul]; simp [mon_zero_zero])⟩

def vUnit02 : (A02 C)ˣ :=
  ⟨⟨mon C 0 1, mon_mem_A02 le_rfl⟩, ⟨mon C 0 (-1), mon_mem_A02 le_rfl⟩,
    Subtype.ext (mon_mul_neg 0 1), Subtype.ext (by change mon C 0 (-1) * mon C 0 1 = 1; rw [mon_mul]; simp [mon_zero_zero])⟩

def vuUnit12 : (A12 C)ˣ :=
  ⟨⟨mon C (-1) 1, mon_mem_A12 (by omega)⟩, ⟨mon C 1 (-1), mon_mem_A12 (by omega)⟩,
    Subtype.ext (by change mon C (-1) 1 * mon C 1 (-1) = 1; rw [mon_mul]; simp [mon_zero_zero]),
    Subtype.ext (by change mon C 1 (-1) * mon C (-1) 1 = 1; rw [mon_mul]; simp [mon_zero_zero])⟩

def uUnit012 : (Laur2 C)ˣ :=
  ⟨mon C 1 0, mon C (-1) 0, mon_mul_neg 1 0, by rw [mon_mul]; simp [mon_zero_zero]⟩

def vUnit012 : (Laur2 C)ˣ :=
  ⟨mon C 0 1, mon C 0 (-1), mon_mul_neg 0 1, by rw [mon_mul]; simp [mon_zero_zero]⟩

lemma A0_eq_adjoin : A0 C = Algebra.adjoin C ({mon C 1 0, mon C 0 1} : Set (Laur2 C)) := by
  apply le_antisymm
  · intro f hf
    rw [← AddMonoidAlgebra.sum_coeff_single f, Finsupp.sum]
    refine (Algebra.adjoin C _).sum_mem fun p hp => ?_
    have ⟨h1, h2⟩ := hf p hp
    have hsmul : AddMonoidAlgebra.single p (f.coeff p) =
        algebraMap C (Laur2 C) (f.coeff p) * (mon C 1 0 ^ p.1.toNat * mon C 0 1 ^ p.2.toNat) := by
      rw [mon_pow, mon_pow, mon_mul]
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
    · exact mon_mem_A0 (by omega) le_rfl
    · exact mon_mem_A0 le_rfl (by omega)

lemma A1_eq_adjoin : A1 C = Algebra.adjoin C ({mon C (-1) 0, mon C (-1) 1} : Set (Laur2 C)) := by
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
        algebraMap C (Laur2 C) (f.coeff p) * (mon C (-1) 0 ^ a * mon C (-1) 1 ^ b) := by
      rw [mon_pow, mon_pow, mon_mul]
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
    · exact mon_mem_A1 (by omega) le_rfl
    · exact mon_mem_A1 (by omega) (by omega)

lemma A2_eq_adjoin : A2 C = Algebra.adjoin C ({mon C 0 (-1), mon C 1 (-1)} : Set (Laur2 C)) := by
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
        algebraMap C (Laur2 C) (f.coeff p) * (mon C 0 (-1) ^ a * mon C 1 (-1) ^ b) := by
      rw [mon_pow, mon_pow, mon_mul]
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
    · exact mon_mem_A2 (by omega) le_rfl
    · exact mon_mem_A2 (by omega) (by omega)

instance instFiniteTypeA0 : Algebra.FiniteType C (A0 C) := by
  rw [A0_eq_adjoin]; exact Algebra.FiniteType.adjoin_of_finite (Set.toFinite _)

instance instFiniteTypeA1 : Algebra.FiniteType C (A1 C) := by
  rw [A1_eq_adjoin]; exact Algebra.FiniteType.adjoin_of_finite (Set.toFinite _)

instance instFiniteTypeA2 : Algebra.FiniteType C (A2 C) := by
  rw [A2_eq_adjoin]; exact Algebra.FiniteType.adjoin_of_finite (Set.toFinite _)

instance instIsNoetherianRingA0 : IsNoetherianRing (A0 C) := Algebra.FiniteType.isNoetherianRing C (A0 C)
instance instIsNoetherianRingA1 : IsNoetherianRing (A1 C) := Algebra.FiniteType.isNoetherianRing C (A1 C)
instance instIsNoetherianRingA2 : IsNoetherianRing (A2 C) := Algebra.FiniteType.isNoetherianRing C (A2 C)

end Laur2Charts

/-! ## Section 2: Single-Element Localization Axiom `IsAwayLoc` & Coherent Sheaf `P2Coh C` -/

section P2CohDef

/-- Elementary characterization of `N ≅ M[1/s]` for a map `f : M → N` along `i : R →+* S`:
`f` is `R`-linear, every element of `N` clears into `f(M)` by `(i s)^n`, and `ker f` is `s`-torsion. -/
structure IsAwayLoc {R S : Type*} [CommRing R] [CommRing S]
    {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module S N]
    (i : R →+* S) (s : R) (f : M → N) : Prop where
  map_smul : ∀ (a : R) (x : M), f (a • x) = i a • f x
  surj : ∀ y : N, ∃ (n : ℕ) (x : M), f x = (i s) ^ n • y
  ker : ∀ x : M, f x = 0 → ∃ n : ℕ, s ^ n • x = 0

/-- A coherent sheaf on `ℙ²_C` presented on the standard 3-chart affine cover `{U₀, U₁, U₂}`
together with its pairwise overlaps `{U₀₁, U₀₂, U₁₂}` and triple overlap `U₀₁₂`. -/
structure P2Coh.{u, v} (C : Type u) [Field C] where
  M0 : Type v
  M1 : Type v
  M2 : Type v
  M01 : Type v
  M02 : Type v
  M12 : Type v
  M012 : Type v
  [ag0 : AddCommGroup M0]
  [ag1 : AddCommGroup M1]
  [ag2 : AddCommGroup M2]
  [ag01 : AddCommGroup M01]
  [ag02 : AddCommGroup M02]
  [ag12 : AddCommGroup M12]
  [ag012 : AddCommGroup M012]
  [modC0 : Module C M0]
  [modC1 : Module C M1]
  [modC2 : Module C M2]
  [modC01 : Module C M01]
  [modC02 : Module C M02]
  [modC12 : Module C M12]
  [modC012 : Module C M012]
  [mod0 : Module (A0 C) M0]
  [mod1 : Module (A1 C) M1]
  [mod2 : Module (A2 C) M2]
  [mod01 : Module (A01 C) M01]
  [mod02 : Module (A02 C) M02]
  [mod12 : Module (A12 C) M12]
  [mod012 : Module (Laur2 C) M012]
  [tower0 : IsScalarTower C (A0 C) M0]
  [tower1 : IsScalarTower C (A1 C) M1]
  [tower2 : IsScalarTower C (A2 C) M2]
  [tower01 : IsScalarTower C (A01 C) M01]
  [tower02 : IsScalarTower C (A02 C) M02]
  [tower12 : IsScalarTower C (A12 C) M12]
  [tower012 : IsScalarTower C (Laur2 C) M012]
  [fin0 : Module.Finite (A0 C) M0]
  [fin1 : Module.Finite (A1 C) M1]
  [fin2 : Module.Finite (A2 C) M2]
  r0_01 : M0 →ₗ[C] M01
  r1_01 : M1 →ₗ[C] M01
  r0_02 : M0 →ₗ[C] M02
  r2_02 : M2 →ₗ[C] M02
  r1_12 : M1 →ₗ[C] M12
  r2_12 : M2 →ₗ[C] M12
  r01_012 : M01 →ₗ[C] M012
  r02_012 : M02 →ₗ[C] M012
  r12_012 : M12 →ₗ[C] M012
  loc0_01 : IsAwayLoc (inc0_01 (C := C)).toRingHom uA0 r0_01
  loc1_01 : IsAwayLoc (inc1_01 (C := C)).toRingHom uInvA1 r1_01
  loc0_02 : IsAwayLoc (inc0_02 (C := C)).toRingHom vA0 r0_02
  loc2_02 : IsAwayLoc (inc2_02 (C := C)).toRingHom vInvA2 r2_02
  loc1_12 : IsAwayLoc (inc1_12 (C := C)).toRingHom vuA1 r1_12
  loc2_12 : IsAwayLoc (inc2_12 (C := C)).toRingHom uvA2 r2_12
  loc01_012 : IsAwayLoc (inc01_012 (C := C)).toRingHom vA01 r01_012
  loc02_012 : IsAwayLoc (inc02_012 (C := C)).toRingHom uA02 r02_012
  loc12_012 : IsAwayLoc (inc12_012 (C := C)).toRingHom uInvA12 r12_012
  comm0 : ∀ x : M0, r01_012 (r0_01 x) = r02_012 (r0_02 x)
  comm1 : ∀ x : M1, r01_012 (r1_01 x) = r12_012 (r1_12 x)
  comm2 : ∀ x : M2, r02_012 (r2_02 x) = r12_012 (r2_12 x)

attribute [instance] P2Coh.ag0 P2Coh.ag1 P2Coh.ag2 P2Coh.ag01 P2Coh.ag02 P2Coh.ag12 P2Coh.ag012
  P2Coh.modC0 P2Coh.modC1 P2Coh.modC2 P2Coh.modC01 P2Coh.modC02 P2Coh.modC12 P2Coh.modC012
  P2Coh.mod0 P2Coh.mod1 P2Coh.mod2 P2Coh.mod01 P2Coh.mod02 P2Coh.mod12 P2Coh.mod012
  P2Coh.tower0 P2Coh.tower1 P2Coh.tower2 P2Coh.tower01 P2Coh.tower02 P2Coh.tower12 P2Coh.tower012
  P2Coh.fin0 P2Coh.fin1 P2Coh.fin2

namespace P2Coh

variable {C : Type*} [Field C]

/-- Morphism of 3-chart coherent sheaves on `ℙ²_C`. -/
structure Hom (F G : P2Coh C) where
  f0 : F.M0 →ₗ[A0 C] G.M0
  f1 : F.M1 →ₗ[A1 C] G.M1
  f2 : F.M2 →ₗ[A2 C] G.M2
  f01 : F.M01 →ₗ[A01 C] G.M01
  f02 : F.M02 →ₗ[A02 C] G.M02
  f12 : F.M12 →ₗ[A12 C] G.M12
  f012 : F.M012 →ₗ[Laur2 C] G.M012
  comm0_01 : ∀ x, f01 (F.r0_01 x) = G.r0_01 (f0 x)
  comm1_01 : ∀ x, f01 (F.r1_01 x) = G.r1_01 (f1 x)
  comm0_02 : ∀ x, f02 (F.r0_02 x) = G.r0_02 (f0 x)
  comm2_02 : ∀ x, f02 (F.r2_02 x) = G.r2_02 (f2 x)
  comm1_12 : ∀ x, f12 (F.r1_12 x) = G.r1_12 (f1 x)
  comm2_12 : ∀ x, f12 (F.r2_12 x) = G.r2_12 (f2 x)
  comm01_012 : ∀ x, f012 (F.r01_012 x) = G.r01_012 (f01 x)
  comm02_012 : ∀ x, f012 (F.r02_012 x) = G.r02_012 (f02 x)
  comm12_012 : ∀ x, f012 (F.r12_012 x) = G.r12_012 (f12 x)

/-- Surjectivity on all 7 opens (in fact implied by surjectivity on `U₀, U₁, U₂`). -/
structure Hom.Surjective {F G : P2Coh C} (φ : Hom F G) : Prop where
  s0 : Function.Surjective φ.f0
  s1 : Function.Surjective φ.f1
  s2 : Function.Surjective φ.f2
  s01 : Function.Surjective φ.f01
  s02 : Function.Surjective φ.f02
  s12 : Function.Surjective φ.f12
  s012 : Function.Surjective φ.f012

/-- Helper: if `φ_M : M₁ → M₂` is surjective and `N₁, N₂` are away-localizations at `s` with `i s` a unit in `S`,
then `φ_N : N₁ → N₂` is surjective! -/
lemma surj_of_awayLoc {R S : Type*} [CommRing R] [CommRing S]
    {M₁ M₂ N₁ N₂ : Type*} [AddCommGroup M₁] [AddCommGroup M₂] [AddCommGroup N₁] [AddCommGroup N₂]
    [Module R M₁] [Module R M₂] [Module S N₁] [Module S N₂]
    {i : R →+* S} {s : R} (his : IsUnit (i s))
    {r₁ : M₁ → N₁} {r₂ : M₂ → N₂}
    (_h1 : IsAwayLoc i s r₁) (h2 : IsAwayLoc i s r₂)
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

lemma Hom.surjective_of_charts {F G : P2Coh C} (φ : Hom F G)
    (h0 : Function.Surjective φ.f0) (h1 : Function.Surjective φ.f1) (h2 : Function.Surjective φ.f2) :
    φ.Surjective := by
  have h01 : Function.Surjective φ.f01 :=
    surj_of_awayLoc (uUnit01 (C := C)).isUnit F.loc0_01 G.loc0_01 φ.comm0_01 h0
  have h02 : Function.Surjective φ.f02 :=
    surj_of_awayLoc (vUnit02 (C := C)).isUnit F.loc0_02 G.loc0_02 φ.comm0_02 h0
  have h12 : Function.Surjective φ.f12 :=
    surj_of_awayLoc (vuUnit12 (C := C)).isUnit F.loc1_12 G.loc1_12 φ.comm1_12 h1
  have h012 : Function.Surjective φ.f012 :=
    surj_of_awayLoc (vUnit012 (C := C)).isUnit F.loc01_012 G.loc01_012 φ.comm01_012 h01
  exact ⟨h0, h1, h2, h01, h02, h12, h012⟩

private def kerRes {C R S : Type*} [Field C] [CommRing R] [CommRing S]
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

/-- Helper: away-localization passes to kernels of `P2Coh` morphisms. -/
lemma ker_awayLoc {C R S : Type*} [Field C] [CommRing R] [CommRing S]
    {M₁ M₂ N₁ N₂ : Type*} [AddCommGroup M₁] [AddCommGroup M₂] [AddCommGroup N₁] [AddCommGroup N₂]
    [Module C M₁] [Module C M₂] [Module C N₁] [Module C N₂]
    [Module R M₁] [Module R M₂] [Module S N₁] [Module S N₂]
    [Algebra C R] [Algebra C S]
    [IsScalarTower C R M₁] [IsScalarTower C S N₁]
    {i : R →+* S} {s : R}
    {r₁ : M₁ →ₗ[C] N₁} {r₂ : M₂ →ₗ[C] N₂}
    (h1 : IsAwayLoc i s r₁) (h2 : IsAwayLoc i s r₂)
    {fM : M₁ →ₗ[R] M₂} {fN : N₁ →ₗ[S] N₂}
    (hcomm : ∀ x, fN (r₁ x) = r₂ (fM x)) :
    IsAwayLoc i s (kerRes r₁ r₂ fM fN hcomm) := by
  refine ⟨fun a x => Subtype.ext (h1.map_smul a x.1), fun y => ?_, fun x hx => ?_⟩
  · obtain ⟨n, x, hx⟩ := h1.surj y.1
    have h0 : r₂ (fM x) = 0 := by rw [← hcomm, hx, map_smul, LinearMap.mem_ker.mp y.2, smul_zero]
    obtain ⟨m, hm⟩ := h2.ker (fM x) h0
    refine ⟨m + n, ⟨s ^ m • x, by rw [LinearMap.mem_ker, map_smul, hm]⟩, Subtype.ext ?_⟩
    change r₁ (s ^ m • x) = (i s) ^ (m + n) • y.1
    rw [h1.map_smul, map_pow, hx, smul_smul, ← pow_add]
  · obtain ⟨n, hn⟩ := h1.ker x.1 (congr_arg Subtype.val hx)
    exact ⟨n, Subtype.ext hn⟩

/-- Kernel coherent sheaf `ker φ : P2Coh C` of any morphism `φ : Hom F G`. -/
def kerCoh {F G : P2Coh C} (φ : Hom F G) : P2Coh C where
  M0 := LinearMap.ker φ.f0
  M1 := LinearMap.ker φ.f1
  M2 := LinearMap.ker φ.f2
  M01 := LinearMap.ker φ.f01
  M02 := LinearMap.ker φ.f02
  M12 := LinearMap.ker φ.f12
  M012 := LinearMap.ker φ.f012
  fin0 := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian (LinearMap.ker φ.f0))
  fin1 := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian (LinearMap.ker φ.f1))
  fin2 := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian (LinearMap.ker φ.f2))
  r0_01 := kerRes F.r0_01 G.r0_01 φ.f0 φ.f01 φ.comm0_01
  r1_01 := kerRes F.r1_01 G.r1_01 φ.f1 φ.f01 φ.comm1_01
  r0_02 := kerRes F.r0_02 G.r0_02 φ.f0 φ.f02 φ.comm0_02
  r2_02 := kerRes F.r2_02 G.r2_02 φ.f2 φ.f02 φ.comm2_02
  r1_12 := kerRes F.r1_12 G.r1_12 φ.f1 φ.f12 φ.comm1_12
  r2_12 := kerRes F.r2_12 G.r2_12 φ.f2 φ.f12 φ.comm2_12
  r01_012 := kerRes F.r01_012 G.r01_012 φ.f01 φ.f012 φ.comm01_012
  r02_012 := kerRes F.r02_012 G.r02_012 φ.f02 φ.f012 φ.comm02_012
  r12_012 := kerRes F.r12_012 G.r12_012 φ.f12 φ.f012 φ.comm12_012
  loc0_01 := ker_awayLoc F.loc0_01 G.loc0_01 φ.comm0_01
  loc1_01 := ker_awayLoc F.loc1_01 G.loc1_01 φ.comm1_01
  loc0_02 := ker_awayLoc F.loc0_02 G.loc0_02 φ.comm0_02
  loc2_02 := ker_awayLoc F.loc2_02 G.loc2_02 φ.comm2_02
  loc1_12 := ker_awayLoc F.loc1_12 G.loc1_12 φ.comm1_12
  loc2_12 := ker_awayLoc F.loc2_12 G.loc2_12 φ.comm2_12
  loc01_012 := ker_awayLoc F.loc01_012 G.loc01_012 φ.comm01_012
  loc02_012 := ker_awayLoc F.loc02_012 G.loc02_012 φ.comm02_012
  loc12_012 := ker_awayLoc F.loc12_012 G.loc12_012 φ.comm12_012
  comm0 := fun x => Subtype.ext (F.comm0 x.1)
  comm1 := fun x => Subtype.ext (F.comm1 x.1)
  comm2 := fun x => Subtype.ext (F.comm2 x.1)

/-- Canonical inclusion `kerCoh φ → F`. -/
def kerIncl {F G : P2Coh C} (φ : Hom F G) : Hom (kerCoh φ) F where
  f0 := (LinearMap.ker φ.f0).subtype
  f1 := (LinearMap.ker φ.f1).subtype
  f2 := (LinearMap.ker φ.f2).subtype
  f01 := (LinearMap.ker φ.f01).subtype
  f02 := (LinearMap.ker φ.f02).subtype
  f12 := (LinearMap.ker φ.f12).subtype
  f012 := (LinearMap.ker φ.f012).subtype
  comm0_01 := fun _ => rfl
  comm1_01 := fun _ => rfl
  comm0_02 := fun _ => rfl
  comm2_02 := fun _ => rfl
  comm1_12 := fun _ => rfl
  comm2_12 := fun _ => rfl
  comm01_012 := fun _ => rfl
  comm02_012 := fun _ => rfl
  comm12_012 := fun _ => rfl

/-- Short exact sequence `0 → A → B → D → 0` of 3-chart coherent sheaves (exact on all 7 opens). -/
structure SES (A B D : P2Coh C) where
  ι : Hom A B
  π : Hom B D
  inj0 : Function.Injective ι.f0
  inj1 : Function.Injective ι.f1
  inj2 : Function.Injective ι.f2
  inj01 : Function.Injective ι.f01
  inj02 : Function.Injective ι.f02
  inj12 : Function.Injective ι.f12
  inj012 : Function.Injective ι.f012
  surj0 : Function.Surjective π.f0
  surj1 : Function.Surjective π.f1
  surj2 : Function.Surjective π.f2
  surj01 : Function.Surjective π.f01
  surj02 : Function.Surjective π.f02
  surj12 : Function.Surjective π.f12
  surj012 : Function.Surjective π.f012
  exact0 : ∀ x, π.f0 x = 0 ↔ x ∈ Set.range ι.f0
  exact1 : ∀ x, π.f1 x = 0 ↔ x ∈ Set.range ι.f1
  exact2 : ∀ x, π.f2 x = 0 ↔ x ∈ Set.range ι.f2
  exact01 : ∀ x, π.f01 x = 0 ↔ x ∈ Set.range ι.f01
  exact02 : ∀ x, π.f02 x = 0 ↔ x ∈ Set.range ι.f02
  exact12 : ∀ x, π.f12 x = 0 ↔ x ∈ Set.range ι.f12
  exact012 : ∀ x, π.f012 x = 0 ↔ x ∈ Set.range ι.f012

/-- Any surjective morphism `φ : Hom F G` induces the short exact sequence `0 → kerCoh φ → F → G → 0`. -/
def sesOfSurj {F G : P2Coh C} (φ : Hom F G) (hφ : φ.Surjective) : SES (kerCoh φ) F G where
  ι := kerIncl φ
  π := φ
  inj0 := Subtype.val_injective
  inj1 := Subtype.val_injective
  inj2 := Subtype.val_injective
  inj01 := Subtype.val_injective
  inj02 := Subtype.val_injective
  inj12 := Subtype.val_injective
  inj012 := Subtype.val_injective
  surj0 := hφ.s0
  surj1 := hφ.s1
  surj2 := hφ.s2
  surj01 := hφ.s01
  surj02 := hφ.s02
  surj12 := hφ.s12
  surj012 := hφ.s012
  exact0 := fun x => ⟨fun h => ⟨⟨x, h⟩, rfl⟩, fun ⟨y, hy⟩ => hy ▸ y.2⟩
  exact1 := fun x => ⟨fun h => ⟨⟨x, h⟩, rfl⟩, fun ⟨y, hy⟩ => hy ▸ y.2⟩
  exact2 := fun x => ⟨fun h => ⟨⟨x, h⟩, rfl⟩, fun ⟨y, hy⟩ => hy ▸ y.2⟩
  exact01 := fun x => ⟨fun h => ⟨⟨x, h⟩, rfl⟩, fun ⟨y, hy⟩ => hy ▸ y.2⟩
  exact02 := fun x => ⟨fun h => ⟨⟨x, h⟩, rfl⟩, fun ⟨y, hy⟩ => hy ▸ y.2⟩
  exact12 := fun x => ⟨fun h => ⟨⟨x, h⟩, rfl⟩, fun ⟨y, hy⟩ => hy ▸ y.2⟩
  exact012 := fun x => ⟨fun h => ⟨⟨x, h⟩, rfl⟩, fun ⟨y, hy⟩ => hy ▸ y.2⟩

end P2Coh

end P2CohDef

/-! ## Section 3: 3-Term Cech Complex, Cohomology `H⁰, H¹, H²`, and 9-Term Exact Sequence -/

section CechComplex

variable {C : Type*} [Field C]

namespace P2Coh

/-- Cochain spaces `C⁰(F) = M0 × M1 × M2`, `C¹(F) = M01 × M02 × M12`, `C²(F) = M012`. -/
abbrev C0 (F : P2Coh C) := F.M0 × F.M1 × F.M2
abbrev C1 (F : P2Coh C) := F.M01 × F.M02 × F.M12
abbrev C2 (F : P2Coh C) := F.M012

/-- Cech differential `d⁰ : C⁰(F) →ₗ[C] C¹(F)`. -/
def d0 (F : P2Coh C) : C0 F →ₗ[C] C1 F where
  toFun x := (F.r1_01 x.2.1 - F.r0_01 x.1, F.r2_02 x.2.2 - F.r0_02 x.1, F.r2_12 x.2.2 - F.r1_12 x.2.1)
  map_add' x y := by
    ext <;> dsimp <;> simp only [map_add] <;> abel
  map_smul' c x := by
    ext <;> dsimp <;> simp only [map_smul, smul_sub]

/-- Cech differential `d¹ : C¹(F) →ₗ[C] C²(F)`. -/
def d1 (F : P2Coh C) : C1 F →ₗ[C] C2 F where
  toFun y := F.r12_012 y.2.2 - F.r02_012 y.2.1 + F.r01_012 y.1
  map_add' x y := by
    dsimp; simp only [map_add]; abel
  map_smul' c x := by
    dsimp; simp only [map_smul, smul_add, smul_sub]

lemma d1_d0 (F : P2Coh C) (x : C0 F) : d1 F (d0 F x) = 0 := by
  dsimp [d0, d1]
  simp only [map_sub, ← F.comm0, ← F.comm1, ← F.comm2]
  abel

lemma range_d0_le_ker_d1 (F : P2Coh C) : LinearMap.range (d0 F) ≤ LinearMap.ker (d1 F) := by
  rintro _ ⟨x, rfl⟩; exact d1_d0 F x

/-- `H⁰(F) = ker d⁰`. -/
abbrev H0 (F : P2Coh C) := LinearMap.ker (d0 F)

/-- Coboundary submodule `B¹(F) ⊆ Z¹(F) = ker d¹`. -/
def B1 (F : P2Coh C) : Submodule C (LinearMap.ker (d1 F)) :=
  (LinearMap.range (d0 F)).comap (LinearMap.ker (d1 F)).subtype

/-- `H¹(F) = ker d¹ ⧸ im d⁰`. -/
abbrev H1 (F : P2Coh C) := LinearMap.ker (d1 F) ⧸ B1 F

/-- `H²(F) = C² ⧸ im d¹`. -/
abbrev H2 (F : P2Coh C) := C2 F ⧸ LinearMap.range (d1 F)

/-- Induced cochain maps `C0_map`, `C1_map`, `C2_map` for a morphism `φ : Hom F G`. -/
def C0_map {F G : P2Coh C} (φ : Hom F G) : C0 F →ₗ[C] C0 G where
  toFun x := (φ.f0 x.1, φ.f1 x.2.1, φ.f2 x.2.2)
  map_add' _ _ := by ext <;> simp
  map_smul' c x := by
    ext
    · exact (φ.f0.restrictScalars C).map_smul c x.1
    · exact (φ.f1.restrictScalars C).map_smul c x.2.1
    · exact (φ.f2.restrictScalars C).map_smul c x.2.2

def C1_map {F G : P2Coh C} (φ : Hom F G) : C1 F →ₗ[C] C1 G where
  toFun y := (φ.f01 y.1, φ.f02 y.2.1, φ.f12 y.2.2)
  map_add' _ _ := by ext <;> simp
  map_smul' c y := by
    ext
    · exact (φ.f01.restrictScalars C).map_smul c y.1
    · exact (φ.f02.restrictScalars C).map_smul c y.2.1
    · exact (φ.f12.restrictScalars C).map_smul c y.2.2

def C2_map {F G : P2Coh C} (φ : Hom F G) : C2 F →ₗ[C] C2 G :=
  φ.f012.restrictScalars C

lemma C1_map_d0 {F G : P2Coh C} (φ : Hom F G) (x : C0 F) :
    C1_map φ (d0 F x) = d0 G (C0_map φ x) := by
  ext <;> dsimp [C0_map, C1_map, d0]
  · rw [map_sub, φ.comm1_01, φ.comm0_01]
  · rw [map_sub, φ.comm2_02, φ.comm0_02]
  · rw [map_sub, φ.comm2_12, φ.comm1_12]

lemma C2_map_d1 {F G : P2Coh C} (φ : Hom F G) (y : C1 F) :
    C2_map φ (d1 F y) = d1 G (C1_map φ y) := by
  dsimp [C1_map, C2_map, d1]
  rw [map_add, map_sub, φ.comm12_012, φ.comm02_012, φ.comm01_012]

/-- Induced map `H⁰(φ) : H⁰(F) →ₗ[C] H⁰(G)`. -/
def H0_map {F G : P2Coh C} (φ : Hom F G) : H0 F →ₗ[C] H0 G where
  toFun x := ⟨C0_map φ x.1, by rw [LinearMap.mem_ker, ← C1_map_d0, LinearMap.mem_ker.mp x.2, map_zero]⟩
  map_add' x y := Subtype.ext (map_add (C0_map φ) x.1 y.1)
  map_smul' c x := Subtype.ext (map_smul (C0_map φ) c x.1)

/-- Induced map on cocycles `Z¹(F) →ₗ[C] Z¹(G)`. -/
def Z1_map {F G : P2Coh C} (φ : Hom F G) : LinearMap.ker (d1 F) →ₗ[C] LinearMap.ker (d1 G) where
  toFun y := ⟨C1_map φ y.1, by rw [LinearMap.mem_ker, ← C2_map_d1, LinearMap.mem_ker.mp y.2, map_zero]⟩
  map_add' x y := Subtype.ext (map_add (C1_map φ) x.1 y.1)
  map_smul' c x := Subtype.ext (map_smul (C1_map φ) c x.1)

/-- Induced map `H¹(φ) : H¹(F) →ₗ[C] H¹(G)`. -/
def H1_map {F G : P2Coh C} (φ : Hom F G) : H1 F →ₗ[C] H1 G :=
  Submodule.mapQ (B1 F) (B1 G) (Z1_map φ) (by
    rintro y ⟨x, hx⟩
    refine ⟨C0_map φ x, ?_⟩
    change d0 G (C0_map φ x) = C1_map φ y.1
    rw [← C1_map_d0, hx]; rfl)

/-- Induced map `H²(φ) : H²(F) →ₗ[C] H²(G)`. -/
def H2_map {F G : P2Coh C} (φ : Hom F G) : H2 F →ₗ[C] H2 G :=
  Submodule.mapQ (LinearMap.range (d1 F)) (LinearMap.range (d1 G)) (C2_map φ) (by
    rintro _ ⟨y, rfl⟩
    exact ⟨C1_map φ y, (C2_map_d1 φ y).symm⟩)

section LongExact

variable {A B D : P2Coh C} (E : SES A B D)

lemma C0_inj : Function.Injective (C0_map E.ι) := fun x y h => by
  ext
  · exact E.inj0 (congr_arg Prod.fst h)
  · exact E.inj1 (congr_arg (fun p => p.2.1) h)
  · exact E.inj2 (congr_arg (fun p => p.2.2) h)

lemma C1_inj : Function.Injective (C1_map E.ι) := fun x y h => by
  ext
  · exact E.inj01 (congr_arg Prod.fst h)
  · exact E.inj02 (congr_arg (fun p => p.2.1) h)
  · exact E.inj12 (congr_arg (fun p => p.2.2) h)

lemma C2_inj : Function.Injective (C2_map E.ι) := E.inj012

lemma C0_surj : Function.Surjective (C0_map E.π) := fun z => by
  obtain ⟨x0, hx0⟩ := E.surj0 z.1
  obtain ⟨x1, hx1⟩ := E.surj1 z.2.1
  obtain ⟨x2, hx2⟩ := E.surj2 z.2.2
  exact ⟨(x0, x1, x2), by ext <;> assumption⟩

lemma C1_surj : Function.Surjective (C1_map E.π) := fun z => by
  obtain ⟨x01, hx01⟩ := E.surj01 z.1
  obtain ⟨x02, hx02⟩ := E.surj02 z.2.1
  obtain ⟨x12, hx12⟩ := E.surj12 z.2.2
  exact ⟨(x01, x02, x12), by ext <;> assumption⟩

lemma C2_surj : Function.Surjective (C2_map E.π) := E.surj012

lemma C0_exact (x : C0 B) : C0_map E.π x = 0 ↔ x ∈ Set.range (C0_map E.ι) := by
  constructor
  · intro h
    obtain ⟨a0, ha0⟩ := (E.exact0 x.1).mp (congr_arg Prod.fst h)
    obtain ⟨a1, ha1⟩ := (E.exact1 x.2.1).mp (congr_arg (fun p => p.2.1) h)
    obtain ⟨a2, ha2⟩ := (E.exact2 x.2.2).mp (congr_arg (fun p => p.2.2) h)
    exact ⟨(a0, a1, a2), by ext <;> assumption⟩
  · rintro ⟨a, rfl⟩
    ext
    · exact (E.exact0 _).mpr ⟨a.1, rfl⟩
    · exact (E.exact1 _).mpr ⟨a.2.1, rfl⟩
    · exact (E.exact2 _).mpr ⟨a.2.2, rfl⟩

lemma C1_exact (y : C1 B) : C1_map E.π y = 0 ↔ y ∈ Set.range (C1_map E.ι) := by
  constructor
  · intro h
    obtain ⟨a01, ha01⟩ := (E.exact01 y.1).mp (congr_arg Prod.fst h)
    obtain ⟨a02, ha02⟩ := (E.exact02 y.2.1).mp (congr_arg (fun p => p.2.1) h)
    obtain ⟨a12, ha12⟩ := (E.exact12 y.2.2).mp (congr_arg (fun p => p.2.2) h)
    exact ⟨(a01, a02, a12), by ext <;> assumption⟩
  · rintro ⟨a, rfl⟩
    ext
    · exact (E.exact01 _).mpr ⟨a.1, rfl⟩
    · exact (E.exact02 _).mpr ⟨a.2.1, rfl⟩
    · exact (E.exact12 _).mpr ⟨a.2.2, rfl⟩

lemma C2_exact (z : C2 B) : C2_map E.π z = 0 ↔ z ∈ Set.range (C2_map E.ι) := E.exact012 z

/-- Connecting homomorphism `δ⁰ : H⁰(D) →ₗ[C] H¹(A)` via snake-lemma diagram chase. -/
private lemma delta0_spec (z : H0 D) :
    ∃ a : LinearMap.ker (d1 A), ∃ b : C0 B, C0_map E.π b = z.1 ∧ C1_map E.ι a.1 = d0 B b := by
  obtain ⟨b, hb⟩ := C0_surj E z.1
  have hπd : C1_map E.π (d0 B b) = 0 := by rw [C1_map_d0, hb, LinearMap.mem_ker.mp z.2]
  obtain ⟨a, ha⟩ := (C1_exact E _).mp hπd
  have hda : d1 A a = 0 := C2_inj E (by rw [map_zero, C2_map_d1, ha, d1_d0])
  exact ⟨⟨a, hda⟩, b, hb, ha⟩

private lemma delta0_wellDef {z : H0 D} {a₁ a₂ : LinearMap.ker (d1 A)} {b₁ b₂ : C0 B}
    (hb₁ : C0_map E.π b₁ = z.1) (ha₁ : C1_map E.ι a₁.1 = d0 B b₁)
    (hb₂ : C0_map E.π b₂ = z.1) (ha₂ : C1_map E.ι a₂.1 = d0 B b₂) :
    Submodule.Quotient.mk (p := B1 A) a₁ = Submodule.Quotient.mk (p := B1 A) a₂ := by
  rw [Submodule.Quotient.eq]
  have hdiff : C0_map E.π (b₁ - b₂) = 0 := by rw [map_sub, hb₁, hb₂, sub_self]
  obtain ⟨c, hc⟩ := (C0_exact E _).mp hdiff
  refine ⟨c, C1_inj E ?_⟩
  change C1_map E.ι (d0 A c) = C1_map E.ι (a₁.1 - a₂.1)
  rw [C1_map_d0, hc, map_sub, map_sub, ha₁, ha₂]

def delta0 : H0 D →ₗ[C] H1 A where
  toFun z := Submodule.Quotient.mk (p := B1 A) (delta0_spec E z).choose
  map_add' z₁ z₂ := by
    obtain ⟨b₁, hb₁, ha₁⟩ := (delta0_spec E z₁).choose_spec
    obtain ⟨b₂, hb₂, ha₂⟩ := (delta0_spec E z₂).choose_spec
    obtain ⟨b₁₂, hb₁₂, ha₁₂⟩ := (delta0_spec E (z₁ + z₂)).choose_spec
    rw [← Submodule.Quotient.mk_add]
    exact delta0_wellDef E (b₂ := b₁ + b₂) hb₁₂ ha₁₂ (by rw [map_add, hb₁, hb₂]; rfl) (by
      change C1_map E.ι ((delta0_spec E z₁).choose.1 + (delta0_spec E z₂).choose.1) = _
      rw [map_add, map_add, ha₁, ha₂])
  map_smul' c z := by
    obtain ⟨b, hb, ha⟩ := (delta0_spec E z).choose_spec
    obtain ⟨bc, hbc, hac⟩ := (delta0_spec E (c • z)).choose_spec
    dsimp only [RingHom.id_apply]
    rw [← Submodule.Quotient.mk_smul]
    exact delta0_wellDef E (b₂ := c • b) hbc hac (by rw [map_smul, hb]; rfl) (by
      change C1_map E.ι (c • (delta0_spec E z).choose.1) = _
      rw [map_smul, map_smul, ha])

lemma delta0_eq {z : H0 D} {a : LinearMap.ker (d1 A)} {b : C0 B}
    (hb : C0_map E.π b = z.1) (ha : C1_map E.ι a.1 = d0 B b) :
    delta0 E z = Submodule.Quotient.mk (p := B1 A) a := by
  obtain ⟨b₀, hb₀, ha₀⟩ := (delta0_spec E z).choose_spec
  exact delta0_wellDef E hb₀ ha₀ hb ha

/-- Connecting homomorphism `δ¹ : H¹(D) →ₗ[C] H²(A)` via snake-lemma diagram chase. -/
private lemma delta1_spec (z : LinearMap.ker (d1 D)) :
    ∃ a : C2 A, ∃ b : C1 B, C1_map E.π b = z.1 ∧ C2_map E.ι a = d1 B b := by
  obtain ⟨b, hb⟩ := C1_surj E z.1
  have hπd : C2_map E.π (d1 B b) = 0 := by rw [C2_map_d1, hb, LinearMap.mem_ker.mp z.2]
  obtain ⟨a, ha⟩ := (C2_exact E _).mp hπd
  exact ⟨a, b, hb, ha⟩

private lemma delta1_wellDef {z₁ z₂ : LinearMap.ker (d1 D)} (hz : z₁ - z₂ ∈ B1 D)
    {a₁ a₂ : C2 A} {b₁ b₂ : C1 B}
    (hb₁ : C1_map E.π b₁ = z₁.1) (ha₁ : C2_map E.ι a₁ = d1 B b₁)
    (hb₂ : C1_map E.π b₂ = z₂.1) (ha₂ : C2_map E.ι a₂ = d1 B b₂) :
    Submodule.Quotient.mk (p := LinearMap.range (d1 A)) a₁ =
      Submodule.Quotient.mk (p := LinearMap.range (d1 A)) a₂ := by
  rw [Submodule.Quotient.eq]
  obtain ⟨wD, hwD⟩ := hz
  obtain ⟨wB, hwB⟩ := C0_surj E wD
  have hdiff : C1_map E.π (b₁ - b₂ - d0 B wB) = 0 := by
    rw [map_sub, map_sub, hb₁, hb₂, C1_map_d0, hwB]
    change z₁.1 - z₂.1 - d0 D wD = 0
    rw [hwD]; exact sub_self _
  obtain ⟨c, hc⟩ := (C1_exact E _).mp hdiff
  refine ⟨c, C2_inj E ?_⟩
  rw [C2_map_d1, hc, map_sub, map_sub, d1_d0, sub_zero, map_sub, ha₁, ha₂]

private def delta1_pre : LinearMap.ker (d1 D) →ₗ[C] H2 A where
  toFun z := Submodule.Quotient.mk (p := LinearMap.range (d1 A)) (delta1_spec E z).choose
  map_add' z₁ z₂ := by
    obtain ⟨b₁, hb₁, ha₁⟩ := (delta1_spec E z₁).choose_spec
    obtain ⟨b₂, hb₂, ha₂⟩ := (delta1_spec E z₂).choose_spec
    obtain ⟨b₁₂, hb₁₂, ha₁₂⟩ := (delta1_spec E (z₁ + z₂)).choose_spec
    rw [← Submodule.Quotient.mk_add]
    exact delta1_wellDef E (b₂ := b₁ + b₂) (by rw [sub_self]; exact (B1 D).zero_mem) hb₁₂ ha₁₂
      (by rw [map_add, hb₁, hb₂]; rfl) (by rw [map_add, map_add, ha₁, ha₂])
  map_smul' c z := by
    obtain ⟨b, hb, ha⟩ := (delta1_spec E z).choose_spec
    obtain ⟨bc, hbc, hac⟩ := (delta1_spec E (c • z)).choose_spec
    dsimp only [RingHom.id_apply]
    rw [← Submodule.Quotient.mk_smul]
    exact delta1_wellDef E (b₂ := c • b) (by rw [sub_self]; exact (B1 D).zero_mem) hbc hac
      (by rw [map_smul, hb]; rfl) (by rw [map_smul, map_smul, ha])

def delta1 : H1 D →ₗ[C] H2 A :=
  Submodule.liftQ (B1 D) (delta1_pre E) (by
    intro z hz
    obtain ⟨b, hb, ha⟩ := (delta1_spec E z).choose_spec
    have h0 := delta1_wellDef E (z₁ := z) (z₂ := 0) (a₂ := 0) (b₂ := 0)
      (by simpa using hz) hb ha (map_zero _) (by simp)
    exact (LinearMap.mem_ker (f := delta1_pre E)).mpr (by simpa [delta1_pre] using h0))

lemma delta1_eq {z : LinearMap.ker (d1 D)} {a : C2 A} {b : C1 B}
    (hb : C1_map E.π b = z.1) (ha : C2_map E.ι a = d1 B b) :
    delta1 E (Submodule.Quotient.mk z) = Submodule.Quotient.mk a := by
  change Submodule.Quotient.mk (delta1_spec E z).choose = Submodule.Quotient.mk a
  obtain ⟨b₀, hb₀, ha₀⟩ := (delta1_spec E z).choose_spec
  exact delta1_wellDef E (by rw [sub_self]; exact (B1 D).zero_mem) hb₀ ha₀ hb ha

-- Exactness at all 9 spots of `0 → H⁰A → H⁰B → H⁰D → H¹A → H¹B → H¹D → H²A → H²B → H²D → 0`!
lemma H0_ι_inj : Function.Injective (H0_map E.ι) := fun _x _y h =>
  Subtype.ext (C0_inj E (congr_arg Subtype.val h))

lemma exact_H0B : LinearMap.ker (H0_map E.π) = LinearMap.range (H0_map E.ι) := by
  ext x; simp only [LinearMap.mem_ker, LinearMap.mem_range]
  constructor
  · intro h
    obtain ⟨a, ha⟩ := (C0_exact E x.1).mp (congr_arg Subtype.val h)
    have ha0 : d0 A a = 0 := C1_inj E (by rw [map_zero, C1_map_d0, ha, LinearMap.mem_ker.mp x.2])
    exact ⟨⟨a, ha0⟩, Subtype.ext ha⟩
  · rintro ⟨a, rfl⟩
    exact Subtype.ext ((C0_exact E _).mpr ⟨a.1, rfl⟩)

lemma exact_H0D : LinearMap.ker (delta0 E) = LinearMap.range (H0_map E.π) := by
  ext z; simp only [LinearMap.mem_ker, LinearMap.mem_range]
  constructor
  · intro h
    obtain ⟨b, hb, ha⟩ := (delta0_spec E z).choose_spec
    have hmem : (delta0_spec E z).choose ∈ B1 A := (Submodule.Quotient.mk_eq_zero (B1 A)).mp h
    obtain ⟨a0, ha0⟩ := hmem
    refine ⟨⟨b - C0_map E.ι a0, ?_⟩, Subtype.ext ?_⟩
    · rw [LinearMap.mem_ker, map_sub, ← C1_map_d0, ← ha]
      have ha0' : d0 A a0 = (delta0_spec E z).choose.1 := ha0
      rw [ha0', sub_self]
    · change C0_map E.π (b - C0_map E.ι a0) = z.1
      rw [map_sub, hb, (C0_exact E _).mpr ⟨a0, rfl⟩, sub_zero]
  · rintro ⟨b, rfl⟩
    rw [delta0_eq E (a := 0) (b := b.1) rfl (by rw [ZeroMemClass.coe_zero, map_zero, LinearMap.mem_ker.mp b.2])]
    rfl

lemma exact_H1A : LinearMap.ker (H1_map E.ι) = LinearMap.range (delta0 E) := by
  ext q; obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  simp only [LinearMap.mem_ker, LinearMap.mem_range]
  constructor
  · intro h
    have hmem : Z1_map E.ι a ∈ B1 B := (Submodule.Quotient.mk_eq_zero (B1 B)).mp h
    obtain ⟨b, hb⟩ := hmem
    have hdz : d0 D (C0_map E.π b) = 0 := by
      rw [← C1_map_d0, hb]
      exact (C1_exact E _).mpr ⟨a.1, rfl⟩
    exact ⟨⟨C0_map E.π b, hdz⟩, delta0_eq E rfl hb.symm⟩
  · rintro ⟨z, hz⟩
    obtain ⟨b, hb, ha⟩ := (delta0_spec E z).choose_spec
    rw [← hz]
    change Submodule.Quotient.mk (Z1_map E.ι (delta0_spec E z).choose) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    exact ⟨b, ha.symm⟩

lemma exact_H1B : LinearMap.ker (H1_map E.π) = LinearMap.range (H1_map E.ι) := by
  ext q; obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  simp only [LinearMap.mem_ker, LinearMap.mem_range]
  constructor
  · intro h
    have hmem : Z1_map E.π b ∈ B1 D := (Submodule.Quotient.mk_eq_zero (B1 D)).mp h
    obtain ⟨wD, hwD⟩ := hmem
    obtain ⟨wB, hwB⟩ := C0_surj E wD
    have hπ0 : C1_map E.π (b.1 - d0 B wB) = 0 := by
      rw [map_sub, C1_map_d0, hwB, hwD]; exact sub_self _
    obtain ⟨a, ha⟩ := (C1_exact E _).mp hπ0
    have hda : d1 A a = 0 := C2_inj E (by rw [map_zero, C2_map_d1, ha, map_sub, LinearMap.mem_ker.mp b.2, d1_d0, sub_self])
    refine ⟨Submodule.Quotient.mk ⟨a, hda⟩, ?_⟩
    change Submodule.Quotient.mk (Z1_map E.ι ⟨a, hda⟩) = Submodule.Quotient.mk b
    rw [Submodule.Quotient.eq]
    refine ⟨-wB, ?_⟩
    change d0 B (-wB) = C1_map E.ι a - b.1
    rw [ha, map_neg]; abel
  · rintro ⟨qA, hqA⟩
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ qA
    rw [← hqA]
    change Submodule.Quotient.mk (Z1_map E.π (Z1_map E.ι a)) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    exact ⟨0, by rw [map_zero]; exact ((C1_exact E _).mpr ⟨a.1, rfl⟩).symm⟩

lemma exact_H1D : LinearMap.ker (delta1 E) = LinearMap.range (H1_map E.π) := by
  ext q; obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  simp only [LinearMap.mem_ker, LinearMap.mem_range]
  constructor
  · intro h
    obtain ⟨b, hb, ha⟩ := (delta1_spec E z).choose_spec
    have hmem : (delta1_spec E z).choose ∈ LinearMap.range (d1 A) :=
      (Submodule.Quotient.mk_eq_zero _).mp h
    obtain ⟨a1, ha1⟩ := hmem
    have hdb : d1 B (b - C1_map E.ι a1) = 0 := by
      rw [map_sub, ← C2_map_d1, ha1, ha, sub_self]
    refine ⟨Submodule.Quotient.mk ⟨b - C1_map E.ι a1, hdb⟩, ?_⟩
    change Submodule.Quotient.mk (Z1_map E.π ⟨b - C1_map E.ι a1, hdb⟩) = Submodule.Quotient.mk z
    congr 1; apply Subtype.ext
    change C1_map E.π (b - C1_map E.ι a1) = z.1
    rw [map_sub, hb, (C1_exact E _).mpr ⟨a1, rfl⟩, sub_zero]
  · rintro ⟨qB, hqB⟩
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ qB
    rw [← hqB]
    change delta1 E (Submodule.Quotient.mk (Z1_map E.π b)) = 0
    rw [delta1_eq E (a := 0) (b := b.1) rfl (by rw [map_zero, LinearMap.mem_ker.mp b.2])]
    rfl

lemma exact_H2A : LinearMap.ker (H2_map E.ι) = LinearMap.range (delta1 E) := by
  ext q; obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  simp only [LinearMap.mem_ker, LinearMap.mem_range]
  constructor
  · intro h
    have hmem : C2_map E.ι a ∈ LinearMap.range (d1 B) := (Submodule.Quotient.mk_eq_zero _).mp h
    obtain ⟨b, hb⟩ := hmem
    have hdz : d1 D (C1_map E.π b) = 0 := by rw [← C2_map_d1, hb]; exact (C2_exact E _).mpr ⟨a, rfl⟩
    exact ⟨Submodule.Quotient.mk ⟨C1_map E.π b, hdz⟩, delta1_eq E rfl hb.symm⟩
  · rintro ⟨qD, hqD⟩
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ qD
    obtain ⟨b, hb, ha⟩ := (delta1_spec E z).choose_spec
    rw [← hqD]
    change Submodule.Quotient.mk (C2_map E.ι (delta1_spec E z).choose) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    exact ⟨b, ha.symm⟩

lemma exact_H2B : LinearMap.ker (H2_map E.π) = LinearMap.range (H2_map E.ι) := by
  ext q; obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  simp only [LinearMap.mem_ker, LinearMap.mem_range]
  constructor
  · intro h
    have hmem : C2_map E.π b ∈ LinearMap.range (d1 D) := (Submodule.Quotient.mk_eq_zero _).mp h
    obtain ⟨wD, hwD⟩ := hmem
    obtain ⟨wB, hwB⟩ := C1_surj E wD
    have hπ0 : C2_map E.π (b - d1 B wB) = 0 := by rw [map_sub, C2_map_d1, hwB, hwD, sub_self]
    obtain ⟨a, ha⟩ := (C2_exact E _).mp hπ0
    refine ⟨Submodule.Quotient.mk a, ?_⟩
    change Submodule.Quotient.mk (C2_map E.ι a) = Submodule.Quotient.mk b
    rw [Submodule.Quotient.eq]
    exact ⟨-wB, by rw [ha, map_neg]; abel⟩
  · rintro ⟨qA, hqA⟩
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ qA
    rw [← hqA]
    change Submodule.Quotient.mk (C2_map E.π (C2_map E.ι a)) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    exact ⟨0, by rw [map_zero]; exact ((C2_exact E _).mpr ⟨a, rfl⟩).symm⟩

lemma H2_π_surj : Function.Surjective (H2_map E.π) := by
  intro q; obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  obtain ⟨b, rfl⟩ := C2_surj E z
  exact ⟨Submodule.Quotient.mk b, rfl⟩

/-- Elementary 3-term exactness helper: if `U →f V →g W` has `ker g = range f` and `U, W` are finite-dim,
then `V` is finite-dim. -/
lemma finiteDimensional_of_exact {U V W : Type*} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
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

/-- Euler characteristic `χ(F) = h⁰(F) - h¹(F) + h²(F) : ℤ`. -/
def chi (F : P2Coh C) : ℤ :=
  (Module.finrank C (H0 F) : ℤ) - (Module.finrank C (H1 F) : ℤ) + (Module.finrank C (H2 F) : ℤ)

private lemma rank_nullity_int {U V : Type*} [AddCommGroup U] [AddCommGroup V]
    [Module C U] [Module C V] [FiniteDimensional C U] (f : U →ₗ[C] V) :
    (Module.finrank C (LinearMap.range f) : ℤ) + (Module.finrank C (LinearMap.ker f) : ℤ) =
      (Module.finrank C U : ℤ) := by
  exact_mod_cast LinearMap.finrank_range_add_finrank_ker f

/-- Additivity of Euler characteristic on every short exact sequence of finite-cohomology sheaves! -/
theorem chi_add_of_ses (E : SES A B D)
    [FiniteDimensional C (H0 A)] [FiniteDimensional C (H1 A)] [FiniteDimensional C (H2 A)]
    [FiniteDimensional C (H0 B)] [FiniteDimensional C (H1 B)] [FiniteDimensional C (H2 B)]
    [FiniteDimensional C (H0 D)] [FiniteDimensional C (H1 D)] [FiniteDimensional C (H2 D)] :
    chi B = chi A + chi D := by
  have h1 := rank_nullity_int (H0_map E.ι)
  have h2 := rank_nullity_int (H0_map E.π)
  have h3 := rank_nullity_int (delta0 E)
  have h4 := rank_nullity_int (H1_map E.ι)
  have h5 := rank_nullity_int (H1_map E.π)
  have h6 := rank_nullity_int (delta1 E)
  have h7 := rank_nullity_int (H2_map E.ι)
  have h8 := rank_nullity_int (H2_map E.π)
  have hk1 : Module.finrank C (LinearMap.ker (H0_map E.ι)) = 0 := by
    rw [LinearMap.ker_eq_bot.mpr (H0_ι_inj E)]; exact finrank_bot C _
  have hr8 : Module.finrank C (LinearMap.range (H2_map E.π)) = Module.finrank C (H2 D) := by
    rw [LinearMap.range_eq_top.mpr (H2_π_surj E)]; exact finrank_top C _
  rw [hk1, Nat.cast_zero, add_zero] at h1
  rw [exact_H0B E] at h2
  rw [exact_H0D E] at h3
  rw [exact_H1A E] at h4
  rw [exact_H1B E] at h5
  rw [exact_H1D E] at h6
  rw [exact_H2A E] at h7
  rw [exact_H2B E, hr8] at h8
  unfold chi
  omega

end LongExact

end P2Coh

end CechComplex

/-! ## Section 4: Line Bundles `O_P2 C m`, Monomial Cohomology, & Serre Finiteness -/

section SerreFiniteness

variable {C : Type*} [Field C]

/-- Submodule of `Laur2 C` supported on a predicate `Q : ℤ × ℤ → Prop` over an explicit subalgebra `A`. -/
def coneMod {C : Type*} [Field C] (A : Subalgebra C (Laur2 C)) (P Q : ℤ × ℤ → Prop)
    (hA : ∀ a ∈ A, ∀ p ∈ a.coeff.support, P p)
    (hact : ∀ p q, P p → Q q → Q (p + q)) :
    Submodule A (Laur2 C) where
  carrier := {f : Laur2 C | ∀ p ∈ f.coeff.support, Q p}
  add_mem' := fun hf hg p hp => (Finset.mem_union.mp (Finsupp.support_add hp)).elim (hf p) (hg p)
  zero_mem' := fun p hp => by simp at hp
  smul_mem' := fun a f hf p hp => by
    have hmem := AddMonoidAlgebra.support_coeff_mul_subset a.1 f hp
    rw [Finset.mem_add] at hmem
    obtain ⟨x, hx, y, hy, rfl⟩ := hmem
    exact hact x y (hA a.1 a.2 x hx) (hf y hy)

private abbrev O_M0 (C : Type*) [Field C] : Submodule (A0 C) (Laur2 C) :=
  coneMod (A0 C) (fun p => 0 ≤ p.1 ∧ 0 ≤ p.2) (fun p => 0 ≤ p.1 ∧ 0 ≤ p.2)
    (fun _ ha => ha) (fun _ _ hp hq => ⟨add_nonneg hp.1 hq.1, add_nonneg hp.2 hq.2⟩)

private abbrev O_M1 (C : Type*) [Field C] (m : ℤ) : Submodule (A1 C) (Laur2 C) :=
  coneMod (A1 C) (fun p => p.1 + p.2 ≤ 0 ∧ 0 ≤ p.2) (fun p => p.1 + p.2 ≤ m ∧ 0 ≤ p.2)
    (fun _ ha => ha) (fun _ _ hp hq => ⟨by dsimp; omega, add_nonneg hp.2 hq.2⟩)

private abbrev O_M2 (C : Type*) [Field C] (m : ℤ) : Submodule (A2 C) (Laur2 C) :=
  coneMod (A2 C) (fun p => p.1 + p.2 ≤ 0 ∧ 0 ≤ p.1) (fun p => p.1 + p.2 ≤ m ∧ 0 ≤ p.1)
    (fun _ ha => ha) (fun _ _ hp hq => ⟨by dsimp; omega, add_nonneg hp.2 hq.2⟩)

private abbrev O_M01 (C : Type*) [Field C] : Submodule (A01 C) (Laur2 C) :=
  coneMod (A01 C) (fun p => 0 ≤ p.2) (fun p => 0 ≤ p.2)
    (fun _ ha => ha) (fun _ _ => add_nonneg)

private abbrev O_M02 (C : Type*) [Field C] : Submodule (A02 C) (Laur2 C) :=
  coneMod (A02 C) (fun p => 0 ≤ p.1) (fun p => 0 ≤ p.1)
    (fun _ ha => ha) (fun _ _ => add_nonneg)

private abbrev O_M12 (C : Type*) [Field C] (m : ℤ) : Submodule (A12 C) (Laur2 C) :=
  coneMod (A12 C) (fun p => p.1 + p.2 ≤ 0) (fun p => p.1 + p.2 ≤ m)
    (fun _ ha => ha) (fun _ _ hp hq => by dsimp; omega)

private lemma cone_awayLoc {R S : Subalgebra C (Laur2 C)} (hRS : R ≤ S)
    {M : Submodule R (Laur2 C)} {N : Submodule S (Laur2 C)} (hMN : ∀ x : M, x.1 ∈ N)
    (a b : ℤ) (hs : mon C a b ∈ R)
    (hsurj : ∀ y : N, ∃ n : ℕ, mon C ((n : ℤ) * a) ((n : ℤ) * b) * y.1 ∈ M) :
    IsAwayLoc (Subalgebra.inclusion hRS).toRingHom ⟨mon C a b, hs⟩
      (fun x : M => (⟨x.1, hMN x⟩ : N)) := by
  refine ⟨fun _ _ => rfl, fun y => ?_, fun x hx => ⟨0, by
    rw [pow_zero, one_smul]; exact Subtype.ext (congr_arg (Subtype.val : N → Laur2 C) hx)⟩⟩
  obtain ⟨n, hn⟩ := hsurj y
  refine ⟨n, ⟨mon C ((n : ℤ) * a) ((n : ℤ) * b) * y.1, hn⟩, Subtype.ext ?_⟩
  change mon C ((n : ℤ) * a) ((n : ℤ) * b) * y.1 = (mon C a b) ^ n * y.1
  rw [mon_pow]

private lemma cone_awayLoc_top {R : Subalgebra C (Laur2 C)}
    {M : Submodule R (Laur2 C)}
    (a b : ℤ) (hs : mon C a b ∈ R)
    (hsurj : ∀ y : Laur2 C, ∃ n : ℕ, mon C ((n : ℤ) * a) ((n : ℤ) * b) * y ∈ M) :
    IsAwayLoc R.val.toRingHom ⟨mon C a b, hs⟩ (fun x : M => x.1) := by
  refine ⟨fun _ _ => rfl, fun y => ?_, fun x hx => ⟨0, by rw [pow_zero, one_smul]; exact Subtype.ext hx⟩⟩
  obtain ⟨n, hn⟩ := hsurj y
  refine ⟨n, ⟨mon C ((n : ℤ) * a) ((n : ℤ) * b) * y, hn⟩, ?_⟩
  change mon C ((n : ℤ) * a) ((n : ℤ) * b) * y = (mon C a b) ^ n * y
  rw [mon_pow]

private lemma O_fin0 (C : Type*) [Field C] : Module.Finite (A0 C) (O_M0 C) := by
  refine Module.Finite.of_surjective (LinearMap.toSpanSingleton (A0 C) (O_M0 C)
    ⟨mon C 0 0, fun p hp => by
      have := Finset.mem_singleton.mp (Finsupp.support_single_subset hp); rw [this]; exact ⟨le_rfl, le_rfl⟩⟩) ?_
  intro x; exact ⟨⟨x.1, x.2⟩, Subtype.ext (by change x.1 * 1 = x.1; exact mul_one x.1)⟩

private lemma O_fin1 (C : Type*) [Field C] (m : ℤ) : Module.Finite (A1 C) (O_M1 C m) := by
  refine Module.Finite.of_surjective (LinearMap.toSpanSingleton (A1 C) (O_M1 C m)
    ⟨mon C m 0, fun p hp => by
      have := Finset.mem_singleton.mp (Finsupp.support_single_subset hp); rw [this]; exact ⟨by omega, le_rfl⟩⟩) ?_
  intro x
  have hmem : mon C (-m) 0 * x.1 ∈ A1 C := by
    intro p hp
    have h1 := Finsupp.mem_support_iff.mp hp
    rw [mul_mon_coeff] at h1
    have h2 := x.2 (p.1 - (-m), p.2 - 0) (Finsupp.mem_support_iff.mpr h1)
    dsimp at h2; exact ⟨by omega, by omega⟩
  exact ⟨⟨mon C (-m) 0 * x.1, hmem⟩, Subtype.ext (by
    change (mon C (-m) 0 * x.1) * mon C m 0 = x.1
    rw [mul_comm (mon C (-m) 0), mul_assoc, mon_mul]; simp [mon_zero_zero])⟩

private lemma O_fin2 (C : Type*) [Field C] (m : ℤ) : Module.Finite (A2 C) (O_M2 C m) := by
  refine Module.Finite.of_surjective (LinearMap.toSpanSingleton (A2 C) (O_M2 C m)
    ⟨mon C 0 m, fun p hp => by
      have := Finset.mem_singleton.mp (Finsupp.support_single_subset hp); rw [this]; exact ⟨by omega, le_rfl⟩⟩) ?_
  intro x
  have hmem : mon C 0 (-m) * x.1 ∈ A2 C := by
    intro p hp
    have h1 := Finsupp.mem_support_iff.mp hp
    rw [mul_mon_coeff] at h1
    have h2 := x.2 (p.1 - 0, p.2 - (-m)) (Finsupp.mem_support_iff.mpr h1)
    dsimp at h2; exact ⟨by omega, by omega⟩
  exact ⟨⟨mon C 0 (-m) * x.1, hmem⟩, Subtype.ext (by
    change (mon C 0 (-m) * x.1) * mon C 0 m = x.1
    rw [mul_comm (mon C 0 (-m)), mul_assoc, mon_mul]; simp [mon_zero_zero])⟩

/-- `O_{ℙ²}(m)` realized directly as explicit exponent-cone submodules of `Laur2 C`:
- `M0`: `i ≥ 0 ∧ j ≥ 0` (`A0`)
- `M1`: `i + j ≤ m ∧ j ≥ 0` (`u^m · A1`)
- `M2`: `i + j ≤ m ∧ i ≥ 0` (`v^m · A2`)
- `M01`: `j ≥ 0` (`A01`)
- `M02`: `i ≥ 0` (`A02`)
- `M12`: `i + j ≤ m` (`u^m · A12`)
- `M012`: `Laur2 C`. -/
def O_P2 (C : Type*) [Field C] (m : ℤ) : P2Coh C where
  M0 := O_M0 C
  M1 := O_M1 C m
  M2 := O_M2 C m
  M01 := O_M01 C
  M02 := O_M02 C
  M12 := O_M12 C m
  M012 := Laur2 C
  fin0 := O_fin0 C
  fin1 := O_fin1 C m
  fin2 := O_fin2 C m
  r0_01 := { toFun := fun x => ⟨x.1, fun p hp => (x.2 p hp).2⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  r1_01 := { toFun := fun x => ⟨x.1, fun p hp => (x.2 p hp).2⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  r0_02 := { toFun := fun x => ⟨x.1, fun p hp => (x.2 p hp).1⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  r2_02 := { toFun := fun x => ⟨x.1, fun p hp => (x.2 p hp).2⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  r1_12 := { toFun := fun x => ⟨x.1, fun p hp => (x.2 p hp).1⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  r2_12 := { toFun := fun x => ⟨x.1, fun p hp => (x.2 p hp).1⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  r01_012 := { toFun := fun x => x.1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  r02_012 := { toFun := fun x => x.1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  r12_012 := { toFun := fun x => x.1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  loc0_01 := cone_awayLoc A0_le_A01 (fun x p hp => (x.2 p hp).2) 1 0 (uA0 (C := C)).2 (fun y => by
    let n : ℕ := y.1.coeff.support.sup fun p => (-p.1).toNat
    refine ⟨n, fun p hp => ?_⟩
    have h1 := Finsupp.mem_support_iff.mp hp; rw [mul_mon_coeff] at h1
    have hmem := Finsupp.mem_support_iff.mpr h1
    have hle : (-(p.1 - (n : ℤ) * 1)).toNat ≤ n := Finset.le_sup (f := fun q : ℤ × ℤ => (-q.1).toNat) hmem
    have hy2 := y.2 _ hmem; dsimp at hy2 ⊢; exact ⟨by omega, by omega⟩)
  loc1_01 := cone_awayLoc A1_le_A01 (fun x p hp => (x.2 p hp).2) (-1) 0 (uInvA1 (C := C)).2 (fun y => by
    let n : ℕ := y.1.coeff.support.sup fun p => (p.1 + p.2 - m).toNat
    refine ⟨n, fun p hp => ?_⟩
    have h1 := Finsupp.mem_support_iff.mp hp; rw [mul_mon_coeff] at h1
    have hmem := Finsupp.mem_support_iff.mpr h1
    have hle : ((p.1 - (n : ℤ) * (-1)) + (p.2 - (n : ℤ) * 0) - m).toNat ≤ n :=
      Finset.le_sup (f := fun q : ℤ × ℤ => (q.1 + q.2 - m).toNat) hmem
    have hy2 := y.2 _ hmem; dsimp at hy2 ⊢; exact ⟨by omega, by omega⟩)
  loc0_02 := cone_awayLoc A0_le_A02 (fun x p hp => (x.2 p hp).1) 0 1 (vA0 (C := C)).2 (fun y => by
    let n : ℕ := y.1.coeff.support.sup fun p => (-p.2).toNat
    refine ⟨n, fun p hp => ?_⟩
    have h1 := Finsupp.mem_support_iff.mp hp; rw [mul_mon_coeff] at h1
    have hmem := Finsupp.mem_support_iff.mpr h1
    have hle : (-(p.2 - (n : ℤ) * 1)).toNat ≤ n := Finset.le_sup (f := fun q : ℤ × ℤ => (-q.2).toNat) hmem
    have hy2 := y.2 _ hmem; dsimp at hy2 ⊢; exact ⟨by omega, by omega⟩)
  loc2_02 := cone_awayLoc A2_le_A02 (fun x p hp => (x.2 p hp).2) 0 (-1) (vInvA2 (C := C)).2 (fun y => by
    let n : ℕ := y.1.coeff.support.sup fun p => (p.1 + p.2 - m).toNat
    refine ⟨n, fun p hp => ?_⟩
    have h1 := Finsupp.mem_support_iff.mp hp; rw [mul_mon_coeff] at h1
    have hmem := Finsupp.mem_support_iff.mpr h1
    have hle : ((p.1 - (n : ℤ) * 0) + (p.2 - (n : ℤ) * (-1)) - m).toNat ≤ n :=
      Finset.le_sup (f := fun q : ℤ × ℤ => (q.1 + q.2 - m).toNat) hmem
    have hy2 := y.2 _ hmem; dsimp at hy2 ⊢; exact ⟨by omega, by omega⟩)
  loc1_12 := cone_awayLoc A1_le_A12 (fun x p hp => (x.2 p hp).1) (-1) 1 (vuA1 (C := C)).2 (fun y => by
    let n : ℕ := y.1.coeff.support.sup fun p => (-p.2).toNat
    refine ⟨n, fun p hp => ?_⟩
    have h1 := Finsupp.mem_support_iff.mp hp; rw [mul_mon_coeff] at h1
    have hmem := Finsupp.mem_support_iff.mpr h1
    have hle : (-(p.2 - (n : ℤ) * 1)).toNat ≤ n := Finset.le_sup (f := fun q : ℤ × ℤ => (-q.2).toNat) hmem
    have hy2 := y.2 _ hmem; dsimp at hy2 ⊢; exact ⟨by omega, by omega⟩)
  loc2_12 := cone_awayLoc A2_le_A12 (fun x p hp => (x.2 p hp).1) 1 (-1) (uvA2 (C := C)).2 (fun y => by
    let n : ℕ := y.1.coeff.support.sup fun p => (-p.1).toNat
    refine ⟨n, fun p hp => ?_⟩
    have h1 := Finsupp.mem_support_iff.mp hp; rw [mul_mon_coeff] at h1
    have hmem := Finsupp.mem_support_iff.mpr h1
    have hle : (-(p.1 - (n : ℤ) * 1)).toNat ≤ n := Finset.le_sup (f := fun q : ℤ × ℤ => (-q.1).toNat) hmem
    have hy2 := y.2 _ hmem; dsimp at hy2 ⊢; exact ⟨by omega, by omega⟩)
  loc01_012 := cone_awayLoc_top 0 1 (vA01 (C := C)).2 (fun y => by
    let n : ℕ := y.coeff.support.sup fun p => (-p.2).toNat
    refine ⟨n, fun p hp => ?_⟩
    have h1 := Finsupp.mem_support_iff.mp hp; rw [mul_mon_coeff] at h1
    have hmem := Finsupp.mem_support_iff.mpr h1
    have hle : (-(p.2 - (n : ℤ) * 1)).toNat ≤ n := Finset.le_sup (f := fun q : ℤ × ℤ => (-q.2).toNat) hmem
    dsimp at hle ⊢; omega)
  loc02_012 := cone_awayLoc_top 1 0 (uA02 (C := C)).2 (fun y => by
    let n : ℕ := y.coeff.support.sup fun p => (-p.1).toNat
    refine ⟨n, fun p hp => ?_⟩
    have h1 := Finsupp.mem_support_iff.mp hp; rw [mul_mon_coeff] at h1
    have hmem := Finsupp.mem_support_iff.mpr h1
    have hle : (-(p.1 - (n : ℤ) * 1)).toNat ≤ n := Finset.le_sup (f := fun q : ℤ × ℤ => (-q.1).toNat) hmem
    dsimp at hle ⊢; omega)
  loc12_012 := cone_awayLoc_top (-1) 0 (uInvA12 (C := C)).2 (fun y => by
    let n : ℕ := y.coeff.support.sup fun p => (p.1 + p.2 - m).toNat
    refine ⟨n, fun p hp => ?_⟩
    have h1 := Finsupp.mem_support_iff.mp hp; rw [mul_mon_coeff] at h1
    have hmem := Finsupp.mem_support_iff.mpr h1
    have hle : ((p.1 - (n : ℤ) * (-1)) + (p.2 - (n : ℤ) * 0) - m).toNat ≤ n :=
      Finset.le_sup (f := fun q : ℤ × ℤ => (q.1 + q.2 - m).toNat) hmem
    dsimp at hle ⊢; omega)
  comm0 := fun _ => rfl
  comm1 := fun _ => rfl
  comm2 := fun _ => rfl

/-- Explicit finite-dimensionality of `H⁰(O_P2 C m)` via monomial support `{0 ≤ i, 0 ≤ j, i + j ≤ m}`. -/
theorem finiteDimensional_H0_O_P2 (m : ℤ) : FiniteDimensional C (P2Coh.H0 (O_P2 C m)) := by
  let S : Finset (ℤ × ℤ) :=
    (Finset.Icc 0 m) ×ˢ (Finset.Icc 0 m)
  let ev : P2Coh.H0 (O_P2 C m) →ₗ[C] (S → C) :=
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

/-- Explicit vanishing `H¹(O_P2 C m) = 0` for EVERY `m : ℤ` via per-monomial 8-case splitting! -/
theorem subsingleton_H1_O_P2 (m : ℤ) : Subsingleton (P2Coh.H1 (O_P2 C m)) := by
  refine ⟨fun q₁ q₂ => ?_⟩
  suffices h0 : ∀ q : P2Coh.H1 (O_P2 C m), q = 0 by rw [h0 q₁, h0 q₂]
  intro q
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [Submodule.Quotient.mk_eq_zero]
  have hcoc : y.1.2.2.1 - y.1.2.1.1 + y.1.1.1 = 0 := LinearMap.mem_ker.mp y.2
  let g0 : (O_P2 C m).M0 := ⟨-(laurFilter (fun p => 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ m < p.1 + p.2) y.1.1.1), fun p hp => by
    have h := Finsupp.mem_support_iff.mp hp
    rw [AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply, neg_ne_zero, laurFilter_coeff] at h
    split_ifs at h with hc
    · exact ⟨hc.1, hc.2.1⟩
    · exact absurd rfl h⟩
  let g1 : (O_P2 C m).M1 := ⟨laurFilter (fun p => p.1 + p.2 ≤ m ∧ 0 ≤ p.2) y.1.1.1, fun p hp => by
    have h := Finsupp.mem_support_iff.mp hp
    rw [laurFilter_coeff] at h
    split_ifs at h with hc
    · exact hc
    · exact absurd rfl h⟩
  let g2 : (O_P2 C m).M2 := ⟨laurFilter (fun p => p.1 + p.2 ≤ m ∧ 0 ≤ p.1) y.1.2.1.1, fun p hp => by
    have h := Finsupp.mem_support_iff.mp hp
    rw [laurFilter_coeff] at h
    split_ifs at h with hc
    · exact hc
    · exact absurd rfl h⟩
  have hcoc_p : ∀ p : ℤ × ℤ, y.1.2.2.1.coeff p - y.1.2.1.1.coeff p + y.1.1.1.coeff p = 0 := fun p => by
    have := congr_arg (fun f : Laur2 C => f.coeff p) hcoc; simpa using this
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
    simp only [g0, g1, AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply, laurFilter_coeff]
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
      simp only [g0, g2, AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply, laurFilter_coeff]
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
      simp only [g1, g2, laurFilter_coeff]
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

instance instFiniteDimensionalH1_O_P2 (m : ℤ) : FiniteDimensional C (P2Coh.H1 (O_P2 C m)) := by
  have := subsingleton_H1_O_P2 (C := C) m
  exact Module.Finite.of_surjective (0 : (Fin 0 → C) →ₗ[C] P2Coh.H1 (O_P2 C m))
    fun x => ⟨0, Subsingleton.elim _ x⟩

/-- Explicit finite-dimensionality of `H²(O_P2 C m)` via monomial support `{i < 0, j < 0, m < i + j}`. -/
theorem finiteDimensional_H2_O_P2 (m : ℤ) : FiniteDimensional C (P2Coh.H2 (O_P2 C m)) := by
  let S : Finset (ℤ × ℤ) := (Finset.Icc (m + 2) (-1)) ×ˢ (Finset.Icc (m + 2) (-1))
  let ψ : (S → C) →ₗ[C] (O_P2 C m).C2 :=
    { toFun := fun c => (∑ p : S, AddMonoidAlgebra.single p.1 (c p) : Laur2 C)
      map_add' := fun c₁ c₂ => by
        change (∑ p : S, AddMonoidAlgebra.single p.1 ((c₁ + c₂) p) : Laur2 C) =
          (∑ p : S, AddMonoidAlgebra.single p.1 (c₁ p)) + (∑ p : S, AddMonoidAlgebra.single p.1 (c₂ p))
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ => AddMonoidAlgebra.single_add _ _ _
      map_smul' := fun r c => by
        change (∑ p : S, AddMonoidAlgebra.single p.1 ((r • c) p) : Laur2 C) =
          r • (∑ p : S, AddMonoidAlgebra.single p.1 (c p))
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun p _ => by rw [Pi.smul_apply, AddMonoidAlgebra.smul_single] }
  let φ : (S → C) →ₗ[C] P2Coh.H2 (O_P2 C m) :=
    (Submodule.mkQ (LinearMap.range (P2Coh.d1 (O_P2 C m)))).comp ψ
  refine Module.Finite.of_surjective φ fun q => ?_
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  let z' : Laur2 C := z
  refine ⟨fun p => z'.coeff p.1, ?_⟩
  change Submodule.Quotient.mk (ψ fun p => z'.coeff p.1) = Submodule.Quotient.mk z
  rw [Submodule.Quotient.eq]
  let r : Laur2 C := (∑ p : S, AddMonoidAlgebra.single p.1 (z'.coeff p.1)) - z'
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
  let y01 : (O_P2 C m).M01 := ⟨laurFilter (fun p => 0 ≤ p.2) r, fun p hp => by
    have h := Finsupp.mem_support_iff.mp hp; rw [laurFilter_coeff] at h
    split_ifs at h with hc; exact hc; exact absurd rfl h⟩
  let y02 : (O_P2 C m).M02 := ⟨-(laurFilter (fun p => p.2 < 0 ∧ 0 ≤ p.1) r), fun p hp => by
    have h := Finsupp.mem_support_iff.mp hp
    rw [AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply, neg_ne_zero, laurFilter_coeff] at h
    split_ifs at h with hc; exact hc.2; exact absurd rfl h⟩
  let y12 : (O_P2 C m).M12 := ⟨laurFilter (fun p => p.2 < 0 ∧ p.1 < 0 ∧ p.1 + p.2 ≤ m) r, fun p hp => by
    have h := Finsupp.mem_support_iff.mp hp; rw [laurFilter_coeff] at h
    split_ifs at h with hc; exact hc.2.2; exact absurd rfl h⟩
  refine ⟨(y01, y02, y12), ?_⟩
  change (y12.1 - y02.1 + y01.1 : Laur2 C) = r
  apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro p
  change y12.1.coeff p - y02.1.coeff p + y01.1.coeff p = r.coeff p
  simp only [y01, y02, y12, AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply, laurFilter_coeff]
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

private lemma pi_awayLoc {R S : Type*} [CommRing R] [CommRing S]
    {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module S N]
    {i : R →+* S} {s : R} {f : M → N} (hf : IsAwayLoc i s f) (n : ℕ) :
    IsAwayLoc i s (fun (x : Fin n → M) j => f (x j)) := by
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

/-- Finite direct sum `Fin n → O_P2 C m` as a coherent sheaf `P2Coh C`. -/
def finSumO (C : Type*) [Field C] (n : ℕ) (m : ℤ) : P2Coh C where
  M0 := Fin n → (O_P2 C m).M0
  M1 := Fin n → (O_P2 C m).M1
  M2 := Fin n → (O_P2 C m).M2
  M01 := Fin n → (O_P2 C m).M01
  M02 := Fin n → (O_P2 C m).M02
  M12 := Fin n → (O_P2 C m).M12
  M012 := Fin n → (O_P2 C m).M012
  r0_01 := { toFun := fun x i => (O_P2 C m).r0_01 (x i), map_add' := fun _ _ => funext fun _ => map_add _ _ _,
             map_smul' := fun c x => funext fun i => (O_P2 C m).r0_01.map_smul c (x i) }
  r1_01 := { toFun := fun x i => (O_P2 C m).r1_01 (x i), map_add' := fun _ _ => funext fun _ => map_add _ _ _,
             map_smul' := fun c x => funext fun i => (O_P2 C m).r1_01.map_smul c (x i) }
  r0_02 := { toFun := fun x i => (O_P2 C m).r0_02 (x i), map_add' := fun _ _ => funext fun _ => map_add _ _ _,
             map_smul' := fun c x => funext fun i => (O_P2 C m).r0_02.map_smul c (x i) }
  r2_02 := { toFun := fun x i => (O_P2 C m).r2_02 (x i), map_add' := fun _ _ => funext fun _ => map_add _ _ _,
             map_smul' := fun c x => funext fun i => (O_P2 C m).r2_02.map_smul c (x i) }
  r1_12 := { toFun := fun x i => (O_P2 C m).r1_12 (x i), map_add' := fun _ _ => funext fun _ => map_add _ _ _,
             map_smul' := fun c x => funext fun i => (O_P2 C m).r1_12.map_smul c (x i) }
  r2_12 := { toFun := fun x i => (O_P2 C m).r2_12 (x i), map_add' := fun _ _ => funext fun _ => map_add _ _ _,
             map_smul' := fun c x => funext fun i => (O_P2 C m).r2_12.map_smul c (x i) }
  r01_012 := { toFun := fun x i => (O_P2 C m).r01_012 (x i), map_add' := fun _ _ => funext fun _ => map_add _ _ _,
               map_smul' := fun c x => funext fun i => (O_P2 C m).r01_012.map_smul c (x i) }
  r02_012 := { toFun := fun x i => (O_P2 C m).r02_012 (x i), map_add' := fun _ _ => funext fun _ => map_add _ _ _,
               map_smul' := fun c x => funext fun i => (O_P2 C m).r02_012.map_smul c (x i) }
  r12_012 := { toFun := fun x i => (O_P2 C m).r12_012 (x i), map_add' := fun _ _ => funext fun _ => map_add _ _ _,
               map_smul' := fun c x => funext fun i => (O_P2 C m).r12_012.map_smul c (x i) }
  loc0_01 := pi_awayLoc (O_P2 C m).loc0_01 n
  loc1_01 := pi_awayLoc (O_P2 C m).loc1_01 n
  loc0_02 := pi_awayLoc (O_P2 C m).loc0_02 n
  loc2_02 := pi_awayLoc (O_P2 C m).loc2_02 n
  loc1_12 := pi_awayLoc (O_P2 C m).loc1_12 n
  loc2_12 := pi_awayLoc (O_P2 C m).loc2_12 n
  loc01_012 := pi_awayLoc (O_P2 C m).loc01_012 n
  loc02_012 := pi_awayLoc (O_P2 C m).loc02_012 n
  loc12_012 := pi_awayLoc (O_P2 C m).loc12_012 n
  comm0 := fun x => funext fun i => (O_P2 C m).comm0 (x i)
  comm1 := fun x => funext fun i => (O_P2 C m).comm1 (x i)
  comm2 := fun x => funext fun i => (O_P2 C m).comm2 (x i)

-- Finite-dimensionality of `H⁰, H¹, H²` for `finSumO C n m` (coordinate-wise equivalence!)
lemma finiteDimensional_H0_finSumO (n : ℕ) (m : ℤ) : FiniteDimensional C (P2Coh.H0 (finSumO C n m)) := by
  have := finiteDimensional_H0_O_P2 (C := C) m
  let get0 : (finSumO C n m).M0 → (Fin n → (O_P2 C m).M0) := id
  let get1 : (finSumO C n m).M1 → (Fin n → (O_P2 C m).M1) := id
  let get2 : (finSumO C n m).M2 → (Fin n → (O_P2 C m).M2) := id
  let φ : P2Coh.H0 (finSumO C n m) →ₗ[C] (Fin n → P2Coh.H0 (O_P2 C m)) :=
    { toFun := fun x i => ⟨(get0 x.1.1 i, get1 x.1.2.1 i, get2 x.1.2.2 i), by
        have h := LinearMap.mem_ker.mp x.2
        have h1 : (O_P2 C m).r1_01 (get1 x.1.2.1 i) - (O_P2 C m).r0_01 (get0 x.1.1 i) = 0 :=
          congr_fun (congr_arg Prod.fst h : (fun j => (O_P2 C m).r1_01 (get1 x.1.2.1 j) - (O_P2 C m).r0_01 (get0 x.1.1 j)) = 0) i
        have h2 : (O_P2 C m).r2_02 (get2 x.1.2.2 i) - (O_P2 C m).r0_02 (get0 x.1.1 i) = 0 :=
          congr_fun (congr_arg (fun p => p.2.1) h : (fun j => (O_P2 C m).r2_02 (get2 x.1.2.2 j) - (O_P2 C m).r0_02 (get0 x.1.1 j)) = 0) i
        have h3 : (O_P2 C m).r2_12 (get2 x.1.2.2 i) - (O_P2 C m).r1_12 (get1 x.1.2.1 i) = 0 :=
          congr_fun (congr_arg (fun p => p.2.2) h : (fun j => (O_P2 C m).r2_12 (get2 x.1.2.2 j) - (O_P2 C m).r1_12 (get1 x.1.2.1 j)) = 0) i
        exact Prod.ext h1 (Prod.ext h2 h3)⟩
      map_add' := fun _ _ => funext fun _ => rfl
      map_smul' := fun _ _ => funext fun _ => rfl }
  refine FiniteDimensional.of_injective φ fun x y h => Subtype.ext ?_
  refine Prod.ext (funext fun i => congr_arg (fun z => z.1.1) (congr_fun h i))
    (Prod.ext (funext fun i => congr_arg (fun z => z.1.2.1) (congr_fun h i))
      (funext fun i => congr_arg (fun z => z.1.2.2) (congr_fun h i)))

lemma finiteDimensional_H1_finSumO (n : ℕ) (m : ℤ) : FiniteDimensional C (P2Coh.H1 (finSumO C n m)) := by
  have hsub : Subsingleton (P2Coh.H1 (finSumO C n m)) := ⟨fun q₁ q₂ => by
    suffices h0 : ∀ q : P2Coh.H1 (finSumO C n m), q = 0 by rw [h0 q₁, h0 q₂]
    intro q; obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [Submodule.Quotient.mk_eq_zero]
    let y01 : Fin n → (O_P2 C m).M01 := y.1.1
    let y02 : Fin n → (O_P2 C m).M02 := y.1.2.1
    let y12 : Fin n → (O_P2 C m).M12 := y.1.2.2
    have hcoord : ∀ i : Fin n, ∃ x : P2Coh.C0 (O_P2 C m), P2Coh.d0 (O_P2 C m) x = (y01 i, y02 i, y12 i) := fun i => by
      have hyi : P2Coh.d1 (O_P2 C m) (y01 i, y02 i, y12 i) = 0 :=
        congr_fun (LinearMap.mem_ker.mp y.2 : (fun j => P2Coh.d1 (O_P2 C m) (y01 j, y02 j, y12 j)) = 0) i
      have h0 := (subsingleton_H1_O_P2 (C := C) m).elim
        (Submodule.Quotient.mk (p := P2Coh.B1 (O_P2 C m)) ⟨(y01 i, y02 i, y12 i), hyi⟩) 0
      exact (Submodule.Quotient.mk_eq_zero _).mp h0
    choose xi hxi using hcoord
    refine ⟨((fun i => (xi i).1 : (finSumO C n m).M0), (fun i => (xi i).2.1 : (finSumO C n m).M1),
      (fun i => (xi i).2.2 : (finSumO C n m).M2)), ?_⟩
    exact Prod.ext (funext fun i => congr_arg Prod.fst (hxi i))
      (Prod.ext (funext fun i => congr_arg (fun p => p.2.1) (hxi i))
        (funext fun i => congr_arg (fun p => p.2.2) (hxi i)))⟩
  exact Module.Finite.of_surjective (0 : (Fin 0 → C) →ₗ[C] P2Coh.H1 (finSumO C n m))
    fun x => ⟨0, hsub.elim _ x⟩

lemma finiteDimensional_H2_finSumO (n : ℕ) (m : ℤ) : FiniteDimensional C (P2Coh.H2 (finSumO C n m)) := by
  have := finiteDimensional_H2_O_P2 (C := C) m
  let get2 : (finSumO C n m).C2 → (Fin n → (O_P2 C m).C2) := id
  let φ : P2Coh.H2 (finSumO C n m) →ₗ[C] (Fin n → P2Coh.H2 (O_P2 C m)) :=
    Submodule.liftQ _
      { toFun := fun z i => Submodule.Quotient.mk (get2 z i)
        map_add' := fun _ _ => funext fun _ => rfl
        map_smul' := fun _ _ => funext fun _ => rfl }
      (by
        rintro _ ⟨y, rfl⟩
        let y01 : Fin n → (O_P2 C m).M01 := y.1
        let y02 : Fin n → (O_P2 C m).M02 := y.2.1
        let y12 : Fin n → (O_P2 C m).M12 := y.2.2
        exact funext fun i => (Submodule.Quotient.mk_eq_zero _).mpr ⟨(y01 i, y02 i, y12 i), rfl⟩)
  refine FiniteDimensional.of_injective φ fun q₁ q₂ h => ?_
  obtain ⟨z₁, rfl⟩ := Submodule.Quotient.mk_surjective _ q₁
  obtain ⟨z₂, rfl⟩ := Submodule.Quotient.mk_surjective _ q₂
  rw [Submodule.Quotient.eq]
  have hcoord : ∀ i : Fin n, ∃ y : P2Coh.C1 (O_P2 C m), P2Coh.d1 (O_P2 C m) y = get2 z₁ i - get2 z₂ i := fun i =>
    (Submodule.Quotient.eq (p := LinearMap.range (P2Coh.d1 (O_P2 C m)))).mp (congr_fun h i)
  choose yi hyi using hcoord
  exact ⟨((fun i => (yi i).1 : (finSumO C n m).M01), (fun i => (yi i).2.1 : (finSumO C n m).M02),
    (fun i => (yi i).2.2 : (finSumO C n m).M12)), funext hyi⟩

/-- Constructing a morphism `O_P2 C (-k) → F` from a compatible triple `(s0, s1, s2)` of sections:
`r1_01 s1 = u^k • r0_01 s0`, `r2_02 s2 = v^k • r0_02 s0`, `r1_12 s1 = (v/u)^k • r2_12 s2`!
WAIT: check signs! In `O_P2 C (-k)`:
- `M0` is generated by `1 = mon 0 0` over `A0`,
- `M1` is generated by `mon (-k) 0 = u^{-k}` over `A1`,
- `M2` is generated by `mon 0 (-k) = v^{-k}` over `A2`,
- `M01` is generated by `1 = u^k * mon (-k) 0` over `A01`,
- `M02` is generated by `1 = v^k * mon 0 (-k)` over `A02`,
- `M12` is generated by `mon (-k) 0 = (v/u)^k * mon 0 (-k)` over `A12`!
So if we send:
- `1 ∈ M0 ↦ s0`,
- `mon (-k) 0 ∈ M1 ↦ s1`,
- `mon 0 (-k) ∈ M2 ↦ s2`,
then compatibility on overlaps is:
- on `U01`: `r1_01 s1 = (u^{-k}) • r0_01 s0` (i.e. `u^k • r1_01 s1 = r0_01 s0`),
- on `U02`: `r2_02 s2 = (v^{-k}) • r0_02 s0` (i.e. `v^k • r2_02 s2 = r0_02 s0`),
- on `U12`: `r1_12 s1 = (v/u)^k • r2_12 s2`!
CHECK ON `U012`: `r12_012 (r1_12 s1) = r01_012 (r1_01 s1) = u^{-k} • r01_012 (r0_01 s0) = u^{-k} • r02_012 (r0_02 s0) = u^{-k} v^k • r02_012 (r2_02 s2) = (v/u)^k • r12_012 (r2_12 s2)`! EXACT MATCH!! -/
def homFromO {F : P2Coh C} (k : ℕ) (s0 : F.M0) (s1 : F.M1) (s2 : F.M2)
    (h01 : F.r1_01 s1 = ((uUnit01 (C := C))⁻¹ : (A01 C)ˣ).1 ^ k • F.r0_01 s0)
    (h02 : F.r2_02 s2 = ((vUnit02 (C := C))⁻¹ : (A02 C)ˣ).1 ^ k • F.r0_02 s0)
    (h12 : F.r1_12 s1 = (vuUnit12 (C := C)).1 ^ k • F.r2_12 s2) :
    P2Coh.Hom (O_P2 C (-(k : ℤ))) F where
  f0 := { toFun := fun a => (⟨a.1, a.2⟩ : A0 C) • s0
          map_add' := fun a b => add_smul (⟨a.1, a.2⟩ : A0 C) ⟨b.1, b.2⟩ s0
          map_smul' := fun r a => mul_smul r ⟨a.1, a.2⟩ s0 }
  f1 := { toFun := fun a => (⟨mon C (k : ℤ) 0 * a.1, by
              intro p hp
              have h1 := Finsupp.mem_support_iff.mp hp
              rw [mul_mon_coeff] at h1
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
              rw [mul_mon_coeff] at h1
              have h2 := a.2 _ (Finsupp.mem_support_iff.mpr h1)
              dsimp at h2; exact ⟨by omega, by omega⟩⟩ : A2 C) • s2
          map_add' := fun a b => by
            rw [← add_smul]; congr 1; apply Subtype.ext
            change mon C 0 (k : ℤ) * (a.1 + b.1) = mon C 0 (k : ℤ) * a.1 + mon C 0 (k : ℤ) * b.1
            exact mul_add _ _ _
          map_smul' := fun r a => by
            dsimp only [RingHom.id_apply]; rw [← mul_smul]; congr 1; apply Subtype.ext
            change mon C 0 (k : ℤ) * (r.1 * a.1) = r.1 * (mon C 0 (k : ℤ) * a.1); ring }
  f01 := { toFun := fun a => (⟨a.1, a.2⟩ : A01 C) • F.r0_01 s0
           map_add' := fun a b => add_smul (⟨a.1, a.2⟩ : A01 C) ⟨b.1, b.2⟩ _
           map_smul' := fun r a => mul_smul r ⟨a.1, a.2⟩ _ }
  f02 := { toFun := fun a => (⟨a.1, a.2⟩ : A02 C) • F.r0_02 s0
           map_add' := fun a b => add_smul (⟨a.1, a.2⟩ : A02 C) ⟨b.1, b.2⟩ _
           map_smul' := fun r a => mul_smul r ⟨a.1, a.2⟩ _ }
  f12 := { toFun := fun a => (⟨mon C (k : ℤ) 0 * a.1, by
              intro p hp
              have h1 := Finsupp.mem_support_iff.mp hp
              rw [mul_mon_coeff] at h1
              have h2 := a.2 _ (Finsupp.mem_support_iff.mpr h1)
              dsimp at h2; omega⟩ : A12 C) • F.r1_12 s1
           map_add' := fun a b => by
             rw [← add_smul]; congr 1; apply Subtype.ext
             change mon C (k : ℤ) 0 * (a.1 + b.1) = mon C (k : ℤ) 0 * a.1 + mon C (k : ℤ) 0 * b.1
             exact mul_add _ _ _
           map_smul' := fun r a => by
             dsimp only [RingHom.id_apply]; rw [← mul_smul]; congr 1; apply Subtype.ext
             change mon C (k : ℤ) 0 * (r.1 * a.1) = r.1 * (mon C (k : ℤ) 0 * a.1); ring }
  f012 := { toFun := fun a => (id a : Laur2 C) • F.r01_012 (F.r0_01 s0)
            map_add' := fun a b => add_smul (id a : Laur2 C) (id b : Laur2 C) _
            map_smul' := fun r a => mul_smul r (id a : Laur2 C) _ }
  comm0_01 := fun a => by
    change (⟨a.1, _⟩ : A01 C) • F.r0_01 s0 = F.r0_01 ((⟨a.1, a.2⟩ : A0 C) • s0)
    rw [F.loc0_01.map_smul]; rfl
  comm1_01 := fun a => by
    change (⟨a.1, _⟩ : A01 C) • F.r0_01 s0 = F.r1_01 ((⟨mon C (k : ℤ) 0 * a.1, _⟩ : A1 C) • s1)
    rw [F.loc1_01.map_smul, h01, smul_smul]
    congr 1; apply Subtype.ext
    change a.1 = (mon C (k : ℤ) 0 * a.1) * (mon C (-1) 0) ^ k
    rw [mon_pow, mul_comm (mon C (k : ℤ) 0), mul_assoc]
    have h1 : mon C (k : ℤ) 0 * mon C ((k : ℤ) * (-1)) ((k : ℤ) * 0) = 1 := by
      rw [mon_mul]; simp [mon_zero_zero]
    rw [h1, mul_one]
  comm0_02 := fun a => by
    change (⟨a.1, _⟩ : A02 C) • F.r0_02 s0 = F.r0_02 ((⟨a.1, a.2⟩ : A0 C) • s0)
    rw [F.loc0_02.map_smul]; rfl
  comm2_02 := fun a => by
    change (⟨a.1, _⟩ : A02 C) • F.r0_02 s0 = F.r2_02 ((⟨mon C 0 (k : ℤ) * a.1, _⟩ : A2 C) • s2)
    rw [F.loc2_02.map_smul, h02, smul_smul]
    congr 1; apply Subtype.ext
    change a.1 = (mon C 0 (k : ℤ) * a.1) * (mon C 0 (-1)) ^ k
    rw [mon_pow, mul_comm (mon C 0 (k : ℤ)), mul_assoc]
    have h1 : mon C 0 (k : ℤ) * mon C ((k : ℤ) * 0) ((k : ℤ) * (-1)) = 1 := by
      rw [mon_mul]; simp [mon_zero_zero]
    rw [h1, mul_one]
  comm1_12 := fun a => by
    change (⟨mon C (k : ℤ) 0 * a.1, _⟩ : A12 C) • F.r1_12 s1 =
      F.r1_12 ((⟨mon C (k : ℤ) 0 * a.1, _⟩ : A1 C) • s1)
    rw [F.loc1_12.map_smul]; rfl
  comm2_12 := fun a => by
    change (⟨mon C (k : ℤ) 0 * a.1, _⟩ : A12 C) • F.r1_12 s1 =
      F.r2_12 ((⟨mon C 0 (k : ℤ) * a.1, _⟩ : A2 C) • s2)
    rw [F.loc2_12.map_smul, h12, smul_smul]
    congr 1; apply Subtype.ext
    change (mon C (k : ℤ) 0 * a.1) * (mon C (-1) 1) ^ k = mon C 0 (k : ℤ) * a.1
    rw [mon_pow, mul_comm (mon C (k : ℤ) 0), mul_assoc]
    have h1 : mon C (k : ℤ) 0 * mon C ((k : ℤ) * (-1)) ((k : ℤ) * 1) = mon C 0 (k : ℤ) := by
      rw [mon_mul]; simp
    rw [h1, mul_comm]
  comm01_012 := fun a => by
    change a.1 • F.r01_012 (F.r0_01 s0) = F.r01_012 ((⟨a.1, a.2⟩ : A01 C) • F.r0_01 s0)
    rw [F.loc01_012.map_smul]; rfl
  comm02_012 := fun a => by
    change a.1 • F.r01_012 (F.r0_01 s0) = F.r02_012 ((⟨a.1, a.2⟩ : A02 C) • F.r0_02 s0)
    rw [F.loc02_012.map_smul, ← F.comm0]; rfl
  comm12_012 := fun a => by
    change a.1 • F.r01_012 (F.r0_01 s0) = F.r12_012 ((⟨mon C (k : ℤ) 0 * a.1, _⟩ : A12 C) • F.r1_12 s1)
    rw [F.loc12_012.map_smul, ← F.comm1, h01, F.loc01_012.map_smul, smul_smul]
    congr 1
    change a.1 = (mon C (k : ℤ) 0 * a.1) * (mon C (-1) 0) ^ k
    rw [mon_pow, mul_comm (mon C (k : ℤ) 0), mul_assoc]
    have h1 : mon C (k : ℤ) 0 * mon C ((k : ℤ) * (-1)) ((k : ℤ) * 0) = 1 := by
      rw [mon_mul]; simp [mon_zero_zero]
    rw [h1, mul_one]

/-- Helper: lift ANY section `g ∈ F.M0` to a compatible triple for some `k : ℕ`, with `s0 = g`! -/
private lemma lift_section_M0 (F : P2Coh C) (g : F.M0) :
    ∃ (k : ℕ) (s1 : F.M1) (s2 : F.M2),
      F.r1_01 s1 = ((uUnit01 (C := C))⁻¹ : (A01 C)ˣ).1 ^ k • F.r0_01 g ∧
      F.r2_02 s2 = ((vUnit02 (C := C))⁻¹ : (A02 C)ˣ).1 ^ k • F.r0_02 g ∧
      F.r1_12 s1 = (vuUnit12 (C := C)).1 ^ k • F.r2_12 s2 := by
  obtain ⟨n1, x1, hx1⟩ := F.loc1_01.surj (F.r0_01 g)
  obtain ⟨n2, x2, hx2⟩ := F.loc2_02.surj (F.r0_02 g)
  let k0 := max n1 n2
  let y1 : F.M1 := (uInvA1 (C := C)) ^ (k0 - n1) • x1
  let y2 : F.M2 := (vInvA2 (C := C)) ^ (k0 - n2) • x2
  have hy1 : F.r1_01 y1 = ((uUnit01 (C := C))⁻¹ : (A01 C)ˣ).1 ^ k0 • F.r0_01 g := by
    rw [F.loc1_01.map_smul, map_pow, hx1, smul_smul, ← pow_add, Nat.sub_add_cancel (le_max_left n1 n2)]; rfl
  have hy2 : F.r2_02 y2 = ((vUnit02 (C := C))⁻¹ : (A02 C)ˣ).1 ^ k0 • F.r0_02 g := by
    rw [F.loc2_02.map_smul, map_pow, hx2, smul_smul, ← pow_add, Nat.sub_add_cancel (le_max_right n1 n2)]; rfl
  have hdiff0 : F.r12_012 (F.r1_12 y1 - (vuUnit12 (C := C)).1 ^ k0 • F.r2_12 y2) = 0 := by
    rw [map_sub, ← F.comm1, F.loc12_012.map_smul, ← F.comm2, hy1, hy2,
      F.loc01_012.map_smul, F.loc02_012.map_smul, ← F.comm0, smul_smul]
    suffices heq : inc01_012.toRingHom (((uUnit01 (C := C))⁻¹ : (A01 C)ˣ).1 ^ k0) =
        inc12_012.toRingHom ((vuUnit12 (C := C)).1 ^ k0) * inc02_012.toRingHom (((vUnit02 (C := C))⁻¹ : (A02 C)ˣ).1 ^ k0) by
      rw [heq, sub_self]
    change (mon C (-1) 0) ^ k0 = (mon C (-1) 1) ^ k0 * (mon C 0 (-1)) ^ k0
    rw [← mul_pow, mon_mul]; simp
  obtain ⟨m, hm⟩ := F.loc12_012.ker _ hdiff0
  refine ⟨k0 + m, (uInvA1 (C := C)) ^ m • y1, (vInvA2 (C := C)) ^ m • y2, ?_, ?_, ?_⟩
  · rw [F.loc1_01.map_smul, map_pow, hy1, smul_smul]
    congr 1; apply Subtype.ext; change (mon C (-1) 0) ^ m * (mon C (-1) 0) ^ k0 = (mon C (-1) 0) ^ (k0 + m)
    rw [← pow_add, add_comm]
  · rw [F.loc2_02.map_smul, map_pow, hy2, smul_smul]
    congr 1; apply Subtype.ext; change (mon C 0 (-1)) ^ m * (mon C 0 (-1)) ^ k0 = (mon C 0 (-1)) ^ (k0 + m)
    rw [← pow_add, add_comm]
  · rw [F.loc1_12.map_smul, F.loc2_12.map_smul, smul_smul]
    have hsm : (inc1_12.toRingHom ((uInvA1 (C := C)) ^ m)) • F.r1_12 y1 = (uInvA12 (C := C)) ^ m • F.r1_12 y1 := by
      congr 1
    rw [hsm]
    have hm' : (uInvA12 (C := C)) ^ m • F.r1_12 y1 = ((uInvA12 (C := C)) ^ m * (vuUnit12 (C := C)).1 ^ k0) • F.r2_12 y2 := by
      rw [smul_sub, sub_eq_zero, smul_smul] at hm; exact hm
    rw [hm']; congr 1; apply Subtype.ext
    change (mon C (-1) 0) ^ m * (mon C (-1) 1) ^ k0 = (mon C (-1) 1) ^ (k0 + m) * (mon C 0 (-1)) ^ m
    rw [mon_pow, mon_pow, mon_pow, mon_pow, mon_mul, mon_mul]; congr 1 <;> push_cast <;> ring

/-- Helper: lift ANY section `g ∈ F.M1` to a compatible triple for some `k : ℕ`, with `s1 = g`! -/
private lemma lift_section_M1 (F : P2Coh C) (g : F.M1) :
    ∃ (k : ℕ) (s0 : F.M0) (s2 : F.M2),
      F.r1_01 g = ((uUnit01 (C := C))⁻¹ : (A01 C)ˣ).1 ^ k • F.r0_01 s0 ∧
      F.r2_02 s2 = ((vUnit02 (C := C))⁻¹ : (A02 C)ˣ).1 ^ k • F.r0_02 s0 ∧
      F.r1_12 g = (vuUnit12 (C := C)).1 ^ k • F.r2_12 s2 := by
  obtain ⟨n0, x0, hx0⟩ := F.loc0_01.surj (F.r1_01 g)
  obtain ⟨n2, x2, hx2⟩ := F.loc2_12.surj (F.r1_12 g)
  let k0 := max n0 n2
  let y0 : F.M0 := (uA0 (C := C)) ^ (k0 - n0) • x0
  let y2 : F.M2 := (uvA2 (C := C)) ^ (k0 - n2) • x2
  have hy0 : F.r0_01 y0 = (uUnit01 (C := C)).1 ^ k0 • F.r1_01 g := by
    rw [F.loc0_01.map_smul, map_pow, hx0, smul_smul]
    congr 1; apply Subtype.ext; change (mon C 1 0) ^ (k0 - n0) * (mon C 1 0) ^ n0 = (mon C 1 0) ^ k0
    rw [← pow_add, Nat.sub_add_cancel (le_max_left n0 n2)]
  have hy2 : F.r2_12 y2 = ((vuUnit12 (C := C))⁻¹ : (A12 C)ˣ).1 ^ k0 • F.r1_12 g := by
    rw [F.loc2_12.map_smul, map_pow, hx2, smul_smul]
    congr 1; apply Subtype.ext; change (mon C 1 (-1)) ^ (k0 - n2) * (mon C 1 (-1)) ^ n2 = (mon C 1 (-1)) ^ k0
    rw [← pow_add, Nat.sub_add_cancel (le_max_right n0 n2)]
  have hdiff0 : F.r02_012 (F.r2_02 y2 - ((vUnit02 (C := C))⁻¹ : (A02 C)ˣ).1 ^ k0 • F.r0_02 y0) = 0 := by
    rw [map_sub, F.comm2, hy2, F.loc12_012.map_smul, ← F.comm1, F.loc02_012.map_smul, ← F.comm0, hy0,
      F.loc01_012.map_smul, smul_smul]
    suffices heq : inc12_012.toRingHom (((vuUnit12 (C := C))⁻¹ : (A12 C)ˣ).1 ^ k0) =
        inc02_012.toRingHom (((vUnit02 (C := C))⁻¹ : (A02 C)ˣ).1 ^ k0) * inc01_012.toRingHom ((uUnit01 (C := C)).1 ^ k0) by
      rw [heq, sub_self]
    change (mon C 1 (-1)) ^ k0 = (mon C 0 (-1)) ^ k0 * (mon C 1 0) ^ k0
    rw [← mul_pow, mon_mul]; simp
  obtain ⟨m, hm⟩ := F.loc02_012.ker _ hdiff0
  refine ⟨k0 + m, (uA0 (C := C)) ^ m • y0, (uvA2 (C := C)) ^ m • y2, ?_, ?_, ?_⟩
  · rw [F.loc0_01.map_smul, map_pow, hy0, smul_smul, smul_smul]
    have h1 : (((uUnit01 (C := C))⁻¹ : (A01 C)ˣ).1 ^ (k0 + m) * (inc0_01.toRingHom (uA0 (C := C))) ^ m) * (uUnit01 (C := C)).1 ^ k0 = 1 := by
      apply Subtype.ext; change ((mon C (-1) 0) ^ (k0 + m) * (mon C 1 0) ^ m) * (mon C 1 0) ^ k0 = 1
      rw [mul_assoc, ← pow_add, add_comm m k0, ← mul_pow, mon_mul]; simp [mon_zero_zero]
    rw [h1, one_smul]
  · rw [F.loc2_02.map_smul, F.loc0_02.map_smul, smul_smul]
    have hsm : inc2_02.toRingHom ((uvA2 (C := C)) ^ m) = (uA02 (C := C)) ^ m * ((vUnit02 (C := C))⁻¹ : (A02 C)ˣ).1 ^ m := by
      apply Subtype.ext; change (mon C 1 (-1)) ^ m = (mon C 1 0) ^ m * (mon C 0 (-1)) ^ m
      rw [← mul_pow, mon_mul]; simp
    rw [hsm, mul_comm ((uA02 (C := C)) ^ m), mul_smul]
    have hm' : (uA02 (C := C)) ^ m • F.r2_02 y2 = ((uA02 (C := C)) ^ m * ((vUnit02 (C := C))⁻¹ : (A02 C)ˣ).1 ^ k0) • F.r0_02 y0 := by
      rw [smul_sub, sub_eq_zero, smul_smul] at hm; exact hm
    rw [hm', smul_smul]; congr 1; apply Subtype.ext
    change (mon C 0 (-1)) ^ m * ((mon C 1 0) ^ m * (mon C 0 (-1)) ^ k0) =
      (mon C 0 (-1)) ^ (k0 + m) * (mon C 1 0) ^ m
    rw [pow_add]; ring
  · rw [F.loc2_12.map_smul, map_pow, hy2, smul_smul, smul_smul]
    have h1 : ((vuUnit12 (C := C)).1 ^ (k0 + m) * inc2_12.toRingHom (uvA2 (C := C)) ^ m) * ((vuUnit12 (C := C))⁻¹ : (A12 C)ˣ).1 ^ k0 = 1 := by
      apply Subtype.ext; change ((mon C (-1) 1) ^ (k0 + m) * (mon C 1 (-1)) ^ m) * (mon C 1 (-1)) ^ k0 = 1
      rw [mul_assoc, ← pow_add, add_comm m k0, ← mul_pow, mon_mul]; simp [mon_zero_zero]
    rw [h1, one_smul]

/-- Helper: lift ANY section `g ∈ F.M2` to a compatible triple for some `k : ℕ`, with `s2 = g`! -/
private lemma lift_section_M2 (F : P2Coh C) (g : F.M2) :
    ∃ (k : ℕ) (s0 : F.M0) (s1 : F.M1),
      F.r1_01 s1 = ((uUnit01 (C := C))⁻¹ : (A01 C)ˣ).1 ^ k • F.r0_01 s0 ∧
      F.r2_02 g = ((vUnit02 (C := C))⁻¹ : (A02 C)ˣ).1 ^ k • F.r0_02 s0 ∧
      F.r1_12 s1 = (vuUnit12 (C := C)).1 ^ k • F.r2_12 g := by
  obtain ⟨n0, x0, hx0⟩ := F.loc0_02.surj (F.r2_02 g)
  obtain ⟨n1, x1, hx1⟩ := F.loc1_12.surj (F.r2_12 g)
  let k0 := max n0 n1
  let y0 : F.M0 := (vA0 (C := C)) ^ (k0 - n0) • x0
  let y1 : F.M1 := (vuA1 (C := C)) ^ (k0 - n1) • x1
  have hy0 : F.r0_02 y0 = (vUnit02 (C := C)).1 ^ k0 • F.r2_02 g := by
    rw [F.loc0_02.map_smul, map_pow, hx0, smul_smul]
    congr 1; apply Subtype.ext; change (mon C 0 1) ^ (k0 - n0) * (mon C 0 1) ^ n0 = (mon C 0 1) ^ k0
    rw [← pow_add, Nat.sub_add_cancel (le_max_left n0 n1)]
  have hy1 : F.r1_12 y1 = (vuUnit12 (C := C)).1 ^ k0 • F.r2_12 g := by
    rw [F.loc1_12.map_smul, map_pow, hx1, smul_smul]
    congr 1; apply Subtype.ext; change (mon C (-1) 1) ^ (k0 - n1) * (mon C (-1) 1) ^ n1 = (mon C (-1) 1) ^ k0
    rw [← pow_add, Nat.sub_add_cancel (le_max_right n0 n1)]
  have hdiff0 : F.r01_012 (F.r1_01 y1 - ((uUnit01 (C := C))⁻¹ : (A01 C)ˣ).1 ^ k0 • F.r0_01 y0) = 0 := by
    rw [map_sub, F.comm1, hy1, F.loc12_012.map_smul, ← F.comm2, F.loc01_012.map_smul, F.comm0, hy0,
      F.loc02_012.map_smul, smul_smul]
    suffices heq : inc12_012.toRingHom ((vuUnit12 (C := C)).1 ^ k0) =
        inc01_012.toRingHom (((uUnit01 (C := C))⁻¹ : (A01 C)ˣ).1 ^ k0) * inc02_012.toRingHom ((vUnit02 (C := C)).1 ^ k0) by
      rw [heq, sub_self]
    change (mon C (-1) 1) ^ k0 = (mon C (-1) 0) ^ k0 * (mon C 0 1) ^ k0
    rw [← mul_pow, mon_mul]; simp
  obtain ⟨m, hm⟩ := F.loc01_012.ker _ hdiff0
  refine ⟨k0 + m, (vA0 (C := C)) ^ m • y0, (vuA1 (C := C)) ^ m • y1, ?_, ?_, ?_⟩
  · rw [F.loc1_01.map_smul, F.loc0_01.map_smul, smul_smul]
    have hsm : inc1_01.toRingHom ((vuA1 (C := C)) ^ m) = (vA01 (C := C)) ^ m * ((uUnit01 (C := C))⁻¹ : (A01 C)ˣ).1 ^ m := by
      apply Subtype.ext; change (mon C (-1) 1) ^ m = (mon C 0 1) ^ m * (mon C (-1) 0) ^ m
      rw [← mul_pow, mon_mul]; simp
    rw [hsm, mul_comm ((vA01 (C := C)) ^ m), mul_smul]
    have hm' : (vA01 (C := C)) ^ m • F.r1_01 y1 = ((vA01 (C := C)) ^ m * ((uUnit01 (C := C))⁻¹ : (A01 C)ˣ).1 ^ k0) • F.r0_01 y0 := by
      rw [smul_sub, sub_eq_zero, smul_smul] at hm; exact hm
    rw [hm', smul_smul]; congr 1; apply Subtype.ext
    change (mon C (-1) 0) ^ m * ((mon C 0 1) ^ m * (mon C (-1) 0) ^ k0) =
      (mon C (-1) 0) ^ (k0 + m) * (mon C 0 1) ^ m
    rw [pow_add]; ring
  · rw [F.loc0_02.map_smul, map_pow, hy0, smul_smul, smul_smul]
    have h1 : (((vUnit02 (C := C))⁻¹ : (A02 C)ˣ).1 ^ (k0 + m) * (inc0_02.toRingHom (vA0 (C := C))) ^ m) * (vUnit02 (C := C)).1 ^ k0 = 1 := by
      apply Subtype.ext; change ((mon C 0 (-1)) ^ (k0 + m) * (mon C 0 1) ^ m) * (mon C 0 1) ^ k0 = 1
      rw [mul_assoc, ← pow_add, add_comm m k0, ← mul_pow, mon_mul]; simp [mon_zero_zero]
    rw [h1, one_smul]
  · rw [F.loc1_12.map_smul, map_pow, hy1, smul_smul]
    congr 1; apply Subtype.ext; change (mon C (-1) 1) ^ m * (mon C (-1) 1) ^ k0 = (mon C (-1) 1) ^ (k0 + m)
    rw [← pow_add, add_comm]

/-- Combine `n` morphisms `O_P2 C (-k) → F` into a single morphism `finSumO C n (-k) → F`. -/
def sumHomFromO {F : P2Coh C} {n : ℕ} {k : ℕ} (φ : Fin n → P2Coh.Hom (O_P2 C (-(k : ℤ))) F) :
    P2Coh.Hom (finSumO C n (-(k : ℤ))) F where
  f0 := { toFun := fun x => ∑ i, (φ i).f0 ((x : Fin n → (O_P2 C (-(k : ℤ))).M0) i)
          map_add' := fun x y => by
            change ∑ i, (φ i).f0 ((x : Fin n → _) i + (y : Fin n → _) i) = _
            simp only [map_add, Finset.sum_add_distrib]
          map_smul' := fun r x => by
            change ∑ i, (φ i).f0 (r • (x : Fin n → _) i) = r • ∑ i, (φ i).f0 ((x : Fin n → _) i)
            simp only [map_smul, Finset.smul_sum] }
  f1 := { toFun := fun x => ∑ i, (φ i).f1 ((x : Fin n → (O_P2 C (-(k : ℤ))).M1) i)
          map_add' := fun x y => by
            change ∑ i, (φ i).f1 ((x : Fin n → _) i + (y : Fin n → _) i) = _
            simp only [map_add, Finset.sum_add_distrib]
          map_smul' := fun r x => by
            change ∑ i, (φ i).f1 (r • (x : Fin n → _) i) = r • ∑ i, (φ i).f1 ((x : Fin n → _) i)
            simp only [map_smul, Finset.smul_sum] }
  f2 := { toFun := fun x => ∑ i, (φ i).f2 ((x : Fin n → (O_P2 C (-(k : ℤ))).M2) i)
          map_add' := fun x y => by
            change ∑ i, (φ i).f2 ((x : Fin n → _) i + (y : Fin n → _) i) = _
            simp only [map_add, Finset.sum_add_distrib]
          map_smul' := fun r x => by
            change ∑ i, (φ i).f2 (r • (x : Fin n → _) i) = r • ∑ i, (φ i).f2 ((x : Fin n → _) i)
            simp only [map_smul, Finset.smul_sum] }
  f01 := { toFun := fun x => ∑ i, (φ i).f01 ((x : Fin n → (O_P2 C (-(k : ℤ))).M01) i)
           map_add' := fun x y => by
             change ∑ i, (φ i).f01 ((x : Fin n → _) i + (y : Fin n → _) i) = _
             simp only [map_add, Finset.sum_add_distrib]
           map_smul' := fun r x => by
             change ∑ i, (φ i).f01 (r • (x : Fin n → _) i) = r • ∑ i, (φ i).f01 ((x : Fin n → _) i)
             simp only [map_smul, Finset.smul_sum] }
  f02 := { toFun := fun x => ∑ i, (φ i).f02 ((x : Fin n → (O_P2 C (-(k : ℤ))).M02) i)
           map_add' := fun x y => by
             change ∑ i, (φ i).f02 ((x : Fin n → _) i + (y : Fin n → _) i) = _
             simp only [map_add, Finset.sum_add_distrib]
           map_smul' := fun r x => by
             change ∑ i, (φ i).f02 (r • (x : Fin n → _) i) = r • ∑ i, (φ i).f02 ((x : Fin n → _) i)
             simp only [map_smul, Finset.smul_sum] }
  f12 := { toFun := fun x => ∑ i, (φ i).f12 ((x : Fin n → (O_P2 C (-(k : ℤ))).M12) i)
           map_add' := fun x y => by
             change ∑ i, (φ i).f12 ((x : Fin n → _) i + (y : Fin n → _) i) = _
             simp only [map_add, Finset.sum_add_distrib]
           map_smul' := fun r x => by
             change ∑ i, (φ i).f12 (r • (x : Fin n → _) i) = r • ∑ i, (φ i).f12 ((x : Fin n → _) i)
             simp only [map_smul, Finset.smul_sum] }
  f012 := { toFun := fun x => ∑ i, (φ i).f012 ((x : Fin n → (O_P2 C (-(k : ℤ))).M012) i)
            map_add' := fun x y => by
              change ∑ i, (φ i).f012 ((x : Fin n → _) i + (y : Fin n → _) i) = _
              simp only [map_add, Finset.sum_add_distrib]
            map_smul' := fun r x => by
              change ∑ i, (φ i).f012 (r • (x : Fin n → _) i) = r • ∑ i, (φ i).f012 ((x : Fin n → _) i)
              simp only [map_smul, Finset.smul_sum] }
  comm0_01 := fun x => by
    change ∑ i, (φ i).f01 ((O_P2 C (-(k : ℤ))).r0_01 ((x : Fin n → (O_P2 C (-(k : ℤ))).M0) i)) =
      F.r0_01 (∑ i, (φ i).f0 ((x : Fin n → (O_P2 C (-(k : ℤ))).M0) i))
    rw [map_sum]; exact Finset.sum_congr rfl fun i _ => (φ i).comm0_01 _
  comm1_01 := fun x => by
    change ∑ i, (φ i).f01 ((O_P2 C (-(k : ℤ))).r1_01 ((x : Fin n → (O_P2 C (-(k : ℤ))).M1) i)) =
      F.r1_01 (∑ i, (φ i).f1 ((x : Fin n → (O_P2 C (-(k : ℤ))).M1) i))
    rw [map_sum]; exact Finset.sum_congr rfl fun i _ => (φ i).comm1_01 _
  comm0_02 := fun x => by
    change ∑ i, (φ i).f02 ((O_P2 C (-(k : ℤ))).r0_02 ((x : Fin n → (O_P2 C (-(k : ℤ))).M0) i)) =
      F.r0_02 (∑ i, (φ i).f0 ((x : Fin n → (O_P2 C (-(k : ℤ))).M0) i))
    rw [map_sum]; exact Finset.sum_congr rfl fun i _ => (φ i).comm0_02 _
  comm2_02 := fun x => by
    change ∑ i, (φ i).f02 ((O_P2 C (-(k : ℤ))).r2_02 ((x : Fin n → (O_P2 C (-(k : ℤ))).M2) i)) =
      F.r2_02 (∑ i, (φ i).f2 ((x : Fin n → (O_P2 C (-(k : ℤ))).M2) i))
    rw [map_sum]; exact Finset.sum_congr rfl fun i _ => (φ i).comm2_02 _
  comm1_12 := fun x => by
    change ∑ i, (φ i).f12 ((O_P2 C (-(k : ℤ))).r1_12 ((x : Fin n → (O_P2 C (-(k : ℤ))).M1) i)) =
      F.r1_12 (∑ i, (φ i).f1 ((x : Fin n → (O_P2 C (-(k : ℤ))).M1) i))
    rw [map_sum]; exact Finset.sum_congr rfl fun i _ => (φ i).comm1_12 _
  comm2_12 := fun x => by
    change ∑ i, (φ i).f12 ((O_P2 C (-(k : ℤ))).r2_12 ((x : Fin n → (O_P2 C (-(k : ℤ))).M2) i)) =
      F.r2_12 (∑ i, (φ i).f2 ((x : Fin n → (O_P2 C (-(k : ℤ))).M2) i))
    rw [map_sum]; exact Finset.sum_congr rfl fun i _ => (φ i).comm2_12 _
  comm01_012 := fun x => by
    change ∑ i, (φ i).f012 ((O_P2 C (-(k : ℤ))).r01_012 ((x : Fin n → (O_P2 C (-(k : ℤ))).M01) i)) =
      F.r01_012 (∑ i, (φ i).f01 ((x : Fin n → (O_P2 C (-(k : ℤ))).M01) i))
    rw [map_sum]; exact Finset.sum_congr rfl fun i _ => (φ i).comm01_012 _
  comm02_012 := fun x => by
    change ∑ i, (φ i).f012 ((O_P2 C (-(k : ℤ))).r02_012 ((x : Fin n → (O_P2 C (-(k : ℤ))).M02) i)) =
      F.r02_012 (∑ i, (φ i).f02 ((x : Fin n → (O_P2 C (-(k : ℤ))).M02) i))
    rw [map_sum]; exact Finset.sum_congr rfl fun i _ => (φ i).comm02_012 _
  comm12_012 := fun x => by
    change ∑ i, (φ i).f012 ((O_P2 C (-(k : ℤ))).r12_012 ((x : Fin n → (O_P2 C (-(k : ℤ))).M12) i)) =
      F.r12_012 (∑ i, (φ i).f12 ((x : Fin n → (O_P2 C (-(k : ℤ))).M12) i))
    rw [map_sum]; exact Finset.sum_congr rfl fun i _ => (φ i).comm12_012 _

/-- **Serre Global Generation**: every coherent sheaf `F : P2Coh C` admits a surjection `finSumO C n (-k) ↠ F`! -/
theorem exists_surj_from_finSumO (F : P2Coh C) :
    ∃ (n k : ℕ) (φ : P2Coh.Hom (finSumO C n (-(k : ℤ))) F), φ.Surjective := by
  classical
  obtain ⟨n0, g0, hg0⟩ := Module.Finite.exists_fin (R := A0 C) (M := F.M0)
  obtain ⟨n1, g1, hg1⟩ := Module.Finite.exists_fin (R := A1 C) (M := F.M1)
  obtain ⟨n2, g2, hg2⟩ := Module.Finite.exists_fin (R := A2 C) (M := F.M2)
  choose k0 s01 s02 h0_01 h0_02 h0_12 using fun i => lift_section_M0 F (g0 i)
  choose k1 s10 s12 h1_01 h1_02 h1_12 using fun i => lift_section_M1 F (g1 i)
  choose k2 s20 s21 h2_01 h2_02 h2_12 using fun i => lift_section_M2 F (g2 i)
  let K0 := Finset.univ.sup k0
  let K1 := Finset.univ.sup k1
  let K2 := Finset.univ.sup k2
  let K := max K0 (max K1 K2)
  -- Raise every triple from `k_i` to the common `K` preserving the generating chart!
  let φ0 : Fin n0 → P2Coh.Hom (O_P2 C (-(K : ℤ))) F := fun i =>
    let d := K - k0 i
    have hK : k0 i + d = K := Nat.add_sub_cancel' (le_trans (Finset.le_sup (Finset.mem_univ i)) (le_max_left _ _))
    homFromO K (g0 i) ((uInvA1 (C := C)) ^ d • s01 i) ((vInvA2 (C := C)) ^ d • s02 i)
      (by rw [F.loc1_01.map_smul, map_pow, h0_01 i, smul_smul]
          congr 1; apply Subtype.ext; change (mon C (-1) 0) ^ d * (mon C (-1) 0) ^ (k0 i) = (mon C (-1) 0) ^ K
          rw [← pow_add, add_comm, hK])
      (by rw [F.loc2_02.map_smul, map_pow, h0_02 i, smul_smul]
          congr 1; apply Subtype.ext; change (mon C 0 (-1)) ^ d * (mon C 0 (-1)) ^ (k0 i) = (mon C 0 (-1)) ^ K
          rw [← pow_add, add_comm, hK])
      (by rw [F.loc1_12.map_smul, F.loc2_12.map_smul, h0_12 i, smul_smul, smul_smul]
          congr 1; apply Subtype.ext
          change (mon C (-1) 0) ^ d * (mon C (-1) 1) ^ (k0 i) = (mon C (-1) 1) ^ K * (mon C 0 (-1)) ^ d
          rw [← hK, mon_pow, mon_pow, mon_pow, mon_pow, mon_mul, mon_mul]; congr 1 <;> push_cast <;> ring)
  let φ1 : Fin n1 → P2Coh.Hom (O_P2 C (-(K : ℤ))) F := fun i =>
    let d := K - k1 i
    have hK : k1 i + d = K := Nat.add_sub_cancel' (le_trans (Finset.le_sup (Finset.mem_univ i))
      (le_trans (le_max_left _ _) (le_max_right _ _)))
    homFromO K ((uA0 (C := C)) ^ d • s10 i) (g1 i) ((uvA2 (C := C)) ^ d • s12 i)
      (by rw [F.loc0_01.map_smul, map_pow, smul_smul, ← hK, pow_add]
          have h1 : (((uUnit01 (C := C))⁻¹ : (A01 C)ˣ).1 ^ (k1 i) *
              ((uUnit01 (C := C))⁻¹ : (A01 C)ˣ).1 ^ d) * (inc0_01.toRingHom (uA0 (C := C))) ^ d =
              ((uUnit01 (C := C))⁻¹ : (A01 C)ˣ).1 ^ (k1 i) := by
            apply Subtype.ext; change ((mon C (-1) 0) ^ k1 i * (mon C (-1) 0) ^ d) * (mon C 1 0) ^ d = (mon C (-1) 0) ^ k1 i
            rw [mul_assoc, ← mul_pow, mon_mul]; simp [mon_zero_zero]
          rw [h1]; exact h1_01 i)
      (by rw [F.loc2_02.map_smul, F.loc0_02.map_smul, h1_02 i, smul_smul, smul_smul]
          congr 1; apply Subtype.ext
          change (mon C 1 (-1)) ^ d * (mon C 0 (-1)) ^ k1 i = (mon C 0 (-1)) ^ K * (mon C 1 0) ^ d
          rw [← hK, mon_pow, mon_pow, mon_pow, mon_pow, mon_mul, mon_mul]; congr 1 <;> push_cast <;> ring)
      (by rw [F.loc2_12.map_smul, map_pow, smul_smul, ← hK, pow_add]
          have h1 : ((vuUnit12 (C := C)).1 ^ k1 i * (vuUnit12 (C := C)).1 ^ d) * (inc2_12.toRingHom (uvA2 (C := C))) ^ d =
              (vuUnit12 (C := C)).1 ^ k1 i := by
            apply Subtype.ext; change ((mon C (-1) 1) ^ k1 i * (mon C (-1) 1) ^ d) * (mon C 1 (-1)) ^ d = (mon C (-1) 1) ^ k1 i
            rw [mul_assoc, ← mul_pow, mon_mul]; simp [mon_zero_zero]
          rw [h1]; exact h1_12 i)
  let φ2 : Fin n2 → P2Coh.Hom (O_P2 C (-(K : ℤ))) F := fun i =>
    let d := K - k2 i
    have hK : k2 i + d = K := Nat.add_sub_cancel' (le_trans (Finset.le_sup (Finset.mem_univ i))
      (le_trans (le_max_right _ _) (le_max_right _ _)))
    homFromO K ((vA0 (C := C)) ^ d • s20 i) ((vuA1 (C := C)) ^ d • s21 i) (g2 i)
      (by rw [F.loc1_01.map_smul, F.loc0_01.map_smul, h2_01 i, smul_smul, smul_smul]
          congr 1; apply Subtype.ext
          change (mon C (-1) 1) ^ d * (mon C (-1) 0) ^ k2 i = (mon C (-1) 0) ^ K * (mon C 0 1) ^ d
          rw [← hK, mon_pow, mon_pow, mon_pow, mon_pow, mon_mul, mon_mul]; congr 1 <;> push_cast <;> ring)
      (by rw [F.loc0_02.map_smul, map_pow, smul_smul, ← hK, pow_add]
          have h1 : (((vUnit02 (C := C))⁻¹ : (A02 C)ˣ).1 ^ k2 i *
              ((vUnit02 (C := C))⁻¹ : (A02 C)ˣ).1 ^ d) * (inc0_02.toRingHom (vA0 (C := C))) ^ d =
              ((vUnit02 (C := C))⁻¹ : (A02 C)ˣ).1 ^ k2 i := by
            apply Subtype.ext; change ((mon C 0 (-1)) ^ k2 i * (mon C 0 (-1)) ^ d) * (mon C 0 1) ^ d = (mon C 0 (-1)) ^ k2 i
            rw [mul_assoc, ← mul_pow, mon_mul]; simp [mon_zero_zero]
          rw [h1]; exact h2_02 i)
      (by rw [F.loc1_12.map_smul, map_pow, h2_12 i, smul_smul]
          congr 1; apply Subtype.ext; change (mon C (-1) 1) ^ d * (mon C (-1) 1) ^ (k2 i) = (mon C (-1) 1) ^ K
          rw [← pow_add, add_comm, hK])
  -- Assemble `Fin (n0 + n1 + n2) → Hom (O_P2 C (-K)) F`
  let φall : Fin (n0 + n1 + n2) → P2Coh.Hom (O_P2 C (-(K : ℤ))) F :=
    Fin.addCases (Fin.addCases φ0 φ1) φ2
  let Φ := sumHomFromO φall
  refine ⟨n0 + n1 + n2, K, Φ, Φ.surjective_of_charts ?_ ?_ ?_⟩
  · -- Surjective on `U₀`
    have hgen : ∀ i : Fin n0, g0 i ∈ LinearMap.range Φ.f0 := fun i => by
      let idx : Fin (n0 + n1 + n2) := Fin.castAdd n2 (Fin.castAdd n1 i)
      let e0 : (O_P2 C (-(K : ℤ))).M0 := ⟨mon C 0 0, fun p hp => by
        have := Finset.mem_singleton.mp (Finsupp.support_single_subset hp); rw [this]; exact ⟨le_rfl, le_rfl⟩⟩
      let e : Fin (n0 + n1 + n2) → (O_P2 C (-(K : ℤ))).M0 := fun j => if j = idx then e0 else 0
      refine ⟨e, ?_⟩
      change ∑ j, (φall j).f0 (e j) = g0 i
      rw [Finset.sum_eq_single idx (fun j _ hne => by simp only [e, hne, ↓reduceIte, map_zero])
        (fun h => absurd (Finset.mem_univ _) h)]
      simp only [e, ↓reduceIte, φall, idx, Fin.addCases_left]
      change (1 : A0 C) • g0 i = g0 i; exact one_smul _ _
    intro y
    have hy : y ∈ Submodule.span (A0 C) (Set.range g0) := by rw [hg0]; trivial
    exact Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hgen i) hy
  · -- Surjective on `U₁`
    have hgen : ∀ i : Fin n1, g1 i ∈ LinearMap.range Φ.f1 := fun i => by
      let idx : Fin (n0 + n1 + n2) := Fin.castAdd n2 (Fin.natAdd n0 i)
      let e1 : (O_P2 C (-(K : ℤ))).M1 := ⟨mon C (-(K : ℤ)) 0, fun p hp => by
        have := Finset.mem_singleton.mp (Finsupp.support_single_subset hp); rw [this]; exact ⟨by omega, le_rfl⟩⟩
      let e : Fin (n0 + n1 + n2) → (O_P2 C (-(K : ℤ))).M1 := fun j => if j = idx then e1 else 0
      refine ⟨e, ?_⟩
      change ∑ j, (φall j).f1 (e j) = g1 i
      rw [Finset.sum_eq_single idx (fun j _ hne => by simp only [e, hne, ↓reduceIte, map_zero])
        (fun h => absurd (Finset.mem_univ _) h)]
      simp only [e, ↓reduceIte, φall, idx, Fin.addCases_left, Fin.addCases_right]
      convert one_smul (A1 C) (g1 i)
      change (⟨mon C (K : ℤ) 0 * mon C (-(K : ℤ)) 0, _⟩ : A1 C) • g1 i = (1 : A1 C) • g1 i
      congr 1; apply Subtype.ext; change mon C (K : ℤ) 0 * mon C (-(K : ℤ)) 0 = 1; rw [mon_mul]; simp [mon_zero_zero]
    intro y
    have hy : y ∈ Submodule.span (A1 C) (Set.range g1) := by rw [hg1]; trivial
    exact Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hgen i) hy
  · -- Surjective on `U₂`
    have hgen : ∀ i : Fin n2, g2 i ∈ LinearMap.range Φ.f2 := fun i => by
      let idx : Fin (n0 + n1 + n2) := Fin.natAdd (n0 + n1) i
      let e2 : (O_P2 C (-(K : ℤ))).M2 := ⟨mon C 0 (-(K : ℤ)), fun p hp => by
        have := Finset.mem_singleton.mp (Finsupp.support_single_subset hp); rw [this]; exact ⟨by omega, le_rfl⟩⟩
      let e : Fin (n0 + n1 + n2) → (O_P2 C (-(K : ℤ))).M2 := fun j => if j = idx then e2 else 0
      refine ⟨e, ?_⟩
      change ∑ j, (φall j).f2 (e j) = g2 i
      rw [Finset.sum_eq_single idx (fun j _ hne => by simp only [e, hne, ↓reduceIte, map_zero])
        (fun h => absurd (Finset.mem_univ _) h)]
      simp only [e, ↓reduceIte, φall, idx, Fin.addCases_right]
      convert one_smul (A2 C) (g2 i)
      change (⟨mon C 0 (K : ℤ) * mon C 0 (-(K : ℤ)), _⟩ : A2 C) • g2 i = (1 : A2 C) • g2 i
      congr 1; apply Subtype.ext; change mon C 0 (K : ℤ) * mon C 0 (-(K : ℤ)) = 1; rw [mon_mul]; simp [mon_zero_zero]
    intro y
    have hy : y ∈ Submodule.span (A2 C) (Set.range g2) := by rw [hg2]; trivial
    exact Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hgen i) hy

/-- **Serre Finiteness (`H²`)** in 5 lines: `H²(⊕ O(-k)) ↠ H²(F)`. -/
theorem finiteDimensional_H2 (F : P2Coh C) : FiniteDimensional C (P2Coh.H2 F) := by
  obtain ⟨n, k, φ, hφ⟩ := exists_surj_from_finSumO F
  let E := P2Coh.sesOfSurj φ hφ
  have := finiteDimensional_H2_finSumO (C := C) n (-(k : ℤ))
  exact Module.Finite.of_surjective (P2Coh.H2_map E.π) (P2Coh.H2_π_surj E)

/-- **Serre Finiteness (`H¹`)** in 6 lines: `H¹(⊕ O(-k)) → H¹(F) → H²(ker)` exact, both ends finite-dim! -/
theorem finiteDimensional_H1 (F : P2Coh C) : FiniteDimensional C (P2Coh.H1 F) := by
  obtain ⟨n, k, φ, hφ⟩ := exists_surj_from_finSumO F
  let E := P2Coh.sesOfSurj φ hφ
  have := finiteDimensional_H1_finSumO (C := C) n (-(k : ℤ))
  have := finiteDimensional_H2 (P2Coh.kerCoh φ)
  exact P2Coh.finiteDimensional_of_exact (P2Coh.H1_map E.π) (P2Coh.delta1 E) (P2Coh.exact_H1D E)

/-- **Serre Finiteness (`H⁰`)** in 6 lines: `H⁰(⊕ O(-k)) → H⁰(F) → H¹(ker)` exact, both ends finite-dim! -/
theorem finiteDimensional_H0 (F : P2Coh C) : FiniteDimensional C (P2Coh.H0 F) := by
  obtain ⟨n, k, φ, hφ⟩ := exists_surj_from_finSumO F
  let E := P2Coh.sesOfSurj φ hφ
  have := finiteDimensional_H0_finSumO (C := C) n (-(k : ℤ))
  have := finiteDimensional_H1 (P2Coh.kerCoh φ)
  exact P2Coh.finiteDimensional_of_exact (P2Coh.H0_map E.π) (P2Coh.delta0 E) (P2Coh.exact_H0D E)

/-- Euler characteristic additivity for ANY short exact sequence of `P2Coh C` sheaves (no extra finiteness hypotheses needed!). -/
theorem chi_add_of_ses {A B D : P2Coh C} (E : P2Coh.SES A B D) :
    P2Coh.chi B = P2Coh.chi A + P2Coh.chi D := by
  have := finiteDimensional_H0 A; have := finiteDimensional_H1 A; have := finiteDimensional_H2 A
  have := finiteDimensional_H0 B; have := finiteDimensional_H1 B; have := finiteDimensional_H2 B
  have := finiteDimensional_H0 D; have := finiteDimensional_H1 D; have := finiteDimensional_H2 D
  exact P2Coh.chi_add_of_ses E

end SerreFiniteness

end

end P2CechCore7000
