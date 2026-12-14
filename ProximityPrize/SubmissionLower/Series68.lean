import ProximityPrize.SubmissionLower.MvSeries68
import ProximityPrize.Benchmark.TargetLower
set_option Elab.async false
/-
Copyright (c) 2019 Johan Commelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johan Commelin, Kenny Lau, Ralf Stephan
-/
-- Adapted from Mathlib/RingTheory/PowerSeries/Basic.lean with the lower benchmark import.
noncomputable section

open Finset (antidiagonal mem_antidiagonal)

/-- Formal power series over a coefficient type `R` -/

abbrev PowerSeries (R : Type*) :=
  MvPowerSeries Unit R

namespace PowerSeries

open Finsupp (single)

variable {R : Type*}

section Semiring

variable [Semiring R]

/-- The `n`th coefficient of a formal power series. -/
def coeff (n : ℕ) : (PowerSeries R) →ₗ[R] R :=
  MvPowerSeries.coeff (single () n)

/-- The `n`th monomial with coefficient `a` as formal power series. -/
def monomial (n : ℕ) : R →ₗ[R] (PowerSeries R) :=
  MvPowerSeries.monomial (single () n)

theorem coeff_def {s : Unit →₀ ℕ} {n : ℕ} (h : s () = n) :
    coeff (R := R) n = MvPowerSeries.coeff s := by
  rw [coeff, ← h, ← Finsupp.unique_single s]

@[simp]
lemma coeff_coeToMvPowerSeries {f : (PowerSeries R)} (n : ℕ) :
    MvPowerSeries.coeff (Finsupp.single () n) f = f.coeff n := rfl

/-- Two formal power series are equal if all their coefficients are equal. -/
@[ext]
theorem ext {φ ψ : (PowerSeries R)} (h : ∀ n, coeff n φ = coeff n ψ) : φ = ψ :=
  MvPowerSeries.ext fun n => by
    rw [← coeff_def]
    · apply h
    rfl

@[simp]
theorem forall_coeff_eq_zero (φ : (PowerSeries R)) : (∀ n, coeff n φ = 0) ↔ φ = 0 :=
  ⟨fun h => ext h, fun h => by simp [h]⟩

/-- Two formal power series are equal if all their coefficients are equal. -/
add_decl_doc PowerSeries.ext_iff

instance [Subsingleton R] : Subsingleton (PowerSeries R) := by
  simp only [subsingleton_iff, PowerSeries.ext_iff]
  subsingleton

/-- Constructor for formal power series. -/
def mk {R} (f : ℕ → R) : (PowerSeries R) := fun s => f (s ())

@[simp]
theorem coeff_mk (n : ℕ) (f : ℕ → R) : coeff n (mk f) = f n :=
  congr(f $Finsupp.single_eq_same)

theorem coeff_monomial (m n : ℕ) (a : R) : coeff m (monomial n a) = if m = n then a else 0 :=
  calc
    coeff m (monomial n a) = _ := MvPowerSeries.coeff_monomial _ _ _
    _ = if m = n then a else 0 := by simp only [Finsupp.unique_single_eq_iff]

theorem monomial_eq_mk (n : ℕ) (a : R) : monomial n a = mk fun m => if m = n then a else 0 :=
  ext fun m => by rw [coeff_monomial, coeff_mk]

@[simp]
theorem coeff_monomial_same (n : ℕ) (a : R) : coeff n (monomial n a) = a :=
  MvPowerSeries.coeff_monomial_same _ _

@[simp]
theorem coeff_comp_monomial (n : ℕ) : (coeff (R := R) n).comp (monomial n) = LinearMap.id :=
  LinearMap.ext <| coeff_monomial_same n

theorem monomial_mul_monomial (m n : ℕ) (a b : R) :
    monomial m a * monomial n b = monomial (m + n) (a * b) := by
  simpa [monomial] using
    MvPowerSeries.monomial_mul_monomial (Finsupp.single () m) (Finsupp.single () n) a b

/-- The constant coefficient of a formal power series. -/
def constantCoeff : (PowerSeries R) →+* R :=
  MvPowerSeries.constantCoeff

theorem constantCoeff_eq (f : (PowerSeries R)) :
    constantCoeff f = MvPowerSeries.constantCoeff f := rfl

/-- The constant formal power series. -/
def C : R →+* (PowerSeries R) :=
  MvPowerSeries.C

lemma C_apply {r : R} : C r = MvPowerSeries.C r := rfl

@[simp] lemma algebraMap_eq {R : Type*} [CommSemiring R] : algebraMap R (PowerSeries R) = C := rfl

/-- The variable of the formal power series ring. -/
def «X» : (PowerSeries R) :=
  MvPowerSeries.X ()

lemma X_apply : PowerSeries.X (R := R) = MvPowerSeries.X () := rfl

theorem commute_X (φ : (PowerSeries R)) : Commute φ PowerSeries.X :=
  MvPowerSeries.commute_X _ _

theorem X_mul {φ : (PowerSeries R)} : PowerSeries.X * φ = φ * PowerSeries.X :=
  MvPowerSeries.X_mul

theorem commute_X_pow (φ : (PowerSeries R)) (n : ℕ) : Commute φ (PowerSeries.X ^ n) :=
  MvPowerSeries.commute_X_pow _ _ _

theorem X_pow_mul {φ : (PowerSeries R)} {n : ℕ} : PowerSeries.X ^ n * φ = φ * PowerSeries.X ^ n :=
  MvPowerSeries.X_pow_mul

@[simp]
theorem coeff_zero_eq_constantCoeff : ⇑(coeff (R := R) 0) = constantCoeff := by
  rw [coeff, Finsupp.single_zero]
  rfl

theorem coeff_zero_eq_constantCoeff_apply (φ : (PowerSeries R)) : coeff 0 φ = constantCoeff φ := by
  rw [coeff_zero_eq_constantCoeff]

@[simp]
theorem monomial_zero_eq_C : ⇑(monomial (R := R) 0) = C := by
  -- This used to be `rw`, but we need `rw; rfl` after https://github.com/leanprover/lean4/pull/2644
  rw [monomial, Finsupp.single_zero, MvPowerSeries.monomial_zero_eq_C]
  rfl

theorem monomial_zero_eq_C_apply (a : R) : monomial 0 a = C a := by simp

theorem coeff_C (n : ℕ) (a : R) : coeff n (C a : (PowerSeries R)) = if n = 0 then a else 0 := by
  rw [← monomial_zero_eq_C_apply, coeff_monomial]

@[simp]
theorem coeff_zero_C (a : R) : coeff 0 (C a) = a := by
  rw [coeff_C, ite_eq_left rfl]

theorem coeff_C_of_ne_zero {a : R} {n : ℕ} (h : n ≠ 0) : coeff n (C a) = 0 := by
  rw [coeff_C, ite_eq_right h]

@[deprecated (since := "2026-05-20")] alias coeff_ne_zero_C := coeff_C_of_ne_zero

@[simp]
theorem coeff_succ_C {a : R} {n : ℕ} : coeff (n + 1) (C a) = 0 :=
  coeff_C_of_ne_zero n.succ_ne_zero

@[grind inj]
theorem C_injective : Function.Injective (C (R := R)) := MvPowerSeries.C_injective

protected theorem subsingleton_iff : Subsingleton (PowerSeries R) ↔ Subsingleton R := by
  refine ⟨fun h ↦ ?_, fun _ ↦ inferInstance⟩
  rw [subsingleton_iff] at h ⊢
  exact fun a b ↦ C_injective (h (C a) (C b))

theorem X_eq : (PowerSeries.X : (PowerSeries R)) = monomial 1 1 :=
  rfl

theorem coeff_X (n : ℕ) : coeff n (PowerSeries.X : (PowerSeries R)) = if n = 1 then 1 else 0 := by
  rw [X_eq, coeff_monomial]

@[simp]
theorem coeff_zero_X : coeff 0 (PowerSeries.X : (PowerSeries R)) = 0 := by
  rw [coeff, Finsupp.single_zero, PowerSeries.X, MvPowerSeries.coeff_zero_X]

@[simp]
theorem coeff_one_X : coeff 1 (PowerSeries.X : (PowerSeries R)) = 1 := by rw [coeff_X, ite_eq_left rfl]

@[simp]
theorem X_ne_zero [Nontrivial R] : (PowerSeries.X : (PowerSeries R)) ≠ 0 := fun H => by
  simpa only [coeff_one_X, one_ne_zero, map_zero] using congr(coeff 1 $H)

theorem X_pow_eq (n : ℕ) : (PowerSeries.X : (PowerSeries R)) ^ n = monomial n 1 :=
  MvPowerSeries.X_pow_eq _ n

@[simp, grind =]
theorem coeff_X_pow (m n : ℕ) : coeff m ((PowerSeries.X : (PowerSeries R)) ^ n) = if m = n then 1 else 0 := by
  rw [X_pow_eq, coeff_monomial]

theorem coeff_X_pow_self (n : ℕ) : coeff n ((PowerSeries.X : (PowerSeries R)) ^ n) = 1 := by
  simp

@[simp]
theorem coeff_one (n : ℕ) : coeff n (1 : (PowerSeries R)) = if n = 0 then 1 else 0 :=
  coeff_C n 1

theorem coeff_zero_one : coeff 0 (1 : (PowerSeries R)) = 1 :=
  coeff_zero_C 1

theorem coeff_mul (n : ℕ) (φ ψ : (PowerSeries R)) :
    coeff n (φ * ψ) = ∑ p ∈ antidiagonal n, coeff p.1 φ * coeff p.2 ψ := by
  -- `rw` can't see that `PowerSeries = MvPowerSeries Unit`, so use `.trans`
  refine (MvPowerSeries.coeff_mul _ φ ψ).trans ?_
  rw [Finsupp.antidiagonal_single, Finset.sum_map]
  rfl

@[simp]
theorem coeff_mul_C (n : ℕ) (φ : (PowerSeries R)) (a : R) : coeff n (φ * C a) = coeff n φ * a :=
  MvPowerSeries.coeff_mul_C _ φ a

@[simp]
theorem coeff_C_mul (n : ℕ) (φ : (PowerSeries R)) (a : R) : coeff n (C a * φ) = a * coeff n φ :=
  MvPowerSeries.coeff_C_mul _ φ a

@[simp] lemma coeff_mul_natCast {φ : (PowerSeries R)} {a n : ℕ} :
    coeff n (φ * (a : (PowerSeries R))) = coeff n φ * a := coeff_mul_C _ _ _

@[simp] lemma coeff_natCast_mul {φ : (PowerSeries R)} {a n : ℕ} :
    coeff n ((a : (PowerSeries R)) * φ) = a * coeff n φ := coeff_C_mul _ _ _

@[simp] lemma coeff_mul_ofNat {φ : (PowerSeries R)} {a n : ℕ} [Nat.AtLeastTwo a] :
    coeff n (φ * ofNat(a)) = coeff n φ * ofNat(a) := coeff_mul_C _ _ _

@[simp] lemma coeff_ofNat_mul {φ : (PowerSeries R)} {a n : ℕ} [Nat.AtLeastTwo a] :
    coeff n (ofNat(a) * φ) = ofNat(a) * coeff n φ := coeff_C_mul _ _ _

@[simp] lemma coeff_mul_intCast {R : Type*} [Ring R] {φ : (PowerSeries R)} {a : ℤ} {n : ℕ} :
    coeff n (φ * (a : (PowerSeries R))) = coeff n φ * a := by
  simpa using coeff_mul_C n φ a

@[simp] lemma coeff_intCast_mul {R : Type*} [Ring R] {φ : (PowerSeries R)} {a : ℤ} {n : ℕ} :
    coeff n ((a : (PowerSeries R)) * φ) = a * coeff n φ := by
  simpa using coeff_C_mul n φ a

@[simp]
theorem coeff_smul {S : Type*} [Semiring S] [Module R S] (n : ℕ) (φ : PowerSeries S) (a : R) :
    coeff n (a • φ) = a • coeff n φ :=
  rfl

@[simp]
theorem constantCoeff_smul {S : Type*} [Semiring S] [Module R S] (φ : PowerSeries S) (a : R) :
    constantCoeff (a • φ) = a • constantCoeff φ :=
  rfl

theorem smul_eq_C_mul (f : (PowerSeries R)) (a : R) : a • f = C a * f := by
  ext
  simp

@[simp]
theorem coeff_succ_mul_X (n : ℕ) (φ : (PowerSeries R)) : coeff (n + 1) (φ * PowerSeries.X) = coeff n φ := by
  simp only [coeff, Finsupp.single_add]
  convert! φ.coeff_add_mul_monomial (single () n) (single () 1) _
  rw [mul_one]

@[simp]
theorem coeff_succ_X_mul (n : ℕ) (φ : (PowerSeries R)) : coeff (n + 1) (PowerSeries.X * φ) = coeff n φ := by
  simp only [coeff, Finsupp.single_add, add_comm n 1]
  convert! φ.coeff_add_monomial_mul (single () 1) (single () n) _
  rw [one_mul]

theorem mul_X_cancel {φ ψ : (PowerSeries R)} (h : φ * PowerSeries.X = ψ * PowerSeries.X) : φ = ψ := by
  rw [PowerSeries.ext_iff] at h ⊢
  intro n
  simpa using h (n + 1)

theorem mul_X_injective : Function.Injective (· * PowerSeries.X : (PowerSeries R) → (PowerSeries R)) :=
  fun _ _ ↦ mul_X_cancel

theorem mul_X_inj {φ ψ : (PowerSeries R)} : φ * PowerSeries.X = ψ * PowerSeries.X ↔ φ = ψ :=
  mul_X_injective.eq_iff

theorem X_mul_cancel {φ ψ : (PowerSeries R)} (h : PowerSeries.X * φ = PowerSeries.X * ψ) : φ = ψ := by
  rw [PowerSeries.ext_iff] at h ⊢
  intro n
  simpa using h (n + 1)

theorem X_mul_injective : Function.Injective (PowerSeries.X * · : (PowerSeries R) → (PowerSeries R)) :=
  fun _ _ ↦ X_mul_cancel

theorem X_mul_inj {φ ψ : (PowerSeries R)} : PowerSeries.X * φ = PowerSeries.X * ψ ↔ φ = ψ :=
  X_mul_injective.eq_iff

@[simp]
theorem constantCoeff_C (a : R) : constantCoeff (C a) = a :=
  rfl

@[simp]
theorem constantCoeff_comp_C : constantCoeff.comp C = RingHom.id R :=
  rfl

@[simp]
theorem constantCoeff_zero : constantCoeff (R := R) 0 = 0 :=
  rfl

@[simp]
theorem constantCoeff_one : constantCoeff (R := R) 1 = 1 :=
  rfl

@[simp]
theorem constantCoeff_X : constantCoeff (R := R) PowerSeries.X = 0 :=
  MvPowerSeries.coeff_zero_X _

@[simp]
theorem constantCoeff_mk {f : ℕ → R} : constantCoeff (mk f) = f 0 := rfl

theorem coeff_zero_mul_X (φ : (PowerSeries R)) : coeff 0 (φ * PowerSeries.X) = 0 := by simp

theorem coeff_zero_X_mul (φ : (PowerSeries R)) : coeff 0 (PowerSeries.X * φ) = 0 := by simp

theorem constantCoeff_surj : Function.Surjective (constantCoeff (R := R)) :=
  fun r => ⟨C r, constantCoeff_C r⟩

-- The following section duplicates the API of `Mathlib.Data.Polynomial.Coeff` and should attempt
-- to keep up to date with that
section

theorem coeff_C_mul_X_pow (x : R) (k n : ℕ) :
    coeff n (C x * PowerSeries.X ^ k : (PowerSeries R)) = if n = k then x else 0 := by
  simp [X_pow_eq, coeff_monomial]

@[simp]
theorem coeff_mul_X_pow (p : (PowerSeries R)) (n d : ℕ) :
    coeff (d + n) (p * PowerSeries.X ^ n) = coeff d p := by
  rw [coeff_mul, Finset.sum_eq_single (d, n), coeff_X_pow, ite_eq_left rfl, mul_one]
  · rintro ⟨i, j⟩ h1 h2
    rw [coeff_X_pow, ite_eq_right, mul_zero]
    rintro rfl
    apply h2
    rw [mem_antidiagonal, add_right_cancel_iff] at h1
    subst h1
    rfl
  · exact fun h1 => (h1 (mem_antidiagonal.2 rfl)).elim

@[simp]
theorem coeff_X_pow_mul (p : (PowerSeries R)) (n d : ℕ) :
    coeff (d + n) (PowerSeries.X ^ n * p) = coeff d p := by
  rw [coeff_mul, Finset.sum_eq_single (n, d), coeff_X_pow, ite_eq_left rfl, one_mul]
  · rintro ⟨i, j⟩ h1 h2
    rw [coeff_X_pow, ite_eq_right, zero_mul]
    rintro rfl
    apply h2
    rw [mem_antidiagonal, add_comm, add_right_cancel_iff] at h1
    subst h1
    rfl
  · rw [add_comm]
    exact fun h1 => (h1 (mem_antidiagonal.2 rfl)).elim

theorem mul_X_pow_cancel {k : ℕ} {φ ψ : (PowerSeries R)} (h : φ * PowerSeries.X ^ k = ψ * PowerSeries.X ^ k) :
    φ = ψ := by
  rw [PowerSeries.ext_iff] at h ⊢
  intro n
  simpa using h (n + k)

theorem mul_X_pow_injective {k : ℕ} : Function.Injective (· * PowerSeries.X ^ k : (PowerSeries R) → (PowerSeries R)) :=
  fun _ _ ↦ mul_X_pow_cancel

theorem mul_X_pow_inj {k : ℕ} {φ ψ : (PowerSeries R)} :
    φ * PowerSeries.X ^ k = ψ * PowerSeries.X ^ k ↔ φ = ψ :=
  mul_X_pow_injective.eq_iff

theorem X_pow_mul_cancel {k : ℕ} {φ ψ : (PowerSeries R)} (h : PowerSeries.X ^ k * φ = PowerSeries.X ^ k * ψ) :
    φ = ψ := by
  rw [PowerSeries.ext_iff] at h ⊢
  intro n
  simpa using h (n + k)

theorem X_pow_mul_injective {k : ℕ} : Function.Injective (PowerSeries.X ^ k * · : (PowerSeries R) → (PowerSeries R)) :=
  fun _ _ ↦ X_pow_mul_cancel

theorem X_pow_mul_inj {k : ℕ} {φ ψ : (PowerSeries R)} :
    PowerSeries.X ^ k * φ = PowerSeries.X ^ k * ψ ↔ φ = ψ :=
  X_pow_mul_injective.eq_iff

theorem coeff_mul_X_pow' (p : (PowerSeries R)) (n d : ℕ) :
    coeff d (p * PowerSeries.X ^ n) = ite (n ≤ d) (coeff (d - n) p) 0 := by
  split_ifs with h
  · rw [← tsub_add_cancel_of_le h, coeff_mul_X_pow, add_tsub_cancel_right]
  · refine (coeff_mul _ _ _).trans (Finset.sum_eq_zero fun x hx => ?_)
    rw [coeff_X_pow, ite_eq_right, mul_zero]
    exact ((le_of_add_le_right (mem_antidiagonal.mp hx).le).trans_lt <| not_le.mp h).ne

theorem coeff_X_pow_mul' (p : (PowerSeries R)) (n d : ℕ) :
    coeff d (PowerSeries.X ^ n * p) = ite (n ≤ d) (coeff (d - n) p) 0 := by
  split_ifs with h
  · rw [← tsub_add_cancel_of_le h, coeff_X_pow_mul]
    simp
  · refine (coeff_mul _ _ _).trans (Finset.sum_eq_zero fun x hx => ?_)
    rw [coeff_X_pow, ite_eq_right, zero_mul]
    have := mem_antidiagonal.mp hx
    rw [add_comm] at this
    exact ((le_of_add_le_right this.le).trans_lt <| not_le.mp h).ne

end

/-- If a formal power series is invertible, then so is its constant coefficient. -/
theorem isUnit_constantCoeff (φ : (PowerSeries R)) (h : IsUnit φ) : IsUnit (constantCoeff φ) :=
  MvPowerSeries.isUnit_constantCoeff φ h

/-- Split off the constant coefficient. -/
theorem eq_shift_mul_X_add_const (φ : (PowerSeries R)) :
    φ = (mk fun p => coeff (p + 1) φ) * PowerSeries.X + C (constantCoeff φ) := by
  ext (_ | n)
  · simp
  · simp only [coeff_succ_mul_X, coeff_mk, map_add, coeff_C, n.succ_ne_zero,
      ite_false, add_zero]

/-- Split off the constant coefficient. -/
theorem eq_X_mul_shift_add_const (φ : (PowerSeries R)) :
    φ = (PowerSeries.X * mk fun p => coeff (p + 1) φ) + C (constantCoeff φ) := by
  ext (_ | n)
  · simp
  · simp only [coeff_succ_X_mul, coeff_mk, map_add, coeff_C, n.succ_ne_zero,
      ite_false, add_zero]

section Map

variable {S : Type*} {T : Type*} [Semiring S] [Semiring T]
variable (f : R →+* S) (g : S →+* T)

/-- The map between formal power series induced by a map on the coefficients. -/
def map : (PowerSeries R) →+* (PowerSeries S) :=
  MvPowerSeries.map f

@[simp]
theorem map_id : (map (RingHom.id R) : (PowerSeries R) → (PowerSeries R)) = id :=
  rfl

theorem map_comp : map (g.comp f) = (map g).comp (map f) :=
  rfl

@[simp]
theorem coeff_map (n : ℕ) (φ : (PowerSeries R)) : coeff n (map f φ) = f (coeff n φ) :=
  rfl

@[simp]
theorem map_C (r : R) : map f (C r) = C (f r) := by
  ext
  simp [coeff_C, apply_ite f]

@[simp]
theorem map_X : map f PowerSeries.X = PowerSeries.X := by
  ext
  simp [coeff_X, apply_ite f]

theorem map_surjective (f : S →+* T) (hf : Function.Surjective f) :
    Function.Surjective (PowerSeries.map f) := by
  intro g
  use PowerSeries.mk fun k ↦ Function.surjInv hf (PowerSeries.coeff k g)
  ext k
  simp only [Function.surjInv, coeff_map, coeff_mk]
  exact Classical.choose_spec (hf (coeff k g))

theorem map_injective (f : S →+* T) (hf : Function.Injective ⇑f) :
    Function.Injective (PowerSeries.map f) := by
  intro u v huv
  ext k
  apply hf
  rw [← PowerSeries.coeff_map, ← PowerSeries.coeff_map, huv]

end Map

@[simp]
theorem map_eq_zero {R S : Type*} [DivisionSemiring R] [Semiring S] [Nontrivial S] (φ : (PowerSeries R))
    (f : R →+* S) : φ.map f = 0 ↔ φ = 0 :=
  MvPowerSeries.map_eq_zero _ _

theorem X_pow_dvd_iff {n : ℕ} {φ : (PowerSeries R)} :
    (PowerSeries.X : (PowerSeries R)) ^ n ∣ φ ↔ ∀ m, m < n → coeff m φ = 0 := by
  convert! @MvPowerSeries.X_pow_dvd_iff Unit R _ () n φ
  constructor <;> intro h m hm
  · rw [Finsupp.unique_single m]
    convert! h _ hm
  · apply h
    simpa only [Finsupp.single_eq_same] using hm

theorem X_dvd_iff {φ : (PowerSeries R)} : (PowerSeries.X : (PowerSeries R)) ∣ φ ↔ constantCoeff φ = 0 := by
  rw [← pow_one (PowerSeries.X : (PowerSeries R)), X_pow_dvd_iff, ← coeff_zero_eq_constantCoeff_apply]
  constructor <;> intro h
  · exact h 0 zero_lt_one
  · intro m hm
    rwa [Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ hm)]

end Semiring

section toSubring

variable [Ring R] (p : PowerSeries R) (T : Subring R) (hp : ∀ n, p.coeff n ∈ T)

/-- Given a formal power series `p` and a subring `T` that contains the
coefficients of `p`, return the corresponding formal power series
whose coefficients are in `T`. -/
def toSubring : PowerSeries T := mk fun n => ⟨p.coeff n, hp n⟩

@[simp]
theorem coeff_toSubring {n : ℕ} : (p.toSubring T hp).coeff n = p.coeff n := by
  rw [toSubring, coeff_mk]

@[simp]
theorem constantCoeff_toSubring : (p.toSubring T hp).constantCoeff = p.constantCoeff :=
  coeff_zero_eq_constantCoeff_apply p

@[simp]
theorem map_toSubring : (p.toSubring T hp).map T.subtype = p := ext fun n => by simp

end toSubring

section CommSemiring

variable [CommSemiring R]

open Finset Nat

/-- The ring homomorphism taking a power series `f(PowerSeries.X)` to `f(aX)`. -/
noncomputable def rescale (a : R) : (PowerSeries R) →+* (PowerSeries R) where
  toFun f := PowerSeries.mk fun n => a ^ n * PowerSeries.coeff n f
  map_zero' := by
    ext
    simp only [map_zero, PowerSeries.coeff_mk, mul_zero]
  map_one' := by
    ext1
    simp only [mul_boole, PowerSeries.coeff_mk, PowerSeries.coeff_one]
    split_ifs with h
    · rw [h, pow_zero a]
    rfl
  map_add' := by
    intros
    ext
    exact mul_add _ _ _
  map_mul' f g := by
    ext
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mk, PowerSeries.coeff_mul, Finset.mul_sum]
    apply sum_congr rfl
    simp only [coeff_mk, Prod.forall, mem_antidiagonal]
    intro b c H
    rw [← H, pow_add, mul_mul_mul_comm]

@[simp]
theorem coeff_rescale (f : (PowerSeries R)) (a : R) (n : ℕ) :
    coeff n (rescale a f) = a ^ n * coeff n f :=
  coeff_mk n (fun n ↦ a ^ n * coeff n f)

@[simp]
theorem rescale_zero : rescale 0 = (C (R := R)).comp constantCoeff := by
  ext x n
  simp only [Function.comp_apply, RingHom.coe_comp, rescale, RingHom.coe_mk,
    coeff_C]
  split_ifs with h <;> simp [h]

theorem rescale_zero_apply (f : (PowerSeries R)) : rescale 0 f = C (constantCoeff f) := by simp

@[simp]
theorem rescale_one : rescale 1 = RingHom.id (PowerSeries R) := by
  ext
  simp [coeff_rescale]

theorem rescale_mk (f : ℕ → R) (a : R) : rescale a (mk f) = mk fun n : ℕ => a ^ n * f n := by
  ext
  rw [coeff_rescale, coeff_mk, coeff_mk]

theorem rescale_rescale (f : (PowerSeries R)) (a b : R) :
    rescale b (rescale a f) = rescale (a * b) f := by
  ext n
  simp_rw [coeff_rescale]
  rw [mul_pow, mul_comm _ (b ^ n), mul_assoc]

theorem rescale_mul (a b : R) : rescale (a * b) = (rescale b).comp (rescale a) := by
  ext
  simp [← rescale_rescale]

end CommSemiring
end PowerSeries
