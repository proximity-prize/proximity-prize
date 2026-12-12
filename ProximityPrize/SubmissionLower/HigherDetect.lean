import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.Algebra.CharP.Basic
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 800000

namespace Koala6977.HigherDetect

open MvPolynomial
noncomputable section

variable {K : Type*} [Field K] {n : ℕ}
local notation "R" => MvPolynomial (Fin n) K

/-- Same proposition as MemSymbolicPower in Jet4_Subcase2bCore. -/
def Sym (P : Ideal R) [P.IsPrime] (r : ℕ) (f : R) : Prop :=
  algebraMap R (Localization.AtPrime P) f ∈
    IsLocalRing.maximalIdeal (Localization.AtPrime P) ^ r

def dir (a : Fin n → K) (f : R) : R :=
  ∑ i : Fin n, a i • pderiv i f

def shift : R →ₐ[K] MvPolynomial (Fin n) R :=
  MvPolynomial.aeval fun i => C (X i) + X i

def H (α : Fin n →₀ ℕ) (f : R) : R := (shift f).coeff α

variable {P : Ideal (MvPolynomial (Fin n) K)} [P.IsPrime] {f : MvPolynomial (Fin n) K} {r : ℕ}

theorem sym_one : Sym P 1 f ↔ f ∈ P := by
  unfold Sym
  rw [pow_one]
  exact IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime P) P f

theorem sym_mem (h : Sym P (r+1) f) : f ∈ P :=
  sym_one.mp (Ideal.pow_le_pow_right (show 1 ≤ r+1 by omega) h)

theorem sym_iff : Sym P r f ↔ ∃ s ∈ P.primeCompl, s * f ∈ P ^ r := by
  unfold Sym
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal P (Localization.AtPrime P),
      ← Ideal.map_pow, IsLocalization.algebraMap_mem_map_algebraMap_iff P.primeCompl]

omit [P.IsPrime] in
private theorem pderiv_pow_mem (i : Fin n) (h : f ∈ P ^ (r + 1)) :
    pderiv i f ∈ P ^ r := by
  induction r generalizing f with
  | zero => simp [Ideal.one_eq_top]
  | succ r ih =>
    rw [pow_succ] at h
    refine Submodule.mul_induction_on h ?_ ?_
    · intro x hx y hy
      rw [pderiv_mul]
      apply Ideal.add_mem
      · rw [pow_succ]
        exact Ideal.mul_mem_mul (ih hx) hy
      · exact Ideal.mul_mem_right _ _ hx
    · intro x y hx hy
      rw [map_add]
      exact Ideal.add_mem _ hx hy

/-- Differentiate after clearing a denominator. The new denominator is its square. -/
theorem pderiv_sym (i : Fin n) (h : Sym P (r + 1) f) :
    Sym P r (pderiv i f) := by
  obtain ⟨s, hs, hsf⟩ := sym_iff.mp h
  refine sym_iff.mpr ⟨s*s, P.primeCompl.mul_mem hs hs, ?_⟩
  have h1 := (P ^ r).mul_mem_left s (pderiv_pow_mem i hsf)
  have h2 := (P ^ r).mul_mem_left (pderiv i s)
    (Ideal.pow_le_pow_right (Nat.le_succ r) hsf)
  convert (P ^ r).sub_mem h1 h2 using 1
  rw [pderiv_mul]
  ring

theorem dir_pderiv (a : Fin n → K) (i : Fin n) :
    dir a (pderiv i f) = pderiv i (dir a f) := by
  unfold dir
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Derivation.map_smul, pderiv_comm]

theorem shift_pderiv (i : Fin n) (g : R) :
    shift (pderiv i g) = pderiv i (shift g) := by
  have hx (j : Fin n) : shift (pderiv i (X j : R)) = pderiv i (shift (X j : R)) := by
    by_cases h : j = i
    · subst j; simp [shift]
    · rw [pderiv_X_of_ne h, map_zero]
      simp [shift, h]
  induction g using MvPolynomial.induction_on with
  | C x => simp [shift]
  | add x y h₁ h₂ => rw [map_add, map_add, map_add, map_add, h₁, h₂]
  | mul_X x j ih =>
    rw [pderiv_mul, map_add, map_mul, map_mul, map_mul, pderiv_mul, hx, ih]

theorem H_zero (g : R) : H 0 g = g := by
  have he : (MvPolynomial.eval (0 : Fin n → R)).comp
      (shift (n := n) (K := K)).toRingHom = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [shift]
    · intro i; simp [shift]
  have h := RingHom.congr_fun he g
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, RingHom.id_apply] at h
  rw [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq] at h
  exact h

theorem H_pderiv (α : Fin n →₀ ℕ) (i : Fin n) (g : R) :
    H α (pderiv i g) = H (α + Finsupp.single i 1) g * C ((α i : K) + 1) := by
  unfold H
  rw [shift_pderiv, coeff_pderiv]
  simp only [map_add (C : K →+* R), map_natCast (C : K →+* R), map_one (C : K →+* R)]

/-- The input of the order-zero test is an arbitrary polynomial. -/
def DetectFirst (P : Ideal R) (a b : Fin n → K) : Prop :=
  ∀ g : R, g ∈ P → dir a g ∈ P → dir b g ∈ P → ∀ i : Fin n, pderiv i g ∈ P

variable {a b : Fin n → K} {p : ℕ} [CharP K p]

private theorem H_mem_of_prev (α : Fin n →₀ ℕ) (i : Fin n)
    (hk : α i + 1 < p) (hh : H α (pderiv i f) ∈ P) :
    H (α + Finsupp.single i 1) f ∈ P := by
  have hn : ((α i : K) + 1) ≠ 0 := by
    rw [← Nat.cast_succ, Ne, CharP.cast_eq_zero_iff K p]
    exact fun hd => (not_le_of_gt hk) (Nat.le_of_dvd (Nat.succ_pos _) hd)
  have hunit : IsUnit (C (σ := Fin n) ((α i : K) + 1)) :=
    (isUnit_iff_ne_zero.mpr hn).map C
  rw [H_pderiv] at hh
  exact ((inferInstance : P.IsPrime).mem_or_mem hh).resolve_right
    (fun h => (inferInstance : P.IsPrime).ne_top (Ideal.eq_top_of_isUnit_mem P h hunit))

/-- All Hasse coefficients up to degree r+1 vanish, with no smoothness hypothesis. -/
theorem detect_hasse (hd : DetectFirst P a b) (hp : r+1 < p)
    (hf : Sym P (r+1) f) (ha : Sym P (r+1) (dir a f)) (hb : Sym P (r+1) (dir b f)) :
    ∀ α : Fin n →₀ ℕ, (∑ i, α i) < r+2 → H α f ∈ P := by
  induction r generalizing f with
  | zero =>
    intro α hα
    by_cases h0 : α = 0
    · rw [h0, H_zero]; exact sym_mem hf
    obtain ⟨i, hi⟩ : ∃ i, α i ≠ 0 := by
      by_contra! h
      exact h0 (Finsupp.ext h)
    let β := α - Finsupp.single i 1
    have he : β + Finsupp.single i 1 = α :=
      tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (by omega))
    have hβ : β = 0 := by
      rw [← he] at hα
      simp only [Finsupp.add_apply, Finset.sum_add_distrib, Finsupp.single_apply,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true] at hα
      ext j
      have := Finset.single_le_sum (f := fun t => β t) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      change β j = 0
      omega
    rw [← he, hβ]
    apply H_mem_of_prev _ _ (p := p) (by simpa using hp)
    rw [H_zero]
    exact hd f (sym_mem hf) (sym_mem ha) (sym_mem hb) i
  | succ r ih =>
    intro α hα
    by_cases h0 : α = 0
    · rw [h0, H_zero]; exact sym_mem hf
    obtain ⟨i, hi⟩ : ∃ i, α i ≠ 0 := by
      by_contra! h
      exact h0 (Finsupp.ext h)
    let β := α - Finsupp.single i 1
    have he : β + Finsupp.single i 1 = α :=
      tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (by omega))
    rw [← he] at hα ⊢
    simp only [Finsupp.add_apply, Finset.sum_add_distrib, Finsupp.single_apply,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true] at hα
    have hii := Finset.single_le_sum (f := fun t => β t) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    apply H_mem_of_prev β i (p := p) (by omega)
    exact ih (by omega) (pderiv_sym i hf)
      (by rw [dir_pderiv]; exact pderiv_sym i ha)
      (by rw [dir_pderiv]; exact pderiv_sym i hb) β (by omega)

/-- The last hypothesis is provided by local_mem_pow_of_hasse_gen in Jet4_Subcase2bRoute. -/
theorem detect (hd : DetectFirst P a b) (hp : r+1 < p)
    (hf : Sym P (r+1) f) (ha : Sym P (r+1) (dir a f)) (hb : Sym P (r+1) (dir b f))
    (hsmooth : (∀ α : Fin n →₀ ℕ, (∑ i, α i) < r+2 → H α f ∈ P) → Sym P (r+2) f) :
    Sym P (r+2) f :=
  hsmooth (detect_hasse hd hp hf ha hb)

/-- Bridge when the first-order test returns symbolic order two directly. -/
theorem detectFirst_of_sym_two
    (hd : ∀ g : R, g ∈ P → dir a g ∈ P → dir b g ∈ P → Sym P 2 g) :
    DetectFirst P a b :=
  fun g hg ha hb i => sym_one.mp (pderiv_sym i (hd g hg ha hb))

end
end Koala6977.HigherDetect
