-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart009

set_option Elab.async false

section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry
open MvPolynomial Finset Filter
open scoped Classical
variable {σ k : Type*} [Field k]
local notation "R" => MvPolynomial σ k
open scoped Polynomial nonZeroDivisors
variable {A L E : Type*} [CommRing A] [IsDomain A] [Field L] [Field E]
  [Algebra A L] [IsFractionRing A L] [Algebra L E]
theorem select_coord (L : Type*) [Field L] {V : Type*} [AddCommGroup V] [Module L V]
    {v : V} (hv : v ≠ 0) : ∃ θ : V →ₗ[L] L, θ v ≠ 0 := by
  let b := Module.Free.chooseBasis L V
  have hn : b.repr v ≠ 0 := (map_ne_zero_iff _ b.repr.injective).mpr hv
  obtain ⟨i,hi⟩ := Finsupp.support_nonempty_iff.mpr hn
  exact ⟨b.coord i,Finsupp.mem_support_iff.mp hi⟩
theorem descend_coeffs (A L : Type*) [CommRing A] [IsDomain A] [Field L] [Algebra A L]
    [IsFractionRing A L] [Algebra L E] {ι : Type*}
    (s : Finset ι) (u : ι → E) (e : ι) (he : e ∈ s) (hu : u e ≠ 0) :
    ∃ p : ι → A, p e ≠ 0 ∧ ∀ a : ι → A,
      (∑ i ∈ s, u i * algebraMap L E (algebraMap A L (a i))) = 0 →
      ∑ i ∈ s, p i * a i = 0 := by
  obtain ⟨θ,hθ⟩ := select_coord L hu
  obtain ⟨b,hb⟩ := IsLocalization.exist_integer_multiples A⁰ s (fun i => θ (u i))
  have h (i : ι) : ∃ v : A, i ∈ s → algebraMap A L v =
      (algebraMap A L b) * θ (u i) := by
    by_cases hi : i ∈ s
    · obtain ⟨v,hv⟩ := hb i hi
      exact ⟨v,fun _ => hv.trans (Algebra.smul_def _ _)⟩
    exact ⟨0,fun hm => (hi hm).elim⟩
  choose p hp using h
  have hi := IsFractionRing.injective A L
  refine ⟨p,?_,?_⟩
  · apply (map_ne_zero_iff _ hi).mp
    rw [hp e he]
    exact mul_ne_zero ((map_ne_zero_iff _ hi).mpr (nonZeroDivisors.ne_zero b.prop)) hθ
  · intro a ha
    have hz := congrArg θ ha
    rw [map_sum,map_zero] at hz
    apply hi
    rw [map_sum,map_zero,←mul_zero (algebraMap A L b),←hz,mul_sum]
    apply sum_congr rfl
    intro i hm
    rw [map_mul,hp i hm,mul_comm (u i),← Algebra.smul_def (algebraMap A L (a i)) (u i),θ.map_smul,smul_eq_mul]
    ring
variable [Fintype σ]
def mix (s : Finset (σ →₀ ℕ)) (p : (σ →₀ ℕ) → A) : MvPolynomial σ A :=
  ∑ a ∈ s, monomial a (p a)
omit [Fintype σ] [IsDomain A] in
theorem mix_support (s : Finset (σ →₀ ℕ)) (p : (σ →₀ ℕ) → A) {a : σ →₀ ℕ} :
    a ∈ (mix s p).support ↔ a ∈ s ∧ p a ≠ 0 := by
  rw [mem_support_iff,mix,coeff_sum]
  by_cases h : a ∈ s <;> simp [coeff_monomial,h]
theorem descend_jet (A L : Type*) [CommRing A] [IsDomain A] [Field L] [Algebra A L]
    [IsFractionRing A L] [Algebra L E] (h : MvPolynomial σ E) (hh : h ≠ 0) :
    ∃ p : MvPolynomial σ A, p ≠ 0 ∧ p.support ⊆ h.support ∧ ∀ x : σ → A,
      eval (fun i => algebraMap L E (algebraMap A L (x i))) h = 0 → eval x p = 0 := by
  obtain ⟨e,he⟩ := support_nonempty.mpr hh
  obtain ⟨u,he',hu⟩ := descend_coeffs A L h.support h.coeff e he (mem_support_iff.mp he)
  refine ⟨mix h.support u,support_nonempty.mp ⟨e,(mix_support _ _).mpr ⟨he,he'⟩⟩,
    fun a ha => ((mix_support _ _).mp ha).1,?_⟩
  intro x hx
  let a : (σ →₀ ℕ) → A := fun v => ∏ i, x i ^ v i
  rw [mix,map_sum]
  simp_rw [eval_monomial,Finsupp.prod_pow]
  apply hu a
  rw [as_sum h,map_sum] at hx
  simpa only [eval_monomial,Finsupp.prod_pow,a,map_prod,map_pow] using hx
end Koala73.Geometry
end
end
