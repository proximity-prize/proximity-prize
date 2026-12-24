-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart098

set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry
open MvPolynomial Finset Filter
open scoped Classical
variable {σ k : Type*} [Field k]
local notation "R" => MvPolynomial σ k
variable [Finite σ] {T S : Finset (σ → k)} {P : Ideal (MvPolynomial σ k)} {b : ℚ}
  {t : (σ → k) → ℕ} {g : MvPolynomial σ k} {L : ℕ}
theorem Concentrated.raw_mass (h : Concentrated b T P) (hb : 0 < b) (L : ℕ) :
    ∃ m : (σ → k) → ℚ, (∀ x ∈ sites T P, 0 ≤ m x) ∧ (∑ x ∈ sites T P, m x) = b ∧
      ∀ t : (σ → k) → ℕ, (∀ x ∈ sites T P, t x ≤ L) →
      ∀ g : R, g ∉ P → (∀ x ∈ sites T P, g ∈ thick x (t x)) →
      (∑ x ∈ sites T P, m x*t x) ≤ (g.totalDegree : ℚ)+1 := by
  obtain ⟨n,hn,he⟩ := (h.often.and_eventually
    (h.all_orders (S := sites T P) hb (filter_subset _ _) L)).exists
  let A := (volume P (sites T P) n : ℚ)
  have hr := rate_pos h.pos h.prime
  have ha : 0 < A := lt_of_le_of_lt (by positivity) hn
  refine ⟨fun x => (localSize P x n : ℚ)*(b/A),fun x _ => by positivity,?_,?_⟩
  · rw [←sum_mul,←Nat.cast_sum]
    change A * (b/A) = b
    field_simp
  intro t ht g hg hv
  have hl : (∑ x ∈ sites T P, (localSize P x n : ℚ)*t x)*b ≤ (g.totalDegree+1 : ℚ)*A :=
    (he t ht g hg hv).le.trans (mul_le_mul_of_nonneg_left hn.le (by positivity))
  simp_rw [mul_right_comm _ (b/A)]
  rw [←sum_mul,←mul_div_assoc,div_le_iff₀ ha]
  exact hl
def parcels {U Z : Type*} (s : Finset U) (e : U → Z) (m : U → ℚ) (z : Z) :=
  ∑ x ∈ s, if e x = z then m x else 0
theorem sum_parcels {U Z : Type*} {s : Finset U} {c : Finset Z} {e : U → Z}
    (he : ∀ x ∈ s, e x ∈ c) (m : U → ℚ) (f : Z → ℚ) :
    (∑ z ∈ c, parcels s e m z * f z) = ∑ x ∈ s, m x * f (e x) := by
  unfold parcels
  simp_rw [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro x hx
  simp [ite_mul,he x hx]
end Koala73.Geometry
end
end
