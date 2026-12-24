-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart097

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
theorem Concentrated.same_orders (h : Concentrated b T P) (hb : 0 < b)
    (hs : S ⊆ T) (ht : ∀ x ∈ S, t x ≤ L) :
    ∀ᶠ n : ℕ in atTop, ∀ g : R, g ∉ P → (∀ x ∈ S, g ∈ thick x (t x)) →
      (∑ x ∈ S, (localSize P x n : ℚ)*t x)*b <
        ((g.totalDegree : ℚ)+1) * (rate h.p P * (n : ℚ)^dim P) := by
  let D (r : ℕ) := ∃ g : R, g ∉ P ∧ (∀ x ∈ S, g ∈ thick x (t x)) ∧ g.totalDegree = r
  by_cases hd : ∃ r, D r
  · obtain ⟨p,hp,hv,hdp⟩ := Nat.find_spec hd
    filter_upwards [h.spread_price hb hs hp ht hv] with n hn g hg hvg
    have hle : p.totalDegree ≤ g.totalDegree :=
      hdp.trans_le (Nat.find_min' hd ⟨g,hg,hvg,rfl⟩)
    have hr := rate_pos h.pos h.prime
    exact hn.trans_le (mul_le_mul_of_nonneg_right
      (add_le_add_left (Nat.cast_le.mpr hle) _) (by positivity))
  · exact Eventually.of_forall fun n g hg hv => (hd ⟨_,g,hg,hv,rfl⟩).elim
theorem Concentrated.all_orders (h : Concentrated b T P) (hb : 0 < b)
    (hs : S ⊆ T) (L : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ t : (σ → k) → ℕ, (∀ x ∈ S, t x ≤ L) →
      ∀ g : R, g ∉ P → (∀ x ∈ S, g ∈ thick x (t x)) →
      (∑ x ∈ S, (localSize P x n : ℚ)*t x)*b <
        ((g.totalDegree : ℚ)+1) * (rate h.p P * (n : ℚ)^dim P) := by
  let ext (a : S → Fin (L+1)) (x : σ → k) := if hx : x ∈ S then (a ⟨x,hx⟩).val else 0
  have he : ∀ᶠ n : ℕ in atTop, ∀ a ∈ (univ : Finset (S → Fin (L+1))),
      ∀ g : R, g ∉ P → (∀ x ∈ S, g ∈ thick x (ext a x)) →
      (∑ x ∈ S, (localSize P x n : ℚ)*ext a x)*b <
        ((g.totalDegree : ℚ)+1) * (rate h.p P * (n : ℚ)^dim P) := by
    refine (eventually_all_finset _).mpr fun a _ => h.same_orders hb hs (L := L) ?_
    intro x hx
    simp only [ext,dite_eq_left hx]
    exact Nat.le_of_lt_succ (a ⟨x,hx⟩).isLt
  filter_upwards [he] with n hn t ht g hg hv
  let a : S → Fin (L+1) := fun x => ⟨t x.val,Nat.lt_succ_of_le (ht _ x.property)⟩
  have ha (x : σ → k) (hx : x ∈ S) : ext a x = t x := by simp [ext,hx,a]
  convert hn a (mem_univ _) g hg (fun x hx => by rw [ha x hx]; exact hv x hx) using 2
  apply sum_congr rfl
  intro x hx
  rw [ha x hx]
end Koala73.Geometry
end
end
