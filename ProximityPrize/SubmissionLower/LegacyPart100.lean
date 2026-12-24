-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart099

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
variable {Z : Type*} {c u : Finset Z} {P : Ideal (MvPolynomial σ k)} {j : Z → σ → k}
    {w : σ → ℕ} {b : ℚ} {L : ℕ}
structure Weights (c : Finset Z) (j : Z → σ → k) (w : σ → ℕ) (P : Ideal R) (L : ℕ) where
  m : Z → ℚ
  pos : ∀ z ∈ c, 0 ≤ m z
  cut : ∀ {g : R} {n : ℕ}, g ∉ P → WeightCap w n g →
    ∀ t : Z → ℕ, (∀ z ∈ c, t z ≤ L) → (∀ z ∈ c, g ∈ thick (j z) (t z)) →
      (∑ z ∈ c, m z*t z) ≤ (n : ℚ)+1
theorem Concentrated.weights [Fintype σ] {T : Finset (σ → k)} {v : σ → k}
    (h : Concentrated b T P) (hb : 0 < b) (L : ℕ)
    (hj : ∀ x ∈ sites T P, ∃ z ∈ c, project w v x = j z) :
    ∃ W : Weights c j w (downstairs w v P) L, (∑ z ∈ c, W.m z) = b := by
  obtain ⟨m,hm,hm',he⟩ := h.raw_mass hb L
  obtain ⟨x₀,hx₀⟩ := h.samples hb
  let label (x : σ → k) := if hx : x ∈ sites T P then (hj x hx).choose else (hj x₀ hx₀).choose
  have hl (x : σ → k) (hx : x ∈ sites T P) : label x ∈ c ∧ project w v x = j (label x) := by
    rw [show label x = (hj x hx).choose from dite_eq_left hx]
    exact (hj x hx).choose_spec
  have hl' (x : σ → k) (hx : x ∈ sites T P) := (hl x hx).1
  refine ⟨⟨parcels (sites T P) label m,?_,?_⟩,?_⟩
  · intro z _
    exact sum_nonneg fun x hx => by split; exact hm x hx; exact le_rfl
  · intro g n hg hc t ht hv
    rw [sum_parcels hl']
    refine (he (fun x => t (label x)) (fun x hx => ht _ (hl' x hx))
      (pull w v g) hg ?_).trans (add_le_add_left (Nat.cast_le.mpr (hc.fee v)) _)
    intro x hx
    apply thick_pull
    rw [(hl x hx).2]
    exact hv _ (hl' x hx)
  · simpa only [mul_one,hm'] using sum_parcels hl' m (fun _ => 1)
end Koala73.Geometry
end
end
