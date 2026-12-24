-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart022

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
variable [Finite σ] {T S : Finset (σ → k)} {P : Ideal (MvPolynomial σ k)} {b : ℚ}
  {t : ℕ} {g : MvPolynomial σ k}
theorem Concentrated.cut_relative (h : Concentrated b T P) (hb : 0 < b)
    (hs : S ⊆ T) (hg : g ∉ P) (ht : 0 < t) {g' : R} (hmod : g - g' ∈ P) (hv : ∀ x ∈ S, g' ∈ thick x t)
    {q : ℚ} (hq : g.totalDegree < q * b * t) :
    Cap (volume P S) (dim P) (q * rate h.p P) := by
  let J := P ⊔ Ideal.span {g}
  obtain ⟨hd,hc⟩ :=
    principalCut_natDegree_affineHilbertPolynomial_le_and_coeff_le_of_isPrime h.prime hg le_rfl
  have hp := h.positive
  have hj : dim J < dim P := hd.trans_lt (Nat.sub_lt hp (by decide))
  have hi := ((h.chosen.below J hj).sub hs).at_degree hd
  have hpos : 0 < q := by
    by_contra! hq'
    have hm := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg hq' hb.le) (Nat.cast_nonneg t)
    exact (Nat.cast_nonneg _).not_gt (hq.trans_le hm)
  have he : P ⊔ Ideal.span {g'} = P ⊔ Ideal.span {g} := by
    refine le_antisymm (sup_le le_sup_left (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_)))
      (sup_le le_sup_left (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_)))
    · have hu := (P ⊔ Ideal.span {g}).sub_mem
        (Ideal.mem_sup_right (Ideal.mem_span_singleton_self g)) (Ideal.mem_sup_left hmod)
      rwa [sub_sub_cancel] at hu
    · have hu := (P ⊔ Ideal.span {g'}).add_mem
        (Ideal.mem_sup_left hmod) (Ideal.mem_sup_right (Ideal.mem_span_singleton_self g'))
      rwa [sub_add_cancel] at hu
  have hstep := fun N => volume_step P P g' S N t Ideal.le_colon hv
  rw [he] at hstep
  refine Cap.accumulate hstep
    hi ht hp (mul_pos hpos (rate_pos h.pos h.prime)) ?_
  have hcoef : 0 < (affineHilbertPolynomial P).leadingCoeff :=
    leadingCoeff_affineHilbertPolynomial_pos h.prime.ne_top
  have hh : 0 < (dim P : ℚ) := by exact_mod_cast hp
  have hh' := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hq hh) hcoef
  have hv' : 0 < q * t * (dim P : ℚ) * (affineHilbertPolynomial P).leadingCoeff :=
    mul_pos (mul_pos (mul_pos hpos (by positivity)) hh) hcoef
  calc
    _ ≤ h.p (dim P - 1) * (g.totalDegree * (dim P : ℚ) *
        (affineHilbertPolynomial P).leadingCoeff) := mul_le_mul_of_nonneg_left hc (h.pos _).le
    _ < _ := mul_lt_mul_of_pos_left hh' (h.pos (dim P-1))
    _ = h.p (dim P - 1) * b *
        (q * t * (dim P : ℚ) * (affineHilbertPolynomial P).leadingCoeff) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h.gap hv'.le
    _ = _ := by rw [rate]; ring
theorem Concentrated.impose_relative (h : Concentrated b T P) (hb : 0 < b)
    (ht : 0 < t) {g' : R} (hmod : g - g' ∈ P) (hv : ∀ x ∈ sites T P, g' ∈ thick x t)
    (hdeg : g.totalDegree < b * (t : ℚ)) : g ∈ P := by
  by_contra hn
  have he := h.cut_relative hb (show sites T P ⊆ T from filter_subset _ _) hn ht hmod hv
    (q := 1) (by rwa [one_mul])
  rw [one_mul,show volume P (sites T P) = volume P T from funext (volume_sites P T)] at he
  exact h.chosen.heavy he
end Koala73.Geometry
end
end
