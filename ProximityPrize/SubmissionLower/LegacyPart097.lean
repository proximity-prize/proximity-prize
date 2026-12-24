-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart096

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
theorem Concentrated.spread_cap (h : Concentrated b T P) (hb : 0 < b)
    (hs : S ⊆ T) (hg : g ∉ P) (ht : ∀ x ∈ S, t x ≤ L) (hv : ∀ x ∈ S, g ∈ thick x (t x))
    {q : ℚ} (hq : g.totalDegree < q * b) :
    Cap (spread P S t) (dim P) (q * rate h.p P) := by
  let J := P ⊔ Ideal.span {g}
  obtain ⟨hd,hc⟩ :=
    principalCut_natDegree_affineHilbertPolynomial_le_and_coeff_le_of_isPrime h.prime hg le_rfl
  have hp := h.positive
  have hj : dim J < dim P := hd.trans_lt (Nat.sub_lt hp (by decide))
  have hi := ((h.chosen.below J hj).sub hs).at_degree hd
  have hpos : 0 < q := by
    by_contra! hq'
    have hm := mul_nonpos_of_nonpos_of_nonneg
      hq' hb.le
    exact (Nat.cast_nonneg _).not_gt (hq.trans_le hm)
  refine Cap.accumulate (t := 1) (F := fun n => volume J S (n+L)) (spread_step hv ht)
    (hi.shift L) (by decide) hp (mul_pos hpos (rate_pos h.pos h.prime)) ?_
  have hcoef : 0 < (affineHilbertPolynomial P).leadingCoeff :=
    leadingCoeff_affineHilbertPolynomial_pos h.prime.ne_top
  have hh : 0 < (dim P : ℚ) := by exact_mod_cast hp
  have hh' := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hq hh) hcoef
  have hv' : 0 < q * (dim P : ℚ) * (affineHilbertPolynomial P).leadingCoeff :=
    mul_pos (mul_pos hpos hh) hcoef
  calc
    _ ≤ h.p (dim P - 1) * (g.totalDegree * (dim P : ℚ) *
        (affineHilbertPolynomial P).leadingCoeff) := mul_le_mul_of_nonneg_left hc (h.pos _).le
    _ < _ := mul_lt_mul_of_pos_left hh' (h.pos (dim P-1))
    _ = h.p (dim P - 1) * b *
        (q * (dim P : ℚ) * (affineHilbertPolynomial P).leadingCoeff) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h.gap hv'.le
    _ = _ := by rw [rate]; push_cast; ring
theorem Concentrated.spread_price (h : Concentrated b T P) (hb : 0 < b)
    (hs : S ⊆ T) (hg : g ∉ P) (ht : ∀ x ∈ S, t x ≤ L)
    (hv : ∀ x ∈ S, g ∈ thick x (t x)) :
    ∀ᶠ n : ℕ in atTop, (∑ x ∈ S, (localSize P x n : ℚ)*t x)*b <
      ((g.totalDegree : ℚ)+1) * (rate h.p P * (n : ℚ)^dim P) := by
  let q := ((g.totalDegree : ℚ)+1/2)/b
  have hq : (g.totalDegree : ℚ) < q * b := by
    rw [show q*b = _ from div_mul_cancel₀ _ hb.ne']
    linarith
  have hq' : q < ((g.totalDegree : ℚ)+1)/b := div_lt_div_of_pos_right (by linarith) hb
  have he := (h.spread_cap hb hs hg ht hv hq).strict
    (mul_lt_mul_of_pos_right hq' (rate_pos h.pos h.prime))
  filter_upwards [he] with n hn
  have hm : (∑ x ∈ S, (localSize P x n : ℚ)*t x) ≤ spread P S t n := by
    exact_mod_cast spread_ge n
  apply (lt_of_le_of_lt (mul_le_mul_of_nonneg_right hm hb.le) _)
  apply lt_of_lt_of_eq (mul_lt_mul_of_pos_right hn hb)
  field_simp
end Koala73.Geometry
end
end
