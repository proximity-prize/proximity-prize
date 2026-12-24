-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart014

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
theorem rate_pos {b : ℕ → ℚ} (hb : ∀ n, 0 < b n) (hp : P.IsPrime) : 0 < rate b P :=
  mul_pos (hb _) (leadingCoeff_affineHilbertPolynomial_pos hp.ne_top)
theorem Concentrated.cut_cap (h : Concentrated b T P) (hb : 0 < b)
    (hs : S ⊆ T) (hg : g ∉ P) (ht : 0 < t) (hv : ∀ x ∈ S, g ∈ thick x t)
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
  refine Cap.accumulate (volume_step P P g S · t Ideal.le_colon hv)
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
theorem Concentrated.impose (h : Concentrated b T P) (hb : 0 < b)
    (ht : 0 < t) (hv : ∀ x ∈ sites T P, g ∈ thick x t)
    (hdeg : g.totalDegree < b * (t : ℚ)) : g ∈ P := by
  by_contra hn
  have he := h.cut_cap hb (show sites T P ⊆ T from filter_subset _ _) hn ht hv
    (q := 1) (by rwa [one_mul])
  rw [one_mul,show volume P (sites T P) = volume P T from funext (volume_sites P T)] at he
  exact h.chosen.heavy he
theorem Concentrated.samples (h : Concentrated b T P) (hb : 0 < b) :
    (sites T P).Nonempty := by
  by_contra hn
  have he : (1 : R) ∈ P := h.impose hb (t := 1) (by decide) (fun x hx => (hn ⟨x,hx⟩).elim)
    (by simp [hb])
  exact h.prime.ne_top ((Ideal.eq_top_iff_one _).mpr he)
end Koala73.Geometry
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73
open Geometry Polynomial PolynomialDifferential ReedSolomon.HiddenDerivative Finset
open Polynomial.Bivariate
variable {F E : Type*} [Field F] [Field E] {ι : Type*} {g D L d m t W B H : ℕ}
theorem centre_eval (φ : F[X] →+* E) (p : F[X]) :
    (p.map (φ.comp C)).eval (φ X) = φ p := by
  have he : (evalRingHom (φ X)).comp (mapRingHom (φ.comp C)) = φ := by
    ext <;> simp
  exact DFunLike.congr_fun he p
end Koala73
end
end
