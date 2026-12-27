-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.Arc005
set_option linter.all false

set_option Elab.async false
section
set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false

/- AsterCardOrder71 -/
section
/-! Local order charges are read out by lifting once to the full affine
space. This also works with varying orders and weights. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical

variable {E σ τ J : Type} [Field E] [Finite σ] [Finite τ]
  {P I : Ideal (MvPolynomial σ E)} {g : MvPolynomial σ E}
  {T : Finset J} {u : J → σ → E} {w v : J → ℕ}
  {d l : ℕ} {c b : ℚ} {B : Embedding E σ τ}

theorem cap_total (hd : Nat.card σ = d)
    (h : Cap (load (⊥ : Ideal (MvPolynomial σ E)) T u w) d c) :
    (↑(∑ z ∈ T,w z):ℚ) ≤ c*d.factorial := by
  let H := affineHilbertPolynomial (⊥ : Ideal (MvPolynomial σ E))
  have hh : H.natDegree = d := natDegree_affineHilbertPolynomial_bot.trans hd
  let M := Polynomial.C (↑(∑ z ∈ T,w z):ℚ)*H
  have hm : M.natDegree ≤ d := (Polynomial.natDegree_C_mul_le _ _).trans_eq hh
  obtain ⟨Q,hq,hc,he⟩ := h
  have hl : M.coeff d ≤ c := by
    apply le_trans _ hc
    apply Polynomial.coeff_le_of_natDegree_le_of_eventually_eval_natCast_le hm hq
    filter_upwards [he,eventually_eval_affineHilbertPolynomial (⊥ : Ideal (MvPolynomial σ E))]
      with n hn hn'
    unfold M H
    rw [Polynomial.eval_mul,Polynomial.eval_C,hn',←Nat.cast_mul,sum_mul]
    apply le_trans _ hn
    apply Nat.cast_le.mpr
    apply sum_le_sum
    intro z _
    have hs : localSize ⊥ (u z) n = affineHilbertFunction (⊥ : Ideal (MvPolynomial σ E)) n := by
      simpa only [volume,sum_singleton,card_singleton,one_mul] using volume_bot {u z} n
    rw [hs]
  have h₀ : (d.factorial:ℚ)*H.coeff d = 1 := by
    have h₁ : affineDegree (⊥ : Ideal (MvPolynomial σ E)) = 1 := by rw [affineDegree_bot]
    change (↑(H.natDegree.factorial):ℚ)*H.coeff H.natDegree = 1 at h₁
    rwa [hh] at h₁
  unfold M at hl
  rw [Polynomial.coeff_C_mul] at hl
  have h' := mul_le_mul_of_nonneg_right hl (by positivity : (0:ℚ) ≤ d.factorial)
  rwa [mul_assoc,mul_comm (H.coeff d),h₀,mul_one] at h'

theorem cap_order (hd : Nat.card σ = d+1)
    (hv : ∀ z ∈ T,g ∈ thick (u z) (v z))
    (h : Cap (load (Ideal.span {g}) T u w) d c) :
    (↑(∑ z ∈ T,w z * v z):ℚ) ≤ c*d.factorial := by
  have hh : Cap (load (⊥ : Ideal (MvPolynomial σ E)) T u (fun z => w z * v z)) (d+1)
      (c/↑(d+1:ℕ)) := by
    apply load_cut (g:=g) (c:=c) (fun z hz => Ideal.mem_sup_right (hv _ hz)) (by omega)
    · simpa using h
    rw [mul_div_cancel₀ _ (by positivity)]
  have h' := cap_total hd hh
  rwa [Nat.factorial_succ,Nat.cast_mul,←mul_assoc,div_mul_cancel₀ _ (by positivity)] at h'

theorem cap_points (hd : Nat.card σ = d+1)
    (hv : ∀ z ∈ T,u z ∈ zeroLocus E (Ideal.span {g}))
    (h : Cap (load (Ideal.span {g}) T u (fun _ => 1)) d c) :
    (T.card:ℚ) ≤ c*d.factorial := by
  simpa using cap_order hd (v:=fun _ => 1)
    (fun z hz => thick_one.mpr (hv z hz _ (Ideal.mem_span_singleton_self g))) h

end Aster71
end
end

end
