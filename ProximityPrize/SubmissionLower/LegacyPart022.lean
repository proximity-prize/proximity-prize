-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart021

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
variable {ι : Type*} [Fintype σ] [Fintype ι] {b : σ → ι} {m n : ℕ}
variable {p : ℕ → ℚ}
theorem select_under {T : Finset (σ → k)} {A : Ideal R}
    (hz : p 0 = 1) (hb : ∀ n, 0 < p n) (ht : ¬ Low p T A) :
    ∃ P, Selected p T P ∧ dim P ≤ dim A := by
  let F := fun d => ∃ I : Ideal R, ¬ Low p T I ∧ dim I = d
  have he : ∃ d, F d := ⟨_,A,ht,rfl⟩
  obtain ⟨I,hi,hd⟩ := Nat.find_spec he
  obtain ⟨P,hp,hp',hpi⟩ := prime_of_large hz hb hi
  have hu : dim P ≤ dim A := hpi.trans (hd.le.trans (Nat.find_min' he ⟨A,ht,rfl⟩))
  refine ⟨P,⟨hp,Nat.pos_of_ne_zero (fun h => hp' (Low.zero hz h)),?_,hp',?_⟩,hu⟩
  · exact hu.trans ((natDegree_affineHilbertPolynomial_le_of_le bot_le).trans_eq
      natDegree_affineHilbertPolynomial_bot)
  · intro J hJ
    exact of_not_not fun h => Nat.find_min he ((hJ.trans_le hpi).trans_eq hd) ⟨J,h,rfl⟩
def GraphBill (b : σ → ι) (c : ℕ) : Prop :=
  ∀ n : ℕ, (∏ i, (n + Fintype.card (Block b i)).choose (Fintype.card (Block b i))) ≤
    c * (n + Nat.card σ).choose (Nat.card σ)
theorem GraphBill.leading {c : ℕ} (h : GraphBill b c) :
    (affineHilbertPolynomial (graph b k)).leadingCoeff ≤
      c * (affineHilbertPolynomial (⊥ : Ideal (MvPolynomial σ k))).leadingCoeff := by
  let A := graph b k
  let H := affineHilbertPolynomial (⊥ : Ideal R)
  let f := Polynomial.C (c : ℚ) * H
  have hd : dim A = H.natDegree :=
    (graph_dim b).trans natDegree_affineHilbertPolynomial_bot.symm
  have hf : f.natDegree ≤ dim A := (Polynomial.natDegree_C_mul_le _ _).trans_eq hd.symm
  by_contra! hh
  have ht : f.coeff (dim A) < (affineHilbertPolynomial A).coeff (dim A) := by
    rw [Polynomial.coeff_C_mul,congrArg H.coeff hd]
    exact hh
  obtain ⟨n,hn,he,hg⟩ := ((cap_lower hf le_rfl ht).and
    ((eventually_eval_affineHilbertPolynomial (⊥ : Ideal R)).and
      (eventually_eval_affineHilbertPolynomial A))).exists
  rw [hg,Polynomial.eval_mul,Polynomial.eval_C,show H = _ from rfl,he] at hn
  have hv := graph_hf (k := k) b n
  have hc : affineHilbertFunction A n ≤ c * affineHilbertFunction (⊥ : Ideal R) n := by
    rw [affineHilbertFunction_bot]
    exact hv.trans (h n)
  exact hn.not_ge (by exact_mod_cast hc)
theorem GraphBill.large {c : ℕ} (h : GraphBill b c) {T : Finset (σ → k)}
    (hp : ∀ n, 0 < p n) (ht : p (Nat.card σ) * c < (T.card : ℚ)) :
    ¬ Low p (T.image (segPoint b)) (graph b k) := by
  rintro ⟨Q,hq,hc,he⟩
  let H := affineHilbertPolynomial (⊥ : Ideal R)
  let M := Polynomial.C (T.card : ℚ) * H
  have hd : dim (graph b k) = H.natDegree :=
    (graph_dim b).trans natDegree_affineHilbertPolynomial_bot.symm
  have hm : M.natDegree ≤ dim (graph b k) := (Polynomial.natDegree_C_mul_le _ _).trans_eq hd.symm
  have hh : Q.coeff (dim (graph b k)) < M.coeff (dim (graph b k)) := by
    refine hc.trans_lt ?_
    rw [rate,Polynomial.coeff_C_mul,graph_dim]
    refine (mul_le_mul_of_nonneg_left (h.leading (k := k)) (hp _).le).trans_lt ?_
    rw [←mul_assoc,←natDegree_affineHilbertPolynomial_bot (σ := σ) (k := k)]
    exact mul_lt_mul_of_pos_right (by rwa [natDegree_affineHilbertPolynomial_bot])
      (leadingCoeff_affineHilbertPolynomial_pos bot_ne_top)
  obtain ⟨n,h₁,h₂,h₃⟩ := (he.and ((cap_lower hq hm hh).and
    (eventually_eval_affineHilbertPolynomial (⊥ : Ideal R)))).exists
  apply (not_lt_of_ge h₁)
  rw [Polynomial.eval_mul,Polynomial.eval_C,show H = _ from rfl,h₃] at h₂
  exact h₂.trans_le (by exact_mod_cast graph_volume b T n)
theorem GraphBill.choose {c : ℕ} (h : GraphBill b c) {T : Finset (σ → k)}
    (hz : p 0 = 1) (hp : ∀ n, 0 < p n) (ht : p (Nat.card σ) * c < (T.card : ℚ)) :
    ∃ P, Selected p (T.image (segPoint b)) P ∧ dim P ≤ Nat.card σ := by
  simpa only [graph_dim] using select_under hz hp (h.large hp ht)
end Koala73.Geometry
end
end
