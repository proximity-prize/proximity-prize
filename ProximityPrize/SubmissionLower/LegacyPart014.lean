-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart013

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
variable [Finite σ] {T S : Finset (σ → k)} {I J P : Ideal (MvPolynomial σ k)} {d : ℕ} {b : ℕ → ℚ}
def rate (b : ℕ → ℚ) (I : Ideal R) : ℚ :=
  b (dim I) * (affineHilbertPolynomial I).leadingCoeff
def Low (b : ℕ → ℚ) (T : Finset (σ → k)) (I : Ideal R) : Prop :=
  Cap (volume I T) (dim I) (rate b I)
theorem Low.zero (hz : b 0 = 1) (h : dim I = 0) : Low b T I := by
  rw [Low,rate,Polynomial.leadingCoeff,show (affineHilbertPolynomial I).natDegree = 0 from h,
    h,hz,one_mul]
  exact ⟨Polynomial.C ((affineHilbertPolynomial I).coeff 0),by simp,by simp,
    Eventually.of_forall fun N => by rw [Polynomial.eval_C]; exact volume_dim_zero _ h _ _⟩
theorem Low.top (hz : b 0 = 1) : Low b T (⊤ : Ideal R) :=
  Low.zero hz (by simp [dim])
theorem Low.sub (hl : Low b T I) (hs : S ⊆ T) : Low b S I := by
  obtain ⟨Q,hq,hc,he⟩ := hl
  refine ⟨Q,hq,hc,?_⟩
  filter_upwards [he] with n hn
  exact le_trans (by exact_mod_cast (sum_le_sum_of_subset hs :
    volume I S n ≤ volume I T n)) hn
theorem Low.at_degree (hl : Low b T I) (hd : dim I ≤ d) :
    Cap (volume I T) d (b d * (affineHilbertPolynomial I).coeff d) := by
  rcases hd.eq_or_lt with he|he
  · subst d; exact hl
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt he,mul_zero]
  exact cap_raise hl he le_rfl
theorem Low.combine (hb : ∀ n, 0 < b n) (g : R)
    (ha : Low b T (I ⊔ Ideal.span {g})) (hc : Low b T (I.colon {g})) : Low b T I := by
  have h₁ : dim (I ⊔ Ideal.span {g}) ≤ dim I :=
    natDegree_affineHilbertPolynomial_le_of_le le_sup_left
  have h₂ : dim (I.colon {g}) ≤ dim I := natDegree_affineHilbertPolynomial_le_of_le Ideal.le_colon
  refine Cap.plus (volume_subadd I g T) (ha.at_degree h₁) (hc.at_degree h₂) ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (hp_step (dim I) I g le_rfl) (hb _ |>.le)
theorem large_bot (ht : b (Nat.card σ) < (T.card : ℚ)) : ¬ Low b T (⊥ : Ideal R) := by
  rintro ⟨Q,hq,hc,he⟩
  let H := affineHilbertPolynomial (⊥ : Ideal R)
  let M := Polynomial.C (T.card : ℚ) * H
  have hd : dim (⊥ : Ideal R) = Nat.card σ := natDegree_affineHilbertPolynomial_bot
  have hm : M.natDegree ≤ dim (⊥ : Ideal R) := Polynomial.natDegree_C_mul_le _ _
  have hh : Q.coeff (dim (⊥ : Ideal R)) < M.coeff (dim (⊥ : Ideal R)) := by
    refine hc.trans_lt ?_
    rw [rate,Polynomial.coeff_C_mul]
    exact mul_lt_mul_of_pos_right (by rwa [hd])
      (leadingCoeff_affineHilbertPolynomial_pos bot_ne_top)
  obtain ⟨n,h₁,h₂,h₃⟩ := (he.and ((cap_lower hq hm hh).and
    (eventually_eval_affineHilbertPolynomial (⊥ : Ideal R)))).exists
  apply (not_lt_of_ge h₁)
  rw [volume_bot,Nat.cast_mul,←h₃]
  simpa only [M,H,Polynomial.eval_mul,Polynomial.eval_C] using h₂
theorem prime_of_large (hz : b 0 = 1) (hb : ∀ n, 0 < b n) (hi : ¬ Low b T I) :
    ∃ P : Ideal R, P.IsPrime ∧ ¬ Low b T P ∧ dim P ≤ dim I := by
  induction I using WellFounded.induction (wellFounded_gt (α := Ideal R)) with
  | h I ih =>
    by_cases hp : I.IsPrime
    · exact ⟨I,hp,hi,le_rfl⟩
    have hn : I ≠ ⊤ := fun he => hi (he.symm ▸ Low.top hz)
    have he : ∃ f g : R, f*g ∈ I ∧ f ∉ I ∧ g ∉ I := by
      by_contra! h
      exact hp ⟨hn,fun {f g} hm => or_iff_not_imp_left.mpr (h f g hm)⟩
    obtain ⟨f,g,hfg,hf,hg⟩ := he
    have ha : I < I ⊔ Ideal.span {g} := lt_of_le_not_ge le_sup_left
      (fun h => hg (h (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))))
    have hc : I < I.colon {g} := lt_of_le_not_ge Ideal.le_colon
      (fun h => hf (h (Submodule.mem_colon_singleton.mpr hfg)))
    by_cases hm : Low b T (I ⊔ Ideal.span {g})
    · obtain ⟨P,hp,he,hd⟩ := ih _ hc (fun h => hi (Low.combine hb g hm h))
      exact ⟨P,hp,he,hd.trans (natDegree_affineHilbertPolynomial_le_of_le hc.le)⟩
    · obtain ⟨P,hp,he,hd⟩ := ih _ ha hm
      exact ⟨P,hp,he,hd.trans (natDegree_affineHilbertPolynomial_le_of_le ha.le)⟩
structure Selected (b : ℕ → ℚ) (T : Finset (σ → k)) (P : Ideal R) : Prop where
  prime : P.IsPrime
  positive : 0 < dim P
  upper : dim P ≤ Nat.card σ
  heavy : ¬ Low b T P
  below : ∀ J : Ideal R, dim J < dim P → Low b T J
theorem select_profile (hz : b 0 = 1) (hb : ∀ n, 0 < b n) (ht : b (Nat.card σ) < (T.card : ℚ)) :
    ∃ P, Selected b T P := by
  let F := fun d => ∃ I : Ideal R, ¬ Low b T I ∧ dim I = d
  have he : ∃ d, F d := ⟨_,⊥,large_bot ht,rfl⟩
  obtain ⟨I,hi,hd⟩ := Nat.find_spec he
  obtain ⟨P,hp,hp',hpi⟩ := prime_of_large hz hb hi
  refine ⟨P,hp,Nat.pos_of_ne_zero (fun h => hp' (Low.zero hz h)),?_,hp',?_⟩
  · exact hpi.trans (hd.le.trans (Nat.find_min' he
      ⟨⊥,large_bot ht,natDegree_affineHilbertPolynomial_bot⟩))
  · intro J hJ
    exact of_not_not fun h => Nat.find_min he ((hJ.trans_le hpi).trans_eq hd) ⟨J,h,rfl⟩
structure Concentrated (b : ℚ) (T : Finset (σ → k)) (P : Ideal R) where
  p : ℕ → ℚ
  pos : ∀ n, 0 < p n
  gap : p (dim P - 1) * b ≤ p (dim P)
  chosen : Selected p T P
theorem Concentrated.prime {B : ℚ} (h : Concentrated B T P) : P.IsPrime := h.chosen.prime
theorem Concentrated.positive {B : ℚ} (h : Concentrated B T P) : 0 < dim P := h.chosen.positive
end Koala73.Geometry
end
end
