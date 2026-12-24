-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart008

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
variable {p q : MvPolynomial σ k} {w : σ → ℕ} {i : σ} {a : σ →₀ ℕ} {l : ℕ}
theorem coord_term {i : σ} (hi : i ∈ p.vars) : ∃ a ∈ p.support, 0 < a i := by
  by_contra! hh
  exact mem_vars_iff_degreeOf_ne_zero.mp hi
    (Nat.eq_zero_of_le_zero (degreeOf_le_iff.mpr hh))
theorem lower_term {a : σ →₀ ℕ} (hi : 0 < a i) :
    ∃ u, a = u + Finsupp.single i 1 := by
  have hm : Finsupp.single i 1 ≤ a := Finsupp.single_le_iff.mpr hi
  exact ⟨_,(tsub_add_cancel_of_le hm).symm⟩
theorem term_step [CharP k l] (hp : p.totalDegree < l)
    (ha : a + Finsupp.single i 1 ∈ p.support) :
    a ∈ (pderiv i p).support := by
  rw [mem_support_iff,coeff_pderiv,←Nat.cast_add_one]
  refine mul_ne_zero (mem_support_iff.mp ha) ?_
  have h : a i + 1 < l := by
    simpa using (le_degreeOf_of_mem_support i ha).trans_lt
      ((degreeOf_le_totalDegree p i).trans_lt hp)
  exact fun he => Nat.not_dvd_of_pos_of_lt (by omega) h ((CharP.cast_eq_zero_iff k l _).mp he)
theorem active_partial [CharP k l] (hp : p.totalDegree < l) (hi : i ∈ p.vars) :
    pderiv i p ≠ 0 := by
  obtain ⟨e,he,hi⟩ := coord_term hi
  obtain ⟨a,rfl⟩ := lower_term hi
  exact support_nonempty.mp ⟨a,term_step hp he⟩
theorem fee_term [Fintype σ] (w : σ → ℕ) (c : σ → k) (a : σ →₀ ℕ) (u : k) :
    (pull w c (monomial a u)).totalDegree ≤ Finsupp.weight w a := by
  rw [monomial_eq,Finsupp.prod_fintype _ _ (by simp),map_mul,map_prod,Finsupp.weight_eq_sum]
  refine (totalDegree_mul _ _).trans ?_
  have he : pull w c (C u) = C u := by simp [pull]
  rw [he,totalDegree_C,zero_add]
  refine (totalDegree_finsetProd _ _).trans (sum_le_sum fun i _ => ?_)
  rw [map_pow,smul_eq_mul]
  refine (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ ?_)
  rw [pull,aeval_X]
  exact (totalDegree_add _ _).trans (max_le (by simp) ((totalDegree_pow _ _).trans (by simp)))
end Koala73.Geometry
end
end
