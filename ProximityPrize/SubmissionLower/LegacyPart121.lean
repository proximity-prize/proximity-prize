-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart120

set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Square
open Polynomial Finset Module
open scoped Polynomial Classical
variable {F : Type*} [Field F]
variable {a d e H n : ℕ} {s : Finset F}
local notation "Bi" => Polynomial (Polynomial F)
theorem small_kernel (s : Finset F) (p q : F → F[X]) (hd : 0 < d)
    (hp : ∀ z ∈ s, (p z).natDegree ≤ e) (hq : ∀ z ∈ s, (q z).natDegree ≤ e)
    (hc : s.card*(d+e) < d*a+d*a) :
    ∃ v w : Grid F d a, (v,w) ≠ 0 ∧ ∀ z ∈ s, atZ z v * p z + atZ z w * q z = 0 := by
  let M := splice s p q d a (d+e)
  have hf : finrank F (s → Fin (d+e) → F) <
      finrank F (Grid F d a × Grid F d a) := by
    simpa only [Grid,finrank_prod,finrank_pi_fintype,finrank_pi,finrank_fin_fun,
      finrank_self,sum_const,card_univ,Fintype.card_fin,Fintype.card_coe,smul_eq_mul,mul_one] using hc
  have hk := LinearMap.ker_ne_bot_of_finrank_lt (f := M) hf
  obtain ⟨⟨v,w⟩,hv,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  refine ⟨v,w,hn,fun z hz => ?_⟩
  have hdeg : (atZ z v * p z + atZ z w * q z).natDegree < d+e :=
    (natDegree_add_le ..).trans_lt (max_lt
      (natDegree_mul_le.trans_lt (Nat.add_lt_add_of_lt_of_le (ofFn_natDegree_lt hd _) (hp z hz)))
      (natDegree_mul_le.trans_lt (Nat.add_lt_add_of_lt_of_le (ofFn_natDegree_lt hd _) (hq z hz))))
  have hm : M (v,w) = 0 := hv
  ext i
  by_cases hi : i < d+e
  · rw [coeff_zero]
    exact congrFun (congrFun hm ⟨z,hz⟩) ⟨i,hi⟩
  rw [coeff_eq_zero_of_natDegree_lt (hdeg.trans_le (le_of_not_gt hi)),coeff_zero]
theorem price {R S : Polynomial (Polynomial F)}
    (hR : narrow R H) (hS : narrow S H)
    (hf : ∀ U V : Bi, U.natDegree < d → V.natDegree < d → U*R+V*S=0 → U=0 ∧ V=0)
    (hd : 0 < d) (p q t : F → F[X])
    (hp : ∀ z ∈ s, (p z).natDegree ≤ e) (hq : ∀ z ∈ s, (q z).natDegree ≤ e)
    (h₁ : ∀ z ∈ s, R.map (evalRingHom z) = p z * t z)
    (h₂ : ∀ z ∈ s, S.map (evalRingHom z) = q z * t z) :
    s.card*(d-e) ≤ 2*d*H := by
  by_contra! h
  have he : e < d := by
    by_contra! hh
    rw [Nat.sub_eq_zero_of_le hh,mul_zero] at h
    omega
  rw [Nat.mul_sub,mul_assoc,mul_comm s.card d] at h
  have ha : H < s.card := by
    by_contra! hh
    have ht := Nat.mul_le_mul_right d hh
    rw [mul_comm s.card d,mul_comm H d] at ht
    omega
  have hlt : s.card*(d+e) < d*(s.card-H)+d*(s.card-H) := by
    rw [Nat.mul_sub,mul_add,mul_comm s.card d]
    omega
  obtain ⟨v,w,hvw,h0⟩ := small_kernel s p q hd hp hq hlt
  have hz := ((poly_narrow (Nat.sub_pos_of_lt ha) v).mul hR).add
    ((poly_narrow (Nat.sub_pos_of_lt ha) w).mul hS)
  have hzero : poly v * R + poly w * S = 0 := by
    apply hz.zero (s := s) (by omega)
    intro z hzs
    rw [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,poly_at,poly_at,
      h₁ z hzs,h₂ z hzs,←mul_assoc,←mul_assoc,←add_mul,h0 z hzs,zero_mul]
  obtain ⟨hv,hw⟩ := hf _ _ (ofFn_natDegree_lt hd _) (ofFn_natDegree_lt hd _) hzero
  exact hvw (Prod.ext (poly_zero hv) (poly_zero hw))
end Koala73.Square
end
end
