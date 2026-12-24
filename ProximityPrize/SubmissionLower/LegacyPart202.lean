-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart201

set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
open Koala73.Square
variable {F : Type*} [Field F] {m n E M b s d H k w : ℕ}
local notation "Bi" => Polynomial (Polynomial F)
local notation "Aj" => Polynomial (Polynomial (Polynomial F))
variable {w' A a p e : ℕ} {S t : Finset F} {U : F[X]} {g : F → F[X]}
variable {D : F[X]} {α β : Polynomial (Polynomial F)} {v : Source F M E d H}
def rim (v : Source F M E d H) (α β : Bi) (k : ℕ) :=
  ∑ i : Fin (M+1),
    ((M-i.val).choose k : Bi) * (poly (v i) * β^i.val) * α^(M-i.val-k)
theorem rim_add (v u : Source F M E d H) :
    rim (v+u) α β k = rim v α β k + rim u α β k := by
  simp only [rim,Pi.add_apply,poly_plus,add_mul,mul_add,sum_add_distrib]
theorem rim_smul (v : Source F M E d H) (c : F) :
    rim (c • v) α β k = c • rim v α β k := by
  simp only [rim,Pi.smul_apply,poly_times,smul_mul_assoc,mul_smul_comm,Finset.smul_sum]
theorem rim_small (v : Source F M E d H)
    (ha : narrow α w) (hb : narrow β w) : narrow (rim v α β k) (H+(M-k)*w) := by
  rw [rim]
  let δ := (Size.deg F).lift
  apply δ.sum_ok
  intro i _
  by_cases hi : M-i.val < k
  · simp only [Nat.choose_eq_zero_of_lt hi,Nat.cast_zero,zero_mul]
    exact δ.zero _
  have hh : narrow (poly (v i)) H := poly_narrow (Nat.succ_pos _) _
  have hk := δ.mul (δ.mul (δ.cast_ok ((M-i.val).choose k))
    (δ.mul hh (hb.pow i.val))) (ha.pow (M-i.val-k))
  have he : 0+(H+i.val*w)+(M-i.val-k)*w=H+(M-k)*w := by
    rw [zero_add,add_assoc,← add_mul,show i.val+(M-i.val-k) = M-k by omega]
  rw [he] at hk
  exact hk
theorem mix_mark (v : Source F M E d H) (k : ℕ) :
    α^k * rim v α β k = ∑ j ∈ range (k+1),
      ((-1:Bi)^j * ((M-j).choose (k-j):Bi)) * (β^j * mark v α β j) := by
  simp only [rim,mark_sum,Finset.mul_sum]
  rw [Finset.sum_comm (s:=range (k+1))]
  apply Finset.sum_congr rfl
  intro i _
  trans ((M-i.val).choose k : Bi) * (poly (v i) * β^i.val * α^(M-i.val))
  · by_cases hi : M-i.val < k
    · simp only [Nat.choose_eq_zero_of_lt hi,Nat.cast_zero,zero_mul,mul_zero]
    conv => rhs; arg 2; arg 2; rw [show M-i.val=k+(M-i.val-k) by omega,pow_add]
    ring
  rw [flip_choose (show i.val ≤ M by omega),Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hi : i.val < j
  · simp only [Nat.choose_eq_zero_of_lt hi,Nat.cast_zero,mul_zero,zero_mul]
  have he : β^i.val = β^j * β^(i.val-j) := by
    rw [← pow_add, Nat.add_sub_of_le (not_lt.mp hi)]
  rw [he]
  ring
theorem mix_zero {R : Type*} [CommRing R] (φ : Bi →+* R)
    (h : ∀ j < k, φ (mark v α β j) = 0) :
    φ α^k * φ (rim v α β k) = (-1:R)^k * (φ β^k * φ (mark v α β k)) := by
  have he := congrArg φ (mix_mark (α:=α) (β:=β) v k)
  rw [map_mul,map_pow,sum_range_succ,map_add,map_sum,Finset.sum_eq_zero (fun j hj => by
    rw [map_mul,map_mul,map_mul,h _ (mem_range.mp hj),mul_zero,mul_zero]),zero_add,
    Nat.sub_self,Nat.choose_zero_right,Nat.cast_one,mul_one,map_mul,map_mul,map_pow,map_pow,
    map_neg,map_one] at he
  exact he
end Koala73.Polar
end
end
