-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart199

set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 290000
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
variable {α β : Polynomial (Polynomial F)}
def mark (v : Source F M E d H) (α β : Bi) (k : ℕ) :=
  (taylor β (bend v α)).coeff k
theorem mark_sum (v : Source F M E d H) :
    mark v α β k = ∑ i : Fin (M+1),
      (i.val.choose k : Bi) * (poly (v i) * α^(M-i.val)) * β^(i.val-k) := by
  rw [mark,taylor_coeff]
  simp only [bend,ofFn_eq_sum_monomial,map_sum,
    hasseDeriv_monomial,eval_finsetSum,eval_monomial]
theorem mark_add (v u : Source F M E d H) :
    mark (v+u) α β k = mark v α β k + mark u α β k := by
  simp only [mark_sum,Pi.add_apply,poly_plus,add_mul,mul_add,sum_add_distrib]
theorem mark_smul (v : Source F M E d H) (c : F) :
    mark (c • v) α β k = c • mark v α β k := by
  simp only [mark_sum,Pi.smul_apply,poly_times,smul_mul_assoc,mul_smul_comm,Finset.smul_sum]
theorem mark_small (v : Source F M E d H)
    (ha : narrow α w) (hb : narrow β w) : narrow (mark v α β k) (H+(M-k)*w) := by
  rw [mark_sum]
  let δ := (Size.deg F).lift
  apply δ.sum_ok
  intro i _
  by_cases hi : i.val < k
  · simp only [Nat.choose_eq_zero_of_lt hi,Nat.cast_zero,zero_mul]
    exact δ.zero _
  have hh : narrow (poly (v i)) H := poly_narrow (Nat.succ_pos _) _
  have hk := δ.mul (δ.mul (δ.cast_ok (i.val.choose k))
    (δ.mul hh (ha.pow (M-i.val)))) (hb.pow (i.val-k))
  have he : 0+(H+(M-i.val)*w)+(i.val-k)*w=H+(M-k)*w := by
    rw [zero_add,add_assoc,← add_mul,show M-i.val+(i.val-k) = M-k by omega]
  rw [he] at hk
  exact hk
theorem bend_eval (v : Source F M E d H) (z : F) (f : F[X]) :
    (specialize (bend v α) z).eval (α.map (evalRingHom z) * f) =
      α.map (evalRingHom z)^M * (specialize (relation v) z).eval f := by
  simp only [specialize,relation,bend,ofFn_eq_sum_monomial,Polynomial.map_sum,
    map_monomial,eval_finsetSum,eval_monomial,Finset.mul_sum,coe_mapRingHom,
    Polynomial.map_mul,Polynomial.map_pow,mul_pow]
  apply Finset.sum_congr rfl
  intro i _
  let a := α.map (evalRingHom z)
  have ht : a^(M-i.val)*a^i.val = a^M := by rw [← pow_add,Nat.sub_add_cancel (by omega)]
  change _ * a^(M-i.val) * (a^i.val * _) = a^M * _
  rw [← mul_assoc, mul_assoc _ (a^_) (a^_),ht]
  ring
end Koala73.Polar
end
end
