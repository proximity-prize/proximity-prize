-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart208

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
abbrev Pocket (F : Type*) (M H b s w : ℕ) :=
  ∀ i : Fin s, Grid F (H+(M-i.val)*w+1-i.val*w) ((s-i.val)*b)
def feeFast (M H b s w : ℕ) :=
  ∑ i : Fin s, (H+(M-i.val)*w+1-i.val*w)*((s-i.val)*b)
theorem pocket_dim : finrank F (Pocket F M H b s w) = feeFast M H b s w := by
  simp only [feeFast,Pocket,Grid,finrank_pi_fintype,finrank_self,
    sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
def latch (M E d H s w : ℕ) (D : F[X]) (α β : Bi) :
    Source F M E d H →ₗ[F] Pocket F M H D.natDegree s w where
  toFun v k j i :=
    (modByMonicHom (normalize (D^(s-k.val)))
      ((Bivariate.swap (rim v α β k.val)).coeff (j.val+k.val*w))).coeff i.val
  map_add' := by
    intro v u
    funext k j i
    rw [rim_add,map_add Bivariate.swap,coeff_add,map_add (modByMonicHom _),coeff_add]
    rfl
  map_smul' := by
    intro x v
    funext k j i
    rw [rim_smul,map_smul,AddMonoidAlgebra.coeff_smul_apply,map_smul,
        AddMonoidAlgebra.coeff_smul_apply]
    rfl
theorem read_latch (hn : D ≠ 0) (ha : narrow α w) (hb : narrow β w)
    (hf : Fast D α β w)
    (h : latch M E d H s w D α β v = 0) (hk : k < s) :
    (D^(s-k)).map C ∣ mark v α β k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    refine fast_drop hf ?_ (fun j hj => ih j hj (hj.trans hk))
    intro j hj
    by_cases hu : j ≤ H+(M-k)*w
    · apply full_mod (pow_ne_zero _ hn)
      intro i hi
      rw [natDegree_pow] at hi
      have hm : j-k*w < H+(M-k)*w+1-k*w := by omega
      have he := congrFun (congrFun (congrFun h ⟨k,hk⟩) ⟨j-k*w,hm⟩) ⟨i,hi⟩
      change ((modByMonicHom (normalize (D^(s-k))) _).coeff i = 0) at he
      simp only [Nat.sub_add_cancel hj] at he
      exact he
    have hl := narrow_iff.mp (rim_small (k:=k) v ha hb)
    rw [coeff_eq_zero_of_natDegree_lt (hl.trans_lt (not_le.mp hu))]
    exact dvd_zero _
variable {L f : F[X]} {z : F}
theorem latch_contact (hn : D ≠ 0) (ha : narrow α w) (hb : narrow β w)
    (hf : Fast D α β w) (h : latch M E d H s w D α β v = 0)
    (hl : L ∣ D)
    (hc : IsCoprime L (α.map (evalRingHom z)))
    (ht : L ∣ α.map (evalRingHom z)*f - β.map (evalRingHom z)) :
    L^s ∣ (specialize (relation v) z).eval f := by
  apply (show IsCoprime (L^s) (α.map (evalRingHom z)^M) from hc.pow).dvd_of_dvd_mul_left
  rw [← bend_eval]
  apply contact ht
  intro i hi
  have hv := read_latch hn ha hb hf h hi
  have hu := _root_.map_dvd (mapRingHom (evalRingHom z)) hv
  rw [coe_mapRingHom,fixed_desc,mark] at hu
  rw [specialize,← coe_mapRingHom,← map_taylor,coeff_map]
  exact (pow_dvd_pow_of_dvd hl _).trans hu
end Koala73.Polar
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
theorem toll_formula (M b H s p : ℕ) :
    toll M H b s p =
    (∑ i : Fin s, (s-i.val))*b*(H+1)+(∑ i : Fin s,(s-i.val)*(M-i.val))*b*p := by
  rw [toll,Finset.sum_mul,Finset.sum_mul,Finset.sum_mul,Finset.sum_mul,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  ring
theorem supply_floor {M c : ℕ} (hf : (∑ i : Fin (M+1), i.val) = c) (E d H : ℕ) :
    (M+1)*E*(H+1) ≤ supply M E d H+c*d*(H+1) := by
  have he (i : ℕ) : E ≤ E-i*d+i*d := by omega
  have hq : (M+1)*E ≤ ∑ i : Fin (M+1), (E-i.val*d+i.val*d) := by
    rw [← smul_eq_mul]
    simpa only [sum_const,card_univ,Fintype.card_fin] using
      (Finset.sum_le_sum (s:=univ) (f:=fun _ : Fin (M+1) => E)
        (g:=fun i : Fin (M+1) => E-i.val*d+i.val*d) (fun i _ => he i))
  rw [sum_add_distrib,← Finset.sum_mul,hf] at hq
  rw [supply,← Finset.sum_mul,← add_mul]
  exact Nat.mul_le_mul_right _ hq
end Koala73.Polar
end
end
