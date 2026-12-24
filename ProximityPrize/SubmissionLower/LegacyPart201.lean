-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart200

set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 240000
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
variable {D : F[X]} {α β : Polynomial (Polynomial F)}
abbrev Target (F : Type*) (M H b s w : ℕ) :=
  ∀ i : Fin s, Grid F (H+(M-i.val)*w+1) ((s-i.val)*b)
def toll (M H b s w : ℕ) :=
  ∑ i : Fin s, (H+(M-i.val)*w+1)*((s-i.val)*b)
theorem target_dim : finrank F (Target F M H b s w) = toll M H b s w := by
  simp only [toll,Target,Grid,finrank_pi_fintype,finrank_self,
    sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
def block (M E d H s w : ℕ) (D : F[X]) (α β : Bi) :
    Source F M E d H →ₗ[F] Target F M H D.natDegree s w where
  toFun v k j i :=
    (modByMonicHom (normalize (D^(s-k.val)))
      ((Bivariate.swap (mark v α β k.val)).coeff j.val)).coeff i.val
  map_add' := by
    intro v u
    funext k j i
    rw [mark_add,map_add,coeff_add,map_add,coeff_add]
    rfl
  map_smul' := by
    intro x v
    funext k j i
    rw [mark_smul,map_smul,AddMonoidAlgebra.coeff_smul_apply,map_smul,
        AddMonoidAlgebra.coeff_smul_apply]
    rfl
theorem full_mod {u h : F[X]} (hh : h ≠ 0)
    (hc : ∀ i < h.natDegree, ((modByMonicHom (normalize h)) u).coeff i = 0) : h ∣ u := by
  have hmon := monic_normalize hh
  have he : u %ₘ normalize h = 0 := by
    by_contra hn
    have ht := degree_modByMonic_lt u hmon
    rw [degree_eq_natDegree hn,degree_eq_natDegree hmon.ne_zero,natDegree_normalize] at ht
    have hk := hc _ ((Nat.cast_lt (α:=WithBot ℕ)).mp ht)
    rw [modByMonicHom_apply,coeff_natDegree] at hk
    exact (leadingCoeff_ne_zero.mpr hn) hk
  exact (normalize_dvd_iff.mp ((modByMonic_eq_zero_iff_dvd hmon).mp he))
variable {v : Source F M E d H}
theorem read_block (hn : D ≠ 0) (ha : narrow α w) (hb : narrow β w)
    (h : block M E d H s w D α β v = 0) (hk : k < s) :
    (D^(s-k)).map C ∣ mark v α β k := by
  have hd : C (D^(s-k)) ∣ Bivariate.swap (mark v α β k) := by
    rw [C_dvd_iff_dvd_coeff]
    intro j
    by_cases hj : j ≤ H+(M-k)*w
    · apply full_mod (pow_ne_zero _ hn)
      intro i hi
      rw [natDegree_pow] at hi
      exact congrFun (congrFun (congrFun h ⟨k,hk⟩) ⟨j,Nat.lt_succ_of_le hj⟩) ⟨i,hi⟩
    have hl := narrow_iff.mp (mark_small (k:=k) v ha hb)
    rw [coeff_eq_zero_of_natDegree_lt (hl.trans_lt (not_le.mp hj))]
    exact dvd_zero _
  have hh := _root_.map_dvd Bivariate.swap hd
  rw [Bivariate.swap_C] at hh
  exact (Bivariate.swap.symm_apply_apply (mark v α β k)) ▸ hh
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
variable {R : Type*} [CommRing R] {M i k : ℕ}
theorem flip_expand (hi : i ≤ M) :
    (Polynomial.X+1 : R[X])^(M-i) =
    ∑ j ∈ range (i+1), C ((-1:R)^j * (i.choose j:R)) *
      (Polynomial.X^j*(Polynomial.X+1)^(M-j)) := by
  calc
    _ = ((-Polynomial.X : R[X]) + (Polynomial.X+1))^i * (Polynomial.X+1)^(M-i) := by
      rw [show (-Polynomial.X : R[X]) + (Polynomial.X+1) = 1 by ring,one_pow,one_mul]
    _ = _ := by
      rw [add_pow,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j hj
      rw [mem_range] at hj
      rw [neg_pow, map_mul,map_pow,map_neg,map_one,map_natCast,
        show M-j=i-j+(M-i) by omega, pow_add]
      ring
theorem flip_choose (hi : i ≤ M) :
    ((M-i).choose k : R) = ∑ j ∈ range (k+1),
      ((-1:R)^j * ((M-j).choose (k-j):R)) * (i.choose j:R) := by
  rw [← coeff_X_add_one_pow,flip_expand hi,finsetSum_coeff]
  let c := fun j : ℕ => ((-1:R)^j * ((M-j).choose (k-j):R)) * (i.choose j:R)
  trans ∑ j ∈ range (max i k+1), if j ≤ k then c j else 0
  · symm
    rw [← Finset.sum_range_add_sum_Ico _ (show i+1 ≤ max i k+1 by omega)]
    rw [show ∑ j ∈ Ico (i+1) (max i k+1), (if j ≤ k then c j else 0) = 0 from
      Finset.sum_eq_zero (fun j hj => by
        have : i < j := (Finset.mem_Ico.mp hj).1
        simp only [c,Nat.choose_eq_zero_of_lt this,Nat.cast_zero,mul_zero,ite_self]),add_zero]
    apply Finset.sum_congr rfl
    intro j _
    rw [coeff_C_mul,coeff_X_pow_mul']
    split
    · rw [coeff_X_add_one_pow]
      dsimp [c]
      ring
    · rw [mul_zero]
  rw [← Finset.sum_range_add_sum_Ico _ (show k+1 ≤ max i k+1 by omega)]
  rw [show ∑ j ∈ Ico (k+1) (max i k+1), (if j ≤ k then c j else 0) = 0 from
      Finset.sum_eq_zero (fun j hj => by
        have : k < j := (Finset.mem_Ico.mp hj).1
        exact if_neg this.not_ge),add_zero]
  exact Finset.sum_congr rfl fun j hj => if_pos (Nat.le_of_lt_succ (mem_range.mp hj))
end Koala73.Polar
end
end
