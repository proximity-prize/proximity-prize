import ProximityPrize.SubmissionLower.BookFullFastLine7054

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054.Columns.Tight
noncomputable section
open Finset Koala7000.TriNodeRank Koala7000.Plucker
open scoped BigOperators
variable {D w q k t : ℕ} {i : ℕ × ℕ}

/-- An arbitrary dual threshold in the greedy lowest-column fill bound. -/
def cost (D w q k a : ℕ) (i : ℕ × ℕ) : ℤ :=
  ((q:ℤ)-(a:ℤ))*(saving D w q k i:ℤ) + ((a-q:ℕ):ℤ)*(activeCol D w k i:ℤ)

def total (D w k a : ℕ) : ℤ :=
  ∑ q ∈ range (D+1), ∑ i ∈ layer q w, cost D w q k a i

lemma dual (D w k a : ℕ) :
    (gradeG D w w (w/2) (D+w) 0 k : ℤ) ≤ total D w k a := by
  have h := Int.ofNat_le.mpr (grade_dual D w w (w/2) (D+w) 0 k a)
  rw [gradeU,gradeNum] at h
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_sum] at h
  apply le_trans (le_sub_iff_add_le.mpr h)
  unfold total
  rw [Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro q hq
  rw [residual (Nat.le_of_lt_succ (mem_range.mp hq)),cols,Nat.cast_sum,Nat.cast_sum]
  rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i _
  unfold cost
  exact le_of_eq (by ring)

lemma old_cost (D w k : ℕ) :
  total D w k (k-w) = ∑ q ∈ range (D+1), ∑ i ∈ layer q w, charge D w q k i := by
  simp only [total,cost,charge,Nat.sub_sub]

lemma active_mid (hi : depth i ≤ w) (hk : 2*w ≤ k) (hK : k ≤ D) (hw : 0 < w) :
    activeCol D w k i = 1 := by
  unfold activeCol
  rw [if_pos (by omega)]

lemma saving_sum_mid {a j : ℕ} (ha : a + j ≤ w) (hb : a ≤ w) (hk : 2*w ≤ k) (hK : k ≤ D) (hw : 0 < w) :
    (∑ q ∈ Ico a (D+1), (saving D w q k (a,j):ℤ)) =
      (k:ℤ)-2*w+a+j+1 := by
  have hdepth : k + depth (a,j) < w+(D+w) := by unfold depth; dsimp; omega
  simp only [saving,depth,Prod.fst,Prod.snd]
  have he : ((Ico a (D+1)).filter fun q => k + (a+j) < w+(D+w) ∧ w+(D+w) ≤ k+(a+j)+q)
      = Ico (w+(D+w)-k-a-j) (D+1) := by
    ext x
    simp only [mem_filter,mem_Ico]
    omega
  rw [show (∑ x ∈ Ico a (D+1), ((if k+(a+j) < w+(D+w) ∧ w+(D+w) ≤ k+(a+j)+x then 1 else 0 : ℕ):ℤ)) =
     ∑ x ∈ ((Ico a (D+1)).filter fun q => k+(a+j)<w+(D+w) ∧ w+(D+w)≤k+(a+j)+q), (1:ℤ) by
       rw [sum_filter]; apply sum_congr rfl; intro x hx; split_ifs <;> simp]
  rw [he,sum_const,Nat.card_Ico,nsmul_eq_mul,mul_one]
  omega

lemma sub_sum_mid {a A t : ℕ} (ha : a ≤ A) (ht : A+t ≤ D+1) :
    2 * (∑ q ∈ Ico a (D+1), (((A+t-q:ℕ):ℤ)-((A-q:ℕ):ℤ))) =
      (t:ℤ)*(2*((A:ℤ)-a)+t+1) := by
  rw [sum_sub_distrib,mul_sub]
  have h1 := sqPlus_sum (D:=D) (a:=a) (((A+t:ℕ):ℤ)) (by omega)
  have h2 := sqPlus_sum (D:=D) (a:=a) ((A:ℤ)) (by omega)
  simp_rw [show ∀ q : ℕ, (((A+t:ℕ):ℤ)-q).toNat = A+t-q by intro q; omega] at h1
  simp_rw [show ∀ q : ℕ, ((A:ℤ)-q).toNat = A-q by intro q; omega] at h2
  rw [h1,h2]
  unfold sqPlus
  have hA : (((A:ℤ)-(a:ℤ)).toNat:ℤ) = (A:ℤ)-a := by omega
  have hAt : ((((A+t:ℕ):ℤ)-(a:ℤ)).toNat:ℤ) = (A:ℤ)+t-a := by omega
  have hD : ((A:ℤ)-D-1).toNat = 0 := by omega
  have hDt : (((A+t:ℕ):ℤ)-D-1).toNat = 0 := by omega
  rw [hA,hAt,hD,hDt]
  push_cast
  ring

def correction (w t : ℕ) : ℤ :=
  tally (fun a => (t:ℤ)*(radius w a+1:ℤ)*(4*(a:ℤ)+radius w a-2*w+1-t)) (w+1)

lemma correction_eq (w t : ℕ) :
    correction w t = ∑ a ∈ range (w+1), ∑ j ∈ range (radius w a+1),
      (t:ℤ)*(2*(2*(a:ℤ)+j-w+1)-(t+1:ℕ)) := by
  unfold correction
  rw [tally_eq]
  apply sum_congr rfl
  intro a ha
  rw [←mul_sum]
  have h := affine_sum (4*(a:ℤ)-2*w+1-t) 2 (radius w a+1)
  have he : ∀ j : ℕ, (2*(2*(a:ℤ)+j-w+1)-(t+1:ℕ)) = (4*(a:ℤ)-2*w+1-t)+2*j := by intro j; push_cast;ring
  simp only [he]
  have hf := affine_sum (0:ℤ) 1 (radius w a+1)
  simp only [zero_add,one_mul] at hf
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_range,←mul_sum]
  push_cast at hf ⊢
  rw [hf]
  ring

lemma per_column {a j : ℕ} (ha : a ≤ w) (hj : a+j ≤ w)
    (hw : 0 < w) (hk : 2*w ≤ k) (hK : k ≤ D) (ht : k-w+t ≤ D+1) :
    2 * (∑ q ∈ Ico a (D+1), (cost D w q k (k-w) (a,j) -
     cost D w q k (k-w+t) (a,j))) =
      (t:ℤ)*(2*(2*(a:ℤ)+j-w+1)-(t+1:ℕ)) := by
  have hf : ∀ q : ℕ, cost D w q k (k-w) (a,j) - cost D w q k (k-w+t) (a,j) =
    (t:ℤ)*saving D w q k (a,j) -
      ((((k-w+t-q:ℕ):ℤ)-((k-w-q:ℕ):ℤ))) := by
    intro q
    have hd : depth (a,j) ≤ w := by simp [depth]; omega
    unfold cost
    rw [active_mid hd hk hK hw]
    push_cast
    ring
  simp only [hf]
  rw [sum_sub_distrib,←mul_sum,mul_sub]
  rw [saving_sum_mid hj ha hk hK hw,sub_sum_mid (a:=a) (A:=k-w) (t:=t) (D:=D) (by omega) ht]
  rw [Nat.cast_sub (by omega : w ≤ k)]
  push_cast
  ring

lemma mid_diff (hw : 0 < w) (hk : 2*w ≤ k) (hK : k ≤ D) (ht : k-w+t ≤ D+1) :
    2 * (total D w k (k-w) - total D w k (k-w+t)) = correction w t := by
  unfold total
  rw [←sum_sub_distrib]
  have he (q : ℕ) : (∑ i ∈ layer q w, cost D w q k (k-w) i) -
      ∑ i ∈ layer q w, cost D w q k (k-w+t) i =
      ∑ i ∈ layer q w, (cost D w q k (k-w) i - cost D w q k (k-w+t) i) := by rw [sum_sub_distrib]
  simp only [he]
  rw [strip_sum,mul_sum,correction_eq]
  apply sum_congr rfl
  intro a ha
  rw [mul_sum]
  apply sum_congr rfl
  intro j hj
  simp only [mem_range,radius] at ha hj
  exact per_column (by omega) (by omega) hw hk hK ht

lemma mid_bound (hw : 0 < w) (ht : t ≤ w) (hk : 2*w ≤ k) (hK : k ≤ D) :
    2 * (gradeG D w w (w/2) (D+w) 0 k:ℤ) + correction w t ≤
      2 * ∑ q ∈ range (D+1), ∑ i ∈ layer q w, charge D w q k i := by
  have h := dual D w k (k-w+t)
  have h' := mid_diff (t:=t) hw hk hK (by omega)
  rw [←old_cost]
  linarith only [h,h']

lemma penalty (hw : 0 < w) (hd : 2*w ≤ D) (ht : t ≤ w) :
    24 * (pluckerG D w w (w/2) (D+w) 0:ℤ) +
      12 * ((D+1-2*w:ℕ):ℤ)*correction w t ≤ (table D w).loss := by
  let K := w+(D+w)
  have hb : ∀ k ∈ range K,
      2*(gradeG D w w (w/2) (D+w) 0 k:ℤ) +
        (if 2*w ≤ k ∧ k ≤ D then correction w t else 0) ≤
          2*∑ q ∈ range (D+1), ∑ i ∈ layer q w, charge D w q k i := by
    intro k hk
    split_ifs with h
    · exact mid_bound hw ht h.1 h.2
    · rw [add_zero]
      exact mul_le_mul_of_nonneg_left (grade_bound D w k) (by decide)
  have H := sum_le_sum hb
  rw [sum_add_distrib,←mul_sum,←mul_sum] at H
  have hfilter : ((range K).filter fun k => 2*w ≤ k ∧ k ≤ D) = Ico (2*w) (D+1) := by
    ext k
    simp only [mem_filter,mem_range,mem_Ico,K]
    omega
  rw [←sum_filter,hfilter,sum_const,Nat.card_Ico,nsmul_eq_mul] at H
  have price : 12*(2*∑ k ∈ range K, ∑ q ∈ range (D+1), ∑ i ∈ layer q w, charge D w q k i) =
      (table D w).loss := by
    have hwD : w ≤ D := by omega
    change 12*(2*∑ k ∈ range (w+(D+w)), ∑ q ∈ range (D+1), ∑ i ∈ layer q w, charge D w q k i) = _
    rw [sum_comm,mul_sum]
    have h : (∑ q ∈ range (D+1), 2 * ∑ k ∈ range (w+(D+w)), ∑ i ∈ layer q w, charge D w q k i) =
      ∑ q ∈ range (D+1), ∑ i ∈ layer q w, Columns.price D w q (depth i) := by
      apply sum_congr rfl
      intro q hq
      rw [sum_comm,mul_sum]
      exact sum_congr rfl fun i hi => charge_sum (Nat.le_of_lt_succ (mem_range.mp hq)) hi
    rw [h,strip_sum,mul_sum]
    change _ = tally (spread D w) (w+1)
    rw [tally_eq]
    apply sum_congr rfl
    intro a ha
    exact price_column ((Nat.le_of_lt_succ (mem_range.mp ha)).trans hwD) w
  have H' := mul_le_mul_of_nonneg_left H (by decide : (0:ℤ) ≤ 12)
  rw [price] at H'
  unfold pluckerG
  push_cast
  linarith only [H']

lemma improved_ordinary {A : ℕ} (hw : 0 < w) (hd : 2*w ≤ D) (ht : t ≤ w) :
    Band.Earn D w 0 A (36*((A:ℤ)+1)*(table D w).degree - 3*(table D w).loss +
      36*((D+1-2*w:ℕ):ℤ)*correction w t) := by
  unfold Band.Earn
  rw [units D w,table_degree (by omega : w ≤ D)]
  linarith only [penalty hw hd ht]


#print axioms improved_ordinary

end
end Koala7054.Columns.Tight
