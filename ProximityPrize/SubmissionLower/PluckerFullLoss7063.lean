import ProximityPrize.SubmissionLower.PluckerClipFast7063
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
namespace Koala7054.Columns.Tight
noncomputable section
open Finset Koala7000.TriNodeRank Koala7000.Plucker
open scoped BigOperators
open Band Clip Fast
variable {D w q k t cap : ℕ}

lemma sum_cost (hq : q ≤ D) (a : ℕ) :
    (∑ i ∈ layer q w, cost D w q k a i) =
      ((q:ℤ)-a)*(uCount w w (w/2) (D+w) 0 q k:ℤ) +
      ((a-q:ℕ):ℤ)*(cCount w w (w/2) (D+w) q k:ℤ) := by
  unfold cost
  rw [sum_add_distrib,←mul_sum,←mul_sum,←Nat.cast_sum,←Nat.cast_sum,residual hq,cols]

lemma residual_exact (hq : q ≤ D) :
    (if cutoff D w q w ≤ k then
      (cCount w w (w/2) (D+w) q k:ℤ)-rCount w (D+w) 0 q k else 0) =
        (uCount w w (w/2) (D+w) 0 q k:ℤ) := by
  split_ifs with hk
  · have h1 : w+(D+w) ≤ k+w+q := by unfold cutoff at hk;omega
    have h2 : w ≤ k := by unfold cutoff at hk;omega
    have h3 : rCount w (D+w) 0 q k ≤ cCount w w (w/2) (D+w) q k := by
      rw [row_ge h1,colcount]
      apply card_le_card
      intro i hi
      simp only [mem_filter] at hi ⊢
      exact ⟨hi.1,by omega⟩
    unfold uCount
    rw [Nat.cast_sub h3]
  · symm
    have h1 : k+w+q < w+(D+w) := by unfold cutoff at hk;omega
    unfold uCount
    rw [Nat.sub_eq_zero_of_le (row_small h1),Nat.cast_zero]

lemma clipDelta_cost (hq : q ≤ D) :
    clipDelta D w 0 w 0 cap q k =
      (∑ i ∈ layer q w, cost D w q k (k-w) i) -
      (∑ i ∈ layer q w, cost D w q k (min (k-w) cap) i) := by
  rw [sum_cost hq,sum_cost hq]
  by_cases hT : w+cap ≤ k
  · rw [min_eq_right (by omega : cap ≤ k-w)]
    have eq1 : (if max (w+cap) (cutoff D w q w) ≤ k then
      ((k:ℤ)-(w+cap:ℕ))*((cCount w w (w/2) (D+w) q k:ℤ)-rCount w (D+w) 0 q k)
      else 0) =
      ((k:ℤ)-(w+cap:ℕ))*(uCount w w (w/2) (D+w) 0 q k:ℤ) := by
      rw [←residual_exact hq]
      simp only [max_le_iff,hT,true_and]
      split_ifs <;> simp
    have eq2 : (if max (w+cap) (w+q) ≤ k then (k:ℤ)-max (w+cap) (w+q) else 0) =
      ((k-w-q:ℕ):ℤ)-((cap-q:ℕ):ℤ) := by split_ifs <;> omega
    unfold clipDelta cut stop
    simp only [Nat.add_zero]
    rw [eq1,show (if max (w+cap) (w+q) ≤ k then
      ((k:ℤ)-max (w+cap) (w+q))*cCount w w (w/2) (D+w) q k else 0) =
      (if max (w+cap) (w+q) ≤ k then ((k:ℤ)-max (w+cap) (w+q)) else 0)*
        cCount w w (w/2) (D+w) q k by split_ifs <;> simp,eq2]
    rw [Nat.cast_sub (by omega : w ≤ k)]
    push_cast
    ring
  · rw [min_eq_left (by omega : k-w ≤ cap)]
    unfold clipDelta cut stop
    simp only [Nat.add_zero,sub_self]
    rw [if_neg (by omega),if_neg (by omega)]
    simp

lemma clipTotal :
    (∑ q ∈ range (D+1), clipDelta D w 0 w 0 cap q k) =
      total D w k (k-w) - total D w k (min (k-w) cap) := by
  unfold total
  rw [←sum_sub_distrib]
  apply sum_congr rfl
  intro q hq
  exact clipDelta_cost (Nat.le_of_lt_succ (mem_range.mp hq))

lemma full_penalty (hw : 2*w ≤ D) (ht : t ≤ w) (htp : 0 < t)
    (hc : D-t+1 ≤ cap) :
    72 * (pluckerG D w w (w/2) (D+w) 0:ℤ) + 6*wideCorrection D w t +
        clipSumFast D w 0 w 0 cap ≤ 3*(table D w).loss := by
  let K := w+(D+w)
  have hb : ∀ k ∈ range K,
      (gradeG D w w (w/2) (D+w) 0 k:ℤ) +
        (if w ≤ k ∧ k < D+w-t+1 then total D w k (k-w)-total D w k (k-w+t) else 0) +
          (∑ q ∈ range (D+1), clipDelta D w 0 w 0 cap q k) ≤ total D w k (k-w) := by
    intro k hk
    rw [clipTotal]
    split_ifs with h
    · rw [min_eq_left (by omega : k-w ≤ cap),sub_self,add_zero]
      linarith only [dual D w k (k-w+t)]
    · rw [add_zero]
      linarith only [dual D w k (min (k-w) cap)]
  have H := sum_le_sum hb
  rw [sum_add_distrib,sum_add_distrib,←sum_filter] at H
  have hfilter : ((range K).filter fun k => w≤k ∧ k<D+w-t+1) = Ico w (D+w-t+1) := by
    ext k; simp only [mem_filter,mem_range,mem_Ico,K];omega
  rw [hfilter] at H
  have E := wide_identity hw ht htp
  have clip : clipSumFast D w 0 w 0 cap = 72*(∑ k ∈ range K, ∑ q ∈ range (D+1), clipDelta D w 0 w 0 cap q k) := by
    rw [←clipSumFast_eq (le_refl w),tally_eq]
    simp_rw [←clipFee_eq]
    rw [←mul_sum,sum_comm]
  have price : 24*(∑ k ∈ range K, total D w k (k-w)) = (table D w).loss := by
    simp only [old_cost]
    have hwD : w ≤ D := by omega
    change 24*∑ k ∈ range (w+(D+w)), ∑ q ∈ range (D+1), ∑ i ∈ layer q w, charge D w q k i = _
    rw [show (24:ℤ)=12*2 by decide,mul_assoc,sum_comm,mul_sum]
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
  unfold pluckerG
  push_cast
  linarith only [H,E,price,clip]

def checkLossFull (π : Grid) (ℓ : ℤ) : Bool :=
  let t := π.w/6
  let c := π.D-π.w/12
  decide (6 ≤ π.w) && decide (2*π.w ≤ π.D) && decide (π.D-t+1≤c) &&
    decide (3*π.C.loss - 6*wideCorrection π.D π.w t - clipSumFast π.D π.w 0 π.w 0 c ≤ 3*ℓ)
lemma checkLossFull_ok (π : Grid) (ℓ : ℤ) (hπ : Ready π) (h : checkLossFull π ℓ = true) :
    GoodLoss π ℓ := by
  simp only [checkLossFull,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hw,hD⟩,hc⟩,hl⟩ := h
  rw [←hπ.board,←card_eq hπ.shape] at hl
  unfold GoodLoss
  have hp := full_penalty (t:=π.w/6) hD (by omega) (by omega) hc
  linarith only [hp,hl]
#print axioms checkLossFull_ok
end
end Koala7054.Columns.Tight
