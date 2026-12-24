import ProximityPrize.SubmissionLower.PluckerTightBridge7063
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
namespace Koala7054.Columns.Tight
noncomputable section
open Finset Koala7000.TriNodeRank Koala7000.Plucker
open scoped BigOperators
variable {D w k t : ℕ}
def cubic (x : ℤ) : ℤ := (x.toNat:ℤ)*(x.toNat+1:ℤ)*(x.toNat+2:ℤ)
lemma cubic_step (x : ℤ) : cubic x - cubic (x-1) = 3*sqPlus x := by
  unfold cubic sqPlus
  by_cases hx : x ≤ 0
  · rw [show x.toNat = 0 by omega,show (x-1).toNat = 0 by omega];simp
  rw [show ((x-1).toNat:ℤ) = x-1 by omega,show (x.toNat:ℤ) = x by omega]
  ring
lemma positive_sum (x : ℤ) (n : ℕ) :
    2 * (∑ i ∈ range n, ((x+i).toNat:ℤ)) = sqPlus (x+n-1) - sqPlus (x-1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,mul_add,ih,←sqPlus_step]
    push_cast
    ring_nf
lemma cubic_sum (x : ℤ) (n : ℕ) :
    3 * (∑ i ∈ range n, sqPlus (x+i)) = cubic (x+n-1) - cubic (x-1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,mul_add,ih,←cubic_step]
    push_cast
    ring_nf
lemma active_wide {a j : ℕ} (hd : a+j ≤ w) (hk : w ≤ k) (hK : k < D+w) :
    activeCol D w k (a,j) = 1 := by
  unfold activeCol depth
  dsimp only
  rw [if_pos (by omega)]
lemma savings_wide {a j : ℕ} (ha : a+j ≤ w) (hw : w ≤ D) (hk : w ≤ k) (hK : k < D+w) :
    (∑ q ∈ Ico a (D+1), (saving D w q k (a,j):ℤ)) =
      (((k:ℤ)-2*w+a+j+1).toNat:ℤ) - (((k:ℤ)-D-2*w+2*a+j).toNat:ℤ) := by
  have he : ((Ico a (D+1)).filter fun q => k+(a+j)<w+(D+w) ∧ w+(D+w)≤k+(a+j)+q)
      = Ico (max a (w+(D+w)-k-a-j)) (D+1) := by
    ext x
    simp only [mem_filter,mem_Ico]
    omega
  unfold saving depth
  rw [show (∑ x ∈ Ico a (D+1), ((if k+(a+j) < w+(D+w) ∧ w+(D+w) ≤ k+(a+j)+x then 1 else 0 : ℕ):ℤ)) =
     ∑ x ∈ ((Ico a (D+1)).filter fun q => k+(a+j)<w+(D+w) ∧ w+(D+w)≤k+(a+j)+q), (1:ℤ) by
       rw [sum_filter]; apply sum_congr rfl; intro x hx; split_ifs <;> simp]
  rw [he,sum_const,Nat.card_Ico,nsmul_eq_mul,mul_one]
  omega
lemma sub_sum_wide {a A t : ℕ} (ha : a ≤ D+1) (ht : A+t ≤ D+1) :
    2 * (∑ q ∈ Ico a (D+1), (((A+t-q:ℕ):ℤ)-((A-q:ℕ):ℤ))) =
      sqPlus ((A:ℤ)+t-a) - sqPlus ((A:ℤ)-a) := by
  rw [sum_sub_distrib,mul_sub]
  have h1 := sqPlus_sum (D:=D) (a:=a) (((A+t:ℕ):ℤ)) ha
  have h2 := sqPlus_sum (D:=D) (a:=a) ((A:ℤ)) ha
  simp_rw [show ∀ q : ℕ, (((A+t:ℕ):ℤ)-q).toNat = A+t-q by intro q; omega] at h1
  simp_rw [show ∀ q : ℕ, ((A:ℤ)-q).toNat = A-q by intro q; omega] at h2
  rw [h1,h2]
  unfold sqPlus
  have hD : ((A:ℤ)-D-1).toNat = 0 := by omega
  have hDt : (((A+t:ℕ):ℤ)-D-1).toNat = 0 := by omega
  rw [hD,hDt]
  push_cast
  ring
lemma per_grade {a j : ℕ} (ha : a+j ≤ w) (hw : w ≤ D) (hk : w ≤ k)
    (hK : k < D+w) (ht : k-w+t ≤ D+1) :
    2 * (∑ q ∈ Ico a (D+1), (cost D w q k (k-w) (a,j) -
     cost D w q k (k-w+t) (a,j))) =
      2*(t:ℤ)*((((k:ℤ)-2*w+a+j+1).toNat:ℤ)-(((k:ℤ)-D-2*w+2*a+j).toNat:ℤ)) -
        (sqPlus ((k:ℤ)-w+t-a)-sqPlus ((k:ℤ)-w-a)) := by
  have hf : ∀ q : ℕ, cost D w q k (k-w) (a,j) - cost D w q k (k-w+t) (a,j) =
    (t:ℤ)*saving D w q k (a,j) -
      ((((k-w+t-q:ℕ):ℤ)-((k-w-q:ℕ):ℤ))) := by
    intro q
    unfold cost
    rw [active_wide ha hk hK]
    push_cast
    ring
  simp only [hf]
  rw [sum_sub_distrib,←mul_sum,mul_sub]
  rw [savings_wide ha hw hk hK,sub_sum_wide (a:=a) (A:=k-w) (t:=t) (D:=D) (by omega) ht]
  rw [Nat.cast_sub (by omega : w ≤ k),mul_assoc]
def payWide (D w t a j : ℕ) : ℤ :=
  6*(t:ℤ)*(sqPlus ((D:ℤ)-w-t+a+j+1)-sqPlus (2*(a:ℤ)+j-w-t)) -
    2*(cubic ((D:ℤ)-a)-cubic ((t:ℤ)-a-1)-cubic ((D:ℤ)-t-a))
lemma per_atom {a j : ℕ} (ha : a+j ≤ w) (hw : 2*w ≤ D) (ht : t ≤ w) (htp : 0 < t) :
    12 * (∑ k ∈ Ico w (D+w-t+1), ∑ q ∈ Ico a (D+1),
      (cost D w q k (k-w) (a,j) - cost D w q k (k-w+t) (a,j))) =
      payWide D w t a j := by
  rw [show (12:ℤ)=6*2 by decide,mul_assoc,mul_sum]
  have he : ∀ k ∈ Ico w (D+w-t+1),
    2 * (∑ q ∈ Ico a (D+1), (cost D w q k (k-w) (a,j) -
      cost D w q k (k-w+t) (a,j))) =
      2*(t:ℤ)*((((k:ℤ)-2*w+a+j+1).toNat:ℤ)-(((k:ℤ)-D-2*w+2*a+j).toNat:ℤ)) -
        (sqPlus ((k:ℤ)-w+t-a)-sqPlus ((k:ℤ)-w-a)) := by
    intro k hk
    simp only [mem_Ico] at hk
    exact per_grade ha (by omega) hk.1 (by omega) (by omega)
  rw [sum_congr rfl he,Finset.sum_Ico_eq_sum_range]
  have hl : D+w-t+1-w = D-t+1 := by omega
  rw [hl]
  let N := D-t+1
  have hf1 (i : ℕ) : (((w+i:ℕ):ℤ)-2*w+a+j+1) = -(w:ℤ)+a+j+1+i := by push_cast;ring
  have hf2 (i : ℕ) : (((w+i:ℕ):ℤ)-D-2*w+2*a+j) = -(D:ℤ)-w+2*a+j+i := by push_cast;ring
  have hf3 (i : ℕ) : (((w+i:ℕ):ℤ)-w+t-a) = (t:ℤ)-a+i := by push_cast;ring
  have hf4 (i : ℕ) : (((w+i:ℕ):ℤ)-w-a) = -(a:ℤ)+i := by push_cast;ring
  simp only [hf1,hf2,hf3,hf4]
  rw [sum_sub_distrib,←mul_sum,sum_sub_distrib,sum_sub_distrib]
  let x : ℤ := -(w:ℤ)+a+j+1
  let y : ℤ := -(D:ℤ)-w+2*a+j
  let z : ℤ := (t:ℤ)-a
  let v : ℤ := -(a:ℤ)
  change 6 * (2*(t:ℤ)*
    ((∑ i ∈ range N, ((x+i).toNat:ℤ))-(∑ i ∈ range N, ((y+i).toNat:ℤ)))-
    ((∑ i ∈ range N, sqPlus (z+i))-(∑ i ∈ range N, sqPlus (v+i)))) = _
  have h1 := positive_sum x N
  have h2 := positive_sum y N
  have h3 := cubic_sum z N
  have h4 := cubic_sum v N
  have hN : (N:ℤ) = (D:ℤ)-t+1 := by dsimp [N]; rw [Nat.cast_sub (by omega : t ≤ D)]
  have hxs : x+N-1=(D:ℤ)-w-t+a+j+1 := by rw [hN];dsimp [x];ring
  have hys : y+N-1=2*(a:ℤ)+j-w-t := by rw [hN];dsimp [y];ring
  have hzs : z+N-1=(D:ℤ)-a := by rw [hN];dsimp [z];ring
  have hvs : v+N-1=(D:ℤ)-t-a := by rw [hN];dsimp [v];ring
  have hx0 : sqPlus (x-1)=0 := by unfold sqPlus; rw [show (x-1).toNat=0 by dsimp [x];omega];simp
  have hy0 : sqPlus (y-1)=0 := by unfold sqPlus;rw [show (y-1).toNat=0 by dsimp [y];omega];simp
  have hv0 : cubic (v-1)=0 := by unfold cubic;rw [show (v-1).toNat=0 by dsimp [v];omega];simp
  rw [hxs,hx0,sub_zero] at h1
  rw [hys,hy0,sub_zero] at h2
  rw [hzs] at h3
  rw [hvs,hv0,sub_zero] at h4
  unfold payWide
  dsimp [z] at h3
  linear_combination 6*(t:ℤ)*h1 - 6*(t:ℤ)*h2 - 2*h3 + 2*h4
def wideCorrection (D w t : ℕ) : ℤ :=
  tally (fun a =>
    let b := radius w a
    2*(t:ℤ)*(cubic ((D:ℤ)-w-t+a+b+1)-cubic ((D:ℤ)-w-t+a) -
      cubic (2*(a:ℤ)+b-w-t)+cubic (2*(a:ℤ)-w-t-1)) -
    2*((b:ℤ)+1)*(cubic ((D:ℤ)-a)-cubic ((t:ℤ)-a-1)-cubic ((D:ℤ)-t-a))) (w+1)
lemma wideCorrection_eq :
    wideCorrection D w t = ∑ a ∈ range (w+1), ∑ j ∈ range (radius w a+1), payWide D w t a j := by
  unfold wideCorrection
  rw [tally_eq]
  apply sum_congr rfl
  intro a ha
  unfold payWide
  rw [sum_sub_distrib,←mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,card_range]
  have hf (j : ℕ) : (D:ℤ)-w-t+a+j+1 = (D:ℤ)-w-t+a+1+j := by ring
  simp only [hf]
  have h1 := cubic_sum ((D:ℤ)-w-t+a+1) (radius w a+1)
  have h2 := cubic_sum (2*(a:ℤ)-w-t) (radius w a+1)
  have hx (j : ℕ) : 2*(a:ℤ)+j-w-t = 2*(a:ℤ)-w-t+j := by ring
  simp only [hx]
  have h3 : ((D:ℤ)-w-t+a+1+(radius w a+1:ℕ)-1) = (D:ℤ)-w-t+a+radius w a+1 := by push_cast;ring
  have h4 : ((D:ℤ)-w-t+a+1-1)=(D:ℤ)-w-t+a := by ring
  have h5 : 2*(a:ℤ)-w-t+(radius w a+1:ℕ)-1 = 2*(a:ℤ)+radius w a-w-t := by push_cast;ring
  rw [h3,h4] at h1
  rw [h5] at h2
  push_cast
  have e1 : (D:ℤ)-w-t+a+1+radius w a = (D:ℤ)-w-t+a+radius w a+1 := by ring
  have e2 : 2*(a:ℤ)-w-t+radius w a = 2*(a:ℤ)+radius w a-w-t := by ring
  rw [e1,e2]
  linear_combination 2*(t:ℤ)*h2 - 2*(t:ℤ)*h1
lemma wide_identity (hw : 2*w ≤ D) (ht : t ≤ w) (htp : 0 < t) :
    12 * (∑ k ∈ Ico w (D+w-t+1), (total D w k (k-w) - total D w k (k-w+t))) =
      wideCorrection D w t := by
  unfold total
  simp_rw [←sum_sub_distrib]
  simp_rw [strip_sum]
  rw [sum_comm,mul_sum,wideCorrection_eq]
  apply sum_congr rfl
  intro a ha
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro j hj
  simp only [mem_range,radius] at ha hj
  exact per_atom (by omega) hw ht htp
lemma wide_penalty (hw : 2*w ≤ D) (ht : t ≤ w) (htp : 0 < t) :
    24 * (pluckerG D w w (w/2) (D+w) 0:ℤ) + 2*wideCorrection D w t ≤ (table D w).loss := by
  let K := w+(D+w)
  have hb : ∀ k ∈ range K,
    (gradeG D w w (w/2) (D+w) 0 k:ℤ) +
      (if w≤k ∧ k<D+w-t+1 then total D w k (k-w)-total D w k (k-w+t) else 0) ≤ total D w k (k-w) := by
    intro k _
    split_ifs
    · linarith only [dual D w k (k-w+t)]
    · simpa only [add_zero] using dual D w k (k-w)
  have H := sum_le_sum hb
  rw [sum_add_distrib,←sum_filter] at H
  have hfilter : ((range K).filter fun k => w≤k ∧ k<D+w-t+1) = Ico w (D+w-t+1) := by
    ext k
    simp only [mem_filter,mem_range,mem_Ico,K]
    omega
  rw [hfilter] at H
  have E := wide_identity hw ht htp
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
  linarith only [H,E,price]

open Fast
def checkLossWide (π : Grid) (ℓ : ℤ) : Bool :=
  decide (6 ≤ π.w) && decide (2*π.w ≤ π.D) &&
    decide (π.C.loss - 2*wideCorrection π.D π.w (π.w/6) ≤ ℓ)
lemma checkLossWide_ok (π : Grid) (ℓ : ℤ) (hπ : Ready π)
    (h : checkLossWide π ℓ = true) : GoodLoss π ℓ := by
  simp only [checkLossWide,Bool.and_eq_true,decide_eq_true_eq] at h
  unfold GoodLoss
  obtain ⟨⟨hw,hD⟩,hl⟩ := h
  rw [←hπ.board,←card_eq hπ.shape] at hl
  have hp := wide_penalty (t:=π.w/6) hD (by omega) (by omega)
  linarith only [hp,hl]
#print axioms wide_penalty
#print axioms checkLossWide_ok
end
end Koala7054.Columns.Tight
