import ProximityPrize.SubmissionLower.P16Arc022

set_option linter.all false
set_option Elab.async false

set_option autoImplicit false

section
set_option maxHeartbeats 1300000
set_option maxRecDepth 15000
namespace Pine71.Trim
open Finset Biv Contact
open scoped Classical
variable {a b c d e i j k l m n p q r s t u v w x y z : ℕ}

def overdue (v e m j : ℕ) :=
  ∑ i ∈ range (v+1), if j≤v ∧ 2*i+e<j ∧ j≤3*i ∧ m<j+i then 1 else 0

def excess (v e m : ℕ) := ∑ j ∈ range (v+1),overdue v e m j

theorem last_adjust (hn : n ≤ w) (ha : 2*w ≤ a) (hv : v ≤ w) :
    (∑ i ∈ range (a+1-n), ∑ j ∈ range (w+1),
      if j ≤ v ∧ 2*i+e < j ∧ j ≤ 3*i ∧ j+i ≤ m then 1 else 0) + excess v e m = extra v e w := by
  let f := fun j i => if j≤v ∧ 2*i+e<j ∧ j≤3*i ∧ m<j+i then 1 else 0
  have he : excess v e m = ∑ i ∈ range (w+1), ∑ j ∈ range (w+1), f j i := by
    rw [sum_comm]
    unfold excess overdue
    apply sum_subset_zero_on_sdiff (range_mono (by omega))
    · intro j hj
      have hh := (mem_sdiff.mp hj).2
      rw [mem_range] at hh
      refine sum_eq_zero fun i _ => ?_
      unfold f
      split <;> omega
    · intro j _
      refine sum_subset (range_mono (by omega)) ?_
      intro i _ hi
      rw [mem_range] at hi
      split <;> omega
  unfold extra
  have hx : range (w+1) ⊆ range (a+1-n) := range_mono (by omega)
  rw [←sum_subset hx,he,←sum_add_distrib]
  · refine sum_congr rfl fun i _ => ?_
    rw [←sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    unfold f
    split_ifs <;> omega
  · intro i _ hi
    rw [mem_range] at hi
    refine sum_eq_zero fun j _ => ?_
    split <;> omega

theorem adjusted_row (hW : b+2*c+3*d+s=w) (ha : 2*w ≤ a)
    (hm : 4*w ≤ 3*m) (hk : d ≤ k) :
    (∑ i ∈ range (a+1-(b+c+d)), Tickets.fee w k m i b c d) + excess (cut b c s (k-d)) (k-d) m =
    (∑ i ∈ range (a+1-(b+c+d)), Tickets.fee w w m i b c d) +
    (∑ j ∈ range (w+1), first (cut b c s (k-d)) (raw b c s) m a (b+c+d) j) +
    extra (cut b c s (k-d)) (k-d) w := by
  have hu : raw b c s ≤ w := by unfold raw; omega
  have hv : cut b c s (k-d) ≤ raw b c s := by unfold cut raw Tickets.limit; omega
  have hn : b+c+d ≤ w := by omega
  have h (i : ℕ) : Tickets.fee w k m i b c d =
      Tickets.fee w w m i b c d +
      (∑ j ∈ range (w+1), if cut b c s (k-d)<j ∧ j≤raw b c s ∧ j≤3*i ∧ j+i≤m then 1 else 0) +
      (∑ j ∈ range (w+1), if j≤cut b c s (k-d) ∧ 2*i+(k-d)<j ∧ j≤3*i ∧ j+i≤m then 1 else 0) := by
    rw [Tickets.fee,Tickets.fee,Tickets.unbounded (show b+2*c+3*d≤w by omega)]
    unfold Tickets.saved Tickets.gain
    simp only [Koala73.PinePivot16.gap,show w-(b+2*c+3*d)=s by omega]
    exact each_unit hu hv (k-d) i m
  simp_rw [h]
  rw [sum_add_distrib,sum_add_distrib,add_assoc,last_adjust hn ha (hv.trans hu)]
  congr 1
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => first_sum hn ha hm hu _ _


def surplus (w k m d : ℕ) :=
  ∑ p ∈ lines (w-3*d),excess (cut p.1 p.2.1 p.2.2 (k-d)) (k-d) m

def unpaid (w k m : ℕ) := ∑ d ∈ range (k+1),surplus w k m d

theorem adjusted_layer (ha : 2*w ≤ a) (hm : 4*w ≤ 3*m)
    (hw : 3*k+n+3=w) (hd : d≤k) :
    ((layerCost a w k m d + surplus w k m d:ℕ):ℤ) = layerCost a w w m d +
      (origin m (k-d) * count n - slope n - tails n (k-d) (arg w m a k)) := by
  have he : W (k-d) n = w-3*d := by unfold W; omega
  have hp : layerCost a w k m d + surplus w k m d = layerCost a w w m d +
      (∑ p ∈ lines (W (k-d) n),∑ j ∈ range (w+1),ink p (k-d) m a d j) +
      (∑ p ∈ lines (W (k-d) n),extra (cut p.1 p.2.1 p.2.2 (k-d)) (k-d) w) := by
    unfold layerCost surplus
    rw [he,←sum_add_distrib,←sum_add_distrib,←sum_add_distrib]
    refine sum_congr rfl ?_
    rintro ⟨b,c,s⟩ h
    rw [lines_mem] at h
    exact adjusted_row (by omega : b+2*c+3*d+s=w) ha hm hd
  rw [hp,Nat.cast_add,Nat.cast_add,add_assoc]
  have h := incomes ha hm (show W (k-d) n + 3*d=w by omega)
  rw [Nat.add_sub_of_le hd] at h
  rw [←h,←hit_sum]
  have hg : W (k-d) n ≤ w := by omega
  have eqi (p : Line) (hx : p ∈ lines (W (k-d) n)) :
      (∑ j ∈ range (w+1),ink p (k-d) m a d j) =
      ∑ j ∈ range (W (k-d) n+1),ink p (k-d) m a d j := by
    rcases p with ⟨b,c,s⟩
    rw [lines_mem] at hx
    symm
    apply sum_subset (range_mono (by omega))
    intro j _ hj
    rw [mem_range] at hj
    simp only [ink,first,raw]
    exact ite_eq_right (by omega)
  have eqx (p : Line) (hx : p ∈ lines (W (k-d) n)) :
      extra (cut p.1 p.2.1 p.2.2 (k-d)) (k-d) w =
      extra (cut p.1 p.2.1 p.2.2 (k-d)) (k-d) (W (k-d) n) := by
    rcases p with ⟨b,c,s⟩
    rw [lines_mem] at hx
    have hu : cut b c s (k-d) ≤ W (k-d) n := by unfold cut Tickets.limit;omega
    simp only [extra]
    symm
    refine sum_subset_zero_on_sdiff (range_mono (by omega)) ?_ ?_
    · intro i hi
      have hi' := (mem_sdiff.mp hi).2
      rw [mem_range] at hi'
      refine sum_eq_zero fun j _ => ?_
      split <;> omega
    · intro i _
      apply sum_subset (range_mono (by omega))
      intro j _ hj
      rw [mem_range] at hj
      split <;> omega
  rw [sum_congr rfl eqi,sum_congr rfl eqx]

theorem adjusted_middle (ha : 2*w ≤ a) (hm : 4*w ≤ 3*m)
    (hw : 3*k+n+3=w) :
    ((cost a w k m + unpaid w k m:ℕ):ℤ) = middle a w k m n - correction n k (arg w m a k) := by
  rw [sum_layers (by omega : k≤w/3),unpaid,←sum_add_distrib,Nat.cast_sum]
  have hh (d : ℕ) (hd : d ∈ range (k+1)) := adjusted_layer ha hm hw
    (Nat.le_of_lt_succ (mem_range.mp hd))
  rw [sum_congr rfl hh,sum_add_distrib,gains,middle,full_split hw (by omega : k<a),
    Nat.cast_add,Nat.cast_sum]
  ring

theorem adjusted_price (ha : 2*w≤a) (hw : 3*(k+1)≤w) (hm : 4*w≤3*m) :
    ((cost a w k m + unpaid w k m:ℕ):ℤ) = price a w k m - errorFix a w k m := by
  rw [adjusted_middle ha hm (n:=w-3*(k+1)) (by omega),middle,price,errorFix,
    cost_fast (by omega : w≤a),cost_fast (by omega : w-3*(k+1)≤a-k-1),slope_eq,count_eq]
  simp only [Nat.sub_sub,Nat.cast_add,Nat.cast_one]


theorem overdue_diff (v e m j t : ℕ) :
    overdue v e (m-j) t ≤ overdue v e m t + (if 2*(m-j)+e<3*t then j else 0) := by
  let f := fun i => if m-j < t+i ∧ t+i≤m then 1 else 0
  have hb : ∑ i ∈ range (v+1),f i ≤ j := by
    have hi := card_interval (N:=v+1) (A:=(m-j+1)-t) (B:=min (v+1) (m+1-t)) (by omega)
    have hh : ∀ i ∈ range (v+1),f i =
        if (m-j+1)-t ≤ i ∧ i < min (v+1) (m+1-t) then 1 else 0 := by
      intro i hi
      rw [mem_range] at hi
      unfold f
      split_ifs <;> omega
    rw [sum_congr rfl hh,hi]
    omega
  unfold overdue
  split
  · apply le_trans _ (Nat.add_le_add_left hb _)
    rw [←sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    unfold f
    split_ifs <;> omega
  · rw [add_zero]
    refine sum_le_sum fun i _ => ?_
    split_ifs <;> omega

theorem excess_diff (v e m j : ℕ) :
    excess v e (m-j) ≤ excess v e m + (v-(2*(m-j)+e)/3)*j := by
  have h : ∑ t ∈ range (v+1),(if 2*(m-j)+e<3*t then j else 0) =
      (v-(2*(m-j)+e)/3)*j := by
    have hi := card_interval (N:=v+1) (A:=(2*(m-j)+e)/3+1) (B:=v+1) (by omega)
    rw [show v-(2*(m-j)+e)/3=v+1-((2*(m-j)+e)/3+1) by omega,←hi,sum_mul]
    refine sum_congr rfl fun t ht => ?_
    rw [mem_range] at ht
    by_cases h : 2*(m-j)+e<3*t
    · rw [if_pos h,if_pos (by omega),one_mul]
    rw [if_neg h,if_neg (by omega),zero_mul]
  rw [←h,excess,excess,←sum_add_distrib]
  exact sum_le_sum fun t _ => overdue_diff v e m j t

theorem count_lines (w : ℕ) : (lines w).card ≤ (w+1)*(w+1) := by
  have h := lines_eq w (fun _ _ => 1)
  simp only [sum_const,card_range,smul_eq_mul,mul_one] at h
  rw [h]
  refine le_trans (show _ ≤ ∑ _c ∈ range (w/2+1),(w+1) from ?_) ?_
  · exact sum_le_sum fun _ _ => by omega
  simp only [sum_const,card_range,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (by omega)

def remaining (w k m j : ℕ) := 3*w-(2*(m-j)+k)
def window (w k m j : ℕ) := ((remaining w k m j+2)/3)*j
def buffer (w k m j : ℕ) := ((remaining w k m j+7)/8)*((w+1)*(w+1)*window w k m j)

theorem surplus_diff (hd : d≤k) (j : ℕ) :
    surplus w k (m-j) d ≤ surplus w k m d +
      (if 8*d<remaining w k m j then (w+1)*(w+1)*window w k m j else 0) := by
  let g := if 8*d<remaining w k m j then window w k m j else 0
  have h : ∑ _p ∈ lines (w-3*d),g ≤
      (if 8*d<remaining w k m j then (w+1)*(w+1)*window w k m j else 0) := by
    simp only [sum_const,smul_eq_mul,g]
    split_ifs
    · exact Nat.mul_le_mul_right _ ((count_lines _).trans (Nat.mul_le_mul (by omega) (by omega)))
    simp
  apply le_trans _ (Nat.add_le_add_left h _)
  rw [surplus,surplus,←sum_add_distrib]
  refine sum_le_sum ?_
  rintro ⟨b,c,s⟩ h
  rw [lines_mem] at h
  have hv : cut b c s (k-d) ≤ w-3*d := by unfold cut Tickets.limit;omega
  apply (excess_diff ..).trans
  apply Nat.add_le_add_left
  dsimp only
  unfold g
  split_ifs <;> unfold remaining at *
  · unfold window remaining
    exact Nat.mul_le_mul_right _ (by omega)
  rw [show cut b c s (k-d)-(2*(m-j)+(k-d))/3=0 by omega,zero_mul]


theorem unpaid_diff (hw : 6≤w) (hk : 2≤k) (m j : ℕ) :
    unpaid (w-6) (k-2) (m-j) ≤ unpaid w k m + buffer w k m j := by
  have hh : unpaid (w-6) (k-2) (m-j) ≤ unpaid w k (m-j) := by
    conv_rhs =>
      unfold unpaid
      rw [show k+1=2+(k-2+1) by omega,sum_range_add]
    apply le_trans _ (Nat.le_add_left _ _)
    apply sum_le_sum
    intro i hi
    rw [surplus,surplus,show w-6-3*i=w-3*(2+i) by omega,show k-2-i=k-(2+i) by omega]
  apply hh.trans
  let C := (w+1)*(w+1)*window w k m j
  have h : ∑ d ∈ range (k+1),(if 8*d<remaining w k m j then C else 0) ≤ buffer w k m j := by
    rw [←sum_filter,sum_const,smul_eq_mul]
    apply Nat.mul_le_mul_right
    have hs : ((range (k+1)).filter fun d => 8*d<remaining w k m j) ⊆
        range ((remaining w k m j+7)/8) := by
      intro i hi
      have := (mem_filter.mp hi).2
      rw [mem_range]
      omega
    exact (card_le_card hs).trans (card_range _).le
  apply le_trans _ (Nat.add_le_add_left h _)
  rw [unpaid,unpaid,←sum_add_distrib]
  exact sum_le_sum fun d hd => surplus_diff (Nat.le_of_lt_succ (mem_range.mp hd)) j

end Pine71.Trim
end
