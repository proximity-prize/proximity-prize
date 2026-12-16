import ProximityPrize.SubmissionLower.Mix87HCore
namespace Research6966.Mix87
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8200
set_option Elab.async false
noncomputable section

def mn (a b:ℕ) : ℕ := cond (Nat.ble a b) a b
def mx (a b:ℕ) : ℕ := cond (Nat.ble a b) b a

theorem mn_eq (a b:ℕ) : mn a b=min a b := by
  by_cases h:a≤b
  · simp [mn,Nat.ble_eq_true_of_le h,h]
  · have ne:Nat.ble a b=false := by simpa [Bool.eq_false_iff,Nat.ble_eq] using h
    simp [mn,ne,Nat.min_def,h]

theorem mx_eq (a b:ℕ) : mx a b=max a b := by
  by_cases h:a≤b
  · simp [mx,Nat.ble_eq_true_of_le h,h]
  · have ne:Nat.ble a b=false := by simpa [Bool.eq_false_iff,Nat.ble_eq] using h
    simp [mx,ne,Nat.max_def,h]

def enter (a b d:ℕ) : ℕ := Nat.div (Nat.sub (Nat.add a (Nat.sub d 1)) b) d
def leave (a b d:ℕ) : ℕ := enter (Nat.add a 1) b d

theorem enter_iff (a b d t:ℕ) (dp:0<d) :
    enter a b d ≤ t ↔ a ≤ b+d*t := by
  change (a+(d-1)-b)/d ≤ t ↔ _
  rw [←Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul dp,Nat.succ_mul,Nat.mul_comm t d]
  omega

theorem leave_iff (a b d t:ℕ) (dp:0<d) :
    t < leave a b d ↔ b+d*t ≤ a := by
  unfold leave
  rw [←Nat.not_le,enter_iff _ _ _ _ dp,Nat.add_eq]
  omega

def firstH (b j N r m o:ℕ) : ℕ :=
  mx (Nat.sub (Nat.mul o r) (Nat.mul o j))
    (enter (Nat.mul o (Nat.add N (Nat.mul m r))) (Nat.mul o (Nat.add b (Nat.mul m j))) (Nat.sub m o))

def endH (b j N r m o:ℕ) : ℕ :=
  mn b (mn (leave (Nat.add b (Nat.mul m j)) N 1)
    (mn (leave (Nat.add b (Nat.mul m b)) N (Nat.add m 1))
      (mn (leave (Nat.mul o b) (Nat.mul o r) (Nat.sub o 1))
        (leave (Nat.mul o (Nat.add b (Nat.mul m b))) (Nat.mul o (Nat.add N (Nat.mul m r)))
          (Nat.sub (Nat.add (Nat.mul o m) o) m)))))

def admissible (A b N r m o t:ℕ) : Prop :=
  N+t ≤ b+m*A ∧ o*r ≤ o*A+t ∧ o*(N+t+m*r) ≤ o*(b+m*A)+m*t

theorem interval_iff (b j N r m o t:ℕ) (op:2≤o) (gap:o<m) (tb:t<b) :
    (firstH b j N r m o ≤ t ∧ t < endH b j N r m o) ↔
    admissible (min j (b-t)) b N r m o t := by
  have pm : 0<o*m+o-m := by
    have := Nat.mul_le_mul_right m op
    omega
  unfold firstH endH
  simp only [mx_eq,mn_eq,max_le_iff,lt_min_iff,Nat.sub_eq,Nat.add_eq,Nat.mul_eq]
  rw [enter_iff _ _ _ _ (by omega),leave_iff _ _ _ _ (by omega),leave_iff _ _ _ _ (by omega),
    leave_iff _ _ _ _ (by omega),leave_iff _ _ _ _ pm]
  rw [Nat.sub_mul,Nat.add_mul,Nat.sub_mul,Nat.sub_mul,Nat.add_mul]
  have mt:=Nat.mul_le_mul_right t gap.le
  have ot:=Nat.mul_le_mul_right t (show 1≤o by omega)
  have st:=Nat.mul_le_mul_right t (show m≤o*m+o by omega)
  have mtb:=Nat.mul_le_mul_left m tb.le
  have otb:=Nat.mul_le_mul_left o tb.le
  have omt:=Nat.mul_le_mul_left o mtb
  rw [Nat.add_mul] at st
  have split : admissible (min j (b-t)) b N r m o t ↔
      admissible j b N r m o t ∧ admissible (b-t) b N r m o t := by
    have mono : ∀ a c:ℕ, a≤c → admissible a b N r m o t → admissible c b N r m o t := by
      intro a c h ha
      obtain ⟨p,q,u⟩:=ha
      exact ⟨p.trans (by gcongr),q.trans (by gcongr),u.trans (by gcongr)⟩
    constructor
    · exact fun h=>⟨mono _ _ (min_le_left ..) h,mono _ _ (min_le_right ..) h⟩
    · by_cases s:j≤b-t
      · rw [min_eq_left s]; exact And.left
      · rw [min_eq_right (by omega: b-t≤j)]; exact And.right
  rw [split]
  simp only [admissible,Nat.mul_add,Nat.mul_sub,one_mul,Nat.mul_assoc] at *
  omega

theorem coversH (A b N r m o t:ℕ) (op:0<o) (mp:0<m)
    (good:admissible A b N r m o t) :
    (N+t-b)/m + (r-t/o) ≤ A := by
  obtain ⟨p,q,u⟩:=good
  let d:=(N+t-b)/m
  have sm:d*m ≤ N+t-b:=Nat.div_mul_le_self _ _
  have fit:d≤A:=by
    apply Nat.le_of_mul_le_mul_right _ mp
    rw [Nat.mul_comm A m]
    omega
  by_cases rn:r≤t/o
  · omega
  by_cases dn:d=0
  · have u' : r-A≤t/o := by
      rw [Nat.le_div_iff_mul_le op,Nat.sub_mul,Nat.mul_comm r o,Nat.mul_comm A o]
      omega
    omega
  have small : b+m*d≤N+t := by
    have :=Nat.mul_le_mul_right m (show 1≤d from Nat.pos_of_ne_zero dn)
    rw [one_mul] at this
    rw [Nat.mul_comm d m] at sm this
    omega
  have scaled := (Nat.mul_le_mul_left o (Nat.add_le_add_right small (m*r))).trans u
  have cut : o*(d+r)≤o*A+t := by
    apply Nat.le_of_mul_le_mul_left _ mp
    simp only [Nat.mul_add] at scaled ⊢
    rw [Nat.mul_left_comm m o d,Nat.mul_left_comm m o r,Nat.mul_left_comm m o A]
    omega
  have due:d+r-A≤t/o := by
    rw [Nat.le_div_iff_mul_le op,Nat.sub_mul,Nat.mul_comm (d+r) o,Nat.mul_comm A o]
    omega
  omega

theorem neededH (A b N r m o t:ℕ) (_op:0<o) (mp:0<m)
    (pos:(N+t-b)/m + (r-t/o) < A) : admissible A b N r m o t := by
  let d:=(N+t-b)/m
  let q:=r-t/o
  have pq : d+1+q ≤ A := by dsimp [d,q]; omega
  have upper : N+t≤b+m*(d+1) := by
    have du : N+t-b < (d+1)*m := (Nat.div_lt_iff_lt_mul mp).mp (Nat.lt_succ_self d)
    rw [Nat.mul_comm m]
    omega
  have other : o*r≤o*q+t := by
    have w:=Nat.mul_le_mul_left o (show r≤q+t/o by dsimp [q];omega)
    rw [Nat.mul_add] at w
    have s:=Nat.mul_div_le t o
    omega
  refine ⟨upper.trans (by gcongr;omega),other.trans (by gcongr;exact (Nat.le_add_left q (d+1)).trans pq),?_⟩
  have ups:=Nat.mul_le_mul_left o upper
  have oth:=Nat.mul_le_mul_left m other
  have bridge:=Nat.mul_le_mul_left o (Nat.mul_le_mul_left m pq)
  rw [Nat.mul_add,Nat.mul_left_comm m o q,Nat.mul_left_comm m o r] at oth
  rw [Nat.mul_add o b] at ups
  rw [Nat.mul_add m,Nat.mul_add] at bridge
  rw [Nat.mul_add o (N+t),Nat.mul_add o b]
  omega

theorem width_one (b j k n t:ℕ) (np:1<n) (tb:t<b) :
    width 1 n (b-t) j k =
      min j (b-t) - ((n*k+(n-1)+t-b)/(n-1)) := by
  let d:=(n*k+(n-1)+t-b)/(n-1)
  have mp : 0<n-1 :=by omega
  have layers : Pade.layers 1 n (b-t-1) (j-1) k=min k d := by
    unfold Pade.layers
    simp only [show 1-1=0 by decide,Nat.zero_mul,Nat.add_zero,show 2*1-1=1 by decide]
    split
    · congr 1
      unfold d
      rw [show n*k+(n-1)+t-b=n*k-(b-t-1)-1+(n-1) by omega,Nat.add_div_right _ mp]
      omega
    · have h:d=0:=Nat.div_eq_of_lt (by omega)
      rw [h,_root_.min_zero]
  unfold width
  rw [layers]
  change min (j-min k d) (b-t-1*min k d)= min j (b-t)-d
  rw [one_mul]
  by_cases sm:d≤k
  · rw [min_eq_right sm];omega
  have oversize:(k+1)*(n-1)≤n*k+(n-1)+t-b:=(Nat.le_div_iff_mul_le mp).mp (show k+1≤d by omega)
  rw [Nat.succ_mul,Nat.mul_sub,Nat.mul_one,Nat.mul_comm k n] at oversize
  have kn:=Nat.mul_le_mul_right k (show 1≤n by omega)
  omega

end
end Research6966.Mix87
