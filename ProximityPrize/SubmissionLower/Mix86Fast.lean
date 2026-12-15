import ProximityPrize.SubmissionLower.Mix86Graph

namespace Research6966.Mix86
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 3700

/-- Closed arithmetic for clipped affine sequences. -/
def mn86 (a b:ℕ) : ℕ := cond (Nat.ble a b) a b

def desc86 (b d m:ℕ) : ℕ :=
  let p:=cond (Nat.ble d 0) m (mn86 m (Nat.add (Nat.div b d) 1))
  Nat.sub (Nat.mul p b) (Nat.mul d (Nat.div (Nat.mul p (Nat.sub p 1)) 2))

def seg86 (b v c w m:ℕ) : ℕ :=
  cond (Nat.ble w v)
    (desc86 (Nat.sub (Nat.add b (Nat.mul (Nat.sub v w) (Nat.sub m 1))) c) (Nat.sub v w) m)
    (desc86 (Nat.sub b c) (Nat.sub w v) m)

def front (b j k a n t:ℕ) : ℕ :=
  seg86 (Nat.add b (Nat.mul (Nat.sub a 1) (Nat.sub j 1))) n
    (Nat.mul n k) (Nat.sub (Nat.mul 2 a) 1) t

def tail (b j k r n o:ℕ) : ℕ :=
  Nat.add
    (Nat.add (seg86 b (Nat.add n o) (Nat.add (Nat.mul n k) (Nat.mul o r)) 1 (mn86 j k))
      (seg86 b o (Nat.add k (Nat.mul o (Nat.sub r k))) 1 (Nat.sub (mn86 j r) k)))
    (desc86 (Nat.sub b r) 1 (Nat.sub j r))

private theorem cb86 (a b x y:ℕ) :
    cond (Nat.ble a b) x y = if a≤b then x else y := by
  by_cases h:a≤b
  · simp [Nat.ble_eq_true_of_le h,h]
  · have n:Nat.ble a b=false := by simpa [Bool.eq_false_iff,Nat.ble_eq] using h
    simp [n,h]

private theorem mn86_eq (a b:ℕ) : mn86 a b=min a b := by
  rw [mn86,cb86,Nat.min_def]

private theorem desc86_sum (b d m:ℕ) :
    desc86 b d m = ∑ i∈range m,(b-d*i) := by
  let p:=if d≤0 then m else min m (b/d+1)
  have pm:p≤m:=by unfold p;split <;>omega
  have yes (i:ℕ) (hi:i<p):d*i≤b:=by
    by_cases zero:d=0
    · simp [zero]
    have h:i≤b/d:=by unfold p at hi;split at hi <;>omega
    exact (Nat.mul_le_mul_left d h).trans (by rw [Nat.mul_comm];exact Nat.div_mul_le_self b d)
  have skip : (∑ i∈range p,(b-d*i)) = ∑ i∈range m,(b-d*i) := by
    apply sum_subset (range_mono pm)
    intro i hi h
    simp only [mem_range] at hi h
    by_cases zero:d=0
    · simp [p,zero,hi] at h
    have low:b/d+1≤ i:=by unfold p at h;split at h <;>omega
    exact Nat.sub_eq_zero_of_le ((Nat.lt_mul_div_succ b (show 0<d by omega)).le.trans
      (Nat.mul_le_mul_left d low))

  have sum : (∑ i∈range p,(b-d*i))+∑ i∈range p,d*i=p*b := by
    rw [←sum_add_distrib]
    calc
      _ = ∑ _i∈range p,b := sum_congr rfl fun i hi=>Nat.sub_add_cancel (yes i (mem_range.mp hi))
      _ = _ := by simp
  rw [←Finset.mul_sum,sum_range_id] at sum
  unfold desc86
  rw [cb86,mn86_eq,←skip]
  change p*b-d*(p*(p-1)/2)=_
  omega

private theorem seg86_sum (b v c w m:ℕ) :
    seg86 b v c w m = ∑ i∈range m,(b+v*i-(c+w*i)) := by
  rw [seg86,cb86]
  split
  · rename_i h
    rw [desc86_sum,←sum_range_reflect (fun i=>b+v*i-(c+w*i))]
    apply sum_congr rfl
    intro i hi
    have le:i≤m-1:=by have:=mem_range.mp hi;omega
    change b+(v-w)*(m-1)-c-(v-w)*i=b+v*(m-1-i)-(c+w*(m-1-i))
    have ea:=(Nat.mul_le_mul_right (m-1-i) h)
    have eb:=Nat.mul_le_mul_left (v-w) le
    have eq:=(Nat.mul_sub (v-w) (m-1) i).symm.trans (Nat.sub_mul v w (m-1-i))
    omega
  · rename_i h
    rw [desc86_sum]
    apply sum_congr rfl
    intro i _
    change b-c-(w-v)*i=b+v*i-(c+w*i)
    have le:=Nat.mul_le_mul_right i (show v≤w by omega)
    rw [Nat.sub_mul]
    omega

theorem front_le (b j k a n t:ℕ) (tk:t≤k) (tj:t≤j) (tb:t*a≤b) (ap:1≤a) :
    (∑ i∈range t,(b-a*i+(a-1)*(j-1-i)-n*(k-i))) ≤ front b j k a n t := by
  rw [front,seg86_sum]
  apply sum_le_sum
  intro i hi
  have it:=mem_range.mp hi
  have ha:a*i≤b:=by rw [Nat.mul_comm];exact (Nat.mul_le_mul_right _ it.le).trans tb
  have hj:=(Nat.mul_le_mul_left (a-1) (show i≤j-1 by omega))
  have hk:=Nat.mul_le_mul_left n (show i≤k by omega)
  have diff : (2*a-1)*i=a*i+(a-1)*i:=by
    rw [show 2*a-1=a+(a-1) by omega,Nat.add_mul]
  change b-a*i+(a-1)*(j-1-i)-n*(k-i)≤b+(a-1)*(j-1)+n*i-(n*k+(2*a-1)*i)
  rw [Nat.mul_sub,Nat.mul_sub n k i,diff]
  omega

theorem tail_le (b j k r n o:ℕ) (kr:k≤r) :
    (∑ i∈range j,(b-i-n*(k-i)-o*(r-i))) ≤ tail b j k r n o := by
  let f (i:ℕ):=b-i-n*(k-i)-o*(r-i)
  let x:=min j k
  let y:=min j r-k
  let z:=j-r
  have split : (∑ i∈range j,f i)=(∑ i∈range x,f i)+
      (∑ i∈range y,f (x+i))+(∑ i∈range z,f (x+y+i)) := by
    have eq : x+y+z=j:=by dsimp only [x,y,z];omega
    rw [←sum_range_add,←sum_range_add,eq]
  unfold tail
  rw [mn86_eq,mn86_eq,seg86_sum,seg86_sum,desc86_sum]
  change (∑ i∈range j,f i)≤_
  rw [split]
  apply Nat.add_le_add
  · apply Nat.add_le_add
    · apply sum_le_sum
      intro i hi
      have l:=mem_range.mp hi
      unfold x at l
      have hn:=Nat.mul_le_mul_left n (show i≤k by omega)
      have ho:=Nat.mul_le_mul_left o (show i≤r by omega)
      change b-i-n*(k-i)-o*(r-i)≤b+(n+o)*i-(n*k+o*r+1*i)
      rw [Nat.mul_sub,Nat.mul_sub,Nat.add_mul,one_mul]
      omega

    · apply sum_le_sum
      intro i hi
      have l:=mem_range.mp hi
      unfold y at l
      have hor:=Nat.mul_le_mul_left o (show i≤r-k by omega)
      change f (x+i)≤b+o*i-(k+o*(r-k)+1*i)
      unfold f
      rw [show x=k by unfold x;omega,show k-(k+i)=0 by omega,mul_zero,
        show r-(k+i)=r-k-i by omega,Nat.mul_sub o (r-k) i,one_mul]
      omega
  · apply sum_le_sum
    intro i hi
    have l:=mem_range.mp hi
    unfold z at l
    change f (x+y+i)≤b-r-1*i
    unfold f
    rw [show x+y=r by unfold x y;omega,one_mul]
    omega

end Research6966.Mix86

