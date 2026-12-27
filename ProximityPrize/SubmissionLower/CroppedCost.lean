import ProximityPrize.SubmissionLower.CroppedMoments
import ProximityPrize.SubmissionLower.CroppedRows
set_option linter.all false
set_option Elab.async false

set_option autoImplicit false

section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace Aster71.Trim
open Finset Biv
open scoped Classical
variable {a b c d e i j k l m n r s t u w x y z : ℕ}

def firstVal (m a d : ℕ) (p : Cell) : ℤ :=
  let j := p.2.2.2
  ((m+1-j-(j+2)/3-(m+(p.1+p.2.1+d)-j-a):ℕ):ℤ)

theorem firstVal_eq (ha : 2*w ≤ a) (hm : 4*w ≤ 3*m)
    (hn : b+c+d≤w) (hj : j≤w) :
    firstVal m a d (b,c,s,j) =
      (m:ℤ)+1-j-((j+2)/3:ℕ) - ((m+b+c+d-j-a:ℕ):ℤ) := by
  unfold firstVal
  dsimp only
  omega

theorem firstVal_at (ha : 2*w ≤ a) (hm : 4*w ≤ 3*m)
    (hw : W e z+3*d=w) (h : (b,c,s,j) ∈ hit (W e z) e) :
    firstVal m a d (b,c,s,j) =
      (m:ℤ)+1-j-((j+2)/3:ℕ) - ((m+b+c+d-j-a:ℕ):ℤ) := by
  rw [hit_mem] at h
  unfold raw at h
  exact firstVal_eq ha hm (by omega) (by omega)

def origin (m e : ℕ) : ℤ := (m:ℤ)-1-2*e
def tailA (x e : ℕ) (p : Cell) : ℤ :=
  ((x-(2*e+4*p.1+3*p.2.1+p.2.2.1):ℕ):ℤ)
def tailB (x e : ℕ) (p : Cell) : ℤ :=
  ((x-(2*e+4*p.1+3*p.2.1+p.2.2.1)-2*p.2.2.2:ℕ):ℤ)
def arg (w m a k : ℕ) := w+m-a-2*k-4

def subC (e : ℕ) (p : Cell) : ℤ :=
  if e+1+0*p.1 ≤ p.2.2.2 then gC (dropT (e+1) 0 p) else 0
def subD (e : ℕ) (p : Cell) : ℤ :=
  if e+2+1*p.1 ≤ p.2.2.2 then gD (dropT (e+2) 1 p) else 0

theorem incomeA (ha : 2*w ≤ a) (hm : 4*w ≤ 3*m)
    (hw : W e n+3*d=w) (hp : (r,y,z,u) ∈ cells n) :
    firstVal m a d (left e (r,y,z,u)) + countA e (r,y,z,u) =
      origin m e - weight (r,y,z,u) + bias (r,y,z,u) -
        tailA (arg w m a (d+e)) e (r,y,z,u) := by
  have hh := firstVal_at ha hm hw (mem_filter.mp (valid_left hp e)).1
  rw [cells_mem] at hp
  rw [left,hh]
  simp only [origin,weight,bias,countA,size,hWeight,yWeight,tailA,arg]
  have hr : (3+3*r)/2 + (5*r)/2 = 1+4*r := by omega
  have hr' : (3+3*r)/2 = (1+3*r)/2 + 1 := by omega
  have hy : (5*y+2)/3 = y+(2*y+2)/3 := by omega
  have hj (t : ℕ) : (3*(e+1+r)+2*y+t+2)/3=e+1+r+(2*y+t+2)/3 := by omega
  have h₀ : (3*(e+1+r)+2*y+2)/3=e+1+r+(2*y+2)/3 := by simpa using hj 0
  unfold W at hw
  omega

theorem incomeB' (e m r y u : ℕ) :
    (m:ℤ)+1-(3*(e+1+r)+2*y+(u-(e+1+r)):ℕ) -
      ((3*(e+1+r)+2*y+(u-(e+1+r))+2)/3:ℕ) + ↑(countB e (r,y,z,u)) =
      origin m e - weight (r,y,z,u) - 2*bias (r,y,z,u) - subC e (r,y,z,u) - subD e (r,y,z,u) := by
  simp only [origin,weight,bias,countB,size,hWeight,yWeight,subC,subD,dropT,gC,gD,leftWeight,
    Nat.zero_mul,one_mul,add_zero]
  have hr : (3+3*r)/2 + (5*r)/2 = 1+4*r := by omega
  have hr' : (3+3*r)/2 = (1+3*r)/2 + 1 := by omega
  have hy : (5*y+2)/3 = y+(2*y+2)/3 := by omega
  have hj (t : ℕ) : (3*(e+1+r)+2*y+t+2)/3=e+1+r+(2*y+t+2)/3 := by omega
  rw [hj]
  split_ifs <;> omega

theorem incomeB (ha : 2*w ≤ a) (hm : 4*w ≤ 3*m)
    (hw : W e n+3*d=w) (hp : (r,y,z,u) ∈ pos n) :
    firstVal m a d (right e (r,y,z,u)) + countB e (r,y,z,u) =
      origin m e - weight (r,y,z,u) - 2*bias (r,y,z,u) - subC e (r,y,z,u) - subD e (r,y,z,u) -
        tailB (arg w m a (d+e)) e (r,y,z,u) := by
  have hh := firstVal_at ha hm hw (mem_filter.mp (valid_right hp e)).1
  simp only [pos,mem_filter,cells_mem] at hp
  rw [right,hh,sub_add_eq_add_sub, incomeB']
  unfold W at hw
  simp only [tailB,arg]
  omega

end Aster71.Trim
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
set_option maxRecDepth 14000
namespace Aster71.Trim
open Finset Biv
open scoped Classical
variable {a b c d e i j k l m n r s t u w x y z : ℕ}

theorem rem_sum (n e : ℕ) :
    (∑ x ∈ pos n, subC e x) + (∑ x ∈ pos n, subD e x) = 0 := by
  have he (a b : ℕ) (ha : 0<a) :
      rest n a b = (pos n).filter fun x => a+b*x.1 ≤ x.2.2.2 := by
    ext x
    simp only [rest,pos,mem_filter]
    constructor
    · rintro ⟨h,g⟩
      exact ⟨⟨h,by omega⟩,g⟩
    · exact fun h => ⟨h.1.1,h.2⟩
  have h := canceled n e
  rw [he _ _ (by omega),he _ _ (by omega),sum_filter,sum_filter] at h
  exact h

def tails (n e v : ℕ) :=
  (∑ x ∈ cells n,tailA v e x) + ∑ x ∈ pos n,tailB v e x

theorem incomes (ha : 2*w ≤ a) (hm : 4*w ≤ 3*m) (hw : W e n+3*d=w) :
    (∑ x ∈ hit (W e n) e, firstVal m a d x) +
      ↑(∑ x ∈ lines (W e n), extra (cut x.1 x.2.1 x.2.2 e) e (W e n)) =
        origin m e * count n - slope n - tails n e (arg w m a (d+e)) := by
  rw [extra_split,W, split_hit,Nat.cast_add,Nat.cast_sum,Nat.cast_sum,add_add_add_comm,
    ←sum_add_distrib,←sum_add_distrib]
  have h₁ (p : Cell) (hp : p ∈ cells n) :
      firstVal m a d (left e p)+countA e p =
        origin m e - weight p + bias p - tailA (arg w m a (d+e)) e p := by
    rcases p with ⟨r,y,z,u⟩
    exact incomeA ha hm hw hp
  have h₂ (p : Cell) (hp : p ∈ pos n) :
      firstVal m a d (right e p)+countB e p =
        origin m e - weight p - 2*bias p - subC e p - subD e p -
          tailB (arg w m a (d+e)) e p := by
    rcases p with ⟨r,y,z,u⟩
    exact incomeB ha hm hw hp
  rw [sum_congr rfl h₁,sum_congr rfl h₂,←count_sum,←slope_sum,tails,mul_add]
  simp only [sum_add_distrib,sum_sub_distrib,←mul_sum,bias_shift]
  simp only [sum_const,nsmul_eq_mul,mul_one]
  linear_combination -rem_sum n e

def ink (A : Line) (e m a d j : ℕ) := first (cut A.1 A.2.1 A.2.2 e)
  (raw A.1 A.2.1 A.2.2) m a (A.1+A.2.1+d) j

theorem hit_sum (w m a d e : ℕ) :
    ((∑ p ∈ lines w, ∑ j ∈ range (w+1), ink p e m a d j : ℕ) : ℤ) =
      ∑ p ∈ hit w e, firstVal m a d p := by
  let S := ((lines w) ×ˢ (range (w+1))).filter fun x =>
    cut x.1.1 x.1.2.1 x.1.2.2 e < x.2 ∧ x.2 ≤ raw x.1.1 x.1.2.1 x.1.2.2
  have h : (∑ p ∈ hit w e,firstVal m a d p) =
      ∑ x ∈ S,firstVal m a d (x.1.1,x.1.2.1,x.1.2.2,x.2) := by
    refine sum_nbij' (fun x => ((x.1,x.2.1,x.2.2.1),x.2.2.2))
      (fun x => (x.1.1,x.1.2.1,x.1.2.2,x.2)) ?_ ?_ (fun _ _=>rfl) (fun _ _=>rfl) (fun _ _=>rfl)
    · rintro ⟨b,c,s,j⟩ h
      rw [hit_mem] at h
      simp only [S,mem_filter,mem_product,lines_mem,mem_range]
      exact ⟨⟨h.1,by have hx := h.2.2;unfold raw at hx;omega⟩,h.2⟩
    · rintro ⟨⟨b,c,s⟩,j⟩ h
      simp only [S,mem_filter,mem_product,lines_mem,mem_range] at h
      exact hit_mem.mpr ⟨h.1.1,h.2⟩
  rw [h]
  simp only [S,sum_filter,sum_product,Nat.cast_sum,ink,first,firstVal]
  refine sum_congr rfl fun p _ => sum_congr rfl fun j _ => ?_
  split <;> simp

end Aster71.Trim
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
namespace Aster71.Trim
open Finset Biv Contact
open scoped Classical
variable {a b c d e i j k l m n r s t u w x y z : ℕ}

/-! Move between the row count in Contact and the cells of a single face. -/
theorem lines_eq (w : ℕ) (f : ℕ → ℕ → ℕ) :
    ∑ p ∈ lines w, f p.1 p.2.1 =
    ∑ c ∈ range (w/2+1), ∑ b ∈ range (w-2*c+1), f b c := by
  rw [sum_sigma']
  refine sum_nbij' (fun x => ⟨x.2.1,x.1⟩)
    (fun x => (x.2,x.1,w-2*x.1-x.2)) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨b,c,s⟩ h
    rw [lines_mem] at h
    simp only [mem_sigma,mem_range]
    omega
  · rintro ⟨c,b⟩ h
    simp only [mem_sigma,mem_range] at h
    simp only [lines_mem]; omega
  · rintro ⟨b,c,s⟩ h
    rw [lines_mem] at h
    simp only [Prod.mk.injEq,true_and]; omega
  · rintro ⟨c,b⟩ _
    rfl

def layerCost (a w k m d : ℕ) :=
  ∑ p ∈ lines (w-3*d), ∑ i ∈ range (a+1-(p.1+p.2.1+d)), Tickets.fee w k m i p.1 p.2.1 d

theorem sum_layers (hk : k ≤ w/3) (a m : ℕ) :
    cost a w k m = ∑ d ∈ range (k+1),layerCost a w k m d := by
  let f := fun b c d => ∑ i ∈ range (a+1-(b+c+d)),Tickets.fee w k m i b c d
  have hf : Contact.rows w k f = cost a w k m := Contact.rows_eq fun _ _ _ _ _ => rfl
  rw [←hf]
  simp only [Contact.rows,loop_eq,←sum_filter]
  have hh : (range (w/3+1)).filter (fun d => d≤k)=range (k+1) := by
    ext x
    rw [mem_filter,mem_range,mem_range];omega
  rw [hh]
  refine sum_congr rfl fun d _ => ?_
  exact (lines_eq (w-3*d) (fun b c => f b c d)).symm

theorem full_layers (a w m : ℕ) :
    cost a w w m = ∑ d ∈ range (w/3+1),layerCost a w w m d := by
  let f := fun b c d => ∑ i ∈ range (a+1-(b+c+d)),Tickets.fee w w m i b c d
  have hf : Contact.rows w w f = cost a w w m := Contact.rows_eq fun _ _ _ _ _ => rfl
  rw [←hf]
  simp only [Contact.rows,loop_eq]
  refine sum_congr rfl fun d hd => ?_
  rw [mem_range] at hd
  rw [ite_eq_left (by omega)]
  exact (lines_eq (w-3*d) (fun b c => f b c d)).symm

theorem layer_step (ha : 2*w ≤ a) (hm : 4*w ≤ 3*m) (ht : 3*w ≤ 2*m+k)
    (hw : 3*k+n+3=w) (hd : d≤k) :
    (layerCost a w k m d:ℤ) = layerCost a w w m d +
      (origin m (k-d) * count n - slope n - tails n (k-d) (arg w m a k)) := by
  have he : W (k-d) n = w-3*d := by unfold W; omega
  have hp : layerCost a w k m d = layerCost a w w m d +
      (∑ p ∈ lines (W (k-d) n),∑ j ∈ range (w+1),ink p (k-d) m a d j) +
      (∑ p ∈ lines (W (k-d) n),extra (cut p.1 p.2.1 p.2.2 (k-d)) (k-d) w) := by
    unfold layerCost
    rw [he,←sum_add_distrib,←sum_add_distrib]
    refine sum_congr rfl ?_
    rintro ⟨b,c,s⟩ h
    rw [lines_mem] at h
    exact row (by omega : b+2*c+3*d+s=w) ha hm ht hd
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

end Aster71.Trim
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
set_option maxRecDepth 12000
namespace Aster71.Trim
open Finset Biv Contact
open scoped Classical
variable {a b c d e i j k l m n r s t u w x y z : ℕ}

theorem rest_layer (hw : 3*k+n+3=w) (ha : k<a) (hd : d≤n/3) (m : ℕ) :
    layerCost a w w m (k+1+d) = layerCost (a-k-1) n n m d := by
  unfold layerCost
  rw [show w-3*(k+1+d)=n-3*d by omega]
  refine sum_congr rfl ?_
  rintro ⟨b,c,s⟩ h
  rw [lines_mem] at h
  dsimp only
  rw [show a+1-(b+c+(k+1+d))=a-k-1+1-(b+c+d) by omega]
  refine sum_congr rfl fun i _ => ?_
  rw [Tickets.fee,Tickets.fee,Tickets.unbounded (show b+2*c+3*(k+1+d)≤w by omega),
    Tickets.unbounded (show b+2*c+3*d≤n by omega)]
  unfold Koala73.Pivot7101.gap
  rw [show w-(b+2*c+3*(k+1+d))=n-(b+2*c+3*d) by omega]

theorem full_split (hw : 3*k+n+3=w) (ha : k<a) (m : ℕ) :
    cost a w w m = (∑ d ∈ range (k+1),layerCost a w w m d) + cost (a-k-1) n n m := by
  rw [full_layers,full_layers,show w/3+1=(k+1)+(n/3+1) by omega,sum_range_add]
  exact congrArg (_ + ·) (sum_congr rfl fun d h => rest_layer hw ha
    (Nat.le_of_lt_succ (mem_range.mp h)) m)

def triangle (n : ℕ) : Finset Line :=
  let a := range (n+1)
  (a ×ˢ a ×ˢ a).filter fun p => 3*p.1+2*p.2.1+2*p.2.2≤n

theorem triangle_mem : (r,y,z) ∈ triangle n ↔ 3*r+2*y+2*z≤n := by
  simp only [triangle,mem_filter,mem_product,mem_range]
  omega

theorem cells_eq (w : ℕ) (f : Cell → ℤ) :
    ∑ p ∈ cells w,f p =
    ∑ p ∈ triangle w,f (p.1,p.2.1,p.2.2,w-(3*p.1+2*p.2.1+2*p.2.2)) := by
  refine sum_nbij' (fun x => (x.1,x.2.1,x.2.2.1))
    (fun x => (x.1,x.2.1,x.2.2,w-(3*x.1+2*x.2.1+2*x.2.2))) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨r,y,z,u⟩ h
    rw [cells_mem] at h
    simp only [triangle_mem]; omega
  · rintro ⟨r,y,z⟩ h
    rw [triangle_mem] at h
    simp only [cells_mem]; omega
  · rintro ⟨r,y,z,u⟩ h
    rw [cells_mem] at h
    simp only [Prod.mk.injEq,true_and]; omega
  · rintro ⟨r,y,z⟩ _; rfl
  · rintro ⟨r,y,z,u⟩ h
    rw [cells_mem] at h
    simp only [show w-(3*r+2*y+2*z)=u by omega]

theorem tails_eq (n k x : ℕ) :
    ∑ e ∈ range (k+1),tails n e x = (correction n k x:ℤ) := by
  rw [correction,Nat.cast_sum]
  refine sum_congr rfl fun e _ => ?_
  rw [tails,pos,sum_filter,←sum_add_distrib,cells_eq]
  simp only [triangle,sum_filter,sum_product,Nat.cast_sum]
  refine sum_congr rfl fun r _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
  simp only [tailA,tailB]
  split_ifs <;> omega

theorem origin_sum (m k : ℕ) :
    (∑ e ∈ range (k+1),origin m e) = (k+1:ℤ)*((m:ℤ)-(k+1)) := by
  induction k with
  | zero => simp [origin]
  | succ k ih =>
    rw [sum_range_succ,ih,origin]
    push_cast
    ring

theorem gains (m k n x : ℕ) :
    (∑ d ∈ range (k+1), (origin m (k-d)*count n-slope n-tails n (k-d) x)) =
    (k+1:ℤ)*(((m:ℤ)-(k+1))*count n-slope n)-correction n k x := by
  have hh := sum_range_reflect (fun e => origin m e*count n-slope n-tails n e x) (k+1)
  simp only [Nat.add_sub_cancel] at hh
  rw [hh,sum_sub_distrib,sum_sub_distrib,←sum_mul,origin_sum,sum_const,nsmul_eq_mul,
      card_range,tails_eq]
  push_cast
  ring

noncomputable def middle (a w k m n : ℕ) : ℤ :=
  (cost a w w m:ℤ)-cost (a-k-1) n n m+(k+1:ℤ)*(((m:ℤ)-(k+1))*count n-slope n)

theorem cost_formula (ha : 2*w ≤ a) (hm : 4*w ≤ 3*m) (ht : 3*w ≤ 2*m+k)
    (hw : 3*k+n+3=w) :
    (cost a w k m:ℤ) = middle a w k m n - correction n k (arg w m a k) := by
  rw [sum_layers (by omega : k≤w/3),Nat.cast_sum]
  have hh (d : ℕ) (hd : d ∈ range (k+1)) := layer_step ha hm ht hw
    (Nat.le_of_lt_succ (mem_range.mp hd))
  rw [sum_congr rfl hh,sum_add_distrib,gains,middle,full_split hw (by omega : k<a),
    Nat.cast_add,Nat.cast_sum]
  ring

end Aster71.Trim
end
