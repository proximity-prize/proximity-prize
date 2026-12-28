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

set_option linter.all false
set_option Elab.async false
set_option autoImplicit false

section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
set_option maxRecDepth 12000
namespace Aster71.Trim
open Finset Biv Contact
open scoped Classical
variable {a b c d e i j k l m n r s t u w x y z : ℕ}

theorem count_eq (w : ℕ) : count w = momentN 0 w := by
  rw [←moment_eq (by decide)]
  simp [count]

theorem total_deg (w : ℕ) :
    (∑ x ∈ sheets w,(prefixDegree x:ℤ)) = momentN 1 w := by
  rw [←moment_eq (by decide)]
  simp only [pow_one,Nat.cast_sum]

theorem slope_eq (w : ℕ) :
    slope w = (w:ℤ)*count w - momentN 1 w := by
  have hh : (∑ x ∈ sheets w,(x.1:ℤ)) = ∑ x ∈ sheets w,(x.2.2.2:ℤ) := by
    let sw : Cell → Cell := fun (b,c,d,s) => (s,c,d,b)
    have h : ∀ x ∈ sheets w, sw x ∈ sheets w := by
      rintro ⟨b,c,d,s⟩ hx
      rw [sheet_mem] at hx
      rw [show sw (b,c,d,s)=(s,c,d,b) by rfl,sheet_mem]
      omega
    refine sum_nbij' sw sw h h ?_ ?_ ?_ <;> rintro ⟨b,c,d,s⟩ _ <;> rfl
  have hm : (w:ℤ)*count w = ∑ _ ∈ sheets w,(w:ℤ) := by
    rw [sum_const,nsmul_eq_mul,mul_comm]; rfl
  rw [eq_sub_iff_add_eq,←total_deg,hm,slope]
  have hz := sub_eq_zero.mpr hh
  rw [←sum_sub_distrib] at hz
  conv_rhs => rw [←add_zero (∑ _ ∈ sheets w,(w:ℤ)),←hz]
  rw [←sum_add_distrib,←sum_add_distrib]
  refine sum_congr rfl ?_
  rintro ⟨b,c,d,s⟩ hx
  rw [sheet_mem] at hx
  simp only [degMark,prefixDegree]
  omega

theorem r_eq (w : ℕ) :
    (∑ x ∈ cells w,(x.1:ℤ)) + ∑ x ∈ pos w,(x.1:ℤ) =
      slope w - momentN 1 w := by
  have hm : M 3*G 2*G 2*G 1*(1+R 1) = G 1*G 2*M 3*G 1 := by
    rw [oneTwo]; ring
  have h0 : R 0 = 1 := rune_zero
  have hc (a : ℕ) : pick w 0 (M 3 * G 2 * G 2 * G 1 * R a) =
      ∑ x ∈ face w a 3 2 2 1, (x.1:ℤ) := by
    simpa only [seq_one,seq_nat (by decide : 0<3),natZ,unitZ,mul_one,R] using
      marks (by decide : 0<3) (by decide : 0<2) (by decide : 0<2) (by decide : 0<1)
        w a natZ unitZ unitZ unitZ
  have hd : pick w 0 (G 1*G 2*M 3*G 1*R 0) = ∑ x ∈ sheets w,(x.2.2.1:ℤ) := by
    simpa only [seq_one,seq_nat (by decide : 0<3),natZ,unitZ,one_mul,mul_one,R,sheets] using
      marks (by decide : 0<1) (by decide : 0<2) (by decide : 0<3) (by decide : 0<1)
        w 0 unitZ unitZ natZ unitZ
  have h := congrArg (pick w 0) hm
  have ht := hc 0
  rw [h0,mul_one] at ht hd
  rw [mul_add,mul_one,map_add,ht,hc,hd] at h
  have hx := mapT w 1 0 (fun x => (x.1:ℤ))
  rw [pos_iff] at hx
  rw [hx] at h
  refine h.trans ?_
  rw [slope,←total_deg,←sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  simp only [prefixDegree,degMark]
  omega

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

def skew (x : Cell) : ℤ := (x.2.2.1:ℤ)-x.2.1
def flipYZ : Cell → Cell := fun (r,y,z,u) => (r,z,y,u)

theorem skew_sum {S : Finset Cell} (h : ∀ x ∈ S, flipYZ x ∈ S) :
    ∑ x ∈ S,skew x = 0 := by
  have hh : (∑ x ∈ S,(x.2.2.1:ℤ)) = ∑ x ∈ S,(x.2.1:ℤ) := by
    refine sum_nbij' flipYZ flipYZ h h ?_ ?_ ?_ <;> rintro ⟨r,y,z,u⟩ _ <;> rfl
  unfold skew
  rw [sum_sub_distrib,hh,sub_self]

theorem flip_cell (n : ℕ) : ∀ x ∈ cells n,flipYZ x ∈ cells n := by
  rintro ⟨r,y,z,u⟩ hx
  rw [cells_mem] at hx
  rw [flipYZ,cells_mem]
  omega

theorem flip_pos (n : ℕ) : ∀ x ∈ pos n,flipYZ x ∈ pos n := by
  rintro ⟨r,y,z,u⟩ hx
  rw [pos,mem_filter] at hx ⊢
  exact ⟨flip_cell n _ hx.1,hx.2⟩

theorem tails_high (hh : 2*e+2*n≤x) :
    tails n e x = ((x:ℤ)-2*e-n)*count n - (slope n - momentN 1 n) := by
  let L := (x:ℤ)-2*e-n
  have ha : (∑ p ∈ cells n,tailA x e p) =
      L*(∑ _ ∈ cells n,(1:ℤ)) - ∑ p ∈ cells n,(p.1:ℤ) +
      (∑ p ∈ cells n,skew p) + ∑ p ∈ cells n,bias p := by
    rw [mul_sum,←sum_sub_distrib,←sum_add_distrib,←sum_add_distrib]
    refine sum_congr rfl ?_
    rintro ⟨r,y,z,u⟩ hp
    rw [cells_mem] at hp
    simp only [mul_one,L,tailA,skew,bias]
    omega
  have hb : (∑ p ∈ pos n,tailB x e p) =
      L*(∑ _ ∈ pos n,(1:ℤ)) - ∑ p ∈ pos n,(p.1:ℤ) +
      (∑ p ∈ pos n,skew p) - ∑ p ∈ pos n,bias p := by
    rw [mul_sum,←sum_sub_distrib,←sum_add_distrib,←sum_sub_distrib]
    refine sum_congr rfl ?_
    rintro ⟨r,y,z,u⟩ hp
    rw [pos,mem_filter,cells_mem] at hp
    simp only [mul_one,L,tailB,skew,bias]
    omega
  rw [tails,ha,hb,bias_shift,skew_sum (flip_cell _),skew_sum (flip_pos _),←r_eq,←count_sum]
  unfold L
  ring

theorem correction_high (hh : 2*k+2*n≤x) :
    (correction n k x:ℤ) =
      (k+1:ℤ)*(((x:ℤ)-k-n)*count n - (slope n - momentN 1 n)) := by
  rw [←tails_eq]
  have he (e : ℕ) (he : e ∈ range (k+1)) :
      tails n e x = origin (x+1) e*count n-((n:ℤ)*count n+slope n-momentN 1 n) := by
    rw [tails_high (by rw [mem_range] at he;omega),origin]
    push_cast
    ring
  rw [sum_congr rfl he,sum_sub_distrib,←sum_mul,origin_sum,sum_const,card_range,nsmul_eq_mul]
  push_cast
  ring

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

noncomputable def add3 (k : ℕ) (p : Shape) : Shape := p + Finsupp.single 3 k
noncomputable def sub3 (k : ℕ) (p : Shape) : Shape := p - Finsupp.single 3 k

theorem slot3 (p : Shape) (k : ℕ) : add3 k p 3 = p 3 + k := by
  simp [add3]

theorem add3_degree (p : Shape) (k : ℕ) : (add3 k p).degree = p.degree + k := by
  simp [add3,Finsupp.degree_single]

theorem add3_order (p : Shape) (k : ℕ) : ord (add3 k p) = ord p + 3*k := by
  rw [ord_eq,ord_eq,slot3]
  simp only [add3,Finsupp.add_apply,Finsupp.single_apply]
  norm_num
  omega

theorem sub3_add3 (p : Shape) (k : ℕ) : sub3 k (add3 k p) = p := by
  exact add_tsub_cancel_right _ _

theorem add3_sub3 (p : Shape) (h : k ≤ p 3) : add3 k (sub3 k p) = p := by
  apply tsub_add_cancel_of_le
  intro j
  by_cases hj : j=3
  · subst j
    simpa using h
  · simp [Ne.symm hj]

theorem entries_split (hw : 3*k+n+3=w) (ha : k<a) {M : Type} [AddCommMonoid M]
    (f : Shape → M) :
    ∑ p ∈ Contact.entries a w w,f p = ∑ p ∈ Contact.entries a w k,f p +
      ∑ p ∈ Contact.entries (a-k-1) n n,f (add3 (k+1) p) := by
  have he : (Contact.entries a w w).filter (fun p => p 3 ≤ k) = Contact.entries a w k := by
    ext p
    simp only [mem_filter,entry]
    omega
  rw [←sum_filter_add_sum_filter_not (Contact.entries a w w) (fun p => p 3 ≤ k),he]
  congr 1
  symm
  have hd (p : Shape) (hp : p ∈ (Contact.entries a w w).filter fun p => ¬ p 3 ≤ k) :
      add3 (k+1) (sub3 (k+1) p)=p := add3_sub3 p (by have := (mem_filter.mp hp).2;omega)
  refine sum_nbij' (add3 (k+1)) (sub3 (k+1)) ?_ ?_ (fun _ _ => sub3_add3 ..) hd ?_
  · intro p hp
    simp only [mem_filter,entry,slot3,add3_degree,add3_order] at hp ⊢
    omega
  · intro p hp
    have h := hd p hp
    have ho := add3_order (sub3 (k+1) p) (k+1)
    have he := add3_degree (sub3 (k+1) p) (k+1)
    rw [h] at ho he
    rw [entry]
    rw [mem_filter,entry] at hp
    have hv := ord_eq (sub3 (k+1) p)
    omega
  · intro p _
    rfl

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

theorem size_int (ha : w≤a) :
    (sizeBox a w:ℤ) = ((a:ℤ)+1)*count w - momentN 1 w := by
  have hh : sizeBox a w+momentN 1 w=(a+1)*count w := by
    rw [size_sheet,←moment_eq (by decide)]
    have he : (a+1)*count w = ∑ _ ∈ sheets w,(a+1) := by
      rw [sum_const,smul_eq_mul,mul_comm]; rfl
    rw [he,←sum_add_distrib]
    refine sum_congr rfl fun p hp => ?_
    have := (prefix_le hp).trans ha
    rw [pow_one]
    omega
  rw [eq_sub_iff_add_eq]
  exact_mod_cast hh

theorem cost_high (ha : 2*w≤a) (hw : 3*k+n+3=w) (hm : m=a+2*w) :
    (cost a w k m:ℤ) = (cost a w w m:ℤ)-cost (a-k-1) n n m +
      (k+1:ℤ)*sizeBox (a-k-1) n := by
  have he : (arg w m a k:ℤ)-k-n = (m:ℤ)-a-1 := by
    unfold arg;omega
  rw [cost_formula ha (by omega) (by omega) hw,middle,
    correction_high (by unfold arg;omega),he,size_int (by omega : n≤a-k-1)]
  rw [show ((a-k-1:ℕ):ℤ)=(a:ℤ)-k-1 by omega]
  ring

theorem columns_high (ha : 2*w≤a) (hw : 3*k+n+3=w) (hd : d*a≤m) :
    (columns a w k d m:ℤ) = (columns a w w d m:ℤ) - columns (a-k-1) n n d m +
      d*(k+1:ℤ)*sizeBox (a-k-1) n := by
  have ht : columns a w w d m + d*(k+1)*sizeBox (a-k-1) n =
      columns a w k d m + columns (a-k-1) n n d m := by
    have hs : d*(k+1)*sizeBox (a-k-1) n =
        ∑ _ ∈ Contact.entries (a-k-1) n n,d*(k+1) := by
      rw [sum_const,smul_eq_mul,mul_comm];rfl
    unfold columns
    rw [entries_split hw (by omega),hs,add_assoc,←sum_add_distrib]
    congr 1
    refine sum_congr rfl fun p hp => ?_
    have hb := (entry.mp hp).1
    have hc := (Nat.mul_le_mul_left d (show p.degree + (k+1)≤a by omega)).trans hd
    rw [add3_degree,Nat.mul_add]
    rw [Nat.mul_add] at hc
    omega
  have ht' := congrArg (Nat.cast : ℕ → ℤ) ht
  push_cast at ht'
  omega

theorem balance (ha : 2*w≤a) (hw : 3*k+n+3=w) (hm : m=a+2*w)
    (hf : costFast a w m = m*massFast a w-1*degFast a w)
    (ht : costFast (a-k-1) n m = m*massFast (a-k-1) n-1*degFast (a-k-1) n) :
    cost a w k m ≤ columns a w k 1 m := by
  apply Int.ofNat_le.mp
  rw [cost_high ha hw hm,columns_high ha hw (by omega),
    cost_fast (by omega : w≤a),cost_fast (by omega : n≤a-k-1),hf,ht,
    linear_fast (by omega : w≤a) (by omega),linear_fast (by omega : n≤a-k-1) (by omega)]
  simp only [Nat.cast_one,one_mul]
  exact le_rfl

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


def price (a w k m : ℕ) : ℤ :=
  let K := k+1
  let n := w-3*K
  (costFast a w m:ℤ) - costFast (a-K) n m +
    K*(((m:ℤ)-K)*momentN 0 n-((n:ℤ)*momentN 0 n-momentN 1 n))

noncomputable def errorFix (a w k m : ℕ) := correction (w-3*(k+1)) k (arg w m a k)

theorem price_eq (ha : 2*w≤a) (hw : 3*(k+1)≤w) (hm : 4*w≤3*m) (ht : 3*w≤2*m+k) :
    (cost a w k m:ℤ) = price a w k m - errorFix a w k m := by
  rw [cost_formula ha hm ht (n:=w-3*(k+1)) (by omega),middle,price,errorFix,
    cost_fast (by omega : w≤a),cost_fast (by omega : w-3*(k+1)≤a-k-1),slope_eq,count_eq]
  simp only [Nat.sub_sub,Nat.cast_add,Nat.cast_one]

def charge (a w k m : ℕ) := error (arg w m a k)

theorem bracket (ha : 2*w≤a) (hw : 3*(k+1)≤w) (hm : 4*w≤3*m) (ht : 3*w≤2*m+k) :
    price a w k m - charge a w k m ≤ (cost a w k m:ℤ) ∧
    (cost a w k m:ℤ) ≤ price a w k m := by
  rw [price_eq ha hw hm ht,charge,errorFix]
  have := correction_le (w-3*(k+1)) k (arg w m a k)
  omega

def pass (a w k m : ℕ) : Bool := decide (2*w≤a ∧ 3*(k+1)≤w ∧ 4*w≤3*m ∧ 3*w≤2*m+k)

def testFee (a w k b m e δ j : ℕ) : Bool :=
  let v := m-e*j
  let z := m-(e+1)*j
  pass a w k v && pass (a-b) (w-6) (k-2) z &&
    decide (price a w k v + charge (a-b) (w-6) (k-2) z ≤
      (δ:ℤ) + price (a-b) (w-6) (k-2) z)

theorem checked_price (h : pass a w k m = true) :
    price a w k m - charge a w k m ≤ (cost a w k m:ℤ) ∧
    (cost a w k m:ℤ) ≤ price a w k m := by
  rw [pass,decide_eq_true_eq] at h
  exact bracket h.1 h.2.1 h.2.2.1 h.2.2.2

theorem checked_fee {δ : ℕ} (h : testFee a w k b m e δ j = true) :
    cost a w k (m-e*j) ≤ δ + cost (a-b) (w-6) (k-2) (m-(e+1)*j) := by
  simp only [testFee,Bool.and_eq_true,decide_eq_true_eq] at h
  have := (checked_price h.1.1).2
  have := (checked_price h.1.2).1
  omega

end Aster71.Trim
end
