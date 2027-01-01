import ProximityPrize.SubmissionLower.Arc021
set_option linter.all false

set_option Elab.async false

set_option autoImplicit false
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Contact.UpperCut
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Koala73.Geometry.Halyard71
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d h i j l m n p q r t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
/-- Above degree t, keep only terms with at most q factors in the last three coordinates. -/
def supportSet(a w t q:ℕ):=(entries a w w).filter fun x=>
 x.degree≤t∨x 1+x 2+x 3≤q
def skipped(a w t q:ℕ):=entries a w w \ supportSet a w t q
theorem skipped_iff:x∈skipped a w t q↔
  x.degree≤a∧ord x≤w∧t<x.degree∧q<x 1+x 2+x 3:=by
 simp only[skipped,mem_sdiff,supportSet,mem_filter,entry,ord_eq]
 omega
/-- Compress the unused index into the third coordinate, keeping the remainder separately.
The weight of the new vector is strictly below the drop in the cap. -/
def pack(w:ℕ)(x:Shape):ℕ×Shape:=
 let s:=w-ord x
 (s%3,vec (x.degree-(x 2+x 3+s/3)) (x 2) (x 3) (s/3))
theorem pack_degree(hx:x∈skipped a w t q)(hw:w≤t):
  (pack w x).2.degree=x.degree:=by
 obtain⟨_,_,ht,_⟩:=skipped_iff.mp hx
 have hs:x 2+x 3+(w-ord x)/3≤x.degree:=by rw[deg_eq,ord_eq] at *;omega
 rw[deg_eq]
 change x.degree-(x 2+x 3+(w-ord x)/3)+x 2+x 3+(w-ord x)/3=x.degree
 omega
theorem pack_injective(hw:w≤t):
  Set.InjOn (pack w) ↑(skipped a w t q):=by
 intro x hx y hy he
 have hd:x.degree=y.degree:=(pack_degree hx hw).symm.trans
  ((congrArg (fun p:ℕ×Shape=>p.2.degree) he).trans (pack_degree hy hw))
 have h₀:(w-ord x)%3=(w-ord y)%3:=congrArg Prod.fst he
 have h₁:x 2=y 2:=congrArg (fun p:ℕ×Shape=>p.2 1) he
 have h₂:x 3=y 3:=congrArg (fun p:ℕ×Shape=>p.2 2) he
 have h₃:(w-ord x)/3=(w-ord y)/3:=congrArg (fun p:ℕ×Shape=>p.2 3) he
 have h₄:=(skipped_iff.mp hx).2.1
 have h₅:=(skipped_iff.mp hy).2.1
 simp only[deg_eq,ord_eq] at h₀ h₃ h₄ h₅ hd
 ext j
 fin_cases j
 · change x 0=y 0
   omega
 · change x 1=y 1
   omega
 · exact h₁
 · exact h₂
theorem pack_subset(hw:w≤t)(hv:q+v+1=w):
  (skipped a w t q).image (pack w)⊆range 3 ×ˢ (entries a v v \ entries t v v):=by
 intro z hz
 obtain⟨x,hx,rfl⟩:=mem_image.mp hz
 rw[mem_product,mem_range,mem_sdiff,entry,entry,pack_degree hx hw,ord_eq]
 obtain⟨ha,ho,ht,hq⟩:=skipped_iff.mp hx
 change (w-ord x)%3<3∧(x.degree≤a∧x 2+2*x 3+3*((w-ord x)/3)≤v ∧
  (w-ord x)/3≤v)∧ ¬(x.degree≤t∧_)
 rw[ord_eq] at *
 omega
theorem lost_bound(hw:w≤t)(ht:t≤a)(hv:q+v+1=w)(d n:ℕ):
  (∑x∈skipped a w t q,(n-d*x.degree))+3*columns t v v d n ≤
   3*columns a v v d n:=by
 let fee:ℕ×Shape→ℕ:=fun z=>n-d*z.2.degree
 have h:=sum_le_sum_of_subset_of_nonneg (f:=fee)
  (pack_subset (a:=a) hw hv) (fun _ _ _=>Nat.zero_le _)
 rw[sum_image (pack_injective hw),sum_product] at h
 have he:(∑x∈skipped a w t q,fee (pack w x)) =
   ∑x∈skipped a w t q,(n-d*x.degree):=
  sum_congr rfl fun x hx=>by simp only[fee,pack_degree hx hw]
 rw[he] at h
 simp only[fee,sum_const,card_range,smul_eq_mul] at h
 refine(Nat.add_le_add_right h _).trans_eq ?_
 have hi:entries t v v⊆entries a v v:=fun x hx=>
  entry.mpr ⟨(entry.mp hx).1.trans ht,(entry.mp hx).2⟩
 rw[columns,columns,←Nat.mul_add,sum_sdiff hi]
end Aster71.Contact.UpperCut
end
end
section
-- MidSum
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Contact.MidCut
open Finset
open scoped Classical
variable{i j m n r s t y:ℕ}
/-- The integral and its upper endpoint differ by at most one initial height. -/
theorem wedge_sum(h:r≤4*n):
  (r:ℤ)^2≤8 * ∑s∈range n,((r-4*s:ℕ):ℤ) ∧
  8 * ∑s∈range n,((r-4*s:ℕ):ℤ)≤(r:ℤ)^2+8*r:=by
 induction n generalizing r with
 | zero=>
  have:r=0:=by omega
  simp[this]
 | succ n ih=>
  rw[sum_range_succ']
  have hp (s:ℕ):r-4*(s+1)=r-4-4*s:=by omega
  simp only[hp,mul_zero,tsub_zero]
  obtain⟨h₁,h₂⟩:=ih (r:=r-4) (by omega)
  by_cases hr:4≤r
  · rw[Nat.cast_sub hr] at h₁ h₂
    push_cast at h₁ h₂
    constructor<;>linarith
  have hz:r-4=0:=by omega
  simp only[hz,zero_tsub,Nat.cast_zero,sum_const_zero,zero_add]
  interval_cases r<;>norm_num
def release(r j s:ℕ):=r-j-4*s
def reserve(y r j s:ℕ):=if y≤ s+j then r-y-4*(s+j-y) else 0
theorem reserve_sum(hy:y≤23600)(hj:j<y):
  (∑s∈range (30000-j),(reserve y r j s:ℤ)) =
   ∑s∈range ((30000-j)-(y-j)),((r-y-4*s:ℕ):ℤ):=by
 conv_lhs=>rw[show(30000-j)=y-j+((30000-j)-(y-j)) by omega,sum_range_add]
 rw[sum_eq_zero (f:=fun s=>(reserve y r j s:ℤ)) (s:=range (y-j)) ?_,zero_add]
 · refine sum_congr rfl fun s hs=> ?_
   rw[reserve,ite_eq_left (by omega),show y-j+s+j-y=s by omega]
 intro s hs
 rw[mem_range] at hs
 rw[reserve,ite_eq_right (by omega),Nat.cast_zero]
/-- A lower bound for one row, with parity rounded in opposite directions. -/
def income(y r j:ℤ):=j*(r-j)^2-(j+2)*((r-y)^2+8*(r-y))
theorem row_lower(hy:y≤23600)(hr:26030≤r)(hr':r≤44000)(hj:j<y):
  income y r j≤16 * ∑_d∈range (j/2+1), ∑s∈range (30000-j),
   ((release r j s:ℤ)-(reserve y r j s:ℤ)):=by
 rw[sum_const,card_range,nsmul_eq_mul,sum_sub_distrib,reserve_sum hy hj]
 obtain⟨h₁,_⟩:=wedge_sum (r:=r-j) (n:=(30000-j)) (by omega)
 obtain⟨_,h₂⟩:=wedge_sum (r:=r-y) (n:=(30000-j)-(y-j)) (by omega)
 unfold income release
 have hh:(j:ℤ)≤2*((j/2+1:ℕ):ℤ):=by omega
 have hv:2*((j/2+1:ℕ):ℤ)≤(j:ℤ)+2:=by omega
 have h₃:=mul_le_mul_of_nonneg_left h₁ (show(0:ℤ)≤2*((j/2+1:ℕ):ℤ) by omega)
 have h₄:=mul_le_mul_of_nonneg_left h₂ (show(0:ℤ)≤2*((j/2+1:ℕ):ℤ) by omega)
 have h₅:=mul_le_mul_of_nonneg_right hh (sq_nonneg ((r:ℤ)-j))
 have h₆:=mul_le_mul_of_nonneg_right hv
  (show 0≤((r:ℤ)-y)^2+8*((r:ℤ)-y) by
   have:(0:ℤ)≤(r:ℤ)-y:=by omega
   positivity)
 rw[Nat.cast_sub (show j≤r by omega)] at h₃
 rw[Nat.cast_sub (show y≤r by omega)] at h₄
 linarith only[h₃,h₄,h₅,h₆]
/-- Summing the cubic in the pair weight and then the quadratic in height. -/
def prefixIncome(y r l:ℤ):=
 6*l*(l-1)*r^2-4*r*l*(l-1)*(2*l-1)+3*l^2*(l-1)^2-
  (6*l*(l-1)+24*l)*((r-y)^2+8*(r-y))
theorem row_sum(y r:ℤ)(l:ℕ):
  12*(∑j∈range l,income y r j)=prefixIncome y r l:=by
 induction l with
 | zero=>simp[prefixIncome]
 | succ l ih=>
  rw[sum_range_succ,mul_add,ih,Nat.cast_succ]
  unfold prefixIncome income
  ring
def allIncome(y r n:ℤ):ℤ:=
 let f:=fun i=>prefixIncome y (r+i) y
 6*n*f 0+3*n*(n-1)*(f 1-f 0)+n*(n-1)*(n-2)*(f 2-2*f 1+f 0)
theorem total_sum(r y n:ℕ):
  72*(∑i∈range n, ∑j∈range y,income y ((r+i:ℕ):ℤ) j)=allIncome y r n:=by
 induction n with
 | zero=>simp[allIncome]
 | succ i ih=>
  rw[sum_range_succ,mul_add,ih,show(72:ℤ)=6*12 by norm_num,mul_assoc,row_sum]
  unfold allIncome prefixIncome
  push_cast
  ring
def notch(i:ℕ):=
 if i<1902 then 23528 else
 if i<3920 then 21537 else
 if i<6082 then 19413 else
 if i<8433 then 17119 else
 if i<11047 then 14593 else
 if i<14065 then 11721 else 8226
theorem notch_hi(i:ℕ):notch i≤23600:=by
 unfold notch
 split_ifs<;>decide
theorem notch_mono:Antitone notch:=by
 intro i j hij
 unfold notch
 split_ifs<;>omega
def gainRow(i:ℕ):= ∑j∈range (notch i),income (notch i) ((26030+i:ℕ):ℤ) j
theorem add_band(a n y:ℕ)(ok:∀i<n,notch (a+i)=y):
  72*(∑i∈range (a+n),gainRow i) =
   72*(∑i∈range a,gainRow i)+allIncome y (26030+a:ℕ) n:=by
 rw[sum_range_add,mul_add, ←total_sum]
 refine congrArg (_ + ·) (congrArg (72 * ·) (sum_congr rfl fun i hi=> ?_))
 rw[gainRow,ok i (mem_range.mp hi), ←Nat.add_assoc]
theorem credit:16*29405339901726933349≤ ∑i∈range 17857,gainRow i:=by
 have step0:=add_band 0 1902 23528 (by intro i h;unfold notch;split_ifs<;>omega)
 have step1:=add_band 1902 2018 21537 (by intro i h;unfold notch;split_ifs<;>omega)
 have step2:=add_band 3920 2162 19413 (by intro i h;unfold notch;split_ifs<;>omega)
 have step3:=add_band 6082 2351 17119 (by intro i h;unfold notch;split_ifs<;>omega)
 have step4:=add_band 8433 2614 14593 (by intro i h;unfold notch;split_ifs<;>omega)
 have step5:=add_band 11047 3018 11721 (by intro i h;unfold notch;split_ifs<;>omega)
 have step6:=add_band 14065 3792 8226 (by intro i h;unfold notch;split_ifs<;>omega)
 refine le_of_mul_le_mul_left ?_ (by decide:(0:ℤ)<72)
 rw[show 17857=14065+3792 by decide,step6,
   show 14065=11047+3018 by decide,step5,
   show 11047=8433+2614 by decide,step4,
   show 8433=6082+2351 by decide,step3,
   show 6082=3920+2162 by decide,step2,
   show 3920=1902+2018 by decide,step1,
   show 1902=0+1902 by decide,step0]
 rw[sum_range_zero]
 decide+kernel
theorem total_bound:
  (29405339901726933349:ℤ) ≤
   ∑i∈range 17857, ∑j∈range (notch i), ∑_d∈range (j/2+1), ∑s∈range (30000-j),
    ((release (26030+i) j s:ℤ)-(reserve (notch i) (26030+i) j s:ℤ)):=by
 have hh:=credit
 unfold gainRow at hh
 have h:=sum_le_sum (s:=range 17857) (fun i hi=>
  sum_le_sum (s:=range (notch i)) (fun j hj=>row_lower (r:=26030+i) (notch_hi i)
   (by omega) (by rw[mem_range] at hi;omega) (mem_range.mp hj)))
 simp only[←Finset.mul_sum] at h
 exact le_of_mul_le_mul_left (hh.trans h) (by decide:(0:ℤ)<16)
end Aster71.Contact.MidCut
end
end
section
-- MidCost
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
section MidCost
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Contact.MidCut
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Koala73.Geometry.Halyard71
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {a b c d h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
@[irreducible] def allBox := entries 144500 63000 63000
def headroom (n g : ℕ) := n ≤ 126643 ∨ g ≤ 63000-notch (144500-n)
@[irreducible] def kept := allBox.filter fun x => headroom x.degree (x 1+x 2+x 3)
def old (x : Shape) := loss 63000 63000 107530 x
def newFee (x : Shape) :=
  if x.degree ≤ 126643 then old x else
  max (old x) (107530-(x 0+3*(63000-notch (144500-x.degree)-(x 1+x 2+x 3))))
def paid (x : Shape) := if x ∈ kept then newFee x else 0
def diff (x : Shape) : ℤ := (old x:ℤ)-(paid x:ℤ)
theorem full_cost (x : Shape) : 107530-(x 0+3*(63000-ord x)) ≤ old x := by
  rw [ord_eq,old,loss,Tickets.fee,Tickets.saved,Tickets.gain,Tickets.limit]
  exact Nat.sub_le_sub_left (Nat.add_le_add_left
    (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_left _ _)))) _) _
abbrev Tag := Σ _i : ℕ, Σ _j : ℕ, ℕ × ℕ
@[irreducible] def gridSet : Finset Tag :=
  (range 17857).sigma fun i => (range (notch i)).sigma fun j =>
    range (j/2+1) ×ˢ range (30000-j)
def point (i j d s : ℕ) : Shape :=
  vec (81500-i+s+j) (63000-s-2*j+d) (j-2*d) d
def toPoint (z : Tag) := point z.1 z.2.1 z.2.2.1 z.2.2.2
def fromPoint (x : Shape) : Tag :=
  ⟨144500-x.degree,x 2+2*x 3,x 3,63000-ord x⟩
theorem box_iff : ⟨i,j,d,s⟩ ∈ gridSet ↔
    i < 17857 ∧ j < (notch i) ∧ d < j/2+1 ∧ s < (30000-j) := by
  unfold gridSet
  simp only [mem_sigma,mem_product,mem_range]
theorem point_props (hi : i < 17857) (hj : j < (notch i)) (hd : d < j/2+1)
    (hs : s < (30000-j)) :
    (point i j d s).degree = 144500-i ∧ ord (point i j d s)=63000-s ∧
    point i j d s 1+point i j d s 2+point i j d s 3=63000-s-j := by
  have hn := notch_hi i
  rw [deg_eq,ord_eq]
  change 81500-i+s+j+(63000-s-2*j+d)+(j-2*d)+d=144500-i ∧
    63000-s-2*j+d+2*(j-2*d)+3*d=63000-s ∧
    63000-s-2*j+d+(j-2*d)+d=63000-s-j
  omega
theorem grid_inverse {z : Tag} (hz : z ∈ gridSet) : fromPoint (toPoint z) = z := by
  rcases z with ⟨i,j,d,s⟩
  obtain ⟨hi,hj,hd,hs⟩ := box_iff.mp hz
  obtain ⟨ha,hw,_⟩ := point_props hi hj hd hs
  change fromPoint (point i j d s) = _
  have hn := notch_hi i
  rw [fromPoint,ha,hw]
  change (⟨144500-(144500-i),j-2*d+2*d,d,63000-(63000-s)⟩ : Tag) = _
  rw [show 144500-(144500-i)=i by omega,show j-2*d+2*d=j by omega,
    show 63000-(63000-s)=s by omega]
theorem mapped : gridSet.image toPoint ⊆ allBox := by
  intro x hx
  obtain ⟨⟨i,j,d,s⟩,hz,rfl⟩ := mem_image.mp hx
  obtain ⟨hi,hj,hd,hs⟩ := box_iff.mp hz
  obtain ⟨ha,hw,_⟩ := point_props hi hj hd hs
  rw [allBox]
  refine entry.mpr ⟨ha.trans_le (Nat.sub_le ..),hw.trans_le (Nat.sub_le ..),?_⟩
  have hn := notch_hi i
  change d ≤ 63000
  omega
theorem covered (hx : x ∈ allBox) (ht : 126643 < x.degree)
    (hj : x 2+2*x 3 < notch (144500-x.degree)) (hs : 63000-ord x < 30000-(x 2+2*x 3)) :
    x ∈ gridSet.image toPoint := by
  have hn := notch_hi (144500-x.degree)
  rw [allBox] at hx
  obtain ⟨ha,hw,_⟩ := entry.mp hx
  refine mem_image.mpr ⟨fromPoint x,box_iff.mpr (by omega),?_⟩
  simp only [fromPoint,toPoint,point]
  rw [deg_eq,ord_eq]
  rw [deg_eq] at ht ha
  rw [ord_eq] at hs hw
  have he : vec (x 0) (x 1) (x 2) (x 3) = x := by
    ext j
    fin_cases j <;> rfl
  refine Eq.trans ?_ he
  congr 1 <;> omega
theorem off_grid (hx : x ∈ allBox) (hz : x ∉ gridSet.image toPoint) :
    0 ≤ diff x := by
  have ho := full_cost x
  have hw := (entry.mp (show x ∈ entries 144500 63000 63000 by rwa [allBox] at hx)).2.1
  rw [diff,paid]
  split
  · rename_i hk
    rw [kept] at hk
    obtain ⟨_,hg⟩ := mem_filter.mp hk
    rw [newFee]
    split
    · omega
    rename_i ht
    have h := fun h₁ h₂ => hz (covered hx (by omega) h₁ h₂)
    have hn := notch_hi (144500-x.degree)
    unfold headroom at hg
    have he := deg_eq x
    simp only [ord_eq] at h ho hw
    by_cases hj : x 2+2*x 3 < notch (144500-x.degree)
    · have hs : 30000-(x 2+2*x 3) ≤ 63000-(x 1+2*x 2+3*x 3) := le_of_not_gt (h hj)
      omega
    omega
  omega
theorem on_grid (hi : i < 17857) (hj : j < (notch i)) (hd : d < j/2+1)
    (hs : s < (30000-j)) :
    (release (26030+i) j s:ℤ)-(reserve (notch i) (26030+i) j s:ℤ) ≤ diff (point i j d s) := by
  obtain ⟨ha,hw,hg⟩ := point_props hi hj hd hs
  have ho := full_cost (point i j d s)
  rw [hw] at ho
  have hj₀ : point i j d s 0=81500-i+s+j := rfl
  rw [hj₀] at ho
  have h₀ : point i j d s ∈ allBox := mapped
    (mem_image.mpr ⟨⟨i,j,d,s⟩,box_iff.mpr ⟨hi,hj,hd,hs⟩,rfl⟩)
  have hn := notch_hi i
  have hi₀ : 144500-(144500-i) = i := by omega
  have hk : point i j d s ∈ kept ↔ (notch i) ≤ s+j := by
    rw [kept,mem_filter,headroom,ha,hg,hi₀]
    exact ⟨fun h => by omega,fun h => ⟨h₀,by omega⟩⟩
  rw [diff,paid,release,reserve,newFee,hj₀,hg,ha,hi₀,ite_eq_right (by omega : ¬144500-i ≤ 126643)]
  by_cases h : (notch i) ≤ s+j
  · rw [ite_eq_left h,ite_eq_left (hk.mpr h)]
    omega
  rw [ite_eq_right h,ite_eq_right (mt hk.mp h)]
  omega
theorem cost_drop :
    (29405339901726933349:ℤ) ≤ ∑ x ∈ allBox, diff x := by
  have hh : Set.InjOn toPoint ↑gridSet := fun x hx y hy h =>
    (grid_inverse hx).symm.trans ((congrArg fromPoint h).trans (grid_inverse hy))
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f:=diff)
    mapped (fun _ hx hn => off_grid hx hn))
  rw [sum_image hh]
  refine le_trans ?_ (show (∑ i ∈ range 17857, ∑ j ∈ range (notch i), ∑ d ∈ range (j/2+1), ∑ s ∈ range (30000-j), diff (point i j d s)) ≤ ∑ z ∈ gridSet, diff (toPoint z) from ?_)
  swap
  · unfold gridSet
    simp only [Finset.sum_sigma,Finset.sum_product,toPoint,le_refl]
  refine total_bound.trans (sum_le_sum fun i hi => sum_le_sum fun j hj =>
    sum_le_sum fun d hd => sum_le_sum fun s hs => ?_)
  exact on_grid (mem_range.mp hi) (mem_range.mp hj) (mem_range.mp hd) (mem_range.mp hs)
theorem charge_drop :
    29405339901726933349 + ∑ x ∈ kept, newFee x ≤ cost 144500 63000 63000 107530 := by
  have h := cost_drop
  have hp : ∑ x ∈ allBox, paid x = ∑ x ∈ kept, newFee x := by
    have hk : kept ⊆ allBox := by rw [kept];exact filter_subset _ _
    rw [←sum_subset hk (f:=paid) (fun x _ hx => by rw [paid,ite_eq_right hx])]
    exact sum_congr rfl fun x hx => by rw [paid,ite_eq_left hx]
  rw [show cost 144500 63000 63000 107530 = ∑ x ∈ allBox, old x from by rw [allBox];rfl,←hp]
  unfold diff at h
  rw [sum_sub_distrib,←Nat.cast_sum,←Nat.cast_sum] at h
  omega
end Aster71.Contact.MidCut
end
end MidCost
section MidBridge
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Contact.MidCut
open Aster71.Contact.UpperCut (lost_bound skipped skipped_iff)
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Koala73.Geometry.Halyard71
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {a b c d h i j l m n p q r t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
def offset (n : ℕ) := if n ≤ 126643 then 0 else n-(63000-notch (144500-n))
def tiles := kept
theorem tile : x ∈ tiles ↔ x.degree ≤ 144500 ∧ ord x ≤ 63000 ∧
    x 3 ≤ 63000 ∧ headroom x.degree (x 1+x 2+x 3) := by
  rw [tiles,kept,allBox,mem_filter,entry,headroom]
  tauto
def charge (m : ℕ) (x : Shape) :=
  let i := offset x.degree
  Tickets.fee 63000 63000 (m-i) (x 0-i) (x 1) (x 2) (x 3)
def bill (m : ℕ) := ∑ x ∈ tiles,charge m x
def keys (m : ℕ) := tiles.sigma (fun x => range (charge m x))
theorem keys_card (m : ℕ) : (keys m).card = bill m := by
  simp [keys,card_sigma,bill]
def targets (α : k) (m : ℕ) : Submodule k (Image α m) :=
  Submodule.span k (Set.range fun j : ↥(keys m) => col α m j.val.1 j.val.2)
instance finite_targets : Module.Finite k (targets α m) :=
  Module.Finite.span_of_finite _ (Set.finite_range _)
theorem targets_bound (α : k) (m : ℕ) :
    finrank k (targets α m) ≤ bill m := by
  rw [targets,←keys_card,←Fintype.card_coe]
  refine (finrank_span_le_card _).trans ?_
  rw [Set.toFinset_card]
  exact Fintype.card_range_le _
theorem key_mem (hx : x ∈ tiles) (hi : i < charge m x) (α : k) :
    col α m x i ∈ targets α m :=
  Submodule.subset_span (Set.mem_range.mpr
    ⟨⟨⟨x,i⟩,mem_sigma.mpr ⟨hx,mem_range.mpr hi⟩⟩,rfl⟩)
theorem raw_tile (α : k) (h m : ℕ) (ha : a+b+c+d ≤ 144500) (hw : b+2*c+3*d ≤ 63000)
    (hd : d ≤ 63000) (htop : headroom (a+b+c+d) (b+c+d)) : project α m ((unitJet α).raw h a b c d) ∈ targets α m := by
  let q := a+b+c+d
  let i := offset q
  have hi : i ≤ a := by
    unfold i offset q
    unfold headroom at htop
    split <;> omega
  let J := unitJet α
  let U := (targets α m).comap (project α m)
  let V := U.comap ((homogeneousComponent q).restrictScalars k)
  let coveredSubspace := V.comap (LinearMap.mulLeft k (J.u^i))
  have raw (h a b c d : ℕ) : J.u^i * J.raw h a b c d = J.raw h (i+a) b c d := by
    simp only [Jet.raw,pow_add]
    ring
  have hz : ∀ v, J.t^(m-i) ∣ v → v ∈ coveredSubspace := by
    intro v hv
    change project α m (homogeneousComponent q (J.u^i * v)) ∈ targets α m
    have hh : project α m (homogeneousComponent q (J.u^i * v)) = 0 := by
      rw [project_zero]
      have hh : J.t^m ∣ J.u^i * v := by
        refine (pow_dvd_pow _ (show m ≤ i+(m-i) by omega)).trans ?_
        rw [pow_add]
        exact mul_dvd_mul (pow_dvd_pow_of_dvd (contact α).first _) hv
      change lineX α^m ∣ _ at hh
      rw [lineX,←map_pow,C_dvd_iff_dvd_coeff] at hh ⊢
      intro x
      rw [coeff_homogeneousComponent]
      split
      · exact hh x
      exact dvd_zero _
    rw [hh]
    exact Submodule.zero_mem _
  have hs : ∀ h a b c d,b+2*c+3*d ≤ 63000 → d ≤ 63000 →
      h < Tickets.fee 63000 63000 (m-i) a b c d →
      J.raw h a b c d ∈ coveredSubspace := by
    intro h a b c d hw hd hh
    change project α m (homogeneousComponent q (J.u^i * J.raw h a b c d)) ∈ targets α m
    rw [raw,homogeneousComponent_of_mem (raw_hom ..)]
    split
    · rename_i he
      have heq : i+a+b+c+d = q := by omega
      refine key_mem (x:=vec (i+a) b c d) (tile.mpr ?_) ?_ α
      · have he' : headroom (i+a+b+c+d) (b+c+d) := by
          have : q ≤ 126643 ∨ i = q-(63000-notch (144500-q)) := by unfold i offset;split <;> omega
          unfold headroom
          rw [heq]
          omega
        have hq : q ≤ 144500 := ha
        rw [deg_eq,ord_eq]
        exact ⟨show i+a+b+c+d ≤ 144500 by omega,hw,hd,he'⟩
      rw [charge,deg_eq]
      change h < Tickets.fee 63000 63000 (m-offset (i+a+b+c+d)) (i+a-offset (i+a+b+c+d)) b c d
      rw [heq,show offset q = i by rfl,Nat.add_sub_cancel_left]
      exact hh
    rw [map_zero]
    exact Submodule.zero_mem _
  have hh := Tickets.reduce (h:=h) (a:=a-i) (contact α) hz hs hw hd
  change project α m (homogeneousComponent q (J.u^i * J.raw h (a-i) b c d)) ∈ targets α m at hh
  rw [raw,Nat.add_sub_of_le hi] at hh
  rwa [homogeneousComponent_eq_self (raw_hom ..)] at hh
theorem raw_times (α : k) (h m : ℕ) (ha : a+b+c+d ≤ 144500) (hw : b+2*c+3*d ≤ 63000)
    (hd : d ≤ 63000) (htop : headroom (a+b+c+d) (b+c+d)) (P : Polynomial k) :
    project α m (cc P*(unitJet α).raw h a b c d) ∈ targets α m := by
  induction P using Polynomial.induction_on generalizing h with
  | C x =>
    rw [←inner_smul,map_smul]
    exact Submodule.smul_mem _ _ (raw_tile α h m ha hw hd htop)
  | add P Q ih ih' =>
    rw [map_add,add_mul,map_add]
    exact Submodule.add_mem _ (ih h) (ih' h)
  | monomial i x ih =>
    rw [pow_succ,←mul_assoc,map_mul cc]
    have he (Q : Form k) : Q*cc Polynomial.X*(unitJet α).raw h a b c d =
        Q*(unitJet α).raw (h+1) a b c d + α • (Q*(unitJet α).raw h a b c d) := by
      rw [raw_succ,inner_smul,lineX,localX,map_sub]
      ring
    rw [he,map_add,map_smul]
    exact Submodule.add_mem _ (ih _) (Submodule.smul_mem _ _ (ih _))
theorem shifted_times (α β : k) (m : ℕ) (ha : a+b+c+d ≤ 144500) (hw : b+2*c+3*d ≤ 63000)
    (hd : d ≤ 63000) (htop : headroom (a+b+c+d) (b+c+d)) (P : Polynomial k) :
    project α m (cc P*(cc (Polynomial.C β)+lead α)^a*(xx 0)^b*(-xx 1)^c*(xx 2)^d) ∈
      targets α m := by
  rw [add_comm _ (lead α),add_pow,mul_sum,sum_mul,sum_mul,sum_mul,map_sum]
  refine Submodule.sum_mem _ fun i hi => ?_
  have hi' : i ≤ a := Nat.le_of_lt_succ (mem_range.mp hi)
  have ht := raw_times α 0 m (a:=i) (by omega : i+b+c+d ≤ 144500) hw hd
    (by
      rcases htop with hl|hg
      · exact Or.inl (by omega)
      exact Or.inr (hg.trans (Nat.sub_le_sub_left (notch_mono
        (show 144500-(a+b+c+d) ≤ 144500-(i+b+c+d) by omega)) 63000)))
    (P*Polynomial.C β^(a-i)*(a.choose i:Polynomial k))
  rw [map_mul cc,map_mul cc,map_pow cc,map_natCast cc] at ht
  simp only [unitJet,Jet.raw,pow_zero,one_mul] at ht
  convert ht using 2
  ring
theorem mono_tile (α β : k) (m : ℕ) (hx : x ∈ tiles) (P : Polynomial k) :
    channel α β m (monomial x P) ∈ targets α m := by
  obtain ⟨ha,hw,hl,htop⟩ := tile.mp hx
  rw [deg_eq] at ha
  rw [ord_eq] at hw
  rw [deg_eq] at htop
  change project α m (tube α β (monomial x P)) ∈ _
  rw [mono_eq]
  simp only [map_mul (tube α β),map_pow (tube α β),tube_C,tube_X,Matrix.cons_val]
  have ht := shifted_times α β m ha hw hl htop (P*2^(x 2)*6^(x 3))
  rw [map_mul cc,map_mul cc,map_pow cc,map_pow cc,map_ofNat cc,map_ofNat cc] at ht
  change project α m (cc P * (cc (Polynomial.C β)+lead α)^(x 0) * xx 0^(x 1) *
    (-2*xx 1)^(x 2)*(6*xx 2)^(x 3)) ∈ _
  rw [show -2*xx 1=2*(-xx 1) by ring,mul_pow,mul_pow]
  convert ht using 2
  ring
variable {ι : Type} {pin msg : ι → k}
def collect (k : Type) [Field k] (d n : ℕ) :=
  seriesSpace k tiles (fun x => n-d*x.degree)
def heightSum (d n : ℕ) := ∑ x ∈ tiles,(n-d*x.degree)
instance collect_finite : Module.Finite k (collect k d n) := space_finite
theorem collect_physical : collect k d n ≤ physical k 144500 63000 63000 d n := by
  intro F hF
  apply series_mem.mpr
  intro x hx
  obtain ⟨ha,hb⟩ := series_mem.mp hF x hx
  rw [tiles,kept,allBox] at ha
  exact ⟨(mem_filter.mp ha).1,hb⟩
theorem collected (α β : k) (m d n : ℕ) :
    (collect k d n).map (channel α β m) ≤ targets α m := by
  rintro _ ⟨F,hF,rfl⟩
  rw [F.as_sum,map_sum]
  exact Submodule.sum_mem _ fun x hx => mono_tile α β m (series_mem.mp hF x hx).1 _
theorem estimate [Fintype ι] (pin msg : ι → k) (m d n : ℕ) :
    heightSum d n ≤ Fintype.card ι * bill m + finrank k (vault pin msg m 144500 63000 63000 d n) := by
  rw [show heightSum d n = finrank k (collect k d n) from (series_dim ..).symm]
  refine (simultaneous (P:=fun i => Image (pin i) m) (V:=collect k d n)
    (W:=vault pin msg m 144500 63000 63000 d n) (fun i => channel (pin i) (msg i) m)
    (fun G hG he => mem_vault.mpr
      ⟨collect_physical hG,fun i => channel_ker.mp (LinearMap.mem_ker.mpr (he i))⟩)).trans ?_
  apply Nat.add_le_add_right
  rw [←card_univ,←smul_eq_mul,←sum_const]
  exact sum_le_sum fun i _ =>
    (Submodule.finrank_mono (collected ..)).trans (targets_bound ..)
/-- After factoring out the shared first power, only the bound on single
slots can increase the local charge. -/
theorem fee_lift (hx : x ∈ tiles) : charge 107530 x ≤ newFee x := by
  have h := tile.mp hx
  unfold headroom at h
  rw [charge,newFee,old,loss]
  simp only [Tickets.fee,Tickets.saved,Tickets.gain,offset]
  rw [deg_eq] at h ⊢
  split
  · simp
  omega
theorem saving : bill 107530 + 29405339901726933349 ≤ cost 144500 63000 63000 107530 := by
  rw [add_comm]
  refine le_trans (Nat.add_le_add_left (sum_le_sum (s:=tiles) (fun x hx => fee_lift hx)) _) ?_
  exact charge_drop
theorem corner_bound [Fintype ι] (pin msg : ι → k) (d n : ℕ) :
    columns 144500 63000 63000 d n + 3*columns 142598 23527 23527 d n +
      3*columns 140580 21536 21536 d n +
      3*columns 138418 19412 19412 d n +
      3*columns 136067 17118 17118 d n +
      3*columns 133453 14592 14592 d n +
      3*columns 130435 11720 11720 d n +
      3*columns 126643 8225 8225 d n +
      Fintype.card ι * 29405339901726933349 ≤
    3*columns 144500 23527 23527 d n +
      3*columns 142598 21536 21536 d n +
      3*columns 140580 19412 19412 d n +
      3*columns 138418 17118 17118 d n +
      3*columns 136067 14592 14592 d n +
      3*columns 133453 11720 11720 d n +
      3*columns 130435 8225 8225 d n +
      Fintype.card ι * cost 144500 63000 63000 107530 +
      finrank k (vault pin msg 107530 144500 63000 63000 d n) := by
  have he := estimate pin msg 107530 d n
  have hs := Nat.mul_le_mul_left (Fintype.card ι) saving
  rw [Nat.mul_add] at hs
  have hl0 := lost_bound (by decide : 63000 ≤ 142598) (by decide : 142598 ≤ 144500)
    (by decide : 39472+23527+1=63000) d n
  have hl1 := lost_bound (by decide : 63000 ≤ 140580) (by decide : 140580 ≤ 142598)
    (by decide : 41463+21536+1=63000) d n
  have hl2 := lost_bound (by decide : 63000 ≤ 138418) (by decide : 138418 ≤ 140580)
    (by decide : 43587+19412+1=63000) d n
  have hl3 := lost_bound (by decide : 63000 ≤ 136067) (by decide : 136067 ≤ 138418)
    (by decide : 45881+17118+1=63000) d n
  have hl4 := lost_bound (by decide : 63000 ≤ 133453) (by decide : 133453 ≤ 136067)
    (by decide : 48407+14592+1=63000) d n
  have hl5 := lost_bound (by decide : 63000 ≤ 130435) (by decide : 130435 ≤ 133453)
    (by decide : 51279+11720+1=63000) d n
  have hl6 := lost_bound (by decide : 63000 ≤ 126643) (by decide : 126643 ≤ 130435)
    (by decide : 54774+8225+1=63000) d n
  have hx : (∑ x ∈ allBox \ kept, (n-d*x.degree)) +
      heightSum d n = columns 144500 63000 63000 d n := by
    have hk : kept ⊆ allBox := by rw [kept];exact filter_subset ..
    rw [heightSum,tiles,sum_sdiff hk,columns,allBox]
  have hu : allBox \ kept ⊆ skipped 144500 63000 142598 39472 ∪
      skipped 142598 63000 140580 41463 ∪
      skipped 140580 63000 138418 43587 ∪
      skipped 138418 63000 136067 45881 ∪
      skipped 136067 63000 133453 48407 ∪
      skipped 133453 63000 130435 51279 ∪
      skipped 130435 63000 126643 54774 := by
    intro x h
    rw [kept,mem_sdiff,mem_filter] at h
    obtain ⟨h,h'⟩ := h
    have hn : ¬headroom x.degree (x 1+x 2+x 3) := fun g => h' ⟨h,g⟩
    rw [allBox,entry] at h
    simp only [mem_union,skipped_iff]
    unfold headroom notch at hn
    split_ifs at hn <;> omega
  have hh := sum_le_sum_of_subset_of_nonneg (f:=fun x => n-d*x.degree)
    hu (fun _ _ _ => Nat.zero_le _)
  have sum_union_le (A B : Finset Shape) (f : Shape → ℕ) :
      ∑ x ∈ A ∪ B, f x ≤ ∑ x ∈ A, f x + ∑ x ∈ B, f x := by
    rw [← Finset.sum_union_inter (f:=f) (s₁:=A) (s₂:=B)]
    exact Nat.le_add_right ..
  have hm1 := sum_union_le (skipped 144500 63000 142598 39472)
    (skipped 142598 63000 140580 41463) (fun x => n-d*x.degree)
  have hm2 := sum_union_le (skipped 144500 63000 142598 39472 ∪ skipped 142598 63000 140580 41463)
    (skipped 140580 63000 138418 43587) (fun x => n-d*x.degree)
  have hm3 := sum_union_le (skipped 144500 63000 142598 39472 ∪ skipped 142598 63000 140580 41463 ∪ skipped 140580 63000 138418 43587)
    (skipped 138418 63000 136067 45881) (fun x => n-d*x.degree)
  have hm4 := sum_union_le (skipped 144500 63000 142598 39472 ∪ skipped 142598 63000 140580 41463 ∪ skipped 140580 63000 138418 43587 ∪ skipped 138418 63000 136067 45881)
    (skipped 136067 63000 133453 48407) (fun x => n-d*x.degree)
  have hm5 := sum_union_le (skipped 144500 63000 142598 39472 ∪ skipped 142598 63000 140580 41463 ∪ skipped 140580 63000 138418 43587 ∪ skipped 138418 63000 136067 45881 ∪ skipped 136067 63000 133453 48407)
    (skipped 133453 63000 130435 51279) (fun x => n-d*x.degree)
  have hm6 := sum_union_le (skipped 144500 63000 142598 39472 ∪ skipped 142598 63000 140580 41463 ∪ skipped 140580 63000 138418 43587 ∪ skipped 138418 63000 136067 45881 ∪ skipped 136067 63000 133453 48407 ∪ skipped 133453 63000 130435 51279)
    (skipped 130435 63000 126643 54774) (fun x => n-d*x.degree)
  omega
end Aster71.Contact.MidCut
end
end MidBridge
end
