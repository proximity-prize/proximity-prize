import ProximityPrize.SubmissionLower.Arc021
import ProximityPrize.SubmissionLower.BevelPoint
import ProximityPrize.SubmissionLower.TowerReserve
import ProximityPrize.SubmissionLower.Dues
import ProximityPrize.SubmissionLower.SurfaceSmall
import ProximityPrize.SubmissionLower.SurfaceCurve
import ProximityPrize.SubmissionLower.SurfaceSection
import ProximityPrize.SubmissionLower.Arc019
import ProximityPrize.SubmissionLower.JointTable
set_option linter.all false

set_option Elab.async false

private theorem Dp{p:Prop}(h:p:=by decide):p:=h
section
-- ShortSum
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Contact.ShortCut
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
theorem reserve_sum(hy:y≤1200)(hj:j<y):
  (∑s∈range (1642-j),(reserve y r j s:ℤ)) =
   ∑s∈range ((1642-j)-(y-j)),((r-y-4*s:ℕ):ℤ):=by
 conv_lhs=>rw[show(1642-j)=y-j+((1642-j)-(y-j)) by omega,sum_range_add]
 rw[sum_eq_zero (f:=fun s=>(reserve y r j s:ℤ)) (s:=range (y-j)) ?_,zero_add]
 · refine sum_congr rfl fun s hs=> ?_
   rw[reserve,ite_eq_left (by omega),show y-j+s+j-y=s by omega]
 intro s hs
 rw[mem_range] at hs
 rw[reserve,ite_eq_right (by omega),Nat.cast_zero]
/-- A lower bound for one row, with parity rounded in opposite directions. -/
def income(y r j:ℤ):=j*(r-j)^2-(j+2)*((r-y)^2+8*(r-y))
theorem row_lower(hy:y≤1200)(hr:1349≤r)(hr':r≤2053)(hj:j<y):
  income y r j≤16 * ∑_d∈range (j/2+1), ∑s∈range (1642-j),
   ((release r j s:ℤ)-(reserve y r j s:ℤ)):=by
 rw[sum_const,card_range,nsmul_eq_mul,sum_sub_distrib,reserve_sum hy hj]
 obtain⟨h₁,_⟩:=wedge_sum (r:=r-j) (n:=(1642-j)) (by omega)
 obtain⟨_,h₂⟩:=wedge_sum (r:=r-y) (n:=(1642-j)-(y-j)) (by omega)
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
 if i<63 then 1200 else
 if i<136 then 1129 else
 if i<220 then 1048 else
 if i<317 then 953 else
 if i<429 then 843 else
 if i<557 then 714 else 557
theorem notch_hi(i:ℕ):notch i≤1200:=by
 unfold notch
 split_ifs<;>decide
theorem notch_mono:Antitone notch:=by
 intro i j hij
 unfold notch
 split_ifs<;>omega
def gainRow(i:ℕ):= ∑j∈range (notch i),income (notch i) ((1349+i:ℕ):ℤ) j
theorem add_band(a n y:ℕ)(ok:∀i<n,notch (a+i)=y):
  72*(∑i∈range (a+n),gainRow i) =
   72*(∑i∈range a,gainRow i)+allIncome y (1349+a:ℕ) n:=by
 rw[sum_range_add,mul_add, ←total_sum]
 refine congrArg (_ + ·) (congrArg (72 * ·) (sum_congr rfl fun i hi=> ?_))
 rw[gainRow,ok i (mem_range.mp hi), ←Nat.add_assoc]
theorem credit:16*8947782165515≤ ∑i∈range 704,gainRow i:=by
 have step0:=add_band 0 63 1200 (by intro i h;unfold notch;split_ifs<;>omega)
 have step1:=add_band 63 73 1129 (by intro i h;unfold notch;split_ifs<;>omega)
 have step2:=add_band 136 84 1048 (by intro i h;unfold notch;split_ifs<;>omega)
 have step3:=add_band 220 97 953 (by intro i h;unfold notch;split_ifs<;>omega)
 have step4:=add_band 317 112 843 (by intro i h;unfold notch;split_ifs<;>omega)
 have step5:=add_band 429 128 714 (by intro i h;unfold notch;split_ifs<;>omega)
 have step6:=add_band 557 147 557 (by intro i h;unfold notch;split_ifs<;>omega)
 refine le_of_mul_le_mul_left ?_ (by decide:(0:ℤ)<72)
 rw[show 704=557+147 by decide,step6,
   show 557=429+128 by decide,step5,
   show 429=317+112 by decide,step4,
   show 317=220+97 by decide,step3,
   show 220=136+84 by decide,step2,
   show 136=63+73 by decide,step1,
   show 63=0+63 by decide,step0]
 rw[sum_range_zero]
 decide+kernel
theorem total_bound:
  (8947782165515:ℤ) ≤
   ∑i∈range 704, ∑j∈range (notch i), ∑_d∈range (j/2+1), ∑s∈range (1642-j),
    ((release (1349+i) j s:ℤ)-(reserve (notch i) (1349+i) j s:ℤ)):=by
 have hh:=credit
 unfold gainRow at hh
 have h:=sum_le_sum (s:=range 704) (fun i hi=>
  sum_le_sum (s:=range (notch i)) (fun j hj=>row_lower (r:=1349+i) (notch_hi i)
   (by omega) (by rw[mem_range] at hi;omega) (mem_range.mp hj)))
 simp only[←Finset.mul_sum] at h
 exact le_of_mul_le_mul_left (hh.trans h) (by decide:(0:ℤ)<16)
end Aster71.Contact.ShortCut
end
end
section
-- ShortCost
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
section ShortCost
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Contact.ShortCut
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Koala73.Geometry.Halyard71
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {a b c d h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
@[irreducible] def allBox := entries 7619 3284 3284
def headroom (n g : ℕ) := n ≤ 6915 ∨ g ≤ 3284-notch (7619-n)
@[irreducible] def kept := allBox.filter fun x => headroom x.degree (x 1+x 2+x 3)
def old (x : Shape) := loss 3284 3284 5684 x
def newFee (x : Shape) :=
  if x.degree ≤ 6915 then old x else
  max (old x) (5684-(x 0+3*(3284-notch (7619-x.degree)-(x 1+x 2+x 3))))
def paid (x : Shape) := if x ∈ kept then newFee x else 0
def diff (x : Shape) : ℤ := (old x:ℤ)-(paid x:ℤ)
theorem full_cost (x : Shape) : 5684-(x 0+3*(3284-ord x)) ≤ old x := by
  rw [ord_eq,old,loss,Tickets.fee,Tickets.saved,Tickets.gain,Tickets.limit]
  exact Nat.sub_le_sub_left (Nat.add_le_add_left
    (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_left _ _)))) _) _
abbrev Tag := Σ _i : ℕ, Σ _j : ℕ, ℕ × ℕ
@[irreducible] def gridSet : Finset Tag :=
  (range 704).sigma fun i => (range (notch i)).sigma fun j =>
    range (j/2+1) ×ˢ range (1642-j)
def point (i j d s : ℕ) : Shape :=
  vec (4335-i+s+j) (3284-s-2*j+d) (j-2*d) d
def toPoint (z : Tag) := point z.1 z.2.1 z.2.2.1 z.2.2.2
def fromPoint (x : Shape) : Tag :=
  ⟨7619-x.degree,x 2+2*x 3,x 3,3284-ord x⟩
theorem box_iff : ⟨i,j,d,s⟩ ∈ gridSet ↔
    i < 704 ∧ j < (notch i) ∧ d < j/2+1 ∧ s < (1642-j) := by
  unfold gridSet
  simp only [mem_sigma,mem_product,mem_range]
theorem point_props (hi : i < 704) (hj : j < (notch i)) (hd : d < j/2+1)
    (hs : s < (1642-j)) :
    (point i j d s).degree = 7619-i ∧ ord (point i j d s)=3284-s ∧
    point i j d s 1+point i j d s 2+point i j d s 3=3284-s-j := by
  have hn := notch_hi i
  rw [deg_eq,ord_eq]
  change 4335-i+s+j+(3284-s-2*j+d)+(j-2*d)+d=7619-i ∧
    3284-s-2*j+d+2*(j-2*d)+3*d=3284-s ∧
    3284-s-2*j+d+(j-2*d)+d=3284-s-j
  omega
theorem grid_inverse {z : Tag} (hz : z ∈ gridSet) : fromPoint (toPoint z) = z := by
  rcases z with ⟨i,j,d,s⟩
  obtain ⟨hi,hj,hd,hs⟩ := box_iff.mp hz
  obtain ⟨ha,hw,_⟩ := point_props hi hj hd hs
  change fromPoint (point i j d s) = _
  have hn := notch_hi i
  rw [fromPoint,ha,hw]
  change (⟨7619-(7619-i),j-2*d+2*d,d,3284-(3284-s)⟩ : Tag) = _
  rw [show 7619-(7619-i)=i by omega,show j-2*d+2*d=j by omega,
    show 3284-(3284-s)=s by omega]
theorem mapped : gridSet.image toPoint ⊆ allBox := by
  intro x hx
  obtain ⟨⟨i,j,d,s⟩,hz,rfl⟩ := mem_image.mp hx
  obtain ⟨hi,hj,hd,hs⟩ := box_iff.mp hz
  obtain ⟨ha,hw,_⟩ := point_props hi hj hd hs
  rw [allBox]
  refine entry.mpr ⟨ha.trans_le (Nat.sub_le ..),hw.trans_le (Nat.sub_le ..),?_⟩
  have hn := notch_hi i
  change d ≤ 3284
  omega
theorem covered (hx : x ∈ allBox) (ht : 6915 < x.degree)
    (hj : x 2+2*x 3 < notch (7619-x.degree)) (hs : 3284-ord x < 1642-(x 2+2*x 3)) :
    x ∈ gridSet.image toPoint := by
  have hn := notch_hi (7619-x.degree)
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
  have hw := (entry.mp (show x ∈ entries 7619 3284 3284 by rwa [allBox] at hx)).2.1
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
    have hn := notch_hi (7619-x.degree)
    unfold headroom at hg
    have he := deg_eq x
    simp only [ord_eq] at h ho hw
    by_cases hj : x 2+2*x 3 < notch (7619-x.degree)
    · have hs : 1642-(x 2+2*x 3) ≤ 3284-(x 1+2*x 2+3*x 3) := le_of_not_gt (h hj)
      omega
    omega
  omega
theorem on_grid (hi : i < 704) (hj : j < (notch i)) (hd : d < j/2+1)
    (hs : s < (1642-j)) :
    (release (1349+i) j s:ℤ)-(reserve (notch i) (1349+i) j s:ℤ) ≤ diff (point i j d s) := by
  obtain ⟨ha,hw,hg⟩ := point_props hi hj hd hs
  have ho := full_cost (point i j d s)
  rw [hw] at ho
  have hj₀ : point i j d s 0=4335-i+s+j := rfl
  rw [hj₀] at ho
  have h₀ : point i j d s ∈ allBox := mapped
    (mem_image.mpr ⟨⟨i,j,d,s⟩,box_iff.mpr ⟨hi,hj,hd,hs⟩,rfl⟩)
  have hn := notch_hi i
  have hi₀ : 7619-(7619-i) = i := by omega
  have hk : point i j d s ∈ kept ↔ (notch i) ≤ s+j := by
    rw [kept,mem_filter,headroom,ha,hg,hi₀]
    exact ⟨fun h => by omega,fun h => ⟨h₀,by omega⟩⟩
  rw [diff,paid,release,reserve,newFee,hj₀,hg,ha,hi₀,ite_eq_right (by omega : ¬7619-i ≤ 6915)]
  by_cases h : (notch i) ≤ s+j
  · rw [ite_eq_left h,ite_eq_left (hk.mpr h)]
    omega
  rw [ite_eq_right h,ite_eq_right (mt hk.mp h)]
  omega
theorem cost_drop :
    (8947782165515:ℤ) ≤ ∑ x ∈ allBox, diff x := by
  have hh : Set.InjOn toPoint ↑gridSet := fun x hx y hy h =>
    (grid_inverse hx).symm.trans ((congrArg fromPoint h).trans (grid_inverse hy))
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f:=diff)
    mapped (fun _ hx hn => off_grid hx hn))
  rw [sum_image hh]
  refine le_trans ?_ (show (∑ i ∈ range 704, ∑ j ∈ range (notch i), ∑ d ∈ range (j/2+1), ∑ s ∈ range (1642-j), diff (point i j d s)) ≤ ∑ z ∈ gridSet, diff (toPoint z) from ?_)
  swap
  · unfold gridSet
    simp only [Finset.sum_sigma,Finset.sum_product,toPoint,le_refl]
  refine total_bound.trans (sum_le_sum fun i hi => sum_le_sum fun j hj =>
    sum_le_sum fun d hd => sum_le_sum fun s hs => ?_)
  exact on_grid (mem_range.mp hi) (mem_range.mp hj) (mem_range.mp hd) (mem_range.mp hs)
theorem charge_drop :
    8947782165515 + ∑ x ∈ kept, newFee x ≤ cost 7619 3284 3284 5684 := by
  have h := cost_drop
  have hp : ∑ x ∈ allBox, paid x = ∑ x ∈ kept, newFee x := by
    have hk : kept ⊆ allBox := by rw [kept];exact filter_subset _ _
    rw [←sum_subset hk (f:=paid) (fun x _ hx => by rw [paid,ite_eq_right hx])]
    exact sum_congr rfl fun x hx => by rw [paid,ite_eq_left hx]
  rw [show cost 7619 3284 3284 5684 = ∑ x ∈ allBox, old x from by rw [allBox];rfl,←hp]
  unfold diff at h
  rw [sum_sub_distrib,←Nat.cast_sum,←Nat.cast_sum] at h
  omega
end Aster71.Contact.ShortCut
end
end ShortCost
section ShortBridge
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Contact.ShortCut
open Aster71.Contact.UpperCut (lost_bound skipped skipped_iff)
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Koala73.Geometry.Halyard71
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {a b c d h i j l m n p q r t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
def offset (n : ℕ) := if n ≤ 6915 then 0 else n-(3284-notch (7619-n))
def tiles := kept
theorem tile : x ∈ tiles ↔ x.degree ≤ 7619 ∧ ord x ≤ 3284 ∧
    x 3 ≤ 3284 ∧ headroom x.degree (x 1+x 2+x 3) := by
  rw [tiles,kept,allBox,mem_filter,entry,headroom]
  tauto
def charge (m : ℕ) (x : Shape) :=
  let i := offset x.degree
  Tickets.fee 3284 3284 (m-i) (x 0-i) (x 1) (x 2) (x 3)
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
theorem raw_tile (α : k) (h m : ℕ) (ha : a+b+c+d ≤ 7619) (hw : b+2*c+3*d ≤ 3284)
    (hd : d ≤ 3284) (htop : headroom (a+b+c+d) (b+c+d)) : project α m ((unitJet α).raw h a b c d) ∈ targets α m := by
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
  have hs : ∀ h a b c d,b+2*c+3*d ≤ 3284 → d ≤ 3284 →
      h < Tickets.fee 3284 3284 (m-i) a b c d →
      J.raw h a b c d ∈ coveredSubspace := by
    intro h a b c d hw hd hh
    change project α m (homogeneousComponent q (J.u^i * J.raw h a b c d)) ∈ targets α m
    rw [raw,homogeneousComponent_of_mem (raw_hom ..)]
    split
    · rename_i he
      have heq : i+a+b+c+d = q := by omega
      refine key_mem (x:=vec (i+a) b c d) (tile.mpr ?_) ?_ α
      · have he' : headroom (i+a+b+c+d) (b+c+d) := by
          have : q ≤ 6915 ∨ i = q-(3284-notch (7619-q)) := by unfold i offset;split <;> omega
          unfold headroom
          rw [heq]
          omega
        have hq : q ≤ 7619 := ha
        rw [deg_eq,ord_eq]
        exact ⟨show i+a+b+c+d ≤ 7619 by omega,hw,hd,he'⟩
      rw [charge,deg_eq]
      change h < Tickets.fee 3284 3284 (m-offset (i+a+b+c+d)) (i+a-offset (i+a+b+c+d)) b c d
      rw [heq,show offset q = i by rfl,Nat.add_sub_cancel_left]
      exact hh
    rw [map_zero]
    exact Submodule.zero_mem _
  have hh := Tickets.reduce (h:=h) (a:=a-i) (contact α) hz hs hw hd
  change project α m (homogeneousComponent q (J.u^i * J.raw h (a-i) b c d)) ∈ targets α m at hh
  rw [raw,Nat.add_sub_of_le hi] at hh
  rwa [homogeneousComponent_eq_self (raw_hom ..)] at hh
theorem raw_times (α : k) (h m : ℕ) (ha : a+b+c+d ≤ 7619) (hw : b+2*c+3*d ≤ 3284)
    (hd : d ≤ 3284) (htop : headroom (a+b+c+d) (b+c+d)) (P : Polynomial k) :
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
theorem shifted_times (α β : k) (m : ℕ) (ha : a+b+c+d ≤ 7619) (hw : b+2*c+3*d ≤ 3284)
    (hd : d ≤ 3284) (htop : headroom (a+b+c+d) (b+c+d)) (P : Polynomial k) :
    project α m (cc P*(cc (Polynomial.C β)+lead α)^a*(xx 0)^b*(-xx 1)^c*(xx 2)^d) ∈
      targets α m := by
  rw [add_comm _ (lead α),add_pow,mul_sum,sum_mul,sum_mul,sum_mul,map_sum]
  refine Submodule.sum_mem _ fun i hi => ?_
  have hi' : i ≤ a := Nat.le_of_lt_succ (mem_range.mp hi)
  have ht := raw_times α 0 m (a:=i) (by omega : i+b+c+d ≤ 7619) hw hd
    (by
      rcases htop with hl|hg
      · exact Or.inl (by omega)
      exact Or.inr (hg.trans (Nat.sub_le_sub_left (notch_mono
        (show 7619-(a+b+c+d) ≤ 7619-(i+b+c+d) by omega)) 3284)))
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
theorem collect_physical : collect k d n ≤ physical k 7619 3284 3284 d n := by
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
    heightSum d n ≤ Fintype.card ι * bill m + finrank k (vault pin msg m 7619 3284 3284 d n) := by
  rw [show heightSum d n = finrank k (collect k d n) from (series_dim ..).symm]
  refine (simultaneous (P:=fun i => Image (pin i) m) (V:=collect k d n)
    (W:=vault pin msg m 7619 3284 3284 d n) (fun i => channel (pin i) (msg i) m)
    (fun G hG he => mem_vault.mpr
      ⟨collect_physical hG,fun i => channel_ker.mp (LinearMap.mem_ker.mpr (he i))⟩)).trans ?_
  apply Nat.add_le_add_right
  rw [←card_univ,←smul_eq_mul,←sum_const]
  exact sum_le_sum fun i _ =>
    (Submodule.finrank_mono (collected ..)).trans (targets_bound ..)
/-- After factoring out the shared first power, only the bound on single
slots can increase the local charge. -/
theorem fee_lift (hx : x ∈ tiles) : charge 5684 x ≤ newFee x := by
  have h := tile.mp hx
  unfold headroom at h
  rw [charge,newFee,old,loss]
  simp only [Tickets.fee,Tickets.saved,Tickets.gain,offset]
  rw [deg_eq] at h ⊢
  split
  · simp
  omega
theorem saving : bill 5684 + 8947782165515 ≤ cost 7619 3284 3284 5684 := by
  rw [add_comm]
  refine le_trans (Nat.add_le_add_left (sum_le_sum (s:=tiles) (fun x hx => fee_lift hx)) _) ?_
  exact charge_drop
theorem corner_bound [Fintype ι] (pin msg : ι → k) (d n : ℕ) :
    columns 7619 3284 3284 d n + 3*columns 7556 1199 1199 d n +
      3*columns 7483 1128 1128 d n +
      3*columns 7399 1047 1047 d n +
      3*columns 7302 952 952 d n +
      3*columns 7190 842 842 d n +
      3*columns 7062 713 713 d n +
      3*columns 6915 556 556 d n +
      Fintype.card ι * 8947782165515 ≤
    3*columns 7619 1199 1199 d n +
      3*columns 7556 1128 1128 d n +
      3*columns 7483 1047 1047 d n +
      3*columns 7399 952 952 d n +
      3*columns 7302 842 842 d n +
      3*columns 7190 713 713 d n +
      3*columns 7062 556 556 d n +
      Fintype.card ι * cost 7619 3284 3284 5684 +
      finrank k (vault pin msg 5684 7619 3284 3284 d n) := by
  have he := estimate pin msg 5684 d n
  have hs := Nat.mul_le_mul_left (Fintype.card ι) saving
  rw [Nat.mul_add] at hs
  have hl0 := lost_bound (by decide : 3284 ≤ 7556) (by decide : 7556 ≤ 7619)
    (by decide : 2084+1199+1=3284) d n
  have hl1 := lost_bound (by decide : 3284 ≤ 7483) (by decide : 7483 ≤ 7556)
    (by decide : 2155+1128+1=3284) d n
  have hl2 := lost_bound (by decide : 3284 ≤ 7399) (by decide : 7399 ≤ 7483)
    (by decide : 2236+1047+1=3284) d n
  have hl3 := lost_bound (by decide : 3284 ≤ 7302) (by decide : 7302 ≤ 7399)
    (by decide : 2331+952+1=3284) d n
  have hl4 := lost_bound (by decide : 3284 ≤ 7190) (by decide : 7190 ≤ 7302)
    (by decide : 2441+842+1=3284) d n
  have hl5 := lost_bound (by decide : 3284 ≤ 7062) (by decide : 7062 ≤ 7190)
    (by decide : 2570+713+1=3284) d n
  have hl6 := lost_bound (by decide : 3284 ≤ 6915) (by decide : 6915 ≤ 7062)
    (by decide : 2727+556+1=3284) d n
  have hx : (∑ x ∈ allBox \ kept, (n-d*x.degree)) +
      heightSum d n = columns 7619 3284 3284 d n := by
    have hk : kept ⊆ allBox := by rw [kept];exact filter_subset ..
    rw [heightSum,tiles,sum_sdiff hk,columns,allBox]
  have hu : allBox \ kept ⊆ skipped 7619 3284 7556 2084 ∪
      skipped 7556 3284 7483 2155 ∪
      skipped 7483 3284 7399 2236 ∪
      skipped 7399 3284 7302 2331 ∪
      skipped 7302 3284 7190 2441 ∪
      skipped 7190 3284 7062 2570 ∪
      skipped 7062 3284 6915 2727 := by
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
  have hm1 := sum_union_le (skipped 7619 3284 7556 2084)
    (skipped 7556 3284 7483 2155) (fun x => n-d*x.degree)
  have hm2 := sum_union_le (skipped 7619 3284 7556 2084 ∪ skipped 7556 3284 7483 2155)
    (skipped 7483 3284 7399 2236) (fun x => n-d*x.degree)
  have hm3 := sum_union_le (skipped 7619 3284 7556 2084 ∪ skipped 7556 3284 7483 2155 ∪ skipped 7483 3284 7399 2236)
    (skipped 7399 3284 7302 2331) (fun x => n-d*x.degree)
  have hm4 := sum_union_le (skipped 7619 3284 7556 2084 ∪ skipped 7556 3284 7483 2155 ∪ skipped 7483 3284 7399 2236 ∪ skipped 7399 3284 7302 2331)
    (skipped 7302 3284 7190 2441) (fun x => n-d*x.degree)
  have hm5 := sum_union_le (skipped 7619 3284 7556 2084 ∪ skipped 7556 3284 7483 2155 ∪ skipped 7483 3284 7399 2236 ∪ skipped 7399 3284 7302 2331 ∪ skipped 7302 3284 7190 2441)
    (skipped 7190 3284 7062 2570) (fun x => n-d*x.degree)
  have hm6 := sum_union_le (skipped 7619 3284 7556 2084 ∪ skipped 7556 3284 7483 2155 ∪ skipped 7483 3284 7399 2236 ∪ skipped 7399 3284 7302 2331 ∪ skipped 7302 3284 7190 2441 ∪ skipped 7190 3284 7062 2570)
    (skipped 7062 3284 6915 2727) (fun x => n-d*x.degree)
  omega
end Aster71.Contact.ShortCut
end
end ShortBridge
end
section
-- PrimeSupply
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4800000
set_option maxRecDepth 30000
noncomputable section
namespace Aster71.Contact.ShortCut
open Aster71.Biv Module
theorem firstRank:∀{K₀ I:Type} [Field K₀][Fintype I](pin msg:I→K₀),
  Fintype.card I=262144 →
   15645492044011918439≤finrank K₀ (vault pin msg 5656 7619 3284 3284 132023 (5656*178295)):=
 @Aster71.Bevel.Tilt.Mix.towerSmall
end Aster71.Contact.ShortCut
end
section
/-! The smaller interpolation scale produces an independent physical equation of degree at most 7619. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E J:Type} [Field E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{V:Submodule E (MvPolynomial Coord E)}
 {b u i j m n a w q r t z:ℕ}
 {T S:Finset J}{y:J→ Coord→E}{e:J→ℕ}
 {A C:ℚ}
variable{k:Type} [Field k][Algebra (Polynomial k) E]
 [CharP E 2130706433]{σ:ℚ}
def compactRow(k:Type)[Field k][Algebra (Polynomial k) E](T:Finset J)
  (y:J→ Coord→E)(a j:ℕ)(F:MvPolynomial Coord E):=
 F.totalDegree≤a∧WeightCap Fin.val 110 F∧ShortEq k F∧ ∀x∈T,F∈thick (y x) j
def compactWitness(k:Type)[Field k][Algebra (Polynomial k) E](T:Finset J)
  (y:J→ Coord→E)(a:ℕ)(H:MvPolynomial Coord E):=
 ∃F,F∉Ideal.span {H}∧F.totalDegree≤a∧WeightCap Fin.val 110 F∧ShortEq k F∧ ∀x∈T,eval (y x) F=0
theorem compactRow.lower(h:compactRow k T y a (j+1) F):compactRow k T y a j F:=
 ⟨h.1,h.2.1,h.2.2.1,fun x hx=>thick_anti _ (Nat.le_succ j) (h.2.2.2 _ hx)⟩
theorem compactRow.diff(h:compactRow k T y a (j+1) F):compactRow k T y a j (pderiv 3 F):=by
 refine⟨?_,((h.2.1.pd 3).mono (Nat.sub_le ..)),short_partial h.2.2.1,fun x hx=>partial_thick 3 (h.2.2.2 x hx)⟩
 exact total_of_cap (((WeightCap.of_total h.1).pd _).mono (Nat.sub_le ..))
theorem compactRow.extract(h:compactRow k T y a (j+1) F)(hh:Prime H)
  (hd:pderiv 3 H≠0)(hj:j<2130706433)(hf:¬H^(j+1)∣F):
  compactWitness k T y a H:=by
 induction j generalizing F with
 | zero=>
  rw[zero_add,pow_one] at hf
  refine⟨F,fun he=>hf (Ideal.mem_span_singleton.mp he),h.1,h.2.1,h.2.2.1,fun x hx=> ?_⟩
  rw[←aeval_eq_eval,←thick_one]
  exact h.2.2.2 x hx
 | succ j ih=>
  by_cases hn:H^(j+1)∣F
  · exact ih h.diff (by omega) (drop_power hh hd (by omega) hj hf hn)
  exact ih h.lower (by omega) hn
theorem Supply.compactAux(h:Supply T y a w a (compactRow k T y a) σ)
  (hp:Prior D T y a w r t z)(hH:TypeCap H b u)(hd:pderiv 3 H≠0)
  (hc:IsRelPrime D H)(ha:a≤2130706433)
  (hs:(occupancy a w b u r t z a:ℚ)<σ):
  compactWitness k T y a H:=by
 obtain⟨j,hj,F,hF,hn⟩:=h.extra hp hH hc hs
 exact hF.extract hH.prime hd (hj.trans_le ha) hn
end Aster71.Layers
end
end
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
open ProximityPrize.Benchmark Koala73.Protocol
variable{fam:Family}{ρ:K →+* k}{z:K}
variable[CharP k 2130706433][CharP E 2130706433][Infinite E]
 {δ:ℕ}
local notation "jets" => fieldJet E ρ fam
def freshSum:ℚ:=41266045326362767279728488/46272
def firstHeight(m j:ℕ):=m*178295-46272*j
def firstTier(E:Type)[Field E][Algebra (Polynomial k) E](ρ:K →+* k)
  (fam:Family)(m a w j:ℕ):=
 strata E (grid ρ) (word ρ fam) m a w 132023 (firstHeight m j)
theorem firstVault(hf:F∈vault (grid ρ) (word ρ fam) m a w w 132023 (firstHeight m j))
  (hdeg:∀{z},z∈fam.labels→(fam.g z).natDegree≤132023)
  (hz:z∈fam.labels):toE F∈thick (fieldJet E ρ fam z) (j+1):=by
 by_cases hh:0<firstHeight m j
 · obtain⟨hp,ha⟩:=mem_vault.mp hf
   have ht:=((physical_iff hh).mp hp).2
   exact sample_order (g:=46272) hz (hdeg hz) (by decide) (Nat.lt_sub_iff_add_lt.mp ht) ha
 rw[Nat.eq_zero_of_not_pos hh,vault_zero,Submodule.mem_bot] at hf
 rw[hf,map_zero]
 exact zero_mem _
theorem firstStage(ρ:K →+* k)(fam:Family)
  (hdeg:∀{z},z∈fam.labels→(fam.g z).natDegree≤132023)(m a w j:ℕ):
  Stage fam.labels (fieldJet E ρ fam) a w (j+1) (firstTier E ρ fam m a w j):=by
 refine⟨strata_cap,?_⟩
 intro R hR z hz
 have hs:firstTier E ρ fam m a w j≤(thick (fieldJet E ρ fam z) (j+1)).restrictScalars E:=by
  apply Submodule.span_le.mpr
  rintro _ ⟨F,hF,rfl⟩
  exact firstVault hF hdeg hz
 exact hs hR
structure OpeningSurplus:Prop where
 two:∀{K₀ I:Type} [Field K₀] [Fintype I] (pin msg:I→K₀),
  Fintype.card I=262144 →
   41266045326362767279728488≤finrank K₀ (vault pin msg 107381 144500 63000 63000 132023 (107381*178295))
theorem firstRow(hf:F∈physical k 7619 3284 3284 132023 n)
  (hn:n≤5656*178295):ShortEq k (toE F):=by
 refine⟨F,10903,5656*178295+57*7619,⟨?_,?_⟩,by decide,rfl⟩
 · intro x hx
   obtain⟨he,ht⟩:=phys_mem.mp hf x hx
   have hd:=(entry.mp he).1
   omega
 intro x hx
 obtain⟨hd,hw,_⟩:=entry.mp (phys_mem.mp hf x hx).1
 exact Nat.add_le_add hd hw
theorem firstShort(ρ:K →+* k)(fam:Family)
  (hdeg:∀{z},z∈fam.labels→(fam.g z).natDegree≤132023)(j:ℕ):
  firstTier E ρ fam 5656 7619 3284 j ≤
   Submodule.span E {F | brief k fam.labels (fieldJet E ρ fam) 7619 (j+1) F}:=by
 apply Submodule.span_mono
 rintro _ ⟨F,hF,rfl⟩
 exact⟨(flat_mem.mp (vault_cap (E:=E) hF)).1,
  Finset.sup_le_iff.mp (flat_mem.mp (vault_cap (E:=E) hF)).2,
  firstRow (mem_vault.mp hF).1 (Nat.sub_le ..),fun z hz=>firstVault hF hdeg hz⟩
theorem firstBill(ρ:K →+* k)(fam:Family)
  (hdeg:∀{z},z∈fam.labels→(fam.g z).natDegree≤132023)(m a w:ℕ):
  finrank k (vault (grid ρ) (word ρ fam) m a w w 132023 (m*178295)) ≤
   46272*∑j∈range a,finrank E (firstTier E ρ fam m a w j):=by
 apply tally (fun n=>finrank k (vault (grid ρ) (word ρ fam) m a w w 132023 n))
  (fun j=>finrank E (firstTier E ρ fam m a w j)) (m*178295) 46272 a
 · rw[vault_zero,finrank_bot]
 · exact fun j i hi=>strata_step hi
 obtain⟨z,hz,_⟩:=fam.pair
 rw[(firstStage ρ fam hdeg m a w a).small (Nat.lt_succ_self _) ⟨z,hz⟩,finrank_bot]
def tinySum:ℚ:=15645492044011918439/46272
def early_supply(h:OpeningSurplus)(ρ:K →+* k)(fam:Family)
  (hdeg:∀{z},z∈fam.labels→(fam.g z).natDegree≤132023):
  Supply fam.labels (fieldJet E ρ fam) 144500 63000 144500 (fun _ _=>True) freshSum where
 spaces:=firstTier E ρ fam 107381 144500 63000
 proper:=fun j _=>firstStage ρ fam hdeg 107381 144500 63000 j
 rows:=fun _ _ _ _=>Submodule.subset_span trivial
 lower:=by
  have hr:=(h.two (grid ρ) (word ρ fam) IRSProfile.card_index).trans
   (firstBill (E:=E) ρ fam hdeg 107381 144500 63000)
  apply le_of_mul_le_mul_left _ (by decide:(0:ℚ)<46272)
  unfold freshSum
  rw[mul_div_cancel₀ _ (by decide:(46272:ℚ)≠0)]
  exact_mod_cast hr
def tiny_supply(ρ:K →+* k)(fam:Family)
  (hdeg:∀{z},z∈fam.labels→(fam.g z).natDegree≤132023):
  Supply fam.labels (fieldJet E ρ fam) 7619 3284 7619
   (brief k fam.labels (fieldJet E ρ fam) 7619) tinySum where
 spaces:=firstTier E ρ fam 5656 7619 3284
 proper:=fun j _=>firstStage ρ fam hdeg 5656 7619 3284 j
 rows:=fun j _=>firstShort ρ fam hdeg j
 lower:=by
  have hr:=(ShortCut.firstRank (grid ρ) (word ρ fam) IRSProfile.card_index).trans
   (firstBill (E:=E) ρ fam hdeg 5656 7619 3284)
  apply le_of_mul_le_mul_left _ (by decide:(0:ℚ)<46272)
  unfold tinySum
  rw[mul_div_cancel₀ _ (by decide:(46272:ℚ)≠0)]
  exact_mod_cast hr
end Aster71.Contact
end
noncomputable section
namespace Aster71.Biv
open Finset Contact
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 30000 in
theorem launch_surplus:Contact.OpeningSurplus:=
 ⟨@Aster71.Bevel.Tilt.Mix.towerLarge⟩
end Aster71.Biv
end
noncomputable section
namespace Aster71.Layers
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Finset
variable{J:Type}{S:Finset J}{w:J→ℕ}
set_option maxHeartbeats 1200000
section
variable{y h k c z d U W a κ R:ℚ}{i j N m:ℕ}
/-- Sum with two certified slopes, meeting exactly at column M. -/
theorem npx2(F:ℕ→ℚ)(hf:∀j,0≤F j)(y:ℚ)(hd:0<d)
  (ha:0≤a)(M N:ℕ)
  (hl:∀j,F j≤cube (y-(j+1:ℕ)*d))
  (hr:∀j,F (M+j)≤cube (y-M*d-(j+1:ℕ)*((1+a)*d))):
  ∑j∈range N,F j≤tail y d-a/(1+a)*tail (y-M*d) d:=by
 have hq:0<(1+a)*d:=by positivity
 have head (j:ℕ):
   F j≤tail (y-j*d) d-tail (y-(j+1:ℕ)*d) d:=by
  have hs:=right_end (y-(j+1:ℕ)*d) hd
  rw[show y-(j+1:ℕ)*d+d=y-j*d by push_cast;ring] at hs
  exact(hl j).trans hs
 have ht:=sum_le_sum (s:=range M) (fun j _=>head j)
 rw[sum_range_sub' (fun j:ℕ=>tail (y-j*d) d),Nat.cast_zero,zero_mul,sub_zero] at ht
 have last (j:ℕ):
   F (M+j)≤tail (y-M*d-j*((1+a)*d)) ((1+a)*d) -
    tail (y-M*d-(j+1:ℕ)*((1+a)*d)) ((1+a)*d):=by
  have hs:=right_end (y-M*d-(j+1:ℕ)*((1+a)*d)) hq
  rw[show y-M*d-(j+1:ℕ)*((1+a)*d)+(1+a)*d=y-M*d-j*((1+a)*d) by push_cast;ring] at hs
  exact(hr j).trans hs
 have hlast:=telescope (F:=fun j=>F (M+j))
  (P:=fun j=>tail (y-M*d-j*((1+a)*d)) ((1+a)*d)) (fun _=>tail_pos _ hq) last N
 rw[Nat.cast_zero,zero_mul,sub_zero] at hlast
 have hm:range N⊆range (M+N):=range_mono (by omega)
 refine(sum_le_sum_of_subset_of_nonneg hm (fun j _ _=>hf j)).trans ?_
 rw[sum_range_add]
 refine(add_le_add ht hlast).trans_eq ?_
 unfold tail
 field_simp
<;>ring
def naH8(S:Finset J)(w:J→ℕ):=(∑x∈S,((w x:ℚ)-1))/(S.card:ℚ)
theorem nes2(hs:S.Nonempty)(hw:∀x∈S,1≤w x∧w x≤ m)
  (hd:0<d)(hb:d*(∑x∈S,((w x:ℚ)-1)*w x)≤S.card*κ):
  0≤naH8 S w∧6*d*naH8 S w≤6*d+κ:=by
 have hn:(0:ℚ)<S.card:=Nat.cast_pos.mpr (card_pos.mpr hs)
 unfold naH8
 constructor
 · apply div_nonneg _ hn.le
   exact sum_nonneg (fun x hx=>sub_nonneg.mpr (by exact_mod_cast (hw x hx).1))
 have he (e:ℕ):6*((e:ℚ)-1)≤6+((e:ℚ)-1)*e:=by
  by_cases hl:e≤3
  · interval_cases e<;>norm_num
  have hu:(4:ℚ)≤e:=by exact_mod_cast (show 4≤e by omega)
  nlinarith
 have hi:=sum_le_sum (s:=S) fun x _=>he (w x)
 rw[←mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul] at hi
 rw[←mul_div_assoc,div_le_iff₀ hn]
 linarith only[mul_le_mul_of_nonneg_left hi hd.le,hb]
theorem nqC9(hs:S.Nonempty)(hw:∀x∈S,1≤w x∧w x≤ m)
  (i j:ℕ):
  (j:ℚ)-i*naH8 S w≤ meanDebt S w i (i+j):=by
 have hn:(0:ℚ)<S.card:=Nat.cast_pos.mpr (card_pos.mpr hs)
 have hp (x:J) (hx:x∈S):(j:ℚ)-i*((w x:ℚ)-1)≤debt (i+j) i (w x):=by
  have hz:i+j≤(i+j-i*w x)*w x+i*w x:=by
   have hi:=Nat.mul_le_mul_left (i+j-i*w x) (hw x hx).1
   rw[Nat.mul_one] at hi
   omega
  have hz':(i:ℚ)+j≤debt (i+j) i (w x)+i*w x:=by unfold debt;exact_mod_cast hz
  linarith only[hz']
 have he:=sum_le_sum (s:=S) hp
 rw[sum_sub_distrib,←mul_sum,sum_const,nsmul_eq_mul] at he
 unfold meanDebt naH8
 field_simp
 linarith only[he]
theorem nqD2(hs:S.Nonempty)(hd:0<d)
  (hb:d*(∑x∈S,((w x:ℚ)-1)*w x)≤S.card*κ)(i j:ℕ):
  (1+naH8 S w)*d*j-i*κ≤d*meanDebt S w i (i+j):=by
 have hn:(0:ℚ)<S.card:=Nat.cast_pos.mpr (card_pos.mpr hs)
 have hp (x:J):(j:ℚ)+j*((w x:ℚ)-1)-i*(((w x:ℚ)-1)*w x)≤debt (i+j) i (w x):=by
  have hz:=Nat.mul_le_mul_right (w x) (show i+j≤(i+j-i*w x)+i*w x by omega)
  have hz':((i:ℚ)+j)*w x≤debt (i+j) i (w x)+i*w x*w x:=by
   unfold debt
   rw[Nat.add_mul (i+j-i*w x)] at hz
   exact_mod_cast hz
  linarith only[hz']
 have he:=sum_le_sum (s:=S) fun x _=>hp x
 rw[sum_sub_distrib,sum_add_distrib,←mul_sum,←mul_sum,sum_const,nsmul_eq_mul] at he
 unfold meanDebt naH8
 field_simp
 linarith only[mul_le_mul_of_nonneg_left he hd.le,mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg i)]
end
section
variable{h k c z d U W a κ A σ:ℚ}{N m M:ℕ}
theorem mean_limit(hs:S.Nonempty)(hw:∀x∈S,1≤w x∧w x≤ m)
  (hd:0<d)(hc:0≤c)(ha:0≤a)
  (hb:d*(∑x∈S,((w x:ℚ)-1)*w x)≤S.card*κ)
  (hu:U+d*naH8 S w≤k)(ha':a≤naH8 S w)
  (ht:a=0∨U+κ≤k+M*a*d)(hv:U+M*d≤W)(z:ℚ)(i:ℕ)(R:ℕ):
  ∑j∈range R,cube (z-i*k-(i+j+1:ℕ)*c-d*meanDebt S w i (i+j+1)) ≤
   tail (z-i*U) d-a/(1+a)*tail (z-i*W) d:=by
 have h₀ (j:ℕ):
   z-i*k-(i+j+1:ℕ)*c-d*meanDebt S w i (i+j+1)≤z-i*U-(j+1:ℕ)*d:=by
  rw[Nat.add_assoc]
  linarith only[mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg i),
   mul_le_mul_of_nonneg_left (nqC9 hs hw i (j+1)) hd.le,
   show(0:ℚ)≤(i+(j+1):ℕ)*c by positivity]
 have h₁ (j:ℕ):
   cube (z-i*k-(i+(M*i+j)+1:ℕ)*c-d*meanDebt S w i (i+(M*i+j)+1)) ≤
    cube (z-i*U-(M*i:ℕ)*d-(j+1:ℕ)*((1+a)*d)):=by
  apply cube_mono
  rcases ht with hz|ht
  · subst a
    refine(h₀ (M*i+j)).trans ?_
    push_cast;linarith only
  have h':=nqD2 hs hd hb i (M*i+j+1)
  rw[Nat.add_assoc i]
  have h₂:=mul_le_mul_of_nonneg_right ha' (show(0:ℚ)≤d*(M*i+j+1:ℕ) by positivity)
  have h₃:=mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg i:(0:ℚ)≤ i)
  have h₄:(0:ℚ)≤(i+(M*i+j+1):ℕ)*c:=by positivity
  push_cast at h' h₂ h₄ ⊢
  linarith only[h',h₂,h₃,h₄]
 refine(npx2 _ (fun _=>cube_pos _) (z-i*U) hd ha (M*i) R
  (fun j=>cube_mono (h₀ j)) h₁).trans ?_
 refine sub_le_sub_left (mul_le_mul_of_nonneg_left (tail_mono ?_ hd) (by positivity)) _
 push_cast
 linarith only[mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg i:(0:ℚ)≤ i)]
theorem mean_cost(hs:S.Nonempty)(hw:∀x∈S,1≤w x∧w x≤ m)
  (hd:0<d)(hc:0≤c)(ha:0≤a)
  (hb:d*(∑x∈S,((w x:ℚ)-1)*w x)≤S.card*κ)
  (hu:U+d*naH8 S w≤k)(ha':a≤naH8 S w)
  (ht:a=0∨U+κ≤k+M*a*d)(hv:U+M*d≤W)(z:ℚ)(N:ℕ)(h:ℚ):
  meanBill h k c z d N S w≤(gross h z U N-a/(1+a)*gross h z W N)/d:=by
 have hh:=sum_le_sum (s:=range N)
  (fun i _=>mean_limit hs hw hd hc ha hb hu ha' ht hv z i 144500)
 unfold meanBill meanCell scaled
 simp only[←sum_div]
 refine(div_le_div_of_nonneg_right hh (by positivity:(0:ℚ)≤6*720*h^2)).trans_eq ?_
 unfold tail fourth
 rw[sum_sub_distrib,←mul_sum,←sum_div,←sum_div,gross,gross,powers,powers]
 ring
end
end Aster71.Layers
end
-- PrimeWindow
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
noncomputable section
namespace Aster71.Tests
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Layers Finset
set_option maxHeartbeats 2000000
structure SlopeBand where
 hi:ℕ
 cut:ℕ
 before:ℕ
 far:ℕ
variable{h k c z d f κ n m A L p:ℕ}{B:SlopeBand}{σ:ℚ}
def SlopeBand.test(B:SlopeBand)(L A h k z d f κ n p:ℕ):=
 0<B.before∧0<B.far ∧
 B.before*f*1000+d*B.hi≤k*f*1000 ∧
 (p=0∨(B.before+κ)*f*1000≤k*f*1000+B.cut*p*d) ∧
 B.before*f+B.cut*d≤B.far*f ∧
 A*normI h*d*(1000+p)+(1000+p)*powerI z B.before n 4*f <
  L*normI h*d*(1000+p)+p*powerI z B.far n 4*f
instance openingSlopeDecision:Decidable (B.test L A h k z d f κ n p):=by
 unfold SlopeBand.test
 infer_instance
theorem SlopeBand.sound(ht:B.test L A h k z d f κ n p)
  (hh:0<h)(hd:0<d)(hf:0<f)
  {J:Type}{S:Finset J}{w:J→ℕ}
  (hs:S.Nonempty)(hw:∀x∈S,1≤w x∧w x≤ m)
  (hb:((d:ℚ)/f)*(∑x∈S,((w x:ℚ)-1)*w x)≤S.card*κ)
  (hl:(p:ℚ)/1000≤naH8 S w)(hr:naH8 S w≤(B.hi:ℚ)/1000)(c:ℕ):
  (A:ℚ)+meanBill h k c z ((d:ℚ)/f) n S w<L:=by
 obtain⟨hu,hv,h₁,h₂,h₃,h₄⟩:=ht
 have hf':(0:ℚ)<f:=by positivity
 have hd':(0:ℚ)<d:=by positivity
 have hr':0<(d:ℚ)/f:=by positivity
 have h₁':(B.before:ℚ)+d/(f:ℚ)*naH8 S w≤k:=by
  refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hr hr'.le)) ?_
  have hi:(B.before:ℚ)*f*1000+d*B.hi≤(k:ℚ)*f*1000:=by exact_mod_cast h₁
  field_simp
  linarith only[hi]
 have h₂':(p:ℚ)/1000=0∨(B.before:ℚ)+κ≤k+B.cut*((p:ℚ)/1000)*((d:ℚ)/f):=by
  rcases h₂ with eq|ineq
  · left;simp[eq]
  right
  have hi:((B.before:ℚ)+κ)*f*1000≤(k:ℚ)*f*1000+B.cut*(p:ℚ)*d:=by exact_mod_cast ineq
  field_simp
  linarith only[hi]
 have h₃':(B.before:ℚ)+B.cut*((d:ℚ)/f)≤B.far:=by
  have hi:(B.before:ℚ)*f+B.cut*(d:ℚ)≤B.far*(f:ℚ):=by exact_mod_cast h₃
  field_simp
  linarith only[hi]
 have he:=mean_cost hs hw hr' (Nat.cast_nonneg c) (by positivity:0≤(p:ℚ)/1000)
  hb h₁' hl h₂' h₃' z n h
 refine lt_of_le_of_lt (add_le_add le_rfl he) ?_
 rw[gross_score hu,gross_score hv]
 have h₄':(A:ℚ)*normI h*d*(1000+p)+(1000+(p:ℚ))*powerI z B.before n 4*f <
   (L:ℚ)*normI h*d*(1000+p)+(p:ℚ)*powerI z B.far n 4*f:=by exact_mod_cast h₄
 have hn:(0:ℚ)<normI h:=by unfold normI;positivity
 field_simp
 linarith only[h₄']
def scanSlope(L A h k z d f κ n:ℕ):ℕ→ List SlopeBand→Bool
 | p,[]=>decide (6000*d+1000*κ*f≤6*d*p)
 | p,B::bs=>decide (B.test L A h k z d f κ n p) && scanSlope L A h k z d f κ n B.hi bs
theorem scanSlope.sound{bs:List SlopeBand}(ht:scanSlope L A h k z d f κ n p bs)
  (hh:0<h)(hd:0<d)(hf:0<f)
  {J:Type}{S:Finset J}{w:J→ℕ}
  (hs:S.Nonempty)(hw:∀x∈S,1≤w x∧w x≤ m)
  (hb:((d:ℚ)/f)*(∑x∈S,((w x:ℚ)-1)*w x)≤S.card*κ)
  (hl:(p:ℚ)/1000≤naH8 S w)(c:ℕ)(hp:p=0∨(p:ℚ)/1000<naH8 S w):
  (A:ℚ)+meanBill h k c z ((d:ℚ)/f) n S w<L:=by
 induction bs generalizing p with
 | nil=>
  simp only[scanSlope,decide_eq_true_eq] at ht
  have hi:(6000:ℚ)*d+1000*κ*f≤6*(d:ℚ)*p:=by exact_mod_cast ht
  have hr:=(nes2 hs hw (by positivity) hb).2
  have hf':(0:ℚ)<f:=by positivity
  field_simp at hr
  rcases hp with hp|hp
  · subst p
    rw[Nat.cast_zero,mul_zero] at hi
    exact False.elim ((not_le.mpr (by positivity)) hi)
  have hw':=mul_lt_mul_of_pos_left hp (show(0:ℚ)<d by positivity)
  linarith only[hr,hi,hw']
 | cons B bs ih=>
  simp only[scanSlope,Bool.and_eq_true,decide_eq_true_eq] at ht
  rcases le_or_gt (naH8 S w) ((B.hi:ℚ)/1000) with he|he
  · exact SlopeBand.sound ht.1 hh hd hf hs hw hb hl he c
  exact ih ht.2 he.le (Or.inr he)
theorem scanSlope.valid{bs:List SlopeBand}
  (ht:scanSlope L A h k z d f κ n 0 bs)
  (hh:0<h)(hd:0<d)(hf:0<f)(hσ:(L:ℚ)<σ)(c m:ℕ):
  Valid h k c z ((d:ℚ)/f) n m A κ σ:=by
 intro J S w hs hw hb
 have hl:=(nes2 hs hw (by positivity) hb).1
 exact lt_trans (scanSlope.sound ht hh hd hf hs hw hb (by simpa using hl) c (Or.inl rfl)) hσ
end Aster71.Tests
end
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset Contact
variable{a b u v i j m n l r t z s w d c A f κ h k p q ε L₀:ℕ}{W V:Trial}{D:Window}{x:ℚ}
def startBudget:=891814603353275572262
theorem startBudget_lt:(startBudget:ℚ)<freshSum:=by norm_num[startBudget,freshSum]
def startPay(A a κ d f:ℕ):=(startBudget-A-a-2)*d/(κ*f)
theorem startPay_ok(hd:0<d)(hf:0<f)(ha:A+a+2≤ startBudget)
  (hx:Step a x)(κ:ℕ):
  (A:ℚ)+x+κ*startPay A a κ d f/((d:ℚ)/f)<freshSum:=by
 have hd':(0:ℚ)<d:=by exact_mod_cast hd
 have ht:startPay A a κ d f*(κ*f)≤(startBudget-A-a-2)*d:=Nat.div_mul_le_self ..
 have he:(startPay A a κ d f:ℚ)*(κ*f)≤((startBudget-A-a-2:ℕ):ℚ)*d:=by exact_mod_cast ht
 have ht':(κ:ℚ)*startPay A a κ d f/((d:ℚ)/f)≤((startBudget-A-a-2:ℕ):ℚ):=by
  rw[div_div_eq_mul_div,div_le_iff₀ hd']
  linarith only[he]
 have ha':(A:ℚ)+a+2+((startBudget-A-a-2:ℕ):ℚ)=(startBudget:ℚ):=by
  exact_mod_cast (show A+a+2+(startBudget-A-a-2)=startBudget by omega)
 linarith only[ha',hx.2,ht',startBudget_lt]
def startCenteredI(A h k c z d f κ n:ℕ):=
 let g:=k+c
 let q:=c*f+d
 let b:=centerI h z g f q n
 A+b+2≤ startBudget∧premiumOK b (premI h z g n) (startPay A b κ d f) q d
instance:Decidable (startCenteredI A h k c z d f κ n):=by
 unfold startCenteredI;dsimp only;infer_instance
theorem startCenteredI.sound(hg:startCenteredI A h k c z d f κ n)(hh:0<h)
  (hk:0<k)(hd:0<d)(hf:0<f)(m:ℕ):
  Valid h k c z ((d:ℚ)/f) n m A κ freshSum:=by
 obtain⟨ha,hp⟩:=hg
 have hb:=centerI_ok hh (show 0<k+c by omega) hf (show 0<c*f+d by omega) z n
 have ht:=hp.sound hf (premI_ok hh (show 0<k+c by omega) z n)
  (premium_pos (by positivity) z h n) hb
 rw[add_ratio hf,Nat.cast_add] at ht hb
 have hr:0<(d:ℚ)/f:=by positivity
 intro J
 exact(centered_bound (Nat.cast_nonneg c) hr (by positivity:0<(h:ℚ)) (by positivity)
  (Nat.cast_nonneg _) ht m).valid hr (startPay_ok hd hf ha hb κ)
def openingSlopes:ℕ→ List SlopeBand
 | _=>[]
def startValidI(A h k c z d f κ n l j:ℕ):=
 0<h∧0<k∧0<d∧0<f ∧
  (if j=1 then startCenteredI A h k c z d f κ n
   else scanSlope startBudget A h k z d f κ n 0 (openingSlopes j)=true)
instance:Decidable (startValidI A h k c z d f κ n l j):=by unfold startValidI;infer_instance
theorem startValidI.sound(hv:startValidI A h k c z d f κ n l j):
  Valid h k c z ((d:ℚ)/f) n l A κ freshSum:=
 by
  obtain⟨h₁,h₂,h₃,h₄,h₅⟩:=hv
  split at h₅
  · exact startCenteredI.sound h₅ h₁ h₂ h₃ h₄ l
  exact scanSlope.valid h₅ h₁ h₃ h₄ startBudget_lt c l
theorem improvedMargin{y:ℕ}(hf:0<f)(hq:0<q)
  (hh:117673*y*p*min (6*(720*n)+3*κ*f) (12*(720*n)+κ*f)≤ε^2*f*(q*6*f)):
  117673*(y:ℚ)*(p/q)*min (density f n+κ/2) (2*density f n+κ/6)≤(ε:ℚ)^2*f:=by
 have hf':(0:ℚ)<f:=by exact_mod_cast hf
 have hq':(0:ℚ)<q:=by exact_mod_cast hq
 rcases le_total (6*(720*n)+3*κ*f) (12*(720*n)+κ*f) with ha|ha
 · rw[min_eq_left ha] at hh
   have he:117673*(y:ℚ)*p*(6*(720*n)+3*κ*f)≤(ε:ℚ)^2*f*(q*6*f):=by exact_mod_cast hh
   refine le_trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)) ?_
   rw[density_eq,Nat.cast_mul,Nat.cast_ofNat]
   field_simp
   linarith only[he]
 rw[min_eq_right ha] at hh
 have he:117673*(y:ℚ)*p*(12*(720*n)+κ*f)≤(ε:ℚ)^2*f*(q*6*f):=by exact_mod_cast hh
 refine le_trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)) ?_
 rw[density_eq,Nat.cast_mul,Nat.cast_ofNat]
 field_simp
 linarith only[he]
def startGateI(b u r t z n m L₀ s f κ ε p q j:ℕ):=
 let k:=mv b u s b u
 let c:=mv b u s r t
 let y:=mv b u s 144503 63003
 0<b∧0<u∧z*b≤144500∧z*u≤63000 ∧
  33*vRate u≤ s∧40*b≤ s+40∧k≤κ ∧
  0<q∧144503*20*q≤p*s∧63003*q≤p*vRate u ∧
  117673*y*p*min (6*(720*n)+3*κ*f) (12*(720*n)+κ*f)≤ε^2*f*(q*6*f) ∧
  startValidI (occI 144500 63000 b u r t z) (hv b u s) k c (y+ε+z*c) (720*n) f κ (depthBound 144500 r z L₀) m j
instance:Decidable (startGateI b u r t z n m L₀ s f κ ε p q j):=by
 unfold startGateI;dsimp only;infer_instance
theorem startGateI.sound(hg:startGateI b u r t z n m L₀ s f κ ε p q j):
  Gate 144500 63000 b u r t z n m L₀ s f κ ε ((p:ℚ)/q) freshSum:=by
 obtain⟨hb,hu,ha,hw,hs,hb',hk,hq,hh,ht,he,hg'⟩:=hg
 refine⟨by exact_mod_cast hs,by exact_mod_cast hb',?_,?_,
  horizontalI hq hh,verticalI hq ht,?_,?_,le_rfl⟩
 · rw[←hv_eq hs]
   exact_mod_cast hg'.1
 · rw[←mv_eq hs]
   exact_mod_cast hk
 · rw[←mv_eq hs]
   exact improvedMargin hg'.2.2.2.1 hq he
 rw[←hv_eq hs,←mv_eq hs,←mv_eq hs,←mv_eq hs,density_eq,
  ←occI_eq hb hu ha hw]
 have hh':Valid (hv b u s) (mv b u s b u) (mv b u s r t)
   (↑(mv b u s 144503 63003+ε+z*mv b u s r t:ℕ)) ((↑(720*n:ℕ):ℚ)/f)
   (depthBound 144500 r z L₀) m (occI 144500 63000 b u r t z) κ freshSum:=startValidI.sound hg'
 simp only[Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hh' ⊢
 intro J
 exact hh'
def startWindowI(D:Window)(u r t z n f:ℕ):=
 let κ:=max (mv D.lo u D.left D.lo u) (mv D.hi u D.right D.hi u)
 let s:=min D.left D.right
 let v:=vRate u
 let p:=max (144503*20*v) (63003*s)
 let q:=s*v
 D.hi≤251∧0<D.eps ∧
  startGateI D.lo u r t z n D.hi D.lo D.left f κ D.eps p q D.first ∧
  startGateI D.hi u r t z n D.hi D.lo D.right f κ D.eps p q D.last
instance:Decidable (startWindowI D u r t z n f):=by
 unfold startWindowI;dsimp only;infer_instance
theorem startWindowI.sound(h:startWindowI D u r t z n f)(hu:3≤u)(hl:D.lo≤b)(hv:b≤D.hi):
  Licensed 144500 63000 b u r t z n f freshSum:=by
 obtain⟨ha,hb,h₁,h₂⟩:=h
 exact Licensed.between h₁.1 h₁.sound h₂.sound (by positivity) (by positivity) hu ha hl hv
private theorem cheapMixedChain(l:ℕ)(hi:l*46272<15645492044011918439):l*46272<15645492044011918439:=hi
def openingLight(l u r t z:ℕ):=
 0<l∧0<u ∧
  (if z*l≤7619∧z*u≤3284 then occI 7619 3284 l u r t z
   else occI 7619 3284 l u 0 0 0)*46272<15645492044011918439
instance:Decidable (openingLight l u r t z):=by unfold openingLight;infer_instance
theorem openingLight.sound(h:openingLight l u r t z)(hl:l≤b):
  (occupancy 7619 3284 b u r t z 7619:ℚ)<tinySum:=by
 obtain⟨hb,hu,hh⟩:=h
 replace hh:=cheapMixedChain _ hh
 refine lt_of_le_of_lt (Nat.cast_le.mpr (occupancy_width hl ..)) ?_
 split at hh
 · rename_i ha
   rw[←occI_eq hb hu ha.1 ha.2,tinySum,lt_div_iff₀ (by norm_num)]
   exact_mod_cast hh
 · rename_i ha
   rw[occupancy_unshifted ha,←occI_eq hb hu (by simp) (by simp),tinySum,
     lt_div_iff₀ (by norm_num)]
   exact_mod_cast hh
def peakFee(b u:ℕ):ℕ:=
 if b≤229∧15≤u∧u≤98 then Trace.fresh (vRate u) false else 7717500000
theorem peak_pos(b u:ℕ):0<(peakFee b u:ℚ):=by
 unfold peakFee
 split
 · unfold Trace.fresh Trace.cash
   positivity
 norm_num
def firstFee(b u n:ℕ):=
 Licensed 144500 63000 b u 0 0 0 n (117673^2) freshSum ∨
  ((occupancy 7619 3284 b u 0 0 0 7619:ℚ)<tinySum ∧
   Licensed 144500 63000 b u 0 0 0 n (peakFee b u) freshSum)
end Aster71.Tests
end
-- PrimeScan
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 56000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset Contact
variable{u b l i:ℕ}{D:Window}
def naa4(b u:ℕ):=(1980*max u (3*b-644)+137*b)*1000000000000
def nam9(u:ℕ):ℕ:=([51,50,49,47,45,42,40,37,34,29,24,17,11,6,6,6,7,7,7,8,8,8,9,9,9,10,10,10,11,11,11,12,12,12,13,13,13,14,14,14,15,15,15,16,16,16,17,17,17,18,18,18,19,19,19,20,20,20,21,21,21,22,22,22,23,23,23,24,24,24,25,25,25,26,26,26,27,27,27,28,28,28,29,29,29,30,30,30,31,31,31,32,32,32,33,33,33,34,34,34,35,35,35,36,36,36,37]:List ℕ)[u-3]?.getD 1
def na0v(u:ℕ):ℕ:=([251,251,251,251,251,251,251,251,251,251,251,251,251,251,251,251,251,251,251,251,251,251,251,251,251,251,251,251,251,251,251,251,251,251,251,251,251,251,251,197,197,197,197,197,197,197,197,197,197,197,197,197,197,197,197,197,197,197,197,197,197,197,35,33,30,28,26,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]:List ℕ)[u-3]?.getD 0
def screenPrice(b u:ℕ):=naa4 b u
def initialBound(b u:ℕ):= ∃n,0<n∧n≤naa4 b u∧firstFee b u n
def screenI(u:ℕ)(D:Window):=
 if openingLight D.lo u 0 0 0 then
  (D.hi≤229∨229<D.lo) ∧
   startWindowI D u 0 0 0 (screenPrice D.lo u) (peakFee D.lo u)
 else startWindowI D u 0 0 0 (screenPrice D.lo u) (117673^2)
instance:Decidable (screenI u D):=by unfold screenI;infer_instance
theorem screenI.sound(h:screenI u D)(hu:3≤u)(hl:D.lo≤b)(hv:b≤D.hi):
  initialBound b u:=by
 refine⟨screenPrice D.lo u, ?_, ?_, ?_⟩
 · unfold screenPrice naa4
   have:0< max u (3*D.lo-644):=by omega
   positivity
 · unfold screenPrice naa4
   apply Nat.mul_le_mul_right
   omega
 unfold screenI at h
 split at h
 · rename_i hh
   obtain⟨hc,ht⟩:=h
   have eq:peakFee D.lo u=peakFee b u:=by unfold peakFee;split_ifs<;>first | rfl | omega
   rw[eq] at ht
   exact Or.inr ⟨hh.sound hl,ht.sound hu hl hv⟩
 exact Or.inl (by simpa only[Nat.cast_pow,Nat.cast_ofNat] using h.sound hu hl hv)
def screenCover(u:ℕ):ℕ→ List Window→Bool
 | l,[]=>decide (na0v u<l)
 | l,D::L=>decide (D.lo≤l∧screenI u D) && screenCover u (D.hi+1) L
theorem screenCover.sound{L:List Window}(hc:screenCover u l L=true)
  (hu:3≤u)(hl:l≤b)(hb:b≤na0v u):initialBound b u:=by
 induction L generalizing l with
 | nil=>
  rw[screenCover,decide_eq_true_eq] at hc
  omega
 | cons D L ih=>
  rw[screenCover,Bool.and_eq_true,decide_eq_true_eq] at hc
  rcases le_or_gt b D.hi with he|he
  · exact hc.1.2.sound hu (hc.1.1.trans hl) he
  exact ih hc.2 he
def screenScan:ℕ→ List (List Window)→Bool
 | i,[]=>decide (109< i)
 | i,L::M=>screenCover i (nam9 i) L && screenScan (i+1) M
theorem screenScan.sound{M:List (List Window)}(hc:screenScan i M=true)
  (hi:i≤u)(hu:3≤u)(hu':u≤109)(hh:nam9 u≤b)
  (hb:b≤na0v u):initialBound b u:=by
 induction M generalizing i with
 | nil=>
  rw[screenScan,decide_eq_true_eq] at hc
  omega
 | cons L M ih=>
  rw[screenScan,Bool.and_eq_true] at hc
  rcases eq_or_lt_of_le hi with rfl|he
  · exact screenCover.sound hc.1 hu hh hb
  exact ih hc.2 he
def npy5:List (List Window):=[
 [⟨51,110,2000,4360,3526367304,1,1⟩,⟨111,229,4400,9120,6520499517,1,1⟩,⟨230,251,9160,10000,16436904785,1,1⟩],
 [⟨50,218,1960,8680,6438199005,1,1⟩,⟨219,229,8720,9120,12808443147,1,1⟩,⟨230,251,9160,10000,19884672489,1,1⟩],
 [⟨49,216,1920,8600,7814528494,1,1⟩,⟨217,229,8640,9120,13010020522,1,1⟩,⟨230,251,9160,10000,22826147255,1,1⟩],
 [⟨47,162,1840,6440,7926787623,1,1⟩,⟨163,229,6480,9120,12867320500,1,1⟩,⟨230,251,9160,10000,25441681545,1,1⟩],
 [⟨45,127,1760,5040,8031640131,1,1⟩,⟨128,229,5080,9120,13516167206,1,1⟩,⟨230,251,9160,10000,27828206375,1,1⟩],
 [⟨42,84,1640,3320,7319617126,1,1⟩,⟨85,229,3360,9120,13716485211,1,1⟩,⟨230,251,9160,10000,30045868000,1,1⟩],
 [⟨40,81,1560,3200,7994537223,1,1⟩,⟨82,229,3240,9120,15140813982,1,1⟩,⟨230,251,9160,10000,32135753151,1,1⟩],
 [⟨37,69,1440,2720,8097302444,1,1⟩,⟨70,223,2760,8880,16034807204,1,1⟩,⟨224,229,8920,9120,27380422141,1,1⟩,⟨230,251,9160,10000,34127977049,1,1⟩],
 [⟨34,67,1320,2640,8694575669,1,1⟩,⟨68,206,2680,8200,16785793858,1,1⟩,⟨207,229,8240,9120,22269975437,1,1⟩,⟨230,251,9160,10000,36045846247,1,1⟩],
 [⟨29,52,1120,2040,8243066892,1,1⟩,⟨53,178,2080,7080,16417727664,1,1⟩,⟨179,229,7120,9120,23091929678,1,1⟩,⟨230,251,9160,10000,37908192250,1,1⟩],
 [⟨24,47,920,1840,8594443974,1,1⟩,⟨48,169,1880,6720,17157804723,1,1⟩,⟨170,229,6760,9120,24488938065,1,1⟩,⟨230,251,9160,10000,39730764961,1,1⟩],
 [⟨17,34,1320,1320,7593795698,1,1⟩,⟨35,148,1360,5880,16837940228,1,1⟩,⟨149,229,5920,9120,25514152867,1,1⟩,⟨230,251,9160,10000,41527105373,1,1⟩],
 [⟨11,36,1400,1400,9062881568,1,1⟩,⟨37,167,1440,6640,21180564200,1,1⟩,⟨168,229,6680,9120,30376791092,1,1⟩,⟨230,251,9160,10000,43309112301,1,1⟩],
 [⟨6,39,1520,1520,9998375714,1,1⟩,⟨40,167,1560,6640,22840481879,1,1⟩,⟨168,229,6680,9120,32305164847,1,1⟩,⟨230,251,9160,10000,45087420674,1,1⟩],
 [⟨6,56,2200,2200,12821129300,1,1⟩,⟨57,180,2240,7160,26126437284,1,1⟩,⟨181,229,7200,9120,34749019504,1,1⟩,⟨230,251,9160,10000,46871659299,1,1⟩],
 [⟨6,67,2640,2640,14981403276,1,1⟩,⟨68,192,2680,7640,29304344999,1,1⟩,⟨193,229,7680,9120,37205989449,1,1⟩,⟨230,251,9160,10000,48670629211,1,1⟩],
 [⟨7,77,3040,3040,17154795619,1,1⟩,⟨78,202,3080,8040,32459174748,1,1⟩,⟨203,229,8080,9120,39643837350,1,1⟩,⟨230,251,9160,10000,50492428526,1,1⟩],
 [⟨7,82,3240,3240,18802390437,1,1⟩,⟨83,207,3280,8240,35107627922,1,1⟩,⟨208,229,8280,9120,41960617005,1,1⟩,⟨230,251,9160,10000,52344540734,1,1⟩],
 [⟨7,87,3440,3440,20534482378,1,1⟩,⟨88,211,3480,8400,37775897244,1,1⟩,⟨212,229,8440,9120,44300796985,1,1⟩,⟨230,251,9160,10000,54233897822,1,1⟩],
 [⟨8,92,3640,3640,22385956342,1,1⟩,⟨93,215,3680,8560,40564055083,1,1⟩,⟨216,229,8600,9120,46702025810,1,1⟩,⟨230,251,9160,10000,56166926097,1,1⟩],
 [⟨8,94,3720,3720,23871255125,1,1⟩,⟨95,216,3760,8600,42991214843,1,1⟩,⟨217,229,8640,9120,49061962509,1,1⟩,⟨230,251,9160,10000,58149580265,1,1⟩],
 [⟨8,96,3800,3800,25411520880,1,1⟩,⟨97,216,3840,8600,45365985367,1,1⟩,⟨217,229,8640,9120,51453314413,1,1⟩,⟨230,251,9160,10000,60187369702,1,1⟩],
 [⟨9,98,3880,3880,27039296113,1,1⟩,⟨99,217,3920,8640,47949187554,1,1⟩,⟨218,229,8680,9120,53947885075,1,1⟩,⟨230,251,9160,10000,62285379763,1,1⟩],
 [⟨9,99,3920,3920,28526284576,1,1⟩,⟨100,217,3960,8640,50429386306,1,1⟩,⟨218,229,8680,9120,56478230273,1,1⟩,⟨230,251,9160,10000,64448290134,1,1⟩],
 [⟨9,107,4240,4240,31311789300,1,1⟩,⟨108,220,4280,8760,53720726796,1,1⟩,⟨221,229,8800,9120,59183705740,1,1⟩,⟨230,251,9160,10000,66680391646,1,1⟩],
 [⟨10,121,4800,4800,35407602185,1,1⟩,⟨122,225,4840,8960,57702340332,1,1⟩,⟨226,229,9000,9120,64904931443,1,1⟩,⟨230,251,9160,10000,68985602509,1,1⟩],
 [⟨10,130,5160,5160,38789305790,1,1⟩,⟨131,228,5200,9080,61310599415,1,1⟩,⟨229,229,9120,9120,71365880258,1,1⟩,⟨230,251,9160,10000,71367484558,1,1⟩],
 [⟨10,145,5760,5760,46829723182,1,1⟩,⟨146,229,5800,9120,69536623138,1,1⟩,⟨230,251,9160,10000,73829259878,1,1⟩],
 [⟨11,154,6120,6120,50982503637,1,1⟩,⟨155,229,6160,9120,72963872919,1,1⟩,⟨230,251,9160,10000,76373827944,1,1⟩],
 [⟨11,160,6360,6360,54654994346,1,1⟩,⟨161,229,6400,9120,76352582070,1,1⟩,⟨230,251,9160,10000,79003783284,1,1⟩],
 [⟨11,165,6560,6560,58282432012,1,1⟩,⟨166,229,6600,9120,79782078575,1,1⟩,⟨230,251,9160,10000,81721433584,1,1⟩],
 [⟨12,171,6800,6800,62391336700,1,1⟩,⟨172,229,6840,9120,83327875357,1,1⟩,⟨230,251,9160,10000,84528818083,1,1⟩],
 [⟨12,175,6960,6960,66137244101,1,1⟩,⟨176,229,7000,9120,86880594204,1,1⟩,⟨230,251,9160,10000,87427726059,1,1⟩],
 [⟨12,179,7120,7120,70056204819,1,1⟩,⟨180,229,7160,9120,90515130617,1,1⟩,⟨230,251,9160,10000,90419715232,1,1⟩],
 [⟨13,183,7280,7280,74190492725,1,1⟩,⟨184,229,7320,9120,94232068617,1,1⟩,⟨230,251,9160,10000,93506129875,1,1⟩],
 [⟨13,185,7360,7360,77839888518,1,1⟩,⟨186,229,7400,9120,97961826218,1,1⟩,⟨230,251,9160,10000,96688118465,1,1⟩],
 [⟨13,188,7480,7480,81950494377,1,1⟩,⟨189,229,7520,9120,101811235304,1,1⟩,⟨230,251,9160,10000,99966650713,1,1⟩],
 [⟨14,191,7600,7600,86260326067,1,1⟩,⟨192,229,7640,9120,105745248443,1,1⟩,⟨230,245,9160,9760,101422865910,1,1⟩,⟨246,251,9800,10000,121021385445,1,1⟩],
 [⟨14,192,7640,7640,89971931901,1,1⟩,⟨193,229,7680,9120,109696427401,1,1⟩,⟨230,239,9160,9520,102793471106,1,1⟩,⟨240,251,9560,10000,118125492773,1,1⟩],
 [⟨14,194,7720,7720,94170527128,1,1⟩,⟨195,197,7760,7840,101381583482,1,1⟩],
 [⟨15,194,7720,7720,97742817304,1,1⟩,⟨195,197,7760,7840,104908382489,1,1⟩],
 [⟨15,193,7680,7680,100932457213,1,1⟩,⟨194,197,7720,7840,108476173839,1,1⟩],
 [⟨15,192,7640,7640,104155538254,1,1⟩,⟨193,197,7680,7840,112117615779,1,1⟩],
 [⟨16,191,7600,7600,107443506068,1,1⟩,⟨192,197,7640,7840,115832839256,1,1⟩],
 [⟨16,190,7560,7560,110729121560,1,1⟩,⟨191,197,7600,7840,119621939736,1,1⟩],
 [⟨16,189,7520,7520,113809506709,1,1⟩,⟨190,197,7560,7840,123484980066,1,1⟩],
 [⟨17,188,7480,7480,116397324893,1,1⟩,⟨189,197,7520,7840,127421993106,1,1⟩],
 [⟨17,187,7440,7440,118925768683,1,1⟩,⟨188,197,7480,7840,131432984150,1,1⟩],
 [⟨17,192,7640,7640,128787729574,1,1⟩,⟨193,197,7680,7840,139997122702,1,1⟩],
 [⟨18,190,7560,7560,131134560845,1,1⟩,⟨191,197,7600,7840,144221890986,1,1⟩],
 [⟨18,189,7520,7520,133825514888,1,1⟩,⟨190,197,7560,7840,148350284867,1,1⟩],
 [⟨18,188,7480,7480,136520099394,1,1⟩,⟨189,197,7520,7840,151502803041,1,1⟩],
 [⟨19,186,7400,7400,138822941185,1,1⟩,⟨187,197,7440,7840,154624538766,1,1⟩],
 [⟨19,185,7360,7360,141509171543,1,1⟩,⟨186,197,7400,7840,157839524600,1,1⟩],
 [⟨19,183,7280,7280,143708815912,1,1⟩,⟨184,197,7320,7840,161024437919,1,1⟩],
 [⟨20,182,7240,7240,146448006965,1,1⟩,⟨183,197,7280,7840,164302950849,1,1⟩],
 [⟨20,180,7160,7160,148605574997,1,1⟩,⟨181,197,7200,7840,167552069490,1,1⟩],
 [⟨20,179,7120,7120,151266145538,1,1⟩,⟨180,197,7160,7840,170895051052,1,1⟩],
 [⟨21,177,7040,7040,153440654547,1,1⟩,⟨178,197,7080,7840,174209285441,1,1⟩],
 [⟨21,175,6960,6960,155519549872,1,1⟩,⟨176,197,7000,7840,177556439364,1,1⟩],
 [⟨21,74,3993,3993,115321698463,1,1⟩,⟨75,183,7280,7280,166706533963,1,1⟩,⟨184,197,7320,7840,181545895445,1,1⟩],
 [⟨22,74,4059,4059,119018297953,1,1⟩,⟨75,181,7200,7200,168855769870,1,1⟩,⟨182,197,7240,7840,184958264062,1,1⟩],
 [⟨22,35,4125,4125,105540616386,1,1⟩],
 [⟨22,33,4191,4191,107873101321,1,1⟩],
 [⟨23,30,4257,4257,109776067098,1,1⟩],
 [⟨23,28,4323,4323,112112690661,1,1⟩],
 [⟨23,26,4389,4389,114457447632,1,1⟩],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 []
]
theorem screened:screenScan 3 npy5=true:=by decide+kernel
end Aster71.Tests
end
end
section
set_option linter.all false
set_option Elab.async false
/-!
The graph of the fourth derivative gives a second chart on each regular
surface. This file works in the original chart. A graph cut that exceeds
its budget supplies a curve with half the graph threshold in this chart
and a string of vanishing derivatives of the shifted determinant. These are
the only two inputs needed from the graph in the curve argument.
-/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Trace
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E]{P I:Ideal (MvPolynomial Coord E)}
 {R H:MvPolynomial Coord E}{s v l r:ℕ}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
 {B:Box Coord}{j:K→ Coord→E}{T:Finset K}
theorem midgraph_window{a b:ℚ}{m:ℕ}
  (ha:0<a)(ha':a≤1913000)(hm:a≤251*m)
  (hb:40000≤b)(hb':b≤4180*a):
  ∃n c k j:ℕ,2*n≤k*109∧k+j≤42000∧j≤33335∧c≤ m∧c≤n/4 ∧
   (n:ℚ)*a<j*b∧((n:ℚ)*b+1<c*(n:ℚ)^2/3 ∨
    c≤n/20∧(n:ℚ)*b+1<19*c*(n:ℚ)^2/40):=by
 by_cases hhi:1800*a≤b
 · refine⟨2220000,min m 111000,40740,1260,by decide,by decide,by decide,
    min_le_left _ _,by omega,?_,?_⟩
   · push_cast;linarith
   right
   refine⟨by omega,?_⟩
   rcases le_total m 111000 with h|h
   · rw[min_eq_left h];push_cast;linarith
   rw[min_eq_right h];push_cast;linarith
 by_cases hmid:625*a≤b
 · refine⟨1000000,min m 50000,18400,1700,by decide,by decide,by decide,
    min_le_left _ _,by omega,?_,?_⟩
   · push_cast;linarith
   right
   refine⟨by omega,?_⟩
   rcases le_total m 50000 with h|h
   · rw[min_eq_left h];push_cast;linarith
   rw[min_eq_right h];push_cast;linarith
 let t:=min 118000 ⌊8330*b/a⌋₊
 have ht:t≤118000:=min_le_left _ _
 have hta:(t:ℚ)*a≤8330*b:=
  (le_div_iff₀ ha).mp ((Nat.cast_le.mpr (min_le_right _ _)).trans
   (Nat.floor_le (by have:0<b:=(by linarith);positivity)))
 have hlo:174≤(t:ℚ):=by
  have hh:(174:ℚ)≤8330*b/a:=(le_div_iff₀ ha).mpr (by linarith)
  exact_mod_cast (le_min (by decide:174≤118000) (Nat.le_floor hh))
 have hm':3*b+3<4*(t:ℚ)*m∧3*b+3<4*(t:ℚ)*t:=by
  have hx:=mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α:=ℚ) t)
  rcases le_total 118000 ⌊8330*b/a⌋₊ with hh|hh
  · have he:(t:ℚ)=118000:=by rw[show t=118000 from min_eq_left hh];norm_num
    rw[he] at hx ⊢
    constructor<;>linarith
  have hh':=(div_lt_iff₀ ha).mp (Nat.lt_floor_add_one (8330*b/a))
  rw[show ⌊8330*b/a⌋₊ = t from (min_eq_right hh).symm] at hh'
  have hta':=mul_le_mul_of_nonneg_left ha' (Nat.cast_nonneg (α:=ℚ) t)
  have ht':=mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg (α:=ℚ) t)
  constructor<;>linarith
 refine⟨4*t,min m t,8665,33335,by omega,by decide,by decide,min_le_left _ _,by omega,?_,?_⟩
 · push_cast;linarith
 left
 have hc:3*b+3<4*(t:ℚ)*(min m t:ℕ):=by
  rcases le_total m t with h|h
  · rw[min_eq_left h];exact hm'.1
  rw[min_eq_right h];exact hm'.2
 rw[Nat.cast_mul,Nat.cast_ofNat]
 linarith only[hlo,mul_lt_mul_of_pos_left hc (show(0:ℚ)<t by linarith)]
theorem midgraph_tangent_mid[CharP E 2130706433][Infinite E](h:Trace B P T j l s v r)
  (hc:Controlled B D T j s v)(hi:I.IsPrime)(hd:dim I=2)
  (hip:I≤P)(ht:Tangent D I)(hr:Prime R)(hm:R∈I)
  (hr':pderiv 3 R≠0)(h₀:R.totalDegree≤251)
  (hh:H∈I)(hh':pderiv 3 H∉I)
  (ha:affineDegree I≤1913000)
  (hz:40000≤affineDegree P)(hx:affineDegree P≤4180*affineDegree I)
  (hs:109≤ s)(hv:109≤v)(hf:42000≤r):Tangent D P:=by
 have he:=Projection.base_dim hi hd hh hh'
 have hb:(Projection.base I).IsPrime:=Ideal.comap_isPrime _ _
 obtain⟨p,hp,hp'⟩:=Projection.prime_surface hb he
 have hp₀:Projection.lower E p∈I:=by
  change p∈Projection.base I
  rw[hp'];exact Ideal.mem_span_singleton_self _
 have hp₁:Projection.lower E p≠0:=
  (map_ne_zero_iff _ (rename_injective Fin.castSucc (Fin.castSucc_injective 3))).mpr hp.ne_zero
 have hbound:affineDegree I≤251*p.totalDegree:=by
  apply(joint_degree hd hr hm (Projection.independent hp₁ (Projection.lower_degree3 _) hr') hp₀).trans
  exact mul_le_mul (by exact_mod_cast h₀) (Nat.cast_le.mpr (totalDegree_rename_le _ _))
   (by positivity) (by norm_num)
 obtain⟨n,c,k,j₁,hn,hkj,hj,hm',hn',ht',hspace⟩:=
  midgraph_window (affineDegree_pos hi.ne_top) ha hbound hz hx
 have hne:T.Nonempty:=by
  by_contra hh
  rw[not_nonempty_iff_eq_empty] at hh
  apply h.excess
  exact load_unit h.dim_eq (by rw[hh,card_empty,Nat.cast_zero];positivity)
 obtain⟨z,hz⟩:=hne
 have hsmall:=curve_section_bound h.prime h.dim_eq (h.sites z hz) n
 have hlarge:(n:ℚ)*affineDegree P+1 <
   (affineHilbertFunction (Ideal.span {p}) n:ℚ):=by
  rcases hspace with h₀|⟨hd₀,h₀⟩
  · exact h₀.trans_le (section_min hp.ne_zero (Nat.cast_le.mpr hm') hn')
  exact h₀.trans_le (section_deep hp.ne_zero (Nat.cast_le.mpr hm') hd₀)
 rw[affineDegree,show(affineHilbertPolynomial P).natDegree=1 from h.dim_eq] at hlarge
 norm_num[Nat.factorial] at hlarge
 rw[←hp'] at hlarge
 have hrank:=((Nat.cast_le.mpr (Projection.base_bound P n):
   (affineHilbertFunction (Projection.base P) n:ℚ)≤affineHilbertFunction P n).trans
   hsmall).trans_lt hlarge
 have hsub:Projection.base I≤Projection.base P:=fun _ hg=>hip hg
 obtain⟨g,hg,hg',hdg⟩:=shrink_section hsub (Nat.cast_lt.mp hrank)
 let L:=Projection.lower E g
 have hdg':L.totalDegree≤n:=(totalDegree_rename_le _ _).trans hdg
 have hcost:Tariff B s v L k:=by
  have hk:2*n≤k*s:=hn.trans (Nat.mul_le_mul_left k hs)
  have hk':2*n≤k*v:=hn.trans (Nat.mul_le_mul_left k hv)
  constructor
  · rw[h.speeds.first]
    exact WeightCap.of_total (by omega)
  rw[h.speeds.second]
  have hcap:WeightCap (fun i:Fin 3=>i.val) (g.totalDegree*2) g:=
   weight_ordinary (k:=2) (fun i:Fin 3=>show i.val≤2 by omega) g
  apply(hcap.mono (show g.totalDegree*2≤k*v by omega)).substitute (Projection.lower E).toRingHom
  · intro x
    change WeightCap Fin.val 0 (rename Fin.castSucc (C (σ:=Fin 3) x))
    rw[rename_C];exact WeightCap.const _
  intro i
  change WeightCap Fin.val i.val (rename Fin.castSucc (MvPolynomial.X (R:=E) i))
  rw[rename_X];exact WeightCap.var _
 have hc':Still D P j₁ L:=h.still hcost (t:=1) Dp (by omega)
  (fun z hz=>thick_one.mpr (h.sites z hz L hg)) hc.samples hc.deriv
 apply trace_tangent hi hd hip h.prime h.dim_eq ht (show L∉I from hg') hc' (by omega)
 exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hdg')
  (affineDegree_pos hi.ne_top).le) ht'
end Aster71.Trace
end
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 950000
set_option maxRecDepth 13500
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Trace
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E]{P:Ideal (MvPolynomial Coord E)}
 {F G:MvPolynomial Coord E}{s v l r:ℕ}{i:Coord}{w:Set Coord}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
 {B:Box Coord}{j:K→ Coord→E}{T:Finset K}
theorem midgraph_tangent_small [CharP E 2130706433] (h : Trace B P T j l s v r)
    (hc : Controlled B D T j s v) (hz : affineDegree P ≤ 40000)
    (hs : 109 ≤ s) (hv : 109 ≤ v) (hf : 42000 ≤ r) (hl : l ≤ r)
    (hj : Set.InjOn (fun z => j z 0) (T : Set K)) : Tangent D P := by
  have hmany : 1 < T.card := by
    by_contra! h'
    apply h.excess
    have he : 1 ≤ (r:ℚ)/l := by
      rw [le_div_iff₀ (by exact_mod_cast h.speeds.pos),one_mul]
      exact_mod_cast hl
    exact load_unit h.dim_eq ((show (T.card:ℚ) ≤ 1 by exact_mod_cast h').trans he)
  obtain ⟨x,hx,y,hy,hne⟩ := Finset.one_lt_card.mp hmany
  have hm : j x 0 ≠ j y 0 := fun he => hne (hj hx hy he)
  have hu : ∀ w : Finset Coord, ∀ g ∈ supported E (insert 0 (w:Set Coord)), g ∈ P → D g ∈ P := by
    intro w
    induction w using Finset.induction_on with
    | empty =>
      intro g hg hgp
      rw [Finset.coe_empty,show insert (0:Coord) (∅ : Set Coord) = {0} by ext; simp] at hg
      rw [base_vanish h.prime (h.sites _ hx) (h.sites _ hy) hm hg hgp,map_zero]
      exact Ideal.zero_mem _
    | @insert i w hi ih =>
      rw [coe_insert,Set.insert_comm]
      by_cases hed : i = 0
      · subst i
        simpa using ih
      let u := insert (0:Coord) (w:Set Coord)
      have hw₀ : (0:Coord) ∈ u := Set.mem_insert _ _
      have hi' : i ∉ u := by simp [u,hi,hed]
      obtain ⟨g,hg,hwg,hg₀,hdg⟩ := on_pair h.prime h.dim_eq (h.sites _ hx) hz hed
      obtain ⟨f,hf',hfw,hfd,hfp⟩ :=
        pair_rel h.prime (h.sites _ hx) (h.sites _ hy) hm hwg hg hg₀ hdg
      have hd := h.impose hc hf' (k:=2640) (n:=2) (by omega) (by omega) (by omega)
      have hh : f ∈ supported E (insert i u) :=
        supported_mono (Set.insert_subset_insert (Set.singleton_subset_iff.mpr hw₀)) hfw
      exact insert_variable h.prime ih hi' hh hf' hfp (hd 1 Dp)
  intro g hg
  exact hu univ g (mem_supported.mpr (by simp)) hg
end Aster71.Trace
end
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:Motion E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:Rate}{W:Coord→ℕ}{l:ℕ}
variable{D G:Ideal (MvPolynomial Coord E)}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 [Infinite E]
variable{U V:MvPolynomial Coord E}
theorem Trace.midgraph_long[CharP E 2130706433](h:Trace B₀ D T j₀ l s v₀ 42000)
  {i:Coord}(hjet:JetData f ι u d j₀ T i n)(h₀:M.value=0)
  (hreg:∀z∈T,M.Regular d (j₀ z))
  (h₁:M.Small B₀.S s)(h₂:M.Small B₀.T v₀)
  (hr:r.Valid b.d)(hn:2*r.x≤n)(hmax:r.surface≤75281)
  (hs:109≤ s)(hv:109≤v₀)(hs':s≤500)(hl:l≤35000)
  (hp:G.IsPrime)(hd:dim G=2)(hgd:affineDegree G≤1913000)(hle:G≤D)
  (ht:Tangent (M.differential d) G)
  (hU:Prime U)(hU':U∈G)(hU'':pderiv 3 U≠0)(hdeg:U.totalDegree≤251)
  (hR:R∈G)(hR':pderiv 3 R∉G)
  (hcheck:M.check d b ι u n r.x∉G)
  (hstill:Still (M.differential d) D (9005*(r.x-18817)) (M.check d b ι u n r.x)):
  M.check d b ι u n r.x∈D ∧
   Tangent (M.differential d) D:=by
 let H:=M.check d b ι u n r.x
 obtain⟨hb,hx,hx',_⟩:=hr.bounds
 change b.d≤18817 at hb
 have h':b.d≤r.x:=by omega
 have hfee:Tariff B₀ s v₀ H (r.wt b.d):=
  ⟨h₁.check _ _ _ _ h' hn,h₂.check _ _ _ _ h' hn⟩
 have hc:=Motion.controlled h₁ h₂ hreg
 have hc':=hr.charges.1
 change r.wt b.d<r.surface*(r.x-18817) at hc'
 generalize hδ:(18817:ℕ)=δ at hc' hb hstill
 let t:=r.x-δ
 have ht':0<t:=by unfold t;omega
 have hlen:9005*t<2130706433:=by unfold t;omega
 have hw:r.wt b.d≤75281*t:=
  hc'.le.trans (Nat.mul_le_mul_right t hmax)
 refine⟨by simpa using hstill 0 (by omega),?_⟩
 by_cases hz:affineDegree D≤40000
 · exact h.midgraph_tangent_small hc hz hs hv Dp (by omega) hjet.values
 by_cases hmid:affineDegree D≤4180*affineDegree G
 · exact h.midgraph_tangent_mid hc hp hd hle ht hU hU' hU'' hdeg hR hR' hgd
    (le_of_not_ge hz) hmid hs hv Dp
 refine trace_tangent hp hd hle h.prime h.dim_eq ht hcheck hstill hlen ?_
 have hcost:H.totalDegree≤9005*t*4180:=by
  have hh:=hfee.first
  rw[h.speeds.first] at hh
  exact(total_of_cap hh).trans ((Nat.mul_le_mul hw hs').trans (by omega))
 calc
  _≤((9005*t*4180:ℕ):ℚ)*affineDegree G:=
   mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcost) (affineDegree_nonneg _)
  _=((9005*t:ℕ):ℚ)*(4180*affineDegree G):=by push_cast;ring
  _<_:=mul_lt_mul_of_pos_left (lt_of_not_ge hmid) (by positivity)
end Aster71
end
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:Motion E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:Rate}{W:Coord→ℕ}{l:ℕ}
variable{D G:Ideal (MvPolynomial Coord E)}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 [Infinite E]
theorem Trace.midgraph_closed(h:Trace B₀ D T j₀ l s v₀ 42000)
  (hjet:JetData f ι (ν Polynomial.X) d j₀ T 3 n)
  (hlaw:R∈D)(hsep:pderiv 3 R∉D)
  (hreg:∀z∈T,(scalarMotion d R).Regular d (j₀ z))
  (hsp:(scalarMotion d R).Small B₀.T v₀)
  (htan:Tangent ((scalarMotion d R).differential d) D)
  (hsing:(scalarMotion d R).check d b ι (ν Polynomial.X) n r.x∈D)
  (haux:∃S∈D,active S 2∧ ∀z∈T,eval (j₀ z) (pderiv 2 S)≠0)
  (hι:ι=(lifted E).comp κ₀)(hd:NaturalDeriv k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hv:0<v₀)(hl:l≤35000)(h3:3∣l)(hi:B₀.T=Fin.val)
  (ha:∀i,l*v₀*B₀.S i≤B₀.a)(hb:l*v₀≤B₀.b)
  (hR:ShortEq k R)
  (hcut:Trace.Cut k D ((scalarMotion d R).differential d) ((scalarMotion d R).check d b ι (ν Polynomial.X) n r.x) 0):
  False:=by
 have hl':=h.speeds.pos
 obtain⟨F,inst,φ,rfl,hh⟩:=fraction_point D h.prime
 have hD:φ (scalarMotion d R).D≠0:=by
  have h₀:φ (pderiv 3 R)≠0:=hsep
  simpa only[scalarMotion,Implicit.motion,map_mul,mul_ne_zero_iff,and_self] using h₀
 obtain⟨δ,hδ⟩:=Orbit.exists_orbit hh htan hD (by rw[Aster71.scalar_rate,map_mul])
 have hm:∀a,φ (MvPolynomial.X 0)≠baseMap φ a:=by
  intro a ha'
  have hx:MvPolynomial.X 0-C a∈RingHom.ker φ:=by
   rw[RingHom.mem_ker,map_sub]
   exact sub_eq_zero.mpr ha'
  have he (z:K) (hz:z∈T):j₀ z 0=a:=by
   have h':=h.sites z hz _ hx
   rwa[aeval_eq_eval,eval_sub,eval_X,eval_C,sub_eq_zero] at h'
  have ht:T.card≤1:=card_le_one.mpr fun z hz y hy=>hjet.values hz hy
   ((he z hz).trans (he y hy).symm)
  refine h.excess (load_unit h.dim_eq ?_)
  rw[le_div_iff₀ (by positivity)]
  exact_mod_cast (show T.card*l≤42000 from
   (Nat.mul_le_mul_right l ht).trans (by omega))
 obtain⟨hd',hx,_⟩:=hr.bounds
 obtain⟨y,hy,hy',q,hq,hq'⟩:=hδ.pair (b:=b) hjet.constant hjet.unit
  hjet.char hjet.fresh hm (by omega:b.d<r.x) (by omega:2*r.x≤n)
  (RingHom.mem_ker.mp hsing)
 let g:Reconstruction φ b ι (ν Polynomial.X) (scalarMotion d R) d n r.x:=
  ⟨δ,hδ,hm,hh,y,hy,hy',q,hq,hq'⟩
 letI:=((baseMap φ).comp (lifted E:k →+* E)).toAlgebra
 have hbase:∀c:k,baseMap φ (lifted E c)=algebraMap k F c:=fun _=>rfl
 have hs:∀z∈T,Sees φ (scalarMotion d R) g.deriv (j₀ z):=by
  intro z _ A _ _ he
  exact point_le fun i=>he i (g.orbit.lower i)
 have hg:=g.covered (lifted E) hbase hjet rfl hreg hs h.sites
  hr.bounds.2.2.1 (by omega)
 let L:=(MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff
 have hp:0<L:=MvPolynomial.leadingCoeff_affineHilbertPolynomial_pos h.prime.ne_top
 have hu:Cap (coeffRank k g.A g.B) 1 (4*L):=by
  refine g.orbit_rank hbase hι hd hjet.fresh hchar hr hn hn' hsp
   (fun i hi'=>by rw[hi];omega) hv hlaw hR hcut h.dim_eq
   (e:=2*L) (by change L<2*L;linarith) ?_
  push_cast
  apply le_of_eq
  ring
 have he (z:K) (hz:z∈T):∃t,ReducedBy (RingHom.ker φ) (j₀ z) 1 t:=by
  obtain⟨S,hS,hA,hV⟩:=haux
  refine Trace.regular_curve h.prime h.dim_eq (h.sites z hz) hlaw ?_ hS hA (hV z hz)
  have hi':=(hreg z hz).unit
  change MvPolynomial.eval (j₀ z) (MvPolynomial.pderiv 3 R*MvPolynomial.pderiv 3 R)≠0 at hi'
  rw[map_mul] at hi'
  exact left_ne_zero_of_mul hi'
 have hm':=hg.mass h.prime h.dim_eq Dp he hu
  (b:=45*L) (by
   norm_num[Nat.factorial]
   linarith only[hp])
 apply h.excess
 refine cap_mono hm' (fun _=>le_rfl) ?_
 obtain⟨w,hw⟩:=h3
 have hw':0<w:=by omega
 have hbase':L*(w:ℚ)^1≤coeff (B₀.chart E) (RingHom.ker φ) 1:=by
  apply Box.grow_coeff hw' _ _ h.dim_eq
  · exact fun i=>(Nat.mul_le_mul_right _ (show w≤l*v₀ from
     (show w≤l by omega).trans (Nat.le_mul_of_pos_right l hv))).trans (ha i)
  intro i
  rw[hi,mul_comm]
  refine(Nat.mul_le_mul_right _ (show i.val≤3 by omega)).trans ?_
  rw[←hw]
  exact(Nat.le_mul_of_pos_right l hv).trans hb
 refine le_trans ?_ (mul_le_mul_of_nonneg_left hbase' (by positivity))
 rw[pow_one,div_mul_eq_mul_div,le_div_iff₀ (by positivity),hw]
 push_cast
 linarith only[show 0<L*(w:ℚ) by positivity]
end Aster71
end
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:Motion E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:Rate}{W:Coord→ℕ}{l:ℕ}
variable{D G:Ideal (MvPolynomial Coord E)}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 [Infinite E]
variable{U V:MvPolynomial Coord E}
variable{L:MvPolynomial Coord E}
theorem Trace.midgraph_absurd[CharP E 2130706433]
  (hjet:JetData f ι (ν Polynomial.X) d j₀ T 3 n)
  (he:Speeds B₀ l s v₀)(hι:ι=(lifted E).comp κ₀)(hd':NaturalDeriv k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hmax:r.surface≤75281)(hl:l≤35000)(h3:3∣l)(ha:l*v₀≤B₀.a)
  (hs:109≤ s)(hv:109≤v₀)(hs':s≤500)
  (hp:G.IsPrime)(hd:dim G=2)(hgd:affineDegree G≤1913000)
  (ht:Tangent ((scalarMotion d R).differential d) G)
  (h₁:(scalarMotion d R).Small B₀.S s)(h₂:(scalarMotion d R).Small B₀.T v₀)
  (hreg:∀z∈T,(scalarMotion d R).Regular d (j₀ z))
  (hU:Prime U)(hU':U∈G)(hU'':pderiv 3 U≠0)(hdeg:U.totalDegree≤251)
  (hR:R∈G)(hR':pderiv 3 R∉G)
  (hV:V∉Ideal.span {U})(hV':V∈G)
  (hRk:ShortEq k R)(hUk:ShortEq k U)(hVk:ShortEq k V)
  (hL:∀z∈T,eval (j₀ z) L≠0)
  (haux:∃S∈G,active S 2∧ ∀x,eval x L≠0→eval x (pderiv 2 S)≠0)
  (hsep:∀J:Ideal (MvPolynomial Coord E),J.IsPrime→dim J=2→R∈J →
   pderiv 3 R∉J→Tangent ((scalarMotion d R).differential d) J →
   U∈J→V∈J→ L∉J→J≤G)
  (hcheck:(scalarMotion d R).check d b ι (ν Polynomial.X) n r.x∉G)
  (hle:G≤D)(h:Trace B₀ D (incident D T j₀) j₀ l s v₀ 42000)
  (hstill:Still ((scalarMotion d R).differential d) D (9005*(r.x-18817))
   ((scalarMotion d R).check d b ι (ν Polynomial.X) n r.x)):
  False:=by
 let U₁:=incident D T j₀
 have hY:U₁⊆T:=incident_sub
 have hj:=hjet.sub hY (le_refl 3)
 have hex:=h.excess
 have hdim:=h.dim_eq
 have hy:U₁.Nonempty:=by
  by_contra! hh
  exact hex (load_unit hdim (by change (U₁.card:ℚ)≤_;rw[hh,card_empty,Nat.cast_zero];positivity))
 obtain⟨y,hy⟩:=hy
 have hz:=h.sites y hy
 have hrd:pderiv 3 R∉D:=by
  intro h'
  have hu:eval (j₀ y) (pderiv 3 R*pderiv 3 R)≠0:=(hreg y (hY hy)).unit
  rw[map_mul,←aeval_eq_eval,hz _ h',zero_mul] at hu
  exact hu rfl
 have hld:L∉D:=fun h'=>hL _ (hY hy) (by rw[←aeval_eq_eval];exact hz _ h')
 have hreg':=fun z hz=>hreg z (hY hz)
 obtain⟨hc,hc'⟩:=h.midgraph_long hj rfl hreg' h₁ h₂ hr (by omega) hmax hs hv hs' hl hp hd hgd hle
  ht hU hU' hU'' hdeg hR hR' hcheck hstill
 obtain⟨Z₀,hZ,hZ',hZ''⟩:=haux
 refine h.midgraph_closed hj (hle hR) hrd hreg' h₂ hc' hc
  ⟨Z₀,hle hZ,hZ',fun z hz=>hZ'' _ (hL z (hY hz))⟩ hι hd' hchar hr hn hn'
  he.index hl h3 he.second (by intro i;rwa[he.first,mul_one]) he.vertical hRk ?_
 intro J hjp hjd hgen hcheck' hjt
 have hju:=hgen _ (hle hU') hUk
 have hjv:=hgen _ (hle hV') hVk
 have hjdim:=prime_second hU hju hV hjv
 by_contra! hdim'
 have hjg:=hsep J hjp (by omega) (hgen _ (hle hR) hRk) (fun h'=>hrd (hjd h'))
  hjt hju hjv (fun h'=>hld (hjd h'))
 exact hcheck (hjg hcheck')
end Aster71
end
/- Tangency at the lower surface threshold for the derivative graph. A
   degree-200 split lets us use 10000 derivative steps on both branches. -/
noncomputable section
namespace Aster71
set_option backward.isDefEq.respectTransparency false
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical
local notation "Coord" => Fin 4
variable{E:Type} [Field E]{d:Derivation ℤ E E}
 {n b s v l w p:ℕ}{Q:MvPolynomial Coord E}{x:Coord→E}{i:Coord}
 {f:Family}{ι:K →+* E}{u:E}{j:K→ Coord→E}
 {T S:Finset K}{B:Box Coord}{r:Rate}{basis:f.Basis}
 {P:Ideal (MvPolynomial Coord E)}
variable{R:MvPolynomial Coord E}{c:ℚ}{m:ℕ}
variable{H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
theorem Heavy.midgraph_scalar_tangent[CharP E p][Infinite E]
  (h:Heavy B P T j s v l c m)(hs:Speeds B l s v)(hc:Controlled B D T j s v)
  (hp:10000<p)(hr:35000≤ m)
  (hH:H∈P)(hH':pderiv 3 H∉P)(hb:H.totalDegree≤251)
  (hD:D H∈Ideal.span {H})
  (haux:∀Q∈P,Prime Q→Q∣H→pderiv 3 Q∉P →
   ∃F,F∉Ideal.span {Q}∧F.totalDegree≤7619∧ ∀z∈T,eval (j z) F=0):
  Tangent D P:=by
 have ht:=(Tangent.principal hD).inside ((Ideal.span_singleton_le_iff_mem _).mpr hH)
  (Ideal.mem_span_singleton_self H) 10000
 obtain⟨Q,hq,hq',hd,hq₁,hq₂⟩:=regular_factor h.prime hH hH' ht
 have h₀:H≠0:=by rintro rfl;exact hH' (by simp)
 have hb':=(totalDegree_le_of_dvd_of_isDomain hd h₀).trans hb
 by_cases he:affineDegree P≤200
 · apply Tangent.low h.prime h.dim_eq hq' hq hq₁ hq₂ hp (by omega)
   intro F hf hf'
   have hl:F.totalDegree≤200:=by exact_mod_cast hf'.trans he
   exact h.impose hs hc (fun z hz=>by rw[←aeval_eq_eval];exact h.sites z hz F hf) (by omega)
 obtain⟨F,hf,hf',hfv⟩:=haux Q hq hq' hd hq₁
 have t:=h.impose hs hc hfv (n:=10000) (by omega)
 apply Tangent.test h.prime h.dim_eq hq' hf hq₂ t hp
 have h₁:(Q.totalDegree:ℚ)≤251:=by exact_mod_cast hb'
 have h₂:(F.totalDegree:ℚ)≤7619:=by exact_mod_cast hf'
 have h₃:=mul_le_mul h₁ h₂ (by positivity) (by positivity)
 norm_num
 linarith only[h₃,he]
theorem Heavy.midgraph_implies_tangent[CharP E p][Infinite E]
  (h:Heavy B P T j s v l c m)(hs:Speeds B l s v)(hp:10000<p)
  (hr:35000≤ m)
  (hQ:Law Q 3 b w)(hb:2*(b-1)≤ s)(hw:2*(w-3)+1≤v)
  (hx:∀z∈T,Aligned d (j z) 3)
  (ha:∀z∈T,eval (j z) (pderiv 3 Q)≠0)
  (hH:Q∈P)(hH':pderiv 3 Q∉P)(bmax:b≤251)
  (hR:R∈P)(hR':Prime R)(hR'':R.totalDegree≤251)
  (haux:∃F,F∉Ideal.span {R}∧F.totalDegree≤7619 ∧
   ∀z∈T,eval (j z) F=0):
  Tangent ((scalarMotion d Q).differential d) P:=by
 have hv (z:K) (hz:z∈T):eval (j z) Q=0:=by
  rw[←aeval_eq_eval];exact h.sites z hz Q hH
 refine h.midgraph_scalar_tangent hs (hQ.controlled hs hb hw hx hv ha) hp hr hH hH'
  (hQ.ordinary.trans bmax) (by rw[scalar_fixed];exact Ideal.zero_mem _) ?_
 intro F _ hF _ _
 by_cases hd:F∣R
 · obtain⟨L,hL,hL',hs⟩:=haux
   have hd':R∣F:=(hF.irreducible.associated_of_dvd hR'.irreducible hd).symm.dvd
   exact⟨L,fun he=>hL (Ideal.mem_span_singleton.mpr (hd'.trans
    (Ideal.mem_span_singleton.mp he))),hL',hs⟩
 exact⟨R,fun he=>hd (Ideal.mem_span_singleton.mp he),hR''.trans Dp,
  fun z hz=>by rw[←aeval_eq_eval];exact h.sites z hz R hR⟩
end Aster71
end
/-!
Apply the graph cut on the regular component. The two exceptional loci use
the old curve estimate. The preliminary tangency test costs 35000 on this
chart. All the geometric work specific to the new chart is isolated in the
hypothesis MidCut of JetData.midgraph_reduced.
-/
set_option maxHeartbeats 1500000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:Motion E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:Rate}{W:Coord→ℕ}{l:ℕ}
variable{D G:Ideal (MvPolynomial Coord E)}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{Z₀:MvPolynomial Coord (Polynomial k)}{w₀ h₀:ℕ}
theorem PolyBox.midgraph_short(h:PolyBox k w₀ R)
  (hw:w₀≤1100000000)(ht:R.totalDegree≤251):ShortEq k R:=by
 obtain⟨F,rfl,hF⟩:=h.descent
 have hf:F.support=(MvPolynomial.map ν F).support:=
  (support_map_of_injective _ (IsFractionRing.injective ..)).symm
 have hm (i) (hi:i∈F.support):Finsupp.degree i≤251:=
  (le_totalDegree (hf ▸ hi)).trans ht
 refine⟨F,1004,1150000000,⟨?_,?_⟩,by decide,rfl⟩
 · intro i hi
   have he:=hm i hi
   have hw':=hF i
   omega
 · intro i hi
   have ht':WeightCap Fin.val (251*3) (MvPolynomial.map ν F):=
    (weight_ordinary (k:=3) (fun j:Coord=>by omega) _).mono
     (Nat.mul_le_mul_right _ ht)
   have hx:=ht' i (hf ▸ hi)
   have hdeg:=hm i hi
   omega
theorem Derived.midgraph_short(h:Derived d R S)(hd:NaturalDeriv k d)
  (hR:PolyBox k w₀ R)(hw:w₀≤1100000000)(ht:R.totalDegree≤251):
  ShortEq k S:=(h.polyBox hd hR).midgraph_short hw (h.total ht)
end Aster71
end
section GraphGuardProof
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical
local notation "Coord" => Fin 4
variable{E:Type} [Field E]{d:Derivation ℤ E E}
 {n b s v l w p:ℕ}{Q:MvPolynomial Coord E}{x:Coord→E}{i:Coord}
 {f:Family}{ι:K →+* E}{u:E}{j:K→ Coord→E}
 {T S:Finset K}{B:Box Coord}{r:Rate}{basis:f.Basis}
 {P:Ideal (MvPolynomial Coord E)}
variable{F:Type} [Field F]{φ:MvPolynomial Coord E →+* F}{c:ℚ}{m:ℕ}
structure MidStable(P:Ideal (MvPolynomial Coord E)) (S:Finset K)
  (basis:f.Basis)(ι:K →+* E)(u:E)(d:Derivation ℤ E E)
  (j:K→ Coord→E)(n:ℕ)(r:Rate)(B:Box Coord)(l s v:ℕ)
  (Q:MvPolynomial Coord E):Prop where
 heavy:Heavy B P S j s v l ((r.c+1:ℚ)/l) 35000
 jets:JetData f ι u d j S 3 n
 law:Q∈P
 sep:pderiv 3 Q∉P
 regular:∀z∈S,(scalarMotion d Q).Regular d (j z)
 speed₁:(scalarMotion d Q).Small B.S s
 speed₂:(scalarMotion d Q).Small B.T v
 tangent:Tangent ((scalarMotion d Q).differential d) P
 singular:(scalarMotion d Q).check d basis ι u n r.x∈P
theorem MidStable.reconstruct(h:MidStable P T basis ι u d j n r B l s v Q)
  (hr:r.Valid basis.d)(hn:2*r.x≤n)(hl:l≤r.c)(ht:l≤35000):
  ∃(F:Type) (_:Field F) (φ:MvPolynomial Coord E →+* F),P=RingHom.ker φ ∧
   Nonempty (Reconstruction φ basis ι u (scalarMotion d Q) d n r.x):=by
 obtain⟨F,inst,φ,rfl,hh⟩:=fraction_point P h.heavy.prime
 have hD:φ (scalarMotion d Q).D≠0:=by
  have h₀:φ (pderiv 3 Q)≠0:=h.sep
  simpa only[scalarMotion,Implicit.motion,map_mul,mul_ne_zero_iff,and_self] using h₀
 obtain⟨δ,hδ⟩:=Orbit.exists_orbit hh h.tangent hD (by rw[Aster71.scalar_rate,map_mul])
 have hl':=h.heavy.scale
 have h₁:1≤(r.c+1:ℚ)/l:=by
  rw[le_div_iff₀ (by positivity),one_mul]
  exact_mod_cast (show l≤r.c+1 by omega)
 have h₂:1≤(35000:ℚ)/l:=by rw[le_div_iff₀ (by positivity),one_mul];exact_mod_cast ht
 have hm:=h.heavy.moving (one_le_mul_of_one_le_of_one_le h₁ h₂) h.jets.values
 obtain⟨hd,hx,_⟩:=hr.bounds
 obtain⟨y,hy,hy',q,hq,hq'⟩:=hδ.pair (b:=basis) h.jets.constant h.jets.unit
  h.jets.char h.jets.fresh hm (by omega:basis.d<r.x) hn (RingHom.mem_ker.mp h.singular)
 exact⟨F,inst,φ,rfl,⟨⟨δ,hδ,hm,hh,y,hy,hy',q,hq,hq'⟩⟩⟩
end Aster71
end
end GraphGuardProof
noncomputable section
namespace Aster71
set_option backward.isDefEq.respectTransparency false
open Polynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:Motion E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:Rate}{W:Coord→ℕ}{l:ℕ}
variable{D G:Ideal (MvPolynomial Coord E)}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 [Infinite E]
set_option maxHeartbeats 1500000
set_option maxRecDepth 14000
theorem midgraph_scale_price(c r l q v:ℕ)(L C₀:ℚ)
  (hc:95000≤c)(hr:35000≤r)(hl:0<l)
  (hs:l=3*q)(hv:0<v)(hp:0<L)(he:L*((q*v:ℕ):ℚ)^2≤C₀):
  30000000*v*L≤((c+1:ℚ)/l)*(r/l)*C₀:=by
 apply le_trans _ (mul_le_mul_of_nonneg_left he (by positivity:
   0≤((c+1:ℚ)/l)*(r/l)))
 rw[div_mul_div_comm,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
 rw[hs]
 push_cast
 have hc':(95000:ℚ)≤c:=by exact_mod_cast hc
 have hr':(35000:ℚ)≤r:=by exact_mod_cast hr
 have hv':(1:ℚ)≤v:=by exact_mod_cast (show 1≤v from hv)
 have hh:(270000000:ℚ)≤(c+1:ℚ)*r*v:=
  calc
   _≤(95000:ℚ)*35000*1:=by norm_num
   _≤_:=mul_le_mul (mul_le_mul (by linarith only[hc']) hr'
     (by norm_num) (by positivity)) hv' (by norm_num) (by positivity)
 calc
  _=270000000*(L*q^2*v):=by ring
  _≤((c+1:ℚ)*r*v)*(L*q^2*v):=mul_le_mul_of_nonneg_right hh (by positivity)
  _=_:=by ring
theorem MidStable.closed(h:MidStable D T b ι (ν Polynomial.X) d j₀ n r B₀ l s v₀ R)
  (hι:ι=(lifted E).comp κ₀)(hd:NaturalDeriv k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hv:0<v₀)(hl:l≤35000)(h3:3∣l)(hi:B₀.T=Fin.val)
  (ha:∀i,l*v₀*B₀.S i≤B₀.a)(hb:l*v₀≤B₀.b)
  (hR:ShortEq k R)
  (hcut:ChartBound k D ((scalarMotion d R).check d b ι (ν Polynomial.X) n r.x) 1):
  False:=by
 have hc:=hr.bounds.2.2.2.1
 have ht:35000≤35000:=by decide
 obtain⟨F,inst,φ,rfl,⟨g⟩⟩:=h.reconstruct hr (by omega) (by omega) (by omega)
 letI:=((baseMap φ).comp (lifted E:k →+* E)).toAlgebra
 have hbase:∀c:k,baseMap φ (lifted E c)=algebraMap k F c:=fun _=>rfl
 have hs:∀z∈T,Sees φ (scalarMotion d R) g.deriv (j₀ z):=by
  intro z _ A _ _ he
  exact point_le fun i=>he i (g.orbit.lower i)
 have hg:=g.covered (lifted E) hbase h.jets rfl h.regular hs h.heavy.sites
  hr.bounds.2.2.1 (by omega)
 let L:=(MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff
 have hp:0<L:=MvPolynomial.leadingCoeff_affineHilbertPolynomial_pos h.heavy.prime.ne_top
 have hu:Cap (coeffRank k g.A g.B) 2 (204000*v₀*L):=by
  refine g.scalar_rank hbase hι hd h.jets.fresh hchar hr hn hn' h.speed₂
   (fun i hi'=>by rw[hi];omega) hv h.law hR hcut h.heavy.dim_eq
   (e:=2*L) (by change L<2*L;linarith) ?_
  push_cast
  apply le_of_eq
  ring
 have he (z:K) (hz:z∈T):∃t,ReducedBy (RingHom.ker φ) (j₀ z) 2 t:=by
  apply regular_two h.heavy.prime h.heavy.dim_eq (h.heavy.sites z hz) h.law
  have hi':=(h.regular z hz).unit
  change MvPolynomial.eval (j₀ z) (MvPolynomial.pderiv 3 R*MvPolynomial.pderiv 3 R)≠0 at hi'
  rw[map_mul] at hi'
  exact left_ne_zero_of_mul hi'
 have hm:=hg.mass h.heavy.prime h.heavy.dim_eq Dp he hu
  (b:=30000000*v₀*L) (by
   norm_num[Nat.factorial]
   linarith only[show 0<(v₀:ℚ)*L by positivity])
 apply h.heavy.excess
 refine cap_mono hm (fun _=>le_rfl) ?_
 have hl':=h.heavy.scale
 obtain⟨q,hq⟩:=h3
 have hq':0<q:=by omega
 apply midgraph_scale_price _ _ _ q _ _ _ hc ht hl' hq hv hp
 apply Box.grow_coeff (by positivity) _ _ h.heavy.dim_eq
 · exact fun i=>(Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega:q≤l))).trans (ha i)
 · intro i
   rw[hi,mul_comm (q*v₀)]
   refine(Nat.mul_le_mul_right _ (show i.val≤3 by omega)).trans ?_
   rwa[←mul_assoc,←hq]
end Aster71
end
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Shadow
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E]{P J:Ideal (MvPolynomial Coord E)}
 {R F G Q:MvPolynomial Coord E}{B:Box Coord}
 {d:Derivation ℤ E E}{s v b w l:ℕ}
theorem midgraph_separate[Infinite E][CharP E 2130706433]
  (hp:P.IsPrime)(hd:dim P=2)(hm:R∈P)(hr:pderiv 3 R∉P)
  (ht:Tangent ((scalarMotion d R).differential d) P)
  (he:Speeds B l s v)(hs:109≤ s)(hmax:s≤500)(hv:109≤v)
  (hq:Prime Q)(ha:3∈Q.vars)(hl:Law Q 3 b w)
  (hb:2*(b-1)≤ s)(hb':b≤251)(hw:w≤64)(hws:33*v≤20*s+19)(hwv:2*(w-3)+1≤v)
  (hF:F∉Ideal.span {Q})(hF':F.totalDegree≤7619)(hfw:WeightCap Fin.val 3284 F)
  (hqp:Q∈P)(hfp:F∈P):
  ∃L∉P,Tariff B s v L 1900 ∧
   (∃g∈P,active g 2∧ ∀x,eval x L≠0→eval x (pderiv 2 g)≠0) ∧
   ∀J:Ideal (MvPolynomial Coord E),
   J.IsPrime→dim J=2→R∈J→pderiv 3 R∉J →
   Tangent ((scalarMotion d R).differential d) J →
   Q∈J→F∈J→ L∉J→J≤P:=by
 have hu:0<Q.degreeOf (Fin.last 3):=Nat.pos_of_ne_zero (mem_vars_iff_degreeOf_ne_zero.mp ha)
 have hn:=exact_elim hq hu hF
 have pd:=Projection.base_dim hp hd hm hr
 have pp:(Projection.base P).IsPrime:=Ideal.comap_isPrime _ _
 obtain⟨L,hL,hL',hsep⟩:=remove pp pd hn
 have hq':WeightCap Fin.val w Q:=hl.index
 have h₁:=order_cap hq'
 have h₂:=order_cap hfw
 change (roll E 3 Q).natDegree*3≤w at h₁
 change (roll E 3 F).natDegree*3≤3284 at h₂
 have hfull:Tariff B s v (Projection.lower E ((roll E 3 Q).resultant (roll E 3 F))) 1900:=by
  refine⟨?_,?_⟩
  · rw[he.first]
    apply charge (WeightCap.of_total hl.ordinary) (WeightCap.of_total hF') hn (dvd_refl _)
    have:=Nat.mul_le_mul_right b (show(roll E 3 F).natDegree≤1094 by omega)
    omega
  · rw[he.second]
    apply charge hq' hfw hn (dvd_refl _)
    have:=Nat.mul_le_mul_right w (show(roll E 3 F).natDegree≤1094 by omega)
    omega
 have hm':(roll E 3 Q).resultant (roll E 3 F)∈Projection.base P:=eliminate hqp hu hfp
 obtain⟨a,heq⟩:=hL
 rw[heq] at hm' hn
 rw[heq,map_mul] at hfull
 have ha':Projection.lower E a∈P:=(pp.mem_or_mem hm').resolve_left hL'
 have hne:Projection.lower E a≠0:=
  (map_ne_zero_iff _ (rename_injective Fin.castSucc (Fin.castSucc_injective 3))).mpr
   (right_ne_zero_of_mul hn)
 have hne':Projection.lower E L≠0:=fun h=>hL' (show Projection.lower E L∈P by
  rw[h];exact Ideal.zero_mem _)
 have H:=hfull.first
 have K:=hfull.second
 rw[he.first] at H
 rw[he.second] at K
 have hd':=total_of_cap H
 have hw':weightedTotalDegree Fin.val (Projection.lower E L*Projection.lower E a)≤1900*v:=
  Finset.sup_le_iff.mpr K
 rw[totalDegree_mul_of_isDomain hne' hne] at hd'
 rw[weightedTotalDegree_mul _ _ _ hne' hne] at hw'
 obtain⟨g,hg,hU,hV,hj,hk⟩:=Trace.parameter hp hr ht ha' hne (Projection.lower_degree3 _)
  (by omega)
 refine⟨Projection.lower E L*pderiv 2 g,hp.mul_notMem hL' hV,⟨?_,?_⟩,⟨g,hg,hU,?_⟩,?_⟩
 · rw[he.first]
   exact WeightCap.of_total ((totalDegree_mul ..).trans (by omega))
 · rw[he.second]
   exact Finset.sup_le_iff.mp ((weightedTotalDegree_mul_le ..).trans (by omega))
 · intro x hx
   rw[map_mul] at hx
   exact right_ne_zero_of_mul hx
 intro J hj hjd hjr hjr' hjt hjq hjf hjl
 have pj:(Projection.base J).IsPrime:=Ideal.comap_isPrime _ _
 have heq':=hsep _ pj (Projection.base_dim hj hjd hjr hjr') (eliminate hjq hu hjf)
  (fun h=>hjl (Ideal.mul_mem_right _ _ h))
 exact Trace.transfer hp hj hr hjr' ht hjt heq' hg hU hV
end Aster71.Shadow
end
set_option maxHeartbeats 1250000
noncomputable section
namespace Aster71.Trace
theorem midgraph_costs{r:Rate}{l:ℕ}(hc:r.c+1≤117673):
  ((r.c+1:ℚ)/l)*(35000/l)≤4449438188/(l:ℚ)^2 ∧
  4225859488/(l:ℚ)^2+((r.c+1:ℚ)/l)*(1900/l)≤4449438188/(l:ℚ)^2 ∧
  4449438188/(l:ℚ)^2+((r.c+1:ℚ)/l)*(1/l)≤4449555861/(l:ℚ)^2:=by
 have hh:(r.c:ℚ)+1≤117673:=by exact_mod_cast hc
 rw[pow_two,div_mul_div_comm,div_mul_div_comm,div_mul_div_comm,←add_div,←add_div]
 refine⟨div_le_div_of_nonneg_right ?_ (by positivity),
  div_le_div_of_nonneg_right ?_ (by positivity),div_le_div_of_nonneg_right ?_ (by positivity)⟩
 all_goals linarith only[hh]
end Aster71.Trace
end
set_option maxHeartbeats 1500000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:Motion E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:Rate}{W:Coord→ℕ}{l:ℕ}
variable{D G:Ideal (MvPolynomial Coord E)}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 [Infinite E]
variable{U V:MvPolynomial Coord E}
variable{L:MvPolynomial Coord E}
variable{b₀ w₀ w₁:ℕ}
/-- Persistence on a curve forced by a cut on the derivative graph. -/
def MidCut(B₀:Box Coord)(j₀:K→ Coord→E)(l s v₀:ℕ)
  (d:Derivation ℤ E E)(b:f.Basis)(ι:K →+* E)(u:E)(n:ℕ)(r:Rate):Prop:=
 ∀(R:MvPolynomial Coord E) (b₀ w₁:ℕ) (G:Ideal (MvPolynomial Coord E)) (T:Finset K),
  Law R 3 b₀ w₁→2*(b₀-1)≤ s→2*(w₁-3)+1≤v₀ →
  G.IsPrime→dim G=2→pderiv 3 R∉G →
  (∀z∈T,j₀ z∈zeroLocus E G) →
  (∀z∈T,eval (j₀ z) (pderiv 3 R)≠0) →
  (∀z∈T,(scalarMotion d R).Regular d (j₀ z)) →
  JetData f ι u d j₀ T 3 n →
  (scalarMotion d R).check d b ι u n r.x∉G →
  ¬ Cap (load G T j₀ (fun _=>1)) 2 ((4225859488/(l:ℚ)^2)*coeff (B₀.chart E) G 2) →
  ∃D,G≤D∧Trace B₀ D (incident D T j₀) j₀ l s v₀ 42000 ∧
   Still ((scalarMotion d R).differential d) D (9005*(r.x-18817))
    ((scalarMotion d R).check d b ι u n r.x)
theorem Trace.midgraph_trim[CharP E 2130706433]
  (hjet:JetData f ι (ν Polynomial.X) d j₀ T 3 n)
  (he:Speeds B₀ l s v₀)(hι:ι=(lifted E).comp κ₀)(hd':NaturalDeriv k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hmax:r.surface≤75281)(hl:l≤35000)(h3:3∣l)(ha:l*v₀≤B₀.a)
  (hs:109≤ s)(hv:109≤v₀)(hs':s≤500)
  (graph:MidCut B₀ j₀ l s v₀ d b ι (ν Polynomial.X) n r)
  (hh:Heavy B₀ G T j₀ s v₀ l ((r.c+1:ℚ)/l) 35000)
  (hU:Prime U)(hU':U∈G)(hi:3∈U.vars)
  (hu:Law U 3 b₀ w₀)(hb:2*(b₀-1)≤ s)(hb':b₀≤251)(hw:w₀≤64)(hws:33*v₀≤20*s+19)(hwv:2*(w₀-3)+1≤v₀)
  (hV:V∉Ideal.span {U})(hVd:V.totalDegree≤7619)(hVw:WeightCap Fin.val 3284 V)
  (hVz:∀z∈T,eval (j₀ z) V=0)
  (hR:R∈G)(hR':pderiv 3 R∉G)(hreg:∀z∈T,eval (j₀ z) (pderiv 3 R)≠0)
  (hLaw:Law R 3 b₀ w₁)(hw':2*(w₁-3)+1≤v₀)
  (hRk:ShortEq k R)(hUk:ShortEq k U)(hVk:ShortEq k V):
  Cap (load G T j₀ (fun _=>1)) 2 ((4449438188/(l:ℚ)^2)*coeff (B₀.chart E) G 2):=by
 have hc:r.c+1≤117673:=by have:=hr.tight;omega
 have h₁:(scalarMotion d R).Small B₀.S s:=by
  rw[he.first];exact hLaw.first he.ordinary hb
 have h₂:(scalarMotion d R).Small B₀.T v₀:=by
  rw[he.second];exact hLaw.second hw'
 have hreg' (z:K) (hz:z∈T):(scalarMotion d R).Regular d (j₀ z):=
  (hjet.aligned z hz).full_regular (by rw[←aeval_eq_eval];exact hh.sites z hz R hR) (hreg z hz)
 have hmem:V∈G:=hh.contains (he.ordinary_charge V)
  (t:=1) Dp (by omega)
  (fun z hz=>thick_one.mpr (by rw[aeval_eq_eval];exact hVz z hz))
 have hdeg:=hu.ordinary.trans hb'
 have ht:=hh.midgraph_implies_tangent he (p:=2130706433) Dp Dp
  hLaw hb hw' hjet.aligned hreg hR hR' hb' hU' hU hdeg ⟨V,hV,hVd,hVz⟩
 have hcheck:(scalarMotion d R).check d b ι (ν Polynomial.X) n r.x∉G:=by
  intro h'
  have hstable:MidStable G T b ι (ν Polynomial.X) d j₀ n r B₀ l s v₀ R:=
   ⟨hh,hjet,hR,hR',hreg',h₁,h₂,ht,h'⟩
  exact hstable.closed hι hd' hchar hr hn hn' he.index hl h3 he.second
   (by intro i;rwa[he.first,mul_one]) he.vertical hRk
   (chart_two hU' hUk hU hV hmem (Or.inl hVk))
 obtain⟨L,hL,hcost,haux,hsep⟩:=Shadow.midgraph_separate hh.prime hh.dim_eq hR hR' ht he hs hs' hv
  hU hi hu hb (by omega) hw hws hwv hV hVd hVw hU' hmem
 have hgd:affineDegree G≤1913000:=by
  refine(joint_degree hh.dim_eq hU hU' hV hmem).trans ?_
  exact_mod_cast (Nat.mul_le_mul hdeg hVd).trans (by decide:251*7619≤1913000)
 have hpd:=active_partial (hdeg.trans_lt (by decide:251<2130706433)) hi
 let Y₀:=T.filter (fun z=>eval (j₀ z) L≠0)
 have hy:Y₀⊆T:=filter_subset _ _
 have hj:=hjet.sub hy (le_refl 3)
 have hreg₁:=fun z hz=>hreg' z (hy hz)
 refine cap_mono ?_ (fun _=>le_rfl)
  (mul_le_mul_of_nonneg_right (midgraph_costs (l:=l) hc).2.1 (coeff_nonneg hh.dim_eq.le))
 refine hh.curves.discard (d:=2) hh.pos Dp le_rfl hh.prime hh.dim_eq hL
  (hcost.allowed he.pos he.horizontal he.vertical) ?_
 by_contra hex
 obtain⟨P,hle,htrace,hstill⟩:=graph R b₀ w₁ G Y₀ hLaw hb hw' hh.prime hh.dim_eq hR'
  (fun z hz=>hh.sites z (hy hz)) (fun z hz=>hreg z (hy hz)) hreg₁ hj hcheck hex
 exact Trace.midgraph_absurd hj he hι hd' hchar hr hn hn' hmax hl h3 ha hs hv hs' hh.prime hh.dim_eq hgd
  ht h₁ h₂ hreg₁ hU hU' hpd (by omega) hR hR' hV hmem hRk hUk hVk
  (L:=L) (fun z hz=>(mem_filter.mp hz).2) haux hsep hcheck hle htrace hstill
end Aster71
end
set_option maxHeartbeats 1500000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:Motion E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:Rate}{W:Coord→ℕ}{l:ℕ}
variable{D G:Ideal (MvPolynomial Coord E)}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 [Infinite E]
variable{U V:MvPolynomial Coord E}
variable{L:MvPolynomial Coord E}
variable{b₀ w₀ w₁:ℕ}
theorem JetData.midgraph_reduced[CharP E 2130706433]
  (hjet:JetData f ι (ν Polynomial.X) d j₀ T 3 n)
  (he:Speeds B₀ l s v₀)(hι:ι=(lifted E).comp κ₀)(hd':NaturalDeriv k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hmax:r.surface≤75281)(hl:l≤35000)(h3:3∣l)(ha:l*v₀≤B₀.a)
  (hs:109≤ s)(hv:109≤v₀)(hs':s≤500)
  (hu:Law U 3 b₀ w₀)(hb:2*(b₀-1)≤ s)(hw:2*(w₀-3)+1≤v₀)(hws:33*v₀≤20*s+19)
  (hi:3∈U.vars)(hb':b₀≤251)(hw':w₀≤64)(hq:Prime U)
  (graph:MidCut B₀ j₀ l s v₀ d b ι (ν Polynomial.X) n r)
  (hU:PolyBox k w₁ U)(hu':w₁≤1100000000)
  (haux:∃V,V∉Ideal.span {U}∧V.totalDegree≤7619∧WeightCap Fin.val 3284 V ∧
   ShortEq k V∧ ∀z∈T,eval (j₀ z) V=0):
  RateCap (B₀.chart E) (Ideal.span {U}) T j₀ (fun _=>1) 2 (4449555861/(l:ℚ)^2):=by
 obtain⟨V,hV,hVd,hVw,hVk,hVz⟩:=haux
 have hc':=hr.bounds.2.2.2.1
 have hc:r.c+1≤117673:=by have:=hr.tight;omega
 have hβ:=hr.bounds.2.2.2.2.2.2.2.2.2.1
 obtain⟨hcost,_,hend⟩:=Trace.midgraph_costs (l:=l) hc
 intro P hP hprime hdim
 let W₀:=incident P T j₀
 let C₀:=(r.c+1:ℚ)/l
 let A₀:=C₀*(35000/l)
 let M₀:=coeff (B₀.chart E) P 2
 have hm:0≤M₀:=coeff_nonneg hdim.le
 have hC:0≤C₀:=by unfold C₀;positivity
 have hW:W₀⊆T:=incident_sub
 have hz (z:K) (hw:z∈W₀):j₀ z∈zeroLocus E P:=(mem_incident.mp hw).2
 have hj:=hjet.sub hW (le_refl 3)
 have hcur:=((hj.curve hu hi (by omega:b₀<2130706433) he hb hw hr
  (by omega) (by omega)).restrict hP)
 have hbase:=hP (Ideal.mem_span_singleton_self U)
 rw[←load_incident]
 have hdir:4449438188/(l:ℚ)^2≤4449555861/(l:ℚ)^2:=
  div_le_div_of_nonneg_right (by norm_num) (by positivity)
 by_cases hh:Cap (load P W₀ j₀ (fun _=>1)) 2 (A₀*M₀)
 · exact cap_mono hh (fun _=>le_rfl) (mul_le_mul_of_nonneg_right (hcost.trans hdir) hm)
 have hh₀:Heavy B₀ P W₀ j₀ s v₀ l C₀ 35000:=
  ⟨hprime,hdim,hz,he.pos,he.horizontal,he.vertical,hC,hcur,by simpa[A₀,M₀] using hh⟩
 obtain⟨R,a,hf,hf',hder,hmem,hunk⟩:=
  hh₀.full he hj.aligned (by omega) hu hi (by omega:b₀<2130706433) hbase
 let S₀:=W₀.filter (fun z=>eval (j₀ z) (pderiv 3 R)≠0)
 have hS:S₀⊆W₀:=filter_subset _ _
 have hwt:2*(a-3)+1≤v₀:=by omega
 refine cap_mono ?_ (fun _=>le_rfl) (mul_le_mul_of_nonneg_right hend hm)
 refine hcur.discard (d:=2) hC Dp le_rfl hprime hdim hunk (hf.allowed he hb hwt) ?_
 by_cases hex:Cap (load P S₀ j₀ (fun _=>1)) 2 (A₀*M₀)
 · exact cap_mono hex (fun _=>le_rfl) (mul_le_mul_of_nonneg_right hcost hm)
 have hh₁:Heavy B₀ P S₀ j₀ s v₀ l C₀ 35000:=
  ⟨hprime,hdim,fun z hz'=>hz z (hS hz'),he.pos,he.horizontal,he.vertical,hC,hcur.sub hS,
   by simpa[A₀,M₀] using hex⟩
 exact Trace.midgraph_trim (hj.sub hS (le_refl 3)) he hι hd' hchar hr hn hn' hmax hl h3 ha hs hv hs'
  graph hh₁ hq hbase hi hu hb hb' hw' hws hw hV hVd hVw (fun z hz=>hVz _ (hW (hS hz))) hmem hunk
  (fun z hz=>(mem_filter.mp hz).2) hf hwt (hder.midgraph_short hd' hU hu' (hu.ordinary.trans hb'))
  (hU.midgraph_short hu' (hu.ordinary.trans hb')) hVk
end Aster71
end
end
section
set_option linter.all false
set_option Elab.async false
/-!
A filtration for the implicit derivative graph. It lives in the original
polynomial ring, so every equality here also holds on non-invariant curves.
Write L for the shift through order three, D for the separant, A for L R
and S for the last partial of D. Read a piece with first index e after
division by D^e. The generators A/D and S*A/D have vertical costs 2 and 1.
The latter consumes a full unit of both base degrees. These two constraints
force a triangular upper half in the sequence of coefficient spaces.
-/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.MidPole
open Finset MvPolynomial Koala73.Geometry Koala73.Protocol
open scoped Classical
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
variable{E:Type} [Field E]{d:Derivation ℤ E E}{R F G:Poly E}
 {a w i j e o t h h' g g' k k':ℕ}
abbrev shift3(d:Derivation ℤ E E):=dr d (1:Poly E) (after 3)
abbrev sep(R:Poly E):=pderiv 3 R
abbrev num(d:Derivation ℤ E E) (R:Poly E):=shift3 d R
abbrev last(R:Poly E):=pderiv 3 (sep R)
abbrev vel(d:Derivation ℤ E E) (R:Poly E):=Implicit.delta d (after 3) R 3
abbrev deriv(d:Derivation ℤ E E) (R:Poly E):=(scalarMotion d R).differential d
/-- e is the denominator exponent. The next three indices bound the
vertical cost, ordinary degree and derivative index, respectively. -/
inductive Piece(d:Derivation ℤ E E) (R:Poly E) (a w:ℕ):
  ℕ→ℕ→ℕ→ℕ→ Poly E→ Prop
 | base {o t:ℕ} {P:Poly E} (ho:WeightCap (fun _=>1) o P)
   (ht:WeightCap Fin.val t P):Piece d R a w 0 0 o t P
 | unitD:Piece d R a w 1 0 0 0 (sep R)
 | slotW:Piece d R a w 1 2 1 4 (num d R)
 | slotV:Piece d R a w 1 1 a w (last R*num d R)
 | zero {e h g k:ℕ}:Piece d R a w e h g k 0
 | sub {e h g k:ℕ} {P Q:Poly E} (hp:Piece d R a w e h g k P)
   (hq:Piece d R a w e h g k Q):Piece d R a w e h g k (P-Q)
 | mul {e h g k i j o t:ℕ} {P Q:Poly E} (hp:Piece d R a w e h g k P)
   (hq:Piece d R a w i j o t Q):Piece d R a w (e+i) (h+j) (g+o) (k+t) (P*Q)
 | mono {e h g k i o t:ℕ} {P:Poly E} (hp:Piece d R a w e h g k P)
   (hh:h≤ i)(hg:g≤o)(hk:k≤t):Piece d R a w e i o t P
namespace Piece
theorem fit(hp:Piece d R a w e h g k F)(he:e=i)(hh:h≤h')(hg:g≤g')
  (hk:k≤k'):Piece d R a w i h' g' k' F:=he ▸ hp.mono hh hg hk
theorem add(hp:Piece d R a w e h g k F)(hq:Piece d R a w e h g k G):
  Piece d R a w e h g k (F+G):=by
 simpa only[zero_sub,sub_neg_eq_add] using hp.sub (zero.sub hq)
theorem scal(hp:Piece d R a w e h g k F)(c:E):
  Piece d R a w e h g k (C c*F):=by
 simpa only[Nat.zero_add] using
  (Piece.base (d:=d) (R:=R) (a:=a) (w:=w) (WeightCap.const c) (WeightCap.const c)).mul hp
theorem sum{ι:Type}{s:Finset ι}{f:ι→ Poly E}
  (hf:∀i∈s,Piece d R a w e h g k (f i)):
  Piece d R a w e h g k (∑i∈s,f i):=by
 induction s using Finset.induction_on with
 | empty=>simpa using (zero:Piece d R a w e h g k 0)
 | @insert x s hx ih=>
  rw[sum_insert hx]
  exact(hf x (mem_insert_self ..)).add (ih fun y hy=>hf y (mem_insert_of_mem hy))
end Piece
/-- a = floor(s/2), w = ceil(v/2) are sufficient. -/
structure Data(R:Poly E) (a w:ℕ):Prop where
 ha:1≤a
 hw:4≤w
 ordinary:WeightCap (fun _=>1) (a+1) R
 index:WeightCap Fin.val (w+2) R
theorem from_law{b u s v:ℕ}(hr:Law R 3 b u)(hb:2*(b-1)≤ s)
  (hu:2*(u-3)+1≤v)(hs:109≤ s)(hv:109≤v):
  Data R (s/2) ((v+1)/2):=
 ⟨by omega,by omega,WeightCap.of_total (hr.ordinary.trans (by omega)),
   hr.index.mono (by omega)⟩
theorem scaled(d:Derivation ℤ E E)(R F:Poly E):
  deriv d R F=sep R*vel d R F:=by
 unfold deriv scalarMotion Motion.differential vel Implicit.delta
 rw[dr_apply,dr_apply]
 simp only[Implicit.motion,sep,mul_assoc,mul_add,mul_sum]
theorem split_vel(d:Derivation ℤ E E)(R F:Poly E):
  vel d R F=sep R*shift3 d F-num d R*pderiv 3 F:=
 Implicit.delta_formula ..
namespace Data
variable(z:Data R a w)
include z
theorem shift{o t:ℕ}(ho:WeightCap (fun _=>1) o F)(ht:WeightCap Fin.val t F):
  Piece d R a w 0 0 o (t+1) (shift3 d F):=
 .base (dr_cap d _ _ WeightCap.one (after_one 3) ho)
  (dr_cap d _ _ (WeightCap.one.mono (by decide:0≤1)) (after_index 3) ht)
theorem base_vel{o t:ℕ}(ho:WeightCap (fun _=>1) o F)(ht:WeightCap Fin.val t F):
  Piece d R a w 0 0 (o+a) (t+w) (vel d R F):=by
 refine .base ?_ ?_
 · exact(Implicit.weight_delta d _ _ _ (after_one 3) z.ordinary ho).mono (by omega)
 · exact(Implicit.weight_delta d _ _ _ (after_index 3) z.index ht).mono (by
    change t+(w+2-3+1)≤t+w
    have:=z.hw
    omega)
theorem sep_bounds:WeightCap (fun _=>1) a (sep R) ∧
  WeightCap Fin.val (w-1) (sep R):=
 ⟨(z.ordinary.pd 3).mono (by omega),(z.index.pd 3).mono (by
  change w+2-3≤w-1
  omega)⟩
theorem last_bounds:WeightCap (fun _=>1) (a-1) (last R) ∧
  WeightCap Fin.val (w-4) (last R):=
 ⟨z.sep_bounds.1.pd 3,(z.sep_bounds.2.pd 3).mono (by
  change w-1-3≤w-4
  omega)⟩
theorem num_bounds(d:Derivation ℤ E E):WeightCap (fun _=>1) (a+1) (num d R) ∧
  WeightCap Fin.val (w+3) (num d R):=
 ⟨dr_cap (n:=a+1) (c:=0) d _ _ WeightCap.one (after_one 3) z.ordinary,
  dr_cap (n:=w+2) (c:=1) d _ _ (WeightCap.one.mono (by decide:0≤1)) (after_index 3) z.index⟩
theorem num_last(d:Derivation ℤ E E):
  Piece d R a w 0 0 a w (pderiv 3 (num d R)):=
 .base (((z.num_bounds d).1.pd 3).mono (by omega))
  (((z.num_bounds d).2.pd 3).mono (by change w+3-3≤w;omega))
theorem rate(d:Derivation ℤ E E):
  Piece d R a w 1 1 a w (vel d R (sep R)):=by
 rw[split_vel,mul_comm (num d R)]
 refine Piece.sub ?_ Piece.slotV
 have hw:=z.hw
 exact(Piece.unitD.mul (z.shift z.sep_bounds.1 z.sep_bounds.2)).mono
  Dp (by omega) (by omega)
theorem riseW(d:Derivation ℤ E E):
  Piece d R a w (1+1) (2+1) (1+a) (4+w) (deriv d R (num d R)):=by
 rw[scaled,split_vel,mul_sub]
 have H:=z.shift (d:=d) (z.num_bounds d).1 (z.num_bounds d).2
 exact((Piece.unitD.mul (Piece.unitD.mul H)).mono Dp (by omega) (by omega)).sub
  ((Piece.unitD.mul (Piece.slotW.mul (z.num_last d))).mono Dp (by omega) (by omega))
theorem riseV(d:Derivation ℤ E E):
  Piece d R a w (1+1) (1+1) (a+a) (w+w) (deriv d R (last R*num d R)):=by
 have ha:=z.ha
 have hw:=z.hw
 have hl:Piece d R a w 0 0 (a-1) (w-4) (last R):= .base z.last_bounds.1 z.last_bounds.2
 have H:=z.shift (d:=d) (z.num_bounds d).1 (z.num_bounds d).2
 have h₁:=Piece.unitD.mul ((z.base_vel (d:=d) z.last_bounds.1 z.last_bounds.2).mul Piece.slotW)
 have h₂:=hl.mul (Piece.unitD.mul (Piece.unitD.mul H))
 have h₃:=Piece.unitD.mul (Piece.slotV.mul (z.num_last d))
 have he:deriv d R (last R*num d R) =
   sep R*(vel d R (last R)*num d R) +
   (last R*(sep R*(sep R*shift3 d (num d R))) -
    sep R*((last R*num d R)*pderiv 3 (num d R))):=by
  rw[scaled,Derivation.leibniz,split_vel d R (num d R)]
  simp only[smul_eq_mul]
  ring
 rw[he]
 exact(h₁.mono Dp (by omega) (by omega)).add
  ((h₂.mono Dp (by omega) (by omega)).sub
   (h₃.mono Dp (by omega) (by omega)))
end Data
namespace Piece
theorem rise(hp:Piece d R a w e h g k F)(z:Data R a w):
  Piece d R a w (e+1) (h+1) (g+a) (k+w) (deriv d R F):=by
 induction hp with
 | base ho ht=>
  rw[scaled]
  exact(Piece.unitD.mul (z.base_vel ho ht)).mono Dp (by omega) (by omega)
 | unitD=>
  rw[scaled]
  exact(Piece.unitD.mul (z.rate d)).mono Dp (by omega) (by omega)
 | slotW=>exact z.riseW d
 | slotV=>exact z.riseV d
 | zero=>rw[map_zero];exact .zero
 | sub _ _ ih iq=>rw[map_sub];exact ih.sub iq
 | mul hp hq ih iq=>
  rw[Derivation.leibniz,smul_eq_mul,smul_eq_mul]
  exact((hp.mul iq).fit (by omega) (by omega) (by omega) (by omega)).add
   ((hq.mul ih).fit (by omega) (by omega) (by omega) (by omega))
 | mono _ _ _ _ ih=>exact ih.mono (by omega) (by omega) (by omega)
theorem iterated(hp:Piece d R a w e h g k F)(z:Data R a w)(i:ℕ):
  Piece d R a w (e+i) (h+i) (g+i*a) (k+i*w) ((deriv d R)^[i] F):=by
 induction i with
 | zero=>simpa
 | succ i ih=>
  rw[Function.iterate_succ_apply']
  simp only[Nat.succ_mul,←Nat.add_assoc]
  exact ih.rise z
end Piece
/-- At cost n the residual ordinary and index widths are bounded by a*n
and w*n. The exponent e is tracked exactly along each matrix diagonal. -/
abbrev Section(d:Derivation ℤ E E) (R:Poly E) (a w e n:ℕ) (F:Poly E):=
 Piece d R a w e n (n*a) (n*w) F
namespace Section
theorem mul(hp:Section d R a w e h F)(hq:Section d R a w i j G):
  Section d R a w (e+i) (h+j) (F*G):=by
 unfold Section
 rw[add_mul,add_mul]
 exact Piece.mul hp hq
theorem pow(hp:Section d R a w e h F)(n:ℕ):
  Section d R a w (n*e) (n*h) (F^n):=by
 induction n with
 | zero=>
  simp only[pow_zero,zero_mul,Section]
  exact Piece.base WeightCap.one WeightCap.one
 | succ n ih=>rw[pow_succ,Nat.succ_mul,Nat.succ_mul];exact Section.mul ih hp
theorem prod{ι:Type}{s:Finset ι}{f:ι→ Poly E}{p q:ι→ℕ}
  (hf:∀i∈s,Section d R a w (p i) (q i) (f i)):
  Section d R a w (∑i∈s,p i) (∑i∈s,q i) (∏i∈s,f i):=by
 induction s using Finset.induction_on with
 | empty=>
  simp only[sum_empty,prod_empty,Section,zero_mul]
  exact Piece.base WeightCap.one WeightCap.one
 | @insert x s hx ih=>
  rw[sum_insert hx,sum_insert hx,prod_insert hx]
  exact Section.mul (hf x (mem_insert_self ..)) (ih fun y hy=>hf y (mem_insert_of_mem hy))
theorem iterate(hp:Section d R a w e h F)(z:Data R a w)(i:ℕ):
  Section d R a w (e+i) (h+i) ((deriv d R)^[i] F):=by
 unfold Section
 rw[add_mul,add_mul]
 exact hp.iterated z i
end Section
namespace Data
variable(z:Data R a w)
include z
theorem denom(d:Derivation ℤ E E):
  Section d R a w 1 1 (scalarMotion d R).D:=by
 have hd:Piece d R a w 0 0 a (w-1) (sep R):= .base z.sep_bounds.1 z.sep_bounds.2
 change Piece d R a w 1 1 (1*a) (1*w) (sep R*sep R)
 rw[one_mul,one_mul]
 exact(Piece.unitD.mul hd).mono Dp (by omega) (by omega)
theorem flow(d:Derivation ℤ E E)(i:ℕ):
  Section d R a w i (i+1) ((scalarMotion d R).flow d i):=by
 induction i with
 | zero=>
  have ha:=z.ha
  rw[Motion.flow]
  change Piece d R a w 0 1 (1*a) (1*w) (MvPolynomial.X 0)
  rw[one_mul,one_mul]
  have h₀:Piece d R a w 0 0 1 0 (MvPolynomial.X 0):=
   .base (WeightCap.var _) (WeightCap.var _)
  exact h₀.mono Dp ha (Nat.zero_le _)
 | succ i ih=>
  have ht:Section d R a w 1 1 (scalarMotion d R).R:=by
   unfold Section
   rw[one_mul,one_mul]
   exact(z.rate d).add (z.rate d)
  rw[Motion.flow,Motion.step]
  have h₀:=ih.rise z
  have h₁:=Section.mul ht ih
  rw[Nat.add_comm 1 i,Nat.add_comm 1 (i+1)] at h₁
  apply Piece.scal
  refine Piece.sub ?_ (h₁.scal _)
  simp only[Nat.succ_mul] at h₀ ⊢
  exact h₀
omit z in
theorem defect_coeff{σ:Type}(D:MvPolynomial σ E)(G:ℕ→MvPolynomial σ E)
  (P Q:Polynomial E){n i:ℕ}(hi:i<n):
  (Aster71.defect D G n P Q).coeff i =
   D^i*MvPolynomial.C (P.coeff i) -
   ∑j∈antidiagonal i,(D^j.1*MvPolynomial.C (Q.coeff j.1))*G j.2:=by
 rw[Aster71.defect,Polynomial.ofFn_coeff_eq_val_of_lt _ hi]
theorem defect(d:Derivation ℤ E E)(P Q:Polynomial E){n i:ℕ}(hi:i<n):
  Section d R a w i (i+1)
   ((Aster71.defect (scalarMotion d R).D ((scalarMotion d R).flow d) n P Q).coeff i):=by
 rw[defect_coeff _ _ _ _ hi]
 have hd (j:ℕ) (c:E):Section d R a w j j ((scalarMotion d R).D^j*C c):=by
  rw[mul_comm]
  have hh:=Section.pow (z.denom d) j
  rw[mul_one] at hh
  exact hh.scal _
 refine Piece.sub ?_ (Piece.sum (fun j hj=> ?_))
 · have hb:=hd i (P.coeff i)
   simp only[Nat.succ_mul]
   exact hb.mono (by omega) (by omega) (by omega)
 · have he:j.1+j.2=i:=mem_antidiagonal.mp hj
   have hh:=Section.mul (hd j.1 (Q.coeff j.1)) (z.flow d j.2)
   rw[←Nat.add_assoc,he] at hh
   exact hh
end Data
open Matrix
variable{I:Type} [Fintype I][DecidableEq I]{V W:Polynomial (Poly E)}
 {n r x y:ℕ}
def Entry(d:Derivation ℤ E E)(R:Poly E)(a w i j:ℕ)(F:Poly E):=
 F≠0→j≤ i∧Section d R a w (i-j) (i-j+1) F
theorem det{M:Matrix I I (Poly E)}(u v:I→ℕ)
  (hp:∀i j,Entry d R a w (u i) (v j) (M i j))
  (hu:(∑i,u i)=r + ∑i,v i):
  Section d R a w r (r+Fintype.card I) M.det:=by
 rw[Matrix.det_apply']
 refine Piece.sum fun π _=> ?_
 rw[←map_intCast (MvPolynomial.C (σ:=J) (R:=E))]
 refine Piece.scal ?_ _
 by_cases he: ∏i,M (π i) i=0
 · rw[he];exact Piece.zero
 have hc (i:I):=hp (π i) i (prod_ne_zero_iff.mp he i (mem_univ i))
 have hu':(∑i,(u (π i)-v i))+(∑i,v i)=r + ∑i,v i:=by
  rw[←sum_add_distrib]
  simp_rw [fun i=>Nat.sub_add_cancel (hc i).1]
  rwa[Equiv.sum_comp π u]
 have hv:(∑i,(u (π i)-v i))=r:=by omega
 have hm:=Section.prod (p:=fun i=>u (π i)-v i) (q:=fun i=>u (π i)-v i+1)
  (s:=univ) (f:=fun i=>M (π i) i) (fun i _=>(hc i).2)
 rw[sum_add_distrib,hv,sum_const,card_univ,smul_eq_mul,mul_one] at hm
 exact hm
theorem price_shift(hV:∀i<n,Section d R a w i (i+1) (V.coeff i))(hi:i<n):
  Entry d R a w i j ((V*Polynomial.X^j).coeff i):=by
 rw[Polynomial.coeff_mul_X_pow']
 split_ifs with hj
 · exact fun _=>⟨hj,hV _ (by omega)⟩
 exact fun hn=>(hn rfl).elim
theorem row(hV:∀i<n,Section d R a w i (i+1) (V.coeff i))
  (hW:∀i<n,Section d R a w i (i+1) (W.coeff i))(hi:i<n)(j:Col x y):
  Entry d R a w i (index j) (shiftRow V W i j):=by
 cases j with
 | inl j=>exact price_shift hV hi
 | inr j=>exact price_shift hW hi
theorem square_bound(hV:∀i<n,Section d R a w i (i+1) (V.coeff i))
  (hW:∀i<n,Section d R a w i (i+1) (W.coeff i))(hy:y≤x)(hn:2*x≤n):
  Section d R a w (x*x-y*y) (x*x-y*y+2*x) (square V W (x+y) (x-y)).det:=by
 have hcard:Fintype.card (Col (x+y) (x-y))=2*x:=by
  unfold Col
  rw[Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]
  omega
 have hc:=det (M:=square V W (x+y) (x-y)) (fun i=>(finSumFinEquiv i).val)
  index (fun i j=>row hV hW ((finSumFinEquiv i).isLt.trans_le (by omega)) j)
  (r:=x*x-y*y) (by
   rw[Equiv.sum_comp finSumFinEquiv Fin.val]
   exact(square_identity hy).trans (add_comm _ _))
 rwa[hcard] at hc
variable{f:Family}{basis:f.Basis}{ι:K →+* E}{u:E}{q:Rate}
theorem Data.check(z:Data R a w)(d:Derivation ℤ E E)(basis:f.Basis)
  (ι:K →+* E)(u:E)(hq:q.Valid basis.d)(hn:2*q.x≤n):
  Section d R a w (q.x*q.x-basis.d*basis.d) (q.wt basis.d)
   ((scalarMotion d R).check d basis ι u n q.x):=by
 have hd:basis.d≤q.x:=by
  obtain⟨hl,hx,_⟩:=hq.bounds
  omega
 have he:q.wt basis.d=q.x*q.x-basis.d*basis.d+2*q.x:=by
  unfold Rate.wt
  have:=Nat.mul_le_mul hd hd
  omega
 rw[he]
 unfold Motion.check Family.Basis.sourceL Family.Basis.sourceR
 exact square_bound (fun _ hi=>z.defect d _ _ hi) (fun _ hi=>z.defect d _ _ hi) hd hn
theorem Data.persist(z:Data R a w)(d:Derivation ℤ E E)(basis:f.Basis)
  (ι:K →+* E)(u:E)(hq:q.Valid basis.d)(hn:2*q.x≤n)(i:ℕ):
  Section d R a w (q.x*q.x-basis.d*basis.d+i) (q.wt basis.d+i)
   ((deriv d R)^[i] ((scalarMotion d R).check d basis ι u n q.x)):=
 Section.iterate (z.check d basis ι u hq hn) z i
end Aster71.MidPole
end
/-! Normal forms and the chart on D W = A. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.MidPole
open MvPolynomial Finset Koala73.Geometry
open scoped Classical
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
variable{E:Type} [Field E]{d:Derivation ℤ E E}{R F G:Poly E}
 {a w e h g k i j o t r n m:ℕ}
/-- The span of products D^i A^r (S A)^j F. The three resource
inequalities are independent. -/
inductive Span(d:Derivation ℤ E E) (R:Poly E) (a w e h g k:ℕ):Poly E→ Prop
 | term (i r j o t:ℕ) (F:Poly E)
   (ho:WeightCap (fun _=>1) o F)(ht:WeightCap Fin.val t F)
   (he:i+r+j=e)(hh:2*r+j≤h)(hg:o+r+j*a≤g)(hk:t+4*r+j*w≤k):
   Span d R a w e h g k (sep R^i*num d R^r*(last R*num d R)^j*F)
 | sub {F G:Poly E} (hf:Span d R a w e h g k F) (hg:Span d R a w e h g k G):
   Span d R a w e h g k (F-G)
namespace Span
theorem mono(hf:Span d R a w e h g k F)(hh:h≤ i)(hg:g≤j)(hk:k≤t):
  Span d R a w e i j t F:=by
 induction hf with
 | term _ _ _ _ _ _ ho ht he hx hy hz=>
  exact .term _ _ _ _ _ _ ho ht he (hx.trans hh) (hy.trans hg) (hz.trans hk)
 | sub _ _ ih iq=>exact ih.sub iq
theorem mul_term(hf:Span d R a w e h g k F){p q s u v b c:ℕ}
  (ho:WeightCap (fun _=>1) o G)(ht:WeightCap Fin.val t G)
  (he:p+q+s=u)(hh:2*q+s≤v)(hg:o+q+s*a≤b)(hk:t+4*q+s*w≤c):
  Span d R a w (e+u) (h+v) (g+b) (k+c)
   (F*(sep R^p*num d R^q*(last R*num d R)^s*G)):=by
 induction hf with
 | term i r j o' t' H ho' ht' he' hh' hg' hk'=>
  have hz:Span d R a w (e+u) (h+v) (g+b) (k+c)
    (sep R^(i+p)*num d R^(r+q)*(last R*num d R)^(j+s)*(H*G)):=
   .term _ _ _ _ _ _ (ho'.mul ho) (ht'.mul ht) (by omega) (by omega)
    (by rw[add_mul];omega) (by rw[add_mul];omega)
  rw[pow_add,pow_add,pow_add] at hz
  convert hz using 1
  ring
 | sub _ _ ih iq=>rw[sub_mul];exact ih.sub iq
theorem mul(hf:Span d R a w e h g k F)(hg:Span d R a w i j o t G):
  Span d R a w (e+i) (h+j) (g+o) (k+t) (F*G):=by
 induction hg with
 | term p q s _ _ _ ho ht he hh hg hk=>exact hf.mul_term ho ht he hh hg hk
 | sub _ _ ih iq=>rw[mul_sub];exact ih.sub iq
end Span
theorem Piece.normal(hf:Piece d R a w e h g k F):Span d R a w e h g k F:=by
 induction hf with
 | @base g k F ho ht=>
  simpa using (Span.term (d:=d) (R:=R) (a:=a) (w:=w) (e:=0) (h:=0)
   (g:=g) (k:=k) 0 0 0 _ _ _ ho ht rfl le_rfl
   (by simp) (by simp):Span d R a w 0 0 _ _ _)
 | unitD=>
  simpa using (Span.term (d:=d) (R:=R) (a:=a) (w:=w) (e:=1) (h:=0) (g:=0) (k:=0)
   1 0 0 0 0 1 WeightCap.one WeightCap.one rfl Dp (by simp) (by simp))
 | slotW=>
  simpa using (Span.term (d:=d) (R:=R) (a:=a) (w:=w) (e:=1) (h:=2) (g:=1) (k:=4)
   0 1 0 0 0 1 WeightCap.one WeightCap.one rfl Dp (by simp) (by simp))
 | slotV=>
  simpa using (Span.term (d:=d) (R:=R) (a:=a) (w:=w) (e:=1) (h:=1) (g:=a) (k:=w)
   0 0 1 0 0 1 WeightCap.one WeightCap.one rfl Dp (by simp) (by simp))
 | @zero e h g k=>
  simpa using (Span.term (d:=d) (R:=R) (a:=a) (w:=w) (e:=e) (h:=h) (g:=g) (k:=k)
   e 0 0 0 0 0 WeightCap.zero WeightCap.zero (by omega) (by omega) (by simp) (by simp))
 | sub _ _ ih iq=>exact ih.sub iq
 | mul _ _ ih iq=>exact ih.mul iq
 | mono _ hh hg hk ih=>exact ih.mono hh hg hk
section Lift
variable{σ τ:Type}{B:Embedding E σ τ}{P Q:MvPolynomial σ E}
theorem lifts_mono(hp:B.lifts P i)(he:i≤j):B.lifts P j:=by
 obtain⟨g,hg,h⟩:=hp
 exact⟨g,hg.trans he,h⟩
theorem lifts_mul(hp:B.lifts P i)(hq:B.lifts Q j):B.lifts (P*Q) (i+j):=by
 obtain⟨g,hg,h⟩:=hp
 obtain⟨f,hf,h'⟩:=hq
 exact⟨g*f,(totalDegree_mul ..).trans (Nat.add_le_add hg hf),by rw[map_mul,h,h']⟩
theorem lifts_sub(hp:B.lifts P i)(hq:B.lifts Q i):B.lifts (P-Q) i:=by
 obtain⟨g,hg,h⟩:=hp
 obtain⟨f,hf,h'⟩:=hq
 exact⟨g-f,(totalDegree_sub ..).trans (max_le hg hf),by rw[map_sub,h,h']⟩
end Lift
variable(B:Box J)
local notation "Y" => Option J
/-- One block costs 500*l. In the lower half of the polygon W and
the old chart can be used independently. The other slots are powers of V. -/
abbrev Slots(l:ℕ):=(B.Exps 253×Fin (250*l+1)) ⊕ Fin (500*l+1)
abbrev inc(E:Type) [Field E]:Poly E →ₐ[E] MvPolynomial Y E:=
 rename (some:J→Y)
abbrev W(E:Type) [Field E]:MvPolynomial Y E:=MvPolynomial.X none
abbrev V(R:Poly E):=inc E (last R)*W E
def flat(B:Box J):B.Exps 253:=⟨0,by simp[Box.mem,inside]⟩
def origin(B:Box J)(i:J):B.Exps 253:=⟨Finsupp.single i 1,by
 rw[Box.mem,inside,Finsupp.weight_single,Finsupp.weight_single,one_smul,one_smul]
 exact⟨(B.first i).trans (by omega),(B.second i).trans (by omega)⟩⟩
def tile(l:ℕ)(R:Poly E):Slots B l→MvPolynomial Y E
 | .inl (x,i)=>inc E (monomial x.val 1)*W E^i.val
 | .inr j=>V R^j.val
def chart{l:ℕ}(hl:0<l)(R:Poly E):Embedding E Y (Slots B l) where
 tile:=aeval (tile B l R)
 slot
  | .some i=> .inl (origin B i,0)
  | .none=> .inl (flat B,⟨1,by omega⟩)
 unit:=by
  intro i
  cases i with
  | none=>simp[tile,flat,monomial_zero',W]
  | some i=>
   rw[aeval_X]
   change inc E (MvPolynomial.X i)*W E^0=_
   simp[inc]
theorem split_box{x:J →₀ ℕ}(hx:B.mem (n+m) x):
  ∃u v,x=u+v∧B.mem n u∧B.mem m v:=by
 induction m generalizing x with
 | zero=>exact⟨x,0,by simp,hx,by simp[Box.mem,inside]⟩
 | succ m ih=>
  obtain⟨u,v,rfl,hu,hv⟩:=B.split hx
  obtain⟨u',v',rfl,hu',hv'⟩:=ih hu
  refine⟨u',v'+v,by rw[add_assoc],hu',?_⟩
  unfold Box.mem inside at hv' ⊢
  rw[map_add,map_add,Nat.mul_succ,Nat.mul_succ]
  exact⟨Nat.add_le_add hv'.1 (by simpa using hv.1),Nat.add_le_add hv'.2 (by simpa using hv.2)⟩
variable{l:ℕ}
theorem chart_mono(hl:0<l){x:J →₀ ℕ}(hx:B.mem (253*n) x)
  (hr:r≤250*l*n)(c:E):
  (chart B hl R).lifts (inc E (monomial x c)*W E^r) n:=by
 induction n generalizing x r with
 | zero=>
  have he:x=0:=(Finsupp.degree_eq_zero_iff _).mp
   (Nat.eq_zero_of_le_zero (by simpa using B.degree hx))
  have hr':r=0:=by omega
  subst x r
  rw[monomial_zero',pow_zero,mul_one]
  exact⟨C c,by simp,((chart B hl R).tile.commutes c).trans ((inc E).commutes c).symm⟩
 | succ n ih=>
  rw[Nat.mul_succ] at hx hr
  obtain⟨u,v,rfl,hu,hv⟩:=split_box B hx
  let k:=min r (250*l)
  have hk:k≤r:=min_le_left _ _
  have hk':k≤250*l:=min_le_right _ _
  obtain⟨P,hP,he⟩:=ih hu (show r-k≤250*l*n by unfold k;omega)
  let I:Slots B l:= .inl (⟨v,hv⟩,⟨k,by omega⟩)
  refine⟨P*MvPolynomial.X I,(totalDegree_mul ..).trans
   (Nat.add_le_add hP (totalDegree_X _).le),?_⟩
  rw[map_mul,he]
  have hi:(chart B hl R).tile (MvPolynomial.X I) =
    inc E (monomial v 1)*W E^k:=by
   unfold chart
   rw[aeval_X]
   rfl
  rw[hi,mul_mul_mul_comm,←map_mul,monomial_mul_monomial,mul_one,←pow_add,Nat.sub_add_cancel hk]
theorem chart_base(hl:0<l)(hs:WeightCap B.S (B.a*(253*n)) F)
  (ht:WeightCap B.T (B.b*(253*n)) F)(hr:r≤250*l*n):
  (chart B hl R).lifts (inc E F*W E^r) n:=by
 choose P hP he using fun x: ↥F.support=>
  chart_mono B (R:=R) hl (n:=n) (x:=x.val) ⟨hs x.val x.property,ht x.val x.property⟩
   hr (F.coeff x.val)
 refine⟨∑x,P x,totalDegree_finsetSum_le fun i _=>hP i,?_⟩
 rw[map_sum]
 simp_rw [he]
 rw[←sum_mul,←map_sum]
 exact congrArg (fun y=>inc E y*W E^r)
  ((sum_attach F.support (fun x=>monomial x (F.coeff x))).trans (as_sum F).symm)
theorem chart_high(hl:0<l)(hj:j≤500*l*n):
  (chart B hl R).lifts (V R^j) n:=by
 induction n generalizing j with
 | zero=>
  rw[show j=0 by omega,pow_zero]
  exact⟨1,by simp,map_one _⟩
 | succ n ih=>
  rw[Nat.mul_succ] at hj
  let k:=min j (500*l)
  have hk:k≤j:=min_le_left _ _
  have hk':k≤500*l:=min_le_right _ _
  obtain⟨P,hP,he⟩:=ih (show j-k≤500*l*n by unfold k;omega)
  let I:Slots B l:= .inr ⟨k,by omega⟩
  refine⟨P*MvPolynomial.X I,(totalDegree_mul ..).trans
   (Nat.add_le_add hP (totalDegree_X _).le),?_⟩
  have hi:(chart B hl R).tile (MvPolynomial.X I)=V R^k:=by
   unfold chart
   rw[aeval_X]
   rfl
  rw[map_mul,he,hi,←pow_add,Nat.sub_add_cancel hk]
theorem pack(hl:0<l)(hj:2*r+j≤n*(500*l)):
  ∃u v,u+v≤n+1∧r≤250*l*u∧j≤500*l*v∧n*(500*l)-j≤500*l*u:=by
 let k:=j/(500*l)
 have h:0<500*l:=by omega
 have hk:500*l*k≤j:=Nat.mul_div_le _ _
 have hk':j<500*l*(k+1):=Nat.lt_mul_div_succ _ h
 have hkn:k≤n:=by
  apply Nat.le_of_mul_le_mul_left _ h
  rw[mul_comm _ n]
  omega
 have hh:500*l*(n-k)+500*l*k=n*(500*l):=by
  rw[←mul_add,Nat.sub_add_cancel hkn,mul_comm]
 have hu:2*(250*l*(n-k))=500*l*(n-k):=by ring
 exact⟨n-k,k+1,by omega,by omega,by omega,by omega⟩
theorem fits_limit{x:ℕ}(ha:500*l*a≤253*x)
  (hg:g+j*a≤n*(500*l)*a)(hu:n*(500*l)-j≤500*l*o):
  g≤x*(253*o):=by
 have h:n*(500*l)≤500*l*o+j:=by omega
 have ht:=Nat.mul_le_mul_right a h
 rw[add_mul,mul_right_comm (500*l) o a] at ht
 have hz:=Nat.mul_le_mul_right o ha
 rw[mul_comm 253 x,mul_assoc x] at hz
 omega
/-- Termwise graph lifting. The quotient map can take values in any
commutative ring satisfying the graph equation. -/
theorem section_lift{s v:ℕ}(hs:Speeds B l s v)
  (ha:500*l*a≤253*B.a)(hw:500*l*w≤253*B.b)
  {U:Type} [CommRing U](φ:MvPolynomial Y E →+* U)
  (hW:φ (inc E (sep R))*φ (W E)=φ (inc E (num d R)))
  (hf:Section d R a w e (n*(500*l)) F):
  ∃P,(chart B hs.pos R).lifts P (n+1) ∧
   φ (inc E F)=φ (inc E (sep R))^e*φ P:=by
 have hh:=hf.normal
 clear hf
 induction hh with
 | term i r j o t G ho ht he hv hg hk=>
  obtain⟨p,q,hpq,hr,hj,hwidth⟩:=pack hs.pos hv
  have hz:WeightCap B.S (B.a*(253*p)) G:=by
   rw[hs.first]
   exact ho.mono (fits_limit ha (by omega) hwidth)
  have hy:WeightCap B.T (B.b*(253*p)) G:=by
   rw[hs.second]
   exact ht.mono (fits_limit hw (by omega) hwidth)
  refine⟨(inc E G*W E^r)*V R^j,lifts_mono
   (lifts_mul (chart_base B hs.pos hz hy hr) (chart_high B hs.pos hj)) hpq,?_⟩
  rw[←he]
  simp only[V,map_mul,map_pow,←hW,pow_add,mul_pow]
  ring
 | sub _ _ ih iq=>
  obtain⟨P,hp,he⟩:=ih
  obtain⟨Q,hq,he'⟩:=iq
  exact⟨P-Q,lifts_sub hp hq,by rw[map_sub,map_sub,map_sub,he,he',mul_sub]⟩
theorem scaled_lift{s v:ℕ}(hs:Speeds B l s v)(hs':109≤ s)(hv:109≤v)
  {U:Type} [CommRing U](φ:MvPolynomial Y E →+* U)
  (hW:φ (inc E (sep R))*φ (W E)=φ (inc E (num d R)))
  (hf:Section d R (s/2) ((v+1)/2) e n F):
  ∃P,(chart B hs.pos R).lifts P (n+1) ∧
   φ (inc E (F^(500*l)))=φ (inc E (sep R))^((500*l)*e)*φ P:=by
 have hp:=Section.pow hf (500*l)
 rw[mul_comm (500*l) n] at hp
 refine section_lift B hs ?_ ?_ φ hW hp
 · rw[mul_comm 500 l,mul_assoc]
   exact(Nat.mul_le_mul_left l (show 500*(s/2)≤253*s by omega)).trans
    (by rw[mul_left_comm];exact Nat.mul_le_mul_left _ hs.horizontal)
 · rw[mul_comm 500 l,mul_assoc]
   exact(Nat.mul_le_mul_left l (show 500*((v+1)/2)≤253*v by omega)).trans
    (by rw[mul_left_comm];exact Nat.mul_le_mul_left _ hs.vertical)
end Aster71.MidPole
end
/-! Projection of the regular graph to its four original coordinates.
The fifth coordinate is W = A / D. All comparisons below take place on
the open set D ≠ 0. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.MidPole
open MvPolynomial Finset Filter Module Koala73.Geometry
open scoped Classical
local notation "J" => Fin 4
local notation "Y" => Option J
local notation "Poly" => MvPolynomial J
local notation "Ext" => MvPolynomial Y
variable{E:Type} [Field E]{F D A:Poly E}{f:Ext E}
 {P:Ideal (Poly E)}{Q:Ideal (Ext E)}{x:J→E}{n k:ℕ}
theorem degree_induct{σ:Type}(T:ℕ→MvPolynomial σ E→ Prop)
  (c:∀n a,T n (C a))(add:∀n p q,T n p→T n q→T n (p+q))
  (step:∀n p i,T n p→T (n+1) (p*MvPolynomial.X i))
  {p:MvPolynomial σ E}(hp:p.totalDegree≤n):T n p:=by
 have mono (m:σ →₀ ℕ) (a:E) (h:m.degree≤n):T n (monomial m a):=by
  clear hp
  induction n generalizing m with
  | zero=>
   have hm:=(Finsupp.degree_eq_zero_iff _).mp (Nat.eq_zero_of_le_zero h)
   rw[hm,monomial_zero']
   exact c _ _
  | succ n ih=>
   by_cases hm:m=0
   · rw[hm,monomial_zero'];exact c _ _
   obtain⟨i,hi⟩:∃i,m i≠0:=by
    by_contra! h'
    exact hm (by ext i;exact h' i)
   let u:=m-Finsupp.single i 1
   have he:m=u+Finsupp.single i 1:=by
    ext j
    by_cases hj:i=j
    · subst j
      simp[u];omega
    simp[u,Finsupp.single_apply,hj]
   rw[he,map_add,Finsupp.degree_single] at h
   rw[he,monomial_add_single,pow_one]
   exact step n _ _ (ih u (by omega))
 have hs (s:Finset (σ →₀ ℕ)) (hh:s⊆p.support):
   T n (∑m∈s,monomial m (p.coeff m)):=by
  induction s using Finset.induction_on with
  | empty=>rw[sum_empty];simpa using c n 0
  | @insert m s hm ih=>
   rw[sum_insert hm]
   exact add n _ _ (mono m _ ((le_totalDegree (hh (mem_insert_self ..))).trans hp))
    (ih fun _ hx=>hh (mem_insert_of_mem hx))
 exact(as_sum p).symm ▸ hs p.support le_rfl
def base(Q:Ideal (Ext E)):Ideal (Poly E):=Ideal.comap (inc E) Q
def inclusion(Q:Ideal (Ext E)):Poly E ⧸ base Q →ₐ[E] Ext E ⧸ Q:=
 Ideal.quotientMapₐ _ (inc E) le_rfl
theorem inclusion_inj(Q:Ideal (Ext E)):Function.Injective (inclusion Q):=by
 intro x y h
 obtain⟨a,rfl⟩:=Ideal.Quotient.mk_surjective x
 obtain⟨b,rfl⟩:=Ideal.Quotient.mk_surjective y
 change Ideal.Quotient.mk Q (inc E a)=Ideal.Quotient.mk Q (inc E b) at h
 rw[Ideal.Quotient.eq,←map_sub] at h
 exact Ideal.Quotient.eq.mpr h
def eqn(D A:Poly E):=inc E D*W E-inc E A
def liftPoint(D A:Poly E)(x:J→E):Y→E
 | some i=>x i
 | none=>eval x A/eval x D
theorem inc_eval(y:Y→E)(F:Poly E):
  eval y (inc E F)=eval (y ∘ some) F:=by
 simp[inc,eval_rename]
theorem inc_thick{y:Y→E}(hf:F∈thick (y ∘ some) n):
  inc E F∈thick y n:=by
 have h:Ideal.map (inc E) (thick (y ∘ some) 1)≤thick y 1:=by
  rw[Ideal.map_le_iff_le_comap]
  intro G hG
  change inc E G∈thick y 1
  rw[thick_one,aeval_eq_eval,inc_eval,←aeval_eq_eval]
  exact thick_one.mp hG
 have he:Ideal.map (inc E) (thick (y ∘ some) n)≤thick y n:=by
  rw[thick_eq_pow,thick_eq_pow y,Ideal.map_pow]
  exact Ideal.pow_right_mono h _
 exact he (Ideal.mem_map_of_mem _ hf)
theorem midgraph_exists(hp:P.IsPrime)(hs:D∉P)(A:Poly E):
  ∃Q:Ideal (Ext E),Q.IsPrime∧base Q=P∧eqn D A∈Q:=by
 obtain⟨K,inst,φ,rfl⟩:=prime_map hp
 let v:Y→K:=fun i=>Option.elim i (φ A/φ D) (fun j=>φ (MvPolynomial.X j))
 let ψ:Ext E →+* K:=eval₂Hom (φ.comp MvPolynomial.C) v
 have he:ψ.comp (inc E).toRingHom=φ:=by
  ext
  · simp[ψ,inc]
  · simp[ψ,inc,v,eval₂Hom_X']
 have hf (p:Poly E):ψ (inc E p)=φ p:=DFunLike.congr_fun he p
 refine⟨RingHom.ker ψ,RingHom.ker_isPrime _,?_,?_⟩
 · ext p
   change ψ (inc E p)=0↔φ p=0
   rw[hf]
 change ψ (eqn D A)=0
 have hd:φ D≠0:=hs
 have hw:ψ (W E)=φ A/φ D:=by simp[ψ,v,W,eval₂Hom_X']
 rw[eqn,map_sub,map_mul,hf,hf,hw,mul_div_cancel₀ _ hd,sub_self]
theorem midgraph_clear(D A:Poly E)(hd:D.totalDegree+1≤k)(ha:A.totalDegree≤k)
  (hf:f.totalDegree≤n):
  ∃g:Poly E,g.totalDegree≤n*k ∧
   inc E D^n*f-inc E g∈Ideal.span {eqn D A}:=by
 let I:=Ideal.span {eqn D A}
 let φ:=Ideal.Quotient.mk I
 have he:φ (inc E D)*φ (W E)=φ (inc E A):=by
  rw[←map_mul]
  exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton_self _)
 have ht:∃g:Poly E,g.totalDegree≤n*k ∧
   φ (inc E D)^n*φ f=φ (inc E g):=by
  refine degree_induct (fun m p=> ∃g:Poly E,g.totalDegree≤ m*k ∧
   φ (inc E D)^m*φ p=φ (inc E g)) ?_ ?_ ?_ hf
  · intro m c
    refine⟨D^m*C c,(totalDegree_mul ..).trans ?_,?_⟩
    · rw[totalDegree_C,add_zero]
      exact(totalDegree_pow ..).trans (Nat.mul_le_mul_left _ (by omega))
    · rw[map_mul (inc E),map_pow (inc E),show inc E (C c)=C c from (inc E).commutes _,
       map_mul φ,map_pow]
  · rintro m p q ⟨g,hg,hp⟩ ⟨g',hg',hq⟩
    exact⟨g+g',(totalDegree_add ..).trans (max_le hg hg'),
     by rw[map_add,mul_add,hp,hq,map_add,map_add]⟩
  · rintro m p i ⟨g,hg,hp⟩
    rw[Nat.succ_mul]
    cases i with
    | none=>
     refine⟨g*A,(totalDegree_mul ..).trans (Nat.add_le_add hg ha),?_⟩
     rw[pow_succ,map_mul,mul_mul_mul_comm,hp,he,map_mul,map_mul]
    | some i=>
     refine⟨g*(D*MvPolynomial.X i),(totalDegree_mul ..).trans
      (Nat.add_le_add hg ((totalDegree_mul ..).trans ?_)),?_⟩
     · rw[totalDegree_X];exact hd
     rw[pow_succ,map_mul,mul_mul_mul_comm,hp,map_mul (inc E),map_mul (inc E)]
     simp only[inc,rename_X,map_mul]
 obtain⟨g,hg,heq⟩:=ht
 refine⟨g,hg,Ideal.Quotient.eq.mp ?_⟩
 rw[map_mul,map_pow]
 exact heq
theorem midgraph_dimension(hp:Q.IsPrime)(he:eqn D A∈Q)(hd:D∉base Q):
  dim (base Q)=dim Q:=by
 refine le_antisymm (natDegree_affineHilbertPolynomial_le_of_injective _ (inclusion_inj Q)) ?_
 let c:=D.totalDegree+1+A.totalDegree
 letI:=hp
 let δ:=Ideal.Quotient.mk Q (inc E D)
 have hδ:δ≠0:=fun h=>hd (show inc E D∈Q from Ideal.Quotient.eq_zero_iff_mem.mp h)
 have hh (n:ℕ):affineHilbertFunction Q n≤affineHilbertFunction (base Q) (n*c):=by
  let U:=quotientDegreeLE Q n
  let T:=quotientDegreeLE (base Q) (n*c)
  let μ:=LinearMap.mulLeft E (δ^n)
  have hi:Function.Injective μ:=fun _ _ h=>mul_left_cancel₀ (pow_ne_zero _ hδ) h
  have hs:U.map μ≤T.map (inclusion Q).toLinearMap:=by
   rintro _ ⟨z,hz,rfl⟩
   obtain⟨p,hp',rfl⟩:=mem_quotientDegreeLE.mp hz
   obtain⟨g,hg,h⟩:=midgraph_clear D A (k:=c) (by unfold c;omega) (by unfold c;omega) hp'
   refine⟨_,mk_mem_quotientDegreeLE hg,?_⟩
   change Ideal.Quotient.mk Q (inc E g)=δ^n*Ideal.Quotient.mk Q p
   unfold δ
   rw[←map_pow,←map_mul]
   exact(Ideal.Quotient.eq.mpr ((Ideal.span_singleton_le_iff_mem _).mpr he h)).symm
  change finrank E U≤finrank E T
  rw[(Submodule.equivMapOfInjective μ hi U).finrank_eq,
   (Submodule.equivMapOfInjective (inclusion Q).toLinearMap (inclusion_inj Q) T).finrank_eq]
  exact Submodule.finrank_mono hs
 let M:=(affineHilbertPolynomial (base Q)).comp (Polynomial.X*Polynomial.C (c:ℚ))
 have ht:Tendsto (fun n:ℕ=>n*c) atTop atTop:=by
  exact tendsto_atTop_mono (f:=fun n:ℕ=>n)
   (fun n=>Nat.le_mul_of_pos_right _ (by unfold c;omega)) tendsto_id
 have hb:∀ᶠ n:ℕ in atTop,(affineHilbertPolynomial Q).eval (n:ℚ)≤M.eval (n:ℚ):=by
  filter_upwards [eventually_eval_affineHilbertPolynomial Q,
   ht.eventually (eventually_eval_affineHilbertPolynomial (base Q))] with n hq hl
  unfold M
  rw[hq,Polynomial.eval_comp,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C,
   ←Nat.cast_mul,hl]
  exact_mod_cast hh n
 have hn:=(Polynomial.natDegree_le_of_eventually_eval_natCast_le
  (eventually_eval_affineHilbertPolynomial_nonneg Q) hb).1
 apply hn.trans
 unfold M
 rw[Polynomial.natDegree_comp]
 have hb':(Polynomial.X*Polynomial.C (c:ℚ)).natDegree≤1:=
  (Polynomial.natDegree_mul_le ..).trans (by simp)
 simpa[dim] using Nat.mul_le_mul_left (affineHilbertPolynomial (base Q)).natDegree hb'
section Jets
variable{σ:Type}{U:Ideal (MvPolynomial σ E)}{y:σ→E}
  {H G:MvPolynomial σ E}
theorem inverse_jet(h:eval y H≠0)(n:ℕ):
  ∃F,1-H*F∈thick y (n+1):=by
 let c:=C (σ:=σ) (eval y H)⁻¹
 have h₁:1-H*c∈thick y 1:=by
  rw[thick_one,aeval_eq_eval,map_sub,map_one,map_mul,eval_C,mul_inv_cancel₀ h,sub_self]
 induction n with
 | zero=>exact⟨c,h₁⟩
 | succ n ih=>
  obtain⟨F,hF⟩:=ih
  refine⟨c+(1-H*c)*F,?_⟩
  rw[show 1-H*(c+(1-H*c)*F)=(1-H*F)*(1-H*c) by ring]
  rw[thick_eq_pow] at hF ⊢
  rw[pow_succ]
  exact Ideal.mul_mem_mul hF h₁
theorem cancel_jet(hh:eval y H≠0)(hu:thick y (n+1)≤U)
  (hf:H*G∈U):G∈U:=by
 obtain⟨F,hF⟩:=inverse_jet hh n
 rw[show G=F*(H*G)+G*(1-H*F) by ring]
 exact U.add_mem (U.mul_mem_left F hf) (U.mul_mem_left G (hu hF))
end Jets
def sectionAt(F:Poly E):Embedding E J Y where
 tile:=aeval (fun i=>Option.elim i F MvPolynomial.X)
 slot:=some
 unit:=by intro i;rw[aeval_X];rfl
theorem sectionAt_inc(F G:Poly E):(sectionAt F).tile (inc E G)=G:=by
 have he:(sectionAt F).tile.comp (inc E)=AlgHom.id E (Poly E):=by
  ext i
  simp[sectionAt,inc]
 exact DFunLike.congr_fun he G
theorem approximate(hd:eval x D≠0)(A:Poly E)(n:ℕ):
  ∃F:Poly E,(sectionAt F).image x=liftPoint D A x∧D*F-A∈thick x (n+1):=by
 obtain⟨g,hg⟩:=inverse_jet hd n
 have he:D*(g*A)-A∈thick x (n+1):=by
  rw[show D*(g*A)-A=(-A)*(1-D*g) by ring]
  exact Ideal.mul_mem_left _ _ hg
 refine⟨g*A,?_,he⟩
 have h₁:D*(g*A)-A∈thick x 1:=by
  rw[thick_eq_pow] at he
  have hl:=Ideal.pow_le_pow_right (I:=thick x 1) (show 1≤n+1 by omega)
  rw[pow_one] at hl
  exact hl he
 rw[thick_one,aeval_eq_eval,map_sub,map_mul,sub_eq_zero] at h₁
 funext i
 cases i with
 | some i=>exact(sectionAt (g*A)).value x i
 | none=>
  change eval x ((sectionAt (g*A)).tile (MvPolynomial.X none))=eval x A/eval x D
  rw[sectionAt,aeval_X]
  exact(eq_div_iff hd).mpr ((mul_comm _ _).trans h₁)
theorem local_size(he:eqn D A∈Q)(hd:eval x D≠0)(n:ℕ):
  localSize Q (liftPoint D A x) n=localSize (base Q) x n:=by
 obtain⟨g,hg,hg'⟩:=approximate hd A n
 let B:=sectionAt g
 let U:=base Q⊔thick x (n+1)
 let y:=liftPoint D A x
 let L:=Q⊔thick y (n+1)
 have hEq:B.tile (eqn D A)∈thick x (n+1):=by
  unfold B
  rw[eqn,map_sub,map_mul,sectionAt_inc,sectionAt_inc]
  change D*aeval (fun i:Y=>Option.elim i g MvPolynomial.X) (MvPolynomial.X none)-A∈_
  rw[aeval_X]
  exact hg'
 have hloc:L=B.pull U:=by
  refine le_antisymm (sup_le ?_ ?_) ?_
  · intro p hp
    obtain⟨q,_,h⟩:=midgraph_clear D A (k:=D.totalDegree+1+A.totalDegree)
     (by omega) (by omega) (le_refl p.totalDegree)
    have hq:q∈base Q:=by
     have hh:=Q.sub_mem (Q.mul_mem_left (inc E D^p.totalDegree) hp)
      ((Ideal.span_singleton_le_iff_mem _).mpr he h)
     rw[sub_sub_cancel] at hh
     exact hh
    have h':B.tile (inc E D^p.totalDegree*p-inc E q)∈U:=by
     have hle:Ideal.span {eqn D A}≤B.pull (thick x (n+1)):=
      (Ideal.span_singleton_le_iff_mem _).mpr hEq
     exact Ideal.mem_sup_right (hle h)
    have hac (f:Poly E):B.tile (inc E f)=f:=sectionAt_inc g f
    rw[map_sub,map_mul,map_pow,hac,hac] at h'
    have h'':=U.add_mem h' (show q∈U from Ideal.mem_sup_left hq)
    rw[sub_add_cancel] at h''
    exact cancel_jet (H:=D^p.totalDegree) (by rw[map_pow];exact pow_ne_zero _ hd)
     (show thick x (n+1)≤U from le_sup_right) h''
  · change thick y (n+1)≤B.pull U
    rw[show y=B.image x from hg.symm]
    exact(B.thick_map x _).trans (Ideal.comap_mono le_sup_right)
  intro p hp
  have hi:∀t∈U,inc E t∈L:=by
   intro t ht
   obtain⟨a,ha,b,hb,rfl⟩:=Submodule.mem_sup.mp ht
   rw[map_add]
   exact L.add_mem (Ideal.mem_sup_left ha)
    (Ideal.mem_sup_right (inc_thick (y:=y) hb))
  have hw:inc E g-W E∈L:=by
   have hm:=hi _ (Ideal.mem_sup_right hg')
   rw[map_sub,map_mul] at hm
   refine cancel_jet (y:=y) (H:=inc E D) (by rw[inc_eval];exact hd)
    (show thick y (n+1)≤L from le_sup_right) ?_
   rw[mul_sub]
   have h₀:=L.sub_mem hm (show eqn D A∈L from Ideal.mem_sup_left he)
   rw[eqn,sub_sub_sub_cancel_right] at h₀
   exact h₀
  have hc:inc E (B.tile p)-p∈L:=by
   let π:=Ideal.Quotient.mkₐ E L
   have hh:π.comp ((inc E).comp B.tile)=π:=by
    ext i
    cases i with
    | some i=>
     rw[AlgHom.comp_apply,AlgHom.comp_apply,show B.tile (MvPolynomial.X (some i)) =
      MvPolynomial.X i from B.unit i]
     simp[inc]
    | none=>
     rw[AlgHom.comp_apply,AlgHom.comp_apply]
     change Ideal.Quotient.mk L (inc E (aeval
      (fun i:Y=>Option.elim i g MvPolynomial.X) (MvPolynomial.X none))) =
      Ideal.Quotient.mk L (W E)
     rw[aeval_X]
     exact Ideal.Quotient.eq.mpr hw
   exact Ideal.Quotient.eq.mp (DFunLike.congr_fun hh p)
  have ht:=L.sub_mem (hi (B.tile p) hp) hc
  rw[sub_sub_cancel] at ht
  exact ht
 rw[←B.local_eq (base Q) x n]
 unfold localSize
 rw[B.pull_local]
 exact congrArg (fun I:Ideal (Ext E)=>finrank E (Ext E ⧸ I)) hloc
end Aster71.MidPole
end
end
section
set_option linter.all false
set_option Elab.async false
/-! Filtered rank on the derivative graph. A layer with W exponent k
has the forced factor S^(2*k-m) when k is above m/2. Multiples of D in
this layer reduce to the preceding layer by D W = A. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.MidPole
open MvPolynomial Finset Filter Module Koala73.Geometry
open scoped Classical
local notation "J" => Fin 4
local notation "Y" => Option J
local notation "Poly" => MvPolynomial J
local notation "Ext" => MvPolynomial Y
section Subspace
variable{E U:Type} [Field E][CommRing U][Algebra E U]
def times(x:U)(V:Submodule E U):=V.map (LinearMap.mul E U x)
instance times_finite {x:U} {V:Submodule E U} [FiniteDimensional E V]:
  FiniteDimensional E (times x V):=by unfold times;infer_instance
theorem times_rank[IsDomain U]{x:U}(hx:x≠0)(V:Submodule E U):
  finrank E (times x V)=finrank E V:=
 (Submodule.equivMapOfInjective (LinearMap.mul E U x)
  (fun _ _ h=>mul_left_cancel₀ hx h) V).finrank_eq.symm
theorem residual_rank[IsDomain U]{D x:U}(hD:D≠0)
  {V M P:Submodule E U} [FiniteDimensional E V][FiniteDimensional E M]
  (h₁:∀z∈P,D*z∈V)(h₂:∀z∈P,x*(D*z)∈M):
  finrank E (M⊔times x V:Submodule E U)+finrank E P≤finrank E M+finrank E V:=by
 by_cases hx:x=0
 · have h:times x V= ⊥ := by simp[times,hx]
   rw[h,sup_bot_eq]
   have h':times D P≤V:=by rintro _ ⟨z,hz,rfl⟩;exact h₁ z hz
   exact Nat.add_le_add_left ((times_rank hD P).ge.trans (Submodule.finrank_mono h')) _
 have hi:times (x*D) P≤M⊓times x V:=by
  rintro _ ⟨z,hz,rfl⟩
  change x*D*z∈M⊓times x V
  rw[mul_assoc]
  exact⟨h₂ z hz,D*z,h₁ z hz,rfl⟩
 have he:=Submodule.finrank_sup_add_finrank_inf_eq M (times x V)
 have hr:=Submodule.finrank_mono hi
 rw[times_rank (mul_ne_zero hx hD)] at hr
 rw[times_rank hx V] at he
 omega
end Subspace
variable{E:Type} [Field E]{d:Derivation ℤ E E}
 {R D A S F:Poly E}{Q:Ideal (Ext E)}{x y:Ext E ⧸ Q}
 {s v a w l m n i j k z r t:ℕ}{B:Box J}
abbrev up(Q:Ideal (Ext E)) (F:Poly E):=Ideal.Quotient.mk Q (inc E F)
abbrev pole(Q:Ideal (Ext E)):=Ideal.Quotient.mk Q (W E)
def level(B:Box J)(l:ℕ)(Q:Ideal (Ext E))(n:ℕ):=
 (B.view (base Q) (B.a*n/(500*l)) (B.b*n/(500*l))).map (inclusion Q).toLinearMap
def H(B:Box J)(l:ℕ)(Q:Ideal (Ext E))(n:ℕ):=finrank E (level B l Q n)
instance level_finite:FiniteDimensional E (level B l Q n):=by unfold level;infer_instance
theorem level_iff:x∈level B l Q n↔
  ∃f∈B.frame E (B.a*n/(500*l)) (B.b*n/(500*l)),up Q f=x:=by
 constructor
 · rintro ⟨u,hu,rfl⟩
   obtain⟨f,hf,rfl⟩:=B.mem_view.mp hu
   exact⟨f,hf,rfl⟩
 · rintro ⟨f,hf,rfl⟩
   exact⟨_,B.mem_view.mpr ⟨f,hf,rfl⟩,rfl⟩
theorem H_eq:H B l Q n =
  B.size (base Q) (B.a*n/(500*l)) (B.b*n/(500*l)):=
 (Submodule.equivMapOfInjective (inclusion Q).toLinearMap (inclusion_inj Q) _).finrank_eq.symm
theorem H_chart(hl:0<l)(B:Box J)(Q:Ideal (Ext E))(n:ℕ):
  H B l Q (n*(500*l))=affineHilbertFunction ((B.chart E).pull (base Q)) n:=by
 rw[H_eq,←mul_assoc B.a n,←mul_assoc B.b n,Nat.mul_div_cancel _ (by omega:0<500*l),
  Nat.mul_div_cancel _ (by omega:0<500*l),B.size_chart]
theorem level_mono(hm:n≤ m):level B l Q n≤level B l Q m:=
 Submodule.map_mono (B.view_mono
  (Nat.div_le_div_right (Nat.mul_le_mul_left _ hm))
  (Nat.div_le_div_right (Nat.mul_le_mul_left _ hm)))
theorem H_mono(B:Box J)(l:ℕ)(Q:Ideal (Ext E)):Monotone (H B l Q):=
 fun _ _ h=>Submodule.finrank_mono (level_mono h)
theorem level_mul(hl:0<l)(hx:x∈level B l Q i)(hy:y∈level B l Q j):
  x*y∈level B l Q (i+j):=by
 obtain⟨p,hp,rfl⟩:=level_iff.mp hx
 obtain⟨q,hq,rfl⟩:=level_iff.mp hy
 have hb (b:ℕ):b*i/(500*l)+b*j/(500*l)≤b*(i+j)/(500*l):=by
  rw[Nat.le_div_iff_mul_le (by omega:0<500*l),add_mul,mul_add]
  exact Nat.add_le_add (Nat.div_mul_le_self ..) (Nat.div_mul_le_self ..)
 exact level_iff.mpr ⟨_,B.frame_mono (hb _) (hb _) (B.frame_mul hp hq),
  by simp only[up,map_mul]⟩
theorem level_one(B:Box J)(l:ℕ)(Q:Ideal (Ext E))(n:ℕ):
  (1:Ext E ⧸ Q)∈level B l Q n:=
 level_iff.mpr ⟨_,B.one_frame E _ _,by simp[up]⟩
theorem level_pow(hl:0<l)(hx:x∈level B l Q i)(n:ℕ):
  x^n∈level B l Q (n*i):=by
 induction n with
 | zero=>rw[pow_zero];exact level_one ..
 | succ n ih=>rw[pow_succ,Nat.succ_mul];exact level_mul hl ih hx
theorem level_of_cap(hs:Speeds B l s v)(ho:WeightCap (fun _=>1) a F)
  (ht:WeightCap Fin.val w F)(ha:500*a≤n*s)(hw:500*w≤n*v):
  up Q F∈level B l Q n:=by
 have hl:0<500*l:=by have:=hs.pos;omega
 refine level_iff.mpr ⟨F,B.mem_frame.mpr ⟨?_,?_⟩,rfl⟩
 · rw[hs.first]
   apply ho.mono
   rw[Nat.le_div_iff_mul_le hl]
   calc
    _=l*(500*a):=by ring
    _≤l*(n*s):=Nat.mul_le_mul_left _ ha
    _=l*s*n:=by ring
    _≤_:=Nat.mul_le_mul_right _ hs.horizontal
 · rw[hs.second]
   apply ht.mono
   rw[Nat.le_div_iff_mul_le hl]
   calc
    _=l*(500*w):=by ring
    _≤l*(n*v):=Nat.mul_le_mul_left _ hw
    _=l*v*n:=by ring
    _≤_:=Nat.mul_le_mul_right _ hs.vertical
/-- D and A can use the wider allowance 270. S always fits in 253. -/
structure Room(B:Box J) (l:ℕ) (Q:Ideal (Ext E)) (D A S:Poly E):Prop where
 pos:0<l
 nonzero:up Q D≠0
 graph:pole Q*up Q D=up Q A
 den:up Q D∈level B l Q 270
 num:up Q A∈level B l Q 270
 lastSlot:up Q S∈level B l Q 253
theorem room(hs:Speeds B l s v)(hs':109≤ s)(hv:109≤v)
  (hz:Data R (s/2) ((v+1)/2))(hd:sep R∉base Q)(he:eqn (sep R) (num d R)∈Q):
  Room B l Q (sep R) (num d R) (last R):=by
 refine⟨hs.pos,fun h=>hd (show inc E (sep R)∈Q from Ideal.Quotient.eq_zero_iff_mem.mp h),?_,?_,?_,?_⟩
 · rw[mul_comm]
   exact(show up Q (sep R)*pole Q=up Q (num d R) by
    unfold up pole
    rw[←map_mul]
    exact Ideal.Quotient.eq.mpr he)
 · exact level_of_cap hs hz.sep_bounds.1 hz.sep_bounds.2 (by omega) (by omega)
 · exact level_of_cap hs (hz.num_bounds d).1 (hz.num_bounds d).2 (by omega) (by omega)
 · exact level_of_cap hs hz.last_bounds.1 hz.last_bounds.2 (by omega) (by omega)
/-- Exponent of S that is present after combining W and V powers. -/
def need(m k:ℕ):=2*k-m
def width(m k:ℕ):=253*(m-need m k)
def factor(Q:Ideal (Ext E))(S:Poly E)(m k:ℕ):=pole Q^k*up Q S^need m k
def layer(B:Box J)(l:ℕ)(Q:Ideal (Ext E))(S:Poly E)(m z k:ℕ):=
 times (factor Q S m k) (level B l Q (width m k+270*(z+1)))
def rows(B:Box J)(l:ℕ)(Q:Ideal (Ext E))(S:Poly E)(m z:ℕ):
  ℕ→ Submodule E (Ext E ⧸ Q)
 | 0=>layer B l Q S m z 0
 | k+1=>rows B l Q S m z k⊔layer B l Q S m z (k+1)
instance layer_finite:FiniteDimensional E (layer B l Q S m z k):=by unfold layer;infer_instance
instance rows_finite:FiniteDimensional E (rows B l Q S m z k):=by
 induction k with
 | zero=>rw[rows];infer_instance
 | succ k ih=>rw[rows];infer_instance
theorem inside_rows(h:i≤k):layer B l Q S m z i≤rows B l Q S m z k:=by
 induction k with
 | zero=>rw[show i=0 by omega,rows]
 | succ k ih=>
  rw[rows]
  rcases eq_or_lt_of_le h with he|he
  · rw[he];exact le_sup_right
  exact(ih (by omega)).trans le_sup_left
theorem Room.reduction(h:Room B l Q D A S)(hk:k+1≤ m)
  (hx:x∈level B l Q (width m (k+1)+270*z)):
  factor Q S m (k+1)*(up Q D*x)∈rows B l Q S m z k:=by
 let j:=need m (k+1)-need m k
 have hsum:need m k+j=need m (k+1):=by unfold j need;omega
 have hn:253*j+(270+(width m (k+1)+270*z))≤width m k+270*(z+1):=by
  unfold width j need
  omega
 have hy:=level_mul h.pos (level_pow h.pos h.lastSlot j) (level_mul h.pos h.num hx)
 apply inside_rows (le_refl k)
 refine⟨_,level_mono (by rw[mul_comm j];exact hn) hy,?_⟩
 change factor Q S m k*_=_
 rw[factor,factor,←hsum,pow_add,pow_succ,←h.graph]
 ring
theorem Room.bound[Q.IsPrime](h:Room B l Q D A S)(hk:k≤ m)(z:ℕ):
  finrank E (rows B l Q S m z k) +
    ∑i∈range k,H B l Q (width m (i+1)+270*z) ≤
   H B l Q (253*m+270*(z+1)) + ∑i∈range k,H B l Q (width m (i+1)+270*(z+1)):=by
 induction k with
 | zero=>
  have he:factor Q S m 0=1:=by simp[factor,need]
  rw[rows,layer,he,times_rank one_ne_zero,
   show width m 0=253*m by unfold width need;omega]
  simp[H]
 | succ k ih=>
  have step:=residual_rank (M:=rows B l Q S m z k)
   (V:=level B l Q (width m (k+1)+270*(z+1)))
   (P:=level B l Q (width m (k+1)+270*z)) h.nonzero
   (fun _ hx=>level_mono (by omega) (level_mul h.pos h.den hx))
   (fun _ hx=>h.reduction hk hx)
  rw[rows,sum_range_succ,sum_range_succ]
  simp only[layer,H] at *
  have hb:=ih (by omega)
  omega
/-- Products of chart slots, before collecting equal powers of W. -/
inductive Cover(B:Box J) (l:ℕ) (Q:Ideal (Ext E)) (S:Poly E) (m:ℕ):
  (Ext E ⧸ Q)→ Prop
 | single (r j:ℕ) (x:Ext E ⧸ Q) (hr:2*r+j≤ m)
   (hx:x∈level B l Q (253*(m-j))):
   Cover B l Q S m (pole Q^r*(up Q S*pole Q)^j*x)
 | add {x y:Ext E ⧸ Q} (hx:Cover B l Q S m x) (hy:Cover B l Q S m y):
   Cover B l Q S m (x+y)
namespace Cover
theorem mul_single(hl:0<l)(hx:Cover B l Q S m x)(hr:2*r+j≤n)
  (hy:y∈level B l Q (253*(n-j))):
  Cover B l Q S (m+n) (x*(pole Q^r*(up Q S*pole Q)^j*y)):=by
 induction hx with
 | single p q u hp hu=>
  have hz:=single (S:=S) (m:=m+n) (p+r) (q+j) (u*y)
   (by omega) (level_mono (by omega) (level_mul hl hu hy))
  rw[pow_add,pow_add] at hz
  convert hz using 1
  ring
 | add _ _ ih iq=>rw[add_mul];exact ih.add iq
theorem mul(hl:0<l)(hx:Cover B l Q S m x)(hy:Cover B l Q S n y):
  Cover B l Q S (m+n) (x*y):=by
 induction hy with
 | single r j u hr hu=>exact mul_single hl hx hr hu
 | add _ _ ih iq=>rw[mul_add];exact ih.add iq
theorem collect(hl:0<l)(hS:up Q S∈level B l Q 253)(hx:Cover B l Q S m x)(z:ℕ):
  x∈rows B l Q S m z m:=by
 induction hx with
 | single r j u hr hu=>
  let k:=r+j
  have hk:k≤ m:=by unfold k;omega
  have hj:need m k≤j:=by unfold need k;omega
  let p:=j-need m k
  have hj':need m k+p=j:=by unfold p;omega
  have hv:=level_mul hl (level_pow hl (show up Q S∈level B l Q 253 from by
   exact hS) p) hu
  have hw:p*253+253*(m-j)≤width m k+270*(z+1):=by unfold width;omega
  apply inside_rows hk
  refine⟨_,level_mono hw hv,?_⟩
  change factor Q S m k*_=_
  rw[factor,show k=r+j from rfl,pow_add,mul_pow]
  have he:up Q S^need m k*up Q S^p=up Q S^j:=by rw[←pow_add,hj']
  rw[←he]
  ring
 | add _ _ ih iq=>exact Submodule.add_mem _ ih iq
theorem slot(hl:0<l)(i:Slots B l):
  Cover B l Q (last R) (500*l) (Ideal.Quotient.mk Q ((chart B hl R).tile (MvPolynomial.X i))):=by
 have he:(chart B hl R).tile (MvPolynomial.X i)=tile B l R i:=aeval_X ..
 rw[he]
 cases i with
 | inr j=>
  have h:=single (S:=last R) (m:=500*l) 0 j.val 1 (by omega)
   (level_one B l Q (253*(500*l-j.val)))
  simpa[tile,V,up,pole] using h
 | inl z=>
  obtain⟨p,i⟩:=z
  have hm:monomial p.val 1∈B.frame E (B.a*253) (B.b*253):=by
   rw[Box.frame,mem_restrictSupport_iff]
   rw[support_monomial,ite_eq_right one_ne_zero,Finset.coe_singleton,Set.singleton_subset_iff]
   exact p.property
  have hz:up Q (monomial p.val 1)∈level B l Q (253*(500*l-0)):=by
   apply level_iff.mpr
   rw[Nat.sub_zero,←mul_assoc B.a 253,←mul_assoc B.b 253,Nat.mul_div_cancel _ (by omega:0<500*l),
    Nat.mul_div_cancel _ (by omega:0<500*l)]
   exact⟨_,hm,rfl⟩
  have h:=single (S:=last R) (m:=500*l) i.val 0 _ (by omega) hz
  simpa[tile,up,pole,mul_comm] using h
theorem polynomial(hl:0<l){p:MvPolynomial (Slots B l) E}(hp:p.totalDegree≤n):
  Cover B l Q (last R) (n*(500*l)) (Ideal.Quotient.mk Q ((chart B hl R).tile p)):=by
 refine degree_induct (fun k f=>
  Cover B l Q (last R) (k*(500*l)) (Ideal.Quotient.mk Q ((chart B hl R).tile f))) ?_ ?_ ?_ hp
 · intro k c
   have hh:up Q (C c)∈level B l Q (253*(k*(500*l)-0)):=by
    exact level_iff.mpr ⟨_,B.mem_frame.mpr ⟨(WeightCap.const c).mono (Nat.zero_le _),
     (WeightCap.const c).mono (Nat.zero_le _)⟩,rfl⟩
   have h:=single (S:=last R) (m:=k*(500*l)) 0 0 _ (by omega) hh
   rw[show(chart B hl R).tile (C c)=C c from (chart B hl R).tile.commutes c]
   simpa[up,inc] using h
 · intro k p q hp hq
   rw[map_add,map_add]
   exact hp.add hq
 · intro k p i hp
   rw[map_mul,map_mul,Nat.succ_mul]
   exact mul hl hp (slot hl i)
end Cover
def midgraph_view(hl:0<l)(R:Poly E)(Q:Ideal (Ext E))(n:ℕ):=
 (quotientDegreeLE ((chart B hl R).pull Q) n).map ((chart B hl R).factor Q).toLinearMap
instance midgraph_finite {hl:0<l}:
  FiniteDimensional E (midgraph_view (B:=B) hl R Q n):=by unfold midgraph_view;infer_instance
def graphH(B:Box J)(hl:0<l)(R:Poly E)(Q:Ideal (Ext E))(n:ℕ):=
 affineHilbertFunction ((chart B hl R).pull Q) n
theorem graphH_rank(hl:0<l)(R:Poly E)(Q:Ideal (Ext E))(n:ℕ):
  graphH B hl R Q n=finrank E (midgraph_view (B:=B) hl R Q n):=
 (Submodule.equivMapOfInjective ((chart B hl R).factor Q).toLinearMap
  ((chart B hl R).factor_bij Q).1 _).finrank_eq
theorem graphH_lower(hl:0<l)(B:Box J)(R:Poly E)(Q:Ideal (Ext E))(n:ℕ):
  affineHilbertFunction ((B.chart E).pull (base Q)) (253*n)≤graphH B hl R Q n:=by
 rw[←B.size_chart,graphH_rank]
 have hle:(B.view (base Q) (B.a*(253*n)) (B.b*(253*n))).map
   (inclusion Q).toLinearMap≤ midgraph_view (B:=B) hl R Q n:=by
  rintro _ ⟨x,hx,rfl⟩
  obtain⟨p,hp,rfl⟩:=B.mem_view.mp hx
  obtain⟨hp₁,hp₂⟩:=B.mem_frame.mp hp
  obtain⟨g,hg,he⟩:=chart_base B (R:=R) hl hp₁ hp₂ (r:=0) (by omega)
  rw[pow_zero,mul_one] at he
  refine⟨_,mk_mem_quotientDegreeLE hg,?_⟩
  change Ideal.Quotient.mk Q ((chart B hl R).tile g)=Ideal.Quotient.mk Q (inc E p)
  rw[he]
 exact(Submodule.equivMapOfInjective (inclusion Q).toLinearMap (inclusion_inj Q) _).finrank_eq.trans_le
  (Submodule.finrank_mono hle)
theorem Room.raw[Q.IsPrime](h:Room B l Q D A (last R))(n z:ℕ):
  graphH B h.pos R Q n + ∑i∈range (n*(500*l)),H B l Q (width (n*(500*l)) (i+1)+270*z) ≤
   H B l Q (253*(n*(500*l))+270*(z+1)) +
   ∑i∈range (n*(500*l)),H B l Q (width (n*(500*l)) (i+1)+270*(z+1)):=by
 have hle:midgraph_view (B:=B) h.pos R Q n≤rows B l Q (last R) (n*(500*l)) z (n*(500*l)):=by
  rintro _ ⟨u,hu,rfl⟩
  obtain⟨p,hp,rfl⟩:=mem_quotientDegreeLE.mp hu
  exact Cover.collect h.pos h.lastSlot (Cover.polynomial h.pos hp) z
 rw[graphH_rank]
 exact(Nat.add_le_add_right (Submodule.finrank_mono hle) _).trans (h.bound le_rfl z)
theorem Room.telescope[Q.IsPrime](h:Room B l Q D A (last R))(n z:ℕ):
  z*graphH B h.pos R Q n + ∑i∈range (n*(500*l)),H B l Q (width (n*(500*l)) (i+1)) ≤
   z*H B l Q (253*(n*(500*l))+270*z) +
   ∑i∈range (n*(500*l)),H B l Q (width (n*(500*l)) (i+1)+270*z):=by
 induction z with
 | zero=>simp
 | succ z ih=>
  have hm:=Nat.mul_le_mul_left z (H_mono B l Q
   (show 253*(n*(500*l))+270*z≤253*(n*(500*l))+270*(z+1) by omega))
  have hs:=h.raw n z
  rw[Nat.succ_mul z,Nat.succ_mul z]
  omega
end Aster71.MidPole
end
/-! A common shift of all layers makes the lost ranks telescope before
we round to the original chart. This removes the need to control any
quasipolynomial of the fractional degree. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.MidPole
open MvPolynomial Finset Filter Module Koala73.Geometry
open scoped Classical
section Estimates
open Polynomial
variable{P:Polynomial ℚ}
theorem eval_quad(h:P.natDegree≤2)(x:ℚ):
  P.eval x=P.coeff 2*x^2+P.coeff 1*x+P.coeff 0:=by
 rw[Polynomial.eval_eq_sum_range' (show P.natDegree<3 by omega)]
 simp[sum_range_succ]
 ring
theorem eval_line(h:P.natDegree≤1)(x:ℚ):
  P.eval x=P.coeff 1*x+P.coeff 0:=by
 rw[Polynomial.eval_eq_sum_range' (show P.natDegree<2 by omega)]
 simp[sum_range_succ]
 ring
theorem coeff_quad_le(h:P.natDegree≤2){a b c:ℚ}
  (he:∀ᶠ n:ℕ in atTop,P.eval (n:ℚ)≤a*(n:ℚ)^2+b*n+c):
  P.coeff 2≤a:=by
 let M:=Polynomial.monomial 2 a+Polynomial.monomial 1 b+Polynomial.C c
 have hm:M.natDegree≤2:=by
  refine(Polynomial.natDegree_add_le ..).trans (max_le ?_ (by simp))
  exact(Polynomial.natDegree_add_le ..).trans
   (max_le (Polynomial.natDegree_monomial_le _) ((Polynomial.natDegree_monomial_le _).trans (by decide)))
 have hh:∀ᶠ n:ℕ in atTop,P.eval (n:ℚ)≤M.eval (n:ℚ):=by
  simpa only[M,Polynomial.eval_add,Polynomial.eval_monomial,Polynomial.eval_C,pow_one] using he
 have ht:=Polynomial.coeff_le_of_natDegree_le_of_eventually_eval_natCast_le h hm hh
 simpa[M,Polynomial.coeff_monomial] using ht
theorem coeff_line_ge(h:P.natDegree≤1){a b:ℚ}
  (he:∀ᶠ n:ℕ in atTop,a*(n:ℚ)+b≤P.eval (n:ℚ)):
  a≤P.coeff 1:=by
 let M:=Polynomial.monomial 1 a+Polynomial.C b
 have hm:M.natDegree≤1:=
  (Polynomial.natDegree_add_le ..).trans (max_le (Polynomial.natDegree_monomial_le _) (by simp))
 have hh:∀ᶠ n:ℕ in atTop,M.eval (n:ℚ)≤P.eval (n:ℚ):=by
  simpa only[M,Polynomial.eval_add,Polynomial.eval_monomial,Polynomial.eval_C,pow_one] using he
 have ht:=Polynomial.coeff_le_of_natDegree_le_of_eventually_eval_natCast_le hm h hh
 simpa[M,Polynomial.coeff_monomial] using ht
theorem ramp_sum(n:ℕ):
  (∑i∈range n,((n:ℚ)-i-1))=n*(n-1:ℚ)/2:=by
 induction n with
 | zero=>simp
 | succ n ih=>
  rw[sum_range_succ,Nat.cast_succ]
  have hh: ∑i∈range n,((n:ℚ)+1-i-1) =
    ∑i∈range n,(((n:ℚ)-i-1)+1):=by
   exact sum_congr rfl fun i _=>by ring
  rw[hh,sum_add_distrib,ih,sum_const,card_range,nsmul_eq_mul]
  ring
theorem area(n:ℕ):
  (∑i∈range (n+n),(width (n+n) (i+1):ℚ))≤253*3*((n+n:ℕ):ℚ)^2/4:=by
 rw[sum_range_add]
 have hf:(∑i∈range n,(width (n+n) (i+1):ℚ))=n*(253*(n+n:ℚ)):=by
  have hh (i:ℕ) (hi:i∈range n):width (n+n) (i+1)=253*(n+n):=by
   have:=mem_range.mp hi
   unfold width need
   omega
  rw[sum_congr rfl (fun i hi=>Nat.cast_inj (R:=ℚ) |>.mpr (hh i hi)),sum_const,card_range,nsmul_eq_mul]
  push_cast
  rfl
 have ht:(∑i∈range n,(width (n+n) (n+i+1):ℚ)) =
   506*(∑i∈range n,((n:ℚ)-i-1)):=by
  rw[mul_sum]
  refine sum_congr rfl ?_
  intro i hi
  have he:=mem_range.mp hi
  have hh:width (n+n) (n+i+1)=506*(n-(i+1)):=by unfold width need;omega
  rw[hh,Nat.cast_mul,Nat.cast_sub (by omega)]
  push_cast
  ring
 rw[hf,ht,ramp_sum]
 push_cast
 linarith [Nat.cast_nonneg (α:=ℚ) n]
/-- Bound the error of one long difference. Only finitely many initial
values can be off the Hilbert polynomial. -/
theorem difference{f:ℕ→ℕ}(hm:Monotone f)(hp:P.natDegree≤2)
  (he:∀ᶠ n:ℕ in atTop,P.eval (n:ℚ)=(f n:ℚ)):
  ∃d:ℚ, ∀n:ℕ,(f (n+27001):ℚ)≤(f n:ℚ)+2*P.coeff 2*27001*n+d:=by
 obtain⟨k,hk⟩:=eventually_atTop.1 he
 let D:=fun n:ℕ=>(f (n+27001):ℚ)-f n-2*P.coeff 2*27001*n
 let u:=P.coeff 2*27001^2+P.coeff 1*27001
 refine⟨max u (∑i∈range k, |D i|),fun n=> ?_⟩
 by_cases h:n<k
 · have hh: |D n| ≤ ∑i∈range k, |D i| :=
    single_le_sum (f:=fun i=> |D i|) (fun _ _=>abs_nonneg _) (mem_range.mpr h)
   have hx:=(le_abs_self (D n)).trans (hh.trans (le_max_right u _))
   unfold D at hx ⊢
   linarith only[hx]
 have h₁:=hk n (by omega)
 have h₂:=hk (n+27001) (by omega)
 rw[←h₁,←h₂,eval_quad hp,eval_quad hp]
 push_cast
 have hh:=le_max_left u (∑i∈range k, |D i|)
 unfold u at hh ⊢
 linarith only[hh]
end Estimates
local notation "J" => Fin 4
local notation "Y" => Option J
variable{E:Type} [Field E]{Q:Ideal (MvPolynomial Y E)}
 {D A R:MvPolynomial J E}{B:Box J}{l:ℕ}
theorem H_diff(hl:0<l)(hd:dim (base Q)=2)(B:Box J):
  ∃d:ℚ, ∀t:ℕ,(H B l Q (t+270*(100*(500*l))):ℚ) ≤
   H B l Q t+(2*coeff (B.chart E) (base Q) 2*27001/(500*l:ℚ))*t+d:=by
 let P:=(B.chart E).pull (base Q)
 have hm:Monotone (affineHilbertFunction P):=by
  intro i j h
  unfold P
  rw[←H_chart hl,←H_chart hl]
  exact H_mono B l Q (Nat.mul_le_mul_right _ h)
 have hp:dim P=2:=((B.chart E).dimension (base Q)).trans hd
 obtain⟨d,h⟩:=difference hm hp.le (eventually_eval_affineHilbertPolynomial P)
 refine⟨d,fun t=> ?_⟩
 let n:=t/(500*l)
 have h₁:n*(500*l)≤t:=Nat.div_mul_le_self ..
 have h₂:t<(n+1)*(500*l):=by
  rw[mul_comm]
  exact Nat.lt_mul_div_succ _ (by omega)
 have hu:=H_mono B l Q
  (show t+270*(100*(500*l))≤(n+27001)*(500*l) by
   rw[add_mul] at h₂ ⊢
   omega)
 have hv:=H_mono B l Q h₁
 rw[H_chart hl] at hu hv
 let c:=coeff (B.chart E) (base Q) 2
 have hc:0≤c:=coeff_nonneg hd.le
 have ht:(n:ℚ)≤t/(500*l:ℚ):=by
  rw[le_div_iff₀ (by positivity)]
  exact_mod_cast h₁
 have hz:=mul_le_mul_of_nonneg_left ht (show 0≤2*c*27001 by positivity)
 rw[←mul_div_assoc,mul_comm (2*c*27001) (t:ℚ),mul_div_assoc,mul_comm (t:ℚ)] at hz
 exact(Nat.cast_le.mpr hu).trans ((h n).trans
  (add_le_add (add_le_add (Nat.cast_le.mpr hv) hz) le_rfl))
theorem fraction_bound{N m n:ℕ}(hN:0<N)(hm:m=n*N)
  (h2:∃z,m=z+z){c d b u f:ℚ}(hc:0≤c)
  (hs:(100*N:ℚ)*f ≤
   (100*N:ℚ)*(c*(253*n+27000:ℚ)^2+b*(253*n+27000:ℚ)+u) +
   (2*c*27001/N)*(∑i∈range m,(width m (i+1):ℚ))+m*d):
  f≤(166500*c)*(n:ℚ)^2 +
    (2*c*253*27000+b*253+d/100)*(n:ℚ) +
    (c*27000^2+b*27000+u):=by
 have hw:(∑i∈range m,(width m (i+1):ℚ))≤253*3*(m:ℚ)^2/4:=by
  obtain⟨z,hz⟩:=h2
  rw[hz]
  exact area z
 have ht:=mul_le_mul_of_nonneg_left hw (show 0≤2*c*27001/(N:ℚ) by positivity)
 apply le_of_mul_le_mul_left _ (by positivity:0<(100*N:ℚ))
 refine hs.trans ?_
 refine(add_le_add (add_le_add le_rfl ht) le_rfl).trans ?_
 rw[hm,Nat.cast_mul]
 have he:(2*c*27001/N)*(253*3*((n:ℚ)*N)^2/4) =
   2*c*27001*253*3*(n:ℚ)^2*N/4:=by
  field_simp
 <;>ring
 rw[he]
 linarith only[show 0≤c*(n:ℚ)^2*N by positivity]
theorem Room.estimate[Q.IsPrime](h:Room B l Q D A (last R))
  (hd:dim (base Q)=2):
  ∃a b:ℚ, ∀ᶠ n:ℕ in atTop,(graphH B h.pos R Q n:ℚ) ≤
   (166500*coeff (B.chart E) (base Q) 2)*(n:ℚ)^2+a*n+b:=by
 let N:=500*l
 let T:=100*N
 let p:=affineHilbertPolynomial ((B.chart E).pull (base Q))
 let c:=coeff (B.chart E) (base Q) 2
 have hc:0≤c:=coeff_nonneg hd.le
 have hp:p.natDegree≤2:=((B.chart E).dimension _).trans_le hd.le
 have hl:=h.pos
 have hN:0<N:=by unfold N;omega
 obtain⟨d,hf⟩:=H_diff h.pos hd B
 refine⟨2*c*253*27000+p.coeff 1*253+d/100,
  c*27000^2+p.coeff 1*27000+p.coeff 0,?_⟩
 obtain⟨r,hr⟩:=eventually_atTop.1 (eventually_eval_affineHilbertPolynomial
  ((B.chart E).pull (base Q)))
 filter_upwards [eventually_ge_atTop r] with n hn
 let m:=n*N
 have hm:∃z,m=z+z:=⟨n*(250*l),by unfold m N;ring⟩
 refine fraction_bound (N:=N) (m:=m) hN rfl hm hc ?_
 have ht:=h.telescope n T
 have hv:(H B l Q (253*m+270*T):ℚ) =
   c*(253*n+27000:ℚ)^2+p.coeff 1*(253*n+27000:ℚ)+p.coeff 0:=by
  rw[show 253*m+270*T=(253*n+27000)*(500*l) by unfold m T N;ring,H_chart h.pos,
    ←hr _ (show r≤253*n+27000 by omega)]
  rw[eval_quad hp]
  push_cast
  rfl
 have hsum:(∑i∈range m,(H B l Q (width m (i+1)+270*T):ℚ)) ≤
   ∑i∈range m,((H B l Q (width m (i+1)):ℚ) +
    (2*c*27001/(N:ℚ))*(width m (i+1):ℚ)+d):=by
  refine sum_le_sum fun i hi=> ?_
  have h':=hf (width m (i+1))
  simpa only[T,N,Nat.cast_mul,Nat.cast_ofNat] using h'
 rw[sum_add_distrib,sum_add_distrib,←mul_sum,sum_const,card_range,nsmul_eq_mul] at hsum
 have ht':(T:ℚ)*graphH B h.pos R Q n+(∑i∈range m,(H B l Q (width m (i+1)):ℚ)) ≤
   T*(H B l Q (253*m+270*T):ℚ) +
   ∑i∈range m,(H B l Q (width m (i+1)+270*T):ℚ):=by
  exact_mod_cast ht
 rw[hv] at ht'
 rw[show(100:ℚ)*N=T by unfold T;push_cast;rfl]
 linarith only[ht',hsum]
theorem Room.upper[Q.IsPrime](h:Room B l Q D A (last R))
  (hd:dim (base Q)=2)(hq:dim Q=2):
  coeff (chart B h.pos R) Q 2≤166500*coeff (B.chart E) (base Q) 2:=by
 obtain⟨a,b,he⟩:=h.estimate hd
 let I:=(chart B h.pos R).pull Q
 have hi:(affineHilbertPolynomial I).natDegree≤2:=
  ((chart B h.pos R).dimension Q).trans_le hq.le
 apply coeff_quad_le hi (b:=a) (c:=b)
 filter_upwards [he,eventually_eval_affineHilbertPolynomial I] with n hn hl
 rw[hl]
 exact hn
theorem lower(hl:0<l)(B:Box J)(R:MvPolynomial J E)
  (hd:dim (base Q)=1)(hq:dim Q=1):
  251*coeff (B.chart E) (base Q) 1≤coeff (chart B hl R) Q 1:=by
 let I:=(chart B hl R).pull Q
 let P:=(B.chart E).pull (base Q)
 have hi:(affineHilbertPolynomial I).natDegree≤1:=
  ((chart B hl R).dimension Q).trans_le hq.le
 have hp:(affineHilbertPolynomial P).natDegree≤1:=
  ((B.chart E).dimension _).trans_le hd.le
 refine le_trans (mul_le_mul_of_nonneg_right (by norm_num:(251:ℚ)≤253)
  (coeff_nonneg (B:=B.chart E) hd.le)) ?_
 apply coeff_line_ge hi (b:=(affineHilbertPolynomial P).coeff 0)
 obtain⟨r,hr⟩:=eventually_atTop.1 (eventually_eval_affineHilbertPolynomial P)
 filter_upwards [eventually_ge_atTop r,eventually_eval_affineHilbertPolynomial I] with n hn he
 have ht:=hr (253*n) (by omega)
 rw[eval_line hp] at ht
 push_cast at ht
 rw[he]
 have hu:(affineHilbertFunction P (253*n):ℚ)≤affineHilbertFunction I n:=
  Nat.cast_le.mpr (graphH_lower hl B R Q n)
 change 253*(affineHilbertPolynomial P).coeff 1*n+(affineHilbertPolynomial P).coeff 0≤_
 linarith only[ht,hu]
end Aster71.MidPole
end
end
section
set_option linter.all false
set_option Elab.async false
/-! Transfer the determinant cuts through the regular graph and discharge
the hypothesis of JetData.midgraph_reduced. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1700000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.MidPole
open MvPolynomial Finset Filter Module Koala73.Geometry Koala73.Protocol
open scoped Classical
local notation "J" => Fin 4
local notation "Y" => Option J
local notation "Poly" => MvPolynomial J
local notation "Ext" => MvPolynomial Y
variable{E:Type} [Field E]{d:Derivation ℤ E E}
 {D A F R:Poly E}{P Q:Ideal (Ext E)}{g:Ext E}
 {x:J→E}{s v e l i t n N:ℕ}{B:Box J}
 {T:Finset K}{j:K→J→E}{r:Rate}
 {f:Family}{b:f.Basis}{ι:K →+* E}{u:E}
theorem midgraph_load(he:eqn D A∈Q)(hd:∀z∈T,eval (j z) D≠0):
  load Q T (liftPoint D A ∘ j) (fun _=>1)=load (base Q) T j (fun _=>1):=by
 funext n
 unfold load
 refine sum_congr rfl fun z hz=> ?_
 rw[Function.comp_apply,local_size he (hd z hz)]
theorem midgraph_inj(D A:Poly E)(hj:Set.InjOn j (T:Set K)):
  Set.InjOn (liftPoint D A ∘ j) (T:Set K):=by
 intro z hz y hy h
 exact hj hz hy (funext fun i=>congrFun h (some i))
theorem lift_order
  (he:up Q (F^N)=up Q D^e*Ideal.Quotient.mk Q g)
  (hv:eval x D≠0)(ht:0<t)(hn:0<N)
  (hf:F∈thick x t)(A:Poly E):
  g∈Q⊔thick (liftPoint D A x) (t*N):=by
 let y:=liftPoint D A x
 let I:=Q⊔thick y (t*N)
 have h₁:inc E (F^N)∈I:=by
  apply Ideal.mem_sup_right
  apply inc_thick
  change F^N∈thick x (t*N)
  rw[thick_eq_pow,pow_mul]
  rw[thick_eq_pow] at hf
  exact Ideal.pow_mem_pow hf _
 have h₂:inc E D^e*g-inc E (F^N)∈Q:=by
  apply Ideal.Quotient.eq.mp
  rw[map_mul,map_pow]
  exact he.symm
 have h₃:inc E D^e*g∈I:=by
  have hh:=I.add_mem (show inc E D^e*g-inc E (F^N)∈I from Ideal.mem_sup_left h₂) h₁
  rwa[sub_add_cancel] at hh
 have hv':eval y (inc E D^e)≠0:=by
  rw[map_pow,inc_eval]
  exact pow_ne_zero _ hv
 refine cancel_jet (n:=t*N-1) hv' ?_ h₃
 rw[Nat.sub_add_cancel (by exact Nat.mul_pos ht hn:1≤t*N)]
 exact le_sup_right
theorem lift_proper(hp:Q.IsPrime)(hf:F∉base Q)
  (he:up Q (F^N)=up Q D^e*Ideal.Quotient.mk Q g):g∉Q:=by
 intro hg
 rw[Ideal.Quotient.eq_zero_iff_mem.mpr hg,mul_zero] at he
 have hz:inc E F^N∈Q:=by
  rw[←map_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.mp he
 exact hf (hp.mem_of_pow_mem _ hz)
theorem lift_section(he:eqn (sep R) (num d R)∈Q)
  (hs:Speeds B l s v)(hs':109≤ s)(hv:109≤v)
  (hD:∀z∈T,eval (j z) (sep R)≠0)
  (hh:Section d R (s/2) ((v+1)/2) e n F)
  (ht:0<t)(hf:∀z∈T,F∈thick (j z) t):
  ∃g,(chart B hs.pos R).lifts g (n+1) ∧
   (∀z∈T,g∈Q⊔thick (liftPoint (sep R) (num d R) (j z)) (t*(500*l))) ∧
   ∀P:Ideal (Ext E),Q≤P→ P.IsPrime→F∉base P→ g∉P:=by
 have he':up Q (sep R)*pole Q=up Q (num d R):=by
  unfold up pole
  rw[←map_mul]
  exact Ideal.Quotient.eq.mpr he
 obtain⟨g,hg,hu⟩:=scaled_lift B hs hs' hv (Ideal.Quotient.mk Q) he' hh
 refine⟨g,hg,fun z hz=>lift_order hu (hD z hz) ht (by have:=hs.pos;omega)
  (hf z hz) _,?_⟩
 intro P hP hp hF
 apply lift_proper (N:=500*l) (D:=sep R) (e:=500*l*e) hp hF
 have h:=congrArg (Ideal.Quotient.factor hP) hu
 rw[map_mul,map_pow (Ideal.Quotient.factor hP)] at h
 exact h
theorem cost_surface(hl:0<l){x y:ℚ}(hx:0≤x)(hy:y≤166500*x):
  (84286/(500*l:ℚ))*(75281/(500*l:ℚ))*y≤4225859488/(l:ℚ)^2*x:=by
 field_simp
 linarith only[hx,hy]
theorem cost_curve(hl:0<l){x y:ℚ}(hx:0≤x)(hy:251*x≤y):
  42000/(l:ℚ)*x≤84286/(500*l:ℚ)*y:=by
 field_simp
 linarith only[hx,hy]
theorem pay_surface(hl:0<l)(ht:n+1≤75281*t):
  (84286/(500*l:ℚ))*(↑(n+1):ℚ)≤(↑(t*(500*l)):ℚ)*
   ((84286/(500*l:ℚ))*(75281/(500*l:ℚ))):=by
 have hh:(↑(n+1):ℚ)≤75281*(t:ℚ):=by exact_mod_cast ht
 push_cast
 push_cast at hh
 field_simp
 linarith only[hh]
theorem pay_curve(hl:0<l)(ht:n+1≤84286*t):
  (↑(n+1):ℚ)≤(↑(t*(500*l)):ℚ)*(84286/(500*l:ℚ)):=by
 have hh:(↑(n+1):ℚ)≤84286*(t:ℚ):=by exact_mod_cast ht
 push_cast
 push_cast at hh
 field_simp
 linarith only[hh]
/-- A failed surface cut gives one expensive graph curve. -/
theorem expensive(hs:Speeds B l s v)(hs':109≤ s)(hv:109≤v)
  (h:Room B l Q (sep R) (num d R) (last R))(hq:Q.IsPrime)
  (he:eqn (sep R) (num d R)∈Q)
  (hd:dim (base Q)=2)(hq':dim Q=2)
  (hD:∀z∈T,eval (j z) (sep R)≠0)
  (hh:Section d R (s/2) ((v+1)/2) e n F)(hne:F∉base Q)
  (ht:0<t)(ht':n+1≤75281*t)(hf:∀z∈T,F∈thick (j z) t)
  (hex:¬ Cap (load (base Q) T j (fun _=>1)) 2
   ((4225859488/(l:ℚ)^2)*coeff (B.chart E) (base Q) 2)):
  ∃P:Ideal (Ext E),Q≤P∧P.IsPrime∧dim P=1 ∧
   ¬ Cap (load P T (liftPoint (sep R) (num d R) ∘ j) (fun _=>1)) 1
    ((84286/(500*l:ℚ))*coeff (chart B hs.pos R) P 1):=by
 have hl:=hs.pos
 by_contra! H
 have hu:RateCap (chart B hl R) Q T (liftPoint (sep R) (num d R) ∘ j)
   (fun _=>1) 1 (84286/(500*l:ℚ)):=H
 obtain⟨g,hg,hg',hg₀⟩:=lift_section he hs hs' hv hD hh ht hf
 have hc:=hu.uniform (P:=Q) (d:=2) (by positivity) (by decide) le_rfl hq hq'
  (hg₀ Q le_rfl hq hne) (lift_allowed hg) hg' (by positivity) (pay_surface hl ht')
 rw[midgraph_load he hD] at hc
 exact hex (cap_mono hc (fun _=>le_rfl) (cost_surface hl (coeff_nonneg hd.le) (h.upper hd hq')))
/-- Every affordable graph section specializing to a shifted determinant
vanishes on an expensive curve. The curve need not yet be tangent. -/
theorem force(hs:Speeds B l s v)(hs':109≤ s)(hv:109≤v)
  (he:eqn (sep R) (num d R)∈Q)(hj:Set.InjOn j (T:Set K))
  (hD:∀z∈T,eval (j z) (sep R)≠0)
  (hp:Q.IsPrime)(hd:dim Q=1)
  (hex:¬ Cap (load Q T (liftPoint (sep R) (num d R) ∘ j) (fun _=>1)) 1
    ((84286/(500*l:ℚ))*coeff (chart B hs.pos R) Q 1))
  (hh:Section d R (s/2) ((v+1)/2) e n F)(ht:0<t)
  (ht':n+1≤84286*t)(hf:∀z∈T,F∈thick (j z) t):
  F∈base Q:=by
 by_contra hne
 have hl:=hs.pos
 obtain⟨g,hg,hg',hg₀⟩:=lift_section he hs hs' hv hD hh ht hf
 have hc:=curve_cut (v:=fun _=>t*(500*l)*1) (midgraph_inj _ _ hj) hp hd
  (hg₀ Q le_rfl hp hne) (lift_allowed hg) (fun z hz=>by simpa using hg' z hz)
 rw[load_scale (w:=fun _=>1)] at hc
 apply hex
 refine cap_cancel hc (by positivity) ?_
 rw[←mul_assoc]
 exact mul_le_mul_of_nonneg_right (pay_curve hl ht') (coeff_nonneg hd.le)
theorem project_trace(hs:Speeds B l s v)
  (he:eqn (sep R) (num d R)∈Q)(hj:Set.InjOn j (T:Set K))
  (hD:∀z∈T,eval (j z) (sep R)≠0)
  (hp:Q.IsPrime)(hd:dim Q=1)
  (hex:¬ Cap (load Q T (liftPoint (sep R) (num d R) ∘ j) (fun _=>1)) 1
    ((84286/(500*l:ℚ))*coeff (chart B hs.pos R) Q 1)):
  Trace B (base Q) (incident (base Q) T j) j l s v 42000:=by
 have hl:=hs.pos
 have hsep:sep R∉base Q:=by
  intro hz
  have hm:incident Q T (liftPoint (sep R) (num d R) ∘ j)= ∅ := by
   apply eq_empty_iff_forall_notMem.mpr
   intro z h
   obtain⟨hT,hj'⟩:=mem_incident.mp h
   apply hD z hT
   have hv:=hj' (inc E (sep R)) hz
   rw[aeval_eq_eval,inc_eval] at hv
   exact hv
  apply hex
  rw[←load_incident Q,hm]
  exact load_unit hd (by rw[card_empty,Nat.cast_zero];positivity)
 have hh:=(midgraph_dimension hp he hsep).trans hd
 have hb:(base Q).IsPrime:=Ideal.comap_isPrime _ _
 refine⟨hb,hh,hs,hj.mono incident_sub,fun z hz=>(mem_incident.mp hz).2,?_⟩
 rw[load_incident]
 intro hx
 apply hex
 rw[midgraph_load he hD]
 exact cap_mono hx (fun _=>le_rfl)
  (cost_curve hl (coeff_nonneg hh.le) (lower hl B R hh hd))
/-- Both chart comparisons and the derivative filtration are now
instantiated on the law supplied by the preliminary surface test. -/
theorem midgraph_cut(hs:Speeds B l s v)(hs':109≤ s)(hv:109≤v)
  (hr:r.Valid b.d)(hmax:r.surface≤75281)(hn:2*r.x≤n):
  MidCut B j l s v d b ι u n r:=by
 intro R a w G T hR ha hw hp hd hsep _hsite hD hreg hj hcheck hex
 have hdata:=from_law hR ha hw hs' hv
 obtain⟨Q,hq,hbase,he⟩:=midgraph_exists hp hsep (num d R)
 rw[←hbase] at hsep hd hcheck hex
 have hd':=(midgraph_dimension hq he hsep).symm.trans hd
 have hh:=room hs hs' hv hdata hsep he
 have ht:0<r.x-18817:=by
  obtain⟨_,hx,_⟩:=hr.bounds
  omega
 have hcost:r.wt b.d+1≤75281*(r.x-18817):=
  ((show r.wt b.d<r.surface*(r.x-18817) from hr.charges.1)).trans_le (Nat.mul_le_mul_right _ hmax)
 generalize hδ:(18817:ℕ)=δ at ht hcost ⊢
 have hvan:=hj.check hreg rfl b (y:=r.x) hδ (by omega) hn
 obtain⟨P,hle,hprime,h₁,hheavy⟩:=
  expensive hs hs' hv hh hq he hd hd' hD (hdata.check d b ι u hr hn)
   hcheck ht hcost hvan hex
 have h₀:eqn (sep R) (num d R)∈P:=hle he
 refine⟨base P,?_,project_trace hs h₀ hj.inj hD hprime h₁ hheavy,?_⟩
 · rw[←hbase]
   exact Ideal.comap_mono hle
 intro i hi
 apply force hs hs' hv h₀ hj.inj hD hprime h₁ hheavy (hdata.persist d b ι u hr hn i) ht (by omega)
 intro z hz
 exact(Tangent.thickened (hreg z hz).velocity _).still (hvan z hz) _ i hi
end Aster71.MidPole
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E J:Type} [Field E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{V:Submodule E (MvPolynomial Coord E)}
 {b u i j m n a w q r t z:ℕ}
 {T S:Finset J}{y:J→ Coord→E}{e:J→ℕ}
 {A C:ℚ}
section
variable{s:ℚ}{l:ℕ}
def MidvRate(u:ℕ):=max 109 (2*u-5)
def MidsRate(b u:ℕ):=max (33*MidvRate u/20) (2*(b-1))
def MidcostH(b u:ℕ)(s:ℚ):ℚ:=
 let v:ℚ:=MidvRate u
 ((6*b-11*u)*20*v+18*u*s)*v^2
def MidcostM(b u:ℕ)(s:ℚ)(a w:ℕ):ℚ:=
 let v:ℚ:=MidvRate u
 v*(20*v*(6*u*a+6*w*b-11*u*w)+12*u*w*s)
structure MidGauge(B:Box Coord) (b u l:ℕ) (s:ℚ):Prop extends Room B where
 speed:Speeds B l (MidsRate b u) (MidvRate u)
 scale:l≤35000
 multiple:3∣l
 hor:(B.a:ℚ)*20=l*s
 vert:B.b=l*MidvRate u
 low:3≤u
 high:b≤251
namespace MidGauge
variable(h:MidGauge B b u l s)
include h
theorem volume_eq:strength B l b u=MidcostH b u s:=by
 have hl:0<(l:ℚ):=Nat.cast_pos.mpr h.speed.pos
 have he:(B.a:ℚ)=l*s/20:=by linarith only[h.hor]
 unfold strength Census.volume MidcostH
 rw[he,h.vert,Nat.cast_mul]
 field_simp
 ring
theorem mixed_eq(a w:ℕ):charge B l b u a w=MidcostM b u s a w:=by
 have hl:0<(l:ℚ):=Nat.cast_pos.mpr h.speed.pos
 have he:(B.a:ℚ)=l*s/20:=by linarith only[h.hor]
 unfold charge mixed MidcostM
 rw[he,h.vert,Nat.cast_mul]
 field_simp
 ring
end MidGauge
theorem Midgauge{j:ℕ}(hu:3≤u)(hb:b≤251)
  (hv:33*(MidvRate u:ℚ)≤ s)(hs:40*((b-1:ℕ):ℚ)≤ s)
  (hl:1≤l)(hl':l≤251)(he:l*s=j):
  ∃B:Box Coord,∃l,MidGauge B b u l s:=by
 have h₁:33*(l*MidvRate u)≤j:=by
  have hh:=mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg l)
  exact_mod_cast (show 33*((l:ℚ)*MidvRate u)≤(j:ℚ) by linarith only[hh,he])
 have h₂:40*(l*(b-1))≤j:=by
  have hh:=mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg l)
  exact_mod_cast (show 40*((l:ℚ)*((b-1:ℕ):ℚ))≤(j:ℚ) by linarith only[hh,he])
 have hv':0<MidvRate u:=by unfold MidvRate;omega
 have hp:0<l*MidvRate u:=by positivity
 have hm:120*l*MidvRate u<6*j:=by rw[mul_assoc];omega
 have hn:6*(20*l*MidvRate u)=120*l*MidvRate u:=by ring
 have hd:6*(20*l*MidvRate u)≤6*j:=hn.le.trans hm.le
 have hq:120*l*MidsRate b u≤6*j:=by
  unfold MidsRate
  rw[mul_max_of_nonneg _ _ (show 0≤120*l by omega)]
  refine max_le ?_ ?_
  · have h₃:20*(33*MidvRate u/20)≤33*MidvRate u:=by omega
    have h₄:=Nat.mul_le_mul_left l h₃
    rw[show 120*l*(33*MidvRate u/20)=6*(l*(20*(33*MidvRate u/20))) by ring]
    rw[show l*(33*MidvRate u)=33*(l*MidvRate u) by ring] at h₄
    omega
  rw[show 120*l*(2*(b-1))=240*(l*(b-1)) by ring]
  omega
 have h₀:=standard (show 0<20*l*MidvRate u by positivity) hd
 refine⟨scalarBox _ _ (by positivity) hd,120*l,
  ⟨h₀,hn.trans_lt hm,dvd_mul_right ..⟩,
  ⟨h₀.first,h₀.second,by positivity,by unfold MidsRate;omega,hv',hq,hn.ge⟩,
  by omega,by omega,?_,hn,hu,hb⟩
 change ((6*j:ℕ):ℚ)*20=((120*l:ℕ):ℚ)*s
 push_cast
 linarith only[he]
variable{v:ℕ}{p₀ q₀ s₁ s₂ h k h₁ h₂ k₁ k₂:ℚ}
variable(hp:0≤p₀)(hq:0≤q₀)(hs:p₀+q₀=1)
 (hb:(b:ℚ)=p₀*l+q₀*v)(he:s=p₀*s₁+q₀*s₂)
include hs hb he
theorem MidcostH_blend(u:ℕ):
  MidcostH b u s=p₀*MidcostH l u s₁+q₀*MidcostH v u s₂:=by
 unfold MidcostH
 rw[hb,he]
 linear_combination -220*(u:ℚ)*(MidvRate u:ℚ)^3*hs.symm
theorem MidcostM_blend(u a w:ℕ):
  MidcostM b u s a w=p₀*MidcostM l u s₁ a w+q₀*MidcostM v u s₂ a w:=by
 unfold MidcostM
 rw[hb,he]
 linear_combination 20*(MidvRate u:ℚ)^2*(6*(u:ℚ)*a-11*(u:ℚ)*w)*hs.symm
theorem Midself_blend(u:ℕ):
  MidcostM b u s b u=p₀*MidcostM l u s₁ l u+q₀*MidcostM v u s₂ v u:=by
 unfold MidcostM
 rw[hb,he]
 linear_combination -220*(u:ℚ)^2*(MidvRate u:ℚ)^2*hs.symm
theorem Midcenter_blend(u a w r t z:ℕ)(ε:ℚ):
  MidcostM b u s (a+3) (w+3)+ε+z*MidcostM b u s r t =
   p₀*(MidcostM l u s₁ (a+3) (w+3)+ε+z*MidcostM l u s₁ r t)+
   q₀*(MidcostM v u s₂ (a+3) (w+3)+ε+z*MidcostM v u s₂ r t):=by
 rw[MidcostM_blend hs hb he,MidcostM_blend hs hb he]
 linear_combination ε*hs.symm
end
section
variable{p₀ q₀ s s₁ s₂ κ ε τ f σ:ℚ}{l v:ℕ}
variable{L₀:ℕ}
structure MidGate(a w b u r t z n m L₀:ℕ) (s f κ ε τ σ:ℚ):Prop where
 first:33*(MidvRate u:ℚ)≤ s
 second:40*(b:ℚ)≤ s+40
 pos:0<MidcostH b u s
 cap:MidcostM b u s b u≤κ
 horizontal:((a+3:ℕ):ℚ)*20≤τ*s
 vertical:((w+3:ℕ):ℚ)≤τ*MidvRate u
 margin:117673*MidcostM b u s (a+3) (w+3)*τ*min (density f n+κ/2) (2*density f n+κ/6)≤ε^2*f
 valid:Valid (MidcostH b u s) (MidcostM b u s b u) (MidcostM b u s r t)
  (MidcostM b u s (a+3) (w+3)+ε+z*MidcostM b u s r t) (density f n)
  (depthBound a r z L₀) m (occupancy a w b u r t z a) κ σ
 size:a≤144500
namespace MidGate
theorem blend(h₁:MidGate a w l u r t z n m L₀ s₁ f κ ε τ σ)
  (h₂:MidGate a w v u r t z n m L₀ s₂ f κ ε τ σ)
  (hp:0≤p₀)(hq:0≤q₀)(hs:p₀+q₀=1)
  (hb:(b:ℚ)=p₀*l+q₀*v)(he:s=p₀*s₁+q₀*s₂):
  MidGate a w b u r t z n m L₀ s f κ ε τ σ:=by
 have hh:=MidcostH_blend hs hb he u
 have hk:=Midself_blend hs hb he u
 have hm:=MidcostM_blend hs hb he u (a+3) (w+3)
 have h₀:=blend_pos h₁.pos h₂.pos hp hq hs hh
 refine⟨blend_le h₁.first h₂.first hp hq (blend_const hs _) he,
  blend_le h₁.second h₂.second hp hq ?_ ?_,h₀,
  blend_le h₁.cap h₂.cap hp hq hk (blend_const hs _),
  blend_le h₁.horizontal h₂.horizontal hp hq (blend_const hs _) ?_,h₁.vertical,
  blend_le h₁.margin h₂.margin hp hq ?_ (blend_const hs _),
  Valid.blend h₁.valid h₂.valid hp hq hs h₀ h₁.pos h₂.pos hh hk
   (MidcostM_blend hs hb he ..) (Midcenter_blend hs hb he ..) (occupancy_blend hp hq hs hb ..),h₁.size⟩
 · rw[hb];ring
 · rw[he];linarith only[hs]
 · rw[he];ring
 rw[hm];ring
variable(h:MidGate a w b u r t z n m L₀ s f κ ε τ σ)
include h
theorem gauge_for{j:ℕ}(hu:3≤u)(hb:b≤251)
  (hl:1≤l)(hl':l≤251)(he:l*s=j):
  ∃B:Box Coord,∃l,MidGauge B b u l s:=by
 apply Midgauge hu hb h.first _ hl hl' he
 rcases b with _|b
 · simp only[Nat.zero_sub,Nat.cast_zero,mul_zero]
   exact le_trans (by positivity) h.first
 have hh:=h.second
 rw[Nat.add_sub_cancel]
 push_cast at hh
 linarith only[hh]
theorem fit(hg:MidGauge B b u l s)(ht:0≤τ)(hε:0<ε):
  Margin B b u l a w n f κ ε:=by
 have hl:0<(l:ℚ):=Nat.cast_pos.mpr hg.speed.pos
 refine⟨hε,τ,ht,?_,?_,?_⟩
 · rw[div_mul_eq_mul_div,le_div_iff₀ hl]
   have h₁:=mul_le_mul_of_nonneg_left h.horizontal hl.le
   have h₂:=congrArg (fun x=>τ*x) hg.hor
   linarith only[h₁,h₂]
 · rw[hg.vert,Nat.cast_mul,←mul_assoc,div_mul_cancel₀ _ hl.ne']
   exact h.vertical
 rw[hg.mixed_eq]
 exact h.margin
end MidGate
end
section
variable{s κ ε τ f σ:ℚ}{l v:ℕ}
def MidLicensed(a w b u r t z n:ℕ)(f σ:ℚ):Prop:=
 ∃(B:Box Coord) (l m L₀:ℕ) (s κ ε τ:ℚ),
  b≤ m∧0<L₀∧L₀≤b∧0<ε∧0≤τ∧MidGauge B b u l s∧MidGate a w b u r t z n m L₀ s f κ ε τ σ
theorem MidLicensed.between{s₁ s₂:ℕ}(hl₀:0<l)
  (h₁:MidGate a w l u r t z n v l (s₁:ℚ) f κ ε τ σ)
  (h₂:MidGate a w v u r t z n v l (s₂:ℚ) f κ ε τ σ)
  (hε:0<ε)(hτ:0≤τ)
  (hu:3≤u)(hc:v≤251)(hl:l≤b)(hv:b≤v):
  MidLicensed a w b u r t z n f σ:=by
 obtain⟨p,q,i,j,hp,hq,hs,hb,hi,hi',he⟩:=bracket (s₁:=s₁) (s₂:=s₂) hl hv hc
 have hh:=MidGate.blend h₁ h₂ hp hq hs hb rfl
 obtain⟨B,l,hg⟩:=hh.gauge_for hu (hv.trans hc) hi hi' he
 exact⟨B,l,_,_,_,_,_,_,hv,hl₀,hl,hε,hτ,hg,hh⟩
end
section
variable{s κ ε τ f σ:ℚ}{l:ℕ}{P:ℕ→MvPolynomial Coord E→ Prop}
 [Infinite E]
theorem MidGate.deny{L₀:ℕ}(h:MidGate a w b u r t z n m L₀ s f κ ε τ σ)
  (hh:Supply T y a w a P σ)(hp:Prior D T y a w r t z)
  (he:0<ε)(hτ:0≤τ)(hm:b≤ m)(hl₀:0<L₀)(hb₀:L₀≤b)
  (hg:MidGauge B b u l s)
  (ht:Tested B H b u l S y e f κ)
  (hS:S⊆T)(hn:S.card=n)(hS':S.Nonempty)
  (hD:∀x∈S,eval (y x) D≠0):False:=by
 subst n
 have h₀:0<strength B l b u:=hg.volume_eq.symm ▸ h.pos
 have h₁:=hh.account hl₀ hb₀ h.size ht hp hS hD (h.fit hg hτ he) hS' h₀
 have h₂:=h.valid S e hS' (fun x hx=>
  ⟨ht.positive x hx,(ht.orders x hx).upper.trans (le_trans (by
   have hd:=ht.model.degree
   rw[hg.first,one_weight] at hd
   exact hd.le) hm)⟩) ht.budget
 simp only[center,hg.volume_eq,hg.mixed_eq] at h₁
 exact h₂.not_ge h₁
theorem MidLicensed.deny(h:MidLicensed a w b u r t z n f σ)
  (hh:Supply T y a w a P σ)(hp:Prior D T y a w r t z)
  (hH:TypeCap H b u)(hi:3∈H.vars)(hd:pderiv 3 H≠0)
  (ha:Accessible (Ideal.span {H}))(hf:0<f)
  (hS:S⊆T)(hn:S.card=n)(hS':S.Nonempty)
  (hD:∀x∈S,eval (y x) D≠0)
  (hX:∀x∈S,eval (y x) H=0)
  (hc:∀{B:Box Coord}{l:ℕ}{s:ℚ},MidGauge B b u l s →
   ∀e:J→ℕ,(∀x∈S,H∈thick (y x) (e x))→0 < ∑x∈S,e x →
    B.Scene H S y e (f/(l:ℚ)^2) (117673/(l:ℚ))):False:=by
 obtain⟨B,l,m,L₀,s,κ,ε,τ,hm,hl₀,hb₀,hε,hτ,hg,ha'⟩:=h
 choose e he using fun x=>Exact.of_ne (y x) hH.prime.ne_zero
 have hv (x) (hx:x∈S):0<e x:=(he x).vanishes.mp (hX x hx)
 have hsum:0 < ∑x∈S,e x:=sum_pos hv hS'
 have ht:Tested B H b u l S y e f κ:=
  ⟨hH.model hg.toRoom,ha,hd,hg.speed.pos,hf,
   hc hg e (fun x _=>(he x).contact) hsum,fun x _=>he x,hv,
   (hg.mixed_eq _ _).le.trans ha'.cap⟩
 exact ha'.deny hh hp hε hτ hm hl₀ hb₀ hg ht hS hn hS' hD
end
end Aster71.Layers
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
local notation "Coord" => Fin 4
/-- The graph estimate needed only in the range of indices 52 through 64. -/
structure MidBound:Prop where
 reduced {E k:Type} [Field E] [Field k] [Infinite E] [CharP E 2130706433]
  [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
  {d:Derivation ℤ E E}{n l s v₀ b₀ w₀ w₁:ℕ}
  {f:Family}{b:f.Basis}{ι:K →+* E}{κ₀:K →+* k}
  {r:Rate}{U:MvPolynomial Coord E}{T:Finset K}
  {j₀:K→ Coord→E}{B₀:Box Coord}
  (hjet:JetData f ι (algebraMap (Polynomial k) E Polynomial.X) d j₀ T 3 n)
  (he:Speeds B₀ l s v₀)(hι:ι=(lifted E).comp κ₀)(hd':NaturalDeriv k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hmax:r.surface≤75281)(hl:l≤35000)(h3:3∣l)(ha:l*v₀≤B₀.a)
  (hs:109≤ s)(hv:109≤v₀)(hs':s≤500)
  (hu:Law U 3 b₀ w₀)(hb:2*(b₀-1)≤ s)(hw:2*(w₀-3)+1≤v₀)(hws:33*v₀≤20*s+19)
  (hi:3∈U.vars)(hb':b₀≤251)(hw':w₀≤64)(hq:Prime U)
  (hU:PolyBox k w₁ U)(hu':w₁≤1100000000)
  (haux:∃V,V∉Ideal.span {U}∧V.totalDegree≤7619∧WeightCap Fin.val 3284 V ∧
   ShortEq k V∧ ∀z∈T,eval (j₀ z) V=0):
  RateCap (B₀.chart E) (Ideal.span {U}) T j₀ (fun _=>1) 2 (4449555861/(l:ℚ)^2)
end Aster71
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
noncomputable section
namespace Aster71
open Koala73.Geometry
theorem MidBound.proved:MidBound:=by
 constructor
 intro E k _ _ _ _ _ _ d n l s v₀ b₀ w₀ w₁ f b ι κ₀ r U T j₀ B₀
  hj he hι hd hc hr hn hn' hmax hl h3 ha hs hv hs' hu hb hw hws hi hb' hw' hq hU hu' haux
 have hG:=hj.midgraph_reduced he hι hd hc hr hn hn' hmax hl h3 ha hs hv hs'
  hu hb hw hws hi hb' hw' hq (MidPole.midgraph_cut he hs hv hr hmax (by omega)) hU hu' haux
 intro P hP hp hdim
 exact cap_mono (hG P hP hp hdim) (fun _=>le_rfl) (mul_le_mul_of_nonneg_right
  (div_le_div_of_nonneg_right (by norm_num) (by positivity)) (coeff_nonneg hdim.le))
end Aster71
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset Contact
variable{a b u v i j m n l r t z s w d c A f κ h k p q ε L₀:ℕ}{W V:Trial}{D:Window}{x:ℚ}
def Midhv(b u s:ℕ):=
 let v:=MidvRate u
 (120*b*v+18*u*s-220*u*v)*v^2
def Midmv(b u s a w:ℕ):=
 let v:=MidvRate u
 v*(20*v*(6*u*a+6*w*b)+12*u*w*s-220*u*w*v)
theorem Midhv_eq(hs:33*MidvRate u≤ s)(b:ℕ):(Midhv b u s:ℚ)=MidcostH b u s:=by
 have he:220*u*MidvRate u≤120*b*MidvRate u+18*u*s:=by
  have hx:=Nat.mul_le_mul_left u hs
  nlinarith only[hx,Nat.zero_le (u*MidvRate u),Nat.zero_le (b*MidvRate u)]
 unfold Midhv MidcostH
 dsimp only
 rw[Nat.cast_mul,Nat.cast_sub he]
 push_cast
 ring
theorem Midmv_eq(hs:33*MidvRate u≤ s)(b a w:ℕ):
  (Midmv b u s a w:ℚ)=MidcostM b u s a w:=by
 have he:220*u*w*MidvRate u≤20*MidvRate u*(6*u*a+6*w*b)+12*u*w*s:=by
  have hx:=Nat.mul_le_mul_left (u*w) hs
  have hz:=Nat.zero_le (20*MidvRate u*(6*u*a+6*w*b))
  nlinarith only[hx,hz,Nat.zero_le (u*w*MidvRate u)]
 unfold Midmv MidcostM
 dsimp only
 rw[Nat.cast_mul,Nat.cast_sub he]
 push_cast
 ring
def midGateI(b u r t z n m L₀ s f κ ε p q j:ℕ):=
 let k:=Midmv b u s b u
 let c:=Midmv b u s r t
 let y:=Midmv b u s 144503 63003
 0<b∧0<u∧z*b≤144500∧z*u≤63000 ∧
  33*MidvRate u≤ s∧40*b≤ s+40∧k≤κ ∧
  0<q∧144503*20*q≤p*s∧63003*q≤p*MidvRate u ∧
  117673*y*p*min (6*(720*n)+3*κ*f) (12*(720*n)+κ*f)≤ε^2*f*(q*6*f) ∧
  startValidI (occI 144500 63000 b u r t z) (Midhv b u s) k c (y+ε+z*c) (720*n) f κ (depthBound 144500 r z L₀) m j
instance:Decidable (midGateI b u r t z n m L₀ s f κ ε p q j):=by
 unfold midGateI;dsimp only;infer_instance
theorem midGateI.sound(hg:midGateI b u r t z n m L₀ s f κ ε p q j):
  MidGate 144500 63000 b u r t z n m L₀ s f κ ε ((p:ℚ)/q) freshSum:=by
 obtain⟨hb,hu,ha,hw,hs,hb',hk,hq,hh,ht,he,hg'⟩:=hg
 refine⟨by exact_mod_cast hs,by exact_mod_cast hb',?_,?_,
  horizontalI hq hh,verticalI hq ht,?_,?_,le_rfl⟩
 · rw[←Midhv_eq hs]
   exact_mod_cast hg'.1
 · rw[←Midmv_eq hs]
   exact_mod_cast hk
 · rw[←Midmv_eq hs]
   exact improvedMargin hg'.2.2.2.1 hq he
 rw[←Midhv_eq hs,←Midmv_eq hs,←Midmv_eq hs,←Midmv_eq hs,density_eq,
  ←occI_eq hb hu ha hw]
 have hh':Valid (Midhv b u s) (Midmv b u s b u) (Midmv b u s r t)
   (↑(Midmv b u s 144503 63003+ε+z*Midmv b u s r t:ℕ)) ((↑(720*n:ℕ):ℚ)/f)
   (depthBound 144500 r z L₀) m (occI 144500 63000 b u r t z) κ freshSum:=startValidI.sound hg'
 simp only[Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hh' ⊢
 intro J
 exact hh'
def midWindowI(D:Window)(u r t z n f:ℕ):=
 let κ:=max (Midmv D.lo u D.left D.lo u) (Midmv D.hi u D.right D.hi u)
 let s:=min D.left D.right
 let v:=MidvRate u
 let p:=max (144503*20*v) (63003*s)
 let q:=s*v
 D.hi≤251∧0<D.eps ∧
  midGateI D.lo u r t z n D.hi D.lo D.left f κ D.eps p q D.first ∧
  midGateI D.hi u r t z n D.hi D.lo D.right f κ D.eps p q D.last
instance:Decidable (midWindowI D u r t z n f):=by
 unfold midWindowI;dsimp only;infer_instance
theorem midWindowI.sound(h:midWindowI D u r t z n f)(hu:3≤u)(hl:D.lo≤b)(Midhv:b≤D.hi):
  MidLicensed 144500 63000 b u r t z n f freshSum:=by
 obtain⟨ha,hb,h₁,h₂⟩:=h
 exact MidLicensed.between h₁.1 h₁.sound h₂.sound (by positivity) (by positivity) hu ha hl Midhv
def midFee(b u:ℕ):=
 ∃n:ℕ,0<n∧n≤naa4 b u ∧
  (occupancy 7619 3284 b u 0 0 0 7619:ℚ)<tinySum ∧
  MidLicensed 144500 63000 b u 0 0 0 n 4449555861 freshSum
def midI(u:ℕ)(D:Window):=
 openingLight D.lo u 0 0 0∧midWindowI D u 0 0 0 (naa4 D.lo u) 4449555861
instance:Decidable (midI u D):=by unfold midI;infer_instance
theorem midI.sound(h:midI u D)(hu:3≤u)(hl:D.lo≤b)(hh:b≤D.hi):
  midFee b u:=by
 refine⟨_,?_,?_,h.1.sound hl,h.2.sound hu hl hh⟩
 · unfold naa4
   have:0< max u (3*D.lo-644):=by omega
   positivity
 unfold naa4
 apply Nat.mul_le_mul_right
 omega
def midCover(u v:ℕ):ℕ→ List Window→Bool
 | l,[]=>decide (v<l)
 | l,D::L=>decide (D.lo≤l∧midI u D) && midCover u v (D.hi+1) L
theorem midCover.sound{L:List Window}(hc:midCover u v l L=true)
  (hu:3≤u)(hl:l≤b)(hb:b≤v):midFee b u:=by
 induction L generalizing l with
 | nil=>
  rw[midCover,decide_eq_true_eq] at hc
  omega
 | cons D L ih=>
  rw[midCover,Bool.and_eq_true,decide_eq_true_eq] at hc
  rcases le_or_gt b D.hi with he|he
  · exact hc.1.2.sound hu (hc.1.1.trans hl) he
  exact ih hc.2 he
def midScan:ℕ→ List (List Window)→Bool
 | i,[]=>decide (64< i)
 | i,L::M=>midCover i 251 198 L && midScan (i+1) M
theorem midScan.sound{M:List (List Window)}(hc:midScan i M=true)
  (hi:i≤u)(hu:42≤u)(hu':u≤64)(hl:198≤b)(hb:b≤251):midFee b u:=by
 induction M generalizing i with
 | nil=>
  rw[midScan,decide_eq_true_eq] at hc
  omega
 | cons L M ih=>
  rw[midScan,Bool.and_eq_true] at hc
  rcases eq_or_lt_of_le hi with rfl|he
  · exact midCover.sound hc.1 (by omega) hl hb
  exact ih hc.2 he
def midRows:List (List Window):=[
 [⟨198,249,7880,9920,193451615893,1,1⟩,⟨250,251,9960,10000,239591894100,1,1⟩],
 [⟨198,251,7880,10000,198720203229,1,1⟩],
 [⟨198,251,7880,10000,202761069643,1,1⟩],
 [⟨198,251,7880,10000,206819272892,1,1⟩],
 [⟨198,251,7880,10000,210894796921,1,1⟩],
 [⟨198,251,7880,10000,214987622705,1,1⟩],
 [⟨198,251,7880,10000,219097728539,1,1⟩],
 [⟨198,251,7880,10000,223225090298,1,1⟩],
 [⟨198,251,7880,10000,226834969959,1,1⟩],
 [⟨198,251,7880,10000,230401816231,1,1⟩],
 [⟨198,251,7880,10000,233974920710,1,1⟩],
 [⟨198,251,7880,10000,237554292424,1,1⟩],
 [⟨198,251,7880,10000,241139939373,1,1⟩],
 [⟨198,251,7880,10000,244731868609,1,1⟩],
 [⟨198,251,7880,10000,248330086298,1,1⟩],
 [⟨198,251,7880,10000,251934597783,1,1⟩],
 [⟨198,251,7880,10000,257081444172,1,1⟩],
 [⟨198,251,7880,10000,262276959056,1,1⟩],
 [⟨198,251,7880,10000,267521539216,1,1⟩],
 [⟨198,251,7880,10000,272815564070,1,1⟩],
 [⟨198,251,7880,10000,278159396112,1,1⟩],
 [⟨198,251,7880,10000,283553381343,1,1⟩],
 [⟨198,251,7880,10000,288997849680,1,1⟩]
]
theorem midReady:midScan 42 midRows=true:=by decide+kernel
end Aster71.Tests
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
 {k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{b u i j m n a w q r t z l v:ℕ}
 {f:Family}{T S:Finset K}{y:K→ Coord→E}{e:K→ℕ}
 {A C₀ σ s:ℚ}
local notation "ν" => algebraMap (Polynomial k) E
open Tests Contact
namespace Full
variable(h:Full f y H b u T)
include h
theorem price_mid(mini:Supply f.labels y 7619 3284 7619 (brief k f.labels y 7619) tinySum)(new:Supply f.labels y 144500 63000 144500 (fun _ _=>True) freshSum)(g:Concrete k f y)(hp:Prior D f.labels y 144500 63000 0 0 0)
  (hd:∀x∈T,eval (y x) D≠0)
  (ha:Accessible (Ideal.span {H}))(hR:PolyBox k m H)
  (hm:m≤1100000000)(hu:42≤u)(hu':u≤64)(hb':198≤b)(hb'':b≤251):
  T.card≤naa4 b u:=by
 obtain⟨n,h₀,hnn,hs₀,he⟩:=midScan.sound midReady hu hu hu' hb' hb''
 refine le_trans (le_of_lt ?_) hnn
 have hx:=mini.auxiliary (hp.narrow (by decide) (by decide) le_rfl le_rfl le_rfl)
  h.toTypeCap h.derivative (h.coprime hd) (by decide) hs₀
 by_contra! hn
 obtain⟨S,hS,hs⟩:=exists_subset_card_eq hn
 refine MidLicensed.deny he new hp h.toTypeCap h.active h.derivative ha
  (by positivity) (hS.trans h.inside) hs (card_pos.mp (hs.symm ▸ h₀))
  (fun x hx=>hd x (hS hx)) (fun x hx=>h.vanishes x (hS hx)) ?_
 intro B l s hb e ho hw
 have hj:=g.jets_at (hS.trans h.inside)
 obtain⟨F,hF,hdeg,hfw,hsf,hv⟩:=hx.subset (hS.trans h.inside)
 have hm₀:Band B H b u (MidsRate b u) (MidvRate u) l:=
  ⟨h.toTypeCap.model hb.toRoom,h.active,hb'',hb.speed,hb.scale.trans (by decide),hb.multiple,
   by unfold MidsRate;omega,by unfold MidvRate;omega⟩
 refine hm₀.scene g.rates (by decide) hj ho hw (by positivity) ?_
 obtain⟨κ₀,hι⟩:=g.properties.inclusion
 have hn':=g.properties.length
 have hx':=g.rates.bounds.2.2.1
 exact MidBound.proved.reduced hj hb.speed hι g.properties.deriv g.properties.char g.rates
  (by omega) g.properties.upper g.rates.ceiling hb.scale hb.multiple
  (hb.speed.vertical.trans hb.toRoom.flat.le)
  (by unfold MidsRate MidvRate;omega) (by unfold MidvRate;omega) (by unfold MidsRate MidvRate;omega)
  hm₀.law hm₀.deg hm₀.indexSpeed (by unfold MidsRate MidvRate;omega) h.active hb'' hu' h.prime hR hm
  ⟨F,hF,hdeg,hfw,hsf,hv⟩
end Full
end Aster71.Layers
end
end
