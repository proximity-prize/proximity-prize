import ProximityPrize.SubmissionLower.Arc021
import ProximityPrize.SubmissionLower.SliceBridge
import ProximityPrize.SubmissionLower.Arc029

set_option linter.all false
set_option Elab.async false

section UnitBevelBank
-- BriefSum
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Contact.BriefTrim
open Finset
open scoped Classical
variable {i j m n r s t y : ℕ}

/-- The integral and its upper endpoint differ by at most one initial height. -/
theorem wedge_sum (h : r ≤ 4*n) :
    (r:ℤ)^2 ≤ 8 * ∑ s ∈ range n, ((r-4*s:ℕ):ℤ) ∧
    8 * ∑ s ∈ range n, ((r-4*s:ℕ):ℤ) ≤ (r:ℤ)^2+8*r := by
  induction n generalizing r with
  | zero =>
    have : r=0 := by omega
    simp [this]
  | succ n ih =>
    rw [sum_range_succ']
    have hp (s : ℕ) : r-4*(s+1)=r-4-4*s := by omega
    simp only [hp,mul_zero,tsub_zero]
    obtain ⟨h₁,h₂⟩ := ih (r:=r-4) (by omega)
    by_cases hr : 4 ≤ r
    · rw [Nat.cast_sub hr] at h₁ h₂
      push_cast at h₁ h₂
      constructor <;> linarith
    have hz : r-4=0 := by omega
    simp only [hz,zero_tsub,Nat.cast_zero,sum_const_zero,zero_add]
    interval_cases r <;> norm_num

def release (r j s : ℕ) := r-j-4*s
def reserve (y r j s : ℕ) := if y ≤ s+j then r-y-4*(s+j-y) else 0

theorem reserve_sum (hy : y ≤ 1138) (hj : j < y) :
    (∑ s ∈ range (1642-j), (reserve y r j s:ℤ)) =
      ∑ s ∈ range ((1642-j)-(y-j)), ((r-y-4*s:ℕ):ℤ) := by
  conv_lhs => rw [show (1642-j)=y-j+((1642-j)-(y-j)) by omega,sum_range_add]
  rw [sum_eq_zero (f:=fun s => (reserve y r j s:ℤ)) (s:=range (y-j)) ?_,zero_add]
  · refine sum_congr rfl fun s hs => ?_
    rw [reserve,ite_eq_left (by omega),show y-j+s+j-y=s by omega]
  intro s hs
  rw [mem_range] at hs
  rw [reserve,ite_eq_right (by omega),Nat.cast_zero]

/-- A lower bound for one row, with parity rounded in opposite directions. -/
def income (y r j : ℤ) := j*(r-j)^2-(j+2)*((r-y)^2+8*(r-y))
theorem row_lower (hy : y ≤ 1138) (hr : 1349 ≤ r) (hr' : r ≤ 1996) (hj : j < y) :
    income y r j ≤ 16 * ∑ _d ∈ range (j/2+1), ∑ s ∈ range (1642-j),
      ((release r j s:ℤ)-(reserve y r j s:ℤ)) := by
  rw [sum_const,card_range,nsmul_eq_mul,sum_sub_distrib,reserve_sum hy hj]
  obtain ⟨h₁,_⟩ := wedge_sum (r:=r-j) (n:=(1642-j)) (by omega)
  obtain ⟨_,h₂⟩ := wedge_sum (r:=r-y) (n:=(1642-j)-(y-j)) (by omega)
  unfold income release
  have hh : (j:ℤ) ≤ 2*((j/2+1:ℕ):ℤ) := by omega
  have hv : 2*((j/2+1:ℕ):ℤ) ≤ (j:ℤ)+2 := by omega
  have h₃ := mul_le_mul_of_nonneg_left h₁ (show (0:ℤ) ≤ 2*((j/2+1:ℕ):ℤ) by omega)
  have h₄ := mul_le_mul_of_nonneg_left h₂ (show (0:ℤ) ≤ 2*((j/2+1:ℕ):ℤ) by omega)
  have h₅ := mul_le_mul_of_nonneg_right hh (sq_nonneg ((r:ℤ)-j))
  have h₆ := mul_le_mul_of_nonneg_right hv
    (show 0 ≤ ((r:ℤ)-y)^2+8*((r:ℤ)-y) by
      have : (0:ℤ) ≤ (r:ℤ)-y := by omega
      positivity)
  rw [Nat.cast_sub (show j ≤ r by omega)] at h₃
  rw [Nat.cast_sub (show y ≤ r by omega)] at h₄
  linarith only [h₃,h₄,h₅,h₆]

/-- Summing the cubic in the pair weight and then the quadratic in height. -/
def prefixIncome (y r l : ℤ) :=
  6*l*(l-1)*r^2-4*r*l*(l-1)*(2*l-1)+3*l^2*(l-1)^2-
    (6*l*(l-1)+24*l)*((r-y)^2+8*(r-y))

theorem row_sum (y r : ℤ) (l : ℕ) :
    12*(∑ j ∈ range l, income y r j) = prefixIncome y r l := by
  induction l with
  | zero => simp [prefixIncome]
  | succ l ih =>
    rw [sum_range_succ,mul_add,ih,Nat.cast_succ]
    unfold prefixIncome income
    ring


def allIncome (y r n : ℤ) : ℤ :=
  let f := fun i => prefixIncome y (r+i) y
  6*n*f 0 + 3*n*(n-1)*(f 1-f 0) + n*(n-1)*(n-2)*(f 2-2*f 1+f 0)

theorem total_sum (r y n : ℕ) :
    72*(∑ i ∈ range n, ∑ j ∈ range y, income y ((r+i:ℕ):ℤ) j) = allIncome y r n := by
  induction n with
  | zero => simp [allIncome]
  | succ i ih =>
    rw [sum_range_succ,mul_add,ih,show (72:ℤ)=6*12 by norm_num,mul_assoc,row_sum]
    unfold allIncome prefixIncome
    push_cast
    ring

def notch (i : ℕ) := if i < 185 then 1138 else if i < 395 then 932 else 684

theorem notch_hi (i : ℕ) : notch i ≤ 1138 := by
  unfold notch
  split_ifs <;> decide

theorem notch_mono : Antitone notch := by
  intro i j hij
  unfold notch
  split_ifs <;> omega

def gainRow (i : ℕ) := ∑ j ∈ range (notch i), income (notch i) ((1349+i:ℕ):ℤ) j

theorem credit : 16*8812806547418 ≤ ∑ i ∈ range 647,gainRow i := by
  rw [show 647=185+(210+252) by decide,sum_range_add,sum_range_add]
  have h₀ := total_sum 1349 1138 185
  have h₁ := total_sum 1534 932 210
  have h₂ := total_sum 1744 684 252
  have g₀ : ∑ i ∈ range 185, gainRow i =
      ∑ i ∈ range 185, ∑ j ∈ range 1138, income 1138 ((1349+i:ℕ):ℤ) j := by
    refine sum_congr rfl fun i hi => ?_
    have hh : notch i = 1138 := ite_eq_left (mem_range.mp hi)
    rw [gainRow,hh]
    rfl
  have g₁ : ∑ i ∈ range 210, gainRow (185+i) =
      ∑ i ∈ range 210, ∑ j ∈ range 932, income 932 ((1534+i:ℕ):ℤ) j := by
    refine sum_congr rfl fun i hi => ?_
    have hh : notch (185+i) = 932 := by
      rw [mem_range] at hi
      unfold notch
      split_ifs <;> omega
    rw [gainRow,hh,show 1349+(185+i)=1534+i by omega]
    rfl
  have g₂ : ∑ i ∈ range 252, gainRow (185+(210+i)) =
      ∑ i ∈ range 252, ∑ j ∈ range 684, income 684 ((1744+i:ℕ):ℤ) j := by
    refine sum_congr rfl fun i hi => ?_
    have hh : notch (185+(210+i)) = 684 := by unfold notch;split_ifs <;> omega
    rw [gainRow,hh,show 1349+(185+(210+i))=1744+i by omega]
    rfl
  rw [g₀,g₁,g₂]
  have ht : 72*(16*8812806547418:ℤ) ≤
      allIncome 1138 1349 185 + allIncome 932 1534 210 + allIncome 684 1744 252 := by
    decide +kernel
  refine le_of_mul_le_mul_left ?_ (by decide : (0:ℤ)<72)
  norm_num only [Nat.cast_ofNat] at h₀ h₁ h₂
  rw [mul_add,mul_add,h₀,h₁,h₂,← add_assoc]
  exact ht

theorem total_bound :
    (8812806547418:ℤ) ≤
      ∑ i ∈ range 647, ∑ j ∈ range (notch i), ∑ _d ∈ range (j/2+1), ∑ s ∈ range (1642-j),
        ((release (1349+i) j s:ℤ)-(reserve (notch i) (1349+i) j s:ℤ)) := by
  have hh := credit
  unfold gainRow at hh
  have h := sum_le_sum (s:=range 647) (fun i hi =>
    sum_le_sum (s:=range (notch i)) (fun j hj => row_lower (r:=1349+i) (notch_hi i)
      (by omega) (by rw [mem_range] at hi;omega) (mem_range.mp hj)))
  simp only [←Finset.mul_sum] at h
  exact le_of_mul_le_mul_left (hh.trans h) (by decide : (0:ℤ)<16)

end Aster71.Contact.BriefTrim
end
end UnitBevelBank

section UnitBevelActual
-- BriefCost
set_option autoImplicit false

section BriefCost
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Contact.BriefTrim
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Koala73.Geometry.Halyard71
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {a b c d h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

@[irreducible] def allBox := entries 7619 3284 3284
def headroom (n g : ℕ) := n ≤ 6972 ∨ g ≤ 3284-notch (7619-n)
@[irreducible] def kept := allBox.filter fun x => headroom x.degree (x 1+x 2+x 3)
def old (x : Shape) := loss 3284 3284 5684 x
def newFee (x : Shape) :=
  if x.degree ≤ 6972 then old x else
  max (old x) (5684-(x 0+3*(3284-notch (7619-x.degree)-(x 1+x 2+x 3))))
def paid (x : Shape) := if x ∈ kept then newFee x else 0
def diff (x : Shape) : ℤ := (old x:ℤ)-(paid x:ℤ)

theorem full_cost (x : Shape) : 5684-(x 0+3*(3284-ord x)) ≤ old x := by
  rw [ord_eq,old,loss,Tickets.fee,Tickets.saved,Tickets.gain,Tickets.limit]
  exact Nat.sub_le_sub_left (Nat.add_le_add_left
    (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_left _ _)))) _) _

abbrev Tag := Σ _i : ℕ, Σ _j : ℕ, ℕ × ℕ
@[irreducible] def gridSet : Finset Tag :=
  (range 647).sigma fun i => (range (notch i)).sigma fun j =>
    range (j/2+1) ×ˢ range (1642-j)

def point (i j d s : ℕ) : Shape :=
  vec (4335-i+s+j) (3284-s-2*j+d) (j-2*d) d
def toPoint (z : Tag) := point z.1 z.2.1 z.2.2.1 z.2.2.2
def fromPoint (x : Shape) : Tag :=
  ⟨7619-x.degree,x 2+2*x 3,x 3,3284-ord x⟩

theorem box_iff : ⟨i,j,d,s⟩ ∈ gridSet ↔
    i < 647 ∧ j < (notch i) ∧ d < j/2+1 ∧ s < (1642-j) := by
  unfold gridSet
  simp only [mem_sigma,mem_product,mem_range]

theorem point_props (hi : i < 647) (hj : j < (notch i)) (hd : d < j/2+1)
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

theorem covered (hx : x ∈ allBox) (ht : 6972 < x.degree)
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

theorem on_grid (hi : i < 647) (hj : j < (notch i)) (hd : d < j/2+1)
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
  rw [diff,paid,release,reserve,newFee,hj₀,hg,ha,hi₀,ite_eq_right (by omega : ¬7619-i ≤ 6972)]
  by_cases h : (notch i) ≤ s+j
  · rw [ite_eq_left h,ite_eq_left (hk.mpr h)]
    omega
  rw [ite_eq_right h,ite_eq_right (mt hk.mp h)]
  omega

theorem cost_drop :
    (8812806547418:ℤ) ≤ ∑ x ∈ allBox, diff x := by
  have hh : Set.InjOn toPoint ↑gridSet := fun x hx y hy h =>
    (grid_inverse hx).symm.trans ((congrArg fromPoint h).trans (grid_inverse hy))
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f:=diff)
    mapped (fun _ hx hn => off_grid hx hn))
  rw [sum_image hh]
  refine le_trans ?_ (show (∑ i ∈ range 647, ∑ j ∈ range (notch i), ∑ d ∈ range (j/2+1), ∑ s ∈ range (1642-j), diff (point i j d s)) ≤ ∑ z ∈ gridSet, diff (toPoint z) from ?_)
  swap
  · unfold gridSet
    simp only [Finset.sum_sigma,Finset.sum_product,toPoint,le_refl]
  refine total_bound.trans (sum_le_sum fun i hi => sum_le_sum fun j hj =>
    sum_le_sum fun d hd => sum_le_sum fun s hs => ?_)
  exact on_grid (mem_range.mp hi) (mem_range.mp hj) (mem_range.mp hd) (mem_range.mp hs)

theorem charge_drop :
    8812806547418 + ∑ x ∈ kept, newFee x ≤ cost 7619 3284 3284 5684 := by
  have h := cost_drop
  have hp : ∑ x ∈ allBox, paid x = ∑ x ∈ kept, newFee x := by
    have hk : kept ⊆ allBox := by rw [kept];exact filter_subset _ _
    rw [←sum_subset hk (f:=paid) (fun x _ hx => by rw [paid,ite_eq_right hx])]
    exact sum_congr rfl fun x hx => by rw [paid,ite_eq_left hx]
  rw [show cost 7619 3284 3284 5684 = ∑ x ∈ allBox, old x from by rw [allBox];rfl,←hp]
  unfold diff at h
  rw [sum_sub_distrib,←Nat.cast_sum,←Nat.cast_sum] at h
  omega
end Aster71.Contact.BriefTrim
end
end BriefCost

section BriefBridge
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Contact.BriefTrim
open Aster71.Contact.UpperCut (lost_bound skipped skipped_iff)
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Koala73.Geometry.Halyard71
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {a b c d h i j l m n p q r t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)


def offset (n : ℕ) := if n ≤ 6972 then 0 else n-(3284-notch (7619-n))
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
          have : q ≤ 6972 ∨ i = q-(3284-notch (7619-q)) := by unfold i offset;split <;> omega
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

theorem saving : bill 5684 + 8812806547418 ≤ cost 7619 3284 3284 5684 := by
  rw [add_comm]
  refine le_trans (Nat.add_le_add_left (sum_le_sum (s:=tiles) (fun x hx => fee_lift hx)) _) ?_
  exact charge_drop

theorem corner_bound [Fintype ι] (pin msg : ι → k) (d n : ℕ) :
    columns 7619 3284 3284 d n + 3*columns 7434 1137 1137 d n +
      3*columns 7224 931 931 d n +
      3*columns 6972 683 683 d n +
      Fintype.card ι * 8812806547418 ≤
    3*columns 7619 1137 1137 d n +
      3*columns 7434 931 931 d n +
      3*columns 7224 683 683 d n +
      Fintype.card ι * cost 7619 3284 3284 5684 +
      finrank k (vault pin msg 5684 7619 3284 3284 d n) := by
  have he := estimate pin msg 5684 d n
  have hs := Nat.mul_le_mul_left (Fintype.card ι) saving
  rw [Nat.mul_add] at hs
  have hl0 := lost_bound (by decide : 3284 ≤ 7434) (by decide : 7434 ≤ 7619)
    (by decide : 2146+1137+1=3284) d n
  have hl1 := lost_bound (by decide : 3284 ≤ 7224) (by decide : 7224 ≤ 7434)
    (by decide : 2352+931+1=3284) d n
  have hl2 := lost_bound (by decide : 3284 ≤ 6972) (by decide : 6972 ≤ 7224)
    (by decide : 2600+683+1=3284) d n
  have hx : (∑ x ∈ allBox \ kept, (n-d*x.degree)) +
      heightSum d n = columns 7619 3284 3284 d n := by
    have hk : kept ⊆ allBox := by rw [kept];exact filter_subset ..
    rw [heightSum,tiles,sum_sdiff hk,columns,allBox]
  have hu : allBox \ kept ⊆ skipped 7619 3284 7434 2146 ∪
      skipped 7434 3284 7224 2352 ∪ skipped 7224 3284 6972 2600 := by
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
  have hm := sum_union_le (skipped 7619 3284 7434 2146 ∪ skipped 7434 3284 7224 2352)
    (skipped 7224 3284 6972 2600) (fun x => n-d*x.degree)
  have hm' := sum_union_le (skipped 7619 3284 7434 2146)
    (skipped 7434 3284 7224 2352) (fun x => n-d*x.degree)
  omega

end Aster71.Contact.BriefTrim
end
end BriefBridge

section BriefTable
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 30000
namespace Aster71.Contact.BriefTrim
open Aster71.Biv

theorem brief_178382 :
    3*columns 7619 1137 1137 132078 (5684*178344) +
      3*columns 7434 931 931 132078 (5684*178344) +
      3*columns 7224 683 683 132078 (5684*178344) +
        262144*cost 7619 3284 3284 5684 + 15403838474448089580 ≤
    columns 7619 3284 3284 132078 (5684*178344) +
        3*columns 7434 1137 1137 132078 (5684*178344) +
      3*columns 7224 931 931 132078 (5684*178344) +
      3*columns 6972 683 683 132078 (5684*178344) +
        262144*8812806547418 := by
  rewrite [primary_cost,linear_fast (by decide) (by decide),
    linear_fast (by decide) (by decide),
    linear_fast (by decide) (by decide),
    linear_fast (by decide) (by decide),
    linear_fast (by decide) (by decide),
    linear_fast (by decide) (by decide),linear_fast (by decide) (by decide)]
  decide +kernel

theorem brief_178373 :
    3*columns 7619 1137 1137 132078 (5684*178344) +
      3*columns 7434 931 931 132078 (5684*178344) +
      3*columns 7224 683 683 132078 (5684*178344) +
        262144*cost 7619 3284 3284 5684 + 15403838474448089580 ≤
    columns 7619 3284 3284 132078 (5684*178344) +
        3*columns 7434 1137 1137 132078 (5684*178344) +
      3*columns 7224 931 931 132078 (5684*178344) +
      3*columns 6972 683 683 132078 (5684*178344) +
        262144*8812806547418 := by
  rewrite [primary_cost,linear_fast (by decide) (by decide),
    linear_fast (by decide) (by decide),
    linear_fast (by decide) (by decide),
    linear_fast (by decide) (by decide),
    linear_fast (by decide) (by decide),
    linear_fast (by decide) (by decide),linear_fast (by decide) (by decide)]
  decide +kernel
end Aster71.Contact.BriefTrim
end BriefTable

section BriefVault
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 20000
noncomputable section
namespace Aster71.Contact.BriefTrim
open Module

private theorem subtract_common {x y u v p q : ℕ}
    (ha : u+v+p ≤ x+y) (hb : x+y ≤ u+v+q) : p ≤ q :=
  Nat.le_of_add_le_add_left (ha.trans hb)

theorem rank178382 {k ι : Type} [Field k] [Fintype ι]
    (pin msg : ι → k) (hc : Fintype.card ι = 262144) :
    15403838474448089580 ≤ finrank k (vault pin msg 5684 7619 3284 3284 132078 (5684*178344)) := by
  have h := corner_bound pin msg 132078 (5684*178344)
  rw [hc] at h
  exact subtract_common brief_178382 h

theorem rank178373 {k ι : Type} [Field k] [Fintype ι]
    (pin msg : ι → k) (hc : Fintype.card ι = 262144) :
    15403838474448089580 ≤ finrank k (vault pin msg 5684 7619 3284 3284 132078 (5684*178344)) := by
  have h := corner_bound pin msg 132078 (5684*178344)
  rw [hc] at h
  exact subtract_common brief_178373 h
end Aster71.Contact.BriefTrim
end
end BriefVault
end UnitBevelActual

section UnitBentcrop6_15
-- ArcSupply
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
section
set_option autoImplicit false
set_option linter.unusedSectionVars false

/- AsterSmallSource71 -/
section
/-! Sample jets, interpolation order, and the initial physical polynomial. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

open ProximityPrize.Benchmark Koala73.Protocol
variable {fam : Family} {ρ : K →+* k} {z : K}

def grid (ρ : K →+* k) := fun i => ρ (P1.node i)
def word (ρ : K →+* k) (fam : Family) := fun i => ρ (fam.r i)
def fieldJet (E : Type) [Field E] [Algebra (Polynomial k) E] (ρ : K →+* k)
    (fam : Family) (z : K) := point E ((fam.g z).map ρ)

theorem grid_inj (ρ : K →+* k) : Function.Injective (grid ρ) :=
  ρ.injective.comp P1.node.injective

variable [CharP k 2130706433]

theorem sample_order {g : ℕ} (hz : z ∈ fam.labels)
    (hp : (fam.g z).natDegree ≤ d) (hg : d+g = 178344)
    (hf : altitude d F + g*j < m*178344) (ha : accepts (grid ρ) (word ρ fam) m F) :
    toE F ∈ thick (fieldJet E ρ fam z) (j+1) := by
  obtain ⟨s,hs,hc⟩ := fam.choose_hits hz
  refine order_at (grid_inj ρ) ((Polynomial.natDegree_map_le ..).trans hp)
    (hc.trans hg.symm) ?_ (by rw [hc];exact hf) ha
  intro i hi
  rw [grid,Polynomial.eval_map_apply,fam.mem_hits.mp (hs hi)]
  rfl

theorem new_seed (ρ : K →+* k) (fam : Family)
    (hdeg : ∀ {z}, z ∈ fam.labels → (fam.g z).natDegree ≤ 132078) (hcount : 250220000000000000 = fam.labels.card) :
    ∃ F : Form k,Seed fam (fieldJet E ρ fam) F ∧ accepts (grid ρ) (word ρ fam) 183 F := by
  obtain ⟨F,hF,hn⟩ := JointSeed.small_pick (grid ρ) (word ρ fam) IRSProfile.card_index
  obtain ⟨hp,ha⟩ := mem_vault.mp hF
  obtain ⟨hb,hh⟩ := (physical_iff (by decide)).mp hp
  obtain ⟨hd,hi⟩ := full_box.mp (box_mono le_rfl le_rfl (by decide : 29 ≤ 106) hb)
  refine ⟨F,⟨hn,hd,hi,hh,fun z hz => ?_,hcount⟩,ha⟩
  rw [←aeval_eq_eval,←thick_one]
  exact sample_order (j:=0) (g:=46266) hz (hdeg hz) (by decide)
    (by rw [mul_zero,add_zero];exact hh) ha

end Aster71.Contact
end
end

/- AsterBoundaryRow71 -/
section
/-! The weighted leading coefficient identifies the successive layers of physical height. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {ι : Type} {pin msg : ι → k}

def boundaryRow (k : Type) [Field k] (d n : ℕ) : Form k →ₗ[k] (Shape → k) where
  toFun R x := (R.coeff x).coeff (n-d*x.degree)
  map_add' R S := by
    ext x : 1
    rw [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,Polynomial.coeff_add,Pi.add_apply]
  map_smul' c R := by
    ext x : 1
    rw [inner_smul,MvPolynomial.coeff_C_mul,Polynomial.coeff_C_mul,Pi.smul_apply,
      RingHom.id_apply,smul_eq_mul]

theorem physical_height (hp : F ∈ physical k a w l d (n+1)) (x : Shape) :
    (F.coeff x).natDegree ≤ n-d*x.degree := by
  by_cases hx : x ∈ F.support
  · have := (phys_mem.mp hp _ hx).2
    omega
  rw [notMem_support_iff.mp hx,Polynomial.natDegree_zero]
  exact Nat.zero_le _

theorem boundary_fall (hf : F ∈ vault pin msg m a w l d (n+1))
    (he : boundaryRow k d n F = 0) : F ∈ vault pin msg m a w l d n := by
  obtain ⟨hp,ha⟩ := mem_vault.mp hf
  refine mem_vault.mpr ⟨phys_mem.mpr fun x hx => ?_,ha⟩
  obtain ⟨hb,hh⟩ := phys_mem.mp hp _ hx
  refine ⟨hb,?_⟩
  by_contra he'
  have h₀ : (F.coeff x).coeff (n-d*x.degree) = 0 := congrFun he x
  rw [show n-d*x.degree=(F.coeff x).natDegree by omega,Polynomial.coeff_natDegree] at h₀
  exact Polynomial.leadingCoeff_ne_zero.mpr (mem_support_iff.mp hx) h₀

theorem boundary_rank (pin msg : ι → k) (m a w l d n : ℕ) :
    finrank k (vault pin msg m a w l d (n+1)) ≤
      finrank k ((vault pin msg m a w l d (n+1)).map (boundaryRow k d n)) +
      finrank k (vault pin msg m a w l d n) :=
  cut_dim _ fun _ hf he => boundary_fall hf he

end Aster71.Contact
end
end

/- AsterBoundaryLift71 -/
section
/-! A linear dependence over the fraction field would induce one among the boundary rows. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

variable {ι : Type} [Fintype ι] {W : ι → Form k}

theorem physical_relation (hf : ∀ i,W i ∈ physical k a w l d (n+1))
    (hi : LinearIndependent k (fun i => boundaryRow k d n (W i)))
    (p : ι → Polynomial k) (hh : ∑ i,cc (p i)*W i = 0) (i : ι) : p i = 0 := by
  by_contra he
  let S := Finset.univ.filter (fun j => p j ≠ 0)
  obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image S (fun j => (p j).natDegree)
    ⟨i,mem_filter.mpr ⟨mem_univ _,he⟩⟩
  have hj' := (mem_filter.mp hj).2
  have hle (i : ι) : (p i).natDegree ≤ (p j).natDegree := by
    by_cases h : p i = 0
    · rw [h,Polynomial.natDegree_zero]
      exact Nat.zero_le _
    exact hmax i (mem_filter.mpr ⟨mem_univ _,h⟩)
  apply Polynomial.leadingCoeff_ne_zero.mpr hj'
  rw [←Polynomial.coeff_natDegree]
  refine Fintype.linearIndependent_iff.mp hi (fun i => (p i).coeff (p j).natDegree) ?_ j
  ext x : 1
  have hh' := congrArg (fun P : Form k =>
    (P.coeff x).coeff ((p j).natDegree+(n-d*x.degree))) hh
  simp only [MvPolynomial.coeff_sum,MvPolynomial.coeff_C_mul,Polynomial.finsetSum_coeff,
    MvPolynomial.coeff_zero,Polynomial.coeff_zero] at hh'
  rw [Finset.sum_apply]
  refine Eq.trans (sum_congr rfl fun i _ => ?_) hh'
  rw [Polynomial.coeff_mul_add_eq_of_natDegree_le (hle i) (physical_height (hf i) x)]
  rfl

theorem boundary_independent (hf : ∀ i,W i ∈ physical k a w l d (n+1))
    (hi : LinearIndependent k (fun i => boundaryRow k d n (W i))) :
    LinearIndependent E (fun i => toE (W i)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  obtain ⟨q,hq,p,hp⟩ := clear_scalar (E:=k) c
  have hh : ∑ j,cc (p j)*W j = 0 := by
    apply base_inj (E:=E)
    rw [map_sum,map_zero]
    have he := congrArg (fun F : MvPolynomial Coord E => ν q • F) hc
    rw [smul_zero,Finset.smul_sum] at he
    refine Eq.trans (sum_congr rfl fun j _ => ?_) he
    rw [map_mul,map_C,hp,smul_smul,Algebra.smul_def,algebraMap_eq]
  have he := physical_relation hf hi p hh i
  exact (mul_eq_zero.mp ((hp i).symm.trans (by rw [he,map_zero]))).resolve_left hq

end Aster71.Contact
end
end

/- AsterVaultLayers71 -/
section
/-! Passing from a physical height step to the rational function span of any larger height. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

variable {ι : Type} {pin msg : ι → k}

def strata (E : Type) [Field E] [Algebra (Polynomial k) E] (pin msg : ι → k) (m a w d n : ℕ) :=
  Submodule.span E ((MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)) ''
    (vault pin msg m a w w d n : Set (Form k)))

theorem vault_cap (hF : F ∈ vault pin msg m a w w d n) :
    toE F ∈ flat.frame E a w := by
  rw [flat_mem,base_degree,base_index]
  exact full_box.mp (phys_le (mem_vault.mp hF).1)

theorem strata_cap : strata E pin msg m a w d n ≤ flat.frame E a w := by
  apply Submodule.span_le.mpr
  rintro _ ⟨F,hF,rfl⟩
  exact vault_cap hF

instance strata_finite : Module.Finite E (strata E pin msg m a w d n) :=
  Submodule.finiteDimensional_of_le strata_cap

theorem strata_step (hn : n < t) :
    finrank k (vault pin msg m a w w d (n+1)) ≤
      finrank E (strata E pin msg m a w d t) + finrank k (vault pin msg m a w w d n) := by
  refine (boundary_rank ..).trans (Nat.add_le_add_right ?_ _)
  let V := vault pin msg m a w w d (n+1)
  let W := V.map (boundaryRow k d n)
  let B := Module.finBasis k W
  have hm (i : Fin (finrank k W)) :
      ∃ p ∈ V,boundaryRow k d n p = (B i).val := (B i).property
  choose p hp he using hm
  have hi : LinearIndependent k (fun i => boundaryRow k d n (p i)) := by
    simp_rw [he]
    exact B.linearIndependent.map' W.subtype (LinearMap.ker_eq_bot.mpr W.subtype_injective)
  have hj := boundary_independent (E:=E) (fun i => (mem_vault.mp (hp i)).1) hi
  have hs : Submodule.span E (Set.range fun i => toE (p i)) ≤ strata E pin msg m a w d t := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    refine Submodule.subset_span ⟨p i,?_,rfl⟩
    obtain ⟨h₁,h₂⟩ := mem_vault.mp (hp i)
    obtain ⟨h₃,h₄⟩ := (physical_iff (Nat.succ_pos _)).mp h₁
    exact mem_vault.mpr ⟨(physical_iff ((Nat.zero_le _).trans_lt hn)).mpr
      ⟨h₃,h₄.trans_le hn⟩,h₂⟩
  have h := Submodule.finrank_mono hs
  rw [finrank_span_eq_card hj,Fintype.card_fin] at h
  exact h

end Aster71.Contact
end
end

/- AsterSampleStage71 -/
section
/-! Filtering by physical height gives the required multiplicity and short-equation certificates at the two scales. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

open ProximityPrize.Benchmark Koala73.Protocol
variable {fam : Family} {ρ : K →+* k} {z : K}

def heightAt (m j : ℕ) := m*178344-46266*j

def tier (E : Type) [Field E] [Algebra (Polynomial k) E] (ρ : K →+* k)
    (fam : Family) (m a w j : ℕ) :=
  strata E (grid ρ) (word ρ fam) m a w 132078 (heightAt m j)

theorem short_row (hf : F ∈ physical k 7619 3284 3284 132078 n)
    (hn : n ≤ 5684*178344) : ShortEq k (toE F) := by
  refine ⟨F,10903,5684*178344+50*7619,⟨?_,?_⟩,by decide,rfl⟩
  · intro x hx
    obtain ⟨he,ht⟩ := phys_mem.mp hf x hx
    have hd := (entry.mp he).1
    omega
  intro x hx
  obtain ⟨hd,hw,_⟩ := entry.mp (phys_mem.mp hf x hx).1
  exact Nat.add_le_add hd hw

variable [CharP k 2130706433]

theorem vault_order (hf : F ∈ vault (grid ρ) (word ρ fam) m a w w 132078 (heightAt m j))
    (hdeg : ∀ {z}, z ∈ fam.labels → (fam.g z).natDegree ≤ 132078)
    (hz : z ∈ fam.labels) : toE F ∈ thick (fieldJet E ρ fam z) (j+1) := by
  by_cases hh : 0 < heightAt m j
  · obtain ⟨hp,ha⟩ := mem_vault.mp hf
    have ht := ((physical_iff hh).mp hp).2
    exact sample_order (g:=46266) hz (hdeg hz) (by decide) (Nat.lt_sub_iff_add_lt.mp ht) ha
  rw [Nat.eq_zero_of_not_pos hh,vault_zero,Submodule.mem_bot] at hf
  rw [hf,map_zero]
  exact zero_mem _

theorem tier_stage (ρ : K →+* k) (fam : Family)
    (hdeg : ∀ {z}, z ∈ fam.labels → (fam.g z).natDegree ≤ 132078) (m a w j : ℕ) :
    Stage fam.labels (fieldJet E ρ fam) a w (j+1) (tier E ρ fam m a w j) := by
  refine ⟨strata_cap,?_⟩
  intro R hR z hz
  have hs : tier E ρ fam m a w j ≤ (thick (fieldJet E ρ fam z) (j+1)).restrictScalars E := by
    apply Submodule.span_le.mpr
    rintro _ ⟨F,hF,rfl⟩
    exact vault_order hF hdeg hz
  exact hs hR

theorem tier_short (ρ : K →+* k) (fam : Family)
    (hdeg : ∀ {z}, z ∈ fam.labels → (fam.g z).natDegree ≤ 132078) (j : ℕ) :
    tier E ρ fam 5684 7619 3284 j ≤
      Submodule.span E {F | brief k fam.labels (fieldJet E ρ fam) 7619 (j+1) F} := by
  apply Submodule.span_mono
  rintro _ ⟨F,hF,rfl⟩
  exact ⟨(flat_mem.mp (vault_cap (E:=E) hF)).1,
    Finset.sup_le_iff.mp (flat_mem.mp (vault_cap (E:=E) hF)).2,
    short_row (mem_vault.mp hF).1 (Nat.sub_le ..),fun z hz => vault_order hF hdeg hz⟩

end Aster71.Contact
end
end

/- AsterLayerTally71 -/
section
/-! Telescope the physical height filtration and charge each block of heights to its rational span. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

theorem tally_step {U : ℕ → ℕ} (h : ∀ i < n,U (i+1) ≤ m+U i) (hj : j ≤ n) :
    U n ≤ U j+(n-j)*m := by
  induction n, hj using Nat.le_induction with
  | base => simp
  | succ n hle ih =>
    have hh := ih (fun i hi => h i (hi.trans (Nat.lt_succ_self _)))
    rw [Nat.succ_sub hle,Nat.succ_mul]
    exact (h n (Nat.lt_succ_self _)).trans (by omega)

theorem tally (U V : ℕ → ℕ) (n g N : ℕ) (h₀ : U 0=0)
    (h : ∀ j,∀ i < n-g*j,U (i+1) ≤ V j + U i) (hl : V N=0) :
    U n ≤ g * ∑ j ∈ range N,V j := by
  have hh (a : ℕ) : U n ≤ U (n-g*a) + g * ∑ j ∈ range a,V j := by
    induction a with
    | zero => simp
    | succ a ih =>
      have he := tally_step (h a)
        (show n-g*(a+1) ≤ n-g*a by rw [Nat.mul_succ];omega)
      have hb : n-g*a-(n-g*(a+1)) ≤ g := by rw [Nat.mul_succ];omega
      rw [sum_range_succ,mul_add g _ (V a)]
      have hm := Nat.mul_le_mul_right (V a) hb
      omega
  have he := tally_step (h N) (Nat.zero_le _)
  rw [hl,h₀,mul_zero,add_zero] at he
  have := hh N
  omega

variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

open ProximityPrize.Benchmark Koala73.Protocol
variable {fam : Family} {ρ : K →+* k} {z : K}

variable [CharP k 2130706433]

theorem tier_bill (ρ : K →+* k) (fam : Family)
    (hdeg : ∀ {z}, z ∈ fam.labels → (fam.g z).natDegree ≤ 132078) (m a w : ℕ) :
    finrank k (vault (grid ρ) (word ρ fam) m a w w 132078 (m*178344)) ≤
      46266*∑ j ∈ range a,finrank E (tier E ρ fam m a w j) := by
  apply tally (fun n => finrank k (vault (grid ρ) (word ρ fam) m a w w 132078 n))
    (fun j => finrank E (tier E ρ fam m a w j)) (m*178344) 46266 a
  · rw [vault_zero,finrank_bot]
  · exact fun j i hi => strata_step hi
  obtain ⟨z,hz,_⟩ := fam.pair
  rw [(tier_stage ρ fam hdeg m a w a).small (Nat.lt_succ_self _) ⟨z,hz⟩,finrank_bot]

end Aster71.Contact
end
end

/- AsterSampleFlow71 -/
section
/-! The ordinary derivatives in the contact argument give the full jet data for the geometric estimates. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

open ProximityPrize.Benchmark Koala73.Protocol
variable {fam : Family} {ρ : K →+* k} {z : K}

variable {δ : Derivation ℤ E E}

theorem point_aligned (hd : NaturalDeriv k δ) (P : Polynomial k) :
    Aligned δ (point E P) 3 := by
  intro i hi
  unfold point
  rw [hd]
  fin_cases i <;> first | rfl | exact (lt_irrefl _ hi).elim

theorem sample_init (ρ : K →+* k) (fam : Family) (z : K) :
    fieldJet E ρ fam z 0 =
      (translate ((lifted E).comp ρ) (ν Polynomial.X) (fam.g z)).coeff 0 := by
  rw [translate,Polynomial.taylor_coeff_zero,←Polynomial.map_map,fresh_eval]
  rfl

theorem sample_inj (ρ : K →+* k) (fam : Family) :
    Set.InjOn (fun z => fieldJet E ρ fam z 0) (fam.labels : Set K) := by
  intro x hx y hy he
  exact fam.inj hx hy
    (Polynomial.map_injective _ ρ.injective (IsFractionRing.injective (Polynomial k) E he))

theorem sample_fresh (ρ : K →+* k) (i : I) :
    nodeAt ((lifted E).comp ρ) (ν Polynomial.X) i ≠ 0 := by
  intro he
  exact Polynomial.X_ne_C (ρ (P1.node i))
    (IsFractionRing.injective (Polynomial k) E (sub_eq_zero.mp he).symm)

variable [CharP E 2130706433]

theorem sample_char (n : ℕ) (hn : n+1 < 2130706433) : (n+1:E) ≠ 0 := by
  rw [←Nat.cast_add_one]
  exact fun he => Nat.not_dvd_of_pos_of_lt (Nat.succ_pos n) hn
    ((CharP.cast_eq_zero_iff E 2130706433 _).mp he)

theorem sample_base (ρ : K →+* k) (hd : NaturalDeriv k δ) :
    PhysicalBase k δ ((lifted E).comp ρ) 2130706433 :=
  ⟨⟨ρ,rfl⟩,hd,sample_char,by decide,le_rfl⟩

theorem sample_data (ρ : K →+* k) (hd : NaturalDeriv k δ) (fam : Family) :
    JetData fam ((lifted E).comp ρ) (ν Polynomial.X) δ (fieldJet E ρ fam)
      fam.labels 3 2130706433 :=
  ⟨fun c => hd.constant (ρ c),hd.var,sample_char,sample_fresh ρ,Subset.rfl,
    sample_inj ρ fam,fun z _ => sample_init ρ fam z,fun _ _ => point_aligned hd _⟩

end Aster71.Contact
end
end

end
end UnitBentcrop6_15

section UnitArc034
-- ArcCounting
section
set_option autoImplicit false
set_option linter.unusedSectionVars false

/- AsterScaleBridge71 -/
section
/-! The only input for the two generic interpolation spaces is the numerical surplus in each box. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

open ProximityPrize.Benchmark Koala73.Protocol
variable {fam : Family} {ρ : K →+* k} {z : K}

structure TwoSurpluses : Prop where
  one : ∀ {K₀ I : Type} [Field K₀] [Fintype I] (pin msg : I → K₀),
    Fintype.card I = 262144 →
      15403838474448089580 ≤ finrank K₀ (vault pin msg 5684 7619 3284 3284 132078 (5684*178344))
  two : 3*columns 144500 22367 22367 132078 (107530*178344) +
      3*columns 140415 17885 17885 132078 (107530*178344) +
      3*columns 135677 12414 12414 132078 (107530*178344) +
        262144*cost 144500 63000 63000 107530 + 41004638838293609302647400 ≤
    columns 144500 63000 63000 132078 (107530*178344) +
        3*columns 140415 22367 22367 132078 (107530*178344) +
      3*columns 135677 17885 17885 132078 (107530*178344) +
      3*columns 129667 12414 12414 132078 (107530*178344) +
        262144*28345171074405416078

theorem step_scalar {r a b n : ℕ} {s : ℚ} (he : 46266*s≤(r:ℚ))
    (hh : a+r ≤ b) (ht : b ≤ a+46266*n) : s ≤ (n:ℚ) := by
  apply le_of_mul_le_mul_left _ (by decide : (0:ℚ)<46266)
  apply he.trans
  have hx : r ≤ 46266*n := Nat.le_of_add_le_add_left (hh.trans ht)
  exact_mod_cast hx

variable [CharP k 2130706433] [CharP E 2130706433] [Infinite E]

theorem long_bill (ρ : K →+* k) (fam : Family)
    (hdeg : ∀ {z}, z ∈ fam.labels → (fam.g z).natDegree ≤ 132078) :
    columns 144500 63000 63000 132078 (107530*178344) +
        3*columns 140415 22367 22367 132078 (107530*178344) +
      3*columns 135677 17885 17885 132078 (107530*178344) +
      3*columns 129667 12414 12414 132078 (107530*178344) +
        262144*28345171074405416078 ≤
      3*columns 144500 22367 22367 132078 (107530*178344) +
      3*columns 140415 17885 17885 132078 (107530*178344) +
      3*columns 135677 12414 12414 132078 (107530*178344) +
        262144*cost 144500 63000 63000 107530 +
        46266*∑ j ∈ range 144500,finrank E (tier E ρ fam 107530 144500 63000 j) := by
  have h := UpperCut.corner_bound (grid ρ) (word ρ fam) 132078 (107530*178344)
  rw [IRSProfile.card_index] at h
  refine h.trans (Nat.add_le_add_left ?_ _)
  apply tally (fun n => finrank k (vault (grid ρ) (word ρ fam) 107530 144500 63000 63000 132078 n))
    (fun j => finrank E (tier E ρ fam 107530 144500 63000 j)) (107530*178344) 46266 144500
  · rw [vault_zero,finrank_bot]
  · exact fun j i hi => strata_step hi
  obtain ⟨z,hz,_⟩ := fam.pair
  rw [(tier_stage ρ fam hdeg 107530 144500 63000 144500).small (Nat.lt_succ_self _) ⟨z,hz⟩,finrank_bot]

def long_supply (h : TwoSurpluses) (ρ : K →+* k) (fam : Family)
    (hdeg : ∀ {z}, z ∈ fam.labels → (fam.g z).natDegree ≤ 132078) :
    Supply fam.labels (fieldJet E ρ fam) 144500 63000 144500 (fun _ _ => True) longSum where
  spaces := tier E ρ fam 107530 144500 63000
  proper := fun j _ => tier_stage ρ fam hdeg 107530 144500 63000 j
  rows := fun _ _ _ _ => Submodule.subset_span trivial
  lower := step_scalar (by unfold longSum;norm_num) h.two (long_bill ρ fam hdeg)

def short_supply (h : TwoSurpluses) (ρ : K →+* k) (fam : Family)
    (hdeg : ∀ {z}, z ∈ fam.labels → (fam.g z).natDegree ≤ 132078) :
    Supply fam.labels (fieldJet E ρ fam) 7619 3284 7619
      (brief k fam.labels (fieldJet E ρ fam) 7619) shortSum where
  spaces := tier E ρ fam 5684 7619 3284
  proper := fun j _ => tier_stage ρ fam hdeg 5684 7619 3284 j
  rows := fun j _ => tier_short ρ fam hdeg j
  lower := by
    have hr := (h.one (grid ρ) (word ρ fam) IRSProfile.card_index).trans
      (tier_bill (E:=E) ρ fam hdeg 5684 7619 3284)
    apply le_of_mul_le_mul_left _ (by decide : (0:ℚ)<46266)
    unfold shortSum
    rw [mul_div_cancel₀ _ (by decide : (46266:ℚ) ≠ 0)]
    exact_mod_cast hr

theorem realized (h : TwoSurpluses) (ρ : K →+* k) (fam : Family)
    (hdeg : ∀ {z}, z ∈ fam.labels → (fam.g z).natDegree ≤ 132078) :
    Nonempty (Concrete k fam (fieldJet E ρ fam)) := by
  obtain ⟨δ,hd⟩ := natural_exists k E
  obtain ⟨B⟩ := fam.basis
  obtain ⟨rate,hr⟩ := Rate.valid B.range
  exact ⟨⟨⟨B,rate,hr,(lifted E).comp ρ,ν Polynomial.X,δ,sample_data ρ hd fam,
    long_supply h ρ fam hdeg⟩,rfl,sample_base ρ hd,short_supply h ρ fam hdeg⟩⟩

end Aster71.Contact
end
end

end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false

/- AsterLineCut71 -/
section
/-! Trim the unbounded formula along the degree axis. The first correction is a triangle. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Census
open Finset Filter MvPolynomial Koala73.Geometry Koala73.Geometry.Halyard71
open scoped Classical

local notation "Coord" => Fin 4
variable {B : Box Coord} {a b c d e i j k m n p q r s t u v w : ℕ}

def wedge (x : ℤ) : ℚ :=
  if 0 ≤ x then (x:ℚ)*(x+1)/2 else 0

theorem line_cut (a b : ℕ) :
    (line a b : ℚ) = ((b:ℚ)+1)*(a+1-(b:ℚ)/2)+wedge (b-a-1) := by
  by_cases h : b ≤ a
  · rw [line_eq h,wedge,ite_eq_right (by omega),add_zero]
  have h₀ : line a b = line a a := by
    unfold line
    symm
    apply sum_subset (range_mono (by omega))
    intro i hi hn
    rw [mem_range] at hi hn
    omega
  rw [h₀,line_eq le_rfl,wedge,ite_eq_left (by omega)]
  push_cast
  ring

theorem slice_zero (b : ℕ) : slice 0 b = 1 := by
  unfold slice
  rw [sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
  · rw [sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
    intros;omega
  intro i _ hn
  exact sum_eq_zero fun j _ => by omega

theorem raw_zero (b : ℕ) : raw 1 3 0 b = 1 := by
  unfold raw
  rw [sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
  · simpa only [slice,mul_zero,Nat.sub_zero,zero_add] using slice_zero b
  intro i _ hn
  exact sum_eq_zero fun j _ => sum_eq_zero fun k _ => by omega

def firstCut (x : ℤ) : ℤ :=
  if 0 ≤ x then 18*x*(x+2)^2*(x+4)+54*(x%2) else 0

def secondCut (x : ℤ) : ℤ :=
  if 0 ≤ x then 9*x*(x-2)*(x+2)^2+27*(x%2)*(1+2*x) else 0

def stair (x : ℤ) : ℤ := if 0 ≤ x then 144*x*(x+1)*(x+2) else 0

theorem stair_diff (x : ℤ) :
    (stair x : ℚ) - stair (x-1) = 864*wedge x := by
  rcases lt_trichotomy x 0 with h|rfl|h
  · simp [stair,wedge,h.not_ge,show ¬1 ≤ x by omega]
  · norm_num [stair,wedge]
  simp only [stair,wedge,ite_eq_left h.le,ite_eq_left (show 0 ≤ x-1 by omega)]
  push_cast
  ring

theorem first_diff (x : ℤ) : firstCut x - firstCut (x-2) = stair x := by
  by_cases h : x < 0
  · simp [firstCut,stair,h.not_ge,show ¬2 ≤ x by omega]
  by_cases h' : x < 2
  · interval_cases x <;> decide
  simp only [firstCut,stair,ite_eq_left (show 0 ≤ x by omega),ite_eq_left (show 0 ≤ x-2 by omega),
    show (x-2)%2=x%2 by omega]
  ring

end Aster71.Census
end
end

/- AsterSliceCut71 -/
section
/-! Two periodic corrections give the exact truncated count for a slice. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Census
open Finset Filter MvPolynomial Koala73.Geometry Koala73.Geometry.Halyard71
open scoped Classical

local notation "Coord" => Fin 4
variable {B : Box Coord} {a b c d e i j k m n p q r s t u v w : ℕ}

def rail (x : ℤ) := secondCut x - secondCut (x-1)

theorem start_slice (b : ℕ) :
    1 = tri 0 b (b%2:ℕ) + ((stair (b-1):ℚ)-rail (b-2))/864 := by
  by_cases h : b < 3
  · interval_cases b <;> norm_num [tri,stair,rail,secondCut]
  have he : ((b:ℤ)-2)%2 = ↑(b%2:ℕ) := by omega
  have he' : ((b:ℤ)-2-1)%2 = 1-↑(b%2:ℕ) := by omega
  simp only [tri,stair,rail,secondCut,ite_eq_left (show 0 ≤ (b:ℤ)-1 by omega),
    ite_eq_left (show 0 ≤ (b:ℤ)-2 by omega),ite_eq_left (show 0 ≤ (b:ℤ)-2-1 by omega),he,he']
  generalize hq : b%2=r
  push_cast
  ring

theorem slice_cut (a b : ℕ) :
    (slice a b:ℚ) = tri a b (b%2:ℕ) +
      ((stair (b-a-1):ℚ)-rail (b-2*(a+1)))/864 := by
  induction a generalizing b with
  | zero =>
    rw [slice_zero,Nat.cast_one,Nat.cast_zero]
    simpa only [Nat.cast_zero,sub_zero,zero_add,mul_one] using start_slice b
  | succ a ih =>
    by_cases hb : b < 2
    · rw [slice_eq (by omega),stair,ite_eq_right (by omega),rail,secondCut,
        ite_eq_right (by omega),secondCut,ite_eq_right (by omega)]
      norm_num
    obtain ⟨b,rfl⟩ : ∃ t,b=t+2 := ⟨b-2,by omega⟩
    rw [slice_step,Nat.cast_add,line_cut,ih,Nat.add_mod_right]
    rw [show ((b+2:ℕ):ℤ)-(a+1:ℕ)-1=(b:ℤ)-a by omega,
      show ((b+2:ℕ):ℤ)-2*((a+1:ℕ)+1)=(b:ℤ)-2*(a+1) by omega]
    unfold tri
    push_cast
    linear_combination -(1/864)*stair_diff ((b:ℤ)-a)

end Aster71.Census
end
end

/- AsterCutBase71 -/
section
/-! The degree-zero boundary of the two-cap formula. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Census
open Finset Filter MvPolynomial Koala73.Geometry Koala73.Geometry.Halyard71
open scoped Classical

local notation "Coord" => Fin 4
variable {B : Box Coord} {a b c d e i j k m n p q r s t u v w : ℕ}

def coefD : ℕ → ℤ
  | 0 => 0 | 1 => -22 | 2 => 64 | 3 => -54 | 4 => 32 | _ => 10

def thirdCut (x : ℤ) : ℤ :=
  if 0 ≤ x then 2*x^4-8*x^3-12*x^2+(72-32*(x%3))*x+coefD (x%6).toNat else 0

def extra (a b : ℤ) :=
  firstCut (b-(a+1)) - secondCut (b-2*(a+1)) + thirdCut (b-3*(a+1))

theorem start_raw (b : ℕ) :
    1 = portion 0 b (b%6) + (extra 0 b:ℚ)/864 := by
  by_cases h : b < 3
  · interval_cases b <;> norm_num [portion,quartic,coefA,coefB,coefC,
      extra,firstCut,secondCut,thirdCut,coefD]
  have he : ((b:ℤ)-1)%2 = ↑((b%6+1)%2:ℕ) := by omega
  have hf : ((b:ℤ)-2)%2 = ↑((b%6)%2:ℕ) := by omega
  have hg : ((b:ℤ)-3)%3 = ↑((b%6)%3:ℕ) := by omega
  have hh : (((b:ℤ)-3)%6).toNat = (b%6+3)%6 := by omega
  simp only [extra,zero_add,mul_one,firstCut,secondCut,thirdCut,
    ite_eq_left (show 0 ≤ (b:ℤ)-1 by omega),ite_eq_left (show 0 ≤ (b:ℤ)-2 by omega),
    ite_eq_left (show 0 ≤ (b:ℤ)-3 by omega),he,hf,hg,hh]
  have hb : b%6 < 6 := by omega
  generalize b%6=r at hb ⊢
  interval_cases r <;> norm_num [portion,quartic,coefA,coefB,coefC,coefD] <;> ring

theorem extra_diff (a b : ℤ) :
    extra (a+1) (b+3) - extra a b = stair (b-a+1) - rail (b-2*a-1) := by
  unfold extra rail
  rw [←first_diff,show b+3-(a+1+1)=b-a+1 by ring,
    show b-(a+1)=b-a+1-2 by ring,show b+3-2*(a+1+1)=b-2*a-1 by ring,
    show b-2*(a+1)=b-2*a-1-1 by ring,show b+3-3*(a+1+1)=b-3*(a+1) by ring]
  ring

end Aster71.Census
end
end

/- AsterCutCount71 -/
section
/-! Exact count with arbitrary independent caps, including the thin transverse region. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Census
open Finset Filter MvPolynomial Koala73.Geometry Koala73.Geometry.Halyard71
open scoped Classical

local notation "Coord" => Fin 4
variable {B : Box Coord} {a b c d e i j k m n p q r s t u v w : ℕ}

theorem raw_cut (a b : ℕ) :
    (raw 1 3 a b:ℚ) = portion a b (b%6) + (extra a b:ℚ)/864 := by
  induction a generalizing b with
  | zero =>
    rw [raw_zero,Nat.cast_one,Nat.cast_zero,Nat.cast_zero]
    exact start_raw b
  | succ a ih =>
    by_cases hb : b ≤ a+1
    · rw [raw_eq hb,extra,firstCut,ite_eq_right (by omega),secondCut,
        ite_eq_right (by omega),thirdCut,ite_eq_right (by omega)]
      norm_num
    by_cases hb' : b < 3
    · obtain rfl : a=0 := by omega
      obtain rfl : b=2 := by omega
      rw [show raw 1 3 (0+1) 2 = 4 by decide]
      norm_num [portion,quartic,coefA,coefB,coefC,extra,firstCut,secondCut,thirdCut]
    obtain ⟨b,rfl⟩ : ∃ t,b=t+3 := ⟨b-3,by omega⟩
    rw [raw_step (by decide),Nat.cast_add,slice_cut,ih,show (b+3)%6=(b%6+3)%6 by omega,
      show (b+3)%2=(b%6+3)%2 by omega]
    rw [show ((b+3:ℕ):ℤ)-(a+1:ℕ)-1=(b:ℤ)-a+1 by omega,
      show ((b+3:ℕ):ℤ)-2*((a+1:ℕ)+1)=(b:ℤ)-2*a-1 by omega]
    have he := congrArg (Int.cast (R := ℚ)) (extra_diff (a:ℤ) b)
    simp only [Int.cast_sub] at he
    simp only [Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]
    rw [portion_step _ _ _ (by omega)]
    linarith only [he]

end Aster71.Census
end
end

end
end UnitArc034

section UnitArc031
section
set_option autoImplicit false
set_option linter.unusedSectionVars false

/- AsterNewton71 -/
section
/-! Sum any sequence with vanishing fifth differences from just five samples. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Census
open Finset Filter MvPolynomial Koala73.Geometry Koala73.Geometry.Halyard71
open scoped Classical

local notation "Coord" => Fin 4
variable {B : Box Coord} {a b c d e i j k m n p q r s t u v w : ℕ}

def Fourth (n : ℕ) (f : ℕ → ℤ) :=
  ∀ i : ℕ, i+5 < n → f (i+5)+10*f (i+3)+5*f (i+1) =
      f i + 5*f (i+4)+10*f (i+2)

def interp (a b c d e p q r s t : ℤ) : ℤ :=
  a*p + b*(q-p) + c*(r-2*q+p) + d*(s-3*r+3*q-p) + e*(t-4*s+6*r-4*q+p)

def mid (n : ℕ) (f : ℕ → ℤ) :=
  interp n (n.choose 2) (n.choose 3) (n.choose 4) (n.choose 5) (f 0) (f 1) (f 2) (f 3) (f 4)

theorem mid_succ {f : ℕ → ℤ} (h : Fourth (n+1) f) :
    mid (n+1) f = mid n (fun i => f (i+1))+f 0 := by
  have he : (n.choose 5:ℤ) * (f 5+10*f 3+5*f 1-(f 0+5*f 4+10*f 2)) = 0 := by
    by_cases hn : 5 ≤ n
    · rw [h 0 (by omega),sub_self,mul_zero]
    rw [Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero,zero_mul]
  unfold mid interp
  simp only [show ∀ i, (n+1).choose (i+1) = n.choose i + n.choose (i+1) from
    fun i => Nat.choose_succ_succ' n i, Nat.choose_one_right]
  push_cast
  linear_combination -he

theorem mid_eq {f : ℕ → ℤ} (h : Fourth n f) :
    mid n f = ∑ i ∈ range n,f i := by
  induction n generalizing f with
  | zero => simp [mid,interp]
  | succ n ih =>
    rw [mid_succ h,sum_range_succ',ih]
    intro i hi
    simpa only [Nat.add_right_comm _ 1] using h (i+1) (by omega)

end Aster71.Census
end
end

/- AsterSeries71 -/
section
/-! An integer-pair evaluator for sums over polynomial progressions. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Census
open Finset Filter MvPolynomial Koala73.Geometry Koala73.Geometry.Halyard71
open scoped Classical

local notation "Coord" => Fin 4
variable {B : Box Coord} {a b c d e i j k m n p q r s t u v w : ℕ}

abbrev PairN := ℕ × ℕ
def amt (x : PairN) : ℤ := (x.1:ℤ)-x.2
def flipN (x : PairN) : PairN := (x.2,x.1)
def plusN (x y : PairN) : PairN := (x.1+y.1,x.2+y.2)
def timesN (x y : PairN) : PairN := (x.1*y.1+x.2*y.2,x.1*y.2+x.2*y.1)
def totalN (f : ℕ → PairN) : ℕ → PairN
  | 0 => (0,0)
  | n+1 => plusN (totalN f n) (f n)

theorem amt_flip (x : PairN) : amt (flipN x) = -amt x := by
  unfold amt flipN;dsimp only;ring

theorem amt_plus (x y : PairN) : amt (plusN x y) = amt x+amt y := by
  unfold amt plusN;dsimp only;push_cast;ring

theorem amt_times (x y : PairN) : amt (timesN x y) = amt x*amt y := by
  unfold amt timesN;dsimp only;push_cast;ring

theorem amt_total (f : ℕ → PairN) (n : ℕ) :
    amt (totalN f n) = ∑ i ∈ range n,amt (f i) := by
  induction n with
  | zero => simp [totalN,amt]
  | succ n ih => rw [totalN,amt_plus,ih,sum_range_succ]

def bin (n k : ℕ) := n.descFactorial k / k.factorial

def series (n : ℕ) (f : ℕ → PairN) : PairN :=
  if n=0 then (0,0) else
  let b := bin n 2
  let c := bin n 3
  let d := bin n 4
  let e := bin n 5
  plusN (timesN (n+c+e,b+d) (f 0))
    (plusN (timesN (b+3*d,2*c+4*e) (f 1))
      (plusN (timesN (c+6*e,3*d) (f 2))
        (plusN (timesN (d,4*e) (f 3)) (timesN (e,0) (f 4)))))

theorem amt_series {f : ℕ → PairN} (h : Fourth n (fun i => amt (f i))) :
    amt (series n f) = ∑ i ∈ range n,amt (f i) := by
  by_cases hn : n=0
  · subst n;simp [series,amt]
  rw [series,ite_eq_right hn,←mid_eq h]
  simp only [amt_plus,amt_times,bin,←Nat.choose_eq_descFactorial_div_factorial,mid,interp]
  unfold amt
  push_cast
  ring

end Aster71.Census
end
end

/- AsterLane71 -/
section
/-! Split an arbitrary finite interval by periods, then use the five-sample formula in each residue. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Census
open Finset Filter MvPolynomial Koala73.Geometry Koala73.Geometry.Halyard71
open scoped Classical

local notation "Coord" => Fin 4
variable {B : Box Coord} {a b c d e i j k m n p q r s t u v w : ℕ}

def lane (n m r : ℕ) := (n+m-1-r)/m

theorem lane_lt (hm : 0 < m) : j < lane n m r ↔ r+m*j < n := by
  change j+1 ≤ (n+m-1-r)/m ↔ _
  rw [Nat.le_div_iff_mul_le hm,Nat.add_mul,one_mul,mul_comm j m]
  omega

theorem by_lane {M : Type} [AddCommMonoid M] (hm : 0 < m) (f : ℕ → M) (n : ℕ) :
    ∑ r ∈ range m,∑ j ∈ range (lane n m r),f (r+m*j) = ∑ i ∈ range n, f i := by
  rw [sum_sigma']
  refine sum_bij' (fun x _ => x.1 + m*x.2) (fun i _ => ⟨i%m,i/m⟩) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    exact mem_range.mpr ((lane_lt hm).mp (mem_range.mp (mem_sigma.mp hx).2))
  · intro i hi
    exact mem_sigma.mpr ⟨mem_range.mpr (Nat.mod_lt i hm),mem_range.mpr
      ((lane_lt hm).mpr (by rw [Nat.mod_add_div];exact mem_range.mp hi))⟩
  · rintro ⟨r,j⟩ hx
    have hr : r < m := mem_range.mp (mem_sigma.mp hx).1
    dsimp only
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hr,Nat.add_mul_div_left _ _ hm,
      Nat.div_eq_of_lt hr,zero_add]
  · exact fun i _ => Nat.mod_add_div i m
  exact fun _ _ => rfl

def grouped (n m : ℕ) (f : ℕ → PairN) :=
  if n=0 then (0,0) else
    totalN (fun r => series (lane n m r) (fun i => f (r+m*i))) m

theorem amt_grouped {f : ℕ → PairN} (hm : 0 < m)
    (h : ∀ r : ℕ, r < m → Fourth (lane n m r) (fun i => amt (f (r+m*i)))) :
    amt (grouped n m f) = ∑ i ∈ range n,amt (f i) := by
  by_cases hn : n=0
  · subst n;simp [grouped,amt]
  rw [grouped,ite_eq_right hn,amt_total,←by_lane hm (fun i => amt (f i)) n]
  exact sum_congr rfl fun r hr => amt_series (h r (mem_range.mp hr))

end Aster71.Census
end
end

/- AsterCutPair71 -/
section
/-! Integral evaluator for the three truncation terms. Every expression is a difference of naturals. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Census
open Finset Filter MvPolynomial Koala73.Geometry Koala73.Geometry.Halyard71
open scoped Classical

local notation "Coord" => Fin 4
variable {B : Box Coord} {a b c d e i j k m n p q r s t u v w : ℕ}

def coefPlus : ℕ → ℕ
  | 0 => 54 | 1 => 32 | 2 => 118 | 3 => 0 | 4 => 86 | _ => 64

theorem plus_eq (r : ℕ) : (coefPlus r:ℤ)-54 = coefD r := by
  by_cases hr : r < 5
  · interval_cases r <;> decide
  obtain ⟨r,rfl⟩ : ∃ i,r=i+5 := ⟨r-5,by omega⟩
  rfl

def adjOne (x : ℕ) : PairN :=
  (18*x*(x+2)^2*(x+4)+54*(x%2),0)

def adjTwo (x : ℕ) : PairN :=
  (9*x^2*(x+2)^2+27*(x%2)*(1+2*x),18*x*(x+2)^2)

def adjThree (x : ℕ) : PairN :=
  (2*x^4+72*x+coefPlus (x%6),8*x^3+12*x^2+32*(x%3)*x+54)

theorem amt_one (x : ℕ) :
    amt (adjOne x) = 18*(x:ℤ)*(x+2)^2*(x+4)+54*(x%2:ℕ) := by
  simp only [adjOne,amt];push_cast;ring

theorem amt_two (x : ℕ) :
    amt (adjTwo x) = 9*(x:ℤ)*(x-2)*(x+2)^2+27*(x%2:ℕ)*(1+2*x) := by
  simp only [adjTwo,amt];push_cast;ring

theorem amt_three (x : ℕ) :
    amt (adjThree x) = 2*(x:ℤ)^4-8*x^3-12*x^2+(72-32*(x%3:ℕ))*x+coefD (x%6) := by
  simp only [adjThree,amt,←plus_eq];push_cast;ring

def adjust (f : ℕ → PairN) (x y : ℕ) : PairN :=
  if y ≤ x then f (x-y) else (0,0)

theorem adjust_eq {F : ℤ → ℤ} {f : ℕ → PairN} (ht : ∀ x : ℕ,amt (f x) = F x)
    (hn : ∀ x : ℤ, x < 0 → F x = 0) (x y : ℕ) :
    amt (adjust f x y) = F ((x:ℤ)-y) := by
  unfold adjust
  split
  · rw [ht,Nat.cast_sub (by assumption)]
  rw [hn _ (by omega)]
  rfl

theorem adj_one : ∀ x : ℕ,amt (adjOne x) = firstCut x := by
  intro x
  rw [amt_one,firstCut,ite_eq_left (by omega)]
  push_cast
  rfl

theorem adj_two : ∀ x : ℕ,amt (adjTwo x) = secondCut x := by
  intro x
  rw [amt_two,secondCut,ite_eq_left (by omega)]
  push_cast
  rfl

theorem adj_three : ∀ x : ℕ,amt (adjThree x) = thirdCut x := by
  intro x
  rw [amt_three,thirdCut,ite_eq_left (by omega)]
  push_cast
  rw [show ((x:ℤ)%6).toNat = x%6 by omega]

end Aster71.Census
end
end

/- AsterRubric71 -/
section
/-! The full integer two-cap count as the sum of four signed contributions. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Census
open Finset Filter MvPolynomial Koala73.Geometry Koala73.Geometry.Halyard71
open scoped Classical

local notation "Coord" => Fin 4
variable {B : Box Coord} {a b c d e i j k m n p q r s t u v w : ℕ}

def gradeA : ℕ → ℕ
  | 0 => 864 | 1 => 660 | 2 => 672 | 3 => 756 | 4 => 768 | _ => 564

def gradeB : ℕ → ℕ
  | 0 => 360 | 1 => 446 | 2 => 424 | 3 => 414 | 4 => 392 | _ => 478

def gradeC : ℕ → ℕ
  | 0 => 864 | 1 => 655 | 2 => 608 | 3 => 783 | 4 => 736 | _ => 527

def sourceN (a b : ℕ) : PairN :=
  let r := b%6
  (a*(24*b^3+252*b^2+792*b+gradeA r)+b*gradeB r+gradeC r,11*b^4+94*b^3+132*b^2)

def rubric (a b : ℕ) : PairN :=
  plusN (plusN (sourceN a b) (adjust adjOne b (a+1)))
    (plusN (flipN (adjust adjTwo b (2*(a+1)))) (adjust adjThree b (3*(a+1))))

theorem amt_source (a b : ℕ) :
    amt (sourceN a b) =
      a*(24*(b:ℤ)^3+252*b^2+792*b+gradeA (b%6)) + b*gradeB (b%6)+gradeC (b%6)
      -(11*b^4+94*b^3+132*b^2) := by
  simp only [amt,sourceN]
  push_cast
  ring

theorem grade_eq (hr : r < 6) :
    (gradeA r:ℚ) = coefA r ∧ (gradeB r:ℚ) = coefB r ∧ (gradeC r:ℚ) = coefC r := by
  interval_cases r <;> norm_num [gradeA,gradeB,gradeC,coefA,coefB,coefC]

theorem source_eq (a b : ℕ) :
    (amt (sourceN a b):ℚ) = 864*portion a b (b%6) := by
  obtain ⟨ha,hb,hc⟩ := grade_eq (show b%6 < 6 by omega)
  rw [amt_source]
  unfold portion quartic
  push_cast
  rw [ha,hb,hc]
  ring

theorem amt_rubric (a b : ℕ) : amt (rubric a b) = 864*raw 1 3 a b := by
  simp only [rubric,amt_plus,amt_flip,
    adjust_eq adj_one (fun x hx => by rw [firstCut,ite_eq_right hx.not_ge]),
    adjust_eq adj_two (fun x hx => by rw [secondCut,ite_eq_right hx.not_ge]),
    adjust_eq adj_three (fun x hx => by rw [thirdCut,ite_eq_right hx.not_ge])]
  apply Int.cast_injective (α := ℚ)
  push_cast
  rw [source_eq,raw_cut,extra]
  push_cast
  ring

end Aster71.Census
end
end

/- AsterFourth71 -/
section
/-! Fourth differences on affine sequences. Residues remain fixed along each lane. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Census
open Finset Filter MvPolynomial Koala73.Geometry Koala73.Geometry.Halyard71
open scoped Classical

local notation "Coord" => Fin 4
variable {B : Box Coord} {a b c d e i j k m n p q r s t u v w : ℕ}

theorem Fourth.transfer {f g : ℕ → ℤ} (h : Fourth n g)
    (he : ∀ i : ℕ,i<n → f i = g i) : Fourth n f := by
  intro i hi
  rw [he _ hi,he (i+3) (by omega),he (i+1) (by omega),he i (by omega),
    he (i+4) (by omega),he (i+2) (by omega)]
  exact h i hi

theorem lane_mod {x : ℕ} {z t : ℤ} (hx : (x:ℤ) = z + m*t) :
    x%m = (z%m).toNat := by
  rw [←Int.toNat_natCast (x%m)]
  simp only [Int.natCast_emod,hx,Int.add_mul_emod_self_left]

def Regular (m : ℕ) (f : ℕ → PairN) :=
  ∀ {n : ℕ} {x : ℕ → ℕ} (z t : ℤ),
    (∀ i : ℕ,i<n → (x i:ℤ) = z+m*(i*t)) → Fourth n (fun i => amt (f (x i)))

theorem reg_one : Regular 2 adjOne := by
  intro n x z t hx
  let r := (z%2).toNat
  apply Fourth.transfer (g := fun i =>
    let y : ℤ := z+2*(i*t)
    18*y*(y+2)^2*(y+4)+54*r)
  · intro i _
    dsimp only
    push_cast
    ring
  intro i hi
  dsimp only
  rw [amt_one,lane_mod (m:=2) (hx i hi),hx i hi]
  rfl

theorem reg_two : Regular 2 adjTwo := by
  intro n x z t hx
  let r := (z%2).toNat
  apply Fourth.transfer (g := fun i =>
    let y : ℤ := z+2*(i*t)
    9*y*(y-2)*(y+2)^2+27*r*(1+2*y))
  · intro i _
    dsimp only
    push_cast
    ring
  intro i hi
  dsimp only
  rw [amt_two,lane_mod (m:=2) (hx i hi),hx i hi]
  rfl

theorem reg_three : Regular 6 adjThree := by
  intro n x z t hx
  let r := (z%6).toNat
  let s := (z%3).toNat
  apply Fourth.transfer (g := fun i =>
    let y : ℤ := z+6*(i*t)
    2*y^4-8*y^3-12*y^2+(72-32*s)*y+coefD r)
  · intro i _
    dsimp only
    push_cast
    ring
  intro i hi
  dsimp only
  have he : (x i:ℤ) = z+(↑(3:ℕ):ℤ)*(2*(i*t)) := by rw [hx i hi];push_cast;ring
  rw [amt_three,lane_mod (m:=6) (hx i hi),lane_mod (m:=3) he,hx i hi]
  rfl

end Aster71.Census
end
end

/- AsterSourceSum71 -/
section
/-! Sum the main term, which is affine in the first cap and quartic in both caps. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Census
open Finset Filter MvPolynomial Koala73.Geometry Koala73.Geometry.Halyard71
open scoped Classical

local notation "Coord" => Fin 4
variable {B : Box Coord} {a b c d e i j k m n p q r s t u v w : ℕ}

theorem reg_source {x y : ℕ → ℕ} (a b z t : ℤ)
    (hx : ∀ i : ℕ,i<n → (x i:ℤ) = a+i*b)
    (hy : ∀ i : ℕ,i<n → (y i:ℤ) = z+(↑(6:ℕ):ℤ)*(i*t)) :
    Fourth n (fun i => amt (sourceN (x i) (y i))) := by
  let r := (z%6).toNat
  apply Fourth.transfer (g := fun i =>
    let w : ℤ := z+6*(i*t)
    (a+i*b)*(24*w^3+252*w^2+792*w+gradeA r)+w*gradeB r+gradeC r
      -(11*w^4+94*w^3+132*w^2))
  · intro i _
    dsimp only
    push_cast
    ring
  intro i hi
  dsimp only
  rw [amt_source,lane_mod (m:=6) (hy i hi)]
  push_cast
  rw [hx i hi,hy i hi]
  rfl

theorem grouped_source {x y : ℕ → ℕ} (a b z t : ℤ)
    (hx : ∀ i : ℕ,i<n → (x i:ℤ) = a+i*b)
    (hy : ∀ i : ℕ,i<n → (y i:ℤ) = z+i*t) :
    amt (grouped n 6 (fun i => sourceN (x i) (y i))) =
      ∑ i ∈ range n,amt (sourceN (x i) (y i)) := by
  apply amt_grouped (by decide)
  intro r _
  apply reg_source (a+r*b) (6*b) (z+r*t) t
  · intro i hi
    rw [hx _ ((lane_lt (by decide)).mp hi)];push_cast;ring
  intro i hi
  rw [hy _ ((lane_lt (by decide)).mp hi)];push_cast;ring

theorem Regular.group {f : ℕ → PairN} {x : ℕ → ℕ} (h : Regular m f) (hm : 0 < m)
    (z t : ℤ) (hx : ∀ i : ℕ,i<n → (x i:ℤ)=z+i*t) :
    amt (grouped n m (fun i => f (x i))) = ∑ i ∈ range n,amt (f (x i)) := by
  apply amt_grouped hm
  intro r _
  apply h (z+r*t) t
  intro i hi
  rw [hx _ ((lane_lt hm).mp hi)];push_cast;ring

end Aster71.Census
end
end

/- AsterWindowBounds71 -/
section
/-! Exact clipping of a progression to the nonnegative part of an affine function. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Census
open Finset Filter MvPolynomial Koala73.Geometry Koala73.Geometry.Halyard71
open scoped Classical

local notation "Coord" => Fin 4
variable {B : Box Coord} {a b c d e i j k m n p q r s t u v w : ℕ}

def enter (a b p q : ℕ) :=
  if q < p then (b-a+(p-q)-1)/(p-q) else 0

def leave (a b p q n : ℕ) :=
  if p < q then min n ((a+(q-p)-b)/(q-p))
    else if p=q ∧ a<b then 0 else n

theorem clip (a b p q i n : ℕ) :
    enter a b p q ≤ i ∧ i < leave a b p q n ↔ i < n ∧ b+i*q ≤ a+i*p := by
  unfold enter leave
  rcases lt_trichotomy p q with h|rfl|h
  · rw [ite_eq_right h.not_gt,ite_eq_left h,lt_min_iff,Nat.lt_iff_add_one_le,
      Nat.lt_iff_add_one_le,Nat.le_div_iff_mul_le (show 0<q-p by omega),
      Nat.add_mul,one_mul,Nat.mul_sub]
    have he := Nat.mul_le_mul_left i h.le
    omega
  · split_ifs <;> omega
  rw [ite_eq_left h,ite_eq_right h.not_gt,ite_eq_right (by omega),
    ←not_lt,Nat.lt_iff_add_one_le,Nat.le_div_iff_mul_le (show 0<p-q by omega),
    Nat.add_mul,one_mul,Nat.mul_sub]
  have he := Nat.mul_le_mul_left i h.le
  omega

theorem sum_interval {M : Type} [AddCommMonoid M] {lo hi : ℕ} {g : ℕ → M}
    (hc : ∀ i : ℕ,lo ≤ i → i < hi → i < n)
    (hz : ∀ i : ℕ,i < n → ¬(lo ≤ i ∧ i < hi) → g i = 0) :
    ∑ i ∈ range (hi-lo),g (lo+i) = ∑ j ∈ range n,g j := by
  let s := (range n).filter (fun j => lo ≤ j ∧ j < hi)
  have he : ∑ i ∈ range (hi-lo),g (lo+i) = ∑ j ∈ s,g j := by
    refine sum_bij' (fun x _ => lo+x) (fun y _ => y-lo) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
    · intro x hx
      rw [mem_range] at hx
      exact mem_filter.mpr ⟨mem_range.mpr (hc _ (by omega) (by omega)),by omega⟩
    · intro y hy
      have := (mem_filter.mp hy).2
      rw [mem_range];omega
    · intros;omega
    intro y hy
    have := (mem_filter.mp hy).2
    omega
  rw [he]
  refine sum_subset (filter_subset _ _) fun i hi hn => hz i (mem_range.mp hi) ?_
  exact fun h => hn (mem_filter.mpr ⟨hi,h⟩)

end Aster71.Census
end
end

/- AsterClipSeries71 -/
section
/-! Evaluate one truncation term over a whole progression by restricting to its nonzero interval. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Census
open Finset Filter MvPolynomial Koala73.Geometry Koala73.Geometry.Halyard71
open scoped Classical

local notation "Coord" => Fin 4
variable {B : Box Coord} {a b c d e i j k m n p q r s t u v w : ℕ}

def clipped (f : ℕ → PairN) (m a b p q n : ℕ) : PairN :=
  let lo := enter a b p q
  let hi := leave a b p q n
  grouped (hi-lo) m (fun i => f (a+(lo+i)*p-(b+(lo+i)*q)))

theorem amt_clipped {f : ℕ → PairN} (hf : Regular m f) (hm : 0 < m)
    {x y : ℕ → ℕ} (hxy : ∀ i : ℕ,i < n → x i+(b+i*q)=y i+(a+i*p)) :
    amt (clipped f m a b p q n) = ∑ i ∈ range n,amt (adjust f (x i) (y i)) := by
  let lo := enter a b p q
  let hi := leave a b p q n
  have hc : ∀ i : ℕ,lo ≤ i → i < hi → i < n ∧ b+i*q ≤ a+i*p :=
    fun i h₁ h₂ => (clip a b p q i n).mp ⟨h₁,h₂⟩
  have hz : ∀ i : ℕ,i<n → ¬(lo ≤ i ∧ i < hi) → amt (adjust f (x i) (y i)) = 0 := by
    intro i hn hi
    rw [clip] at hi
    have := hxy i hn
    rw [adjust,ite_eq_right (by omega)]
    rfl
  rw [←sum_interval (hi:=hi) (lo:=lo) (fun i h₁ h₂ => (hc i h₁ h₂).1) hz]
  unfold clipped
  dsimp only
  rw [hf.group hm (a+(lo:ℤ)*p-(b+(lo:ℤ)*q)) ((p:ℤ)-q)]
  · refine sum_congr rfl fun i hi' => ?_
    rw [mem_range] at hi'
    obtain ⟨hn,he⟩ := hc (lo+i) (by omega) (by omega)
    have hh := hxy (lo+i) hn
    rw [adjust,ite_eq_left (by omega),show x (lo+i)-y (lo+i)=a+(lo+i)*p-(b+(lo+i)*q) by omega]
  intro i hi'
  obtain ⟨_,he⟩ := hc (lo+i) (by omega) (by omega)
  rw [Nat.cast_sub he]
  push_cast
  ring

end Aster71.Census
end
end

/- AsterProgression71 -/
section
/-! Exact sum of the two-cap count along an affine progression of nonnegative caps. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Census
open Finset Filter MvPolynomial Koala73.Geometry Koala73.Geometry.Halyard71
open scoped Classical

local notation "Coord" => Fin 4
variable {B : Box Coord} {a b c d e i j k m n p q r s t u v w : ℕ}

def running (a w b u n : ℕ) : PairN :=
  plusN (plusN (grouped n 6 (fun i => sourceN (a-i*b) (w-i*u)))
    (clipped adjOne 2 w (a+1) b u n))
    (plusN (flipN (clipped adjTwo 2 w (2*(a+1)) (2*b) u n))
      (clipped adjThree 6 w (3*(a+1)) (3*b) u n))

theorem amt_running (ha : ∀ i : ℕ,i<n → i*b ≤ a) (hw : ∀ i : ℕ,i<n → i*u ≤ w) :
    amt (running a w b u n) = ∑ i ∈ range n,amt (rubric (a-i*b) (w-i*u)) := by
  have hs := grouped_source (x:=fun i => a-i*b) (y:=fun i => w-i*u) (n:=n)
    a (-(b:ℤ)) w (-(u:ℤ))
    (fun i hi => by rw [Nat.cast_sub (ha i hi)];push_cast;ring)
    (fun i hi => by rw [Nat.cast_sub (hw i hi)];push_cast;ring)
  have hx : ∀ i : ℕ,i<n → w-i*u+(a+1+i*u) = (a-i*b+1)+(w+i*b) := by
    intro i hi
    have := ha i hi
    have := hw i hi
    omega
  have h₁ := amt_clipped (x:=fun i => w-i*u) (y:=fun i => a-i*b+1)
    (a:=w) (b:=a+1) (p:=b) (q:=u) reg_one (by decide) hx
  have hh (t : ℕ) : ∀ i : ℕ,i<n → w-i*u+(t*(a+1)+i*u) = t*(a-i*b+1)+(w+i*(t*b)) := by
    intro i hi
    have he := Nat.sub_add_cancel (hw i hi)
    have hf := congrArg (fun v => t*v) (Nat.sub_add_cancel (ha i hi))
    linarith only [he,hf]
  have h₂ := amt_clipped (x:=fun i => w-i*u) (y:=fun i => 2*(a-i*b+1))
    (a:=w) (b:=2*(a+1)) (p:=2*b) (q:=u) reg_two (by decide) (hh 2)
  have h₃ := amt_clipped (x:=fun i => w-i*u) (y:=fun i => 3*(a-i*b+1))
    (a:=w) (b:=3*(a+1)) (p:=3*b) (q:=u) reg_three (by decide) (hh 3)
  simp only [running,rubric,amt_plus,amt_flip,hs,h₁,h₂,h₃,sum_add_distrib,sum_neg_distrib]

end Aster71.Census
end
end

/- AsterTailCount71 -/
section
/-! Tail occupancy at a constant rate of decrease in both caps. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
variable {a b u v i j m n l r t z s y w d c : ℕ} {W V : Trial}

def debitI (a w c d : ℕ) : PairN :=
  if c ≤ a ∧ d ≤ w then rubric (a-c) (w-d) else (0,0)

theorem debitI_eq (a w c d : ℕ) : amt (debitI a w c d) = 864*debit a w c d := by
  unfold debitI debit
  split
  · rw [amt_rubric,count_raw (standardS flat_standard) (standardT flat_standard) (by decide)]
  simp [amt]

def tailI (a w b u n : ℕ) :=
  running (a-b) (w-u) b u (min n (min (a/b) (w/u)))

theorem tailI_eq (hb : 0 < b) (hu : 0 < u) (a w n : ℕ) :
    amt (tailI a w b u n) =
      864*∑ i ∈ range n,(debit a w ((i+1)*b) ((i+1)*u):ℤ) := by
  let m := min n (min (a/b) (w/u))
  have hc (i : ℕ) : i < m ↔ i<n ∧ (i+1)*b ≤ a ∧ (i+1)*u ≤ w := by
    unfold m
    rw [lt_min_iff,lt_min_iff,←Nat.le_div_iff_mul_le hb,←Nat.le_div_iff_mul_le hu]
    rfl
  have ha (i : ℕ) (hi : i<m) : i*b ≤ a-b := by
    have := ((hc i).mp hi).2.1
    rw [Nat.add_mul,one_mul] at this
    omega
  have hw (i : ℕ) (hi : i<m) : i*u ≤ w-u := by
    have := ((hc i).mp hi).2.2
    rw [Nat.add_mul,one_mul] at this
    omega
  change amt (running (a-b) (w-u) b u m) = _
  rw [amt_running ha hw,mul_sum]
  refine Eq.trans ?_ (sum_subset (range_mono (show m ≤ n from min_le_left ..)) ?_)
  · refine sum_congr rfl fun i hi => ?_
    obtain ⟨_,hg⟩ := (hc i).mp (mem_range.mp hi)
    rw [←debitI_eq,debitI,ite_eq_left hg,Nat.add_mul,Nat.add_mul,one_mul,one_mul]
    rw [show a-(i*b+b)=a-b-i*b by omega,show w-(i*u+u)=w-u-i*u by omega]
  intro i hi hn
  rw [mem_range] at hi hn
  rw [hc] at hn
  rw [debit,ite_eq_right (by tauto)]
  simp

end Aster71.Tests
end
end

end
end UnitArc031

section UnitSlateord10_9
-- ShortSum
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Contact.ShortCut
open Finset
open scoped Classical
variable {i j m n r s t y : ℕ}

/-- The integral and its upper endpoint differ by at most one initial height. -/
theorem wedge_sum (h : r ≤ 4*n) :
    (r:ℤ)^2 ≤ 8 * ∑ s ∈ range n, ((r-4*s:ℕ):ℤ) ∧
    8 * ∑ s ∈ range n, ((r-4*s:ℕ):ℤ) ≤ (r:ℤ)^2+8*r := by
  induction n generalizing r with
  | zero =>
    have : r=0 := by omega
    simp [this]
  | succ n ih =>
    rw [sum_range_succ']
    have hp (s : ℕ) : r-4*(s+1)=r-4-4*s := by omega
    simp only [hp,mul_zero,tsub_zero]
    obtain ⟨h₁,h₂⟩ := ih (r:=r-4) (by omega)
    by_cases hr : 4 ≤ r
    · rw [Nat.cast_sub hr] at h₁ h₂
      push_cast at h₁ h₂
      constructor <;> linarith
    have hz : r-4=0 := by omega
    simp only [hz,zero_tsub,Nat.cast_zero,sum_const_zero,zero_add]
    interval_cases r <;> norm_num

def release (r j s : ℕ) := r-j-4*s
def reserve (y r j s : ℕ) := if y ≤ s+j then r-y-4*(s+j-y) else 0

theorem reserve_sum (hy : y ≤ 1200) (hj : j < y) :
    (∑ s ∈ range (1642-j), (reserve y r j s:ℤ)) =
      ∑ s ∈ range ((1642-j)-(y-j)), ((r-y-4*s:ℕ):ℤ) := by
  conv_lhs => rw [show (1642-j)=y-j+((1642-j)-(y-j)) by omega,sum_range_add]
  rw [sum_eq_zero (f:=fun s => (reserve y r j s:ℤ)) (s:=range (y-j)) ?_,zero_add]
  · refine sum_congr rfl fun s hs => ?_
    rw [reserve,ite_eq_left (by omega),show y-j+s+j-y=s by omega]
  intro s hs
  rw [mem_range] at hs
  rw [reserve,ite_eq_right (by omega),Nat.cast_zero]

/-- A lower bound for one row, with parity rounded in opposite directions. -/
def income (y r j : ℤ) := j*(r-j)^2-(j+2)*((r-y)^2+8*(r-y))
theorem row_lower (hy : y ≤ 1200) (hr : 1349 ≤ r) (hr' : r ≤ 2053) (hj : j < y) :
    income y r j ≤ 16 * ∑ _d ∈ range (j/2+1), ∑ s ∈ range (1642-j),
      ((release r j s:ℤ)-(reserve y r j s:ℤ)) := by
  rw [sum_const,card_range,nsmul_eq_mul,sum_sub_distrib,reserve_sum hy hj]
  obtain ⟨h₁,_⟩ := wedge_sum (r:=r-j) (n:=(1642-j)) (by omega)
  obtain ⟨_,h₂⟩ := wedge_sum (r:=r-y) (n:=(1642-j)-(y-j)) (by omega)
  unfold income release
  have hh : (j:ℤ) ≤ 2*((j/2+1:ℕ):ℤ) := by omega
  have hv : 2*((j/2+1:ℕ):ℤ) ≤ (j:ℤ)+2 := by omega
  have h₃ := mul_le_mul_of_nonneg_left h₁ (show (0:ℤ) ≤ 2*((j/2+1:ℕ):ℤ) by omega)
  have h₄ := mul_le_mul_of_nonneg_left h₂ (show (0:ℤ) ≤ 2*((j/2+1:ℕ):ℤ) by omega)
  have h₅ := mul_le_mul_of_nonneg_right hh (sq_nonneg ((r:ℤ)-j))
  have h₆ := mul_le_mul_of_nonneg_right hv
    (show 0 ≤ ((r:ℤ)-y)^2+8*((r:ℤ)-y) by
      have : (0:ℤ) ≤ (r:ℤ)-y := by omega
      positivity)
  rw [Nat.cast_sub (show j ≤ r by omega)] at h₃
  rw [Nat.cast_sub (show y ≤ r by omega)] at h₄
  linarith only [h₃,h₄,h₅,h₆]

/-- Summing the cubic in the pair weight and then the quadratic in height. -/
def prefixIncome (y r l : ℤ) :=
  6*l*(l-1)*r^2-4*r*l*(l-1)*(2*l-1)+3*l^2*(l-1)^2-
    (6*l*(l-1)+24*l)*((r-y)^2+8*(r-y))

theorem row_sum (y r : ℤ) (l : ℕ) :
    12*(∑ j ∈ range l, income y r j) = prefixIncome y r l := by
  induction l with
  | zero => simp [prefixIncome]
  | succ l ih =>
    rw [sum_range_succ,mul_add,ih,Nat.cast_succ]
    unfold prefixIncome income
    ring


def allIncome (y r n : ℤ) : ℤ :=
  let f := fun i => prefixIncome y (r+i) y
  6*n*f 0 + 3*n*(n-1)*(f 1-f 0) + n*(n-1)*(n-2)*(f 2-2*f 1+f 0)

theorem total_sum (r y n : ℕ) :
    72*(∑ i ∈ range n, ∑ j ∈ range y, income y ((r+i:ℕ):ℤ) j) = allIncome y r n := by
  induction n with
  | zero => simp [allIncome]
  | succ i ih =>
    rw [sum_range_succ,mul_add,ih,show (72:ℤ)=6*12 by norm_num,mul_assoc,row_sum]
    unfold allIncome prefixIncome
    push_cast
    ring

def notch (i : ℕ) :=
  if i < 63 then 1200 else
  if i < 136 then 1129 else
  if i < 220 then 1048 else
  if i < 317 then 953 else
  if i < 429 then 843 else
  if i < 557 then 714 else 557

theorem notch_hi (i : ℕ) : notch i ≤ 1200 := by
  unfold notch
  split_ifs <;> decide

theorem notch_mono : Antitone notch := by
  intro i j hij
  unfold notch
  split_ifs <;> omega

def gainRow (i : ℕ) := ∑ j ∈ range (notch i), income (notch i) ((1349+i:ℕ):ℤ) j

theorem add_band (a n y : ℕ) (ok : ∀ i < n, notch (a+i) = y) :
    72*(∑ i ∈ range (a+n), gainRow i) =
      72*(∑ i ∈ range a, gainRow i) + allIncome y (1349+a:ℕ) n := by
  rw [sum_range_add, mul_add, ← total_sum]
  refine congrArg (_ + ·) (congrArg (72 * ·) (sum_congr rfl fun i hi => ?_))
  rw [gainRow,ok i (mem_range.mp hi), ← Nat.add_assoc]

theorem credit : 16*8947782165515 ≤ ∑ i ∈ range 704,gainRow i := by
  have step0 := add_band 0 63 1200 (by intro i h; unfold notch; split_ifs <;> omega)
  have step1 := add_band 63 73 1129 (by intro i h; unfold notch; split_ifs <;> omega)
  have step2 := add_band 136 84 1048 (by intro i h; unfold notch; split_ifs <;> omega)
  have step3 := add_band 220 97 953 (by intro i h; unfold notch; split_ifs <;> omega)
  have step4 := add_band 317 112 843 (by intro i h; unfold notch; split_ifs <;> omega)
  have step5 := add_band 429 128 714 (by intro i h; unfold notch; split_ifs <;> omega)
  have step6 := add_band 557 147 557 (by intro i h; unfold notch; split_ifs <;> omega)
  refine le_of_mul_le_mul_left ?_ (by decide : (0:ℤ)<72)
  rw [show 704 = 557+147 by decide, step6,
      show 557 = 429+128 by decide, step5,
      show 429 = 317+112 by decide, step4,
      show 317 = 220+97 by decide, step3,
      show 220 = 136+84 by decide, step2,
      show 136 = 63+73 by decide, step1,
      show 63 = 0+63 by decide, step0]
  rw [sum_range_zero]
  decide +kernel

theorem total_bound :
    (8947782165515:ℤ) ≤
      ∑ i ∈ range 704, ∑ j ∈ range (notch i), ∑ _d ∈ range (j/2+1), ∑ s ∈ range (1642-j),
        ((release (1349+i) j s:ℤ)-(reserve (notch i) (1349+i) j s:ℤ)) := by
  have hh := credit
  unfold gainRow at hh
  have h := sum_le_sum (s:=range 704) (fun i hi =>
    sum_le_sum (s:=range (notch i)) (fun j hj => row_lower (r:=1349+i) (notch_hi i)
      (by omega) (by rw [mem_range] at hi;omega) (mem_range.mp hj)))
  simp only [←Finset.mul_sum] at h
  exact le_of_mul_le_mul_left (hh.trans h) (by decide : (0:ℤ)<16)

end Aster71.Contact.ShortCut
end
end UnitSlateord10_9

section UnitSlateord10_8
-- ShortCost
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
end UnitSlateord10_8

section UnitBevelReserve
-- MidSum
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Contact.MidCut
open Finset
open scoped Classical
variable {i j m n r s t y : ℕ}

/-- The integral and its upper endpoint differ by at most one initial height. -/
theorem wedge_sum (h : r ≤ 4*n) :
    (r:ℤ)^2 ≤ 8 * ∑ s ∈ range n, ((r-4*s:ℕ):ℤ) ∧
    8 * ∑ s ∈ range n, ((r-4*s:ℕ):ℤ) ≤ (r:ℤ)^2+8*r := by
  induction n generalizing r with
  | zero =>
    have : r=0 := by omega
    simp [this]
  | succ n ih =>
    rw [sum_range_succ']
    have hp (s : ℕ) : r-4*(s+1)=r-4-4*s := by omega
    simp only [hp,mul_zero,tsub_zero]
    obtain ⟨h₁,h₂⟩ := ih (r:=r-4) (by omega)
    by_cases hr : 4 ≤ r
    · rw [Nat.cast_sub hr] at h₁ h₂
      push_cast at h₁ h₂
      constructor <;> linarith
    have hz : r-4=0 := by omega
    simp only [hz,zero_tsub,Nat.cast_zero,sum_const_zero,zero_add]
    interval_cases r <;> norm_num

def release (r j s : ℕ) := r-j-4*s
def reserve (y r j s : ℕ) := if y ≤ s+j then r-y-4*(s+j-y) else 0

theorem reserve_sum (hy : y ≤ 23600) (hj : j < y) :
    (∑ s ∈ range (30000-j), (reserve y r j s:ℤ)) =
      ∑ s ∈ range ((30000-j)-(y-j)), ((r-y-4*s:ℕ):ℤ) := by
  conv_lhs => rw [show (30000-j)=y-j+((30000-j)-(y-j)) by omega,sum_range_add]
  rw [sum_eq_zero (f:=fun s => (reserve y r j s:ℤ)) (s:=range (y-j)) ?_,zero_add]
  · refine sum_congr rfl fun s hs => ?_
    rw [reserve,ite_eq_left (by omega),show y-j+s+j-y=s by omega]
  intro s hs
  rw [mem_range] at hs
  rw [reserve,ite_eq_right (by omega),Nat.cast_zero]

/-- A lower bound for one row, with parity rounded in opposite directions. -/
def income (y r j : ℤ) := j*(r-j)^2-(j+2)*((r-y)^2+8*(r-y))
theorem row_lower (hy : y ≤ 23600) (hr : 26030 ≤ r) (hr' : r ≤ 44000) (hj : j < y) :
    income y r j ≤ 16 * ∑ _d ∈ range (j/2+1), ∑ s ∈ range (30000-j),
      ((release r j s:ℤ)-(reserve y r j s:ℤ)) := by
  rw [sum_const,card_range,nsmul_eq_mul,sum_sub_distrib,reserve_sum hy hj]
  obtain ⟨h₁,_⟩ := wedge_sum (r:=r-j) (n:=(30000-j)) (by omega)
  obtain ⟨_,h₂⟩ := wedge_sum (r:=r-y) (n:=(30000-j)-(y-j)) (by omega)
  unfold income release
  have hh : (j:ℤ) ≤ 2*((j/2+1:ℕ):ℤ) := by omega
  have hv : 2*((j/2+1:ℕ):ℤ) ≤ (j:ℤ)+2 := by omega
  have h₃ := mul_le_mul_of_nonneg_left h₁ (show (0:ℤ) ≤ 2*((j/2+1:ℕ):ℤ) by omega)
  have h₄ := mul_le_mul_of_nonneg_left h₂ (show (0:ℤ) ≤ 2*((j/2+1:ℕ):ℤ) by omega)
  have h₅ := mul_le_mul_of_nonneg_right hh (sq_nonneg ((r:ℤ)-j))
  have h₆ := mul_le_mul_of_nonneg_right hv
    (show 0 ≤ ((r:ℤ)-y)^2+8*((r:ℤ)-y) by
      have : (0:ℤ) ≤ (r:ℤ)-y := by omega
      positivity)
  rw [Nat.cast_sub (show j ≤ r by omega)] at h₃
  rw [Nat.cast_sub (show y ≤ r by omega)] at h₄
  linarith only [h₃,h₄,h₅,h₆]

/-- Summing the cubic in the pair weight and then the quadratic in height. -/
def prefixIncome (y r l : ℤ) :=
  6*l*(l-1)*r^2-4*r*l*(l-1)*(2*l-1)+3*l^2*(l-1)^2-
    (6*l*(l-1)+24*l)*((r-y)^2+8*(r-y))

theorem row_sum (y r : ℤ) (l : ℕ) :
    12*(∑ j ∈ range l, income y r j) = prefixIncome y r l := by
  induction l with
  | zero => simp [prefixIncome]
  | succ l ih =>
    rw [sum_range_succ,mul_add,ih,Nat.cast_succ]
    unfold prefixIncome income
    ring


def allIncome (y r n : ℤ) : ℤ :=
  let f := fun i => prefixIncome y (r+i) y
  6*n*f 0 + 3*n*(n-1)*(f 1-f 0) + n*(n-1)*(n-2)*(f 2-2*f 1+f 0)

theorem total_sum (r y n : ℕ) :
    72*(∑ i ∈ range n, ∑ j ∈ range y, income y ((r+i:ℕ):ℤ) j) = allIncome y r n := by
  induction n with
  | zero => simp [allIncome]
  | succ i ih =>
    rw [sum_range_succ,mul_add,ih,show (72:ℤ)=6*12 by norm_num,mul_assoc,row_sum]
    unfold allIncome prefixIncome
    push_cast
    ring

def notch (i : ℕ) :=
  if i < 1902 then 23528 else
  if i < 3920 then 21537 else
  if i < 6082 then 19413 else
  if i < 8433 then 17119 else
  if i < 11047 then 14593 else
  if i < 14065 then 11721 else 8226

theorem notch_hi (i : ℕ) : notch i ≤ 23600 := by
  unfold notch
  split_ifs <;> decide

theorem notch_mono : Antitone notch := by
  intro i j hij
  unfold notch
  split_ifs <;> omega

def gainRow (i : ℕ) := ∑ j ∈ range (notch i), income (notch i) ((26030+i:ℕ):ℤ) j

theorem add_band (a n y : ℕ) (ok : ∀ i < n, notch (a+i) = y) :
    72*(∑ i ∈ range (a+n), gainRow i) =
      72*(∑ i ∈ range a, gainRow i) + allIncome y (26030+a:ℕ) n := by
  rw [sum_range_add, mul_add, ← total_sum]
  refine congrArg (_ + ·) (congrArg (72 * ·) (sum_congr rfl fun i hi => ?_))
  rw [gainRow,ok i (mem_range.mp hi), ← Nat.add_assoc]

theorem credit : 16*29405339901726933349 ≤ ∑ i ∈ range 17857,gainRow i := by
  have step0 := add_band 0 1902 23528 (by intro i h; unfold notch; split_ifs <;> omega)
  have step1 := add_band 1902 2018 21537 (by intro i h; unfold notch; split_ifs <;> omega)
  have step2 := add_band 3920 2162 19413 (by intro i h; unfold notch; split_ifs <;> omega)
  have step3 := add_band 6082 2351 17119 (by intro i h; unfold notch; split_ifs <;> omega)
  have step4 := add_band 8433 2614 14593 (by intro i h; unfold notch; split_ifs <;> omega)
  have step5 := add_band 11047 3018 11721 (by intro i h; unfold notch; split_ifs <;> omega)
  have step6 := add_band 14065 3792 8226 (by intro i h; unfold notch; split_ifs <;> omega)
  refine le_of_mul_le_mul_left ?_ (by decide : (0:ℤ)<72)
  rw [show 17857 = 14065+3792 by decide, step6,
      show 14065 = 11047+3018 by decide, step5,
      show 11047 = 8433+2614 by decide, step4,
      show 8433 = 6082+2351 by decide, step3,
      show 6082 = 3920+2162 by decide, step2,
      show 3920 = 1902+2018 by decide, step1,
      show 1902 = 0+1902 by decide, step0]
  rw [sum_range_zero]
  decide +kernel

theorem total_bound :
    (29405339901726933349:ℤ) ≤
      ∑ i ∈ range 17857, ∑ j ∈ range (notch i), ∑ _d ∈ range (j/2+1), ∑ s ∈ range (30000-j),
        ((release (26030+i) j s:ℤ)-(reserve (notch i) (26030+i) j s:ℤ)) := by
  have hh := credit
  unfold gainRow at hh
  have h := sum_le_sum (s:=range 17857) (fun i hi =>
    sum_le_sum (s:=range (notch i)) (fun j hj => row_lower (r:=26030+i) (notch_hi i)
      (by omega) (by rw [mem_range] at hi;omega) (mem_range.mp hj)))
  simp only [←Finset.mul_sum] at h
  exact le_of_mul_le_mul_left (hh.trans h) (by decide : (0:ℤ)<16)

end Aster71.Contact.MidCut
end
end UnitBevelReserve

section UnitBevelPoint
-- MidCost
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
end UnitBevelPoint
