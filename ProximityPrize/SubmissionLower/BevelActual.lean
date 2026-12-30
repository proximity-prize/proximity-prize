import ProximityPrize.SubmissionLower.UpperCut
set_option Elab.async false
set_option linter.all false

section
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
end

section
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
    3*columns 7619 1137 1137 132078 (5684*178315) +
      3*columns 7434 931 931 132078 (5684*178315) +
      3*columns 7224 683 683 132078 (5684*178315) +
        262144*cost 7619 3284 3284 5684 + 14416309518099054256 ≤
    columns 7619 3284 3284 132078 (5684*178315) +
        3*columns 7434 1137 1137 132078 (5684*178315) +
      3*columns 7224 931 931 132078 (5684*178315) +
      3*columns 6972 683 683 132078 (5684*178315) +
        262144*8812806547418 := by
  rewrite [primary_cost,linear_fast (by decide) (by decide),
    linear_fast (by decide) (by decide),
    linear_fast (by decide) (by decide),
    linear_fast (by decide) (by decide),
    linear_fast (by decide) (by decide),
    linear_fast (by decide) (by decide),linear_fast (by decide) (by decide)]
  decide +kernel

theorem brief_178373 :
    3*columns 7619 1137 1137 132078 (5684*178315) +
      3*columns 7434 931 931 132078 (5684*178315) +
      3*columns 7224 683 683 132078 (5684*178315) +
        262144*cost 7619 3284 3284 5684 + 14416309518099054256 ≤
    columns 7619 3284 3284 132078 (5684*178315) +
        3*columns 7434 1137 1137 132078 (5684*178315) +
      3*columns 7224 931 931 132078 (5684*178315) +
      3*columns 6972 683 683 132078 (5684*178315) +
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
    14416309518099054256 ≤ finrank k (vault pin msg 5684 7619 3284 3284 132078 (5684*178315)) := by
  have h := corner_bound pin msg 132078 (5684*178315)
  rw [hc] at h
  exact subtract_common brief_178382 h

theorem rank178373 {k ι : Type} [Field k] [Fintype ι]
    (pin msg : ι → k) (hc : Fintype.card ι = 262144) :
    14416309518099054256 ≤ finrank k (vault pin msg 5684 7619 3284 3284 132078 (5684*178315)) := by
  have h := corner_bound pin msg 132078 (5684*178315)
  rw [hc] at h
  exact subtract_common brief_178373 h
end Aster71.Contact.BriefTrim
end
end BriefVault
end
