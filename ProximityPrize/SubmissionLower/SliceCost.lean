import ProximityPrize.SubmissionLower.UpperCut
import ProximityPrize.SubmissionLower.SliceSum
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Contact.UpperCut
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Koala73.Geometry.Halyard71
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {a b c d h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

@[irreducible] def allBox := entries 144500 63000 63000
@[irreducible] def kept := supportSet 144500 63000 134879 43600
def old (x : Shape) := loss 63000 63000 107530 x
def newFee (x : Shape) :=
  if x.degree ≤ 134879 then old x else
  max (old x) (107530-(x 0+3*(43600-(x 1+x 2+x 3))))
def paid (x : Shape) := if x ∈ kept then newFee x else 0
def diff (x : Shape) : ℤ := (old x:ℤ)-(paid x:ℤ)

theorem full_cost (x : Shape) : 107530-(x 0+3*(63000-ord x)) ≤ old x := by
  rw [ord_eq,old,loss,Tickets.fee,Tickets.saved,Tickets.gain,Tickets.limit]
  exact Nat.sub_le_sub_left (Nat.add_le_add_left
    (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_left _ _)))) _) _

abbrev Tag := ℕ × ((Σ _j : ℕ, ℕ) × ℕ)
def table (n m l : ℕ) : Finset Tag :=
  range n ×ˢ ((range m).sigma (fun j => range (j/2+1)) ×ˢ range l)

theorem table_mem (n m l : ℕ) : (i,⟨j,d⟩,s) ∈ table n m l ↔
    i < n ∧ (j < m ∧ d < j/2+1) ∧ s < l := by
  simp only [table,mem_product,mem_sigma,mem_range]

theorem table_sum (n m l : ℕ) (f : Tag → ℤ) :
    ∑ z ∈ table n m l, f z =
    ∑ i ∈ range n, ∑ j ∈ range m, ∑ d ∈ range (j/2+1), ∑ s ∈ range l, f (i,⟨j,d⟩,s) := by
  simp only [table,Finset.sum_product,Finset.sum_sigma]

@[irreducible] def gridSet := table 9621 19400 24000
def point (i j d s : ℕ) : Shape :=
  vec (81500-i+s+j) (63000-s-2*j+d) (j-2*d) d
def toPoint (z : Tag) := point z.1 z.2.1.1 z.2.1.2 z.2.2
def fromPoint (x : Shape) : Tag :=
  (144500-x.degree,⟨x 2+2*x 3,x 3⟩,63000-ord x)

theorem box_iff : (i,⟨j,d⟩,s) ∈ gridSet ↔
    i < 9621 ∧ (j < 19400 ∧ d < j/2+1) ∧ s < 24000 := by
  unfold gridSet
  exact table_mem 9621 19400 24000

theorem point_props (hi : i < 9621) (hj : j < 19400) (hd : d < j/2+1)
    (hs : s < 24000) :
    (point i j d s).degree = 144500-i ∧ ord (point i j d s)=63000-s ∧
    point i j d s 1+point i j d s 2+point i j d s 3=63000-s-j := by
  rw [deg_eq,ord_eq]
  change 81500-i+s+j+(63000-s-2*j+d)+(j-2*d)+d=144500-i ∧
    63000-s-2*j+d+2*(j-2*d)+3*d=63000-s ∧
    63000-s-2*j+d+(j-2*d)+d=63000-s-j
  omega

theorem grid_inverse {z : Tag} (hz : z ∈ gridSet) : fromPoint (toPoint z) = z := by
  rcases z with ⟨i,⟨j,d⟩,s⟩
  obtain ⟨hi,⟨hj,hd⟩,hs⟩ := box_iff.mp hz
  obtain ⟨ha,hw,_⟩ := point_props hi hj hd hs
  change fromPoint (point i j d s) = _
  rw [fromPoint,ha,hw]
  change ((144500-(144500-i),⟨j-2*d+2*d,d⟩,63000-(63000-s)) : Tag) = _
  rw [show 144500-(144500-i)=i by omega,show j-2*d+2*d=j by omega,
    show 63000-(63000-s)=s by omega]

theorem mapped : gridSet.image toPoint ⊆ allBox := by
  intro x hx
  obtain ⟨⟨i,⟨j,d⟩,s⟩,hz,rfl⟩ := mem_image.mp hx
  obtain ⟨hi,⟨hj,hd⟩,hs⟩ := box_iff.mp hz
  obtain ⟨ha,hw,_⟩ := point_props hi hj hd hs
  rw [allBox]
  refine entry.mpr ⟨ha.trans_le (Nat.sub_le ..),hw.trans_le (Nat.sub_le ..),?_⟩
  change d ≤ 63000
  omega

theorem covered (hx : x ∈ allBox) (ht : 134879 < x.degree)
    (hj : x 2+2*x 3 < 19400) (hs : 63000-ord x < 24000) :
    x ∈ gridSet.image toPoint := by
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
    rw [kept,supportSet] at hk
    obtain ⟨_,hg⟩ := mem_filter.mp hk
    rw [newFee]
    split
    · omega
    rename_i ht
    have h := fun h₁ h₂ => hz (covered hx (by omega) h₁ h₂)
    rw [deg_eq] at hg ht
    simp only [ord_eq] at h ho hw
    by_cases hj : x 2+2*x 3 < 19400
    · have hs : 24000 ≤ 63000-(x 1+2*x 2+3*x 3) := le_of_not_gt (h hj)
      omega
    omega
  omega

theorem on_grid (hi : i < 9621) (hj : j < 19400) (hd : d < j/2+1)
    (hs : s < 24000) :
    (release (26030+i) j s:ℤ)-(reserve (26030+i) j s:ℤ) ≤ diff (point i j d s) := by
  obtain ⟨ha,hw,hg⟩ := point_props hi hj hd hs
  have ho := full_cost (point i j d s)
  rw [hw] at ho
  have hj₀ : point i j d s 0=81500-i+s+j := rfl
  rw [hj₀] at ho
  have h₀ : point i j d s ∈ allBox := mapped
    (mem_image.mpr ⟨(i,⟨j,d⟩,s),box_iff.mpr ⟨hi,⟨hj,hd⟩,hs⟩,rfl⟩)
  rw [allBox] at h₀
  have hk : point i j d s ∈ kept ↔ 19400 ≤ s+j := by
    rw [kept,supportSet,mem_filter,ha,hg]
    exact ⟨fun h => by omega,fun h => ⟨h₀,by omega⟩⟩
  rw [diff,paid,release,reserve,newFee,hj₀,hg,ha,ite_eq_right (by omega : ¬144500-i ≤ 134879)]
  by_cases h : 19400 ≤ s+j
  · rw [ite_eq_left h,ite_eq_left (hk.mpr h)]
    omega
  rw [ite_eq_right h,ite_eq_right (mt hk.mp h)]
  omega

theorem cost_drop :
    (23826354145550619375:ℤ) ≤ ∑ x ∈ allBox, diff x := by
  have hh : Set.InjOn toPoint ↑gridSet := fun x hx y hy h =>
    (grid_inverse hx).symm.trans ((congrArg fromPoint h).trans (grid_inverse hy))
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f:=diff)
    mapped (fun _ hx hn => off_grid hx hn))
  rw [sum_image hh]
  refine le_trans ?_ (show (∑ i ∈ range 9621, ∑ j ∈ range 19400, ∑ d ∈ range (j/2+1), ∑ s ∈ range 24000, diff (point i j d s)) ≤ ∑ z ∈ gridSet, diff (toPoint z) from ?_)
  swap
  · unfold gridSet
    exact (table_sum 9621 19400 24000 (fun z => diff (toPoint z))).symm.le
  refine total_bound.trans (sum_le_sum fun i hi => sum_le_sum fun j hj =>
    sum_le_sum fun d hd => sum_le_sum fun s hs => ?_)
  exact on_grid (mem_range.mp hi) (mem_range.mp hj) (mem_range.mp hd) (mem_range.mp hs)

theorem charge_drop :
    23826354145550619375 + ∑ x ∈ kept, newFee x ≤ cost 144500 63000 63000 107530 := by
  have h := cost_drop
  have hp : ∑ x ∈ allBox, paid x = ∑ x ∈ kept, newFee x := by
    have hk : kept ⊆ allBox := by rw [kept,supportSet,allBox];exact filter_subset _ _
    rw [←sum_subset hk (f:=paid) (fun x _ hx => by rw [paid,ite_eq_right hx])]
    exact sum_congr rfl fun x hx => by rw [paid,ite_eq_left hx]
  rw [show cost 144500 63000 63000 107530 = ∑ x ∈ allBox, old x from by rw [allBox];rfl,←hp]
  unfold diff at h
  rw [sum_sub_distrib,←Nat.cast_sum,←Nat.cast_sum] at h
  omega
end Aster71.Contact.UpperCut
end
