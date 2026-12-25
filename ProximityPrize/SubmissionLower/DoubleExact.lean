import ProximityPrize.SubmissionLower.DoubleDepth

set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.DoubleCut
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)



open Hinge (pool inside charge space)

open Banner
variable {P S U : Labels k} {D : Polynomial k} {ι : Type}
  {pin msg : ι → k} {μ : ι → ℕ} {δ : ℕ}
  {π : Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
def degree (a w z p : ℕ) := ∑ x ∈ Hinge.pool a w z p,x.degree
def depth (a w z p : ℕ) := ∑ x ∈ Hinge.pool a w z p,(x 1+x 2+x 3)
def poles (a w z p : ℕ) := ∑ x ∈ Hinge.pool a w z p,(x 0+1).choose 2

def raise0 (v : ℕ) (x : Shape) : Shape := vec (x 0+v) (x 1) (x 2) (x 3)
def drop0 (v : ℕ) (x : Shape) : Shape := vec (x 0-v) (x 1) (x 2) (x 3)

theorem grow (v : ℕ) (x : Shape) : drop0 v (raise0 v x)=x := by
  ext i;fin_cases i
  · exact Nat.add_sub_cancel _ _
  all_goals rfl

theorem shrink (h : v≤x 0) : raise0 v (drop0 v x)=x := by
  ext i;fin_cases i
  · exact Nat.sub_add_cancel h
  all_goals rfl

theorem add_cap (x : Shape) (v a w z p : ℕ) :
    raise0 v x ∈ Hinge.pool (a+v) w z p ↔ x ∈ Hinge.pool a w z p := by
  rw [Hinge.inside,Hinge.inside,ord_eq,deg_eq,ord_eq x,deg_eq x]
  change (x 0+v+x 1+x 2+x 3≤a+v ∧ x 1+2*x 2+3*x 3≤w ∧ x 3≤z ∧ x 2+x 3≤p) ↔ _
  omega

theorem deficit_sum (hj : j<l) (a w z p : ℕ) :
    deficit l a w z p (j+1) = ∑ x ∈ Hinge.pool a w z p,if j<x 0 then (l-j) else 0 := by
  rw [←sum_filter,sum_const,smul_eq_mul,mul_comm,deficit]
  split
  · rename_i he
    rw [show l-(j+1)+1=l-j by omega,count]
    apply congrArg ((l-j)*·)
    refine card_nbij' (raise0 (j+1)) (drop0 (j+1)) ?_ ?_ ?_ ?_
    · intro x hx
      have h := (add_cap x (j+1) _ _ _ _).mpr hx
      rw [Nat.sub_add_cancel he] at h
      exact mem_filter.mpr ⟨h,show j<x 0+(j+1) by omega⟩
    · intro x hx
      obtain ⟨h,hx'⟩ := mem_filter.mp hx
      change drop0 (j+1) x ∈ Hinge.pool (a-(j+1)) w z p
      rw [←add_cap _ (j+1),shrink (by omega : j+1≤x 0),Nat.sub_add_cancel he]
      exact h
    · exact fun x _ => grow _ _
    · exact fun _ hx => shrink (mem_filter.mp hx).2
  · rename_i he
    have hg : (Hinge.pool a w z p).filter (fun x => j<x 0)=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨hx,hy⟩ := mem_filter.mp hx
      have hz := (Hinge.inside.mp hx).1
      rw [deg_eq] at hz;omega
    rw [hg,card_empty,mul_zero]

theorem penalty_sum (hv : v≤l) :
    (∑ j ∈ range v,(l-j))+(v+1).choose 2 = (l+1)*v := by
  induction v with
  | zero => simp
  | succ v ih =>
    specialize ih (by omega)
    rw [sum_range_succ,Nat.choose_succ_succ' (v+1) 1,Nat.choose_one_right,Nat.mul_succ,show 1+1=(2:ℕ) by rfl]
    omega

theorem total_loss (ha : a≤b) (hb : b≤l) (w z p : ℕ) :
    (∑ j ∈ range b,deficit l a w z p (j+1))+poles a w z p+(l+1)*depth a w z p =
    (l+1)*degree a w z p := by
  have hh : (∑ j ∈ range b,deficit l a w z p (j+1)) =
      ∑ x ∈ Hinge.pool a w z p,∑ j ∈ range b,if j<x 0 then l-j else 0 := by
    rw [sum_comm (s:=Hinge.pool a w z p)]
    exact sum_congr rfl fun j hj => deficit_sum ((mem_range.mp hj).trans_le hb) a w z p
  rw [hh,poles,depth,degree,mul_sum,mul_sum,←sum_add_distrib,←sum_add_distrib]
  refine sum_congr rfl fun x hx => ?_
  have hd := (Hinge.inside.mp hx).1
  rw [deg_eq] at hd
  have hf : (range b).filter (fun j => j<x 0)=range (x 0) := by
    ext j
    rw [mem_filter,mem_range,mem_range];omega
  rw [←sum_filter,hf,penalty_sum (by omega),deg_eq,←Nat.mul_add]
  ring

theorem exact_rank (hD : 0<D.natDegree) (ha : a≤b) (hb : b≤l) (w z p : ℕ) :
    finrank k (poleImg D l a w z p b)+D.natDegree*((l+1)*degree a w z p)=
    D.natDegree*((l+1)*(b*count a w z p+depth a w z p)+poles a w z p) := by
  rw [←total_loss ha hb,mul_add,mul_add,←add_assoc,←add_assoc,rank_depth hD hb]
  ring

end Aster71.DoubleCut
end
end
