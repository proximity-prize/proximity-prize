import ProximityPrize.SubmissionLower.DoubleStrip
set_option Elab.async false
set_option linter.all false

set_option autoImplicit false

section DoubleRowThree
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

open Biv
def markAt (r c d : ℕ) := 2*c+(if r=2 then 2 else 3)*d
def plate (w z p r t : ℕ) := (sheets w).filter fun x =>
  x.2.2.1≤z ∧ x.2.1+x.2.2.1≤p ∧ markAt r x.2.1 x.2.2.1=t

theorem plate_mem : (b,c,d,s) ∈ plate w z p r t ↔
    b+2*c+3*d+s=w ∧ d≤z ∧ c+d≤p ∧ markAt r c d=t := by
  rw [plate,mem_filter,sheet_mem]

def weight (a w z p r t : ℕ) := ∑ x ∈ plate w z p r t, (a+1-prefixDegree x)

theorem row_eq (a w z p r q t : ℕ) :
    (rowC a w z p r q t).card = if q≤t then weight a w z p r (t-q) else 0 := by
  by_cases hq : q≤t
  · rw [ite_eq_left hq]
    let f (x : Shape) := if x 3≤z ∧ x 2+x 3≤p ∧ mark r x+q=t then 1 else 0
    have he : (rowC a w z p r q t).card = ∑ x ∈ Contact.entries a w w,f x := by
      have he : rowC a w z p r q t=(Contact.entries a w w).filter
          (fun x => x 3≤z ∧ x 2+x 3≤p ∧ mark r x+q=t) := by
        ext x
        simp only [rowC,mem_filter,Hinge.inside,entry,ord_eq]
        omega
      rw [he];simp [f]
    rw [he,weight,plate,sum_filter]
    refine sheet_transfer a w _ _ fun b c d s _ => ?_
    have hw (i : ℕ) : mark r (vec i b c d)=markAt r c d := by rw [mark_eq];rfl
    simp only [f,hw]
    change (∑ _ ∈ range (a+1-(b+c+d)),if d≤z ∧ c+d≤p ∧ markAt r c d+q=t then 1 else 0) =
      if d≤z ∧ c+d≤p ∧ markAt r c d=t-q then a+1-(b+c+d) else 0
    simp [show (markAt r c d+q=t)=(markAt r c d=t-q) from propext (by omega)]
  · rw [ite_eq_right hq,card_eq_zero]
    exact eq_empty_of_forall_notMem fun x hx =>
      hq (by rw [←(mem_filter.mp hx).2];exact Nat.le_add_left ..)

theorem descending {k : ℕ} {f : ℕ → ℕ} (h : ∀ j<n,2*f j+2*j=k+(n-1)) :
    2*∑ j ∈ range n,f j = n*k := by
  have he : ∑ j ∈ range n,(2*f j+2*j) = ∑ _ ∈ range n,(k+(n-1)) :=
    sum_congr rfl fun j hj => h j (mem_range.mp hj)
  rw [sum_add_distrib,←mul_sum,←mul_sum,mul_comm 2 (∑ j ∈ range n,j),
    sum_range_id_mul_two,sum_const,card_range,smul_eq_mul,mul_add] at he
  exact Nat.add_right_cancel he

theorem ascending (m k : ℕ) :
    ∑ i ∈ range m,(k+1+2*i)=m*(k+m) := by
  rw [sum_add_distrib,sum_const,card_range,smul_eq_mul,←mul_sum,
    mul_comm 2 (∑ i ∈ range m,i),sum_range_id_mul_two]
  cases m with
  | zero => simp
  | succ m => rw [Nat.succ_sub_one];ring


def start (p t : ℕ) := max (t%2) (t-2*p)
def length (z p t : ℕ) := (min z (t/3)+2-start p t)/2
def last3 (p t i : ℕ) := start p t+2*i
def prev3 (p t i : ℕ) := (t-3*last3 p t i)/2
def plot3 (w p t : ℕ) (x : ℕ×ℕ) : Cell :=
  (x.2,prev3 p t x.1,last3 p t x.1,w-t-x.2)

theorem start_parity (p t : ℕ) : (start p t)%2=t%2 := by
  unfold start;omega

theorem three_data (hi : i<length z p t) :
    last3 p t i ≤ z ∧ prev3 p t i+last3 p t i≤p ∧ 2*prev3 p t i+3*last3 p t i=t := by
  unfold length at hi
  have hh : t≤start p t+2*p := by unfold start;omega
  have := start_parity p t
  unfold prev3 last3
  omega

theorem three_back (hd : d≤z) (hp : c+d≤p) (ht : 2*c+3*d=t) :
    (d-start p t)/2 < length z p t ∧ last3 p t ((d-start p t)/2)=d ∧
    prev3 p t ((d-start p t)/2)=c := by
  have hs : start p t≤d := by unfold start;omega
  have := start_parity p t
  unfold length prev3 last3
  omega

theorem three_sum (a w z p t : ℕ) :
    weight a w z p 3 t =
      ∑ i ∈ range (length z p t),∑ j ∈ range (w+1-t), (a+1-(j+prev3 p t i+last3 p t i)) := by
  symm
  rw [←sum_product',weight]
  refine sum_bij' (fun x _ => plot3 w p t x) (fun y _ => ((y.2.2.1-start p t)/2,y.1))
    ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨i,j⟩ hij
    simp only [mem_product,mem_range] at hij
    rw [plot3,plate_mem]
    have he := three_data hij.1
    exact ⟨by simp only;omega,he⟩
  · rintro ⟨b,c,d,s⟩ h
    rw [plate_mem] at h
    obtain ⟨he,hz,hp,ht⟩ := h
    change 2*c+3*d=t at ht
    exact mem_product.mpr ⟨mem_range.mpr (three_back hz hp ht).1,mem_range.mpr (by omega)⟩
  · rintro ⟨i,j⟩ _
    simp only [plot3,last3,Prod.mk.injEq,and_true];omega
  · rintro ⟨b,c,d,s⟩ h
    rw [plate_mem] at h
    obtain ⟨he,hz,hp,ht⟩ := h
    change 2*c+3*d=t at ht
    obtain ⟨_,hh,hg⟩ := three_back hz hp ht
    simp only [plot3,hh,hg,Prod.mk.injEq,true_and];omega

def vol3 (a w z p t : ℕ) :=
  (w+1-t)*length z p t*(2*a+1+start p t+length z p t-w)/2

theorem three_closed (ha : w≤a) (z p t : ℕ) :
    weight a w z p 3 t = vol3 a w z p t := by
  rw [three_sum]
  have hs : ∀ i<length z p t,
      2*(∑ j ∈ range (w+1-t),(a+1-(j+prev3 p t i+last3 p t i))) =
        (w+1-t)*(2*a+1+start p t-w+1+2*i) := by
    intro i hi
    refine descending fun j hj => ?_
    have h := three_data hi
    have he : last3 p t i=start p t+2*i := rfl
    omega
  have he :
      2*(∑ i ∈ range (length z p t),∑ j ∈ range (w+1-t),(a+1-(j+prev3 p t i+last3 p t i))) =
        (w+1-t)*length z p t*(2*a+1+start p t+length z p t-w) := by
    rw [mul_sum,sum_congr rfl (fun i hi => hs i (mem_range.mp hi)),←mul_sum,ascending,
      mul_assoc,show 2*a+1+start p t-w+length z p t=2*a+1+start p t+length z p t-w by omega]
  rw [vol3,←he,Nat.mul_div_cancel_left _ (by decide)]

end Aster71.DoubleCut
end
end
end DoubleRowThree

section DoubleRowTwo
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

open Biv
def choices (w z t : ℕ) := min (w-t) (min z (t/2))+1
def plot2 (w t : ℕ) (x : Σ _ : ℕ, ℕ) : Cell :=
  (x.2,t/2-x.1,x.1,w-t-x.1-x.2)

theorem two_sum (ht : t≤w) (he : t%2=0) (hp : t≤2*p) (a z : ℕ) :
    weight a w z p 2 t =
      ∑ i ∈ range (choices w z t),∑ j ∈ range (w-t-i+1), (a+1-(j+t/2)) := by
  symm
  rw [sum_sigma',weight]
  refine sum_bij' (fun x _ => plot2 w t x) (fun y _ => ⟨y.2.2.1,y.1⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨i,j⟩ hij
    simp only [mem_sigma,mem_range,choices] at hij
    rw [plot2,plate_mem]
    simp only [markAt,ite_true];omega
  · rintro ⟨b,c,d,s⟩ h
    rw [plate_mem] at h
    simp only [markAt,ite_true] at h
    simp only [mem_sigma,mem_range,choices];omega
  · rintro ⟨i,j⟩ _
    rfl
  · rintro ⟨b,c,d,s⟩ h
    rw [plate_mem] at h
    simp only [markAt,ite_true] at h
    simp only [plot2,Prod.mk.injEq,true_and];omega
  · rintro ⟨i,j⟩ hij
    simp only [mem_sigma,mem_range,choices] at hij
    change a+1-(j+t/2)=a+1-(j+(t/2-i)+i)
    omega

def integrated (m t n : ℤ) :=
  n*(6*t*m+9*t+7+3*n*m-n^2-3*n*t-3*m^2)

def vol2 (a w z p t : ℕ) :=
  if t≤w ∧ t%2=0 ∧ t≤2*p then
    (integrated (w-t:ℕ) (a-t/2:ℕ) (choices w z t)/6).toNat
  else 0

theorem fiber2 (ha : w≤a) (ht : t≤w) (he : t%2=0) (hi : i≤w-t) :
    2*∑ j ∈ range (w-t-i+1),(a+1-(j+t/2)) =
      (w-t-i+1)*(2*(a-t/2)+2-(w-t-i)) := by
  refine descending fun j hj => ?_
  omega

theorem families (ha : w≤a) (ht : t≤w) (he : t%2=0) (hn : n≤w-t+1) :
    6*((∑ i ∈ range n,∑ j ∈ range (w-t-i+1),(a+1-(j+t/2)) : ℕ):ℤ) =
      integrated (w-t:ℕ) (a-t/2:ℕ) n := by
  induction n with
  | zero => simp [integrated]
  | succ n ih =>
    have hg : (2:ℤ)*((∑ j ∈ range (w-t-n+1),(a+1-(j+t/2)) : ℕ):ℤ) =
        ((w-t-n:ℕ)+1:ℤ)*(2*(a-t/2:ℕ)+2-(w-t-n:ℕ):ℤ) := by
      have h := congrArg (fun y : ℕ => (y:ℤ)) (fiber2 ha ht he (i:=n) (by omega))
      rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
        Nat.cast_sub (by omega : w-t-n≤2*(a-t/2)+2),
        Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at h
      exact h
    rw [Nat.cast_sub (show n≤w-t by omega)] at hg
    rw [sum_range_succ,Nat.cast_add,mul_add,ih (by omega),Nat.cast_succ]
    unfold integrated
    linear_combination 3*hg

theorem two_closed (ha : w≤a) (z p t : ℕ) :
    weight a w z p 2 t = vol2 a w z p t := by
  unfold vol2
  split
  · rename_i h
    obtain ⟨ht,he,hp⟩ := h
    rw [two_sum ht he hp,←families ha ht he (n:=choices w z t) (by unfold choices;omega)]
    omega
  · rename_i h
    refine sum_eq_zero fun x hx => ?_
    obtain ⟨b,c,d,s⟩ := x
    rw [plate_mem] at hx
    simp only [markAt,ite_true] at hx
    omega

def volume (a w z p r q t : ℕ) :=
  if q≤t then if r=2 then vol2 a w z p (t-q) else vol3 a w z p (t-q) else 0

theorem volume_eq (ha : w≤a) (hr : r=2 ∨ r=3) (z p q t : ℕ) :
    (rowC a w z p r q t).card = volume a w z p r q t := by
  rw [row_eq,volume]
  rcases hr with rfl | rfl
  · rw [if_pos rfl,two_closed ha]
  · rw [if_neg (by decide : ¬ (3:ℕ)=2),three_closed ha]

end Aster71.DoubleCut
end
end
end DoubleRowTwo
