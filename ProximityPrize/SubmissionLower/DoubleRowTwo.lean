import ProximityPrize.SubmissionLower.DoubleRowThree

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
