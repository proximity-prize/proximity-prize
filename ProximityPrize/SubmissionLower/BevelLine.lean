import ProximityPrize.SubmissionLower.BevelDelta
set_option linter.all false
set_option Elab.async false

set_option autoImplicit false

section BevelLine
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)





variable {Y₀ Y₁ X₀ X₁ : ℕ}


def weightRow (n : ℕ) := (n/2+1)*((n+1)/2+1)
def pen (n : ℕ) := (n/4+1)*(n-2*(n/4))

theorem sum_weightRow (n : ℕ) : ∑ j ∈ range (n+1),(j/2+1) = weightRow n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [sum_range_succ,ih,weightRow,weightRow]
    rw [show (n+1+1)/2=n/2+1 by omega]
    ring

theorem pen_next (n : ℕ) : pen (n+1) = pen n + ceil4 (n+1) := by
  unfold pen ceil4
  rw [show (n+1+3)/4=n/4+1 by omega]
  by_cases he : (n+1)/4 = n/4
  · rw [he,show n+1-2*(n/4)=n-2*(n/4)+1 by omega]
    ring
  rw [show (n+1)/4=n/4+1 by omega,show n+1-2*(n/4+1)=2*(n/4)+2 by omega,
    show n-2*(n/4)=2*(n/4)+3 by omega]
  ring

theorem add_pen (m a n : ℕ) :
    (∑ i ∈ range n,ceil4 (m+i-a)) + pen (m-(a+1)) = pen (m+n-(a+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,add_right_comm,ih]
    by_cases h : m+n≤a
    · rw [show m+n-(a+1)=0 by omega,show m+n-a=0 by omega,show m+(n+1)-(a+1)=0 by omega]
      decide
    rw [show m+(n+1)-(a+1)=(m+n-(a+1))+1 by omega,pen_next,
      show m+n-(a+1)+1=m+n-a by omega]

theorem collapse (f : ℕ → ℕ) (n : ℕ) :
    (∑ j ∈ range n,(j/2+1)*∑ r ∈ range (n-j),f (j+r)) =
      ∑ k ∈ range n,weightRow k*f k := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he (j : ℕ) (hj : j ∈ range n) :
        (j/2+1)*∑ r ∈ range (n+1-j),f (j+r) =
        (j/2+1)*∑ r ∈ range (n-j),f (j+r) + (j/2+1)*f n := by
      have := mem_range.mp hj
      rw [show n+1-j=n-j+1 by omega,sum_range_succ,show j+(n-j)=n by omega,mul_add]
    rw [sum_range_succ,sum_range_succ,sum_congr rfl he,sum_add_distrib,ih,
      ←sum_mul,show n+1-n=1 by omega,sum_range_one,add_zero,add_assoc,
      ←add_mul,←sum_range_succ (f:=fun j => j/2+1),sum_weightRow]

theorem swap_tri (f : ℕ → ℕ → ℕ) (n : ℕ) :
    (∑ i ∈ range n,∑ j ∈ range (n-i),f i j) =
      ∑ j ∈ range n,∑ i ∈ range (n-j),f i j := by
  have he (i : ℕ) : (range n).filter (fun j => i+j<n) = range (n-i) := by
    ext j
    rw [mem_filter,mem_range,mem_range]
    omega
  trans ∑ i ∈ range n,∑ j ∈ range n,if i+j<n then f i j else 0
  · refine sum_congr rfl fun i _ => ?_
    rw [←sum_filter,he]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simp_rw [add_comm _ j]
  rw [←sum_filter,he]

def spanCharge (Y₀ v x : ℕ) := ∑ j ∈ range Y₀,weightRow j*pen (x-v*j)

theorem line_eq (a w Y₀ m : ℕ) :
    baseLine a w Y₀ m + spanCharge Y₀ 1 (m+w-(a+1)) =
      spanCharge Y₀ 2 (m+w+Y₀-(a+1)) := by
  let f := fun i k => ceil4 (m+w+i-(a+k))
  have hx (i : ℕ) : (∑ j ∈ range (Y₀-i),(j/2+1)*
      ∑ r ∈ range (Y₀-i-j),ceil4 (height a w i j m-r)) =
      ∑ k ∈ range (Y₀-i),weightRow k*f i k := by
    rw [←collapse]
    refine sum_congr rfl fun j _ => congrArg ((j/2+1)*·) (sum_congr rfl fun r _ => ?_)
    unfold f height
    rw [Nat.sub_sub,add_assoc a]
  unfold baseLine spanCharge
  rw [sum_congr rfl (fun i _ => hx i),swap_tri (fun i k => weightRow k*f i k),←sum_add_distrib]
  refine sum_congr rfl fun k hk => ?_
  have he := mem_range.mp hk
  rw [←mul_sum,←mul_add]
  refine congrArg (weightRow k*·) ?_
  dsimp only [f]
  rw [show m+w-(a+1)-1*k=m+w-(a+k+1) by omega, add_pen,
    show m+w+(Y₀-k)-(a+k+1)=m+w+Y₀-(a+1)-2*k by omega]

end Aster71.Bevel
end
end
end BevelLine

section BevelLoss
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)


variable {Y₀ : ℕ}
def sumRows (a w Y₀ : ℕ) (f : ℕ → ℕ → ℕ) :=
  ∑ k ∈ range Y₀, weightRow k * ∑ i ∈ range (Y₀-k), f (a-i) (w-k)

def missed (f : ℕ → ℕ → ℕ) (a w z p Y₀ : ℕ) (x : Shape) :=
  if x ∈ tiles a w z p (a+w-Y₀) then 0 else f x.degree (x 1+x 2+x 3)

theorem missed_sum (h : Fit a w z p Y₀) (hi : i < Y₀) (hj : j < Y₀-i)
    (hd : d < j/2+1) (f : ℕ → ℕ → ℕ) :
    (∑ s ∈ range (w+d-2*j+1), missed f a w z p Y₀ (point a w i j d s)) =
      ∑ s ∈ range (Y₀-i-j),f (a-i) (w-(j+s)) := by
  have := h.narrow
  rw [← sum_subset (range_mono (show Y₀-i-j ≤ w+d-2*j+1 by omega))
    (f:=fun s => missed f a w z p Y₀ (point a w i j d s)) (by
      intro s hs hn
      rw [mem_range] at hn hs
      rw [missed,if_pos ((kept_iff h hi hj hd hs).mpr (by omega))])]
  refine sum_congr rfl fun s hs => ?_
  rw [mem_range] at hs
  have hx : s < w+d-2*j+1 := by omega
  obtain ⟨hn,_,hg⟩ := info h hi hj hd hx
  rw [missed,if_neg (mt (kept_iff h hi hj hd hx).mp (not_le.mpr hs)),hn,hg,
    show w-s-j=w-(j+s) by omega]

theorem missed_board (h : Fit a w z p Y₀) (f : ℕ → ℕ → ℕ) :
    (∑ x ∈ (board w Y₀).image (display a w), missed f a w z p Y₀ x) =
      sumRows a w Y₀ f := by
  rw [sum_image (display_inj h)]
  unfold board sumRows
  simp only [sum_sigma,display,mul_sum]
  rw [swap_tri (fun k i => weightRow k*f (a-i) (w-k))]
  refine sum_congr rfl fun i hi => ?_
  rw [←collapse (fun k => f (a-i) (w-k))]
  refine sum_congr rfl fun j hj => ?_
  rw [sum_congr rfl (fun d hd => missed_sum h (mem_range.mp hi) (mem_range.mp hj) (mem_range.mp hd) f)]
  simp [sum_const]

theorem loss_eq (h : Fit a w z p Y₀) (f : ℕ → ℕ → ℕ) :
    (∑ x ∈ Hinge.pool a w z p,f x.degree (x 1+x 2+x 3)) =
      (∑ x ∈ tiles a w z p (a+w-Y₀),f x.degree (x 1+x 2+x 3)) + sumRows a w Y₀ f := by
  have hs : tiles a w z p (a+w-Y₀) ⊆ Hinge.pool a w z p := filter_subset _ _
  have hm : ∑ x ∈ Hinge.pool a w z p,missed f a w z p Y₀ x =
      ∑ x ∈ Hinge.pool a w z p \ tiles a w z p (a+w-Y₀),f x.degree (x 1+x 2+x 3) := by
    rw [←sum_sdiff hs (f:=missed f a w z p Y₀),sum_eq_zero (s:=tiles a w z p (a+w-Y₀))
      (f:=missed f a w z p Y₀) (fun x hx => by rw [missed,if_pos hx]),add_zero]
    exact sum_congr rfl fun x hx => by rw [missed,if_neg (mem_sdiff.mp hx).2]
  rw [←sum_sdiff hs,←hm,add_comm,←missed_board h]
  congr 1
  symm
  apply sum_subset (board_inside h)
  intro x hx hn
  have he : Y₀ ≤ a-x.degree+(x 2+2*x 3) := le_of_not_gt (fun hh => hn (covered h hx hh))
  obtain ⟨ha,hw,_⟩ := Hinge.inside.mp hx
  have h₁ := h.tall
  have h₂ := h.narrow
  have hh := deg_eq x
  rw [ord_eq] at hw
  rw [missed,if_pos (show x ∈ tiles a w z p (a+w-Y₀) from by
    rw [tiles,mem_filter,slope_eq];exact ⟨hx,by omega⟩)]

end Aster71.Bevel
end
end
end BevelLoss
