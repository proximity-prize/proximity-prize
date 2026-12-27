import ProximityPrize.SubmissionLower.BevelUpper
set_option linter.all false
set_option Elab.async false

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




variable {Y₀ A : ℕ}

structure Fit (a w z p Y₀ : ℕ) : Prop where
  tall : 2*w ≤ a
  narrow : 2*Y₀ ≤ w
  third : Y₀ ≤ 2*z
  pair : Y₀ ≤ p

structure Fits (a w z p Y₀ m : ℕ) : Prop extends Fit a w z p Y₀ where
  first : m+Y₀ ≤ a
  second : m+w+3*Y₀ ≤ a+4*p
  last : m+w+Y₀ ≤ a+2*(z+p)

abbrev Quad := Σ _i : ℕ, Σ _j : ℕ, Σ _d : ℕ, ℕ

/-- Consecutive shelves near the top, indexed by degree gap, excess derivative
index, final exponent and spare derivative index. -/
@[irreducible] def board (w Y₀ : ℕ) : Finset Quad :=
  (range Y₀).sigma fun i => (range (Y₀-i)).sigma fun j =>
    (range (j/2+1)).sigma fun d => range (w+d-2*j+1)

def point (a w i j d s : ℕ) : Shape :=
  vec (a-w-i+s+j) (w+d-2*j-s) (j-2*d) d
def display (a w : ℕ) (v : Quad) := point a w v.1 v.2.1 v.2.2.1 v.2.2.2
def readOff (a w : ℕ) (x : Shape) : Quad :=
  ⟨a-x.degree,x 2+2*x 3,x 3,w-ord x⟩

theorem board_iff : ⟨i,j,d,s⟩ ∈ board w Y₀ ↔
    i < Y₀ ∧ j < Y₀-i ∧ d < j/2+1 ∧ s < w+d-2*j+1 := by
  unfold board
  simp only [mem_sigma,mem_range]

theorem info (h : Fit a w z p Y₀) (hi : i < Y₀) (hj : j < Y₀-i)
    (hd : d < j/2+1) (hs : s < w+d-2*j+1) :
    (point a w i j d s).degree = a-i ∧ ord (point a w i j d s)=w-s ∧
    point a w i j d s 1+point a w i j d s 2+point a w i j d s 3=w-s-j := by
  have ha := h.tall
  have hw := h.narrow
  rw [deg_eq,ord_eq]
  change a-w-i+s+j+(w+d-2*j-s)+(j-2*d)+d=a-i ∧
    w+d-2*j-s+2*(j-2*d)+3*d=w-s ∧ w+d-2*j-s+(j-2*d)+d=w-s-j
  omega

theorem read_display (h : Fit a w z p Y₀) {v : Quad} (hv : v ∈ board w Y₀) :
    readOff a w (display a w v) = v := by
  rcases v with ⟨i,j,d,s⟩
  obtain ⟨hi,hj,hd,hs⟩ := board_iff.mp hv
  obtain ⟨ha,hw,_⟩ := info h hi hj hd hs
  have h₁ := h.tall
  have h₂ := h.narrow
  change readOff a w (point a w i j d s) = _
  rw [readOff,ha,hw]
  change (⟨a-(a-i),j-2*d+2*d,d,w-(w-s)⟩ : Quad) = _
  rw [show a-(a-i)=i by omega,show j-2*d+2*d=j by omega,show w-(w-s)=s by omega]

theorem display_inj (h : Fit a w z p Y₀) : Set.InjOn (display a w) (↑(board w Y₀)) := by
  intro i hi j hj he
  exact (read_display h hi).symm.trans ((congrArg _ he).trans (read_display h hj))

theorem board_inside (h : Fit a w z p Y₀) :
    (board w Y₀).image (display a w) ⊆ Hinge.pool a w z p := by
  intro x hx
  obtain ⟨⟨i,j,d,s⟩,hv,rfl⟩ := mem_image.mp hx
  obtain ⟨hi,hj,hd,hs⟩ := board_iff.mp hv
  obtain ⟨ha,hw,_⟩ := info h hi hj hd hs
  refine Hinge.inside.mpr ⟨ha.trans_le (Nat.sub_le ..),hw.trans_le (Nat.sub_le ..),?_,?_⟩
  · change d ≤ z
    have := h.third
    omega
  · change j-2*d+d ≤ p
    have := h.pair
    omega

theorem covered (h : Fit a w z p Y₀) (hx : x ∈ Hinge.pool a w z p)
    (hh : a-x.degree+(x 2+2*x 3)<Y₀) : x ∈ (board w Y₀).image (display a w) := by
  obtain ⟨ha,hw,_⟩ := Hinge.inside.mp hx
  have h₁ := h.tall
  have h₂ := h.narrow
  rw [ord_eq] at hw
  refine mem_image.mpr ⟨readOff a w x,?_,?_⟩
  · rw [readOff,board_iff,ord_eq]
    omega
  simp only [readOff,display,point]
  rw [deg_eq,ord_eq]
  rw [deg_eq] at ha hh
  have he : vec (x 0) (x 1) (x 2) (x 3) = x := by
    ext t
    fin_cases t <;> rfl
  refine Eq.trans ?_ he
  congr 1 <;> omega

theorem kept_iff (h : Fit a w z p Y₀) (hi : i < Y₀) (hj : j < Y₀-i)
    (hd : d < j/2+1) (hs : s < w+d-2*j+1) :
    point a w i j d s ∈ tiles a w z p (a+w-Y₀) ↔ Y₀-i-j ≤ s := by
  have hv : point a w i j d s ∈ Hinge.pool a w z p :=
    board_inside h (mem_image.mpr ⟨⟨i,j,d,s⟩,board_iff.mpr ⟨hi,hj,hd,hs⟩,rfl⟩)
  obtain ⟨h₁,h₂,h₃⟩ := info h hi hj hd hs
  rw [tiles,mem_filter,and_iff_right hv,slope_eq,h₁,h₃]
  have := h.tall
  have := h.narrow
  omega

end Aster71.Bevel
end
end
