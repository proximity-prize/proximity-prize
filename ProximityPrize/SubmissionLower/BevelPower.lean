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





theorem twos (f : ℕ → ℕ) (n : ℕ) :
    (∑ k ∈ range n,f k) =
      (∑ k ∈ range ((n+1)/2),f (2*k)) + ∑ k ∈ range (n/2),f (2*k+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih]
    rcases Nat.even_or_odd n with h|h
    · obtain ⟨j,h⟩ := h
      rw [show (n+1)/2=j by omega,show n/2=j by omega,show (n+1+1)/2=j+1 by omega,
        sum_range_succ,show 2*j=n by omega,add_right_comm]
    obtain ⟨j,h⟩ := h
    rw [show (n+1)/2=j+1 by omega,show n/2=j by omega,show (n+1+1)/2=j+1 by omega,
      sum_range_succ (f:=fun k => f (2*k+1)),show 2*j+1=n by omega,add_assoc]

def chunk (f : ℕ → ℕ) (n r : ℕ) :=
  ∑ k ∈ range ((n+3-r)/4),f (4*k+r)

theorem fours (f : ℕ → ℕ) (n : ℕ) :
    (∑ k ∈ range n,f k) =
      (chunk f n 0 + chunk f n 2) + (chunk f n 1 + chunk f n 3) := by
  rw [twos f n,twos (fun k => f (2*k)),twos (fun k => f (2*k+1))]
  simp only [chunk,show ((n+1)/2+1)/2=(n+3-0)/4 by omega,
    show ((n+1)/2)/2=(n+3-2)/4 by omega,show (n/2+1)/2=(n+3-1)/4 by omega,
    show n/2/2=(n+3-3)/4 by omega]
  simp only [show ∀ j : ℕ,2*(2*j)=4*j by intro j;omega,
    show ∀ j : ℕ,2*(2*j+1)=4*j+2 by intro j;omega,add_zero,add_assoc]

/-- Sum a quadratic times a quadratic, clearing power sum denominators. -/
def quadraticSum (a b c d e f n : ℤ) :=
  60*n*a*d + 30*n*(n-1)*(a*e+b*d) +
  10*n*(n-1)*(2*n-1)*(a*f+b*e+c*d) +
  15*n^2*(n-1)^2*(b*f+c*e) +
  2*n*(n-1)*(2*n-1)*(3*n^2-3*n-1)*c*f

theorem quadratic_sum (a b c d e f : ℤ) (n : ℕ) :
    60*(∑ k ∈ range n,(a+b*(k:ℤ)+c*(k:ℤ)^2)*(d+e*(k:ℤ)+f*(k:ℤ)^2)) =
      quadraticSum a b c d e f n := by
  induction n with
  | zero => simp [quadraticSum]
  | succ n ih =>
    rw [sum_range_succ,mul_add,ih]
    push_cast
    unfold quadraticSum
    ring

end Aster71.Bevel
end
end
