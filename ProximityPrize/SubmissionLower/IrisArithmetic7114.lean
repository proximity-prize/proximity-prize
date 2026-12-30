set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
namespace Iris71.Certificate
def entry (bits packet i : Nat) : Nat :=
  Nat.land (Nat.shiftRight packet (Nat.mul i bits)) (Nat.sub (Nat.shiftLeft 1 bits) 1)
end Iris71.Certificate
namespace Iris71.Dual
def unit : Nat := 100000000
def times (x y : Nat) := x*y/unit
def «over» (x y : Nat) := x*unit/y
def timesUp (x y : Nat) := times x y+1
def overUp (x y : Nat) := «over» x y+1
def reciprocalN (z : Nat) : Nat :=
  let e := unit - (z/274860000+1)
  min 11235955 (1000*e*e / (4001*(unit+e)))
def perDegree (l u b top : Nat) : Nat :=
  max («over» l top) («over» (times l u) (b-l/2))
def lowDegreeN (g : Nat) := max (10*unit) (timesUp 610000000 g)
def jetDegreeN (g : Nat) := timesUp 364500000 g
def areaCostN (g : Nat) := max (timesUp 3720000000 g) (timesUp 1330000000 (timesUp g g)+2*unit)
end Iris71.Dual
