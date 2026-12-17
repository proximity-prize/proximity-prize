import ProximityPrize.SubmissionLower.AxisBill89

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Research6966.AxisWitness89.Ray90
open Finset Polynomial Module
open K1_14 (Shape Equation L Jet FX Seeds)
open K1_14_1 (PoleData CRTLift)
open K1_14_3 (SeedField SeedClosure Surface Parent ProjectedProduct OnSeedFibre OrderAt fibreRow)
open PadeNativeQuotient (Native axis axis_le axis_mul)
open KoalaRect (axisDegree axisDegree_le_iff axisDegree_mul axisDegree_pow)
open scoped Classical
variable {parents:Finset Surface} {H F : Equation} {P Q : Jet} {G:Pade.Row SeedField} {i k t:ℕ}
open K1_14_2_2_2_1 (jetDegree jetDegree_le jetDegree_mul jetDegree_C)
open KoalaRect (rectPower rectEvaluated)

structure Slice where
  width : ℕ
  ux : ℕ
  uy : ℕ
  c : ℕ
  n : ℕ
  e : ℕ
  a : ℕ
  d : ℕ
  p : ℕ
  q : ℕ
  z : ℕ

namespace Slice
variable (s:Slice)
def b (t:ℕ) := s.width-t*s.c
def j (t:ℕ) := min (900-t) (s.b t)
def x (t:ℕ) := s.ux-t*s.a
def y (t:ℕ) := s.uy-t*s.d

def active (t:ℕ) : Bool :=
  Nat.ble t 900 && Nat.ble (t*s.c) s.width && Nat.ble (t*s.a) s.ux && Nat.ble (t*s.d) s.uy

def ordinate (t:ℕ) := s.b t+(s.c-1)*s.j t+1
def left (t:ℕ) := s.x t+s.j t*s.p+1
def right (t:ℕ) := s.y t+s.j t*s.q+1

def earlier (t k:ℕ) :=
  (s.ordinate t-s.n*k)*(s.left t)*(s.right t-s.e*k)

def full (t:ℕ) :=
  (s.x t+1)*(s.y t+1)*(∑ i∈range (s.j t+1), (s.b t+1-i))

def projected (t k:ℕ) :=
  (s.ordinate t-s.n*s.z-s.n*k)*(s.left t)*(s.right t-s.e*s.z-s.e*k)

def row (t k:ℕ) :=
  cond (s.active t) (if t<k then s.projected t (k-t) else if t=k then s.full t else 0) 0

def fee (k:ℕ) := ∑ t∈range 901, s.row t k

def edge (k:ℕ) :=
  cond (s.active k) (s.full k) 0

def force (k:ℕ) :=
  let w:=s.width+(s.c-1)*900
  let v:=s.n-(2*s.c-1)
  min k ((s.n*k+v-1-w)/v)

def vertex (k:ℕ) := s.edge (s.force k)

def triangle (j:ℕ) := (j+1)*j/2
def mass (t:ℕ) :=
  let z:=s.j t
  (s.x t+1)*(s.y t+1)*((z+1)*(s.b t+1)-triangle z)

def sparse (k:ℕ) :=
  let t:=s.force k
  cond (s.active t) (s.mass t) 0

def stops (f v n e:ℕ) :=
  cond (Nat.ble e 0) (f/n) (min (f/n) (v/e))
def planar (f v n e:ℕ) :=
  let l:=stops f v n e
  (6*l*f*v+n*e*l*(l+1)*(2*l+1)-3*(f*e+v*n)*l*(l+1))/6

def dense (t:ℕ) :=
  cond (s.active t)
    ((s.left t)*planar (s.ordinate t-s.n*s.z) (s.right t-s.e*s.z) s.n s.e+
       cond (Nat.ble t 0) 0 (s.mass t)) 0

def cook (lite:Bool) :=
  cond lite (HelperWindowGrouping.sumCount (fun i=>s.sparse (i+1)) 1061)
            (s.z*s.mass 0+HelperWindowGrouping.sumCount s.dense 901)

def cost (lite:Bool) := cond lite s.vertex (fun k=>if k≤s.z then s.edge 0 else s.fee (k-s.z))

theorem on (t:ℕ) : s.active t=true ↔
    t≤900 ∧ t*s.c≤s.width ∧ t*s.a≤s.ux ∧ t*s.d≤s.uy := by
  simp only [active,Bool.and_eq_true,Nat.ble_eq]
  tauto

end Slice

end Research6966.AxisWitness89.Ray90
end

