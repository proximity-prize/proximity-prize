import ProximityPrize.SubmissionLower.Jet91Tariff
import ProximityPrize.SubmissionLower.Bound87
import ProximityPrize.SubmissionLower.Pack86

/-! Exact arithmetic of the common-factor alternatives.
Each split covers two disjoint closed intervals of possible factor shapes.
At the leaves a prefix test and a pair of affine tariffs are both verified. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 10000
namespace Koala6979.Pass86
noncomputable section
open K1_13 (Shape InBox)
open Proof07 (dot)
open Part41

structure Tag where
  root:Shape
  vector:Shape
  rb:root.b<K1.p
  rt:root.t<K1.p
  packing:Solve12.Tight.Packing root vector

def tilted:Shape:=⟨1530000000000000000,11050000000000000000,0⟩

def floorV:Shape:=⟨1840000000000000000,9850000000000000000,0⟩
def floorL:ℕ:=14100000000000000000
def floorX:ℕ:=580000000000000000

def v1 (u:ℕ) (g:Tag) : Shape:=
  ⟨max g.vector.b (u*floorV.b),max g.vector.j (u*floorV.j),g.vector.t⟩
def v2 (u:ℕ) (g:Tag) : Shape:=
  let v:=v1 u g
  ⟨u*floorX,max (u*floorL) (v.b+v.j),v.t⟩

def gate:ℕ:=256800000000000000

def direct (hi:Shape) (low:Bool):ℕ:=
  Proof08.naturalCost (chart (if low then lowerBox hi else hi)) hi bank

def spend (u stop:ℕ) (g:Tag) (d:ℕ) (x y:Shape):Bool:=
  let fee:=if d=0 then 0 else d*direct y (decide (x.t=0))
  let lim:=1920*u*399*(gate+1)
  let a:=v1 u g
  let b:=v1 u g
  decide ((x.t≠0 ∨ y.t=0) ∧ d+stop ≤ 382 ∧
    dot a bank + fee < lim + d*dot a x ∧
    dot b bank + fee < lim + d*dot b x)

end
end Koala6979.Pass86
