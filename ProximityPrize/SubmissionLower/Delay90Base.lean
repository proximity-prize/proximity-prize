import ProximityPrize.SubmissionLower.Shrunk88

set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Koala6979.Part41.Slices88
noncomputable section
open Finset MvPolynomial
open K1_13 (Shape InBox)
open Koala6978.Jet4.Subcase2bCore
open Proof07.Prefix (rectFast rect_eq)
variable {F ι:Type*} [Field F] {D E:Surfaces F ι} {J:Columns}

def interior90 (x r:Shape) (k:ℕ) :Shape:=
  let q:=box86 r (k+11)
  ⟨min (32160-k*x.b) q.b, min (13920-k*x.j) q.j, min (4320-k*(x.j/3)) q.t⟩

def shrink90 (x r:Shape) (k:ℕ) :ℕ:=
  let c:=interior90 x r k
  narrow89 x k bank - lower89 c.b c.j c.t

def test90 (x r:Shape) (u:ℕ) : Bool:=
  decide (13920 < (u+1)*x.j ∧ sum86 (shrink90 x r) 0 1 u + 14*supportSize < sourceMass)

end
end Koala6979.Part41.Slices88
