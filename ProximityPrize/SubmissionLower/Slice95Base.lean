import ProximityPrize.SubmissionLower.Delay90Base
import ProximityPrize.SubmissionLower.Fro95Part

set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Koala6979.Part41.Slices88
noncomputable section
open Finset MvPolynomial
open K1_13 (Shape InBox)
open Koala6978.Jet4.Subcase2bCore
open Proof07.Prefix (rectFast rect_eq)
variable {F ι:Type*} [Field F] {D E:Surfaces F ι} {J:Columns}

/-! Split the quotient by its cap.  The part outside the cap loses only
the rank of its complement.  The part inside the cap can be amplified
at a ratio rising from 1 to 2 along the delay profile. -/

def amp95 (r:Shape) (k:ℕ) : ℕ :=
  let v:=if r.j≤13 then (k-550)/30+10
    else if r.j≤22 then (k-404)/30+10 else k/32+3
  (K1.p*max 10 (min 20 v)-1)/(10*(k+11))+1
def interior95 (x r:Shape) (k:ℕ) : Shape:=
  let m:=amp95 r k
  ⟨min (32160-k*x.b) (K1.p*(r.b+1)/m-4),
    min (13920-k*x.j) (K1.p*(r.j+1)/m-6),
    min (4320-k*(x.j/3)) (K1.p*(r.t+1)/m-1)⟩

def shrink95 (x r:Shape) (k:ℕ) :ℕ:=
  if 850 ≤ k then shrink90 x r k else
    let m:=amp95 r k
    let c:=interior95 x r k
    let sz:=narrow89 x k bank
    if 0<m ∧ K1.p ≤ (k+11)*m ∧ m*c.b+4*m≤K1.p*(r.b+1) ∧ m*c.j+6*m≤K1.p*(r.j+1) ∧
        m*c.t+m≤K1.p*(r.t+1) then
      min sz (sz - lower89 c.b c.j c.t + Fro95.bound r m (k+11))
    else sz

def test95 (x r:Shape) (u:ℕ) : Bool:=
  decide (850 ≤ u ∧ 13920 < (u+1)*x.j ∧ sum86 (shrink95 x r) 0 1 u + 14*supportSize < sourceMass)

end
end Koala6979.Part41.Slices88
