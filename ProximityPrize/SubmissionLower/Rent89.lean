import ProximityPrize.SubmissionLower.Arithmetic86
set_option autoImplicit false
namespace Koala6979.Solve12
noncomputable section
open Pass86 (floorV floorL floorX tilted)
def rent88 (b j:ℕ):ℕ:=
  min (floorV.b*b + floorV.j*j) (min (floorX*b + floorL*j) (tilted.b*b + tilted.j*j))

def Budget88 (b j r cap:ℕ):Prop:=
  1920*435*(Pass86.gate+1) ≤ 1920*r*(cap+1) + r*rent88 b j

end
end Koala6979.Solve12
