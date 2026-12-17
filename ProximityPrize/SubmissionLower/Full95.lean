import ProximityPrize.SubmissionLower.Jet91PolarBase
set_option autoImplicit false
set_option Elab.async false
namespace Jet91
open K1_13 (Shape)

def Free95 (W : Wide) : Wide := ⟨⟨W.L.b,W.L.j,W.L.j⟩,W.u,W.v⟩

def Broad95 (A:Shape) (W:Wide) : Prop :=
  3*A.t ≤ A.j ∧ W.L.j ≤ W.L.b ∧
  4*W.H+2*W.v*A.j ≤ W.L.j ∧
  W.L.j+W.H+2*W.v*A.b ≤ W.L.b+4*W.H+2*W.v*A.j

def six95 (W:Wide) := Scale 3 (Free95 W)
def grid95 (A:Shape) (W:Wide) := latticePoints A (six95 W)

end Jet91
