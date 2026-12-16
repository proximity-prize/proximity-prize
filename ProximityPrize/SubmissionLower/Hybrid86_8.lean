import ProximityPrize.SubmissionLower.Pack86
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
namespace Koala6979.Solve12.Packs
noncomputable section
open K1_13 (Shape InBox)
open Proof07 (dot Packing PairCheck)
variable {a:Shape}
def vZ8:Shape:= ⟨19348261780366540800,3735651738219633459200,14103562035696998400⟩
def rootZ8:Shape:= ⟨45,9,3⟩
def tZ8a:Shape:= ⟨979771007352268800,24754536961953638400,77828604697370188800⟩
theorem fZ8a:Front rootZ8 vZ8 tZ8a 43 2 7:=
  (front (by unfold Three; decide +kernel))
theorem gZ8a:Back rootZ8 tZ8a 44 2 4:=
  (back (by unfold Three; decide +kernel))
def tZ8b:Shape:= ⟨979771007352268800,3837775108336819200,13003539859604275200⟩
theorem fZ8b:Front rootZ8 vZ8 tZ8b 44 2 7:=
  (front (by unfold Three; decide +kernel))
theorem gZ8b:Back rootZ8 tZ8b 1 2 4:=
  (back (by unfold Three; decide +kernel))
theorem checkZ8 (ha:Ray a):PairCheck rootZ8 vZ8 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootZ8 45 9 z ≤ dot vZ8 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 45 at hb
  change x.j + y.j ≤ 9 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  by_cases h:x.b ≤ 43
  · exact pair fZ8a gZ8a hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fZ8b gZ8b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packZ8:Packing rootZ8 vZ8:=
  ⟨checkZ8 (Or.inl rfl),checkZ8 (Or.inr (Or.inl rfl)),checkZ8 (Or.inr (Or.inr rfl))⟩
end
end Koala6979.Solve12.Packs
