import ProximityPrize.SubmissionLower.Solve12Pack
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
namespace Koala6979.Solve12.Packs
noncomputable section
open K1_13 (Shape InBox)
open Proof07 (dot Packing PairCheck)
variable {a:Shape}
def vA00:Shape:= ⟨483507762723553075200,2981627065658347598863,27935434763441510400⟩
def rootA00:Shape:= ⟨127,46,15⟩
def tA00a:Shape:= ⟨5014464603497472000,68975726636943360000,214880496643217433600⟩
theorem fA00a:Front rootA00 vA00 tA00a 90 2 44:=
  (Front.join 23
    (Front.join 12
    (Front.join 7
    (Front.join 4
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
    (Front.join 34
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gA00a:Back rootA00 tA00a 126 2 23:=
  (Back.join 12
    (Back.join 7
    (Back.join 4
    (back (by unfold Three; decide +kernel))
    (Back.join 6
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))
    (Back.join 10
    (Back.join 9
    (Back.join 8
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))
    (Back.join 18
    (Back.join 15
    (Back.join 14
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 17
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 21
    (Back.join 20
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))))
def tA00b:Shape:= ⟨5014464603497472000,23860061220633161143,72129459170088674743⟩
theorem fA00b:Front rootA00 vA00 tA00b 126 2 44:=
  (Front.join 23
    (front (by unfold Three; decide +kernel))
    (Front.join 34
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gA00b:Back rootA00 tA00b 36 2 23:=
  (Back.join 12
    (Back.join 7
    (Back.join 4
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 10
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 18
    (Back.join 15
    (Back.join 14
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 17
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 21
    (Back.join 20
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))))
theorem checkA00 (ha:Ray a):PairCheck rootA00 vA00 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootA00 127 46 z ≤ dot vA00 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 127 at hb
  change x.j + y.j ≤ 46 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  by_cases h:x.b ≤ 90
  · exact pair fA00a gA00a hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fA00b gA00b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packA00:Packing rootA00 vA00:=
  ⟨checkA00 (Or.inl rfl),checkA00 (Or.inr (Or.inl rfl)),checkA00 (Or.inr (Or.inr rfl))⟩
end
end Koala6979.Solve12.Packs
