import ProximityPrize.SubmissionLower.Solve12Pack
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
namespace Koala6979.Solve12.Packs
noncomputable section
open K1_13 (Shape InBox)
open Proof07 (dot Packing PairCheck)
variable {a:Shape}
def vA04:Shape:= ⟨309447976663521792000,3155686851718378882063,20229105672269568000⟩
def rootA04:Shape:= ⟨85,36,12⟩
def tA04a:Shape:= ⟨4298234788440473600,46325848998533990400,144683186134368844800⟩
theorem fA04a:Front rootA04 vA04 tA04a 83 2 34:=
  (Front.join 18
    (Front.join 10
    (Front.join 6
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 14
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
    (Front.join 26
    (Front.join 22
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 30
    (Front.join 28
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 32
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))))
theorem gA04a:Back rootA04 tA04a 84 2 18:=
  (Back.join 10
    (Back.join 6
    (Back.join 4
    (back (by unfold Three; decide +kernel))
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 8
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 14
    (Back.join 12
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 16
    (back (by unfold Three; decide +kernel))
    (Back.join 17
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))))
def tA04b:Shape:= ⟨4298234788440473600,15809513379558604800,47919333320295654400⟩
theorem fA04b:Front rootA04 vA04 tA04b 84 2 34:=
  (Front.join 18
    (front (by unfold Three; decide +kernel))
    (Front.join 26
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gA04b:Back rootA04 tA04b 1 2 18:=
  (Back.join 10
    (Back.join 6
    (Back.join 4
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 14
    (back (by unfold Three; decide +kernel))
    (Back.join 16
    (back (by unfold Three; decide +kernel))
    (Back.join 17
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))))
theorem checkA04 (ha:Ray a):PairCheck rootA04 vA04 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootA04 85 36 z ≤ dot vA04 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 85 at hb
  change x.j + y.j ≤ 36 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  by_cases h:x.b ≤ 83
  · exact pair fA04a gA04a hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fA04b gA04b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packA04:Packing rootA04 vA04:=
  ⟨checkA04 (Or.inl rfl),checkA04 (Or.inr (Or.inl rfl)),checkA04 (Or.inr (Or.inr rfl))⟩
end
end Koala6979.Solve12.Packs
