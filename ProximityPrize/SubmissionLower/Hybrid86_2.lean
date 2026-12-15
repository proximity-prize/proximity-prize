import ProximityPrize.SubmissionLower.Pack86
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
namespace Koala6979.Solve12.Packs
noncomputable section
open K1_13 (Shape InBox)
open Proof07 (dot Packing PairCheck)
variable {a:Shape}
def vZ2:Shape:= ⟨309447976663521792000,3210552023336478208000,24378667490592921600⟩
def rootZ2:Shape:= ⟨106,37,12⟩
def tZ2a:Shape:= ⟨4298234788440473600,57650787817738675200,179781841388793139200⟩
theorem fZ2a:Front rootZ2 vZ2 tZ2a 90 2 35:=
  (Front.join 18
    (front (by unfold Three; decide +kernel))
    (Front.join 27
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gZ2a:Back rootZ2 tZ2a 105 2 18:=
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
def tZ2b:Shape:= ⟨4298234788440473600,15809513379558604800,47919333320295654400⟩
theorem fZ2b:Front rootZ2 vZ2 tZ2b 105 2 35:=
  (Front.join 18
    (front (by unfold Three; decide +kernel))
    (Front.join 27
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gZ2b:Back rootZ2 tZ2b 15 2 18:=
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
theorem checkZ2 (ha:Ray a):PairCheck rootZ2 vZ2 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootZ2 106 37 z ≤ dot vZ2 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 106 at hb
  change x.j + y.j ≤ 37 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  by_cases h:x.b ≤ 90
  · exact pair fZ2a gZ2a hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fZ2b gZ2b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packZ2:Packing rootZ2 vZ2:=
  ⟨checkZ2 (Or.inl rfl),checkZ2 (Or.inr (Or.inl rfl)),checkZ2 (Or.inr (Or.inr rfl))⟩
end
end Koala6979.Solve12.Packs
