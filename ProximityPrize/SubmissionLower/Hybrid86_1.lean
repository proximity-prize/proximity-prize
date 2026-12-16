import ProximityPrize.SubmissionLower.Pack86
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
namespace Koala6979.Solve12.Packs
noncomputable section
open K1_13 (Shape InBox)
open Proof07 (dot Packing PairCheck)
variable {a:Shape}
def vZ1:Shape:= ⟨309447976663521792000,3445552023336478208000,23390676581468313600⟩
def rootZ1:Shape:= ⟨101,37,12⟩
def tZ1a:Shape:= ⟨4298234788440473600,54954373813166131200,171425018709168307200⟩
theorem fZ1a:Front rootZ1 vZ1 tZ1a 90 2 35:=
  (Front.join 18
    (front (by unfold Three; decide +kernel))
    (Front.join 27
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gZ1a:Back rootZ1 tZ1a 100 2 18:=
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
def tZ1b:Shape:= ⟨4298234788440473600,15809513379558604800,47919333320295654400⟩
theorem fZ1b:Front rootZ1 vZ1 tZ1b 100 2 35:=
  (Front.join 18
    (front (by unfold Three; decide +kernel))
    (Front.join 27
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gZ1b:Back rootZ1 tZ1b 10 2 18:=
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
theorem checkZ1 (ha:Ray a):PairCheck rootZ1 vZ1 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootZ1 101 37 z ≤ dot vZ1 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 101 at hb
  change x.j + y.j ≤ 37 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  by_cases h:x.b ≤ 90
  · exact pair fZ1a gZ1a hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fZ1b gZ1b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packZ1:Packing rootZ1 vZ1:=
  ⟨checkZ1 (Or.inl rfl),checkZ1 (Or.inr (Or.inl rfl)),checkZ1 (Or.inr (Or.inr rfl))⟩
end
end Koala6979.Solve12.Packs
