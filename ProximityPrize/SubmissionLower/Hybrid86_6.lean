import ProximityPrize.SubmissionLower.Pack86
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
namespace Koala6979.Solve12.Packs
noncomputable section
open K1_13 (Shape InBox)
open Proof07 (dot Packing PairCheck)
variable {a:Shape}
def vZ6:Shape:= ⟨363170134178033356800,3156829865821966643200,22600283854168627200⟩
def rootZ6:Shape:= ⟨98,40,13⟩
def tZ6a:Shape:= ⟨4298234788440473600,53336525410422604800,166410925101393408000⟩
theorem fZ6a:Front rootZ6 vZ6 tZ6a 90 2 38:=
  (Front.join 20
    (front (by unfold Three; decide +kernel))
    (Front.join 29
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gZ6a:Back rootZ6 tZ6a 97 2 20:=
  (Back.join 11
    (Back.join 6
    (Back.join 4
    (back (by unfold Three; decide +kernel))
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 9
    (Back.join 8
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))
    (Back.join 16
    (Back.join 14
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 18
    (Back.join 17
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))))
def tZ6b:Shape:= ⟨4298234788440473600,15809513379558604800,47919333320295654400⟩
theorem fZ6b:Front rootZ6 vZ6 tZ6b 97 2 38:=
  (Front.join 20
    (front (by unfold Three; decide +kernel))
    (Front.join 29
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gZ6b:Back rootZ6 tZ6b 7 2 20:=
  (Back.join 11
    (Back.join 6
    (Back.join 4
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 16
    (Back.join 14
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 18
    (Back.join 17
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))))
theorem checkZ6 (ha:Ray a):PairCheck rootZ6 vZ6 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootZ6 98 40 z ≤ dot vZ6 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 98 at hb
  change x.j + y.j ≤ 40 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  by_cases h:x.b ≤ 90
  · exact pair fZ6a gZ6a hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fZ6b gZ6b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packZ6:Packing rootZ6 vZ6:=
  ⟨checkZ6 (Or.inl rfl),checkZ6 (Or.inr (Or.inl rfl)),checkZ6 (Or.inr (Or.inr rfl))⟩
end
end Koala6979.Solve12.Packs
