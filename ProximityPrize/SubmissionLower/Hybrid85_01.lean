import ProximityPrize.SubmissionLower.Solve12Pack
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
namespace Koala6979.Solve12.Packs
noncomputable section
open K1_13 (Shape InBox)
open Proof07 (dot Packing PairCheck)
variable {a:Shape}
def vA01:Shape:= ⟨260023590321175756800,3205111238060724917263,22007489308693862400⟩
def rootA01:Shape:= ⟨93,34,11⟩
def tA01a:Shape:= ⟨3582031125505044480,50640111405850060800,158054102421768576000⟩
theorem fA01a:Front rootA01 vA01 tA01a 90 2 32:=
  (Front.join 17
    (Front.join 9
    (Front.join 5
    (front (by unfold Three; decide +kernel))
    (Front.join 7
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
    (Front.join 13
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
    (Front.join 25
    (Front.join 21
    (Front.join 19
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 23
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
    (Front.join 29
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))))
theorem gA01a:Back rootA01 tA01a 92 2 17:=
  (Back.join 9
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (Back.join 7
    (back (by unfold Three; decide +kernel))
    (Back.join 8
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))
    (Back.join 13
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 15
    (Back.join 14
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))))
def tA01b:Shape:= ⟨3582031125505044480,13294018546533611520,40444661033301319680⟩
theorem fA01b:Front rootA01 vA01 tA01b 92 2 32:=
  (Front.join 17
    (front (by unfold Three; decide +kernel))
    (Front.join 25
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gA01b:Back rootA01 tA01b 2 2 17:=
  (Back.join 9
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 13
    (back (by unfold Three; decide +kernel))
    (Back.join 15
    (Back.join 14
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))))
theorem checkA01 (ha:Ray a):PairCheck rootA01 vA01 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootA01 93 34 z ≤ dot vA01 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 93 at hb
  change x.j + y.j ≤ 34 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  by_cases h:x.b ≤ 90
  · exact pair fA01a gA01a hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fA01b gA01b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packA01:Packing rootA01 vA01:=
  ⟨checkA01 (Or.inl rfl),checkA01 (Or.inr (Or.inl rfl)),checkA01 (Or.inr (Or.inr rfl))⟩
end
end Koala6979.Solve12.Packs
