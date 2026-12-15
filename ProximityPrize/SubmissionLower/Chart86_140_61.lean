import ProximityPrize.SubmissionLower.Pack86
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
namespace Koala6979.Solve12.Packs
noncomputable section
open K1_13 (Shape InBox)
open Proof07 (dot Packing PairCheck)
variable {a:Shape}
def vY140_61:Shape:= ⟨803131929706738176000,4212323214931464652800,48411579185010892800⟩
def rootY140_61:Shape:= ⟨140,61,19⟩
def tY140_61al:Shape:= ⟨7163232505033175040,76053984959901465600,236608235610241996800⟩
theorem fY140_61al:Front rootY140_61 vY140_61 tY140_61al 90 2 30:=
  (Front.join 16
    (Front.join 9
    (Front.join 5
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
    (Front.join 23
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY140_61al:Back rootY140_61 tY140_61al 139 2 30:=
  (Back.join 16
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
    (back (by unfold Three; decide +kernel))))
    (Back.join 23
    (Back.join 20
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 27
    (Back.join 25
    (back (by unfold Three; decide +kernel))
    (Back.join 26
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 29
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))))
def tY140_61ahl:Shape:= ⟨7163232505033175040,76053984959901465600,236608235610241996800⟩
theorem fY140_61ahl:Front rootY140_61 vY140_61 tY140_61ahl 90 31 45:=
  (front (by unfold Three; decide +kernel))
theorem gY140_61ahl:Back rootY140_61 tY140_61ahl 139 2 30:=
  (Back.join 16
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
    (back (by unfold Three; decide +kernel))))
    (Back.join 23
    (Back.join 20
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 27
    (Back.join 25
    (back (by unfold Three; decide +kernel))
    (Back.join 26
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 29
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))))
def tY140_61ahh:Shape:= ⟨3582031125505044480,75986403048831974400,236608235610241996800⟩
theorem fY140_61ahh:Front rootY140_61 vY140_61 tY140_61ahh 90 46 59:=
  (Front.join 52
    (front (by unfold Three; decide +kernel))
    (Front.join 56
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY140_61ahh:Back rootY140_61 tY140_61ahh 139 2 15:=
  (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 12
    (Back.join 10
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 14
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))
def tY140_61bl:Shape:= ⟨7163232505033175040,33273853557628646400,100271919589226680320⟩
theorem fY140_61bl:Front rootY140_61 vY140_61 tY140_61bl 139 2 30:=
  (front (by unfold Three; decide +kernel))
theorem gY140_61bl:Back rootY140_61 tY140_61bl 49 2 30:=
  (Back.join 16
    (Back.join 9
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (Back.join 7
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 13
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 23
    (Back.join 20
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 27
    (Back.join 25
    (back (by unfold Three; decide +kernel))
    (Back.join 26
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 29
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))))
def tY140_61bhl:Shape:= ⟨7163232505033175040,33273853557628646400,100271919589226680320⟩
theorem fY140_61bhl:Front rootY140_61 vY140_61 tY140_61bhl 139 31 45:=
  (front (by unfold Three; decide +kernel))
theorem gY140_61bhl:Back rootY140_61 tY140_61bhl 49 2 30:=
  (Back.join 16
    (Back.join 9
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (Back.join 7
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 13
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 23
    (Back.join 20
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 27
    (Back.join 25
    (back (by unfold Three; decide +kernel))
    (Back.join 26
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 29
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))))
def tY140_61bhh:Shape:= ⟨3582031125505044480,27814239930702336000,86185427376995020800⟩
theorem fY140_61bhh:Front rootY140_61 vY140_61 tY140_61bhh 139 46 59:=
  (Front.join 52
    (front (by unfold Three; decide +kernel))
    (Front.join 56
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY140_61bhh:Back rootY140_61 tY140_61bhh 49 2 15:=
  (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 12
    (Back.join 10
    (back (by unfold Three; decide +kernel))
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 14
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))
theorem checkY140_61 (ha:Ray a):PairCheck rootY140_61 vY140_61 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY140_61 140 61 z ≤ dot vY140_61 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 140 at hb
  change x.j + y.j ≤ 61 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  by_cases h:x.b ≤ 90
  · by_cases hY140_61a :x.j ≤ 30
    · exact pair fY140_61al gY140_61al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY140_61ah :x.j ≤ 45
      · exact pair fY140_61ahl gY140_61ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY140_61ahh gY140_61ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY140_61b :x.j ≤ 30
    · exact pair fY140_61bl gY140_61bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY140_61bh :x.j ≤ 45
      · exact pair fY140_61bhl gY140_61bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY140_61bhh gY140_61bhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY140_61:Packing rootY140_61 vY140_61:=
  ⟨checkY140_61 (Or.inl rfl),checkY140_61 (Or.inr (Or.inl rfl)),checkY140_61 (Or.inr (Or.inr rfl))⟩
end
end Koala6979.Solve12.Packs
