import ProximityPrize.SubmissionLower.Pack86
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
namespace Koala6979.Solve12.Packs
noncomputable section
open K1_13 (Shape InBox)
open Proof07 (dot Packing PairCheck)
variable {a:Shape}
def vY128_61:Shape:= ⟨803131929706738176000,3881147762910691584000,44854808955617894400⟩
def rootY128_61:Shape:= ⟨128,61,19⟩
def tY128_61al:Shape:= ⟨7163232505033175040,70349967439598423040,216551861179142400000⟩
theorem fY128_61al:Front rootY128_61 vY128_61 tY128_61al 90 2 30:=
  (Front.join 16
    (Front.join 9
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 23
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY128_61al:Back rootY128_61 tY128_61al 127 2 30:=
  (Back.join 16
    (Back.join 9
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (Back.join 7
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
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
def tY128_61ahl:Shape:= ⟨7163232505033175040,70349967439598423040,216551861179142400000⟩
theorem fY128_61ahl:Front rootY128_61 vY128_61 tY128_61ahl 90 31 45:=
  (Front.join 38
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
theorem gY128_61ahl:Back rootY128_61 tY128_61ahl 127 2 30:=
  (Back.join 16
    (Back.join 9
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (Back.join 7
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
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
def tY128_61ahh:Shape:= ⟨3582031125505044480,69515009437857868800,216551861179142400000⟩
theorem fY128_61ahh:Front rootY128_61 vY128_61 tY128_61ahh 90 46 59:=
  (Front.join 52
    (front (by unfold Three; decide +kernel))
    (Front.join 56
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY128_61ahh:Back rootY128_61 tY128_61ahh 127 2 15:=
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
def tY128_61bl:Shape:= ⟨7163232505033175040,27569836037325603840,83080827755587584000⟩
theorem fY128_61bl:Front rootY128_61 vY128_61 tY128_61bl 127 2 30:=
  (front (by unfold Three; decide +kernel))
theorem gY128_61bl:Back rootY128_61 tY128_61bl 37 2 30:=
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
    (back (by unfold Three; decide +kernel)))
    (Back.join 29
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))))
def tY128_61bhl:Shape:= ⟨7163232505033175040,27569836037325603840,83080827755587584000⟩
theorem fY128_61bhl:Front rootY128_61 vY128_61 tY128_61bhl 127 31 45:=
  (front (by unfold Three; decide +kernel))
theorem gY128_61bhl:Back rootY128_61 tY128_61bhl 37 2 30:=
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
    (back (by unfold Three; decide +kernel)))
    (Back.join 29
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))))
def tY128_61bhh:Shape:= ⟨3582031125505044480,22136566452983623680,67218204706780723200⟩
theorem fY128_61bhh:Front rootY128_61 vY128_61 tY128_61bhh 127 46 59:=
  (Front.join 52
    (front (by unfold Three; decide +kernel))
    (Front.join 56
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY128_61bhh:Back rootY128_61 tY128_61bhh 37 2 15:=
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
theorem checkY128_61 (ha:Ray a):PairCheck rootY128_61 vY128_61 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY128_61 128 61 z ≤ dot vY128_61 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 128 at hb
  change x.j + y.j ≤ 61 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  by_cases h:x.b ≤ 90
  · by_cases hY128_61a :x.j ≤ 30
    · exact pair fY128_61al gY128_61al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY128_61ah :x.j ≤ 45
      · exact pair fY128_61ahl gY128_61ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY128_61ahh gY128_61ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY128_61b :x.j ≤ 30
    · exact pair fY128_61bl gY128_61bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY128_61bh :x.j ≤ 45
      · exact pair fY128_61bhl gY128_61bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY128_61bhh gY128_61bhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY128_61:Packing rootY128_61 vY128_61:=
  ⟨checkY128_61 (Or.inl rfl),checkY128_61 (Or.inr (Or.inl rfl)),checkY128_61 (Or.inr (Or.inr rfl))⟩
end
end Koala6979.Solve12.Packs
