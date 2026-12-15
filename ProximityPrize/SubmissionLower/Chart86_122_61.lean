import ProximityPrize.SubmissionLower.Pack86
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
namespace Koala6979.Solve12.Packs
noncomputable section
open K1_13 (Shape InBox)
open Proof07 (dot Packing PairCheck)
variable {a:Shape}
def vY122_61:Shape:= ⟨803131929706738176000,3715560036900305049600,43076423840921395200⟩
def rootY122_61:Shape:= ⟨122,61,19⟩
def tY122_61al:Shape:= ⟨7163232505033175040,67497958679446901760,206523673963592601600⟩
theorem fY122_61al:Front rootY122_61 vY122_61 tY122_61al 90 2 30:=
  (Front.join 16
    (Front.join 9
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 23
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY122_61al:Back rootY122_61 tY122_61al 121 2 30:=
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
def tY122_61ahl:Shape:= ⟨7163232505033175040,67497958679446901760,206523673963592601600⟩
theorem fY122_61ahl:Front rootY122_61 vY122_61 tY122_61ahl 90 31 45:=
  (Front.join 38
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
theorem gY122_61ahl:Back rootY122_61 tY122_61ahl 121 2 30:=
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
def tY122_61ahh:Shape:= ⟨3582031125505044480,66279312632370816000,206523673963592601600⟩
theorem fY122_61ahh:Front rootY122_61 vY122_61 tY122_61ahh 90 46 59:=
  (Front.join 52
    (front (by unfold Three; decide +kernel))
    (Front.join 56
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY122_61ahh:Back rootY122_61 tY122_61ahh 121 2 15:=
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
def tY122_61bl:Shape:= ⟨7163232505033175040,25821636300704655360,77812077659572515840⟩
theorem fY122_61bl:Front rootY122_61 vY122_61 tY122_61bl 121 2 30:=
  (front (by unfold Three; decide +kernel))
theorem gY122_61bl:Back rootY122_61 tY122_61bl 31 2 30:=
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
def tY122_61bhl:Shape:= ⟨7163232505033175040,25821636300704655360,77812077659572515840⟩
theorem fY122_61bhl:Front rootY122_61 vY122_61 tY122_61bhl 121 31 45:=
  (front (by unfold Three; decide +kernel))
theorem gY122_61bhl:Back rootY122_61 tY122_61bhl 31 2 30:=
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
def tY122_61bhh:Shape:= ⟨3582031125505044480,19297729714124267520,58622655217472686080⟩
theorem fY122_61bhh:Front rootY122_61 vY122_61 tY122_61bhh 121 46 59:=
  (Front.join 52
    (front (by unfold Three; decide +kernel))
    (Front.join 56
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY122_61bhh:Back rootY122_61 tY122_61bhh 31 2 15:=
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
theorem checkY122_61 (ha:Ray a):PairCheck rootY122_61 vY122_61 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY122_61 122 61 z ≤ dot vY122_61 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 122 at hb
  change x.j + y.j ≤ 61 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  by_cases h:x.b ≤ 90
  · by_cases hY122_61a :x.j ≤ 30
    · exact pair fY122_61al gY122_61al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY122_61ah :x.j ≤ 45
      · exact pair fY122_61ahl gY122_61ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY122_61ahh gY122_61ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY122_61b :x.j ≤ 30
    · exact pair fY122_61bl gY122_61bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY122_61bh :x.j ≤ 45
      · exact pair fY122_61bhl gY122_61bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY122_61bhh gY122_61bhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY122_61:Packing rootY122_61 vY122_61:=
  ⟨checkY122_61 (Or.inl rfl),checkY122_61 (Or.inr (Or.inl rfl)),checkY122_61 (Or.inr (Or.inr rfl))⟩
end
end Koala6979.Solve12.Packs
