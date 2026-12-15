import ProximityPrize.SubmissionLower.Pack86
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
namespace Koala6979.Solve12.Packs
noncomputable section
open K1_13 (Shape InBox)
open Proof07 (dot Packing PairCheck)
variable {a:Shape}
def vY121_61:Shape:= ⟨803131929706738176000,3687962082565240627200,42780026321805312000⟩
def rootY121_61:Shape:= ⟨121,61,19⟩
def tY121_61al:Shape:= ⟨7163232505033175040,67022623886088314880,204852309427667635200⟩
theorem fY121_61al:Front rootY121_61 vY121_61 tY121_61al 90 2 30:=
  (Front.join 16
    (Front.join 9
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 23
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY121_61al:Back rootY121_61 tY121_61al 120 2 30:=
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
def tY121_61ahl:Shape:= ⟨7163232505033175040,67022623886088314880,204852309427667635200⟩
theorem fY121_61ahl:Front rootY121_61 vY121_61 tY121_61ahl 90 31 45:=
  (Front.join 38
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
theorem gY121_61ahl:Back rootY121_61 tY121_61ahl 120 2 30:=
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
def tY121_61ahh:Shape:= ⟨3582031125505044480,65740029831456307200,204852309427667635200⟩
theorem fY121_61ahh:Front rootY121_61 vY121_61 tY121_61ahh 90 46 59:=
  (Front.join 52
    (front (by unfold Three; decide +kernel))
    (Front.join 56
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY121_61ahh:Back rootY121_61 tY121_61ahh 120 2 15:=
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
def tY121_61bl:Shape:= ⟨7163232505033175040,25821636300704655360,77812077659572515840⟩
theorem fY121_61bl:Front rootY121_61 vY121_61 tY121_61bl 120 2 30:=
  (front (by unfold Three; decide +kernel))
theorem gY121_61bl:Back rootY121_61 tY121_61bl 30 2 30:=
  (Back.join 16
    (Back.join 9
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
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
def tY121_61bhl:Shape:= ⟨7163232505033175040,25821636300704655360,77812077659572515840⟩
theorem fY121_61bhl:Front rootY121_61 vY121_61 tY121_61bhl 120 31 45:=
  (front (by unfold Three; decide +kernel))
theorem gY121_61bhl:Back rootY121_61 tY121_61bhl 30 2 30:=
  (Back.join 16
    (Back.join 9
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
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
def tY121_61bhh:Shape:= ⟨3582031125505044480,18824590257647708160,57190063635921346560⟩
theorem fY121_61bhh:Front rootY121_61 vY121_61 tY121_61bhh 120 46 59:=
  (Front.join 52
    (front (by unfold Three; decide +kernel))
    (Front.join 56
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY121_61bhh:Back rootY121_61 tY121_61bhh 30 2 15:=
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
theorem checkY121_61 (ha:Ray a):PairCheck rootY121_61 vY121_61 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY121_61 121 61 z ≤ dot vY121_61 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 121 at hb
  change x.j + y.j ≤ 61 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  by_cases h:x.b ≤ 90
  · by_cases hY121_61a :x.j ≤ 30
    · exact pair fY121_61al gY121_61al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY121_61ah :x.j ≤ 45
      · exact pair fY121_61ahl gY121_61ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY121_61ahh gY121_61ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY121_61b :x.j ≤ 30
    · exact pair fY121_61bl gY121_61bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY121_61bh :x.j ≤ 45
      · exact pair fY121_61bhl gY121_61bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY121_61bhh gY121_61bhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY121_61:Packing rootY121_61 vY121_61:=
  ⟨checkY121_61 (Or.inl rfl),checkY121_61 (Or.inr (Or.inl rfl)),checkY121_61 (Or.inr (Or.inr rfl))⟩
end
end Koala6979.Solve12.Packs
