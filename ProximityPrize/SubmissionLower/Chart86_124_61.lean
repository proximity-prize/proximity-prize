import ProximityPrize.SubmissionLower.Pack86
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
namespace Koala6979.Solve12.Packs
noncomputable section
open K1_13 (Shape InBox)
open Proof07 (dot Packing PairCheck)
variable {a:Shape}
def vY124_61:Shape:= ⟨803131929706738176000,3770755945570433894400,43669218879153561600⟩
def rootY124_61:Shape:= ⟨124,61,19⟩
def tY124_61al:Shape:= ⟨7163232505033175040,68448628266164075520,209866403035442534400⟩
theorem fY124_61al:Front rootY124_61 vY124_61 tY124_61al 90 2 30:=
  (Front.join 16
    (Front.join 9
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 23
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY124_61al:Back rootY124_61 tY124_61al 123 2 30:=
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
def tY124_61ahl:Shape:= ⟨7163232505033175040,68448628266164075520,209866403035442534400⟩
theorem fY124_61ahl:Front rootY124_61 vY124_61 tY124_61ahl 90 31 45:=
  (Front.join 38
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
theorem gY124_61ahl:Back rootY124_61 tY124_61ahl 123 2 30:=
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
def tY124_61ahh:Shape:= ⟨3582031125505044480,67357878234199833600,209866403035442534400⟩
theorem fY124_61ahh:Front rootY124_61 vY124_61 tY124_61ahh 90 46 59:=
  (Front.join 52
    (front (by unfold Three; decide +kernel))
    (Front.join 56
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY124_61ahh:Back rootY124_61 tY124_61ahh 123 2 15:=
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
def tY124_61bl:Shape:= ⟨7163232505033175040,25821636300704655360,77812077659572515840⟩
theorem fY124_61bl:Front rootY124_61 vY124_61 tY124_61bl 123 2 30:=
  (front (by unfold Three; decide +kernel))
theorem gY124_61bl:Back rootY124_61 tY124_61bl 33 2 30:=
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
def tY124_61bhl:Shape:= ⟨7163232505033175040,25821636300704655360,77812077659572515840⟩
theorem fY124_61bhl:Front rootY124_61 vY124_61 tY124_61bhl 123 31 45:=
  (front (by unfold Three; decide +kernel))
theorem gY124_61bhl:Back rootY124_61 tY124_61bhl 33 2 30:=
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
def tY124_61bhh:Shape:= ⟨3582031125505044480,20244008627077386240,61487838380575365120⟩
theorem fY124_61bhh:Front rootY124_61 vY124_61 tY124_61bhh 123 46 59:=
  (Front.join 52
    (front (by unfold Three; decide +kernel))
    (Front.join 56
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY124_61bhh:Back rootY124_61 tY124_61bhh 33 2 15:=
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
theorem checkY124_61 (ha:Ray a):PairCheck rootY124_61 vY124_61 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY124_61 124 61 z ≤ dot vY124_61 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 124 at hb
  change x.j + y.j ≤ 61 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  by_cases h:x.b ≤ 90
  · by_cases hY124_61a :x.j ≤ 30
    · exact pair fY124_61al gY124_61al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY124_61ah :x.j ≤ 45
      · exact pair fY124_61ahl gY124_61ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY124_61ahh gY124_61ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY124_61b :x.j ≤ 30
    · exact pair fY124_61bl gY124_61bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY124_61bh :x.j ≤ 45
      · exact pair fY124_61bhl gY124_61bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY124_61bhh gY124_61bhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY124_61:Packing rootY124_61 vY124_61:=
  ⟨checkY124_61 (Or.inl rfl),checkY124_61 (Or.inr (Or.inl rfl)),checkY124_61 (Or.inr (Or.inr rfl))⟩
end
end Koala6979.Solve12.Packs
