import ProximityPrize.SubmissionLower.Pack86
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
namespace Koala6979.Solve12.Packs
noncomputable section
open K1_13 (Shape InBox)
open Proof07 (dot Packing PairCheck)
variable {a:Shape}
def vY122_55:Shape:= ⟨645546951002450534400,3293983238439608524800,43669218879153561600⟩
def rootY122_55:Shape:= ⟨122,55,17⟩
def tY122_55al:Shape:= ⟨6446967820480750934,66403560587253896534,206523673963592601600⟩
theorem fY122_55al:Front rootY122_55 vY122_55 tY122_55al 90 2 27:=
  (Front.join 14
    (Front.join 8
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 21
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY122_55al:Back rootY122_55 tY122_55al 121 2 27:=
  (Back.join 14
    (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 21
    (Back.join 18
    (Back.join 16
    (back (by unfold Three; decide +kernel))
    (Back.join 17
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 20
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 24
    (Back.join 23
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 26
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))))
def tY122_55ahl:Shape:= ⟨6446967820480750934,66403560587253896534,206523673963592601600⟩
theorem fY122_55ahl:Front rootY122_55 vY122_55 tY122_55ahl 90 28 40:=
  (Front.join 34
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
theorem gY122_55ahl:Back rootY122_55 tY122_55ahl 121 2 27:=
  (Back.join 14
    (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 21
    (Back.join 18
    (Back.join 16
    (back (by unfold Three; decide +kernel))
    (Back.join 17
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 20
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 24
    (Back.join 23
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 26
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))))
def tY122_55ahh:Shape:= ⟨2865873228782361600,66279312632370816000,206523673963592601600⟩
theorem fY122_55ahh:Front rootY122_55 vY122_55 tY122_55ahh 90 41 53:=
  (Front.join 47
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
theorem gY122_55ahh:Back rootY122_55 tY122_55ahh 121 2 14:=
  (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
def tY122_55bl:Shape:= ⟨6446967820480750934,23645382553801352534,71312132787300300800⟩
theorem fY122_55bl:Front rootY122_55 vY122_55 tY122_55bl 121 2 27:=
  (front (by unfold Three; decide +kernel))
theorem gY122_55bl:Back rootY122_55 tY122_55bl 31 2 27:=
  (Back.join 14
    (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 21
    (Back.join 18
    (Back.join 16
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 20
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 24
    (Back.join 23
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 26
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))))
def tY122_55bhl:Shape:= ⟨6446967820480750934,23645382553801352534,71312132787300300800⟩
theorem fY122_55bhl:Front rootY122_55 vY122_55 tY122_55bhl 121 28 40:=
  (front (by unfold Three; decide +kernel))
theorem gY122_55bhl:Back rootY122_55 tY122_55bhl 31 2 27:=
  (Back.join 14
    (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 21
    (Back.join 18
    (Back.join 16
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 20
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 24
    (Back.join 23
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 26
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))))
def tY122_55bhh:Shape:= ⟨2865873228782361600,18174645287838643200,56100865730345625600⟩
theorem fY122_55bhh:Front rootY122_55 vY122_55 tY122_55bhh 121 41 53:=
  (Front.join 47
    (front (by unfold Three; decide +kernel))
    (Front.join 50
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY122_55bhh:Back rootY122_55 tY122_55bhh 31 2 14:=
  (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
theorem checkY122_55 (ha:Ray a):PairCheck rootY122_55 vY122_55 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY122_55 122 55 z ≤ dot vY122_55 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 122 at hb
  change x.j + y.j ≤ 55 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  by_cases h:x.b ≤ 90
  · by_cases hY122_55a :x.j ≤ 27
    · exact pair fY122_55al gY122_55al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY122_55ah :x.j ≤ 40
      · exact pair fY122_55ahl gY122_55ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY122_55ahh gY122_55ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY122_55b :x.j ≤ 27
    · exact pair fY122_55bl gY122_55bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY122_55bh :x.j ≤ 40
      · exact pair fY122_55bhl gY122_55bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY122_55bhh gY122_55bhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY122_55:Packing rootY122_55 vY122_55:=
  ⟨checkY122_55 (Or.inl rfl),checkY122_55 (Or.inr (Or.inl rfl)),checkY122_55 (Or.inr (Or.inr rfl))⟩
end
end Koala6979.Solve12.Packs
