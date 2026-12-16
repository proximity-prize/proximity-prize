import ProximityPrize.SubmissionLower.Pack86
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
namespace Koala6979.Solve12.Packs
noncomputable section
open K1_13 (Shape InBox)
open Proof07 (dot Packing PairCheck)
variable {a:Shape}
def vY132_55:Shape:= ⟨645546951002450534400,3541310973975815884800,46633194070314393600⟩
def rootY132_55:Shape:= ⟨132,55,17⟩
def tY132_55al:Shape:= ⟨6446967820480750934,71672140641515904000,223237319322842265600⟩
theorem fY132_55al:Front rootY132_55 vY132_55 tY132_55al 90 2 27:=
  (Front.join 14
    (Front.join 8
    (Front.join 5
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
    (Front.join 21
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY132_55al:Back rootY132_55 tY132_55al 131 2 27:=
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
def tY132_55ahl:Shape:= ⟨6446967820480750934,71672140641515904000,223237319322842265600⟩
theorem fY132_55ahl:Front rootY132_55 vY132_55 tY132_55ahl 90 28 40:=
  (front (by unfold Three; decide +kernel))
theorem gY132_55ahl:Back rootY132_55 tY132_55ahl 131 2 27:=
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
def tY132_55ahh:Shape:= ⟨2865873228782361600,71672140641515904000,223237319322842265600⟩
theorem fY132_55ahh:Front rootY132_55 vY132_55 tY132_55ahh 90 41 53:=
  (Front.join 47
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
theorem gY132_55ahh:Back rootY132_55 tY132_55ahh 131 2 14:=
  (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
def tY132_55bl:Shape:= ⟨6446967820480750934,28396291224184968534,85638043310238156800⟩
theorem fY132_55bl:Front rootY132_55 vY132_55 tY132_55bl 131 2 27:=
  (front (by unfold Three; decide +kernel))
theorem gY132_55bl:Back rootY132_55 tY132_55bl 41 2 27:=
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
def tY132_55bhl:Shape:= ⟨6446967820480750934,28396291224184968534,85638043310238156800⟩
theorem fY132_55bhl:Front rootY132_55 vY132_55 tY132_55bhl 131 28 40:=
  (front (by unfold Three; decide +kernel))
theorem gY132_55bhl:Back rootY132_55 tY132_55bhl 41 2 27:=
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
def tY132_55bhh:Shape:= ⟨2865873228782361600,23136688559210112000,72814511089595289600⟩
theorem fY132_55bhh:Front rootY132_55 vY132_55 tY132_55bhh 131 41 53:=
  (Front.join 47
    (front (by unfold Three; decide +kernel))
    (Front.join 50
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY132_55bhh:Back rootY132_55 tY132_55bhh 41 2 14:=
  (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
theorem checkY132_55 (ha:Ray a):PairCheck rootY132_55 vY132_55 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY132_55 132 55 z ≤ dot vY132_55 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 132 at hb
  change x.j + y.j ≤ 55 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  by_cases h:x.b ≤ 90
  · by_cases hY132_55a :x.j ≤ 27
    · exact pair fY132_55al gY132_55al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY132_55ah :x.j ≤ 40
      · exact pair fY132_55ahl gY132_55ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY132_55ahh gY132_55ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY132_55b :x.j ≤ 27
    · exact pair fY132_55bl gY132_55bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY132_55bh :x.j ≤ 40
      · exact pair fY132_55bhl gY132_55bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY132_55bhh gY132_55bhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY132_55:Packing rootY132_55 vY132_55:=
  ⟨checkY132_55 (Or.inl rfl),checkY132_55 (Or.inr (Or.inl rfl)),checkY132_55 (Or.inr (Or.inr rfl))⟩
end
end Koala6979.Solve12.Packs
