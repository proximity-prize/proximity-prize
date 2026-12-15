import ProximityPrize.SubmissionLower.Pack86
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
namespace Koala6979.Solve12.Packs
noncomputable section
open K1_13 (Shape InBox)
open Proof07 (dot Packing PairCheck)
variable {a:Shape}
def vY143_55:Shape:= ⟨645546951002450534400,3813371483065643980800,49893566780591308800⟩
def rootY143_55:Shape:= ⟨143,55,17⟩
def tY143_55al:Shape:= ⟨6446967820480750934,77604251451575500800,241622329218016896000⟩
theorem fY143_55al:Front rootY143_55 vY143_55 tY143_55al 90 2 27:=
  (Front.join 14
    (Front.join 8
    (Front.join 5
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
    (Front.join 21
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY143_55al:Back rootY143_55 tY143_55al 142 2 27:=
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
def tY143_55ahl:Shape:= ⟨6446967820480750934,77604251451575500800,241622329218016896000⟩
theorem fY143_55ahl:Front rootY143_55 vY143_55 tY143_55ahl 90 28 40:=
  (front (by unfold Three; decide +kernel))
theorem gY143_55ahl:Back rootY143_55 tY143_55ahl 142 2 27:=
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
def tY143_55ahh:Shape:= ⟨2865873228782361600,77604251451575500800,241622329218016896000⟩
theorem fY143_55ahh:Front rootY143_55 vY143_55 tY143_55ahh 90 41 53:=
  (Front.join 47
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
theorem gY143_55ahh:Back rootY143_55 tY143_55ahh 142 2 14:=
  (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
def tY143_55bl:Shape:= ⟨6446967820480750934,33622290761606946134,101396544885469798400⟩
theorem fY143_55bl:Front rootY143_55 vY143_55 tY143_55bl 142 2 27:=
  (front (by unfold Three; decide +kernel))
theorem gY143_55bl:Back rootY143_55 tY143_55bl 52 2 27:=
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
def tY143_55bhl:Shape:= ⟨6446967820480750934,33622290761606946134,101396544885469798400⟩
theorem fY143_55bhl:Front rootY143_55 vY143_55 tY143_55bhl 142 28 40:=
  (front (by unfold Three; decide +kernel))
theorem gY143_55bhl:Back rootY143_55 tY143_55bhl 52 2 27:=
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
def tY143_55bhh:Shape:= ⟨2865873228782361600,29068799369269708800,91199520984769920000⟩
theorem fY143_55bhh:Front rootY143_55 vY143_55 tY143_55bhh 142 41 53:=
  (Front.join 47
    (front (by unfold Three; decide +kernel))
    (Front.join 50
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY143_55bhh:Back rootY143_55 tY143_55bhh 52 2 14:=
  (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
theorem checkY143_55 (ha:Ray a):PairCheck rootY143_55 vY143_55 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY143_55 143 55 z ≤ dot vY143_55 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 143 at hb
  change x.j + y.j ≤ 55 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  by_cases h:x.b ≤ 90
  · by_cases hY143_55a :x.j ≤ 27
    · exact pair fY143_55al gY143_55al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY143_55ah :x.j ≤ 40
      · exact pair fY143_55ahl gY143_55ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY143_55ahh gY143_55ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY143_55b :x.j ≤ 27
    · exact pair fY143_55bl gY143_55bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY143_55bh :x.j ≤ 40
      · exact pair fY143_55bhl gY143_55bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY143_55bhh gY143_55bhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY143_55:Packing rootY143_55 vY143_55:=
  ⟨checkY143_55 (Or.inl rfl),checkY143_55 (Or.inr (Or.inl rfl)),checkY143_55 (Or.inr (Or.inr rfl))⟩
end
end Koala6979.Solve12.Packs
