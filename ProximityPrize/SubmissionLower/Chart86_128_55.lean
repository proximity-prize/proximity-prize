import ProximityPrize.SubmissionLower.Pack86
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
namespace Koala6979.Solve12.Packs
noncomputable section
open K1_13 (Shape InBox)
open Proof07 (dot Packing PairCheck)
variable {a:Shape}
def vY128_55:Shape:= ⟨645546951002450534400,3442379879761332940800,45447603993850060800⟩
def rootY128_55:Shape:= ⟨128,55,17⟩
def tY128_55al:Shape:= ⟨6446967820480750934,69515009437857868800,216551861179142400000⟩
theorem fY128_55al:Front rootY128_55 vY128_55 tY128_55al 90 2 27:=
  (Front.join 14
    (Front.join 8
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 21
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY128_55al:Back rootY128_55 tY128_55al 127 2 27:=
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
def tY128_55ahl:Shape:= ⟨6446967820480750934,69515009437857868800,216551861179142400000⟩
theorem fY128_55ahl:Front rootY128_55 vY128_55 tY128_55ahl 90 28 40:=
  (Front.join 34
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
theorem gY128_55ahl:Back rootY128_55 tY128_55ahl 127 2 27:=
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
def tY128_55ahh:Shape:= ⟨2865873228782361600,69515009437857868800,216551861179142400000⟩
theorem fY128_55ahh:Front rootY128_55 vY128_55 tY128_55ahh 90 41 53:=
  (Front.join 47
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
theorem gY128_55ahh:Back rootY128_55 tY128_55ahh 127 2 14:=
  (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
def tY128_55bl:Shape:= ⟨6446967820480750934,26495927756031522134,79907679101063014400⟩
theorem fY128_55bl:Front rootY128_55 vY128_55 tY128_55bl 127 2 27:=
  (front (by unfold Three; decide +kernel))
theorem gY128_55bl:Back rootY128_55 tY128_55bl 37 2 27:=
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
def tY128_55bhl:Shape:= ⟨6446967820480750934,26495927756031522134,79907679101063014400⟩
theorem fY128_55bhl:Front rootY128_55 vY128_55 tY128_55bhl 127 28 40:=
  (front (by unfold Three; decide +kernel))
theorem gY128_55bhl:Back rootY128_55 tY128_55bhl 37 2 27:=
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
def tY128_55bhh:Shape:= ⟨2865873228782361600,21006896016051916800,66129052945895424000⟩
theorem fY128_55bhh:Front rootY128_55 vY128_55 tY128_55bhh 127 41 53:=
  (Front.join 47
    (front (by unfold Three; decide +kernel))
    (Front.join 50
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY128_55bhh:Back rootY128_55 tY128_55bhh 37 2 14:=
  (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
theorem checkY128_55 (ha:Ray a):PairCheck rootY128_55 vY128_55 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY128_55 128 55 z ≤ dot vY128_55 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 128 at hb
  change x.j + y.j ≤ 55 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  by_cases h:x.b ≤ 90
  · by_cases hY128_55a :x.j ≤ 27
    · exact pair fY128_55al gY128_55al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY128_55ah :x.j ≤ 40
      · exact pair fY128_55ahl gY128_55ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY128_55ahh gY128_55ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY128_55b :x.j ≤ 27
    · exact pair fY128_55bl gY128_55bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY128_55bh :x.j ≤ 40
      · exact pair fY128_55bhl gY128_55bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY128_55bhh gY128_55bhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY128_55:Packing rootY128_55 vY128_55:=
  ⟨checkY128_55 (Or.inl rfl),checkY128_55 (Or.inr (Or.inl rfl)),checkY128_55 (Or.inr (Or.inr rfl))⟩
end
end Koala6979.Solve12.Packs
