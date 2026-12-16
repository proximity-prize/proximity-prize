import ProximityPrize.SubmissionLower.Pack86
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
namespace Koala6979.Solve12.Packs
noncomputable section
open K1_13 (Shape InBox)
open Proof07 (dot Packing PairCheck)
variable {a:Shape}
def vY141_55:Shape:= ⟨645546951002450534400,3763905935958402508800,49300771742359142400⟩
def rootY141_55:Shape:= ⟨141,55,17⟩
def tY141_55al:Shape:= ⟨6446967820480750934,76525685849746483200,238279600146166963200⟩
theorem fY141_55al:Front rootY141_55 vY141_55 tY141_55al 90 2 27:=
  (Front.join 14
    (Front.join 8
    (Front.join 5
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
    (Front.join 21
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY141_55al:Back rootY141_55 tY141_55al 140 2 27:=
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
def tY141_55ahl:Shape:= ⟨6446967820480750934,76525685849746483200,238279600146166963200⟩
theorem fY141_55ahl:Front rootY141_55 vY141_55 tY141_55ahl 90 28 40:=
  (front (by unfold Three; decide +kernel))
theorem gY141_55ahl:Back rootY141_55 tY141_55ahl 140 2 27:=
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
def tY141_55ahh:Shape:= ⟨2865873228782361600,76525685849746483200,238279600146166963200⟩
theorem fY141_55ahh:Front rootY141_55 vY141_55 tY141_55ahh 90 41 53:=
  (Front.join 47
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
theorem gY141_55ahh:Back rootY141_55 tY141_55ahh 140 2 14:=
  (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
def tY141_55bl:Shape:= ⟨6446967820480750934,32672109027530222934,98531362780882227200⟩
theorem fY141_55bl:Front rootY141_55 vY141_55 tY141_55bl 140 2 27:=
  (front (by unfold Three; decide +kernel))
theorem gY141_55bl:Back rootY141_55 tY141_55bl 50 2 27:=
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
def tY141_55bhl:Shape:= ⟨6446967820480750934,32672109027530222934,98531362780882227200⟩
theorem fY141_55bhl:Front rootY141_55 vY141_55 tY141_55bhl 140 28 40:=
  (front (by unfold Three; decide +kernel))
theorem gY141_55bhl:Back rootY141_55 tY141_55bhl 50 2 27:=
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
def tY141_55bhh:Shape:= ⟨2865873228782361600,27990233767440691200,87856791912919987200⟩
theorem fY141_55bhh:Front rootY141_55 vY141_55 tY141_55bhh 140 41 53:=
  (Front.join 47
    (front (by unfold Three; decide +kernel))
    (Front.join 50
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY141_55bhh:Back rootY141_55 tY141_55bhh 50 2 14:=
  (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
theorem checkY141_55 (ha:Ray a):PairCheck rootY141_55 vY141_55 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY141_55 141 55 z ≤ dot vY141_55 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 141 at hb
  change x.j + y.j ≤ 55 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  by_cases h:x.b ≤ 90
  · by_cases hY141_55a :x.j ≤ 27
    · exact pair fY141_55al gY141_55al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY141_55ah :x.j ≤ 40
      · exact pair fY141_55ahl gY141_55ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY141_55ahh gY141_55ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY141_55b :x.j ≤ 27
    · exact pair fY141_55bl gY141_55bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY141_55bh :x.j ≤ 40
      · exact pair fY141_55bhl gY141_55bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY141_55bhh gY141_55bhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY141_55:Packing rootY141_55 vY141_55:=
  ⟨checkY141_55 (Or.inl rfl),checkY141_55 (Or.inr (Or.inl rfl)),checkY141_55 (Or.inr (Or.inr rfl))⟩
end
end Koala6979.Solve12.Packs
