import ProximityPrize.SubmissionLower.Pack86
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
namespace Koala6979.Solve12.Packs
noncomputable section
open K1_13 (Shape InBox)
open Proof07 (dot Packing PairCheck)
variable {a:Shape}
def vY144_55:Shape:= ⟨645546951002450534400,3838104256619264716800,50189964299707392000⟩
def rootY144_55:Shape:= ⟨144,55,17⟩
def tY144_55al:Shape:= ⟨6446967820480750934,78143534252490009600,243293693753941862400⟩
theorem fY144_55al:Front rootY144_55 vY144_55 tY144_55al 90 2 27:=
  (Front.join 14
    (Front.join 8
    (Front.join 5
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
    (Front.join 21
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY144_55al:Back rootY144_55 tY144_55al 143 2 27:=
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
def tY144_55ahl:Shape:= ⟨6446967820480750934,78143534252490009600,243293693753941862400⟩
theorem fY144_55ahl:Front rootY144_55 vY144_55 tY144_55ahl 90 28 40:=
  (front (by unfold Three; decide +kernel))
theorem gY144_55ahl:Back rootY144_55 tY144_55ahl 143 2 27:=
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
def tY144_55ahh:Shape:= ⟨2865873228782361600,78143534252490009600,243293693753941862400⟩
theorem fY144_55ahh:Front rootY144_55 vY144_55 tY144_55ahh 90 41 53:=
  (Front.join 47
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
theorem gY144_55ahh:Back rootY144_55 tY144_55ahh 143 2 14:=
  (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
def tY144_55bl:Shape:= ⟨6446967820480750934,34097381628645307734,102829135937763584000⟩
theorem fY144_55bl:Front rootY144_55 vY144_55 tY144_55bl 143 2 27:=
  (front (by unfold Three; decide +kernel))
theorem gY144_55bl:Back rootY144_55 tY144_55bl 53 2 27:=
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
def tY144_55bhl:Shape:= ⟨6446967820480750934,34097381628645307734,102829135937763584000⟩
theorem fY144_55bhl:Front rootY144_55 vY144_55 tY144_55bhl 143 28 40:=
  (front (by unfold Three; decide +kernel))
theorem gY144_55bhl:Back rootY144_55 tY144_55bhl 53 2 27:=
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
def tY144_55bhh:Shape:= ⟨2865873228782361600,29608082170184217600,92870885520694886400⟩
theorem fY144_55bhh:Front rootY144_55 vY144_55 tY144_55bhh 143 41 53:=
  (Front.join 47
    (front (by unfold Three; decide +kernel))
    (Front.join 50
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY144_55bhh:Back rootY144_55 tY144_55bhh 53 2 14:=
  (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
theorem checkY144_55 (ha:Ray a):PairCheck rootY144_55 vY144_55 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY144_55 144 55 z ≤ dot vY144_55 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 144 at hb
  change x.j + y.j ≤ 55 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  by_cases h:x.b ≤ 90
  · by_cases hY144_55a :x.j ≤ 27
    · exact pair fY144_55al gY144_55al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY144_55ah :x.j ≤ 40
      · exact pair fY144_55ahl gY144_55ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY144_55ahh gY144_55ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY144_55b :x.j ≤ 27
    · exact pair fY144_55bl gY144_55bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY144_55bh :x.j ≤ 40
      · exact pair fY144_55bhl gY144_55bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY144_55bhh gY144_55bhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY144_55:Packing rootY144_55 vY144_55:=
  ⟨checkY144_55 (Or.inl rfl),checkY144_55 (Or.inr (Or.inl rfl)),checkY144_55 (Or.inr (Or.inr rfl))⟩
end
end Koala6979.Solve12.Packs
