import ProximityPrize.SubmissionLower.Pack86
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
namespace Koala6979.Solve12.Packs
noncomputable section
open K1_13 (Shape InBox)
open Proof07 (dot Packing PairCheck)
variable {a:Shape}
def vY129_55:Shape:= ⟨645546951002450534400,3467112653314953676800,45744001512966144000⟩
def rootY129_55:Shape:= ⟨129,55,17⟩
def tY129_55al:Shape:= ⟨6446967820480750934,70054292238772377600,218223225715067366400⟩
theorem fY129_55al:Front rootY129_55 vY129_55 tY129_55al 90 2 27:=
  (Front.join 14
    (Front.join 8
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 21
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY129_55al:Back rootY129_55 tY129_55al 128 2 27:=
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
def tY129_55ahl:Shape:= ⟨6446967820480750934,70054292238772377600,218223225715067366400⟩
theorem fY129_55ahl:Front rootY129_55 vY129_55 tY129_55ahl 90 28 40:=
  (Front.join 34
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
theorem gY129_55ahl:Back rootY129_55 tY129_55ahl 128 2 27:=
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
def tY129_55ahh:Shape:= ⟨2865873228782361600,70054292238772377600,218223225715067366400⟩
theorem fY129_55ahh:Front rootY129_55 vY129_55 tY129_55ahh 90 41 53:=
  (Front.join 47
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
theorem gY129_55ahh:Back rootY129_55 tY129_55ahh 128 2 14:=
  (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
def tY129_55bl:Shape:= ⟨6446967820480750934,26971018623069883734,81340270153356800000⟩
theorem fY129_55bl:Front rootY129_55 vY129_55 tY129_55bl 128 2 27:=
  (front (by unfold Three; decide +kernel))
theorem gY129_55bl:Back rootY129_55 tY129_55bl 38 2 27:=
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
def tY129_55bhl:Shape:= ⟨6446967820480750934,26971018623069883734,81340270153356800000⟩
theorem fY129_55bhl:Front rootY129_55 vY129_55 tY129_55bhl 128 28 40:=
  (front (by unfold Three; decide +kernel))
theorem gY129_55bhl:Back rootY129_55 tY129_55bhl 38 2 27:=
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
def tY129_55bhh:Shape:= ⟨2865873228782361600,21518840156466585600,67800417481820390400⟩
theorem fY129_55bhh:Front rootY129_55 vY129_55 tY129_55bhh 128 41 53:=
  (Front.join 47
    (front (by unfold Three; decide +kernel))
    (Front.join 50
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY129_55bhh:Back rootY129_55 tY129_55bhh 38 2 14:=
  (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
theorem checkY129_55 (ha:Ray a):PairCheck rootY129_55 vY129_55 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY129_55 129 55 z ≤ dot vY129_55 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 129 at hb
  change x.j + y.j ≤ 55 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  by_cases h:x.b ≤ 90
  · by_cases hY129_55a :x.j ≤ 27
    · exact pair fY129_55al gY129_55al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY129_55ah :x.j ≤ 40
      · exact pair fY129_55ahl gY129_55ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY129_55ahh gY129_55ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY129_55b :x.j ≤ 27
    · exact pair fY129_55bl gY129_55bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY129_55bh :x.j ≤ 40
      · exact pair fY129_55bhl gY129_55bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY129_55bhh gY129_55bhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY129_55:Packing rootY129_55 vY129_55:=
  ⟨checkY129_55 (Or.inl rfl),checkY129_55 (Or.inr (Or.inl rfl)),checkY129_55 (Or.inr (Or.inr rfl))⟩
end
end Koala6979.Solve12.Packs
