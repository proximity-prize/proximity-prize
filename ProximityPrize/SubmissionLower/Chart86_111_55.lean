import ProximityPrize.SubmissionLower.Pack86
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
namespace Koala6979.Solve12.Packs
noncomputable section
open K1_13 (Shape InBox)
open Proof07 (dot Packing PairCheck)
variable {a:Shape}
def vY111_55:Shape:= ⟨645546951002450534400,3021922729349780428800,40408846168876646400⟩
def rootY111_55:Shape:= ⟨111,55,17⟩
def tY111_55al:Shape:= ⟨6446967820480750934,61177561049831918934,188138664068417971200⟩
theorem fY111_55al:Front rootY111_55 vY111_55 tY111_55al 90 2 27:=
  (Front.join 14
    (Front.join 8
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 21
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY111_55al:Back rootY111_55 tY111_55al 110 2 27:=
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
def tY111_55ahl:Shape:= ⟨6446967820480750934,61177561049831918934,188138664068417971200⟩
theorem fY111_55ahl:Front rootY111_55 vY111_55 tY111_55ahl 90 28 40:=
  (Front.join 34
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
theorem gY111_55ahl:Back rootY111_55 tY111_55ahl 110 2 27:=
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
def tY111_55ahh:Shape:= ⟨2865873228782361600,60347201822311219200,188138664068417971200⟩
theorem fY111_55ahh:Front rootY111_55 vY111_55 tY111_55ahh 90 41 53:=
  (Front.join 47
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
theorem gY111_55ahh:Back rootY111_55 tY111_55ahh 110 2 14:=
  (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
def tY111_55bl:Shape:= ⟨6446967820480750934,23322760271330969600,70339386975478340267⟩
theorem fY111_55bl:Front rootY111_55 vY111_55 tY111_55bl 110 2 27:=
  (front (by unfold Three; decide +kernel))
theorem gY111_55bl:Back rootY111_55 tY111_55bl 20 2 27:=
  (Back.join 14
    (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 21
    (Back.join 18
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 24
    (back (by unfold Three; decide +kernel))
    (Back.join 26
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))))
def tY111_55bhl:Shape:= ⟨6446967820480750934,23322760271330969600,70339386975478340267⟩
theorem fY111_55bhl:Front rootY111_55 vY111_55 tY111_55bhl 110 28 40:=
  (front (by unfold Three; decide +kernel))
theorem gY111_55bhl:Back rootY111_55 tY111_55bhl 20 2 27:=
  (Back.join 14
    (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 21
    (Back.join 18
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 24
    (back (by unfold Three; decide +kernel))
    (Back.join 26
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))))
def tY111_55bhh:Shape:= ⟨2865873228782361600,12982185619447641600,39693724300697011200⟩
theorem fY111_55bhh:Front rootY111_55 vY111_55 tY111_55bhh 110 41 53:=
  (Front.join 47
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
theorem gY111_55bhh:Back rootY111_55 tY111_55bhh 20 2 14:=
  (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
theorem checkY111_55 (ha:Ray a):PairCheck rootY111_55 vY111_55 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY111_55 111 55 z ≤ dot vY111_55 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 111 at hb
  change x.j + y.j ≤ 55 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  by_cases h:x.b ≤ 90
  · by_cases hY111_55a :x.j ≤ 27
    · exact pair fY111_55al gY111_55al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY111_55ah :x.j ≤ 40
      · exact pair fY111_55ahl gY111_55ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY111_55ahh gY111_55ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY111_55b :x.j ≤ 27
    · exact pair fY111_55bl gY111_55bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY111_55bh :x.j ≤ 40
      · exact pair fY111_55bhl gY111_55bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY111_55bhh gY111_55bhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY111_55:Packing rootY111_55 vY111_55:=
  ⟨checkY111_55 (Or.inl rfl),checkY111_55 (Or.inr (Or.inl rfl)),checkY111_55 (Or.inr (Or.inr rfl))⟩
end
end Koala6979.Solve12.Packs
