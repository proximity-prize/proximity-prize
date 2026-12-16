import ProximityPrize.SubmissionLower.Pack86
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
namespace Koala6979.Solve12.Packs
noncomputable section
open K1_13 (Shape InBox)
open Proof07 (dot Packing PairCheck)
variable {a:Shape}
def vY139_55:Shape:= ⟨645546951002450534400,3714440388851161036800,48707976704126976000⟩
def rootY139_55:Shape:= ⟨139,55,17⟩
def tY139_55al:Shape:= ⟨6446967820480750934,75447120247917465600,234936871074317030400⟩
theorem fY139_55al:Front rootY139_55 vY139_55 tY139_55al 90 2 27:=
  (Front.join 14
    (Front.join 8
    (Front.join 5
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
    (Front.join 21
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY139_55al:Back rootY139_55 tY139_55al 138 2 27:=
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
def tY139_55ahl:Shape:= ⟨6446967820480750934,75447120247917465600,234936871074317030400⟩
theorem fY139_55ahl:Front rootY139_55 vY139_55 tY139_55ahl 90 28 40:=
  (front (by unfold Three; decide +kernel))
theorem gY139_55ahl:Back rootY139_55 tY139_55ahl 138 2 27:=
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
def tY139_55ahh:Shape:= ⟨2865873228782361600,75447120247917465600,234936871074317030400⟩
theorem fY139_55ahh:Front rootY139_55 vY139_55 tY139_55ahh 90 41 53:=
  (Front.join 47
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
theorem gY139_55ahh:Back rootY139_55 tY139_55ahh 138 2 14:=
  (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
def tY139_55bl:Shape:= ⟨6446967820480750934,31721927293453499734,95666180676294656000⟩
theorem fY139_55bl:Front rootY139_55 vY139_55 tY139_55bl 138 2 27:=
  (front (by unfold Three; decide +kernel))
theorem gY139_55bl:Back rootY139_55 tY139_55bl 48 2 27:=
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
def tY139_55bhl:Shape:= ⟨6446967820480750934,31721927293453499734,95666180676294656000⟩
theorem fY139_55bhl:Front rootY139_55 vY139_55 tY139_55bhl 138 28 40:=
  (front (by unfold Three; decide +kernel))
theorem gY139_55bhl:Back rootY139_55 tY139_55bhl 48 2 27:=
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
def tY139_55bhh:Shape:= ⟨2865873228782361600,26911668165611673600,84514062841070054400⟩
theorem fY139_55bhh:Front rootY139_55 vY139_55 tY139_55bhh 138 41 53:=
  (Front.join 47
    (front (by unfold Three; decide +kernel))
    (Front.join 50
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY139_55bhh:Back rootY139_55 tY139_55bhh 48 2 14:=
  (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
theorem checkY139_55 (ha:Ray a):PairCheck rootY139_55 vY139_55 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY139_55 139 55 z ≤ dot vY139_55 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 139 at hb
  change x.j + y.j ≤ 55 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  by_cases h:x.b ≤ 90
  · by_cases hY139_55a :x.j ≤ 27
    · exact pair fY139_55al gY139_55al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY139_55ah :x.j ≤ 40
      · exact pair fY139_55ahl gY139_55ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY139_55ahh gY139_55ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY139_55b :x.j ≤ 27
    · exact pair fY139_55bl gY139_55bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY139_55bh :x.j ≤ 40
      · exact pair fY139_55bhl gY139_55bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY139_55bhh gY139_55bhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY139_55:Packing rootY139_55 vY139_55:=
  ⟨checkY139_55 (Or.inl rfl),checkY139_55 (Or.inr (Or.inl rfl)),checkY139_55 (Or.inr (Or.inr rfl))⟩
end
end Koala6979.Solve12.Packs
