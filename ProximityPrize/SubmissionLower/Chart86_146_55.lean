import ProximityPrize.SubmissionLower.Pack86
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
namespace Koala6979.Solve12.Packs
noncomputable section
open K1_13 (Shape InBox)
open Proof07 (dot Packing PairCheck)
variable {a:Shape}
def vY146_55:Shape:= ⟨645546951002450534400,3887569803726506188800,50782759337939558400⟩
def rootY146_55:Shape:= ⟨146,55,17⟩
def tY146_55al:Shape:= ⟨6446967820480750934,79222099854319027200,246636422825791795200⟩
theorem fY146_55al:Front rootY146_55 vY146_55 tY146_55al 90 2 27:=
  (Front.join 14
    (Front.join 8
    (Front.join 5
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
    (Front.join 21
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY146_55al:Back rootY146_55 tY146_55al 145 2 27:=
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
def tY146_55ahl:Shape:= ⟨6446967820480750934,79222099854319027200,246636422825791795200⟩
theorem fY146_55ahl:Front rootY146_55 vY146_55 tY146_55ahl 90 28 40:=
  (front (by unfold Three; decide +kernel))
theorem gY146_55ahl:Back rootY146_55 tY146_55ahl 145 2 27:=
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
def tY146_55ahh:Shape:= ⟨2865873228782361600,79222099854319027200,246636422825791795200⟩
theorem fY146_55ahh:Front rootY146_55 vY146_55 tY146_55ahh 90 41 53:=
  (Front.join 47
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
theorem gY146_55ahh:Back rootY146_55 tY146_55ahh 145 2 14:=
  (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
def tY146_55bl:Shape:= ⟨6446967820480750934,35047563362722030934,105694318042351155200⟩
theorem fY146_55bl:Front rootY146_55 vY146_55 tY146_55bl 145 2 27:=
  (front (by unfold Three; decide +kernel))
theorem gY146_55bl:Back rootY146_55 tY146_55bl 55 2 27:=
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
def tY146_55bhl:Shape:= ⟨6446967820480750934,35047563362722030934,105694318042351155200⟩
theorem fY146_55bhl:Front rootY146_55 vY146_55 tY146_55bhl 145 28 40:=
  (front (by unfold Three; decide +kernel))
theorem gY146_55bhl:Back rootY146_55 tY146_55bhl 55 2 27:=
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
def tY146_55bhh:Shape:= ⟨2865873228782361600,30686647772013235200,96213614592544819200⟩
theorem fY146_55bhh:Front rootY146_55 vY146_55 tY146_55bhh 145 41 53:=
  (Front.join 47
    (front (by unfold Three; decide +kernel))
    (Front.join 50
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY146_55bhh:Back rootY146_55 tY146_55bhh 55 2 14:=
  (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
theorem checkY146_55 (ha:Ray a):PairCheck rootY146_55 vY146_55 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY146_55 146 55 z ≤ dot vY146_55 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 146 at hb
  change x.j + y.j ≤ 55 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  by_cases h:x.b ≤ 90
  · by_cases hY146_55a :x.j ≤ 27
    · exact pair fY146_55al gY146_55al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY146_55ah :x.j ≤ 40
      · exact pair fY146_55ahl gY146_55ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY146_55ahh gY146_55ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY146_55b :x.j ≤ 27
    · exact pair fY146_55bl gY146_55bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY146_55bh :x.j ≤ 40
      · exact pair fY146_55bhl gY146_55bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY146_55bhh gY146_55bhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY146_55:Packing rootY146_55 vY146_55:=
  ⟨checkY146_55 (Or.inl rfl),checkY146_55 (Or.inr (Or.inl rfl)),checkY146_55 (Or.inr (Or.inr rfl))⟩
end
end Koala6979.Solve12.Packs
