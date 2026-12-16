import ProximityPrize.SubmissionLower.Pack86
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
namespace Koala6979.Solve12.Packs
noncomputable section
open K1_13 (Shape InBox)
open Proof07 (dot Packing PairCheck)
variable {a:Shape}
def vY136_55:Shape:= ⟨645546951002450534400,3640242068190298828800,47818784146778726400⟩
def rootY136_55:Shape:= ⟨136,55,17⟩
def tY136_55al:Shape:= ⟨6446967820480750934,73829271845173939200,229922777466542131200⟩
theorem fY136_55al:Front rootY136_55 vY136_55 tY136_55al 90 2 27:=
  (Front.join 14
    (Front.join 8
    (Front.join 5
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
    (Front.join 21
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY136_55al:Back rootY136_55 tY136_55al 135 2 27:=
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
def tY136_55ahl:Shape:= ⟨6446967820480750934,73829271845173939200,229922777466542131200⟩
theorem fY136_55ahl:Front rootY136_55 vY136_55 tY136_55ahl 90 28 40:=
  (front (by unfold Three; decide +kernel))
theorem gY136_55ahl:Back rootY136_55 tY136_55ahl 135 2 27:=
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
def tY136_55ahh:Shape:= ⟨2865873228782361600,73829271845173939200,229922777466542131200⟩
theorem fY136_55ahh:Front rootY136_55 vY136_55 tY136_55ahh 90 41 53:=
  (Front.join 47
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
theorem gY136_55ahh:Back rootY136_55 tY136_55ahh 135 2 14:=
  (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
def tY136_55bl:Shape:= ⟨6446967820480750934,30296654692338414934,91368407519413299200⟩
theorem fY136_55bl:Front rootY136_55 vY136_55 tY136_55bl 135 2 27:=
  (front (by unfold Three; decide +kernel))
theorem gY136_55bl:Back rootY136_55 tY136_55bl 45 2 27:=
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
def tY136_55bhl:Shape:= ⟨6446967820480750934,30296654692338414934,91368407519413299200⟩
theorem fY136_55bhl:Front rootY136_55 vY136_55 tY136_55bhl 135 28 40:=
  (front (by unfold Three; decide +kernel))
theorem gY136_55bhl:Back rootY136_55 tY136_55bhl 45 2 27:=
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
def tY136_55bhh:Shape:= ⟨2865873228782361600,25293819762868147200,79499969233295155200⟩
theorem fY136_55bhh:Front rootY136_55 vY136_55 tY136_55bhh 135 41 53:=
  (Front.join 47
    (front (by unfold Three; decide +kernel))
    (Front.join 50
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY136_55bhh:Back rootY136_55 tY136_55bhh 45 2 14:=
  (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
theorem checkY136_55 (ha:Ray a):PairCheck rootY136_55 vY136_55 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY136_55 136 55 z ≤ dot vY136_55 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 136 at hb
  change x.j + y.j ≤ 55 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  by_cases h:x.b ≤ 90
  · by_cases hY136_55a :x.j ≤ 27
    · exact pair fY136_55al gY136_55al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY136_55ah :x.j ≤ 40
      · exact pair fY136_55ahl gY136_55ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY136_55ahh gY136_55ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY136_55b :x.j ≤ 27
    · exact pair fY136_55bl gY136_55bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY136_55bh :x.j ≤ 40
      · exact pair fY136_55bhl gY136_55bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY136_55bhh gY136_55bhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY136_55:Packing rootY136_55 vY136_55:=
  ⟨checkY136_55 (Or.inl rfl),checkY136_55 (Or.inr (Or.inl rfl)),checkY136_55 (Or.inr (Or.inr rfl))⟩
end
end Koala6979.Solve12.Packs
