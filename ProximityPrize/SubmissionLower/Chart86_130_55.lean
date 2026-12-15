import ProximityPrize.SubmissionLower.Pack86
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
namespace Koala6979.Solve12.Packs
noncomputable section
open K1_13 (Shape InBox)
open Proof07 (dot Packing PairCheck)
variable {a:Shape}
def vY130_55:Shape:= ⟨645546951002450534400,3491845426868574412800,46040399032082227200⟩
def rootY130_55:Shape:= ⟨130,55,17⟩
def tY130_55al:Shape:= ⟨6446967820480750934,70593575039686886400,219894590250992332800⟩
theorem fY130_55al:Front rootY130_55 vY130_55 tY130_55al 90 2 27:=
  (Front.join 14
    (Front.join 8
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 21
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY130_55al:Back rootY130_55 tY130_55al 129 2 27:=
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
def tY130_55ahl:Shape:= ⟨6446967820480750934,70593575039686886400,219894590250992332800⟩
theorem fY130_55ahl:Front rootY130_55 vY130_55 tY130_55ahl 90 28 40:=
  (Front.join 34
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
theorem gY130_55ahl:Back rootY130_55 tY130_55ahl 129 2 27:=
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
def tY130_55ahh:Shape:= ⟨2865873228782361600,70593575039686886400,219894590250992332800⟩
theorem fY130_55ahh:Front rootY130_55 vY130_55 tY130_55ahh 90 41 53:=
  (Front.join 47
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
theorem gY130_55ahh:Back rootY130_55 tY130_55ahh 129 2 14:=
  (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
def tY130_55bl:Shape:= ⟨6446967820480750934,27446109490108245334,82772861205650585600⟩
theorem fY130_55bl:Front rootY130_55 vY130_55 tY130_55bl 129 2 27:=
  (front (by unfold Three; decide +kernel))
theorem gY130_55bl:Back rootY130_55 tY130_55bl 39 2 27:=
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
def tY130_55bhl:Shape:= ⟨6446967820480750934,27446109490108245334,82772861205650585600⟩
theorem fY130_55bhl:Front rootY130_55 vY130_55 tY130_55bhl 129 28 40:=
  (front (by unfold Three; decide +kernel))
theorem gY130_55bhl:Back rootY130_55 tY130_55bhl 39 2 27:=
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
def tY130_55bhh:Shape:= ⟨2865873228782361600,22058122957381094400,69471782017745356800⟩
theorem fY130_55bhh:Front rootY130_55 vY130_55 tY130_55bhh 129 41 53:=
  (Front.join 47
    (front (by unfold Three; decide +kernel))
    (Front.join 50
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY130_55bhh:Back rootY130_55 tY130_55bhh 39 2 14:=
  (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
theorem checkY130_55 (ha:Ray a):PairCheck rootY130_55 vY130_55 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY130_55 130 55 z ≤ dot vY130_55 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 130 at hb
  change x.j + y.j ≤ 55 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  by_cases h:x.b ≤ 90
  · by_cases hY130_55a :x.j ≤ 27
    · exact pair fY130_55al gY130_55al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY130_55ah :x.j ≤ 40
      · exact pair fY130_55ahl gY130_55ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY130_55ahh gY130_55ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY130_55b :x.j ≤ 27
    · exact pair fY130_55bl gY130_55bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY130_55bh :x.j ≤ 40
      · exact pair fY130_55bhl gY130_55bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY130_55bhh gY130_55bhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY130_55:Packing rootY130_55 vY130_55:=
  ⟨checkY130_55 (Or.inl rfl),checkY130_55 (Or.inr (Or.inl rfl)),checkY130_55 (Or.inr (Or.inr rfl))⟩
end
end Koala6979.Solve12.Packs
