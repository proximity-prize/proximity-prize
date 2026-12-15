import ProximityPrize.SubmissionLower.Pack86
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
namespace Koala6979.Solve12.Packs
noncomputable section
open K1_13 (Shape InBox)
open Proof07 (dot Packing PairCheck)
variable {a:Shape}
def vY118_55:Shape:= ⟨645546951002450534400,3195052144225125580800,42483628802689228800⟩
def rootY118_55:Shape:= ⟨118,55,17⟩
def tY118_55al:Shape:= ⟨6446967820480750934,64503197119100450134,199838215819892736000⟩
theorem fY118_55al:Front rootY118_55 vY118_55 tY118_55al 90 2 27:=
  (Front.join 14
    (Front.join 8
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 21
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY118_55al:Back rootY118_55 tY118_55al 117 2 27:=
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
def tY118_55ahl:Shape:= ⟨6446967820480750934,64503197119100450134,199838215819892736000⟩
theorem fY118_55ahl:Front rootY118_55 vY118_55 tY118_55ahl 90 28 40:=
  (Front.join 34
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
theorem gY118_55ahl:Back rootY118_55 tY118_55ahl 117 2 27:=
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
def tY118_55ahh:Shape:= ⟨2865873228782361600,64122181428712780800,199838215819892736000⟩
theorem fY118_55ahh:Front rootY118_55 vY118_55 tY118_55ahh 90 41 53:=
  (Front.join 47
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
theorem gY118_55ahh:Back rootY118_55 tY118_55ahh 117 2 14:=
  (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
def tY118_55bl:Shape:= ⟨6446967820480750934,23322760271330969600,70339386975478340267⟩
theorem fY118_55bl:Front rootY118_55 vY118_55 tY118_55bl 117 2 27:=
  (front (by unfold Three; decide +kernel))
theorem gY118_55bl:Back rootY118_55 tY118_55bl 27 2 27:=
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
def tY118_55bhl:Shape:= ⟨6446967820480750934,23322760271330969600,70339386975478340267⟩
theorem fY118_55bhl:Front rootY118_55 vY118_55 tY118_55bhl 117 28 40:=
  (front (by unfold Three; decide +kernel))
theorem gY118_55bhl:Back rootY118_55 tY118_55bhl 27 2 27:=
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
def tY118_55bhh:Shape:= ⟨2865873228782361600,16286478135696460800,49721867455508006400⟩
theorem fY118_55bhh:Front rootY118_55 vY118_55 tY118_55bhh 117 41 53:=
  (Front.join 47
    (front (by unfold Three; decide +kernel))
    (Front.join 50
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY118_55bhh:Back rootY118_55 tY118_55bhh 27 2 14:=
  (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
theorem checkY118_55 (ha:Ray a):PairCheck rootY118_55 vY118_55 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY118_55 118 55 z ≤ dot vY118_55 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 118 at hb
  change x.j + y.j ≤ 55 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  by_cases h:x.b ≤ 90
  · by_cases hY118_55a :x.j ≤ 27
    · exact pair fY118_55al gY118_55al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY118_55ah :x.j ≤ 40
      · exact pair fY118_55ahl gY118_55ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY118_55ahh gY118_55ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY118_55b :x.j ≤ 27
    · exact pair fY118_55bl gY118_55bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY118_55bh :x.j ≤ 40
      · exact pair fY118_55bhl gY118_55bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY118_55bhh gY118_55bhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY118_55:Packing rootY118_55 vY118_55:=
  ⟨checkY118_55 (Or.inl rfl),checkY118_55 (Or.inr (Or.inl rfl)),checkY118_55 (Or.inr (Or.inr rfl))⟩
end
end Koala6979.Solve12.Packs
