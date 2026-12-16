import ProximityPrize.SubmissionLower.Pack86
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
namespace Koala6979.Solve12.Packs
noncomputable section
open K1_13 (Shape InBox)
open Proof07 (dot Packing PairCheck)
variable {a:Shape}
def vY145_55:Shape:= ⟨645546951002450534400,3862837030172885452800,50486361818823475200⟩
def rootY145_55:Shape:= ⟨145,55,17⟩
def tY145_55al:Shape:= ⟨6446967820480750934,78682817053404518400,244965058289866828800⟩
theorem fY145_55al:Front rootY145_55 vY145_55 tY145_55al 90 2 27:=
  (Front.join 14
    (Front.join 8
    (Front.join 5
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
    (Front.join 21
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY145_55al:Back rootY145_55 tY145_55al 144 2 27:=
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
def tY145_55ahl:Shape:= ⟨6446967820480750934,78682817053404518400,244965058289866828800⟩
theorem fY145_55ahl:Front rootY145_55 vY145_55 tY145_55ahl 90 28 40:=
  (front (by unfold Three; decide +kernel))
theorem gY145_55ahl:Back rootY145_55 tY145_55ahl 144 2 27:=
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
def tY145_55ahh:Shape:= ⟨2865873228782361600,78682817053404518400,244965058289866828800⟩
theorem fY145_55ahh:Front rootY145_55 vY145_55 tY145_55ahh 90 41 53:=
  (Front.join 47
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
theorem gY145_55ahh:Back rootY145_55 tY145_55ahh 144 2 14:=
  (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
def tY145_55bl:Shape:= ⟨6446967820480750934,34572472495683669334,104261726990057369600⟩
theorem fY145_55bl:Front rootY145_55 vY145_55 tY145_55bl 144 2 27:=
  (front (by unfold Three; decide +kernel))
theorem gY145_55bl:Back rootY145_55 tY145_55bl 54 2 27:=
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
def tY145_55bhl:Shape:= ⟨6446967820480750934,34572472495683669334,104261726990057369600⟩
theorem fY145_55bhl:Front rootY145_55 vY145_55 tY145_55bhl 144 28 40:=
  (front (by unfold Three; decide +kernel))
theorem gY145_55bhl:Back rootY145_55 tY145_55bhl 54 2 27:=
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
def tY145_55bhh:Shape:= ⟨2865873228782361600,30147364971098726400,94542250056619852800⟩
theorem fY145_55bhh:Front rootY145_55 vY145_55 tY145_55bhh 144 41 53:=
  (Front.join 47
    (front (by unfold Three; decide +kernel))
    (Front.join 50
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY145_55bhh:Back rootY145_55 tY145_55bhh 54 2 14:=
  (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
theorem checkY145_55 (ha:Ray a):PairCheck rootY145_55 vY145_55 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY145_55 145 55 z ≤ dot vY145_55 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 145 at hb
  change x.j + y.j ≤ 55 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  by_cases h:x.b ≤ 90
  · by_cases hY145_55a :x.j ≤ 27
    · exact pair fY145_55al gY145_55al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY145_55ah :x.j ≤ 40
      · exact pair fY145_55ahl gY145_55ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY145_55ahh gY145_55ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY145_55b :x.j ≤ 27
    · exact pair fY145_55bl gY145_55bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY145_55bh :x.j ≤ 40
      · exact pair fY145_55bhl gY145_55bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY145_55bhh gY145_55bhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY145_55:Packing rootY145_55 vY145_55:=
  ⟨checkY145_55 (Or.inl rfl),checkY145_55 (Or.inr (Or.inl rfl)),checkY145_55 (Or.inr (Or.inr rfl))⟩
end
end Koala6979.Solve12.Packs
