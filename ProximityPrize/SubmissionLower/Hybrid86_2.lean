import ProximityPrize.SubmissionLower.Pack86
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
namespace Koala6979.Solve12.Packs
noncomputable section
open K1_13 (Shape InBox)
open Proof07 (dot Packing PairCheck)
variable {a:Shape}
def vZ2:Shape:= ⟨645546951002450534400,3244517691332367052800,43076423840921395200⟩
def rootZ2:Shape:= ⟨120,55,17⟩
def tZ2al:Shape:= ⟨6446967820480750934,65453378853177173334,203180944891742668800⟩
theorem fZ2al:Front rootZ2 vZ2 tZ2al 90 2 27:=
  (Front.join 14
    (Front.join 8
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 21
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gZ2al:Back rootZ2 tZ2al 119 2 27:=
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
def tZ2ahl:Shape:= ⟨6446967820480750934,65453378853177173334,203180944891742668800⟩
theorem fZ2ahl:Front rootZ2 vZ2 tZ2ahl 90 28 40:=
  (Front.join 34
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
theorem gZ2ahl:Back rootZ2 tZ2ahl 119 2 27:=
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
def tZ2ahh:Shape:= ⟨2865873228782361600,65200747030541798400,203180944891742668800⟩
theorem fZ2ahh:Front rootZ2 vZ2 tZ2ahh 90 41 53:=
  (Front.join 47
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
theorem gZ2ahh:Back rootZ2 tZ2ahh 119 2 14:=
  (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
def tZ2bl:Shape:= ⟨6446967820480750934,23322760271330969600,70339386975478340267⟩
theorem fZ2bl:Front rootZ2 vZ2 tZ2bl 119 2 27:=
  (front (by unfold Three; decide +kernel))
theorem gZ2bl:Back rootZ2 tZ2bl 29 2 27:=
  (Back.join 14
    (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 21
    (Back.join 18
    (Back.join 16
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 24
    (Back.join 23
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 26
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))))
def tZ2bhl:Shape:= ⟨6446967820480750934,23322760271330969600,70339386975478340267⟩
theorem fZ2bhl:Front rootZ2 vZ2 tZ2bhl 119 28 40:=
  (front (by unfold Three; decide +kernel))
theorem gZ2bhl:Back rootZ2 tZ2bhl 29 2 27:=
  (Back.join 14
    (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 21
    (Back.join 18
    (Back.join 16
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 24
    (Back.join 23
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 26
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))))
def tZ2bhh:Shape:= ⟨2865873228782361600,17230561711767552000,52758136658495692800⟩
theorem fZ2bhh:Front rootZ2 vZ2 tZ2bhh 119 41 53:=
  (Front.join 47
    (front (by unfold Three; decide +kernel))
    (Front.join 50
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gZ2bhh:Back rootZ2 tZ2bhh 29 2 14:=
  (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
theorem checkZ2 (ha:Ray a):PairCheck rootZ2 vZ2 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootZ2 120 55 z ≤ dot vZ2 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 120 at hb
  change x.j + y.j ≤ 55 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  by_cases h:x.b ≤ 90
  · by_cases hZ2a :x.j ≤ 27
    · exact pair fZ2al gZ2al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hZ2ah :x.j ≤ 40
      · exact pair fZ2ahl gZ2ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fZ2ahh gZ2ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hZ2b :x.j ≤ 27
    · exact pair fZ2bl gZ2bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hZ2bh :x.j ≤ 40
      · exact pair fZ2bhl gZ2bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fZ2bhh gZ2bhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packZ2:Packing rootZ2 vZ2:=
  ⟨checkZ2 (Or.inl rfl),checkZ2 (Or.inr (Or.inl rfl)),checkZ2 (Or.inr (Or.inr rfl))⟩
end
end Koala6979.Solve12.Packs
