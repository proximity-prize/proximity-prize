import ProximityPrize.SubmissionLower.Solve12Pack
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000
namespace Koala6979.Solve12.Packs
noncomputable section
open K1_13 (Shape InBox)
open Proof07 (Eligible dot Packing PairCheck)
variable {a:Shape}
def vU306:Shape:= ⟨645546951002450534400,3417647106207712204800,45151206474733977600⟩
def rootU306:Shape:= ⟨127,55,17⟩
def tU306al:Shape:= ⟨6446967820480750934,68975726636943360000,214880496643217433600⟩
theorem fU306al:Front rootU306 vU306 tU306al 90 2 27:=
  (Front.join 14
    (Front.join 8
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 21
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gU306al:Back rootU306 tU306al 126 2 27:=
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
def tU306ahl:Shape:= ⟨6446967820480750934,68975726636943360000,214880496643217433600⟩
theorem fU306ahl:Front rootU306 vU306 tU306ahl 90 28 40:=
  (Front.join 34
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
theorem gU306ahl:Back rootU306 tU306ahl 126 2 27:=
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
def tU306ahh:Shape:= ⟨2865873228782361600,68975726636943360000,214880496643217433600⟩
theorem fU306ahh:Front rootU306 vU306 tU306ahh 90 41 53:=
  (Front.join 47
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
theorem gU306ahh:Back rootU306 tU306ahh 126 2 14:=
  (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
def tU306bl:Shape:= ⟨6446967820480750934,26020836888993160534,78475088048769228800⟩
theorem fU306bl:Front rootU306 vU306 tU306bl 126 2 27:=
  (front (by unfold Three; decide +kernel))
theorem gU306bl:Back rootU306 tU306bl 36 2 27:=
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
def tU306bhl:Shape:= ⟨6446967820480750934,26020836888993160534,78475088048769228800⟩
theorem fU306bhl:Front rootU306 vU306 tU306bhl 126 28 40:=
  (front (by unfold Three; decide +kernel))
theorem gU306bhl:Back rootU306 tU306bhl 36 2 27:=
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
def tU306bhh:Shape:= ⟨2865873228782361600,20534854228016371200,64457688409970457600⟩
theorem fU306bhh:Front rootU306 vU306 tU306bhh 126 41 53:=
  (Front.join 47
    (front (by unfold Three; decide +kernel))
    (Front.join 50
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gU306bhh:Back rootU306 tU306bhh 36 2 14:=
  (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))

theorem checkU306 (ha:Ray a):PairCheck rootU306 vU306 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootU306 127 55 z ≤ dot vU306 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 127 at hb
  change x.j + y.j ≤ 55 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  by_cases h:x.b ≤ 90
  · by_cases hU306a :x.j ≤ 27
    · exact pair fU306al gU306al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hU306ah :x.j ≤ 40
      · exact pair fU306ahl gU306ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fU306ahh gU306ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hU306b :x.j ≤ 27
    · exact pair fU306bl gU306bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hU306bh :x.j ≤ 40
      · exact pair fU306bhl gU306bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fU306bhh gU306bhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packU306:Packing rootU306 vU306:=
  ⟨checkU306 (Or.inl rfl),checkU306 (Or.inr (Or.inl rfl)),checkU306 (Or.inr (Or.inr rfl))⟩
end
end Koala6979.Solve12.Packs
