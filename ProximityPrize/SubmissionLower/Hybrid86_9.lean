import ProximityPrize.SubmissionLower.Pack86
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
namespace Koala6979.Solve12.Packs
noncomputable section
open K1_13 (Shape InBox)
open Proof07 (dot Packing PairCheck)
variable {a:Shape}
def vZ9:Shape:= ⟨174068131152980275200,3580931868847019724800,20821900217744332800⟩
def rootZ9:Shape:= ⟨85,28,9⟩
def tZ9a:Shape:= ⟨2865873228782361600,46325848998533990400,144683186134368844800⟩
theorem fZ9a:Front rootZ9 vZ9 tZ9a 83 2 26:=
  (Front.join 14
    (front (by unfold Three; decide +kernel))
    (Front.join 20
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gZ9a:Back rootZ9 tZ9a 84 2 14:=
  (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
def tZ9b:Shape:= ⟨2865873228782361600,10766059610770137600,32968502544131865600⟩
theorem fZ9b:Front rootZ9 vZ9 tZ9b 84 2 26:=
  (Front.join 14
    (front (by unfold Three; decide +kernel))
    (Front.join 20
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gZ9b:Back rootZ9 tZ9b 1 2 14:=
  (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
theorem checkZ9 (ha:Ray a):PairCheck rootZ9 vZ9 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootZ9 85 28 z ≤ dot vZ9 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 85 at hb
  change x.j + y.j ≤ 28 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  by_cases h:x.b ≤ 83
  · exact pair fZ9a gZ9a hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fZ9b gZ9b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packZ9:Packing rootZ9 vZ9:=
  ⟨checkZ9 (Or.inl rfl),checkZ9 (Or.inr (Or.inl rfl)),checkZ9 (Or.inr (Or.inr rfl))⟩
end
end Koala6979.Solve12.Packs
