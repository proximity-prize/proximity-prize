import ProximityPrize.SubmissionLower.Pack86
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
namespace Koala6979.Solve12.Packs
noncomputable section
open K1_13 (Shape InBox)
open Proof07 (dot Packing PairCheck)
variable {a:Shape}
def vZ4:Shape:= ⟨174068131152980275200,3345931868847019724800,21019498399569254400⟩
def rootZ4:Shape:= ⟨86,27,9⟩
def tZ4a:Shape:= ⟨2865873228782361600,46865131799448499200,146354550670293811200⟩
theorem fZ4a:Front rootZ4 vZ4 tZ4a 84 2 25:=
  (Front.join 13
    (front (by unfold Three; decide +kernel))
    (Front.join 19
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gZ4a:Back rootZ4 tZ4a 85 2 13:=
  (Back.join 7
    (Back.join 4
    (back (by unfold Three; decide +kernel))
    (Back.join 6
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))
    (Back.join 10
    (Back.join 9
    (Back.join 8
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 12
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))))
def tZ4b:Shape:= ⟨2865873228782361600,10766059610770137600,32968502544131865600⟩
theorem fZ4b:Front rootZ4 vZ4 tZ4b 85 2 25:=
  (Front.join 13
    (front (by unfold Three; decide +kernel))
    (Front.join 19
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gZ4b:Back rootZ4 tZ4b 1 2 13:=
  (Back.join 7
    (Back.join 4
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 10
    (back (by unfold Three; decide +kernel))
    (Back.join 12
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))))
theorem checkZ4 (ha:Ray a):PairCheck rootZ4 vZ4 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootZ4 86 27 z ≤ dot vZ4 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 86 at hb
  change x.j + y.j ≤ 27 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  by_cases h:x.b ≤ 84
  · exact pair fZ4a gZ4a hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fZ4b gZ4b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packZ4:Packing rootZ4 vZ4:=
  ⟨checkZ4 (Or.inl rfl),checkZ4 (Or.inr (Or.inl rfl)),checkZ4 (Or.inr (Or.inr rfl))⟩
end
end Koala6979.Solve12.Packs
