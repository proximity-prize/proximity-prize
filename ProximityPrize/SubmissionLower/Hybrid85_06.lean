import ProximityPrize.SubmissionLower.Solve12Pack
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
namespace Koala6979.Solve12.Packs
noncomputable section
open K1_13 (Shape InBox)
open Proof07 (dot Packing PairCheck)
variable {a:Shape}
def vA06:Shape:= ⟨137537058327130828800,3327597770054769845263,19043516581320038400⟩
def rootA06:Shape:= ⟨75,24,8⟩
def tA06a:Shape:= ⟨2865873228782361600,40933020989388902400,127969540775119180800⟩
theorem fA06a:Front rootA06 vA06 tA06a 73 2 22:=
  (Front.join 12
    (Front.join 7
    (Front.join 4
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 10
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
    (Front.join 17
    (Front.join 15
    (Front.join 14
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
    (Front.join 20
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))))
theorem gA06a:Back rootA06 tA06a 74 2 12:=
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
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))
def tA06b:Shape:= ⟨2865873228782361600,10766059610770137600,32968502544131865600⟩
theorem fA06b:Front rootA06 vA06 tA06b 74 2 22:=
  (Front.join 12
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
theorem gA06b:Back rootA06 tA06b 1 2 12:=
  (Back.join 7
    (Back.join 4
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 10
    (back (by unfold Three; decide +kernel))
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))
theorem checkA06 (ha:Ray a):PairCheck rootA06 vA06 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootA06 75 24 z ≤ dot vA06 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 75 at hb
  change x.j + y.j ≤ 24 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  by_cases h:x.b ≤ 73
  · exact pair fA06a gA06a hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fA06b gA06b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packA06:Packing rootA06 vA06:=
  ⟨checkA06 (Or.inl rfl),checkA06 (Or.inr (Or.inl rfl)),checkA06 (Or.inr (Or.inr rfl))⟩
end
end Koala6979.Solve12.Packs
