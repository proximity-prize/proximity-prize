import ProximityPrize.SubmissionLower.Solve12Pack
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
namespace Koala6979.Solve12.Packs
noncomputable section
open K1_13 (Shape InBox)
open Proof07 (dot Packing PairCheck)
variable {a:Shape}
def vA07:Shape:= ⟨214896975150995251200,3250237853230905422863,20426703854094489600⟩
def rootA07:Shape:= ⟨84,31,10⟩
def tA07a:Shape:= ⟨3582031125505044480,45786566197619481600,143011821598443878400⟩
theorem fA07a:Front rootA07 vA07 tA07a 82 2 29:=
  (Front.join 15
    (Front.join 8
    (Front.join 5
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 12
    (Front.join 10
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 14
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))))
    (Front.join 22
    (Front.join 19
    (Front.join 17
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
    (Front.join 26
    (Front.join 24
    (Front.join 23
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))))
theorem gA07a:Back rootA07 tA07a 83 2 15:=
  (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 12
    (Back.join 10
    (back (by unfold Three; decide +kernel))
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 14
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))
def tA07b:Shape:= ⟨3582031125505044480,13294018546533611520,40444661033301319680⟩
theorem fA07b:Front rootA07 vA07 tA07b 83 2 29:=
  (Front.join 15
    (front (by unfold Three; decide +kernel))
    (Front.join 22
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gA07b:Back rootA07 tA07b 1 2 15:=
  (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 12
    (Back.join 10
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 14
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))
theorem checkA07 (ha:Ray a):PairCheck rootA07 vA07 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootA07 84 31 z ≤ dot vA07 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 84 at hb
  change x.j + y.j ≤ 31 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  by_cases h:x.b ≤ 82
  · exact pair fA07a gA07a hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fA07b gA07b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packA07:Packing rootA07 vA07:=
  ⟨checkA07 (Or.inl rfl),checkA07 (Or.inr (Or.inl rfl)),checkA07 (Or.inr (Or.inr rfl))⟩
end
end Koala6979.Solve12.Packs
