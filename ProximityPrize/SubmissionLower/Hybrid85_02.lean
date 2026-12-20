import ProximityPrize.SubmissionLower.Solve12Pack
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
namespace Koala6979.Solve12.Packs
noncomputable section
open K1_13 (Shape InBox)
open Proof07 (dot Packing PairCheck)
variable {a:Shape}
def vA02:Shape:= ⟨621036475957734912000,3084499781226282240000,25366658399717529600⟩
def rootA02:Shape:= ⟨116,52,17⟩
def tA02a:Shape:= ⟨5730710763630451200,63043615826883763200,196495486748042803200⟩
theorem fA02a:Front rootA02 vA02 tA02a 90 2 50:=
  (Front.join 26
    (Front.join 14
    (Front.join 8
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
    (Front.join 38
    (front (by unfold Three; decide +kernel))
    (Front.join 44
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))))
theorem gA02a:Back rootA02 tA02a 115 2 26:=
  (Back.join 14
    (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 20
    (Back.join 17
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 23
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))
def tA02b:Shape:= ⟨5730710763630451200,20821806891500870400,62866448591021644800⟩
theorem fA02b:Front rootA02 vA02 tA02b 115 2 50:=
  (Front.join 26
    (front (by unfold Three; decide +kernel))
    (Front.join 38
    (front (by unfold Three; decide +kernel))
    (Front.join 44
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))))
theorem gA02b:Back rootA02 tA02b 25 2 26:=
  (Back.join 14
    (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 20
    (Back.join 17
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 23
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))
theorem checkA02 (ha:Ray a):PairCheck rootA02 vA02 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootA02 116 52 z ≤ dot vA02 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 116 at hb
  change x.j + y.j ≤ 52 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  by_cases h:x.b ≤ 90
  · exact pair fA02a gA02a hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fA02b gA02b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packA02:Packing rootA02 vA02:=
  ⟨checkA02 (Or.inl rfl),checkA02 (Or.inr (Or.inl rfl)),checkA02 (Or.inr (Or.inr rfl))⟩
end
end Koala6979.Solve12.Packs
