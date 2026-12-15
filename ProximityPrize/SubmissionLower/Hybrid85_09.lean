import ProximityPrize.SubmissionLower.Solve12Pack
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
namespace Koala6979.Solve12.Packs
noncomputable section
open K1_13 (Shape InBox)
open Proof07 (dot Packing PairCheck)
variable {a:Shape}
def vA09:Shape:= ⟨573201118408555008000,3249371250722739916800,46040399032082227200⟩
def rootA09:Shape:= ⟨129,52,16⟩
def tA09a:Shape:= ⟨5730710763630451200,70054292238772377600,218223225715067366400⟩
theorem fA09a:Front rootA09 vA09 tA09a 90 2 50:=
  (Front.join 26
    (Front.join 14
    (Front.join 8
    (Front.join 5
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
    (Front.join 20
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
    (Front.join 38
    (front (by unfold Three; decide +kernel))
    (Front.join 44
    (front (by unfold Three; decide +kernel))
    (Front.join 47
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))))
theorem gA09a:Back rootA09 tA09a 128 2 26:=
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
def tA09b:Shape:= ⟨5730710763630451200,25892822422758547200,78167316595517222400⟩
theorem fA09b:Front rootA09 vA09 tA09b 128 2 50:=
  (Front.join 26
    (front (by unfold Three; decide +kernel))
    (Front.join 38
    (front (by unfold Three; decide +kernel))
    (Front.join 44
    (front (by unfold Three; decide +kernel))
    (Front.join 47
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))))
theorem gA09b:Back rootA09 tA09b 38 2 26:=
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
theorem checkA09 (ha:Ray a):PairCheck rootA09 vA09 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootA09 129 52 z ≤ dot vA09 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 129 at hb
  change x.j + y.j ≤ 52 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  by_cases h:x.b ≤ 90
  · exact pair fA09a gA09a hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fA09b gA09b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packA09:Packing rootA09 vA09:=
  ⟨checkA09 (Or.inl rfl),checkA09 (Or.inr (Or.inl rfl)),checkA09 (Or.inr (Or.inr rfl))⟩
end
end Koala6979.Solve12.Packs
