import ProximityPrize.SubmissionLower.Solve12Pack
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
namespace Koala6979.Solve12.Packs
noncomputable section
open K1_13 (Shape InBox)
open Proof07 (dot Packing PairCheck)
variable {a:Shape}
def vA03:Shape:= ⟨550123233754561228800,3160365382649877350400,27935434763441510400⟩
def rootA03:Shape:= ⟨128,49,16⟩
def tA03a:Shape:= ⟨5730710763630451200,69515009437857868800,216551861179142400000⟩
theorem fA03a:Front rootA03 vA03 tA03a 90 2 47:=
  (Front.join 24
    (Front.join 13
    (Front.join 7
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 19
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
    (Front.join 36
    (front (by unfold Three; decide +kernel))
    (Front.join 42
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))))
theorem gA03a:Back rootA03 tA03a 127 2 24:=
  (Back.join 13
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
    (back (by unfold Three; decide +kernel))))
    (Back.join 19
    (Back.join 16
    (back (by unfold Three; decide +kernel))
    (Back.join 18
    (Back.join 17
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))
    (Back.join 22
    (Back.join 21
    (Back.join 20
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 23
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))))
def tA03b:Shape:= ⟨5730710763630451200,25418036463620467200,76734725460526944000⟩
theorem fA03b:Front rootA03 vA03 tA03b 127 2 47:=
  (Front.join 24
    (front (by unfold Three; decide +kernel))
    (Front.join 36
    (front (by unfold Three; decide +kernel))
    (Front.join 42
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))))
theorem gA03b:Back rootA03 tA03b 37 2 24:=
  (Back.join 13
    (Back.join 7
    (Back.join 4
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 10
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 19
    (Back.join 16
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 22
    (Back.join 21
    (Back.join 20
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 23
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))))
theorem checkA03 (ha:Ray a):PairCheck rootA03 vA03 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootA03 128 49 z ≤ dot vA03 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 128 at hb
  change x.j + y.j ≤ 49 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  by_cases h:x.b ≤ 90
  · exact pair fA03a gA03a hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fA03b gA03b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packA03:Packing rootA03 vA03:=
  ⟨checkA03 (Or.inl rfl),checkA03 (Or.inr (Or.inl rfl)),checkA03 (Or.inr (Or.inr rfl))⟩
end
end Koala6979.Solve12.Packs
