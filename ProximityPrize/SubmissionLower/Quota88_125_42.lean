import ProximityPrize.SubmissionLower.Pack86
set_option autoImplicit false
-- Elaborate synchronously: async bodies here block on kernel checks, holding a thread each.
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
namespace Koala6979.Solve12.Packs
noncomputable section
open K1_13 (Shape InBox)
open Proof07 (dot Packing PairCheck)
variable {a:Shape}
def vQ125_42:Shape:= ⟨362824336990271692800,2449639956011787417600,90006076532234649600⟩
def rootQ125_42:Shape:= ⟨125,42,12⟩
def tQ125_42al:Shape:= ⟨8595777129542272000,102199269772421248000,154423195871139072000⟩
theorem fQ125_42al:Front rootQ125_42 vQ125_42 tQ125_42al 90 2 21:=
  (Front.join 11
    (Front.join 6
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 16
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gQ125_42al:Back rootQ125_42 tQ125_42al 91 2 40:=
  (Back.join 21
    (Back.join 11
    (Back.join 6
    (Back.join 4
    (back (by unfold Three; decide +kernel))
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 9
    (Back.join 8
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))
    (Back.join 16
    (Back.join 14
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 19
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))
    (Back.join 31
    (Back.join 26
    (Back.join 24
    (Back.join 23
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 29
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 36
    (Back.join 34
    (Back.join 33
    (Back.join 32
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 35
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 38
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))))
def tQ125_42ah:Shape:= ⟨4298234788440473600,129421723053731328000,201221402877038131200⟩
theorem fQ125_42ah:Front rootQ125_42 vQ125_42 tQ125_42ah 90 22 40:=
  (Front.join 31
    (Front.join 26
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 36
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gQ125_42ah:Back rootQ125_42 tQ125_42ah 119 2 20:=
  (Back.join 11
    (Back.join 6
    (Back.join 4
    (back (by unfold Three; decide +kernel))
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 9
    (Back.join 8
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))
    (Back.join 16
    (Back.join 14
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 18
    (Back.join 17
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))))
def tQ125_42b:Shape:= ⟨8595777129542272000,53034690187536128000,75565409367951283200⟩
theorem fQ125_42b:Front rootQ125_42 vQ125_42 tQ125_42b 124 2 40:=
  (Front.join 21
    (Front.join 11
    (Front.join 6
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 16
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
    (Front.join 31
    (Front.join 26
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 36
    (Front.join 34
    (front (by unfold Three; decide +kernel))
    (Front.join 35
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
    (Front.join 38
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))))
theorem gQ125_42b:Back rootQ125_42 tQ125_42b 34 2 40:=
  (Back.join 21
    (Back.join 11
    (Back.join 6
    (Back.join 4
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 16
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 31
    (Back.join 26
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 36
    (Back.join 34
    (back (by unfold Three; decide +kernel))
    (Back.join 35
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 38
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))))
theorem checkQ125_42 (ha:Ray a):PairCheck rootQ125_42 vQ125_42 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootQ125_42 125 42 z ≤ dot vQ125_42 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 125 at hb
  change x.j + y.j ≤ 42 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hQ125_42a :x.j ≤ 21
    · exact pair fQ125_42al gQ125_42al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fQ125_42ah gQ125_42ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fQ125_42b gQ125_42b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packQ125_42:Packing rootQ125_42 vQ125_42:=
  ⟨checkQ125_42 (Or.inl rfl),checkQ125_42 (Or.inr (Or.inl rfl)),checkQ125_42 (Or.inr (Or.inr rfl))⟩
end
end Koala6979.Solve12.Packs
