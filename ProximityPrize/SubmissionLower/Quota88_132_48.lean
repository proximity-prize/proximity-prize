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
def vQ132_48:Shape:= ⟨483161965535791411200,3011445990029872281600,92476057500726681600⟩
def rootQ132_48:Shape:= ⟨132,48,14⟩
def tQ132_48al:Shape:= ⟨10028334830112153600,112676375393840047543,167794112158538803200⟩
theorem fQ132_48al:Front rootQ132_48 vQ132_48 tQ132_48al 90 2 24:=
  (Front.join 13
    (Front.join 7
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gQ132_48al:Back rootQ132_48 tQ132_48al 99 2 46:=
  (Back.join 24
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
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 19
    (Back.join 16
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 22
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))
    (Back.join 35
    (Back.join 30
    (Back.join 27
    (Back.join 26
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 29
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 33
    (Back.join 32
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))
    (Back.join 41
    (Back.join 38
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 44
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))))
def tQ132_48ah:Shape:= ⟨5014464603497472000,142364510275679539200,221277777308137728000⟩
theorem fQ132_48ah:Front rootQ132_48 vQ132_48 tQ132_48ah 90 25 46:=
  (Front.join 35
    (Front.join 30
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 41
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gQ132_48ah:Back rootQ132_48 tQ132_48ah 131 2 23:=
  (Back.join 12
    (Back.join 7
    (Back.join 4
    (back (by unfold Three; decide +kernel))
    (Back.join 6
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))
    (Back.join 10
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 18
    (Back.join 15
    (Back.join 14
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 17
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 21
    (Back.join 20
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))))
def tQ132_48b:Shape:= ⟨10028334830112153600,61582204858213346743,87644755305081940115⟩
theorem fQ132_48b:Front rootQ132_48 vQ132_48 tQ132_48b 131 2 46:=
  (Front.join 24
    (Front.join 13
    (Front.join 7
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
    (Front.join 35
    (Front.join 30
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 41
    (Front.join 38
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 44
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))))
theorem gQ132_48b:Back rootQ132_48 tQ132_48b 41 2 46:=
  (Back.join 24
    (Back.join 13
    (Back.join 7
    (Back.join 4
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 10
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 19
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 35
    (Back.join 30
    (Back.join 27
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 41
    (Back.join 38
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 44
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))))
theorem checkQ132_48 (ha:Ray a):PairCheck rootQ132_48 vQ132_48 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootQ132_48 132 48 z ≤ dot vQ132_48 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 132 at hb
  change x.j + y.j ≤ 48 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hQ132_48a :x.j ≤ 24
    · exact pair fQ132_48al gQ132_48al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fQ132_48ah gQ132_48ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fQ132_48b gQ132_48b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packQ132_48:Packing rootQ132_48 vQ132_48:=
  ⟨checkQ132_48 (Or.inl rfl),checkQ132_48 (Or.inr (Or.inl rfl)),checkQ132_48 (Or.inr (Or.inr rfl))⟩
end
end Koala6979.Solve12.Packs
