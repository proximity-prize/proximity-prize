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
def vQ132_44:Shape:= ⟨401174958159500083200,2730123088279454822400,69035928032848435200⟩
def rootQ132_44:Shape:= ⟨132,44,13⟩
def tQ132_44al:Shape:= ⟨9312054722513675816,108390940363062067200,162780018550763904000⟩
theorem fQ132_44al:Front rootQ132_44 vQ132_44 tQ132_44al 90 2 22:=
  (Front.join 12
    (Front.join 7
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gQ132_44al:Back rootQ132_44 tQ132_44al 96 2 42:=
  (Back.join 22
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
    (Back.join 17
    (Back.join 15
    (Back.join 14
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 20
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))
    (Back.join 32
    (Back.join 27
    (Back.join 25
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 30
    (Back.join 29
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))
    (Back.join 37
    (Back.join 35
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 40
    (Back.join 39
    (Back.join 38
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))))
def tQ132_44ah:Shape:= ⟨5014464603497472000,136971682266534451200,212920954628512896000⟩
theorem fQ132_44ah:Front rootQ132_44 vQ132_44 tQ132_44ah 90 23 42:=
  (Front.join 32
    (Front.join 27
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 37
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gQ132_44ah:Back rootQ132_44 tQ132_44ah 126 2 21:=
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
    (Back.join 20
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))))
def tQ132_44bl:Shape:= ⟨9312054722513675816,57309133620998080985,81605125680873771324⟩
theorem fQ132_44bl:Front rootQ132_44 vQ132_44 tQ132_44bl 131 2 22:=
  (Front.join 12
    (Front.join 7
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gQ132_44bl:Back rootQ132_44 tQ132_44bl 41 2 42:=
  (Back.join 22
    (Back.join 12
    (Back.join 7
    (Back.join 4
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 10
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 17
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 32
    (Back.join 27
    (Back.join 25
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 37
    (Back.join 35
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 40
    (Back.join 39
    (Back.join 38
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))))
def tQ132_44bh:Shape:= ⟨5014464603497472000,47449597184717458286,70854969074890752000⟩
theorem fQ132_44bh:Front rootQ132_44 vQ132_44 tQ132_44bh 131 23 42:=
  (Front.join 32
    (front (by unfold Three; decide +kernel))
    (Front.join 37
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gQ132_44bh:Back rootQ132_44 tQ132_44bh 41 2 21:=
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
    (Back.join 18
    (Back.join 17
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 20
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))))
theorem checkQ132_44 (ha:Ray a):PairCheck rootQ132_44 vQ132_44 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootQ132_44 132 44 z ≤ dot vQ132_44 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 132 at hb
  change x.j + y.j ≤ 44 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hQ132_44a :x.j ≤ 22
    · exact pair fQ132_44al gQ132_44al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fQ132_44ah gQ132_44ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hQ132_44b :x.j ≤ 22
    · exact pair fQ132_44bl gQ132_44bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fQ132_44bh gQ132_44bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packQ132_44:Packing rootQ132_44 vQ132_44:=
  ⟨checkQ132_44 (Or.inl rfl),checkQ132_44 (Or.inr (Or.inl rfl)),checkQ132_44 (Or.inr (Or.inr rfl))⟩
end
end Koala6979.Solve12.Packs
