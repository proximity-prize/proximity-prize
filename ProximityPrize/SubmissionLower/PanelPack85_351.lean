import ProximityPrize.SubmissionLower.Solve12Pack
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000
namespace Koala6979.Solve12.Packs
noncomputable section
open K1_13 (Shape InBox)
open Proof07 (Eligible dot Packing PairCheck)
variable {a:Shape}
def vU351:Shape:= ⟨722190554768511590400,3974723145543727411200,48707976704126976000⟩
def rootU351:Shape:= ⟨140,58,18⟩
def tU351a:Shape:= ⟨6446967820480750934,75986403048831974400,236608235610241996800⟩
theorem fU351a:Front rootU351 vU351 tU351a 90 2 56:=
  (Front.join 29
    (Front.join 15
    (Front.join 8
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 22
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
    (Front.join 43
    (front (by unfold Three; decide +kernel))
    (Front.join 50
    (front (by unfold Three; decide +kernel))
    (Front.join 53
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))))
theorem gU351a:Back rootU351 tU351a 139 2 29:=
  (Back.join 15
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
    (Back.join 22
    (Back.join 19
    (Back.join 17
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 21
    (Back.join 20
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))
    (Back.join 26
    (Back.join 24
    (Back.join 23
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))))
def tU351bl:Shape:= ⟨6446967820480750934,32197018160491861334,97098771728588441600⟩
theorem fU351bl:Front rootU351 vU351 tU351bl 139 2 29:=
  (front (by unfold Three; decide +kernel))
theorem gU351bl:Back rootU351 tU351bl 49 2 29:=
  (Back.join 15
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
    (Back.join 22
    (Back.join 19
    (Back.join 17
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 26
    (Back.join 24
    (Back.join 23
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))))
def tU351bhl:Shape:= ⟨6446967820480750934,32197018160491861334,97098771728588441600⟩
theorem fU351bhl:Front rootU351 vU351 tU351bhl 139 30 43:=
  (front (by unfold Three; decide +kernel))
theorem gU351bhl:Back rootU351 tU351bhl 49 2 28:=
  (Back.join 15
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
    (Back.join 22
    (Back.join 19
    (Back.join 17
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 25
    (Back.join 24
    (Back.join 23
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 27
    (Back.join 26
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))))
def tU351bhh:Shape:= ⟨2865873228782361600,27450950966526182400,86185427376995020800⟩
theorem fU351bhh:Front rootU351 vU351 tU351bhh 139 44 56:=
  (Front.join 50
    (front (by unfold Three; decide +kernel))
    (Front.join 53
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gU351bhh:Back rootU351 tU351bhh 49 2 14:=
  (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))

theorem checkU351 (ha:Ray a):PairCheck rootU351 vU351 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootU351 140 58 z ≤ dot vU351 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 140 at hb
  change x.j + y.j ≤ 58 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  by_cases h:x.b ≤ 90
  · exact pair fU351a gU351a hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hU351b :x.j ≤ 29
    · exact pair fU351bl gU351bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hU351bh :x.j ≤ 43
      · exact pair fU351bhl gU351bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fU351bhh gU351bhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packU351:Packing rootU351 vU351:=
  ⟨checkU351 (Or.inl rfl),checkU351 (Or.inr (Or.inl rfl)),checkU351 (Or.inr (Or.inr rfl))⟩
end
end Koala6979.Solve12.Packs
