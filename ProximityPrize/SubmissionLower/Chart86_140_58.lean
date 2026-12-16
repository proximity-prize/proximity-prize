import ProximityPrize.SubmissionLower.Pack86
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
namespace Koala6979.Solve12.Packs
noncomputable section
open K1_13 (Shape InBox)
open Proof07 (dot Packing PairCheck)
variable {a:Shape}
def vY140_58:Shape:= ⟨722190554768511590400,3974723145543727411200,48707976704126976000⟩
def rootY140_58:Shape:= ⟨140,58,18⟩
def tY140_58a:Shape:= ⟨6446967820480750934,75986403048831974400,236608235610241996800⟩
theorem fY140_58a:Front rootY140_58 vY140_58 tY140_58a 90 2 56:=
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
theorem gY140_58a:Back rootY140_58 tY140_58a 139 2 29:=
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
def tY140_58bl:Shape:= ⟨6446967820480750934,32197018160491861334,97098771728588441600⟩
theorem fY140_58bl:Front rootY140_58 vY140_58 tY140_58bl 139 2 29:=
  (front (by unfold Three; decide +kernel))
theorem gY140_58bl:Back rootY140_58 tY140_58bl 49 2 29:=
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
def tY140_58bhl:Shape:= ⟨6446967820480750934,32197018160491861334,97098771728588441600⟩
theorem fY140_58bhl:Front rootY140_58 vY140_58 tY140_58bhl 139 30 43:=
  (front (by unfold Three; decide +kernel))
theorem gY140_58bhl:Back rootY140_58 tY140_58bhl 49 2 28:=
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
def tY140_58bhh:Shape:= ⟨2865873228782361600,27450950966526182400,86185427376995020800⟩
theorem fY140_58bhh:Front rootY140_58 vY140_58 tY140_58bhh 139 44 56:=
  (Front.join 50
    (front (by unfold Three; decide +kernel))
    (Front.join 53
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY140_58bhh:Back rootY140_58 tY140_58bhh 49 2 14:=
  (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
theorem checkY140_58 (ha:Ray a):PairCheck rootY140_58 vY140_58 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY140_58 140 58 z ≤ dot vY140_58 z):=by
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
  · exact pair fY140_58a gY140_58a hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY140_58b :x.j ≤ 29
    · exact pair fY140_58bl gY140_58bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY140_58bh :x.j ≤ 43
      · exact pair fY140_58bhl gY140_58bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY140_58bhh gY140_58bhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY140_58:Packing rootY140_58 vY140_58:=
  ⟨checkY140_58 (Or.inl rfl),checkY140_58 (Or.inr (Or.inl rfl)),checkY140_58 (Or.inr (Or.inr rfl))⟩
end
end Koala6979.Solve12.Packs
