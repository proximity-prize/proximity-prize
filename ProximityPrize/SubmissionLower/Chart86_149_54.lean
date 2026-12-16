import ProximityPrize.SubmissionLower.Pack86
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
namespace Koala6979.Solve12.Packs
noncomputable section
open K1_13 (Shape InBox)
open Proof07 (dot Packing PairCheck)
variable {a:Shape}
def vY149_54:Shape:= ⟨620690678769973248000,3863458671968528640000,99886000406202777600⟩
def rootY149_54:Shape:= ⟨149,54,16⟩
def tY149_54a:Shape:= ⟨6446967820480750934,80839948257062553600,251650516433566694400⟩
theorem fY149_54a:Front rootY149_54 vY149_54 tY149_54a 90 2 52:=
  (Front.join 27
    (Front.join 14
    (Front.join 8
    (Front.join 5
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
    (Front.join 21
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
    (Front.join 40
    (front (by unfold Three; decide +kernel))
    (Front.join 46
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))))
theorem gY149_54a:Back rootY149_54 tY149_54a 148 2 27:=
  (Back.join 14
    (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 21
    (Back.join 18
    (Back.join 16
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 20
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 24
    (Back.join 23
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 26
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))))
def tY149_54b:Shape:= ⟨6446967820480750934,36472835963837115734,109992091199232512000⟩
theorem fY149_54b:Front rootY149_54 vY149_54 tY149_54b 148 2 52:=
  (Front.join 27
    (front (by unfold Three; decide +kernel))
    (Front.join 40
    (front (by unfold Three; decide +kernel))
    (Front.join 46
    (front (by unfold Three; decide +kernel))
    (Front.join 49
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))))
theorem gY149_54b:Back rootY149_54 tY149_54b 58 2 27:=
  (Back.join 14
    (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 21
    (Back.join 18
    (Back.join 16
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 20
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 24
    (Back.join 23
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 26
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))))
theorem checkY149_54 (ha:Ray a):PairCheck rootY149_54 vY149_54 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY149_54 149 54 z ≤ dot vY149_54 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 149 at hb
  change x.j + y.j ≤ 54 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  by_cases h:x.b ≤ 90
  · exact pair fY149_54a gY149_54a hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fY149_54b gY149_54b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY149_54:Packing rootY149_54 vY149_54:=
  ⟨checkY149_54 (Or.inl rfl),checkY149_54 (Or.inr (Or.inl rfl)),checkY149_54 (Or.inr (Or.inr rfl))⟩
end
end Koala6979.Solve12.Packs
