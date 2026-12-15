import ProximityPrize.SubmissionLower.Pack86
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
namespace Koala6979.Solve12.Packs
noncomputable section
open K1_13 (Shape InBox)
open Proof07 (dot Packing PairCheck)
variable {a:Shape}
def vY148_54:Shape:= ⟨620690678769973248000,3839269294770009292800,99392004212504371200⟩
def rootY148_54:Shape:= ⟨148,54,16⟩
def tY148_54a:Shape:= ⟨6446967820480750934,80300665456148044800,249979151897641728000⟩
theorem fY148_54a:Front rootY148_54 vY148_54 tY148_54a 90 2 52:=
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
theorem gY148_54a:Back rootY148_54 tY148_54a 147 2 27:=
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
def tY148_54b:Shape:= ⟨6446967820480750934,35997745096798754134,108559500146938726400⟩
theorem fY148_54b:Front rootY148_54 vY148_54 tY148_54b 147 2 52:=
  (Front.join 27
    (front (by unfold Three; decide +kernel))
    (Front.join 40
    (front (by unfold Three; decide +kernel))
    (Front.join 46
    (front (by unfold Three; decide +kernel))
    (Front.join 49
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))))
theorem gY148_54b:Back rootY148_54 tY148_54b 57 2 27:=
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
theorem checkY148_54 (ha:Ray a):PairCheck rootY148_54 vY148_54 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY148_54 148 54 z ≤ dot vY148_54 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 148 at hb
  change x.j + y.j ≤ 54 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  by_cases h:x.b ≤ 90
  · exact pair fY148_54a gY148_54a hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fY148_54b gY148_54b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY148_54:Packing rootY148_54 vY148_54:=
  ⟨checkY148_54 (Or.inl rfl),checkY148_54 (Or.inr (Or.inl rfl)),checkY148_54 (Or.inr (Or.inr rfl))⟩
end
end Koala6979.Solve12.Packs
