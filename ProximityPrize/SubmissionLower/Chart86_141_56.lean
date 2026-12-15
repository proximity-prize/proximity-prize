import ProximityPrize.SubmissionLower.Pack86
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
namespace Koala6979.Solve12.Packs
noncomputable section
open K1_13 (Shape InBox)
open Proof07 (dot Packing PairCheck)
variable {a:Shape}
def vY141_56:Shape:= ⟨670502023064976384000,3835440781768544716800,71011912314884659200⟩
def rootY141_56:Shape:= ⟨141,56,17⟩
def tY141_56a:Shape:= ⟨6446967820480750934,76525685849746483200,238279600146166963200⟩
theorem fY141_56a:Front rootY141_56 vY141_56 tY141_56a 90 2 54:=
  (Front.join 28
    (Front.join 15
    (Front.join 8
    (Front.join 5
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
    (Front.join 22
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
    (Front.join 41
    (front (by unfold Three; decide +kernel))
    (Front.join 48
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))))
theorem gY141_56a:Back rootY141_56 tY141_56a 140 2 28:=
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
def tY141_56b:Shape:= ⟨6446967820480750934,32672109027530222934,98531362780882227200⟩
theorem fY141_56b:Front rootY141_56 vY141_56 tY141_56b 140 2 54:=
  (Front.join 28
    (front (by unfold Three; decide +kernel))
    (Front.join 41
    (front (by unfold Three; decide +kernel))
    (Front.join 48
    (front (by unfold Three; decide +kernel))
    (Front.join 51
    (Front.join 50
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel))))))
theorem gY141_56b:Back rootY141_56 tY141_56b 50 2 28:=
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
theorem checkY141_56 (ha:Ray a):PairCheck rootY141_56 vY141_56 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY141_56 141 56 z ≤ dot vY141_56 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 141 at hb
  change x.j + y.j ≤ 56 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  by_cases h:x.b ≤ 90
  · exact pair fY141_56a gY141_56a hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fY141_56b gY141_56b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY141_56:Packing rootY141_56 vY141_56:=
  ⟨checkY141_56 (Or.inl rfl),checkY141_56 (Or.inr (Or.inl rfl)),checkY141_56 (Or.inr (Or.inr rfl))⟩
end
end Koala6979.Solve12.Packs
