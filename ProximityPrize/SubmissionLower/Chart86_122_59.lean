import ProximityPrize.SubmissionLower.Pack86
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
namespace Koala6979.Solve12.Packs
noncomputable section
open K1_13 (Shape InBox)
open Proof07 (dot Packing PairCheck)
variable {a:Shape}
def vY122_59:Shape:= ⟨748578217221759283200,3567550392212669798400,63107975186739763200⟩
def rootY122_59:Shape:= ⟨122,59,18⟩
def tY122_59a:Shape:= ⟨6446967820480750934,66403560587253896534,206523673963592601600⟩
theorem fY122_59a:Front rootY122_59 vY122_59 tY122_59a 90 2 57:=
  (Front.join 29
    (Front.join 15
    (Front.join 8
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 22
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
    (Front.join 43
    (Front.join 36
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 50
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))))
theorem gY122_59a:Back rootY122_59 tY122_59a 121 2 29:=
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
def tY122_59b:Shape:= ⟨6446967820480750934,23645382553801352534,71312132787300300800⟩
theorem fY122_59b:Front rootY122_59 vY122_59 tY122_59b 121 2 57:=
  (Front.join 29
    (front (by unfold Three; decide +kernel))
    (Front.join 43
    (front (by unfold Three; decide +kernel))
    (Front.join 50
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))))
theorem gY122_59b:Back rootY122_59 tY122_59b 31 2 29:=
  (Back.join 15
    (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 12
    (Back.join 10
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))
    (Back.join 22
    (Back.join 19
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 26
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))
theorem checkY122_59 (ha:Ray a):PairCheck rootY122_59 vY122_59 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY122_59 122 59 z ≤ dot vY122_59 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 122 at hb
  change x.j + y.j ≤ 59 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  by_cases h:x.b ≤ 90
  · exact pair fY122_59a gY122_59a hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fY122_59b gY122_59b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY122_59:Packing rootY122_59 vY122_59:=
  ⟨checkY122_59 (Or.inl rfl),checkY122_59 (Or.inr (Or.inl rfl)),checkY122_59 (Or.inr (Or.inr rfl))⟩
end
end Koala6979.Solve12.Packs
