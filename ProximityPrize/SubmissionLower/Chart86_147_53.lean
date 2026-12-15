import ProximityPrize.SubmissionLower.Pack86
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
namespace Koala6979.Solve12.Packs
noncomputable section
open K1_13 (Shape InBox)
open Proof07 (dot Packing PairCheck)
variable {a:Shape}
def vY147_53:Shape:= ⟨596723600080359014400,3742260680376562636800,73778290309735372800⟩
def rootY147_53:Shape:= ⟨147,53,16⟩
def tY147_53a:Shape:= ⟨5730710763630451200,79761382655233536000,248307787361716761600⟩
theorem fY147_53a:Front rootY147_53 vY147_53 tY147_53a 90 2 51:=
  (Front.join 26
    (Front.join 14
    (Front.join 8
    (Front.join 5
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
    (Front.join 20
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
    (Front.join 39
    (front (by unfold Three; decide +kernel))
    (Front.join 45
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))))
theorem gY147_53a:Back rootY147_53 tY147_53a 146 2 26:=
  (Back.join 14
    (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 20
    (Back.join 17
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 23
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))
def tY147_53b:Shape:= ⟨5730710763630451200,34438969687243987200,103953957025342233600⟩
theorem fY147_53b:Front rootY147_53 vY147_53 tY147_53b 146 2 51:=
  (Front.join 26
    (front (by unfold Three; decide +kernel))
    (Front.join 39
    (front (by unfold Three; decide +kernel))
    (Front.join 45
    (front (by unfold Three; decide +kernel))
    (Front.join 48
    (Front.join 47
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel))))))
theorem gY147_53b:Back rootY147_53 tY147_53b 56 2 26:=
  (Back.join 14
    (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 20
    (Back.join 17
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 23
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))
theorem checkY147_53 (ha:Ray a):PairCheck rootY147_53 vY147_53 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY147_53 147 53 z ≤ dot vY147_53 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 147 at hb
  change x.j + y.j ≤ 53 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  by_cases h:x.b ≤ 90
  · exact pair fY147_53a gY147_53a hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fY147_53b gY147_53b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY147_53:Packing rootY147_53 vY147_53:=
  ⟨checkY147_53 (Or.inl rfl),checkY147_53 (Or.inr (Or.inl rfl)),checkY147_53 (Or.inr (Or.inr rfl))⟩
end
end Koala6979.Solve12.Packs
