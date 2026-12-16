import ProximityPrize.SubmissionLower.Pack86
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
namespace Koala6979.Solve12.Packs
noncomputable section
open K1_13 (Shape InBox)
open Proof07 (dot Packing PairCheck)
variable {a:Shape}
def vY129_53:Shape:= ⟨596723600080359014400,3314854637123798476800,66664746894404966400⟩
def rootY129_53:Shape:= ⟨129,53,16⟩
def tY129_53a:Shape:= ⟨5730710763630451200,70054292238772377600,218223225715067366400⟩
theorem fY129_53a:Front rootY129_53 vY129_53 tY129_53a 90 2 51:=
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
    (Front.join 33
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 45
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))))
theorem gY129_53a:Back rootY129_53 tY129_53a 128 2 26:=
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
def tY129_53b:Shape:= ⟨5730710763630451200,25892822422758547200,78167316595517222400⟩
theorem fY129_53b:Front rootY129_53 vY129_53 tY129_53b 128 2 51:=
  (Front.join 26
    (front (by unfold Three; decide +kernel))
    (Front.join 39
    (front (by unfold Three; decide +kernel))
    (Front.join 45
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))))
theorem gY129_53b:Back rootY129_53 tY129_53b 38 2 26:=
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
theorem checkY129_53 (ha:Ray a):PairCheck rootY129_53 vY129_53 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY129_53 129 53 z ≤ dot vY129_53 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 129 at hb
  change x.j + y.j ≤ 53 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  by_cases h:x.b ≤ 90
  · exact pair fY129_53a gY129_53a hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fY129_53b gY129_53b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY129_53:Packing rootY129_53 vY129_53:=
  ⟨checkY129_53 (Or.inl rfl),checkY129_53 (Or.inr (Or.inl rfl)),checkY129_53 (Or.inr (Or.inr rfl))⟩
end
end Koala6979.Solve12.Packs
