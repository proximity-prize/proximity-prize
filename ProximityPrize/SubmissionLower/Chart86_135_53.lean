import ProximityPrize.SubmissionLower.Pack86
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
namespace Koala6979.Solve12.Packs
noncomputable section
open K1_13 (Shape InBox)
open Proof07 (dot Packing PairCheck)
variable {a:Shape}
def vY135_53:Shape:= ⟨596723600080359014400,3457323318208053196800,69035928032848435200⟩
def rootY135_53:Shape:= ⟨135,53,16⟩
def tY135_53a:Shape:= ⟨5730710763630451200,73289989044259430400,228251412930617164800⟩
theorem fY135_53a:Front rootY135_53 vY135_53 tY135_53a 90 2 51:=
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
theorem gY135_53a:Back rootY135_53 tY135_53a 134 2 26:=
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
def tY135_53b:Shape:= ⟨5730710763630451200,28741538177587027200,86762863405458892800⟩
theorem fY135_53b:Front rootY135_53 vY135_53 tY135_53b 134 2 51:=
  (Front.join 26
    (front (by unfold Three; decide +kernel))
    (Front.join 39
    (front (by unfold Three; decide +kernel))
    (Front.join 45
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))))
theorem gY135_53b:Back rootY135_53 tY135_53b 44 2 26:=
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
theorem checkY135_53 (ha:Ray a):PairCheck rootY135_53 vY135_53 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY135_53 135 53 z ≤ dot vY135_53 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 135 at hb
  change x.j + y.j ≤ 53 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  by_cases h:x.b ≤ 90
  · exact pair fY135_53a gY135_53a hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fY135_53b gY135_53b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY135_53:Packing rootY135_53 vY135_53:=
  ⟨checkY135_53 (Or.inl rfl),checkY135_53 (Or.inr (Or.inl rfl)),checkY135_53 (Or.inr (Or.inr rfl))⟩
end
end Koala6979.Solve12.Packs
