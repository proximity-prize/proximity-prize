import ProximityPrize.SubmissionLower.Pack86
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
namespace Koala6979.Solve12.Packs
noncomputable section
open K1_13 (Shape InBox)
open Proof07 (dot Packing PairCheck)
variable {a:Shape}
def vY128_53:Shape:= ⟨596723600080359014400,3291109856943089356800,66269550037997721600⟩
def rootY128_53:Shape:= ⟨128,53,16⟩
def tY128_53a:Shape:= ⟨5730710763630451200,69515009437857868800,216551861179142400000⟩
theorem fY128_53a:Front rootY128_53 vY128_53 tY128_53a 90 2 51:=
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
theorem gY128_53a:Back rootY128_53 tY128_53a 127 2 26:=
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
def tY128_53b:Shape:= ⟨5730710763630451200,25418036463620467200,76734725460526944000⟩
theorem fY128_53b:Front rootY128_53 vY128_53 tY128_53b 127 2 51:=
  (Front.join 26
    (front (by unfold Three; decide +kernel))
    (Front.join 39
    (front (by unfold Three; decide +kernel))
    (Front.join 45
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))))
theorem gY128_53b:Back rootY128_53 tY128_53b 37 2 26:=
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
theorem checkY128_53 (ha:Ray a):PairCheck rootY128_53 vY128_53 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY128_53 128 53 z ≤ dot vY128_53 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 128 at hb
  change x.j + y.j ≤ 53 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  by_cases h:x.b ≤ 90
  · exact pair fY128_53a gY128_53a hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fY128_53b gY128_53b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY128_53:Packing rootY128_53 vY128_53:=
  ⟨checkY128_53 (Or.inl rfl),checkY128_53 (Or.inr (Or.inl rfl)),checkY128_53 (Or.inr (Or.inr rfl))⟩
end
end Koala6979.Solve12.Packs
