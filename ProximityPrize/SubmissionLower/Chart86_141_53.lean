import ProximityPrize.SubmissionLower.Pack86
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
namespace Koala6979.Solve12.Packs
noncomputable section
open K1_13 (Shape InBox)
open Proof07 (dot Packing PairCheck)
variable {a:Shape}
def vY141_53:Shape:= ⟨596723600080359014400,3599791999292307916800,71407109171291904000⟩
def rootY141_53:Shape:= ⟨141,53,16⟩
def tY141_53a:Shape:= ⟨5730710763630451200,76525685849746483200,238279600146166963200⟩
theorem fY141_53a:Front rootY141_53 vY141_53 tY141_53a 90 2 51:=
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
theorem gY141_53a:Back rootY141_53 tY141_53a 140 2 26:=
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
def tY141_53b:Shape:= ⟨5730710763630451200,31590253932415507200,95358410215400563200⟩
theorem fY141_53b:Front rootY141_53 vY141_53 tY141_53b 140 2 51:=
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
theorem gY141_53b:Back rootY141_53 tY141_53b 50 2 26:=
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
theorem checkY141_53 (ha:Ray a):PairCheck rootY141_53 vY141_53 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY141_53 141 53 z ≤ dot vY141_53 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 141 at hb
  change x.j + y.j ≤ 53 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  by_cases h:x.b ≤ 90
  · exact pair fY141_53a gY141_53a hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fY141_53b gY141_53b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY141_53:Packing rootY141_53 vY141_53:=
  ⟨checkY141_53 (Or.inl rfl),checkY141_53 (Or.inr (Or.inl rfl)),checkY141_53 (Or.inr (Or.inr rfl))⟩
end
end Koala6979.Solve12.Packs
