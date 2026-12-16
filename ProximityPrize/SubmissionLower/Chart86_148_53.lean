import ProximityPrize.SubmissionLower.Pack86
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
namespace Koala6979.Solve12.Packs
noncomputable section
open K1_13 (Shape InBox)
open Proof07 (dot Packing PairCheck)
variable {a:Shape}
def vY148_53:Shape:= ⟨596723600080359014400,3766005460557271756800,74173487166142617600⟩
def rootY148_53:Shape:= ⟨148,53,16⟩
def tY148_53a:Shape:= ⟨5730710763630451200,80300665456148044800,249979151897641728000⟩
theorem fY148_53a:Front rootY148_53 vY148_53 tY148_53a 90 2 51:=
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
theorem gY148_53a:Back rootY148_53 tY148_53a 147 2 26:=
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
def tY148_53b:Shape:= ⟨5730710763630451200,34913755646382067200,105386548160332512000⟩
theorem fY148_53b:Front rootY148_53 vY148_53 tY148_53b 147 2 51:=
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
theorem gY148_53b:Back rootY148_53 tY148_53b 57 2 26:=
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
theorem checkY148_53 (ha:Ray a):PairCheck rootY148_53 vY148_53 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY148_53 148 53 z ≤ dot vY148_53 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 148 at hb
  change x.j + y.j ≤ 53 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  by_cases h:x.b ≤ 90
  · exact pair fY148_53a gY148_53a hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fY148_53b gY148_53b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY148_53:Packing rootY148_53 vY148_53:=
  ⟨checkY148_53 (Or.inl rfl),checkY148_53 (Or.inr (Or.inl rfl)),checkY148_53 (Or.inr (Or.inr rfl))⟩
end
end Koala6979.Solve12.Packs
