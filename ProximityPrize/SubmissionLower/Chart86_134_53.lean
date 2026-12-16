import ProximityPrize.SubmissionLower.Pack86
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
namespace Koala6979.Solve12.Packs
noncomputable section
open K1_13 (Shape InBox)
open Proof07 (dot Packing PairCheck)
variable {a:Shape}
def vY134_53:Shape:= ⟨596723600080359014400,3433578538027344076800,68640731176441190400⟩
def rootY134_53:Shape:= ⟨134,53,16⟩
def tY134_53a:Shape:= ⟨5730710763630451200,72750706243344921600,226580048394692198400⟩
theorem fY134_53a:Front rootY134_53 vY134_53 tY134_53a 90 2 51:=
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
theorem gY134_53a:Back rootY134_53 tY134_53a 133 2 26:=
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
def tY134_53b:Shape:= ⟨5730710763630451200,28266752218448947200,85330272270468614400⟩
theorem fY134_53b:Front rootY134_53 vY134_53 tY134_53b 133 2 51:=
  (Front.join 26
    (front (by unfold Three; decide +kernel))
    (Front.join 39
    (front (by unfold Three; decide +kernel))
    (Front.join 45
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))))
theorem gY134_53b:Back rootY134_53 tY134_53b 43 2 26:=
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
theorem checkY134_53 (ha:Ray a):PairCheck rootY134_53 vY134_53 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY134_53 134 53 z ≤ dot vY134_53 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 134 at hb
  change x.j + y.j ≤ 53 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  by_cases h:x.b ≤ 90
  · exact pair fY134_53a gY134_53a hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fY134_53b gY134_53b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY134_53:Packing rootY134_53 vY134_53:=
  ⟨checkY134_53 (Or.inl rfl),checkY134_53 (Or.inr (Or.inl rfl)),checkY134_53 (Or.inr (Or.inr rfl))⟩
end
end Koala6979.Solve12.Packs
