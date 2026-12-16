import ProximityPrize.SubmissionLower.Pack86
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
namespace Koala6979.Solve12.Packs
noncomputable section
open K1_13 (Shape InBox)
open Proof07 (dot Packing PairCheck)
variable {a:Shape}
def vY139_53:Shape:= ⟨596723600080359014400,3552302438930889676800,70616715458477414400⟩
def rootY139_53:Shape:= ⟨139,53,16⟩
def tY139_53a:Shape:= ⟨5730710763630451200,75447120247917465600,234936871074317030400⟩
theorem fY139_53a:Front rootY139_53 vY139_53 tY139_53a 90 2 51:=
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
theorem gY139_53a:Back rootY139_53 tY139_53a 138 2 26:=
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
def tY139_53b:Shape:= ⟨5730710763630451200,30640682014139347200,92493227945420006400⟩
theorem fY139_53b:Front rootY139_53 vY139_53 tY139_53b 138 2 51:=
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
theorem gY139_53b:Back rootY139_53 tY139_53b 48 2 26:=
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
theorem checkY139_53 (ha:Ray a):PairCheck rootY139_53 vY139_53 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY139_53 139 53 z ≤ dot vY139_53 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 139 at hb
  change x.j + y.j ≤ 53 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  by_cases h:x.b ≤ 90
  · exact pair fY139_53a gY139_53a hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fY139_53b gY139_53b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY139_53:Packing rootY139_53 vY139_53:=
  ⟨checkY139_53 (Or.inl rfl),checkY139_53 (Or.inr (Or.inl rfl)),checkY139_53 (Or.inr (Or.inr rfl))⟩
end
end Koala6979.Solve12.Packs
