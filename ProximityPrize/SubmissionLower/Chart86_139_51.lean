import ProximityPrize.SubmissionLower.Pack86
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
namespace Koala6979.Solve12.Packs
noncomputable section
open K1_13 (Shape InBox)
open Proof07 (dot Packing PairCheck)
variable {a:Shape}
def vY139_51:Shape:= ⟨549777436566799564800,3390115089341972736000,95440034662917120000⟩
def rootY139_51:Shape:= ⟨139,51,15⟩
def tY139_51a:Shape:= ⟨5730710763630451200,75447120247917465600,234936871074317030400⟩
theorem fY139_51a:Front rootY139_51 vY139_51 tY139_51a 90 2 49:=
  (Front.join 25
    (Front.join 13
    (Front.join 7
    (Front.join 4
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
    (Front.join 19
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
    (Front.join 37
    (front (by unfold Three; decide +kernel))
    (Front.join 43
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))))
theorem gY139_51a:Back rootY139_51 tY139_51a 138 2 25:=
  (Back.join 13
    (Back.join 7
    (Back.join 4
    (back (by unfold Three; decide +kernel))
    (Back.join 6
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))
    (Back.join 10
    (Back.join 9
    (Back.join 8
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))
    (Back.join 19
    (Back.join 16
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 22
    (Back.join 21
    (Back.join 20
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 24
    (Back.join 23
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))))
def tY139_51b:Shape:= ⟨5730710763630451200,30640682014139347200,92493227945420006400⟩
theorem fY139_51b:Front rootY139_51 vY139_51 tY139_51b 138 2 49:=
  (Front.join 25
    (front (by unfold Three; decide +kernel))
    (Front.join 37
    (front (by unfold Three; decide +kernel))
    (Front.join 43
    (front (by unfold Three; decide +kernel))
    (Front.join 46
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))))
theorem gY139_51b:Back rootY139_51 tY139_51b 48 2 25:=
  (Back.join 13
    (Back.join 7
    (Back.join 4
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 10
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 19
    (Back.join 16
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 22
    (Back.join 21
    (Back.join 20
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 24
    (Back.join 23
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))))
theorem checkY139_51 (ha:Ray a):PairCheck rootY139_51 vY139_51 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY139_51 139 51 z ≤ dot vY139_51 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 139 at hb
  change x.j + y.j ≤ 51 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  by_cases h:x.b ≤ 90
  · exact pair fY139_51a gY139_51a hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fY139_51b gY139_51b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY139_51:Packing rootY139_51 vY139_51:=
  ⟨checkY139_51 (Or.inl rfl),checkY139_51 (Or.inr (Or.inl rfl)),checkY139_51 (Or.inr (Or.inr rfl))⟩
end
end Koala6979.Solve12.Packs
