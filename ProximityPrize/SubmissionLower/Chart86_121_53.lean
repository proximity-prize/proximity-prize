import ProximityPrize.SubmissionLower.Pack86
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
namespace Koala6979.Solve12.Packs
noncomputable section
open K1_13 (Shape InBox)
open Proof07 (dot Packing PairCheck)
variable {a:Shape}
def vY121_53:Shape:= ⟨596723600080359014400,3124896395678125516800,63503172043147008000⟩
def rootY121_53:Shape:= ⟨121,53,16⟩
def tY121_53a:Shape:= ⟨5730710763630451200,65740029831456307200,204852309427667635200⟩
theorem fY121_53a:Front rootY121_53 vY121_53 tY121_53a 90 2 51:=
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
theorem gY121_53a:Back rootY121_53 tY121_53a 120 2 26:=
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
def tY121_53b:Shape:= ⟨5730710763630451200,22094534749653907200,66706587515594995200⟩
theorem fY121_53b:Front rootY121_53 vY121_53 tY121_53b 120 2 51:=
  (Front.join 26
    (front (by unfold Three; decide +kernel))
    (Front.join 39
    (front (by unfold Three; decide +kernel))
    (Front.join 45
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))))
theorem gY121_53b:Back rootY121_53 tY121_53b 30 2 26:=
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
theorem checkY121_53 (ha:Ray a):PairCheck rootY121_53 vY121_53 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY121_53 121 53 z ≤ dot vY121_53 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 121 at hb
  change x.j + y.j ≤ 53 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  by_cases h:x.b ≤ 90
  · exact pair fY121_53a gY121_53a hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fY121_53b gY121_53b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY121_53:Packing rootY121_53 vY121_53:=
  ⟨checkY121_53 (Or.inl rfl),checkY121_53 (Or.inr (Or.inl rfl)),checkY121_53 (Or.inr (Or.inr rfl))⟩
end
end Koala6979.Solve12.Packs
