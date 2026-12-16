import ProximityPrize.SubmissionLower.Pack86
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
namespace Koala6979.Solve12.Packs
noncomputable section
open K1_13 (Shape InBox)
open Proof07 (dot Packing PairCheck)
variable {a:Shape}
def vY132_52:Shape:= ⟨573201118408555008000,3319271800211436595200,46929591589430476800⟩
def rootY132_52:Shape:= ⟨132,52,16⟩
def tY132_52a:Shape:= ⟨5730710763630451200,71672140641515904000,223237319322842265600⟩
theorem fY132_52a:Front rootY132_52 vY132_52 tY132_52a 90 2 50:=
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
    (Front.join 38
    (front (by unfold Three; decide +kernel))
    (Front.join 44
    (front (by unfold Three; decide +kernel))
    (Front.join 47
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))))
theorem gY132_52a:Back rootY132_52 tY132_52a 131 2 26:=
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
def tY132_52b:Shape:= ⟨5730710763630451200,27317180300172787200,82465090000488057600⟩
theorem fY132_52b:Front rootY132_52 vY132_52 tY132_52b 131 2 50:=
  (Front.join 26
    (front (by unfold Three; decide +kernel))
    (Front.join 38
    (front (by unfold Three; decide +kernel))
    (Front.join 44
    (front (by unfold Three; decide +kernel))
    (Front.join 47
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))))
theorem gY132_52b:Back rootY132_52 tY132_52b 41 2 26:=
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
theorem checkY132_52 (ha:Ray a):PairCheck rootY132_52 vY132_52 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY132_52 132 52 z ≤ dot vY132_52 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 132 at hb
  change x.j + y.j ≤ 52 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  by_cases h:x.b ≤ 90
  · exact pair fY132_52a gY132_52a hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fY132_52b gY132_52b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY132_52:Packing rootY132_52 vY132_52:=
  ⟨checkY132_52 (Or.inl rfl),checkY132_52 (Or.inr (Or.inl rfl)),checkY132_52 (Or.inr (Or.inr rfl))⟩
end
end Koala6979.Solve12.Packs
