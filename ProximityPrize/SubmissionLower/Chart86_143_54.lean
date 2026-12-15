import ProximityPrize.SubmissionLower.Pack86
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
namespace Koala6979.Solve12.Packs
noncomputable section
open K1_13 (Shape InBox)
open Proof07 (dot Packing PairCheck)
variable {a:Shape}
def vY143_54:Shape:= ⟨620690678769973248000,3718322408777412556800,96922023244012339200⟩
def rootY143_54:Shape:= ⟨143,54,16⟩
def tY143_54a:Shape:= ⟨6446967820480750934,77604251451575500800,241622329218016896000⟩
theorem fY143_54a:Front rootY143_54 vY143_54 tY143_54a 90 2 52:=
  (Front.join 27
    (Front.join 14
    (Front.join 8
    (Front.join 5
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
    (Front.join 21
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
    (Front.join 40
    (front (by unfold Three; decide +kernel))
    (Front.join 46
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))))
theorem gY143_54a:Back rootY143_54 tY143_54a 142 2 27:=
  (Back.join 14
    (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 21
    (Back.join 18
    (Back.join 16
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 20
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 24
    (Back.join 23
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 26
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))))
def tY143_54b:Shape:= ⟨6446967820480750934,33622290761606946134,101396544885469798400⟩
theorem fY143_54b:Front rootY143_54 vY143_54 tY143_54b 142 2 52:=
  (Front.join 27
    (front (by unfold Three; decide +kernel))
    (Front.join 40
    (front (by unfold Three; decide +kernel))
    (Front.join 46
    (front (by unfold Three; decide +kernel))
    (Front.join 49
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))))
theorem gY143_54b:Back rootY143_54 tY143_54b 52 2 27:=
  (Back.join 14
    (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 21
    (Back.join 18
    (Back.join 16
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 20
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 24
    (Back.join 23
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 26
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))))
theorem checkY143_54 (ha:Ray a):PairCheck rootY143_54 vY143_54 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY143_54 143 54 z ≤ dot vY143_54 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 143 at hb
  change x.j + y.j ≤ 54 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  by_cases h:x.b ≤ 90
  · exact pair fY143_54a gY143_54a hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fY143_54b gY143_54b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY143_54:Packing rootY143_54 vY143_54:=
  ⟨checkY143_54 (Or.inl rfl),checkY143_54 (Or.inr (Or.inl rfl)),checkY143_54 (Or.inr (Or.inr rfl))⟩
end
end Koala6979.Solve12.Packs
