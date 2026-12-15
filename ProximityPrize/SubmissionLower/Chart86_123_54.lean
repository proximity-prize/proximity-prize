import ProximityPrize.SubmissionLower.Pack86
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
namespace Koala6979.Solve12.Packs
noncomputable section
open K1_13 (Shape InBox)
open Proof07 (dot Packing PairCheck)
variable {a:Shape}
def vY123_54:Shape:= ⟨620690678769973248000,3234534864807025612800,87042099370044211200⟩
def rootY123_54:Shape:= ⟨123,54,16⟩
def tY123_54a:Shape:= ⟨6446967820480750934,66878651454292258134,208195038499517568000⟩
theorem fY123_54a:Front rootY123_54 vY123_54 tY123_54a 90 2 52:=
  (Front.join 27
    (Front.join 14
    (Front.join 8
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 21
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
    (Front.join 40
    (Front.join 34
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 46
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))))
theorem gY123_54a:Back rootY123_54 tY123_54a 122 2 27:=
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
    (Back.join 17
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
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
def tY123_54b:Shape:= ⟨6446967820480750934,24120473420839714134,72744723839594086400⟩
theorem fY123_54b:Front rootY123_54 vY123_54 tY123_54b 122 2 52:=
  (Front.join 27
    (front (by unfold Three; decide +kernel))
    (Front.join 40
    (front (by unfold Three; decide +kernel))
    (Front.join 46
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))))
theorem gY123_54b:Back rootY123_54 tY123_54b 32 2 27:=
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
theorem checkY123_54 (ha:Ray a):PairCheck rootY123_54 vY123_54 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY123_54 123 54 z ≤ dot vY123_54 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 123 at hb
  change x.j + y.j ≤ 54 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  by_cases h:x.b ≤ 90
  · exact pair fY123_54a gY123_54a hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fY123_54b gY123_54b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY123_54:Packing rootY123_54 vY123_54:=
  ⟨checkY123_54 (Or.inl rfl),checkY123_54 (Or.inr (Or.inl rfl)),checkY123_54 (Or.inr (Or.inr rfl))⟩
end
end Koala6979.Solve12.Packs
