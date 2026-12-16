import ProximityPrize.SubmissionLower.Pack86
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
namespace Koala6979.Solve12.Packs
noncomputable section
open K1_13 (Shape InBox)
open Proof07 (dot Packing PairCheck)
variable {a:Shape}
def vZ3:Shape:= ⟨421190062864710451200,3333809937135289548800,23983471126943078400⟩
def rootZ3:Shape:= ⟨106,42,14⟩
def tZ3a:Shape:= ⟨5014464603497472000,57650787817738675200,179781841388793139200⟩
theorem fZ3a:Front rootZ3 vZ3 tZ3a 90 2 40:=
  (Front.join 21
    (front (by unfold Three; decide +kernel))
    (Front.join 31
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gZ3a:Back rootZ3 tZ3a 105 2 21:=
  (Back.join 11
    (Back.join 6
    (Back.join 4
    (back (by unfold Three; decide +kernel))
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 9
    (Back.join 8
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))
    (Back.join 16
    (Back.join 14
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 19
    (Back.join 18
    (Back.join 17
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 20
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))))
def tZ3b:Shape:= ⟨5014464603497472000,18317885868161609143,55393156348904206629⟩
theorem fZ3b:Front rootZ3 vZ3 tZ3b 105 2 40:=
  (Front.join 21
    (front (by unfold Three; decide +kernel))
    (Front.join 31
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gZ3b:Back rootZ3 tZ3b 15 2 21:=
  (Back.join 11
    (Back.join 6
    (Back.join 4
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 16
    (back (by unfold Three; decide +kernel))
    (Back.join 19
    (back (by unfold Three; decide +kernel))
    (Back.join 20
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))))
theorem checkZ3 (ha:Ray a):PairCheck rootZ3 vZ3 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootZ3 106 42 z ≤ dot vZ3 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 106 at hb
  change x.j + y.j ≤ 42 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  by_cases h:x.b ≤ 90
  · exact pair fZ3a gZ3a hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fZ3b gZ3b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packZ3:Packing rootZ3 vZ3:=
  ⟨checkZ3 (Or.inl rfl),checkZ3 (Or.inr (Or.inl rfl)),checkZ3 (Or.inr (Or.inr rfl))⟩
end
end Koala6979.Solve12.Packs
