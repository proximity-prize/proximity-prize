import ProximityPrize.SubmissionLower.Pack86
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
namespace Koala6979.Solve12.Packs
noncomputable section
open K1_13 (Shape InBox)
open Proof07 (dot Packing PairCheck)
variable {a:Shape}
def vZ0:Shape:= ⟨550123233754561228800,3251787727230232012800,28725827490741196800⟩
def rootZ0:Shape:= ⟨132,49,16⟩
def tZ0a:Shape:= ⟨5730710763630451200,71672140641515904000,223237319322842265600⟩
theorem fZ0a:Front rootZ0 vZ0 tZ0a 90 2 47:=
  (Front.join 24
    (Front.join 13
    (Front.join 7
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 19
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
    (Front.join 36
    (front (by unfold Three; decide +kernel))
    (Front.join 42
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))))
theorem gZ0a:Back rootZ0 tZ0a 131 2 24:=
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
    (Back.join 18
    (Back.join 17
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))
    (Back.join 22
    (Back.join 21
    (Back.join 20
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 23
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))))
def tZ0b:Shape:= ⟨5730710763630451200,27317180300172787200,82465090000488057600⟩
theorem fZ0b:Front rootZ0 vZ0 tZ0b 131 2 47:=
  (Front.join 24
    (front (by unfold Three; decide +kernel))
    (Front.join 36
    (front (by unfold Three; decide +kernel))
    (Front.join 42
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))))
theorem gZ0b:Back rootZ0 tZ0b 41 2 24:=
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
    (Back.join 23
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))))
theorem checkZ0 (ha:Ray a):PairCheck rootZ0 vZ0 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootZ0 132 49 z ≤ dot vZ0 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 132 at hb
  change x.j + y.j ≤ 49 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  by_cases h:x.b ≤ 90
  · exact pair fZ0a gZ0a hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fZ0b gZ0b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packZ0:Packing rootZ0 vZ0:=
  ⟨checkZ0 (Or.inl rfl),checkZ0 (Or.inr (Or.inl rfl)),checkZ0 (Or.inr (Or.inr rfl))⟩
end
end Koala6979.Solve12.Packs
