import ProximityPrize.SubmissionLower.Pack86
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
namespace Koala6979.Solve12.Packs
noncomputable section
open K1_13 (Shape InBox)
open Proof07 (dot Packing PairCheck)
variable {a:Shape}
def vZ8:Shape:= ⟨621036475957734912000,3133076134297903257600,25761854763367372800⟩
def rootZ8:Shape:= ⟨118,52,17⟩
def tZ8a:Shape:= ⟨5730710763630451200,64122181428712780800,199838215819892736000⟩
theorem fZ8a:Front rootZ8 vZ8 tZ8a 90 2 50:=
  (Front.join 26
    (Front.join 14
    (Front.join 8
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
    (Front.join 38
    (front (by unfold Three; decide +kernel))
    (Front.join 44
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))))
theorem gZ8a:Back rootZ8 tZ8a 117 2 26:=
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
def tZ8b:Shape:= ⟨5730710763630451200,20821806891500870400,62866448591021644800⟩
theorem fZ8b:Front rootZ8 vZ8 tZ8b 117 2 50:=
  (Front.join 26
    (front (by unfold Three; decide +kernel))
    (Front.join 38
    (front (by unfold Three; decide +kernel))
    (Front.join 44
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))))
theorem gZ8b:Back rootZ8 tZ8b 27 2 26:=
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
theorem checkZ8 (ha:Ray a):PairCheck rootZ8 vZ8 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootZ8 118 52 z ≤ dot vZ8 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 118 at hb
  change x.j + y.j ≤ 52 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  by_cases h:x.b ≤ 90
  · exact pair fZ8a gZ8a hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fZ8b gZ8b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packZ8:Packing rootZ8 vZ8:=
  ⟨checkZ8 (Or.inl rfl),checkZ8 (Or.inr (Or.inl rfl)),checkZ8 (Or.inr (Or.inr rfl))⟩
end
end Koala6979.Solve12.Packs
