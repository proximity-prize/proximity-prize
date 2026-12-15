import ProximityPrize.SubmissionLower.Pack86
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
namespace Koala6979.Solve12.Packs
noncomputable section
open K1_13 (Shape InBox)
open Proof07 (dot Packing PairCheck)
variable {a:Shape}
def vZ11:Shape:= ⟨550123233754561228800,3343210071810586675200,29516220218040883200⟩
def rootZ11:Shape:= ⟨136,48,16⟩
def tZ11a:Shape:= ⟨5730710763630451200,73829271845173939200,229922777466542131200⟩
theorem fZ11a:Front rootZ11 vZ11 tZ11a 90 2 46:=
  (Front.join 24
    (Front.join 13
    (Front.join 7
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
    (Front.join 35
    (front (by unfold Three; decide +kernel))
    (Front.join 41
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))))
theorem gZ11a:Back rootZ11 tZ11a 135 2 24:=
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
    (Back.join 23
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))))
def tZ11b:Shape:= ⟨5730710763630451200,29216324136725107200,88195454540449171200⟩
theorem fZ11b:Front rootZ11 vZ11 tZ11b 135 2 46:=
  (Front.join 24
    (front (by unfold Three; decide +kernel))
    (Front.join 35
    (front (by unfold Three; decide +kernel))
    (Front.join 41
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))))
theorem gZ11b:Back rootZ11 tZ11b 45 2 24:=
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
theorem checkZ11 (ha:Ray a):PairCheck rootZ11 vZ11 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootZ11 136 48 z ≤ dot vZ11 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 136 at hb
  change x.j + y.j ≤ 48 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  by_cases h:x.b ≤ 90
  · exact pair fZ11a gZ11a hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fZ11b gZ11b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packZ11:Packing rootZ11 vZ11:=
  ⟨checkZ11 (Or.inl rfl),checkZ11 (Or.inr (Or.inl rfl)),checkZ11 (Or.inr (Or.inr rfl))⟩
end
end Koala6979.Solve12.Packs
