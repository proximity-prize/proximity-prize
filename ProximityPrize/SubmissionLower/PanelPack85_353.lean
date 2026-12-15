import ProximityPrize.SubmissionLower.Solve12Pack
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000
namespace Koala6979.Solve12.Packs
noncomputable section
open K1_13 (Shape InBox)
open Proof07 (Eligible dot Packing PairCheck)
variable {a:Shape}
def vU353:Shape:= ⟨748578217221759283200,3940089845682809088000,68640731176441190400⟩
def rootU353:Shape:= ⟨136,59,18⟩
def tU353a:Shape:= ⟨6446967820480750934,73829271845173939200,229922777466542131200⟩
theorem fU353a:Front rootU353 vU353 tU353a 90 2 57:=
  (Front.join 29
    (Front.join 15
    (Front.join 8
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
    (Front.join 43
    (front (by unfold Three; decide +kernel))
    (Front.join 50
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))))
theorem gU353a:Back rootU353 tU353a 135 2 29:=
  (Back.join 15
    (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 12
    (Back.join 10
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 14
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))
    (Back.join 22
    (Back.join 19
    (Back.join 17
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 21
    (Back.join 20
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))
    (Back.join 26
    (Back.join 24
    (Back.join 23
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))))
def tU353b:Shape:= ⟨6446967820480750934,30296654692338414934,91368407519413299200⟩
theorem fU353b:Front rootU353 vU353 tU353b 135 2 57:=
  (Front.join 29
    (front (by unfold Three; decide +kernel))
    (Front.join 43
    (front (by unfold Three; decide +kernel))
    (Front.join 50
    (front (by unfold Three; decide +kernel))
    (Front.join 54
    (Front.join 52
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel))))))
theorem gU353b:Back rootU353 tU353b 45 2 29:=
  (Back.join 15
    (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 12
    (Back.join 10
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))
    (Back.join 22
    (Back.join 19
    (Back.join 17
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 26
    (Back.join 24
    (Back.join 23
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))))

theorem checkU353 (ha:Ray a):PairCheck rootU353 vU353 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootU353 136 59 z ≤ dot vU353 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 136 at hb
  change x.j + y.j ≤ 59 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  by_cases h:x.b ≤ 90
  · exact pair fU353a gU353a hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fU353b gU353b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packU353:Packing rootU353 vU353:=
  ⟨checkU353 (Or.inl rfl),checkU353 (Or.inr (Or.inl rfl)),checkU353 (Or.inr (Or.inr rfl))⟩
end
end Koala6979.Solve12.Packs
