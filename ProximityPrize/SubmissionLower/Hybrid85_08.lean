import ProximityPrize.SubmissionLower.Solve12Pack
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
namespace Koala6979.Solve12.Packs
noncomputable section
open K1_13 (Shape InBox)
open Proof07 (dot Packing PairCheck)
variable {a:Shape}
def vA08:Shape:= ⟨573201118408555008000,3179470701234043238400,45151206474733977600⟩
def rootA08:Shape:= ⟨126,52,16⟩
def tA08a:Shape:= ⟨5730710763630451200,68436443836028851200,213209132107292467200⟩
theorem fA08a:Front rootA08 vA08 tA08a 90 2 50:=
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
theorem gA08a:Back rootA08 tA08a 125 2 26:=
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
def tA08b:Shape:= ⟨5730710763630451200,24468464545344307200,73869543190546387200⟩
theorem fA08b:Front rootA08 vA08 tA08b 125 2 50:=
  (Front.join 26
    (front (by unfold Three; decide +kernel))
    (Front.join 38
    (front (by unfold Three; decide +kernel))
    (Front.join 44
    (front (by unfold Three; decide +kernel))
    (Front.join 47
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))))
theorem gA08b:Back rootA08 tA08b 35 2 26:=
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
theorem checkA08 (ha:Ray a):PairCheck rootA08 vA08 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootA08 126 52 z ≤ dot vA08 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 126 at hb
  change x.j + y.j ≤ 52 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  by_cases h:x.b ≤ 90
  · exact pair fA08a gA08a hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fA08b gA08b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packA08:Packing rootA08 vA08:=
  ⟨checkA08 (Or.inl rfl),checkA08 (Or.inr (Or.inl rfl)),checkA08 (Or.inr (Or.inr rfl))⟩
end
end Koala6979.Solve12.Packs
