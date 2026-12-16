import ProximityPrize.SubmissionLower.Pack86
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
namespace Koala6979.Solve12.Packs
noncomputable section
open K1_13 (Shape InBox)
open Proof07 (dot Packing PairCheck)
variable {a:Shape}
def vZ5:Shape:= ⟨77368226191928524800,3677631773808071475200,18845918399495116800⟩
def rootZ5:Shape:= ⟨72,19,6⟩
def tZ5a:Shape:= ⟨2149806864485171200,39315172586645376000,122955447167344281600⟩
theorem fZ5a:Front rootZ5 vZ5 tZ5a 70 2 17:=
  (Front.join 9
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
theorem gZ5a:Back rootZ5 tZ5a 71 2 9:=
  (Back.join 5
    (back (by unfold Three; decide +kernel))
    (Back.join 7
    (back (by unfold Three; decide +kernel))
    (Back.join 8
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))
def tZ5b:Shape:= ⟨2149806864485171200,8213172469529702400,25489371650612172800⟩
theorem fZ5b:Front rootZ5 vZ5 tZ5b 71 2 17:=
  (Front.join 9
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
theorem gZ5b:Back rootZ5 tZ5b 1 2 9:=
  (Back.join 5
    (back (by unfold Three; decide +kernel))
    (Back.join 7
    (back (by unfold Three; decide +kernel))
    (Back.join 8
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))
theorem checkZ5 (ha:Ray a):PairCheck rootZ5 vZ5 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootZ5 72 19 z ≤ dot vZ5 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 72 at hb
  change x.j + y.j ≤ 19 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  by_cases h:x.b ≤ 70
  · exact pair fZ5a gZ5a hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fZ5b gZ5b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packZ5:Packing rootZ5 vZ5:=
  ⟨checkZ5 (Or.inl rfl),checkZ5 (Or.inr (Or.inl rfl)),checkZ5 (Or.inr (Or.inr rfl))⟩
end
end Koala6979.Solve12.Packs
