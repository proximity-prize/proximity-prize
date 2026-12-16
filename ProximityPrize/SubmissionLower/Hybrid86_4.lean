import ProximityPrize.SubmissionLower.Pack86
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
namespace Koala6979.Solve12.Packs
noncomputable section
open K1_13 (Shape InBox)
open Proof07 (dot Packing PairCheck)
variable {a:Shape}
def vZ4:Shape:= ⟨550123233754561228800,3388921244100764006400,29911416581690726400⟩
def rootZ4:Shape:= ⟨138,49,16⟩
def tZ4a:Shape:= ⟨5730710763630451200,74907837447002956800,233265506538392064000⟩
theorem fZ4a:Front rootZ4 vZ4 tZ4a 90 2 47:=
  (Front.join 24
    (Front.join 13
    (Front.join 7
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
    (Front.join 36
    (front (by unfold Three; decide +kernel))
    (Front.join 42
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))))
theorem gZ4a:Back rootZ4 tZ4a 137 2 24:=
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
def tZ4b:Shape:= ⟨5730710763630451200,30165896055001267200,91060636810429728000⟩
theorem fZ4b:Front rootZ4 vZ4 tZ4b 137 2 47:=
  (Front.join 24
    (front (by unfold Three; decide +kernel))
    (Front.join 36
    (front (by unfold Three; decide +kernel))
    (Front.join 42
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))))
theorem gZ4b:Back rootZ4 tZ4b 47 2 24:=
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
theorem checkZ4 (ha:Ray a):PairCheck rootZ4 vZ4 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootZ4 138 49 z ≤ dot vZ4 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 138 at hb
  change x.j + y.j ≤ 49 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  by_cases h:x.b ≤ 90
  · exact pair fZ4a gZ4a hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fZ4b gZ4b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packZ4:Packing rootZ4 vZ4:=
  ⟨checkZ4 (Or.inl rfl),checkZ4 (Or.inr (Or.inl rfl)),checkZ4 (Or.inr (Or.inr rfl))⟩
end
end Koala6979.Solve12.Packs
