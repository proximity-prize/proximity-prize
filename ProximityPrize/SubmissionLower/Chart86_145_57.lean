import ProximityPrize.SubmissionLower.Pack86
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
namespace Koala6979.Solve12.Packs
noncomputable section
open K1_13 (Shape InBox)
open Proof07 (dot Packing PairCheck)
variable {a:Shape}
def vY145_57:Shape:= ⟨695901692145312460800,4008796602408936345600,97416019437710745600⟩
def rootY145_57:Shape:= ⟨145,57,17⟩
def tY145_57a:Shape:= ⟨6446967820480750934,78682817053404518400,244965058289866828800⟩
theorem fY145_57a:Front rootY145_57 vY145_57 tY145_57a 90 2 55:=
  (Front.join 28
    (Front.join 15
    (Front.join 8
    (Front.join 5
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
    (Front.join 22
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
    (Front.join 42
    (front (by unfold Three; decide +kernel))
    (Front.join 49
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))))
theorem gY145_57a:Back rootY145_57 tY145_57a 144 2 28:=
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
    (Back.join 25
    (Back.join 24
    (Back.join 23
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 27
    (Back.join 26
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))))
def tY145_57b:Shape:= ⟨6446967820480750934,34572472495683669334,104261726990057369600⟩
theorem fY145_57b:Front rootY145_57 vY145_57 tY145_57b 144 2 55:=
  (Front.join 28
    (front (by unfold Three; decide +kernel))
    (Front.join 42
    (front (by unfold Three; decide +kernel))
    (Front.join 49
    (front (by unfold Three; decide +kernel))
    (Front.join 52
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))))
theorem gY145_57b:Back rootY145_57 tY145_57b 54 2 28:=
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
    (back (by unfold Three; decide +kernel)))
    (Back.join 25
    (Back.join 24
    (Back.join 23
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 27
    (Back.join 26
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))))
theorem checkY145_57 (ha:Ray a):PairCheck rootY145_57 vY145_57 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY145_57 145 57 z ≤ dot vY145_57 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 145 at hb
  change x.j + y.j ≤ 57 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  by_cases h:x.b ≤ 90
  · exact pair fY145_57a gY145_57a hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fY145_57b gY145_57b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY145_57:Packing rootY145_57 vY145_57:=
  ⟨checkY145_57 (Or.inl rfl),checkY145_57 (Or.inr (Or.inl rfl)),checkY145_57 (Or.inr (Or.inr rfl))⟩
end
end Koala6979.Solve12.Packs
