import ProximityPrize.SubmissionLower.Pack86
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
namespace Koala6979.Solve12.Packs
noncomputable section
open K1_13 (Shape InBox)
open Proof07 (dot Packing PairCheck)
variable {a:Shape}
def vY143_58:Shape:= ⟨722190554768511590400,4053219237376755148800,49597169261475225600⟩
def rootY143_58:Shape:= ⟨143,58,18⟩
def tY143_58a:Shape:= ⟨6446967820480750934,77604251451575500800,241622329218016896000⟩
theorem fY143_58a:Front rootY143_58 vY143_58 tY143_58a 90 2 56:=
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
    (Front.join 53
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))))
theorem gY143_58a:Back rootY143_58 tY143_58a 142 2 29:=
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
def tY143_58bl:Shape:= ⟨6446967820480750934,33622290761606946134,101396544885469798400⟩
theorem fY143_58bl:Front rootY143_58 vY143_58 tY143_58bl 142 2 29:=
  (front (by unfold Three; decide +kernel))
theorem gY143_58bl:Back rootY143_58 tY143_58bl 52 2 29:=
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
    (Back.join 26
    (Back.join 24
    (Back.join 23
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))))
def tY143_58bhl:Shape:= ⟨6446967820480750934,33622290761606946134,101396544885469798400⟩
theorem fY143_58bhl:Front rootY143_58 vY143_58 tY143_58bhl 142 30 43:=
  (front (by unfold Three; decide +kernel))
theorem gY143_58bhl:Back rootY143_58 tY143_58bhl 52 2 28:=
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
def tY143_58bhh:Shape:= ⟨2865873228782361600,29068799369269708800,91199520984769920000⟩
theorem fY143_58bhh:Front rootY143_58 vY143_58 tY143_58bhh 142 44 56:=
  (Front.join 50
    (front (by unfold Three; decide +kernel))
    (Front.join 53
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY143_58bhh:Back rootY143_58 tY143_58bhh 52 2 14:=
  (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
theorem checkY143_58 (ha:Ray a):PairCheck rootY143_58 vY143_58 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY143_58 143 58 z ≤ dot vY143_58 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 143 at hb
  change x.j + y.j ≤ 58 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  by_cases h:x.b ≤ 90
  · exact pair fY143_58a gY143_58a hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY143_58b :x.j ≤ 29
    · exact pair fY143_58bl gY143_58bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY143_58bh :x.j ≤ 43
      · exact pair fY143_58bhl gY143_58bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY143_58bhh gY143_58bhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY143_58:Packing rootY143_58 vY143_58:=
  ⟨checkY143_58 (Or.inl rfl),checkY143_58 (Or.inr (Or.inl rfl)),checkY143_58 (Or.inr (Or.inr rfl))⟩
end
end Koala6979.Solve12.Packs
