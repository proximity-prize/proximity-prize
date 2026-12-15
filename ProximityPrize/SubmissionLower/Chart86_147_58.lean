import ProximityPrize.SubmissionLower.Pack86
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
namespace Koala6979.Solve12.Packs
noncomputable section
open K1_13 (Shape InBox)
open Proof07 (dot Packing PairCheck)
variable {a:Shape}
def vY147_58:Shape:= ⟨722190554768511590400,4157880693154125465600,50782759337939558400⟩
def rootY147_58:Shape:= ⟨147,58,18⟩
def tY147_58a:Shape:= ⟨6446967820480750934,79761382655233536000,248307787361716761600⟩
theorem fY147_58a:Front rootY147_58 vY147_58 tY147_58a 90 2 56:=
  (Front.join 29
    (Front.join 15
    (Front.join 8
    (Front.join 5
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
    (Front.join 43
    (front (by unfold Three; decide +kernel))
    (Front.join 50
    (front (by unfold Three; decide +kernel))
    (Front.join 53
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))))
theorem gY147_58a:Back rootY147_58 tY147_58a 146 2 29:=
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
def tY147_58bl:Shape:= ⟨6446967820480750934,35522654229760392534,107126909094644940800⟩
theorem fY147_58bl:Front rootY147_58 vY147_58 tY147_58bl 146 2 29:=
  (front (by unfold Three; decide +kernel))
theorem gY147_58bl:Back rootY147_58 tY147_58bl 56 2 29:=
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
def tY147_58bhl:Shape:= ⟨6446967820480750934,35522654229760392534,107126909094644940800⟩
theorem fY147_58bhl:Front rootY147_58 vY147_58 tY147_58bhl 146 30 43:=
  (front (by unfold Three; decide +kernel))
theorem gY147_58bhl:Back rootY147_58 tY147_58bhl 56 2 28:=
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
def tY147_58bhh:Shape:= ⟨2865873228782361600,31225930572927744000,97884979128469785600⟩
theorem fY147_58bhh:Front rootY147_58 vY147_58 tY147_58bhh 146 44 56:=
  (Front.join 50
    (front (by unfold Three; decide +kernel))
    (Front.join 53
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY147_58bhh:Back rootY147_58 tY147_58bhh 56 2 14:=
  (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
theorem checkY147_58 (ha:Ray a):PairCheck rootY147_58 vY147_58 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY147_58 147 58 z ≤ dot vY147_58 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 147 at hb
  change x.j + y.j ≤ 58 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  by_cases h:x.b ≤ 90
  · exact pair fY147_58a gY147_58a hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY147_58b :x.j ≤ 29
    · exact pair fY147_58bl gY147_58bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY147_58bh :x.j ≤ 43
      · exact pair fY147_58bhl gY147_58bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY147_58bhh gY147_58bhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY147_58:Packing rootY147_58 vY147_58:=
  ⟨checkY147_58 (Or.inl rfl),checkY147_58 (Or.inr (Or.inl rfl)),checkY147_58 (Or.inr (Or.inr rfl))⟩
end
end Koala6979.Solve12.Packs
