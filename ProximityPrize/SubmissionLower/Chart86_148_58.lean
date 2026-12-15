import ProximityPrize.SubmissionLower.Pack86
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
namespace Koala6979.Solve12.Packs
noncomputable section
open K1_13 (Shape InBox)
open Proof07 (dot Packing PairCheck)
variable {a:Shape}
def vY148_58:Shape:= ⟨722190554768511590400,4184046057098468044800,51079156857055641600⟩
def rootY148_58:Shape:= ⟨148,58,18⟩
def tY148_58a:Shape:= ⟨6446967820480750934,80300665456148044800,249979151897641728000⟩
theorem fY148_58a:Front rootY148_58 vY148_58 tY148_58a 90 2 56:=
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
theorem gY148_58a:Back rootY148_58 tY148_58a 147 2 29:=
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
def tY148_58bl:Shape:= ⟨6446967820480750934,35997745096798754134,108559500146938726400⟩
theorem fY148_58bl:Front rootY148_58 vY148_58 tY148_58bl 147 2 29:=
  (front (by unfold Three; decide +kernel))
theorem gY148_58bl:Back rootY148_58 tY148_58bl 57 2 29:=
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
def tY148_58bhl:Shape:= ⟨6446967820480750934,35997745096798754134,108559500146938726400⟩
theorem fY148_58bhl:Front rootY148_58 vY148_58 tY148_58bhl 147 30 43:=
  (front (by unfold Three; decide +kernel))
theorem gY148_58bhl:Back rootY148_58 tY148_58bhl 57 2 28:=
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
def tY148_58bhh:Shape:= ⟨2865873228782361600,31765213373842252800,99556343664394752000⟩
theorem fY148_58bhh:Front rootY148_58 vY148_58 tY148_58bhh 147 44 56:=
  (Front.join 50
    (front (by unfold Three; decide +kernel))
    (Front.join 53
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY148_58bhh:Back rootY148_58 tY148_58bhh 57 2 14:=
  (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
theorem checkY148_58 (ha:Ray a):PairCheck rootY148_58 vY148_58 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY148_58 148 58 z ≤ dot vY148_58 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 148 at hb
  change x.j + y.j ≤ 58 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  by_cases h:x.b ≤ 90
  · exact pair fY148_58a gY148_58a hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY148_58b :x.j ≤ 29
    · exact pair fY148_58bl gY148_58bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY148_58bh :x.j ≤ 43
      · exact pair fY148_58bhl gY148_58bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY148_58bhh gY148_58bhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY148_58:Packing rootY148_58 vY148_58:=
  ⟨checkY148_58 (Or.inl rfl),checkY148_58 (Or.inr (Or.inl rfl)),checkY148_58 (Or.inr (Or.inr rfl))⟩
end
end Koala6979.Solve12.Packs
