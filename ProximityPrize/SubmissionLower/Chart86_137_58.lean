import ProximityPrize.SubmissionLower.Pack86
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
namespace Koala6979.Solve12.Packs
noncomputable section
open K1_13 (Shape InBox)
open Proof07 (dot Packing PairCheck)
variable {a:Shape}
def vY137_58:Shape:= ⟨722190554768511590400,3896227053710699673600,47818784146778726400⟩
def rootY137_58:Shape:= ⟨137,58,18⟩
def tY137_58a:Shape:= ⟨6446967820480750934,74368554646088448000,231594142002467097600⟩
theorem fY137_58a:Front rootY137_58 vY137_58 tY137_58a 90 2 56:=
  (Front.join 29
    (Front.join 15
    (Front.join 8
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 22
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
    (Front.join 43
    (front (by unfold Three; decide +kernel))
    (Front.join 50
    (front (by unfold Three; decide +kernel))
    (Front.join 53
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))))
theorem gY137_58a:Back rootY137_58 tY137_58a 136 2 29:=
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
def tY137_58bl:Shape:= ⟨6446967820480750934,30771745559376776534,92800998571707084800⟩
theorem fY137_58bl:Front rootY137_58 vY137_58 tY137_58bl 136 2 29:=
  (front (by unfold Three; decide +kernel))
theorem gY137_58bl:Back rootY137_58 tY137_58bl 46 2 29:=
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
def tY137_58bhl:Shape:= ⟨6446967820480750934,30771745559376776534,92800998571707084800⟩
theorem fY137_58bhl:Front rootY137_58 vY137_58 tY137_58bhl 136 30 43:=
  (front (by unfold Three; decide +kernel))
theorem gY137_58bhl:Back rootY137_58 tY137_58bhl 46 2 28:=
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
def tY137_58bhh:Shape:= ⟨2865873228782361600,25833102563782656000,81171333769220121600⟩
theorem fY137_58bhh:Front rootY137_58 vY137_58 tY137_58bhh 136 44 56:=
  (Front.join 50
    (front (by unfold Three; decide +kernel))
    (Front.join 53
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY137_58bhh:Back rootY137_58 tY137_58bhh 46 2 14:=
  (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
theorem checkY137_58 (ha:Ray a):PairCheck rootY137_58 vY137_58 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY137_58 137 58 z ≤ dot vY137_58 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 137 at hb
  change x.j + y.j ≤ 58 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  by_cases h:x.b ≤ 90
  · exact pair fY137_58a gY137_58a hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY137_58b :x.j ≤ 29
    · exact pair fY137_58bl gY137_58bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY137_58bh :x.j ≤ 43
      · exact pair fY137_58bhl gY137_58bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY137_58bhh gY137_58bhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY137_58:Packing rootY137_58 vY137_58:=
  ⟨checkY137_58 (Or.inl rfl),checkY137_58 (Or.inr (Or.inl rfl)),checkY137_58 (Or.inr (Or.inr rfl))⟩
end
end Koala6979.Solve12.Packs
