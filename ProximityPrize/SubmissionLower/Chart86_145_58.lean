import ProximityPrize.SubmissionLower.Pack86
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
namespace Koala6979.Solve12.Packs
noncomputable section
open K1_13 (Shape InBox)
open Proof07 (dot Packing PairCheck)
variable {a:Shape}
def vY145_58:Shape:= ⟨722190554768511590400,4105549965265440307200,50189964299707392000⟩
def rootY145_58:Shape:= ⟨145,58,18⟩
def tY145_58a:Shape:= ⟨6446967820480750934,78682817053404518400,244965058289866828800⟩
theorem fY145_58a:Front rootY145_58 vY145_58 tY145_58a 90 2 56:=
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
theorem gY145_58a:Back rootY145_58 tY145_58a 144 2 29:=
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
def tY145_58bl:Shape:= ⟨6446967820480750934,34572472495683669334,104261726990057369600⟩
theorem fY145_58bl:Front rootY145_58 vY145_58 tY145_58bl 144 2 29:=
  (front (by unfold Three; decide +kernel))
theorem gY145_58bl:Back rootY145_58 tY145_58bl 54 2 29:=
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
def tY145_58bhl:Shape:= ⟨6446967820480750934,34572472495683669334,104261726990057369600⟩
theorem fY145_58bhl:Front rootY145_58 vY145_58 tY145_58bhl 144 30 43:=
  (front (by unfold Three; decide +kernel))
theorem gY145_58bhl:Back rootY145_58 tY145_58bhl 54 2 28:=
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
def tY145_58bhh:Shape:= ⟨2865873228782361600,30147364971098726400,94542250056619852800⟩
theorem fY145_58bhh:Front rootY145_58 vY145_58 tY145_58bhh 144 44 56:=
  (Front.join 50
    (front (by unfold Three; decide +kernel))
    (Front.join 53
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY145_58bhh:Back rootY145_58 tY145_58bhh 54 2 14:=
  (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
theorem checkY145_58 (ha:Ray a):PairCheck rootY145_58 vY145_58 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY145_58 145 58 z ≤ dot vY145_58 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 145 at hb
  change x.j + y.j ≤ 58 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  by_cases h:x.b ≤ 90
  · exact pair fY145_58a gY145_58a hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY145_58b :x.j ≤ 29
    · exact pair fY145_58bl gY145_58bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY145_58bh :x.j ≤ 43
      · exact pair fY145_58bhl gY145_58bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY145_58bhh gY145_58bhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY145_58:Packing rootY145_58 vY145_58:=
  ⟨checkY145_58 (Or.inl rfl),checkY145_58 (Or.inr (Or.inl rfl)),checkY145_58 (Or.inr (Or.inr rfl))⟩
end
end Koala6979.Solve12.Packs
