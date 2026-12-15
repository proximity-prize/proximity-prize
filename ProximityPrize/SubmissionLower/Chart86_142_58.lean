import ProximityPrize.SubmissionLower.Pack86
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
namespace Koala6979.Solve12.Packs
noncomputable section
open K1_13 (Shape InBox)
open Proof07 (dot Packing PairCheck)
variable {a:Shape}
def vY142_58:Shape:= ⟨722190554768511590400,4027053873432412569600,49300771742359142400⟩
def rootY142_58:Shape:= ⟨142,58,18⟩
def tY142_58a:Shape:= ⟨6446967820480750934,77064968650660992000,239950964682091929600⟩
theorem fY142_58a:Front rootY142_58 vY142_58 tY142_58a 90 2 56:=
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
theorem gY142_58a:Back rootY142_58 tY142_58a 141 2 29:=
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
def tY142_58bl:Shape:= ⟨6446967820480750934,33147199894568584534,99963953833176012800⟩
theorem fY142_58bl:Front rootY142_58 vY142_58 tY142_58bl 141 2 29:=
  (front (by unfold Three; decide +kernel))
theorem gY142_58bl:Back rootY142_58 tY142_58bl 51 2 29:=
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
def tY142_58bhl:Shape:= ⟨6446967820480750934,33147199894568584534,99963953833176012800⟩
theorem fY142_58bhl:Front rootY142_58 vY142_58 tY142_58bhl 141 30 43:=
  (front (by unfold Three; decide +kernel))
theorem gY142_58bhl:Back rootY142_58 tY142_58bhl 51 2 28:=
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
def tY142_58bhh:Shape:= ⟨2865873228782361600,28529516568355200000,89528156448844953600⟩
theorem fY142_58bhh:Front rootY142_58 vY142_58 tY142_58bhh 141 44 56:=
  (Front.join 50
    (front (by unfold Three; decide +kernel))
    (Front.join 53
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY142_58bhh:Back rootY142_58 tY142_58bhh 51 2 14:=
  (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
theorem checkY142_58 (ha:Ray a):PairCheck rootY142_58 vY142_58 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY142_58 142 58 z ≤ dot vY142_58 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 142 at hb
  change x.j + y.j ≤ 58 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  by_cases h:x.b ≤ 90
  · exact pair fY142_58a gY142_58a hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY142_58b :x.j ≤ 29
    · exact pair fY142_58bl gY142_58bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY142_58bh :x.j ≤ 43
      · exact pair fY142_58bhl gY142_58bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY142_58bhh gY142_58bhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY142_58:Packing rootY142_58 vY142_58:=
  ⟨checkY142_58 (Or.inl rfl),checkY142_58 (Or.inr (Or.inl rfl)),checkY142_58 (Or.inr (Or.inr rfl))⟩
end
end Koala6979.Solve12.Packs
