import ProximityPrize.SubmissionLower.Pack86
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
namespace Koala6979.Solve12.Packs
noncomputable section
open K1_13 (Shape InBox)
open Proof07 (dot Packing PairCheck)
variable {a:Shape}
def vY138_58:Shape:= ⟨722190554768511590400,3922392417655042252800,48115181665894809600⟩
def rootY138_58:Shape:= ⟨138,58,18⟩
def tY138_58a:Shape:= ⟨6446967820480750934,74907837447002956800,233265506538392064000⟩
theorem fY138_58a:Front rootY138_58 vY138_58 tY138_58a 90 2 56:=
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
theorem gY138_58a:Back rootY138_58 tY138_58a 137 2 29:=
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
def tY138_58bl:Shape:= ⟨6446967820480750934,31246836426415138134,94233589624000870400⟩
theorem fY138_58bl:Front rootY138_58 vY138_58 tY138_58bl 137 2 29:=
  (front (by unfold Three; decide +kernel))
theorem gY138_58bl:Back rootY138_58 tY138_58bl 47 2 29:=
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
def tY138_58bhl:Shape:= ⟨6446967820480750934,31246836426415138134,94233589624000870400⟩
theorem fY138_58bhl:Front rootY138_58 vY138_58 tY138_58bhl 137 30 43:=
  (front (by unfold Three; decide +kernel))
theorem gY138_58bhl:Back rootY138_58 tY138_58bhl 47 2 28:=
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
def tY138_58bhh:Shape:= ⟨2865873228782361600,26372385364697164800,82842698305145088000⟩
theorem fY138_58bhh:Front rootY138_58 vY138_58 tY138_58bhh 137 44 56:=
  (Front.join 50
    (front (by unfold Three; decide +kernel))
    (Front.join 53
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY138_58bhh:Back rootY138_58 tY138_58bhh 47 2 14:=
  (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
theorem checkY138_58 (ha:Ray a):PairCheck rootY138_58 vY138_58 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY138_58 138 58 z ≤ dot vY138_58 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 138 at hb
  change x.j + y.j ≤ 58 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  by_cases h:x.b ≤ 90
  · exact pair fY138_58a gY138_58a hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY138_58b :x.j ≤ 29
    · exact pair fY138_58bl gY138_58bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY138_58bh :x.j ≤ 43
      · exact pair fY138_58bhl gY138_58bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY138_58bhh gY138_58bhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY138_58:Packing rootY138_58 vY138_58:=
  ⟨checkY138_58 (Or.inl rfl),checkY138_58 (Or.inr (Or.inl rfl)),checkY138_58 (Or.inr (Or.inr rfl))⟩
end
end Koala6979.Solve12.Packs
