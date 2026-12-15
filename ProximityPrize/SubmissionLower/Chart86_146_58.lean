import ProximityPrize.SubmissionLower.Pack86
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
namespace Koala6979.Solve12.Packs
noncomputable section
open K1_13 (Shape InBox)
open Proof07 (dot Packing PairCheck)
variable {a:Shape}
def vY146_58:Shape:= ⟨722190554768511590400,4131715329209782886400,50486361818823475200⟩
def rootY146_58:Shape:= ⟨146,58,18⟩
def tY146_58a:Shape:= ⟨6446967820480750934,79222099854319027200,246636422825791795200⟩
theorem fY146_58a:Front rootY146_58 vY146_58 tY146_58a 90 2 56:=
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
theorem gY146_58a:Back rootY146_58 tY146_58a 145 2 29:=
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
def tY146_58bl:Shape:= ⟨6446967820480750934,35047563362722030934,105694318042351155200⟩
theorem fY146_58bl:Front rootY146_58 vY146_58 tY146_58bl 145 2 29:=
  (front (by unfold Three; decide +kernel))
theorem gY146_58bl:Back rootY146_58 tY146_58bl 55 2 29:=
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
def tY146_58bhl:Shape:= ⟨6446967820480750934,35047563362722030934,105694318042351155200⟩
theorem fY146_58bhl:Front rootY146_58 vY146_58 tY146_58bhl 145 30 43:=
  (front (by unfold Three; decide +kernel))
theorem gY146_58bhl:Back rootY146_58 tY146_58bhl 55 2 28:=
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
def tY146_58bhh:Shape:= ⟨2865873228782361600,30686647772013235200,96213614592544819200⟩
theorem fY146_58bhh:Front rootY146_58 vY146_58 tY146_58bhh 145 44 56:=
  (Front.join 50
    (front (by unfold Three; decide +kernel))
    (Front.join 53
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY146_58bhh:Back rootY146_58 tY146_58bhh 55 2 14:=
  (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
theorem checkY146_58 (ha:Ray a):PairCheck rootY146_58 vY146_58 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY146_58 146 58 z ≤ dot vY146_58 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 146 at hb
  change x.j + y.j ≤ 58 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  by_cases h:x.b ≤ 90
  · exact pair fY146_58a gY146_58a hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY146_58b :x.j ≤ 29
    · exact pair fY146_58bl gY146_58bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY146_58bh :x.j ≤ 43
      · exact pair fY146_58bhl gY146_58bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY146_58bhh gY146_58bhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY146_58:Packing rootY146_58 vY146_58:=
  ⟨checkY146_58 (Or.inl rfl),checkY146_58 (Or.inr (Or.inl rfl)),checkY146_58 (Or.inr (Or.inr rfl))⟩
end
end Koala6979.Solve12.Packs
