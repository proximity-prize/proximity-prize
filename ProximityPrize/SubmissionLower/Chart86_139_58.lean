import ProximityPrize.SubmissionLower.Pack86
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
namespace Koala6979.Solve12.Packs
noncomputable section
open K1_13 (Shape InBox)
open Proof07 (dot Packing PairCheck)
variable {a:Shape}
def vY139_58:Shape:= ⟨722190554768511590400,3948557781599384832000,48411579185010892800⟩
def rootY139_58:Shape:= ⟨139,58,18⟩
def tY139_58a:Shape:= ⟨6446967820480750934,75447120247917465600,234936871074317030400⟩
theorem fY139_58a:Front rootY139_58 vY139_58 tY139_58a 90 2 56:=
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
theorem gY139_58a:Back rootY139_58 tY139_58a 138 2 29:=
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
def tY139_58bl:Shape:= ⟨6446967820480750934,31721927293453499734,95666180676294656000⟩
theorem fY139_58bl:Front rootY139_58 vY139_58 tY139_58bl 138 2 29:=
  (front (by unfold Three; decide +kernel))
theorem gY139_58bl:Back rootY139_58 tY139_58bl 48 2 29:=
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
def tY139_58bhl:Shape:= ⟨6446967820480750934,31721927293453499734,95666180676294656000⟩
theorem fY139_58bhl:Front rootY139_58 vY139_58 tY139_58bhl 138 30 43:=
  (front (by unfold Three; decide +kernel))
theorem gY139_58bhl:Back rootY139_58 tY139_58bhl 48 2 28:=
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
def tY139_58bhh:Shape:= ⟨2865873228782361600,26911668165611673600,84514062841070054400⟩
theorem fY139_58bhh:Front rootY139_58 vY139_58 tY139_58bhh 138 44 56:=
  (Front.join 50
    (front (by unfold Three; decide +kernel))
    (Front.join 53
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY139_58bhh:Back rootY139_58 tY139_58bhh 48 2 14:=
  (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
theorem checkY139_58 (ha:Ray a):PairCheck rootY139_58 vY139_58 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY139_58 139 58 z ≤ dot vY139_58 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 139 at hb
  change x.j + y.j ≤ 58 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  by_cases h:x.b ≤ 90
  · exact pair fY139_58a gY139_58a hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY139_58b :x.j ≤ 29
    · exact pair fY139_58bl gY139_58bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY139_58bh :x.j ≤ 43
      · exact pair fY139_58bhl gY139_58bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY139_58bhh gY139_58bhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY139_58:Packing rootY139_58 vY139_58:=
  ⟨checkY139_58 (Or.inl rfl),checkY139_58 (Or.inr (Or.inl rfl)),checkY139_58 (Or.inr (Or.inr rfl))⟩
end
end Koala6979.Solve12.Packs
