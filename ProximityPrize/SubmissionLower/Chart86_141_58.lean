import ProximityPrize.SubmissionLower.Pack86
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
namespace Koala6979.Solve12.Packs
noncomputable section
open K1_13 (Shape InBox)
open Proof07 (dot Packing PairCheck)
variable {a:Shape}
def vY141_58:Shape:= ⟨722190554768511590400,4000888509488069990400,49004374223243059200⟩
def rootY141_58:Shape:= ⟨141,58,18⟩
def tY141_58a:Shape:= ⟨6446967820480750934,76525685849746483200,238279600146166963200⟩
theorem fY141_58a:Front rootY141_58 vY141_58 tY141_58a 90 2 56:=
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
theorem gY141_58a:Back rootY141_58 tY141_58a 140 2 29:=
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
def tY141_58bl:Shape:= ⟨6446967820480750934,32672109027530222934,98531362780882227200⟩
theorem fY141_58bl:Front rootY141_58 vY141_58 tY141_58bl 140 2 29:=
  (front (by unfold Three; decide +kernel))
theorem gY141_58bl:Back rootY141_58 tY141_58bl 50 2 29:=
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
def tY141_58bhl:Shape:= ⟨6446967820480750934,32672109027530222934,98531362780882227200⟩
theorem fY141_58bhl:Front rootY141_58 vY141_58 tY141_58bhl 140 30 43:=
  (front (by unfold Three; decide +kernel))
theorem gY141_58bhl:Back rootY141_58 tY141_58bhl 50 2 28:=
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
def tY141_58bhh:Shape:= ⟨2865873228782361600,27990233767440691200,87856791912919987200⟩
theorem fY141_58bhh:Front rootY141_58 vY141_58 tY141_58bhh 140 44 56:=
  (Front.join 50
    (front (by unfold Three; decide +kernel))
    (Front.join 53
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY141_58bhh:Back rootY141_58 tY141_58bhh 50 2 14:=
  (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
theorem checkY141_58 (ha:Ray a):PairCheck rootY141_58 vY141_58 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY141_58 141 58 z ≤ dot vY141_58 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 141 at hb
  change x.j + y.j ≤ 58 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  by_cases h:x.b ≤ 90
  · exact pair fY141_58a gY141_58a hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY141_58b :x.j ≤ 29
    · exact pair fY141_58bl gY141_58bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY141_58bh :x.j ≤ 43
      · exact pair fY141_58bhl gY141_58bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY141_58bhh gY141_58bhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY141_58:Packing rootY141_58 vY141_58:=
  ⟨checkY141_58 (Or.inl rfl),checkY141_58 (Or.inr (Or.inl rfl)),checkY141_58 (Or.inr (Or.inr rfl))⟩
end
end Koala6979.Solve12.Packs
