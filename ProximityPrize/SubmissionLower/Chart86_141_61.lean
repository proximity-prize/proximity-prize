import ProximityPrize.SubmissionLower.Pack86
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
namespace Koala6979.Solve12.Packs
noncomputable section
open K1_13 (Shape InBox)
open Proof07 (dot Packing PairCheck)
variable {a:Shape}
def vY141_61:Shape:= ⟨803131929706738176000,4239921169266529075200,48707976704126976000⟩
def rootY141_61:Shape:= ⟨141,61,19⟩
def tY141_61al:Shape:= ⟨7163232505033175040,76529319753260052480,238279600146166963200⟩
theorem fY141_61al:Front rootY141_61 vY141_61 tY141_61al 90 2 30:=
  (Front.join 16
    (Front.join 9
    (Front.join 5
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
    (Front.join 23
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY141_61al:Back rootY141_61 tY141_61al 140 2 30:=
  (Back.join 16
    (Back.join 9
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (Back.join 7
    (back (by unfold Three; decide +kernel))
    (Back.join 8
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))
    (Back.join 13
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))
    (Back.join 23
    (Back.join 20
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 27
    (Back.join 25
    (back (by unfold Three; decide +kernel))
    (Back.join 26
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 29
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))))
def tY141_61ahl:Shape:= ⟨7163232505033175040,76529319753260052480,238279600146166963200⟩
theorem fY141_61ahl:Front rootY141_61 vY141_61 tY141_61ahl 90 31 45:=
  (front (by unfold Three; decide +kernel))
theorem gY141_61ahl:Back rootY141_61 tY141_61ahl 140 2 30:=
  (Back.join 16
    (Back.join 9
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (Back.join 7
    (back (by unfold Three; decide +kernel))
    (Back.join 8
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))
    (Back.join 13
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))
    (Back.join 23
    (Back.join 20
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 27
    (Back.join 25
    (back (by unfold Three; decide +kernel))
    (Back.join 26
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 29
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))))
def tY141_61ahh:Shape:= ⟨3582031125505044480,76525685849746483200,238279600146166963200⟩
theorem fY141_61ahh:Front rootY141_61 vY141_61 tY141_61ahh 90 46 59:=
  (Front.join 52
    (front (by unfold Three; decide +kernel))
    (Front.join 56
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY141_61ahh:Back rootY141_61 tY141_61ahh 140 2 15:=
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
def tY141_61bl:Shape:= ⟨7163232505033175040,33749188350987233280,101704510575363271680⟩
theorem fY141_61bl:Front rootY141_61 vY141_61 tY141_61bl 140 2 30:=
  (front (by unfold Three; decide +kernel))
theorem gY141_61bl:Back rootY141_61 tY141_61bl 50 2 30:=
  (Back.join 16
    (Back.join 9
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (Back.join 7
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 13
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 23
    (Back.join 20
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 27
    (Back.join 25
    (back (by unfold Three; decide +kernel))
    (Back.join 26
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 29
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))))
def tY141_61bhl:Shape:= ⟨7163232505033175040,33749188350987233280,101704510575363271680⟩
theorem fY141_61bhl:Front rootY141_61 vY141_61 tY141_61bhl 140 31 45:=
  (front (by unfold Three; decide +kernel))
theorem gY141_61bhl:Back rootY141_61 tY141_61bhl 50 2 30:=
  (Back.join 16
    (Back.join 9
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (Back.join 7
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 13
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 23
    (Back.join 20
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 27
    (Back.join 25
    (back (by unfold Three; decide +kernel))
    (Back.join 26
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 29
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))))
def tY141_61bhh:Shape:= ⟨3582031125505044480,28287379387178895360,87856791912919987200⟩
theorem fY141_61bhh:Front rootY141_61 vY141_61 tY141_61bhh 140 46 59:=
  (Front.join 52
    (front (by unfold Three; decide +kernel))
    (Front.join 56
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY141_61bhh:Back rootY141_61 tY141_61bhh 50 2 15:=
  (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 12
    (Back.join 10
    (back (by unfold Three; decide +kernel))
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 14
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))
theorem checkY141_61 (ha:Ray a):PairCheck rootY141_61 vY141_61 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY141_61 141 61 z ≤ dot vY141_61 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 141 at hb
  change x.j + y.j ≤ 61 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  by_cases h:x.b ≤ 90
  · by_cases hY141_61a :x.j ≤ 30
    · exact pair fY141_61al gY141_61al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY141_61ah :x.j ≤ 45
      · exact pair fY141_61ahl gY141_61ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY141_61ahh gY141_61ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY141_61b :x.j ≤ 30
    · exact pair fY141_61bl gY141_61bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY141_61bh :x.j ≤ 45
      · exact pair fY141_61bhl gY141_61bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY141_61bhh gY141_61bhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY141_61:Packing rootY141_61 vY141_61:=
  ⟨checkY141_61 (Or.inl rfl),checkY141_61 (Or.inr (Or.inl rfl)),checkY141_61 (Or.inr (Or.inr rfl))⟩
end
end Koala6979.Solve12.Packs
