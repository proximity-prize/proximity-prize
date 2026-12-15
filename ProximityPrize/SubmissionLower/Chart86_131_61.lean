import ProximityPrize.SubmissionLower.Pack86
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
namespace Koala6979.Solve12.Packs
noncomputable section
open K1_13 (Shape InBox)
open Proof07 (dot Packing PairCheck)
variable {a:Shape}
def vY131_61:Shape:= ⟨803131929706738176000,3963941625915884851200,45744001512966144000⟩
def rootY131_61:Shape:= ⟨131,61,19⟩
def tY131_61al:Shape:= ⟨7163232505033175040,71775971819674183680,221565954786917299200⟩
theorem fY131_61al:Front rootY131_61 vY131_61 tY131_61al 90 2 30:=
  (Front.join 16
    (Front.join 9
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 23
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY131_61al:Back rootY131_61 tY131_61al 130 2 30:=
  (Back.join 16
    (Back.join 9
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (Back.join 7
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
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
def tY131_61ahl:Shape:= ⟨7163232505033175040,71775971819674183680,221565954786917299200⟩
theorem fY131_61ahl:Front rootY131_61 vY131_61 tY131_61ahl 90 31 45:=
  (Front.join 38
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
theorem gY131_61ahl:Back rootY131_61 tY131_61ahl 130 2 30:=
  (Back.join 16
    (Back.join 9
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (Back.join 7
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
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
def tY131_61ahh:Shape:= ⟨3582031125505044480,71132857840601395200,221565954786917299200⟩
theorem fY131_61ahh:Front rootY131_61 vY131_61 tY131_61ahh 90 46 59:=
  (Front.join 52
    (front (by unfold Three; decide +kernel))
    (Front.join 56
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY131_61ahh:Back rootY131_61 tY131_61ahh 130 2 15:=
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
def tY131_61bl:Shape:= ⟨7163232505033175040,28995840417401364480,87378600713997358080⟩
theorem fY131_61bl:Front rootY131_61 vY131_61 tY131_61bl 130 2 30:=
  (front (by unfold Three; decide +kernel))
theorem gY131_61bl:Back rootY131_61 tY131_61bl 40 2 30:=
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
def tY131_61bhl:Shape:= ⟨7163232505033175040,28995840417401364480,87378600713997358080⟩
theorem fY131_61bhl:Front rootY131_61 vY131_61 tY131_61bhl 130 31 45:=
  (front (by unfold Three; decide +kernel))
theorem gY131_61bhl:Back rootY131_61 tY131_61bhl 40 2 30:=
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
def tY131_61bhh:Shape:= ⟨3582031125505044480,23555984822413301760,71515979451434741760⟩
theorem fY131_61bhh:Front rootY131_61 vY131_61 tY131_61bhh 130 46 59:=
  (Front.join 52
    (front (by unfold Three; decide +kernel))
    (Front.join 56
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY131_61bhh:Back rootY131_61 tY131_61bhh 40 2 15:=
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
theorem checkY131_61 (ha:Ray a):PairCheck rootY131_61 vY131_61 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY131_61 131 61 z ≤ dot vY131_61 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 131 at hb
  change x.j + y.j ≤ 61 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  by_cases h:x.b ≤ 90
  · by_cases hY131_61a :x.j ≤ 30
    · exact pair fY131_61al gY131_61al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY131_61ah :x.j ≤ 45
      · exact pair fY131_61ahl gY131_61ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY131_61ahh gY131_61ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY131_61b :x.j ≤ 30
    · exact pair fY131_61bl gY131_61bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY131_61bh :x.j ≤ 45
      · exact pair fY131_61bhl gY131_61bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY131_61bhh gY131_61bhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY131_61:Packing rootY131_61 vY131_61:=
  ⟨checkY131_61 (Or.inl rfl),checkY131_61 (Or.inr (Or.inl rfl)),checkY131_61 (Or.inr (Or.inr rfl))⟩
end
end Koala6979.Solve12.Packs
