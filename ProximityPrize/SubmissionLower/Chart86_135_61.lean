import ProximityPrize.SubmissionLower.Pack86
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
namespace Koala6979.Solve12.Packs
noncomputable section
open K1_13 (Shape InBox)
open Proof07 (dot Packing PairCheck)
variable {a:Shape}
def vY135_61:Shape:= ⟨803131929706738176000,4074333443256142540800,46929591589430476800⟩
def rootY135_61:Shape:= ⟨135,61,19⟩
def tY135_61al:Shape:= ⟨7163232505033175040,73677310993108531200,228251412930617164800⟩
theorem fY135_61al:Front rootY135_61 vY135_61 tY135_61al 90 2 30:=
  (Front.join 16
    (Front.join 9
    (Front.join 5
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
    (Front.join 23
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY135_61al:Back rootY135_61 tY135_61al 134 2 30:=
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
def tY135_61ahl:Shape:= ⟨7163232505033175040,73677310993108531200,228251412930617164800⟩
theorem fY135_61ahl:Front rootY135_61 vY135_61 tY135_61ahl 90 31 45:=
  (Front.join 38
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
theorem gY135_61ahl:Back rootY135_61 tY135_61ahl 134 2 30:=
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
def tY135_61ahh:Shape:= ⟨3582031125505044480,73289989044259430400,228251412930617164800⟩
theorem fY135_61ahh:Front rootY135_61 vY135_61 tY135_61ahh 90 46 59:=
  (Front.join 52
    (front (by unfold Three; decide +kernel))
    (Front.join 56
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY135_61ahh:Back rootY135_61 tY135_61ahh 134 2 15:=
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
def tY135_61bl:Shape:= ⟨7163232505033175040,30897179590835712000,93108964658543723520⟩
theorem fY135_61bl:Front rootY135_61 vY135_61 tY135_61bl 134 2 30:=
  (front (by unfold Three; decide +kernel))
theorem gY135_61bl:Back rootY135_61 tY135_61bl 44 2 30:=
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
def tY135_61bhl:Shape:= ⟨7163232505033175040,30897179590835712000,93108964658543723520⟩
theorem fY135_61bhl:Front rootY135_61 vY135_61 tY135_61bhl 134 31 45:=
  (front (by unfold Three; decide +kernel))
theorem gY135_61bhl:Back rootY135_61 tY135_61bhl 44 2 30:=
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
def tY135_61bhh:Shape:= ⟨3582031125505044480,25448542648319539200,77828604697370188800⟩
theorem fY135_61bhh:Front rootY135_61 vY135_61 tY135_61bhh 134 46 59:=
  (Front.join 52
    (front (by unfold Three; decide +kernel))
    (Front.join 56
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY135_61bhh:Back rootY135_61 tY135_61bhh 44 2 15:=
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
theorem checkY135_61 (ha:Ray a):PairCheck rootY135_61 vY135_61 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY135_61 135 61 z ≤ dot vY135_61 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 135 at hb
  change x.j + y.j ≤ 61 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  by_cases h:x.b ≤ 90
  · by_cases hY135_61a :x.j ≤ 30
    · exact pair fY135_61al gY135_61al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY135_61ah :x.j ≤ 45
      · exact pair fY135_61ahl gY135_61ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY135_61ahh gY135_61ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY135_61b :x.j ≤ 30
    · exact pair fY135_61bl gY135_61bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY135_61bh :x.j ≤ 45
      · exact pair fY135_61bhl gY135_61bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY135_61bhh gY135_61bhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY135_61:Packing rootY135_61 vY135_61:=
  ⟨checkY135_61 (Or.inl rfl),checkY135_61 (Or.inr (Or.inl rfl)),checkY135_61 (Or.inr (Or.inr rfl))⟩
end
end Koala6979.Solve12.Packs
