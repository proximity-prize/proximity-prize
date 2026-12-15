import ProximityPrize.SubmissionLower.Pack86
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
namespace Koala6979.Solve12.Packs
noncomputable section
open K1_13 (Shape InBox)
open Proof07 (dot Packing PairCheck)
variable {a:Shape}
def vY126_61:Shape:= ⟨803131929706738176000,3825951854240562739200,44262013917385728000⟩
def rootY126_61:Shape:= ⟨126,61,19⟩
def tY126_61al:Shape:= ⟨7163232505033175040,69399297852881249280,213209132107292467200⟩
theorem fY126_61al:Front rootY126_61 vY126_61 tY126_61al 90 2 30:=
  (Front.join 16
    (Front.join 9
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 23
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY126_61al:Back rootY126_61 tY126_61al 125 2 30:=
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
def tY126_61ahl:Shape:= ⟨7163232505033175040,69399297852881249280,213209132107292467200⟩
theorem fY126_61ahl:Front rootY126_61 vY126_61 tY126_61ahl 90 31 45:=
  (Front.join 38
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
theorem gY126_61ahl:Back rootY126_61 tY126_61ahl 125 2 30:=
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
def tY126_61ahh:Shape:= ⟨3582031125505044480,68436443836028851200,213209132107292467200⟩
theorem fY126_61ahh:Front rootY126_61 vY126_61 tY126_61ahh 90 46 59:=
  (Front.join 52
    (front (by unfold Three; decide +kernel))
    (Front.join 56
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY126_61ahh:Back rootY126_61 tY126_61ahh 125 2 15:=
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
def tY126_61bl:Shape:= ⟨7163232505033175040,26619166450608430080,80215645783314401280⟩
theorem fY126_61bl:Front rootY126_61 vY126_61 tY126_61bl 125 2 30:=
  (front (by unfold Three; decide +kernel))
theorem gY126_61bl:Back rootY126_61 tY126_61bl 35 2 30:=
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
    (back (by unfold Three; decide +kernel)))
    (Back.join 29
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))))
def tY126_61bhl:Shape:= ⟨7163232505033175040,26619166450608430080,80215645783314401280⟩
theorem fY126_61bhl:Front rootY126_61 vY126_61 tY126_61bhl 125 31 45:=
  (front (by unfold Three; decide +kernel))
theorem gY126_61bhl:Back rootY126_61 tY126_61bhl 35 2 30:=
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
    (back (by unfold Three; decide +kernel)))
    (Back.join 29
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))))
def tY126_61bhh:Shape:= ⟨3582031125505044480,21190287540030504960,64353021543678044160⟩
theorem fY126_61bhh:Front rootY126_61 vY126_61 tY126_61bhh 125 46 59:=
  (Front.join 52
    (front (by unfold Three; decide +kernel))
    (Front.join 56
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY126_61bhh:Back rootY126_61 tY126_61bhh 35 2 15:=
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
theorem checkY126_61 (ha:Ray a):PairCheck rootY126_61 vY126_61 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY126_61 126 61 z ≤ dot vY126_61 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 126 at hb
  change x.j + y.j ≤ 61 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  by_cases h:x.b ≤ 90
  · by_cases hY126_61a :x.j ≤ 30
    · exact pair fY126_61al gY126_61al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY126_61ah :x.j ≤ 45
      · exact pair fY126_61ahl gY126_61ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY126_61ahh gY126_61ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY126_61b :x.j ≤ 30
    · exact pair fY126_61bl gY126_61bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY126_61bh :x.j ≤ 45
      · exact pair fY126_61bhl gY126_61bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY126_61bhh gY126_61bhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY126_61:Packing rootY126_61 vY126_61:=
  ⟨checkY126_61 (Or.inl rfl),checkY126_61 (Or.inr (Or.inl rfl)),checkY126_61 (Or.inr (Or.inr rfl))⟩
end
end Koala6979.Solve12.Packs
