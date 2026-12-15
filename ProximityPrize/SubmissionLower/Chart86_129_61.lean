import ProximityPrize.SubmissionLower.Pack86
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
namespace Koala6979.Solve12.Packs
noncomputable section
open K1_13 (Shape InBox)
open Proof07 (dot Packing PairCheck)
variable {a:Shape}
def vY129_61:Shape:= ⟨803131929706738176000,3908745717245756006400,45151206474733977600⟩
def rootY129_61:Shape:= ⟨129,61,19⟩
def tY129_61al:Shape:= ⟨7163232505033175040,70825302232957009920,218223225715067366400⟩
theorem fY129_61al:Front rootY129_61 vY129_61 tY129_61al 90 2 30:=
  (Front.join 16
    (Front.join 9
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 23
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY129_61al:Back rootY129_61 tY129_61al 128 2 30:=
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
def tY129_61ahl:Shape:= ⟨7163232505033175040,70825302232957009920,218223225715067366400⟩
theorem fY129_61ahl:Front rootY129_61 vY129_61 tY129_61ahl 90 31 45:=
  (Front.join 38
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
theorem gY129_61ahl:Back rootY129_61 tY129_61ahl 128 2 30:=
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
def tY129_61ahh:Shape:= ⟨3582031125505044480,70054292238772377600,218223225715067366400⟩
theorem fY129_61ahh:Front rootY129_61 vY129_61 tY129_61ahh 90 46 59:=
  (Front.join 52
    (front (by unfold Three; decide +kernel))
    (Front.join 56
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY129_61ahh:Back rootY129_61 tY129_61ahh 128 2 15:=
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
def tY129_61bl:Shape:= ⟨7163232505033175040,28045170830684190720,84513418741724175360⟩
theorem fY129_61bl:Front rootY129_61 vY129_61 tY129_61bl 128 2 30:=
  (front (by unfold Three; decide +kernel))
theorem gY129_61bl:Back rootY129_61 tY129_61bl 38 2 30:=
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
def tY129_61bhl:Shape:= ⟨7163232505033175040,28045170830684190720,84513418741724175360⟩
theorem fY129_61bhl:Front rootY129_61 vY129_61 tY129_61bhl 128 31 45:=
  (front (by unfold Three; decide +kernel))
theorem gY129_61bhl:Back rootY129_61 tY129_61bhl 38 2 30:=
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
def tY129_61bhh:Shape:= ⟨3582031125505044480,22609705909460183040,68650796288332062720⟩
theorem fY129_61bhh:Front rootY129_61 vY129_61 tY129_61bhh 128 46 59:=
  (Front.join 52
    (front (by unfold Three; decide +kernel))
    (Front.join 56
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY129_61bhh:Back rootY129_61 tY129_61bhh 38 2 15:=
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
theorem checkY129_61 (ha:Ray a):PairCheck rootY129_61 vY129_61 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY129_61 129 61 z ≤ dot vY129_61 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 129 at hb
  change x.j + y.j ≤ 61 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  by_cases h:x.b ≤ 90
  · by_cases hY129_61a :x.j ≤ 30
    · exact pair fY129_61al gY129_61al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY129_61ah :x.j ≤ 45
      · exact pair fY129_61ahl gY129_61ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY129_61ahh gY129_61ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY129_61b :x.j ≤ 30
    · exact pair fY129_61bl gY129_61bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY129_61bh :x.j ≤ 45
      · exact pair fY129_61bhl gY129_61bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY129_61bhh gY129_61bhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY129_61:Packing rootY129_61 vY129_61:=
  ⟨checkY129_61 (Or.inl rfl),checkY129_61 (Or.inr (Or.inl rfl)),checkY129_61 (Or.inr (Or.inr rfl))⟩
end
end Koala6979.Solve12.Packs
