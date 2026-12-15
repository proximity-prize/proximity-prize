import ProximityPrize.SubmissionLower.Pack86
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
namespace Koala6979.Solve12.Packs
noncomputable section
open K1_13 (Shape InBox)
open Proof07 (dot Packing PairCheck)
variable {a:Shape}
def vY133_61:Shape:= ⟨803131929706738176000,4019137534586013696000,46336796551198310400⟩
def rootY133_61:Shape:= ⟨133,61,19⟩
def tY133_61al:Shape:= ⟨7163232505033175040,72726641406391357440,224908683858767232000⟩
theorem fY133_61al:Front rootY133_61 vY133_61 tY133_61al 90 2 30:=
  (Front.join 16
    (Front.join 9
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 23
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY133_61al:Back rootY133_61 tY133_61al 132 2 30:=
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
def tY133_61ahl:Shape:= ⟨7163232505033175040,72726641406391357440,224908683858767232000⟩
theorem fY133_61ahl:Front rootY133_61 vY133_61 tY133_61ahl 90 31 45:=
  (Front.join 38
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
theorem gY133_61ahl:Back rootY133_61 tY133_61ahl 132 2 30:=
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
def tY133_61ahh:Shape:= ⟨3582031125505044480,72211423442430412800,224908683858767232000⟩
theorem fY133_61ahh:Front rootY133_61 vY133_61 tY133_61ahh 90 46 59:=
  (Front.join 52
    (front (by unfold Three; decide +kernel))
    (Front.join 56
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY133_61ahh:Back rootY133_61 tY133_61ahh 132 2 15:=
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
def tY133_61bl:Shape:= ⟨7163232505033175040,29946510004118538240,90243782686270540800⟩
theorem fY133_61bl:Front rootY133_61 vY133_61 tY133_61bl 132 2 30:=
  (front (by unfold Three; decide +kernel))
theorem gY133_61bl:Back rootY133_61 tY133_61bl 42 2 30:=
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
def tY133_61bhl:Shape:= ⟨7163232505033175040,29946510004118538240,90243782686270540800⟩
theorem fY133_61bhl:Front rootY133_61 vY133_61 tY133_61bhl 132 31 45:=
  (front (by unfold Three; decide +kernel))
theorem gY133_61bhl:Back rootY133_61 tY133_61bhl 42 2 30:=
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
def tY133_61bhh:Shape:= ⟨3582031125505044480,24502263735366420480,74485875625520256000⟩
theorem fY133_61bhh:Front rootY133_61 vY133_61 tY133_61bhh 132 46 59:=
  (Front.join 52
    (front (by unfold Three; decide +kernel))
    (Front.join 56
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY133_61bhh:Back rootY133_61 tY133_61bhh 42 2 15:=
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
theorem checkY133_61 (ha:Ray a):PairCheck rootY133_61 vY133_61 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY133_61 133 61 z ≤ dot vY133_61 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 133 at hb
  change x.j + y.j ≤ 61 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  by_cases h:x.b ≤ 90
  · by_cases hY133_61a :x.j ≤ 30
    · exact pair fY133_61al gY133_61al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY133_61ah :x.j ≤ 45
      · exact pair fY133_61ahl gY133_61ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY133_61ahh gY133_61ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY133_61b :x.j ≤ 30
    · exact pair fY133_61bl gY133_61bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY133_61bh :x.j ≤ 45
      · exact pair fY133_61bhl gY133_61bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY133_61bhh gY133_61bhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY133_61:Packing rootY133_61 vY133_61:=
  ⟨checkY133_61 (Or.inl rfl),checkY133_61 (Or.inr (Or.inl rfl)),checkY133_61 (Or.inr (Or.inr rfl))⟩
end
end Koala6979.Solve12.Packs
