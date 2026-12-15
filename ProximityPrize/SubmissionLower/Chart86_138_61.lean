import ProximityPrize.SubmissionLower.Pack86
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
namespace Koala6979.Solve12.Packs
noncomputable section
open K1_13 (Shape InBox)
open Proof07 (dot Packing PairCheck)
variable {a:Shape}
def vY138_61:Shape:= ⟨803131929706738176000,4157127306261335808000,47818784146778726400⟩
def rootY138_61:Shape:= ⟨138,61,19⟩
def tY138_61al:Shape:= ⟨7163232505033175040,75103315373184291840,233265506538392064000⟩
theorem fY138_61al:Front rootY138_61 vY138_61 tY138_61al 90 2 30:=
  (Front.join 16
    (Front.join 9
    (Front.join 5
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
    (Front.join 23
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY138_61al:Back rootY138_61 tY138_61al 137 2 30:=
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
def tY138_61ahl:Shape:= ⟨7163232505033175040,75103315373184291840,233265506538392064000⟩
theorem fY138_61ahl:Front rootY138_61 vY138_61 tY138_61ahl 90 31 45:=
  (front (by unfold Three; decide +kernel))
theorem gY138_61ahl:Back rootY138_61 tY138_61ahl 137 2 30:=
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
def tY138_61ahh:Shape:= ⟨3582031125505044480,74907837447002956800,233265506538392064000⟩
theorem fY138_61ahh:Front rootY138_61 vY138_61 tY138_61ahh 90 46 59:=
  (Front.join 52
    (front (by unfold Three; decide +kernel))
    (Front.join 56
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY138_61ahh:Back rootY138_61 tY138_61ahh 137 2 15:=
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
def tY138_61bl:Shape:= ⟨7163232505033175040,32323183970911472640,97406737616953497600⟩
theorem fY138_61bl:Front rootY138_61 vY138_61 tY138_61bl 137 2 30:=
  (front (by unfold Three; decide +kernel))
theorem gY138_61bl:Back rootY138_61 tY138_61bl 47 2 30:=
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
def tY138_61bhl:Shape:= ⟨7163232505033175040,32323183970911472640,97406737616953497600⟩
theorem fY138_61bhl:Front rootY138_61 vY138_61 tY138_61bhl 137 31 45:=
  (front (by unfold Three; decide +kernel))
theorem gY138_61bhl:Back rootY138_61 tY138_61bhl 47 2 30:=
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
def tY138_61bhh:Shape:= ⟨3582031125505044480,26867961017749217280,82842698305145088000⟩
theorem fY138_61bhh:Front rootY138_61 vY138_61 tY138_61bhh 137 46 59:=
  (Front.join 52
    (front (by unfold Three; decide +kernel))
    (Front.join 56
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY138_61bhh:Back rootY138_61 tY138_61bhh 47 2 15:=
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
theorem checkY138_61 (ha:Ray a):PairCheck rootY138_61 vY138_61 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY138_61 138 61 z ≤ dot vY138_61 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 138 at hb
  change x.j + y.j ≤ 61 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  by_cases h:x.b ≤ 90
  · by_cases hY138_61a :x.j ≤ 30
    · exact pair fY138_61al gY138_61al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY138_61ah :x.j ≤ 45
      · exact pair fY138_61ahl gY138_61ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY138_61ahh gY138_61ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY138_61b :x.j ≤ 30
    · exact pair fY138_61bl gY138_61bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY138_61bh :x.j ≤ 45
      · exact pair fY138_61bhl gY138_61bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY138_61bhh gY138_61bhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY138_61:Packing rootY138_61 vY138_61:=
  ⟨checkY138_61 (Or.inl rfl),checkY138_61 (Or.inr (Or.inl rfl)),checkY138_61 (Or.inr (Or.inr rfl))⟩
end
end Koala6979.Solve12.Packs
