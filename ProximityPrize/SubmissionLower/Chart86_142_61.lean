import ProximityPrize.SubmissionLower.Pack86
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
namespace Koala6979.Solve12.Packs
noncomputable section
open K1_13 (Shape InBox)
open Proof07 (dot Packing PairCheck)
variable {a:Shape}
def vY142_61:Shape:= ⟨803131929706738176000,4267519123601593497600,49004374223243059200⟩
def rootY142_61:Shape:= ⟨142,61,19⟩
def tY142_61al:Shape:= ⟨7163232505033175040,77064968650660992000,239950964682091929600⟩
theorem fY142_61al:Front rootY142_61 vY142_61 tY142_61al 90 2 30:=
  (Front.join 16
    (Front.join 9
    (Front.join 5
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
    (Front.join 23
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY142_61al:Back rootY142_61 tY142_61al 141 2 30:=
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
def tY142_61ahl:Shape:= ⟨7163232505033175040,77064968650660992000,239950964682091929600⟩
theorem fY142_61ahl:Front rootY142_61 vY142_61 tY142_61ahl 90 31 45:=
  (front (by unfold Three; decide +kernel))
theorem gY142_61ahl:Back rootY142_61 tY142_61ahl 141 2 30:=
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
def tY142_61ahh:Shape:= ⟨3582031125505044480,77064968650660992000,239950964682091929600⟩
theorem fY142_61ahh:Front rootY142_61 vY142_61 tY142_61ahh 90 46 59:=
  (Front.join 52
    (front (by unfold Three; decide +kernel))
    (Front.join 56
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY142_61ahh:Back rootY142_61 tY142_61ahh 141 2 15:=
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
def tY142_61bl:Shape:= ⟨7163232505033175040,34224523144345820160,103137101561499863040⟩
theorem fY142_61bl:Front rootY142_61 vY142_61 tY142_61bl 141 2 30:=
  (front (by unfold Three; decide +kernel))
theorem gY142_61bl:Back rootY142_61 tY142_61bl 51 2 30:=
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
def tY142_61bhl:Shape:= ⟨7163232505033175040,34224523144345820160,103137101561499863040⟩
theorem fY142_61bhl:Front rootY142_61 vY142_61 tY142_61bhl 141 31 45:=
  (front (by unfold Three; decide +kernel))
theorem gY142_61bhl:Back rootY142_61 tY142_61bhl 51 2 30:=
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
def tY142_61bhh:Shape:= ⟨3582031125505044480,28760518843655454720,89528156448844953600⟩
theorem fY142_61bhh:Front rootY142_61 vY142_61 tY142_61bhh 141 46 59:=
  (Front.join 52
    (front (by unfold Three; decide +kernel))
    (Front.join 56
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY142_61bhh:Back rootY142_61 tY142_61bhh 51 2 15:=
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
theorem checkY142_61 (ha:Ray a):PairCheck rootY142_61 vY142_61 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY142_61 142 61 z ≤ dot vY142_61 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 142 at hb
  change x.j + y.j ≤ 61 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  by_cases h:x.b ≤ 90
  · by_cases hY142_61a :x.j ≤ 30
    · exact pair fY142_61al gY142_61al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY142_61ah :x.j ≤ 45
      · exact pair fY142_61ahl gY142_61ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY142_61ahh gY142_61ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY142_61b :x.j ≤ 30
    · exact pair fY142_61bl gY142_61bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY142_61bh :x.j ≤ 45
      · exact pair fY142_61bhl gY142_61bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY142_61bhh gY142_61bhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY142_61:Packing rootY142_61 vY142_61:=
  ⟨checkY142_61 (Or.inl rfl),checkY142_61 (Or.inr (Or.inl rfl)),checkY142_61 (Or.inr (Or.inr rfl))⟩
end
end Koala6979.Solve12.Packs
