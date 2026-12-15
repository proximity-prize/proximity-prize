import ProximityPrize.SubmissionLower.Pack86
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
namespace Koala6979.Solve12.Packs
noncomputable section
open K1_13 (Shape InBox)
open Proof07 (dot Packing PairCheck)
variable {a:Shape}
def vY134_61:Shape:= ⟨803131929706738176000,4046735488921078118400,46633194070314393600⟩
def rootY134_61:Shape:= ⟨134,61,19⟩
def tY134_61al:Shape:= ⟨7163232505033175040,73201976199749944320,226580048394692198400⟩
theorem fY134_61al:Front rootY134_61 vY134_61 tY134_61al 90 2 30:=
  (Front.join 16
    (Front.join 9
    (Front.join 5
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
    (Front.join 23
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY134_61al:Back rootY134_61 tY134_61al 133 2 30:=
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
def tY134_61ahl:Shape:= ⟨7163232505033175040,73201976199749944320,226580048394692198400⟩
theorem fY134_61ahl:Front rootY134_61 vY134_61 tY134_61ahl 90 31 45:=
  (Front.join 38
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
theorem gY134_61ahl:Back rootY134_61 tY134_61ahl 133 2 30:=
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
def tY134_61ahh:Shape:= ⟨3582031125505044480,72750706243344921600,226580048394692198400⟩
theorem fY134_61ahh:Front rootY134_61 vY134_61 tY134_61ahh 90 46 59:=
  (Front.join 52
    (front (by unfold Three; decide +kernel))
    (Front.join 56
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY134_61ahh:Back rootY134_61 tY134_61ahh 133 2 15:=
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
def tY134_61bl:Shape:= ⟨7163232505033175040,30421844797477125120,91676373672407132160⟩
theorem fY134_61bl:Front rootY134_61 vY134_61 tY134_61bl 133 2 30:=
  (front (by unfold Three; decide +kernel))
theorem gY134_61bl:Back rootY134_61 tY134_61bl 43 2 30:=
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
def tY134_61bhl:Shape:= ⟨7163232505033175040,30421844797477125120,91676373672407132160⟩
theorem fY134_61bhl:Front rootY134_61 vY134_61 tY134_61bhl 133 31 45:=
  (front (by unfold Three; decide +kernel))
theorem gY134_61bhl:Back rootY134_61 tY134_61bhl 43 2 30:=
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
def tY134_61bhh:Shape:= ⟨3582031125505044480,24975403191842979840,76157240161445222400⟩
theorem fY134_61bhh:Front rootY134_61 vY134_61 tY134_61bhh 133 46 59:=
  (Front.join 52
    (front (by unfold Three; decide +kernel))
    (Front.join 56
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY134_61bhh:Back rootY134_61 tY134_61bhh 43 2 15:=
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
theorem checkY134_61 (ha:Ray a):PairCheck rootY134_61 vY134_61 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY134_61 134 61 z ≤ dot vY134_61 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 134 at hb
  change x.j + y.j ≤ 61 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  by_cases h:x.b ≤ 90
  · by_cases hY134_61a :x.j ≤ 30
    · exact pair fY134_61al gY134_61al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY134_61ah :x.j ≤ 45
      · exact pair fY134_61ahl gY134_61ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY134_61ahh gY134_61ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY134_61b :x.j ≤ 30
    · exact pair fY134_61bl gY134_61bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY134_61bh :x.j ≤ 45
      · exact pair fY134_61bhl gY134_61bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY134_61bhh gY134_61bhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY134_61:Packing rootY134_61 vY134_61:=
  ⟨checkY134_61 (Or.inl rfl),checkY134_61 (Or.inr (Or.inl rfl)),checkY134_61 (Or.inr (Or.inr rfl))⟩
end
end Koala6979.Solve12.Packs
