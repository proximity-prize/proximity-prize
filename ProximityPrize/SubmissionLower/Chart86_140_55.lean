import ProximityPrize.SubmissionLower.Pack86
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
namespace Koala6979.Solve12.Packs
noncomputable section
open K1_13 (Shape InBox)
open Proof07 (dot Packing PairCheck)
variable {a:Shape}
def vY140_55:Shape:= ⟨645546951002450534400,3739173162404781772800,49004374223243059200⟩
def rootY140_55:Shape:= ⟨140,55,17⟩
def tY140_55al:Shape:= ⟨6446967820480750934,75986403048831974400,236608235610241996800⟩
theorem fY140_55al:Front rootY140_55 vY140_55 tY140_55al 90 2 27:=
  (Front.join 14
    (Front.join 8
    (Front.join 5
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
    (Front.join 21
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY140_55al:Back rootY140_55 tY140_55al 139 2 27:=
  (Back.join 14
    (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 21
    (Back.join 18
    (Back.join 16
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 20
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 24
    (Back.join 23
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 26
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))))
def tY140_55ahl:Shape:= ⟨6446967820480750934,75986403048831974400,236608235610241996800⟩
theorem fY140_55ahl:Front rootY140_55 vY140_55 tY140_55ahl 90 28 40:=
  (front (by unfold Three; decide +kernel))
theorem gY140_55ahl:Back rootY140_55 tY140_55ahl 139 2 27:=
  (Back.join 14
    (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 21
    (Back.join 18
    (Back.join 16
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 20
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 24
    (Back.join 23
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 26
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))))
def tY140_55ahh:Shape:= ⟨2865873228782361600,75986403048831974400,236608235610241996800⟩
theorem fY140_55ahh:Front rootY140_55 vY140_55 tY140_55ahh 90 41 53:=
  (Front.join 47
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
theorem gY140_55ahh:Back rootY140_55 tY140_55ahh 139 2 14:=
  (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
def tY140_55bl:Shape:= ⟨6446967820480750934,32197018160491861334,97098771728588441600⟩
theorem fY140_55bl:Front rootY140_55 vY140_55 tY140_55bl 139 2 27:=
  (front (by unfold Three; decide +kernel))
theorem gY140_55bl:Back rootY140_55 tY140_55bl 49 2 27:=
  (Back.join 14
    (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 21
    (Back.join 18
    (Back.join 16
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 20
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 24
    (Back.join 23
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 26
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))))
def tY140_55bhl:Shape:= ⟨6446967820480750934,32197018160491861334,97098771728588441600⟩
theorem fY140_55bhl:Front rootY140_55 vY140_55 tY140_55bhl 139 28 40:=
  (front (by unfold Three; decide +kernel))
theorem gY140_55bhl:Back rootY140_55 tY140_55bhl 49 2 27:=
  (Back.join 14
    (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 21
    (Back.join 18
    (Back.join 16
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 20
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 24
    (Back.join 23
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 26
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))))
def tY140_55bhh:Shape:= ⟨2865873228782361600,27450950966526182400,86185427376995020800⟩
theorem fY140_55bhh:Front rootY140_55 vY140_55 tY140_55bhh 139 41 53:=
  (Front.join 47
    (front (by unfold Three; decide +kernel))
    (Front.join 50
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY140_55bhh:Back rootY140_55 tY140_55bhh 49 2 14:=
  (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
theorem checkY140_55 (ha:Ray a):PairCheck rootY140_55 vY140_55 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY140_55 140 55 z ≤ dot vY140_55 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 140 at hb
  change x.j + y.j ≤ 55 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  by_cases h:x.b ≤ 90
  · by_cases hY140_55a :x.j ≤ 27
    · exact pair fY140_55al gY140_55al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY140_55ah :x.j ≤ 40
      · exact pair fY140_55ahl gY140_55ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY140_55ahh gY140_55ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY140_55b :x.j ≤ 27
    · exact pair fY140_55bl gY140_55bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY140_55bh :x.j ≤ 40
      · exact pair fY140_55bhl gY140_55bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY140_55bhh gY140_55bhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY140_55:Packing rootY140_55 vY140_55:=
  ⟨checkY140_55 (Or.inl rfl),checkY140_55 (Or.inr (Or.inl rfl)),checkY140_55 (Or.inr (Or.inr rfl))⟩
end
end Koala6979.Solve12.Packs
