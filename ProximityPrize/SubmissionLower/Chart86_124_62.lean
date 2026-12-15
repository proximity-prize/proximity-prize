import ProximityPrize.SubmissionLower.Pack86
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
namespace Koala6979.Solve12.Packs
noncomputable section
open K1_13 (Shape InBox)
open Proof07 (dot Packing PairCheck)
variable {a:Shape}
def vY124_62:Shape:= ⟨830952182550707712000,3836165232468524083200,63503172043147008000⟩
def rootY124_62:Shape:= ⟨124,62,19⟩
def tY124_62a:Shape:= ⟨7163232505033175040,68448628266164075520,209866403035442534400⟩
theorem fY124_62a:Front rootY124_62 vY124_62 tY124_62a 90 2 60:=
  (Front.join 31
    (Front.join 16
    (Front.join 9
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 24
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
    (Front.join 46
    (Front.join 39
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 53
    (front (by unfold Three; decide +kernel))
    (Front.join 57
    (Front.join 55
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel))))))
theorem gY124_62a:Back rootY124_62 tY124_62a 123 2 31:=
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
    (Back.join 24
    (Back.join 20
    (back (by unfold Three; decide +kernel))
    (Back.join 22
    (back (by unfold Three; decide +kernel))
    (Back.join 23
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))
    (Back.join 28
    (Back.join 26
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 30
    (Back.join 29
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))))
def tY124_62b:Shape:= ⟨7163232505033175040,25821636300704655360,77812077659572515840⟩
theorem fY124_62b:Front rootY124_62 vY124_62 tY124_62b 123 2 60:=
  (Front.join 31
    (front (by unfold Three; decide +kernel))
    (Front.join 46
    (front (by unfold Three; decide +kernel))
    (Front.join 53
    (front (by unfold Three; decide +kernel))
    (Front.join 57
    (Front.join 55
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel))))))
theorem gY124_62b:Back rootY124_62 tY124_62b 33 2 31:=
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
    (Back.join 24
    (Back.join 20
    (back (by unfold Three; decide +kernel))
    (Back.join 22
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 28
    (Back.join 26
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 30
    (Back.join 29
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))))
theorem checkY124_62 (ha:Ray a):PairCheck rootY124_62 vY124_62 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY124_62 124 62 z ≤ dot vY124_62 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 124 at hb
  change x.j + y.j ≤ 62 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  by_cases h:x.b ≤ 90
  · exact pair fY124_62a gY124_62a hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fY124_62b gY124_62b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY124_62:Packing rootY124_62 vY124_62:=
  ⟨checkY124_62 (Or.inl rfl),checkY124_62 (Or.inr (Or.inl rfl)),checkY124_62 (Or.inr (Or.inr rfl))⟩
end
end Koala6979.Solve12.Packs
