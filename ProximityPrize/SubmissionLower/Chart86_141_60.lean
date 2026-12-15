import ProximityPrize.SubmissionLower.Pack86
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
namespace Koala6979.Solve12.Packs
noncomputable section
open K1_13 (Shape InBox)
open Proof07 (dot Packing PairCheck)
variable {a:Shape}
def vY141_60:Shape:= ⟨775410476692817203200,4144723895972360908800,94946038469218713600⟩
def rootY141_60:Shape:= ⟨141,60,18⟩
def tY141_60a:Shape:= ⟨7163232505033175040,76529319753260052480,238279600146166963200⟩
theorem fY141_60a:Front rootY141_60 vY141_60 tY141_60a 90 2 58:=
  (Front.join 30
    (Front.join 16
    (Front.join 9
    (Front.join 5
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
    (Front.join 23
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
    (Front.join 44
    (front (by unfold Three; decide +kernel))
    (Front.join 51
    (front (by unfold Three; decide +kernel))
    (Front.join 55
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))))
theorem gY141_60a:Back rootY141_60 tY141_60a 140 2 30:=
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
def tY141_60b:Shape:= ⟨7163232505033175040,33749188350987233280,101704510575363271680⟩
theorem fY141_60b:Front rootY141_60 vY141_60 tY141_60b 140 2 58:=
  (Front.join 30
    (front (by unfold Three; decide +kernel))
    (Front.join 44
    (front (by unfold Three; decide +kernel))
    (Front.join 51
    (front (by unfold Three; decide +kernel))
    (Front.join 55
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))))
theorem gY141_60b:Back rootY141_60 tY141_60b 50 2 30:=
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
theorem checkY141_60 (ha:Ray a):PairCheck rootY141_60 vY141_60 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY141_60 141 60 z ≤ dot vY141_60 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 141 at hb
  change x.j + y.j ≤ 60 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  by_cases h:x.b ≤ 90
  · exact pair fY141_60a gY141_60a hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fY141_60b gY141_60b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY141_60:Packing rootY141_60 vY141_60:=
  ⟨checkY141_60 (Or.inl rfl),checkY141_60 (Or.inr (Or.inl rfl)),checkY141_60 (Or.inr (Or.inr rfl))⟩
end
end Koala6979.Solve12.Packs
