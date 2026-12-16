import ProximityPrize.SubmissionLower.Pack86
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
namespace Koala6979.Solve12.Packs
noncomputable section
open K1_13 (Shape InBox)
open Proof07 (dot Packing PairCheck)
variable {a:Shape}
def vY137_50:Shape:= ⟨527242948267907174400,3276944543904913612800,70221518602070169600⟩
def rootY137_50:Shape:= ⟨137,50,15⟩
def tY137_50a:Shape:= ⟨5730710763630451200,74368554646088448000,231594142002467097600⟩
theorem fY137_50a:Front rootY137_50 vY137_50 tY137_50a 90 2 48:=
  (Front.join 25
    (Front.join 13
    (Front.join 7
    (Front.join 4
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
    (Front.join 19
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
    (Front.join 37
    (Front.join 31
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 43
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))))
theorem gY137_50a:Back rootY137_50 tY137_50a 136 2 25:=
  (Back.join 13
    (Back.join 7
    (Back.join 4
    (back (by unfold Three; decide +kernel))
    (Back.join 6
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))
    (Back.join 10
    (Back.join 9
    (Back.join 8
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))
    (Back.join 19
    (Back.join 16
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 22
    (Back.join 21
    (Back.join 20
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 24
    (Back.join 23
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))))
def tY137_50b:Shape:= ⟨5730710763630451200,29691110095863187200,89628045675439449600⟩
theorem fY137_50b:Front rootY137_50 vY137_50 tY137_50b 136 2 48:=
  (Front.join 25
    (front (by unfold Three; decide +kernel))
    (Front.join 37
    (front (by unfold Three; decide +kernel))
    (Front.join 43
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))))
theorem gY137_50b:Back rootY137_50 tY137_50b 46 2 25:=
  (Back.join 13
    (Back.join 7
    (Back.join 4
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 10
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 19
    (Back.join 16
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 22
    (Back.join 21
    (Back.join 20
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 24
    (Back.join 23
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))))
theorem checkY137_50 (ha:Ray a):PairCheck rootY137_50 vY137_50 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY137_50 137 50 z ≤ dot vY137_50 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 137 at hb
  change x.j + y.j ≤ 50 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  by_cases h:x.b ≤ 90
  · exact pair fY137_50a gY137_50a hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fY137_50b gY137_50b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY137_50:Packing rootY137_50 vY137_50:=
  ⟨checkY137_50 (Or.inl rfl),checkY137_50 (Or.inr (Or.inl rfl)),checkY137_50 (Or.inr (Or.inr rfl))⟩
end
end Koala6979.Solve12.Packs
