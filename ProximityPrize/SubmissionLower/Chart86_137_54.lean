import ProximityPrize.SubmissionLower.Pack86
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
namespace Koala6979.Solve12.Packs
noncomputable section
open K1_13 (Shape InBox)
open Proof07 (dot Packing PairCheck)
variable {a:Shape}
def vY137_54:Shape:= ⟨620690678769973248000,3573186145586296473600,93958046081821900800⟩
def rootY137_54:Shape:= ⟨137,54,16⟩
def tY137_54a:Shape:= ⟨6446967820480750934,74368554646088448000,231594142002467097600⟩
theorem fY137_54a:Front rootY137_54 vY137_54 tY137_54a 90 2 52:=
  (Front.join 27
    (Front.join 14
    (Front.join 8
    (Front.join 5
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
    (Front.join 21
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
    (Front.join 40
    (front (by unfold Three; decide +kernel))
    (Front.join 46
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))))
theorem gY137_54a:Back rootY137_54 tY137_54a 136 2 27:=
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
def tY137_54b:Shape:= ⟨6446967820480750934,30771745559376776534,92800998571707084800⟩
theorem fY137_54b:Front rootY137_54 vY137_54 tY137_54b 136 2 52:=
  (Front.join 27
    (front (by unfold Three; decide +kernel))
    (Front.join 40
    (front (by unfold Three; decide +kernel))
    (Front.join 46
    (front (by unfold Three; decide +kernel))
    (Front.join 49
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))))
theorem gY137_54b:Back rootY137_54 tY137_54b 46 2 27:=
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
theorem checkY137_54 (ha:Ray a):PairCheck rootY137_54 vY137_54 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY137_54 137 54 z ≤ dot vY137_54 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 137 at hb
  change x.j + y.j ≤ 54 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  by_cases h:x.b ≤ 90
  · exact pair fY137_54a gY137_54a hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fY137_54b gY137_54b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY137_54:Packing rootY137_54 vY137_54:=
  ⟨checkY137_54 (Or.inl rfl),checkY137_54 (Or.inr (Or.inl rfl)),checkY137_54 (Or.inr (Or.inr rfl))⟩
end
end Koala6979.Solve12.Packs
