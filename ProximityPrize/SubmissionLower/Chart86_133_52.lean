import ProximityPrize.SubmissionLower.Pack86
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
namespace Koala6979.Solve12.Packs
noncomputable section
open K1_13 (Shape InBox)
open Proof07 (dot Packing PairCheck)
variable {a:Shape}
def vY133_52:Shape:= ⟨573201118408555008000,3342571983374335488000,47225989108546560000⟩
def rootY133_52:Shape:= ⟨133,52,16⟩
def tY133_52a:Shape:= ⟨5730710763630451200,72211423442430412800,224908683858767232000⟩
theorem fY133_52a:Front rootY133_52 vY133_52 tY133_52a 90 2 50:=
  (Front.join 26
    (Front.join 14
    (Front.join 8
    (Front.join 5
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
    (Front.join 20
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
    (Front.join 38
    (front (by unfold Three; decide +kernel))
    (Front.join 44
    (front (by unfold Three; decide +kernel))
    (Front.join 47
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))))
theorem gY133_52a:Back rootY133_52 tY133_52a 132 2 26:=
  (Back.join 14
    (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 20
    (Back.join 17
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 23
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))
def tY133_52b:Shape:= ⟨5730710763630451200,27791966259310867200,83897681135478336000⟩
theorem fY133_52b:Front rootY133_52 vY133_52 tY133_52b 132 2 50:=
  (Front.join 26
    (front (by unfold Three; decide +kernel))
    (Front.join 38
    (front (by unfold Three; decide +kernel))
    (Front.join 44
    (front (by unfold Three; decide +kernel))
    (Front.join 47
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))))
theorem gY133_52b:Back rootY133_52 tY133_52b 42 2 26:=
  (Back.join 14
    (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 20
    (Back.join 17
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 23
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))
theorem checkY133_52 (ha:Ray a):PairCheck rootY133_52 vY133_52 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY133_52 133 52 z ≤ dot vY133_52 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 133 at hb
  change x.j + y.j ≤ 52 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  by_cases h:x.b ≤ 90
  · exact pair fY133_52a gY133_52a hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fY133_52b gY133_52b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY133_52:Packing rootY133_52 vY133_52:=
  ⟨checkY133_52 (Or.inl rfl),checkY133_52 (Or.inr (Or.inl rfl)),checkY133_52 (Or.inr (Or.inr rfl))⟩
end
end Koala6979.Solve12.Packs
