import ProximityPrize.SubmissionLower.Pack86
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
namespace Koala6979.Solve12.Packs
noncomputable section
open K1_13 (Shape InBox)
open Proof07 (dot Packing PairCheck)
variable {a:Shape}
def vY144_52:Shape:= ⟨573201118408555008000,3598873998166223308800,50486361818823475200⟩
def rootY144_52:Shape:= ⟨144,52,16⟩
def tY144_52a:Shape:= ⟨5730710763630451200,78143534252490009600,243293693753941862400⟩
theorem fY144_52a:Front rootY144_52 vY144_52 tY144_52a 90 2 50:=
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
theorem gY144_52a:Back rootY144_52 tY144_52a 143 2 26:=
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
def tY144_52bl:Shape:= ⟨5730710763630451200,33014611809829747200,99656183620371398400⟩
theorem fY144_52bl:Front rootY144_52 vY144_52 tY144_52bl 143 2 26:=
  (front (by unfold Three; decide +kernel))
theorem gY144_52bl:Back rootY144_52 tY144_52bl 53 2 26:=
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
def tY144_52bhl:Shape:= ⟨5730710763630451200,33014611809829747200,99656183620371398400⟩
theorem fY144_52bhl:Front rootY144_52 vY144_52 tY144_52bhl 143 27 38:=
  (front (by unfold Three; decide +kernel))
theorem gY144_52bhl:Back rootY144_52 tY144_52bhl 53 2 25:=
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
def tY144_52bhh:Shape:= ⟨2865873228782361600,29608082170184217600,92870885520694886400⟩
theorem fY144_52bhh:Front rootY144_52 vY144_52 tY144_52bhh 143 39 50:=
  (Front.join 44
    (front (by unfold Three; decide +kernel))
    (Front.join 47
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY144_52bhh:Back rootY144_52 tY144_52bhh 53 2 13:=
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
    (Back.join 12
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))))
theorem checkY144_52 (ha:Ray a):PairCheck rootY144_52 vY144_52 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY144_52 144 52 z ≤ dot vY144_52 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 144 at hb
  change x.j + y.j ≤ 52 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  by_cases h:x.b ≤ 90
  · exact pair fY144_52a gY144_52a hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY144_52b :x.j ≤ 26
    · exact pair fY144_52bl gY144_52bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY144_52bh :x.j ≤ 38
      · exact pair fY144_52bhl gY144_52bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY144_52bhh gY144_52bhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY144_52:Packing rootY144_52 vY144_52:=
  ⟨checkY144_52 (Or.inl rfl),checkY144_52 (Or.inr (Or.inl rfl)),checkY144_52 (Or.inr (Or.inr rfl))⟩
end
end Koala6979.Solve12.Packs
