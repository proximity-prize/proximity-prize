import ProximityPrize.SubmissionLower.Pack86
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
namespace Koala6979.Solve12.Packs
noncomputable section
open K1_13 (Shape InBox)
open Proof07 (dot Packing PairCheck)
variable {a:Shape}
def vZ0:Shape:= ⟨505153056986825011200,3014846943013174988800,45447603993850060800⟩
def rootZ0:Shape:= ⟨126,49,15⟩
def tZ0al:Shape:= ⟨5730710763630451200,68436443836028851200,213209132107292467200⟩
theorem fZ0al:Front rootZ0 vZ0 tZ0al 90 2 24:=
  (Front.join 13
    (Front.join 7
    (Front.join 4
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
    (Front.join 19
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gZ0al:Back rootZ0 tZ0al 125 2 24:=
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
    (Back.join 18
    (Back.join 17
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))
    (Back.join 22
    (Back.join 21
    (Back.join 20
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 23
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))))
def tZ0ahl:Shape:= ⟨5730710763630451200,68436443836028851200,213209132107292467200⟩
theorem fZ0ahl:Front rootZ0 vZ0 tZ0ahl 90 25 36:=
  (Front.join 30
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
theorem gZ0ahl:Back rootZ0 tZ0ahl 125 2 24:=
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
    (Back.join 18
    (Back.join 17
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))
    (Back.join 22
    (Back.join 21
    (Back.join 20
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 23
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))))
def tZ0ahh:Shape:= ⟨2865873228782361600,68436443836028851200,213209132107292467200⟩
theorem fZ0ahh:Front rootZ0 vZ0 tZ0ahh 90 37 47:=
  (Front.join 42
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
theorem gZ0ahh:Back rootZ0 tZ0ahh 125 2 12:=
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
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))
def tZ0bl:Shape:= ⟨5730710763630451200,24468464545344307200,73869543190546387200⟩
theorem fZ0bl:Front rootZ0 vZ0 tZ0bl 125 2 24:=
  (front (by unfold Three; decide +kernel))
theorem gZ0bl:Back rootZ0 tZ0bl 35 2 24:=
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
    (Back.join 23
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))))
def tZ0bhl:Shape:= ⟨5730710763630451200,24468464545344307200,73869543190546387200⟩
theorem fZ0bhl:Front rootZ0 vZ0 tZ0bhl 125 25 36:=
  (front (by unfold Three; decide +kernel))
theorem gZ0bhl:Back rootZ0 tZ0bhl 35 2 24:=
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
    (Back.join 23
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))))
def tZ0bhh:Shape:= ⟨2865873228782361600,20062812439980825600,62786323874045491200⟩
theorem fZ0bhh:Front rootZ0 vZ0 tZ0bhh 125 37 47:=
  (Front.join 42
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
theorem gZ0bhh:Back rootZ0 tZ0bhh 35 2 12:=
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
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))
theorem checkZ0 (ha:Ray a):PairCheck rootZ0 vZ0 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootZ0 126 49 z ≤ dot vZ0 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 126 at hb
  change x.j + y.j ≤ 49 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  by_cases h:x.b ≤ 90
  · by_cases hZ0a :x.j ≤ 24
    · exact pair fZ0al gZ0al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hZ0ah :x.j ≤ 36
      · exact pair fZ0ahl gZ0ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fZ0ahh gZ0ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hZ0b :x.j ≤ 24
    · exact pair fZ0bl gZ0bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hZ0bh :x.j ≤ 36
      · exact pair fZ0bhl gZ0bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fZ0bhh gZ0bhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packZ0:Packing rootZ0 vZ0:=
  ⟨checkZ0 (Or.inl rfl),checkZ0 (Or.inr (Or.inl rfl)),checkZ0 (Or.inr (Or.inr rfl))⟩
end
end Koala6979.Solve12.Packs
