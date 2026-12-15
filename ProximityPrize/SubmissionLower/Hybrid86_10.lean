import ProximityPrize.SubmissionLower.Pack86
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
namespace Koala6979.Solve12.Packs
noncomputable section
open K1_13 (Shape InBox)
open Proof07 (dot Packing PairCheck)
variable {a:Shape}
def vZ10:Shape:= ⟨505153056986825011200,3055547527151494809600,46633194070314393600⟩
def rootZ10:Shape:= ⟨130,49,15⟩
def tZ10al:Shape:= ⟨5730710763630451200,70593575039686886400,219894590250992332800⟩
theorem fZ10al:Front rootZ10 vZ10 tZ10al 90 2 24:=
  (Front.join 13
    (Front.join 7
    (Front.join 4
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
    (Front.join 19
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gZ10al:Back rootZ10 tZ10al 129 2 24:=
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
def tZ10ahl:Shape:= ⟨5730710763630451200,70593575039686886400,219894590250992332800⟩
theorem fZ10ahl:Front rootZ10 vZ10 tZ10ahl 90 25 36:=
  (Front.join 30
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
theorem gZ10ahl:Back rootZ10 tZ10ahl 129 2 24:=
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
def tZ10ahh:Shape:= ⟨2865873228782361600,70593575039686886400,219894590250992332800⟩
theorem fZ10ahh:Front rootZ10 vZ10 tZ10ahh 90 37 47:=
  (Front.join 42
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
theorem gZ10ahh:Back rootZ10 tZ10ahh 129 2 12:=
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
def tZ10bl:Shape:= ⟨5730710763630451200,26367608381896627200,79599907730507500800⟩
theorem fZ10bl:Front rootZ10 vZ10 tZ10bl 129 2 24:=
  (front (by unfold Three; decide +kernel))
theorem gZ10bl:Back rootZ10 tZ10bl 39 2 24:=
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
def tZ10bhl:Shape:= ⟨5730710763630451200,26367608381896627200,79599907730507500800⟩
theorem fZ10bhl:Front rootZ10 vZ10 tZ10bhl 129 25 36:=
  (front (by unfold Three; decide +kernel))
theorem gZ10bhl:Back rootZ10 tZ10bhl 39 2 24:=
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
def tZ10bhh:Shape:= ⟨2865873228782361600,22058122957381094400,69471782017745356800⟩
theorem fZ10bhh:Front rootZ10 vZ10 tZ10bhh 129 37 47:=
  (Front.join 42
    (front (by unfold Three; decide +kernel))
    (Front.join 45
    (Front.join 44
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel))))
theorem gZ10bhh:Back rootZ10 tZ10bhh 39 2 12:=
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
theorem checkZ10 (ha:Ray a):PairCheck rootZ10 vZ10 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootZ10 130 49 z ≤ dot vZ10 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 130 at hb
  change x.j + y.j ≤ 49 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  by_cases h:x.b ≤ 90
  · by_cases hZ10a :x.j ≤ 24
    · exact pair fZ10al gZ10al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hZ10ah :x.j ≤ 36
      · exact pair fZ10ahl gZ10ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fZ10ahh gZ10ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hZ10b :x.j ≤ 24
    · exact pair fZ10bl gZ10bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hZ10bh :x.j ≤ 36
      · exact pair fZ10bhl gZ10bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fZ10bhh gZ10bhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packZ10:Packing rootZ10 vZ10:=
  ⟨checkZ10 (Or.inl rfl),checkZ10 (Or.inr (Or.inl rfl)),checkZ10 (Or.inr (Or.inr rfl))⟩
end
end Koala6979.Solve12.Packs
