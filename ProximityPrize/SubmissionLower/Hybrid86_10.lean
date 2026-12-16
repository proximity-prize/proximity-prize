import ProximityPrize.SubmissionLower.Pack86
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
namespace Koala6979.Solve12.Packs
noncomputable section
open K1_13 (Shape InBox)
open Proof07 (dot Packing PairCheck)
variable {a:Shape}
def vZ10:Shape:= ⟨275938523021560320000,3479061476978439680000,36555678420367564800⟩
def rootZ10:Shape:= ⟨92,37,11⟩
def tZ10al:Shape:= ⟨4298234788440473600,50100828604935552000,156382737885843609600⟩
theorem fZ10al:Front rootZ10 vZ10 tZ10al 90 2 18:=
  (front (by unfold Three; decide +kernel))
theorem gZ10al:Back rootZ10 tZ10al 91 2 18:=
  (Back.join 10
    (Back.join 6
    (Back.join 4
    (back (by unfold Three; decide +kernel))
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 8
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 14
    (Back.join 12
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 16
    (back (by unfold Three; decide +kernel))
    (Back.join 17
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))))
def tZ10ahl:Shape:= ⟨4298234788440473600,50100828604935552000,156382737885843609600⟩
theorem fZ10ahl:Front rootZ10 vZ10 tZ10ahl 90 19 27:=
  (front (by unfold Three; decide +kernel))
theorem gZ10ahl:Back rootZ10 tZ10ahl 91 2 18:=
  (Back.join 10
    (Back.join 6
    (Back.join 4
    (back (by unfold Three; decide +kernel))
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 8
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 14
    (Back.join 12
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 16
    (back (by unfold Three; decide +kernel))
    (Back.join 17
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))))
def tZ10ahh:Shape:= ⟨2149806864485171200,50100828604935552000,156382737885843609600⟩
theorem fZ10ahh:Front rootZ10 vZ10 tZ10ahh 90 28 35:=
  (Front.join 31
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
theorem gZ10ahh:Back rootZ10 tZ10ahh 91 2 9:=
  (Back.join 5
    (back (by unfold Three; decide +kernel))
    (Back.join 7
    (back (by unfold Three; decide +kernel))
    (Back.join 8
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))
def tZ10bl:Shape:= ⟨4298234788440473600,15809513379558604800,47919333320295654400⟩
theorem fZ10bl:Front rootZ10 vZ10 tZ10bl 91 2 18:=
  (front (by unfold Three; decide +kernel))
theorem gZ10bl:Back rootZ10 tZ10bl 1 2 18:=
  (Back.join 10
    (Back.join 6
    (Back.join 4
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 14
    (back (by unfold Three; decide +kernel))
    (Back.join 16
    (back (by unfold Three; decide +kernel))
    (Back.join 17
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))))
def tZ10bhl:Shape:= ⟨4298234788440473600,15809513379558604800,47919333320295654400⟩
theorem fZ10bhl:Front rootZ10 vZ10 tZ10bhl 91 19 27:=
  (front (by unfold Three; decide +kernel))
theorem gZ10bhl:Back rootZ10 tZ10bhl 1 2 18:=
  (Back.join 10
    (Back.join 6
    (Back.join 4
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 14
    (back (by unfold Three; decide +kernel))
    (Back.join 16
    (back (by unfold Three; decide +kernel))
    (Back.join 17
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))))
def tZ10bhh:Shape:= ⟨2149806864485171200,8213172469529702400,25489371650612172800⟩
theorem fZ10bhh:Front rootZ10 vZ10 tZ10bhh 91 28 35:=
  (Front.join 31
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
theorem gZ10bhh:Back rootZ10 tZ10bhh 1 2 9:=
  (Back.join 5
    (back (by unfold Three; decide +kernel))
    (Back.join 7
    (back (by unfold Three; decide +kernel))
    (Back.join 8
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))
theorem checkZ10 (ha:Ray a):PairCheck rootZ10 vZ10 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootZ10 92 37 z ≤ dot vZ10 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 92 at hb
  change x.j + y.j ≤ 37 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  by_cases h:x.b ≤ 90
  · by_cases hZ10a :x.j ≤ 18
    · exact pair fZ10al gZ10al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hZ10ah :x.j ≤ 27
      · exact pair fZ10ahl gZ10ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fZ10ahh gZ10ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hZ10b :x.j ≤ 18
    · exact pair fZ10bl gZ10bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hZ10bh :x.j ≤ 27
      · exact pair fZ10bhl gZ10bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fZ10bhh gZ10bhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packZ10:Packing rootZ10 vZ10:=
  ⟨checkZ10 (Or.inl rfl),checkZ10 (Or.inr (Or.inl rfl)),checkZ10 (Or.inr (Or.inr rfl))⟩
end
end Koala6979.Solve12.Packs
