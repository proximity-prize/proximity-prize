import ProximityPrize.SubmissionLower.Pack86
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
namespace Koala6979.Solve12.Packs
noncomputable section
open K1_13 (Shape InBox)
open Proof07 (dot Packing PairCheck)
variable {a:Shape}
def vZ7:Shape:= ⟨645546951002450534400,2874453048997549465600,37741268496831897600⟩
def rootZ7:Shape:= ⟨102,55,17⟩
def tZ7al:Shape:= ⟨6446967820480750934,56901743246486664534,173096383245093273600⟩
theorem fZ7al:Front rootZ7 vZ7 tZ7al 90 2 27:=
  (Front.join 14
    (Front.join 8
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 21
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gZ7al:Back rootZ7 tZ7al 101 2 27:=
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
def tZ7ahl:Shape:= ⟨6446967820480750934,56901743246486664534,173096383245093273600⟩
theorem fZ7ahl:Front rootZ7 vZ7 tZ7ahl 90 28 40:=
  (Front.join 34
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
theorem gZ7ahl:Back rootZ7 tZ7ahl 101 2 27:=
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
def tZ7ahh:Shape:= ⟨2865873228782361600,55493656614080640000,173096383245093273600⟩
theorem fZ7ahh:Front rootZ7 vZ7 tZ7ahh 90 41 53:=
  (Front.join 47
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
theorem gZ7ahh:Back rootZ7 tZ7ahh 101 2 14:=
  (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
def tZ7bl:Shape:= ⟨6446967820480750934,23322760271330969600,70339386975478340267⟩
theorem fZ7bl:Front rootZ7 vZ7 tZ7bl 101 2 27:=
  (front (by unfold Three; decide +kernel))
theorem gZ7bl:Back rootZ7 tZ7bl 11 2 27:=
  (Back.join 14
    (Back.join 8
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 21
    (Back.join 18
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 24
    (back (by unfold Three; decide +kernel))
    (Back.join 26
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))))
def tZ7bhl:Shape:= ⟨6446967820480750934,23322760271330969600,70339386975478340267⟩
theorem fZ7bhl:Front rootZ7 vZ7 tZ7bhl 101 28 40:=
  (front (by unfold Three; decide +kernel))
theorem gZ7bhl:Back rootZ7 tZ7bhl 11 2 27:=
  (Back.join 14
    (Back.join 8
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 21
    (Back.join 18
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 24
    (back (by unfold Three; decide +kernel))
    (Back.join 26
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))))
def tZ7bhh:Shape:= ⟨2865873228782361600,10766059610770137600,32968502544131865600⟩
theorem fZ7bhh:Front rootZ7 vZ7 tZ7bhh 101 41 53:=
  (Front.join 47
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
theorem gZ7bhh:Back rootZ7 tZ7bhh 11 2 14:=
  (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
theorem checkZ7 (ha:Ray a):PairCheck rootZ7 vZ7 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootZ7 102 55 z ≤ dot vZ7 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 102 at hb
  change x.j + y.j ≤ 55 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  by_cases h:x.b ≤ 90
  · by_cases hZ7a :x.j ≤ 27
    · exact pair fZ7al gZ7al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hZ7ah :x.j ≤ 40
      · exact pair fZ7ahl gZ7ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fZ7ahh gZ7ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hZ7b :x.j ≤ 27
    · exact pair fZ7bl gZ7bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hZ7bh :x.j ≤ 40
      · exact pair fZ7bhl gZ7bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fZ7bhh gZ7bhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packZ7:Packing rootZ7 vZ7:=
  ⟨checkZ7 (Or.inl rfl),checkZ7 (Or.inr (Or.inl rfl)),checkZ7 (Or.inr (Or.inr rfl))⟩
end
end Koala6979.Solve12.Packs
