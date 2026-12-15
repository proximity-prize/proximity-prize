import ProximityPrize.SubmissionLower.Pack86
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
namespace Koala6979.Solve12.Packs
noncomputable section
open K1_13 (Shape InBox)
open Proof07 (dot Packing PairCheck)
variable {a:Shape}
def vZ17:Shape:= ⟨311447976663521792000,3208552023336478208000,21019498399569254400⟩
def rootZ17:Shape:= ⟨89,38,12⟩
def tZ17al:Shape:= ⟨4298234788440473600,48482980202192025600,151368644278068710400⟩
theorem fZ17al:Front rootZ17 vZ17 tZ17al 87 2 19:=
  (front (by unfold Three; decide +kernel))
theorem gZ17al:Back rootZ17 tZ17al 88 2 19:=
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
    (Back.join 15
    (Back.join 13
    (Back.join 12
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 14
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 17
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))
def tZ17ahl:Shape:= ⟨4298234788440473600,48482980202192025600,151368644278068710400⟩
theorem fZ17ahl:Front rootZ17 vZ17 tZ17ahl 87 20 28:=
  (front (by unfold Three; decide +kernel))
theorem gZ17ahl:Back rootZ17 tZ17ahl 88 2 18:=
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
def tZ17ahhl:Shape:= ⟨2149806864485171200,48482980202192025600,151368644278068710400⟩
theorem fZ17ahhl:Front rootZ17 vZ17 tZ17ahhl 87 29 32:=
  (front (by unfold Three; decide +kernel))
theorem gZ17ahhl:Back rootZ17 tZ17ahhl 88 2 9:=
  (Back.join 5
    (back (by unfold Three; decide +kernel))
    (Back.join 7
    (back (by unfold Three; decide +kernel))
    (Back.join 8
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))
def tZ17ahhh:Shape:= ⟨979771007352268800,48482980202192025600,151368644278068710400⟩
theorem fZ17ahhh:Front rootZ17 vZ17 tZ17ahhh 87 33 36:=
  (Front.join 34
    (front (by unfold Three; decide +kernel))
    (Front.join 35
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gZ17ahhh:Back rootZ17 tZ17ahhh 88 2 5:=
  (back (by unfold Three; decide +kernel))
def tZ17bl:Shape:= ⟨4298234788440473600,15809513379558604800,47919333320295654400⟩
theorem fZ17bl:Front rootZ17 vZ17 tZ17bl 88 2 19:=
  (front (by unfold Three; decide +kernel))
theorem gZ17bl:Back rootZ17 tZ17bl 1 2 19:=
  (Back.join 10
    (Back.join 6
    (Back.join 4
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 15
    (Back.join 13
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 17
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))
def tZ17bhl:Shape:= ⟨4298234788440473600,15809513379558604800,47919333320295654400⟩
theorem fZ17bhl:Front rootZ17 vZ17 tZ17bhl 88 20 28:=
  (front (by unfold Three; decide +kernel))
theorem gZ17bhl:Back rootZ17 tZ17bhl 1 2 18:=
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
def tZ17bhhl:Shape:= ⟨2149806864485171200,8213172469529702400,25489371650612172800⟩
theorem fZ17bhhl:Front rootZ17 vZ17 tZ17bhhl 88 29 32:=
  (front (by unfold Three; decide +kernel))
theorem gZ17bhhl:Back rootZ17 tZ17bhhl 1 2 9:=
  (Back.join 5
    (back (by unfold Three; decide +kernel))
    (Back.join 7
    (back (by unfold Three; decide +kernel))
    (Back.join 8
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))
def tZ17bhhh:Shape:= ⟨979771007352268800,3837775108336819200,13003539859604275200⟩
theorem fZ17bhhh:Front rootZ17 vZ17 tZ17bhhh 88 33 36:=
  (Front.join 34
    (front (by unfold Three; decide +kernel))
    (Front.join 35
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gZ17bhhh:Back rootZ17 tZ17bhhh 1 2 5:=
  (back (by unfold Three; decide +kernel))
theorem checkZ17 (ha:Ray a):PairCheck rootZ17 vZ17 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootZ17 89 38 z ≤ dot vZ17 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 89 at hb
  change x.j + y.j ≤ 38 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  by_cases h:x.b ≤ 87
  · by_cases hZ17a :x.j ≤ 19
    · exact pair fZ17al gZ17al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hZ17ah :x.j ≤ 28
      · exact pair fZ17ahl gZ17ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · by_cases hZ17ahh :x.j ≤ 32
        · exact pair fZ17ahhl gZ17ahhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · exact pair fZ17ahhh gZ17ahhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hZ17b :x.j ≤ 19
    · exact pair fZ17bl gZ17bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hZ17bh :x.j ≤ 28
      · exact pair fZ17bhl gZ17bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · by_cases hZ17bhh :x.j ≤ 32
        · exact pair fZ17bhhl gZ17bhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · exact pair fZ17bhhh gZ17bhhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packZ17:Packing rootZ17 vZ17:=
  ⟨checkZ17 (Or.inl rfl),checkZ17 (Or.inr (Or.inl rfl)),checkZ17 (Or.inr (Or.inr rfl))⟩
end
end Koala6979.Solve12.Packs
