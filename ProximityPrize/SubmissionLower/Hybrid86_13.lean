import ProximityPrize.SubmissionLower.Pack86
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
namespace Koala6979.Solve12.Packs
noncomputable section
open K1_13 (Shape InBox)
open Proof07 (dot Packing PairCheck)
variable {a:Shape}
def vZ13:Shape:= ⟨552123233754561228800,3158365382649877350400,27935434763441510400⟩
def rootZ13:Shape:= ⟨128,50,16⟩
def tZ13al:Shape:= ⟨5730710763630451200,69515009437857868800,216551861179142400000⟩
theorem fZ13al:Front rootZ13 vZ13 tZ13al 90 2 25:=
  (Front.join 13
    (Front.join 7
    (Front.join 4
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
    (Front.join 19
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gZ13al:Back rootZ13 tZ13al 127 2 25:=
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
    (Back.join 24
    (Back.join 23
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))))
def tZ13ahl:Shape:= ⟨5730710763630451200,69515009437857868800,216551861179142400000⟩
theorem fZ13ahl:Front rootZ13 vZ13 tZ13ahl 90 26 37:=
  (front (by unfold Three; decide +kernel))
theorem gZ13ahl:Back rootZ13 tZ13ahl 127 2 24:=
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
def tZ13ahhl:Shape:= ⟨2865873228782361600,69515009437857868800,216551861179142400000⟩
theorem fZ13ahhl:Front rootZ13 vZ13 tZ13ahhl 90 38 43:=
  (front (by unfold Three; decide +kernel))
theorem gZ13ahhl:Back rootZ13 tZ13ahhl 127 2 12:=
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
def tZ13ahhhl:Shape:= ⟨1433969331251712000,69515009437857868800,216551861179142400000⟩
theorem fZ13ahhhl:Front rootZ13 vZ13 tZ13ahhhl 90 44 46:=
  (front (by unfold Three; decide +kernel))
theorem gZ13ahhhl:Back rootZ13 tZ13ahhhl 127 2 6:=
  (Back.join 4
    (back (by unfold Three; decide +kernel))
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
def tZ13ahhhh:Shape:= ⟨979771007352268800,69515009437857868800,216551861179142400000⟩
theorem fZ13ahhhh:Front rootZ13 vZ13 tZ13ahhhh 90 47 48:=
  (Front.join 47
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
theorem gZ13ahhhh:Back rootZ13 tZ13ahhhh 127 2 3:=
  (back (by unfold Three; decide +kernel))
def tZ13bl:Shape:= ⟨5730710763630451200,25418036463620467200,76734725460526944000⟩
theorem fZ13bl:Front rootZ13 vZ13 tZ13bl 127 2 25:=
  (front (by unfold Three; decide +kernel))
theorem gZ13bl:Back rootZ13 tZ13bl 37 2 25:=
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
def tZ13bhl:Shape:= ⟨5730710763630451200,25418036463620467200,76734725460526944000⟩
theorem fZ13bhl:Front rootZ13 vZ13 tZ13bhl 127 26 37:=
  (front (by unfold Three; decide +kernel))
theorem gZ13bhl:Back rootZ13 tZ13bhl 37 2 24:=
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
def tZ13bhhl:Shape:= ⟨2865873228782361600,21006896016051916800,66129052945895424000⟩
theorem fZ13bhhl:Front rootZ13 vZ13 tZ13bhhl 127 38 43:=
  (front (by unfold Three; decide +kernel))
theorem gZ13bhhl:Back rootZ13 tZ13bhhl 37 2 12:=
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
def tZ13bhhhl:Shape:= ⟨1433969331251712000,20979557355552076800,66129052945895424000⟩
theorem fZ13bhhhl:Front rootZ13 vZ13 tZ13bhhhl 127 44 46:=
  (front (by unfold Three; decide +kernel))
theorem gZ13bhhhl:Back rootZ13 tZ13bhhhl 37 2 6:=
  (Back.join 4
    (back (by unfold Three; decide +kernel))
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
def tZ13bhhhhl:Shape:= ⟨979771007352268800,20979557355552076800,66129052945895424000⟩
theorem fZ13bhhhhl:Front rootZ13 vZ13 tZ13bhhhhl 127 47 47:=
  (front (by unfold Three; decide +kernel))
theorem gZ13bhhhhl:Back rootZ13 tZ13bhhhhl 37 2 3:=
  (back (by unfold Three; decide +kernel))
def tZ13bhhhhha:Shape:= ⟨979771007352268800,20979557355552076800,66129052945895424000⟩
theorem fZ13bhhhhha:Front rootZ13 vZ13 tZ13bhhhhha 109 48 48:=
  (front (by unfold Three; decide +kernel))
theorem gZ13bhhhhha:Back rootZ13 tZ13bhhhhha 37 2 2:=
  (back (by unfold Three; decide +kernel))
def tZ13bhhhhhb:Shape:= ⟨979771007352268800,10733184138176409600,34373126763321062400⟩
theorem fZ13bhhhhhb:Front rootZ13 vZ13 tZ13bhhhhhb 127 48 48:=
  (front (by unfold Three; decide +kernel))
theorem gZ13bhhhhhb:Back rootZ13 tZ13bhhhhhb 18 2 2:=
  (back (by unfold Three; decide +kernel))
theorem checkZ13 (ha:Ray a):PairCheck rootZ13 vZ13 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootZ13 128 50 z ≤ dot vZ13 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 128 at hb
  change x.j + y.j ≤ 50 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  by_cases h:x.b ≤ 90
  · by_cases hZ13a :x.j ≤ 25
    · exact pair fZ13al gZ13al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hZ13ah :x.j ≤ 37
      · exact pair fZ13ahl gZ13ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · by_cases hZ13ahh :x.j ≤ 43
        · exact pair fZ13ahhl gZ13ahhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · by_cases hZ13ahhh :x.j ≤ 46
          · exact pair fZ13ahhhl gZ13ahhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
          · exact pair fZ13ahhhh gZ13ahhhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hZ13b :x.j ≤ 25
    · exact pair fZ13bl gZ13bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hZ13bh :x.j ≤ 37
      · exact pair fZ13bhl gZ13bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · by_cases hZ13bhh :x.j ≤ 43
        · exact pair fZ13bhhl gZ13bhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · by_cases hZ13bhhh :x.j ≤ 46
          · exact pair fZ13bhhhl gZ13bhhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
          · by_cases hZ13bhhhh :x.j ≤ 47
            · exact pair fZ13bhhhhl gZ13bhhhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
            · by_cases hZ13bhhhhh :x.b ≤ 109
              · exact pair fZ13bhhhhha gZ13bhhhhha hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
              · exact pair fZ13bhhhhhb gZ13bhhhhhb hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packZ13:Packing rootZ13 vZ13:=
  ⟨checkZ13 (Or.inl rfl),checkZ13 (Or.inr (Or.inl rfl)),checkZ13 (Or.inr (Or.inr rfl))⟩
end
end Koala6979.Solve12.Packs
