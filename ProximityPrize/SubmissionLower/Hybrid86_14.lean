import ProximityPrize.SubmissionLower.Pack86
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
namespace Koala6979.Solve12.Packs
noncomputable section
open K1_13 (Shape InBox)
open Proof07 (dot Packing PairCheck)
variable {a:Shape}
def vZ14:Shape:= ⟨552123233754561228800,3112654210359700019200,27540238399791667200⟩
def rootZ14:Shape:= ⟨126,50,16⟩
def tZ14al:Shape:= ⟨5730710763630451200,68436443836028851200,213209132107292467200⟩
theorem fZ14al:Front rootZ14 vZ14 tZ14al 90 2 25:=
  (Front.join 13
    (Front.join 7
    (Front.join 4
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
    (Front.join 19
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gZ14al:Back rootZ14 tZ14al 125 2 25:=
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
def tZ14ahl:Shape:= ⟨5730710763630451200,68436443836028851200,213209132107292467200⟩
theorem fZ14ahl:Front rootZ14 vZ14 tZ14ahl 90 26 37:=
  (Front.join 31
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
theorem gZ14ahl:Back rootZ14 tZ14ahl 125 2 24:=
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
def tZ14ahhl:Shape:= ⟨2865873228782361600,68436443836028851200,213209132107292467200⟩
theorem fZ14ahhl:Front rootZ14 vZ14 tZ14ahhl 90 38 43:=
  (front (by unfold Three; decide +kernel))
theorem gZ14ahhl:Back rootZ14 tZ14ahhl 125 2 12:=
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
def tZ14ahhhl:Shape:= ⟨1433969331251712000,68436443836028851200,213209132107292467200⟩
theorem fZ14ahhhl:Front rootZ14 vZ14 tZ14ahhhl 90 44 46:=
  (front (by unfold Three; decide +kernel))
theorem gZ14ahhhl:Back rootZ14 tZ14ahhhl 125 2 6:=
  (Back.join 4
    (back (by unfold Three; decide +kernel))
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
def tZ14ahhhh:Shape:= ⟨979771007352268800,68436443836028851200,213209132107292467200⟩
theorem fZ14ahhhh:Front rootZ14 vZ14 tZ14ahhhh 90 47 48:=
  (Front.join 47
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
theorem gZ14ahhhh:Back rootZ14 tZ14ahhhh 125 2 3:=
  (back (by unfold Three; decide +kernel))
def tZ14bl:Shape:= ⟨5730710763630451200,24468464545344307200,73869543190546387200⟩
theorem fZ14bl:Front rootZ14 vZ14 tZ14bl 125 2 25:=
  (front (by unfold Three; decide +kernel))
theorem gZ14bl:Back rootZ14 tZ14bl 35 2 25:=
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
def tZ14bhl:Shape:= ⟨5730710763630451200,24468464545344307200,73869543190546387200⟩
theorem fZ14bhl:Front rootZ14 vZ14 tZ14bhl 125 26 37:=
  (front (by unfold Three; decide +kernel))
theorem gZ14bhl:Back rootZ14 tZ14bhl 35 2 24:=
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
def tZ14bhhl:Shape:= ⟨2865873228782361600,20062812439980825600,62786323874045491200⟩
theorem fZ14bhhl:Front rootZ14 vZ14 tZ14bhhl 125 38 43:=
  (front (by unfold Three; decide +kernel))
theorem gZ14bhhl:Back rootZ14 tZ14bhhl 35 2 12:=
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
def tZ14bhhhl:Shape:= ⟨1433969331251712000,19900991753723059200,62786323874045491200⟩
theorem fZ14bhhhl:Front rootZ14 vZ14 tZ14bhhhl 125 44 46:=
  (front (by unfold Three; decide +kernel))
theorem gZ14bhhhl:Back rootZ14 tZ14bhhhl 35 2 6:=
  (Back.join 4
    (back (by unfold Three; decide +kernel))
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
def tZ14bhhhhl:Shape:= ⟨979771007352268800,19900991753723059200,62786323874045491200⟩
theorem fZ14bhhhhl:Front rootZ14 vZ14 tZ14bhhhhl 125 47 47:=
  (front (by unfold Three; decide +kernel))
theorem gZ14bhhhhl:Back rootZ14 tZ14bhhhhl 35 2 3:=
  (back (by unfold Three; decide +kernel))
def tZ14bhhhhha:Shape:= ⟨979771007352268800,19900991753723059200,62786323874045491200⟩
theorem fZ14bhhhhha:Front rootZ14 vZ14 tZ14bhhhhha 108 48 48:=
  (front (by unfold Three; decide +kernel))
theorem gZ14bhhhhha:Back rootZ14 tZ14bhhhhha 35 2 2:=
  (back (by unfold Three; decide +kernel))
def tZ14bhhhhhb:Shape:= ⟨979771007352268800,10193901337261900800,32701762227396096000⟩
theorem fZ14bhhhhhb:Front rootZ14 vZ14 tZ14bhhhhhb 125 48 48:=
  (front (by unfold Three; decide +kernel))
theorem gZ14bhhhhhb:Back rootZ14 tZ14bhhhhhb 17 2 2:=
  (back (by unfold Three; decide +kernel))
theorem checkZ14 (ha:Ray a):PairCheck rootZ14 vZ14 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootZ14 126 50 z ≤ dot vZ14 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 126 at hb
  change x.j + y.j ≤ 50 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  by_cases h:x.b ≤ 90
  · by_cases hZ14a :x.j ≤ 25
    · exact pair fZ14al gZ14al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hZ14ah :x.j ≤ 37
      · exact pair fZ14ahl gZ14ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · by_cases hZ14ahh :x.j ≤ 43
        · exact pair fZ14ahhl gZ14ahhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · by_cases hZ14ahhh :x.j ≤ 46
          · exact pair fZ14ahhhl gZ14ahhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
          · exact pair fZ14ahhhh gZ14ahhhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hZ14b :x.j ≤ 25
    · exact pair fZ14bl gZ14bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hZ14bh :x.j ≤ 37
      · exact pair fZ14bhl gZ14bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · by_cases hZ14bhh :x.j ≤ 43
        · exact pair fZ14bhhl gZ14bhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · by_cases hZ14bhhh :x.j ≤ 46
          · exact pair fZ14bhhhl gZ14bhhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
          · by_cases hZ14bhhhh :x.j ≤ 47
            · exact pair fZ14bhhhhl gZ14bhhhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
            · by_cases hZ14bhhhhh :x.b ≤ 108
              · exact pair fZ14bhhhhha gZ14bhhhhha hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
              · exact pair fZ14bhhhhhb gZ14bhhhhhb hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packZ14:Packing rootZ14 vZ14:=
  ⟨checkZ14 (Or.inl rfl),checkZ14 (Or.inr (Or.inl rfl)),checkZ14 (Or.inr (Or.inr rfl))⟩
end
end Koala6979.Solve12.Packs
