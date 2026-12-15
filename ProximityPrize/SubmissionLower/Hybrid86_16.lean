import ProximityPrize.SubmissionLower.Pack86
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
namespace Koala6979.Solve12.Packs
noncomputable section
open K1_13 (Shape InBox)
open Proof07 (dot Packing PairCheck)
variable {a:Shape}
def vZ16:Shape:= ⟨552123233754561228800,3021231865779345356800,26749845672491980800⟩
def rootZ16:Shape:= ⟨122,50,16⟩
def tZ16al:Shape:= ⟨5730710763630451200,66279312632370816000,206523673963592601600⟩
theorem fZ16al:Front rootZ16 vZ16 tZ16al 90 2 25:=
  (Front.join 13
    (Front.join 7
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 19
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gZ16al:Back rootZ16 tZ16al 121 2 25:=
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
    (Back.join 15
    (Back.join 14
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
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
def tZ16ahl:Shape:= ⟨5730710763630451200,66279312632370816000,206523673963592601600⟩
theorem fZ16ahl:Front rootZ16 vZ16 tZ16ahl 90 26 37:=
  (Front.join 31
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
theorem gZ16ahl:Back rootZ16 tZ16ahl 121 2 24:=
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
    (Back.join 15
    (Back.join 14
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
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
def tZ16ahhl:Shape:= ⟨2865873228782361600,66279312632370816000,206523673963592601600⟩
theorem fZ16ahhl:Front rootZ16 vZ16 tZ16ahhl 90 38 43:=
  (front (by unfold Three; decide +kernel))
theorem gZ16ahhl:Back rootZ16 tZ16ahhl 121 2 12:=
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
def tZ16ahhhl:Shape:= ⟨1433969331251712000,66279312632370816000,206523673963592601600⟩
theorem fZ16ahhhl:Front rootZ16 vZ16 tZ16ahhhl 90 44 46:=
  (front (by unfold Three; decide +kernel))
theorem gZ16ahhhl:Back rootZ16 tZ16ahhhl 121 2 6:=
  (Back.join 4
    (back (by unfold Three; decide +kernel))
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
def tZ16ahhhh:Shape:= ⟨979771007352268800,66279312632370816000,206523673963592601600⟩
theorem fZ16ahhhh:Front rootZ16 vZ16 tZ16ahhhh 90 47 48:=
  (Front.join 47
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
theorem gZ16ahhhh:Back rootZ16 tZ16ahhhh 121 2 3:=
  (back (by unfold Three; decide +kernel))
def tZ16bl:Shape:= ⟨5730710763630451200,22569320708791987200,68139178650585273600⟩
theorem fZ16bl:Front rootZ16 vZ16 tZ16bl 121 2 25:=
  (front (by unfold Three; decide +kernel))
theorem gZ16bl:Back rootZ16 tZ16bl 31 2 25:=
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
def tZ16bhl:Shape:= ⟨5730710763630451200,22569320708791987200,68139178650585273600⟩
theorem fZ16bhl:Front rootZ16 vZ16 tZ16bhl 121 26 37:=
  (front (by unfold Three; decide +kernel))
theorem gZ16bhl:Back rootZ16 tZ16bhl 31 2 24:=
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
def tZ16bhhl:Shape:= ⟨2865873228782361600,18174645287838643200,56100865730345625600⟩
theorem fZ16bhhl:Front rootZ16 vZ16 tZ16bhhl 121 38 43:=
  (front (by unfold Three; decide +kernel))
theorem gZ16bhhl:Back rootZ16 tZ16bhhl 31 2 12:=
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
def tZ16bhhhl:Shape:= ⟨1433969331251712000,17743860550065024000,56100865730345625600⟩
theorem fZ16bhhhl:Front rootZ16 vZ16 tZ16bhhhl 121 44 46:=
  (front (by unfold Three; decide +kernel))
theorem gZ16bhhhl:Back rootZ16 tZ16bhhhl 31 2 6:=
  (Back.join 4
    (back (by unfold Three; decide +kernel))
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
def tZ16bhhhhl:Shape:= ⟨979771007352268800,17743860550065024000,56100865730345625600⟩
theorem fZ16bhhhhl:Front rootZ16 vZ16 tZ16bhhhhl 121 47 47:=
  (front (by unfold Three; decide +kernel))
theorem gZ16bhhhhl:Back rootZ16 tZ16bhhhhl 31 2 3:=
  (back (by unfold Three; decide +kernel))
def tZ16bhhhhha:Shape:= ⟨979771007352268800,17743860550065024000,56100865730345625600⟩
theorem fZ16bhhhhha:Front rootZ16 vZ16 tZ16bhhhhha 106 48 48:=
  (front (by unfold Three; decide +kernel))
theorem gZ16bhhhhha:Back rootZ16 tZ16bhhhhha 31 2 2:=
  (back (by unfold Three; decide +kernel))
def tZ16bhhhhhb:Shape:= ⟨979771007352268800,9115335735432883200,29359033155546163200⟩
theorem fZ16bhhhhhb:Front rootZ16 vZ16 tZ16bhhhhhb 121 48 48:=
  (front (by unfold Three; decide +kernel))
theorem gZ16bhhhhhb:Back rootZ16 tZ16bhhhhhb 15 2 2:=
  (back (by unfold Three; decide +kernel))
theorem checkZ16 (ha:Ray a):PairCheck rootZ16 vZ16 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootZ16 122 50 z ≤ dot vZ16 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 122 at hb
  change x.j + y.j ≤ 50 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  by_cases h:x.b ≤ 90
  · by_cases hZ16a :x.j ≤ 25
    · exact pair fZ16al gZ16al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hZ16ah :x.j ≤ 37
      · exact pair fZ16ahl gZ16ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · by_cases hZ16ahh :x.j ≤ 43
        · exact pair fZ16ahhl gZ16ahhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · by_cases hZ16ahhh :x.j ≤ 46
          · exact pair fZ16ahhhl gZ16ahhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
          · exact pair fZ16ahhhh gZ16ahhhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hZ16b :x.j ≤ 25
    · exact pair fZ16bl gZ16bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hZ16bh :x.j ≤ 37
      · exact pair fZ16bhl gZ16bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · by_cases hZ16bhh :x.j ≤ 43
        · exact pair fZ16bhhl gZ16bhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · by_cases hZ16bhhh :x.j ≤ 46
          · exact pair fZ16bhhhl gZ16bhhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
          · by_cases hZ16bhhhh :x.j ≤ 47
            · exact pair fZ16bhhhhl gZ16bhhhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
            · by_cases hZ16bhhhhh :x.b ≤ 106
              · exact pair fZ16bhhhhha gZ16bhhhhha hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
              · exact pair fZ16bhhhhhb gZ16bhhhhhb hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packZ16:Packing rootZ16 vZ16:=
  ⟨checkZ16 (Or.inl rfl),checkZ16 (Or.inr (Or.inl rfl)),checkZ16 (Or.inr (Or.inr rfl))⟩
end
end Koala6979.Solve12.Packs
