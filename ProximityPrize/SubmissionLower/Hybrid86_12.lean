import ProximityPrize.SubmissionLower.Pack86
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
namespace Koala6979.Solve12.Packs
noncomputable section
open K1_13 (Shape InBox)
open Proof07 (dot Packing PairCheck)
variable {a:Shape}
def vZ12:Shape:= ⟨552123233754561228800,3204076554940054681600,28330631127091353600⟩
def rootZ12:Shape:= ⟨130,50,16⟩
def tZ12al:Shape:= ⟨5730710763630451200,70593575039686886400,219894590250992332800⟩
theorem fZ12al:Front rootZ12 vZ12 tZ12al 90 2 25:=
  (Front.join 13
    (Front.join 7
    (Front.join 4
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
    (Front.join 19
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gZ12al:Back rootZ12 tZ12al 129 2 25:=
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
def tZ12ahl:Shape:= ⟨5730710763630451200,70593575039686886400,219894590250992332800⟩
theorem fZ12ahl:Front rootZ12 vZ12 tZ12ahl 90 26 37:=
  (front (by unfold Three; decide +kernel))
theorem gZ12ahl:Back rootZ12 tZ12ahl 129 2 24:=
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
def tZ12ahhl:Shape:= ⟨2865873228782361600,70593575039686886400,219894590250992332800⟩
theorem fZ12ahhl:Front rootZ12 vZ12 tZ12ahhl 90 38 43:=
  (front (by unfold Three; decide +kernel))
theorem gZ12ahhl:Back rootZ12 tZ12ahhl 129 2 12:=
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
def tZ12ahhhl:Shape:= ⟨1433969331251712000,70593575039686886400,219894590250992332800⟩
theorem fZ12ahhhl:Front rootZ12 vZ12 tZ12ahhhl 90 44 46:=
  (front (by unfold Three; decide +kernel))
theorem gZ12ahhhl:Back rootZ12 tZ12ahhhl 129 2 6:=
  (Back.join 4
    (back (by unfold Three; decide +kernel))
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
def tZ12ahhhh:Shape:= ⟨979771007352268800,70593575039686886400,219894590250992332800⟩
theorem fZ12ahhhh:Front rootZ12 vZ12 tZ12ahhhh 90 47 48:=
  (Front.join 47
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
theorem gZ12ahhhh:Back rootZ12 tZ12ahhhh 129 2 3:=
  (back (by unfold Three; decide +kernel))
def tZ12bl:Shape:= ⟨5730710763630451200,26367608381896627200,79599907730507500800⟩
theorem fZ12bl:Front rootZ12 vZ12 tZ12bl 129 2 25:=
  (front (by unfold Three; decide +kernel))
theorem gZ12bl:Back rootZ12 tZ12bl 39 2 25:=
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
def tZ12bhl:Shape:= ⟨5730710763630451200,26367608381896627200,79599907730507500800⟩
theorem fZ12bhl:Front rootZ12 vZ12 tZ12bhl 129 26 37:=
  (front (by unfold Three; decide +kernel))
theorem gZ12bhl:Back rootZ12 tZ12bhl 39 2 24:=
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
def tZ12bhhl:Shape:= ⟨2865873228782361600,22058122957381094400,69471782017745356800⟩
theorem fZ12bhhl:Front rootZ12 vZ12 tZ12bhhl 129 38 43:=
  (front (by unfold Three; decide +kernel))
theorem gZ12bhhl:Back rootZ12 tZ12bhhl 39 2 12:=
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
def tZ12bhhhl:Shape:= ⟨1433969331251712000,22058122957381094400,69471782017745356800⟩
theorem fZ12bhhhl:Front rootZ12 vZ12 tZ12bhhhl 129 44 46:=
  (front (by unfold Three; decide +kernel))
theorem gZ12bhhhl:Back rootZ12 tZ12bhhhl 39 2 6:=
  (Back.join 4
    (back (by unfold Three; decide +kernel))
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
def tZ12bhhhhl:Shape:= ⟨979771007352268800,22058122957381094400,69471782017745356800⟩
theorem fZ12bhhhhl:Front rootZ12 vZ12 tZ12bhhhhl 129 47 47:=
  (front (by unfold Three; decide +kernel))
theorem gZ12bhhhhl:Back rootZ12 tZ12bhhhhl 39 2 3:=
  (back (by unfold Three; decide +kernel))
def tZ12bhhhhha:Shape:= ⟨979771007352268800,22058122957381094400,69471782017745356800⟩
theorem fZ12bhhhhha:Front rootZ12 vZ12 tZ12bhhhhha 110 48 48:=
  (front (by unfold Three; decide +kernel))
theorem gZ12bhhhhha:Back rootZ12 tZ12bhhhhha 39 2 2:=
  (back (by unfold Three; decide +kernel))
def tZ12bhhhhhba:Shape:= ⟨979771007352268800,11272466939090918400,36044491299246028800⟩
theorem fZ12bhhhhhba:Front rootZ12 vZ12 tZ12bhhhhhba 120 48 48:=
  (front (by unfold Three; decide +kernel))
theorem gZ12bhhhhhba:Back rootZ12 tZ12bhhhhhba 19 2 2:=
  (back (by unfold Three; decide +kernel))
def tZ12bhhhhhbb:Shape:= ⟨979771007352268800,5879638929945830400,19330845939996364800⟩
theorem fZ12bhhhhhbb:Front rootZ12 vZ12 tZ12bhhhhhbb 129 48 48:=
  (front (by unfold Three; decide +kernel))
theorem gZ12bhhhhhbb:Back rootZ12 tZ12bhhhhhbb 9 2 2:=
  (back (by unfold Three; decide +kernel))
theorem checkZ12 (ha:Ray a):PairCheck rootZ12 vZ12 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootZ12 130 50 z ≤ dot vZ12 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 130 at hb
  change x.j + y.j ≤ 50 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  by_cases h:x.b ≤ 90
  · by_cases hZ12a :x.j ≤ 25
    · exact pair fZ12al gZ12al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hZ12ah :x.j ≤ 37
      · exact pair fZ12ahl gZ12ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · by_cases hZ12ahh :x.j ≤ 43
        · exact pair fZ12ahhl gZ12ahhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · by_cases hZ12ahhh :x.j ≤ 46
          · exact pair fZ12ahhhl gZ12ahhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
          · exact pair fZ12ahhhh gZ12ahhhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hZ12b :x.j ≤ 25
    · exact pair fZ12bl gZ12bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hZ12bh :x.j ≤ 37
      · exact pair fZ12bhl gZ12bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · by_cases hZ12bhh :x.j ≤ 43
        · exact pair fZ12bhhl gZ12bhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · by_cases hZ12bhhh :x.j ≤ 46
          · exact pair fZ12bhhhl gZ12bhhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
          · by_cases hZ12bhhhh :x.j ≤ 47
            · exact pair fZ12bhhhhl gZ12bhhhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
            · by_cases hZ12bhhhhh :x.b ≤ 110
              · exact pair fZ12bhhhhha gZ12bhhhhha hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
              · by_cases hZ12bhhhhhb :x.b ≤ 120
                · exact pair fZ12bhhhhhba gZ12bhhhhhba hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
                · exact pair fZ12bhhhhhbb gZ12bhhhhhbb hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packZ12:Packing rootZ12 vZ12:=
  ⟨checkZ12 (Or.inl rfl),checkZ12 (Or.inr (Or.inl rfl)),checkZ12 (Or.inr (Or.inr rfl))⟩
end
end Koala6979.Solve12.Packs
