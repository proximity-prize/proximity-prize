import ProximityPrize.SubmissionLower.Arithmetic86
set_option autoImplicit false
-- Elaborate synchronously: async bodies here block on kernel checks, holding a thread each.
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
namespace Koala6979.Solve12.Packs
noncomputable section
open K1_13 (Shape InBox)
open Proof07 (dot Packing PairCheck)
variable {a:Shape}
def vY144_56:Shape:= ⟨670502023064976384000,3910972893482837606400,72197502884106393600⟩
def rootY144_56:Shape:= ⟨144,56,17⟩
def tY144_56al:Shape:= ⟨12177185803092841412,128375573981415574589,187850486589638400000⟩
theorem fY144_56al:Front rootY144_56 vY144_56 tY144_56al 90 2 28:=
  (Front.join 15
    (Front.join 8
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY144_56al:Back rootY144_56 tY144_56al 111 2 52:=
  (Back.join 27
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
    (back (by unfold Three; decide +kernel)))
    (Back.join 24
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))
    (Back.join 40
    (Back.join 34
    (Back.join 31
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 37
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 46
    (Back.join 43
    (back (by unfold Three; decide +kernel))
    (Back.join 45
    (Back.join 44
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))
    (Back.join 49
    (Back.join 48
    (Back.join 47
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 51
    (Back.join 50
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))))))
def tY144_56ah:Shape:= ⟨6446967820480750934,155307297497627750400,241334151739237324800⟩
theorem fY144_56ah:Front rootY144_56 vY144_56 tY144_56ah 90 29 54:=
  (Front.join 41
    (front (by unfold Three; decide +kernel))
    (Front.join 48
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY144_56ah:Back rootY144_56 tY144_56ah 143 2 27:=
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
def tY144_56bl:Shape:= ⟨12177185803092841412,74395606915167292236,105763277025504623436⟩
theorem fY144_56bl:Front rootY144_56 vY144_56 tY144_56bl 143 2 28:=
  (Front.join 15
    (Front.join 8
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY144_56bl:Back rootY144_56 tY144_56bl 53 2 54:=
  (Back.join 28
    (Back.join 15
    (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 12
    (Back.join 10
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))
    (Back.join 22
    (Back.join 19
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))
    (Back.join 41
    (Back.join 35
    (Back.join 32
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 48
    (Back.join 45
    (Back.join 43
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 47
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 51
    (Back.join 50
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))))
def tY144_56bh:Shape:= ⟨6446967820480750934,61747795436809864534,90911343505990348800⟩
theorem fY144_56bh:Front rootY144_56 vY144_56 tY144_56bh 143 29 54:=
  (Front.join 41
    (front (by unfold Three; decide +kernel))
    (Front.join 48
    (front (by unfold Three; decide +kernel))
    (Front.join 51
    (Front.join 50
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))))
theorem gY144_56bh:Back rootY144_56 tY144_56bh 53 2 27:=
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
theorem checkY144_56 (ha:Ray a):PairCheck rootY144_56 vY144_56 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY144_56 144 56 z ≤ dot vY144_56 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 144 at hb
  change x.j + y.j ≤ 56 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY144_56a :x.j ≤ 28
    · exact pair fY144_56al gY144_56al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY144_56ah gY144_56ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY144_56b :x.j ≤ 28
    · exact pair fY144_56bl gY144_56bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY144_56bh gY144_56bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY144_56:Packing rootY144_56 vY144_56:=
  ⟨checkY144_56 (Or.inl rfl),checkY144_56 (Or.inr (Or.inl rfl)),checkY144_56 (Or.inr (Or.inr rfl))⟩
def tY144_56:Pass86.Tag:=⟨rootY144_56,vY144_56,by decide,by decide,packY144_56⟩
end
end Koala6979.Solve12.Packs

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
namespace Koala6979.Solve12.Packs
noncomputable section
open K1_13 (Shape InBox)
open Proof07 (dot Packing PairCheck)
variable {a:Shape}
def vY144_55:Shape:= ⟨645546951002450534400,3838104256619264716800,50189964299707392000⟩
def rootY144_55:Shape:= ⟨144,55,17⟩
def tY144_55all:Shape:= ⟨9312054722513675816,102680843448316486893,152751831335214105600⟩
theorem fY144_55all:Front rootY144_55 vY144_55 tY144_55all 90 2 14:=
  (front (by unfold Three; decide +kernel))
theorem gY144_55all:Back rootY144_55 tY144_55all 90 2 39:=
  (Back.join 20
    (Back.join 11
    (Back.join 6
    (Back.join 4
    (back (by unfold Three; decide +kernel))
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 9
    (Back.join 8
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))
    (Back.join 16
    (Back.join 14
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))
    (Back.join 30
    (Back.join 25
    (Back.join 23
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 28
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 35
    (Back.join 33
    (Back.join 32
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 37
    (back (by unfold Three; decide +kernel))
    (Back.join 38
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))))
def tY144_55alh:Shape:= ⟨9312054722513675816,120762817011677491200,184507757517788467200⟩
theorem fY144_55alh:Front rootY144_55 vY144_55 tY144_55alh 90 15 27:=
  (front (by unfold Three; decide +kernel))
theorem gY144_55alh:Back rootY144_55 tY144_55alh 109 2 40:=
  (Back.join 21
    (Back.join 11
    (Back.join 6
    (Back.join 4
    (back (by unfold Three; decide +kernel))
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 9
    (Back.join 8
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))
    (Back.join 16
    (Back.join 14
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 19
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))
    (Back.join 31
    (Back.join 26
    (Back.join 24
    (Back.join 23
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 29
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 36
    (Back.join 34
    (Back.join 33
    (Back.join 32
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 35
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 38
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))))
def tY144_55ahl:Shape:= ⟨6446967820480750934,140207379072021504000,217935048236287795200⟩
theorem fY144_55ahl:Front rootY144_55 vY144_55 tY144_55ahl 90 28 40:=
  (front (by unfold Three; decide +kernel))
theorem gY144_55ahl:Back rootY144_55 tY144_55ahl 129 2 27:=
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
def tY144_55ahh:Shape:= ⟨2865873228782361600,155307297497627750400,241334151739237324800⟩
theorem fY144_55ahh:Front rootY144_55 vY144_55 tY144_55ahh 90 41 53:=
  (Front.join 47
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
theorem gY144_55ahh:Back rootY144_55 tY144_55ahh 143 2 14:=
  (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
def tY144_55blll:Shape:= ⟨11460900703220025600,71719084943562835200,102121418128871164800⟩
theorem fY144_55blll:Front rootY144_55 vY144_55 tY144_55blll 143 2 8:=
  (front (by unfold Three; decide +kernel))
theorem gY144_55blll:Back rootY144_55 tY144_55blll 53 2 50:=
  (Back.join 26
    (Back.join 14
    (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 20
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 38
    (Back.join 32
    (back (by unfold Three; decide +kernel))
    (Back.join 35
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 44
    (Back.join 41
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 47
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))))
def tY144_55bllh:Shape:= ⟨10744616949412290560,70304540074524569600,100380349843933982720⟩
theorem fY144_55bllh:Front rootY144_55 vY144_55 tY144_55bllh 143 9 14:=
  (front (by unfold Three; decide +kernel))
theorem gY144_55bllh:Back rootY144_55 tY144_55bllh 53 2 46:=
  (Back.join 24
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
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))
    (Back.join 35
    (Back.join 30
    (Back.join 27
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 41
    (Back.join 38
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 44
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))))
def tY144_55blh:Shape:= ⟨9312054722513675816,67468579140718741662,96898337905514791385⟩
theorem fY144_55blh:Front rootY144_55 vY144_55 tY144_55blh 143 15 27:=
  (front (by unfold Three; decide +kernel))
theorem gY144_55blh:Back rootY144_55 tY144_55blh 53 2 40:=
  (Back.join 21
    (Back.join 11
    (Back.join 6
    (Back.join 4
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 9
    (Back.join 8
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))
    (Back.join 16
    (Back.join 14
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 19
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))
    (Back.join 31
    (Back.join 26
    (back (by unfold Three; decide +kernel))
    (Back.join 29
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 36
    (Back.join 34
    (back (by unfold Three; decide +kernel))
    (Back.join 35
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 38
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))))
def tY144_55bhl:Shape:= ⟨6446967820480750934,61747795436809864534,90911343505990348800⟩
theorem fY144_55bhl:Front rootY144_55 vY144_55 tY144_55bhl 143 28 40:=
  (front (by unfold Three; decide +kernel))
theorem gY144_55bhl:Back rootY144_55 tY144_55bhl 53 2 27:=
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
def tY144_55bhhl:Shape:= ⟨2865873228782361600,58236393333016166400,90911343505990348800⟩
theorem fY144_55bhhl:Front rootY144_55 vY144_55 tY144_55bhhl 143 41 47:=
  (front (by unfold Three; decide +kernel))
theorem gY144_55bhhl:Back rootY144_55 tY144_55bhhl 53 2 14:=
  (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
def tY144_55bhhhl:Shape:= ⟨1433969331251712000,58236393333016166400,90911343505990348800⟩
theorem fY144_55bhhhl:Front rootY144_55 vY144_55 tY144_55bhhhl 143 48 50:=
  (front (by unfold Three; decide +kernel))
theorem gY144_55bhhhl:Back rootY144_55 tY144_55bhhhl 53 2 7:=
  (Back.join 4
    (back (by unfold Three; decide +kernel))
    (Back.join 6
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))
def tY144_55bhhhhlla:Shape:= ⟨979771007352268800,58236393333016166400,90911343505990348800⟩
theorem fY144_55bhhhhlla:Front rootY144_55 vY144_55 tY144_55bhhhhlla 117 51 51:=
  (front (by unfold Three; decide +kernel))
theorem gY144_55bhhhhlla:Back rootY144_55 tY144_55bhhhhlla 53 2 4:=
  (back (by unfold Three; decide +kernel))
def tY144_55bhhhhllb:Shape:= ⟨979771007352268800,29115122083632691200,45784501036016256000⟩
theorem fY144_55bhhhhllb:Front rootY144_55 vY144_55 tY144_55bhhhhllb 143 51 51:=
  (front (by unfold Three; decide +kernel))
theorem gY144_55bhhhhllb:Back rootY144_55 tY144_55bhhhhllb 26 2 4:=
  (back (by unfold Three; decide +kernel))
def tY144_55bhhhhlh:Shape:= ⟨979771007352268800,58236393333016166400,90911343505990348800⟩
theorem fY144_55bhhhhlh:Front rootY144_55 vY144_55 tY144_55bhhhhlh 143 52 52:=
  (front (by unfold Three; decide +kernel))
theorem gY144_55bhhhhlh:Back rootY144_55 tY144_55bhhhhlh 53 2 3:=
  (back (by unfold Three; decide +kernel))
def tY144_55bhhhhh:Shape:= ⟨979771007352268800,58236393333016166400,90911343505990348800⟩
theorem fY144_55bhhhhh:Front rootY144_55 vY144_55 tY144_55bhhhhh 143 53 53:=
  (front (by unfold Three; decide +kernel))
theorem gY144_55bhhhhh:Back rootY144_55 tY144_55bhhhhh 53 2 2:=
  (back (by unfold Three; decide +kernel))
theorem checkY144_55 (ha:Ray a):PairCheck rootY144_55 vY144_55 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY144_55 144 55 z ≤ dot vY144_55 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 144 at hb
  change x.j + y.j ≤ 55 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY144_55a :x.j ≤ 27
    · by_cases hY144_55al :x.j ≤ 14
      · exact pair fY144_55all gY144_55all hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY144_55alh gY144_55alh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY144_55ah :x.j ≤ 40
      · exact pair fY144_55ahl gY144_55ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY144_55ahh gY144_55ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY144_55b :x.j ≤ 27
    · by_cases hY144_55bl :x.j ≤ 14
      · by_cases hY144_55bll :x.j ≤ 8
        · exact pair fY144_55blll gY144_55blll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · exact pair fY144_55bllh gY144_55bllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY144_55blh gY144_55blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY144_55bh :x.j ≤ 40
      · exact pair fY144_55bhl gY144_55bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · by_cases hY144_55bhh :x.j ≤ 47
        · exact pair fY144_55bhhl gY144_55bhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · by_cases hY144_55bhhh :x.j ≤ 50
          · exact pair fY144_55bhhhl gY144_55bhhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
          · by_cases hY144_55bhhhh :x.j ≤ 52
            · by_cases hY144_55bhhhhl :x.j ≤ 51
              · by_cases hY144_55bhhhhll :x.b ≤ 117
                · exact pair fY144_55bhhhhlla gY144_55bhhhhlla hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
                · exact pair fY144_55bhhhhllb gY144_55bhhhhllb hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
              · exact pair fY144_55bhhhhlh gY144_55bhhhhlh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
            · exact pair fY144_55bhhhhh gY144_55bhhhhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY144_55:Packing rootY144_55 vY144_55:=
  ⟨checkY144_55 (Or.inl rfl),checkY144_55 (Or.inr (Or.inl rfl)),checkY144_55 (Or.inr (Or.inr rfl))⟩
def tY144_55:Pass86.Tag:=⟨rootY144_55,vY144_55,by decide,by decide,packY144_55⟩
end
end Koala6979.Solve12.Packs

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
namespace Koala6979.Solve12.Packs
noncomputable section
open K1_13 (Shape InBox)
open Proof07 (dot Packing PairCheck)
variable {a:Shape}
def vY131_60:Shape:= ⟨775410476692817203200,3874178316172730572800,90006076532234649600⟩
def rootY131_60:Shape:= ⟨131,60,18⟩
def tY131_60al:Shape:= ⟨12893472024686557867,125984746004455133867,182963543671774020267⟩
theorem fY131_60al:Front rootY131_60 vY131_60 tY131_60al 90 2 30:=
  (Front.join 16
    (Front.join 9
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY131_60al:Back rootY131_60 tY131_60al 107 2 54:=
  (Back.join 28
    (Back.join 15
    (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 12
    (Back.join 10
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 14
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))
    (Back.join 22
    (Back.join 19
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 25
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))
    (Back.join 41
    (Back.join 35
    (Back.join 32
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 38
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 48
    (Back.join 45
    (Back.join 43
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 47
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 51
    (Back.join 50
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 53
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))))
def tY131_60ah:Shape:= ⟨6446967820480750934,141285944673850521600,219606412772212761600⟩
theorem fY131_60ah:Front rootY131_60 vY131_60 tY131_60ah 90 31 58:=
  (Front.join 44
    (Front.join 37
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 51
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY131_60ah:Back rootY131_60 tY131_60ah 130 2 29:=
  (Back.join 15
    (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 12
    (Back.join 10
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 14
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))
    (Back.join 22
    (Back.join 19
    (Back.join 17
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 26
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))
def tY131_60b:Shape:= ⟨12893472024686557867,78665341832096494934,111802695877152486400⟩
theorem fY131_60b:Front rootY131_60 vY131_60 tY131_60b 130 2 58:=
  (Front.join 30
    (Front.join 16
    (Front.join 9
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
    (Front.join 44
    (Front.join 37
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 51
    (Front.join 48
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 55
    (Front.join 53
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel))))))
theorem gY131_60b:Back rootY131_60 tY131_60b 40 2 58:=
  (Back.join 30
    (Back.join 16
    (Back.join 9
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 23
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 44
    (Back.join 37
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 51
    (Back.join 48
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 55
    (Back.join 53
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 57
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))))
theorem checkY131_60 (ha:Ray a):PairCheck rootY131_60 vY131_60 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY131_60 131 60 z ≤ dot vY131_60 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 131 at hb
  change x.j + y.j ≤ 60 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY131_60a :x.j ≤ 30
    · exact pair fY131_60al gY131_60al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY131_60ah gY131_60ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fY131_60b gY131_60b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY131_60:Packing rootY131_60 vY131_60:=
  ⟨checkY131_60 (Or.inl rfl),checkY131_60 (Or.inr (Or.inl rfl)),checkY131_60 (Or.inr (Or.inr rfl))⟩
def tY131_60:Pass86.Tag:=⟨rootY131_60,vY131_60,by decide,by decide,packY131_60⟩
end
end Koala6979.Solve12.Packs

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
namespace Koala6979.Solve12.Packs
noncomputable section
open K1_13 (Shape InBox)
open Proof07 (dot Packing PairCheck)
variable {a:Shape}
def vY138_57:Shape:= ⟨695901692145312460800,3829442829284248012800,93958046081821900800⟩
def rootY138_57:Shape:= ⟨138,57,17⟩
def tY138_57al:Shape:= ⟨12177185803092841412,125518141447790808848,182836392981863500800⟩
theorem fY138_57al:Front rootY138_57 vY138_57 tY138_57al 90 2 28:=
  (Front.join 15
    (Front.join 8
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY138_57al:Back rootY138_57 tY138_57al 108 2 52:=
  (Back.join 27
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
    (back (by unfold Three; decide +kernel)))
    (Back.join 24
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))
    (Back.join 40
    (Back.join 34
    (Back.join 31
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 37
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 46
    (Back.join 43
    (back (by unfold Three; decide +kernel))
    (Back.join 45
    (Back.join 44
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))
    (Back.join 49
    (Back.join 48
    (Back.join 47
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 51
    (Back.join 50
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))))))
def tY138_57ah:Shape:= ⟨6446967820480750934,148835903886653644800,231305964523687526400⟩
theorem fY138_57ah:Front rootY138_57 vY138_57 tY138_57ah 90 29 55:=
  (Front.join 42
    (Front.join 35
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 49
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY138_57ah:Back rootY138_57 tY138_57ah 137 2 28:=
  (Back.join 15
    (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 12
    (Back.join 10
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 14
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))
    (Back.join 22
    (Back.join 19
    (Back.join 17
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 25
    (back (by unfold Three; decide +kernel))
    (Back.join 27
    (Back.join 26
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))))
def tY138_57b:Shape:= ⟨12177185803092841412,74395606915167292236,105763277025504623436⟩
theorem fY138_57b:Front rootY138_57 vY138_57 tY138_57b 137 2 55:=
  (Front.join 28
    (Front.join 15
    (Front.join 8
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
    (Front.join 42
    (Front.join 35
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 49
    (Front.join 46
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 52
    (Front.join 51
    (Front.join 50
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel))))))
theorem gY138_57b:Back rootY138_57 tY138_57b 47 2 55:=
  (Back.join 28
    (Back.join 15
    (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 12
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 22
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 42
    (Back.join 35
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 49
    (Back.join 46
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 52
    (Back.join 51
    (Back.join 50
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 54
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))))
theorem checkY138_57 (ha:Ray a):PairCheck rootY138_57 vY138_57 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY138_57 138 57 z ≤ dot vY138_57 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 138 at hb
  change x.j + y.j ≤ 57 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY138_57a :x.j ≤ 28
    · exact pair fY138_57al gY138_57al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY138_57ah gY138_57ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fY138_57b gY138_57b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY138_57:Packing rootY138_57 vY138_57:=
  ⟨checkY138_57 (Or.inl rfl),checkY138_57 (Or.inr (Or.inl rfl)),checkY138_57 (Or.inr (Or.inr rfl))⟩
def tY138_57:Pass86.Tag:=⟨rootY138_57,vY138_57,by decide,by decide,packY138_57⟩
end
end Koala6979.Solve12.Packs

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
namespace Koala6979.Solve12.Packs
noncomputable section
open K1_13 (Shape InBox)
open Proof07 (dot Packing PairCheck)
variable {a:Shape}
def vY140_59:Shape:= ⟨748578217221759283200,4046529689531420313600,70221518602070169600⟩
def rootY140_59:Shape:= ⟨140,59,18⟩
def tY140_59al:Shape:= ⟨12177185803092841412,127423096470207319342,186179122053713433600⟩
theorem fY140_59al:Front rootY140_59 vY140_59 tY140_59al 90 2 29:=
  (Front.join 15
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
theorem gY140_59al:Back rootY140_59 tY140_59al 110 2 53:=
  (Back.join 27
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
    (back (by unfold Three; decide +kernel)))
    (Back.join 24
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))
    (Back.join 40
    (Back.join 34
    (Back.join 31
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 37
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 47
    (Back.join 44
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 50
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))))
def tY140_59ah:Shape:= ⟨6446967820480750934,150993035090311680000,234648693595537459200⟩
theorem fY140_59ah:Front rootY140_59 vY140_59 tY140_59ah 90 30 57:=
  (Front.join 43
    (Front.join 36
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 50
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY140_59ah:Back rootY140_59 tY140_59ah 139 2 29:=
  (Back.join 15
    (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 12
    (Back.join 10
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 14
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))
    (Back.join 22
    (Back.join 19
    (Back.join 17
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 26
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))
def tY140_59bl:Shape:= ⟨12893472024686557867,78665341832096494934,111802695877152486400⟩
theorem fY140_59bl:Front rootY140_59 vY140_59 tY140_59bl 139 2 29:=
  (Front.join 15
    (Front.join 8
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY140_59bl:Back rootY140_59 tY140_59bl 49 2 57:=
  (Back.join 29
    (Back.join 15
    (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 12
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 22
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 43
    (Back.join 36
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 50
    (back (by unfold Three; decide +kernel))
    (Back.join 54
    (Back.join 52
    (back (by unfold Three; decide +kernel))
    (Back.join 53
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (back (by unfold Three; decide +kernel))))))
def tY140_59bh:Shape:= ⟨6446967820480750934,57947068500502971734,84225885362290483200⟩
theorem fY140_59bh:Front rootY140_59 vY140_59 tY140_59bh 139 30 57:=
  (Front.join 43
    (front (by unfold Three; decide +kernel))
    (Front.join 50
    (front (by unfold Three; decide +kernel))
    (Front.join 54
    (Front.join 52
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))))
theorem gY140_59bh:Back rootY140_59 tY140_59bh 49 2 29:=
  (Back.join 15
    (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 12
    (Back.join 10
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 14
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))
    (Back.join 22
    (Back.join 19
    (Back.join 17
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 21
    (Back.join 20
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))
    (Back.join 26
    (Back.join 24
    (Back.join 23
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))))
theorem checkY140_59 (ha:Ray a):PairCheck rootY140_59 vY140_59 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY140_59 140 59 z ≤ dot vY140_59 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 140 at hb
  change x.j + y.j ≤ 59 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY140_59a :x.j ≤ 29
    · exact pair fY140_59al gY140_59al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY140_59ah gY140_59ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY140_59b :x.j ≤ 29
    · exact pair fY140_59bl gY140_59bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY140_59bh gY140_59bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY140_59:Packing rootY140_59 vY140_59:=
  ⟨checkY140_59 (Or.inl rfl),checkY140_59 (Or.inr (Or.inl rfl)),checkY140_59 (Or.inr (Or.inr rfl))⟩
def tY140_59:Pass86.Tag:=⟨rootY140_59,vY140_59,by decide,by decide,packY140_59⟩
end
end Koala6979.Solve12.Packs

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
namespace Koala6979.Solve12.Packs
noncomputable section
open K1_13 (Shape InBox)
open Proof07 (dot Packing PairCheck)
variable {a:Shape}
def vY142_58:Shape:= ⟨722190554768511590400,4027053873432412569600,49300771742359142400⟩
def rootY142_58:Shape:= ⟨142,58,18⟩
def tY142_58al:Shape:= ⟨12177185803092841412,128375573981415574589,187850486589638400000⟩
theorem fY142_58al:Front rootY142_58 vY142_58 tY142_58al 90 2 29:=
  (Front.join 15
    (Front.join 8
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY142_58al:Back rootY142_58 tY142_58al 111 2 53:=
  (Back.join 27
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
    (back (by unfold Three; decide +kernel)))
    (Back.join 24
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))
    (Back.join 40
    (Back.join 34
    (Back.join 31
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 37
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 47
    (Back.join 44
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 50
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))))
def tY142_58ah:Shape:= ⟨6446967820480750934,153150166293969715200,237991422667387392000⟩
theorem fY142_58ah:Front rootY142_58 vY142_58 tY142_58ah 90 30 56:=
  (Front.join 43
    (Front.join 36
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 50
    (front (by unfold Three; decide +kernel))
    (Front.join 53
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))))
theorem gY142_58ah:Back rootY142_58 tY142_58ah 141 2 28:=
  (Back.join 15
    (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 12
    (Back.join 10
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 14
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))
    (Back.join 22
    (Back.join 19
    (Back.join 17
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 25
    (back (by unfold Three; decide +kernel))
    (Back.join 27
    (Back.join 26
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))))
def tY142_58blll:Shape:= ⟨11460900703220025600,70125259891088832000,99723819503891059200⟩
theorem fY142_58blll:Front rootY142_58 vY142_58 tY142_58blll 141 2 8:=
  (front (by unfold Three; decide +kernel))
theorem gY142_58blll:Back rootY142_58 tY142_58blll 51 2 49:=
  (Back.join 25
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
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))
    (Back.join 37
    (Back.join 31
    (Back.join 28
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 34
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 43
    (Back.join 40
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 46
    (Back.join 45
    (Back.join 44
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 48
    (Back.join 47
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))))))
def tY142_58bllh:Shape:= ⟨11460900703220025600,70125259891088832000,99723819503891059200⟩
theorem fY142_58bllh:Front rootY142_58 vY142_58 tY142_58bllh 141 9 15:=
  (front (by unfold Three; decide +kernel))
theorem gY142_58bllh:Back rootY142_58 tY142_58bllh 51 2 49:=
  (Back.join 25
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
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))
    (Back.join 37
    (Back.join 31
    (Back.join 28
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 34
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 43
    (Back.join 40
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 46
    (Back.join 45
    (Back.join 44
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 48
    (Back.join 47
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))))))
def tY142_58blh:Shape:= ⟨10028334830112153600,66984020276937237943,95774138503363408458⟩
theorem fY142_58blh:Front rootY142_58 vY142_58 tY142_58blh 141 16 29:=
  (front (by unfold Three; decide +kernel))
theorem gY142_58blh:Back rootY142_58 tY142_58blh 51 2 42:=
  (Back.join 22
    (Back.join 12
    (Back.join 7
    (Back.join 4
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 10
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 17
    (back (by unfold Three; decide +kernel))
    (Back.join 20
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))
    (Back.join 32
    (Back.join 27
    (Back.join 25
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 37
    (Back.join 35
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 40
    (Back.join 39
    (Back.join 38
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 41
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))))
def tY142_58bhl:Shape:= ⟨6446967820480750934,59847431968656418134,87568614434140416000⟩
theorem fY142_58bhl:Front rootY142_58 vY142_58 tY142_58bhl 141 30 43:=
  (front (by unfold Three; decide +kernel))
theorem gY142_58bhl:Back rootY142_58 tY142_58bhl 51 2 28:=
  (Back.join 15
    (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 12
    (Back.join 10
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 14
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))
    (Back.join 22
    (Back.join 19
    (Back.join 17
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 21
    (Back.join 20
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))
    (Back.join 25
    (Back.join 24
    (Back.join 23
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 27
    (Back.join 26
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))))
def tY142_58bhhl:Shape:= ⟨2865873228782361600,56079262129358131200,87568614434140416000⟩
theorem fY142_58bhhl:Front rootY142_58 vY142_58 tY142_58bhhl 141 44 50:=
  (front (by unfold Three; decide +kernel))
theorem gY142_58bhhl:Back rootY142_58 tY142_58bhhl 51 2 14:=
  (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
def tY142_58bhhhl:Shape:= ⟨1433969331251712000,56079262129358131200,87568614434140416000⟩
theorem fY142_58bhhhl:Front rootY142_58 vY142_58 tY142_58bhhhl 141 51 53:=
  (front (by unfold Three; decide +kernel))
theorem gY142_58bhhhl:Back rootY142_58 tY142_58bhhhl 51 2 7:=
  (Back.join 4
    (back (by unfold Three; decide +kernel))
    (Back.join 6
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))
def tY142_58bhhhhlla:Shape:= ⟨979771007352268800,56079262129358131200,87568614434140416000⟩
theorem fY142_58bhhhhlla:Front rootY142_58 vY142_58 tY142_58bhhhhlla 116 54 54:=
  (front (by unfold Three; decide +kernel))
theorem gY142_58bhhhhlla:Back rootY142_58 tY142_58bhhhhlla 51 2 4:=
  (back (by unfold Three; decide +kernel))
def tY142_58bhhhhllb:Shape:= ⟨979771007352268800,28036556481803673600,44113136500091289600⟩
theorem fY142_58bhhhhllb:Front rootY142_58 vY142_58 tY142_58bhhhhllb 141 54 54:=
  (front (by unfold Three; decide +kernel))
theorem gY142_58bhhhhllb:Back rootY142_58 tY142_58bhhhhllb 25 2 4:=
  (back (by unfold Three; decide +kernel))
def tY142_58bhhhhlh:Shape:= ⟨979771007352268800,56079262129358131200,87568614434140416000⟩
theorem fY142_58bhhhhlh:Front rootY142_58 vY142_58 tY142_58bhhhhlh 141 55 55:=
  (front (by unfold Three; decide +kernel))
theorem gY142_58bhhhhlh:Back rootY142_58 tY142_58bhhhhlh 51 2 3:=
  (back (by unfold Three; decide +kernel))
def tY142_58bhhhhh:Shape:= ⟨979771007352268800,56079262129358131200,87568614434140416000⟩
theorem fY142_58bhhhhh:Front rootY142_58 vY142_58 tY142_58bhhhhh 141 56 56:=
  (front (by unfold Three; decide +kernel))
theorem gY142_58bhhhhh:Back rootY142_58 tY142_58bhhhhh 51 2 2:=
  (back (by unfold Three; decide +kernel))
theorem checkY142_58 (ha:Ray a):PairCheck rootY142_58 vY142_58 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY142_58 142 58 z ≤ dot vY142_58 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 142 at hb
  change x.j + y.j ≤ 58 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY142_58a :x.j ≤ 29
    · exact pair fY142_58al gY142_58al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY142_58ah gY142_58ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY142_58b :x.j ≤ 29
    · by_cases hY142_58bl :x.j ≤ 15
      · by_cases hY142_58bll :x.j ≤ 8
        · exact pair fY142_58blll gY142_58blll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · exact pair fY142_58bllh gY142_58bllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY142_58blh gY142_58blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY142_58bh :x.j ≤ 43
      · exact pair fY142_58bhl gY142_58bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · by_cases hY142_58bhh :x.j ≤ 50
        · exact pair fY142_58bhhl gY142_58bhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · by_cases hY142_58bhhh :x.j ≤ 53
          · exact pair fY142_58bhhhl gY142_58bhhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
          · by_cases hY142_58bhhhh :x.j ≤ 55
            · by_cases hY142_58bhhhhl :x.j ≤ 54
              · by_cases hY142_58bhhhhll :x.b ≤ 116
                · exact pair fY142_58bhhhhlla gY142_58bhhhhlla hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
                · exact pair fY142_58bhhhhllb gY142_58bhhhhllb hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
              · exact pair fY142_58bhhhhlh gY142_58bhhhhlh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
            · exact pair fY142_58bhhhhh gY142_58bhhhhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY142_58:Packing rootY142_58 vY142_58:=
  ⟨checkY142_58 (Or.inl rfl),checkY142_58 (Or.inr (Or.inl rfl)),checkY142_58 (Or.inr (Or.inr rfl))⟩
def tY142_58:Pass86.Tag:=⟨rootY142_58,vY142_58,by decide,by decide,packY142_58⟩
end
end Koala6979.Solve12.Packs

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
namespace Koala6979.Solve12.Packs
noncomputable section
open K1_13 (Shape InBox)
open Proof07 (dot Packing PairCheck)
variable {a:Shape}
def vY131_58:Shape:= ⟨722190554768511590400,3739234870044644198400,46040399032082227200⟩
def rootY131_58:Shape:= ⟨131,58,18⟩
def tY131_58al:Shape:= ⟨12177185803092841412,123613186425374298353,179789827453798719248⟩
theorem fY131_58al:Front rootY131_58 vY131_58 tY131_58al 90 2 29:=
  (Front.join 15
    (Front.join 8
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY131_58al:Back rootY131_58 tY131_58al 106 2 53:=
  (Back.join 27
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
    (back (by unfold Three; decide +kernel)))
    (Back.join 24
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))
    (Back.join 40
    (Back.join 34
    (Back.join 31
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 37
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 47
    (Back.join 44
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 50
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))))
def tY131_58ah:Shape:= ⟨6446967820480750934,141285944673850521600,219606412772212761600⟩
theorem fY131_58ah:Front rootY131_58 vY131_58 tY131_58ah 90 30 56:=
  (Front.join 43
    (Front.join 36
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 50
    (front (by unfold Three; decide +kernel))
    (Front.join 53
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))))
theorem gY131_58ah:Back rootY131_58 tY131_58ah 130 2 28:=
  (Back.join 15
    (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 12
    (Back.join 10
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 14
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))
    (Back.join 22
    (Back.join 19
    (Back.join 17
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 25
    (back (by unfold Three; decide +kernel))
    (Back.join 27
    (Back.join 26
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))))
def tY131_58bll:Shape:= ⟨12177185803092841412,74395606915167292236,105763277025504623436⟩
theorem fY131_58bll:Front rootY131_58 vY131_58 tY131_58bll 130 2 15:=
  (Front.join 8
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
theorem gY131_58bll:Back rootY131_58 tY131_58bll 40 2 52:=
  (Back.join 27
    (Back.join 14
    (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 21
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 40
    (Back.join 34
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 46
    (back (by unfold Three; decide +kernel))
    (Back.join 49
    (back (by unfold Three; decide +kernel))
    (Back.join 51
    (Back.join 50
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))))))
def tY131_58blh:Shape:= ⟨10028334830112153600,61582204858213346743,87644755305081940115⟩
theorem fY131_58blh:Front rootY131_58 vY131_58 tY131_58blh 130 16 29:=
  (front (by unfold Three; decide +kernel))
theorem gY131_58blh:Back rootY131_58 tY131_58blh 40 2 42:=
  (Back.join 22
    (Back.join 12
    (Back.join 7
    (Back.join 4
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 10
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 17
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 32
    (Back.join 27
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 37
    (back (by unfold Three; decide +kernel))
    (Back.join 40
    (back (by unfold Three; decide +kernel))
    (Back.join 41
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))))
def tY131_58bh:Shape:= ⟨6446967820480750934,49395432893812462934,71311516616982869334⟩
theorem fY131_58bh:Front rootY131_58 vY131_58 tY131_58bh 130 30 56:=
  (Front.join 43
    (front (by unfold Three; decide +kernel))
    (Front.join 50
    (front (by unfold Three; decide +kernel))
    (Front.join 53
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))))
theorem gY131_58bh:Back rootY131_58 tY131_58bh 40 2 28:=
  (Back.join 15
    (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 12
    (Back.join 10
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 14
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))
    (Back.join 22
    (Back.join 19
    (Back.join 17
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 25
    (Back.join 24
    (Back.join 23
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 27
    (Back.join 26
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))))
theorem checkY131_58 (ha:Ray a):PairCheck rootY131_58 vY131_58 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY131_58 131 58 z ≤ dot vY131_58 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 131 at hb
  change x.j + y.j ≤ 58 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY131_58a :x.j ≤ 29
    · exact pair fY131_58al gY131_58al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY131_58ah gY131_58ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY131_58b :x.j ≤ 29
    · by_cases hY131_58bl :x.j ≤ 15
      · exact pair fY131_58bll gY131_58bll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY131_58blh gY131_58blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY131_58bh gY131_58bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY131_58:Packing rootY131_58 vY131_58:=
  ⟨checkY131_58 (Or.inl rfl),checkY131_58 (Or.inr (Or.inl rfl)),checkY131_58 (Or.inr (Or.inr rfl))⟩
def tY131_58:Pass86.Tag:=⟨rootY131_58,vY131_58,by decide,by decide,packY131_58⟩
end
end Koala6979.Solve12.Packs

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
namespace Koala6979.Solve12.Packs
noncomputable section
open K1_13 (Shape InBox)
open Proof07 (dot Packing PairCheck)
variable {a:Shape}
def vY138_56:Shape:= ⟨670502023064976384000,3759908670054251827200,69826321745662924800⟩
def rootY138_56:Shape:= ⟨138,56,17⟩
def tY138_56al:Shape:= ⟨12177185803092841412,125518141447790808848,182836392981863500800⟩
theorem fY138_56al:Front rootY138_56 vY138_56 tY138_56al 90 2 28:=
  (Front.join 15
    (Front.join 8
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY138_56al:Back rootY138_56 tY138_56al 108 2 52:=
  (Back.join 27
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
    (back (by unfold Three; decide +kernel)))
    (Back.join 24
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))
    (Back.join 40
    (Back.join 34
    (Back.join 31
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 37
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 46
    (Back.join 43
    (back (by unfold Three; decide +kernel))
    (Back.join 45
    (Back.join 44
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))
    (Back.join 49
    (Back.join 48
    (Back.join 47
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 51
    (Back.join 50
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))))))
def tY138_56ah:Shape:= ⟨6446967820480750934,148835903886653644800,231305964523687526400⟩
theorem fY138_56ah:Front rootY138_56 vY138_56 tY138_56ah 90 29 54:=
  (Front.join 41
    (Front.join 35
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 48
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY138_56ah:Back rootY138_56 tY138_56ah 137 2 27:=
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
def tY138_56bl:Shape:= ⟨12177185803092841412,74395606915167292236,105763277025504623436⟩
theorem fY138_56bl:Front rootY138_56 vY138_56 tY138_56bl 137 2 28:=
  (Front.join 15
    (Front.join 8
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY138_56bl:Back rootY138_56 tY138_56bl 47 2 54:=
  (Back.join 28
    (Back.join 15
    (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 12
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 22
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 41
    (Back.join 35
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 48
    (Back.join 45
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 51
    (Back.join 50
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))))
def tY138_56bh:Shape:= ⟨6446967820480750934,56046705032349525334,81339653983039368534⟩
theorem fY138_56bh:Front rootY138_56 vY138_56 tY138_56bh 137 29 54:=
  (Front.join 41
    (front (by unfold Three; decide +kernel))
    (Front.join 48
    (front (by unfold Three; decide +kernel))
    (Front.join 51
    (Front.join 50
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))))
theorem gY138_56bh:Back rootY138_56 tY138_56bh 47 2 27:=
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
theorem checkY138_56 (ha:Ray a):PairCheck rootY138_56 vY138_56 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY138_56 138 56 z ≤ dot vY138_56 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 138 at hb
  change x.j + y.j ≤ 56 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY138_56a :x.j ≤ 28
    · exact pair fY138_56al gY138_56al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY138_56ah gY138_56ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY138_56b :x.j ≤ 28
    · exact pair fY138_56bl gY138_56bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY138_56bh gY138_56bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY138_56:Packing rootY138_56 vY138_56:=
  ⟨checkY138_56 (Or.inl rfl),checkY138_56 (Or.inr (Or.inl rfl)),checkY138_56 (Or.inr (Or.inr rfl))⟩
def tY138_56:Pass86.Tag:=⟨rootY138_56,vY138_56,by decide,by decide,packY138_56⟩
end
end Koala6979.Solve12.Packs
