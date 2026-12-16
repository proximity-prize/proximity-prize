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
def vY155_59:Shape:= ⟨748578217221759283200,4445679103963712409600,76149471448178841600⟩
def rootY155_59:Shape:= ⟨155,59,18⟩
def tY155_59al:Shape:= ⟨12177185803092841412,135042916559873361318,199550038341113164800⟩
theorem fY155_59al:Front rootY155_59 vY155_59 tY155_59al 90 2 29:=
  (Front.join 15
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
theorem gY155_59al:Back rootY155_59 tY155_59al 118 2 53:=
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
def tY155_59ah:Shape:= ⟨6446967820480750934,167171519117746944000,259719161634411955200⟩
theorem fY155_59ah:Front rootY155_59 vY155_59 tY155_59ah 90 30 57:=
  (Front.join 43
    (front (by unfold Three; decide +kernel))
    (Front.join 50
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY155_59ah:Back rootY155_59 tY155_59ah 154 2 29:=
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
def tY155_59bl:Shape:= ⟨12893472024686557867,85022043121459165867,121362142646938001067⟩
theorem fY155_59bl:Front rootY155_59 vY155_59 tY155_59bl 154 2 29:=
  (Front.join 15
    (Front.join 8
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY155_59bl:Back rootY155_59 tY155_59bl 64 2 57:=
  (Back.join 29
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
    (Back.join 26
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))
    (Back.join 43
    (Back.join 36
    (Back.join 33
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 40
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 50
    (Back.join 47
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 54
    (Back.join 52
    (back (by unfold Three; decide +kernel))
    (Back.join 53
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (back (by unfold Three; decide +kernel))))))
def tY155_59bh:Shape:= ⟨6446967820480750934,72199794511653819734,109296353401164979200⟩
theorem fY155_59bh:Front rootY155_59 vY155_59 tY155_59bh 154 30 57:=
  (Front.join 43
    (front (by unfold Three; decide +kernel))
    (Front.join 50
    (front (by unfold Three; decide +kernel))
    (Front.join 54
    (Front.join 52
    (front (by unfold Three; decide +kernel))
    (Front.join 53
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
    (front (by unfold Three; decide +kernel)))))
theorem gY155_59bh:Back rootY155_59 tY155_59bh 64 2 29:=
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
theorem checkY155_59 (ha:Ray a):PairCheck rootY155_59 vY155_59 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY155_59 155 59 z ≤ dot vY155_59 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 155 at hb
  change x.j + y.j ≤ 59 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY155_59a :x.j ≤ 29
    · exact pair fY155_59al gY155_59al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY155_59ah gY155_59ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY155_59b :x.j ≤ 29
    · exact pair fY155_59bl gY155_59bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY155_59bh gY155_59bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY155_59:Packing rootY155_59 vY155_59:=
  ⟨checkY155_59 (Or.inl rfl),checkY155_59 (Or.inr (Or.inl rfl)),checkY155_59 (Or.inr (Or.inr rfl))⟩
def tY155_59:Pass86.Tag:=⟨rootY155_59,vY155_59,by decide,by decide,packY155_59⟩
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
def vY152_52:Shape:= ⟨573201118408555008000,3785275463469414451200,52857541971752140800⟩
def rootY152_52:Shape:= ⟨152,52,16⟩
def tY152_52all:Shape:= ⟨9312054722513675816,106487574724813540431,159437289478913971200⟩
theorem fY152_52all:Front rootY152_52 vY152_52 tY152_52all 90 2 14:=
  (front (by unfold Three; decide +kernel))
theorem gY152_52all:Back rootY152_52 tY152_52all 94 2 39:=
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
def tY152_52alh:Shape:= ⟨8595777129542272000,122178698451656089600,189521851125563366400⟩
theorem fY152_52alh:Front rootY152_52 vY152_52 tY152_52alh 90 15 26:=
  (front (by unfold Three; decide +kernel))
theorem gY152_52alh:Back rootY152_52 tY152_52alh 112 2 37:=
  (Back.join 19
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
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 17
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))
    (Back.join 28
    (Back.join 24
    (Back.join 22
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 26
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 33
    (Back.join 31
    (Back.join 30
    (Back.join 29
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 32
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 35
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))))
def tY152_52ah:Shape:= ⟨5730710763630451200,160700125506772838400,249690974418862156800⟩
theorem fY152_52ah:Front rootY152_52 vY152_52 tY152_52ah 90 27 50:=
  (Front.join 38
    (front (by unfold Three; decide +kernel))
    (Front.join 44
    (front (by unfold Three; decide +kernel))
    (Front.join 47
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))))
theorem gY152_52ah:Back rootY152_52 tY152_52ah 148 2 25:=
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
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 19
    (Back.join 16
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 22
    (back (by unfold Three; decide +kernel))
    (Back.join 24
    (Back.join 23
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))))
def tY152_52bllllll:Shape:= ⟨10744616949412290560,77921605231632773120,111841076145254051840⟩
theorem fY152_52bllllll:Front rootY152_52 vY152_52 tY152_52bllllll 151 2 2:=
  (front (by unfold Three; decide +kernel))
theorem gY152_52bllllll:Back rootY152_52 tY152_52bllllll 61 2 47:=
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
    (Back.join 36
    (Back.join 30
    (Back.join 27
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 33
    (back (by unfold Three; decide +kernel))
    (Back.join 35
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))
    (Back.join 42
    (Back.join 39
    (Back.join 38
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 41
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 45
    (Back.join 44
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))))
def tY152_52blllllh:Shape:= ⟨11460900703220025600,79337613658592390400,113582144231719651200⟩
theorem fY152_52blllllh:Front rootY152_52 vY152_52 tY152_52blllllh 151 3 3:=
  (front (by unfold Three; decide +kernel))
theorem gY152_52blllllh:Back rootY152_52 tY152_52blllllh 61 2 48:=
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
    (Back.join 47
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))))
def tY152_52bllllh:Shape:= ⟨11460900703220025600,79337613658592390400,113582144231719651200⟩
theorem fY152_52bllllh:Front rootY152_52 vY152_52 tY152_52bllllh 151 4 5:=
  (front (by unfold Three; decide +kernel))
theorem gY152_52bllllh:Back rootY152_52 tY152_52bllllh 61 2 48:=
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
    (Back.join 47
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))))
def tY152_52blllh:Shape:= ⟨10744616949412290560,77921605231632773120,111841076145254051840⟩
theorem fY152_52blllh:Front rootY152_52 vY152_52 tY152_52blllh 151 6 8:=
  (front (by unfold Three; decide +kernel))
theorem gY152_52blllh:Back rootY152_52 tY152_52blllh 61 2 46:=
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
def tY152_52bllh:Shape:= ⟨10028334830112153600,76503260926291989943,110100046663544327315⟩
theorem fY152_52bllh:Front rootY152_52 vY152_52 tY152_52bllh 151 9 14:=
  (front (by unfold Three; decide +kernel))
theorem gY152_52bllh:Back rootY152_52 tY152_52bllh 61 2 43:=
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
    (Back.join 33
    (Back.join 28
    (Back.join 25
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 31
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 38
    (Back.join 36
    (Back.join 35
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 41
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))))
def tY152_52blh:Shape:= ⟨8595777129542272000,73657228802085760000,106618142119148377600⟩
theorem fY152_52blh:Front rootY152_52 vY152_52 tY152_52blh 151 15 26:=
  (front (by unfold Three; decide +kernel))
theorem gY152_52blh:Back rootY152_52 tY152_52blh 61 2 37:=
  (Back.join 19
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
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 17
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))
    (Back.join 28
    (Back.join 24
    (Back.join 22
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 26
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 33
    (Back.join 31
    (Back.join 30
    (Back.join 29
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 32
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 35
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))))
def tY152_52bhl:Shape:= ⟨5730710763630451200,67895088202238323200,104282259793390080000⟩
theorem fY152_52bhl:Front rootY152_52 vY152_52 tY152_52bhl 151 27 38:=
  (front (by unfold Three; decide +kernel))
theorem gY152_52bhl:Back rootY152_52 tY152_52bhl 61 2 25:=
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
    (back (by unfold Three; decide +kernel))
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
def tY152_52bhhl:Shape:= ⟨2865873228782361600,66864918147648307200,104282259793390080000⟩
theorem fY152_52bhhl:Front rootY152_52 vY152_52 tY152_52bhhl 151 39 44:=
  (front (by unfold Three; decide +kernel))
theorem gY152_52bhhl:Back rootY152_52 tY152_52bhhl 61 2 13:=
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
    (Back.join 12
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))))
def tY152_52bhhhl:Shape:= ⟨1433969331251712000,66864918147648307200,104282259793390080000⟩
theorem fY152_52bhhhl:Front rootY152_52 vY152_52 tY152_52bhhhl 151 45 47:=
  (front (by unfold Three; decide +kernel))
theorem gY152_52bhhhl:Back rootY152_52 tY152_52bhhhl 61 2 7:=
  (Back.join 4
    (back (by unfold Three; decide +kernel))
    (Back.join 6
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))
def tY152_52bhhhhlla:Shape:= ⟨979771007352268800,66864918147648307200,104282259793390080000⟩
theorem fY152_52bhhhhlla:Front rootY152_52 vY152_52 tY152_52bhhhhlla 121 48 48:=
  (front (by unfold Three; decide +kernel))
theorem gY152_52bhhhhlla:Back rootY152_52 tY152_52bhhhhlla 61 2 4:=
  (back (by unfold Three; decide +kernel))
def tY152_52bhhhhllb:Shape:= ⟨979771007352268800,33429384490948761600,52469959179716121600⟩
theorem fY152_52bhhhhllb:Front rootY152_52 vY152_52 tY152_52bhhhhllb 151 48 48:=
  (front (by unfold Three; decide +kernel))
theorem gY152_52bhhhhllb:Back rootY152_52 tY152_52bhhhhllb 30 2 4:=
  (back (by unfold Three; decide +kernel))
def tY152_52bhhhhlh:Shape:= ⟨979771007352268800,66864918147648307200,104282259793390080000⟩
theorem fY152_52bhhhhlh:Front rootY152_52 vY152_52 tY152_52bhhhhlh 151 49 49:=
  (front (by unfold Three; decide +kernel))
theorem gY152_52bhhhhlh:Back rootY152_52 tY152_52bhhhhlh 61 2 3:=
  (back (by unfold Three; decide +kernel))
def tY152_52bhhhhh:Shape:= ⟨979771007352268800,66864918147648307200,104282259793390080000⟩
theorem fY152_52bhhhhh:Front rootY152_52 vY152_52 tY152_52bhhhhh 151 50 50:=
  (front (by unfold Three; decide +kernel))
theorem gY152_52bhhhhh:Back rootY152_52 tY152_52bhhhhh 61 2 2:=
  (back (by unfold Three; decide +kernel))
theorem checkY152_52 (ha:Ray a):PairCheck rootY152_52 vY152_52 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY152_52 152 52 z ≤ dot vY152_52 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 152 at hb
  change x.j + y.j ≤ 52 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY152_52a :x.j ≤ 26
    · by_cases hY152_52al :x.j ≤ 14
      · exact pair fY152_52all gY152_52all hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY152_52alh gY152_52alh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY152_52ah gY152_52ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY152_52b :x.j ≤ 26
    · by_cases hY152_52bl :x.j ≤ 14
      · by_cases hY152_52bll :x.j ≤ 8
        · by_cases hY152_52blll :x.j ≤ 5
          · by_cases hY152_52bllll :x.j ≤ 3
            · by_cases hY152_52blllll :x.j ≤ 2
              · exact pair fY152_52bllllll gY152_52bllllll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
              · exact pair fY152_52blllllh gY152_52blllllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
            · exact pair fY152_52bllllh gY152_52bllllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
          · exact pair fY152_52blllh gY152_52blllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · exact pair fY152_52bllh gY152_52bllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY152_52blh gY152_52blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY152_52bh :x.j ≤ 38
      · exact pair fY152_52bhl gY152_52bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · by_cases hY152_52bhh :x.j ≤ 44
        · exact pair fY152_52bhhl gY152_52bhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · by_cases hY152_52bhhh :x.j ≤ 47
          · exact pair fY152_52bhhhl gY152_52bhhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
          · by_cases hY152_52bhhhh :x.j ≤ 49
            · by_cases hY152_52bhhhhl :x.j ≤ 48
              · by_cases hY152_52bhhhhll :x.b ≤ 121
                · exact pair fY152_52bhhhhlla gY152_52bhhhhlla hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
                · exact pair fY152_52bhhhhllb gY152_52bhhhhllb hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
              · exact pair fY152_52bhhhhlh gY152_52bhhhhlh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
            · exact pair fY152_52bhhhhh gY152_52bhhhhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY152_52:Packing rootY152_52 vY152_52:=
  ⟨checkY152_52 (Or.inl rfl),checkY152_52 (Or.inr (Or.inl rfl)),checkY152_52 (Or.inr (Or.inr rfl))⟩
def tY152_52:Pass86.Tag:=⟨rootY152_52,vY152_52,by decide,by decide,packY152_52⟩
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
def vY152_59:Shape:= ⟨748578217221759283200,4365849221077253990400,74963880878957107200⟩
def rootY152_59:Shape:= ⟨152,59,18⟩
def tY152_59al:Shape:= ⟨12177185803092841412,133137961537456850824,196207309269263232000⟩
theorem fY152_59al:Front rootY152_59 vY152_59 tY152_59al 90 2 29:=
  (Front.join 15
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
theorem gY152_59al:Back rootY152_59 tY152_59al 116 2 53:=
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
def tY152_59ah:Shape:= ⟨6446967820480750934,163935822312259891200,254705068026637056000⟩
theorem fY152_59ah:Front rootY152_59 vY152_59 tY152_59ah 90 30 57:=
  (Front.join 43
    (front (by unfold Three; decide +kernel))
    (Front.join 50
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY152_59ah:Back rootY152_59 tY152_59ah 151 2 29:=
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
def tY152_59bl:Shape:= ⟨12893472024686557867,82164180129622237867,117064370482414557867⟩
theorem fY152_59bl:Front rootY152_59 vY152_59 tY152_59bl 151 2 29:=
  (Front.join 15
    (Front.join 8
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY152_59bl:Back rootY152_59 tY152_59bl 61 2 57:=
  (Back.join 29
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
    (Back.join 26
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))
    (Back.join 43
    (Back.join 36
    (Back.join 33
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 40
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 50
    (Back.join 47
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 54
    (Back.join 52
    (back (by unfold Three; decide +kernel))
    (Back.join 53
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (back (by unfold Three; decide +kernel))))))
def tY152_59bh:Shape:= ⟨6446967820480750934,69349249309423650134,104282259793390080000⟩
theorem fY152_59bh:Front rootY152_59 vY152_59 tY152_59bh 151 30 57:=
  (Front.join 43
    (front (by unfold Three; decide +kernel))
    (Front.join 50
    (front (by unfold Three; decide +kernel))
    (Front.join 54
    (Front.join 52
    (front (by unfold Three; decide +kernel))
    (Front.join 53
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
    (front (by unfold Three; decide +kernel)))))
theorem gY152_59bh:Back rootY152_59 tY152_59bh 61 2 29:=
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
theorem checkY152_59 (ha:Ray a):PairCheck rootY152_59 vY152_59 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY152_59 152 59 z ≤ dot vY152_59 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 152 at hb
  change x.j + y.j ≤ 59 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY152_59a :x.j ≤ 29
    · exact pair fY152_59al gY152_59al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY152_59ah gY152_59ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY152_59b :x.j ≤ 29
    · exact pair fY152_59bl gY152_59bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY152_59bh gY152_59bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY152_59:Packing rootY152_59 vY152_59:=
  ⟨checkY152_59 (Or.inl rfl),checkY152_59 (Or.inr (Or.inl rfl)),checkY152_59 (Or.inr (Or.inr rfl))⟩
def tY152_59:Pass86.Tag:=⟨rootY152_59,vY152_59,by decide,by decide,packY152_59⟩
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
def vY153_53:Shape:= ⟨596723600080359014400,3884729361460817356800,76149471448178841600⟩
def rootY153_53:Shape:= ⟨153,53,16⟩
def tY153_53al:Shape:= ⟨11460900703220025600,127905734216905804800,189521851125563366400⟩
theorem fY153_53al:Front rootY153_53 vY153_53 tY153_53al 90 2 26:=
  (Front.join 14
    (Front.join 8
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY153_53al:Back rootY153_53 tY153_53al 112 2 50:=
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
    (Back.join 17
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 23
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))
    (Back.join 38
    (Back.join 32
    (Back.join 29
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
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
def tY153_53ah:Shape:= ⟨5730710763630451200,162857256710430873600,253033703490712089600⟩
theorem fY153_53ah:Front rootY153_53 vY153_53 tY153_53ah 90 27 51:=
  (Front.join 39
    (Front.join 33
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 45
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY153_53ah:Back rootY153_53 tY153_53ah 150 2 26:=
  (Back.join 14
    (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 20
    (Back.join 17
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 23
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))
def tY153_53bl:Shape:= ⟨11460900703220025600,80289929747971084800,115014734994575712000⟩
theorem fY153_53bl:Front rootY153_53 vY153_53 tY153_53bl 152 2 26:=
  (Front.join 14
    (Front.join 8
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY153_53bl:Back rootY153_53 tY153_53bl 62 2 51:=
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
    (Back.join 17
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 23
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))
    (Back.join 39
    (Back.join 33
    (Back.join 30
    (Back.join 28
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 36
    (back (by unfold Three; decide +kernel))
    (Back.join 38
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))
    (Back.join 45
    (Back.join 42
    (Back.join 41
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 44
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 48
    (Back.join 47
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))))
def tY153_53bh:Shape:= ⟨5730710763630451200,68844660120514483200,105953624329315046400⟩
theorem fY153_53bh:Front rootY153_53 vY153_53 tY153_53bh 152 27 51:=
  (Front.join 39
    (front (by unfold Three; decide +kernel))
    (Front.join 45
    (front (by unfold Three; decide +kernel))
    (Front.join 48
    (Front.join 47
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))))
theorem gY153_53bh:Back rootY153_53 tY153_53bh 62 2 26:=
  (Back.join 14
    (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 20
    (Back.join 17
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 23
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))
theorem checkY153_53 (ha:Ray a):PairCheck rootY153_53 vY153_53 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY153_53 153 53 z ≤ dot vY153_53 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 153 at hb
  change x.j + y.j ≤ 53 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY153_53a :x.j ≤ 26
    · exact pair fY153_53al gY153_53al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY153_53ah gY153_53ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY153_53b :x.j ≤ 26
    · exact pair fY153_53bl gY153_53bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY153_53bh gY153_53bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY153_53:Packing rootY153_53 vY153_53:=
  ⟨checkY153_53 (Or.inl rfl),checkY153_53 (Or.inr (Or.inl rfl)),checkY153_53 (Or.inr (Or.inr rfl))⟩
def tY153_53:Pass86.Tag:=⟨rootY153_53,vY153_53,by decide,by decide,packY153_53⟩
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
def vY149_51:Shape:= ⟨549777436566799564800,3617682957419947776000,100379996599901184000⟩
def rootY149_51:Shape:= ⟨149,51,15⟩
def tY149_51al:Shape:= ⟨10744616949412290560,123623996174281994240,184507757517788467200⟩
theorem fY149_51al:Front rootY149_51 vY149_51 tY149_51al 90 2 25:=
  (Front.join 13
    (Front.join 7
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY149_51al:Back rootY149_51 tY149_51al 109 2 49:=
  (Back.join 25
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
    (Back.join 39
    (Back.join 38
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 42
    (Back.join 41
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))
    (Back.join 46
    (Back.join 45
    (Back.join 44
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 48
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))))
def tY149_51ah:Shape:= ⟨5730710763630451200,157464428701285785600,244676880811087257600⟩
theorem fY149_51ah:Front rootY149_51 vY149_51 tY149_51ah 90 26 49:=
  (Front.join 37
    (front (by unfold Three; decide +kernel))
    (Front.join 43
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY149_51ah:Back rootY149_51 tY149_51ah 145 2 25:=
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
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 19
    (Back.join 16
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 22
    (back (by unfold Three; decide +kernel))
    (Back.join 24
    (Back.join 23
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))))
def tY149_51b:Shape:= ⟨10744616949412290560,75065205797717196800,107543303782259025920⟩
theorem fY149_51b:Front rootY149_51 vY149_51 tY149_51b 148 2 49:=
  (Front.join 25
    (Front.join 13
    (Front.join 7
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
    (Front.join 37
    (Front.join 31
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 43
    (Front.join 40
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 46
    (Front.join 45
    (Front.join 44
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel))))))
theorem gY149_51b:Back rootY149_51 tY149_51b 58 2 49:=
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
    (Back.join 42
    (Back.join 41
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))
    (Back.join 46
    (Back.join 45
    (Back.join 44
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 48
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))))
theorem checkY149_51 (ha:Ray a):PairCheck rootY149_51 vY149_51 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY149_51 149 51 z ≤ dot vY149_51 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 149 at hb
  change x.j + y.j ≤ 51 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY149_51a :x.j ≤ 25
    · exact pair fY149_51al gY149_51al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY149_51ah gY149_51ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fY149_51b gY149_51b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY149_51:Packing rootY149_51 vY149_51:=
  ⟨checkY149_51 (Or.inl rfl),checkY149_51 (Or.inr (Or.inl rfl)),checkY149_51 (Or.inr (Or.inr rfl))⟩
def tY149_51:Pass86.Tag:=⟨rootY149_51,vY149_51,by decide,by decide,packY149_51⟩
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
def vY156_57:Shape:= ⟨695901692145312460800,4290638245890589440000,102849977568393216000⟩
def rootY156_57:Shape:= ⟨156,57,17⟩
def tY156_57al:Shape:= ⟨12177185803092841412,134090439048665106071,197878673805188198400⟩
theorem fY156_57al:Front rootY156_57 vY156_57 tY156_57al 90 2 28:=
  (Front.join 15
    (Front.join 8
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY156_57al:Back rootY156_57 tY156_57al 117 2 52:=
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
def tY156_57ah:Shape:= ⟨6446967820480750934,168250084719575961600,261390526170336921600⟩
theorem fY156_57ah:Front rootY156_57 vY156_57 tY156_57ah 90 29 55:=
  (Front.join 42
    (Front.join 35
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 49
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY156_57ah:Back rootY156_57 tY156_57ah 155 2 28:=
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
def tY156_57b:Shape:= ⟨12177185803092841412,84561608465835833224,121053607074200398306⟩
theorem fY156_57b:Front rootY156_57 vY156_57 tY156_57b 155 2 55:=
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
theorem gY156_57b:Back rootY156_57 tY156_57b 65 2 55:=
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
    (Back.join 25
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))
    (Back.join 42
    (Back.join 35
    (Back.join 32
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 39
    (Back.join 37
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 41
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))
    (Back.join 49
    (Back.join 46
    (Back.join 44
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 48
    (Back.join 47
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))
    (Back.join 52
    (Back.join 51
    (Back.join 50
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 54
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))))
theorem checkY156_57 (ha:Ray a):PairCheck rootY156_57 vY156_57 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY156_57 156 57 z ≤ dot vY156_57 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 156 at hb
  change x.j + y.j ≤ 57 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY156_57a :x.j ≤ 28
    · exact pair fY156_57al gY156_57al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY156_57ah gY156_57ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fY156_57b gY156_57b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY156_57:Packing rootY156_57 vY156_57:=
  ⟨checkY156_57 (Or.inl rfl),checkY156_57 (Or.inr (Or.inl rfl)),checkY156_57 (Or.inr (Or.inr rfl))⟩
def tY156_57:Pass86.Tag:=⟨rootY156_57,vY156_57,by decide,by decide,packY156_57⟩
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
def vY151_51:Shape:= ⟨549777436566799564800,3663196531035542784000,101367988987297996800⟩
def rootY151_51:Shape:= ⟨151,51,15⟩
def tY151_51al:Shape:= ⟨10744616949412290560,124576129318920519680,186179122053713433600⟩
theorem fY151_51al:Front rootY151_51 vY151_51 tY151_51al 90 2 25:=
  (Front.join 13
    (Front.join 7
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY151_51al:Back rootY151_51 tY151_51al 110 2 49:=
  (Back.join 25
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
    (Back.join 39
    (Back.join 38
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 42
    (Back.join 41
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))
    (Back.join 46
    (Back.join 45
    (Back.join 44
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 48
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))))
def tY151_51ah:Shape:= ⟨5730710763630451200,158542994303114803200,246348245347012224000⟩
theorem fY151_51ah:Front rootY151_51 vY151_51 tY151_51ah 90 26 49:=
  (Front.join 37
    (front (by unfold Three; decide +kernel))
    (Front.join 43
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY151_51ah:Back rootY151_51 tY151_51ah 146 2 25:=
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
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 19
    (Back.join 16
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 22
    (back (by unfold Three; decide +kernel))
    (Back.join 24
    (Back.join 23
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))))
def tY151_51b:Shape:= ⟨10744616949412290560,76969472086994247680,110408485357589043200⟩
theorem fY151_51b:Front rootY151_51 vY151_51 tY151_51b 150 2 49:=
  (Front.join 25
    (Front.join 13
    (Front.join 7
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
    (Front.join 37
    (Front.join 31
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 43
    (Front.join 40
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 46
    (Front.join 45
    (Front.join 44
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel))))))
theorem gY151_51b:Back rootY151_51 tY151_51b 60 2 49:=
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
    (Back.join 42
    (Back.join 41
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))
    (Back.join 46
    (Back.join 45
    (Back.join 44
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 48
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))))
theorem checkY151_51 (ha:Ray a):PairCheck rootY151_51 vY151_51 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY151_51 151 51 z ≤ dot vY151_51 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 151 at hb
  change x.j + y.j ≤ 51 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY151_51a :x.j ≤ 25
    · exact pair fY151_51al gY151_51al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY151_51ah gY151_51ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fY151_51b gY151_51b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY151_51:Packing rootY151_51 vY151_51:=
  ⟨checkY151_51 (Or.inl rfl),checkY151_51 (Or.inr (Or.inl rfl)),checkY151_51 (Or.inr (Or.inr rfl))⟩
def tY151_51:Pass86.Tag:=⟨rootY151_51,vY151_51,by decide,by decide,packY151_51⟩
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
def vY155_57:Shape:= ⟨695901692145312460800,4265016278301348249600,102355981374694809600⟩
def rootY155_57:Shape:= ⟨155,57,17⟩
def tY155_57al:Shape:= ⟨12177185803092841412,133137961537456850824,196207309269263232000⟩
theorem fY155_57al:Front rootY155_57 vY155_57 tY155_57al 90 2 28:=
  (Front.join 15
    (Front.join 8
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY155_57al:Back rootY155_57 tY155_57al 116 2 52:=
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
def tY155_57ah:Shape:= ⟨6446967820480750934,167171519117746944000,259719161634411955200⟩
theorem fY155_57ah:Front rootY155_57 vY155_57 tY155_57ah 90 29 55:=
  (Front.join 42
    (Front.join 35
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 49
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY155_57ah:Back rootY155_57 tY155_57ah 154 2 28:=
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
def tY155_57b:Shape:= ⟨12177185803092841412,83609130954627577977,119621016333234585600⟩
theorem fY155_57b:Front rootY155_57 vY155_57 tY155_57b 154 2 55:=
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
theorem gY155_57b:Back rootY155_57 tY155_57b 64 2 55:=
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
    (Back.join 25
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))
    (Back.join 42
    (Back.join 35
    (Back.join 32
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 39
    (Back.join 37
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 41
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))
    (Back.join 49
    (Back.join 46
    (Back.join 44
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 48
    (Back.join 47
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))
    (Back.join 52
    (Back.join 51
    (Back.join 50
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 54
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))))
theorem checkY155_57 (ha:Ray a):PairCheck rootY155_57 vY155_57 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY155_57 155 57 z ≤ dot vY155_57 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 155 at hb
  change x.j + y.j ≤ 57 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY155_57a :x.j ≤ 28
    · exact pair fY155_57al gY155_57al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY155_57ah gY155_57ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fY155_57b gY155_57b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY155_57:Packing rootY155_57 vY155_57:=
  ⟨checkY155_57 (Or.inl rfl),checkY155_57 (Or.inr (Or.inl rfl)),checkY155_57 (Or.inr (Or.inr rfl))⟩
def tY155_57:Pass86.Tag:=⟨rootY155_57,vY155_57,by decide,by decide,packY155_57⟩
end
end Koala6979.Solve12.Packs
