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
def vY132_52:Shape:= ⟨573201118408555008000,3319271800211436595200,46929591589430476800⟩
def rootY132_52:Shape:= ⟨132,52,16⟩
def tY132_52all:Shape:= ⟨9312054722513675816,96970746533570906585,142723644119664307200⟩
theorem fY132_52all:Front rootY132_52 vY132_52 tY132_52all 90 2 14:=
  (front (by unfold Three; decide +kernel))
theorem gY132_52all:Back rootY132_52 tY132_52all 84 2 39:=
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
def tY132_52alh:Shape:= ⟨8595777129542272000,112664684794877593600,172808205766313702400⟩
theorem fY132_52alh:Front rootY132_52 vY132_52 tY132_52alh 90 15 26:=
  (front (by unfold Three; decide +kernel))
theorem gY132_52alh:Back rootY132_52 tY132_52alh 102 2 37:=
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
def tY132_52ah:Shape:= ⟨5730710763630451200,142364510275679539200,221277777308137728000⟩
theorem fY132_52ah:Front rootY132_52 vY132_52 tY132_52ah 90 27 50:=
  (Front.join 38
    (Front.join 32
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 44
    (front (by unfold Three; decide +kernel))
    (Front.join 47
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))))
theorem gY132_52ah:Back rootY132_52 tY132_52ah 131 2 25:=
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
def tY132_52blll:Shape:= ⟨10744616949412290560,65854178338431262720,93684315578318653440⟩
theorem fY132_52blll:Front rootY132_52 vY132_52 tY132_52blll 131 2 8:=
  (front (by unfold Three; decide +kernel))
theorem gY132_52blll:Back rootY132_52 tY132_52blll 41 2 46:=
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
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 35
    (Back.join 30
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 41
    (back (by unfold Three; decide +kernel))
    (Back.join 44
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))))
def tY132_52bllh:Shape:= ⟨10028334830112153600,61582204858213346743,87644755305081940115⟩
theorem fY132_52bllh:Front rootY132_52 vY132_52 tY132_52bllh 131 9 14:=
  (front (by unfold Three; decide +kernel))
theorem gY132_52bllh:Back rootY132_52 tY132_52bllh 41 2 43:=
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
    (Back.join 33
    (Back.join 28
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 38
    (back (by unfold Three; decide +kernel))
    (Back.join 41
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))))
def tY132_52blh:Shape:= ⟨8595777129542272000,54629201488528768000,77966324381132377600⟩
theorem fY132_52blh:Front rootY132_52 vY132_52 tY132_52blh 131 15 26:=
  (front (by unfold Three; decide +kernel))
theorem gY132_52blh:Back rootY132_52 tY132_52blh 41 2 37:=
  (Back.join 19
    (Back.join 10
    (Back.join 6
    (Back.join 4
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 8
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 15
    (Back.join 13
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))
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
    (back (by unfold Three; decide +kernel))
    (Back.join 32
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 35
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))))
def tY132_52bh:Shape:= ⟨5730710763630451200,48903649836715123200,71003668473227155200⟩
theorem fY132_52bh:Front rootY132_52 vY132_52 tY132_52bh 131 27 50:=
  (Front.join 38
    (front (by unfold Three; decide +kernel))
    (Front.join 44
    (front (by unfold Three; decide +kernel))
    (Front.join 47
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))))
theorem gY132_52bh:Back rootY132_52 tY132_52bh 41 2 25:=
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
theorem checkY132_52 (ha:Ray a):PairCheck rootY132_52 vY132_52 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY132_52 132 52 z ≤ dot vY132_52 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 132 at hb
  change x.j + y.j ≤ 52 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY132_52a :x.j ≤ 26
    · by_cases hY132_52al :x.j ≤ 14
      · exact pair fY132_52all gY132_52all hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY132_52alh gY132_52alh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY132_52ah gY132_52ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY132_52b :x.j ≤ 26
    · by_cases hY132_52bl :x.j ≤ 14
      · by_cases hY132_52bll :x.j ≤ 8
        · exact pair fY132_52blll gY132_52blll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · exact pair fY132_52bllh gY132_52bllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY132_52blh gY132_52blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY132_52bh gY132_52bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY132_52:Packing rootY132_52 vY132_52:=
  ⟨checkY132_52 (Or.inl rfl),checkY132_52 (Or.inr (Or.inl rfl)),checkY132_52 (Or.inr (Or.inr rfl))⟩
def tY132_52:Pass86.Tag:=⟨rootY132_52,vY132_52,by decide,by decide,packY132_52⟩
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
def vY132_49:Shape:= ⟨505153056986825011200,3099282712695848908800,47225989108546560000⟩
def rootY132_49:Shape:= ⟨132,49,15⟩
def tY132_49all:Shape:= ⟨8595777129542272000,93636657481320601600,139380915047814374400⟩
theorem fY132_49all:Front rootY132_49 vY132_49 tY132_49all 90 2 13:=
  (front (by unfold Three; decide +kernel))
theorem gY132_49all:Back rootY132_49 tY132_49all 82 2 38:=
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
    (Back.join 29
    (Back.join 25
    (Back.join 23
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 34
    (Back.join 32
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 36
    (Back.join 35
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))))
def tY132_49alh:Shape:= ⟨7879502737005325964,108368454239926076510,167794112158538803200⟩
theorem fY132_49alh:Front rootY132_49 vY132_49 tY132_49alh 90 14 24:=
  (front (by unfold Three; decide +kernel))
theorem gY132_49alh:Back rootY132_49 tY132_49alh 99 2 35:=
  (Back.join 18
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
    (back (by unfold Three; decide +kernel))
    (Back.join 16
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))
    (Back.join 27
    (Back.join 23
    (Back.join 21
    (Back.join 20
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 25
    (back (by unfold Three; decide +kernel))
    (Back.join 26
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))
    (Back.join 31
    (Back.join 29
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 33
    (Back.join 32
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))))
def tY132_49ahl:Shape:= ⟨5730710763630451200,127264591850073292800,197878673805188198400⟩
theorem fY132_49ahl:Front rootY132_49 vY132_49 tY132_49ahl 90 25 36:=
  (Front.join 30
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
theorem gY132_49ahl:Back rootY132_49 tY132_49ahl 117 2 24:=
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
    (Back.join 23
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))))
def tY132_49ahh:Shape:= ⟨2865873228782361600,142364510275679539200,221277777308137728000⟩
theorem fY132_49ahh:Front rootY132_49 vY132_49 tY132_49ahh 90 37 47:=
  (Front.join 42
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
theorem gY132_49ahh:Back rootY132_49 tY132_49ahh 131 2 12:=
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
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))
def tY132_49bllll:Shape:= ⟨10028334830112153600,61582204858213346743,87644755305081940115⟩
theorem fY132_49bllll:Front rootY132_49 vY132_49 tY132_49bllll 131 2 4:=
  (front (by unfold Three; decide +kernel))
theorem gY132_49bllll:Back rootY132_49 tY132_49bllll 41 2 42:=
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
def tY132_49blllh:Shape:= ⟨10028334830112153600,61582204858213346743,87644755305081940115⟩
theorem fY132_49blllh:Front rootY132_49 vY132_49 tY132_49blllh 131 5 7:=
  (front (by unfold Three; decide +kernel))
theorem gY132_49blllh:Back rootY132_49 tY132_49blllh 41 2 44:=
  (Back.join 23
    (Back.join 12
    (Back.join 7
    (Back.join 4
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 10
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 18
    (Back.join 15
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))
    (Back.join 34
    (Back.join 29
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 39
    (Back.join 37
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 42
    (Back.join 41
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))))
def tY132_49bllh:Shape:= ⟨9312054722513675816,57309133620998080985,81605125680873771324⟩
theorem fY132_49bllh:Front rootY132_49 vY132_49 tY132_49bllh 131 8 13:=
  (front (by unfold Three; decide +kernel))
theorem gY132_49bllh:Back rootY132_49 tY132_49bllh 41 2 41:=
  (Back.join 21
    (Back.join 11
    (Back.join 6
    (Back.join 4
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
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
    (back (by unfold Three; decide +kernel)))
    (Back.join 39
    (Back.join 38
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))))
def tY132_49blh:Shape:= ⟨7879502737005325964,53206467385028617310,76225476492488685382⟩
theorem fY132_49blh:Front rootY132_49 vY132_49 tY132_49blh 131 14 24:=
  (front (by unfold Three; decide +kernel))
theorem gY132_49blh:Back rootY132_49 tY132_49blh 41 2 35:=
  (Back.join 18
    (Back.join 10
    (Back.join 6
    (Back.join 4
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 8
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 14
    (back (by unfold Three; decide +kernel))
    (Back.join 16
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))
    (Back.join 27
    (Back.join 23
    (Back.join 21
    (Back.join 20
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 25
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 31
    (Back.join 29
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 33
    (Back.join 32
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))))
def tY132_49bhl:Shape:= ⟨5730710763630451200,48903649836715123200,71003668473227155200⟩
theorem fY132_49bhl:Front rootY132_49 vY132_49 tY132_49bhl 131 25 36:=
  (front (by unfold Three; decide +kernel))
theorem gY132_49bhl:Back rootY132_49 tY132_49bhl 41 2 24:=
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
def tY132_49bhh:Shape:= ⟨2865873228782361600,45293606111067955200,70854969074890752000⟩
theorem fY132_49bhh:Front rootY132_49 vY132_49 tY132_49bhh 131 37 47:=
  (Front.join 42
    (front (by unfold Three; decide +kernel))
    (Front.join 45
    (Front.join 44
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel))))
theorem gY132_49bhh:Back rootY132_49 tY132_49bhh 41 2 12:=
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
theorem checkY132_49 (ha:Ray a):PairCheck rootY132_49 vY132_49 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY132_49 132 49 z ≤ dot vY132_49 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 132 at hb
  change x.j + y.j ≤ 49 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY132_49a :x.j ≤ 24
    · by_cases hY132_49al :x.j ≤ 13
      · exact pair fY132_49all gY132_49all hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY132_49alh gY132_49alh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY132_49ah :x.j ≤ 36
      · exact pair fY132_49ahl gY132_49ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY132_49ahh gY132_49ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY132_49b :x.j ≤ 24
    · by_cases hY132_49bl :x.j ≤ 13
      · by_cases hY132_49bll :x.j ≤ 7
        · by_cases hY132_49blll :x.j ≤ 4
          · exact pair fY132_49bllll gY132_49bllll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
          · exact pair fY132_49blllh gY132_49blllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · exact pair fY132_49bllh gY132_49bllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY132_49blh gY132_49blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY132_49bh :x.j ≤ 36
      · exact pair fY132_49bhl gY132_49bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY132_49bhh gY132_49bhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY132_49:Packing rootY132_49 vY132_49:=
  ⟨checkY132_49 (Or.inl rfl),checkY132_49 (Or.inr (Or.inl rfl)),checkY132_49 (Or.inr (Or.inr rfl))⟩
def tY132_49:Pass86.Tag:=⟨rootY132_49,vY132_49,by decide,by decide,packY132_49⟩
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
def vY125_53:Shape:= ⟨596723600080359014400,3219875516400961996800,65083959468775987200⟩
def rootY125_53:Shape:= ⟨125,53,16⟩
def tY125_53al:Shape:= ⟨11460900703220025600,114573308965604083200,166588002457393900800⟩
theorem fY125_53al:Front rootY125_53 vY125_53 tY125_53al 90 2 26:=
  (Front.join 14
    (Front.join 8
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY125_53al:Back rootY125_53 tY125_53al 98 2 50:=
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
def tY125_53ah:Shape:= ⟨5730710763630451200,134814551062876416000,209578225556662963200⟩
theorem fY125_53ah:Front rootY125_53 vY125_53 tY125_53ah 90 27 51:=
  (Front.join 39
    (Front.join 33
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 45
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY125_53ah:Back rootY125_53 tY125_53ah 124 2 26:=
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
def tY125_53bl:Shape:= ⟨11460900703220025600,70125259891088832000,99723819503891059200⟩
theorem fY125_53bl:Front rootY125_53 vY125_53 tY125_53bl 124 2 26:=
  (Front.join 14
    (Front.join 8
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
theorem gY125_53bl:Back rootY125_53 tY125_53bl 34 2 51:=
  (Back.join 26
    (Back.join 14
    (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 39
    (Back.join 33
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 45
    (Back.join 42
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 48
    (Back.join 47
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))))
def tY125_53bh:Shape:= ⟨5730710763630451200,42256646408782003200,60975530528295206400⟩
theorem fY125_53bh:Front rootY125_53 vY125_53 tY125_53bh 124 27 51:=
  (Front.join 39
    (front (by unfold Three; decide +kernel))
    (Front.join 45
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY125_53bh:Back rootY125_53 tY125_53bh 34 2 26:=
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
theorem checkY125_53 (ha:Ray a):PairCheck rootY125_53 vY125_53 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY125_53 125 53 z ≤ dot vY125_53 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 125 at hb
  change x.j + y.j ≤ 53 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY125_53a :x.j ≤ 26
    · exact pair fY125_53al gY125_53al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY125_53ah gY125_53ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY125_53b :x.j ≤ 26
    · exact pair fY125_53bl gY125_53bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY125_53bh gY125_53bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY125_53:Packing rootY125_53 vY125_53:=
  ⟨checkY125_53 (Or.inl rfl),checkY125_53 (Or.inr (Or.inl rfl)),checkY125_53 (Or.inr (Or.inr rfl))⟩
def tY125_53:Pass86.Tag:=⟨rootY125_53,vY125_53,by decide,by decide,packY125_53⟩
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
def vY123_61:Shape:= ⟨803131929706738176000,3743157991235369472000,43372821360037478400⟩
def rootY123_61:Shape:= ⟨123,61,19⟩
def tY123_61al:Shape:= ⟨12893472024686557867,122174262015339229867,177233180785742762667⟩
theorem fY123_61al:Front rootY123_61 vY123_61 tY123_61al 90 2 30:=
  (Front.join 16
    (Front.join 9
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 23
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY123_61al:Back rootY123_61 tY123_61al 103 2 54:=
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
def tY123_61ahl:Shape:= ⟨7163232505033175040,132657419859218380800,206235496484813030400⟩
theorem fY123_61ahl:Front rootY123_61 vY123_61 tY123_61ahl 90 31 45:=
  (Front.join 38
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
theorem gY123_61ahl:Back rootY123_61 tY123_61ahl 122 2 30:=
  (Back.join 16
    (Back.join 9
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (Back.join 7
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 13
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))
    (Back.join 23
    (Back.join 20
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 27
    (Back.join 25
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 29
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))))
def tY123_61ahh:Shape:= ⟨3582031125505044480,132657419859218380800,206235496484813030400⟩
theorem fY123_61ahh:Front rootY123_61 vY123_61 tY123_61ahh 90 46 59:=
  (Front.join 52
    (front (by unfold Three; decide +kernel))
    (Front.join 56
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY123_61ahh:Back rootY123_61 tY123_61ahh 122 2 15:=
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
def tY123_61bll:Shape:= ⟨12177185803092841412,74395606915167292236,105763277025504623436⟩
theorem fY123_61bll:Front rootY123_61 vY123_61 tY123_61bll 122 2 16:=
  (front (by unfold Three; decide +kernel))
theorem gY123_61bll:Back rootY123_61 tY123_61bll 32 2 51:=
  (Back.join 26
    (Back.join 14
    (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 39
    (Back.join 33
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 45
    (back (by unfold Three; decide +kernel))
    (Back.join 48
    (back (by unfold Three; decide +kernel))
    (Back.join 50
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))))
def tY123_61blh:Shape:= ⟨10028334830112153600,61582204858213346743,87644755305081940115⟩
theorem fY123_61blh:Front rootY123_61 vY123_61 tY123_61blh 122 17 30:=
  (front (by unfold Three; decide +kernel))
theorem gY123_61blh:Back rootY123_61 tY123_61blh 32 2 44:=
  (Back.join 23
    (Back.join 12
    (Back.join 7
    (Back.join 4
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 18
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 34
    (Back.join 29
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 39
    (Back.join 37
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 42
    (Back.join 41
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))))
def tY123_61bhl:Shape:= ⟨7163232505033175040,44480040096376135680,63485612649506165760⟩
theorem fY123_61bhl:Front rootY123_61 vY123_61 tY123_61bhl 122 31 45:=
  (front (by unfold Three; decide +kernel))
theorem gY123_61bhl:Back rootY123_61 tY123_61bhl 32 2 30:=
  (Back.join 16
    (Back.join 9
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (Back.join 7
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 13
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 23
    (Back.join 20
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 27
    (Back.join 25
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 29
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))))
def tY123_61bhh:Shape:= ⟨3582031125505044480,35959707215696609280,55812688251566054400⟩
theorem fY123_61bhh:Front rootY123_61 vY123_61 tY123_61bhh 122 46 59:=
  (Front.join 52
    (front (by unfold Three; decide +kernel))
    (Front.join 56
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY123_61bhh:Back rootY123_61 tY123_61bhh 32 2 15:=
  (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 12
    (Back.join 10
    (back (by unfold Three; decide +kernel))
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 14
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))
theorem checkY123_61 (ha:Ray a):PairCheck rootY123_61 vY123_61 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY123_61 123 61 z ≤ dot vY123_61 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 123 at hb
  change x.j + y.j ≤ 61 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY123_61a :x.j ≤ 30
    · exact pair fY123_61al gY123_61al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY123_61ah :x.j ≤ 45
      · exact pair fY123_61ahl gY123_61ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY123_61ahh gY123_61ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY123_61b :x.j ≤ 30
    · by_cases hY123_61bl :x.j ≤ 16
      · exact pair fY123_61bll gY123_61bll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY123_61blh gY123_61blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY123_61bh :x.j ≤ 45
      · exact pair fY123_61bhl gY123_61bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY123_61bhh gY123_61bhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY123_61:Packing rootY123_61 vY123_61:=
  ⟨checkY123_61 (Or.inl rfl),checkY123_61 (Or.inr (Or.inl rfl)),checkY123_61 (Or.inr (Or.inr rfl))⟩
def tY123_61:Pass86.Tag:=⟨rootY123_61,vY123_61,by decide,by decide,packY123_61⟩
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
def vY122_61:Shape:= ⟨803131929706738176000,3715560036900305049600,43076423840921395200⟩
def rootY122_61:Shape:= ⟨122,61,19⟩
def tY122_61al:Shape:= ⟨12893472024686557867,122174262015339229867,177233180785742762667⟩
theorem fY122_61al:Front rootY122_61 vY122_61 tY122_61al 90 2 30:=
  (Front.join 16
    (Front.join 9
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 23
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY122_61al:Back rootY122_61 tY122_61al 103 2 54:=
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
def tY122_61ahl:Shape:= ⟨7163232505033175040,131578854257389363200,204564131948888064000⟩
theorem fY122_61ahl:Front rootY122_61 vY122_61 tY122_61ahl 90 31 45:=
  (Front.join 38
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
theorem gY122_61ahl:Back rootY122_61 tY122_61ahl 121 2 30:=
  (Back.join 16
    (Back.join 9
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (Back.join 7
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 13
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))
    (Back.join 23
    (Back.join 20
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 27
    (Back.join 25
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 29
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))))
def tY122_61ahh:Shape:= ⟨3582031125505044480,131578854257389363200,204564131948888064000⟩
theorem fY122_61ahh:Front rootY122_61 vY122_61 tY122_61ahh 90 46 59:=
  (Front.join 52
    (front (by unfold Three; decide +kernel))
    (Front.join 56
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY122_61ahh:Back rootY122_61 tY122_61ahh 121 2 15:=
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
def tY122_61bll:Shape:= ⟨11460900703220025600,70125259891088832000,99723819503891059200⟩
theorem fY122_61bll:Front rootY122_61 vY122_61 tY122_61bll 121 2 16:=
  (front (by unfold Three; decide +kernel))
theorem gY122_61bll:Back rootY122_61 tY122_61bll 31 2 50:=
  (Back.join 26
    (Back.join 14
    (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 38
    (Back.join 32
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 44
    (back (by unfold Three; decide +kernel))
    (Back.join 47
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))))
def tY122_61blh:Shape:= ⟨10028334830112153600,61582204858213346743,87644755305081940115⟩
theorem fY122_61blh:Front rootY122_61 vY122_61 tY122_61blh 121 17 30:=
  (front (by unfold Three; decide +kernel))
theorem gY122_61blh:Back rootY122_61 tY122_61blh 31 2 44:=
  (Back.join 23
    (Back.join 12
    (Back.join 7
    (Back.join 4
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 18
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 34
    (Back.join 29
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 39
    (Back.join 37
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 42
    (Back.join 41
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))))
def tY122_61bhl:Shape:= ⟨7163232505033175040,44480040096376135680,63485612649506165760⟩
theorem fY122_61bhl:Front rootY122_61 vY122_61 tY122_61bhl 121 31 45:=
  (front (by unfold Three; decide +kernel))
theorem gY122_61bhl:Back rootY122_61 tY122_61bhl 31 2 30:=
  (Back.join 16
    (Back.join 9
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (Back.join 7
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 13
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 23
    (Back.join 20
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 27
    (Back.join 25
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 29
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))))
def tY122_61bhh:Shape:= ⟨3582031125505044480,35013428302743490560,54141323715641088000⟩
theorem fY122_61bhh:Front rootY122_61 vY122_61 tY122_61bhh 121 46 59:=
  (Front.join 52
    (front (by unfold Three; decide +kernel))
    (Front.join 56
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY122_61bhh:Back rootY122_61 tY122_61bhh 31 2 15:=
  (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 12
    (Back.join 10
    (back (by unfold Three; decide +kernel))
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 14
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))
theorem checkY122_61 (ha:Ray a):PairCheck rootY122_61 vY122_61 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY122_61 122 61 z ≤ dot vY122_61 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 122 at hb
  change x.j + y.j ≤ 61 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY122_61a :x.j ≤ 30
    · exact pair fY122_61al gY122_61al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY122_61ah :x.j ≤ 45
      · exact pair fY122_61ahl gY122_61ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY122_61ahh gY122_61ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY122_61b :x.j ≤ 30
    · by_cases hY122_61bl :x.j ≤ 16
      · exact pair fY122_61bll gY122_61bll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY122_61blh gY122_61blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY122_61bh :x.j ≤ 45
      · exact pair fY122_61bhl gY122_61bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY122_61bhh gY122_61bhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY122_61:Packing rootY122_61 vY122_61:=
  ⟨checkY122_61 (Or.inl rfl),checkY122_61 (Or.inr (Or.inl rfl)),checkY122_61 (Or.inr (Or.inr rfl))⟩
def tY122_61:Pass86.Tag:=⟨rootY122_61,vY122_61,by decide,by decide,packY122_61⟩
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
def vY121_61:Shape:= ⟨803131929706738176000,3687962082565240627200,42780026321805312000⟩
def rootY121_61:Shape:= ⟨121,61,19⟩
def tY121_61al:Shape:= ⟨12893472024686557867,121221641018060253867,175800590064234948267⟩
theorem fY121_61al:Front rootY121_61 vY121_61 tY121_61al 90 2 30:=
  (Front.join 16
    (Front.join 9
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 23
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY121_61al:Back rootY121_61 tY121_61al 102 2 54:=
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
def tY121_61ahl:Shape:= ⟨7163232505033175040,130500288655560345600,202892767412963097600⟩
theorem fY121_61ahl:Front rootY121_61 vY121_61 tY121_61ahl 90 31 45:=
  (Front.join 38
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
theorem gY121_61ahl:Back rootY121_61 tY121_61ahl 120 2 30:=
  (Back.join 16
    (Back.join 9
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (Back.join 7
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 13
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))
    (Back.join 23
    (Back.join 20
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 27
    (Back.join 25
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 29
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))))
def tY121_61ahh:Shape:= ⟨3582031125505044480,130500288655560345600,202892767412963097600⟩
theorem fY121_61ahh:Front rootY121_61 vY121_61 tY121_61ahh 90 46 59:=
  (Front.join 52
    (front (by unfold Three; decide +kernel))
    (Front.join 56
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY121_61ahh:Back rootY121_61 tY121_61ahh 120 2 15:=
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
def tY121_61bll:Shape:= ⟨11460900703220025600,70125259891088832000,99723819503891059200⟩
theorem fY121_61bll:Front rootY121_61 vY121_61 tY121_61bll 120 2 16:=
  (front (by unfold Three; decide +kernel))
theorem gY121_61bll:Back rootY121_61 tY121_61bll 30 2 50:=
  (Back.join 26
    (Back.join 14
    (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 38
    (Back.join 32
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 44
    (back (by unfold Three; decide +kernel))
    (Back.join 47
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))))
def tY121_61blh:Shape:= ⟨10028334830112153600,61582204858213346743,87644755305081940115⟩
theorem fY121_61blh:Front rootY121_61 vY121_61 tY121_61blh 120 17 30:=
  (front (by unfold Three; decide +kernel))
theorem gY121_61blh:Back rootY121_61 tY121_61blh 30 2 44:=
  (Back.join 23
    (Back.join 12
    (Back.join 7
    (Back.join 4
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel)))
    (Back.join 34
    (Back.join 29
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 39
    (Back.join 37
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 42
    (Back.join 41
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (back (by unfold Three; decide +kernel))))))
def tY121_61bhl:Shape:= ⟨7163232505033175040,44480040096376135680,63485612649506165760⟩
theorem fY121_61bhl:Front rootY121_61 vY121_61 tY121_61bhl 120 31 45:=
  (front (by unfold Three; decide +kernel))
theorem gY121_61bhl:Back rootY121_61 tY121_61bhl 30 2 30:=
  (Back.join 16
    (Back.join 9
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (Back.join 7
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 13
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 23
    (Back.join 20
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 27
    (Back.join 25
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 29
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))))
def tY121_61bhh:Shape:= ⟨3582031125505044480,34067149389790371840,52469959179716121600⟩
theorem fY121_61bhh:Front rootY121_61 vY121_61 tY121_61bhh 120 46 59:=
  (Front.join 52
    (front (by unfold Three; decide +kernel))
    (Front.join 56
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY121_61bhh:Back rootY121_61 tY121_61bhh 30 2 15:=
  (Back.join 8
    (Back.join 5
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
    (Back.join 12
    (Back.join 10
    (back (by unfold Three; decide +kernel))
    (Back.join 11
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 14
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))
theorem checkY121_61 (ha:Ray a):PairCheck rootY121_61 vY121_61 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY121_61 121 61 z ≤ dot vY121_61 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 121 at hb
  change x.j + y.j ≤ 61 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY121_61a :x.j ≤ 30
    · exact pair fY121_61al gY121_61al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY121_61ah :x.j ≤ 45
      · exact pair fY121_61ahl gY121_61ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY121_61ahh gY121_61ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hY121_61b :x.j ≤ 30
    · by_cases hY121_61bl :x.j ≤ 16
      · exact pair fY121_61bll gY121_61bll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY121_61blh gY121_61blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hY121_61bh :x.j ≤ 45
      · exact pair fY121_61bhl gY121_61bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fY121_61bhh gY121_61bhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY121_61:Packing rootY121_61 vY121_61:=
  ⟨checkY121_61 (Or.inl rfl),checkY121_61 (Or.inr (Or.inl rfl)),checkY121_61 (Or.inr (Or.inr rfl))⟩
def tY121_61:Pass86.Tag:=⟨rootY121_61,vY121_61,by decide,by decide,packY121_61⟩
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
def vY145_54:Shape:= ⟨620690678769973248000,3766701163174451251200,97910015631409152000⟩
def rootY145_54:Shape:= ⟨145,54,16⟩
def tY145_54al:Shape:= ⟨11460900703220025600,126001102038148416000,186179122053713433600⟩
theorem fY145_54al:Front rootY145_54 vY145_54 tY145_54al 90 2 27:=
  (Front.join 14
    (Front.join 8
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 21
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY145_54al:Back rootY145_54 tY145_54al 110 2 51:=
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
    (Back.join 32
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel))))
    (Back.join 36
    (Back.join 35
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))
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
def tY145_54ah:Shape:= ⟨5730710763630451200,156385863099456768000,243005516275162291200⟩
theorem fY145_54ah:Front rootY145_54 vY145_54 tY145_54ah 90 28 52:=
  (Front.join 40
    (Front.join 34
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 46
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
theorem gY145_54ah:Back rootY145_54 tY145_54ah 144 2 26:=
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
def tY145_54b:Shape:= ⟨11460900703220025600,72671401032941529600,103554008891727225600⟩
theorem fY145_54b:Front rootY145_54 vY145_54 tY145_54b 144 2 52:=
  (Front.join 27
    (Front.join 14
    (Front.join 8
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 21
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel))))
    (Front.join 40
    (Front.join 34
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 46
    (Front.join 43
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (Front.join 49
    (Front.join 48
    (Front.join 47
    (front (by unfold Three; decide +kernel))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel)))
    (front (by unfold Three; decide +kernel))))))
theorem gY145_54b:Back rootY145_54 tY145_54b 54 2 52:=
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
    (back (by unfold Three; decide +kernel))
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
    (back (by unfold Three; decide +kernel))
    (back (by unfold Three; decide +kernel)))))))
theorem checkY145_54 (ha:Ray a):PairCheck rootY145_54 vY145_54 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootY145_54 145 54 z ≤ dot vY145_54 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 145 at hb
  change x.j + y.j ≤ 54 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hY145_54a :x.j ≤ 27
    · exact pair fY145_54al gY145_54al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fY145_54ah gY145_54ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fY145_54b gY145_54b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packY145_54:Packing rootY145_54 vY145_54:=
  ⟨checkY145_54 (Or.inl rfl),checkY145_54 (Or.inr (Or.inl rfl)),checkY145_54 (Or.inr (Or.inr rfl))⟩
def tY145_54:Pass86.Tag:=⟨rootY145_54,vY145_54,by decide,by decide,packY145_54⟩
end
end Koala6979.Solve12.Packs
