import ProximityPrize.SubmissionLower.Tray93_13
import ProximityPrize.SubmissionLower.Steps93
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
namespace Koala6979.Solve12.Packs
noncomputable section
open K1_13 (Shape InBox)
open Proof07 (dot Packing PairCheck)
variable {a:Shape}
def vT189:Shape:= ⟨670502023064976384000,3331893370339925452800,63107975186739763200⟩
def rootT189:Shape:= ⟨121,56,17⟩
def tT189al:Shape:= ⟨12177185803092841412,116945843846916511624,169761692267038030306⟩
theorem fT189al:Front rootT189 vT189 tT189al 90 2 28:=
front93 [8,15] (by decide +kernel)
theorem gT189al:Back rootT189 tT189al 99 2 52:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,43,44,45,46,47,48,49,50,51] (by decide +kernel)
def tT189ah:Shape:= ⟨6446967820480750934,130500288655560345600,202892767412963097600⟩
theorem fT189ah:Front rootT189 vT189 tT189ah 90 29 54:=
front93 [35,41,48] (by decide +kernel)
theorem gT189ah:Back rootT189 tT189ah 120 2 27:=
back93 [5,8,11,14,16,18,20,21,23,24,26] (by decide +kernel)
def tT189bl:Shape:= ⟨12177185803092841412,74395606915167292236,105763277025504623436⟩
theorem fT189bl:Front rootT189 vT189 tT189bl 120 2 28:=
front93 [8,15] (by decide +kernel)
theorem gT189bl:Back rootT189 tT189bl 30 2 54:=
back93 [5,8,15,28,35,41,45,48,50,51] (by decide +kernel)
def tT189bh:Shape:= ⟨6446967820480750934,40198552722181188267,57445451334516838400⟩
theorem fT189bh:Front rootT189 vT189 tT189bh 120 29 54:=
front93 [41,48] (by decide +kernel)
theorem gT189bh:Back rootT189 tT189bh 30 2 27:=
back93 [5,8,11,14,16,18,20,21,23,24,26] (by decide +kernel)
theorem checkT189 (ha:Ray a):PairCheck rootT189 vT189 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT189 121 56 z ≤ dot vT189 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 121 at hb
  change x.j + y.j ≤ 56 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT189a :x.j ≤ 28
    · exact pair fT189al gT189al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT189ah gT189ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT189b :x.j ≤ 28
    · exact pair fT189bl gT189bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT189bh gT189bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT189:Packing rootT189 vT189:=
  ⟨checkT189 (Or.inl rfl),checkT189 (Or.inr (Or.inl rfl)),checkT189 (Or.inr (Or.inr rfl))⟩
def Yhh:Pass86.Tag:=⟨rootT189,vT189,by decide,by decide,packT189⟩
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
def vT190:Shape:= ⟨620690678769973248000,3863458671968528640000,99886000406202777600⟩
def rootT190:Shape:= ⟨149,54,16⟩
def tT190al:Shape:= ⟨11460900703220025600,127905734216905804800,189521851125563366400⟩
theorem fT190al:Front rootT190 vT190 tT190al 90 2 27:=
front93 [8,14,21] (by decide +kernel)
theorem gT190al:Back rootT190 tT190al 112 2 51:=
back93 [5,8,11,14,17,20,23,26,28,30,32,33,35,36,38,39,41,42,44,45,47,48] (by decide +kernel)
def tT190ah:Shape:= ⟨5730710763630451200,160700125506772838400,249690974418862156800⟩
theorem fT190ah:Front rootT190 vT190 tT190ah 90 28 52:=
front93 [34,40,46] (by decide +kernel)
theorem gT190ah:Back rootT190 tT190ah 148 2 26:=
back93 [5,8,11,14,17,20,23] (by decide +kernel)
def tT190b:Shape:= ⟨11460900703220025600,76480665390456307200,109284371943151468800⟩
theorem fT190b:Front rootT190 vT190 tT190b 148 2 52:=
front93 [8,14,21,27,34,40,43,46,47,48,49] (by decide +kernel)
theorem gT190b:Back rootT190 tT190b 58 2 52:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,43,44,45,46,47,48,49,51] (by decide +kernel)
theorem checkT190 (ha:Ray a):PairCheck rootT190 vT190 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT190 149 54 z ≤ dot vT190 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 149 at hb
  change x.j + y.j ≤ 54 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT190a :x.j ≤ 27
    · exact pair fT190al gT190al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT190ah gT190ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fT190b gT190b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT190:Packing rootT190 vT190:=
  ⟨checkT190 (Or.inl rfl),checkT190 (Or.inr (Or.inl rfl)),checkT190 (Or.inr (Or.inr rfl))⟩
def Yhi:Pass86.Tag:=⟨rootT190,vT190,by decide,by decide,packT190⟩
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
def vT191:Shape:= ⟨645546951002450534400,3120853823564263372800,41594436245340979200⟩
def rootT191:Shape:= ⟨115,55,17⟩
def tT191all:Shape:= ⟨9312054722513675816,88405601161452536124,128415336577644926031⟩
theorem fT191all:Front rootT191 vT191 tT191all 90 2 14:=
front93 [] (by decide +kernel)
theorem gT191all:Back rootT191 tT191all 75 2 39:=
back93 [4,5,6,8,9,11,14,16,20,23,25,28,30,32,33,35,37,38] (by decide +kernel)
def tT191alh:Shape:= ⟨9312054722513675816,107439257543937803816,161108654014838937600⟩
theorem fT191alh:Front rootT191 vT191 tT191alh 90 15 27:=
front93 [21] (by decide +kernel)
theorem gT191alh:Back rootT191 tT191alh 95 2 40:=
back93 [4,5,6,8,9,11,14,16,19,21,23,24,26,29,31,32,33,34,35,36,38] (by decide +kernel)
def tT191ahl:Shape:= ⟨6446967820480750934,124028895044586240000,192864580197413299200⟩
theorem fT191ahl:Front rootT191 vT191 tT191ahl 90 28 40:=
front93 [34] (by decide +kernel)
theorem gT191ahl:Back rootT191 tT191ahl 114 2 27:=
back93 [5,8,11,14,16,18,20,21,23,24,26] (by decide +kernel)
def tT191ahh:Shape:= ⟨2865873228782361600,124028895044586240000,192864580197413299200⟩
theorem fT191ahh:Front rootT191 vT191 tT191ahh 90 41 53:=
front93 [47] (by decide +kernel)
theorem gT191ahh:Back rootT191 tT191ahh 114 2 14:=
back93 [5,8,11] (by decide +kernel)
def tT191bll:Shape:= ⟨10744616949412290560,65854178338431262720,93684315578318653440⟩
theorem fT191bll:Front rootT191 vT191 tT191bll 114 2 14:=
front93 [] (by decide +kernel)
theorem gT191bll:Back rootT191 tT191bll 24 2 46:=
back93 [4,7,13,24,35,41,44] (by decide +kernel)
def tT191blh:Shape:= ⟨9312054722513675816,57309133620998080985,81605125680873771324⟩
theorem fT191blh:Front rootT191 vT191 tT191blh 114 15 27:=
front93 [] (by decide +kernel)
theorem gT191blh:Back rootT191 tT191blh 24 2 40:=
back93 [4,6,11,21,26,31,34,36,38] (by decide +kernel)
def tT191bhl:Shape:= ⟨6446967820480750934,40198552722181188267,57445451334516838400⟩
theorem fT191bhl:Front rootT191 vT191 tT191bhl 114 28 40:=
front93 [] (by decide +kernel)
theorem gT191bhl:Back rootT191 tT191bhl 24 2 27:=
back93 [5,8,14,18,21,24,26] (by decide +kernel)
def tT191bhh:Shape:= ⟨2865873228782361600,26957990879974656000,42441771964166323200⟩
theorem fT191bhh:Front rootT191 vT191 tT191bhh 114 41 53:=
front93 [47,50] (by decide +kernel)
theorem gT191bhh:Back rootT191 tT191bhh 24 2 14:=
back93 [5,8,11] (by decide +kernel)
theorem checkT191 (ha:Ray a):PairCheck rootT191 vT191 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT191 115 55 z ≤ dot vT191 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 115 at hb
  change x.j + y.j ≤ 55 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT191a :x.j ≤ 27
    · by_cases hT191al :x.j ≤ 14
      · exact pair fT191all gT191all hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT191alh gT191alh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT191ah :x.j ≤ 40
      · exact pair fT191ahl gT191ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT191ahh gT191ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT191b :x.j ≤ 27
    · by_cases hT191bl :x.j ≤ 14
      · exact pair fT191bll gT191bll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT191blh gT191blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT191bh :x.j ≤ 40
      · exact pair fT191bhl gT191bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT191bhh gT191bhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT191:Packing rootT191 vT191:=
  ⟨checkT191 (Or.inl rfl),checkT191 (Or.inr (Or.inl rfl)),checkT191 (Or.inr (Or.inr rfl))⟩
def Yhj:Pass86.Tag:=⟨rootT191,vT191,by decide,by decide,packT191⟩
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
def vT192:Shape:= ⟨505153056986825011200,3361693825961973504000,50782759337939558400⟩
def rootT192:Shape:= ⟨144,49,15⟩
def tT192all:Shape:= ⟨8595777129542272000,99345065675387699200,149409102263364172800⟩
theorem fT192all:Front rootT192 vT192 tT192all 90 2 13:=
front93 [] (by decide +kernel)
theorem gT192all:Back rootT192 tT192all 88 2 38:=
back93 [4,5,6,8,9,11,14,16,20,23,25,29,32,34,35,36] (by decide +kernel)
def tT192alh:Shape:= ⟨7879502737005325964,114321804628125081600,177822299374088601600⟩
theorem fT192alh:Front rootT192 vT192 tT192alh 90 14 24:=
front93 [] (by decide +kernel)
theorem gT192alh:Back rootT192 tT192alh 105 2 35:=
back93 [4,5,6,8,10,14,16,18,20,21,23,25,26,27,29,31,32,33] (by decide +kernel)
def tT192ahl:Shape:= ⟨5730710763630451200,133735985461047398400,207906861020737996800⟩
theorem fT192ahl:Front rootT192 vT192 tT192ahl 90 25 36:=
front93 [] (by decide +kernel)
theorem gT192ahl:Back rootT192 tT192ahl 123 2 24:=
back93 [4,5,6,7,10,13,16,19,22,23] (by decide +kernel)
def tT192ahh:Shape:= ⟨2865873228782361600,150993035090311680000,234648693595537459200⟩
theorem fT192ahh:Front rootT192 vT192 tT192ahh 90 37 47:=
front93 [42] (by decide +kernel)
theorem gT192ahh:Back rootT192 tT192ahh 139 2 12:=
back93 [4,5,6,7,10,11] (by decide +kernel)
def tT192bllllll:Shape:= ⟨10028334830112153600,68887868406808188343,98639320135399592229⟩
theorem fT192bllllll:Front rootT192 vT192 tT192bllllll 143 2 2:=
front93 [] (by decide +kernel)
theorem gT192bllllll:Back rootT192 tT192bllllll 53 2 44:=
back93 [4,7,10,12,15,18,23,26,29,32,34,37,38,39,41,42] (by decide +kernel)
def tT192blllllh:Shape:= ⟨10744616949412290560,70304540074524569600,100380349843933982720⟩
theorem fT192blllllh:Front rootT192 vT192 tT192blllllh 143 3 3:=
front93 [] (by decide +kernel)
theorem gT192blllllh:Back rootT192 tT192blllllh 53 2 45:=
back93 [4,7,10,12,15,18,23,26,29,32,34,37,40,41,42,43,44] (by decide +kernel)
def tT192bllllh:Shape:= ⟨10744616949412290560,70304540074524569600,100380349843933982720⟩
theorem fT192bllllh:Front rootT192 vT192 tT192bllllh 143 4 4:=
front93 [] (by decide +kernel)
theorem gT192bllllh:Back rootT192 tT192bllllh 53 2 45:=
back93 [4,7,10,12,15,18,23,26,29,32,34,37,40,41,42,43,44] (by decide +kernel)
def tT192blllh:Shape:= ⟨10028334830112153600,68887868406808188343,98639320135399592229⟩
theorem fT192blllh:Front rootT192 vT192 tT192blllh 143 5 7:=
front93 [] (by decide +kernel)
theorem gT192blllh:Back rootT192 tT192blllh 53 2 44:=
back93 [4,7,10,12,15,18,23,26,29,32,34,37,38,39,41,42] (by decide +kernel)
def tT192bllh:Shape:= ⟨9312054722513675816,67468579140718741662,96898337905514791385⟩
theorem fT192bllh:Front rootT192 vT192 tT192bllh 143 8 13:=
front93 [] (by decide +kernel)
theorem gT192bllh:Back rootT192 tT192bllh 53 2 41:=
back93 [4,6,8,9,11,14,16,19,21,26,29,31,34,35,36,38,39] (by decide +kernel)
def tT192blh:Shape:= ⟨7879502737005325964,64619292251559126110,93416567676584420073⟩
theorem fT192blh:Front rootT192 vT192 tT192blh 143 14 24:=
front93 [] (by decide +kernel)
theorem gT192blh:Back rootT192 tT192blh 53 2 35:=
back93 [4,6,8,10,14,16,18,20,21,23,25,27,29,31,32,33] (by decide +kernel)
def tT192bhl:Shape:= ⟨5730710763630451200,60298512856029043200,90911343505990348800⟩
theorem fT192bhl:Front rootT192 vT192 tT192bhl 143 25 36:=
front93 [] (by decide +kernel)
theorem gT192bhl:Back rootT192 tT192bhl 53 2 24:=
back93 [4,5,6,7,10,13,16,17,18,19,20,21,22,23] (by decide +kernel)
def tT192bhhl:Shape:= ⟨2865873228782361600,58236393333016166400,90911343505990348800⟩
theorem fT192bhhl:Front rootT192 vT192 tT192bhhl 143 37 42:=
front93 [39] (by decide +kernel)
theorem gT192bhhl:Back rootT192 tT192bhhl 53 2 12:=
back93 [4,5,6,7,8,9,10,11] (by decide +kernel)
def tT192bhhhll:Shape:= ⟨1433969331251712000,58236393333016166400,90911343505990348800⟩
theorem fT192bhhhll:Front rootT192 vT192 tT192bhhhll 143 43 44:=
front93 [] (by decide +kernel)
theorem gT192bhhhll:Back rootT192 tT192bhhhll 53 2 6:=
back93 [4,5] (by decide +kernel)
def tT192bhhhlha:Shape:= ⟨979771007352268800,58236393333016166400,90911343505990348800⟩
theorem fT192bhhhlha:Front rootT192 vT192 tT192bhhhlha 117 45 45:=
front93 [] (by decide +kernel)
theorem gT192bhhhlha:Back rootT192 tT192bhhhlha 53 2 4:=
back93 [] (by decide +kernel)
def tT192bhhhlhb:Shape:= ⟨979771007352268800,29115122083632691200,45784501036016256000⟩
theorem fT192bhhhlhb:Front rootT192 vT192 tT192bhhhlhb 143 45 45:=
front93 [] (by decide +kernel)
theorem gT192bhhhlhb:Back rootT192 tT192bhhhlhb 26 2 4:=
back93 [] (by decide +kernel)
def tT192bhhhh:Shape:= ⟨979771007352268800,58236393333016166400,90911343505990348800⟩
theorem fT192bhhhh:Front rootT192 vT192 tT192bhhhh 143 46 47:=
front93 [] (by decide +kernel)
theorem gT192bhhhh:Back rootT192 tT192bhhhh 53 2 3:=
back93 [] (by decide +kernel)
theorem checkT192 (ha:Ray a):PairCheck rootT192 vT192 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT192 144 49 z ≤ dot vT192 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 144 at hb
  change x.j + y.j ≤ 49 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT192a :x.j ≤ 24
    · by_cases hT192al :x.j ≤ 13
      · exact pair fT192all gT192all hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT192alh gT192alh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT192ah :x.j ≤ 36
      · exact pair fT192ahl gT192ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT192ahh gT192ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT192b :x.j ≤ 24
    · by_cases hT192bl :x.j ≤ 13
      · by_cases hT192bll :x.j ≤ 7
        · by_cases hT192blll :x.j ≤ 4
          · by_cases hT192bllll :x.j ≤ 3
            · by_cases hT192blllll :x.j ≤ 2
              · exact pair fT192bllllll gT192bllllll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
              · exact pair fT192blllllh gT192blllllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
            · exact pair fT192bllllh gT192bllllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
          · exact pair fT192blllh gT192blllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · exact pair fT192bllh gT192bllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT192blh gT192blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT192bh :x.j ≤ 36
      · exact pair fT192bhl gT192bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · by_cases hT192bhh :x.j ≤ 42
        · exact pair fT192bhhl gT192bhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · by_cases hT192bhhh :x.j ≤ 45
          · by_cases hT192bhhhl :x.j ≤ 44
            · exact pair fT192bhhhll gT192bhhhll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
            · by_cases hT192bhhhlh :x.b ≤ 117
              · exact pair fT192bhhhlha gT192bhhhlha hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
              · exact pair fT192bhhhlhb gT192bhhhlhb hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
          · exact pair fT192bhhhh gT192bhhhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT192:Packing rootT192 vT192:=
  ⟨checkT192 (Or.inl rfl),checkT192 (Or.inr (Or.inl rfl)),checkT192 (Or.inr (Or.inr rfl))⟩
def Yhk:Pass86.Tag:=⟨rootT192,vT192,by decide,by decide,packT192⟩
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
def vT193:Shape:= ⟨695901692145312460800,3701332991338042060800,91488065113329868800⟩
def rootT193:Shape:= ⟨133,57,17⟩
def tT193al:Shape:= ⟨12177185803092841412,122660708914166043106,178357236712832906542⟩
theorem fT193al:Front rootT193 vT193 tT193al 90 2 28:=
front93 [8,15] (by decide +kernel)
theorem gT193al:Back rootT193 tT193al 105 2 52:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,43,44,45,46,47,48,49,50,51] (by decide +kernel)
def tT193ah:Shape:= ⟨6446967820480750934,143443075877508556800,222949141844062694400⟩
theorem fT193ah:Front rootT193 vT193 tT193ah 90 29 55:=
front93 [35,42,49] (by decide +kernel)
theorem gT193ah:Back rootT193 tT193ah 132 2 28:=
back93 [5,8,10,12,14,15,17,19,22,25,26,27] (by decide +kernel)
def tT193b:Shape:= ⟨12177185803092841412,74395606915167292236,105763277025504623436⟩
theorem fT193b:Front rootT193 vT193 tT193b 132 2 55:=
front93 [8,15,28,35,42,46,49,50,51,52] (by decide +kernel)
theorem gT193b:Back rootT193 tT193b 42 2 55:=
back93 [5,8,12,15,22,28,35,42,46,49,50,51,52,54] (by decide +kernel)
theorem checkT193 (ha:Ray a):PairCheck rootT193 vT193 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT193 133 57 z ≤ dot vT193 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 133 at hb
  change x.j + y.j ≤ 57 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT193a :x.j ≤ 28
    · exact pair fT193al gT193al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT193ah gT193ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fT193b gT193b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT193:Packing rootT193 vT193:=
  ⟨checkT193 (Or.inl rfl),checkT193 (Or.inr (Or.inl rfl)),checkT193 (Or.inr (Or.inr rfl))⟩
def Yhl:Pass86.Tag:=⟨rootT193,vT193,by decide,by decide,packT193⟩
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
def vT194:Shape:= ⟨775410476692817203200,3820069200212804505600,89018084144837836800⟩
def rootT194:Shape:= ⟨129,60,18⟩
def tT194al:Shape:= ⟨12893472024686557867,125032125007176157867,181530952950266205867⟩
theorem fT194al:Front rootT194 vT194 tT194al 90 2 30:=
front93 [9,16] (by decide +kernel)
theorem gT194al:Back rootT194 tT194al 106 2 54:=
back93 [5,8,10,12,14,15,19,22,25,28,32,35,38,41,43,45,47,48,50,51,53] (by decide +kernel)
def tT194ah:Shape:= ⟨6446967820480750934,139128813470192486400,216263683700362828800⟩
theorem fT194ah:Front rootT194 vT194 tT194ah 90 31 58:=
front93 [37,44,51] (by decide +kernel)
theorem gT194ah:Back rootT194 tT194ah 128 2 29:=
back93 [5,8,10,12,14,15,17,19,22,26] (by decide +kernel)
def tT194b:Shape:= ⟨12893472024686557867,78665341832096494934,111802695877152486400⟩
theorem fT194b:Front rootT194 vT194 tT194b 128 2 58:=
front93 [9,16,30,37,44,48,51,53,55] (by decide +kernel)
theorem gT194b:Back rootT194 tT194b 38 2 58:=
back93 [5,9,16,23,30,37,44,48,51,53,55,57] (by decide +kernel)
theorem checkT194 (ha:Ray a):PairCheck rootT194 vT194 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT194 129 60 z ≤ dot vT194 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 129 at hb
  change x.j + y.j ≤ 60 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT194a :x.j ≤ 30
    · exact pair fT194al gT194al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT194ah gT194ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fT194b gT194b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT194:Packing rootT194 vT194:=
  ⟨checkT194 (Or.inl rfl),checkT194 (Or.inr (Or.inl rfl)),checkT194 (Or.inr (Or.inr rfl))⟩
def Yhm:Pass86.Tag:=⟨rootT194,vT194,by decide,by decide,packT194⟩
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
def vT195:Shape:= ⟨803131929706738176000,3605168219560047360000,41890833764457062400⟩
def rootT195:Shape:= ⟨118,61,19⟩
def tT195al:Shape:= ⟨12893472024686557867,120269020020781277867,174367999342727133867⟩
theorem fT195al:Front rootT195 vT195 tT195al 90 2 30:=
front93 [9,16,23] (by decide +kernel)
theorem gT195al:Back rootT195 tT195al 101 2 54:=
back93 [5,8,10,12,14,15,19,22,25,28,32,35,38,41,43,45,47,48,50,51,53] (by decide +kernel)
def tT195ahl:Shape:= ⟨7163232505033175040,127264591850073292800,197878673805188198400⟩
theorem fT195ahl:Front rootT195 vT195 tT195ahl 90 31 45:=
front93 [38] (by decide +kernel)
theorem gT195ahl:Back rootT195 tT195ahl 117 2 30:=
back93 [5,7,9,11,13,16,20,23,25,26,27,29] (by decide +kernel)
def tT195ahh:Shape:= ⟨3582031125505044480,127264591850073292800,197878673805188198400⟩
theorem fT195ahh:Front rootT195 vT195 tT195ahh 90 46 59:=
front93 [52,56] (by decide +kernel)
theorem gT195ahh:Back rootT195 tT195ahh 117 2 15:=
back93 [5,8,10,12,14] (by decide +kernel)
def tT195bll:Shape:= ⟨11460900703220025600,70125259891088832000,99723819503891059200⟩
theorem fT195bll:Front rootT195 vT195 tT195bll 117 2 16:=
front93 [] (by decide +kernel)
theorem gT195bll:Back rootT195 tT195bll 27 2 49:=
back93 [4,7,13,25,31,37,43,46,47,48] (by decide +kernel)
def tT195blh:Shape:= ⟨10028334830112153600,61582204858213346743,87644755305081940115⟩
theorem fT195blh:Front rootT195 vT195 tT195blh 117 17 30:=
front93 [] (by decide +kernel)
theorem gT195blh:Back rootT195 tT195blh 27 2 44:=
back93 [4,7,12,23,29,34,37,39,41,42] (by decide +kernel)
def tT195bhl:Shape:= ⟨7163232505033175040,44480040096376135680,63485612649506165760⟩
theorem fT195bhl:Front rootT195 vT195 tT195bhl 117 31 45:=
front93 [] (by decide +kernel)
theorem gT195bhl:Back rootT195 tT195bhl 27 2 30:=
back93 [5,9,13,16,23,25,27,29] (by decide +kernel)
def tT195bhh:Shape:= ⟨3582031125505044480,31228312650931015680,47455865571941222400⟩
theorem fT195bhh:Front rootT195 vT195 tT195bhh 117 46 59:=
front93 [52,56] (by decide +kernel)
theorem gT195bhh:Back rootT195 tT195bhh 27 2 15:=
back93 [5,8,10,11,12,14] (by decide +kernel)
theorem checkT195 (ha:Ray a):PairCheck rootT195 vT195 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT195 118 61 z ≤ dot vT195 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 118 at hb
  change x.j + y.j ≤ 61 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT195a :x.j ≤ 30
    · exact pair fT195al gT195al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT195ah :x.j ≤ 45
      · exact pair fT195ahl gT195ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT195ahh gT195ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT195b :x.j ≤ 30
    · by_cases hT195bl :x.j ≤ 16
      · exact pair fT195bll gT195bll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT195blh gT195blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT195bh :x.j ≤ 45
      · exact pair fT195bhl gT195bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT195bhh gT195bhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT195:Packing rootT195 vT195:=
  ⟨checkT195 (Or.inl rfl),checkT195 (Or.inr (Or.inl rfl)),checkT195 (Or.inr (Or.inr rfl))⟩
def Yhn:Pass86.Tag:=⟨rootT195,vT195,by decide,by decide,packT195⟩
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
def vT196:Shape:= ⟨645546951002450534400,2972457182242538956800,39816051130644480000⟩
def rootT196:Shape:= ⟨109,55,17⟩
def tT196all:Shape:= ⟨9312054722513675816,85550552704079745970,124117564031445362216⟩
theorem fT196all:Front rootT196 vT196 tT196all 90 2 14:=
front93 [] (by decide +kernel)
theorem gT196all:Back rootT196 tT196all 72 2 39:=
back93 [4,5,6,8,9,11,14,16,20,23,25,28,30,32,33,35,37,38] (by decide +kernel)
def tT196alh:Shape:= ⟨9312054722513675816,104584209086565013662,156094560407064038400⟩
theorem fT196alh:Front rootT196 vT196 tT196alh 90 15 27:=
front93 [21] (by decide +kernel)
theorem gT196alh:Back rootT196 tT196alh 92 2 40:=
back93 [4,5,6,8,9,11,14,16,19,21,23,24,26,29,31,32,33,34,35,36,38] (by decide +kernel)
def tT196ahl:Shape:= ⟨6446967820480750934,117557501433612134400,182836392981863500800⟩
theorem fT196ahl:Front rootT196 vT196 tT196ahl 90 28 40:=
front93 [31,34] (by decide +kernel)
theorem gT196ahl:Back rootT196 tT196ahl 108 2 27:=
back93 [5,8,11,14,16,18,20,21,23,24,26] (by decide +kernel)
def tT196ahh:Shape:= ⟨2865873228782361600,117557501433612134400,182836392981863500800⟩
theorem fT196ahh:Front rootT196 vT196 tT196ahh 90 41 53:=
front93 [47] (by decide +kernel)
theorem gT196ahh:Back rootT196 tT196ahh 108 2 14:=
back93 [5,8,11] (by decide +kernel)
def tT196bll:Shape:= ⟨10744616949412290560,65854178338431262720,93684315578318653440⟩
theorem fT196bll:Front rootT196 vT196 tT196bll 108 2 14:=
front93 [] (by decide +kernel)
theorem gT196bll:Back rootT196 tT196bll 18 2 45:=
back93 [7,12,23,29,34,40,43,44] (by decide +kernel)
def tT196blh:Shape:= ⟨9312054722513675816,57309133620998080985,81605125680873771324⟩
theorem fT196blh:Front rootT196 vT196 tT196blh 108 15 27:=
front93 [] (by decide +kernel)
theorem gT196blh:Back rootT196 tT196blh 18 2 40:=
back93 [4,6,11,21,26,31,34,36,38] (by decide +kernel)
def tT196bhl:Shape:= ⟨6446967820480750934,40198552722181188267,57445451334516838400⟩
theorem fT196bhl:Front rootT196 vT196 tT196bhl 108 28 40:=
front93 [] (by decide +kernel)
theorem gT196bhl:Back rootT196 tT196bhl 18 2 27:=
back93 [5,8,14,18,21,24,26] (by decide +kernel)
def tT196bhh:Shape:= ⟨2865873228782361600,21210330857970739200,32413584748616524800⟩
theorem fT196bhh:Front rootT196 vT196 tT196bhh 108 41 53:=
front93 [47] (by decide +kernel)
theorem gT196bhh:Back rootT196 tT196bhh 18 2 14:=
back93 [5,8,11] (by decide +kernel)
theorem checkT196 (ha:Ray a):PairCheck rootT196 vT196 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT196 109 55 z ≤ dot vT196 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 109 at hb
  change x.j + y.j ≤ 55 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT196a :x.j ≤ 27
    · by_cases hT196al :x.j ≤ 14
      · exact pair fT196all gT196all hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT196alh gT196alh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT196ah :x.j ≤ 40
      · exact pair fT196ahl gT196ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT196ahh gT196ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT196b :x.j ≤ 27
    · by_cases hT196bl :x.j ≤ 14
      · exact pair fT196bll gT196bll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT196blh gT196blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT196bh :x.j ≤ 40
      · exact pair fT196bhl gT196bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT196bhh gT196bhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT196:Packing rootT196 vT196:=
  ⟨checkT196 (Or.inl rfl),checkT196 (Or.inr (Or.inl rfl)),checkT196 (Or.inr (Or.inr rfl))⟩
def Yho:Pass86.Tag:=⟨rootT196,vT196,by decide,by decide,packT196⟩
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
def vT197:Shape:= ⟨483161965535791411200,3054094382864023603200,93464049888123494400⟩
def rootT197:Shape:= ⟨134,48,14⟩
def tT197al:Shape:= ⟨10028334830112153600,113628299458775522743,169465476694463769600⟩
theorem fT197al:Front rootT197 vT197 tT197al 90 2 24:=
front93 [7,13] (by decide +kernel)
theorem gT197al:Back rootT197 tT197al 100 2 46:=
back93 [4,5,6,7,10,13,16,19,22,24,26,27,29,30,32,33,35,38,41,44] (by decide +kernel)
def tT197ah:Shape:= ⟨5014464603497472000,144521641479337574400,224620506379987660800⟩
theorem fT197ah:Front rootT197 vT197 tT197ah 90 25 46:=
front93 [30,35,41] (by decide +kernel)
theorem gT197ah:Back rootT197 tT197ah 133 2 23:=
back93 [4,5,6,7,10,12,14,15,17,18,20,21] (by decide +kernel)
def tT197b:Shape:= ⟨10028334830112153600,61582204858213346743,87644755305081940115⟩
theorem fT197b:Front rootT197 vT197 tT197b 133 2 46:=
front93 [7,13,24,30,35,38,41,44] (by decide +kernel)
theorem gT197b:Back rootT197 tT197b 43 2 46:=
back93 [4,7,10,13,16,19,22,24,27,30,35,38,41,44] (by decide +kernel)
theorem checkT197 (ha:Ray a):PairCheck rootT197 vT197 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT197 134 48 z ≤ dot vT197 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 134 at hb
  change x.j + y.j ≤ 48 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT197a :x.j ≤ 24
    · exact pair fT197al gT197al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT197ah gT197ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fT197b gT197b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT197:Packing rootT197 vT197:=
  ⟨checkT197 (Or.inl rfl),checkT197 (Or.inr (Or.inl rfl)),checkT197 (Or.inr (Or.inr rfl))⟩
def Yhp:Pass86.Tag:=⟨rootT197,vT197,by decide,by decide,packT197⟩
end
end Koala6979.Solve12.Packs
