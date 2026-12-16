import ProximityPrize.SubmissionLower.Tray93_10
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
def vT162:Shape:= ⟨645546951002450534400,3244517691332367052800,43076423840921395200⟩
def rootT162:Shape:= ⟨120,55,17⟩
def tT162all:Shape:= ⟨9312054722513675816,91260649618825326277,132713109123844489847⟩
theorem fT162all:Front rootT162 vT162 tT162all 90 2 14:=
front93 [] (by decide +kernel)
theorem gT162all:Back rootT162 tT162all 78 2 39:=
back93 [4,5,6,8,9,11,14,16,20,23,25,28,30,32,33,35,37,38] (by decide +kernel)
def tT162alh:Shape:= ⟨9312054722513675816,109342623182186330585,164451383086688870400⟩
theorem fT162alh:Front rootT162 vT162 tT162alh 90 15 27:=
front93 [21] (by decide +kernel)
theorem gT162alh:Back rootT162 tT162alh 97 2 40:=
back93 [4,5,6,8,9,11,14,16,19,21,23,24,26,29,31,32,33,34,35,36,38] (by decide +kernel)
def tT162ahl:Shape:= ⟨6446967820480750934,127264591850073292800,197878673805188198400⟩
theorem fT162ahl:Front rootT162 vT162 tT162ahl 90 28 40:=
front93 [34] (by decide +kernel)
theorem gT162ahl:Back rootT162 tT162ahl 117 2 27:=
back93 [5,8,11,14,16,18,20,21,23,24,26] (by decide +kernel)
def tT162ahh:Shape:= ⟨2865873228782361600,129421723053731328000,201221402877038131200⟩
theorem fT162ahh:Front rootT162 vT162 tT162ahh 90 41 53:=
front93 [47] (by decide +kernel)
theorem gT162ahh:Back rootT162 tT162ahh 119 2 14:=
back93 [5,8,11] (by decide +kernel)
def tT162bll:Shape:= ⟨11460900703220025600,70125259891088832000,99723819503891059200⟩
theorem fT162bll:Front rootT162 vT162 tT162bll 119 2 14:=
front93 [] (by decide +kernel)
theorem gT162bll:Back rootT162 tT162bll 29 2 48:=
back93 [4,7,13,25,31,37,43,46,47] (by decide +kernel)
def tT162blh:Shape:= ⟨9312054722513675816,57309133620998080985,81605125680873771324⟩
theorem fT162blh:Front rootT162 vT162 tT162blh 119 15 27:=
front93 [] (by decide +kernel)
theorem gT162blh:Back rootT162 tT162blh 29 2 40:=
back93 [4,6,11,16,21,26,31,34,36,38] (by decide +kernel)
def tT162bhl:Shape:= ⟨6446967820480750934,40198552722181188267,57445451334516838400⟩
theorem fT162bhl:Front rootT162 vT162 tT162bhl 119 28 40:=
front93 [] (by decide +kernel)
theorem gT162bhl:Back rootT162 tT162bhl 29 2 27:=
back93 [5,8,11,14,16,18,20,21,23,24,26] (by decide +kernel)
def tT162bhh:Shape:= ⟨2865873228782361600,32350818889119744000,50798594643791155200⟩
theorem fT162bhh:Front rootT162 vT162 tT162bhh 119 41 53:=
front93 [47,50] (by decide +kernel)
theorem gT162bhh:Back rootT162 tT162bhh 29 2 14:=
back93 [5,8,11] (by decide +kernel)
theorem checkT162 (ha:Ray a):PairCheck rootT162 vT162 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT162 120 55 z ≤ dot vT162 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 120 at hb
  change x.j + y.j ≤ 55 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT162a :x.j ≤ 27
    · by_cases hT162al :x.j ≤ 14
      · exact pair fT162all gT162all hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT162alh gT162alh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT162ah :x.j ≤ 40
      · exact pair fT162ahl gT162ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT162ahh gT162ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT162b :x.j ≤ 27
    · by_cases hT162bl :x.j ≤ 14
      · exact pair fT162bll gT162bll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT162blh gT162blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT162bh :x.j ≤ 40
      · exact pair fT162bhl gT162bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT162bhh gT162bhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT162:Packing rootT162 vT162:=
  ⟨checkT162 (Or.inl rfl),checkT162 (Or.inr (Or.inl rfl)),checkT162 (Or.inr (Or.inr rfl))⟩
def Ygg:Pass86.Tag:=⟨rootT162,vT162,by decide,by decide,packT162⟩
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
def vT163:Shape:= ⟨596723600080359014400,3908474141641526476800,76544668304586086400⟩
def rootT163:Shape:= ⟨154,53,16⟩
def tT163al:Shape:= ⟨11460900703220025600,128858050306284499200,191193215661488332800⟩
theorem fT163al:Front rootT163 vT163 tT163al 90 2 26:=
front93 [8,14] (by decide +kernel)
theorem gT163al:Back rootT163 tT163al 113 2 50:=
back93 [5,8,11,14,17,20,23,26,29,32,35,38,41,44,47] (by decide +kernel)
def tT163ah:Shape:= ⟨5730710763630451200,162857256710430873600,253033703490712089600⟩
theorem fT163ah:Front rootT163 vT163 tT163ah 90 27 51:=
front93 [33,39,45] (by decide +kernel)
theorem gT163ah:Back rootT163 tT163ah 150 2 26:=
back93 [5,8,11,14,17,20,23] (by decide +kernel)
def tT163bl:Shape:= ⟨11460900703220025600,81242245837349779200,116447325757431772800⟩
theorem fT163bl:Front rootT163 vT163 tT163bl 153 2 26:=
front93 [8,14] (by decide +kernel)
theorem gT163bl:Back rootT163 tT163bl 63 2 51:=
back93 [5,8,11,14,17,20,23,26,28,30,33,36,38,39,41,42,44,45,47,48] (by decide +kernel)
def tT163bh:Shape:= ⟨5730710763630451200,69794232038790643200,107624988865240012800⟩
theorem fT163bh:Front rootT163 vT163 tT163bh 153 27 51:=
front93 [39,45,47,48] (by decide +kernel)
theorem gT163bh:Back rootT163 tT163bh 63 2 26:=
back93 [5,8,11,14,17,20,23] (by decide +kernel)
theorem checkT163 (ha:Ray a):PairCheck rootT163 vT163 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT163 154 53 z ≤ dot vT163 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 154 at hb
  change x.j + y.j ≤ 53 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT163a :x.j ≤ 26
    · exact pair fT163al gT163al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT163ah gT163ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT163b :x.j ≤ 26
    · exact pair fT163bl gT163bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT163bh gT163bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT163:Packing rootT163 vT163:=
  ⟨checkT163 (Or.inl rfl),checkT163 (Or.inr (Or.inl rfl)),checkT163 (Or.inr (Or.inr rfl))⟩
def Ygh:Pass86.Tag:=⟨rootT163,vT163,by decide,by decide,packT163⟩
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
def vT164:Shape:= ⟨695901692145312460800,3829442829284248012800,93958046081821900800⟩
def rootT164:Shape:= ⟨138,57,17⟩
def tT164al:Shape:= ⟨12177185803092841412,125518141447790808848,182836392981863500800⟩
theorem fT164al:Front rootT164 vT164 tT164al 90 2 28:=
front93 [8,15] (by decide +kernel)
theorem gT164al:Back rootT164 tT164al 108 2 52:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,43,44,45,46,47,48,49,50,51] (by decide +kernel)
def tT164ah:Shape:= ⟨6446967820480750934,148835903886653644800,231305964523687526400⟩
theorem fT164ah:Front rootT164 vT164 tT164ah 90 29 55:=
front93 [35,42,49] (by decide +kernel)
theorem gT164ah:Back rootT164 tT164ah 137 2 28:=
back93 [5,8,10,12,14,15,17,19,22,25,26,27] (by decide +kernel)
def tT164b:Shape:= ⟨12177185803092841412,74395606915167292236,105763277025504623436⟩
theorem fT164b:Front rootT164 vT164 tT164b 137 2 55:=
front93 [8,15,28,35,42,46,49,50,51,52] (by decide +kernel)
theorem gT164b:Back rootT164 tT164b 47 2 55:=
back93 [5,8,12,15,22,28,35,42,46,49,50,51,52,54] (by decide +kernel)
theorem checkT164 (ha:Ray a):PairCheck rootT164 vT164 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT164 138 57 z ≤ dot vT164 z):=by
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
  · by_cases hT164a :x.j ≤ 28
    · exact pair fT164al gT164al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT164ah gT164ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fT164b gT164b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT164:Packing rootT164 vT164:=
  ⟨checkT164 (Or.inl rfl),checkT164 (Or.inr (Or.inl rfl)),checkT164 (Or.inr (Or.inr rfl))⟩
def Ygi:Pass86.Tag:=⟨rootT164,vT164,by decide,by decide,packT164⟩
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
def vT165:Shape:= ⟨722190554768511590400,3215927591157792614400,40112448649760563200⟩
def rootT165:Shape:= ⟨111,58,18⟩
def tT165al:Shape:= ⟨12177185803092841412,114088411313291745883,165463920044140592189⟩
theorem fT165al:Front rootT165 vT165 tT165al 90 2 29:=
front93 [8,15,22] (by decide +kernel)
theorem gT165al:Back rootT165 tT165al 96 2 53:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,44,47,50] (by decide +kernel)
def tT165ah:Shape:= ⟨6446967820480750934,119714632637270169600,186179122053713433600⟩
theorem fT165ah:Front rootT165 vT165 tT165ah 90 30 56:=
front93 [33,36,43,50,53] (by decide +kernel)
theorem gT165ah:Back rootT165 tT165ah 110 2 28:=
back93 [5,8,10,12,14,15,17,19,22,25,26,27] (by decide +kernel)
def tT165bll:Shape:= ⟨10744616949412290560,65854178338431262720,93684315578318653440⟩
theorem fT165bll:Front rootT165 vT165 tT165bll 110 2 15:=
front93 [] (by decide +kernel)
theorem gT165bll:Back rootT165 tT165bll 20 2 46:=
back93 [7,13,24,35,41,44] (by decide +kernel)
def tT165blh:Shape:= ⟨10028334830112153600,61582204858213346743,87644755305081940115⟩
theorem fT165blh:Front rootT165 vT165 tT165blh 110 16 29:=
front93 [] (by decide +kernel)
theorem gT165blh:Back rootT165 tT165blh 20 2 42:=
back93 [4,7,12,22,32,37,40,41] (by decide +kernel)
def tT165bh:Shape:= ⟨6446967820480750934,40198552722181188267,57445451334516838400⟩
theorem fT165bh:Front rootT165 vT165 tT165bh 110 30 56:=
front93 [43,50,53] (by decide +kernel)
theorem gT165bh:Back rootT165 tT165bh 20 2 28:=
back93 [5,8,12,15,19,22,25,26,27] (by decide +kernel)
theorem checkT165 (ha:Ray a):PairCheck rootT165 vT165 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT165 111 58 z ≤ dot vT165 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 111 at hb
  change x.j + y.j ≤ 58 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT165a :x.j ≤ 29
    · exact pair fT165al gT165al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT165ah gT165ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT165b :x.j ≤ 29
    · by_cases hT165bl :x.j ≤ 15
      · exact pair fT165bll gT165bll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT165blh gT165blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT165bh gT165bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT165:Packing rootT165 vT165:=
  ⟨checkT165 (Or.inl rfl),checkT165 (Or.inr (Or.inl rfl)),checkT165 (Or.inr (Or.inr rfl))⟩
def Ygj:Pass86.Tag:=⟨rootT165,vT165,by decide,by decide,packT165⟩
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
def vT166:Shape:= ⟨573201118408555008000,3552273631840425523200,49893566780591308800⟩
def rootT166:Shape:= ⟨142,52,16⟩
def tT166all:Shape:= ⟨9312054722513675816,101729160629192223508,151080466799289139200⟩
theorem fT166all:Front rootT166 vT166 tT166all 90 2 14:=
front93 [] (by decide +kernel)
theorem gT166all:Back rootT166 tT166all 89 2 39:=
back93 [4,5,6,8,9,11,14,16,20,23,25,28,30,32,33,35,37,38] (by decide +kernel)
def tT166alh:Shape:= ⟨8595777129542272000,117421691623266841600,181165028445938534400⟩
theorem fT166alh:Front rootT166 vT166 tT166alh 90 15 26:=
front93 [] (by decide +kernel)
theorem gT166alh:Back rootT166 tT166alh 107 2 37:=
back93 [4,5,6,8,10,13,15,17,19,22,24,26,28,29,30,31,32,33,35] (by decide +kernel)
def tT166ah:Shape:= ⟨5730710763630451200,153150166293969715200,237991422667387392000⟩
theorem fT166ah:Front rootT166 vT166 tT166ah 90 27 50:=
front93 [32,38,44,47] (by decide +kernel)
theorem gT166ah:Back rootT166 tT166ah 141 2 25:=
back93 [4,5,6,7,10,13,16,19,22,23,24] (by decide +kernel)
def tT166bllll:Shape:= ⟨10744616949412290560,68400273785247518720,97515168268603965440⟩
theorem fT166bllll:Front rootT166 vT166 tT166bllll 141 2 5:=
front93 [] (by decide +kernel)
theorem gT166bllll:Back rootT166 tT166bllll 51 2 46:=
back93 [4,7,10,13,16,19,22,24,27,30,35,38,41,44] (by decide +kernel)
def tT166blllh:Shape:= ⟨10744616949412290560,68400273785247518720,97515168268603965440⟩
theorem fT166blllh:Front rootT166 vT166 tT166blllh 141 6 8:=
front93 [] (by decide +kernel)
theorem gT166blllh:Back rootT166 tT166blllh 51 2 46:=
back93 [4,7,10,13,16,19,22,24,27,30,35,38,41,44] (by decide +kernel)
def tT166bllh:Shape:= ⟨10028334830112153600,66984020276937237943,95774138503363408458⟩
theorem fT166bllh:Front rootT166 vT166 tT166bllh 141 9 14:=
front93 [] (by decide +kernel)
theorem gT166bllh:Back rootT166 tT166bllh 51 2 43:=
back93 [4,7,10,12,17,20,22,25,28,31,33,35,36,38,41] (by decide +kernel)
def tT166blh:Shape:= ⟨8595777129542272000,64143215145307264000,92292233250140377600⟩
theorem fT166blh:Front rootT166 vT166 tT166blh 141 15 26:=
front93 [] (by decide +kernel)
theorem gT166blh:Back rootT166 tT166blh 51 2 37:=
back93 [4,6,8,10,13,15,19,22,24,26,28,31,32,33,35] (by decide +kernel)
def tT166bhl:Shape:= ⟨5730710763630451200,58399369019476723200,87568614434140416000⟩
theorem fT166bhl:Front rootT166 vT166 tT166bhl 141 27 38:=
front93 [] (by decide +kernel)
theorem gT166bhl:Back rootT166 tT166bhl 51 2 25:=
back93 [4,5,6,7,10,13,16,17,18,19,20,21,22,23,24] (by decide +kernel)
def tT166bhhl:Shape:= ⟨2865873228782361600,56079262129358131200,87568614434140416000⟩
theorem fT166bhhl:Front rootT166 vT166 tT166bhhl 141 39 44:=
front93 [] (by decide +kernel)
theorem gT166bhhl:Back rootT166 tT166bhhl 51 2 13:=
back93 [4,5,6,7,8,9,10,11,12] (by decide +kernel)
def tT166bhhhl:Shape:= ⟨1433969331251712000,56079262129358131200,87568614434140416000⟩
theorem fT166bhhhl:Front rootT166 vT166 tT166bhhhl 141 45 47:=
front93 [] (by decide +kernel)
theorem gT166bhhhl:Back rootT166 tT166bhhhl 51 2 7:=
back93 [4,5,6] (by decide +kernel)
def tT166bhhhhlla:Shape:= ⟨979771007352268800,56079262129358131200,87568614434140416000⟩
theorem fT166bhhhhlla:Front rootT166 vT166 tT166bhhhhlla 116 48 48:=
front93 [] (by decide +kernel)
theorem gT166bhhhhlla:Back rootT166 tT166bhhhhlla 51 2 4:=
back93 [] (by decide +kernel)
def tT166bhhhhllb:Shape:= ⟨979771007352268800,28036556481803673600,44113136500091289600⟩
theorem fT166bhhhhllb:Front rootT166 vT166 tT166bhhhhllb 141 48 48:=
front93 [] (by decide +kernel)
theorem gT166bhhhhllb:Back rootT166 tT166bhhhhllb 25 2 4:=
back93 [] (by decide +kernel)
def tT166bhhhhlh:Shape:= ⟨979771007352268800,56079262129358131200,87568614434140416000⟩
theorem fT166bhhhhlh:Front rootT166 vT166 tT166bhhhhlh 141 49 49:=
front93 [] (by decide +kernel)
theorem gT166bhhhhlh:Back rootT166 tT166bhhhhlh 51 2 3:=
back93 [] (by decide +kernel)
def tT166bhhhhh:Shape:= ⟨979771007352268800,56079262129358131200,87568614434140416000⟩
theorem fT166bhhhhh:Front rootT166 vT166 tT166bhhhhh 141 50 50:=
front93 [] (by decide +kernel)
theorem gT166bhhhhh:Back rootT166 tT166bhhhhh 51 2 2:=
back93 [] (by decide +kernel)
theorem checkT166 (ha:Ray a):PairCheck rootT166 vT166 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT166 142 52 z ≤ dot vT166 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 142 at hb
  change x.j + y.j ≤ 52 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT166a :x.j ≤ 26
    · by_cases hT166al :x.j ≤ 14
      · exact pair fT166all gT166all hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT166alh gT166alh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT166ah gT166ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT166b :x.j ≤ 26
    · by_cases hT166bl :x.j ≤ 14
      · by_cases hT166bll :x.j ≤ 8
        · by_cases hT166blll :x.j ≤ 5
          · exact pair fT166bllll gT166bllll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
          · exact pair fT166blllh gT166blllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · exact pair fT166bllh gT166bllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT166blh gT166blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT166bh :x.j ≤ 38
      · exact pair fT166bhl gT166bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · by_cases hT166bhh :x.j ≤ 44
        · exact pair fT166bhhl gT166bhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · by_cases hT166bhhh :x.j ≤ 47
          · exact pair fT166bhhhl gT166bhhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
          · by_cases hT166bhhhh :x.j ≤ 49
            · by_cases hT166bhhhhl :x.j ≤ 48
              · by_cases hT166bhhhhll :x.b ≤ 116
                · exact pair fT166bhhhhlla gT166bhhhhlla hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
                · exact pair fT166bhhhhllb gT166bhhhhllb hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
              · exact pair fT166bhhhhlh gT166bhhhhlh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
            · exact pair fT166bhhhhh gT166bhhhhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT166:Packing rootT166 vT166:=
  ⟨checkT166 (Or.inl rfl),checkT166 (Or.inr (Or.inl rfl)),checkT166 (Or.inr (Or.inr rfl))⟩
def Ygk:Pass86.Tag:=⟨rootT166,vT166,by decide,by decide,packT166⟩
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
def vT167:Shape:= ⟨695901692145312460800,3112027736785494681600,80126152658266521600⟩
def rootT167:Shape:= ⟨110,57,17⟩
def tT167al:Shape:= ⟨12177185803092841412,112183456290875235389,162598738562208966777⟩
theorem fT167al:Front rootT167 vT167 tT167al 90 2 28:=
front93 [8,15,22] (by decide +kernel)
theorem gT167al:Back rootT167 tT167al 94 2 52:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,43,44,45,46,47,48,49,50,51] (by decide +kernel)
def tT167ah:Shape:= ⟨6446967820480750934,118636067035441152000,184507757517788467200⟩
theorem fT167ah:Front rootT167 vT167 tT167ah 90 29 55:=
front93 [35,39,42,49] (by decide +kernel)
theorem gT167ah:Back rootT167 tT167ah 109 2 28:=
back93 [5,8,10,12,14,15,17,19,22,25,26,27] (by decide +kernel)
def tT167b:Shape:= ⟨12177185803092841412,74395606915167292236,105763277025504623436⟩
theorem fT167b:Front rootT167 vT167 tT167b 109 2 55:=
front93 [8,15,28,35,42,46,49,50,51,52] (by decide +kernel)
theorem gT167b:Back rootT167 tT167b 19 2 55:=
back93 [8,15,28,35,42,46,49,50,51,52,54] (by decide +kernel)
theorem checkT167 (ha:Ray a):PairCheck rootT167 vT167 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT167 110 57 z ≤ dot vT167 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 110 at hb
  change x.j + y.j ≤ 57 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT167a :x.j ≤ 28
    · exact pair fT167al gT167al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT167ah gT167ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fT167b gT167b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT167:Packing rootT167 vT167:=
  ⟨checkT167 (Or.inl rfl),checkT167 (Or.inr (Or.inl rfl)),checkT167 (Or.inr (Or.inr rfl))⟩
def Ygl:Pass86.Tag:=⟨rootT167,vT167,by decide,by decide,packT167⟩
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
def vT168:Shape:= ⟨645546951002450534400,3838104256619264716800,50189964299707392000⟩
def rootT168:Shape:= ⟨144,55,17⟩
def tT168all:Shape:= ⟨9312054722513675816,102680843448316486893,152751831335214105600⟩
theorem fT168all:Front rootT168 vT168 tT168all 90 2 14:=
front93 [] (by decide +kernel)
theorem gT168all:Back rootT168 tT168all 90 2 39:=
back93 [4,5,6,8,9,11,14,16,20,23,25,28,30,32,33,35,37,38] (by decide +kernel)
def tT168alh:Shape:= ⟨9312054722513675816,120762817011677491200,184507757517788467200⟩
theorem fT168alh:Front rootT168 vT168 tT168alh 90 15 27:=
front93 [] (by decide +kernel)
theorem gT168alh:Back rootT168 tT168alh 109 2 40:=
back93 [4,5,6,8,9,11,14,16,19,21,23,24,26,29,31,32,33,34,35,36,38] (by decide +kernel)
def tT168ahl:Shape:= ⟨6446967820480750934,140207379072021504000,217935048236287795200⟩
theorem fT168ahl:Front rootT168 vT168 tT168ahl 90 28 40:=
front93 [] (by decide +kernel)
theorem gT168ahl:Back rootT168 tT168ahl 129 2 27:=
back93 [5,8,11,14,16,18,20,21,23,24,26] (by decide +kernel)
def tT168ahh:Shape:= ⟨2865873228782361600,155307297497627750400,241334151739237324800⟩
theorem fT168ahh:Front rootT168 vT168 tT168ahh 90 41 53:=
front93 [47] (by decide +kernel)
theorem gT168ahh:Back rootT168 tT168ahh 143 2 14:=
back93 [5,8,11] (by decide +kernel)
def tT168blll:Shape:= ⟨11460900703220025600,71719084943562835200,102121418128871164800⟩
theorem fT168blll:Front rootT168 vT168 tT168blll 143 2 8:=
front93 [] (by decide +kernel)
theorem gT168blll:Back rootT168 tT168blll 53 2 50:=
back93 [5,8,11,14,20,26,32,35,38,41,44,47] (by decide +kernel)
def tT168bllh:Shape:= ⟨10744616949412290560,70304540074524569600,100380349843933982720⟩
theorem fT168bllh:Front rootT168 vT168 tT168bllh 143 9 14:=
front93 [] (by decide +kernel)
theorem gT168bllh:Back rootT168 tT168bllh 53 2 46:=
back93 [4,7,10,13,16,19,22,24,27,30,35,38,41,44] (by decide +kernel)
def tT168blh:Shape:= ⟨9312054722513675816,67468579140718741662,96898337905514791385⟩
theorem fT168blh:Front rootT168 vT168 tT168blh 143 15 27:=
front93 [] (by decide +kernel)
theorem gT168blh:Back rootT168 tT168blh 53 2 40:=
back93 [4,6,8,9,11,14,16,19,21,26,29,31,34,35,36,38] (by decide +kernel)
def tT168bhl:Shape:= ⟨6446967820480750934,61747795436809864534,90911343505990348800⟩
theorem fT168bhl:Front rootT168 vT168 tT168bhl 143 28 40:=
front93 [] (by decide +kernel)
theorem gT168bhl:Back rootT168 tT168bhl 53 2 27:=
back93 [5,8,11,14,16,18,20,21,23,24,26] (by decide +kernel)
def tT168bhhl:Shape:= ⟨2865873228782361600,58236393333016166400,90911343505990348800⟩
theorem fT168bhhl:Front rootT168 vT168 tT168bhhl 143 41 47:=
front93 [] (by decide +kernel)
theorem gT168bhhl:Back rootT168 tT168bhhl 53 2 14:=
back93 [5,8,11] (by decide +kernel)
def tT168bhhhl:Shape:= ⟨1433969331251712000,58236393333016166400,90911343505990348800⟩
theorem fT168bhhhl:Front rootT168 vT168 tT168bhhhl 143 48 50:=
front93 [] (by decide +kernel)
theorem gT168bhhhl:Back rootT168 tT168bhhhl 53 2 7:=
back93 [4,5,6] (by decide +kernel)
def tT168bhhhhlla:Shape:= ⟨979771007352268800,58236393333016166400,90911343505990348800⟩
theorem fT168bhhhhlla:Front rootT168 vT168 tT168bhhhhlla 117 51 51:=
front93 [] (by decide +kernel)
theorem gT168bhhhhlla:Back rootT168 tT168bhhhhlla 53 2 4:=
back93 [] (by decide +kernel)
def tT168bhhhhllb:Shape:= ⟨979771007352268800,29115122083632691200,45784501036016256000⟩
theorem fT168bhhhhllb:Front rootT168 vT168 tT168bhhhhllb 143 51 51:=
front93 [] (by decide +kernel)
theorem gT168bhhhhllb:Back rootT168 tT168bhhhhllb 26 2 4:=
back93 [] (by decide +kernel)
def tT168bhhhhlh:Shape:= ⟨979771007352268800,58236393333016166400,90911343505990348800⟩
theorem fT168bhhhhlh:Front rootT168 vT168 tT168bhhhhlh 143 52 52:=
front93 [] (by decide +kernel)
theorem gT168bhhhhlh:Back rootT168 tT168bhhhhlh 53 2 3:=
back93 [] (by decide +kernel)
def tT168bhhhhh:Shape:= ⟨979771007352268800,58236393333016166400,90911343505990348800⟩
theorem fT168bhhhhh:Front rootT168 vT168 tT168bhhhhh 143 53 53:=
front93 [] (by decide +kernel)
theorem gT168bhhhhh:Back rootT168 tT168bhhhhh 53 2 2:=
back93 [] (by decide +kernel)
theorem checkT168 (ha:Ray a):PairCheck rootT168 vT168 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT168 144 55 z ≤ dot vT168 z):=by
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
  · by_cases hT168a :x.j ≤ 27
    · by_cases hT168al :x.j ≤ 14
      · exact pair fT168all gT168all hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT168alh gT168alh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT168ah :x.j ≤ 40
      · exact pair fT168ahl gT168ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT168ahh gT168ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT168b :x.j ≤ 27
    · by_cases hT168bl :x.j ≤ 14
      · by_cases hT168bll :x.j ≤ 8
        · exact pair fT168blll gT168blll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · exact pair fT168bllh gT168bllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT168blh gT168blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT168bh :x.j ≤ 40
      · exact pair fT168bhl gT168bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · by_cases hT168bhh :x.j ≤ 47
        · exact pair fT168bhhl gT168bhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · by_cases hT168bhhh :x.j ≤ 50
          · exact pair fT168bhhhl gT168bhhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
          · by_cases hT168bhhhh :x.j ≤ 52
            · by_cases hT168bhhhhl :x.j ≤ 51
              · by_cases hT168bhhhhll :x.b ≤ 117
                · exact pair fT168bhhhhlla gT168bhhhhlla hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
                · exact pair fT168bhhhhllb gT168bhhhhllb hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
              · exact pair fT168bhhhhlh gT168bhhhhlh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
            · exact pair fT168bhhhhh gT168bhhhhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT168:Packing rootT168 vT168:=
  ⟨checkT168 (Or.inl rfl),checkT168 (Or.inr (Or.inl rfl)),checkT168 (Or.inr (Or.inr rfl))⟩
def Ygm:Pass86.Tag:=⟨rootT168,vT168,by decide,by decide,packT168⟩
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
def vT169:Shape:= ⟨573201118408555008000,3272671433885638809600,46336796551198310400⟩
def rootT169:Shape:= ⟨130,52,16⟩
def tT169all:Shape:= ⟨9312054722513675816,96019063714446643200,141052279583739340800⟩
theorem fT169all:Front rootT169 vT169 tT169all 90 2 14:=
front93 [] (by decide +kernel)
theorem gT169all:Back rootT169 tT169all 83 2 39:=
back93 [4,5,6,8,9,11,14,16,20,23,25,28,30,32,33,35,37,38] (by decide +kernel)
def tT169alh:Shape:= ⟨8595777129542272000,111713283429199744000,171136841230388736000⟩
theorem fT169alh:Front rootT169 vT169 tT169alh 90 15 26:=
front93 [] (by decide +kernel)
theorem gT169alh:Back rootT169 tT169alh 101 2 37:=
back93 [4,5,6,8,10,13,15,17,19,22,24,26,28,29,30,31,32,33,35] (by decide +kernel)
def tT169ah:Shape:= ⟨5730710763630451200,140207379072021504000,217935048236287795200⟩
theorem fT169ah:Front rootT169 vT169 tT169ah 90 27 50:=
front93 [32,38,44,47] (by decide +kernel)
theorem gT169ah:Back rootT169 tT169ah 129 2 25:=
back93 [4,5,6,7,10,13,16,19,22,23,24] (by decide +kernel)
def tT169blll:Shape:= ⟨10744616949412290560,65854178338431262720,93684315578318653440⟩
theorem fT169blll:Front rootT169 vT169 tT169blll 129 2 8:=
front93 [] (by decide +kernel)
theorem gT169blll:Back rootT169 tT169blll 39 2 45:=
back93 [4,7,12,18,23,29,34,40,43,44] (by decide +kernel)
def tT169bllh:Shape:= ⟨10028334830112153600,61582204858213346743,87644755305081940115⟩
theorem fT169bllh:Front rootT169 vT169 tT169bllh 129 9 14:=
front93 [] (by decide +kernel)
theorem gT169bllh:Back rootT169 tT169bllh 39 2 43:=
back93 [4,7,10,12,17,22,28,33,38,41] (by decide +kernel)
def tT169blh:Shape:= ⟨8595777129542272000,53034690187536128000,75565409367951283200⟩
theorem fT169blh:Front rootT169 vT169 tT169blh 129 15 26:=
front93 [] (by decide +kernel)
theorem gT169blh:Back rootT169 tT169blh 39 2 37:=
back93 [4,6,8,10,13,15,19,22,24,28,31,32,33,35] (by decide +kernel)
def tT169bh:Shape:= ⟨5730710763630451200,47004506000162803200,68138486203246598400⟩
theorem fT169bh:Front rootT169 vT169 tT169bh 129 27 50:=
front93 [38,44,47] (by decide +kernel)
theorem gT169bh:Back rootT169 tT169bh 39 2 25:=
back93 [4,5,6,7,10,13,16,17,18,19,20,21,22,23,24] (by decide +kernel)
theorem checkT169 (ha:Ray a):PairCheck rootT169 vT169 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT169 130 52 z ≤ dot vT169 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 130 at hb
  change x.j + y.j ≤ 52 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT169a :x.j ≤ 26
    · by_cases hT169al :x.j ≤ 14
      · exact pair fT169all gT169all hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT169alh gT169alh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT169ah gT169ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT169b :x.j ≤ 26
    · by_cases hT169bl :x.j ≤ 14
      · by_cases hT169bll :x.j ≤ 8
        · exact pair fT169blll gT169blll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · exact pair fT169bllh gT169bllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT169blh gT169blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT169bh gT169bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT169:Packing rootT169 vT169:=
  ⟨checkT169 (Or.inl rfl),checkT169 (Or.inr (Or.inl rfl)),checkT169 (Or.inr (Or.inr rfl))⟩
def Ygn:Pass86.Tag:=⟨rootT169,vT169,by decide,by decide,packT169⟩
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
def vT170:Shape:= ⟨645546951002450534400,3986500897940989132800,51968349414403891200⟩
def rootT170:Shape:= ⟨150,55,17⟩
def tT170all:Shape:= ⟨9312054722513675816,105535891905689277047,157765924942989004800⟩
theorem fT170all:Front rootT170 vT170 tT170all 90 2 14:=
front93 [] (by decide +kernel)
theorem gT170all:Back rootT170 tT170all 93 2 39:=
back93 [4,5,6,8,9,11,14,16,20,23,25,28,30,32,33,35,37,38] (by decide +kernel)
def tT170alh:Shape:= ⟨9312054722513675816,123617865469050281354,189521851125563366400⟩
theorem fT170alh:Front rootT170 vT170 tT170alh 90 15 27:=
front93 [] (by decide +kernel)
theorem gT170alh:Back rootT170 tT170alh 112 2 40:=
back93 [4,5,6,8,9,11,14,16,19,21,23,24,26,29,31,32,33,34,35,36,38] (by decide +kernel)
def tT170ahl:Shape:= ⟨6446967820480750934,143443075877508556800,222949141844062694400⟩
theorem fT170ahl:Front rootT170 vT170 tT170ahl 90 28 40:=
front93 [] (by decide +kernel)
theorem gT170ahl:Back rootT170 tT170ahl 132 2 27:=
back93 [5,8,11,14,16,18,20,21,23,24,26] (by decide +kernel)
def tT170ahh:Shape:= ⟨2865873228782361600,161778691108601856000,251362338954787123200⟩
theorem fT170ahh:Front rootT170 vT170 tT170ahh 90 41 53:=
front93 [47] (by decide +kernel)
theorem gT170ahh:Back rootT170 tT170ahh 149 2 14:=
back93 [5,8,11] (by decide +kernel)
def tT170bllll:Shape:= ⟨11460900703220025600,77432981479835001600,110716962706007529600⟩
theorem fT170bllll:Front rootT170 vT170 tT170bllll 149 2 5:=
front93 [] (by decide +kernel)
theorem gT170bllll:Back rootT170 tT170bllll 59 2 49:=
back93 [4,7,10,13,16,19,22,25,28,31,34,37,40,43,44,45,46,47,48] (by decide +kernel)
def tT170blllh:Shape:= ⟨11460900703220025600,77432981479835001600,110716962706007529600⟩
theorem fT170blllh:Front rootT170 vT170 tT170blllh 149 6 8:=
front93 [] (by decide +kernel)
theorem gT170blllh:Back rootT170 tT170blllh 59 2 49:=
back93 [4,7,10,13,16,19,22,25,28,31,34,37,40,43,44,45,46,47,48] (by decide +kernel)
def tT170bllh:Shape:= ⟨10744616949412290560,76017338942355722240,108975894569924034560⟩
theorem fT170bllh:Front rootT170 vT170 tT170bllh 149 9 14:=
front93 [] (by decide +kernel)
theorem gT170bllh:Back rootT170 tT170bllh 59 2 46:=
back93 [4,7,10,13,16,19,22,24,27,30,35,38,41,44] (by decide +kernel)
def tT170blh:Shape:= ⟨9312054722513675816,73178676055464321970,105493882997913919016⟩
theorem fT170blh:Front rootT170 vT170 tT170blh 149 15 27:=
front93 [] (by decide +kernel)
theorem gT170blh:Back rootT170 tT170blh 59 2 40:=
back93 [4,6,8,9,11,14,16,19,21,23,24,26,29,31,34,35,36,38] (by decide +kernel)
def tT170bhl:Shape:= ⟨6446967820480750934,67448885841270203734,100939530721540147200⟩
theorem fT170bhl:Front rootT170 vT170 tT170bhl 149 28 40:=
front93 [] (by decide +kernel)
theorem gT170bhl:Back rootT170 tT170bhl 59 2 27:=
back93 [5,8,11,14,16,18,20,21,23,24,26] (by decide +kernel)
def tT170bhhl:Shape:= ⟨2865873228782361600,64707786943990272000,100939530721540147200⟩
theorem fT170bhhl:Front rootT170 vT170 tT170bhhl 149 41 47:=
front93 [] (by decide +kernel)
theorem gT170bhhl:Back rootT170 tT170bhhl 59 2 14:=
back93 [5,8,11] (by decide +kernel)
def tT170bhhhl:Shape:= ⟨1433969331251712000,64707786943990272000,100939530721540147200⟩
theorem fT170bhhhl:Front rootT170 vT170 tT170bhhhl 149 48 50:=
front93 [] (by decide +kernel)
theorem gT170bhhhl:Back rootT170 tT170bhhhl 59 2 7:=
back93 [4,5,6] (by decide +kernel)
def tT170bhhhhlla:Shape:= ⟨979771007352268800,64707786943990272000,100939530721540147200⟩
theorem fT170bhhhhlla:Front rootT170 vT170 tT170bhhhhlla 120 51 51:=
front93 [] (by decide +kernel)
theorem gT170bhhhhlla:Back rootT170 tT170bhhhhlla 59 2 4:=
back93 [] (by decide +kernel)
def tT170bhhhhllb:Shape:= ⟨979771007352268800,32350818889119744000,50798594643791155200⟩
theorem fT170bhhhhllb:Front rootT170 vT170 tT170bhhhhllb 149 51 51:=
front93 [] (by decide +kernel)
theorem gT170bhhhhllb:Back rootT170 tT170bhhhhllb 29 2 4:=
back93 [] (by decide +kernel)
def tT170bhhhhlh:Shape:= ⟨979771007352268800,64707786943990272000,100939530721540147200⟩
theorem fT170bhhhhlh:Front rootT170 vT170 tT170bhhhhlh 149 52 52:=
front93 [] (by decide +kernel)
theorem gT170bhhhhlh:Back rootT170 tT170bhhhhlh 59 2 3:=
back93 [] (by decide +kernel)
def tT170bhhhhh:Shape:= ⟨979771007352268800,64707786943990272000,100939530721540147200⟩
theorem fT170bhhhhh:Front rootT170 vT170 tT170bhhhhh 149 53 53:=
front93 [] (by decide +kernel)
theorem gT170bhhhhh:Back rootT170 tT170bhhhhh 59 2 2:=
back93 [] (by decide +kernel)
theorem checkT170 (ha:Ray a):PairCheck rootT170 vT170 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT170 150 55 z ≤ dot vT170 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 150 at hb
  change x.j + y.j ≤ 55 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT170a :x.j ≤ 27
    · by_cases hT170al :x.j ≤ 14
      · exact pair fT170all gT170all hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT170alh gT170alh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT170ah :x.j ≤ 40
      · exact pair fT170ahl gT170ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT170ahh gT170ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT170b :x.j ≤ 27
    · by_cases hT170bl :x.j ≤ 14
      · by_cases hT170bll :x.j ≤ 8
        · by_cases hT170blll :x.j ≤ 5
          · exact pair fT170bllll gT170bllll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
          · exact pair fT170blllh gT170blllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · exact pair fT170bllh gT170bllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT170blh gT170blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT170bh :x.j ≤ 40
      · exact pair fT170bhl gT170bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · by_cases hT170bhh :x.j ≤ 47
        · exact pair fT170bhhl gT170bhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · by_cases hT170bhhh :x.j ≤ 50
          · exact pair fT170bhhhl gT170bhhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
          · by_cases hT170bhhhh :x.j ≤ 52
            · by_cases hT170bhhhhl :x.j ≤ 51
              · by_cases hT170bhhhhll :x.b ≤ 120
                · exact pair fT170bhhhhlla gT170bhhhhlla hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
                · exact pair fT170bhhhhllb gT170bhhhhllb hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
              · exact pair fT170bhhhhlh gT170bhhhhlh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
            · exact pair fT170bhhhhh gT170bhhhhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT170:Packing rootT170 vT170:=
  ⟨checkT170 (Or.inl rfl),checkT170 (Or.inr (Or.inl rfl)),checkT170 (Or.inr (Or.inr rfl))⟩
def Ygo:Pass86.Tag:=⟨rootT170,vT170,by decide,by decide,packT170⟩
end
end Koala6979.Solve12.Packs
