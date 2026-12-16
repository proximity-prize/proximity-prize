import ProximityPrize.SubmissionLower.Tray93_19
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
def vT243:Shape:= ⟨645546951002450534400,2997189955796159692800,40112448649760563200⟩
def rootT243:Shape:= ⟨110,55,17⟩
def tT243all:Shape:= ⟨9312054722513675816,86502235523204009354,125550154880178550154⟩
theorem fT243all:Front rootT243 vT243 tT243all 90 2 14:=
front93 [] (by decide +kernel)
theorem gT243all:Back rootT243 tT243all 73 2 39:=
back93 [4,5,6,8,9,11,14,16,20,23,25,28,30,32,33,35,37,38] (by decide +kernel)
def tT243alh:Shape:= ⟨9312054722513675816,104584209086565013662,156094560407064038400⟩
theorem fT243alh:Front rootT243 vT243 tT243alh 90 15 27:=
front93 [21] (by decide +kernel)
theorem gT243alh:Back rootT243 tT243alh 92 2 40:=
back93 [4,5,6,8,9,11,14,16,19,21,23,24,26,29,31,32,33,34,35,36,38] (by decide +kernel)
def tT243ahl:Shape:= ⟨6446967820480750934,118636067035441152000,184507757517788467200⟩
theorem fT243ahl:Front rootT243 vT243 tT243ahl 90 28 40:=
front93 [31,34] (by decide +kernel)
theorem gT243ahl:Back rootT243 tT243ahl 109 2 27:=
back93 [5,8,11,14,16,18,20,21,23,24,26] (by decide +kernel)
def tT243ahh:Shape:= ⟨2865873228782361600,118636067035441152000,184507757517788467200⟩
theorem fT243ahh:Front rootT243 vT243 tT243ahh 90 41 53:=
front93 [47] (by decide +kernel)
theorem gT243ahh:Back rootT243 tT243ahh 109 2 14:=
back93 [5,8,11] (by decide +kernel)
def tT243bll:Shape:= ⟨10744616949412290560,65854178338431262720,93684315578318653440⟩
theorem fT243bll:Front rootT243 vT243 tT243bll 109 2 14:=
front93 [] (by decide +kernel)
theorem gT243bll:Back rootT243 tT243bll 19 2 45:=
back93 [7,12,23,29,34,40,43,44] (by decide +kernel)
def tT243blh:Shape:= ⟨9312054722513675816,57309133620998080985,81605125680873771324⟩
theorem fT243blh:Front rootT243 vT243 tT243blh 109 15 27:=
front93 [] (by decide +kernel)
theorem gT243blh:Back rootT243 tT243blh 19 2 40:=
back93 [4,6,11,21,26,31,34,36,38] (by decide +kernel)
def tT243bhl:Shape:= ⟨6446967820480750934,40198552722181188267,57445451334516838400⟩
theorem fT243bhl:Front rootT243 vT243 tT243bhl 109 28 40:=
front93 [] (by decide +kernel)
theorem gT243bhl:Back rootT243 tT243bhl 19 2 27:=
back93 [5,8,14,18,21,24,26] (by decide +kernel)
def tT243bhh:Shape:= ⟨2865873228782361600,22154414434041830400,34084949284541491200⟩
theorem fT243bhh:Front rootT243 vT243 tT243bhh 109 41 53:=
front93 [47] (by decide +kernel)
theorem gT243bhh:Back rootT243 tT243bhh 19 2 14:=
back93 [5,8,11] (by decide +kernel)
theorem checkT243 (ha:Ray a):PairCheck rootT243 vT243 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT243 110 55 z ≤ dot vT243 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 110 at hb
  change x.j + y.j ≤ 55 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT243a :x.j ≤ 27
    · by_cases hT243al :x.j ≤ 14
      · exact pair fT243all gT243all hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT243alh gT243alh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT243ah :x.j ≤ 40
      · exact pair fT243ahl gT243ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT243ahh gT243ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT243b :x.j ≤ 27
    · by_cases hT243bl :x.j ≤ 14
      · exact pair fT243bll gT243bll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT243blh gT243blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT243bh :x.j ≤ 40
      · exact pair fT243bhl gT243bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT243bhh gT243bhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT243:Packing rootT243 vT243:=
  ⟨checkT243 (Or.inl rfl),checkT243 (Or.inr (Or.inl rfl)),checkT243 (Or.inr (Or.inr rfl))⟩
def Yjj:Pass86.Tag:=⟨rootT243,vT243,by decide,by decide,packT243⟩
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
def vT244:Shape:= ⟨722190554768511590400,3556077322434246144000,43965616398269644800⟩
def rootT244:Shape:= ⟨124,58,18⟩
def tT244al:Shape:= ⟨12177185803092841412,119803276380541277365,174059464489935468424⟩
theorem fT244al:Front rootT244 vT244 tT244al 90 2 29:=
front93 [8,15] (by decide +kernel)
theorem gT244al:Back rootT244 tT244al 102 2 53:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,44,47,50] (by decide +kernel)
def tT244ah:Shape:= ⟨6446967820480750934,133735985461047398400,207906861020737996800⟩
theorem fT244ah:Front rootT244 vT244 tT244ah 90 30 56:=
front93 [36,43,50,53] (by decide +kernel)
theorem gT244ah:Back rootT244 tT244ah 123 2 28:=
back93 [5,8,10,12,14,15,17,19,22,25,26,27] (by decide +kernel)
def tT244bll:Shape:= ⟨11460900703220025600,70125259891088832000,99723819503891059200⟩
theorem fT244bll:Front rootT244 vT244 tT244bll 123 2 15:=
front93 [] (by decide +kernel)
theorem gT244bll:Back rootT244 tT244bll 33 2 50:=
back93 [5,8,14,26,32,38,44,47] (by decide +kernel)
def tT244blh:Shape:= ⟨10028334830112153600,61582204858213346743,87644755305081940115⟩
theorem fT244blh:Front rootT244 vT244 tT244blh 123 16 29:=
front93 [] (by decide +kernel)
theorem gT244blh:Back rootT244 tT244blh 33 2 42:=
back93 [4,7,12,17,22,32,37,40,41] (by decide +kernel)
def tT244bh:Shape:= ⟨6446967820480750934,42744160755275400534,61283379250926370134⟩
theorem fT244bh:Front rootT244 vT244 tT244bh 123 30 56:=
front93 [43,50,53] (by decide +kernel)
theorem gT244bh:Back rootT244 tT244bh 33 2 28:=
back93 [5,8,10,12,14,15,17,19,22,23,24,25,26,27] (by decide +kernel)
theorem checkT244 (ha:Ray a):PairCheck rootT244 vT244 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT244 124 58 z ≤ dot vT244 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 124 at hb
  change x.j + y.j ≤ 58 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT244a :x.j ≤ 29
    · exact pair fT244al gT244al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT244ah gT244ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT244b :x.j ≤ 29
    · by_cases hT244bl :x.j ≤ 15
      · exact pair fT244bll gT244bll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT244blh gT244blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT244bh gT244bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT244:Packing rootT244 vT244:=
  ⟨checkT244 (Or.inl rfl),checkT244 (Or.inr (Or.inl rfl)),checkT244 (Or.inr (Or.inr rfl))⟩
def Yjk:Pass86.Tag:=⟨rootT244,vT244,by decide,by decide,packT244⟩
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
def vT245:Shape:= ⟨803131929706738176000,3494776402219789670400,40705243687992729600⟩
def rootT245:Shape:= ⟨114,61,19⟩
def tT245al:Shape:= ⟨12893472024686557867,118363778026223325867,171502817899711505067⟩
theorem fT245al:Front rootT245 vT245 tT245al 90 2 30:=
front93 [9,16,23] (by decide +kernel)
theorem gT245al:Back rootT245 tT245al 99 2 54:=
back93 [5,8,10,12,14,15,19,22,25,28,32,35,38,41,43,45,47,48,50,51,53] (by decide +kernel)
def tT245ahl:Shape:= ⟨7163232505033175040,122950329442757222400,191193215661488332800⟩
theorem fT245ahl:Front rootT245 vT245 tT245ahl 90 31 45:=
front93 [38] (by decide +kernel)
theorem gT245ahl:Back rootT245 tT245ahl 113 2 30:=
back93 [5,7,9,11,13,16,20,23,25,26,27,29] (by decide +kernel)
def tT245ahh:Shape:= ⟨3582031125505044480,122950329442757222400,191193215661488332800⟩
theorem fT245ahh:Front rootT245 vT245 tT245ahh 90 46 59:=
front93 [52,56] (by decide +kernel)
theorem gT245ahh:Back rootT245 tT245ahh 113 2 15:=
back93 [5,8,10,12,14] (by decide +kernel)
def tT245bll:Shape:= ⟨11460900703220025600,70125259891088832000,99723819503891059200⟩
theorem fT245bll:Front rootT245 vT245 tT245bll 113 2 16:=
front93 [] (by decide +kernel)
theorem gT245bll:Back rootT245 tT245bll 23 2 48:=
back93 [4,7,13,25,31,37,43,46,47] (by decide +kernel)
def tT245blh:Shape:= ⟨10028334830112153600,61582204858213346743,87644755305081940115⟩
theorem fT245blh:Front rootT245 vT245 tT245blh 113 17 30:=
front93 [] (by decide +kernel)
theorem gT245blh:Back rootT245 tT245blh 23 2 44:=
back93 [4,7,12,23,29,34,37,39,41,42] (by decide +kernel)
def tT245bhl:Shape:= ⟨7163232505033175040,44480040096376135680,63485612649506165760⟩
theorem fT245bhl:Front rootT245 vT245 tT245bhl 113 31 45:=
front93 [] (by decide +kernel)
theorem gT245bhl:Back rootT245 tT245bhl 23 2 30:=
back93 [5,9,16,23,25,27,29] (by decide +kernel)
def tT245bhh:Shape:= ⟨3582031125505044480,27443196999118540800,40770407428241356800⟩
theorem fT245bhh:Front rootT245 vT245 tT245bhh 113 46 59:=
front93 [52,56] (by decide +kernel)
theorem gT245bhh:Back rootT245 tT245bhh 23 2 15:=
back93 [5,8,10,11,12,14] (by decide +kernel)
theorem checkT245 (ha:Ray a):PairCheck rootT245 vT245 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT245 114 61 z ≤ dot vT245 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 114 at hb
  change x.j + y.j ≤ 61 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT245a :x.j ≤ 30
    · exact pair fT245al gT245al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT245ah :x.j ≤ 45
      · exact pair fT245ahl gT245ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT245ahh gT245ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT245b :x.j ≤ 30
    · by_cases hT245bl :x.j ≤ 16
      · exact pair fT245bll gT245bll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT245blh gT245blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT245bh :x.j ≤ 45
      · exact pair fT245bhl gT245bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT245bhh gT245bhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT245:Packing rootT245 vT245:=
  ⟨checkT245 (Or.inl rfl),checkT245 (Or.inr (Or.inl rfl)),checkT245 (Or.inr (Or.inr rfl))⟩
def Yjl:Pass86.Tag:=⟨rootT245,vT245,by decide,by decide,packT245⟩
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
def vT246:Shape:= ⟨596723600080359014400,3077406835316707276800,62712778330332518400⟩
def rootT246:Shape:= ⟨119,53,16⟩
def tT246al:Shape:= ⟨11460900703220025600,111716360697468000000,162290230168825718400⟩
theorem fT246al:Front rootT246 vT246 tT246al 90 2 26:=
front93 [8,14] (by decide +kernel)
theorem gT246al:Back rootT246 tT246al 95 2 50:=
back93 [5,8,11,14,17,20,23,26,29,32,35,38,41,44,47] (by decide +kernel)
def tT246ah:Shape:= ⟨5730710763630451200,128343157451902310400,199550038341113164800⟩
theorem fT246ah:Front rootT246 vT246 tT246ah 90 27 51:=
front93 [30,33,39,45] (by decide +kernel)
theorem gT246ah:Back rootT246 tT246ah 118 2 26:=
back93 [5,8,11,14,17,20,23] (by decide +kernel)
def tT246bl:Shape:= ⟨11460900703220025600,70125259891088832000,99723819503891059200⟩
theorem fT246bl:Front rootT246 vT246 tT246bl 118 2 26:=
front93 [8,14] (by decide +kernel)
theorem gT246bl:Back rootT246 tT246bl 28 2 51:=
back93 [5,8,14,26,33,39,42,45,47,48] (by decide +kernel)
def tT246bh:Shape:= ⟨5730710763630451200,36559214899125043200,52379983718353536000⟩
theorem fT246bh:Front rootT246 vT246 tT246bh 118 27 51:=
front93 [39,45] (by decide +kernel)
theorem gT246bh:Back rootT246 tT246bh 28 2 26:=
back93 [5,8,11,14,17,20,23] (by decide +kernel)
theorem checkT246 (ha:Ray a):PairCheck rootT246 vT246 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT246 119 53 z ≤ dot vT246 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 119 at hb
  change x.j + y.j ≤ 53 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT246a :x.j ≤ 26
    · exact pair fT246al gT246al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT246ah gT246ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT246b :x.j ≤ 26
    · exact pair fT246bl gT246bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT246bh gT246bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT246:Packing rootT246 vT246:=
  ⟨checkT246 (Or.inl rfl),checkT246 (Or.inr (Or.inl rfl)),checkT246 (Or.inr (Or.inr rfl))⟩
def Yjm:Pass86.Tag:=⟨rootT246,vT246,by decide,by decide,packT246⟩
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
def vT247:Shape:= ⟨722190554768511590400,3477581230601218406400,43076423840921395200⟩
def rootT247:Shape:= ⟨121,58,18⟩
def tT247al:Shape:= ⟨12177185803092841412,118850798869333022118,172626873748969655718⟩
theorem fT247al:Front rootT247 vT247 tT247al 90 2 29:=
front93 [8,15] (by decide +kernel)
theorem gT247al:Back rootT247 tT247al 101 2 53:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,44,47,50] (by decide +kernel)
def tT247ah:Shape:= ⟨6446967820480750934,130500288655560345600,202892767412963097600⟩
theorem fT247ah:Front rootT247 vT247 tT247ah 90 30 56:=
front93 [36,43,50,53] (by decide +kernel)
theorem gT247ah:Back rootT247 tT247ah 120 2 28:=
back93 [5,8,10,12,14,15,17,19,22,25,26,27] (by decide +kernel)
def tT247bll:Shape:= ⟨11460900703220025600,70125259891088832000,99723819503891059200⟩
theorem fT247bll:Front rootT247 vT247 tT247bll 120 2 15:=
front93 [] (by decide +kernel)
theorem gT247bll:Back rootT247 tT247bll 30 2 49:=
back93 [4,7,13,25,31,37,43,46,47,48] (by decide +kernel)
def tT247blh:Shape:= ⟨10028334830112153600,61582204858213346743,87644755305081940115⟩
theorem fT247blh:Front rootT247 vT247 tT247blh 120 16 29:=
front93 [] (by decide +kernel)
theorem gT247blh:Back rootT247 tT247blh 30 2 42:=
back93 [4,7,12,22,32,37,40,41] (by decide +kernel)
def tT247bh:Shape:= ⟨6446967820480750934,40198552722181188267,57445451334516838400⟩
theorem fT247bh:Front rootT247 vT247 tT247bh 120 30 56:=
front93 [43,50,53] (by decide +kernel)
theorem gT247bh:Back rootT247 tT247bh 30 2 28:=
back93 [5,8,10,12,14,15,17,19,22,23,24,25,26,27] (by decide +kernel)
theorem checkT247 (ha:Ray a):PairCheck rootT247 vT247 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT247 121 58 z ≤ dot vT247 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 121 at hb
  change x.j + y.j ≤ 58 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT247a :x.j ≤ 29
    · exact pair fT247al gT247al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT247ah gT247ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT247b :x.j ≤ 29
    · by_cases hT247bl :x.j ≤ 15
      · exact pair fT247bll gT247bll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT247blh gT247blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT247bh gT247bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT247:Packing rootT247 vT247:=
  ⟨checkT247 (Or.inl rfl),checkT247 (Or.inr (Or.inl rfl)),checkT247 (Or.inr (Or.inr rfl))⟩
def Yjn:Pass86.Tag:=⟨rootT247,vT247,by decide,by decide,packT247⟩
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
def vT248:Shape:= ⟨645546951002450534400,4159630312816334284800,54043132048216473600⟩
def rootT248:Shape:= ⟨157,55,17⟩
def tT248all:Shape:= ⟨9312054722513675816,108390940363062067200,162780018550763904000⟩
theorem fT248all:Front rootT248 vT248 tT248all 90 2 14:=
front93 [] (by decide +kernel)
theorem gT248all:Back rootT248 tT248all 96 2 39:=
back93 [4,5,6,8,9,11,14,16,20,23,25,28,30,32,33,35,37,38] (by decide +kernel)
def tT248alh:Shape:= ⟨9312054722513675816,127424596745547334893,196207309269263232000⟩
theorem fT248alh:Front rootT248 vT248 tT248alh 90 15 27:=
front93 [] (by decide +kernel)
theorem gT248alh:Back rootT248 tT248alh 116 2 40:=
back93 [4,5,6,8,9,11,14,16,19,21,23,24,26,29,31,32,33,34,35,36,38] (by decide +kernel)
def tT248ahl:Shape:= ⟨6446967820480750934,146678772682995609600,227963235451837593600⟩
theorem fT248ahl:Front rootT248 vT248 tT248ahl 90 28 40:=
front93 [] (by decide +kernel)
theorem gT248ahl:Back rootT248 tT248ahl 135 2 27:=
back93 [5,8,11,14,16,18,20,21,23,24,26] (by decide +kernel)
def tT248ahh:Shape:= ⟨2865873228782361600,168250084719575961600,261390526170336921600⟩
theorem fT248ahh:Front rootT248 vT248 tT248ahh 90 41 53:=
front93 [47] (by decide +kernel)
theorem gT248ahh:Back rootT248 tT248ahh 155 2 14:=
back93 [5,8,11] (by decide +kernel)
def tT248blllll:Shape:= ⟨11460900703220025600,84099194105485862400,120745098045999955200⟩
theorem fT248blllll:Front rootT248 vT248 tT248blllll 156 2 3:=
front93 [] (by decide +kernel)
theorem gT248blllll:Back rootT248 tT248blllll 66 2 49:=
back93 [4,7,10,13,16,19,22,25,28,31,34,37,40,43,44,45,46,47,48] (by decide +kernel)
def tT248bllllh:Shape:= ⟨12177185803092841412,85514085977044088471,122486197815166211012⟩
theorem fT248bllllh:Front rootT248 vT248 tT248bllllh 156 4 5:=
front93 [] (by decide +kernel)
theorem gT248bllllh:Back rootT248 tT248bllllh 66 2 51:=
back93 [5,8,11,14,17,20,26,28,30,33,36,39,41,42,44,45,47,48,50] (by decide +kernel)
def tT248blllh:Shape:= ⟨11460900703220025600,84099194105485862400,120745098045999955200⟩
theorem fT248blllh:Front rootT248 vT248 tT248blllh 156 6 8:=
front93 [] (by decide +kernel)
theorem gT248blllh:Back rootT248 tT248blllh 66 2 49:=
back93 [4,7,10,13,16,19,22,25,28,31,34,37,40,43,44,45,46,47,48] (by decide +kernel)
def tT248bllh:Shape:= ⟨10744616949412290560,82682270954825400320,119004030083579095040⟩
theorem fT248bllh:Front rootT248 vT248 tT248bllh 156 9 14:=
front93 [] (by decide +kernel)
theorem gT248bllh:Back rootT248 tT248bllh 66 2 46:=
back93 [4,7,10,13,16,19,22,24,27,30,32,33,35,38,41,44] (by decide +kernel)
def tT248blh:Shape:= ⟨9312054722513675816,79840455789334165662,115522018939046234585⟩
theorem fT248blh:Front rootT248 vT248 tT248blh 156 15 27:=
front93 [] (by decide +kernel)
theorem gT248blh:Back rootT248 tT248blh 66 2 40:=
back93 [4,5,6,8,9,11,14,16,19,21,23,24,26,29,31,32,33,34,35,36,38] (by decide +kernel)
def tT248bhl:Shape:= ⟨6446967820480750934,74100157979807266134,112639082473014912000⟩
theorem fT248bhl:Front rootT248 vT248 tT248bhl 156 28 40:=
front93 [] (by decide +kernel)
theorem gT248bhl:Back rootT248 tT248bhl 66 2 27:=
back93 [5,8,11,14,16,18,20,21,23,24,26] (by decide +kernel)
def tT248bhhl:Shape:= ⟨2865873228782361600,72257746156793395200,112639082473014912000⟩
theorem fT248bhhl:Front rootT248 vT248 tT248bhhl 156 41 47:=
front93 [] (by decide +kernel)
theorem gT248bhhl:Back rootT248 tT248bhhl 66 2 14:=
back93 [5,8,11] (by decide +kernel)
def tT248bhhhl:Shape:= ⟨1433969331251712000,72257746156793395200,112639082473014912000⟩
theorem fT248bhhhl:Front rootT248 vT248 tT248bhhhl 156 48 50:=
front93 [] (by decide +kernel)
theorem gT248bhhhl:Back rootT248 tT248bhhhl 66 2 7:=
back93 [4,5,6] (by decide +kernel)
def tT248bhhhhlla:Shape:= ⟨979771007352268800,72257746156793395200,112639082473014912000⟩
theorem fT248bhhhhlla:Front rootT248 vT248 tT248bhhhhlla 123 51 51:=
front93 [] (by decide +kernel)
theorem gT248bhhhhlla:Back rootT248 tT248bhhhhlla 66 2 4:=
back93 [] (by decide +kernel)
def tT248bhhhhllb:Shape:= ⟨979771007352268800,36665081296435814400,57484052787491020800⟩
theorem fT248bhhhhllb:Front rootT248 vT248 tT248bhhhhllb 156 51 51:=
front93 [] (by decide +kernel)
theorem gT248bhhhhllb:Back rootT248 tT248bhhhhllb 33 2 4:=
back93 [] (by decide +kernel)
def tT248bhhhhlh:Shape:= ⟨979771007352268800,72257746156793395200,112639082473014912000⟩
theorem fT248bhhhhlh:Front rootT248 vT248 tT248bhhhhlh 156 52 52:=
front93 [] (by decide +kernel)
theorem gT248bhhhhlh:Back rootT248 tT248bhhhhlh 66 2 3:=
back93 [] (by decide +kernel)
def tT248bhhhhh:Shape:= ⟨979771007352268800,72257746156793395200,112639082473014912000⟩
theorem fT248bhhhhh:Front rootT248 vT248 tT248bhhhhh 156 53 53:=
front93 [] (by decide +kernel)
theorem gT248bhhhhh:Back rootT248 tT248bhhhhh 66 2 2:=
back93 [] (by decide +kernel)
theorem checkT248 (ha:Ray a):PairCheck rootT248 vT248 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT248 157 55 z ≤ dot vT248 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 157 at hb
  change x.j + y.j ≤ 55 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT248a :x.j ≤ 27
    · by_cases hT248al :x.j ≤ 14
      · exact pair fT248all gT248all hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT248alh gT248alh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT248ah :x.j ≤ 40
      · exact pair fT248ahl gT248ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT248ahh gT248ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT248b :x.j ≤ 27
    · by_cases hT248bl :x.j ≤ 14
      · by_cases hT248bll :x.j ≤ 8
        · by_cases hT248blll :x.j ≤ 5
          · by_cases hT248bllll :x.j ≤ 3
            · exact pair fT248blllll gT248blllll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
            · exact pair fT248bllllh gT248bllllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
          · exact pair fT248blllh gT248blllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · exact pair fT248bllh gT248bllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT248blh gT248blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT248bh :x.j ≤ 40
      · exact pair fT248bhl gT248bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · by_cases hT248bhh :x.j ≤ 47
        · exact pair fT248bhhl gT248bhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · by_cases hT248bhhh :x.j ≤ 50
          · exact pair fT248bhhhl gT248bhhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
          · by_cases hT248bhhhh :x.j ≤ 52
            · by_cases hT248bhhhhl :x.j ≤ 51
              · by_cases hT248bhhhhll :x.b ≤ 123
                · exact pair fT248bhhhhlla gT248bhhhhlla hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
                · exact pair fT248bhhhhllb gT248bhhhhllb hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
              · exact pair fT248bhhhhlh gT248bhhhhlh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
            · exact pair fT248bhhhhh gT248bhhhhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT248:Packing rootT248 vT248:=
  ⟨checkT248 (Or.inl rfl),checkT248 (Or.inr (Or.inl rfl)),checkT248 (Or.inr (Or.inr rfl))⟩
def Yjo:Pass86.Tag:=⟨rootT248,vT248,by decide,by decide,packT248⟩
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
def vT249:Shape:= ⟨830952182550707712000,4060505643291521280000,66664746894404966400⟩
def rootT249:Shape:= ⟨132,62,19⟩
def tT249al:Shape:= ⟨12893472024686557867,127889987999013085867,185828725114789649067⟩
theorem fT249al:Front rootT249 vT249 tT249al 90 2 31:=
front93 [9,16] (by decide +kernel)
theorem gT249al:Back rootT249 tT249al 109 2 54:=
back93 [5,8,10,12,14,15,19,22,25,28,32,35,38,41,43,45,47,48,50,51,53] (by decide +kernel)
def tT249ah:Shape:= ⟨7163232505033175040,142364510275679539200,221277777308137728000⟩
theorem fT249ah:Front rootT249 vT249 tT249ah 90 32 60:=
front93 [39,46,53,55,57] (by decide +kernel)
theorem gT249ah:Back rootT249 tT249ah 131 2 30:=
back93 [5,7,9,11,13,16,20,23,25,27,29] (by decide +kernel)
def tT249bl:Shape:= ⟨13609759190887348548,82934561290373691285,117842082164618706190⟩
theorem fT249bl:Front rootT249 vT249 tT249bl 131 2 31:=
front93 [5,9,16] (by decide +kernel)
theorem gT249bl:Back rootT249 tT249bl 41 2 60:=
back93 [5,9,16,24,31,39,46,53,55,56,57] (by decide +kernel)
def tT249bh:Shape:= ⟨7163232505033175040,51779117916486727680,74484726690067599360⟩
theorem fT249bh:Front rootT249 vT249 tT249bh 131 32 60:=
front93 [46,53,55,57] (by decide +kernel)
theorem gT249bh:Back rootT249 tT249bh 41 2 30:=
back93 [5,7,9,11,13,16,20,23,25,26,27,29] (by decide +kernel)
theorem checkT249 (ha:Ray a):PairCheck rootT249 vT249 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT249 132 62 z ≤ dot vT249 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 132 at hb
  change x.j + y.j ≤ 62 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT249a :x.j ≤ 31
    · exact pair fT249al gT249al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT249ah gT249ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT249b :x.j ≤ 31
    · exact pair fT249bl gT249bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT249bh gT249bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT249:Packing rootT249 vT249:=
  ⟨checkT249 (Or.inl rfl),checkT249 (Or.inr (Or.inl rfl)),checkT249 (Or.inr (Or.inr rfl))⟩
def Yjp:Pass86.Tag:=⟨rootT249,vT249,by decide,by decide,packT249⟩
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
def vT250:Shape:= ⟨722190554768511590400,3582242686378588723200,44262013917385728000⟩
def rootT250:Shape:= ⟨125,58,18⟩
def tT250al:Shape:= ⟨12177185803092841412,120755753891749532612,175492055230901281130⟩
theorem fT250al:Front rootT250 vT250 tT250al 90 2 29:=
front93 [8,15] (by decide +kernel)
theorem gT250al:Back rootT250 tT250al 103 2 53:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,44,47,50] (by decide +kernel)
def tT250ah:Shape:= ⟨6446967820480750934,134814551062876416000,209578225556662963200⟩
theorem fT250ah:Front rootT250 vT250 tT250ah 90 30 56:=
front93 [36,43,50,53] (by decide +kernel)
theorem gT250ah:Back rootT250 tT250ah 124 2 28:=
back93 [5,8,10,12,14,15,17,19,22,25,26,27] (by decide +kernel)
def tT250bll:Shape:= ⟨11460900703220025600,70125259891088832000,99723819503891059200⟩
theorem fT250bll:Front rootT250 vT250 tT250bll 124 2 15:=
front93 [] (by decide +kernel)
theorem gT250bll:Back rootT250 tT250bll 34 2 50:=
back93 [5,8,14,26,32,38,44,47] (by decide +kernel)
def tT250blh:Shape:= ⟨10028334830112153600,61582204858213346743,87644755305081940115⟩
theorem fT250blh:Front rootT250 vT250 tT250blh 124 16 29:=
front93 [] (by decide +kernel)
theorem gT250blh:Back rootT250 tT250blh 34 2 42:=
back93 [4,7,12,17,22,32,37,40,41] (by decide +kernel)
def tT250bh:Shape:= ⟨6446967820480750934,43694342489352123734,62715970303220155734⟩
theorem fT250bh:Front rootT250 vT250 tT250bh 124 30 56:=
front93 [43,50,53] (by decide +kernel)
theorem gT250bh:Back rootT250 tT250bh 34 2 28:=
back93 [5,8,10,12,14,15,17,19,22,23,24,25,26,27] (by decide +kernel)
theorem checkT250 (ha:Ray a):PairCheck rootT250 vT250 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT250 125 58 z ≤ dot vT250 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 125 at hb
  change x.j + y.j ≤ 58 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT250a :x.j ≤ 29
    · exact pair fT250al gT250al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT250ah gT250ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT250b :x.j ≤ 29
    · by_cases hT250bl :x.j ≤ 15
      · exact pair fT250bll gT250bll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT250blh gT250blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT250bh gT250bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT250:Packing rootT250 vT250:=
  ⟨checkT250 (Or.inl rfl),checkT250 (Or.inr (Or.inl rfl)),checkT250 (Or.inr (Or.inr rfl))⟩
def Yjq:Pass86.Tag:=⟨rootT250,vT250,by decide,by decide,packT250⟩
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
def vT251:Shape:= ⟨803131929706738176000,4515900712617173299200,51671951895287808000⟩
def rootT251:Shape:= ⟨151,61,19⟩
def tT251al:Shape:= ⟨12893472024686557867,135510955977244893867,197878673805188198400⟩
theorem fT251al:Front rootT251 vT251 tT251al 90 2 30:=
front93 [9,16] (by decide +kernel)
theorem gT251al:Back rootT251 tT251al 117 2 54:=
back93 [5,8,10,12,14,15,17,19,22,25,28,32,35,38,41,43,45,47,48,50,51,53] (by decide +kernel)
def tT251ahl:Shape:= ⟨7163232505033175040,152071600692140697600,236320058131462425600⟩
theorem fT251ahl:Front rootT251 vT251 tT251ahl 90 31 45:=
front93 [] (by decide +kernel)
theorem gT251ahl:Back rootT251 tT251ahl 140 2 30:=
back93 [5,7,9,11,13,16,20,23,25,27,29] (by decide +kernel)
def tT251ahh:Shape:= ⟨3582031125505044480,162857256710430873600,253033703490712089600⟩
theorem fT251ahh:Front rootT251 vT251 tT251ahh 90 46 59:=
front93 [52,56] (by decide +kernel)
theorem gT251ahh:Back rootT251 tT251ahh 150 2 15:=
back93 [5,8,10,12,14] (by decide +kernel)
def tT251blll:Shape:= ⟨12177185803092841412,79799220909794556989,113890653369371334777⟩
theorem fT251blll:Front rootT251 vT251 tT251blll 150 2 9:=
front93 [] (by decide +kernel)
theorem gT251blll:Back rootT251 tT251blll 60 2 53:=
back93 [5,8,11,14,18,21,24,27,31,34,37,40,44,47,50] (by decide +kernel)
def tT251bllh:Shape:= ⟨12177185803092841412,79799220909794556989,113890653369371334777⟩
theorem fT251bllh:Front rootT251 vT251 tT251bllh 150 10 16:=
front93 [] (by decide +kernel)
theorem gT251bllh:Back rootT251 tT251bllh 60 2 51:=
back93 [5,8,11,14,20,26,30,33,36,39,41,42,44,45,47,48,50] (by decide +kernel)
def tT251blh:Shape:= ⟨10028334830112153600,75551336861356514743,108667455847526235429⟩
theorem fT251blh:Front rootT251 vT251 tT251blh 150 17 30:=
front93 [] (by decide +kernel)
theorem gT251blh:Back rootT251 tT251blh 60 2 44:=
back93 [4,7,10,12,15,18,23,26,29,32,34,37,38,39,41,42] (by decide +kernel)
def tT251bhl:Shape:= ⟨7163232505033175040,69841840064113029120,102610895257465113600⟩
theorem fT251bhl:Front rootT251 vT251 tT251bhl 150 31 45:=
front93 [] (by decide +kernel)
theorem gT251bhl:Back rootT251 tT251bhl 60 2 30:=
back93 [5,7,9,11,13,16,20,23,25,26,27,29] (by decide +kernel)
def tT251bhhl:Shape:= ⟨3582031125505044480,65786352545819289600,102610895257465113600⟩
theorem fT251bhhl:Front rootT251 vT251 tT251bhhl 150 46 52:=
front93 [] (by decide +kernel)
theorem gT251bhhl:Back rootT251 tT251bhhl 60 2 15:=
back93 [5,8,10,11,12,14] (by decide +kernel)
def tT251bhhhl:Shape:= ⟨1433969331251712000,65786352545819289600,102610895257465113600⟩
theorem fT251bhhhl:Front rootT251 vT251 tT251bhhhl 150 53 56:=
front93 [] (by decide +kernel)
theorem gT251bhhhl:Back rootT251 tT251bhhhl 60 2 8:=
back93 [5] (by decide +kernel)
def tT251bhhhhlla:Shape:= ⟨979771007352268800,65786352545819289600,102610895257465113600⟩
theorem fT251bhhhhlla:Front rootT251 vT251 tT251bhhhhlla 120 57 57:=
front93 [] (by decide +kernel)
theorem gT251bhhhhlla:Back rootT251 tT251bhhhhlla 60 2 4:=
back93 [] (by decide +kernel)
def tT251bhhhhllb:Shape:= ⟨979771007352268800,33429384490948761600,52469959179716121600⟩
theorem fT251bhhhhllb:Front rootT251 vT251 tT251bhhhhllb 150 57 57:=
front93 [] (by decide +kernel)
theorem gT251bhhhhllb:Back rootT251 tT251bhhhhllb 30 2 4:=
back93 [] (by decide +kernel)
def tT251bhhhhlh:Shape:= ⟨979771007352268800,65786352545819289600,102610895257465113600⟩
theorem fT251bhhhhlh:Front rootT251 vT251 tT251bhhhhlh 150 58 58:=
front93 [] (by decide +kernel)
theorem gT251bhhhhlh:Back rootT251 tT251bhhhhlh 60 2 3:=
back93 [] (by decide +kernel)
def tT251bhhhhh:Shape:= ⟨979771007352268800,65786352545819289600,102610895257465113600⟩
theorem fT251bhhhhh:Front rootT251 vT251 tT251bhhhhh 150 59 59:=
front93 [] (by decide +kernel)
theorem gT251bhhhhh:Back rootT251 tT251bhhhhh 60 2 2:=
back93 [] (by decide +kernel)
theorem checkT251 (ha:Ray a):PairCheck rootT251 vT251 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT251 151 61 z ≤ dot vT251 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 151 at hb
  change x.j + y.j ≤ 61 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT251a :x.j ≤ 30
    · exact pair fT251al gT251al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT251ah :x.j ≤ 45
      · exact pair fT251ahl gT251ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT251ahh gT251ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT251b :x.j ≤ 30
    · by_cases hT251bl :x.j ≤ 16
      · by_cases hT251bll :x.j ≤ 9
        · exact pair fT251blll gT251blll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · exact pair fT251bllh gT251bllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT251blh gT251blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT251bh :x.j ≤ 45
      · exact pair fT251bhl gT251bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · by_cases hT251bhh :x.j ≤ 52
        · exact pair fT251bhhl gT251bhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · by_cases hT251bhhh :x.j ≤ 56
          · exact pair fT251bhhhl gT251bhhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
          · by_cases hT251bhhhh :x.j ≤ 58
            · by_cases hT251bhhhhl :x.j ≤ 57
              · by_cases hT251bhhhhll :x.b ≤ 120
                · exact pair fT251bhhhhlla gT251bhhhhlla hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
                · exact pair fT251bhhhhllb gT251bhhhhllb hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
              · exact pair fT251bhhhhlh gT251bhhhhlh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
            · exact pair fT251bhhhhh gT251bhhhhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT251:Packing rootT251 vT251:=
  ⟨checkT251 (Or.inl rfl),checkT251 (Or.inr (Or.inl rfl)),checkT251 (Or.inr (Or.inr rfl))⟩
def Yjr:Pass86.Tag:=⟨rootT251,vT251,by decide,by decide,packT251⟩
end
end Koala6979.Solve12.Packs
