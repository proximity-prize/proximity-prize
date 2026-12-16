import ProximityPrize.SubmissionLower.Tray93_7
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
def vT135:Shape:= ⟨722190554768511590400,3503746594545560985600,43372821360037478400⟩
def rootT135:Shape:= ⟨122,58,18⟩
def tT135al:Shape:= ⟨12177185803092841412,118850798869333022118,172626873748969655718⟩
theorem fT135al:Front rootT135 vT135 tT135al 90 2 29:=
front93 [8,15] (by decide +kernel)
theorem gT135al:Back rootT135 tT135al 101 2 53:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,44,47,50] (by decide +kernel)
def tT135ah:Shape:= ⟨6446967820480750934,131578854257389363200,204564131948888064000⟩
theorem fT135ah:Front rootT135 vT135 tT135ah 90 30 56:=
front93 [36,43,50,53] (by decide +kernel)
theorem gT135ah:Back rootT135 tT135ah 121 2 28:=
back93 [5,8,10,12,14,15,17,19,22,25,26,27] (by decide +kernel)
def tT135bll:Shape:= ⟨11460900703220025600,70125259891088832000,99723819503891059200⟩
theorem fT135bll:Front rootT135 vT135 tT135bll 121 2 15:=
front93 [] (by decide +kernel)
theorem gT135bll:Back rootT135 tT135bll 31 2 49:=
back93 [4,7,13,25,31,37,43,46,47,48] (by decide +kernel)
def tT135blh:Shape:= ⟨10028334830112153600,61582204858213346743,87644755305081940115⟩
theorem fT135blh:Front rootT135 vT135 tT135blh 121 16 29:=
front93 [] (by decide +kernel)
theorem gT135blh:Back rootT135 tT135blh 31 2 42:=
back93 [4,7,12,17,22,32,37,40,41] (by decide +kernel)
def tT135bh:Shape:= ⟨6446967820480750934,40843797287121954134,58418197146338798934⟩
theorem fT135bh:Front rootT135 vT135 tT135bh 121 30 56:=
front93 [43,50,53] (by decide +kernel)
theorem gT135bh:Back rootT135 tT135bh 31 2 28:=
back93 [5,8,10,12,14,15,17,19,22,23,24,25,26,27] (by decide +kernel)
theorem checkT135 (ha:Ray a):PairCheck rootT135 vT135 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT135 122 58 z ≤ dot vT135 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 122 at hb
  change x.j + y.j ≤ 58 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT135a :x.j ≤ 29
    · exact pair fT135al gT135al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT135ah gT135ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT135b :x.j ≤ 29
    · by_cases hT135bl :x.j ≤ 15
      · exact pair fT135bll gT135bll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT135blh gT135blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT135bh gT135bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT135:Packing rootT135 vT135:=
  ⟨checkT135 (Or.inl rfl),checkT135 (Or.inr (Or.inl rfl)),checkT135 (Or.inr (Or.inr rfl))⟩
def Yff:Pass86.Tag:=⟨rootT135,vT135,by decide,by decide,packT135⟩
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
def vT136:Shape:= ⟨775410476692817203200,3549523620413174169600,84078122207853772800⟩
def rootT136:Shape:= ⟨119,60,18⟩
def tT136al:Shape:= ⟨12893472024686557867,120269020020781277867,174367999342727133867⟩
theorem fT136al:Front rootT136 vT136 tT136al 90 2 30:=
front93 [9,16,23] (by decide +kernel)
theorem gT136al:Back rootT136 tT136al 101 2 54:=
back93 [5,8,10,12,14,15,19,22,25,28,32,35,38,41,43,45,47,48,50,51,53] (by decide +kernel)
def tT136ah:Shape:= ⟨6446967820480750934,128343157451902310400,199550038341113164800⟩
theorem fT136ah:Front rootT136 vT136 tT136ah 90 31 58:=
front93 [37,44,51] (by decide +kernel)
theorem gT136ah:Back rootT136 tT136ah 118 2 29:=
back93 [5,8,10,12,14,15,17,19,22,26] (by decide +kernel)
def tT136b:Shape:= ⟨12893472024686557867,78665341832096494934,111802695877152486400⟩
theorem fT136b:Front rootT136 vT136 tT136b 118 2 58:=
front93 [9,16,30,37,44,48,51,53,55] (by decide +kernel)
theorem gT136b:Back rootT136 tT136b 28 2 58:=
back93 [5,9,16,23,30,37,44,48,51,53,55,57] (by decide +kernel)
theorem checkT136 (ha:Ray a):PairCheck rootT136 vT136 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT136 119 60 z ≤ dot vT136 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 119 at hb
  change x.j + y.j ≤ 60 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT136a :x.j ≤ 30
    · exact pair fT136al gT136al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT136ah gT136ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fT136b gT136b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT136:Packing rootT136 vT136:=
  ⟨checkT136 (Or.inl rfl),checkT136 (Or.inr (Or.inl rfl)),checkT136 (Or.inr (Or.inr rfl))⟩
def Yfg:Pass86.Tag:=⟨rootT136,vT136,by decide,by decide,packT136⟩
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
def vT137:Shape:= ⟨573201118408555008000,3412472532863032166400,48115181665894809600⟩
def rootT137:Shape:= ⟨136,52,16⟩
def tT137all:Shape:= ⟨9312054722513675816,98874112171819433354,146066373191514240000⟩
theorem fT137all:Front rootT137 vT137 tT137all 90 2 14:=
front93 [] (by decide +kernel)
theorem gT137all:Back rootT137 tT137all 86 2 39:=
back93 [4,5,6,8,9,11,14,16,20,23,25,28,30,32,33,35,37,38] (by decide +kernel)
def tT137alh:Shape:= ⟨8595777129542272000,114567487526233292800,176150934838163635200⟩
theorem fT137alh:Front rootT137 vT137 tT137alh 90 15 26:=
front93 [] (by decide +kernel)
theorem gT137alh:Back rootT137 tT137alh 104 2 37:=
back93 [4,5,6,8,10,13,15,17,19,22,24,26,28,29,30,31,32,33,35] (by decide +kernel)
def tT137ah:Shape:= ⟨5730710763630451200,146678772682995609600,227963235451837593600⟩
theorem fT137ah:Front rootT137 vT137 tT137ah 90 27 50:=
front93 [32,38,44,47] (by decide +kernel)
theorem gT137ah:Back rootT137 tT137ah 135 2 25:=
back93 [4,5,6,7,10,13,16,19,22,23,24] (by decide +kernel)
def tT137blll:Shape:= ⟨10744616949412290560,65854178338431262720,93684315578318653440⟩
theorem fT137blll:Front rootT137 vT137 tT137blll 135 2 8:=
front93 [] (by decide +kernel)
theorem gT137blll:Back rootT137 tT137blll 45 2 47:=
back93 [4,7,10,13,16,19,24,27,30,33,36,39,42,44,45] (by decide +kernel)
def tT137bllh:Shape:= ⟨10028334830112153600,61582204858213346743,87644755305081940115⟩
theorem fT137bllh:Front rootT137 vT137 tT137bllh 135 9 14:=
front93 [] (by decide +kernel)
theorem gT137bllh:Back rootT137 tT137bllh 45 2 43:=
back93 [4,7,10,12,17,22,25,28,31,33,35,36,38,41] (by decide +kernel)
def tT137blh:Shape:= ⟨8595777129542272000,58434806951240166400,83696687928735577600⟩
theorem fT137blh:Front rootT137 vT137 tT137blh 135 15 26:=
front93 [] (by decide +kernel)
theorem gT137blh:Back rootT137 tT137blh 45 2 37:=
back93 [4,6,8,10,13,15,19,22,24,26,28,31,32,33,35] (by decide +kernel)
def tT137bhl:Shape:= ⟨5730710763630451200,52701937509819763200,77540427218590617600⟩
theorem fT137bhl:Front rootT137 vT137 tT137bhl 135 27 38:=
front93 [] (by decide +kernel)
theorem gT137bhl:Back rootT137 tT137bhl 45 2 25:=
back93 [4,5,6,7,10,13,16,17,18,19,20,21,22,23,24] (by decide +kernel)
def tT137bhh:Shape:= ⟨2865873228782361600,49607868518384025600,77540427218590617600⟩
theorem fT137bhh:Front rootT137 vT137 tT137bhh 135 39 50:=
front93 [44,47] (by decide +kernel)
theorem gT137bhh:Back rootT137 tT137bhh 45 2 13:=
back93 [4,5,6,7,8,9,10,11,12] (by decide +kernel)
theorem checkT137 (ha:Ray a):PairCheck rootT137 vT137 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT137 136 52 z ≤ dot vT137 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 136 at hb
  change x.j + y.j ≤ 52 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT137a :x.j ≤ 26
    · by_cases hT137al :x.j ≤ 14
      · exact pair fT137all gT137all hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT137alh gT137alh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT137ah gT137ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT137b :x.j ≤ 26
    · by_cases hT137bl :x.j ≤ 14
      · by_cases hT137bll :x.j ≤ 8
        · exact pair fT137blll gT137blll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · exact pair fT137bllh gT137bllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT137blh gT137blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT137bh :x.j ≤ 38
      · exact pair fT137bhl gT137bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT137bhh gT137bhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT137:Packing rootT137 vT137:=
  ⟨checkT137 (Or.inl rfl),checkT137 (Or.inr (Or.inl rfl)),checkT137 (Or.inr (Or.inr rfl))⟩
def Yfh:Pass86.Tag:=⟨rootT137,vT137,by decide,by decide,packT137⟩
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
def vT138:Shape:= ⟨645546951002450534400,3442379879761332940800,45447603993850060800⟩
def rootT138:Shape:= ⟨128,55,17⟩
def tT138all:Shape:= ⟨9312054722513675816,95067380895322379816,139380915047814374400⟩
theorem fT138all:Front rootT138 vT138 tT138all 90 2 14:=
front93 [] (by decide +kernel)
theorem gT138all:Back rootT138 tT138all 82 2 39:=
back93 [4,5,6,8,9,11,14,16,20,23,25,28,30,32,33,35,37,38] (by decide +kernel)
def tT138alh:Shape:= ⟨9312054722513675816,113149354458683384124,171136841230388736000⟩
theorem fT138alh:Front rootT138 vT138 tT138alh 90 15 27:=
front93 [] (by decide +kernel)
theorem gT138alh:Back rootT138 tT138alh 101 2 40:=
back93 [4,5,6,8,9,11,14,16,19,21,23,24,26,29,31,32,33,34,35,36,38] (by decide +kernel)
def tT138ahl:Shape:= ⟨6446967820480750934,131578854257389363200,204564131948888064000⟩
theorem fT138ahl:Front rootT138 vT138 tT138ahl 90 28 40:=
front93 [34] (by decide +kernel)
theorem gT138ahl:Back rootT138 tT138ahl 121 2 27:=
back93 [5,8,11,14,16,18,20,21,23,24,26] (by decide +kernel)
def tT138ahh:Shape:= ⟨2865873228782361600,138050247868363468800,214592319164437862400⟩
theorem fT138ahh:Front rootT138 vT138 tT138ahh 90 41 53:=
front93 [47] (by decide +kernel)
theorem gT138ahh:Back rootT138 tT138ahh 127 2 14:=
back93 [5,8,11] (by decide +kernel)
def tT138bll:Shape:= ⟨11460900703220025600,70125259891088832000,99723819503891059200⟩
theorem fT138bll:Front rootT138 vT138 tT138bll 127 2 14:=
front93 [] (by decide +kernel)
theorem gT138bll:Back rootT138 tT138bll 37 2 50:=
back93 [5,8,14,20,26,32,38,44,47] (by decide +kernel)
def tT138blh:Shape:= ⟨9312054722513675816,57309133620998080985,81605125680873771324⟩
theorem fT138blh:Front rootT138 vT138 tT138blh 127 15 27:=
front93 [] (by decide +kernel)
theorem gT138blh:Back rootT138 tT138blh 37 2 40:=
back93 [4,6,11,16,21,26,31,34,36,38] (by decide +kernel)
def tT138bhl:Shape:= ⟨6446967820480750934,46544887691582293334,67013743460101512534⟩
theorem fT138bhl:Front rootT138 vT138 tT138bhl 127 28 40:=
front93 [] (by decide +kernel)
theorem gT138bhl:Back rootT138 tT138bhl 37 2 27:=
back93 [5,8,11,14,16,18,20,21,23,24,26] (by decide +kernel)
def tT138bhh:Shape:= ⟨2865873228782361600,40979343703751884800,64169510931190886400⟩
theorem fT138bhh:Front rootT138 vT138 tT138bhh 127 41 53:=
front93 [47,50] (by decide +kernel)
theorem gT138bhh:Back rootT138 tT138bhh 37 2 14:=
back93 [5,8,11] (by decide +kernel)
theorem checkT138 (ha:Ray a):PairCheck rootT138 vT138 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT138 128 55 z ≤ dot vT138 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 128 at hb
  change x.j + y.j ≤ 55 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT138a :x.j ≤ 27
    · by_cases hT138al :x.j ≤ 14
      · exact pair fT138all gT138all hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT138alh gT138alh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT138ah :x.j ≤ 40
      · exact pair fT138ahl gT138ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT138ahh gT138ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT138b :x.j ≤ 27
    · by_cases hT138bl :x.j ≤ 14
      · exact pair fT138bll gT138bll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT138blh gT138blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT138bh :x.j ≤ 40
      · exact pair fT138bhl gT138bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT138bhh gT138bhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT138:Packing rootT138 vT138:=
  ⟨checkT138 (Or.inl rfl),checkT138 (Or.inr (Or.inl rfl)),checkT138 (Or.inr (Or.inr rfl))⟩
def Yfi:Pass86.Tag:=⟨rootT138,vT138,by decide,by decide,packT138⟩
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
def vT139:Shape:= ⟨695901692145312460800,3573223153391836108800,89018084144837836800⟩
def rootT139:Shape:= ⟨128,57,17⟩
def tT139al:Shape:= ⟨12177185803092841412,120755753891749532612,175492055230901281130⟩
theorem fT139al:Front rootT139 vT139 tT139al 90 2 28:=
front93 [8,15] (by decide +kernel)
theorem gT139al:Back rootT139 tT139al 103 2 52:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,43,44,45,46,47,48,49,50,51] (by decide +kernel)
def tT139ah:Shape:= ⟨6446967820480750934,138050247868363468800,214592319164437862400⟩
theorem fT139ah:Front rootT139 vT139 tT139ah 90 29 55:=
front93 [35,42,49] (by decide +kernel)
theorem gT139ah:Back rootT139 tT139ah 127 2 28:=
back93 [5,8,10,12,14,15,17,19,22,25,26,27] (by decide +kernel)
def tT139b:Shape:= ⟨12177185803092841412,74395606915167292236,105763277025504623436⟩
theorem fT139b:Front rootT139 vT139 tT139b 127 2 55:=
front93 [8,15,28,35,42,46,49,50,51,52] (by decide +kernel)
theorem gT139b:Back rootT139 tT139b 37 2 55:=
back93 [5,8,15,22,28,35,42,46,49,50,51,52,54] (by decide +kernel)
theorem checkT139 (ha:Ray a):PairCheck rootT139 vT139 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT139 128 57 z ≤ dot vT139 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 128 at hb
  change x.j + y.j ≤ 57 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT139a :x.j ≤ 28
    · exact pair fT139al gT139al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT139ah gT139ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fT139b gT139b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT139:Packing rootT139 vT139:=
  ⟨checkT139 (Or.inl rfl),checkT139 (Or.inr (Or.inl rfl)),checkT139 (Or.inr (Or.inr rfl))⟩
def Yfj:Pass86.Tag:=⟨rootT139,vT139,by decide,by decide,packT139⟩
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
def vT140:Shape:= ⟨748578217221759283200,3540940431250516992000,62712778330332518400⟩
def rootT140:Shape:= ⟨121,59,18⟩
def tT140al:Shape:= ⟨12177185803092841412,118850798869333022118,172626873748969655718⟩
theorem fT140al:Front rootT140 vT140 tT140al 90 2 29:=
front93 [8,15] (by decide +kernel)
theorem gT140al:Back rootT140 tT140al 101 2 53:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,44,47,50] (by decide +kernel)
def tT140ah:Shape:= ⟨6446967820480750934,130500288655560345600,202892767412963097600⟩
theorem fT140ah:Front rootT140 vT140 tT140ah 90 30 57:=
front93 [36,43,50] (by decide +kernel)
theorem gT140ah:Back rootT140 tT140ah 120 2 29:=
back93 [5,8,10,12,14,15,17,19,22,26] (by decide +kernel)
def tT140bl:Shape:= ⟨12893472024686557867,78665341832096494934,111802695877152486400⟩
theorem fT140bl:Front rootT140 vT140 tT140bl 120 2 29:=
front93 [8,15] (by decide +kernel)
theorem gT140bl:Back rootT140 tT140bl 30 2 57:=
back93 [5,8,15,29,36,43,50,52,53,54] (by decide +kernel)
def tT140bh:Shape:= ⟨6446967820480750934,40198552722181188267,57445451334516838400⟩
theorem fT140bh:Front rootT140 vT140 tT140bh 120 30 57:=
front93 [43,50] (by decide +kernel)
theorem gT140bh:Back rootT140 tT140bh 30 2 29:=
back93 [5,8,10,12,14,15,17,19,22,23,24,26] (by decide +kernel)
theorem checkT140 (ha:Ray a):PairCheck rootT140 vT140 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT140 121 59 z ≤ dot vT140 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 121 at hb
  change x.j + y.j ≤ 59 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT140a :x.j ≤ 29
    · exact pair fT140al gT140al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT140ah gT140ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT140b :x.j ≤ 29
    · exact pair fT140bl gT140bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT140bh gT140bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT140:Packing rootT140 vT140:=
  ⟨checkT140 (Or.inl rfl),checkT140 (Or.inr (Or.inl rfl)),checkT140 (Or.inr (Or.inr rfl))⟩
def Yfk:Pass86.Tag:=⟨rootT140,vT140,by decide,by decide,packT140⟩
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
def vT141:Shape:= ⟨775410476692817203200,3684796410312989337600,86548103176345804800⟩
def rootT141:Shape:= ⟨124,60,18⟩
def tT141al:Shape:= ⟨12893472024686557867,123126883012618205867,178665771507250577067⟩
theorem fT141al:Front rootT141 vT141 tT141al 90 2 30:=
front93 [9,16,23] (by decide +kernel)
theorem gT141al:Back rootT141 tT141al 104 2 54:=
back93 [5,8,10,12,14,15,19,22,25,28,32,35,38,41,43,45,47,48,50,51,53] (by decide +kernel)
def tT141ah:Shape:= ⟨6446967820480750934,133735985461047398400,207906861020737996800⟩
theorem fT141ah:Front rootT141 vT141 tT141ah 90 31 58:=
front93 [37,44,51] (by decide +kernel)
theorem gT141ah:Back rootT141 tT141ah 123 2 29:=
back93 [5,8,10,12,14,15,17,19,22,26] (by decide +kernel)
def tT141b:Shape:= ⟨12893472024686557867,78665341832096494934,111802695877152486400⟩
theorem fT141b:Front rootT141 vT141 tT141b 123 2 58:=
front93 [9,16,30,37,44,48,51,53,55] (by decide +kernel)
theorem gT141b:Back rootT141 tT141b 33 2 58:=
back93 [5,9,16,23,30,37,44,48,51,53,55,57] (by decide +kernel)
theorem checkT141 (ha:Ray a):PairCheck rootT141 vT141 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT141 124 60 z ≤ dot vT141 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 124 at hb
  change x.j + y.j ≤ 60 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT141a :x.j ≤ 30
    · exact pair fT141al gT141al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT141ah gT141ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fT141b gT141b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT141:Packing rootT141 vT141:=
  ⟨checkT141 (Or.inl rfl),checkT141 (Or.inr (Or.inl rfl)),checkT141 (Or.inr (Or.inr rfl))⟩
def Yfl:Pass86.Tag:=⟨rootT141,vT141,by decide,by decide,packT141⟩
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
def vT142:Shape:= ⟨775410476692817203200,3793014642232841472000,88524087951139430400⟩
def rootT142:Shape:= ⟨128,60,18⟩
def tT142al:Shape:= ⟨12893472024686557867,125032125007176157867,181530952950266205867⟩
theorem fT142al:Front rootT142 vT142 tT142al 90 2 30:=
front93 [9,16] (by decide +kernel)
theorem gT142al:Back rootT142 tT142al 106 2 54:=
back93 [5,8,10,12,14,15,19,22,25,28,32,35,38,41,43,45,47,48,50,51,53] (by decide +kernel)
def tT142ah:Shape:= ⟨6446967820480750934,138050247868363468800,214592319164437862400⟩
theorem fT142ah:Front rootT142 vT142 tT142ah 90 31 58:=
front93 [37,44,51] (by decide +kernel)
theorem gT142ah:Back rootT142 tT142ah 127 2 29:=
back93 [5,8,10,12,14,15,17,19,22,26] (by decide +kernel)
def tT142b:Shape:= ⟨12893472024686557867,78665341832096494934,111802695877152486400⟩
theorem fT142b:Front rootT142 vT142 tT142b 127 2 58:=
front93 [9,16,30,37,44,48,51,53,55] (by decide +kernel)
theorem gT142b:Back rootT142 tT142b 37 2 58:=
back93 [5,9,16,23,30,37,44,48,51,53,55,57] (by decide +kernel)
theorem checkT142 (ha:Ray a):PairCheck rootT142 vT142 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT142 128 60 z ≤ dot vT142 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 128 at hb
  change x.j + y.j ≤ 60 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT142a :x.j ≤ 30
    · exact pair fT142al gT142al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT142ah gT142ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fT142b gT142b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT142:Packing rootT142 vT142:=
  ⟨checkT142 (Or.inl rfl),checkT142 (Or.inr (Or.inl rfl)),checkT142 (Or.inr (Or.inr rfl))⟩
def Yfm:Pass86.Tag:=⟨rootT142,vT142,by decide,by decide,packT142⟩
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
def vT143:Shape:= ⟨645546951002450534400,3392914332654091468800,44854808955617894400⟩
def rootT143:Shape:= ⟨126,55,17⟩
def tT143all:Shape:= ⟨9312054722513675816,94115698076198116431,137709550511889408000⟩
theorem fT143all:Front rootT143 vT143 tT143all 90 2 14:=
front93 [] (by decide +kernel)
theorem gT143all:Back rootT143 tT143all 81 2 39:=
back93 [4,5,6,8,9,11,14,16,20,23,25,28,30,32,33,35,37,38] (by decide +kernel)
def tT143alh:Shape:= ⟨9312054722513675816,112197671639559120739,169465476694463769600⟩
theorem fT143alh:Front rootT143 vT143 tT143alh 90 15 27:=
front93 [] (by decide +kernel)
theorem gT143alh:Back rootT143 tT143alh 100 2 40:=
back93 [4,5,6,8,9,11,14,16,19,21,23,24,26,29,31,32,33,34,35,36,38] (by decide +kernel)
def tT143ahl:Shape:= ⟨6446967820480750934,130500288655560345600,202892767412963097600⟩
theorem fT143ahl:Front rootT143 vT143 tT143ahl 90 28 40:=
front93 [34] (by decide +kernel)
theorem gT143ahl:Back rootT143 tT143ahl 120 2 27:=
back93 [5,8,11,14,16,18,20,21,23,24,26] (by decide +kernel)
def tT143ahh:Shape:= ⟨2865873228782361600,135893116664705433600,211249590092587929600⟩
theorem fT143ahh:Front rootT143 vT143 tT143ahh 90 41 53:=
front93 [47] (by decide +kernel)
theorem gT143ahh:Back rootT143 tT143ahh 125 2 14:=
back93 [5,8,11] (by decide +kernel)
def tT143bll:Shape:= ⟨11460900703220025600,70125259891088832000,99723819503891059200⟩
theorem fT143bll:Front rootT143 vT143 tT143bll 125 2 14:=
front93 [] (by decide +kernel)
theorem gT143bll:Back rootT143 tT143bll 35 2 50:=
back93 [5,8,14,20,26,32,38,44,47] (by decide +kernel)
def tT143blh:Shape:= ⟨9312054722513675816,57309133620998080985,81605125680873771324⟩
theorem fT143blh:Front rootT143 vT143 tT143blh 125 15 27:=
front93 [] (by decide +kernel)
theorem gT143blh:Back rootT143 tT143blh 35 2 40:=
back93 [4,6,11,16,21,26,31,34,36,38] (by decide +kernel)
def tT143bhl:Shape:= ⟨6446967820480750934,44644524223428846934,64148561355513941334⟩
theorem fT143bhl:Front rootT143 vT143 tT143bhl 125 28 40:=
front93 [] (by decide +kernel)
theorem gT143bhl:Back rootT143 tT143bhl 35 2 27:=
back93 [5,8,11,14,16,18,20,21,23,24,26] (by decide +kernel)
def tT143bhh:Shape:= ⟨2865873228782361600,38822212500093849600,60826781859340953600⟩
theorem fT143bhh:Front rootT143 vT143 tT143bhh 125 41 53:=
front93 [47,50] (by decide +kernel)
theorem gT143bhh:Back rootT143 tT143bhh 35 2 14:=
back93 [5,8,11] (by decide +kernel)
theorem checkT143 (ha:Ray a):PairCheck rootT143 vT143 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT143 126 55 z ≤ dot vT143 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 126 at hb
  change x.j + y.j ≤ 55 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT143a :x.j ≤ 27
    · by_cases hT143al :x.j ≤ 14
      · exact pair fT143all gT143all hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT143alh gT143alh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT143ah :x.j ≤ 40
      · exact pair fT143ahl gT143ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT143ahh gT143ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT143b :x.j ≤ 27
    · by_cases hT143bl :x.j ≤ 14
      · exact pair fT143bll gT143bll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT143blh gT143blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT143bh :x.j ≤ 40
      · exact pair fT143bhl gT143bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT143bhh gT143bhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT143:Packing rootT143 vT143:=
  ⟨checkT143 (Or.inl rfl),checkT143 (Or.inr (Or.inl rfl)),checkT143 (Or.inr (Or.inr rfl))⟩
def Yfn:Pass86.Tag:=⟨rootT143,vT143,by decide,by decide,packT143⟩
end
end Koala6979.Solve12.Packs
