import ProximityPrize.SubmissionLower.Tray93_26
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
def vT306:Shape:= ⟨775410476692817203200,3387196272533395968000,81114145045663334400⟩
def rootT306:Shape:= ⟨113,60,18⟩
def tT306al:Shape:= ⟨12893472024686557867,117411157028944349867,170070227178203690667⟩
theorem fT306al:Front rootT306 vT306 tT306al 90 2 30:=
front93 [5,9,16,23] (by decide +kernel)
theorem gT306al:Back rootT306 tT306al 98 2 54:=
back93 [5,8,10,12,14,15,19,22,25,28,32,35,38,41,43,45,47,48,50,51,53] (by decide +kernel)
def tT306ah:Shape:= ⟨6446967820480750934,121871763840928204800,189521851125563366400⟩
theorem fT306ah:Front rootT306 vT306 tT306ah 90 31 58:=
front93 [37,44,51] (by decide +kernel)
theorem gT306ah:Back rootT306 tT306ah 112 2 29:=
back93 [5,8,10,12,14,15,17,19,22,26] (by decide +kernel)
def tT306b:Shape:= ⟨12893472024686557867,78665341832096494934,111802695877152486400⟩
theorem fT306b:Front rootT306 vT306 tT306b 112 2 58:=
front93 [9,16,30,37,44,48,51,53,55] (by decide +kernel)
theorem gT306b:Back rootT306 tT306b 22 2 58:=
back93 [5,9,16,23,30,37,44,48,51,53,55,57] (by decide +kernel)
theorem checkT306 (ha:Ray a):PairCheck rootT306 vT306 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT306 113 60 z ≤ dot vT306 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 113 at hb
  change x.j + y.j ≤ 60 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT306a :x.j ≤ 30
    · exact pair fT306al gT306al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT306ah gT306ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fT306b gT306b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT306:Packing rootT306 vT306:=
  ⟨checkT306 (Or.inl rfl),checkT306 (Or.inr (Or.inl rfl)),checkT306 (Or.inr (Or.inr rfl))⟩
def Ylu:Pass86.Tag:=⟨rootT306,vT306,by decide,by decide,packT306⟩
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
def vT307:Shape:= ⟨803131929706738176000,3411982539214596403200,39816051130644480000⟩
def rootT307:Shape:= ⟨111,61,19⟩
def tT307al:Shape:= ⟨12893472024686557867,116458536031665373867,168637636456695876267⟩
theorem fT307al:Front rootT307 vT307 tT307al 90 2 30:=
front93 [5,9,16,23] (by decide +kernel)
theorem gT307al:Back rootT307 tT307al 97 2 54:=
back93 [5,8,10,12,15,19,22,25,28,32,35,38,41,43,45,47,48,50,51,53] (by decide +kernel)
def tT307ahl:Shape:= ⟨7163232505033175040,119714632637270169600,186179122053713433600⟩
theorem fT307ahl:Front rootT307 vT307 tT307ahl 90 31 45:=
front93 [38] (by decide +kernel)
theorem gT307ahl:Back rootT307 tT307ahl 110 2 30:=
back93 [5,7,9,11,13,16,20,23,25,26,27,29] (by decide +kernel)
def tT307ahh:Shape:= ⟨3582031125505044480,119714632637270169600,186179122053713433600⟩
theorem fT307ahh:Front rootT307 vT307 tT307ahh 90 46 59:=
front93 [52,56] (by decide +kernel)
theorem gT307ahh:Back rootT307 tT307ahh 110 2 15:=
back93 [5,8,10,12,14] (by decide +kernel)
def tT307bll:Shape:= ⟨10744616949412290560,65854178338431262720,93684315578318653440⟩
theorem fT307bll:Front rootT307 vT307 tT307bll 110 2 16:=
front93 [] (by decide +kernel)
theorem gT307bll:Back rootT307 tT307bll 20 2 47:=
back93 [7,13,24,30,36,39,42,44,45] (by decide +kernel)
def tT307blh:Shape:= ⟨10028334830112153600,61582204858213346743,87644755305081940115⟩
theorem fT307blh:Front rootT307 vT307 tT307blh 110 17 30:=
front93 [] (by decide +kernel)
theorem gT307blh:Back rootT307 tT307blh 20 2 44:=
back93 [4,7,12,23,29,34,37,39,41,42] (by decide +kernel)
def tT307bhl:Shape:= ⟨7163232505033175040,44480040096376135680,63485612649506165760⟩
theorem fT307bhl:Front rootT307 vT307 tT307bhl 110 31 45:=
front93 [] (by decide +kernel)
theorem gT307bhl:Back rootT307 tT307bhl 20 2 30:=
back93 [5,9,16,23,25,27,29] (by decide +kernel)
def tT307bhh:Shape:= ⟨3582031125505044480,24604360260259184640,35756313820466457600⟩
theorem fT307bhh:Front rootT307 vT307 tT307bhh 110 46 59:=
front93 [52,56] (by decide +kernel)
theorem gT307bhh:Back rootT307 tT307bhh 20 2 15:=
back93 [5,8,10,11,12,14] (by decide +kernel)
theorem checkT307 (ha:Ray a):PairCheck rootT307 vT307 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT307 111 61 z ≤ dot vT307 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 111 at hb
  change x.j + y.j ≤ 61 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT307a :x.j ≤ 30
    · exact pair fT307al gT307al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT307ah :x.j ≤ 45
      · exact pair fT307ahl gT307ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT307ahh gT307ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT307b :x.j ≤ 30
    · by_cases hT307bl :x.j ≤ 16
      · exact pair fT307bll gT307bll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT307blh gT307blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT307bh :x.j ≤ 45
      · exact pair fT307bhl gT307bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT307bhh gT307bhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT307:Packing rootT307 vT307:=
  ⟨checkT307 (Or.inl rfl),checkT307 (Or.inr (Or.inl rfl)),checkT307 (Or.inr (Or.inr rfl))⟩
def Ylv:Pass86.Tag:=⟨rootT307,vT307,by decide,by decide,packT307⟩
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
def vT308:Shape:= ⟨505153056986825011200,3033679934379317760000,46336796551198310400⟩
def rootT308:Shape:= ⟨129,49,15⟩
def tT308all:Shape:= ⟨8595777129542272000,92685256115642752000,137709550511889408000⟩
theorem fT308all:Front rootT308 vT308 tT308all 90 2 13:=
front93 [] (by decide +kernel)
theorem gT308all:Back rootT308 tT308all 81 2 38:=
back93 [4,5,6,8,9,11,14,16,20,23,25,29,32,34,35,36] (by decide +kernel)
def tT308alh:Shape:= ⟨7879502737005325964,106466316762170991710,164451383086688870400⟩
theorem fT308alh:Front rootT308 vT308 tT308alh 90 14 24:=
front93 [] (by decide +kernel)
theorem gT308alh:Back rootT308 tT308alh 97 2 35:=
back93 [4,5,6,8,10,14,16,18,20,21,23,25,26,27,29,31,32,33] (by decide +kernel)
def tT308ahl:Shape:= ⟨5730710763630451200,125107460646415257600,194535944733338265600⟩
theorem fT308ahl:Front rootT308 vT308 tT308ahl 90 25 36:=
front93 [30] (by decide +kernel)
theorem gT308ahl:Back rootT308 tT308ahl 115 2 24:=
back93 [4,5,6,7,10,13,16,19,22,23] (by decide +kernel)
def tT308ahh:Shape:= ⟨2865873228782361600,139128813470192486400,216263683700362828800⟩
theorem fT308ahh:Front rootT308 vT308 tT308ahh 90 37 47:=
front93 [42] (by decide +kernel)
theorem gT308ahh:Back rootT308 tT308ahh 128 2 12:=
back93 [4,5,6,7,10,11] (by decide +kernel)
def tT308blll:Shape:= ⟨10028334830112153600,61582204858213346743,87644755305081940115⟩
theorem fT308blll:Front rootT308 vT308 tT308blll 128 2 7:=
front93 [] (by decide +kernel)
theorem gT308blll:Back rootT308 tT308blll 38 2 44:=
back93 [4,7,10,12,18,23,29,34,37,39,41,42] (by decide +kernel)
def tT308bllh:Shape:= ⟨9312054722513675816,57309133620998080985,81605125680873771324⟩
theorem fT308bllh:Front rootT308 vT308 tT308bllh 128 8 13:=
front93 [] (by decide +kernel)
theorem gT308bllh:Back rootT308 tT308bllh 38 2 41:=
back93 [4,6,11,16,21,26,31,34,36,38,39] (by decide +kernel)
def tT308blh:Shape:= ⟨7879502737005325964,50353261168395990110,71927703696464751710⟩
theorem fT308blh:Front rootT308 vT308 tT308blh 128 14 24:=
front93 [] (by decide +kernel)
theorem gT308blh:Back rootT308 tT308blh 38 2 35:=
back93 [4,6,8,10,14,16,18,23,25,27,29,31,32,33] (by decide +kernel)
def tT308bhl:Shape:= ⟨5730710763630451200,46054934081886643200,66705895068256320000⟩
theorem fT308bhl:Front rootT308 vT308 tT308bhl 128 25 36:=
front93 [] (by decide +kernel)
theorem gT308bhl:Back rootT308 tT308bhl 38 2 24:=
back93 [4,5,6,7,10,13,16,17,18,19,20,21,22,23] (by decide +kernel)
def tT308bhh:Shape:= ⟨2865873228782361600,42057909305580902400,65840875467115852800⟩
theorem fT308bhh:Front rootT308 vT308 tT308bhh 128 37 47:=
front93 [42,44,45] (by decide +kernel)
theorem gT308bhh:Back rootT308 tT308bhh 38 2 12:=
back93 [4,5,6,7,8,9,10,11] (by decide +kernel)
theorem checkT308 (ha:Ray a):PairCheck rootT308 vT308 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT308 129 49 z ≤ dot vT308 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 129 at hb
  change x.j + y.j ≤ 49 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT308a :x.j ≤ 24
    · by_cases hT308al :x.j ≤ 13
      · exact pair fT308all gT308all hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT308alh gT308alh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT308ah :x.j ≤ 36
      · exact pair fT308ahl gT308ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT308ahh gT308ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT308b :x.j ≤ 24
    · by_cases hT308bl :x.j ≤ 13
      · by_cases hT308bll :x.j ≤ 7
        · exact pair fT308blll gT308blll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · exact pair fT308bllh gT308bllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT308blh gT308blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT308bh :x.j ≤ 36
      · exact pair fT308bhl gT308bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT308bhh gT308bhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT308:Packing rootT308 vT308:=
  ⟨checkT308 (Or.inl rfl),checkT308 (Or.inr (Or.inl rfl)),checkT308 (Or.inr (Or.inr rfl))⟩
def Ylw:Pass86.Tag:=⟨rootT308,vT308,by decide,by decide,packT308⟩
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
def vT309:Shape:= ⟨670502023064976384000,3810263411197113753600,70616715458477414400⟩
def rootT309:Shape:= ⟨140,56,17⟩
def tT309al:Shape:= ⟨12177185803092841412,126470618958999064095,184507757517788467200⟩
theorem fT309al:Front rootT309 vT309 tT309al 90 2 28:=
front93 [8,15] (by decide +kernel)
theorem gT309al:Back rootT309 tT309al 109 2 52:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,43,44,45,46,47,48,49,50,51] (by decide +kernel)
def tT309ah:Shape:= ⟨6446967820480750934,150993035090311680000,234648693595537459200⟩
theorem fT309ah:Front rootT309 vT309 tT309ah 90 29 54:=
front93 [35,41,48] (by decide +kernel)
theorem gT309ah:Back rootT309 tT309ah 139 2 27:=
back93 [5,8,11,14,16,18,20,21,23,24,26] (by decide +kernel)
def tT309bl:Shape:= ⟨12177185803092841412,74395606915167292236,105763277025504623436⟩
theorem fT309bl:Front rootT309 vT309 tT309bl 139 2 28:=
front93 [8,15] (by decide +kernel)
theorem gT309bl:Back rootT309 tT309bl 49 2 54:=
back93 [5,8,12,15,19,22,28,35,41,45,48,50,51] (by decide +kernel)
def tT309bh:Shape:= ⟨6446967820480750934,57947068500502971734,84225885362290483200⟩
theorem fT309bh:Front rootT309 vT309 tT309bh 139 29 54:=
front93 [41,48,50,51] (by decide +kernel)
theorem gT309bh:Back rootT309 tT309bh 49 2 27:=
back93 [5,8,11,14,16,18,20,21,23,24,26] (by decide +kernel)
theorem checkT309 (ha:Ray a):PairCheck rootT309 vT309 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT309 140 56 z ≤ dot vT309 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 140 at hb
  change x.j + y.j ≤ 56 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT309a :x.j ≤ 28
    · exact pair fT309al gT309al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT309ah gT309ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT309b :x.j ≤ 28
    · exact pair fT309bl gT309bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT309bh gT309bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT309:Packing rootT309 vT309:=
  ⟨checkT309 (Or.inl rfl),checkT309 (Or.inr (Or.inl rfl)),checkT309 (Or.inr (Or.inr rfl))⟩
def Ylx:Pass86.Tag:=⟨rootT309,vT309,by decide,by decide,packT309⟩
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
def vT310:Shape:= ⟨748578217221759283200,3407890626439752960000,60736794048296294400⟩
def rootT310:Shape:= ⟨116,59,18⟩
def tT310al:Shape:= ⟨12177185803092841412,115993366335708256377,168329101526072217600⟩
theorem fT310al:Front rootT310 vT310 tT310al 90 2 29:=
front93 [8,15,22] (by decide +kernel)
theorem gT310al:Back rootT310 tT310al 98 2 53:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,44,47,50] (by decide +kernel)
def tT310ah:Shape:= ⟨6446967820480750934,125107460646415257600,194535944733338265600⟩
theorem fT310ah:Front rootT310 vT310 tT310ah 90 30 57:=
front93 [36,43,50] (by decide +kernel)
theorem gT310ah:Back rootT310 tT310ah 115 2 29:=
back93 [5,8,10,12,14,15,17,19,22,26] (by decide +kernel)
def tT310bl:Shape:= ⟨12893472024686557867,78665341832096494934,111802695877152486400⟩
theorem fT310bl:Front rootT310 vT310 tT310bl 115 2 29:=
front93 [8,15] (by decide +kernel)
theorem gT310bl:Back rootT310 tT310bl 25 2 57:=
back93 [5,8,15,29,36,43,50,52,53,54] (by decide +kernel)
def tT310bh:Shape:= ⟨6446967820480750934,40198552722181188267,57445451334516838400⟩
theorem fT310bh:Front rootT310 vT310 tT310bh 115 30 57:=
front93 [43,50] (by decide +kernel)
theorem gT310bh:Back rootT310 tT310bh 25 2 29:=
back93 [5,8,12,15,19,22,26] (by decide +kernel)
theorem checkT310 (ha:Ray a):PairCheck rootT310 vT310 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT310 116 59 z ≤ dot vT310 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 116 at hb
  change x.j + y.j ≤ 59 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT310a :x.j ≤ 29
    · exact pair fT310al gT310al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT310ah gT310ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT310b :x.j ≤ 29
    · exact pair fT310bl gT310bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT310bh gT310bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT310:Packing rootT310 vT310:=
  ⟨checkT310 (Or.inl rfl),checkT310 (Or.inr (Or.inl rfl)),checkT310 (Or.inr (Or.inr rfl))⟩
def Yly:Pass86.Tag:=⟨rootT310,vT310,by decide,by decide,packT310⟩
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
def vT311:Shape:= ⟨670502023064976384000,3583667076054235084800,67059943750812211200⟩
def rootT311:Shape:= ⟨131,56,17⟩
def tT311al:Shape:= ⟨12177185803092841412,121708231402957787859,176924645971867093836⟩
theorem fT311al:Front rootT311 vT311 tT311al 90 2 28:=
front93 [8,15] (by decide +kernel)
theorem gT311al:Back rootT311 tT311al 104 2 52:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,43,44,45,46,47,48,49,50,51] (by decide +kernel)
def tT311ah:Shape:= ⟨6446967820480750934,141285944673850521600,219606412772212761600⟩
theorem fT311ah:Front rootT311 vT311 tT311ah 90 29 54:=
front93 [35,41,48] (by decide +kernel)
theorem gT311ah:Back rootT311 tT311ah 130 2 27:=
back93 [5,8,11,14,16,18,20,21,23,24,26] (by decide +kernel)
def tT311bl:Shape:= ⟨12177185803092841412,74395606915167292236,105763277025504623436⟩
theorem fT311bl:Front rootT311 vT311 tT311bl 130 2 28:=
front93 [8,15] (by decide +kernel)
theorem gT311bl:Back rootT311 tT311bl 40 2 54:=
back93 [5,8,12,15,22,28,35,41,45,48,50,51] (by decide +kernel)
def tT311bh:Shape:= ⟨6446967820480750934,49395432893812462934,71311516616982869334⟩
theorem fT311bh:Front rootT311 vT311 tT311bh 130 29 54:=
front93 [41,48] (by decide +kernel)
theorem gT311bh:Back rootT311 tT311bh 40 2 27:=
back93 [5,8,11,14,16,18,20,21,23,24,26] (by decide +kernel)
theorem checkT311 (ha:Ray a):PairCheck rootT311 vT311 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT311 131 56 z ≤ dot vT311 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 131 at hb
  change x.j + y.j ≤ 56 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT311a :x.j ≤ 28
    · exact pair fT311al gT311al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT311ah gT311ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT311b :x.j ≤ 28
    · exact pair fT311bl gT311bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT311bh gT311bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT311:Packing rootT311 vT311:=
  ⟨checkT311 (Or.inl rfl),checkT311 (Or.inr (Or.inl rfl)),checkT311 (Or.inr (Or.inr rfl))⟩
def Ylz:Pass86.Tag:=⟨rootT311,vT311,by decide,by decide,packT311⟩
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
def vT312:Shape:= ⟨722190554768511590400,3451415866656875827200,42780026321805312000⟩
def rootT312:Shape:= ⟨120,58,18⟩
def tT312al:Shape:= ⟨12177185803092841412,117898321358124766871,171194283008003843012⟩
theorem fT312al:Front rootT312 vT312 tT312al 90 2 29:=
front93 [8,15] (by decide +kernel)
theorem gT312al:Back rootT312 tT312al 100 2 53:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,44,47,50] (by decide +kernel)
def tT312ah:Shape:= ⟨6446967820480750934,129421723053731328000,201221402877038131200⟩
theorem fT312ah:Front rootT312 vT312 tT312ah 90 30 56:=
front93 [36,43,50,53] (by decide +kernel)
theorem gT312ah:Back rootT312 tT312ah 119 2 28:=
back93 [5,8,10,12,14,15,17,19,22,25,26,27] (by decide +kernel)
def tT312bll:Shape:= ⟨11460900703220025600,70125259891088832000,99723819503891059200⟩
theorem fT312bll:Front rootT312 vT312 tT312bll 119 2 15:=
front93 [] (by decide +kernel)
theorem gT312bll:Back rootT312 tT312bll 29 2 49:=
back93 [4,7,13,25,31,37,43,46,47,48] (by decide +kernel)
def tT312blh:Shape:= ⟨10028334830112153600,61582204858213346743,87644755305081940115⟩
theorem fT312blh:Front rootT312 vT312 tT312blh 119 16 29:=
front93 [] (by decide +kernel)
theorem gT312blh:Back rootT312 tT312blh 29 2 42:=
back93 [4,7,12,22,32,37,40,41] (by decide +kernel)
def tT312bh:Shape:= ⟨6446967820480750934,40198552722181188267,57445451334516838400⟩
theorem fT312bh:Front rootT312 vT312 tT312bh 119 30 56:=
front93 [43,50,53] (by decide +kernel)
theorem gT312bh:Back rootT312 tT312bh 29 2 28:=
back93 [5,8,10,12,15,19,22,25,26,27] (by decide +kernel)
theorem checkT312 (ha:Ray a):PairCheck rootT312 vT312 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT312 120 58 z ≤ dot vT312 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 120 at hb
  change x.j + y.j ≤ 58 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT312a :x.j ≤ 29
    · exact pair fT312al gT312al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT312ah gT312ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT312b :x.j ≤ 29
    · by_cases hT312bl :x.j ≤ 15
      · exact pair fT312bll gT312bll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT312blh gT312blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT312bh gT312bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT312:Packing rootT312 vT312:=
  ⟨checkT312 (Or.inl rfl),checkT312 (Or.inr (Or.inl rfl)),checkT312 (Or.inr (Or.inr rfl))⟩
def Yma:Pass86.Tag:=⟨rootT312,vT312,by decide,by decide,packT312⟩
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
def vT313:Shape:= ⟨695901692145312460800,3521979218213353728000,88030091757441024000⟩
def rootT313:Shape:= ⟨126,57,17⟩
def tT313al:Shape:= ⟨12177185803092841412,119803276380541277365,174059464489935468424⟩
theorem fT313al:Front rootT313 vT313 tT313al 90 2 28:=
front93 [8,15] (by decide +kernel)
theorem gT313al:Back rootT313 tT313al 102 2 52:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,43,44,45,46,47,48,49,50,51] (by decide +kernel)
def tT313ah:Shape:= ⟨6446967820480750934,135893116664705433600,211249590092587929600⟩
theorem fT313ah:Front rootT313 vT313 tT313ah 90 29 55:=
front93 [35,42,49] (by decide +kernel)
theorem gT313ah:Back rootT313 tT313ah 125 2 28:=
back93 [5,8,10,12,14,15,17,19,22,25,26,27] (by decide +kernel)
def tT313b:Shape:= ⟨12177185803092841412,74395606915167292236,105763277025504623436⟩
theorem fT313b:Front rootT313 vT313 tT313b 125 2 55:=
front93 [8,15,28,35,42,46,49,50,51,52] (by decide +kernel)
theorem gT313b:Back rootT313 tT313b 35 2 55:=
back93 [5,8,15,22,28,35,42,46,49,50,51,52,54] (by decide +kernel)
theorem checkT313 (ha:Ray a):PairCheck rootT313 vT313 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT313 126 57 z ≤ dot vT313 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 126 at hb
  change x.j + y.j ≤ 57 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT313a :x.j ≤ 28
    · exact pair fT313al gT313al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT313ah gT313ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fT313b gT313b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT313:Packing rootT313 vT313:=
  ⟨checkT313 (Or.inl rfl),checkT313 (Or.inr (Or.inl rfl)),checkT313 (Or.inr (Or.inr rfl))⟩
def Ymb:Pass86.Tag:=⟨rootT313,vT313,by decide,by decide,packT313⟩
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
def vT314:Shape:= ⟨695901692145312460800,3624467088570318489600,90006076532234649600⟩
def rootT314:Shape:= ⟨130,57,17⟩
def tT314al:Shape:= ⟨12177185803092841412,121708231402957787859,176924645971867093836⟩
theorem fT314al:Front rootT314 vT314 tT314al 90 2 28:=
front93 [8,15] (by decide +kernel)
theorem gT314al:Back rootT314 tT314al 104 2 52:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,43,44,45,46,47,48,49,50,51] (by decide +kernel)
def tT314ah:Shape:= ⟨6446967820480750934,140207379072021504000,217935048236287795200⟩
theorem fT314ah:Front rootT314 vT314 tT314ah 90 29 55:=
front93 [35,42,49] (by decide +kernel)
theorem gT314ah:Back rootT314 tT314ah 129 2 28:=
back93 [5,8,10,12,14,15,17,19,22,25,26,27] (by decide +kernel)
def tT314b:Shape:= ⟨12177185803092841412,74395606915167292236,105763277025504623436⟩
theorem fT314b:Front rootT314 vT314 tT314b 129 2 55:=
front93 [8,15,28,35,42,46,49,50,51,52] (by decide +kernel)
theorem gT314b:Back rootT314 tT314b 39 2 55:=
back93 [5,8,15,22,28,35,42,46,49,50,51,52,54] (by decide +kernel)
theorem checkT314 (ha:Ray a):PairCheck rootT314 vT314 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT314 130 57 z ≤ dot vT314 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 130 at hb
  change x.j + y.j ≤ 57 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT314a :x.j ≤ 28
    · exact pair fT314al gT314al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT314ah gT314ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fT314b gT314b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT314:Packing rootT314 vT314:=
  ⟨checkT314 (Or.inl rfl),checkT314 (Or.inr (Or.inl rfl)),checkT314 (Or.inr (Or.inr rfl))⟩
def Ymc:Pass86.Tag:=⟨rootT314,vT314,by decide,by decide,packT314⟩
end
end Koala6979.Solve12.Packs
