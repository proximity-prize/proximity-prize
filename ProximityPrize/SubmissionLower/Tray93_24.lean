import ProximityPrize.SubmissionLower.Tray93_16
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
def vT216:Shape:= ⟨620690678769973248000,2750747320836638668800,77162175496076083200⟩
def rootT216:Shape:= ⟨103,54,16⟩
def tT216al:Shape:= ⟨11460900703220025600,106002464161195833600,153694685591689353600⟩
theorem fT216al:Front rootT216 vT216 tT216al 90 2 27:=
front93 [8,14,21] (by decide +kernel)
theorem gT216al:Back rootT216 tT216al 89 2 51:=
back93 [5,8,11,14,17,20,23,26,28,30,32,33,35,36,38,39,41,42,44,45,47,48] (by decide +kernel)
def tT216ah:Shape:= ⟨5730710763630451200,111086107822638028800,172808205766313702400⟩
theorem fT216ah:Front rootT216 vT216 tT216ah 90 28 52:=
front93 [31,34,37,40,43,46] (by decide +kernel)
theorem gT216ah:Back rootT216 tT216ah 102 2 26:=
back93 [5,8,11,14,17,20,23] (by decide +kernel)
def tT216b:Shape:= ⟨8595777129542272000,53034690187536128000,75565409367951283200⟩
theorem fT216b:Front rootT216 vT216 tT216b 102 2 52:=
front93 [14,27,40,46,49] (by decide +kernel)
theorem gT216b:Back rootT216 tT216b 12 2 36:=
back93 [6,10,19,24,28,32,34,35] (by decide +kernel)
theorem checkT216 (ha:Ray a):PairCheck rootT216 vT216 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT216 103 54 z ≤ dot vT216 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 103 at hb
  change x.j + y.j ≤ 54 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT216a :x.j ≤ 27
    · exact pair fT216al gT216al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT216ah gT216ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fT216b gT216b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT216:Packing rootT216 vT216:=
  ⟨checkT216 (Or.inl rfl),checkT216 (Or.inr (Or.inl rfl)),checkT216 (Or.inr (Or.inr rfl))⟩
def Yii:Pass86.Tag:=⟨rootT216,vT216,by decide,by decide,packT216⟩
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
def vT217:Shape:= ⟨748578217221759283200,3727210157985586636800,65479156325183232000⟩
def rootT217:Shape:= ⟨128,59,18⟩
def tT217al:Shape:= ⟨12177185803092841412,121708231402957787859,176924645971867093836⟩
theorem fT217al:Front rootT217 vT217 tT217al 90 2 29:=
front93 [8,15] (by decide +kernel)
theorem gT217al:Back rootT217 tT217al 104 2 53:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,44,47,50] (by decide +kernel)
def tT217ah:Shape:= ⟨6446967820480750934,138050247868363468800,214592319164437862400⟩
theorem fT217ah:Front rootT217 vT217 tT217ah 90 30 57:=
front93 [36,43,50] (by decide +kernel)
theorem gT217ah:Back rootT217 tT217ah 127 2 29:=
back93 [5,8,10,12,14,15,17,19,22,26] (by decide +kernel)
def tT217bl:Shape:= ⟨12893472024686557867,78665341832096494934,111802695877152486400⟩
theorem fT217bl:Front rootT217 vT217 tT217bl 127 2 29:=
front93 [8,15] (by decide +kernel)
theorem gT217bl:Back rootT217 tT217bl 37 2 57:=
back93 [5,8,15,22,29,36,43,50,52,53,54] (by decide +kernel)
def tT217bh:Shape:= ⟨6446967820480750934,46544887691582293334,67013743460101512534⟩
theorem fT217bh:Front rootT217 vT217 tT217bh 127 30 57:=
front93 [43,50,52,54] (by decide +kernel)
theorem gT217bh:Back rootT217 tT217bh 37 2 29:=
back93 [5,8,10,12,14,15,17,19,22,23,24,26] (by decide +kernel)
theorem checkT217 (ha:Ray a):PairCheck rootT217 vT217 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT217 128 59 z ≤ dot vT217 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 128 at hb
  change x.j + y.j ≤ 59 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT217a :x.j ≤ 29
    · exact pair fT217al gT217al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT217ah gT217ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT217b :x.j ≤ 29
    · exact pair fT217bl gT217bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT217bh gT217bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT217:Packing rootT217 vT217:=
  ⟨checkT217 (Or.inl rfl),checkT217 (Or.inr (Or.inl rfl)),checkT217 (Or.inr (Or.inr rfl))⟩
def Yij:Pass86.Tag:=⟨rootT217,vT217,by decide,by decide,packT217⟩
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
def vT218:Shape:= ⟨803131929706738176000,3549972310889918515200,41298038726224896000⟩
def rootT218:Shape:= ⟨116,61,19⟩
def tT218al:Shape:= ⟨12893472024686557867,119316399023502301867,172935408621219319467⟩
theorem fT218al:Front rootT218 vT218 tT218al 90 2 30:=
front93 [9,16,23] (by decide +kernel)
theorem gT218al:Back rootT218 tT218al 100 2 54:=
back93 [5,8,10,12,14,15,19,22,25,28,32,35,38,41,43,45,47,48,50,51,53] (by decide +kernel)
def tT218ahl:Shape:= ⟨7163232505033175040,125107460646415257600,194535944733338265600⟩
theorem fT218ahl:Front rootT218 vT218 tT218ahl 90 31 45:=
front93 [38] (by decide +kernel)
theorem gT218ahl:Back rootT218 tT218ahl 115 2 30:=
back93 [5,7,9,11,13,16,20,23,25,26,27,29] (by decide +kernel)
def tT218ahh:Shape:= ⟨3582031125505044480,125107460646415257600,194535944733338265600⟩
theorem fT218ahh:Front rootT218 vT218 tT218ahh 90 46 59:=
front93 [52,56] (by decide +kernel)
theorem gT218ahh:Back rootT218 tT218ahh 115 2 15:=
back93 [5,8,10,12,14] (by decide +kernel)
def tT218bll:Shape:= ⟨11460900703220025600,70125259891088832000,99723819503891059200⟩
theorem fT218bll:Front rootT218 vT218 tT218bll 115 2 16:=
front93 [] (by decide +kernel)
theorem gT218bll:Back rootT218 tT218bll 25 2 48:=
back93 [4,7,13,25,31,37,43,46,47] (by decide +kernel)
def tT218blh:Shape:= ⟨10028334830112153600,61582204858213346743,87644755305081940115⟩
theorem fT218blh:Front rootT218 vT218 tT218blh 115 17 30:=
front93 [] (by decide +kernel)
theorem gT218blh:Back rootT218 tT218blh 25 2 44:=
back93 [4,7,12,23,29,34,37,39,41,42] (by decide +kernel)
def tT218bhl:Shape:= ⟨7163232505033175040,44480040096376135680,63485612649506165760⟩
theorem fT218bhl:Front rootT218 vT218 tT218bhl 115 31 45:=
front93 [] (by decide +kernel)
theorem gT218bhl:Back rootT218 tT218bhl 25 2 30:=
back93 [5,9,13,16,23,25,27,29] (by decide +kernel)
def tT218bhh:Shape:= ⟨3582031125505044480,29335754825024778240,44113136500091289600⟩
theorem fT218bhh:Front rootT218 vT218 tT218bhh 115 46 59:=
front93 [52,56] (by decide +kernel)
theorem gT218bhh:Back rootT218 tT218bhh 25 2 15:=
back93 [5,8,10,11,12,14] (by decide +kernel)
theorem checkT218 (ha:Ray a):PairCheck rootT218 vT218 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT218 116 61 z ≤ dot vT218 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 116 at hb
  change x.j + y.j ≤ 61 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT218a :x.j ≤ 30
    · exact pair fT218al gT218al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT218ah :x.j ≤ 45
      · exact pair fT218ahl gT218ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT218ahh gT218ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT218b :x.j ≤ 30
    · by_cases hT218bl :x.j ≤ 16
      · exact pair fT218bll gT218bll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT218blh gT218blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT218bh :x.j ≤ 45
      · exact pair fT218bhl gT218bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT218bhh gT218bhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT218:Packing rootT218 vT218:=
  ⟨checkT218 (Or.inl rfl),checkT218 (Or.inr (Or.inl rfl)),checkT218 (Or.inr (Or.inr rfl))⟩
def Yik:Pass86.Tag:=⟨rootT218,vT218,by decide,by decide,packT218⟩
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
def vT219:Shape:= ⟨596723600080359014400,3884729361460817356800,76149471448178841600⟩
def rootT219:Shape:= ⟨153,53,16⟩
def tT219al:Shape:= ⟨11460900703220025600,127905734216905804800,189521851125563366400⟩
theorem fT219al:Front rootT219 vT219 tT219al 90 2 26:=
front93 [8,14] (by decide +kernel)
theorem gT219al:Back rootT219 tT219al 112 2 50:=
back93 [5,8,11,14,17,20,23,26,29,32,35,38,41,44,47] (by decide +kernel)
def tT219ah:Shape:= ⟨5730710763630451200,162857256710430873600,253033703490712089600⟩
theorem fT219ah:Front rootT219 vT219 tT219ah 90 27 51:=
front93 [33,39,45] (by decide +kernel)
theorem gT219ah:Back rootT219 tT219ah 150 2 26:=
back93 [5,8,11,14,17,20,23] (by decide +kernel)
def tT219bl:Shape:= ⟨11460900703220025600,80289929747971084800,115014734994575712000⟩
theorem fT219bl:Front rootT219 vT219 tT219bl 152 2 26:=
front93 [8,14] (by decide +kernel)
theorem gT219bl:Back rootT219 tT219bl 62 2 51:=
back93 [5,8,11,14,17,20,23,26,28,30,33,36,38,39,41,42,44,45,47,48] (by decide +kernel)
def tT219bh:Shape:= ⟨5730710763630451200,68844660120514483200,105953624329315046400⟩
theorem fT219bh:Front rootT219 vT219 tT219bh 152 27 51:=
front93 [39,45,47,48] (by decide +kernel)
theorem gT219bh:Back rootT219 tT219bh 62 2 26:=
back93 [5,8,11,14,17,20,23] (by decide +kernel)
theorem checkT219 (ha:Ray a):PairCheck rootT219 vT219 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT219 153 53 z ≤ dot vT219 z):=by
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
  · by_cases hT219a :x.j ≤ 26
    · exact pair fT219al gT219al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT219ah gT219ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT219b :x.j ≤ 26
    · exact pair fT219bl gT219bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT219bh gT219bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT219:Packing rootT219 vT219:=
  ⟨checkT219 (Or.inl rfl),checkT219 (Or.inr (Or.inl rfl)),checkT219 (Or.inr (Or.inr rfl))⟩
def Yil:Pass86.Tag:=⟨rootT219,vT219,by decide,by decide,packT219⟩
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
def vT220:Shape:= ⟨645546951002450534400,3912302577280126924800,51079156857055641600⟩
def rootT220:Shape:= ⟨147,55,17⟩
def tT220all:Shape:= ⟨9312054722513675816,103632526267440750277,154423195871139072000⟩
theorem fT220all:Front rootT220 vT220 tT220all 90 2 14:=
front93 [] (by decide +kernel)
theorem gT220all:Back rootT220 tT220all 91 2 39:=
back93 [4,5,6,8,9,11,14,16,20,23,25,28,30,32,33,35,37,38] (by decide +kernel)
def tT220alh:Shape:= ⟨9312054722513675816,122666182649926017970,187850486589638400000⟩
theorem fT220alh:Front rootT220 vT220 tT220alh 90 15 27:=
front93 [] (by decide +kernel)
theorem gT220alh:Back rootT220 tT220alh 111 2 40:=
back93 [4,5,6,8,9,11,14,16,19,21,23,24,26,29,31,32,33,34,35,36,38] (by decide +kernel)
def tT220ahl:Shape:= ⟨6446967820480750934,141285944673850521600,219606412772212761600⟩
theorem fT220ahl:Front rootT220 vT220 tT220ahl 90 28 40:=
front93 [] (by decide +kernel)
theorem gT220ahl:Back rootT220 tT220ahl 130 2 27:=
back93 [5,8,11,14,16,18,20,21,23,24,26] (by decide +kernel)
def tT220ahh:Shape:= ⟨2865873228782361600,158542994303114803200,246348245347012224000⟩
theorem fT220ahh:Front rootT220 vT220 tT220ahh 90 41 53:=
front93 [47] (by decide +kernel)
theorem gT220ahh:Back rootT220 tT220ahh 146 2 14:=
back93 [5,8,11] (by decide +kernel)
def tT220bllll:Shape:= ⟨11460900703220025600,74576033211698918400,106419190417439347200⟩
theorem fT220bllll:Front rootT220 vT220 tT220bllll 146 2 5:=
front93 [] (by decide +kernel)
theorem gT220bllll:Back rootT220 tT220bllll 56 2 48:=
back93 [4,7,10,13,16,19,22,25,28,31,34,37,40,43,44,45,46,47] (by decide +kernel)
def tT220blllh:Shape:= ⟨11460900703220025600,74576033211698918400,106419190417439347200⟩
theorem fT220blllh:Front rootT220 vT220 tT220blllh 146 6 8:=
front93 [] (by decide +kernel)
theorem gT220blllh:Back rootT220 tT220blllh 56 2 49:=
back93 [4,7,10,13,16,19,22,25,28,31,34,37,40,43,44,45,46,47,48] (by decide +kernel)
def tT220bllh:Shape:= ⟨10744616949412290560,73160939508440145920,104678122206929008640⟩
theorem fT220bllh:Front rootT220 vT220 tT220bllh 146 9 14:=
front93 [] (by decide +kernel)
theorem gT220bllh:Back rootT220 tT220bllh 56 2 46:=
back93 [4,7,10,13,16,19,22,24,27,30,35,38,41,44] (by decide +kernel)
def tT220blh:Shape:= ⟨9312054722513675816,70323627598091531816,101196110451714355200⟩
theorem fT220blh:Front rootT220 vT220 tT220blh 146 15 27:=
front93 [] (by decide +kernel)
theorem gT220blh:Back rootT220 tT220blh 56 2 40:=
back93 [4,6,8,9,11,14,16,19,21,26,29,31,34,35,36,38] (by decide +kernel)
def tT220bhl:Shape:= ⟨6446967820480750934,64598340639040034134,95925437113765248000⟩
theorem fT220bhl:Front rootT220 vT220 tT220bhl 146 28 40:=
front93 [] (by decide +kernel)
theorem gT220bhl:Back rootT220 tT220bhl 56 2 27:=
back93 [5,8,11,14,16,18,20,21,23,24,26] (by decide +kernel)
def tT220bhhl:Shape:= ⟨2865873228782361600,61472090138503219200,95925437113765248000⟩
theorem fT220bhhl:Front rootT220 vT220 tT220bhhl 146 41 47:=
front93 [] (by decide +kernel)
theorem gT220bhhl:Back rootT220 tT220bhhl 56 2 14:=
back93 [5,8,11] (by decide +kernel)
def tT220bhhhl:Shape:= ⟨1433969331251712000,61472090138503219200,95925437113765248000⟩
theorem fT220bhhhl:Front rootT220 vT220 tT220bhhhl 146 48 50:=
front93 [] (by decide +kernel)
theorem gT220bhhhl:Back rootT220 tT220bhhhl 56 2 7:=
back93 [4,5,6] (by decide +kernel)
def tT220bhhhhlla:Shape:= ⟨979771007352268800,61472090138503219200,95925437113765248000⟩
theorem fT220bhhhhlla:Front rootT220 vT220 tT220bhhhhlla 118 51 51:=
front93 [] (by decide +kernel)
theorem gT220bhhhhlla:Back rootT220 tT220bhhhhlla 56 2 4:=
back93 [] (by decide +kernel)
def tT220bhhhhllb:Shape:= ⟨979771007352268800,31272253287290726400,49127230107866188800⟩
theorem fT220bhhhhllb:Front rootT220 vT220 tT220bhhhhllb 146 51 51:=
front93 [] (by decide +kernel)
theorem gT220bhhhhllb:Back rootT220 tT220bhhhhllb 28 2 4:=
back93 [] (by decide +kernel)
def tT220bhhhhlh:Shape:= ⟨979771007352268800,61472090138503219200,95925437113765248000⟩
theorem fT220bhhhhlh:Front rootT220 vT220 tT220bhhhhlh 146 52 52:=
front93 [] (by decide +kernel)
theorem gT220bhhhhlh:Back rootT220 tT220bhhhhlh 56 2 3:=
back93 [] (by decide +kernel)
def tT220bhhhhh:Shape:= ⟨979771007352268800,61472090138503219200,95925437113765248000⟩
theorem fT220bhhhhh:Front rootT220 vT220 tT220bhhhhh 146 53 53:=
front93 [] (by decide +kernel)
theorem gT220bhhhhh:Back rootT220 tT220bhhhhh 56 2 2:=
back93 [] (by decide +kernel)
theorem checkT220 (ha:Ray a):PairCheck rootT220 vT220 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT220 147 55 z ≤ dot vT220 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 147 at hb
  change x.j + y.j ≤ 55 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT220a :x.j ≤ 27
    · by_cases hT220al :x.j ≤ 14
      · exact pair fT220all gT220all hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT220alh gT220alh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT220ah :x.j ≤ 40
      · exact pair fT220ahl gT220ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT220ahh gT220ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT220b :x.j ≤ 27
    · by_cases hT220bl :x.j ≤ 14
      · by_cases hT220bll :x.j ≤ 8
        · by_cases hT220blll :x.j ≤ 5
          · exact pair fT220bllll gT220bllll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
          · exact pair fT220blllh gT220blllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · exact pair fT220bllh gT220bllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT220blh gT220blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT220bh :x.j ≤ 40
      · exact pair fT220bhl gT220bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · by_cases hT220bhh :x.j ≤ 47
        · exact pair fT220bhhl gT220bhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · by_cases hT220bhhh :x.j ≤ 50
          · exact pair fT220bhhhl gT220bhhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
          · by_cases hT220bhhhh :x.j ≤ 52
            · by_cases hT220bhhhhl :x.j ≤ 51
              · by_cases hT220bhhhhll :x.b ≤ 118
                · exact pair fT220bhhhhlla gT220bhhhhlla hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
                · exact pair fT220bhhhhllb gT220bhhhhllb hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
              · exact pair fT220bhhhhlh gT220bhhhhlh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
            · exact pair fT220bhhhhh gT220bhhhhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT220:Packing rootT220 vT220:=
  ⟨checkT220 (Or.inl rfl),checkT220 (Or.inr (Or.inl rfl)),checkT220 (Or.inr (Or.inr rfl))⟩
def Yim:Pass86.Tag:=⟨rootT220,vT220,by decide,by decide,packT220⟩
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
def vT221:Shape:= ⟨803131929706738176000,4212323214931464652800,48411579185010892800⟩
def rootT221:Shape:= ⟨140,61,19⟩
def tT221al:Shape:= ⟨12893472024686557867,130747850990850013867,190126497279313092267⟩
theorem fT221al:Front rootT221 vT221 tT221al 90 2 30:=
front93 [9,16] (by decide +kernel)
theorem gT221al:Back rootT221 tT221al 112 2 54:=
back93 [5,8,10,12,14,15,17,19,22,25,28,32,35,38,41,43,45,47,48,50,51,53] (by decide +kernel)
def tT221ahl:Shape:= ⟨7163232505033175040,145600207081166592000,226291870915912627200⟩
theorem fT221ahl:Front rootT221 vT221 tT221ahl 90 31 45:=
front93 [38] (by decide +kernel)
theorem gT221ahl:Back rootT221 tT221ahl 134 2 30:=
back93 [5,7,9,11,13,16,20,23,25,27,29] (by decide +kernel)
def tT221ahh:Shape:= ⟨3582031125505044480,150993035090311680000,234648693595537459200⟩
theorem fT221ahh:Front rootT221 vT221 tT221ahh 90 46 59:=
front93 [52,56] (by decide +kernel)
theorem gT221ahh:Back rootT221 tT221ahh 139 2 15:=
back93 [5,8,10,12,14] (by decide +kernel)
def tT221bll:Shape:= ⟨12893472024686557867,78665341832096494934,111802695877152486400⟩
theorem fT221bll:Front rootT221 vT221 tT221bll 139 2 16:=
front93 [9] (by decide +kernel)
theorem gT221bll:Back rootT221 tT221bll 49 2 56:=
back93 [5,8,12,15,22,29,36,43,50,53] (by decide +kernel)
def tT221blh:Shape:= ⟨10028334830112153600,65080172147066287543,92908956871327224686⟩
theorem fT221blh:Front rootT221 vT221 tT221blh 139 17 30:=
front93 [] (by decide +kernel)
theorem gT221blh:Back rootT221 tT221blh 49 2 44:=
back93 [4,7,10,12,15,18,23,26,29,32,34,37,38,39,41,42] (by decide +kernel)
def tT221bhl:Shape:= ⟨7163232505033175040,59384474610224117760,85945454579160330240⟩
theorem fT221bhl:Front rootT221 vT221 tT221bhl 139 31 45:=
front93 [] (by decide +kernel)
theorem gT221bhl:Back rootT221 tT221bhl 49 2 30:=
back93 [5,7,9,11,13,16,20,23,25,26,27,29] (by decide +kernel)
def tT221bhh:Shape:= ⟨3582031125505044480,53922130925700096000,84225885362290483200⟩
theorem fT221bhh:Front rootT221 vT221 tT221bhh 139 46 59:=
front93 [52,56] (by decide +kernel)
theorem gT221bhh:Back rootT221 tT221bhh 49 2 15:=
back93 [5,8,10,11,12,14] (by decide +kernel)
theorem checkT221 (ha:Ray a):PairCheck rootT221 vT221 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT221 140 61 z ≤ dot vT221 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 140 at hb
  change x.j + y.j ≤ 61 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT221a :x.j ≤ 30
    · exact pair fT221al gT221al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT221ah :x.j ≤ 45
      · exact pair fT221ahl gT221ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT221ahh gT221ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT221b :x.j ≤ 30
    · by_cases hT221bl :x.j ≤ 16
      · exact pair fT221bll gT221bll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT221blh gT221blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT221bh :x.j ≤ 45
      · exact pair fT221bhl gT221bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT221bhh gT221bhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT221:Packing rootT221 vT221:=
  ⟨checkT221 (Or.inl rfl),checkT221 (Or.inr (Or.inl rfl)),checkT221 (Or.inr (Or.inr rfl))⟩
def Yin:Pass86.Tag:=⟨rootT221,vT221,by decide,by decide,packT221⟩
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
def vT222:Shape:= ⟨670502023064976384000,3860618152339975680000,71407109171291904000⟩
def rootT222:Shape:= ⟨142,56,17⟩
def tT222al:Shape:= ⟨12177185803092841412,127423096470207319342,186179122053713433600⟩
theorem fT222al:Front rootT222 vT222 tT222al 90 2 28:=
front93 [8,15] (by decide +kernel)
theorem gT222al:Back rootT222 tT222al 110 2 52:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,43,46,47,48,49,50,51] (by decide +kernel)
def tT222ah:Shape:= ⟨6446967820480750934,153150166293969715200,237991422667387392000⟩
theorem fT222ah:Front rootT222 vT222 tT222ah 90 29 54:=
front93 [41,48] (by decide +kernel)
theorem gT222ah:Back rootT222 tT222ah 141 2 27:=
back93 [5,8,11,14,16,18,20,21,23,24,26] (by decide +kernel)
def tT222bl:Shape:= ⟨12177185803092841412,74395606915167292236,105763277025504623436⟩
theorem fT222bl:Front rootT222 vT222 tT222bl 141 2 28:=
front93 [8,15] (by decide +kernel)
theorem gT222bl:Back rootT222 tT222bl 51 2 54:=
back93 [5,8,12,15,19,22,28,35,41,45,48,50,51] (by decide +kernel)
def tT222bh:Shape:= ⟨6446967820480750934,59847431968656418134,87568614434140416000⟩
theorem fT222bh:Front rootT222 vT222 tT222bh 141 29 54:=
front93 [41,48,50,51] (by decide +kernel)
theorem gT222bh:Back rootT222 tT222bh 51 2 27:=
back93 [5,8,11,14,16,18,20,21,23,24,26] (by decide +kernel)
theorem checkT222 (ha:Ray a):PairCheck rootT222 vT222 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT222 142 56 z ≤ dot vT222 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 142 at hb
  change x.j + y.j ≤ 56 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT222a :x.j ≤ 28
    · exact pair fT222al gT222al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT222ah gT222ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT222b :x.j ≤ 28
    · exact pair fT222bl gT222bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT222bh gT222bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT222:Packing rootT222 vT222:=
  ⟨checkT222 (Or.inl rfl),checkT222 (Or.inr (Or.inl rfl)),checkT222 (Or.inr (Or.inr rfl))⟩
def Yio:Pass86.Tag:=⟨rootT222,vT222,by decide,by decide,packT222⟩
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
def vT223:Shape:= ⟨748578217221759283200,3594160353174822604800,63503172043147008000⟩
def rootT223:Shape:= ⟨123,59,18⟩
def tT223al:Shape:= ⟨12177185803092841412,119803276380541277365,174059464489935468424⟩
theorem fT223al:Front rootT223 vT223 tT223al 90 2 29:=
front93 [8,15] (by decide +kernel)
theorem gT223al:Back rootT223 tT223al 102 2 53:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,44,47,50] (by decide +kernel)
def tT223ah:Shape:= ⟨6446967820480750934,132657419859218380800,206235496484813030400⟩
theorem fT223ah:Front rootT223 vT223 tT223ah 90 30 57:=
front93 [36,43,50] (by decide +kernel)
theorem gT223ah:Back rootT223 tT223ah 122 2 29:=
back93 [5,8,10,12,14,15,17,19,22,26] (by decide +kernel)
def tT223bl:Shape:= ⟨12893472024686557867,78665341832096494934,111802695877152486400⟩
theorem fT223bl:Front rootT223 vT223 tT223bl 122 2 29:=
front93 [8,15] (by decide +kernel)
theorem gT223bl:Back rootT223 tT223bl 32 2 57:=
back93 [5,8,15,29,36,43,50,52,53,54] (by decide +kernel)
def tT223bh:Shape:= ⟨6446967820480750934,41793979021198677334,59850788198632584534⟩
theorem fT223bh:Front rootT223 vT223 tT223bh 122 30 57:=
front93 [43,50] (by decide +kernel)
theorem gT223bh:Back rootT223 tT223bh 32 2 29:=
back93 [5,8,10,12,14,15,17,19,22,23,24,26] (by decide +kernel)
theorem checkT223 (ha:Ray a):PairCheck rootT223 vT223 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT223 123 59 z ≤ dot vT223 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 123 at hb
  change x.j + y.j ≤ 59 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT223a :x.j ≤ 29
    · exact pair fT223al gT223al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT223ah gT223ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT223b :x.j ≤ 29
    · exact pair fT223bl gT223bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT223bh gT223bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT223:Packing rootT223 vT223:=
  ⟨checkT223 (Or.inl rfl),checkT223 (Or.inr (Or.inl rfl)),checkT223 (Or.inr (Or.inr rfl))⟩
def Yip:Pass86.Tag:=⟨rootT223,vT223,by decide,by decide,packT223⟩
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
def vT224:Shape:= ⟨505153056986825011200,3602237346455921049600,54043132048216473600⟩
def rootT224:Shape:= ⟨155,49,15⟩
def tT224all:Shape:= ⟨8595777129542272000,105053473869454796800,159437289478913971200⟩
theorem fT224all:Front rootT224 vT224 tT224all 90 2 13:=
front93 [] (by decide +kernel)
theorem gT224all:Back rootT224 tT224all 94 2 38:=
back93 [4,5,6,8,9,11,14,16,20,23,25,29,32,34,35,36] (by decide +kernel)
def tT224alh:Shape:= ⟨7879502737005325964,119714632637270169600,186179122053713433600⟩
theorem fT224alh:Front rootT224 vT224 tT224alh 90 14 24:=
front93 [] (by decide +kernel)
theorem gT224alh:Back rootT224 tT224alh 110 2 35:=
back93 [4,5,6,8,10,14,16,18,20,21,23,25,26,27,29,31,32,33] (by decide +kernel)
def tT224ahl:Shape:= ⟨5730710763630451200,139128813470192486400,216263683700362828800⟩
theorem fT224ahl:Front rootT224 vT224 tT224ahl 90 25 36:=
front93 [] (by decide +kernel)
theorem gT224ahl:Back rootT224 tT224ahl 128 2 24:=
back93 [4,5,6,7,10,13,16,19,22,23] (by decide +kernel)
def tT224ahh:Shape:= ⟨2865873228782361600,157464428701285785600,244676880811087257600⟩
theorem fT224ahh:Front rootT224 vT224 tT224ahh 90 37 47:=
front93 [42] (by decide +kernel)
theorem gT224ahh:Back rootT224 tT224ahh 145 2 12:=
back93 [4,5,6,7,10,11] (by decide +kernel)
def tT224blllllla:Shape:= ⟨8595777129542272000,76511432899119308800,110915914779850777600⟩
theorem fT224blllllla:Front rootT224 vT224 tT224blllllla 122 2 2:=
front93 [] (by decide +kernel)
theorem gT224blllllla:Back rootT224 tT224blllllla 64 2 38:=
back93 [4,5,6,8,9,11,14,16,20,23,25,29,32,34,35,36] (by decide +kernel)
def tT224bllllllba:Shape:= ⟨10028334830112153600,61582204858213346743,87644755305081940115⟩
theorem fT224bllllllba:Front rootT224 vT224 tT224bllllllba 138 2 2:=
front93 [] (by decide +kernel)
theorem gT224bllllllba:Back rootT224 tT224bllllllba 32 2 43:=
back93 [4,7,12,17,22,28,33,38,41] (by decide +kernel)
def tT224bllllllbbaa:Shape:= ⟨10028334830112153600,61582204858213346743,87644755305081940115⟩
theorem fT224bllllllbbaa:Front rootT224 vT224 tT224bllllllbbaa 142 2 2:=
front93 [] (by decide +kernel)
theorem gT224bllllllbbaa:Back rootT224 tT224bllllllbbaa 16 2 44:=
back93 [7,12,23,29,34,37,39,41,42] (by decide +kernel)
def tT224bllllllbbab:Shape:= ⟨8595777129542272000,53034690187536128000,75565409367951283200⟩
theorem fT224bllllllbbab:Front rootT224 vT224 tT224bllllllbbab 146 2 2:=
front93 [] (by decide +kernel)
theorem gT224bllllllbbab:Back rootT224 tT224bllllllbbab 12 2 36:=
back93 [6,10,19,24,28,32,34,35] (by decide +kernel)
def tT224bllllllbbb:Shape:= ⟨5730710763630451200,35912903019371289600,51405027063760742400⟩
theorem fT224bllllllbbb:Front rootT224 vT224 tT224bllllllbbb 154 2 2:=
front93 [] (by decide +kernel)
theorem gT224bllllllbbb:Back rootT224 tT224bllllllbbb 8 2 24:=
back93 [7,13,19,22,23] (by decide +kernel)
def tT224blllllh:Shape:= ⟨10744616949412290560,80778004665548349440,116138848508249077760⟩
theorem fT224blllllh:Front rootT224 vT224 tT224blllllh 154 3 3:=
front93 [] (by decide +kernel)
theorem gT224blllllh:Back rootT224 tT224blllllh 64 2 46:=
back93 [4,7,10,13,16,19,22,24,27,30,32,33,35,38,41,44] (by decide +kernel)
def tT224bllllh:Shape:= ⟨10744616949412290560,80778004665548349440,116138848508249077760⟩
theorem fT224bllllh:Front rootT224 vT224 tT224bllllh 154 4 4:=
front93 [] (by decide +kernel)
theorem gT224bllllh:Back rootT224 tT224bllllh 64 2 45:=
back93 [4,7,10,12,15,18,23,26,29,32,34,37,40,41,42,43,44] (by decide +kernel)
def tT224blllh:Shape:= ⟨10028334830112153600,79359033121098415543,114397819111598602972⟩
theorem fT224blllh:Front rootT224 vT224 tT224blllh 154 5 7:=
front93 [] (by decide +kernel)
theorem gT224blllh:Back rootT224 tT224blllh 64 2 44:=
back93 [4,7,10,12,15,18,23,26,29,32,34,37,38,39,41,42] (by decide +kernel)
def tT224bllh:Shape:= ⟨9312054722513675816,77937090151085638893,112656837241579858708⟩
theorem fT224bllh:Front rootT224 vT224 tT224bllh 154 8 13:=
front93 [] (by decide +kernel)
theorem gT224bllh:Back rootT224 tT224bllh 64 2 41:=
back93 [4,6,8,9,11,14,16,19,21,23,24,26,29,31,34,35,36,38,39] (by decide +kernel)
def tT224blh:Shape:= ⟨7879502737005325964,75081048379212092510,109296353401164979200⟩
theorem fT224blh:Front rootT224 vT224 tT224blh 154 14 24:=
front93 [] (by decide +kernel)
theorem gT224blh:Back rootT224 tT224blh 64 2 35:=
back93 [4,5,6,8,10,14,16,18,20,21,23,25,26,27,29,31,32,33] (by decide +kernel)
def tT224bhl:Shape:= ⟨5730710763630451200,70743803957066803200,109296353401164979200⟩
theorem fT224bhl:Front rootT224 vT224 tT224bhl 154 25 36:=
front93 [] (by decide +kernel)
theorem gT224bhl:Back rootT224 tT224bhl 64 2 24:=
back93 [4,5,6,7,8,9,10,13,14,15,16,17,18,19,20,21,22,23] (by decide +kernel)
def tT224bhhl:Shape:= ⟨2865873228782361600,70100614953135360000,109296353401164979200⟩
theorem fT224bhhl:Front rootT224 vT224 tT224bhhl 154 37 42:=
front93 [39] (by decide +kernel)
theorem gT224bhhl:Back rootT224 tT224bhhl 64 2 12:=
back93 [4,5,6,7,8,9,10,11] (by decide +kernel)
def tT224bhhhll:Shape:= ⟨1433969331251712000,70100614953135360000,109296353401164979200⟩
theorem fT224bhhhll:Front rootT224 vT224 tT224bhhhll 154 43 44:=
front93 [] (by decide +kernel)
theorem gT224bhhhll:Back rootT224 tT224bhhhll 64 2 6:=
back93 [4,5] (by decide +kernel)
def tT224bhhhlha:Shape:= ⟨979771007352268800,70100614953135360000,109296353401164979200⟩
theorem fT224bhhhlha:Front rootT224 vT224 tT224bhhhlha 122 45 45:=
front93 [] (by decide +kernel)
theorem gT224bhhhlha:Back rootT224 tT224bhhhlha 64 2 4:=
back93 [] (by decide +kernel)
def tT224bhhhlhb:Shape:= ⟨979771007352268800,35586515694606796800,55812688251566054400⟩
theorem fT224bhhhlhb:Front rootT224 vT224 tT224bhhhlhb 154 45 45:=
front93 [] (by decide +kernel)
theorem gT224bhhhlhb:Back rootT224 tT224bhhhlhb 32 2 4:=
back93 [] (by decide +kernel)
def tT224bhhhh:Shape:= ⟨979771007352268800,70100614953135360000,109296353401164979200⟩
theorem fT224bhhhh:Front rootT224 vT224 tT224bhhhh 154 46 47:=
front93 [] (by decide +kernel)
theorem gT224bhhhh:Back rootT224 tT224bhhhh 64 2 3:=
back93 [] (by decide +kernel)
theorem checkT224 (ha:Ray a):PairCheck rootT224 vT224 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT224 155 49 z ≤ dot vT224 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 155 at hb
  change x.j + y.j ≤ 49 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT224a :x.j ≤ 24
    · by_cases hT224al :x.j ≤ 13
      · exact pair fT224all gT224all hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT224alh gT224alh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT224ah :x.j ≤ 36
      · exact pair fT224ahl gT224ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT224ahh gT224ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT224b :x.j ≤ 24
    · by_cases hT224bl :x.j ≤ 13
      · by_cases hT224bll :x.j ≤ 7
        · by_cases hT224blll :x.j ≤ 4
          · by_cases hT224bllll :x.j ≤ 3
            · by_cases hT224blllll :x.j ≤ 2
              · by_cases hT224bllllll :x.b ≤ 122
                · exact pair fT224blllllla gT224blllllla hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
                · by_cases hT224bllllllb :x.b ≤ 138
                  · exact pair fT224bllllllba gT224bllllllba hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
                  · by_cases hT224bllllllbb :x.b ≤ 146
                    · by_cases hT224bllllllbba :x.b ≤ 142
                      · exact pair fT224bllllllbbaa gT224bllllllbbaa hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
                      · exact pair fT224bllllllbbab gT224bllllllbbab hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
                    · exact pair fT224bllllllbbb gT224bllllllbbb hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
              · exact pair fT224blllllh gT224blllllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
            · exact pair fT224bllllh gT224bllllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
          · exact pair fT224blllh gT224blllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · exact pair fT224bllh gT224bllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT224blh gT224blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT224bh :x.j ≤ 36
      · exact pair fT224bhl gT224bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · by_cases hT224bhh :x.j ≤ 42
        · exact pair fT224bhhl gT224bhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · by_cases hT224bhhh :x.j ≤ 45
          · by_cases hT224bhhhl :x.j ≤ 44
            · exact pair fT224bhhhll gT224bhhhll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
            · by_cases hT224bhhhlh :x.b ≤ 122
              · exact pair fT224bhhhlha gT224bhhhlha hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
              · exact pair fT224bhhhlhb gT224bhhhlhb hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
          · exact pair fT224bhhhh gT224bhhhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT224:Packing rootT224 vT224:=
  ⟨checkT224 (Or.inl rfl),checkT224 (Or.inr (Or.inl rfl)),checkT224 (Or.inr (Or.inr rfl))⟩
def Yiq:Pass86.Tag:=⟨rootT224,vT224,by decide,by decide,packT224⟩
end
end Koala6979.Solve12.Packs
