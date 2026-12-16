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
def vT63:Shape:= ⟨670502023064976384000,3709553928911389900800,69035928032848435200⟩
def rootT63:Shape:= ⟨136,56,17⟩
def tT63al:Shape:= ⟨12177185803092841412,124565663936582553600,181222418194764531953⟩
theorem fT63al:Front rootT63 vT63 tT63al 90 2 28:=
front93 [8,15] (by decide +kernel)
theorem gT63al:Back rootT63 tT63al 107 2 52:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,43,44,45,46,47,48,49,50,51] (by decide +kernel)
def tT63ah:Shape:= ⟨6446967820480750934,146678772682995609600,227963235451837593600⟩
theorem fT63ah:Front rootT63 vT63 tT63ah 90 29 54:=
front93 [35,41,48] (by decide +kernel)
theorem gT63ah:Back rootT63 tT63ah 135 2 27:=
back93 [5,8,11,14,16,18,20,21,23,24,26] (by decide +kernel)
def tT63bl:Shape:= ⟨12177185803092841412,74395606915167292236,105763277025504623436⟩
theorem fT63bl:Front rootT63 vT63 tT63bl 135 2 28:=
front93 [8,15] (by decide +kernel)
theorem gT63bl:Back rootT63 tT63bl 45 2 54:=
back93 [5,8,12,15,22,28,35,41,45,48,50,51] (by decide +kernel)
def tT63bh:Shape:= ⟨6446967820480750934,54146341564196078934,78474471878451797334⟩
theorem fT63bh:Front rootT63 vT63 tT63bh 135 29 54:=
front93 [41,48,50,51] (by decide +kernel)
theorem gT63bh:Back rootT63 tT63bh 45 2 27:=
back93 [5,8,11,14,16,18,20,21,23,24,26] (by decide +kernel)
theorem checkT63 (ha:Ray a):PairCheck rootT63 vT63 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT63 136 56 z ≤ dot vT63 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 136 at hb
  change x.j + y.j ≤ 56 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT63a :x.j ≤ 28
    · exact pair fT63al gT63al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT63ah gT63ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT63b :x.j ≤ 28
    · exact pair fT63bl gT63bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT63bh gT63bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT63:Packing rootT63 vT63:=
  ⟨checkT63 (Or.inl rfl),checkT63 (Or.inr (Or.inl rfl)),checkT63 (Or.inr (Or.inr rfl))⟩
def Ycl:Pass86.Tag:=⟨rootT63,vT63,by decide,by decide,packT63⟩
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
def vT64:Shape:= ⟨596723600080359014400,3671026339834435276800,72592699740513638400⟩
def rootT64:Shape:= ⟨144,53,16⟩
def tT64al:Shape:= ⟨11460900703220025600,124096469859391027200,182836392981863500800⟩
theorem fT64al:Front rootT64 vT64 tT64al 90 2 26:=
front93 [8,14] (by decide +kernel)
theorem gT64al:Back rootT64 tT64al 108 2 50:=
back93 [5,8,11,14,17,20,23,26,29,32,35,38,41,44,47] (by decide +kernel)
def tT64ah:Shape:= ⟨5730710763630451200,155307297497627750400,241334151739237324800⟩
theorem fT64ah:Front rootT64 vT64 tT64ah 90 27 51:=
front93 [33,39,45] (by decide +kernel)
theorem gT64ah:Back rootT64 tT64ah 143 2 26:=
back93 [5,8,11,14,17,20,23] (by decide +kernel)
def tT64bl:Shape:= ⟨11460900703220025600,71719084943562835200,102121418128871164800⟩
theorem fT64bl:Front rootT64 vT64 tT64bl 143 2 26:=
front93 [8,14] (by decide +kernel)
theorem gT64bl:Back rootT64 tT64bl 53 2 51:=
back93 [5,8,11,14,20,26,30,33,36,38,39,41,42,44,45,47,48] (by decide +kernel)
def tT64bh:Shape:= ⟨5730710763630451200,60298512856029043200,90911343505990348800⟩
theorem fT64bh:Front rootT64 vT64 tT64bh 143 27 51:=
front93 [39,45,47,48] (by decide +kernel)
theorem gT64bh:Back rootT64 tT64bh 53 2 26:=
back93 [5,8,11,14,17,20,23] (by decide +kernel)
theorem checkT64 (ha:Ray a):PairCheck rootT64 vT64 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT64 144 53 z ≤ dot vT64 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 144 at hb
  change x.j + y.j ≤ 53 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT64a :x.j ≤ 26
    · exact pair fT64al gT64al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT64ah gT64ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT64b :x.j ≤ 26
    · exact pair fT64bl gT64bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT64bh gT64bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT64:Packing rootT64 vT64:=
  ⟨checkT64 (Or.inl rfl),checkT64 (Or.inr (Or.inl rfl)),checkT64 (Or.inr (Or.inr rfl))⟩
def Ycm:Pass86.Tag:=⟨rootT64,vT64,by decide,by decide,packT64⟩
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
def vT65:Shape:= ⟨620690678769973248000,3815079917571489945600,98898008018805964800⟩
def rootT65:Shape:= ⟨147,54,16⟩
def tT65al:Shape:= ⟨11460900703220025600,126953418127527110400,187850486589638400000⟩
theorem fT65al:Front rootT65 vT65 tT65al 90 2 27:=
front93 [8,14,21] (by decide +kernel)
theorem gT65al:Back rootT65 tT65al 111 2 51:=
back93 [5,8,11,14,17,20,23,26,28,30,32,33,35,36,38,39,41,42,44,45,47,48] (by decide +kernel)
def tT65ah:Shape:= ⟨5730710763630451200,158542994303114803200,246348245347012224000⟩
theorem fT65ah:Front rootT65 vT65 tT65ah 90 28 52:=
front93 [34,40,46] (by decide +kernel)
theorem gT65ah:Back rootT65 tT65ah 146 2 26:=
back93 [5,8,11,14,17,20,23] (by decide +kernel)
def tT65b:Shape:= ⟨11460900703220025600,74576033211698918400,106419190417439347200⟩
theorem fT65b:Front rootT65 vT65 tT65b 146 2 52:=
front93 [8,14,21,27,34,40,43,46,47,48,49] (by decide +kernel)
theorem gT65b:Back rootT65 tT65b 56 2 52:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,43,44,45,46,47,48,49,51] (by decide +kernel)
theorem checkT65 (ha:Ray a):PairCheck rootT65 vT65 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT65 147 54 z ≤ dot vT65 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 147 at hb
  change x.j + y.j ≤ 54 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT65a :x.j ≤ 27
    · exact pair fT65al gT65al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT65ah gT65ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fT65b gT65b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT65:Packing rootT65 vT65:=
  ⟨checkT65 (Or.inl rfl),checkT65 (Or.inr (Or.inl rfl)),checkT65 (Or.inr (Or.inr rfl))⟩
def Ycn:Pass86.Tag:=⟨rootT65,vT65,by decide,by decide,packT65⟩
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
def vT66:Shape:= ⟨803131929706738176000,4019137534586013696000,46336796551198310400⟩
def rootT66:Shape:= ⟨133,61,19⟩
def tT66al:Shape:= ⟨12893472024686557867,126937367001734109867,184396134393281834667⟩
theorem fT66al:Front rootT66 vT66 tT66al 90 2 30:=
front93 [9,16] (by decide +kernel)
theorem gT66al:Back rootT66 tT66al 108 2 54:=
back93 [5,8,10,12,14,15,19,22,25,28,32,35,38,41,43,45,47,48,50,51,53] (by decide +kernel)
def tT66ahl:Shape:= ⟨7163232505033175040,142364510275679539200,221277777308137728000⟩
theorem fT66ahl:Front rootT66 vT66 tT66ahl 90 31 45:=
front93 [38] (by decide +kernel)
theorem gT66ahl:Back rootT66 tT66ahl 131 2 30:=
back93 [5,7,9,11,13,16,20,23,25,27,29] (by decide +kernel)
def tT66ahh:Shape:= ⟨3582031125505044480,143443075877508556800,222949141844062694400⟩
theorem fT66ahh:Front rootT66 vT66 tT66ahh 90 46 59:=
front93 [52,56] (by decide +kernel)
theorem gT66ahh:Back rootT66 tT66ahh 132 2 15:=
back93 [5,8,10,12,14] (by decide +kernel)
def tT66bll:Shape:= ⟨12893472024686557867,78665341832096494934,111802695877152486400⟩
theorem fT66bll:Front rootT66 vT66 tT66bll 132 2 16:=
front93 [9] (by decide +kernel)
theorem gT66bll:Back rootT66 tT66bll 42 2 54:=
back93 [5,8,12,15,22,28,41,45,48,51,53] (by decide +kernel)
def tT66blh:Shape:= ⟨10028334830112153600,61582204858213346743,87644755305081940115⟩
theorem fT66blh:Front rootT66 vT66 tT66blh 132 17 30:=
front93 [] (by decide +kernel)
theorem gT66blh:Back rootT66 tT66blh 42 2 44:=
back93 [4,7,10,12,15,18,23,29,34,37,39,41,42] (by decide +kernel)
def tT66bhl:Shape:= ⟨7163232505033175040,52729787503203901440,75917317676204190720⟩
theorem fT66bhl:Front rootT66 vT66 tT66bhl 132 31 45:=
front93 [] (by decide +kernel)
theorem gT66bhl:Back rootT66 tT66bhl 42 2 30:=
back93 [5,7,9,11,13,16,20,23,25,26,27,29] (by decide +kernel)
def tT66bhh:Shape:= ⟨3582031125505044480,46372171712896972800,72526333610815718400⟩
theorem fT66bhh:Front rootT66 vT66 tT66bhh 132 46 59:=
front93 [52,56] (by decide +kernel)
theorem gT66bhh:Back rootT66 tT66bhh 42 2 15:=
back93 [5,8,10,11,12,14] (by decide +kernel)
theorem checkT66 (ha:Ray a):PairCheck rootT66 vT66 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT66 133 61 z ≤ dot vT66 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 133 at hb
  change x.j + y.j ≤ 61 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT66a :x.j ≤ 30
    · exact pair fT66al gT66al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT66ah :x.j ≤ 45
      · exact pair fT66ahl gT66ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT66ahh gT66ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT66b :x.j ≤ 30
    · by_cases hT66bl :x.j ≤ 16
      · exact pair fT66bll gT66bll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT66blh gT66blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT66bh :x.j ≤ 45
      · exact pair fT66bhl gT66bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT66bhh gT66bhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT66:Packing rootT66 vT66:=
  ⟨checkT66 (Or.inl rfl),checkT66 (Or.inr (Or.inl rfl)),checkT66 (Or.inr (Or.inr rfl))⟩
def Yco:Pass86.Tag:=⟨rootT66,vT66,by decide,by decide,packT66⟩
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
def vT67:Shape:= ⟨722190554768511590400,3765400233988986777600,46336796551198310400⟩
def rootT67:Shape:= ⟨132,58,18⟩
def tT67al:Shape:= ⟨12177185803092841412,123613186425374298353,179789827453798719248⟩
theorem fT67al:Front rootT67 vT67 tT67al 90 2 29:=
front93 [8,15] (by decide +kernel)
theorem gT67al:Back rootT67 tT67al 106 2 53:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,44,47,50] (by decide +kernel)
def tT67ah:Shape:= ⟨6446967820480750934,142364510275679539200,221277777308137728000⟩
theorem fT67ah:Front rootT67 vT67 tT67ah 90 30 56:=
front93 [36,43,50,53] (by decide +kernel)
theorem gT67ah:Back rootT67 tT67ah 131 2 28:=
back93 [5,8,10,12,14,15,17,19,22,25,26,27] (by decide +kernel)
def tT67bll:Shape:= ⟨12177185803092841412,74395606915167292236,105763277025504623436⟩
theorem fT67bll:Front rootT67 vT67 tT67bll 131 2 15:=
front93 [8] (by decide +kernel)
theorem gT67bll:Back rootT67 tT67bll 41 2 52:=
back93 [5,8,14,21,27,34,40,46,49,50,51] (by decide +kernel)
def tT67blh:Shape:= ⟨10028334830112153600,61582204858213346743,87644755305081940115⟩
theorem fT67blh:Front rootT67 vT67 tT67blh 131 16 29:=
front93 [] (by decide +kernel)
theorem gT67blh:Back rootT67 tT67blh 41 2 42:=
back93 [4,7,10,12,17,22,27,32,37,40,41] (by decide +kernel)
def tT67bh:Shape:= ⟨6446967820480750934,50345614627889186134,72744107669276654934⟩
theorem fT67bh:Front rootT67 vT67 tT67bh 131 30 56:=
front93 [43,50,53] (by decide +kernel)
theorem gT67bh:Back rootT67 tT67bh 41 2 28:=
back93 [5,8,10,12,14,15,17,19,22,23,24,25,26,27] (by decide +kernel)
theorem checkT67 (ha:Ray a):PairCheck rootT67 vT67 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT67 132 58 z ≤ dot vT67 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 132 at hb
  change x.j + y.j ≤ 58 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT67a :x.j ≤ 29
    · exact pair fT67al gT67al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT67ah gT67ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT67b :x.j ≤ 29
    · by_cases hT67bl :x.j ≤ 15
      · exact pair fT67bll gT67bll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT67blh gT67blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT67bh gT67bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT67:Packing rootT67 vT67:=
  ⟨checkT67 (Or.inl rfl),checkT67 (Or.inr (Or.inl rfl)),checkT67 (Or.inr (Or.inr rfl))⟩
def Ycp:Pass86.Tag:=⟨rootT67,vT67,by decide,by decide,packT67⟩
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
def vT68:Shape:= ⟨645546951002450534400,3937035350833747660800,51375554376171724800⟩
def rootT68:Shape:= ⟨148,55,17⟩
def tT68all:Shape:= ⟨9312054722513675816,104584209086565013662,156094560407064038400⟩
theorem fT68all:Front rootT68 vT68 tT68all 90 2 14:=
front93 [] (by decide +kernel)
theorem gT68all:Back rootT68 tT68all 92 2 39:=
back93 [4,5,6,8,9,11,14,16,20,23,25,28,30,32,33,35,37,38] (by decide +kernel)
def tT68alh:Shape:= ⟨9312054722513675816,122666182649926017970,187850486589638400000⟩
theorem fT68alh:Front rootT68 vT68 tT68alh 90 15 27:=
front93 [] (by decide +kernel)
theorem gT68alh:Back rootT68 tT68alh 111 2 40:=
back93 [4,5,6,8,9,11,14,16,19,21,23,24,26,29,31,32,33,34,35,36,38] (by decide +kernel)
def tT68ahl:Shape:= ⟨6446967820480750934,142364510275679539200,221277777308137728000⟩
theorem fT68ahl:Front rootT68 vT68 tT68ahl 90 28 40:=
front93 [] (by decide +kernel)
theorem gT68ahl:Back rootT68 tT68ahl 131 2 27:=
back93 [5,8,11,14,16,18,20,21,23,24,26] (by decide +kernel)
def tT68ahh:Shape:= ⟨2865873228782361600,159621559904943820800,248019609882937190400⟩
theorem fT68ahh:Front rootT68 vT68 tT68ahh 90 41 53:=
front93 [47] (by decide +kernel)
theorem gT68ahh:Back rootT68 tT68ahh 147 2 14:=
back93 [5,8,11] (by decide +kernel)
def tT68bllll:Shape:= ⟨11460900703220025600,75528349301077612800,107851781180295408000⟩
theorem fT68bllll:Front rootT68 vT68 tT68bllll 147 2 5:=
front93 [] (by decide +kernel)
theorem gT68bllll:Back rootT68 tT68bllll 57 2 48:=
back93 [4,7,10,13,16,19,22,25,28,31,34,37,40,43,44,45,46,47] (by decide +kernel)
def tT68blllh:Shape:= ⟨11460900703220025600,75528349301077612800,107851781180295408000⟩
theorem fT68blllh:Front rootT68 vT68 tT68blllh 147 6 8:=
front93 [] (by decide +kernel)
theorem gT68blllh:Back rootT68 tT68blllh 57 2 49:=
back93 [4,7,10,13,16,19,22,25,28,31,34,37,40,43,44,45,46,47,48] (by decide +kernel)
def tT68bllh:Shape:= ⟨10744616949412290560,74113072653078671360,106110712994594017280⟩
theorem fT68bllh:Front rootT68 vT68 tT68bllh 147 9 14:=
front93 [] (by decide +kernel)
theorem gT68bllh:Back rootT68 tT68bllh 57 2 46:=
back93 [4,7,10,13,16,19,22,24,27,30,35,38,41,44] (by decide +kernel)
def tT68blh:Shape:= ⟨9312054722513675816,71275310417215795200,102628701300447543139⟩
theorem fT68blh:Front rootT68 vT68 tT68blh 147 15 27:=
front93 [] (by decide +kernel)
theorem gT68blh:Back rootT68 tT68blh 57 2 40:=
back93 [4,6,8,9,11,14,16,19,21,26,29,31,34,35,36,38] (by decide +kernel)
def tT68bhl:Shape:= ⟨6446967820480750934,65548522373116757334,97596801649690214400⟩
theorem fT68bhl:Front rootT68 vT68 tT68bhl 147 28 40:=
front93 [] (by decide +kernel)
theorem gT68bhl:Back rootT68 tT68bhl 57 2 27:=
back93 [5,8,11,14,16,18,20,21,23,24,26] (by decide +kernel)
def tT68bhhl:Shape:= ⟨2865873228782361600,62550655740332236800,97596801649690214400⟩
theorem fT68bhhl:Front rootT68 vT68 tT68bhhl 147 41 47:=
front93 [] (by decide +kernel)
theorem gT68bhhl:Back rootT68 tT68bhhl 57 2 14:=
back93 [5,8,11] (by decide +kernel)
def tT68bhhhl:Shape:= ⟨1433969331251712000,62550655740332236800,97596801649690214400⟩
theorem fT68bhhhl:Front rootT68 vT68 tT68bhhhl 147 48 50:=
front93 [] (by decide +kernel)
theorem gT68bhhhl:Back rootT68 tT68bhhhl 57 2 7:=
back93 [4,5,6] (by decide +kernel)
def tT68bhhhhlla:Shape:= ⟨979771007352268800,62550655740332236800,97596801649690214400⟩
theorem fT68bhhhhlla:Front rootT68 vT68 tT68bhhhhlla 119 51 51:=
front93 [] (by decide +kernel)
theorem gT68bhhhhlla:Back rootT68 tT68bhhhhlla 57 2 4:=
back93 [] (by decide +kernel)
def tT68bhhhhllb:Shape:= ⟨979771007352268800,31272253287290726400,49127230107866188800⟩
theorem fT68bhhhhllb:Front rootT68 vT68 tT68bhhhhllb 147 51 51:=
front93 [] (by decide +kernel)
theorem gT68bhhhhllb:Back rootT68 tT68bhhhhllb 28 2 4:=
back93 [] (by decide +kernel)
def tT68bhhhhlh:Shape:= ⟨979771007352268800,62550655740332236800,97596801649690214400⟩
theorem fT68bhhhhlh:Front rootT68 vT68 tT68bhhhhlh 147 52 52:=
front93 [] (by decide +kernel)
theorem gT68bhhhhlh:Back rootT68 tT68bhhhhlh 57 2 3:=
back93 [] (by decide +kernel)
def tT68bhhhhh:Shape:= ⟨979771007352268800,62550655740332236800,97596801649690214400⟩
theorem fT68bhhhhh:Front rootT68 vT68 tT68bhhhhh 147 53 53:=
front93 [] (by decide +kernel)
theorem gT68bhhhhh:Back rootT68 tT68bhhhhh 57 2 2:=
back93 [] (by decide +kernel)
theorem checkT68 (ha:Ray a):PairCheck rootT68 vT68 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT68 148 55 z ≤ dot vT68 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 148 at hb
  change x.j + y.j ≤ 55 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT68a :x.j ≤ 27
    · by_cases hT68al :x.j ≤ 14
      · exact pair fT68all gT68all hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT68alh gT68alh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT68ah :x.j ≤ 40
      · exact pair fT68ahl gT68ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT68ahh gT68ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT68b :x.j ≤ 27
    · by_cases hT68bl :x.j ≤ 14
      · by_cases hT68bll :x.j ≤ 8
        · by_cases hT68blll :x.j ≤ 5
          · exact pair fT68bllll gT68bllll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
          · exact pair fT68blllh gT68blllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · exact pair fT68bllh gT68bllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT68blh gT68blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT68bh :x.j ≤ 40
      · exact pair fT68bhl gT68bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · by_cases hT68bhh :x.j ≤ 47
        · exact pair fT68bhhl gT68bhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · by_cases hT68bhhh :x.j ≤ 50
          · exact pair fT68bhhhl gT68bhhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
          · by_cases hT68bhhhh :x.j ≤ 52
            · by_cases hT68bhhhhl :x.j ≤ 51
              · by_cases hT68bhhhhll :x.b ≤ 119
                · exact pair fT68bhhhhlla gT68bhhhhlla hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
                · exact pair fT68bhhhhllb gT68bhhhhllb hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
              · exact pair fT68bhhhhlh gT68bhhhhlh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
            · exact pair fT68bhhhhh gT68bhhhhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT68:Packing rootT68 vT68:=
  ⟨checkT68 (Or.inl rfl),checkT68 (Or.inr (Or.inl rfl)),checkT68 (Or.inr (Or.inr rfl))⟩
def Ycq:Pass86.Tag:=⟨rootT68,vT68,by decide,by decide,packT68⟩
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
def vT69:Shape:= ⟨695901692145312460800,4188150375533624678400,100873992793599590400⟩
def rootT69:Shape:= ⟨152,57,17⟩
def tT69al:Shape:= ⟨12177185803092841412,132185484026248595577,194535944733338265600⟩
theorem fT69al:Front rootT69 vT69 tT69al 90 2 28:=
front93 [8,15] (by decide +kernel)
theorem gT69al:Back rootT69 tT69al 115 2 52:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,43,44,45,46,47,48,49,50,51] (by decide +kernel)
def tT69ah:Shape:= ⟨6446967820480750934,163935822312259891200,254705068026637056000⟩
theorem fT69ah:Front rootT69 vT69 tT69ah 90 29 55:=
front93 [35,42,49] (by decide +kernel)
theorem gT69ah:Back rootT69 tT69ah 151 2 28:=
back93 [5,8,10,12,14,15,17,19,22,25,26,27] (by decide +kernel)
def tT69b:Shape:= ⟨12177185803092841412,80751698421002812236,115323244110337147483⟩
theorem fT69b:Front rootT69 vT69 tT69b 151 2 55:=
front93 [8,15,28,35,42,46,49,50,51,52] (by decide +kernel)
theorem gT69b:Back rootT69 tT69b 61 2 55:=
back93 [5,8,10,12,15,19,22,25,28,32,35,37,39,41,42,44,46,47,48,49,50,51,52,54] (by decide +kernel)
theorem checkT69 (ha:Ray a):PairCheck rootT69 vT69 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT69 152 57 z ≤ dot vT69 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 152 at hb
  change x.j + y.j ≤ 57 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT69a :x.j ≤ 28
    · exact pair fT69al gT69al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT69ah gT69ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fT69b gT69b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT69:Packing rootT69 vT69:=
  ⟨checkT69 (Or.inl rfl),checkT69 (Or.inr (Or.inl rfl)),checkT69 (Or.inr (Or.inr rfl))⟩
def Ycr:Pass86.Tag:=⟨rootT69,vT69,by decide,by decide,packT69⟩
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
def vT70:Shape:= ⟨695901692145312460800,4008796602408936345600,97416019437710745600⟩
def rootT70:Shape:= ⟨145,57,17⟩
def tT70al:Shape:= ⟨12177185803092841412,128375573981415574589,187850486589638400000⟩
theorem fT70al:Front rootT70 vT70 tT70al 90 2 28:=
front93 [8,15] (by decide +kernel)
theorem gT70al:Back rootT70 tT70al 111 2 52:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,43,44,45,46,47,48,49,50,51] (by decide +kernel)
def tT70ah:Shape:= ⟨6446967820480750934,156385863099456768000,243005516275162291200⟩
theorem fT70ah:Front rootT70 vT70 tT70ah 90 29 55:=
front93 [35,42,49] (by decide +kernel)
theorem gT70ah:Back rootT70 tT70ah 144 2 28:=
back93 [5,8,10,12,14,15,17,19,22,25,26,27] (by decide +kernel)
def tT70b:Shape:= ⟨12177185803092841412,74395606915167292236,105763277025504623436⟩
theorem fT70b:Front rootT70 vT70 tT70b 144 2 55:=
front93 [8,15,28,35,42,46,49,50,51,52] (by decide +kernel)
theorem gT70b:Back rootT70 tT70b 54 2 55:=
back93 [5,8,10,12,15,19,22,25,28,32,35,37,39,42,44,46,49,50,51,52,54] (by decide +kernel)
theorem checkT70 (ha:Ray a):PairCheck rootT70 vT70 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT70 145 57 z ≤ dot vT70 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 145 at hb
  change x.j + y.j ≤ 57 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT70a :x.j ≤ 28
    · exact pair fT70al gT70al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT70ah gT70ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fT70b gT70b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT70:Packing rootT70 vT70:=
  ⟨checkT70 (Or.inl rfl),checkT70 (Or.inr (Or.inl rfl)),checkT70 (Or.inr (Or.inr rfl))⟩
def Ycs:Pass86.Tag:=⟨rootT70,vT70,by decide,by decide,packT70⟩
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
def vT71:Shape:= ⟨803131929706738176000,3963941625915884851200,45744001512966144000⟩
def rootT71:Shape:= ⟨131,61,19⟩
def tT71al:Shape:= ⟨12893472024686557867,125984746004455133867,182963543671774020267⟩
theorem fT71al:Front rootT71 vT71 tT71al 90 2 30:=
front93 [9,16] (by decide +kernel)
theorem gT71al:Back rootT71 tT71al 107 2 54:=
back93 [5,8,10,12,14,15,19,22,25,28,32,35,38,41,43,45,47,48,50,51,53] (by decide +kernel)
def tT71ahl:Shape:= ⟨7163232505033175040,141285944673850521600,219606412772212761600⟩
theorem fT71ahl:Front rootT71 vT71 tT71ahl 90 31 45:=
front93 [38] (by decide +kernel)
theorem gT71ahl:Back rootT71 tT71ahl 130 2 30:=
back93 [5,7,9,11,13,16,20,23,25,27,29] (by decide +kernel)
def tT71ahh:Shape:= ⟨3582031125505044480,141285944673850521600,219606412772212761600⟩
theorem fT71ahh:Front rootT71 vT71 tT71ahh 90 46 59:=
front93 [52,56] (by decide +kernel)
theorem gT71ahh:Back rootT71 tT71ahh 130 2 15:=
back93 [5,8,10,12,14] (by decide +kernel)
def tT71bll:Shape:= ⟨12177185803092841412,74395606915167292236,105763277025504623436⟩
theorem fT71bll:Front rootT71 vT71 tT71bll 130 2 16:=
front93 [] (by decide +kernel)
theorem gT71bll:Back rootT71 tT71bll 40 2 53:=
back93 [5,8,14,21,27,34,40,47,50] (by decide +kernel)
def tT71blh:Shape:= ⟨10028334830112153600,61582204858213346743,87644755305081940115⟩
theorem fT71blh:Front rootT71 vT71 tT71blh 130 17 30:=
front93 [] (by decide +kernel)
theorem gT71blh:Back rootT71 tT71blh 40 2 44:=
back93 [4,7,10,12,15,18,23,29,34,37,39,41,42] (by decide +kernel)
def tT71bhl:Shape:= ⟨7163232505033175040,50828448329769553920,73052135703931008000⟩
theorem fT71bhl:Front rootT71 vT71 tT71bhl 130 31 45:=
front93 [] (by decide +kernel)
theorem gT71bhl:Back rootT71 tT71bhl 40 2 30:=
back93 [5,7,9,11,13,16,20,23,25,26,27,29] (by decide +kernel)
def tT71bhh:Shape:= ⟨3582031125505044480,44215040509238937600,69183604538965785600⟩
theorem fT71bhh:Front rootT71 vT71 tT71bhh 130 46 59:=
front93 [52,56] (by decide +kernel)
theorem gT71bhh:Back rootT71 tT71bhh 40 2 15:=
back93 [5,8,10,11,12,14] (by decide +kernel)
theorem checkT71 (ha:Ray a):PairCheck rootT71 vT71 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT71 131 61 z ≤ dot vT71 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 131 at hb
  change x.j + y.j ≤ 61 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT71a :x.j ≤ 30
    · exact pair fT71al gT71al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT71ah :x.j ≤ 45
      · exact pair fT71ahl gT71ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT71ahh gT71ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT71b :x.j ≤ 30
    · by_cases hT71bl :x.j ≤ 16
      · exact pair fT71bll gT71bll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT71blh gT71blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT71bh :x.j ≤ 45
      · exact pair fT71bhl gT71bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT71bhh gT71bhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT71:Packing rootT71 vT71:=
  ⟨checkT71 (Or.inl rfl),checkT71 (Or.inr (Or.inl rfl)),checkT71 (Or.inr (Or.inr rfl))⟩
def Yct:Pass86.Tag:=⟨rootT71,vT71,by decide,by decide,packT71⟩
end
end Koala6979.Solve12.Packs
