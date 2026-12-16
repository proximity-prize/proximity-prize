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
def vT54:Shape:= ⟨695901692145312460800,4060040537587418726400,98404011825107558400⟩
def rootT54:Shape:= ⟨147,57,17⟩
def tT54al:Shape:= ⟨12177185803092841412,129328051492623829836,189521851125563366400⟩
theorem fT54al:Front rootT54 vT54 tT54al 90 2 28:=
front93 [8,15] (by decide +kernel)
theorem gT54al:Back rootT54 tT54al 112 2 52:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,43,44,45,46,47,48,49,50,51] (by decide +kernel)
def tT54ah:Shape:= ⟨6446967820480750934,158542994303114803200,246348245347012224000⟩
theorem fT54ah:Front rootT54 vT54 tT54ah 90 29 55:=
front93 [35,42,49] (by decide +kernel)
theorem gT54ah:Back rootT54 tT54ah 146 2 28:=
back93 [5,8,10,12,14,15,17,19,22,25,26,27] (by decide +kernel)
def tT54b:Shape:= ⟨12177185803092841412,75989310864961536000,108160290405508083953⟩
theorem fT54b:Front rootT54 vT54 tT54b 146 2 55:=
front93 [8,15,28,35,42,46,49,50,51,52] (by decide +kernel)
theorem gT54b:Back rootT54 tT54b 56 2 55:=
back93 [5,8,10,12,15,19,22,25,28,32,35,37,39,42,44,46,47,48,49,50,51,52,54] (by decide +kernel)
theorem checkT54 (ha:Ray a):PairCheck rootT54 vT54 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT54 147 57 z ≤ dot vT54 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 147 at hb
  change x.j + y.j ≤ 57 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT54a :x.j ≤ 28
    · exact pair fT54al gT54al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT54ah gT54ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fT54b gT54b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT54:Packing rootT54 vT54:=
  ⟨checkT54 (Or.inl rfl),checkT54 (Or.inr (Or.inl rfl)),checkT54 (Or.inr (Or.inr rfl))⟩
def Ycc:Pass86.Tag:=⟨rootT54,vT54,by decide,by decide,packT54⟩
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
def vT55:Shape:= ⟨722190554768511590400,3713069506100301619200,45744001512966144000⟩
def rootT55:Shape:= ⟨130,58,18⟩
def tT55al:Shape:= ⟨12177185803092841412,122660708914166043106,178357236712832906542⟩
theorem fT55al:Front rootT55 vT55 tT55al 90 2 29:=
front93 [8,15] (by decide +kernel)
theorem gT55al:Back rootT55 tT55al 105 2 53:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,44,47,50] (by decide +kernel)
def tT55ah:Shape:= ⟨6446967820480750934,140207379072021504000,217935048236287795200⟩
theorem fT55ah:Front rootT55 vT55 tT55ah 90 30 56:=
front93 [36,43,50,53] (by decide +kernel)
theorem gT55ah:Back rootT55 tT55ah 129 2 28:=
back93 [5,8,10,12,14,15,17,19,22,25,26,27] (by decide +kernel)
def tT55bll:Shape:= ⟨12177185803092841412,74395606915167292236,105763277025504623436⟩
theorem fT55bll:Front rootT55 vT55 tT55bll 129 2 15:=
front93 [8] (by decide +kernel)
theorem gT55bll:Back rootT55 tT55bll 39 2 52:=
back93 [5,8,14,21,27,34,40,46,49,50,51] (by decide +kernel)
def tT55blh:Shape:= ⟨10028334830112153600,61582204858213346743,87644755305081940115⟩
theorem fT55blh:Front rootT55 vT55 tT55blh 129 16 29:=
front93 [] (by decide +kernel)
theorem gT55blh:Back rootT55 tT55blh 39 2 42:=
back93 [4,7,10,12,17,22,27,32,37,40,41] (by decide +kernel)
def tT55bh:Shape:= ⟨6446967820480750934,48445251159735739734,69878925564689083734⟩
theorem fT55bh:Front rootT55 vT55 tT55bh 129 30 56:=
front93 [43,50,53] (by decide +kernel)
theorem gT55bh:Back rootT55 tT55bh 39 2 28:=
back93 [5,8,10,12,14,15,17,19,22,23,24,25,26,27] (by decide +kernel)
theorem checkT55 (ha:Ray a):PairCheck rootT55 vT55 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT55 130 58 z ≤ dot vT55 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 130 at hb
  change x.j + y.j ≤ 58 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT55a :x.j ≤ 29
    · exact pair fT55al gT55al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT55ah gT55ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT55b :x.j ≤ 29
    · by_cases hT55bl :x.j ≤ 15
      · exact pair fT55bll gT55bll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT55blh gT55blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT55bh gT55bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT55:Packing rootT55 vT55:=
  ⟨checkT55 (Or.inl rfl),checkT55 (Or.inr (Or.inl rfl)),checkT55 (Or.inr (Or.inr rfl))⟩
def Ycd:Pass86.Tag:=⟨rootT55,vT55,by decide,by decide,packT55⟩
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
def vT56:Shape:= ⟨775410476692817203200,4009451106072545740800,92476057500726681600⟩
def rootT56:Shape:= ⟨136,60,18⟩
def tT56al:Shape:= ⟨12893472024686557867,128842608996292061867,187261315836297463467⟩
theorem fT56al:Front rootT56 vT56 tT56al 90 2 30:=
front93 [9,16] (by decide +kernel)
theorem gT56al:Back rootT56 tT56al 110 2 54:=
back93 [5,8,10,12,14,15,19,22,25,28,32,35,38,41,43,45,47,48,50,51,53] (by decide +kernel)
def tT56ah:Shape:= ⟨6446967820480750934,146678772682995609600,227963235451837593600⟩
theorem fT56ah:Front rootT56 vT56 tT56ah 90 31 58:=
front93 [37,44,51] (by decide +kernel)
theorem gT56ah:Back rootT56 tT56ah 135 2 29:=
back93 [5,8,10,12,14,15,17,19,22,26] (by decide +kernel)
def tT56b:Shape:= ⟨12893472024686557867,78665341832096494934,111802695877152486400⟩
theorem fT56b:Front rootT56 vT56 tT56b 135 2 58:=
front93 [9,16,30,37,44,48,51,53,55] (by decide +kernel)
theorem gT56b:Back rootT56 tT56b 45 2 58:=
back93 [5,9,16,23,30,37,44,48,51,53,55,57] (by decide +kernel)
theorem checkT56 (ha:Ray a):PairCheck rootT56 vT56 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT56 136 60 z ≤ dot vT56 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 136 at hb
  change x.j + y.j ≤ 60 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT56a :x.j ≤ 30
    · exact pair fT56al gT56al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT56ah gT56ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fT56b gT56b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT56:Packing rootT56 vT56:=
  ⟨checkT56 (Or.inl rfl),checkT56 (Or.inr (Or.inl rfl)),checkT56 (Or.inr (Or.inr rfl))⟩
def Yce:Pass86.Tag:=⟨rootT56,vT56,by decide,by decide,packT56⟩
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
def vT57:Shape:= ⟨803131929706738176000,3715560036900305049600,43076423840921395200⟩
def rootT57:Shape:= ⟨122,61,19⟩
def tT57al:Shape:= ⟨12893472024686557867,122174262015339229867,177233180785742762667⟩
theorem fT57al:Front rootT57 vT57 tT57al 90 2 30:=
front93 [9,16,23] (by decide +kernel)
theorem gT57al:Back rootT57 tT57al 103 2 54:=
back93 [5,8,10,12,14,15,19,22,25,28,32,35,38,41,43,45,47,48,50,51,53] (by decide +kernel)
def tT57ahl:Shape:= ⟨7163232505033175040,131578854257389363200,204564131948888064000⟩
theorem fT57ahl:Front rootT57 vT57 tT57ahl 90 31 45:=
front93 [38] (by decide +kernel)
theorem gT57ahl:Back rootT57 tT57ahl 121 2 30:=
back93 [5,7,9,11,13,16,20,23,25,27,29] (by decide +kernel)
def tT57ahh:Shape:= ⟨3582031125505044480,131578854257389363200,204564131948888064000⟩
theorem fT57ahh:Front rootT57 vT57 tT57ahh 90 46 59:=
front93 [52,56] (by decide +kernel)
theorem gT57ahh:Back rootT57 tT57ahh 121 2 15:=
back93 [5,8,10,12,14] (by decide +kernel)
def tT57bll:Shape:= ⟨11460900703220025600,70125259891088832000,99723819503891059200⟩
theorem fT57bll:Front rootT57 vT57 tT57bll 121 2 16:=
front93 [] (by decide +kernel)
theorem gT57bll:Back rootT57 tT57bll 31 2 50:=
back93 [5,8,14,26,32,38,44,47] (by decide +kernel)
def tT57blh:Shape:= ⟨10028334830112153600,61582204858213346743,87644755305081940115⟩
theorem fT57blh:Front rootT57 vT57 tT57blh 121 17 30:=
front93 [] (by decide +kernel)
theorem gT57blh:Back rootT57 tT57blh 31 2 44:=
back93 [4,7,12,18,23,29,34,37,39,41,42] (by decide +kernel)
def tT57bhl:Shape:= ⟨7163232505033175040,44480040096376135680,63485612649506165760⟩
theorem fT57bhl:Front rootT57 vT57 tT57bhl 121 31 45:=
front93 [] (by decide +kernel)
theorem gT57bhl:Back rootT57 tT57bhl 31 2 30:=
back93 [5,7,9,13,16,20,23,25,27,29] (by decide +kernel)
def tT57bhh:Shape:= ⟨3582031125505044480,35013428302743490560,54141323715641088000⟩
theorem fT57bhh:Front rootT57 vT57 tT57bhh 121 46 59:=
front93 [52,56] (by decide +kernel)
theorem gT57bhh:Back rootT57 tT57bhh 31 2 15:=
back93 [5,8,10,11,12,14] (by decide +kernel)
theorem checkT57 (ha:Ray a):PairCheck rootT57 vT57 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT57 122 61 z ≤ dot vT57 z):=by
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
  · by_cases hT57a :x.j ≤ 30
    · exact pair fT57al gT57al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT57ah :x.j ≤ 45
      · exact pair fT57ahl gT57ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT57ahh gT57ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT57b :x.j ≤ 30
    · by_cases hT57bl :x.j ≤ 16
      · exact pair fT57bll gT57bll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT57blh gT57blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT57bh :x.j ≤ 45
      · exact pair fT57bhl gT57bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT57bhh gT57bhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT57:Packing rootT57 vT57:=
  ⟨checkT57 (Or.inl rfl),checkT57 (Or.inr (Or.inl rfl)),checkT57 (Or.inr (Or.inr rfl))⟩
def Ycf:Pass86.Tag:=⟨rootT57,vT57,by decide,by decide,packT57⟩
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
def vT58:Shape:= ⟨803131929706738176000,3936343671580820428800,45447603993850060800⟩
def rootT58:Shape:= ⟨130,61,19⟩
def tT58al:Shape:= ⟨12893472024686557867,125984746004455133867,182963543671774020267⟩
theorem fT58al:Front rootT58 vT58 tT58al 90 2 30:=
front93 [9,16] (by decide +kernel)
theorem gT58al:Back rootT58 tT58al 107 2 54:=
back93 [5,8,10,12,14,15,19,22,25,28,32,35,38,41,43,45,47,48,50,51,53] (by decide +kernel)
def tT58ahl:Shape:= ⟨7163232505033175040,140207379072021504000,217935048236287795200⟩
theorem fT58ahl:Front rootT58 vT58 tT58ahl 90 31 45:=
front93 [38] (by decide +kernel)
theorem gT58ahl:Back rootT58 tT58ahl 129 2 30:=
back93 [5,7,9,11,13,16,20,23,25,27,29] (by decide +kernel)
def tT58ahh:Shape:= ⟨3582031125505044480,140207379072021504000,217935048236287795200⟩
theorem fT58ahh:Front rootT58 vT58 tT58ahh 90 46 59:=
front93 [52,56] (by decide +kernel)
theorem gT58ahh:Back rootT58 tT58ahh 129 2 15:=
back93 [5,8,10,12,14] (by decide +kernel)
def tT58bll:Shape:= ⟨12177185803092841412,74395606915167292236,105763277025504623436⟩
theorem fT58bll:Front rootT58 vT58 tT58bll 129 2 16:=
front93 [] (by decide +kernel)
theorem gT58bll:Back rootT58 tT58bll 39 2 53:=
back93 [5,8,14,21,27,34,40,47,50] (by decide +kernel)
def tT58blh:Shape:= ⟨10028334830112153600,61582204858213346743,87644755305081940115⟩
theorem fT58blh:Front rootT58 vT58 tT58blh 129 17 30:=
front93 [] (by decide +kernel)
theorem gT58blh:Back rootT58 tT58blh 39 2 44:=
back93 [4,7,10,12,15,18,23,29,34,37,39,41,42] (by decide +kernel)
def tT58bhl:Shape:= ⟨7163232505033175040,49877778743052380160,71619544717794416640⟩
theorem fT58bhl:Front rootT58 vT58 tT58bhl 129 31 45:=
front93 [] (by decide +kernel)
theorem gT58bhl:Back rootT58 tT58bhl 39 2 30:=
back93 [5,7,9,11,13,16,20,23,25,26,27,29] (by decide +kernel)
def tT58bhh:Shape:= ⟨3582031125505044480,43136474907409920000,67512240003040819200⟩
theorem fT58bhh:Front rootT58 vT58 tT58bhh 129 46 59:=
front93 [52,56] (by decide +kernel)
theorem gT58bhh:Back rootT58 tT58bhh 39 2 15:=
back93 [5,8,10,11,12,14] (by decide +kernel)
theorem checkT58 (ha:Ray a):PairCheck rootT58 vT58 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT58 130 61 z ≤ dot vT58 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 130 at hb
  change x.j + y.j ≤ 61 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT58a :x.j ≤ 30
    · exact pair fT58al gT58al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT58ah :x.j ≤ 45
      · exact pair fT58ahl gT58ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT58ahh gT58ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT58b :x.j ≤ 30
    · by_cases hT58bl :x.j ≤ 16
      · exact pair fT58bll gT58bll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT58blh gT58blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT58bh :x.j ≤ 45
      · exact pair fT58bhl gT58bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT58bhh gT58bhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT58:Packing rootT58 vT58:=
  ⟨checkT58 (Or.inl rfl),checkT58 (Or.inr (Or.inl rfl)),checkT58 (Or.inr (Or.inr rfl))⟩
def Ycg:Pass86.Tag:=⟨rootT58,vT58,by decide,by decide,packT58⟩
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
def vT59:Shape:= ⟨620690678769973248000,3500618013990738432000,92476057500726681600⟩
def rootT59:Shape:= ⟨134,54,16⟩
def tT59al:Shape:= ⟨11460900703220025600,120287205501876249600,176150934838163635200⟩
theorem fT59al:Front rootT59 vT59 tT59al 90 2 27:=
front93 [8,14,21] (by decide +kernel)
theorem gT59al:Back rootT59 tT59al 104 2 51:=
back93 [5,8,11,14,17,20,23,26,28,30,32,33,35,36,38,39,41,42,44,45,47,48] (by decide +kernel)
def tT59ah:Shape:= ⟨5730710763630451200,144521641479337574400,224620506379987660800⟩
theorem fT59ah:Front rootT59 vT59 tT59ah 90 28 52:=
front93 [34,40,46] (by decide +kernel)
theorem gT59ah:Back rootT59 tT59ah 133 2 26:=
back93 [5,8,11,14,17,20,23] (by decide +kernel)
def tT59b:Shape:= ⟨11460900703220025600,70125259891088832000,99723819503891059200⟩
theorem fT59b:Front rootT59 vT59 tT59b 133 2 52:=
front93 [8,14,21,27,34,40,43,46,47,48,49] (by decide +kernel)
theorem gT59b:Back rootT59 tT59b 43 2 52:=
back93 [5,8,14,18,21,27,34,40,43,46,47,48,49,51] (by decide +kernel)
theorem checkT59 (ha:Ray a):PairCheck rootT59 vT59 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT59 134 54 z ≤ dot vT59 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 134 at hb
  change x.j + y.j ≤ 54 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT59a :x.j ≤ 27
    · exact pair fT59al gT59al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT59ah gT59ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fT59b gT59b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT59:Packing rootT59 vT59:=
  ⟨checkT59 (Or.inl rfl),checkT59 (Or.inr (Or.inl rfl)),checkT59 (Or.inr (Or.inr rfl))⟩
def Ych:Pass86.Tag:=⟨rootT59,vT59,by decide,by decide,packT59⟩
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
def vT60:Shape:= ⟨748578217221759283200,3833650001834197862400,67059943750812211200⟩
def rootT60:Shape:= ⟨132,59,18⟩
def tT60al:Shape:= ⟨12177185803092841412,123613186425374298353,179789827453798719248⟩
theorem fT60al:Front rootT60 vT60 tT60al 90 2 29:=
front93 [15] (by decide +kernel)
theorem gT60al:Back rootT60 tT60al 106 2 53:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,44,47,50] (by decide +kernel)
def tT60ah:Shape:= ⟨6446967820480750934,142364510275679539200,221277777308137728000⟩
theorem fT60ah:Front rootT60 vT60 tT60ah 90 30 57:=
front93 [36,43,50] (by decide +kernel)
theorem gT60ah:Back rootT60 tT60ah 131 2 29:=
back93 [5,8,10,12,14,15,17,19,22,26] (by decide +kernel)
def tT60bl:Shape:= ⟨12893472024686557867,78665341832096494934,111802695877152486400⟩
theorem fT60bl:Front rootT60 vT60 tT60bl 131 2 29:=
front93 [8,15] (by decide +kernel)
theorem gT60bl:Back rootT60 tT60bl 41 2 57:=
back93 [5,8,15,22,29,36,43,50,52,53,54] (by decide +kernel)
def tT60bh:Shape:= ⟨6446967820480750934,50345614627889186134,72744107669276654934⟩
theorem fT60bh:Front rootT60 vT60 tT60bh 131 30 57:=
front93 [43,50,52,54] (by decide +kernel)
theorem gT60bh:Back rootT60 tT60bh 41 2 29:=
back93 [5,8,10,12,14,15,17,19,22,23,24,26] (by decide +kernel)
theorem checkT60 (ha:Ray a):PairCheck rootT60 vT60 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT60 132 59 z ≤ dot vT60 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 132 at hb
  change x.j + y.j ≤ 59 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT60a :x.j ≤ 29
    · exact pair fT60al gT60al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT60ah gT60ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT60b :x.j ≤ 29
    · exact pair fT60bl gT60bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT60bh gT60bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT60:Packing rootT60 vT60:=
  ⟨checkT60 (Or.inl rfl),checkT60 (Or.inr (Or.inl rfl)),checkT60 (Or.inr (Or.inr rfl))⟩
def Yci:Pass86.Tag:=⟨rootT60,vT60,by decide,by decide,packT60⟩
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
def vT61:Shape:= ⟨748578217221759283200,3913479884720656281600,68245534320033945600⟩
def rootT61:Shape:= ⟨135,59,18⟩
def tT61al:Shape:= ⟨12177185803092841412,125518141447790808848,182836392981863500800⟩
theorem fT61al:Front rootT61 vT61 tT61al 90 2 29:=
front93 [15] (by decide +kernel)
theorem gT61al:Back rootT61 tT61al 108 2 53:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,44,47,50] (by decide +kernel)
def tT61ah:Shape:= ⟨6446967820480750934,145600207081166592000,226291870915912627200⟩
theorem fT61ah:Front rootT61 vT61 tT61ah 90 30 57:=
front93 [36,43,50] (by decide +kernel)
theorem gT61ah:Back rootT61 tT61ah 134 2 29:=
back93 [5,8,10,12,14,15,17,19,22,26] (by decide +kernel)
def tT61bl:Shape:= ⟨12893472024686557867,78665341832096494934,111802695877152486400⟩
theorem fT61bl:Front rootT61 vT61 tT61bl 134 2 29:=
front93 [8,15] (by decide +kernel)
theorem gT61bl:Back rootT61 tT61bl 44 2 57:=
back93 [5,8,12,15,22,29,36,43,50,52,53,54] (by decide +kernel)
def tT61bh:Shape:= ⟨6446967820480750934,53196159830119355734,77041880826158011734⟩
theorem fT61bh:Front rootT61 vT61 tT61bh 134 30 57:=
front93 [43,50,52,54] (by decide +kernel)
theorem gT61bh:Back rootT61 tT61bh 44 2 29:=
back93 [5,8,10,12,14,15,17,19,20,21,22,23,24,26] (by decide +kernel)
theorem checkT61 (ha:Ray a):PairCheck rootT61 vT61 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT61 135 59 z ≤ dot vT61 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 135 at hb
  change x.j + y.j ≤ 59 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT61a :x.j ≤ 29
    · exact pair fT61al gT61al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT61ah gT61ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT61b :x.j ≤ 29
    · exact pair fT61bl gT61bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT61bh gT61bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT61:Packing rootT61 vT61:=
  ⟨checkT61 (Or.inl rfl),checkT61 (Or.inr (Or.inl rfl)),checkT61 (Or.inr (Or.inr rfl))⟩
def Ycj:Pass86.Tag:=⟨rootT61,vT61,by decide,by decide,packT61⟩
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
def vT62:Shape:= ⟨775410476692817203200,4252942127892213043200,96922023244012339200⟩
def rootT62:Shape:= ⟨145,60,18⟩
def tT62al:Shape:= ⟨12893472024686557867,132653092985407965867,192991678722328721067⟩
theorem fT62al:Front rootT62 vT62 tT62al 90 2 30:=
front93 [9,16] (by decide +kernel)
theorem gT62al:Back rootT62 tT62al 114 2 54:=
back93 [5,8,10,12,14,15,17,19,22,25,28,32,35,38,41,43,45,47,48,50,51,53] (by decide +kernel)
def tT62ah:Shape:= ⟨6446967820480750934,156385863099456768000,243005516275162291200⟩
theorem fT62ah:Front rootT62 vT62 tT62ah 90 31 58:=
front93 [44,51] (by decide +kernel)
theorem gT62ah:Back rootT62 tT62ah 144 2 29:=
back93 [5,8,10,12,14,15,17,19,22,26] (by decide +kernel)
def tT62b:Shape:= ⟨12893472024686557867,78665341832096494934,111802695877152486400⟩
theorem fT62b:Front rootT62 vT62 tT62b 144 2 58:=
front93 [9,16,30,37,44,48,51,53,55] (by decide +kernel)
theorem gT62b:Back rootT62 tT62b 54 2 58:=
back93 [5,7,9,13,16,23,27,30,34,37,44,48,51,53,55,57] (by decide +kernel)
theorem checkT62 (ha:Ray a):PairCheck rootT62 vT62 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT62 145 60 z ≤ dot vT62 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 145 at hb
  change x.j + y.j ≤ 60 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT62a :x.j ≤ 30
    · exact pair fT62al gT62al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT62ah gT62ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fT62b gT62b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT62:Packing rootT62 vT62:=
  ⟨checkT62 (Or.inl rfl),checkT62 (Or.inr (Or.inl rfl)),checkT62 (Or.inr (Or.inr rfl))⟩
def Yck:Pass86.Tag:=⟨rootT62,vT62,by decide,by decide,packT62⟩
end
end Koala6979.Solve12.Packs
