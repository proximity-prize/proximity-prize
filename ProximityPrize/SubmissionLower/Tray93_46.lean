import ProximityPrize.SubmissionLower.Tray93_38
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
def vT414:Shape:= ⟨695901692145312460800,3163271671963977062400,81114145045663334400⟩
def rootT414:Shape:= ⟨112,57,17⟩
def tT414al:Shape:= ⟨12177185803092841412,113135933802083490636,164031329303174779483⟩
theorem fT414al:Front rootT414 vT414 tT414al 90 2 28:=
front93 [8,15,22] (by decide +kernel)
theorem gT414al:Back rootT414 tT414al 95 2 52:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,43,44,45,46,47,48,49,50,51] (by decide +kernel)
def tT414ah:Shape:= ⟨6446967820480750934,120793198239099187200,187850486589638400000⟩
theorem fT414ah:Front rootT414 vT414 tT414ah 90 29 55:=
front93 [35,39,42,49] (by decide +kernel)
theorem gT414ah:Back rootT414 tT414ah 111 2 28:=
back93 [5,8,10,12,14,15,17,19,22,25,26,27] (by decide +kernel)
def tT414b:Shape:= ⟨12177185803092841412,74395606915167292236,105763277025504623436⟩
theorem fT414b:Front rootT414 vT414 tT414b 111 2 55:=
front93 [8,15,28,35,42,46,49,50,51,52] (by decide +kernel)
theorem gT414b:Back rootT414 tT414b 21 2 55:=
back93 [8,15,28,35,42,46,49,50,51,52,54] (by decide +kernel)
theorem checkT414 (ha:Ray a):PairCheck rootT414 vT414 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT414 112 57 z ≤ dot vT414 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 112 at hb
  change x.j + y.j ≤ 57 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT414a :x.j ≤ 28
    · exact pair fT414al gT414al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT414ah gT414ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fT414b gT414b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT414:Packing rootT414 vT414:=
  ⟨checkT414 (Or.inl rfl),checkT414 (Or.inr (Or.inl rfl)),checkT414 (Or.inr (Or.inr rfl))⟩
def Ypy:Pass86.Tag:=⟨rootT414,vT414,by decide,by decide,packT414⟩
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
def vT415:Shape:= ⟨830952182550707712000,4453101362231766374400,72197502884106393600⟩
def rootT415:Shape:= ⟨146,62,19⟩
def tT415al:Shape:= ⟨12893472024686557867,134558334979965917867,196207309269263232000⟩
theorem fT415al:Front rootT415 vT415 tT415al 90 2 31:=
front93 [16] (by decide +kernel)
theorem gT415al:Back rootT415 tT415al 116 2 54:=
back93 [5,8,10,12,14,15,17,19,22,25,28,32,35,38,41,43,45,47,48,50,51,53] (by decide +kernel)
def tT415ah:Shape:= ⟨7163232505033175040,157464428701285785600,244676880811087257600⟩
theorem fT415ah:Front rootT415 vT415 tT415ah 90 32 60:=
front93 [46,53,55,57] (by decide +kernel)
theorem gT415ah:Back rootT415 tT415ah 145 2 30:=
back93 [5,7,9,11,13,16,20,23,25,27,29] (by decide +kernel)
def tT415bl:Shape:= ⟨13609759190887348548,82934561290373691285,117842082164618706190⟩
theorem fT415bl:Front rootT415 vT415 tT415bl 145 2 31:=
front93 [5,9,16] (by decide +kernel)
theorem gT415bl:Back rootT415 tT415bl 55 2 60:=
back93 [5,7,9,13,16,20,24,31,35,39,46,53,55,56,57] (by decide +kernel)
def tT415bh:Shape:= ⟨7163232505033175040,65088492130527160320,94541000495979878400⟩
theorem fT415bh:Front rootT415 vT415 tT415bh 145 32 60:=
front93 [46,53,55,57] (by decide +kernel)
theorem gT415bh:Back rootT415 tT415bh 55 2 30:=
back93 [5,7,9,11,13,16,20,23,25,26,27,29] (by decide +kernel)
theorem checkT415 (ha:Ray a):PairCheck rootT415 vT415 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT415 146 62 z ≤ dot vT415 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 146 at hb
  change x.j + y.j ≤ 62 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT415a :x.j ≤ 31
    · exact pair fT415al gT415al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT415ah gT415ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT415b :x.j ≤ 31
    · exact pair fT415bl gT415bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT415bh gT415bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT415:Packing rootT415 vT415:=
  ⟨checkT415 (Or.inl rfl),checkT415 (Or.inr (Or.inl rfl)),checkT415 (Or.inr (Or.inr rfl))⟩
def Ypz:Pass86.Tag:=⟨rootT415,vT415,by decide,by decide,packT415⟩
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
def vT416:Shape:= ⟨722190554768511590400,3242092955102135193600,40408846168876646400⟩
def rootT416:Shape:= ⟨112,58,18⟩
def tT416al:Shape:= ⟨12177185803092841412,114088411313291745883,165463920044140592189⟩
theorem fT416al:Front rootT416 vT416 tT416al 90 2 29:=
front93 [8,15,22] (by decide +kernel)
theorem gT416al:Back rootT416 tT416al 96 2 53:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,44,47,50] (by decide +kernel)
def tT416ah:Shape:= ⟨6446967820480750934,120793198239099187200,187850486589638400000⟩
theorem fT416ah:Front rootT416 vT416 tT416ah 90 30 56:=
front93 [33,36,43,50,53] (by decide +kernel)
theorem gT416ah:Back rootT416 tT416ah 111 2 28:=
back93 [5,8,10,12,14,15,17,19,22,25,26,27] (by decide +kernel)
def tT416bll:Shape:= ⟨10744616949412290560,65854178338431262720,93684315578318653440⟩
theorem fT416bll:Front rootT416 vT416 tT416bll 111 2 15:=
front93 [] (by decide +kernel)
theorem gT416bll:Back rootT416 tT416bll 21 2 46:=
back93 [4,7,13,24,35,41,44] (by decide +kernel)
def tT416blh:Shape:= ⟨10028334830112153600,61582204858213346743,87644755305081940115⟩
theorem fT416blh:Front rootT416 vT416 tT416blh 111 16 29:=
front93 [] (by decide +kernel)
theorem gT416blh:Back rootT416 tT416blh 21 2 42:=
back93 [4,7,12,22,32,37,40,41] (by decide +kernel)
def tT416bh:Shape:= ⟨6446967820480750934,40198552722181188267,57445451334516838400⟩
theorem fT416bh:Front rootT416 vT416 tT416bh 111 30 56:=
front93 [43,50,53] (by decide +kernel)
theorem gT416bh:Back rootT416 tT416bh 21 2 28:=
back93 [5,8,12,15,19,22,25,26,27] (by decide +kernel)
theorem checkT416 (ha:Ray a):PairCheck rootT416 vT416 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT416 112 58 z ≤ dot vT416 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 112 at hb
  change x.j + y.j ≤ 58 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT416a :x.j ≤ 29
    · exact pair fT416al gT416al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT416ah gT416ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT416b :x.j ≤ 29
    · by_cases hT416bl :x.j ≤ 15
      · exact pair fT416bll gT416bll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT416blh gT416blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT416bh gT416bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT416:Packing rootT416 vT416:=
  ⟨checkT416 (Or.inl rfl),checkT416 (Or.inr (Or.inl rfl)),checkT416 (Or.inr (Or.inr rfl))⟩
def Yqa:Pass86.Tag:=⟨rootT416,vT416,by decide,by decide,packT416⟩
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
def vT417:Shape:= ⟨722190554768511590400,3320589046935162931200,41298038726224896000⟩
def rootT417:Shape:= ⟨115,58,18⟩
def tT417al:Shape:= ⟨12177185803092841412,115993366335708256377,168329101526072217600⟩
theorem fT417al:Front rootT417 vT417 tT417al 90 2 29:=
front93 [8,15,22] (by decide +kernel)
theorem gT417al:Back rootT417 tT417al 98 2 53:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,44,47,50] (by decide +kernel)
def tT417ah:Shape:= ⟨6446967820480750934,124028895044586240000,192864580197413299200⟩
theorem fT417ah:Front rootT417 vT417 tT417ah 90 30 56:=
front93 [33,36,43,50,53] (by decide +kernel)
theorem gT417ah:Back rootT417 tT417ah 114 2 28:=
back93 [5,8,10,12,14,15,17,19,22,25,26,27] (by decide +kernel)
def tT417bll:Shape:= ⟨10744616949412290560,65854178338431262720,93684315578318653440⟩
theorem fT417bll:Front rootT417 vT417 tT417bll 114 2 15:=
front93 [] (by decide +kernel)
theorem gT417bll:Back rootT417 tT417bll 24 2 47:=
back93 [4,7,13,24,30,36,39,42,44,45] (by decide +kernel)
def tT417blh:Shape:= ⟨10028334830112153600,61582204858213346743,87644755305081940115⟩
theorem fT417blh:Front rootT417 vT417 tT417blh 114 16 29:=
front93 [] (by decide +kernel)
theorem gT417blh:Back rootT417 tT417blh 24 2 42:=
back93 [4,7,12,22,32,37,40,41] (by decide +kernel)
def tT417bh:Shape:= ⟨6446967820480750934,40198552722181188267,57445451334516838400⟩
theorem fT417bh:Front rootT417 vT417 tT417bh 114 30 56:=
front93 [43,50,53] (by decide +kernel)
theorem gT417bh:Back rootT417 tT417bh 24 2 28:=
back93 [5,8,12,15,19,22,25,26,27] (by decide +kernel)
theorem checkT417 (ha:Ray a):PairCheck rootT417 vT417 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT417 115 58 z ≤ dot vT417 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 115 at hb
  change x.j + y.j ≤ 58 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT417a :x.j ≤ 29
    · exact pair fT417al gT417al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT417ah gT417ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT417b :x.j ≤ 29
    · by_cases hT417bl :x.j ≤ 15
      · exact pair fT417bll gT417bll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT417blh gT417blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT417bh gT417bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT417:Packing rootT417 vT417:=
  ⟨checkT417 (Or.inl rfl),checkT417 (Or.inr (Or.inl rfl)),checkT417 (Or.inr (Or.inr rfl))⟩
def Yqb:Pass86.Tag:=⟨rootT417,vT417,by decide,by decide,packT417⟩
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
def vT418:Shape:= ⟨859217032412487475200,3786959030357159424000,84078122207853772800⟩
def rootT418:Shape:= ⟨120,63,19⟩
def tT418al:Shape:= ⟨12893472024686557867,122174262015339229867,177233180785742762667⟩
theorem fT418al:Front rootT418 vT418 tT418al 90 2 31:=
front93 [9,16,24] (by decide +kernel)
theorem gT418al:Back rootT418 tT418al 103 2 54:=
back93 [5,8,10,12,14,15,19,22,25,28,32,35,38,41,43,45,47,48,50,51,53] (by decide +kernel)
def tT418ah:Shape:= ⟨7163232505033175040,129421723053731328000,201221402877038131200⟩
theorem fT418ah:Front rootT418 vT418 tT418ah 90 32 61:=
front93 [39,46,54,58] (by decide +kernel)
theorem gT418ah:Back rootT418 tT418ah 119 2 31:=
back93 [5,7,9,11,13,16,20,22,24,26,28,29,30] (by decide +kernel)
def tT418b:Shape:= ⟨13609759190887348548,82934561290373691285,117842082164618706190⟩
theorem fT418b:Front rootT418 vT418 tT418b 119 2 61:=
front93 [9,16,31,39,46,50,52,54,56,58] (by decide +kernel)
theorem gT418b:Back rootT418 tT418b 29 2 61:=
back93 [5,9,16,31,39,46,50,52,54,56,58,60] (by decide +kernel)
theorem checkT418 (ha:Ray a):PairCheck rootT418 vT418 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT418 120 63 z ≤ dot vT418 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 120 at hb
  change x.j + y.j ≤ 63 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT418a :x.j ≤ 31
    · exact pair fT418al gT418al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT418ah gT418ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fT418b gT418b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT418:Packing rootT418 vT418:=
  ⟨checkT418 (Or.inl rfl),checkT418 (Or.inr (Or.inl rfl)),checkT418 (Or.inr (Or.inr rfl))⟩
def Yqc:Pass86.Tag:=⟨rootT418,vT418,by decide,by decide,packT418⟩
end
end Koala6979.Solve12.Packs
