import ProximityPrize.SubmissionLower.Tray93_5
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
def vT117:Shape:= ⟨695901692145312460800,3906308732051971584000,95440034662917120000⟩
def rootT117:Shape:= ⟨141,57,17⟩
def tT117al:Shape:= ⟨12177185803092841412,126470618958999064095,184507757517788467200⟩
theorem fT117al:Front rootT117 vT117 tT117al 90 2 28:=
front93 [8,15] (by decide +kernel)
theorem gT117al:Back rootT117 tT117al 109 2 52:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,43,44,45,46,47,48,49,50,51] (by decide +kernel)
def tT117ah:Shape:= ⟨6446967820480750934,152071600692140697600,236320058131462425600⟩
theorem fT117ah:Front rootT117 vT117 tT117ah 90 29 55:=
front93 [35,42,49] (by decide +kernel)
theorem gT117ah:Back rootT117 tT117ah 140 2 28:=
back93 [5,8,10,12,14,15,17,19,22,25,26,27] (by decide +kernel)
def tT117b:Shape:= ⟨12177185803092841412,74395606915167292236,105763277025504623436⟩
theorem fT117b:Front rootT117 vT117 tT117b 140 2 55:=
front93 [8,15,28,35,42,46,49,50,51,52] (by decide +kernel)
theorem gT117b:Back rootT117 tT117b 50 2 55:=
back93 [5,8,12,15,19,22,28,35,39,42,46,49,50,51,52,54] (by decide +kernel)
theorem checkT117 (ha:Ray a):PairCheck rootT117 vT117 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT117 141 57 z ≤ dot vT117 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 141 at hb
  change x.j + y.j ≤ 57 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT117a :x.j ≤ 28
    · exact pair fT117al gT117al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT117ah gT117ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fT117b gT117b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT117:Packing rootT117 vT117:=
  ⟨checkT117 (Or.inl rfl),checkT117 (Or.inr (Or.inl rfl)),checkT117 (Or.inr (Or.inr rfl))⟩
def Yen:Pass86.Tag:=⟨rootT117,vT117,by decide,by decide,packT117⟩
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
def vT118:Shape:= ⟨670502023064976384000,4036859746339992422400,74173487166142617600⟩
def rootT118:Shape:= ⟨149,56,17⟩
def tT118al:Shape:= ⟨12177185803092841412,130280529003832085083,191193215661488332800⟩
theorem fT118al:Front rootT118 vT118 tT118al 90 2 28:=
front93 [8,15] (by decide +kernel)
theorem gT118al:Back rootT118 tT118al 113 2 52:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,43,44,45,46,47,48,49,50,51] (by decide +kernel)
def tT118ah:Shape:= ⟨6446967820480750934,160700125506772838400,249690974418862156800⟩
theorem fT118ah:Front rootT118 vT118 tT118ah 90 29 54:=
front93 [41,48] (by decide +kernel)
theorem gT118ah:Back rootT118 tT118ah 148 2 27:=
back93 [5,8,11,14,16,18,20,21,23,24,26] (by decide +kernel)
def tT118bl:Shape:= ⟨12177185803092841412,77894265887378046495,111025471887439709365⟩
theorem fT118bl:Front rootT118 vT118 tT118bl 148 2 28:=
front93 [8,15] (by decide +kernel)
theorem gT118bl:Back rootT118 tT118bl 58 2 54:=
back93 [5,8,10,12,15,19,22,25,28,32,35,38,41,43,45,47,48,50,51] (by decide +kernel)
def tT118bh:Shape:= ⟨6446967820480750934,66498704107193480534,99268166185615180800⟩
theorem fT118bh:Front rootT118 vT118 tT118bh 148 29 54:=
front93 [41,48,50,51] (by decide +kernel)
theorem gT118bh:Back rootT118 tT118bh 58 2 27:=
back93 [5,8,11,14,16,18,20,21,23,24,26] (by decide +kernel)
theorem checkT118 (ha:Ray a):PairCheck rootT118 vT118 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT118 149 56 z ≤ dot vT118 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 149 at hb
  change x.j + y.j ≤ 56 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT118a :x.j ≤ 28
    · exact pair fT118al gT118al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT118ah gT118ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT118b :x.j ≤ 28
    · exact pair fT118bl gT118bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT118bh gT118bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT118:Packing rootT118 vT118:=
  ⟨checkT118 (Or.inl rfl),checkT118 (Or.inr (Or.inl rfl)),checkT118 (Or.inr (Or.inr rfl))⟩
def Yeo:Pass86.Tag:=⟨rootT118,vT118,by decide,by decide,packT118⟩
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
def vT119:Shape:= ⟨803131929706738176000,3825951854240562739200,44262013917385728000⟩
def rootT119:Shape:= ⟨126,61,19⟩
def tT119al:Shape:= ⟨12893472024686557867,124079504009897181867,180098362228758391467⟩
theorem fT119al:Front rootT119 vT119 tT119al 90 2 30:=
front93 [9,16] (by decide +kernel)
theorem gT119al:Back rootT119 tT119al 105 2 54:=
back93 [5,8,10,12,14,15,19,22,25,28,32,35,38,41,43,45,47,48,50,51,53] (by decide +kernel)
def tT119ahl:Shape:= ⟨7163232505033175040,135893116664705433600,211249590092587929600⟩
theorem fT119ahl:Front rootT119 vT119 tT119ahl 90 31 45:=
front93 [38] (by decide +kernel)
theorem gT119ahl:Back rootT119 tT119ahl 125 2 30:=
back93 [5,7,9,11,13,16,20,23,25,27,29] (by decide +kernel)
def tT119ahh:Shape:= ⟨3582031125505044480,135893116664705433600,211249590092587929600⟩
theorem fT119ahh:Front rootT119 vT119 tT119ahh 90 46 59:=
front93 [52,56] (by decide +kernel)
theorem gT119ahh:Back rootT119 tT119ahh 125 2 15:=
back93 [5,8,10,12,14] (by decide +kernel)
def tT119bll:Shape:= ⟨12177185803092841412,74395606915167292236,105763277025504623436⟩
theorem fT119bll:Front rootT119 vT119 tT119bll 125 2 16:=
front93 [] (by decide +kernel)
theorem gT119bll:Back rootT119 tT119bll 35 2 51:=
back93 [5,8,14,26,33,39,45,48,50] (by decide +kernel)
def tT119blh:Shape:= ⟨10028334830112153600,61582204858213346743,87644755305081940115⟩
theorem fT119blh:Front rootT119 vT119 tT119blh 125 17 30:=
front93 [] (by decide +kernel)
theorem gT119blh:Back rootT119 tT119blh 35 2 44:=
back93 [4,7,12,18,23,29,34,37,39,41,42] (by decide +kernel)
def tT119bhl:Shape:= ⟨7163232505033175040,46075100396183685120,65889180773248051200⟩
theorem fT119bhl:Front rootT119 vT119 tT119bhl 125 31 45:=
front93 [] (by decide +kernel)
theorem gT119bhl:Back rootT119 tT119bhl 35 2 30:=
back93 [5,7,9,11,13,16,20,23,25,26,27,29] (by decide +kernel)
def tT119bhh:Shape:= ⟨3582031125505044480,38822212500093849600,60826781859340953600⟩
theorem fT119bhh:Front rootT119 vT119 tT119bhh 125 46 59:=
front93 [52,56] (by decide +kernel)
theorem gT119bhh:Back rootT119 tT119bhh 35 2 15:=
back93 [5,8,10,11,12,14] (by decide +kernel)
theorem checkT119 (ha:Ray a):PairCheck rootT119 vT119 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT119 126 61 z ≤ dot vT119 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 126 at hb
  change x.j + y.j ≤ 61 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT119a :x.j ≤ 30
    · exact pair fT119al gT119al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT119ah :x.j ≤ 45
      · exact pair fT119ahl gT119ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT119ahh gT119ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT119b :x.j ≤ 30
    · by_cases hT119bl :x.j ≤ 16
      · exact pair fT119bll gT119bll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT119blh gT119blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT119bh :x.j ≤ 45
      · exact pair fT119bhl gT119bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT119bhh gT119bhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT119:Packing rootT119 vT119:=
  ⟨checkT119 (Or.inl rfl),checkT119 (Or.inr (Or.inl rfl)),checkT119 (Or.inr (Or.inr rfl))⟩
def Yep:Pass86.Tag:=⟨rootT119,vT119,by decide,by decide,packT119⟩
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
def vT120:Shape:= ⟨722190554768511590400,3268258319046477772800,40705243687992729600⟩
def rootT120:Shape:= ⟨113,58,18⟩
def tT120al:Shape:= ⟨12177185803092841412,115040888824500001130,166896510785106404895⟩
theorem fT120al:Front rootT120 vT120 tT120al 90 2 29:=
front93 [8,15,22] (by decide +kernel)
theorem gT120al:Back rootT120 tT120al 97 2 53:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,44,47,50] (by decide +kernel)
def tT120ah:Shape:= ⟨6446967820480750934,121871763840928204800,189521851125563366400⟩
theorem fT120ah:Front rootT120 vT120 tT120ah 90 30 56:=
front93 [33,36,43,50,53] (by decide +kernel)
theorem gT120ah:Back rootT120 tT120ah 112 2 28:=
back93 [5,8,10,12,14,15,17,19,22,25,26,27] (by decide +kernel)
def tT120bll:Shape:= ⟨10744616949412290560,65854178338431262720,93684315578318653440⟩
theorem fT120bll:Front rootT120 vT120 tT120bll 112 2 15:=
front93 [] (by decide +kernel)
theorem gT120bll:Back rootT120 tT120bll 22 2 47:=
back93 [4,7,13,24,30,36,39,42,44,45] (by decide +kernel)
def tT120blh:Shape:= ⟨10028334830112153600,61582204858213346743,87644755305081940115⟩
theorem fT120blh:Front rootT120 vT120 tT120blh 112 16 29:=
front93 [] (by decide +kernel)
theorem gT120blh:Back rootT120 tT120blh 22 2 42:=
back93 [4,7,12,22,32,37,40,41] (by decide +kernel)
def tT120bh:Shape:= ⟨6446967820480750934,40198552722181188267,57445451334516838400⟩
theorem fT120bh:Front rootT120 vT120 tT120bh 112 30 56:=
front93 [43,50,53] (by decide +kernel)
theorem gT120bh:Back rootT120 tT120bh 22 2 28:=
back93 [5,8,12,15,19,22,25,26,27] (by decide +kernel)
theorem checkT120 (ha:Ray a):PairCheck rootT120 vT120 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT120 113 58 z ≤ dot vT120 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 113 at hb
  change x.j + y.j ≤ 58 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT120a :x.j ≤ 29
    · exact pair fT120al gT120al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT120ah gT120ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT120b :x.j ≤ 29
    · by_cases hT120bl :x.j ≤ 15
      · exact pair fT120bll gT120bll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT120blh gT120blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT120bh gT120bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT120:Packing rootT120 vT120:=
  ⟨checkT120 (Or.inl rfl),checkT120 (Or.inr (Or.inl rfl)),checkT120 (Or.inr (Or.inr rfl))⟩
def Yeq:Pass86.Tag:=⟨rootT120,vT120,by decide,by decide,packT120⟩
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
def vT121:Shape:= ⟨695901692145312460800,4213772343122865868800,101367988987297996800⟩
def rootT121:Shape:= ⟨153,57,17⟩
def tT121al:Shape:= ⟨12177185803092841412,132185484026248595577,194535944733338265600⟩
theorem fT121al:Front rootT121 vT121 tT121al 90 2 28:=
front93 [8,15] (by decide +kernel)
theorem gT121al:Back rootT121 tT121al 115 2 52:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,43,44,45,46,47,48,49,50,51] (by decide +kernel)
def tT121ah:Shape:= ⟨6446967820480750934,165014387914088908800,256376432562562022400⟩
theorem fT121ah:Front rootT121 vT121 tT121ah 90 29 55:=
front93 [35,42,49] (by decide +kernel)
theorem gT121ah:Back rootT121 tT121ah 152 2 28:=
back93 [5,8,10,12,14,15,17,19,22,25,26,27] (by decide +kernel)
def tT121b:Shape:= ⟨12177185803092841412,81704175932211067483,116755834851302960189⟩
theorem fT121b:Front rootT121 vT121 tT121b 152 2 55:=
front93 [8,15,28,35,42,46,49,50,51,52] (by decide +kernel)
theorem gT121b:Back rootT121 tT121b 62 2 55:=
back93 [5,8,10,12,15,19,22,25,28,32,35,37,39,41,42,44,46,47,48,49,50,51,52,54] (by decide +kernel)
theorem checkT121 (ha:Ray a):PairCheck rootT121 vT121 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT121 153 57 z ≤ dot vT121 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 153 at hb
  change x.j + y.j ≤ 57 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT121a :x.j ≤ 28
    · exact pair fT121al gT121al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT121ah gT121ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fT121b gT121b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT121:Packing rootT121 vT121:=
  ⟨checkT121 (Or.inl rfl),checkT121 (Or.inr (Or.inl rfl)),checkT121 (Or.inr (Or.inr rfl))⟩
def Yer:Pass86.Tag:=⟨rootT121,vT121,by decide,by decide,packT121⟩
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
def vT122:Shape:= ⟨775410476692817203200,3847123758192767539200,89512080338536243200⟩
def rootT122:Shape:= ⟨130,60,18⟩
def tT122al:Shape:= ⟨12893472024686557867,125984746004455133867,182963543671774020267⟩
theorem fT122al:Front rootT122 vT122 tT122al 90 2 30:=
front93 [9,16] (by decide +kernel)
theorem gT122al:Back rootT122 tT122al 107 2 54:=
back93 [5,8,10,12,14,15,19,22,25,28,32,35,38,41,43,45,47,48,50,51,53] (by decide +kernel)
def tT122ah:Shape:= ⟨6446967820480750934,140207379072021504000,217935048236287795200⟩
theorem fT122ah:Front rootT122 vT122 tT122ah 90 31 58:=
front93 [37,44,51] (by decide +kernel)
theorem gT122ah:Back rootT122 tT122ah 129 2 29:=
back93 [5,8,10,12,14,15,17,19,22,26] (by decide +kernel)
def tT122b:Shape:= ⟨12893472024686557867,78665341832096494934,111802695877152486400⟩
theorem fT122b:Front rootT122 vT122 tT122b 129 2 58:=
front93 [9,16,30,37,44,48,51,53,55] (by decide +kernel)
theorem gT122b:Back rootT122 tT122b 39 2 58:=
back93 [5,9,16,23,30,37,44,48,51,53,55,57] (by decide +kernel)
theorem checkT122 (ha:Ray a):PairCheck rootT122 vT122 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT122 130 60 z ≤ dot vT122 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 130 at hb
  change x.j + y.j ≤ 60 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT122a :x.j ≤ 30
    · exact pair fT122al gT122al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT122ah gT122ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fT122b gT122b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT122:Packing rootT122 vT122:=
  ⟨checkT122 (Or.inl rfl),checkT122 (Or.inr (Or.inl rfl)),checkT122 (Or.inr (Or.inr rfl))⟩
def Yes:Pass86.Tag:=⟨rootT122,vT122,by decide,by decide,packT122⟩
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
def vT123:Shape:= ⟨596723600080359014400,3504812878569471436800,69826321745662924800⟩
def rootT123:Shape:= ⟨137,53,16⟩
def tT123al:Shape:= ⟨11460900703220025600,120287205501876249600,176150934838163635200⟩
theorem fT123al:Front rootT123 vT123 tT123al 90 2 26:=
front93 [8,14] (by decide +kernel)
theorem gT123al:Back rootT123 tT123al 104 2 50:=
back93 [5,8,11,14,17,20,23,26,29,32,35,38,41,44,47] (by decide +kernel)
def tT123ah:Shape:= ⟨5730710763630451200,147757338284824627200,229634599987762560000⟩
theorem fT123ah:Front rootT123 vT123 tT123ah 90 27 51:=
front93 [33,39,45] (by decide +kernel)
theorem gT123ah:Back rootT123 tT123ah 136 2 26:=
back93 [5,8,11,14,17,20,23] (by decide +kernel)
def tT123bl:Shape:= ⟨11460900703220025600,70125259891088832000,99723819503891059200⟩
theorem fT123bl:Front rootT123 vT123 tT123bl 136 2 26:=
front93 [8,14] (by decide +kernel)
theorem gT123bl:Back rootT123 tT123bl 46 2 51:=
back93 [5,8,14,20,26,30,33,39,42,45,47,48] (by decide +kernel)
def tT123bh:Shape:= ⟨5730710763630451200,53651509428095923200,79211791754515584000⟩
theorem fT123bh:Front rootT123 vT123 tT123bh 136 27 51:=
front93 [39,45,47,48] (by decide +kernel)
theorem gT123bh:Back rootT123 tT123bh 46 2 26:=
back93 [5,8,11,14,17,20,23] (by decide +kernel)
theorem checkT123 (ha:Ray a):PairCheck rootT123 vT123 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT123 137 53 z ≤ dot vT123 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 137 at hb
  change x.j + y.j ≤ 53 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT123a :x.j ≤ 26
    · exact pair fT123al gT123al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT123ah gT123ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT123b :x.j ≤ 26
    · exact pair fT123bl gT123bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT123bh gT123bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT123:Packing rootT123 vT123:=
  ⟨checkT123 (Or.inl rfl),checkT123 (Or.inr (Or.inl rfl)),checkT123 (Or.inr (Or.inr rfl))⟩
def Yet:Pass86.Tag:=⟨rootT123,vT123,by decide,by decide,packT123⟩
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
def vT124:Shape:= ⟨670502023064976384000,3382248111482787379200,63898368899554252800⟩
def rootT124:Shape:= ⟨123,56,17⟩
def tT124al:Shape:= ⟨12177185803092841412,117898321358124766871,171194283008003843012⟩
theorem fT124al:Front rootT124 vT124 tT124al 90 2 28:=
front93 [8,15] (by decide +kernel)
theorem gT124al:Back rootT124 tT124al 100 2 52:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,43,44,45,46,47,48,49,50,51] (by decide +kernel)
def tT124ah:Shape:= ⟨6446967820480750934,132657419859218380800,206235496484813030400⟩
theorem fT124ah:Front rootT124 vT124 tT124ah 90 29 54:=
front93 [35,41,48] (by decide +kernel)
theorem gT124ah:Back rootT124 tT124ah 122 2 27:=
back93 [5,8,11,14,16,18,20,21,23,24,26] (by decide +kernel)
def tT124bl:Shape:= ⟨12177185803092841412,74395606915167292236,105763277025504623436⟩
theorem fT124bl:Front rootT124 vT124 tT124bl 122 2 28:=
front93 [8,15] (by decide +kernel)
theorem gT124bl:Back rootT124 tT124bl 32 2 54:=
back93 [5,8,15,28,35,41,45,48,50,51] (by decide +kernel)
def tT124bh:Shape:= ⟨6446967820480750934,41793979021198677334,59850788198632584534⟩
theorem fT124bh:Front rootT124 vT124 tT124bh 122 29 54:=
front93 [41,48] (by decide +kernel)
theorem gT124bh:Back rootT124 tT124bh 32 2 27:=
back93 [5,8,11,14,16,18,20,21,23,24,26] (by decide +kernel)
theorem checkT124 (ha:Ray a):PairCheck rootT124 vT124 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT124 123 56 z ≤ dot vT124 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 123 at hb
  change x.j + y.j ≤ 56 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT124a :x.j ≤ 28
    · exact pair fT124al gT124al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT124ah gT124ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT124b :x.j ≤ 28
    · exact pair fT124bl gT124bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT124bh gT124bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT124:Packing rootT124 vT124:=
  ⟨checkT124 (Or.inl rfl),checkT124 (Or.inr (Or.inl rfl)),checkT124 (Or.inr (Or.inr rfl))⟩
def Yeu:Pass86.Tag:=⟨rootT124,vT124,by decide,by decide,packT124⟩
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
def vT125:Shape:= ⟨670502023064976384000,3936150264054268569600,72592699740513638400⟩
def rootT125:Shape:= ⟨145,56,17⟩
def tT125al:Shape:= ⟨12177185803092841412,128375573981415574589,187850486589638400000⟩
theorem fT125al:Front rootT125 vT125 tT125al 90 2 28:=
front93 [8,15] (by decide +kernel)
theorem gT125al:Back rootT125 tT125al 111 2 52:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,43,44,45,46,47,48,49,50,51] (by decide +kernel)
def tT125ah:Shape:= ⟨6446967820480750934,156385863099456768000,243005516275162291200⟩
theorem fT125ah:Front rootT125 vT125 tT125ah 90 29 54:=
front93 [41,48] (by decide +kernel)
theorem gT125ah:Back rootT125 tT125ah 144 2 27:=
back93 [5,8,11,14,16,18,20,21,23,24,26] (by decide +kernel)
def tT125bl:Shape:= ⟨12177185803092841412,74395606915167292236,105763277025504623436⟩
theorem fT125bl:Front rootT125 vT125 tT125bl 144 2 28:=
front93 [8,15] (by decide +kernel)
theorem gT125bl:Back rootT125 tT125bl 54 2 54:=
back93 [5,8,10,12,15,19,22,25,28,32,35,38,41,43,45,47,48,50,51] (by decide +kernel)
def tT125bh:Shape:= ⟨6446967820480750934,62697977170886587734,92582708041915315200⟩
theorem fT125bh:Front rootT125 vT125 tT125bh 144 29 54:=
front93 [41,48,50,51] (by decide +kernel)
theorem gT125bh:Back rootT125 tT125bh 54 2 27:=
back93 [5,8,11,14,16,18,20,21,23,24,26] (by decide +kernel)
theorem checkT125 (ha:Ray a):PairCheck rootT125 vT125 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT125 145 56 z ≤ dot vT125 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 145 at hb
  change x.j + y.j ≤ 56 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT125a :x.j ≤ 28
    · exact pair fT125al gT125al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT125ah gT125ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT125b :x.j ≤ 28
    · exact pair fT125bl gT125bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT125bh gT125bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT125:Packing rootT125 vT125:=
  ⟨checkT125 (Or.inl rfl),checkT125 (Or.inr (Or.inl rfl)),checkT125 (Or.inr (Or.inr rfl))⟩
def Yev:Pass86.Tag:=⟨rootT125,vT125,by decide,by decide,packT125⟩
end
end Koala6979.Solve12.Packs
