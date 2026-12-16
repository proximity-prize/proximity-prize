import ProximityPrize.SubmissionLower.Tray93_32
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
def vT360:Shape:= ⟨722190554768511590400,3189762227213450035200,39816051130644480000⟩
def rootT360:Shape:= ⟨110,58,18⟩
def tT360al:Shape:= ⟨12177185803092841412,113135933802083490636,164031329303174779483⟩
theorem fT360al:Front rootT360 vT360 tT360al 90 2 29:=
front93 [8,15,22] (by decide +kernel)
theorem gT360al:Back rootT360 tT360al 95 2 53:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,44,47,50] (by decide +kernel)
def tT360ah:Shape:= ⟨6446967820480750934,118636067035441152000,184507757517788467200⟩
theorem fT360ah:Front rootT360 vT360 tT360ah 90 30 56:=
front93 [33,36,43,50,53] (by decide +kernel)
theorem gT360ah:Back rootT360 tT360ah 109 2 28:=
back93 [5,8,10,12,14,15,17,19,22,25,26,27] (by decide +kernel)
def tT360bll:Shape:= ⟨10744616949412290560,65854178338431262720,93684315578318653440⟩
theorem fT360bll:Front rootT360 vT360 tT360bll 109 2 15:=
front93 [] (by decide +kernel)
theorem gT360bll:Back rootT360 tT360bll 19 2 46:=
back93 [7,13,24,35,41,44] (by decide +kernel)
def tT360blh:Shape:= ⟨10028334830112153600,61582204858213346743,87644755305081940115⟩
theorem fT360blh:Front rootT360 vT360 tT360blh 109 16 29:=
front93 [] (by decide +kernel)
theorem gT360blh:Back rootT360 tT360blh 19 2 42:=
back93 [7,12,22,32,37,40,41] (by decide +kernel)
def tT360bh:Shape:= ⟨6446967820480750934,40198552722181188267,57445451334516838400⟩
theorem fT360bh:Front rootT360 vT360 tT360bh 109 30 56:=
front93 [43,50,53] (by decide +kernel)
theorem gT360bh:Back rootT360 tT360bh 19 2 28:=
back93 [5,8,15,19,22,25,26,27] (by decide +kernel)
theorem checkT360 (ha:Ray a):PairCheck rootT360 vT360 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT360 110 58 z ≤ dot vT360 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 110 at hb
  change x.j + y.j ≤ 58 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT360a :x.j ≤ 29
    · exact pair fT360al gT360al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT360ah gT360ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT360b :x.j ≤ 29
    · by_cases hT360bl :x.j ≤ 15
      · exact pair fT360bll gT360bll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT360blh gT360blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT360bh gT360bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT360:Packing rootT360 vT360:=
  ⟨checkT360 (Or.inl rfl),checkT360 (Or.inr (Or.inl rfl)),checkT360 (Or.inr (Or.inr rfl))⟩
def Ynw:Pass86.Tag:=⟨rootT360,vT360,by decide,by decide,packT360⟩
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
def vT361:Shape:= ⟨722190554768511590400,2875777859881339084800,36259280901251481600⟩
def rootT361:Shape:= ⟨98,58,18⟩
def tT361al:Shape:= ⟨12177185803092841412,107421068734833959153,155435784857379903248⟩
theorem fT361al:Front rootT361 vT361 tT361al 90 2 29:=
front93 [5,8,12,15,19,22] (by decide +kernel)
theorem gT361al:Back rootT361 tT361al 89 2 53:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,44,47,50] (by decide +kernel)
def tT361ah:Shape:= ⟨6446967820480750934,105693279813492940800,164451383086688870400⟩
theorem fT361ah:Front rootT361 vT361 tT361ah 90 30 56:=
front93 [31,33,36,40,43,47,50,53] (by decide +kernel)
theorem gT361ah:Back rootT361 tT361ah 97 2 28:=
back93 [5,8,10,12,14,15,17,19,22,23,24,25,26,27] (by decide +kernel)
def tT361b:Shape:= ⟨5014464603497472000,31621307132825746286,45364227141909262629⟩
theorem fT361b:Front rootT361 vT361 tT361b 97 2 56:=
front93 [29,43,50,53] (by decide +kernel)
theorem gT361b:Back rootT361 tT361b 7 2 21:=
back93 [4,6,11,16,19,20] (by decide +kernel)
theorem checkT361 (ha:Ray a):PairCheck rootT361 vT361 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT361 98 58 z ≤ dot vT361 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 98 at hb
  change x.j + y.j ≤ 58 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT361a :x.j ≤ 29
    · exact pair fT361al gT361al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT361ah gT361ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fT361b gT361b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT361:Packing rootT361 vT361:=
  ⟨checkT361 (Or.inl rfl),checkT361 (Or.inr (Or.inl rfl)),checkT361 (Or.inr (Or.inr rfl))⟩
def Ynx:Pass86.Tag:=⟨rootT361,vT361,by decide,by decide,packT361⟩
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
def vT362:Shape:= ⟨722190554768511590400,2823447131992653926400,35666485863019315200⟩
def rootT362:Shape:= ⟨96,58,18⟩
def tT362al:Shape:= ⟨12177185803092841412,106468591223625703906,154003194116414090542⟩
theorem fT362al:Front rootT362 vT362 tT362al 90 2 29:=
front93 [5,8,12,15,19,22,26] (by decide +kernel)
theorem gT362al:Back rootT362 tT362al 88 2 53:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,44,47,50] (by decide +kernel)
def tT362ah:Shape:= ⟨6446967820480750934,103536148609834905600,161108654014838937600⟩
theorem fT362ah:Front rootT362 vT362 tT362ah 90 30 56:=
front93 [31,33,36,38,40,43,47,50,53] (by decide +kernel)
theorem gT362ah:Back rootT362 tT362ah 95 2 28:=
back93 [5,8,10,12,14,15,17,19,20,21,22,23,24,25,26,27] (by decide +kernel)
def tT362b:Shape:= ⟨3582031125505044480,23006005967562178560,33280598782291230720⟩
theorem fT362b:Front rootT362 vT362 tT362b 95 2 56:=
front93 [29,43,50] (by decide +kernel)
theorem gT362b:Back rootT362 tT362b 5 2 15:=
back93 [5,8,10,12,14] (by decide +kernel)
theorem checkT362 (ha:Ray a):PairCheck rootT362 vT362 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT362 96 58 z ≤ dot vT362 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 96 at hb
  change x.j + y.j ≤ 58 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT362a :x.j ≤ 29
    · exact pair fT362al gT362al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT362ah gT362ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fT362b gT362b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT362:Packing rootT362 vT362:=
  ⟨checkT362 (Or.inl rfl),checkT362 (Or.inr (Or.inl rfl)),checkT362 (Or.inr (Or.inr rfl))⟩
def Yny:Pass86.Tag:=⟨rootT362,vT362,by decide,by decide,packT362⟩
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
def vT363:Shape:= ⟨748578217221759283200,3061961133931766476800,55599234915002112000⟩
def rootT363:Shape:= ⟨103,59,18⟩
def tT363al:Shape:= ⟨12177185803092841412,110278501268458724895,159733557080277341365⟩
theorem fT363al:Front rootT363 vT363 tT363al 90 2 29:=
front93 [8,12,15,22] (by decide +kernel)
theorem gT363al:Back rootT363 tT363al 92 2 53:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,44,47,50] (by decide +kernel)
def tT363ah:Shape:= ⟨6446967820480750934,111086107822638028800,172808205766313702400⟩
theorem fT363ah:Front rootT363 vT363 tT363ah 90 30 57:=
front93 [33,36,40,43,47,50] (by decide +kernel)
theorem gT363ah:Back rootT363 tT363ah 102 2 29:=
back93 [5,8,10,12,14,15,17,19,22,23,24,26] (by decide +kernel)
def tT363b:Shape:= ⟨8595777129542272000,53034690187536128000,75565409367951283200⟩
theorem fT363b:Front rootT363 vT363 tT363b 102 2 57:=
front93 [29,43,50,52,54] (by decide +kernel)
theorem gT363b:Back rootT363 tT363b 12 2 36:=
back93 [6,10,19,24,28,32,34,35] (by decide +kernel)
theorem checkT363 (ha:Ray a):PairCheck rootT363 vT363 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT363 103 59 z ≤ dot vT363 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 103 at hb
  change x.j + y.j ≤ 59 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT363a :x.j ≤ 29
    · exact pair fT363al gT363al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT363ah gT363ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fT363b gT363b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT363:Packing rootT363 vT363:=
  ⟨checkT363 (Or.inl rfl),checkT363 (Or.inr (Or.inl rfl)),checkT363 (Or.inr (Or.inr rfl))⟩
def Ynz:Pass86.Tag:=⟨rootT363,vT363,by decide,by decide,packT363⟩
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
def vT364:Shape:= ⟨722190554768511590400,3058935407491737139200,38334063535064064000⟩
def rootT364:Shape:= ⟨105,58,18⟩
def tT364al:Shape:= ⟨12177185803092841412,111230978779666980142,161166147821243154071⟩
theorem fT364al:Front rootT364 vT364 tT364al 90 2 29:=
front93 [8,15,22] (by decide +kernel)
theorem gT364al:Back rootT364 tT364al 93 2 53:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,44,47,50] (by decide +kernel)
def tT364ah:Shape:= ⟨6446967820480750934,113243239026296064000,176150934838163635200⟩
theorem fT364ah:Front rootT364 vT364 tT364ah 90 30 56:=
front93 [33,36,40,43,50,53] (by decide +kernel)
theorem gT364ah:Back rootT364 tT364ah 104 2 28:=
back93 [5,8,10,12,14,15,17,19,22,23,24,25,26,27] (by decide +kernel)
def tT364bl:Shape:= ⟨10028334830112153600,61582204858213346743,87644755305081940115⟩
theorem fT364bl:Front rootT364 vT364 tT364bl 104 2 29:=
front93 [15] (by decide +kernel)
theorem gT364bl:Back rootT364 tT364bl 14 2 42:=
back93 [7,12,22,32,37,40,41] (by decide +kernel)
def tT364bh:Shape:= ⟨6446967820480750934,40198552722181188267,57445451334516838400⟩
theorem fT364bh:Front rootT364 vT364 tT364bh 104 30 56:=
front93 [43,50,53] (by decide +kernel)
theorem gT364bh:Back rootT364 tT364bh 14 2 28:=
back93 [5,8,15,19,22,25,26,27] (by decide +kernel)
theorem checkT364 (ha:Ray a):PairCheck rootT364 vT364 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT364 105 58 z ≤ dot vT364 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 105 at hb
  change x.j + y.j ≤ 58 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT364a :x.j ≤ 29
    · exact pair fT364al gT364al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT364ah gT364ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT364b :x.j ≤ 29
    · exact pair fT364bl gT364bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT364bh gT364bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT364:Packing rootT364 vT364:=
  ⟨checkT364 (Or.inl rfl),checkT364 (Or.inr (Or.inl rfl)),checkT364 (Or.inr (Or.inr rfl))⟩
def Yoa:Pass86.Tag:=⟨rootT364,vT364,by decide,by decide,packT364⟩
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
def vT365:Shape:= ⟨748578217221759283200,2928911329121002444800,53623250632965888000⟩
def rootT365:Shape:= ⟨98,59,18⟩
def tT365al:Shape:= ⟨12177185803092841412,107421068734833959153,155435784857379903248⟩
theorem fT365al:Front rootT365 vT365 tT365al 90 2 29:=
front93 [5,8,12,15,19,22] (by decide +kernel)
theorem gT365al:Back rootT365 tT365al 89 2 53:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,44,47,50] (by decide +kernel)
def tT365ah:Shape:= ⟨6446967820480750934,105693279813492940800,164451383086688870400⟩
theorem fT365ah:Front rootT365 vT365 tT365ah 90 30 57:=
front93 [31,33,36,40,43,47,50,52,54] (by decide +kernel)
theorem gT365ah:Back rootT365 tT365ah 97 2 29:=
back93 [5,8,10,12,14,15,17,19,22,23,24,26] (by decide +kernel)
def tT365b:Shape:= ⟨5014464603497472000,31621307132825746286,45364227141909262629⟩
theorem fT365b:Front rootT365 vT365 tT365b 97 2 57:=
front93 [29,43,50] (by decide +kernel)
theorem gT365b:Back rootT365 tT365b 7 2 21:=
back93 [4,6,11,16,19,20] (by decide +kernel)
theorem checkT365 (ha:Ray a):PairCheck rootT365 vT365 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT365 98 59 z ≤ dot vT365 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 98 at hb
  change x.j + y.j ≤ 59 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT365a :x.j ≤ 29
    · exact pair fT365al gT365al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT365ah gT365ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fT365b gT365b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT365:Packing rootT365 vT365:=
  ⟨checkT365 (Or.inl rfl),checkT365 (Or.inr (Or.inl rfl)),checkT365 (Or.inr (Or.inr rfl))⟩
def Yob:Pass86.Tag:=⟨rootT365,vT365,by decide,by decide,packT365⟩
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
def vT366:Shape:= ⟨670502023064976384000,3759908670054251827200,69826321745662924800⟩
def rootT366:Shape:= ⟨138,56,17⟩
def tT366al:Shape:= ⟨12177185803092841412,125518141447790808848,182836392981863500800⟩
theorem fT366al:Front rootT366 vT366 tT366al 90 2 28:=
front93 [8,15] (by decide +kernel)
theorem gT366al:Back rootT366 tT366al 108 2 52:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,43,44,45,46,47,48,49,50,51] (by decide +kernel)
def tT366ah:Shape:= ⟨6446967820480750934,148835903886653644800,231305964523687526400⟩
theorem fT366ah:Front rootT366 vT366 tT366ah 90 29 54:=
front93 [35,41,48] (by decide +kernel)
theorem gT366ah:Back rootT366 tT366ah 137 2 27:=
back93 [5,8,11,14,16,18,20,21,23,24,26] (by decide +kernel)
def tT366bl:Shape:= ⟨12177185803092841412,74395606915167292236,105763277025504623436⟩
theorem fT366bl:Front rootT366 vT366 tT366bl 137 2 28:=
front93 [8,15] (by decide +kernel)
theorem gT366bl:Back rootT366 tT366bl 47 2 54:=
back93 [5,8,12,15,22,28,35,41,45,48,50,51] (by decide +kernel)
def tT366bh:Shape:= ⟨6446967820480750934,56046705032349525334,81339653983039368534⟩
theorem fT366bh:Front rootT366 vT366 tT366bh 137 29 54:=
front93 [41,48,50,51] (by decide +kernel)
theorem gT366bh:Back rootT366 tT366bh 47 2 27:=
back93 [5,8,11,14,16,18,20,21,23,24,26] (by decide +kernel)
theorem checkT366 (ha:Ray a):PairCheck rootT366 vT366 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT366 138 56 z ≤ dot vT366 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 138 at hb
  change x.j + y.j ≤ 56 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT366a :x.j ≤ 28
    · exact pair fT366al gT366al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT366ah gT366ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT366b :x.j ≤ 28
    · exact pair fT366bl gT366bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT366bh gT366bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT366:Packing rootT366 vT366:=
  ⟨checkT366 (Or.inl rfl),checkT366 (Or.inr (Or.inl rfl)),checkT366 (Or.inr (Or.inr rfl))⟩
def Yoc:Pass86.Tag:=⟨rootT366,vT366,by decide,by decide,packT366⟩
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
def vT367:Shape:= ⟨748578217221759283200,2875691407196696832000,52832856920151398400⟩
def rootT367:Shape:= ⟨96,59,18⟩
def tT367al:Shape:= ⟨12177185803092841412,106468591223625703906,154003194116414090542⟩
theorem fT367al:Front rootT367 vT367 tT367al 90 2 29:=
front93 [5,8,12,15,19,22] (by decide +kernel)
theorem gT367al:Back rootT367 tT367al 88 2 53:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,44,47,50] (by decide +kernel)
def tT367ah:Shape:= ⟨6446967820480750934,103536148609834905600,161108654014838937600⟩
theorem fT367ah:Front rootT367 vT367 tT367ah 90 30 57:=
front93 [31,33,36,40,43,47,50,52,53,54] (by decide +kernel)
theorem gT367ah:Back rootT367 tT367ah 95 2 29:=
back93 [5,8,10,12,14,15,17,19,20,21,22,23,24,26] (by decide +kernel)
def tT367b:Shape:= ⟨3582031125505044480,23006005967562178560,33280598782291230720⟩
theorem fT367b:Front rootT367 vT367 tT367b 95 2 57:=
front93 [29,43,50] (by decide +kernel)
theorem gT367b:Back rootT367 tT367b 5 2 15:=
back93 [5,8,10,12,14] (by decide +kernel)
theorem checkT367 (ha:Ray a):PairCheck rootT367 vT367 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT367 96 59 z ≤ dot vT367 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 96 at hb
  change x.j + y.j ≤ 59 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT367a :x.j ≤ 29
    · exact pair fT367al gT367al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT367ah gT367ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fT367b gT367b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT367:Packing rootT367 vT367:=
  ⟨checkT367 (Or.inl rfl),checkT367 (Or.inr (Or.inl rfl)),checkT367 (Or.inr (Or.inr rfl))⟩
def Yod:Pass86.Tag:=⟨rootT367,vT367,by decide,by decide,packT367⟩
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
def vT368:Shape:= ⟨748578217221759283200,3274840821628988928000,58760809766260070400⟩
def rootT368:Shape:= ⟨111,59,18⟩
def tT368al:Shape:= ⟨12177185803092841412,114088411313291745883,165463920044140592189⟩
theorem fT368al:Front rootT368 vT368 tT368al 90 2 29:=
front93 [8,15,22] (by decide +kernel)
theorem gT368al:Back rootT368 tT368al 96 2 53:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,44,47,50] (by decide +kernel)
def tT368ah:Shape:= ⟨6446967820480750934,119714632637270169600,186179122053713433600⟩
theorem fT368ah:Front rootT368 vT368 tT368ah 90 30 57:=
front93 [33,36,43,50] (by decide +kernel)
theorem gT368ah:Back rootT368 tT368ah 110 2 29:=
back93 [5,8,10,12,14,15,17,19,22,26] (by decide +kernel)
def tT368bl:Shape:= ⟨12893472024686557867,78665341832096494934,111802695877152486400⟩
theorem fT368bl:Front rootT368 vT368 tT368bl 110 2 29:=
front93 [8,15] (by decide +kernel)
theorem gT368bl:Back rootT368 tT368bl 20 2 57:=
back93 [8,15,29,36,43,50,52,53,54] (by decide +kernel)
def tT368bh:Shape:= ⟨6446967820480750934,40198552722181188267,57445451334516838400⟩
theorem fT368bh:Front rootT368 vT368 tT368bh 110 30 57:=
front93 [43,50] (by decide +kernel)
theorem gT368bh:Back rootT368 tT368bh 20 2 29:=
back93 [5,8,12,15,19,22,26] (by decide +kernel)
theorem checkT368 (ha:Ray a):PairCheck rootT368 vT368 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT368 111 59 z ≤ dot vT368 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 111 at hb
  change x.j + y.j ≤ 59 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT368a :x.j ≤ 29
    · exact pair fT368al gT368al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT368ah gT368ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT368b :x.j ≤ 29
    · exact pair fT368bl gT368bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT368bh gT368bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT368:Packing rootT368 vT368:=
  ⟨checkT368 (Or.inl rfl),checkT368 (Or.inr (Or.inl rfl)),checkT368 (Or.inr (Or.inr rfl))⟩
def Yoe:Pass86.Tag:=⟨rootT368,vT368,by decide,by decide,packT368⟩
end
end Koala6979.Solve12.Packs
