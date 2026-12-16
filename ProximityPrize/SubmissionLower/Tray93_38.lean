import ProximityPrize.SubmissionLower.Tray93_30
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
def vT342:Shape:= ⟨748578217221759283200,3115181055856072089600,56389628627816601600⟩
def rootT342:Shape:= ⟨105,59,18⟩
def tT342al:Shape:= ⟨12177185803092841412,111230978779666980142,161166147821243154071⟩
theorem fT342al:Front rootT342 vT342 tT342al 90 2 29:=
front93 [8,15,22] (by decide +kernel)
theorem gT342al:Back rootT342 tT342al 93 2 53:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,44,47,50] (by decide +kernel)
def tT342ah:Shape:= ⟨6446967820480750934,113243239026296064000,176150934838163635200⟩
theorem fT342ah:Front rootT342 vT342 tT342ah 90 30 57:=
front93 [33,36,40,43,50] (by decide +kernel)
theorem gT342ah:Back rootT342 tT342ah 104 2 29:=
back93 [5,8,10,12,14,15,17,19,22,23,24,26] (by decide +kernel)
def tT342b:Shape:= ⟨10028334830112153600,61582204858213346743,87644755305081940115⟩
theorem fT342b:Front rootT342 vT342 tT342b 104 2 57:=
front93 [29,43,50,52,53,54] (by decide +kernel)
theorem gT342b:Back rootT342 tT342b 14 2 42:=
back93 [7,12,22,32,37,40,41] (by decide +kernel)
theorem checkT342 (ha:Ray a):PairCheck rootT342 vT342 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT342 105 59 z ≤ dot vT342 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 105 at hb
  change x.j + y.j ≤ 59 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT342a :x.j ≤ 29
    · exact pair fT342al gT342al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT342ah gT342ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fT342b gT342b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT342:Packing rootT342 vT342:=
  ⟨checkT342 (Or.inl rfl),checkT342 (Or.inr (Or.inl rfl)),checkT342 (Or.inr (Or.inr rfl))⟩
def Yne:Pass86.Tag:=⟨rootT342,vT342,by decide,by decide,packT342⟩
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
def vT343:Shape:= ⟨775410476692817203200,3360141714553432934400,80620148851964928000⟩
def rootT343:Shape:= ⟨112,60,18⟩
def tT343al:Shape:= ⟨12893472024686557867,117411157028944349867,170070227178203690667⟩
theorem fT343al:Front rootT343 vT343 tT343al 90 2 30:=
front93 [5,9,16,23] (by decide +kernel)
theorem gT343al:Back rootT343 tT343al 98 2 54:=
back93 [5,8,10,12,14,15,19,22,25,28,32,35,38,41,43,45,47,48,50,51,53] (by decide +kernel)
def tT343ah:Shape:= ⟨6446967820480750934,120793198239099187200,187850486589638400000⟩
theorem fT343ah:Front rootT343 vT343 tT343ah 90 31 58:=
front93 [37,44,51] (by decide +kernel)
theorem gT343ah:Back rootT343 tT343ah 111 2 29:=
back93 [5,8,10,12,14,15,17,19,22,26] (by decide +kernel)
def tT343b:Shape:= ⟨12893472024686557867,78665341832096494934,111802695877152486400⟩
theorem fT343b:Front rootT343 vT343 tT343b 111 2 58:=
front93 [9,16,30,37,44,48,51,53,55] (by decide +kernel)
theorem gT343b:Back rootT343 tT343b 21 2 58:=
back93 [5,9,16,23,30,37,44,48,51,53,55,57] (by decide +kernel)
theorem checkT343 (ha:Ray a):PairCheck rootT343 vT343 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT343 112 60 z ≤ dot vT343 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 112 at hb
  change x.j + y.j ≤ 60 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT343a :x.j ≤ 30
    · exact pair fT343al gT343al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT343ah gT343ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fT343b gT343b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT343:Packing rootT343 vT343:=
  ⟨checkT343 (Or.inl rfl),checkT343 (Or.inr (Or.inl rfl)),checkT343 (Or.inr (Or.inr rfl))⟩
def Ynf:Pass86.Tag:=⟨rootT343,vT343,by decide,by decide,packT343⟩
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
def vT344:Shape:= ⟨748578217221759283200,3221620899704683315200,57970416053445580800⟩
def rootT344:Shape:= ⟨109,59,18⟩
def tT344al:Shape:= ⟨12177185803092841412,113135933802083490636,164031329303174779483⟩
theorem fT344al:Front rootT344 vT344 tT344al 90 2 29:=
front93 [8,15,22] (by decide +kernel)
theorem gT344al:Back rootT344 tT344al 95 2 53:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,44,47,50] (by decide +kernel)
def tT344ah:Shape:= ⟨6446967820480750934,117557501433612134400,182836392981863500800⟩
theorem fT344ah:Front rootT344 vT344 tT344ah 90 30 57:=
front93 [33,36,43,50] (by decide +kernel)
theorem gT344ah:Back rootT344 tT344ah 108 2 29:=
back93 [5,8,10,12,14,15,17,19,22,26] (by decide +kernel)
def tT344bl:Shape:= ⟨12893472024686557867,78665341832096494934,111802695877152486400⟩
theorem fT344bl:Front rootT344 vT344 tT344bl 108 2 29:=
front93 [8,15] (by decide +kernel)
theorem gT344bl:Back rootT344 tT344bl 18 2 54:=
back93 [8,15,28,41,45,48,51,53] (by decide +kernel)
def tT344bh:Shape:= ⟨6446967820480750934,40198552722181188267,57445451334516838400⟩
theorem fT344bh:Front rootT344 vT344 tT344bh 108 30 57:=
front93 [43,50] (by decide +kernel)
theorem gT344bh:Back rootT344 tT344bh 18 2 29:=
back93 [5,8,15,19,22,26] (by decide +kernel)
theorem checkT344 (ha:Ray a):PairCheck rootT344 vT344 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT344 109 59 z ≤ dot vT344 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 109 at hb
  change x.j + y.j ≤ 59 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT344a :x.j ≤ 29
    · exact pair fT344al gT344al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT344ah gT344ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT344b :x.j ≤ 29
    · exact pair fT344bl gT344bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT344bh gT344bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT344:Packing rootT344 vT344:=
  ⟨checkT344 (Or.inl rfl),checkT344 (Or.inr (Or.inl rfl)),checkT344 (Or.inr (Or.inr rfl))⟩
def Yng:Pass86.Tag:=⟨rootT344,vT344,by decide,by decide,packT344⟩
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
def vT345:Shape:= ⟨775410476692817203200,3495414504453248102400,83090129820456960000⟩
def rootT345:Shape:= ⟨117,60,18⟩
def tT345al:Shape:= ⟨12893472024686557867,119316399023502301867,172935408621219319467⟩
theorem fT345al:Front rootT345 vT345 tT345al 90 2 30:=
front93 [9,16,23] (by decide +kernel)
theorem gT345al:Back rootT345 tT345al 100 2 54:=
back93 [5,8,10,12,14,15,19,22,25,28,32,35,38,41,43,45,47,48,50,51,53] (by decide +kernel)
def tT345ah:Shape:= ⟨6446967820480750934,126186026248244275200,196207309269263232000⟩
theorem fT345ah:Front rootT345 vT345 tT345ah 90 31 58:=
front93 [37,44,51] (by decide +kernel)
theorem gT345ah:Back rootT345 tT345ah 116 2 29:=
back93 [5,8,10,12,14,15,17,19,22,26] (by decide +kernel)
def tT345b:Shape:= ⟨12893472024686557867,78665341832096494934,111802695877152486400⟩
theorem fT345b:Front rootT345 vT345 tT345b 116 2 58:=
front93 [9,16,30,37,44,48,51,53,55] (by decide +kernel)
theorem gT345b:Back rootT345 tT345b 26 2 58:=
back93 [5,9,16,23,30,37,44,48,51,53,55,57] (by decide +kernel)
theorem checkT345 (ha:Ray a):PairCheck rootT345 vT345 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT345 117 60 z ≤ dot vT345 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 117 at hb
  change x.j + y.j ≤ 60 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT345a :x.j ≤ 30
    · exact pair fT345al gT345al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT345ah gT345ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fT345b gT345b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT345:Packing rootT345 vT345:=
  ⟨checkT345 (Or.inl rfl),checkT345 (Or.inr (Or.inl rfl)),checkT345 (Or.inr (Or.inr rfl))⟩
def Ynh:Pass86.Tag:=⟨rootT345,vT345,by decide,by decide,packT345⟩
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
def vT346:Shape:= ⟨748578217221759283200,3195010938742530508800,57575219197038336000⟩
def rootT346:Shape:= ⟨108,59,18⟩
def tT346al:Shape:= ⟨12177185803092841412,112183456290875235389,162598738562208966777⟩
theorem fT346al:Front rootT346 vT346 tT346al 90 2 29:=
front93 [8,15,22] (by decide +kernel)
theorem gT346al:Back rootT346 tT346al 94 2 53:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,44,47,50] (by decide +kernel)
def tT346ah:Shape:= ⟨6446967820480750934,116478935831783116800,181165028445938534400⟩
theorem fT346ah:Front rootT346 vT346 tT346ah 90 30 57:=
front93 [33,36,43,50] (by decide +kernel)
theorem gT346ah:Back rootT346 tT346ah 107 2 29:=
back93 [5,8,10,12,14,15,17,19,22,26] (by decide +kernel)
def tT346bl:Shape:= ⟨12177185803092841412,74395606915167292236,105763277025504623436⟩
theorem fT346bl:Front rootT346 vT346 tT346bl 107 2 29:=
front93 [15] (by decide +kernel)
theorem gT346bl:Back rootT346 tT346bl 17 2 51:=
back93 [8,14,26,33,39,45,48,50] (by decide +kernel)
def tT346bh:Shape:= ⟨6446967820480750934,40198552722181188267,57445451334516838400⟩
theorem fT346bh:Front rootT346 vT346 tT346bh 107 30 57:=
front93 [43,50] (by decide +kernel)
theorem gT346bh:Back rootT346 tT346bh 17 2 29:=
back93 [5,8,15,19,22,26] (by decide +kernel)
theorem checkT346 (ha:Ray a):PairCheck rootT346 vT346 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT346 108 59 z ≤ dot vT346 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 108 at hb
  change x.j + y.j ≤ 59 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT346a :x.j ≤ 29
    · exact pair fT346al gT346al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT346ah gT346ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT346b :x.j ≤ 29
    · exact pair fT346bl gT346bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT346bh gT346bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT346:Packing rootT346 vT346:=
  ⟨checkT346 (Or.inl rfl),checkT346 (Or.inr (Or.inl rfl)),checkT346 (Or.inr (Or.inr rfl))⟩
def Yni:Pass86.Tag:=⟨rootT346,vT346,by decide,by decide,packT346⟩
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
def vT347:Shape:= ⟨830952182550707712000,4088548194644395929600,67059943750812211200⟩
def rootT347:Shape:= ⟨133,62,19⟩
def tT347al:Shape:= ⟨12893472024686557867,128842608996292061867,187261315836297463467⟩
theorem fT347al:Front rootT347 vT347 tT347al 90 2 31:=
front93 [9,16] (by decide +kernel)
theorem gT347al:Back rootT347 tT347al 110 2 54:=
back93 [5,8,10,12,14,15,19,22,25,28,32,35,38,41,43,45,47,48,50,51,53] (by decide +kernel)
def tT347ah:Shape:= ⟨7163232505033175040,143443075877508556800,222949141844062694400⟩
theorem fT347ah:Front rootT347 vT347 tT347ah 90 32 60:=
front93 [39,46,53,55,57] (by decide +kernel)
theorem gT347ah:Back rootT347 tT347ah 132 2 30:=
back93 [5,7,9,11,13,16,20,23,25,27,29] (by decide +kernel)
def tT347bl:Shape:= ⟨13609759190887348548,82934561290373691285,117842082164618706190⟩
theorem fT347bl:Front rootT347 vT347 tT347bl 132 2 31:=
front93 [5,9,16] (by decide +kernel)
theorem gT347bl:Back rootT347 tT347bl 42 2 60:=
back93 [5,9,16,24,31,39,46,53,55,56,57] (by decide +kernel)
def tT347bh:Shape:= ⟨7163232505033175040,52729787503203901440,75917317676204190720⟩
theorem fT347bh:Front rootT347 vT347 tT347bh 132 32 60:=
front93 [46,53,55,57] (by decide +kernel)
theorem gT347bh:Back rootT347 tT347bh 42 2 30:=
back93 [5,7,9,11,13,16,20,23,25,26,27,29] (by decide +kernel)
theorem checkT347 (ha:Ray a):PairCheck rootT347 vT347 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT347 133 62 z ≤ dot vT347 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 133 at hb
  change x.j + y.j ≤ 62 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT347a :x.j ≤ 31
    · exact pair fT347al gT347al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT347ah gT347ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT347b :x.j ≤ 31
    · exact pair fT347bl gT347bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT347bh gT347bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT347:Packing rootT347 vT347:=
  ⟨checkT347 (Or.inl rfl),checkT347 (Or.inr (Or.inl rfl)),checkT347 (Or.inr (Or.inr rfl))⟩
def Ynj:Pass86.Tag:=⟨rootT347,vT347,by decide,by decide,packT347⟩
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
def vT348:Shape:= ⟨527242948267907174400,3767812719284633702400,78915849443029555200⟩
def rootT348:Shape:= ⟨159,50,15⟩
def tT348al:Shape:= ⟨10744616949412290560,128384661897474621440,192864580197413299200⟩
theorem fT348al:Front rootT348 vT348 tT348al 90 2 25:=
front93 [7,13] (by decide +kernel)
theorem gT348al:Back rootT348 tT348al 114 2 48:=
back93 [4,5,6,7,10,13,16,19,22,25,28,31,34,37,38,39,40,41,42,43,44,45,46] (by decide +kernel)
def tT348ah:Shape:= ⟨5730710763630451200,160700125506772838400,249690974418862156800⟩
theorem fT348ah:Front rootT348 vT348 tT348ah 90 26 48:=
front93 [37,43] (by decide +kernel)
theorem gT348ah:Back rootT348 tT348ah 148 2 24:=
back93 [4,5,6,7,10,13,16,19,22,23] (by decide +kernel)
def tT348bl:Shape:= ⟨10744616949412290560,84586537244102451200,121869211658909112320⟩
theorem fT348bl:Front rootT348 vT348 tT348bl 158 2 25:=
front93 [7,13] (by decide +kernel)
theorem gT348bl:Back rootT348 tT348bl 68 2 48:=
back93 [4,7,10,13,16,19,22,25,28,31,34,37,40,41,42,43,44,45,46] (by decide +kernel)
def tT348bh:Shape:= ⟨5730710763630451200,74542091630171443200,115981811544864844800⟩
theorem fT348bh:Front rootT348 vT348 tT348bh 158 26 48:=
front93 [37,43,44,45,46] (by decide +kernel)
theorem gT348bh:Back rootT348 tT348bh 68 2 24:=
back93 [4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23] (by decide +kernel)
theorem checkT348 (ha:Ray a):PairCheck rootT348 vT348 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT348 159 50 z ≤ dot vT348 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 159 at hb
  change x.j + y.j ≤ 50 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT348a :x.j ≤ 25
    · exact pair fT348al gT348al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT348ah gT348ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT348b :x.j ≤ 25
    · exact pair fT348bl gT348bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT348bh gT348bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT348:Packing rootT348 vT348:=
  ⟨checkT348 (Or.inl rfl),checkT348 (Or.inr (Or.inl rfl)),checkT348 (Or.inr (Or.inr rfl))⟩
def Ynk:Pass86.Tag:=⟨rootT348,vT348,by decide,by decide,packT348⟩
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
def vT349:Shape:= ⟨620690678769973248000,3403860505196661043200,90500072725933056000⟩
def rootT349:Shape:= ⟨130,54,16⟩
def tT349al:Shape:= ⟨11460900703220025600,118382573323118860800,172808205766313702400⟩
theorem fT349al:Front rootT349 vT349 tT349al 90 2 27:=
front93 [8,14,21] (by decide +kernel)
theorem gT349al:Back rootT349 tT349al 102 2 51:=
back93 [5,8,11,14,17,20,23,26,28,30,32,33,35,36,38,39,41,42,44,45,47,48] (by decide +kernel)
def tT349ah:Shape:= ⟨5730710763630451200,140207379072021504000,217935048236287795200⟩
theorem fT349ah:Front rootT349 vT349 tT349ah 90 28 52:=
front93 [34,40,46] (by decide +kernel)
theorem gT349ah:Back rootT349 tT349ah 129 2 26:=
back93 [5,8,11,14,17,20,23] (by decide +kernel)
def tT349b:Shape:= ⟨11460900703220025600,70125259891088832000,99723819503891059200⟩
theorem fT349b:Front rootT349 vT349 tT349b 129 2 52:=
front93 [8,14,21,27,34,40,43,46,47,48,49] (by decide +kernel)
theorem gT349b:Back rootT349 tT349b 39 2 52:=
back93 [5,8,14,21,27,34,40,43,46,47,48,49,51] (by decide +kernel)
theorem checkT349 (ha:Ray a):PairCheck rootT349 vT349 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT349 130 54 z ≤ dot vT349 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 130 at hb
  change x.j + y.j ≤ 54 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT349a :x.j ≤ 27
    · exact pair fT349al gT349al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT349ah gT349ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fT349b gT349b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT349:Packing rootT349 vT349:=
  ⟨checkT349 (Or.inl rfl),checkT349 (Or.inr (Or.inl rfl)),checkT349 (Or.inr (Or.inr rfl))⟩
def Ynl:Pass86.Tag:=⟨rootT349,vT349,by decide,by decide,packT349⟩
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
def vT350:Shape:= ⟨670502023064976384000,3407425482054218342400,64293565755961497600⟩
def rootT350:Shape:= ⟨124,56,17⟩
def tT350al:Shape:= ⟨12177185803092841412,118850798869333022118,172626873748969655718⟩
theorem fT350al:Front rootT350 vT350 tT350al 90 2 28:=
front93 [8,15] (by decide +kernel)
theorem gT350al:Back rootT350 tT350al 101 2 52:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,43,44,45,46,47,48,49,50,51] (by decide +kernel)
def tT350ah:Shape:= ⟨6446967820480750934,133735985461047398400,207906861020737996800⟩
theorem fT350ah:Front rootT350 vT350 tT350ah 90 29 54:=
front93 [35,41,48] (by decide +kernel)
theorem gT350ah:Back rootT350 tT350ah 123 2 27:=
back93 [5,8,11,14,16,18,20,21,23,24,26] (by decide +kernel)
def tT350bl:Shape:= ⟨12177185803092841412,74395606915167292236,105763277025504623436⟩
theorem fT350bl:Front rootT350 vT350 tT350bl 123 2 28:=
front93 [8,15] (by decide +kernel)
theorem gT350bl:Back rootT350 tT350bl 33 2 54:=
back93 [5,8,15,28,35,41,45,48,50,51] (by decide +kernel)
def tT350bh:Shape:= ⟨6446967820480750934,42744160755275400534,61283379250926370134⟩
theorem fT350bh:Front rootT350 vT350 tT350bh 123 29 54:=
front93 [41,48] (by decide +kernel)
theorem gT350bh:Back rootT350 tT350bh 33 2 27:=
back93 [5,8,11,14,16,18,20,21,23,24,26] (by decide +kernel)
theorem checkT350 (ha:Ray a):PairCheck rootT350 vT350 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT350 124 56 z ≤ dot vT350 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 124 at hb
  change x.j + y.j ≤ 56 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT350a :x.j ≤ 28
    · exact pair fT350al gT350al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT350ah gT350ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT350b :x.j ≤ 28
    · exact pair fT350bl gT350bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT350bh gT350bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT350:Packing rootT350 vT350:=
  ⟨checkT350 (Or.inl rfl),checkT350 (Or.inr (Or.inl rfl)),checkT350 (Or.inr (Or.inr rfl))⟩
def Ynm:Pass86.Tag:=⟨rootT350,vT350,by decide,by decide,packT350⟩
end
end Koala6979.Solve12.Packs
