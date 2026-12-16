import ProximityPrize.SubmissionLower.Tray93_33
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
def vT369:Shape:= ⟨748578217221759283200,3168400977780377702400,57180022340631091200⟩
def rootT369:Shape:= ⟨107,59,18⟩
def tT369al:Shape:= ⟨12177185803092841412,112183456290875235389,162598738562208966777⟩
theorem fT369al:Front rootT369 vT369 tT369al 90 2 29:=
front93 [8,15,22] (by decide +kernel)
theorem gT369al:Back rootT369 tT369al 94 2 53:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,44,47,50] (by decide +kernel)
def tT369ah:Shape:= ⟨6446967820480750934,115400370229954099200,179493663910013568000⟩
theorem fT369ah:Front rootT369 vT369 tT369ah 90 30 57:=
front93 [33,36,40,43,50] (by decide +kernel)
theorem gT369ah:Back rootT369 tT369ah 106 2 29:=
back93 [5,8,10,12,14,15,17,19,22,23,24,26] (by decide +kernel)
def tT369bl:Shape:= ⟨11460900703220025600,70125259891088832000,99723819503891059200⟩
theorem fT369bl:Front rootT369 vT369 tT369bl 106 2 29:=
front93 [15] (by decide +kernel)
theorem gT369bl:Back rootT369 tT369bl 16 2 48:=
back93 [7,13,25,31,37,43,46,47] (by decide +kernel)
def tT369bh:Shape:= ⟨6446967820480750934,40198552722181188267,57445451334516838400⟩
theorem fT369bh:Front rootT369 vT369 tT369bh 106 30 57:=
front93 [43,50] (by decide +kernel)
theorem gT369bh:Back rootT369 tT369bh 16 2 29:=
back93 [5,8,15,19,22,26] (by decide +kernel)
theorem checkT369 (ha:Ray a):PairCheck rootT369 vT369 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT369 107 59 z ≤ dot vT369 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 107 at hb
  change x.j + y.j ≤ 59 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT369a :x.j ≤ 29
    · exact pair fT369al gT369al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT369ah gT369ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT369b :x.j ≤ 29
    · exact pair fT369bl gT369bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT369bh gT369bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT369:Packing rootT369 vT369:=
  ⟨checkT369 (Or.inl rfl),checkT369 (Or.inr (Or.inl rfl)),checkT369 (Or.inr (Or.inr rfl))⟩
def Yof:Pass86.Tag:=⟨rootT369,vT369,by decide,by decide,packT369⟩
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
def vT370:Shape:= ⟨748578217221759283200,3035351172969613670400,55204038058594867200⟩
def rootT370:Shape:= ⟨102,59,18⟩
def tT370al:Shape:= ⟨12177185803092841412,109326023757250469648,158300966339311528659⟩
theorem fT370al:Front rootT370 vT370 tT370al 90 2 29:=
front93 [8,12,15,22] (by decide +kernel)
theorem gT370al:Back rootT370 tT370al 91 2 53:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,44,47,50] (by decide +kernel)
def tT370ah:Shape:= ⟨6446967820480750934,110007542220809011200,171136841230388736000⟩
theorem fT370ah:Front rootT370 vT370 tT370ah 90 30 57:=
front93 [33,36,40,43,47,50,52,54] (by decide +kernel)
theorem gT370ah:Back rootT370 tT370ah 101 2 29:=
back93 [5,8,10,12,14,15,17,19,22,23,24,26] (by decide +kernel)
def tT370b:Shape:= ⟨7879502737005325964,48758500322487482182,69525582723937843200⟩
theorem fT370b:Front rootT370 vT370 tT370b 101 2 57:=
front93 [29,43,50,52,54] (by decide +kernel)
theorem gT370b:Back rootT370 tT370b 11 2 33:=
back93 [5,9,17,25,29,31,32] (by decide +kernel)
theorem checkT370 (ha:Ray a):PairCheck rootT370 vT370 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT370 102 59 z ≤ dot vT370 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 102 at hb
  change x.j + y.j ≤ 59 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT370a :x.j ≤ 29
    · exact pair fT370al gT370al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT370ah gT370ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fT370b gT370b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT370:Packing rootT370 vT370:=
  ⟨checkT370 (Or.inl rfl),checkT370 (Or.inr (Or.inl rfl)),checkT370 (Or.inr (Or.inr rfl))⟩
def Yog:Pass86.Tag:=⟨rootT370,vT370,by decide,by decide,packT370⟩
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
def vT371:Shape:= ⟨803131929706738176000,3384384584879531980800,39519653611528396800⟩
def rootT371:Shape:= ⟨110,61,19⟩
def tT371al:Shape:= ⟨12893472024686557867,116458536031665373867,168637636456695876267⟩
theorem fT371al:Front rootT371 vT371 tT371al 90 2 30:=
front93 [5,9,16,23] (by decide +kernel)
theorem gT371al:Back rootT371 tT371al 97 2 54:=
back93 [5,8,10,12,15,19,22,25,28,32,35,38,41,43,45,47,48,50,51,53] (by decide +kernel)
def tT371ahl:Shape:= ⟨7163232505033175040,118636067035441152000,184507757517788467200⟩
theorem fT371ahl:Front rootT371 vT371 tT371ahl 90 31 45:=
front93 [38] (by decide +kernel)
theorem gT371ahl:Back rootT371 tT371ahl 109 2 30:=
back93 [5,7,9,11,13,16,20,23,25,26,27,29] (by decide +kernel)
def tT371ahh:Shape:= ⟨3582031125505044480,118636067035441152000,184507757517788467200⟩
theorem fT371ahh:Front rootT371 vT371 tT371ahh 90 46 59:=
front93 [52,56] (by decide +kernel)
theorem gT371ahh:Back rootT371 tT371ahh 109 2 15:=
back93 [5,8,10,12,14] (by decide +kernel)
def tT371bll:Shape:= ⟨10744616949412290560,65854178338431262720,93684315578318653440⟩
theorem fT371bll:Front rootT371 vT371 tT371bll 109 2 16:=
front93 [] (by decide +kernel)
theorem gT371bll:Back rootT371 tT371bll 19 2 47:=
back93 [7,13,24,30,36,39,42,44,45] (by decide +kernel)
def tT371blh:Shape:= ⟨10028334830112153600,61582204858213346743,87644755305081940115⟩
theorem fT371blh:Front rootT371 vT371 tT371blh 109 17 30:=
front93 [] (by decide +kernel)
theorem gT371blh:Back rootT371 tT371blh 19 2 44:=
back93 [7,12,23,29,34,37,39,41,42] (by decide +kernel)
def tT371bhl:Shape:= ⟨7163232505033175040,44480040096376135680,63485612649506165760⟩
theorem fT371bhl:Front rootT371 vT371 tT371bhl 109 31 45:=
front93 [] (by decide +kernel)
theorem gT371bhl:Back rootT371 tT371bhl 19 2 30:=
back93 [5,9,16,23,25,27,29] (by decide +kernel)
def tT371bhh:Shape:= ⟨3582031125505044480,23658081347306065920,34267493987846522880⟩
theorem fT371bhh:Front rootT371 vT371 tT371bhh 109 46 59:=
front93 [52,56] (by decide +kernel)
theorem gT371bhh:Back rootT371 tT371bhh 19 2 15:=
back93 [5,8,10,11,12,14] (by decide +kernel)
theorem checkT371 (ha:Ray a):PairCheck rootT371 vT371 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT371 110 61 z ≤ dot vT371 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 110 at hb
  change x.j + y.j ≤ 61 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT371a :x.j ≤ 30
    · exact pair fT371al gT371al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT371ah :x.j ≤ 45
      · exact pair fT371ahl gT371ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT371ahh gT371ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT371b :x.j ≤ 30
    · by_cases hT371bl :x.j ≤ 16
      · exact pair fT371bll gT371bll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT371blh gT371blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT371bh :x.j ≤ 45
      · exact pair fT371bhl gT371bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT371bhh gT371bhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT371:Packing rootT371 vT371:=
  ⟨checkT371 (Or.inl rfl),checkT371 (Or.inr (Or.inl rfl)),checkT371 (Or.inr (Or.inr rfl))⟩
def Yoh:Pass86.Tag:=⟨rootT371,vT371,by decide,by decide,packT371⟩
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
def vT372:Shape:= ⟨830952182550707712000,4144633297350145228800,67850337463626700800⟩
def rootT372:Shape:= ⟨135,62,19⟩
def tT372al:Shape:= ⟨12893472024686557867,129795229993571037867,188693906557805277867⟩
theorem fT372al:Front rootT372 vT372 tT372al 90 2 31:=
front93 [9,16] (by decide +kernel)
theorem gT372al:Back rootT372 tT372al 111 2 54:=
back93 [5,8,10,12,14,15,17,19,22,25,28,32,35,38,41,43,45,47,48,50,51,53] (by decide +kernel)
def tT372ah:Shape:= ⟨7163232505033175040,145600207081166592000,226291870915912627200⟩
theorem fT372ah:Front rootT372 vT372 tT372ah 90 32 60:=
front93 [39,46,53,55,57] (by decide +kernel)
theorem gT372ah:Back rootT372 tT372ah 134 2 30:=
back93 [5,7,9,11,13,16,20,23,25,27,29] (by decide +kernel)
def tT372bl:Shape:= ⟨13609759190887348548,82934561290373691285,117842082164618706190⟩
theorem fT372bl:Front rootT372 vT372 tT372bl 134 2 31:=
front93 [5,9,16] (by decide +kernel)
theorem gT372bl:Back rootT372 tT372bl 44 2 60:=
back93 [5,9,16,24,31,39,46,53,55,56,57] (by decide +kernel)
def tT372bh:Shape:= ⟨7163232505033175040,54631126676638248960,78782499648477373440⟩
theorem fT372bh:Front rootT372 vT372 tT372bh 134 32 60:=
front93 [46,53,55,57] (by decide +kernel)
theorem gT372bh:Back rootT372 tT372bh 44 2 30:=
back93 [5,7,9,11,13,16,20,23,25,26,27,29] (by decide +kernel)
theorem checkT372 (ha:Ray a):PairCheck rootT372 vT372 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT372 135 62 z ≤ dot vT372 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 135 at hb
  change x.j + y.j ≤ 62 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT372a :x.j ≤ 31
    · exact pair fT372al gT372al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT372ah gT372ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT372b :x.j ≤ 31
    · exact pair fT372bl gT372bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT372bh gT372bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT372:Packing rootT372 vT372:=
  ⟨checkT372 (Or.inl rfl),checkT372 (Or.inr (Or.inl rfl)),checkT372 (Or.inr (Or.inr rfl))⟩
def Yoi:Pass86.Tag:=⟨rootT372,vT372,by decide,by decide,packT372⟩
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
def vT373:Shape:= ⟨830952182550707712000,3471612064881153638400,58365612909852825600⟩
def rootT373:Shape:= ⟨111,62,19⟩
def tT373al:Shape:= ⟨12893472024686557867,118363778026223325867,171502817899711505067⟩
theorem fT373al:Front rootT373 vT373 tT373al 90 2 31:=
front93 [5,9,16,24] (by decide +kernel)
theorem gT373al:Back rootT373 tT373al 99 2 54:=
back93 [5,8,10,12,14,15,19,22,25,28,32,35,38,41,43,45,47,48,50,51,53] (by decide +kernel)
def tT373ah:Shape:= ⟨7163232505033175040,119714632637270169600,186179122053713433600⟩
theorem fT373ah:Front rootT373 vT373 tT373ah 90 32 60:=
front93 [35,39,46,53,55,57] (by decide +kernel)
theorem gT373ah:Back rootT373 tT373ah 110 2 30:=
back93 [5,7,9,11,13,16,20,23,25,26,27,29] (by decide +kernel)
def tT373bl:Shape:= ⟨13609759190887348548,82934561290373691285,117842082164618706190⟩
theorem fT373bl:Front rootT373 vT373 tT373bl 110 2 31:=
front93 [5,9,16] (by decide +kernel)
theorem gT373bl:Back rootT373 tT373bl 20 2 60:=
back93 [5,9,16,31,39,46,53,55,56,57] (by decide +kernel)
def tT373bh:Shape:= ⟨7163232505033175040,44480040096376135680,63485612649506165760⟩
theorem fT373bh:Front rootT373 vT373 tT373bh 110 32 60:=
front93 [46,53,55,57] (by decide +kernel)
theorem gT373bh:Back rootT373 tT373bh 20 2 30:=
back93 [5,9,16,23,25,27,29] (by decide +kernel)
theorem checkT373 (ha:Ray a):PairCheck rootT373 vT373 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT373 111 62 z ≤ dot vT373 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 111 at hb
  change x.j + y.j ≤ 62 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT373a :x.j ≤ 31
    · exact pair fT373al gT373al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT373ah gT373ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT373b :x.j ≤ 31
    · exact pair fT373bl gT373bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT373bh gT373bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT373:Packing rootT373 vT373:=
  ⟨checkT373 (Or.inl rfl),checkT373 (Or.inr (Or.inl rfl)),checkT373 (Or.inr (Or.inr rfl))⟩
def Yoj:Pass86.Tag:=⟨rootT373,vT373,by decide,by decide,packT373⟩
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
def vT374:Shape:= ⟨830952182550707712000,3443569513528278988800,57970416053445580800⟩
def rootT374:Shape:= ⟨110,62,19⟩
def tT374al:Shape:= ⟨12893472024686557867,117411157028944349867,170070227178203690667⟩
theorem fT374al:Front rootT374 vT374 tT374al 90 2 31:=
front93 [5,9,16,24] (by decide +kernel)
theorem gT374al:Back rootT374 tT374al 98 2 54:=
back93 [5,8,10,12,14,15,19,22,25,28,32,35,38,41,43,45,47,48,50,51,53] (by decide +kernel)
def tT374ah:Shape:= ⟨7163232505033175040,118636067035441152000,184507757517788467200⟩
theorem fT374ah:Front rootT374 vT374 tT374ah 90 32 60:=
front93 [35,39,46,53,55,57] (by decide +kernel)
theorem gT374ah:Back rootT374 tT374ah 109 2 30:=
back93 [5,7,9,11,13,16,20,23,25,26,27,29] (by decide +kernel)
def tT374bl:Shape:= ⟨13609759190887348548,82934561290373691285,117842082164618706190⟩
theorem fT374bl:Front rootT374 vT374 tT374bl 109 2 31:=
front93 [5,9,16] (by decide +kernel)
theorem gT374bl:Back rootT374 tT374bl 19 2 57:=
back93 [8,15,29,36,43,50,52,54,56] (by decide +kernel)
def tT374bh:Shape:= ⟨7163232505033175040,44480040096376135680,63485612649506165760⟩
theorem fT374bh:Front rootT374 vT374 tT374bh 109 32 60:=
front93 [46,53,55,57] (by decide +kernel)
theorem gT374bh:Back rootT374 tT374bh 19 2 30:=
back93 [5,9,16,23,25,27,29] (by decide +kernel)
theorem checkT374 (ha:Ray a):PairCheck rootT374 vT374 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT374 110 62 z ≤ dot vT374 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 110 at hb
  change x.j + y.j ≤ 62 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT374a :x.j ≤ 31
    · exact pair fT374al gT374al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT374ah gT374ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT374b :x.j ≤ 31
    · exact pair fT374bl gT374bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT374bh gT374bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT374:Packing rootT374 vT374:=
  ⟨checkT374 (Or.inl rfl),checkT374 (Or.inr (Or.inl rfl)),checkT374 (Or.inr (Or.inr rfl))⟩
def Yok:Pass86.Tag:=⟨rootT374,vT374,by decide,by decide,packT374⟩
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
def vT375:Shape:= ⟨670502023064976384000,4238278710911440128000,77335062017400576000⟩
def rootT375:Shape:= ⟨157,56,17⟩
def tT375al:Shape:= ⟨12177185803092841412,134090439048665106071,197878673805188198400⟩
theorem fT375al:Front rootT375 vT375 tT375al 90 2 28:=
front93 [8,15] (by decide +kernel)
theorem gT375al:Back rootT375 tT375al 117 2 52:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,43,44,45,46,47,48,49,50,51] (by decide +kernel)
def tT375ah:Shape:= ⟨6446967820480750934,169328650321404979200,263061890706261888000⟩
theorem fT375ah:Front rootT375 vT375 tT375ah 90 29 54:=
front93 [41,48] (by decide +kernel)
theorem gT375ah:Back rootT375 tT375ah 156 2 27:=
back93 [5,8,11,14,16,18,20,21,23,24,26] (by decide +kernel)
def tT375bl:Shape:= ⟨12177185803092841412,85514085977044088471,122486197815166211012⟩
theorem fT375bl:Front rootT375 vT375 tT375bl 156 2 28:=
front93 [8,15] (by decide +kernel)
theorem gT375bl:Back rootT375 tT375bl 66 2 54:=
back93 [5,8,10,12,15,19,22,25,28,32,35,38,41,43,45,47,48,50,51] (by decide +kernel)
def tT375bh:Shape:= ⟨6446967820480750934,74100157979807266134,112639082473014912000⟩
theorem fT375bh:Front rootT375 vT375 tT375bh 156 29 54:=
front93 [41,45,48,50,51] (by decide +kernel)
theorem gT375bh:Back rootT375 tT375bh 66 2 27:=
back93 [5,8,11,14,16,18,20,21,23,24,26] (by decide +kernel)
theorem checkT375 (ha:Ray a):PairCheck rootT375 vT375 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT375 157 56 z ≤ dot vT375 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 157 at hb
  change x.j + y.j ≤ 56 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT375a :x.j ≤ 28
    · exact pair fT375al gT375al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT375ah gT375ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT375b :x.j ≤ 28
    · exact pair fT375bl gT375bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT375bh gT375bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT375:Packing rootT375 vT375:=
  ⟨checkT375 (Or.inl rfl),checkT375 (Or.inr (Or.inl rfl)),checkT375 (Or.inr (Or.inr rfl))⟩
def Yol:Pass86.Tag:=⟨rootT375,vT375,by decide,by decide,packT375⟩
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
def vT376:Shape:= ⟨549777436566799564800,3526655810188757760000,98404011825107558400⟩
def rootT376:Shape:= ⟨145,51,15⟩
def tT376al:Shape:= ⟨10744616949412290560,121719729885004943360,181165028445938534400⟩
theorem fT376al:Front rootT376 vT376 tT376al 90 2 25:=
front93 [7,13] (by decide +kernel)
theorem gT376al:Back rootT376 tT376al 107 2 49:=
back93 [4,5,6,7,10,13,16,19,22,25,28,31,34,37,38,39,40,41,42,43,44,45,46,48] (by decide +kernel)
def tT376ah:Shape:= ⟨5730710763630451200,155307297497627750400,241334151739237324800⟩
theorem fT376ah:Front rootT376 vT376 tT376ah 90 26 49:=
front93 [31,37,43] (by decide +kernel)
theorem gT376ah:Back rootT376 tT376ah 143 2 25:=
back93 [4,5,6,7,10,13,16,19,22,23,24] (by decide +kernel)
def tT376b:Shape:= ⟨10744616949412290560,71256673219163095040,101812940631598991360⟩
theorem fT376b:Front rootT376 vT376 tT376b 144 2 49:=
front93 [7,13,25,31,37,40,43,44,45,46] (by decide +kernel)
theorem gT376b:Back rootT376 tT376b 54 2 49:=
back93 [4,7,10,13,16,19,22,25,28,31,34,37,40,41,42,43,44,45,46,48] (by decide +kernel)
theorem checkT376 (ha:Ray a):PairCheck rootT376 vT376 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT376 145 51 z ≤ dot vT376 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 145 at hb
  change x.j + y.j ≤ 51 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT376a :x.j ≤ 25
    · exact pair fT376al gT376al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT376ah gT376ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fT376b gT376b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT376:Packing rootT376 vT376:=
  ⟨checkT376 (Or.inl rfl),checkT376 (Or.inr (Or.inl rfl)),checkT376 (Or.inr (Or.inr rfl))⟩
def Yom:Pass86.Tag:=⟨rootT376,vT376,by decide,by decide,packT376⟩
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
def vT377:Shape:= ⟨527242948267907174400,3567003011174748211200,75359077735364352000⟩
def rootT377:Shape:= ⟨150,50,15⟩
def tT377al:Shape:= ⟨10744616949412290560,123623996174281994240,184507757517788467200⟩
theorem fT377al:Front rootT377 vT377 tT377al 90 2 25:=
front93 [7,13] (by decide +kernel)
theorem gT377al:Back rootT377 tT377al 109 2 48:=
back93 [4,5,6,7,10,13,16,19,22,25,28,31,34,37,38,39,40,41,42,43,44,45,46] (by decide +kernel)
def tT377ah:Shape:= ⟨5730710763630451200,156385863099456768000,243005516275162291200⟩
theorem fT377ah:Front rootT377 vT377 tT377ah 90 26 48:=
front93 [37,43] (by decide +kernel)
theorem gT377ah:Back rootT377 tT377ah 144 2 24:=
back93 [4,5,6,7,10,13,16,19,22,23] (by decide +kernel)
def tT377bl:Shape:= ⟨10744616949412290560,76017338942355722240,108975894569924034560⟩
theorem fT377bl:Front rootT377 vT377 tT377bl 149 2 25:=
front93 [7,13] (by decide +kernel)
theorem gT377bl:Back rootT377 tT377bl 59 2 48:=
back93 [4,7,10,13,16,19,22,25,28,31,34,37,40,41,42,43,44,45,46] (by decide +kernel)
def tT377bh:Shape:= ⟨5730710763630451200,65995944365686003200,100939530721540147200⟩
theorem fT377bh:Front rootT377 vT377 tT377bh 149 26 48:=
front93 [37,43,44,45,46] (by decide +kernel)
theorem gT377bh:Back rootT377 tT377bh 59 2 24:=
back93 [4,5,6,7,10,13,16,17,18,19,20,21,22,23] (by decide +kernel)
theorem checkT377 (ha:Ray a):PairCheck rootT377 vT377 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT377 150 50 z ≤ dot vT377 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 150 at hb
  change x.j + y.j ≤ 50 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT377a :x.j ≤ 25
    · exact pair fT377al gT377al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT377ah gT377ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT377b :x.j ≤ 25
    · exact pair fT377bl gT377bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT377bh gT377bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT377:Packing rootT377 vT377:=
  ⟨checkT377 (Or.inl rfl),checkT377 (Or.inr (Or.inl rfl)),checkT377 (Or.inr (Or.inr rfl))⟩
def Yon:Pass86.Tag:=⟨rootT377,vT377,by decide,by decide,packT377⟩
end
end Koala6979.Solve12.Packs
