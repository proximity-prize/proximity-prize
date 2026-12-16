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
def vT351:Shape:= ⟨549777436566799564800,3503899023380960256000,97910015631409152000⟩
def rootT351:Shape:= ⟨144,51,15⟩
def tT351al:Shape:= ⟨10744616949412290560,120767596740366417920,179493663910013568000⟩
theorem fT351al:Front rootT351 vT351 tT351al 90 2 25:=
front93 [7,13] (by decide +kernel)
theorem gT351al:Back rootT351 tT351al 106 2 49:=
back93 [4,5,6,7,10,13,16,19,22,25,28,31,34,37,38,39,40,41,42,43,44,45,46,48] (by decide +kernel)
def tT351ah:Shape:= ⟨5730710763630451200,154228731895798732800,239662787203312358400⟩
theorem fT351ah:Front rootT351 vT351 tT351ah 90 26 49:=
front93 [31,37,43] (by decide +kernel)
theorem gT351ah:Back rootT351 tT351ah 142 2 25:=
back93 [4,5,6,7,10,13,16,19,22,23,24] (by decide +kernel)
def tT351b:Shape:= ⟨10744616949412290560,70304540074524569600,100380349843933982720⟩
theorem fT351b:Front rootT351 vT351 tT351b 143 2 49:=
front93 [7,13,25,31,37,40,43,44,45,46] (by decide +kernel)
theorem gT351b:Back rootT351 tT351b 53 2 49:=
back93 [4,7,10,13,16,19,22,25,28,31,34,37,40,41,42,43,44,45,46,48] (by decide +kernel)
theorem checkT351 (ha:Ray a):PairCheck rootT351 vT351 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT351 144 51 z ≤ dot vT351 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 144 at hb
  change x.j + y.j ≤ 51 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT351a :x.j ≤ 25
    · exact pair fT351al gT351al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT351ah gT351ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fT351b gT351b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT351:Packing rootT351 vT351:=
  ⟨checkT351 (Or.inl rfl),checkT351 (Or.inr (Or.inl rfl)),checkT351 (Or.inr (Or.inr rfl))⟩
def Ynn:Pass86.Tag:=⟨rootT351,vT351,by decide,by decide,packT351⟩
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
def vT352:Shape:= ⟨695901692145312460800,3598845120981077299200,89512080338536243200⟩
def rootT352:Shape:= ⟨129,57,17⟩
def tT352al:Shape:= ⟨12177185803092841412,120755753891749532612,175492055230901281130⟩
theorem fT352al:Front rootT352 vT352 tT352al 90 2 28:=
front93 [8,15] (by decide +kernel)
theorem gT352al:Back rootT352 tT352al 103 2 52:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,43,44,45,46,47,48,49,50,51] (by decide +kernel)
def tT352ah:Shape:= ⟨6446967820480750934,139128813470192486400,216263683700362828800⟩
theorem fT352ah:Front rootT352 vT352 tT352ah 90 29 55:=
front93 [35,42,49] (by decide +kernel)
theorem gT352ah:Back rootT352 tT352ah 128 2 28:=
back93 [5,8,10,12,14,15,17,19,22,25,26,27] (by decide +kernel)
def tT352b:Shape:= ⟨12177185803092841412,74395606915167292236,105763277025504623436⟩
theorem fT352b:Front rootT352 vT352 tT352b 128 2 55:=
front93 [8,15,28,35,42,46,49,50,51,52] (by decide +kernel)
theorem gT352b:Back rootT352 tT352b 38 2 55:=
back93 [5,8,15,22,28,35,42,46,49,50,51,52,54] (by decide +kernel)
theorem checkT352 (ha:Ray a):PairCheck rootT352 vT352 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT352 129 57 z ≤ dot vT352 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 129 at hb
  change x.j + y.j ≤ 57 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT352a :x.j ≤ 28
    · exact pair fT352al gT352al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT352ah gT352ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fT352b gT352b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT352:Packing rootT352 vT352:=
  ⟨checkT352 (Or.inl rfl),checkT352 (Or.inr (Or.inl rfl)),checkT352 (Or.inr (Or.inr rfl))⟩
def Yno:Pass86.Tag:=⟨rootT352,vT352,by decide,by decide,packT352⟩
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
def vT353:Shape:= ⟨549777436566799564800,3185304008071795200000,90994068919631462400⟩
def rootT353:Shape:= ⟨130,51,15⟩
def tT353al:Shape:= ⟨10744616949412290560,114102664727896739840,167794112158538803200⟩
theorem fT353al:Front rootT353 vT353 tT353al 90 2 25:=
front93 [7,13] (by decide +kernel)
theorem gT353al:Back rootT353 tT353al 99 2 49:=
back93 [4,5,6,7,10,13,16,19,22,25,28,31,34,37,38,39,40,41,42,43,44,45,46,48] (by decide +kernel)
def tT353ah:Shape:= ⟨5730710763630451200,140207379072021504000,217935048236287795200⟩
theorem fT353ah:Front rootT353 vT353 tT353ah 90 26 49:=
front93 [31,37,43] (by decide +kernel)
theorem gT353ah:Back rootT353 tT353ah 129 2 25:=
back93 [4,5,6,7,10,13,16,19,22,23,24] (by decide +kernel)
def tT353b:Shape:= ⟨10744616949412290560,65854178338431262720,93684315578318653440⟩
theorem fT353b:Front rootT353 vT353 tT353b 129 2 49:=
front93 [7,13,25,31,37,40,43,44,45,46] (by decide +kernel)
theorem gT353b:Back rootT353 tT353b 39 2 49:=
back93 [4,7,13,19,25,31,37,40,43,44,45,46,48] (by decide +kernel)
theorem checkT353 (ha:Ray a):PairCheck rootT353 vT353 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT353 130 51 z ≤ dot vT353 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 130 at hb
  change x.j + y.j ≤ 51 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT353a :x.j ≤ 25
    · exact pair fT353al gT353al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT353ah gT353ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fT353b gT353b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT353:Packing rootT353 vT353:=
  ⟨checkT353 (Or.inl rfl),checkT353 (Or.inr (Or.inl rfl)),checkT353 (Or.inr (Or.inr rfl))⟩
def Ynp:Pass86.Tag:=⟨rootT353,vT353,by decide,by decide,packT353⟩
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
def vT354:Shape:= ⟨830952182550707712000,4228760951408769177600,69035928032848435200⟩
def rootT354:Shape:= ⟨138,62,19⟩
def tT354al:Shape:= ⟨12893472024686557867,130747850990850013867,190126497279313092267⟩
theorem fT354al:Front rootT354 vT354 tT354al 90 2 31:=
front93 [16] (by decide +kernel)
theorem gT354al:Back rootT354 tT354al 112 2 54:=
back93 [5,8,10,12,14,15,17,19,22,25,28,32,35,38,41,43,45,47,48,50,51,53] (by decide +kernel)
def tT354ah:Shape:= ⟨7163232505033175040,148835903886653644800,231305964523687526400⟩
theorem fT354ah:Front rootT354 vT354 tT354ah 90 32 60:=
front93 [39,46,53,55,57] (by decide +kernel)
theorem gT354ah:Back rootT354 tT354ah 137 2 30:=
back93 [5,7,9,11,13,16,20,23,25,27,29] (by decide +kernel)
def tT354bl:Shape:= ⟨13609759190887348548,82934561290373691285,117842082164618706190⟩
theorem fT354bl:Front rootT354 vT354 tT354bl 137 2 31:=
front93 [5,9,16] (by decide +kernel)
theorem gT354bl:Back rootT354 tT354bl 47 2 60:=
back93 [5,9,16,24,31,39,46,53,55,56,57] (by decide +kernel)
def tT354bh:Shape:= ⟨7163232505033175040,57483135436789770240,83080272606887147520⟩
theorem fT354bh:Front rootT354 vT354 tT354bh 137 32 60:=
front93 [46,53,55,57] (by decide +kernel)
theorem gT354bh:Back rootT354 tT354bh 47 2 30:=
back93 [5,7,9,11,13,16,20,23,25,26,27,29] (by decide +kernel)
theorem checkT354 (ha:Ray a):PairCheck rootT354 vT354 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT354 138 62 z ≤ dot vT354 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 138 at hb
  change x.j + y.j ≤ 62 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT354a :x.j ≤ 31
    · exact pair fT354al gT354al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT354ah gT354ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT354b :x.j ≤ 31
    · exact pair fT354bl gT354bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT354bh gT354bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT354:Packing rootT354 vT354:=
  ⟨checkT354 (Or.inl rfl),checkT354 (Or.inr (Or.inl rfl)),checkT354 (Or.inr (Or.inr rfl))⟩
def Ynq:Pass86.Tag:=⟨rootT354,vT354,by decide,by decide,packT354⟩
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
def vT355:Shape:= ⟨830952182550707712000,4284846054114518476800,69826321745662924800⟩
def rootT355:Shape:= ⟨140,62,19⟩
def tT355al:Shape:= ⟨12893472024686557867,131700471988128989867,191559088000820906667⟩
theorem fT355al:Front rootT355 vT355 tT355al 90 2 31:=
front93 [16] (by decide +kernel)
theorem gT355al:Back rootT355 tT355al 113 2 54:=
back93 [5,8,10,12,14,15,17,19,22,25,28,32,35,38,41,43,45,47,48,50,51,53] (by decide +kernel)
def tT355ah:Shape:= ⟨7163232505033175040,150993035090311680000,234648693595537459200⟩
theorem fT355ah:Front rootT355 vT355 tT355ah 90 32 60:=
front93 [39,46,53,55,57] (by decide +kernel)
theorem gT355ah:Back rootT355 tT355ah 139 2 30:=
back93 [5,7,9,11,13,16,20,23,25,27,29] (by decide +kernel)
def tT355bl:Shape:= ⟨13609759190887348548,82934561290373691285,117842082164618706190⟩
theorem fT355bl:Front rootT355 vT355 tT355bl 139 2 31:=
front93 [5,9,16] (by decide +kernel)
theorem gT355bl:Back rootT355 tT355bl 49 2 60:=
back93 [5,9,16,24,31,39,46,53,55,56,57] (by decide +kernel)
def tT355bh:Shape:= ⟨7163232505033175040,59384474610224117760,85945454579160330240⟩
theorem fT355bh:Front rootT355 vT355 tT355bh 139 32 60:=
front93 [46,53,55,57] (by decide +kernel)
theorem gT355bh:Back rootT355 tT355bh 49 2 30:=
back93 [5,7,9,11,13,16,20,23,25,26,27,29] (by decide +kernel)
theorem checkT355 (ha:Ray a):PairCheck rootT355 vT355 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT355 140 62 z ≤ dot vT355 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 140 at hb
  change x.j + y.j ≤ 62 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT355a :x.j ≤ 31
    · exact pair fT355al gT355al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT355ah gT355ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT355b :x.j ≤ 31
    · exact pair fT355bl gT355bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT355bh gT355bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT355:Packing rootT355 vT355:=
  ⟨checkT355 (Or.inl rfl),checkT355 (Or.inr (Or.inl rfl)),checkT355 (Or.inr (Or.inr rfl))⟩
def Ynr:Pass86.Tag:=⟨rootT355,vT355,by decide,by decide,packT355⟩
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
def vT356:Shape:= ⟨670502023064976384000,2979410182339891968000,57575219197038336000⟩
def rootT356:Shape:= ⟨107,56,17⟩
def tT356al:Shape:= ⟨12177185803092841412,110278501268458724895,159733557080277341365⟩
theorem fT356al:Front rootT356 vT356 tT356al 90 2 28:=
front93 [8,15,22] (by decide +kernel)
theorem gT356al:Back rootT356 tT356al 92 2 52:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,43,44,45,46,47,48,49,50,51] (by decide +kernel)
def tT356ah:Shape:= ⟨6446967820480750934,115400370229954099200,179493663910013568000⟩
theorem fT356ah:Front rootT356 vT356 tT356ah 90 29 54:=
front93 [32,35,41,45,48] (by decide +kernel)
theorem gT356ah:Back rootT356 tT356ah 106 2 27:=
back93 [5,8,11,14,16,18,20,21,23,24,26] (by decide +kernel)
def tT356bl:Shape:= ⟨11460900703220025600,70125259891088832000,99723819503891059200⟩
theorem fT356bl:Front rootT356 vT356 tT356bl 106 2 28:=
front93 [8,15] (by decide +kernel)
theorem gT356bl:Back rootT356 tT356bl 16 2 48:=
back93 [7,13,25,31,37,43,46,47] (by decide +kernel)
def tT356bh:Shape:= ⟨6446967820480750934,40198552722181188267,57445451334516838400⟩
theorem fT356bh:Front rootT356 vT356 tT356bh 106 29 54:=
front93 [41,48] (by decide +kernel)
theorem gT356bh:Back rootT356 tT356bh 16 2 27:=
back93 [5,8,14,18,21,24,26] (by decide +kernel)
theorem checkT356 (ha:Ray a):PairCheck rootT356 vT356 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT356 107 56 z ≤ dot vT356 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 107 at hb
  change x.j + y.j ≤ 56 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT356a :x.j ≤ 28
    · exact pair fT356al gT356al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT356ah gT356ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT356b :x.j ≤ 28
    · exact pair fT356bl gT356bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT356bh gT356bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT356:Packing rootT356 vT356:=
  ⟨checkT356 (Or.inl rfl),checkT356 (Or.inr (Or.inl rfl)),checkT356 (Or.inr (Or.inr rfl))⟩
def Yns:Pass86.Tag:=⟨rootT356,vT356,by decide,by decide,packT356⟩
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
def vT357:Shape:= ⟨670502023064976384000,3029764923482753894400,58365612909852825600⟩
def rootT357:Shape:= ⟨109,56,17⟩
def tT357al:Shape:= ⟨12177185803092841412,111230978779666980142,161166147821243154071⟩
theorem fT357al:Front rootT357 vT357 tT357al 90 2 28:=
front93 [8,15,22] (by decide +kernel)
theorem gT357al:Back rootT357 tT357al 93 2 52:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,43,44,45,46,47,48,49,50,51] (by decide +kernel)
def tT357ah:Shape:= ⟨6446967820480750934,117557501433612134400,182836392981863500800⟩
theorem fT357ah:Front rootT357 vT357 tT357ah 90 29 54:=
front93 [35,41,45,48] (by decide +kernel)
theorem gT357ah:Back rootT357 tT357ah 108 2 27:=
back93 [5,8,11,14,16,18,20,21,23,24,26] (by decide +kernel)
def tT357bl:Shape:= ⟨12177185803092841412,74395606915167292236,105763277025504623436⟩
theorem fT357bl:Front rootT357 vT357 tT357bl 108 2 28:=
front93 [8,15] (by decide +kernel)
theorem gT357bl:Back rootT357 tT357bl 18 2 54:=
back93 [8,15,28,35,41,45,48,50,51] (by decide +kernel)
def tT357bh:Shape:= ⟨6446967820480750934,40198552722181188267,57445451334516838400⟩
theorem fT357bh:Front rootT357 vT357 tT357bh 108 29 54:=
front93 [41,48] (by decide +kernel)
theorem gT357bh:Back rootT357 tT357bh 18 2 27:=
back93 [5,8,14,18,21,24,26] (by decide +kernel)
theorem checkT357 (ha:Ray a):PairCheck rootT357 vT357 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT357 109 56 z ≤ dot vT357 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 109 at hb
  change x.j + y.j ≤ 56 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT357a :x.j ≤ 28
    · exact pair fT357al gT357al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT357ah gT357ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT357b :x.j ≤ 28
    · exact pair fT357bl gT357bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT357bh gT357bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT357:Packing rootT357 vT357:=
  ⟨checkT357 (Or.inl rfl),checkT357 (Or.inr (Or.inl rfl)),checkT357 (Or.inr (Or.inr rfl))⟩
def Ynt:Pass86.Tag:=⟨rootT357,vT357,by decide,by decide,packT357⟩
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
def vT358:Shape:= ⟨670502023064976384000,3105297035197046784000,59551203479074560000⟩
def rootT358:Shape:= ⟨112,56,17⟩
def tT358al:Shape:= ⟨12177185803092841412,113135933802083490636,164031329303174779483⟩
theorem fT358al:Front rootT358 vT358 tT358al 90 2 28:=
front93 [8,15,22] (by decide +kernel)
theorem gT358al:Back rootT358 tT358al 95 2 52:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,43,44,45,46,47,48,49,50,51] (by decide +kernel)
def tT358ah:Shape:= ⟨6446967820480750934,120793198239099187200,187850486589638400000⟩
theorem fT358ah:Front rootT358 vT358 tT358ah 90 29 54:=
front93 [35,41,45,48] (by decide +kernel)
theorem gT358ah:Back rootT358 tT358ah 111 2 27:=
back93 [5,8,11,14,16,18,20,21,23,24,26] (by decide +kernel)
def tT358bl:Shape:= ⟨12177185803092841412,74395606915167292236,105763277025504623436⟩
theorem fT358bl:Front rootT358 vT358 tT358bl 111 2 28:=
front93 [8,15] (by decide +kernel)
theorem gT358bl:Back rootT358 tT358bl 21 2 54:=
back93 [8,15,28,35,41,45,48,50,51] (by decide +kernel)
def tT358bh:Shape:= ⟨6446967820480750934,40198552722181188267,57445451334516838400⟩
theorem fT358bh:Front rootT358 vT358 tT358bh 111 29 54:=
front93 [41,48] (by decide +kernel)
theorem gT358bh:Back rootT358 tT358bh 21 2 27:=
back93 [5,8,14,18,21,24,26] (by decide +kernel)
theorem checkT358 (ha:Ray a):PairCheck rootT358 vT358 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT358 112 56 z ≤ dot vT358 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 112 at hb
  change x.j + y.j ≤ 56 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT358a :x.j ≤ 28
    · exact pair fT358al gT358al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT358ah gT358ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT358b :x.j ≤ 28
    · exact pair fT358bl gT358bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT358bh gT358bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT358:Packing rootT358 vT358:=
  ⟨checkT358 (Or.inl rfl),checkT358 (Or.inr (Or.inl rfl)),checkT358 (Or.inr (Or.inr rfl))⟩
def Ynu:Pass86.Tag:=⟨rootT358,vT358,by decide,by decide,packT358⟩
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
def vT359:Shape:= ⟨695901692145312460800,3086405769196253491200,79632156464568115200⟩
def rootT359:Shape:= ⟨109,57,17⟩
def tT359al:Shape:= ⟨12177185803092841412,111230978779666980142,161166147821243154071⟩
theorem fT359al:Front rootT359 vT359 tT359al 90 2 28:=
front93 [8,15,22] (by decide +kernel)
theorem gT359al:Back rootT359 tT359al 93 2 52:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,43,44,45,46,47,48,49,50,51] (by decide +kernel)
def tT359ah:Shape:= ⟨6446967820480750934,117557501433612134400,182836392981863500800⟩
theorem fT359ah:Front rootT359 vT359 tT359ah 90 29 55:=
front93 [35,39,42,49] (by decide +kernel)
theorem gT359ah:Back rootT359 tT359ah 108 2 28:=
back93 [5,8,10,12,14,15,17,19,22,25,26,27] (by decide +kernel)
def tT359b:Shape:= ⟨12177185803092841412,74395606915167292236,105763277025504623436⟩
theorem fT359b:Front rootT359 vT359 tT359b 108 2 55:=
front93 [8,15,28,35,42,46,49,50,51,52] (by decide +kernel)
theorem gT359b:Back rootT359 tT359b 18 2 54:=
back93 [8,15,28,35,41,45,48,50,51] (by decide +kernel)
theorem checkT359 (ha:Ray a):PairCheck rootT359 vT359 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT359 109 57 z ≤ dot vT359 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 109 at hb
  change x.j + y.j ≤ 57 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT359a :x.j ≤ 28
    · exact pair fT359al gT359al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT359ah gT359ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fT359b gT359b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT359:Packing rootT359 vT359:=
  ⟨checkT359 (Or.inl rfl),checkT359 (Or.inr (Or.inl rfl)),checkT359 (Or.inr (Or.inr rfl))⟩
def Ynv:Pass86.Tag:=⟨rootT359,vT359,by decide,by decide,packT359⟩
end
end Koala6979.Solve12.Packs
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
namespace Koala6979.Solve12.Packs
noncomputable section
open K1_13 (Shape InBox)
open Proof07 (dot Packing PairCheck)
variable {a:Shape}
def vT387:Shape:= ⟨596723600080359014400,3409833757846634956800,68245534320033945600⟩
def rootT387:Shape:= ⟨133,53,16⟩
def tT387al:Shape:= ⟨11460900703220025600,118382573323118860800,172808205766313702400⟩
theorem fT387al:Front rootT387 vT387 tT387al 90 2 26:=
front93 [8,14] (by decide +kernel)
theorem gT387al:Back rootT387 tT387al 102 2 50:=
back93 [5,8,11,14,17,20,23,26,29,32,35,38,41,44,47] (by decide +kernel)
def tT387ah:Shape:= ⟨5730710763630451200,143443075877508556800,222949141844062694400⟩
theorem fT387ah:Front rootT387 vT387 tT387ah 90 27 51:=
front93 [33,39,45] (by decide +kernel)
theorem gT387ah:Back rootT387 tT387ah 132 2 26:=
back93 [5,8,11,14,17,20,23] (by decide +kernel)
def tT387bl:Shape:= ⟨11460900703220025600,70125259891088832000,99723819503891059200⟩
theorem fT387bl:Front rootT387 vT387 tT387bl 132 2 26:=
front93 [8,14] (by decide +kernel)
theorem gT387bl:Back rootT387 tT387bl 42 2 51:=
back93 [5,8,14,20,26,33,39,42,45,47,48] (by decide +kernel)
def tT387bh:Shape:= ⟨5730710763630451200,49853221754991283200,72526333610815718400⟩
theorem fT387bh:Front rootT387 vT387 tT387bh 132 27 51:=
front93 [39,45] (by decide +kernel)
theorem gT387bh:Back rootT387 tT387bh 42 2 26:=
back93 [5,8,11,14,17,20,23] (by decide +kernel)
theorem checkT387 (ha:Ray a):PairCheck rootT387 vT387 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT387 133 53 z ≤ dot vT387 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 133 at hb
  change x.j + y.j ≤ 53 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT387a :x.j ≤ 26
    · exact pair fT387al gT387al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT387ah gT387ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT387b :x.j ≤ 26
    · exact pair fT387bl gT387bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT387bh gT387bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT387:Packing rootT387 vT387:=
  ⟨checkT387 (Or.inl rfl),checkT387 (Or.inr (Or.inl rfl)),checkT387 (Or.inr (Or.inr rfl))⟩
def Yox:Pass86.Tag:=⟨rootT387,vT387,by decide,by decide,packT387⟩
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
def vT388:Shape:= ⟨596723600080359014400,3955963702002944716800,77335062017400576000⟩
def rootT388:Shape:= ⟨156,53,16⟩
def tT388al:Shape:= ⟨11460900703220025600,129810366395663193600,192864580197413299200⟩
theorem fT388al:Front rootT388 vT388 tT388al 90 2 26:=
front93 [8,14] (by decide +kernel)
theorem gT388al:Back rootT388 tT388al 114 2 50:=
back93 [5,8,11,14,17,20,23,26,29,32,35,38,41,44,47] (by decide +kernel)
def tT388ah:Shape:= ⟨5730710763630451200,163935822312259891200,254705068026637056000⟩
theorem fT388ah:Front rootT388 vT388 tT388ah 90 27 51:=
front93 [39,45] (by decide +kernel)
theorem gT388ah:Back rootT388 tT388ah 151 2 26:=
back93 [5,8,11,14,17,20,23] (by decide +kernel)
def tT388bl:Shape:= ⟨11460900703220025600,83146878016107168000,119312507283143894400⟩
theorem fT388bl:Front rootT388 vT388 tT388bl 155 2 26:=
front93 [8,14] (by decide +kernel)
theorem gT388bl:Back rootT388 tT388bl 65 2 51:=
back93 [5,8,11,14,17,20,23,26,28,30,33,36,38,39,41,42,44,45,47,48] (by decide +kernel)
def tT388bh:Shape:= ⟨5730710763630451200,71693375875342963200,110967717937089945600⟩
theorem fT388bh:Front rootT388 vT388 tT388bh 155 27 51:=
front93 [39,45,47,48] (by decide +kernel)
theorem gT388bh:Back rootT388 tT388bh 65 2 26:=
back93 [5,8,11,14,17,20,23] (by decide +kernel)
theorem checkT388 (ha:Ray a):PairCheck rootT388 vT388 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT388 156 53 z ≤ dot vT388 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 156 at hb
  change x.j + y.j ≤ 53 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT388a :x.j ≤ 26
    · exact pair fT388al gT388al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT388ah gT388ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT388b :x.j ≤ 26
    · exact pair fT388bl gT388bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT388bh gT388bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT388:Packing rootT388 vT388:=
  ⟨checkT388 (Or.inl rfl),checkT388 (Or.inr (Or.inl rfl)),checkT388 (Or.inr (Or.inr rfl))⟩
def Yoy:Pass86.Tag:=⟨rootT388,vT388,by decide,by decide,packT388⟩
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
def vT389:Shape:= ⟨670502023064976384000,3432602852625649305600,64688762612368742400⟩
def rootT389:Shape:= ⟨125,56,17⟩
def tT389al:Shape:= ⟨12177185803092841412,118850798869333022118,172626873748969655718⟩
theorem fT389al:Front rootT389 vT389 tT389al 90 2 28:=
front93 [8,15] (by decide +kernel)
theorem gT389al:Back rootT389 tT389al 101 2 52:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,43,44,45,46,47,48,49,50,51] (by decide +kernel)
def tT389ah:Shape:= ⟨6446967820480750934,134814551062876416000,209578225556662963200⟩
theorem fT389ah:Front rootT389 vT389 tT389ah 90 29 54:=
front93 [35,41,48] (by decide +kernel)
theorem gT389ah:Back rootT389 tT389ah 124 2 27:=
back93 [5,8,11,14,16,18,20,21,23,24,26] (by decide +kernel)
def tT389bl:Shape:= ⟨12177185803092841412,74395606915167292236,105763277025504623436⟩
theorem fT389bl:Front rootT389 vT389 tT389bl 124 2 28:=
front93 [8,15] (by decide +kernel)
theorem gT389bl:Back rootT389 tT389bl 34 2 54:=
back93 [5,8,15,22,28,35,41,45,48,50,51] (by decide +kernel)
def tT389bh:Shape:= ⟨6446967820480750934,43694342489352123734,62715970303220155734⟩
theorem fT389bh:Front rootT389 vT389 tT389bh 124 29 54:=
front93 [41,48] (by decide +kernel)
theorem gT389bh:Back rootT389 tT389bh 34 2 27:=
back93 [5,8,11,14,16,18,20,21,23,24,26] (by decide +kernel)
theorem checkT389 (ha:Ray a):PairCheck rootT389 vT389 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT389 125 56 z ≤ dot vT389 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 125 at hb
  change x.j + y.j ≤ 56 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT389a :x.j ≤ 28
    · exact pair fT389al gT389al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT389ah gT389ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT389b :x.j ≤ 28
    · exact pair fT389bl gT389bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT389bh gT389bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT389:Packing rootT389 vT389:=
  ⟨checkT389 (Or.inl rfl),checkT389 (Or.inr (Or.inl rfl)),checkT389 (Or.inr (Or.inr rfl))⟩
def Yoz:Pass86.Tag:=⟨rootT389,vT389,by decide,by decide,packT389⟩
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
def vT390:Shape:= ⟨695901692145312460800,3368247412677906585600,85066114595250585600⟩
def rootT390:Shape:= ⟨120,57,17⟩
def tT390al:Shape:= ⟨12177185803092841412,116945843846916511624,169761692267038030306⟩
theorem fT390al:Front rootT390 vT390 tT390al 90 2 28:=
front93 [8,15] (by decide +kernel)
theorem gT390al:Back rootT390 tT390al 99 2 52:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,43,44,45,46,47,48,49,50,51] (by decide +kernel)
def tT390ah:Shape:= ⟨6446967820480750934,129421723053731328000,201221402877038131200⟩
theorem fT390ah:Front rootT390 vT390 tT390ah 90 29 55:=
front93 [35,42,49] (by decide +kernel)
theorem gT390ah:Back rootT390 tT390ah 119 2 28:=
back93 [5,8,10,12,14,15,17,19,22,25,26,27] (by decide +kernel)
def tT390b:Shape:= ⟨12177185803092841412,74395606915167292236,105763277025504623436⟩
theorem fT390b:Front rootT390 vT390 tT390b 119 2 55:=
front93 [8,15,28,35,42,46,49,50,51,52] (by decide +kernel)
theorem gT390b:Back rootT390 tT390b 29 2 55:=
back93 [5,8,15,28,35,42,46,49,50,51,52,54] (by decide +kernel)
theorem checkT390 (ha:Ray a):PairCheck rootT390 vT390 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT390 120 57 z ≤ dot vT390 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 120 at hb
  change x.j + y.j ≤ 57 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT390a :x.j ≤ 28
    · exact pair fT390al gT390al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT390ah gT390ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fT390b gT390b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT390:Packing rootT390 vT390:=
  ⟨checkT390 (Or.inl rfl),checkT390 (Or.inr (Or.inl rfl)),checkT390 (Or.inr (Or.inr rfl))⟩
def Ypa:Pass86.Tag:=⟨rootT390,vT390,by decide,by decide,packT390⟩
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
def vT391:Shape:= ⟨573201118408555008000,3901776379283908915200,54339529567332556800⟩
def rootT391:Shape:= ⟨157,52,16⟩
def tT391all:Shape:= ⟨9312054722513675816,108390940363062067200,162780018550763904000⟩
theorem fT391all:Front rootT391 vT391 tT391all 90 2 14:=
front93 [] (by decide +kernel)
theorem gT391all:Back rootT391 tT391all 96 2 39:=
back93 [4,5,6,8,9,11,14,16,20,23,25,28,30,32,33,35,37,38] (by decide +kernel)
def tT391alh:Shape:= ⟨8595777129542272000,124081501183011788800,192864580197413299200⟩
theorem fT391alh:Front rootT391 vT391 tT391alh 90 15 26:=
front93 [] (by decide +kernel)
theorem gT391alh:Back rootT391 tT391alh 114 2 37:=
back93 [4,5,6,8,10,13,15,17,19,22,24,26,28,29,30,31,32,33,35] (by decide +kernel)
def tT391ah:Shape:= ⟨5730710763630451200,162857256710430873600,253033703490712089600⟩
theorem fT391ah:Front rootT391 vT391 tT391ah 90 27 50:=
front93 [38,44,47] (by decide +kernel)
theorem gT391ah:Back rootT391 tT391ah 150 2 25:=
back93 [4,5,6,7,10,13,16,19,22,23,24] (by decide +kernel)
def tT391blllllla:Shape:= ⟨8595777129542272000,78414235630475008000,113781096553652377600⟩
theorem fT391blllllla:Front rootT391 vT391 tT391blllllla 123 2 2:=
front93 [] (by decide +kernel)
theorem gT391blllllla:Back rootT391 tT391blllllla 66 2 38:=
back93 [4,5,6,8,9,11,14,16,20,23,25,29,32,34,35,36] (by decide +kernel)
def tT391bllllllba:Shape:= ⟨10028334830112153600,61582204858213346743,87644755305081940115⟩
theorem fT391bllllllba:Front rootT391 vT391 tT391bllllllba 140 2 2:=
front93 [] (by decide +kernel)
theorem gT391bllllllba:Back rootT391 tT391bllllllba 33 2 43:=
back93 [4,7,12,17,22,28,33,38,41] (by decide +kernel)
def tT391bllllllbba:Shape:= ⟨10744616949412290560,65854178338431262720,93684315578318653440⟩
theorem fT391bllllllbba:Front rootT391 vT391 tT391bllllllbba 148 2 2:=
front93 [] (by decide +kernel)
theorem gT391bllllllbba:Back rootT391 tT391bllllllbba 16 2 46:=
back93 [7,13,24,35,41,44] (by decide +kernel)
def tT391bllllllbbb:Shape:= ⟨5730710763630451200,35912903019371289600,51405027063760742400⟩
theorem fT391bllllllbbb:Front rootT391 vT391 tT391bllllllbbb 156 2 2:=
front93 [] (by decide +kernel)
theorem gT391bllllllbbb:Back rootT391 tT391bllllllbbb 8 2 24:=
back93 [7,13,19,22,23] (by decide +kernel)
def tT391blllllh:Shape:= ⟨11460900703220025600,84099194105485862400,120745098045999955200⟩
theorem fT391blllllh:Front rootT391 vT391 tT391blllllh 156 3 3:=
front93 [] (by decide +kernel)
theorem gT391blllllh:Back rootT391 tT391blllllh 66 2 49:=
back93 [4,7,10,13,16,19,22,25,28,31,34,37,40,43,44,45,46,47,48] (by decide +kernel)
def tT391bllllh:Shape:= ⟨11460900703220025600,84099194105485862400,120745098045999955200⟩
theorem fT391bllllh:Front rootT391 vT391 tT391bllllh 156 4 5:=
front93 [] (by decide +kernel)
theorem gT391bllllh:Back rootT391 tT391bllllh 66 2 48:=
back93 [4,7,10,13,16,19,22,25,28,31,34,37,40,43,44,45,46,47] (by decide +kernel)
def tT391blllh:Shape:= ⟨10744616949412290560,82682270954825400320,119004030083579095040⟩
theorem fT391blllh:Front rootT391 vT391 tT391blllh 156 6 8:=
front93 [] (by decide +kernel)
theorem gT391blllh:Back rootT391 tT391blllh 66 2 46:=
back93 [4,7,10,13,16,19,22,24,27,30,32,33,35,38,41,44] (by decide +kernel)
def tT391bllh:Shape:= ⟨10028334830112153600,81262881250969365943,117263000743634786743⟩
theorem fT391bllh:Front rootT391 vT391 tT391bllh 156 9 14:=
front93 [] (by decide +kernel)
theorem gT391bllh:Back rootT391 tT391bllh 66 2 43:=
back93 [4,7,10,12,17,20,22,25,28,31,33,35,36,38,41] (by decide +kernel)
def tT391blh:Shape:= ⟨8595777129542272000,78414235630475008000,113781096553652377600⟩
theorem fT391blh:Front rootT391 vT391 tT391blh 156 15 26:=
front93 [] (by decide +kernel)
theorem gT391blh:Back rootT391 tT391blh 66 2 37:=
back93 [4,5,6,8,10,13,15,17,19,22,24,26,28,29,30,31,32,33,35] (by decide +kernel)
def tT391bhl:Shape:= ⟨5730710763630451200,72642947793619123200,112639082473014912000⟩
theorem fT391bhl:Front rootT391 vT391 tT391bhl 156 27 38:=
front93 [] (by decide +kernel)
theorem gT391bhl:Back rootT391 tT391bhl 66 2 25:=
back93 [4,5,6,7,8,9,10,13,14,15,16,17,18,19,20,21,22,23,24] (by decide +kernel)
def tT391bhhl:Shape:= ⟨2865873228782361600,72257746156793395200,112639082473014912000⟩
theorem fT391bhhl:Front rootT391 vT391 tT391bhhl 156 39 44:=
front93 [] (by decide +kernel)
theorem gT391bhhl:Back rootT391 tT391bhhl 66 2 13:=
back93 [4,5,6,7,8,9,10,11,12] (by decide +kernel)
def tT391bhhhl:Shape:= ⟨1433969331251712000,72257746156793395200,112639082473014912000⟩
theorem fT391bhhhl:Front rootT391 vT391 tT391bhhhl 156 45 47:=
front93 [] (by decide +kernel)
theorem gT391bhhhl:Back rootT391 tT391bhhhl 66 2 7:=
back93 [4,5,6] (by decide +kernel)
def tT391bhhhhlla:Shape:= ⟨979771007352268800,72257746156793395200,112639082473014912000⟩
theorem fT391bhhhhlla:Front rootT391 vT391 tT391bhhhhlla 123 48 48:=
front93 [] (by decide +kernel)
theorem gT391bhhhhlla:Back rootT391 tT391bhhhhlla 66 2 4:=
back93 [] (by decide +kernel)
def tT391bhhhhllb:Shape:= ⟨979771007352268800,36665081296435814400,57484052787491020800⟩
theorem fT391bhhhhllb:Front rootT391 vT391 tT391bhhhhllb 156 48 48:=
front93 [] (by decide +kernel)
theorem gT391bhhhhllb:Back rootT391 tT391bhhhhllb 33 2 4:=
back93 [] (by decide +kernel)
def tT391bhhhhlh:Shape:= ⟨979771007352268800,72257746156793395200,112639082473014912000⟩
theorem fT391bhhhhlh:Front rootT391 vT391 tT391bhhhhlh 156 49 49:=
front93 [] (by decide +kernel)
theorem gT391bhhhhlh:Back rootT391 tT391bhhhhlh 66 2 3:=
back93 [] (by decide +kernel)
def tT391bhhhhh:Shape:= ⟨979771007352268800,72257746156793395200,112639082473014912000⟩
theorem fT391bhhhhh:Front rootT391 vT391 tT391bhhhhh 156 50 50:=
front93 [] (by decide +kernel)
theorem gT391bhhhhh:Back rootT391 tT391bhhhhh 66 2 2:=
back93 [] (by decide +kernel)
theorem checkT391 (ha:Ray a):PairCheck rootT391 vT391 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT391 157 52 z ≤ dot vT391 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 157 at hb
  change x.j + y.j ≤ 52 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT391a :x.j ≤ 26
    · by_cases hT391al :x.j ≤ 14
      · exact pair fT391all gT391all hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT391alh gT391alh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT391ah gT391ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT391b :x.j ≤ 26
    · by_cases hT391bl :x.j ≤ 14
      · by_cases hT391bll :x.j ≤ 8
        · by_cases hT391blll :x.j ≤ 5
          · by_cases hT391bllll :x.j ≤ 3
            · by_cases hT391blllll :x.j ≤ 2
              · by_cases hT391bllllll :x.b ≤ 123
                · exact pair fT391blllllla gT391blllllla hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
                · by_cases hT391bllllllb :x.b ≤ 140
                  · exact pair fT391bllllllba gT391bllllllba hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
                  · by_cases hT391bllllllbb :x.b ≤ 148
                    · exact pair fT391bllllllbba gT391bllllllbba hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
                    · exact pair fT391bllllllbbb gT391bllllllbbb hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
              · exact pair fT391blllllh gT391blllllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
            · exact pair fT391bllllh gT391bllllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
          · exact pair fT391blllh gT391blllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · exact pair fT391bllh gT391bllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT391blh gT391blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT391bh :x.j ≤ 38
      · exact pair fT391bhl gT391bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · by_cases hT391bhh :x.j ≤ 44
        · exact pair fT391bhhl gT391bhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · by_cases hT391bhhh :x.j ≤ 47
          · exact pair fT391bhhhl gT391bhhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
          · by_cases hT391bhhhh :x.j ≤ 49
            · by_cases hT391bhhhhl :x.j ≤ 48
              · by_cases hT391bhhhhll :x.b ≤ 123
                · exact pair fT391bhhhhlla gT391bhhhhlla hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
                · exact pair fT391bhhhhllb gT391bhhhhllb hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
              · exact pair fT391bhhhhlh gT391bhhhhlh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
            · exact pair fT391bhhhhh gT391bhhhhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT391:Packing rootT391 vT391:=
  ⟨checkT391 (Or.inl rfl),checkT391 (Or.inr (Or.inl rfl)),checkT391 (Or.inr (Or.inr rfl))⟩
def Ypb:Pass86.Tag:=⟨rootT391,vT391,by decide,by decide,packT391⟩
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
def vT392:Shape:= ⟨670502023064976384000,3357070740911356416000,63503172043147008000⟩
def rootT392:Shape:= ⟨122,56,17⟩
def tT392al:Shape:= ⟨12177185803092841412,117898321358124766871,171194283008003843012⟩
theorem fT392al:Front rootT392 vT392 tT392al 90 2 28:=
front93 [8,15] (by decide +kernel)
theorem gT392al:Back rootT392 tT392al 100 2 52:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,43,44,45,46,47,48,49,50,51] (by decide +kernel)
def tT392ah:Shape:= ⟨6446967820480750934,131578854257389363200,204564131948888064000⟩
theorem fT392ah:Front rootT392 vT392 tT392ah 90 29 54:=
front93 [35,41,48] (by decide +kernel)
theorem gT392ah:Back rootT392 tT392ah 121 2 27:=
back93 [5,8,11,14,16,18,20,21,23,24,26] (by decide +kernel)
def tT392bl:Shape:= ⟨12177185803092841412,74395606915167292236,105763277025504623436⟩
theorem fT392bl:Front rootT392 vT392 tT392bl 121 2 28:=
front93 [8,15] (by decide +kernel)
theorem gT392bl:Back rootT392 tT392bl 31 2 54:=
back93 [5,8,15,28,35,41,45,48,50,51] (by decide +kernel)
def tT392bh:Shape:= ⟨6446967820480750934,40843797287121954134,58418197146338798934⟩
theorem fT392bh:Front rootT392 vT392 tT392bh 121 29 54:=
front93 [41,48] (by decide +kernel)
theorem gT392bh:Back rootT392 tT392bh 31 2 27:=
back93 [5,8,11,14,16,18,20,21,23,24,26] (by decide +kernel)
theorem checkT392 (ha:Ray a):PairCheck rootT392 vT392 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT392 122 56 z ≤ dot vT392 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 122 at hb
  change x.j + y.j ≤ 56 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT392a :x.j ≤ 28
    · exact pair fT392al gT392al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT392ah gT392ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT392b :x.j ≤ 28
    · exact pair fT392bl gT392bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT392bh gT392bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT392:Packing rootT392 vT392:=
  ⟨checkT392 (Or.inl rfl),checkT392 (Or.inr (Or.inl rfl)),checkT392 (Or.inr (Or.inr rfl))⟩
def Ypc:Pass86.Tag:=⟨rootT392,vT392,by decide,by decide,packT392⟩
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
def vT393:Shape:= ⟨645546951002450534400,3714440388851161036800,48707976704126976000⟩
def rootT393:Shape:= ⟨139,55,17⟩
def tT393all:Shape:= ⟨9312054722513675816,99825794990943696739,147737737727439206400⟩
theorem fT393all:Front rootT393 vT393 tT393all 90 2 14:=
front93 [] (by decide +kernel)
theorem gT393all:Back rootT393 tT393all 87 2 39:=
back93 [4,5,6,8,9,11,14,16,20,23,25,28,30,32,33,35,37,38] (by decide +kernel)
def tT393alh:Shape:= ⟨9312054722513675816,118859451373428964431,181165028445938534400⟩
theorem fT393alh:Front rootT393 vT393 tT393alh 90 15 27:=
front93 [] (by decide +kernel)
theorem gT393alh:Back rootT393 tT393alh 107 2 40:=
back93 [4,5,6,8,9,11,14,16,19,21,23,24,26,29,31,32,33,34,35,36,38] (by decide +kernel)
def tT393ahl:Shape:= ⟨6446967820480750934,136971682266534451200,212920954628512896000⟩
theorem fT393ahl:Front rootT393 vT393 tT393ahl 90 28 40:=
front93 [] (by decide +kernel)
theorem gT393ahl:Back rootT393 tT393ahl 126 2 27:=
back93 [5,8,11,14,16,18,20,21,23,24,26] (by decide +kernel)
def tT393ahh:Shape:= ⟨2865873228782361600,149914469488482662400,232977329059612492800⟩
theorem fT393ahh:Front rootT393 vT393 tT393ahh 90 41 53:=
front93 [47] (by decide +kernel)
theorem gT393ahh:Back rootT393 tT393ahh 138 2 14:=
back93 [5,8,11] (by decide +kernel)
def tT393blll:Shape:= ⟨11460900703220025600,70125259891088832000,99723819503891059200⟩
theorem fT393blll:Front rootT393 vT393 tT393blll 138 2 8:=
front93 [] (by decide +kernel)
theorem gT393blll:Back rootT393 tT393blll 48 2 48:=
back93 [4,7,10,13,19,25,31,37,40,43,46,47] (by decide +kernel)
def tT393bllh:Shape:= ⟨10744616949412290560,65854178338431262720,93684315578318653440⟩
theorem fT393bllh:Front rootT393 vT393 tT393bllh 138 9 14:=
front93 [] (by decide +kernel)
theorem gT393bllh:Back rootT393 tT393bllh 48 2 46:=
back93 [4,7,10,13,16,19,22,24,27,30,35,38,41,44] (by decide +kernel)
def tT393blh:Shape:= ⟨9312054722513675816,62710165045097424739,89735383661848851693⟩
theorem fT393blh:Front rootT393 vT393 tT393blh 138 15 27:=
front93 [] (by decide +kernel)
theorem gT393blh:Back rootT393 tT393blh 48 2 40:=
back93 [4,6,8,9,11,14,16,19,21,26,29,31,34,35,36,38] (by decide +kernel)
def tT393bhl:Shape:= ⟨6446967820480750934,56996886766426248534,82772245035333154134⟩
theorem fT393bhl:Front rootT393 vT393 tT393bhl 138 28 40:=
front93 [] (by decide +kernel)
theorem gT393bhl:Back rootT393 tT393bhl 48 2 27:=
back93 [5,8,11,14,16,18,20,21,23,24,26] (by decide +kernel)
def tT393bhh:Shape:= ⟨2865873228782361600,52843565323871078400,82554520826365516800⟩
theorem fT393bhh:Front rootT393 vT393 tT393bhh 138 41 53:=
front93 [47,50] (by decide +kernel)
theorem gT393bhh:Back rootT393 tT393bhh 48 2 14:=
back93 [5,8,11] (by decide +kernel)
theorem checkT393 (ha:Ray a):PairCheck rootT393 vT393 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT393 139 55 z ≤ dot vT393 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 139 at hb
  change x.j + y.j ≤ 55 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT393a :x.j ≤ 27
    · by_cases hT393al :x.j ≤ 14
      · exact pair fT393all gT393all hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT393alh gT393alh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT393ah :x.j ≤ 40
      · exact pair fT393ahl gT393ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT393ahh gT393ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT393b :x.j ≤ 27
    · by_cases hT393bl :x.j ≤ 14
      · by_cases hT393bll :x.j ≤ 8
        · exact pair fT393blll gT393blll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · exact pair fT393bllh gT393bllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT393blh gT393blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT393bh :x.j ≤ 40
      · exact pair fT393bhl gT393bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT393bhh gT393bhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT393:Packing rootT393 vT393:=
  ⟨checkT393 (Or.inl rfl),checkT393 (Or.inr (Or.inl rfl)),checkT393 (Or.inr (Or.inr rfl))⟩
def Ypd:Pass86.Tag:=⟨rootT393,vT393,by decide,by decide,packT393⟩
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
def vT394:Shape:= ⟨527242948267907174400,3120759215375002675200,67455140607219456000⟩
def rootT394:Shape:= ⟨130,50,15⟩
def tT394al:Shape:= ⟨10744616949412290560,114102664727896739840,167794112158538803200⟩
theorem fT394al:Front rootT394 vT394 tT394al 90 2 25:=
front93 [7,13] (by decide +kernel)
theorem gT394al:Back rootT394 tT394al 99 2 48:=
back93 [4,5,6,7,10,13,16,19,22,25,28,31,34,37,38,39,40,41,42,43,44,45,46] (by decide +kernel)
def tT394ah:Shape:= ⟨5730710763630451200,140207379072021504000,217935048236287795200⟩
theorem fT394ah:Front rootT394 vT394 tT394ah 90 26 48:=
front93 [31,37,43] (by decide +kernel)
theorem gT394ah:Back rootT394 tT394ah 129 2 24:=
back93 [4,5,6,7,10,13,16,19,22,23] (by decide +kernel)
def tT394bl:Shape:= ⟨10744616949412290560,65854178338431262720,93684315578318653440⟩
theorem fT394bl:Front rootT394 vT394 tT394bl 129 2 25:=
front93 [7,13] (by decide +kernel)
theorem gT394bl:Back rootT394 tT394bl 39 2 48:=
back93 [4,7,13,19,25,31,37,40,43,44,45,46] (by decide +kernel)
def tT394bh:Shape:= ⟨5730710763630451200,47004506000162803200,68138486203246598400⟩
theorem fT394bh:Front rootT394 vT394 tT394bh 129 26 48:=
front93 [37,43] (by decide +kernel)
theorem gT394bh:Back rootT394 tT394bh 39 2 24:=
back93 [4,5,6,7,10,13,16,17,18,19,20,21,22,23] (by decide +kernel)
theorem checkT394 (ha:Ray a):PairCheck rootT394 vT394 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT394 130 50 z ≤ dot vT394 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 130 at hb
  change x.j + y.j ≤ 50 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT394a :x.j ≤ 25
    · exact pair fT394al gT394al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT394ah gT394ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT394b :x.j ≤ 25
    · exact pair fT394bl gT394bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT394bh gT394bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT394:Packing rootT394 vT394:=
  ⟨checkT394 (Or.inl rfl),checkT394 (Or.inr (Or.inl rfl)),checkT394 (Or.inr (Or.inr rfl))⟩
def Ype:Pass86.Tag:=⟨rootT394,vT394,by decide,by decide,packT394⟩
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
def vT395:Shape:= ⟨573201118408555008000,3692074730817818880000,51671951895287808000⟩
def rootT395:Shape:= ⟨148,52,16⟩
def tT395all:Shape:= ⟨9312054722513675816,104584209086565013662,156094560407064038400⟩
theorem fT395all:Front rootT395 vT395 tT395all 90 2 14:=
front93 [] (by decide +kernel)
theorem gT395all:Back rootT395 tT395all 92 2 39:=
back93 [4,5,6,8,9,11,14,16,20,23,25,28,30,32,33,35,37,38] (by decide +kernel)
def tT395alh:Shape:= ⟨8595777129542272000,120275895720300390400,186179122053713433600⟩
theorem fT395alh:Front rootT395 vT395 tT395alh 90 15 26:=
front93 [] (by decide +kernel)
theorem gT395alh:Back rootT395 tT395alh 110 2 37:=
back93 [4,5,6,8,10,13,15,17,19,22,24,26,28,29,30,31,32,33,35] (by decide +kernel)
def tT395ah:Shape:= ⟨5730710763630451200,158542994303114803200,246348245347012224000⟩
theorem fT395ah:Front rootT395 vT395 tT395ah 90 27 50:=
front93 [38,44,47] (by decide +kernel)
theorem gT395ah:Back rootT395 tT395ah 146 2 25:=
back93 [4,5,6,7,10,13,16,19,22,23,24] (by decide +kernel)
def tT395blllll:Shape:= ⟨10744616949412290560,74113072653078671360,106110712994594017280⟩
theorem fT395blllll:Front rootT395 vT395 tT395blllll 147 2 3:=
front93 [] (by decide +kernel)
theorem gT395blllll:Back rootT395 tT395blllll 57 2 46:=
back93 [4,7,10,13,16,19,22,24,27,30,35,38,41,44] (by decide +kernel)
def tT395bllllh:Shape:= ⟨11460900703220025600,75528349301077612800,107851781180295408000⟩
theorem fT395bllllh:Front rootT395 vT395 tT395bllllh 147 4 5:=
front93 [] (by decide +kernel)
theorem gT395bllllh:Back rootT395 tT395bllllh 57 2 48:=
back93 [4,7,10,13,16,19,22,25,28,31,34,37,40,43,44,45,46,47] (by decide +kernel)
def tT395blllh:Shape:= ⟨10744616949412290560,74113072653078671360,106110712994594017280⟩
theorem fT395blllh:Front rootT395 vT395 tT395blllh 147 6 8:=
front93 [] (by decide +kernel)
theorem gT395blllh:Back rootT395 tT395blllh 57 2 46:=
back93 [4,7,10,13,16,19,22,24,27,30,35,38,41,44] (by decide +kernel)
def tT395bllh:Shape:= ⟨10028334830112153600,72695564666550089143,104369683399471959772⟩
theorem fT395bllh:Front rootT395 vT395 tT395bllh 147 9 14:=
front93 [] (by decide +kernel)
theorem gT395bllh:Back rootT395 tT395bllh 57 2 43:=
back93 [4,7,10,12,17,20,22,25,28,31,33,35,36,38,41] (by decide +kernel)
def tT395blh:Shape:= ⟨8595777129542272000,69851623339374361600,100887778571545177600⟩
theorem fT395blh:Front rootT395 vT395 tT395blh 147 15 26:=
front93 [] (by decide +kernel)
theorem gT395blh:Back rootT395 tT395blh 57 2 37:=
back93 [4,6,8,10,13,15,17,19,22,24,26,28,31,32,33,35] (by decide +kernel)
def tT395bhl:Shape:= ⟨5730710763630451200,64096800529133683200,97596801649690214400⟩
theorem fT395bhl:Front rootT395 vT395 tT395bhl 147 27 38:=
front93 [] (by decide +kernel)
theorem gT395bhl:Back rootT395 tT395bhl 57 2 25:=
back93 [4,5,6,7,10,13,16,17,18,19,20,21,22,23,24] (by decide +kernel)
def tT395bhhl:Shape:= ⟨2865873228782361600,62550655740332236800,97596801649690214400⟩
theorem fT395bhhl:Front rootT395 vT395 tT395bhhl 147 39 44:=
front93 [] (by decide +kernel)
theorem gT395bhhl:Back rootT395 tT395bhhl 57 2 13:=
back93 [4,5,6,7,8,9,10,11,12] (by decide +kernel)
def tT395bhhhl:Shape:= ⟨1433969331251712000,62550655740332236800,97596801649690214400⟩
theorem fT395bhhhl:Front rootT395 vT395 tT395bhhhl 147 45 47:=
front93 [] (by decide +kernel)
theorem gT395bhhhl:Back rootT395 tT395bhhhl 57 2 7:=
back93 [4,5,6] (by decide +kernel)
def tT395bhhhhlla:Shape:= ⟨979771007352268800,62550655740332236800,97596801649690214400⟩
theorem fT395bhhhhlla:Front rootT395 vT395 tT395bhhhhlla 119 48 48:=
front93 [] (by decide +kernel)
theorem gT395bhhhhlla:Back rootT395 tT395bhhhhlla 57 2 4:=
back93 [] (by decide +kernel)
def tT395bhhhhllb:Shape:= ⟨979771007352268800,31272253287290726400,49127230107866188800⟩
theorem fT395bhhhhllb:Front rootT395 vT395 tT395bhhhhllb 147 48 48:=
front93 [] (by decide +kernel)
theorem gT395bhhhhllb:Back rootT395 tT395bhhhhllb 28 2 4:=
back93 [] (by decide +kernel)
def tT395bhhhhlh:Shape:= ⟨979771007352268800,62550655740332236800,97596801649690214400⟩
theorem fT395bhhhhlh:Front rootT395 vT395 tT395bhhhhlh 147 49 49:=
front93 [] (by decide +kernel)
theorem gT395bhhhhlh:Back rootT395 tT395bhhhhlh 57 2 3:=
back93 [] (by decide +kernel)
def tT395bhhhhh:Shape:= ⟨979771007352268800,62550655740332236800,97596801649690214400⟩
theorem fT395bhhhhh:Front rootT395 vT395 tT395bhhhhh 147 50 50:=
front93 [] (by decide +kernel)
theorem gT395bhhhhh:Back rootT395 tT395bhhhhh 57 2 2:=
back93 [] (by decide +kernel)
theorem checkT395 (ha:Ray a):PairCheck rootT395 vT395 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT395 148 52 z ≤ dot vT395 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 148 at hb
  change x.j + y.j ≤ 52 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT395a :x.j ≤ 26
    · by_cases hT395al :x.j ≤ 14
      · exact pair fT395all gT395all hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT395alh gT395alh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT395ah gT395ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT395b :x.j ≤ 26
    · by_cases hT395bl :x.j ≤ 14
      · by_cases hT395bll :x.j ≤ 8
        · by_cases hT395blll :x.j ≤ 5
          · by_cases hT395bllll :x.j ≤ 3
            · exact pair fT395blllll gT395blllll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
            · exact pair fT395bllllh gT395bllllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
          · exact pair fT395blllh gT395blllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · exact pair fT395bllh gT395bllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT395blh gT395blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT395bh :x.j ≤ 38
      · exact pair fT395bhl gT395bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · by_cases hT395bhh :x.j ≤ 44
        · exact pair fT395bhhl gT395bhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · by_cases hT395bhhh :x.j ≤ 47
          · exact pair fT395bhhhl gT395bhhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
          · by_cases hT395bhhhh :x.j ≤ 49
            · by_cases hT395bhhhhl :x.j ≤ 48
              · by_cases hT395bhhhhll :x.b ≤ 119
                · exact pair fT395bhhhhlla gT395bhhhhlla hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
                · exact pair fT395bhhhhllb gT395bhhhhllb hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
              · exact pair fT395bhhhhlh gT395bhhhhlh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
            · exact pair fT395bhhhhh gT395bhhhhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT395:Packing rootT395 vT395:=
  ⟨checkT395 (Or.inl rfl),checkT395 (Or.inr (Or.inl rfl)),checkT395 (Or.inr (Or.inr rfl))⟩
def Ypf:Pass86.Tag:=⟨rootT395,vT395,by decide,by decide,packT395⟩
end
end Koala6979.Solve12.Packs
