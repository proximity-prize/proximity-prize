import ProximityPrize.SubmissionLower.Tray93_31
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
