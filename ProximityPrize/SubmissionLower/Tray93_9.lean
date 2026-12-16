import ProximityPrize.SubmissionLower.Tray93_1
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
def vT81:Shape:= ⟨803131929706738176000,3522374356554854092800,41001641207108812800⟩
def rootT81:Shape:= ⟨115,61,19⟩
def tT81al:Shape:= ⟨12893472024686557867,118363778026223325867,171502817899711505067⟩
theorem fT81al:Front rootT81 vT81 tT81al 90 2 30:=
front93 [9,16,23] (by decide +kernel)
theorem gT81al:Back rootT81 tT81al 99 2 54:=
back93 [5,8,10,12,14,15,19,22,25,28,32,35,38,41,43,45,47,48,50,51,53] (by decide +kernel)
def tT81ahl:Shape:= ⟨7163232505033175040,124028895044586240000,192864580197413299200⟩
theorem fT81ahl:Front rootT81 vT81 tT81ahl 90 31 45:=
front93 [38] (by decide +kernel)
theorem gT81ahl:Back rootT81 tT81ahl 114 2 30:=
back93 [5,7,9,11,13,16,20,23,25,26,27,29] (by decide +kernel)
def tT81ahh:Shape:= ⟨3582031125505044480,124028895044586240000,192864580197413299200⟩
theorem fT81ahh:Front rootT81 vT81 tT81ahh 90 46 59:=
front93 [52,56] (by decide +kernel)
theorem gT81ahh:Back rootT81 tT81ahh 114 2 15:=
back93 [5,8,10,12,14] (by decide +kernel)
def tT81bll:Shape:= ⟨11460900703220025600,70125259891088832000,99723819503891059200⟩
theorem fT81bll:Front rootT81 vT81 tT81bll 114 2 16:=
front93 [] (by decide +kernel)
theorem gT81bll:Back rootT81 tT81bll 24 2 48:=
back93 [4,7,13,25,31,37,43,46,47] (by decide +kernel)
def tT81blh:Shape:= ⟨10028334830112153600,61582204858213346743,87644755305081940115⟩
theorem fT81blh:Front rootT81 vT81 tT81blh 114 17 30:=
front93 [] (by decide +kernel)
theorem gT81blh:Back rootT81 tT81blh 24 2 44:=
back93 [4,7,12,23,29,34,37,39,41,42] (by decide +kernel)
def tT81bhl:Shape:= ⟨7163232505033175040,44480040096376135680,63485612649506165760⟩
theorem fT81bhl:Front rootT81 vT81 tT81bhl 114 31 45:=
front93 [] (by decide +kernel)
theorem gT81bhl:Back rootT81 tT81bhl 24 2 30:=
back93 [5,9,16,23,25,27,29] (by decide +kernel)
def tT81bhh:Shape:= ⟨3582031125505044480,28389475912071659520,42441771964166323200⟩
theorem fT81bhh:Front rootT81 vT81 tT81bhh 114 46 59:=
front93 [52,56] (by decide +kernel)
theorem gT81bhh:Back rootT81 tT81bhh 24 2 15:=
back93 [5,8,10,11,12,14] (by decide +kernel)
theorem checkT81 (ha:Ray a):PairCheck rootT81 vT81 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT81 115 61 z ≤ dot vT81 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 115 at hb
  change x.j + y.j ≤ 61 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT81a :x.j ≤ 30
    · exact pair fT81al gT81al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT81ah :x.j ≤ 45
      · exact pair fT81ahl gT81ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT81ahh gT81ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT81b :x.j ≤ 30
    · by_cases hT81bl :x.j ≤ 16
      · exact pair fT81bll gT81bll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT81blh gT81blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT81bh :x.j ≤ 45
      · exact pair fT81bhl gT81bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT81bhh gT81bhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT81:Packing rootT81 vT81:=
  ⟨checkT81 (Or.inl rfl),checkT81 (Or.inr (Or.inl rfl)),checkT81 (Or.inr (Or.inr rfl))⟩
def Ydd:Pass86.Tag:=⟨rootT81,vT81,by decide,by decide,packT81⟩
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
def vT82:Shape:= ⟨670502023064976384000,4137569228625716275200,75754274591771596800⟩
def rootT82:Shape:= ⟨153,56,17⟩
def tT82al:Shape:= ⟨12177185803092841412,132185484026248595577,194535944733338265600⟩
theorem fT82al:Front rootT82 vT82 tT82al 90 2 28:=
front93 [8,15] (by decide +kernel)
theorem gT82al:Back rootT82 tT82al 115 2 52:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,43,44,45,46,47,48,49,50,51] (by decide +kernel)
def tT82ah:Shape:= ⟨6446967820480750934,165014387914088908800,256376432562562022400⟩
theorem fT82ah:Front rootT82 vT82 tT82ah 90 29 54:=
front93 [41,48] (by decide +kernel)
theorem gT82ah:Back rootT82 tT82ah 152 2 27:=
back93 [5,8,11,14,16,18,20,21,23,24,26] (by decide +kernel)
def tT82bl:Shape:= ⟨12177185803092841412,81704175932211067483,116755834851302960189⟩
theorem fT82bl:Front rootT82 vT82 tT82bl 152 2 28:=
front93 [8,15] (by decide +kernel)
theorem gT82bl:Back rootT82 tT82bl 62 2 54:=
back93 [5,8,10,12,15,19,22,25,28,32,35,38,41,43,45,47,48,50,51] (by decide +kernel)
def tT82bh:Shape:= ⟨6446967820480750934,70299431043500373334,105953624329315046400⟩
theorem fT82bh:Front rootT82 vT82 tT82bh 152 29 54:=
front93 [41,45,48,50,51] (by decide +kernel)
theorem gT82bh:Back rootT82 tT82bh 62 2 27:=
back93 [5,8,11,14,16,18,20,21,23,24,26] (by decide +kernel)
theorem checkT82 (ha:Ray a):PairCheck rootT82 vT82 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT82 153 56 z ≤ dot vT82 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 153 at hb
  change x.j + y.j ≤ 56 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT82a :x.j ≤ 28
    · exact pair fT82al gT82al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT82ah gT82ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT82b :x.j ≤ 28
    · exact pair fT82bl gT82bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT82bh gT82bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT82:Packing rootT82 vT82:=
  ⟨checkT82 (Or.inl rfl),checkT82 (Or.inr (Or.inl rfl)),checkT82 (Or.inr (Or.inr rfl))⟩
def Yde:Pass86.Tag:=⟨rootT82,vT82,by decide,by decide,packT82⟩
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
def vT83:Shape:= ⟨695901692145312460800,3957552667230453964800,96428027050313932800⟩
def rootT83:Shape:= ⟨143,57,17⟩
def tT83al:Shape:= ⟨12177185803092841412,127423096470207319342,186179122053713433600⟩
theorem fT83al:Front rootT83 vT83 tT83al 90 2 28:=
front93 [8,15] (by decide +kernel)
theorem gT83al:Back rootT83 tT83al 110 2 52:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,43,46,47,48,49,50,51] (by decide +kernel)
def tT83ah:Shape:= ⟨6446967820480750934,154228731895798732800,239662787203312358400⟩
theorem fT83ah:Front rootT83 vT83 tT83ah 90 29 55:=
front93 [35,42,49] (by decide +kernel)
theorem gT83ah:Back rootT83 tT83ah 142 2 28:=
back93 [5,8,10,12,14,15,17,19,22,25,26,27] (by decide +kernel)
def tT83b:Shape:= ⟨12177185803092841412,74395606915167292236,105763277025504623436⟩
theorem fT83b:Front rootT83 vT83 tT83b 142 2 55:=
front93 [8,15,28,35,42,46,49,50,51,52] (by decide +kernel)
theorem gT83b:Back rootT83 tT83b 52 2 55:=
back93 [5,8,10,12,15,19,22,28,35,39,42,46,49,50,51,52,54] (by decide +kernel)
theorem checkT83 (ha:Ray a):PairCheck rootT83 vT83 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT83 143 57 z ≤ dot vT83 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 143 at hb
  change x.j + y.j ≤ 57 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT83a :x.j ≤ 28
    · exact pair fT83al gT83al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT83ah gT83ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fT83b gT83b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT83:Packing rootT83 vT83:=
  ⟨checkT83 (Or.inl rfl),checkT83 (Or.inr (Or.inl rfl)),checkT83 (Or.inr (Or.inr rfl))⟩
def Ydf:Pass86.Tag:=⟨rootT83,vT83,by decide,by decide,packT83⟩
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
def vT84:Shape:= ⟨695901692145312460800,3931930699641212774400,95934030856615526400⟩
def rootT84:Shape:= ⟨142,57,17⟩
def tT84al:Shape:= ⟨12177185803092841412,127423096470207319342,186179122053713433600⟩
theorem fT84al:Front rootT84 vT84 tT84al 90 2 28:=
front93 [8,15] (by decide +kernel)
theorem gT84al:Back rootT84 tT84al 110 2 52:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,43,46,47,48,49,50,51] (by decide +kernel)
def tT84ah:Shape:= ⟨6446967820480750934,153150166293969715200,237991422667387392000⟩
theorem fT84ah:Front rootT84 vT84 tT84ah 90 29 55:=
front93 [35,42,49] (by decide +kernel)
theorem gT84ah:Back rootT84 tT84ah 141 2 28:=
back93 [5,8,10,12,14,15,17,19,22,25,26,27] (by decide +kernel)
def tT84b:Shape:= ⟨12177185803092841412,74395606915167292236,105763277025504623436⟩
theorem fT84b:Front rootT84 vT84 tT84b 141 2 55:=
front93 [8,15,28,35,42,46,49,50,51,52] (by decide +kernel)
theorem gT84b:Back rootT84 tT84b 51 2 55:=
back93 [5,8,12,15,19,22,28,35,39,42,46,49,50,51,52,54] (by decide +kernel)
theorem checkT84 (ha:Ray a):PairCheck rootT84 vT84 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT84 142 57 z ≤ dot vT84 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 142 at hb
  change x.j + y.j ≤ 57 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT84a :x.j ≤ 28
    · exact pair fT84al gT84al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT84ah gT84ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fT84b gT84b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT84:Packing rootT84 vT84:=
  ⟨checkT84 (Or.inl rfl),checkT84 (Or.inr (Or.inl rfl)),checkT84 (Or.inr (Or.inr rfl))⟩
def Ydg:Pass86.Tag:=⟨rootT84,vT84,by decide,by decide,packT84⟩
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
def vT85:Shape:= ⟨803131929706738176000,4046735488921078118400,46633194070314393600⟩
def rootT85:Shape:= ⟨134,61,19⟩
def tT85al:Shape:= ⟨12893472024686557867,127889987999013085867,185828725114789649067⟩
theorem fT85al:Front rootT85 vT85 tT85al 90 2 30:=
front93 [9,16] (by decide +kernel)
theorem gT85al:Back rootT85 tT85al 109 2 54:=
back93 [5,8,10,12,14,15,19,22,25,28,32,35,38,41,43,45,47,48,50,51,53] (by decide +kernel)
def tT85ahl:Shape:= ⟨7163232505033175040,142364510275679539200,221277777308137728000⟩
theorem fT85ahl:Front rootT85 vT85 tT85ahl 90 31 45:=
front93 [38] (by decide +kernel)
theorem gT85ahl:Back rootT85 tT85ahl 131 2 30:=
back93 [5,7,9,11,13,16,20,23,25,27,29] (by decide +kernel)
def tT85ahh:Shape:= ⟨3582031125505044480,144521641479337574400,224620506379987660800⟩
theorem fT85ahh:Front rootT85 vT85 tT85ahh 90 46 59:=
front93 [52,56] (by decide +kernel)
theorem gT85ahh:Back rootT85 tT85ahh 133 2 15:=
back93 [5,8,10,12,14] (by decide +kernel)
def tT85bll:Shape:= ⟨12893472024686557867,78665341832096494934,111802695877152486400⟩
theorem fT85bll:Front rootT85 vT85 tT85bll 133 2 16:=
front93 [9] (by decide +kernel)
theorem gT85bll:Back rootT85 tT85bll 43 2 54:=
back93 [5,8,12,15,22,28,41,45,48,51,53] (by decide +kernel)
def tT85blh:Shape:= ⟨10028334830112153600,61582204858213346743,87644755305081940115⟩
theorem fT85blh:Front rootT85 vT85 tT85blh 133 17 30:=
front93 [] (by decide +kernel)
theorem gT85blh:Back rootT85 tT85blh 43 2 44:=
back93 [4,7,10,12,15,18,23,29,34,37,39,41,42] (by decide +kernel)
def tT85bhl:Shape:= ⟨7163232505033175040,53680457089921075200,77349908662340782080⟩
theorem fT85bhl:Front rootT85 vT85 tT85bhl 133 31 45:=
front93 [] (by decide +kernel)
theorem gT85bhl:Back rootT85 tT85bhl 43 2 30:=
back93 [5,7,9,11,13,16,20,23,25,26,27,29] (by decide +kernel)
def tT85bhh:Shape:= ⟨3582031125505044480,47450737314725990400,74197698146740684800⟩
theorem fT85bhh:Front rootT85 vT85 tT85bhh 133 46 59:=
front93 [52,56] (by decide +kernel)
theorem gT85bhh:Back rootT85 tT85bhh 43 2 15:=
back93 [5,8,10,11,12,14] (by decide +kernel)
theorem checkT85 (ha:Ray a):PairCheck rootT85 vT85 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT85 134 61 z ≤ dot vT85 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 134 at hb
  change x.j + y.j ≤ 61 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT85a :x.j ≤ 30
    · exact pair fT85al gT85al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT85ah :x.j ≤ 45
      · exact pair fT85ahl gT85ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT85ahh gT85ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT85b :x.j ≤ 30
    · by_cases hT85bl :x.j ≤ 16
      · exact pair fT85bll gT85bll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT85blh gT85blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT85bh :x.j ≤ 45
      · exact pair fT85bhl gT85bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT85bhh gT85bhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT85:Packing rootT85 vT85:=
  ⟨checkT85 (Or.inl rfl),checkT85 (Or.inr (Or.inl rfl)),checkT85 (Or.inr (Or.inr rfl))⟩
def Ydh:Pass86.Tag:=⟨rootT85,vT85,by decide,by decide,packT85⟩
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
def vT86:Shape:= ⟨775410476692817203200,3955341990112619673600,91488065113329868800⟩
def rootT86:Shape:= ⟨134,60,18⟩
def tT86al:Shape:= ⟨12893472024686557867,127889987999013085867,185828725114789649067⟩
theorem fT86al:Front rootT86 vT86 tT86al 90 2 30:=
front93 [9,16] (by decide +kernel)
theorem gT86al:Back rootT86 tT86al 109 2 54:=
back93 [5,8,10,12,14,15,19,22,25,28,32,35,38,41,43,45,47,48,50,51,53] (by decide +kernel)
def tT86ah:Shape:= ⟨6446967820480750934,144521641479337574400,224620506379987660800⟩
theorem fT86ah:Front rootT86 vT86 tT86ah 90 31 58:=
front93 [37,44,51] (by decide +kernel)
theorem gT86ah:Back rootT86 tT86ah 133 2 29:=
back93 [5,8,10,12,14,15,17,19,22,26] (by decide +kernel)
def tT86b:Shape:= ⟨12893472024686557867,78665341832096494934,111802695877152486400⟩
theorem fT86b:Front rootT86 vT86 tT86b 133 2 58:=
front93 [9,16,30,37,44,48,51,53,55] (by decide +kernel)
theorem gT86b:Back rootT86 tT86b 43 2 58:=
back93 [5,9,16,23,30,37,44,48,51,53,55,57] (by decide +kernel)
theorem checkT86 (ha:Ray a):PairCheck rootT86 vT86 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT86 134 60 z ≤ dot vT86 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 134 at hb
  change x.j + y.j ≤ 60 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT86a :x.j ≤ 30
    · exact pair fT86al gT86al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT86ah gT86ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fT86b gT86b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT86:Packing rootT86 vT86:=
  ⟨checkT86 (Or.inl rfl),checkT86 (Or.inr (Or.inl rfl)),checkT86 (Or.inr (Or.inr rfl))⟩
def Ydi:Pass86.Tag:=⟨rootT86,vT86,by decide,by decide,packT86⟩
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
def vT87:Shape:= ⟨722190554768511590400,3686904142155959040000,45447603993850060800⟩
def rootT87:Shape:= ⟨129,58,18⟩
def tT87al:Shape:= ⟨12177185803092841412,122660708914166043106,178357236712832906542⟩
theorem fT87al:Front rootT87 vT87 tT87al 90 2 29:=
front93 [8,15] (by decide +kernel)
theorem gT87al:Back rootT87 tT87al 105 2 53:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,44,47,50] (by decide +kernel)
def tT87ah:Shape:= ⟨6446967820480750934,139128813470192486400,216263683700362828800⟩
theorem fT87ah:Front rootT87 vT87 tT87ah 90 30 56:=
front93 [36,43,50,53] (by decide +kernel)
theorem gT87ah:Back rootT87 tT87ah 128 2 28:=
back93 [5,8,10,12,14,15,17,19,22,25,26,27] (by decide +kernel)
def tT87bll:Shape:= ⟨12177185803092841412,74395606915167292236,105763277025504623436⟩
theorem fT87bll:Front rootT87 vT87 tT87bll 128 2 15:=
front93 [8] (by decide +kernel)
theorem gT87bll:Back rootT87 tT87bll 38 2 51:=
back93 [5,8,14,20,26,33,39,45,48,50] (by decide +kernel)
def tT87blh:Shape:= ⟨10028334830112153600,61582204858213346743,87644755305081940115⟩
theorem fT87blh:Front rootT87 vT87 tT87blh 128 16 29:=
front93 [] (by decide +kernel)
theorem gT87blh:Back rootT87 tT87blh 38 2 42:=
back93 [4,7,10,12,17,22,27,32,37,40,41] (by decide +kernel)
def tT87bh:Shape:= ⟨6446967820480750934,47495069425659016534,68446334512395298134⟩
theorem fT87bh:Front rootT87 vT87 tT87bh 128 30 56:=
front93 [43,50,53] (by decide +kernel)
theorem gT87bh:Back rootT87 tT87bh 38 2 28:=
back93 [5,8,10,12,14,15,17,19,22,23,24,25,26,27] (by decide +kernel)
theorem checkT87 (ha:Ray a):PairCheck rootT87 vT87 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT87 129 58 z ≤ dot vT87 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 129 at hb
  change x.j + y.j ≤ 58 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT87a :x.j ≤ 29
    · exact pair fT87al gT87al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT87ah gT87ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT87b :x.j ≤ 29
    · by_cases hT87bl :x.j ≤ 15
      · exact pair fT87bll gT87bll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT87blh gT87blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT87bh gT87bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT87:Packing rootT87 vT87:=
  ⟨checkT87 (Or.inl rfl),checkT87 (Or.inr (Or.inl rfl)),checkT87 (Or.inr (Or.inr rfl))⟩
def Ydj:Pass86.Tag:=⟨rootT87,vT87,by decide,by decide,packT87⟩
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
def vT88:Shape:= ⟨803131929706738176000,3632766173895111782400,42187231283573145600⟩
def rootT88:Shape:= ⟨119,61,19⟩
def tT88al:Shape:= ⟨12893472024686557867,120269020020781277867,174367999342727133867⟩
theorem fT88al:Front rootT88 vT88 tT88al 90 2 30:=
front93 [9,16,23] (by decide +kernel)
theorem gT88al:Back rootT88 tT88al 101 2 54:=
back93 [5,8,10,12,14,15,19,22,25,28,32,35,38,41,43,45,47,48,50,51,53] (by decide +kernel)
def tT88ahl:Shape:= ⟨7163232505033175040,128343157451902310400,199550038341113164800⟩
theorem fT88ahl:Front rootT88 vT88 tT88ahl 90 31 45:=
front93 [38] (by decide +kernel)
theorem gT88ahl:Back rootT88 tT88ahl 118 2 30:=
back93 [5,7,9,11,13,16,20,23,25,27,29] (by decide +kernel)
def tT88ahh:Shape:= ⟨3582031125505044480,128343157451902310400,199550038341113164800⟩
theorem fT88ahh:Front rootT88 vT88 tT88ahh 90 46 59:=
front93 [52,56] (by decide +kernel)
theorem gT88ahh:Back rootT88 tT88ahh 118 2 15:=
back93 [5,8,10,12,14] (by decide +kernel)
def tT88bll:Shape:= ⟨11460900703220025600,70125259891088832000,99723819503891059200⟩
theorem fT88bll:Front rootT88 vT88 tT88bll 118 2 16:=
front93 [] (by decide +kernel)
theorem gT88bll:Back rootT88 tT88bll 28 2 49:=
back93 [4,7,13,25,31,37,43,46,47,48] (by decide +kernel)
def tT88blh:Shape:= ⟨10028334830112153600,61582204858213346743,87644755305081940115⟩
theorem fT88blh:Front rootT88 vT88 tT88blh 118 17 30:=
front93 [] (by decide +kernel)
theorem gT88blh:Back rootT88 tT88blh 28 2 44:=
back93 [4,7,12,23,29,34,37,39,41,42] (by decide +kernel)
def tT88bhl:Shape:= ⟨7163232505033175040,44480040096376135680,63485612649506165760⟩
theorem fT88bhl:Front rootT88 vT88 tT88bhl 118 31 45:=
front93 [] (by decide +kernel)
theorem gT88bhl:Back rootT88 tT88bhl 28 2 30:=
back93 [5,7,9,13,16,23,25,27,29] (by decide +kernel)
def tT88bhh:Shape:= ⟨3582031125505044480,32174591563884134400,49127230107866188800⟩
theorem fT88bhh:Front rootT88 vT88 tT88bhh 118 46 59:=
front93 [52,56] (by decide +kernel)
theorem gT88bhh:Back rootT88 tT88bhh 28 2 15:=
back93 [5,8,10,11,12,14] (by decide +kernel)
theorem checkT88 (ha:Ray a):PairCheck rootT88 vT88 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT88 119 61 z ≤ dot vT88 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 119 at hb
  change x.j + y.j ≤ 61 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT88a :x.j ≤ 30
    · exact pair fT88al gT88al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT88ah :x.j ≤ 45
      · exact pair fT88ahl gT88ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT88ahh gT88ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT88b :x.j ≤ 30
    · by_cases hT88bl :x.j ≤ 16
      · exact pair fT88bll gT88bll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT88blh gT88blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT88bh :x.j ≤ 45
      · exact pair fT88bhl gT88bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT88bhh gT88bhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT88:Packing rootT88 vT88:=
  ⟨checkT88 (Or.inl rfl),checkT88 (Or.inr (Or.inl rfl)),checkT88 (Or.inr (Or.inr rfl))⟩
def Ydk:Pass86.Tag:=⟨rootT88,vT88,by decide,by decide,packT88⟩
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
def vT89:Shape:= ⟨748578217221759283200,3753820118947739443200,65874353181590476800⟩
def rootT89:Shape:= ⟨129,59,18⟩
def tT89al:Shape:= ⟨12177185803092841412,122660708914166043106,178357236712832906542⟩
theorem fT89al:Front rootT89 vT89 tT89al 90 2 29:=
front93 [8,15] (by decide +kernel)
theorem gT89al:Back rootT89 tT89al 105 2 53:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,44,47,50] (by decide +kernel)
def tT89ah:Shape:= ⟨6446967820480750934,139128813470192486400,216263683700362828800⟩
theorem fT89ah:Front rootT89 vT89 tT89ah 90 30 57:=
front93 [36,43,50] (by decide +kernel)
theorem gT89ah:Back rootT89 tT89ah 128 2 29:=
back93 [5,8,10,12,14,15,17,19,22,26] (by decide +kernel)
def tT89bl:Shape:= ⟨12893472024686557867,78665341832096494934,111802695877152486400⟩
theorem fT89bl:Front rootT89 vT89 tT89bl 128 2 29:=
front93 [8,15] (by decide +kernel)
theorem gT89bl:Back rootT89 tT89bl 38 2 57:=
back93 [5,8,15,22,29,36,43,50,52,53,54] (by decide +kernel)
def tT89bh:Shape:= ⟨6446967820480750934,47495069425659016534,68446334512395298134⟩
theorem fT89bh:Front rootT89 vT89 tT89bh 128 30 57:=
front93 [43,50,52,54] (by decide +kernel)
theorem gT89bh:Back rootT89 tT89bh 38 2 29:=
back93 [5,8,10,12,14,15,17,19,22,23,24,26] (by decide +kernel)
theorem checkT89 (ha:Ray a):PairCheck rootT89 vT89 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT89 129 59 z ≤ dot vT89 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 129 at hb
  change x.j + y.j ≤ 59 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT89a :x.j ≤ 29
    · exact pair fT89al gT89al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT89ah gT89ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT89b :x.j ≤ 29
    · exact pair fT89bl gT89bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT89bh gT89bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT89:Packing rootT89 vT89:=
  ⟨checkT89 (Or.inl rfl),checkT89 (Or.inr (Or.inl rfl)),checkT89 (Or.inr (Or.inr rfl))⟩
def Ydl:Pass86.Tag:=⟨rootT89,vT89,by decide,by decide,packT89⟩
end
end Koala6979.Solve12.Packs
