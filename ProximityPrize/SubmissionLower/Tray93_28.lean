import ProximityPrize.SubmissionLower.Tray93_20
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
def vT252:Shape:= ⟨695901692145312460800,3470735283034871347200,87042099370044211200⟩
def rootT252:Shape:= ⟨124,57,17⟩
def tT252al:Shape:= ⟨12177185803092841412,118850798869333022118,172626873748969655718⟩
theorem fT252al:Front rootT252 vT252 tT252al 90 2 28:=
front93 [8,15] (by decide +kernel)
theorem gT252al:Back rootT252 tT252al 101 2 52:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,43,44,45,46,47,48,49,50,51] (by decide +kernel)
def tT252ah:Shape:= ⟨6446967820480750934,133735985461047398400,207906861020737996800⟩
theorem fT252ah:Front rootT252 vT252 tT252ah 90 29 55:=
front93 [35,42,49] (by decide +kernel)
theorem gT252ah:Back rootT252 tT252ah 123 2 28:=
back93 [5,8,10,12,14,15,17,19,22,25,26,27] (by decide +kernel)
def tT252b:Shape:= ⟨12177185803092841412,74395606915167292236,105763277025504623436⟩
theorem fT252b:Front rootT252 vT252 tT252b 123 2 55:=
front93 [8,15,28,35,42,46,49,50,51,52] (by decide +kernel)
theorem gT252b:Back rootT252 tT252b 33 2 55:=
back93 [5,8,15,28,35,42,46,49,50,51,52,54] (by decide +kernel)
theorem checkT252 (ha:Ray a):PairCheck rootT252 vT252 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT252 124 57 z ≤ dot vT252 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 124 at hb
  change x.j + y.j ≤ 57 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT252a :x.j ≤ 28
    · exact pair fT252al gT252al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT252ah gT252ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fT252b gT252b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT252:Packing rootT252 vT252:=
  ⟨checkT252 (Or.inl rfl),checkT252 (Or.inr (Or.inl rfl)),checkT252 (Or.inr (Or.inr rfl))⟩
def Yjs:Pass86.Tag:=⟨rootT252,vT252,by decide,by decide,packT252⟩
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
def vT253:Shape:= ⟨722190554768511590400,3346754410879505510400,41594436245340979200⟩
def rootT253:Shape:= ⟨116,58,18⟩
def tT253al:Shape:= ⟨12177185803092841412,115993366335708256377,168329101526072217600⟩
theorem fT253al:Front rootT253 vT253 tT253al 90 2 29:=
front93 [8,15,22] (by decide +kernel)
theorem gT253al:Back rootT253 tT253al 98 2 53:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,44,47,50] (by decide +kernel)
def tT253ah:Shape:= ⟨6446967820480750934,125107460646415257600,194535944733338265600⟩
theorem fT253ah:Front rootT253 vT253 tT253ah 90 30 56:=
front93 [36,43,50,53] (by decide +kernel)
theorem gT253ah:Back rootT253 tT253ah 115 2 28:=
back93 [5,8,10,12,14,15,17,19,22,25,26,27] (by decide +kernel)
def tT253bll:Shape:= ⟨11460900703220025600,70125259891088832000,99723819503891059200⟩
theorem fT253bll:Front rootT253 vT253 tT253bll 115 2 15:=
front93 [] (by decide +kernel)
theorem gT253bll:Back rootT253 tT253bll 25 2 48:=
back93 [4,7,13,25,31,37,43,46,47] (by decide +kernel)
def tT253blh:Shape:= ⟨10028334830112153600,61582204858213346743,87644755305081940115⟩
theorem fT253blh:Front rootT253 vT253 tT253blh 115 16 29:=
front93 [] (by decide +kernel)
theorem gT253blh:Back rootT253 tT253blh 25 2 42:=
back93 [4,7,12,22,32,37,40,41] (by decide +kernel)
def tT253bh:Shape:= ⟨6446967820480750934,40198552722181188267,57445451334516838400⟩
theorem fT253bh:Front rootT253 vT253 tT253bh 115 30 56:=
front93 [43,50,53] (by decide +kernel)
theorem gT253bh:Back rootT253 tT253bh 25 2 28:=
back93 [5,8,12,15,19,22,25,26,27] (by decide +kernel)
theorem checkT253 (ha:Ray a):PairCheck rootT253 vT253 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT253 116 58 z ≤ dot vT253 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 116 at hb
  change x.j + y.j ≤ 58 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT253a :x.j ≤ 29
    · exact pair fT253al gT253al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT253ah gT253ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT253b :x.j ≤ 29
    · by_cases hT253bl :x.j ≤ 15
      · exact pair fT253bll gT253bll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT253blh gT253blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT253bh gT253bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT253:Packing rootT253 vT253:=
  ⟨checkT253 (Or.inl rfl),checkT253 (Or.inr (Or.inl rfl)),checkT253 (Or.inr (Or.inr rfl))⟩
def Yjt:Pass86.Tag:=⟨rootT253,vT253,by decide,by decide,packT253⟩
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
def vT254:Shape:= ⟨620690678769973248000,3911837426365567334400,100873992793599590400⟩
def rootT254:Shape:= ⟨151,54,16⟩
def tT254al:Shape:= ⟨11460900703220025600,128858050306284499200,191193215661488332800⟩
theorem fT254al:Front rootT254 vT254 tT254al 90 2 27:=
front93 [8,14,21] (by decide +kernel)
theorem gT254al:Back rootT254 tT254al 113 2 51:=
back93 [5,8,11,14,17,20,23,26,28,30,32,33,35,36,38,39,41,42,44,45,47,48] (by decide +kernel)
def tT254ah:Shape:= ⟨5730710763630451200,162857256710430873600,253033703490712089600⟩
theorem fT254ah:Front rootT254 vT254 tT254ah 90 28 52:=
front93 [40,46] (by decide +kernel)
theorem gT254ah:Back rootT254 tT254ah 150 2 26:=
back93 [5,8,11,14,17,20,23] (by decide +kernel)
def tT254b:Shape:= ⟨11460900703220025600,78385297569213696000,112149553468863590400⟩
theorem fT254b:Front rootT254 vT254 tT254b 150 2 52:=
front93 [8,14,21,27,34,40,43,46,47,48,49] (by decide +kernel)
theorem gT254b:Back rootT254 tT254b 60 2 52:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,43,44,45,46,47,48,49,51] (by decide +kernel)
theorem checkT254 (ha:Ray a):PairCheck rootT254 vT254 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT254 151 54 z ≤ dot vT254 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 151 at hb
  change x.j + y.j ≤ 54 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT254a :x.j ≤ 27
    · exact pair fT254al gT254al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT254ah gT254ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fT254b gT254b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT254:Packing rootT254 vT254:=
  ⟨checkT254 (Or.inl rfl),checkT254 (Or.inr (Or.inl rfl)),checkT254 (Or.inr (Or.inr rfl))⟩
def Yju:Pass86.Tag:=⟨rootT254,vT254,by decide,by decide,packT254⟩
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
def vT255:Shape:= ⟨748578217221759283200,3567550392212669798400,63107975186739763200⟩
def rootT255:Shape:= ⟨122,59,18⟩
def tT255al:Shape:= ⟨12177185803092841412,118850798869333022118,172626873748969655718⟩
theorem fT255al:Front rootT255 vT255 tT255al 90 2 29:=
front93 [8,15] (by decide +kernel)
theorem gT255al:Back rootT255 tT255al 101 2 53:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,44,47,50] (by decide +kernel)
def tT255ah:Shape:= ⟨6446967820480750934,131578854257389363200,204564131948888064000⟩
theorem fT255ah:Front rootT255 vT255 tT255ah 90 30 57:=
front93 [36,43,50] (by decide +kernel)
theorem gT255ah:Back rootT255 tT255ah 121 2 29:=
back93 [5,8,10,12,14,15,17,19,22,26] (by decide +kernel)
def tT255bl:Shape:= ⟨12893472024686557867,78665341832096494934,111802695877152486400⟩
theorem fT255bl:Front rootT255 vT255 tT255bl 121 2 29:=
front93 [8,15] (by decide +kernel)
theorem gT255bl:Back rootT255 tT255bl 31 2 57:=
back93 [5,8,15,29,36,43,50,52,53,54] (by decide +kernel)
def tT255bh:Shape:= ⟨6446967820480750934,40843797287121954134,58418197146338798934⟩
theorem fT255bh:Front rootT255 vT255 tT255bh 121 30 57:=
front93 [43,50] (by decide +kernel)
theorem gT255bh:Back rootT255 tT255bh 31 2 29:=
back93 [5,8,10,12,14,15,17,19,22,23,24,26] (by decide +kernel)
theorem checkT255 (ha:Ray a):PairCheck rootT255 vT255 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT255 122 59 z ≤ dot vT255 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 122 at hb
  change x.j + y.j ≤ 59 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT255a :x.j ≤ 29
    · exact pair fT255al gT255al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT255ah gT255ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT255b :x.j ≤ 29
    · exact pair fT255bl gT255bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT255bh gT255bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT255:Packing rootT255 vT255:=
  ⟨checkT255 (Or.inl rfl),checkT255 (Or.inr (Or.inl rfl)),checkT255 (Or.inr (Or.inr rfl))⟩
def Yjv:Pass86.Tag:=⟨rootT255,vT255,by decide,by decide,packT255⟩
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
def vT256:Shape:= ⟨775410476692817203200,3711850968292952371200,87042099370044211200⟩
def rootT256:Shape:= ⟨125,60,18⟩
def tT256al:Shape:= ⟨12893472024686557867,123126883012618205867,178665771507250577067⟩
theorem fT256al:Front rootT256 vT256 tT256al 90 2 30:=
front93 [9,16,23] (by decide +kernel)
theorem gT256al:Back rootT256 tT256al 104 2 54:=
back93 [5,8,10,12,14,15,19,22,25,28,32,35,38,41,43,45,47,48,50,51,53] (by decide +kernel)
def tT256ah:Shape:= ⟨6446967820480750934,134814551062876416000,209578225556662963200⟩
theorem fT256ah:Front rootT256 vT256 tT256ah 90 31 58:=
front93 [37,44,51] (by decide +kernel)
theorem gT256ah:Back rootT256 tT256ah 124 2 29:=
back93 [5,8,10,12,14,15,17,19,22,26] (by decide +kernel)
def tT256b:Shape:= ⟨12893472024686557867,78665341832096494934,111802695877152486400⟩
theorem fT256b:Front rootT256 vT256 tT256b 124 2 58:=
front93 [9,16,30,37,44,48,51,53,55] (by decide +kernel)
theorem gT256b:Back rootT256 tT256b 34 2 58:=
back93 [5,9,16,23,30,37,44,48,51,53,55,57] (by decide +kernel)
theorem checkT256 (ha:Ray a):PairCheck rootT256 vT256 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT256 125 60 z ≤ dot vT256 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 125 at hb
  change x.j + y.j ≤ 60 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT256a :x.j ≤ 30
    · exact pair fT256al gT256al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT256ah gT256ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fT256b gT256b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT256:Packing rootT256 vT256:=
  ⟨checkT256 (Or.inl rfl),checkT256 (Or.inr (Or.inl rfl)),checkT256 (Or.inr (Or.inr rfl))⟩
def Yjw:Pass86.Tag:=⟨rootT256,vT256,by decide,by decide,packT256⟩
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
def vT257:Shape:= ⟨775410476692817203200,4415269475771991244800,99886000406202777600⟩
def rootT257:Shape:= ⟨151,60,18⟩
def tT257al:Shape:= ⟨12893472024686557867,135510955977244893867,197878673805188198400⟩
theorem fT257al:Front rootT257 vT257 tT257al 90 2 30:=
front93 [9,16] (by decide +kernel)
theorem gT257al:Back rootT257 tT257al 117 2 54:=
back93 [5,8,10,12,14,15,17,19,22,25,28,32,35,38,41,43,45,47,48,50,51,53] (by decide +kernel)
def tT257ah:Shape:= ⟨6446967820480750934,162857256710430873600,253033703490712089600⟩
theorem fT257ah:Front rootT257 vT257 tT257ah 90 31 58:=
front93 [44,51] (by decide +kernel)
theorem gT257ah:Back rootT257 tT257ah 150 2 29:=
back93 [5,8,10,12,14,15,17,19,22,26] (by decide +kernel)
def tT257b:Shape:= ⟨12893472024686557867,81211559132343261867,115631779760906743467⟩
theorem fT257b:Front rootT257 vT257 tT257b 150 2 58:=
front93 [9,16,30,37,44,48,51,53,55] (by decide +kernel)
theorem gT257b:Back rootT257 tT257b 60 2 58:=
back93 [5,7,9,13,16,20,23,27,30,34,37,41,44,46,48,50,51,53,55,57] (by decide +kernel)
theorem checkT257 (ha:Ray a):PairCheck rootT257 vT257 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT257 151 60 z ≤ dot vT257 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 151 at hb
  change x.j + y.j ≤ 60 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT257a :x.j ≤ 30
    · exact pair fT257al gT257al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT257ah gT257ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fT257b gT257b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT257:Packing rootT257 vT257:=
  ⟨checkT257 (Or.inl rfl),checkT257 (Or.inr (Or.inl rfl)),checkT257 (Or.inr (Or.inr rfl))⟩
def Yjx:Pass86.Tag:=⟨rootT257,vT257,by decide,by decide,packT257⟩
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
def vT258:Shape:= ⟨620690678769973248000,3960216180762606028800,101861985180996403200⟩
def rootT258:Shape:= ⟨153,54,16⟩
def tT258al:Shape:= ⟨11460900703220025600,129810366395663193600,192864580197413299200⟩
theorem fT258al:Front rootT258 vT258 tT258al 90 2 27:=
front93 [8,14,21] (by decide +kernel)
theorem gT258al:Back rootT258 tT258al 114 2 51:=
back93 [5,8,11,14,17,20,23,26,28,30,32,33,35,36,38,39,41,42,44,45,47,48] (by decide +kernel)
def tT258ah:Shape:= ⟨5730710763630451200,163935822312259891200,254705068026637056000⟩
theorem fT258ah:Front rootT258 vT258 tT258ah 90 28 52:=
front93 [40,46] (by decide +kernel)
theorem gT258ah:Back rootT258 tT258ah 151 2 26:=
back93 [5,8,11,14,17,20,23] (by decide +kernel)
def tT258b:Shape:= ⟨11460900703220025600,80289929747971084800,115014734994575712000⟩
theorem fT258b:Front rootT258 vT258 tT258b 152 2 52:=
front93 [8,14,21,27,34,40,43,46,47,48,49] (by decide +kernel)
theorem gT258b:Back rootT258 tT258b 62 2 52:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,43,44,45,46,47,48,49,51] (by decide +kernel)
theorem checkT258 (ha:Ray a):PairCheck rootT258 vT258 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT258 153 54 z ≤ dot vT258 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 153 at hb
  change x.j + y.j ≤ 54 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT258a :x.j ≤ 27
    · exact pair fT258al gT258al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT258ah gT258ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fT258b gT258b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT258:Packing rootT258 vT258:=
  ⟨checkT258 (Or.inl rfl),checkT258 (Or.inr (Or.inl rfl)),checkT258 (Or.inr (Or.inr rfl))⟩
def Yjy:Pass86.Tag:=⟨rootT258,vT258,by decide,by decide,packT258⟩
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
def vT259:Shape:= ⟨596723600080359014400,3101151615497416396800,63107975186739763200⟩
def rootT259:Shape:= ⟨120,53,16⟩
def tT259al:Shape:= ⟨11460900703220025600,112668676786846694400,163722820931681779200⟩
theorem fT259al:Front rootT259 vT259 tT259al 90 2 26:=
front93 [8,14] (by decide +kernel)
theorem gT259al:Back rootT259 tT259al 96 2 50:=
back93 [5,8,11,14,17,20,23,26,29,32,35,38,41,44,47] (by decide +kernel)
def tT259ah:Shape:= ⟨5730710763630451200,129421723053731328000,201221402877038131200⟩
theorem fT259ah:Front rootT259 vT259 tT259ah 90 27 51:=
front93 [30,33,39,45] (by decide +kernel)
theorem gT259ah:Back rootT259 tT259ah 119 2 26:=
back93 [5,8,11,14,17,20,23] (by decide +kernel)
def tT259bl:Shape:= ⟨11460900703220025600,70125259891088832000,99723819503891059200⟩
theorem fT259bl:Front rootT259 vT259 tT259bl 119 2 26:=
front93 [8,14] (by decide +kernel)
theorem gT259bl:Back rootT259 tT259bl 29 2 51:=
back93 [5,8,14,26,33,39,42,45,47,48] (by decide +kernel)
def tT259bh:Shape:= ⟨5730710763630451200,37508786817401203200,53812574853343814400⟩
theorem fT259bh:Front rootT259 vT259 tT259bh 119 27 51:=
front93 [39,45] (by decide +kernel)
theorem gT259bh:Back rootT259 tT259bh 29 2 26:=
back93 [5,8,11,14,17,20,23] (by decide +kernel)
theorem checkT259 (ha:Ray a):PairCheck rootT259 vT259 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT259 120 53 z ≤ dot vT259 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 120 at hb
  change x.j + y.j ≤ 53 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT259a :x.j ≤ 26
    · exact pair fT259al gT259al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT259ah gT259ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT259b :x.j ≤ 26
    · exact pair fT259bl gT259bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT259bh gT259bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT259:Packing rootT259 vT259:=
  ⟨checkT259 (Or.inl rfl),checkT259 (Or.inr (Or.inl rfl)),checkT259 (Or.inr (Or.inr rfl))⟩
def Yjz:Pass86.Tag:=⟨rootT259,vT259,by decide,by decide,packT259⟩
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
def vT260:Shape:= ⟨722190554768511590400,3634573414267273881600,44854808955617894400⟩
def rootT260:Shape:= ⟨127,58,18⟩
def tT260al:Shape:= ⟨12177185803092841412,121708231402957787859,176924645971867093836⟩
theorem fT260al:Front rootT260 vT260 tT260al 90 2 29:=
front93 [8,15] (by decide +kernel)
theorem gT260al:Back rootT260 tT260al 104 2 53:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,44,47,50] (by decide +kernel)
def tT260ah:Shape:= ⟨6446967820480750934,136971682266534451200,212920954628512896000⟩
theorem fT260ah:Front rootT260 vT260 tT260ah 90 30 56:=
front93 [36,43,50,53] (by decide +kernel)
theorem gT260ah:Back rootT260 tT260ah 126 2 28:=
back93 [5,8,10,12,14,15,17,19,22,25,26,27] (by decide +kernel)
def tT260bll:Shape:= ⟨12177185803092841412,74395606915167292236,105763277025504623436⟩
theorem fT260bll:Front rootT260 vT260 tT260bll 126 2 15:=
front93 [8] (by decide +kernel)
theorem gT260bll:Back rootT260 tT260bll 36 2 51:=
back93 [5,8,14,26,33,39,45,48,50] (by decide +kernel)
def tT260blh:Shape:= ⟨10028334830112153600,61582204858213346743,87644755305081940115⟩
theorem fT260blh:Front rootT260 vT260 tT260blh 126 16 29:=
front93 [] (by decide +kernel)
theorem gT260blh:Back rootT260 tT260blh 36 2 42:=
back93 [4,7,12,17,22,27,32,37,40,41] (by decide +kernel)
def tT260bh:Shape:= ⟨6446967820480750934,45594705957505570134,65581152407807726934⟩
theorem fT260bh:Front rootT260 vT260 tT260bh 126 30 56:=
front93 [43,50,53] (by decide +kernel)
theorem gT260bh:Back rootT260 tT260bh 36 2 28:=
back93 [5,8,10,12,14,15,17,19,22,23,24,25,26,27] (by decide +kernel)
theorem checkT260 (ha:Ray a):PairCheck rootT260 vT260 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT260 127 58 z ≤ dot vT260 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 127 at hb
  change x.j + y.j ≤ 58 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT260a :x.j ≤ 29
    · exact pair fT260al gT260al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT260ah gT260ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT260b :x.j ≤ 29
    · by_cases hT260bl :x.j ≤ 15
      · exact pair fT260bll gT260bll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT260blh gT260blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT260bh gT260bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT260:Packing rootT260 vT260:=
  ⟨checkT260 (Or.inl rfl),checkT260 (Or.inr (Or.inl rfl)),checkT260 (Or.inr (Or.inr rfl))⟩
def Yka:Pass86.Tag:=⟨rootT260,vT260,by decide,by decide,packT260⟩
end
end Koala6979.Solve12.Packs
