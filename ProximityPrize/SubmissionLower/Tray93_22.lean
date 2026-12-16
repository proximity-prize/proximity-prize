import ProximityPrize.SubmissionLower.Tray93_14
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
def vT198:Shape:= ⟨775410476692817203200,3522469062433211136000,83584126014155366400⟩
def rootT198:Shape:= ⟨118,60,18⟩
def tT198al:Shape:= ⟨12893472024686557867,120269020020781277867,174367999342727133867⟩
theorem fT198al:Front rootT198 vT198 tT198al 90 2 30:=
front93 [9,16,23] (by decide +kernel)
theorem gT198al:Back rootT198 tT198al 101 2 54:=
back93 [5,8,10,12,14,15,19,22,25,28,32,35,38,41,43,45,47,48,50,51,53] (by decide +kernel)
def tT198ah:Shape:= ⟨6446967820480750934,127264591850073292800,197878673805188198400⟩
theorem fT198ah:Front rootT198 vT198 tT198ah 90 31 58:=
front93 [37,44,51] (by decide +kernel)
theorem gT198ah:Back rootT198 tT198ah 117 2 29:=
back93 [5,8,10,12,14,15,17,19,22,26] (by decide +kernel)
def tT198b:Shape:= ⟨12893472024686557867,78665341832096494934,111802695877152486400⟩
theorem fT198b:Front rootT198 vT198 tT198b 117 2 58:=
front93 [9,16,30,37,44,48,51,53,55] (by decide +kernel)
theorem gT198b:Back rootT198 tT198b 27 2 58:=
back93 [5,9,16,23,30,37,44,48,51,53,55,57] (by decide +kernel)
theorem checkT198 (ha:Ray a):PairCheck rootT198 vT198 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT198 118 60 z ≤ dot vT198 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 118 at hb
  change x.j + y.j ≤ 60 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT198a :x.j ≤ 30
    · exact pair fT198al gT198al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT198ah gT198ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fT198b gT198b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT198:Packing rootT198 vT198:=
  ⟨checkT198 (Or.inl rfl),checkT198 (Or.inr (Or.inl rfl)),checkT198 (Or.inr (Or.inr rfl))⟩
def Yhq:Pass86.Tag:=⟨rootT198,vT198,by decide,by decide,packT198⟩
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
def vT199:Shape:= ⟨527242948267907174400,3210007974534951782400,69035928032848435200⟩
def rootT199:Shape:= ⟨134,50,15⟩
def tT199al:Shape:= ⟨10744616949412290560,116006931017173790720,171136841230388736000⟩
theorem fT199al:Front rootT199 vT199 tT199al 90 2 25:=
front93 [7,13] (by decide +kernel)
theorem gT199al:Back rootT199 tT199al 101 2 48:=
back93 [4,5,6,7,10,13,16,19,22,25,28,31,34,37,38,39,40,41,42,43,44,45,46] (by decide +kernel)
def tT199ah:Shape:= ⟨5730710763630451200,144521641479337574400,224620506379987660800⟩
theorem fT199ah:Front rootT199 vT199 tT199ah 90 26 48:=
front93 [31,37,43] (by decide +kernel)
theorem gT199ah:Back rootT199 tT199ah 133 2 24:=
back93 [4,5,6,7,10,13,16,19,22,23] (by decide +kernel)
def tT199bl:Shape:= ⟨10744616949412290560,65854178338431262720,93684315578318653440⟩
theorem fT199bl:Front rootT199 vT199 tT199bl 133 2 25:=
front93 [7,13] (by decide +kernel)
theorem gT199bl:Back rootT199 tT199bl 43 2 48:=
back93 [4,7,10,13,19,25,31,37,40,43,44,45,46] (by decide +kernel)
def tT199bh:Shape:= ⟨5730710763630451200,50802793673267443200,74197698146740684800⟩
theorem fT199bh:Front rootT199 vT199 tT199bh 133 26 48:=
front93 [37,43] (by decide +kernel)
theorem gT199bh:Back rootT199 tT199bh 43 2 24:=
back93 [4,5,6,7,10,13,16,17,18,19,20,21,22,23] (by decide +kernel)
theorem checkT199 (ha:Ray a):PairCheck rootT199 vT199 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT199 134 50 z ≤ dot vT199 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 134 at hb
  change x.j + y.j ≤ 50 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT199a :x.j ≤ 25
    · exact pair fT199al gT199al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT199ah gT199ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT199b :x.j ≤ 25
    · exact pair fT199bl gT199bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT199bh gT199bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT199:Packing rootT199 vT199:=
  ⟨checkT199 (Or.inl rfl),checkT199 (Or.inr (Or.inl rfl)),checkT199 (Or.inr (Or.inr rfl))⟩
def Yhr:Pass86.Tag:=⟨rootT199,vT199,by decide,by decide,packT199⟩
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
def vT200:Shape:= ⟨830952182550707712000,3780080129762774784000,62712778330332518400⟩
def rootT200:Shape:= ⟨122,62,19⟩
def tT200al:Shape:= ⟨12893472024686557867,123126883012618205867,178665771507250577067⟩
theorem fT200al:Front rootT200 vT200 tT200al 90 2 31:=
front93 [9,16,24] (by decide +kernel)
theorem gT200al:Back rootT200 tT200al 104 2 54:=
back93 [5,8,10,12,14,15,19,22,25,28,32,35,38,41,43,45,47,48,50,51,53] (by decide +kernel)
def tT200ah:Shape:= ⟨7163232505033175040,131578854257389363200,204564131948888064000⟩
theorem fT200ah:Front rootT200 vT200 tT200ah 90 32 60:=
front93 [39,46,53,55,57] (by decide +kernel)
theorem gT200ah:Back rootT200 tT200ah 121 2 30:=
back93 [5,7,9,11,13,16,20,23,25,27,29] (by decide +kernel)
def tT200bl:Shape:= ⟨13609759190887348548,82934561290373691285,117842082164618706190⟩
theorem fT200bl:Front rootT200 vT200 tT200bl 121 2 31:=
front93 [5,9,16] (by decide +kernel)
theorem gT200bl:Back rootT200 tT200bl 31 2 60:=
back93 [5,9,16,31,39,46,53,55,56,57] (by decide +kernel)
def tT200bh:Shape:= ⟨7163232505033175040,44480040096376135680,63485612649506165760⟩
theorem fT200bh:Front rootT200 vT200 tT200bh 121 32 60:=
front93 [46,53,55,57] (by decide +kernel)
theorem gT200bh:Back rootT200 tT200bh 31 2 30:=
back93 [5,7,9,13,16,20,23,25,27,29] (by decide +kernel)
theorem checkT200 (ha:Ray a):PairCheck rootT200 vT200 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT200 122 62 z ≤ dot vT200 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 122 at hb
  change x.j + y.j ≤ 62 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT200a :x.j ≤ 31
    · exact pair fT200al gT200al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT200ah gT200ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT200b :x.j ≤ 31
    · exact pair fT200bl gT200bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT200bh gT200bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT200:Packing rootT200 vT200:=
  ⟨checkT200 (Or.inl rfl),checkT200 (Or.inr (Or.inl rfl)),checkT200 (Or.inr (Or.inr rfl))⟩
def Yhs:Pass86.Tag:=⟨rootT200,vT200,by decide,by decide,packT200⟩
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
def vT201:Shape:= ⟨670502023064976384000,3180829146911339673600,60736794048296294400⟩
def rootT201:Shape:= ⟨115,56,17⟩
def tT201al:Shape:= ⟨12177185803092841412,114088411313291745883,165463920044140592189⟩
theorem fT201al:Front rootT201 vT201 tT201al 90 2 28:=
front93 [8,15,22] (by decide +kernel)
theorem gT201al:Back rootT201 tT201al 96 2 52:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,43,44,45,46,47,48,49,50,51] (by decide +kernel)
def tT201ah:Shape:= ⟨6446967820480750934,124028895044586240000,192864580197413299200⟩
theorem fT201ah:Front rootT201 vT201 tT201ah 90 29 54:=
front93 [35,41,48] (by decide +kernel)
theorem gT201ah:Back rootT201 tT201ah 114 2 27:=
back93 [5,8,11,14,16,18,20,21,23,24,26] (by decide +kernel)
def tT201bl:Shape:= ⟨12177185803092841412,74395606915167292236,105763277025504623436⟩
theorem fT201bl:Front rootT201 vT201 tT201bl 114 2 28:=
front93 [8,15] (by decide +kernel)
theorem gT201bl:Back rootT201 tT201bl 24 2 54:=
back93 [5,8,15,28,35,41,45,48,50,51] (by decide +kernel)
def tT201bh:Shape:= ⟨6446967820480750934,40198552722181188267,57445451334516838400⟩
theorem fT201bh:Front rootT201 vT201 tT201bh 114 29 54:=
front93 [41,48] (by decide +kernel)
theorem gT201bh:Back rootT201 tT201bh 24 2 27:=
back93 [5,8,14,18,21,24,26] (by decide +kernel)
theorem checkT201 (ha:Ray a):PairCheck rootT201 vT201 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT201 115 56 z ≤ dot vT201 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 115 at hb
  change x.j + y.j ≤ 56 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT201a :x.j ≤ 28
    · exact pair fT201al gT201al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT201ah gT201ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT201b :x.j ≤ 28
    · exact pair fT201bl gT201bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT201bh gT201bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT201:Packing rootT201 vT201:=
  ⟨checkT201 (Or.inl rfl),checkT201 (Or.inr (Or.inl rfl)),checkT201 (Or.inr (Or.inr rfl))⟩
def Yht:Pass86.Tag:=⟨rootT201,vT201,by decide,by decide,packT201⟩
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
def vT202:Shape:= ⟨596723600080359014400,3742260680376562636800,73778290309735372800⟩
def rootT202:Shape:= ⟨147,53,16⟩
def tT202al:Shape:= ⟨11460900703220025600,125048785948769721600,184507757517788467200⟩
theorem fT202al:Front rootT202 vT202 tT202al 90 2 26:=
front93 [8,14] (by decide +kernel)
theorem gT202al:Back rootT202 tT202al 109 2 50:=
back93 [5,8,11,14,17,20,23,26,29,32,35,38,41,44,47] (by decide +kernel)
def tT202ah:Shape:= ⟨5730710763630451200,158542994303114803200,246348245347012224000⟩
theorem fT202ah:Front rootT202 vT202 tT202ah 90 27 51:=
front93 [33,39,45] (by decide +kernel)
theorem gT202ah:Back rootT202 tT202ah 146 2 26:=
back93 [5,8,11,14,17,20,23] (by decide +kernel)
def tT202bl:Shape:= ⟨11460900703220025600,74576033211698918400,106419190417439347200⟩
theorem fT202bl:Front rootT202 vT202 tT202bl 146 2 26:=
front93 [8,14] (by decide +kernel)
theorem gT202bl:Back rootT202 tT202bl 56 2 51:=
back93 [5,8,11,14,17,20,26,28,30,33,36,38,39,41,42,44,45,47,48] (by decide +kernel)
def tT202bh:Shape:= ⟨5730710763630451200,63147228610857523200,95925437113765248000⟩
theorem fT202bh:Front rootT202 vT202 tT202bh 146 27 51:=
front93 [39,45,47,48] (by decide +kernel)
theorem gT202bh:Back rootT202 tT202bh 56 2 26:=
back93 [5,8,11,14,17,20,23] (by decide +kernel)
theorem checkT202 (ha:Ray a):PairCheck rootT202 vT202 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT202 147 53 z ≤ dot vT202 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 147 at hb
  change x.j + y.j ≤ 53 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT202a :x.j ≤ 26
    · exact pair fT202al gT202al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT202ah gT202ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT202b :x.j ≤ 26
    · exact pair fT202bl gT202bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT202bh gT202bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT202:Packing rootT202 vT202:=
  ⟨checkT202 (Or.inl rfl),checkT202 (Or.inr (Or.inl rfl)),checkT202 (Or.inr (Or.inr rfl))⟩
def Yhu:Pass86.Tag:=⟨rootT202,vT202,by decide,by decide,packT202⟩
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
def vT203:Shape:= ⟨670502023064976384000,3835440781768544716800,71011912314884659200⟩
def rootT203:Shape:= ⟨141,56,17⟩
def tT203al:Shape:= ⟨12177185803092841412,126470618958999064095,184507757517788467200⟩
theorem fT203al:Front rootT203 vT203 tT203al 90 2 28:=
front93 [8,15] (by decide +kernel)
theorem gT203al:Back rootT203 tT203al 109 2 52:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,43,44,45,46,47,48,49,50,51] (by decide +kernel)
def tT203ah:Shape:= ⟨6446967820480750934,152071600692140697600,236320058131462425600⟩
theorem fT203ah:Front rootT203 vT203 tT203ah 90 29 54:=
front93 [41,48] (by decide +kernel)
theorem gT203ah:Back rootT203 tT203ah 140 2 27:=
back93 [5,8,11,14,16,18,20,21,23,24,26] (by decide +kernel)
def tT203bl:Shape:= ⟨12177185803092841412,74395606915167292236,105763277025504623436⟩
theorem fT203bl:Front rootT203 vT203 tT203bl 140 2 28:=
front93 [8,15] (by decide +kernel)
theorem gT203bl:Back rootT203 tT203bl 50 2 54:=
back93 [5,8,12,15,19,22,28,35,41,45,48,50,51] (by decide +kernel)
def tT203bh:Shape:= ⟨6446967820480750934,58897250234579694934,85897249898215449600⟩
theorem fT203bh:Front rootT203 vT203 tT203bh 140 29 54:=
front93 [41,48,50,51] (by decide +kernel)
theorem gT203bh:Back rootT203 tT203bh 50 2 27:=
back93 [5,8,11,14,16,18,20,21,23,24,26] (by decide +kernel)
theorem checkT203 (ha:Ray a):PairCheck rootT203 vT203 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT203 141 56 z ≤ dot vT203 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 141 at hb
  change x.j + y.j ≤ 56 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT203a :x.j ≤ 28
    · exact pair fT203al gT203al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT203ah gT203ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT203b :x.j ≤ 28
    · exact pair fT203bl gT203bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT203bh gT203bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT203:Packing rootT203 vT203:=
  ⟨checkT203 (Or.inl rfl),checkT203 (Or.inr (Or.inl rfl)),checkT203 (Or.inr (Or.inr rfl))⟩
def Yhv:Pass86.Tag:=⟨rootT203,vT203,by decide,by decide,packT203⟩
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
def vT204:Shape:= ⟨722190554768511590400,3791565597933329356800,46633194070314393600⟩
def rootT204:Shape:= ⟨133,58,18⟩
def tT204al:Shape:= ⟨12177185803092841412,124565663936582553600,181222418194764531953⟩
theorem fT204al:Front rootT204 vT204 tT204al 90 2 29:=
front93 [8,15] (by decide +kernel)
theorem gT204al:Back rootT204 tT204al 107 2 53:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,44,47,50] (by decide +kernel)
def tT204ah:Shape:= ⟨6446967820480750934,143443075877508556800,222949141844062694400⟩
theorem fT204ah:Front rootT204 vT204 tT204ah 90 30 56:=
front93 [36,43,50,53] (by decide +kernel)
theorem gT204ah:Back rootT204 tT204ah 132 2 28:=
back93 [5,8,10,12,14,15,17,19,22,25,26,27] (by decide +kernel)
def tT204bll:Shape:= ⟨12177185803092841412,74395606915167292236,105763277025504623436⟩
theorem fT204bll:Front rootT204 vT204 tT204bll 132 2 15:=
front93 [8] (by decide +kernel)
theorem gT204bll:Back rootT204 tT204bll 42 2 53:=
back93 [5,8,14,21,27,34,40,47,50] (by decide +kernel)
def tT204blh:Shape:= ⟨10028334830112153600,61582204858213346743,87644755305081940115⟩
theorem fT204blh:Front rootT204 vT204 tT204blh 132 16 29:=
front93 [] (by decide +kernel)
theorem gT204blh:Back rootT204 tT204blh 42 2 42:=
back93 [4,7,10,12,17,22,27,32,37,40,41] (by decide +kernel)
def tT204bh:Shape:= ⟨6446967820480750934,51295796361965909334,74176698721570440534⟩
theorem fT204bh:Front rootT204 vT204 tT204bh 132 30 56:=
front93 [43,50,53] (by decide +kernel)
theorem gT204bh:Back rootT204 tT204bh 42 2 28:=
back93 [5,8,10,12,14,15,17,19,20,21,22,23,24,25,26,27] (by decide +kernel)
theorem checkT204 (ha:Ray a):PairCheck rootT204 vT204 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT204 133 58 z ≤ dot vT204 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 133 at hb
  change x.j + y.j ≤ 58 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT204a :x.j ≤ 29
    · exact pair fT204al gT204al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT204ah gT204ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT204b :x.j ≤ 29
    · by_cases hT204bl :x.j ≤ 15
      · exact pair fT204bll gT204bll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT204blh gT204blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT204bh gT204bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT204:Packing rootT204 vT204:=
  ⟨checkT204 (Or.inl rfl),checkT204 (Or.inr (Or.inl rfl)),checkT204 (Or.inr (Or.inr rfl))⟩
def Yhw:Pass86.Tag:=⟨rootT204,vT204,by decide,by decide,packT204⟩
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
def vT205:Shape:= ⟨573201118408555008000,3505673265514627737600,49300771742359142400⟩
def rootT205:Shape:= ⟨140,52,16⟩
def tT205all:Shape:= ⟨9312054722513675816,100777477810067960124,149409102263364172800⟩
theorem fT205all:Front rootT205 vT205 tT205all 90 2 14:=
front93 [] (by decide +kernel)
theorem gT205all:Back rootT205 tT205all 88 2 39:=
back93 [4,5,6,8,9,11,14,16,20,23,25,28,30,32,33,35,37,38] (by decide +kernel)
def tT205alh:Shape:= ⟨8595777129542272000,116470290257588992000,179493663910013568000⟩
theorem fT205alh:Front rootT205 vT205 tT205alh 90 15 26:=
front93 [] (by decide +kernel)
theorem gT205alh:Back rootT205 tT205alh 106 2 37:=
back93 [4,5,6,8,10,13,15,17,19,22,24,26,28,29,30,31,32,33,35] (by decide +kernel)
def tT205ah:Shape:= ⟨5730710763630451200,150993035090311680000,234648693595537459200⟩
theorem fT205ah:Front rootT205 vT205 tT205ah 90 27 50:=
front93 [32,38,44,47] (by decide +kernel)
theorem gT205ah:Back rootT205 tT205ah 139 2 25:=
back93 [4,5,6,7,10,13,16,19,22,23,24] (by decide +kernel)
def tT205bllll:Shape:= ⟨10744616949412290560,66496007495970467840,94649986693273948160⟩
theorem fT205bllll:Front rootT205 vT205 tT205bllll 139 2 5:=
front93 [] (by decide +kernel)
theorem gT205bllll:Back rootT205 tT205bllll 49 2 46:=
back93 [4,7,10,13,16,19,22,24,27,30,35,38,41,44] (by decide +kernel)
def tT205blllh:Shape:= ⟨10744616949412290560,66496007495970467840,94649986693273948160⟩
theorem fT205blllh:Front rootT205 vT205 tT205blllh 139 6 8:=
front93 [] (by decide +kernel)
theorem gT205blllh:Back rootT205 tT205blllh 49 2 46:=
back93 [4,7,10,13,16,19,22,24,27,30,35,38,41,44] (by decide +kernel)
def tT205bllh:Shape:= ⟨10028334830112153600,65080172147066287543,92908956871327224686⟩
theorem fT205bllh:Front rootT205 vT205 tT205bllh 139 9 14:=
front93 [] (by decide +kernel)
theorem gT205bllh:Back rootT205 tT205bllh 49 2 43:=
back93 [4,7,10,12,17,20,22,25,28,31,33,35,36,38,41] (by decide +kernel)
def tT205blh:Shape:= ⟨8595777129542272000,62240412413951564800,89427051476338777600⟩
theorem fT205blh:Front rootT205 vT205 tT205blh 139 15 26:=
front93 [] (by decide +kernel)
theorem gT205blh:Back rootT205 tT205blh 49 2 37:=
back93 [4,6,8,10,13,15,19,22,24,26,28,31,32,33,35] (by decide +kernel)
def tT205bhl:Shape:= ⟨5730710763630451200,56500225182924403200,84225885362290483200⟩
theorem fT205bhl:Front rootT205 vT205 tT205bhl 139 27 38:=
front93 [] (by decide +kernel)
theorem gT205bhl:Back rootT205 tT205bhl 49 2 25:=
back93 [4,5,6,7,10,13,16,17,18,19,20,21,22,23,24] (by decide +kernel)
def tT205bhhl:Shape:= ⟨2865873228782361600,53922130925700096000,84225885362290483200⟩
theorem fT205bhhl:Front rootT205 vT205 tT205bhhl 139 39 44:=
front93 [] (by decide +kernel)
theorem gT205bhhl:Back rootT205 tT205bhhl 49 2 13:=
back93 [4,5,6,7,8,9,10,11,12] (by decide +kernel)
def tT205bhhhl:Shape:= ⟨1433969331251712000,53922130925700096000,84225885362290483200⟩
theorem fT205bhhhl:Front rootT205 vT205 tT205bhhhl 139 45 47:=
front93 [] (by decide +kernel)
theorem gT205bhhhl:Back rootT205 tT205bhhhl 49 2 7:=
back93 [4,5,6] (by decide +kernel)
def tT205bhhhhlla:Shape:= ⟨979771007352268800,53922130925700096000,84225885362290483200⟩
theorem fT205bhhhhlla:Front rootT205 vT205 tT205bhhhhlla 115 48 48:=
front93 [] (by decide +kernel)
theorem gT205bhhhhlla:Back rootT205 tT205bhhhhlla 49 2 4:=
back93 [] (by decide +kernel)
def tT205bhhhhllb:Shape:= ⟨979771007352268800,26957990879974656000,42441771964166323200⟩
theorem fT205bhhhhllb:Front rootT205 vT205 tT205bhhhhllb 139 48 48:=
front93 [] (by decide +kernel)
theorem gT205bhhhhllb:Back rootT205 tT205bhhhhllb 24 2 4:=
back93 [] (by decide +kernel)
def tT205bhhhhlh:Shape:= ⟨979771007352268800,53922130925700096000,84225885362290483200⟩
theorem fT205bhhhhlh:Front rootT205 vT205 tT205bhhhhlh 139 49 49:=
front93 [] (by decide +kernel)
theorem gT205bhhhhlh:Back rootT205 tT205bhhhhlh 49 2 3:=
back93 [] (by decide +kernel)
def tT205bhhhhh:Shape:= ⟨979771007352268800,53922130925700096000,84225885362290483200⟩
theorem fT205bhhhhh:Front rootT205 vT205 tT205bhhhhh 139 50 50:=
front93 [] (by decide +kernel)
theorem gT205bhhhhh:Back rootT205 tT205bhhhhh 49 2 2:=
back93 [] (by decide +kernel)
theorem checkT205 (ha:Ray a):PairCheck rootT205 vT205 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT205 140 52 z ≤ dot vT205 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 140 at hb
  change x.j + y.j ≤ 52 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT205a :x.j ≤ 26
    · by_cases hT205al :x.j ≤ 14
      · exact pair fT205all gT205all hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT205alh gT205alh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT205ah gT205ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT205b :x.j ≤ 26
    · by_cases hT205bl :x.j ≤ 14
      · by_cases hT205bll :x.j ≤ 8
        · by_cases hT205blll :x.j ≤ 5
          · exact pair fT205bllll gT205bllll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
          · exact pair fT205blllh gT205blllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · exact pair fT205bllh gT205bllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT205blh gT205blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT205bh :x.j ≤ 38
      · exact pair fT205bhl gT205bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · by_cases hT205bhh :x.j ≤ 44
        · exact pair fT205bhhl gT205bhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · by_cases hT205bhhh :x.j ≤ 47
          · exact pair fT205bhhhl gT205bhhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
          · by_cases hT205bhhhh :x.j ≤ 49
            · by_cases hT205bhhhhl :x.j ≤ 48
              · by_cases hT205bhhhhll :x.b ≤ 115
                · exact pair fT205bhhhhlla gT205bhhhhlla hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
                · exact pair fT205bhhhhllb gT205bhhhhllb hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
              · exact pair fT205bhhhhlh gT205bhhhhlh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
            · exact pair fT205bhhhhh gT205bhhhhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT205:Packing rootT205 vT205:=
  ⟨checkT205 (Or.inl rfl),checkT205 (Or.inr (Or.inl rfl)),checkT205 (Or.inr (Or.inr rfl))⟩
def Yhx:Pass86.Tag:=⟨rootT205,vT205,by decide,by decide,packT205⟩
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
def vT206:Shape:= ⟨722190554768511590400,3372919774823848089600,41890833764457062400⟩
def rootT206:Shape:= ⟨117,58,18⟩
def tT206al:Shape:= ⟨12177185803092841412,116945843846916511624,169761692267038030306⟩
theorem fT206al:Front rootT206 vT206 tT206al 90 2 29:=
front93 [8,15,22] (by decide +kernel)
theorem gT206al:Back rootT206 tT206al 99 2 53:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,44,47,50] (by decide +kernel)
def tT206ah:Shape:= ⟨6446967820480750934,126186026248244275200,196207309269263232000⟩
theorem fT206ah:Front rootT206 vT206 tT206ah 90 30 56:=
front93 [36,43,50,53] (by decide +kernel)
theorem gT206ah:Back rootT206 tT206ah 116 2 28:=
back93 [5,8,10,12,14,15,17,19,22,25,26,27] (by decide +kernel)
def tT206bll:Shape:= ⟨11460900703220025600,70125259891088832000,99723819503891059200⟩
theorem fT206bll:Front rootT206 vT206 tT206bll 116 2 15:=
front93 [] (by decide +kernel)
theorem gT206bll:Back rootT206 tT206bll 26 2 48:=
back93 [4,7,13,25,31,37,43,46,47] (by decide +kernel)
def tT206blh:Shape:= ⟨10028334830112153600,61582204858213346743,87644755305081940115⟩
theorem fT206blh:Front rootT206 vT206 tT206blh 116 16 29:=
front93 [] (by decide +kernel)
theorem gT206blh:Back rootT206 tT206blh 26 2 42:=
back93 [4,7,12,22,32,37,40,41] (by decide +kernel)
def tT206bh:Shape:= ⟨6446967820480750934,40198552722181188267,57445451334516838400⟩
theorem fT206bh:Front rootT206 vT206 tT206bh 116 30 56:=
front93 [43,50,53] (by decide +kernel)
theorem gT206bh:Back rootT206 tT206bh 26 2 28:=
back93 [5,8,12,15,19,22,25,26,27] (by decide +kernel)
theorem checkT206 (ha:Ray a):PairCheck rootT206 vT206 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT206 117 58 z ≤ dot vT206 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 117 at hb
  change x.j + y.j ≤ 58 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT206a :x.j ≤ 29
    · exact pair fT206al gT206al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT206ah gT206ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT206b :x.j ≤ 29
    · by_cases hT206bl :x.j ≤ 15
      · exact pair fT206bll gT206bll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT206blh gT206blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT206bh gT206bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT206:Packing rootT206 vT206:=
  ⟨checkT206 (Or.inl rfl),checkT206 (Or.inr (Or.inl rfl)),checkT206 (Or.inr (Or.inr rfl))⟩
def Yhy:Pass86.Tag:=⟨rootT206,vT206,by decide,by decide,packT206⟩
end
end Koala6979.Solve12.Packs
