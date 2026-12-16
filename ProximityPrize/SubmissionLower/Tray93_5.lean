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
def vT45:Shape:= ⟨775410476692817203200,3901232874152693606400,90500072725933056000⟩
def rootT45:Shape:= ⟨132,60,18⟩
def tT45al:Shape:= ⟨12893472024686557867,126937367001734109867,184396134393281834667⟩
theorem fT45al:Front rootT45 vT45 tT45al 90 2 30:=
front93 [9,16] (by decide +kernel)
theorem gT45al:Back rootT45 tT45al 108 2 54:=
back93 [5,8,10,12,14,15,19,22,25,28,32,35,38,41,43,45,47,48,50,51,53] (by decide +kernel)
def tT45ah:Shape:= ⟨6446967820480750934,142364510275679539200,221277777308137728000⟩
theorem fT45ah:Front rootT45 vT45 tT45ah 90 31 58:=
front93 [37,44,51] (by decide +kernel)
theorem gT45ah:Back rootT45 tT45ah 131 2 29:=
back93 [5,8,10,12,14,15,17,19,22,26] (by decide +kernel)
def tT45b:Shape:= ⟨12893472024686557867,78665341832096494934,111802695877152486400⟩
theorem fT45b:Front rootT45 vT45 tT45b 131 2 58:=
front93 [9,16,30,37,44,48,51,53,55] (by decide +kernel)
theorem gT45b:Back rootT45 tT45b 41 2 58:=
back93 [5,9,16,23,30,37,44,48,51,53,55,57] (by decide +kernel)
theorem checkT45 (ha:Ray a):PairCheck rootT45 vT45 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT45 132 60 z ≤ dot vT45 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 132 at hb
  change x.j + y.j ≤ 60 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT45a :x.j ≤ 30
    · exact pair fT45al gT45al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT45ah gT45ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fT45b gT45b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT45:Packing rootT45 vT45:=
  ⟨checkT45 (Or.inl rfl),checkT45 (Or.inr (Or.inl rfl)),checkT45 (Or.inr (Or.inr rfl))⟩
def Ybt:Pass86.Tag:=⟨rootT45,vT45,by decide,by decide,packT45⟩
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
def vT46:Shape:= ⟨645546951002450534400,3566043747529436620800,46929591589430476800⟩
def rootT46:Shape:= ⟨133,55,17⟩
def tT46all:Shape:= ⟨9312054722513675816,96970746533570906585,142723644119664307200⟩
theorem fT46all:Front rootT46 vT46 tT46all 90 2 14:=
front93 [] (by decide +kernel)
theorem gT46all:Back rootT46 tT46all 84 2 39:=
back93 [4,5,6,8,9,11,14,16,20,23,25,28,30,32,33,35,37,38] (by decide +kernel)
def tT46alh:Shape:= ⟨9312054722513675816,116004402916056174277,176150934838163635200⟩
theorem fT46alh:Front rootT46 vT46 tT46alh 90 15 27:=
front93 [] (by decide +kernel)
theorem gT46alh:Back rootT46 tT46alh 104 2 40:=
back93 [4,5,6,8,9,11,14,16,19,21,23,24,26,29,31,32,33,34,35,36,38] (by decide +kernel)
def tT46ahl:Shape:= ⟨6446967820480750934,133735985461047398400,207906861020737996800⟩
theorem fT46ahl:Front rootT46 vT46 tT46ahl 90 28 40:=
front93 [34] (by decide +kernel)
theorem gT46ahl:Back rootT46 tT46ahl 123 2 27:=
back93 [5,8,11,14,16,18,20,21,23,24,26] (by decide +kernel)
def tT46ahh:Shape:= ⟨2865873228782361600,143443075877508556800,222949141844062694400⟩
theorem fT46ahh:Front rootT46 vT46 tT46ahh 90 41 53:=
front93 [47] (by decide +kernel)
theorem gT46ahh:Back rootT46 tT46ahh 132 2 14:=
back93 [5,8,11] (by decide +kernel)
def tT46blll:Shape:= ⟨10744616949412290560,65854178338431262720,93684315578318653440⟩
theorem fT46blll:Front rootT46 vT46 tT46blll 132 2 8:=
front93 [] (by decide +kernel)
theorem gT46blll:Back rootT46 tT46blll 42 2 46:=
back93 [4,7,10,13,19,24,30,35,41,44] (by decide +kernel)
def tT46bllh:Shape:= ⟨10744616949412290560,65854178338431262720,93684315578318653440⟩
theorem fT46bllh:Front rootT46 vT46 tT46bllh 132 9 14:=
front93 [] (by decide +kernel)
theorem gT46bllh:Back rootT46 tT46bllh 42 2 46:=
back93 [4,7,10,13,19,24,30,35,41,44] (by decide +kernel)
def tT46blh:Shape:= ⟨9312054722513675816,57309133620998080985,81605125680873771324⟩
theorem fT46blh:Front rootT46 vT46 tT46blh 132 15 27:=
front93 [] (by decide +kernel)
theorem gT46blh:Back rootT46 tT46blh 42 2 40:=
back93 [4,6,8,9,11,14,16,19,21,26,29,31,34,35,36,38] (by decide +kernel)
def tT46bhl:Shape:= ⟨6446967820480750934,51295796361965909334,74176698721570440534⟩
theorem fT46bhl:Front rootT46 vT46 tT46bhl 132 28 40:=
front93 [] (by decide +kernel)
theorem gT46bhl:Back rootT46 tT46bhl 42 2 27:=
back93 [5,8,11,14,16,18,20,21,23,24,26] (by decide +kernel)
def tT46bhh:Shape:= ⟨2865873228782361600,46372171712896972800,72526333610815718400⟩
theorem fT46bhh:Front rootT46 vT46 tT46bhh 132 41 53:=
front93 [47,50] (by decide +kernel)
theorem gT46bhh:Back rootT46 tT46bhh 42 2 14:=
back93 [5,8,11] (by decide +kernel)
theorem checkT46 (ha:Ray a):PairCheck rootT46 vT46 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT46 133 55 z ≤ dot vT46 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 133 at hb
  change x.j + y.j ≤ 55 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT46a :x.j ≤ 27
    · by_cases hT46al :x.j ≤ 14
      · exact pair fT46all gT46all hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT46alh gT46alh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT46ah :x.j ≤ 40
      · exact pair fT46ahl gT46ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT46ahh gT46ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT46b :x.j ≤ 27
    · by_cases hT46bl :x.j ≤ 14
      · by_cases hT46bll :x.j ≤ 8
        · exact pair fT46blll gT46blll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · exact pair fT46bllh gT46bllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT46blh gT46blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT46bh :x.j ≤ 40
      · exact pair fT46bhl gT46bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT46bhh gT46bhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT46:Packing rootT46 vT46:=
  ⟨checkT46 (Or.inl rfl),checkT46 (Or.inr (Or.inl rfl)),checkT46 (Or.inr (Or.inr rfl))⟩
def Ybu:Pass86.Tag:=⟨rootT46,vT46,by decide,by decide,packT46⟩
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
def vT47:Shape:= ⟨748578217221759283200,4286019338190795571200,73778290309735372800⟩
def rootT47:Shape:= ⟨149,59,18⟩
def tT47al:Shape:= ⟨12177185803092841412,132185484026248595577,194535944733338265600⟩
theorem fT47al:Front rootT47 vT47 tT47al 90 2 29:=
front93 [15] (by decide +kernel)
theorem gT47al:Back rootT47 tT47al 115 2 53:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,44,47,50] (by decide +kernel)
def tT47ah:Shape:= ⟨6446967820480750934,160700125506772838400,249690974418862156800⟩
theorem fT47ah:Front rootT47 vT47 tT47ah 90 30 57:=
front93 [43,50] (by decide +kernel)
theorem gT47ah:Back rootT47 tT47ah 148 2 29:=
back93 [5,8,10,12,14,15,17,19,22,26] (by decide +kernel)
def tT47bl:Shape:= ⟨12893472024686557867,79306317137785309867,112766598317891114667⟩
theorem fT47bl:Front rootT47 vT47 tT47bl 148 2 29:=
front93 [8,15] (by decide +kernel)
theorem gT47bl:Back rootT47 tT47bl 58 2 57:=
back93 [5,8,10,12,15,19,22,26,29,33,36,40,43,47,50,52,53,54] (by decide +kernel)
def tT47bh:Shape:= ⟨6446967820480750934,66498704107193480534,99268166185615180800⟩
theorem fT47bh:Front rootT47 vT47 tT47bh 148 30 57:=
front93 [43,50,52,54] (by decide +kernel)
theorem gT47bh:Back rootT47 tT47bh 58 2 29:=
back93 [5,8,10,12,14,15,17,19,20,21,22,23,24,26] (by decide +kernel)
theorem checkT47 (ha:Ray a):PairCheck rootT47 vT47 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT47 149 59 z ≤ dot vT47 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 149 at hb
  change x.j + y.j ≤ 59 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT47a :x.j ≤ 29
    · exact pair fT47al gT47al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT47ah gT47ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT47b :x.j ≤ 29
    · exact pair fT47bl gT47bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT47bh gT47bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT47:Packing rootT47 vT47:=
  ⟨checkT47 (Or.inl rfl),checkT47 (Or.inr (Or.inl rfl)),checkT47 (Or.inr (Or.inr rfl))⟩
def Ybv:Pass86.Tag:=⟨rootT47,vT47,by decide,by decide,packT47⟩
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
def vT48:Shape:= ⟨775410476692817203200,3982396548092582707200,91982061307028275200⟩
def rootT48:Shape:= ⟨135,60,18⟩
def tT48al:Shape:= ⟨12893472024686557867,127889987999013085867,185828725114789649067⟩
theorem fT48al:Front rootT48 vT48 tT48al 90 2 30:=
front93 [9,16] (by decide +kernel)
theorem gT48al:Back rootT48 tT48al 109 2 54:=
back93 [5,8,10,12,14,15,19,22,25,28,32,35,38,41,43,45,47,48,50,51,53] (by decide +kernel)
def tT48ah:Shape:= ⟨6446967820480750934,145600207081166592000,226291870915912627200⟩
theorem fT48ah:Front rootT48 vT48 tT48ah 90 31 58:=
front93 [37,44,51] (by decide +kernel)
theorem gT48ah:Back rootT48 tT48ah 134 2 29:=
back93 [5,8,10,12,14,15,17,19,22,26] (by decide +kernel)
def tT48b:Shape:= ⟨12893472024686557867,78665341832096494934,111802695877152486400⟩
theorem fT48b:Front rootT48 vT48 tT48b 134 2 58:=
front93 [9,16,30,37,44,48,51,53,55] (by decide +kernel)
theorem gT48b:Back rootT48 tT48b 44 2 58:=
back93 [5,9,16,23,30,37,44,48,51,53,55,57] (by decide +kernel)
theorem checkT48 (ha:Ray a):PairCheck rootT48 vT48 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT48 135 60 z ≤ dot vT48 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 135 at hb
  change x.j + y.j ≤ 60 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT48a :x.j ≤ 30
    · exact pair fT48al gT48al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT48ah gT48ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fT48b gT48b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT48:Packing rootT48 vT48:=
  ⟨checkT48 (Or.inl rfl),checkT48 (Or.inr (Or.inl rfl)),checkT48 (Or.inr (Or.inr rfl))⟩
def Ybw:Pass86.Tag:=⟨rootT48,vT48,by decide,by decide,packT48⟩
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
def vT49:Shape:= ⟨775410476692817203200,4225887569912250009600,96428027050313932800⟩
def rootT49:Shape:= ⟨144,60,18⟩
def tT49al:Shape:= ⟨12893472024686557867,132653092985407965867,192991678722328721067⟩
theorem fT49al:Front rootT49 vT49 tT49al 90 2 30:=
front93 [9,16] (by decide +kernel)
theorem gT49al:Back rootT49 tT49al 114 2 54:=
back93 [5,8,10,12,14,15,17,19,22,25,28,32,35,38,41,43,45,47,48,50,51,53] (by decide +kernel)
def tT49ah:Shape:= ⟨6446967820480750934,155307297497627750400,241334151739237324800⟩
theorem fT49ah:Front rootT49 vT49 tT49ah 90 31 58:=
front93 [44,51] (by decide +kernel)
theorem gT49ah:Back rootT49 tT49ah 143 2 29:=
back93 [5,8,10,12,14,15,17,19,22,26] (by decide +kernel)
def tT49b:Shape:= ⟨12893472024686557867,78665341832096494934,111802695877152486400⟩
theorem fT49b:Front rootT49 vT49 tT49b 143 2 58:=
front93 [9,16,30,37,44,48,51,53,55] (by decide +kernel)
theorem gT49b:Back rootT49 tT49b 53 2 58:=
back93 [5,7,9,13,16,23,27,30,37,44,48,51,53,55,57] (by decide +kernel)
theorem checkT49 (ha:Ray a):PairCheck rootT49 vT49 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT49 144 60 z ≤ dot vT49 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 144 at hb
  change x.j + y.j ≤ 60 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT49a :x.j ≤ 30
    · exact pair fT49al gT49al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT49ah gT49ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fT49b gT49b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT49:Packing rootT49 vT49:=
  ⟨checkT49 (Or.inl rfl),checkT49 (Or.inr (Or.inl rfl)),checkT49 (Or.inr (Or.inr rfl))⟩
def Ybx:Pass86.Tag:=⟨rootT49,vT49,by decide,by decide,packT49⟩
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
def vT50:Shape:= ⟨748578217221759283200,3993309767607114700800,69431124889255680000⟩
def rootT50:Shape:= ⟨138,59,18⟩
def tT50al:Shape:= ⟨12177185803092841412,126470618958999064095,184507757517788467200⟩
theorem fT50al:Front rootT50 vT50 tT50al 90 2 29:=
front93 [15] (by decide +kernel)
theorem gT50al:Back rootT50 tT50al 109 2 53:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,44,47,50] (by decide +kernel)
def tT50ah:Shape:= ⟨6446967820480750934,148835903886653644800,231305964523687526400⟩
theorem fT50ah:Front rootT50 vT50 tT50ah 90 30 57:=
front93 [36,43,50] (by decide +kernel)
theorem gT50ah:Back rootT50 tT50ah 137 2 29:=
back93 [5,8,10,12,14,15,17,19,22,26] (by decide +kernel)
def tT50bl:Shape:= ⟨12893472024686557867,78665341832096494934,111802695877152486400⟩
theorem fT50bl:Front rootT50 vT50 tT50bl 137 2 29:=
front93 [8,15] (by decide +kernel)
theorem gT50bl:Back rootT50 tT50bl 47 2 57:=
back93 [5,8,12,15,22,29,36,43,50,52,53,54] (by decide +kernel)
def tT50bh:Shape:= ⟨6446967820480750934,56046705032349525334,81339653983039368534⟩
theorem fT50bh:Front rootT50 vT50 tT50bh 137 30 57:=
front93 [43,50,52,54] (by decide +kernel)
theorem gT50bh:Back rootT50 tT50bh 47 2 29:=
back93 [5,8,10,12,14,15,17,19,20,21,22,23,24,26] (by decide +kernel)
theorem checkT50 (ha:Ray a):PairCheck rootT50 vT50 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT50 138 59 z ≤ dot vT50 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 138 at hb
  change x.j + y.j ≤ 59 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT50a :x.j ≤ 29
    · exact pair fT50al gT50al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT50ah gT50ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT50b :x.j ≤ 29
    · exact pair fT50bl gT50bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT50bh gT50bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT50:Packing rootT50 vT50:=
  ⟨checkT50 (Or.inl rfl),checkT50 (Or.inr (Or.inl rfl)),checkT50 (Or.inr (Or.inr rfl))⟩
def Yby:Pass86.Tag:=⟨rootT50,vT50,by decide,by decide,packT50⟩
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
def vT51:Shape:= ⟨645546951002450534400,3862837030172885452800,50486361818823475200⟩
def rootT51:Shape:= ⟨145,55,17⟩
def tT51all:Shape:= ⟨9312054722513675816,102680843448316486893,152751831335214105600⟩
theorem fT51all:Front rootT51 vT51 tT51all 90 2 14:=
front93 [] (by decide +kernel)
theorem gT51all:Back rootT51 tT51all 90 2 39:=
back93 [4,5,6,8,9,11,14,16,20,23,25,28,30,32,33,35,37,38] (by decide +kernel)
def tT51alh:Shape:= ⟨9312054722513675816,121714499830801754585,186179122053713433600⟩
theorem fT51alh:Front rootT51 vT51 tT51alh 90 15 27:=
front93 [] (by decide +kernel)
theorem gT51alh:Back rootT51 tT51alh 110 2 40:=
back93 [4,5,6,8,9,11,14,16,19,21,23,24,26,29,31,32,33,34,35,36,38] (by decide +kernel)
def tT51ahl:Shape:= ⟨6446967820480750934,140207379072021504000,217935048236287795200⟩
theorem fT51ahl:Front rootT51 vT51 tT51ahl 90 28 40:=
front93 [] (by decide +kernel)
theorem gT51ahl:Back rootT51 tT51ahl 129 2 27:=
back93 [5,8,11,14,16,18,20,21,23,24,26] (by decide +kernel)
def tT51ahh:Shape:= ⟨2865873228782361600,156385863099456768000,243005516275162291200⟩
theorem fT51ahh:Front rootT51 vT51 tT51ahh 90 41 53:=
front93 [47] (by decide +kernel)
theorem gT51ahh:Back rootT51 tT51ahh 144 2 14:=
back93 [5,8,11] (by decide +kernel)
def tT51blll:Shape:= ⟨11460900703220025600,72671401032941529600,103554008891727225600⟩
theorem fT51blll:Front rootT51 vT51 tT51blll 144 2 8:=
front93 [] (by decide +kernel)
theorem gT51blll:Back rootT51 tT51blll 54 2 50:=
back93 [5,8,11,14,20,26,32,35,38,41,44,47] (by decide +kernel)
def tT51bllh:Shape:= ⟨10744616949412290560,71256673219163095040,101812940631598991360⟩
theorem fT51bllh:Front rootT51 vT51 tT51bllh 144 9 14:=
front93 [] (by decide +kernel)
theorem gT51bllh:Back rootT51 tT51bllh 54 2 46:=
back93 [4,7,10,13,16,19,22,24,27,30,35,38,41,44] (by decide +kernel)
def tT51blh:Shape:= ⟨9312054722513675816,68420261959843005047,98330928754247979324⟩
theorem fT51blh:Front rootT51 vT51 tT51blh 144 15 27:=
front93 [] (by decide +kernel)
theorem gT51blh:Back rootT51 tT51blh 54 2 40:=
back93 [4,6,8,9,11,14,16,19,21,26,29,31,34,35,36,38] (by decide +kernel)
def tT51bhl:Shape:= ⟨6446967820480750934,62697977170886587734,92582708041915315200⟩
theorem fT51bhl:Front rootT51 vT51 tT51bhl 144 28 40:=
front93 [] (by decide +kernel)
theorem gT51bhl:Back rootT51 tT51bhl 54 2 27:=
back93 [5,8,11,14,16,18,20,21,23,24,26] (by decide +kernel)
def tT51bhhl:Shape:= ⟨2865873228782361600,59314958934845184000,92582708041915315200⟩
theorem fT51bhhl:Front rootT51 vT51 tT51bhhl 144 41 47:=
front93 [] (by decide +kernel)
theorem gT51bhhl:Back rootT51 tT51bhhl 54 2 14:=
back93 [5,8,11] (by decide +kernel)
def tT51bhhhl:Shape:= ⟨1433969331251712000,59314958934845184000,92582708041915315200⟩
theorem fT51bhhhl:Front rootT51 vT51 tT51bhhhl 144 48 50:=
front93 [] (by decide +kernel)
theorem gT51bhhhl:Back rootT51 tT51bhhhl 54 2 7:=
back93 [4,5,6] (by decide +kernel)
def tT51bhhhhlla:Shape:= ⟨979771007352268800,59314958934845184000,92582708041915315200⟩
theorem fT51bhhhhlla:Front rootT51 vT51 tT51bhhhhlla 117 51 51:=
front93 [] (by decide +kernel)
theorem gT51bhhhhlla:Back rootT51 tT51bhhhhlla 54 2 4:=
back93 [] (by decide +kernel)
def tT51bhhhhllb:Shape:= ⟨979771007352268800,30193687685461708800,47455865571941222400⟩
theorem fT51bhhhhllb:Front rootT51 vT51 tT51bhhhhllb 144 51 51:=
front93 [] (by decide +kernel)
theorem gT51bhhhhllb:Back rootT51 tT51bhhhhllb 27 2 4:=
back93 [] (by decide +kernel)
def tT51bhhhhlh:Shape:= ⟨979771007352268800,59314958934845184000,92582708041915315200⟩
theorem fT51bhhhhlh:Front rootT51 vT51 tT51bhhhhlh 144 52 52:=
front93 [] (by decide +kernel)
theorem gT51bhhhhlh:Back rootT51 tT51bhhhhlh 54 2 3:=
back93 [] (by decide +kernel)
def tT51bhhhhh:Shape:= ⟨979771007352268800,59314958934845184000,92582708041915315200⟩
theorem fT51bhhhhh:Front rootT51 vT51 tT51bhhhhh 144 53 53:=
front93 [] (by decide +kernel)
theorem gT51bhhhhh:Back rootT51 tT51bhhhhh 54 2 2:=
back93 [] (by decide +kernel)
theorem checkT51 (ha:Ray a):PairCheck rootT51 vT51 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT51 145 55 z ≤ dot vT51 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 145 at hb
  change x.j + y.j ≤ 55 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT51a :x.j ≤ 27
    · by_cases hT51al :x.j ≤ 14
      · exact pair fT51all gT51all hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT51alh gT51alh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT51ah :x.j ≤ 40
      · exact pair fT51ahl gT51ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT51ahh gT51ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT51b :x.j ≤ 27
    · by_cases hT51bl :x.j ≤ 14
      · by_cases hT51bll :x.j ≤ 8
        · exact pair fT51blll gT51blll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · exact pair fT51bllh gT51bllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT51blh gT51blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT51bh :x.j ≤ 40
      · exact pair fT51bhl gT51bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · by_cases hT51bhh :x.j ≤ 47
        · exact pair fT51bhhl gT51bhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · by_cases hT51bhhh :x.j ≤ 50
          · exact pair fT51bhhhl gT51bhhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
          · by_cases hT51bhhhh :x.j ≤ 52
            · by_cases hT51bhhhhl :x.j ≤ 51
              · by_cases hT51bhhhhll :x.b ≤ 117
                · exact pair fT51bhhhhlla gT51bhhhhlla hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
                · exact pair fT51bhhhhllb gT51bhhhhllb hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
              · exact pair fT51bhhhhlh gT51bhhhhlh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
            · exact pair fT51bhhhhh gT51bhhhhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT51:Packing rootT51 vT51:=
  ⟨checkT51 (Or.inl rfl),checkT51 (Or.inr (Or.inl rfl)),checkT51 (Or.inr (Or.inr rfl))⟩
def Ybz:Pass86.Tag:=⟨rootT51,vT51,by decide,by decide,packT51⟩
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
def vT52:Shape:= ⟨620690678769973248000,3742511785975931904000,97416019437710745600⟩
def rootT52:Shape:= ⟨144,54,16⟩
def tT52al:Shape:= ⟨11460900703220025600,125048785948769721600,184507757517788467200⟩
theorem fT52al:Front rootT52 vT52 tT52al 90 2 27:=
front93 [8,14,21] (by decide +kernel)
theorem gT52al:Back rootT52 tT52al 109 2 51:=
back93 [5,8,11,14,17,20,23,26,28,30,32,33,35,36,38,39,41,42,44,45,47,48] (by decide +kernel)
def tT52ah:Shape:= ⟨5730710763630451200,155307297497627750400,241334151739237324800⟩
theorem fT52ah:Front rootT52 vT52 tT52ah 90 28 52:=
front93 [34,40,46] (by decide +kernel)
theorem gT52ah:Back rootT52 tT52ah 143 2 26:=
back93 [5,8,11,14,17,20,23] (by decide +kernel)
def tT52b:Shape:= ⟨11460900703220025600,71719084943562835200,102121418128871164800⟩
theorem fT52b:Front rootT52 vT52 tT52b 143 2 52:=
front93 [8,14,21,27,34,40,43,46,47,48,49] (by decide +kernel)
theorem gT52b:Back rootT52 tT52b 53 2 52:=
back93 [5,8,11,14,18,21,24,27,31,34,37,40,43,44,45,46,47,48,49,51] (by decide +kernel)
theorem checkT52 (ha:Ray a):PairCheck rootT52 vT52 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT52 144 54 z ≤ dot vT52 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 144 at hb
  change x.j + y.j ≤ 54 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT52a :x.j ≤ 27
    · exact pair fT52al gT52al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT52ah gT52ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fT52b gT52b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT52:Packing rootT52 vT52:=
  ⟨checkT52 (Or.inl rfl),checkT52 (Or.inr (Or.inl rfl)),checkT52 (Or.inr (Or.inr rfl))⟩
def Yca:Pass86.Tag:=⟨rootT52,vT52,by decide,by decide,packT52⟩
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
def vT53:Shape:= ⟨670502023064976384000,4087214487482854348800,74963880878957107200⟩
def rootT53:Shape:= ⟨151,56,17⟩
def tT53al:Shape:= ⟨12177185803092841412,131233006515040340330,192864580197413299200⟩
theorem fT53al:Front rootT53 vT53 tT53al 90 2 28:=
front93 [8,15] (by decide +kernel)
theorem gT53al:Back rootT53 tT53al 114 2 52:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,43,44,45,46,47,48,49,50,51] (by decide +kernel)
def tT53ah:Shape:= ⟨6446967820480750934,162857256710430873600,253033703490712089600⟩
theorem fT53ah:Front rootT53 vT53 tT53ah 90 29 54:=
front93 [41,48] (by decide +kernel)
theorem gT53ah:Back rootT53 tT53ah 150 2 27:=
back93 [5,8,11,14,16,18,20,21,23,24,26] (by decide +kernel)
def tT53bl:Shape:= ⟨12177185803092841412,79799220909794556989,113890653369371334777⟩
theorem fT53bl:Front rootT53 vT53 tT53bl 150 2 28:=
front93 [8,15] (by decide +kernel)
theorem gT53bl:Back rootT53 tT53bl 60 2 54:=
back93 [5,8,10,12,15,19,22,25,28,32,35,38,41,43,45,47,48,50,51] (by decide +kernel)
def tT53bh:Shape:= ⟨6446967820480750934,68399067575346926934,102610895257465113600⟩
theorem fT53bh:Front rootT53 vT53 tT53bh 150 29 54:=
front93 [41,45,48,50,51] (by decide +kernel)
theorem gT53bh:Back rootT53 tT53bh 60 2 27:=
back93 [5,8,11,14,16,18,20,21,23,24,26] (by decide +kernel)
theorem checkT53 (ha:Ray a):PairCheck rootT53 vT53 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT53 151 56 z ≤ dot vT53 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 151 at hb
  change x.j + y.j ≤ 56 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT53a :x.j ≤ 28
    · exact pair fT53al gT53al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT53ah gT53ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT53b :x.j ≤ 28
    · exact pair fT53bl gT53bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT53bh gT53bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT53:Packing rootT53 vT53:=
  ⟨checkT53 (Or.inl rfl),checkT53 (Or.inr (Or.inl rfl)),checkT53 (Or.inr (Or.inr rfl))⟩
def Ycb:Pass86.Tag:=⟨rootT53,vT53,by decide,by decide,packT53⟩
end
end Koala6979.Solve12.Packs
