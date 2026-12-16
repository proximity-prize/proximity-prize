import ProximityPrize.SubmissionLower.Tray93_9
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
def vT153:Shape:= ⟨695901692145312460800,3547601185802594918400,88524087951139430400⟩
def rootT153:Shape:= ⟨127,57,17⟩
def tT153al:Shape:= ⟨12177185803092841412,119803276380541277365,174059464489935468424⟩
theorem fT153al:Front rootT153 vT153 tT153al 90 2 28:=
front93 [8,15] (by decide +kernel)
theorem gT153al:Back rootT153 tT153al 102 2 52:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,43,44,45,46,47,48,49,50,51] (by decide +kernel)
def tT153ah:Shape:= ⟨6446967820480750934,136971682266534451200,212920954628512896000⟩
theorem fT153ah:Front rootT153 vT153 tT153ah 90 29 55:=
front93 [35,42,49] (by decide +kernel)
theorem gT153ah:Back rootT153 tT153ah 126 2 28:=
back93 [5,8,10,12,14,15,17,19,22,25,26,27] (by decide +kernel)
def tT153b:Shape:= ⟨12177185803092841412,74395606915167292236,105763277025504623436⟩
theorem fT153b:Front rootT153 vT153 tT153b 126 2 55:=
front93 [8,15,28,35,42,46,49,50,51,52] (by decide +kernel)
theorem gT153b:Back rootT153 tT153b 36 2 55:=
back93 [5,8,15,22,28,35,42,46,49,50,51,52,54] (by decide +kernel)
theorem checkT153 (ha:Ray a):PairCheck rootT153 vT153 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT153 127 57 z ≤ dot vT153 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 127 at hb
  change x.j + y.j ≤ 57 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT153a :x.j ≤ 28
    · exact pair fT153al gT153al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT153ah gT153ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fT153b gT153b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT153:Packing rootT153 vT153:=
  ⟨checkT153 (Or.inl rfl),checkT153 (Or.inr (Or.inl rfl)),checkT153 (Or.inr (Or.inr rfl))⟩
def Yfx:Pass86.Tag:=⟨rootT153,vT153,by decide,by decide,packT153⟩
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
def vT154:Shape:= ⟨748578217221759283200,4339239260115101184000,74568684022549862400⟩
def rootT154:Shape:= ⟨151,59,18⟩
def tT154al:Shape:= ⟨12177185803092841412,133137961537456850824,196207309269263232000⟩
theorem fT154al:Front rootT154 vT154 tT154al 90 2 29:=
front93 [15] (by decide +kernel)
theorem gT154al:Back rootT154 tT154al 116 2 53:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,44,47,50] (by decide +kernel)
def tT154ah:Shape:= ⟨6446967820480750934,162857256710430873600,253033703490712089600⟩
theorem fT154ah:Front rootT154 vT154 tT154ah 90 30 57:=
front93 [43,50] (by decide +kernel)
theorem gT154ah:Back rootT154 tT154ah 150 2 29:=
back93 [5,8,10,12,14,15,17,19,22,26] (by decide +kernel)
def tT154bl:Shape:= ⟨12893472024686557867,81211559132343261867,115631779760906743467⟩
theorem fT154bl:Front rootT154 vT154 tT154bl 150 2 29:=
front93 [8,15] (by decide +kernel)
theorem gT154bl:Back rootT154 tT154bl 60 2 57:=
back93 [5,8,10,12,15,19,22,26,29,33,36,40,43,47,50,52,53,54] (by decide +kernel)
def tT154bh:Shape:= ⟨6446967820480750934,68399067575346926934,102610895257465113600⟩
theorem fT154bh:Front rootT154 vT154 tT154bh 150 30 57:=
front93 [43,50,52,54] (by decide +kernel)
theorem gT154bh:Back rootT154 tT154bh 60 2 29:=
back93 [5,8,10,12,14,15,17,19,20,21,22,23,24,26] (by decide +kernel)
theorem checkT154 (ha:Ray a):PairCheck rootT154 vT154 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT154 151 59 z ≤ dot vT154 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 151 at hb
  change x.j + y.j ≤ 59 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT154a :x.j ≤ 29
    · exact pair fT154al gT154al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT154ah gT154ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT154b :x.j ≤ 29
    · exact pair fT154bl gT154bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT154bh gT154bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT154:Packing rootT154 vT154:=
  ⟨checkT154 (Or.inl rfl),checkT154 (Or.inr (Or.inl rfl)),checkT154 (Or.inr (Or.inr rfl))⟩
def Yfy:Pass86.Tag:=⟨rootT154,vT154,by decide,by decide,packT154⟩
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
def vT155:Shape:= ⟨596723600080359014400,3837239801099399116800,75359077735364352000⟩
def rootT155:Shape:= ⟨151,53,16⟩
def tT155al:Shape:= ⟨11460900703220025600,126953418127527110400,187850486589638400000⟩
theorem fT155al:Front rootT155 vT155 tT155al 90 2 26:=
front93 [8,14] (by decide +kernel)
theorem gT155al:Back rootT155 tT155al 111 2 50:=
back93 [5,8,11,14,17,20,23,26,29,32,35,38,41,44,47] (by decide +kernel)
def tT155ah:Shape:= ⟨5730710763630451200,161778691108601856000,251362338954787123200⟩
theorem fT155ah:Front rootT155 vT155 tT155ah 90 27 51:=
front93 [33,39,45] (by decide +kernel)
theorem gT155ah:Back rootT155 tT155ah 149 2 26:=
back93 [5,8,11,14,17,20,23] (by decide +kernel)
def tT155bl:Shape:= ⟨11460900703220025600,78385297569213696000,112149553468863590400⟩
theorem fT155bl:Front rootT155 vT155 tT155bl 150 2 26:=
front93 [8,14] (by decide +kernel)
theorem gT155bl:Back rootT155 tT155bl 60 2 51:=
back93 [5,8,11,14,17,20,23,26,28,30,33,36,38,39,41,42,44,45,47,48] (by decide +kernel)
def tT155bh:Shape:= ⟨5730710763630451200,66945516283962163200,102610895257465113600⟩
theorem fT155bh:Front rootT155 vT155 tT155bh 150 27 51:=
front93 [39,45,47,48] (by decide +kernel)
theorem gT155bh:Back rootT155 tT155bh 60 2 26:=
back93 [5,8,11,14,17,20,23] (by decide +kernel)
theorem checkT155 (ha:Ray a):PairCheck rootT155 vT155 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT155 151 53 z ≤ dot vT155 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 151 at hb
  change x.j + y.j ≤ 53 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT155a :x.j ≤ 26
    · exact pair fT155al gT155al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT155ah gT155ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT155b :x.j ≤ 26
    · exact pair fT155bl gT155bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT155bh gT155bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT155:Packing rootT155 vT155:=
  ⟨checkT155 (Or.inl rfl),checkT155 (Or.inr (Or.inl rfl)),checkT155 (Or.inr (Or.inr rfl))⟩
def Yfz:Pass86.Tag:=⟨rootT155,vT155,by decide,by decide,packT155⟩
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
def vT156:Shape:= ⟨803131929706738176000,3660364128230176204800,42483628802689228800⟩
def rootT156:Shape:= ⟨120,61,19⟩
def tT156al:Shape:= ⟨12893472024686557867,121221641018060253867,175800590064234948267⟩
theorem fT156al:Front rootT156 vT156 tT156al 90 2 30:=
front93 [9,16,23] (by decide +kernel)
theorem gT156al:Back rootT156 tT156al 102 2 54:=
back93 [5,8,10,12,14,15,19,22,25,28,32,35,38,41,43,45,47,48,50,51,53] (by decide +kernel)
def tT156ahl:Shape:= ⟨7163232505033175040,129421723053731328000,201221402877038131200⟩
theorem fT156ahl:Front rootT156 vT156 tT156ahl 90 31 45:=
front93 [38] (by decide +kernel)
theorem gT156ahl:Back rootT156 tT156ahl 119 2 30:=
back93 [5,7,9,11,13,16,20,23,25,27,29] (by decide +kernel)
def tT156ahh:Shape:= ⟨3582031125505044480,129421723053731328000,201221402877038131200⟩
theorem fT156ahh:Front rootT156 vT156 tT156ahh 90 46 59:=
front93 [52,56] (by decide +kernel)
theorem gT156ahh:Back rootT156 tT156ahh 119 2 15:=
back93 [5,8,10,12,14] (by decide +kernel)
def tT156bll:Shape:= ⟨11460900703220025600,70125259891088832000,99723819503891059200⟩
theorem fT156bll:Front rootT156 vT156 tT156bll 119 2 16:=
front93 [] (by decide +kernel)
theorem gT156bll:Back rootT156 tT156bll 29 2 50:=
back93 [5,8,14,26,32,38,44,47] (by decide +kernel)
def tT156blh:Shape:= ⟨10028334830112153600,61582204858213346743,87644755305081940115⟩
theorem fT156blh:Front rootT156 vT156 tT156blh 119 17 30:=
front93 [] (by decide +kernel)
theorem gT156blh:Back rootT156 tT156blh 29 2 44:=
back93 [4,7,12,23,29,34,37,39,41,42] (by decide +kernel)
def tT156bhl:Shape:= ⟨7163232505033175040,44480040096376135680,63485612649506165760⟩
theorem fT156bhl:Front rootT156 vT156 tT156bhl 119 31 45:=
front93 [] (by decide +kernel)
theorem gT156bhl:Back rootT156 tT156bhl 29 2 30:=
back93 [5,7,9,13,16,20,23,25,27,29] (by decide +kernel)
def tT156bhh:Shape:= ⟨3582031125505044480,33120870476837253120,50798594643791155200⟩
theorem fT156bhh:Front rootT156 vT156 tT156bhh 119 46 59:=
front93 [52,56] (by decide +kernel)
theorem gT156bhh:Back rootT156 tT156bhh 29 2 15:=
back93 [5,8,10,11,12,14] (by decide +kernel)
theorem checkT156 (ha:Ray a):PairCheck rootT156 vT156 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT156 120 61 z ≤ dot vT156 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 120 at hb
  change x.j + y.j ≤ 61 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT156a :x.j ≤ 30
    · exact pair fT156al gT156al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT156ah :x.j ≤ 45
      · exact pair fT156ahl gT156ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT156ahh gT156ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT156b :x.j ≤ 30
    · by_cases hT156bl :x.j ≤ 16
      · exact pair fT156bll gT156bll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT156blh gT156blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT156bh :x.j ≤ 45
      · exact pair fT156bhl gT156bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT156bhh gT156bhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT156:Packing rootT156 vT156:=
  ⟨checkT156 (Or.inl rfl),checkT156 (Or.inr (Or.inl rfl)),checkT156 (Or.inr (Or.inr rfl))⟩
def Yga:Pass86.Tag:=⟨rootT156,vT156,by decide,by decide,packT156⟩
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
def vT157:Shape:= ⟨775410476692817203200,3576578178393137203200,84572118401552179200⟩
def rootT157:Shape:= ⟨120,60,18⟩
def tT157al:Shape:= ⟨12893472024686557867,121221641018060253867,175800590064234948267⟩
theorem fT157al:Front rootT157 vT157 tT157al 90 2 30:=
front93 [9,16,23] (by decide +kernel)
theorem gT157al:Back rootT157 tT157al 102 2 54:=
back93 [5,8,10,12,14,15,19,22,25,28,32,35,38,41,43,45,47,48,50,51,53] (by decide +kernel)
def tT157ah:Shape:= ⟨6446967820480750934,129421723053731328000,201221402877038131200⟩
theorem fT157ah:Front rootT157 vT157 tT157ah 90 31 58:=
front93 [37,44,51] (by decide +kernel)
theorem gT157ah:Back rootT157 tT157ah 119 2 29:=
back93 [5,8,10,12,14,15,17,19,22,26] (by decide +kernel)
def tT157b:Shape:= ⟨12893472024686557867,78665341832096494934,111802695877152486400⟩
theorem fT157b:Front rootT157 vT157 tT157b 119 2 58:=
front93 [9,16,30,37,44,48,51,53,55] (by decide +kernel)
theorem gT157b:Back rootT157 tT157b 29 2 58:=
back93 [5,9,16,23,30,37,44,48,51,53,55,57] (by decide +kernel)
theorem checkT157 (ha:Ray a):PairCheck rootT157 vT157 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT157 120 60 z ≤ dot vT157 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 120 at hb
  change x.j + y.j ≤ 60 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT157a :x.j ≤ 30
    · exact pair fT157al gT157al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT157ah gT157ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fT157b gT157b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT157:Packing rootT157 vT157:=
  ⟨checkT157 (Or.inl rfl),checkT157 (Or.inr (Or.inl rfl)),checkT157 (Or.inr (Or.inr rfl))⟩
def Ygb:Pass86.Tag:=⟨rootT157,vT157,by decide,by decide,packT157⟩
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
def vT158:Shape:= ⟨620690678769973248000,3936026803564086681600,101367988987297996800⟩
def rootT158:Shape:= ⟨152,54,16⟩
def tT158al:Shape:= ⟨11460900703220025600,128858050306284499200,191193215661488332800⟩
theorem fT158al:Front rootT158 vT158 tT158al 90 2 27:=
front93 [8,14,21] (by decide +kernel)
theorem gT158al:Back rootT158 tT158al 113 2 51:=
back93 [5,8,11,14,17,20,23,26,28,30,32,33,35,36,38,39,41,42,44,45,47,48] (by decide +kernel)
def tT158ah:Shape:= ⟨5730710763630451200,163935822312259891200,254705068026637056000⟩
theorem fT158ah:Front rootT158 vT158 tT158ah 90 28 52:=
front93 [40,46] (by decide +kernel)
theorem gT158ah:Back rootT158 tT158ah 151 2 26:=
back93 [5,8,11,14,17,20,23] (by decide +kernel)
def tT158b:Shape:= ⟨11460900703220025600,79337613658592390400,113582144231719651200⟩
theorem fT158b:Front rootT158 vT158 tT158b 151 2 52:=
front93 [8,14,21,27,34,40,43,46,47,48,49] (by decide +kernel)
theorem gT158b:Back rootT158 tT158b 61 2 52:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,43,44,45,46,47,48,49,51] (by decide +kernel)
theorem checkT158 (ha:Ray a):PairCheck rootT158 vT158 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT158 152 54 z ≤ dot vT158 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 152 at hb
  change x.j + y.j ≤ 54 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT158a :x.j ≤ 27
    · exact pair fT158al gT158al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT158ah gT158ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fT158b gT158b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT158:Packing rootT158 vT158:=
  ⟨checkT158 (Or.inl rfl),checkT158 (Or.inr (Or.inl rfl)),checkT158 (Or.inr (Or.inr rfl))⟩
def Ygc:Pass86.Tag:=⟨rootT158,vT158,by decide,by decide,packT158⟩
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
def vT159:Shape:= ⟨775410476692817203200,3630687294353063270400,85560110788948992000⟩
def rootT159:Shape:= ⟨122,60,18⟩
def tT159al:Shape:= ⟨12893472024686557867,122174262015339229867,177233180785742762667⟩
theorem fT159al:Front rootT159 vT159 tT159al 90 2 30:=
front93 [9,16,23] (by decide +kernel)
theorem gT159al:Back rootT159 tT159al 103 2 54:=
back93 [5,8,10,12,14,15,19,22,25,28,32,35,38,41,43,45,47,48,50,51,53] (by decide +kernel)
def tT159ah:Shape:= ⟨6446967820480750934,131578854257389363200,204564131948888064000⟩
theorem fT159ah:Front rootT159 vT159 tT159ah 90 31 58:=
front93 [37,44,51] (by decide +kernel)
theorem gT159ah:Back rootT159 tT159ah 121 2 29:=
back93 [5,8,10,12,14,15,17,19,22,26] (by decide +kernel)
def tT159b:Shape:= ⟨12893472024686557867,78665341832096494934,111802695877152486400⟩
theorem fT159b:Front rootT159 vT159 tT159b 121 2 58:=
front93 [9,16,30,37,44,48,51,53,55] (by decide +kernel)
theorem gT159b:Back rootT159 tT159b 31 2 58:=
back93 [5,9,16,23,30,37,44,48,51,53,55,57] (by decide +kernel)
theorem checkT159 (ha:Ray a):PairCheck rootT159 vT159 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT159 122 60 z ≤ dot vT159 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 122 at hb
  change x.j + y.j ≤ 60 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT159a :x.j ≤ 30
    · exact pair fT159al gT159al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT159ah gT159ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fT159b gT159b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT159:Packing rootT159 vT159:=
  ⟨checkT159 (Or.inl rfl),checkT159 (Or.inr (Or.inl rfl)),checkT159 (Or.inr (Or.inr rfl))⟩
def Ygd:Pass86.Tag:=⟨rootT159,vT159,by decide,by decide,packT159⟩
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
def vT160:Shape:= ⟨549777436566799564800,3321844728918580224000,93958046081821900800⟩
def rootT160:Shape:= ⟨136,51,15⟩
def tT160al:Shape:= ⟨10744616949412290560,116959064161812316160,172808205766313702400⟩
theorem fT160al:Front rootT160 vT160 tT160al 90 2 25:=
front93 [7,13] (by decide +kernel)
theorem gT160al:Back rootT160 tT160al 102 2 49:=
back93 [4,5,6,7,10,13,16,19,22,25,28,31,34,37,38,39,40,41,42,43,44,45,46,48] (by decide +kernel)
def tT160ah:Shape:= ⟨5730710763630451200,146678772682995609600,227963235451837593600⟩
theorem fT160ah:Front rootT160 vT160 tT160ah 90 26 49:=
front93 [31,37,43] (by decide +kernel)
theorem gT160ah:Back rootT160 tT160ah 135 2 25:=
back93 [4,5,6,7,10,13,16,19,22,23,24] (by decide +kernel)
def tT160b:Shape:= ⟨10744616949412290560,65854178338431262720,93684315578318653440⟩
theorem fT160b:Front rootT160 vT160 tT160b 135 2 49:=
front93 [7,13,25,31,37,40,43,44,45,46] (by decide +kernel)
theorem gT160b:Back rootT160 tT160b 45 2 49:=
back93 [4,7,10,13,16,19,25,31,34,37,40,43,44,45,46,48] (by decide +kernel)
theorem checkT160 (ha:Ray a):PairCheck rootT160 vT160 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT160 136 51 z ≤ dot vT160 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 136 at hb
  change x.j + y.j ≤ 51 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT160a :x.j ≤ 25
    · exact pair fT160al gT160al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT160ah gT160ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fT160b gT160b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT160:Packing rootT160 vT160:=
  ⟨checkT160 (Or.inl rfl),checkT160 (Or.inr (Or.inl rfl)),checkT160 (Or.inr (Or.inr rfl))⟩
def Yge:Pass86.Tag:=⟨rootT160,vT160,by decide,by decide,packT160⟩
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
def vT161:Shape:= ⟨803131929706738176000,3687962082565240627200,42780026321805312000⟩
def rootT161:Shape:= ⟨121,61,19⟩
def tT161al:Shape:= ⟨12893472024686557867,121221641018060253867,175800590064234948267⟩
theorem fT161al:Front rootT161 vT161 tT161al 90 2 30:=
front93 [9,16,23] (by decide +kernel)
theorem gT161al:Back rootT161 tT161al 102 2 54:=
back93 [5,8,10,12,14,15,19,22,25,28,32,35,38,41,43,45,47,48,50,51,53] (by decide +kernel)
def tT161ahl:Shape:= ⟨7163232505033175040,130500288655560345600,202892767412963097600⟩
theorem fT161ahl:Front rootT161 vT161 tT161ahl 90 31 45:=
front93 [38] (by decide +kernel)
theorem gT161ahl:Back rootT161 tT161ahl 120 2 30:=
back93 [5,7,9,11,13,16,20,23,25,27,29] (by decide +kernel)
def tT161ahh:Shape:= ⟨3582031125505044480,130500288655560345600,202892767412963097600⟩
theorem fT161ahh:Front rootT161 vT161 tT161ahh 90 46 59:=
front93 [52,56] (by decide +kernel)
theorem gT161ahh:Back rootT161 tT161ahh 120 2 15:=
back93 [5,8,10,12,14] (by decide +kernel)
def tT161bll:Shape:= ⟨11460900703220025600,70125259891088832000,99723819503891059200⟩
theorem fT161bll:Front rootT161 vT161 tT161bll 120 2 16:=
front93 [] (by decide +kernel)
theorem gT161bll:Back rootT161 tT161bll 30 2 50:=
back93 [5,8,14,26,32,38,44,47] (by decide +kernel)
def tT161blh:Shape:= ⟨10028334830112153600,61582204858213346743,87644755305081940115⟩
theorem fT161blh:Front rootT161 vT161 tT161blh 120 17 30:=
front93 [] (by decide +kernel)
theorem gT161blh:Back rootT161 tT161blh 30 2 44:=
back93 [4,7,12,23,29,34,37,39,41,42] (by decide +kernel)
def tT161bhl:Shape:= ⟨7163232505033175040,44480040096376135680,63485612649506165760⟩
theorem fT161bhl:Front rootT161 vT161 tT161bhl 120 31 45:=
front93 [] (by decide +kernel)
theorem gT161bhl:Back rootT161 tT161bhl 30 2 30:=
back93 [5,7,9,13,16,20,23,25,27,29] (by decide +kernel)
def tT161bhh:Shape:= ⟨3582031125505044480,34067149389790371840,52469959179716121600⟩
theorem fT161bhh:Front rootT161 vT161 tT161bhh 120 46 59:=
front93 [52,56] (by decide +kernel)
theorem gT161bhh:Back rootT161 tT161bhh 30 2 15:=
back93 [5,8,10,11,12,14] (by decide +kernel)
theorem checkT161 (ha:Ray a):PairCheck rootT161 vT161 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT161 121 61 z ≤ dot vT161 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 121 at hb
  change x.j + y.j ≤ 61 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT161a :x.j ≤ 30
    · exact pair fT161al gT161al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT161ah :x.j ≤ 45
      · exact pair fT161ahl gT161ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT161ahh gT161ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT161b :x.j ≤ 30
    · by_cases hT161bl :x.j ≤ 16
      · exact pair fT161bll gT161bll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT161blh gT161blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT161bh :x.j ≤ 45
      · exact pair fT161bhl gT161bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT161bhh gT161bhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT161:Packing rootT161 vT161:=
  ⟨checkT161 (Or.inl rfl),checkT161 (Or.inr (Or.inl rfl)),checkT161 (Or.inr (Or.inr rfl))⟩
def Ygf:Pass86.Tag:=⟨rootT161,vT161,by decide,by decide,packT161⟩
end
end Koala6979.Solve12.Packs
