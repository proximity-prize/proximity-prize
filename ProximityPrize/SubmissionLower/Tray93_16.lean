import ProximityPrize.SubmissionLower.Tray93_8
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
def vT144:Shape:= ⟨803131929706738176000,3770755945570433894400,43669218879153561600⟩
def rootT144:Shape:= ⟨124,61,19⟩
def tT144al:Shape:= ⟨12893472024686557867,123126883012618205867,178665771507250577067⟩
theorem fT144al:Front rootT144 vT144 tT144al 90 2 30:=
front93 [9,16,23] (by decide +kernel)
theorem gT144al:Back rootT144 tT144al 104 2 54:=
back93 [5,8,10,12,14,15,19,22,25,28,32,35,38,41,43,45,47,48,50,51,53] (by decide +kernel)
def tT144ahl:Shape:= ⟨7163232505033175040,133735985461047398400,207906861020737996800⟩
theorem fT144ahl:Front rootT144 vT144 tT144ahl 90 31 45:=
front93 [38] (by decide +kernel)
theorem gT144ahl:Back rootT144 tT144ahl 123 2 30:=
back93 [5,7,9,11,13,16,20,23,25,27,29] (by decide +kernel)
def tT144ahh:Shape:= ⟨3582031125505044480,133735985461047398400,207906861020737996800⟩
theorem fT144ahh:Front rootT144 vT144 tT144ahh 90 46 59:=
front93 [52,56] (by decide +kernel)
theorem gT144ahh:Back rootT144 tT144ahh 123 2 15:=
back93 [5,8,10,12,14] (by decide +kernel)
def tT144bll:Shape:= ⟨12177185803092841412,74395606915167292236,105763277025504623436⟩
theorem fT144bll:Front rootT144 vT144 tT144bll 123 2 16:=
front93 [] (by decide +kernel)
theorem gT144bll:Back rootT144 tT144bll 33 2 51:=
back93 [5,8,14,26,33,39,45,48,50] (by decide +kernel)
def tT144blh:Shape:= ⟨10028334830112153600,61582204858213346743,87644755305081940115⟩
theorem fT144blh:Front rootT144 vT144 tT144blh 123 17 30:=
front93 [] (by decide +kernel)
theorem gT144blh:Back rootT144 tT144blh 33 2 44:=
back93 [4,7,12,18,23,29,34,37,39,41,42] (by decide +kernel)
def tT144bhl:Shape:= ⟨7163232505033175040,44480040096376135680,63485612649506165760⟩
theorem fT144bhl:Front rootT144 vT144 tT144bhl 123 31 45:=
front93 [] (by decide +kernel)
theorem gT144bhl:Back rootT144 tT144bhl 33 2 30:=
back93 [5,7,9,13,16,20,23,25,26,27,29] (by decide +kernel)
def tT144bhh:Shape:= ⟨3582031125505044480,36905986128649728000,57484052787491020800⟩
theorem fT144bhh:Front rootT144 vT144 tT144bhh 123 46 59:=
front93 [52,56] (by decide +kernel)
theorem gT144bhh:Back rootT144 tT144bhh 33 2 15:=
back93 [5,8,10,11,12,14] (by decide +kernel)
theorem checkT144 (ha:Ray a):PairCheck rootT144 vT144 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT144 124 61 z ≤ dot vT144 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 124 at hb
  change x.j + y.j ≤ 61 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT144a :x.j ≤ 30
    · exact pair fT144al gT144al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT144ah :x.j ≤ 45
      · exact pair fT144ahl gT144ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT144ahh gT144ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT144b :x.j ≤ 30
    · by_cases hT144bl :x.j ≤ 16
      · exact pair fT144bll gT144bll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT144blh gT144blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT144bh :x.j ≤ 45
      · exact pair fT144bhl gT144bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT144bhh gT144bhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT144:Packing rootT144 vT144:=
  ⟨checkT144 (Or.inl rfl),checkT144 (Or.inr (Or.inl rfl)),checkT144 (Or.inr (Or.inr rfl))⟩
def Yfo:Pass86.Tag:=⟨rootT144,vT144,by decide,by decide,packT144⟩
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
def vT145:Shape:= ⟨748578217221759283200,3780430079909892249600,66269550037997721600⟩
def rootT145:Shape:= ⟨130,59,18⟩
def tT145al:Shape:= ⟨12177185803092841412,122660708914166043106,178357236712832906542⟩
theorem fT145al:Front rootT145 vT145 tT145al 90 2 29:=
front93 [8,15] (by decide +kernel)
theorem gT145al:Back rootT145 tT145al 105 2 53:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,44,47,50] (by decide +kernel)
def tT145ah:Shape:= ⟨6446967820480750934,140207379072021504000,217935048236287795200⟩
theorem fT145ah:Front rootT145 vT145 tT145ah 90 30 57:=
front93 [36,43,50] (by decide +kernel)
theorem gT145ah:Back rootT145 tT145ah 129 2 29:=
back93 [5,8,10,12,14,15,17,19,22,26] (by decide +kernel)
def tT145bl:Shape:= ⟨12893472024686557867,78665341832096494934,111802695877152486400⟩
theorem fT145bl:Front rootT145 vT145 tT145bl 129 2 29:=
front93 [8,15] (by decide +kernel)
theorem gT145bl:Back rootT145 tT145bl 39 2 57:=
back93 [5,8,15,22,29,36,43,50,52,53,54] (by decide +kernel)
def tT145bh:Shape:= ⟨6446967820480750934,48445251159735739734,69878925564689083734⟩
theorem fT145bh:Front rootT145 vT145 tT145bh 129 30 57:=
front93 [43,50,52,54] (by decide +kernel)
theorem gT145bh:Back rootT145 tT145bh 39 2 29:=
back93 [5,8,10,12,14,15,17,19,22,23,24,26] (by decide +kernel)
theorem checkT145 (ha:Ray a):PairCheck rootT145 vT145 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT145 130 59 z ≤ dot vT145 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 130 at hb
  change x.j + y.j ≤ 59 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT145a :x.j ≤ 29
    · exact pair fT145al gT145al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT145ah gT145ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT145b :x.j ≤ 29
    · exact pair fT145bl gT145bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT145bh gT145bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT145:Packing rootT145 vT145:=
  ⟨checkT145 (Or.inl rfl),checkT145 (Or.inr (Or.inl rfl)),checkT145 (Or.inr (Or.inr rfl))⟩
def Yfp:Pass86.Tag:=⟨rootT145,vT145,by decide,by decide,packT145⟩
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
def vT146:Shape:= ⟨803131929706738176000,4101931397591206963200,47225989108546560000⟩
def rootT146:Shape:= ⟨136,61,19⟩
def tT146al:Shape:= ⟨12893472024686557867,128842608996292061867,187261315836297463467⟩
theorem fT146al:Front rootT146 vT146 tT146al 90 2 30:=
front93 [9,16] (by decide +kernel)
theorem gT146al:Back rootT146 tT146al 110 2 54:=
back93 [5,8,10,12,14,15,19,22,25,28,32,35,38,41,43,45,47,48,50,51,53] (by decide +kernel)
def tT146ahl:Shape:= ⟨7163232505033175040,143443075877508556800,222949141844062694400⟩
theorem fT146ahl:Front rootT146 vT146 tT146ahl 90 31 45:=
front93 [38] (by decide +kernel)
theorem gT146ahl:Back rootT146 tT146ahl 132 2 30:=
back93 [5,7,9,11,13,16,20,23,25,27,29] (by decide +kernel)
def tT146ahh:Shape:= ⟨3582031125505044480,146678772682995609600,227963235451837593600⟩
theorem fT146ahh:Front rootT146 vT146 tT146ahh 90 46 59:=
front93 [52,56] (by decide +kernel)
theorem gT146ahh:Back rootT146 tT146ahh 135 2 15:=
back93 [5,8,10,12,14] (by decide +kernel)
def tT146bll:Shape:= ⟨12893472024686557867,78665341832096494934,111802695877152486400⟩
theorem fT146bll:Front rootT146 vT146 tT146bll 135 2 16:=
front93 [9] (by decide +kernel)
theorem gT146bll:Back rootT146 tT146bll 45 2 54:=
back93 [5,8,12,15,22,28,35,41,45,48,51,53] (by decide +kernel)
def tT146blh:Shape:= ⟨10028334830112153600,61582204858213346743,87644755305081940115⟩
theorem fT146blh:Front rootT146 vT146 tT146blh 135 17 30:=
front93 [] (by decide +kernel)
theorem gT146blh:Back rootT146 tT146blh 45 2 44:=
back93 [4,7,10,12,15,18,23,26,29,32,34,37,38,39,41,42] (by decide +kernel)
def tT146bhl:Shape:= ⟨7163232505033175040,55581796263355422720,80215090634613964800⟩
theorem fT146bhl:Front rootT146 vT146 tT146bhl 135 31 45:=
front93 [] (by decide +kernel)
theorem gT146bhl:Back rootT146 tT146bhl 45 2 30:=
back93 [5,7,9,11,13,16,20,23,25,26,27,29] (by decide +kernel)
def tT146bhh:Shape:= ⟨3582031125505044480,49607868518384025600,77540427218590617600⟩
theorem fT146bhh:Front rootT146 vT146 tT146bhh 135 46 59:=
front93 [52,56] (by decide +kernel)
theorem gT146bhh:Back rootT146 tT146bhh 45 2 15:=
back93 [5,8,10,11,12,14] (by decide +kernel)
theorem checkT146 (ha:Ray a):PairCheck rootT146 vT146 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT146 136 61 z ≤ dot vT146 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 136 at hb
  change x.j + y.j ≤ 61 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT146a :x.j ≤ 30
    · exact pair fT146al gT146al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT146ah :x.j ≤ 45
      · exact pair fT146ahl gT146ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT146ahh gT146ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT146b :x.j ≤ 30
    · by_cases hT146bl :x.j ≤ 16
      · exact pair fT146bll gT146bll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT146blh gT146blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT146bh :x.j ≤ 45
      · exact pair fT146bhl gT146bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT146bhh gT146bhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT146:Packing rootT146 vT146:=
  ⟨checkT146 (Or.inl rfl),checkT146 (Or.inr (Or.inl rfl)),checkT146 (Or.inr (Or.inr rfl))⟩
def Yfq:Pass86.Tag:=⟨rootT146,vT146,by decide,by decide,packT146⟩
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
def vT147:Shape:= ⟨803131929706738176000,4157127306261335808000,47818784146778726400⟩
def rootT147:Shape:= ⟨138,61,19⟩
def tT147al:Shape:= ⟨12893472024686557867,129795229993571037867,188693906557805277867⟩
theorem fT147al:Front rootT147 vT147 tT147al 90 2 30:=
front93 [9,16] (by decide +kernel)
theorem gT147al:Back rootT147 tT147al 111 2 54:=
back93 [5,8,10,12,14,15,17,19,22,25,28,32,35,38,41,43,45,47,48,50,51,53] (by decide +kernel)
def tT147ahl:Shape:= ⟨7163232505033175040,144521641479337574400,224620506379987660800⟩
theorem fT147ahl:Front rootT147 vT147 tT147ahl 90 31 45:=
front93 [38] (by decide +kernel)
theorem gT147ahl:Back rootT147 tT147ahl 133 2 30:=
back93 [5,7,9,11,13,16,20,23,25,27,29] (by decide +kernel)
def tT147ahh:Shape:= ⟨3582031125505044480,148835903886653644800,231305964523687526400⟩
theorem fT147ahh:Front rootT147 vT147 tT147ahh 90 46 59:=
front93 [52,56] (by decide +kernel)
theorem gT147ahh:Back rootT147 tT147ahh 137 2 15:=
back93 [5,8,10,12,14] (by decide +kernel)
def tT147bll:Shape:= ⟨12893472024686557867,78665341832096494934,111802695877152486400⟩
theorem fT147bll:Front rootT147 vT147 tT147bll 137 2 16:=
front93 [9] (by decide +kernel)
theorem gT147bll:Back rootT147 tT147bll 47 2 55:=
back93 [5,8,12,15,22,28,35,42,49,52,53,54] (by decide +kernel)
def tT147blh:Shape:= ⟨10028334830112153600,63176324017195337143,90043775239291040915⟩
theorem fT147blh:Front rootT147 vT147 tT147blh 137 17 30:=
front93 [] (by decide +kernel)
theorem gT147blh:Back rootT147 tT147blh 47 2 44:=
back93 [4,7,10,12,15,18,23,26,29,32,34,37,38,39,41,42] (by decide +kernel)
def tT147bhl:Shape:= ⟨7163232505033175040,57483135436789770240,83080272606887147520⟩
theorem fT147bhl:Front rootT147 vT147 tT147bhl 137 31 45:=
front93 [] (by decide +kernel)
theorem gT147bhl:Back rootT147 tT147bhl 47 2 30:=
back93 [5,7,9,11,13,16,20,23,25,26,27,29] (by decide +kernel)
def tT147bhh:Shape:= ⟨3582031125505044480,51764999722042060800,80883156290440550400⟩
theorem fT147bhh:Front rootT147 vT147 tT147bhh 137 46 59:=
front93 [52,56] (by decide +kernel)
theorem gT147bhh:Back rootT147 tT147bhh 47 2 15:=
back93 [5,8,10,11,12,14] (by decide +kernel)
theorem checkT147 (ha:Ray a):PairCheck rootT147 vT147 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT147 138 61 z ≤ dot vT147 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 138 at hb
  change x.j + y.j ≤ 61 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT147a :x.j ≤ 30
    · exact pair fT147al gT147al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT147ah :x.j ≤ 45
      · exact pair fT147ahl gT147ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT147ahh gT147ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT147b :x.j ≤ 30
    · by_cases hT147bl :x.j ≤ 16
      · exact pair fT147bll gT147bll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT147blh gT147blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT147bh :x.j ≤ 45
      · exact pair fT147bhl gT147bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT147bhh gT147bhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT147:Packing rootT147 vT147:=
  ⟨checkT147 (Or.inl rfl),checkT147 (Or.inr (Or.inl rfl)),checkT147 (Or.inr (Or.inr rfl))⟩
def Yfr:Pass86.Tag:=⟨rootT147,vT147,by decide,by decide,packT147⟩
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
def vT148:Shape:= ⟨596723600080359014400,3766005460557271756800,74173487166142617600⟩
def rootT148:Shape:= ⟨148,53,16⟩
def tT148al:Shape:= ⟨11460900703220025600,126001102038148416000,186179122053713433600⟩
theorem fT148al:Front rootT148 vT148 tT148al 90 2 26:=
front93 [8,14] (by decide +kernel)
theorem gT148al:Back rootT148 tT148al 110 2 50:=
back93 [5,8,11,14,17,20,23,26,29,32,35,38,41,44,47] (by decide +kernel)
def tT148ah:Shape:= ⟨5730710763630451200,159621559904943820800,248019609882937190400⟩
theorem fT148ah:Front rootT148 vT148 tT148ah 90 27 51:=
front93 [33,39,45] (by decide +kernel)
theorem gT148ah:Back rootT148 tT148ah 147 2 26:=
back93 [5,8,11,14,17,20,23] (by decide +kernel)
def tT148bl:Shape:= ⟨11460900703220025600,75528349301077612800,107851781180295408000⟩
theorem fT148bl:Front rootT148 vT148 tT148bl 147 2 26:=
front93 [8,14] (by decide +kernel)
theorem gT148bl:Back rootT148 tT148bl 57 2 51:=
back93 [5,8,11,14,17,20,26,28,30,33,36,38,39,41,42,44,45,47,48] (by decide +kernel)
def tT148bh:Shape:= ⟨5730710763630451200,64096800529133683200,97596801649690214400⟩
theorem fT148bh:Front rootT148 vT148 tT148bh 147 27 51:=
front93 [39,45,47,48] (by decide +kernel)
theorem gT148bh:Back rootT148 tT148bh 57 2 26:=
back93 [5,8,11,14,17,20,23] (by decide +kernel)
theorem checkT148 (ha:Ray a):PairCheck rootT148 vT148 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT148 148 53 z ≤ dot vT148 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 148 at hb
  change x.j + y.j ≤ 53 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT148a :x.j ≤ 26
    · exact pair fT148al gT148al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT148ah gT148ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT148b :x.j ≤ 26
    · exact pair fT148bl gT148bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT148bh gT148bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT148:Packing rootT148 vT148:=
  ⟨checkT148 (Or.inl rfl),checkT148 (Or.inr (Or.inl rfl)),checkT148 (Or.inr (Or.inr rfl))⟩
def Yfs:Pass86.Tag:=⟨rootT148,vT148,by decide,by decide,packT148⟩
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
def vT149:Shape:= ⟨748578217221759283200,3620770314136975411200,63898368899554252800⟩
def rootT149:Shape:= ⟨124,59,18⟩
def tT149al:Shape:= ⟨12177185803092841412,119803276380541277365,174059464489935468424⟩
theorem fT149al:Front rootT149 vT149 tT149al 90 2 29:=
front93 [8,15] (by decide +kernel)
theorem gT149al:Back rootT149 tT149al 102 2 53:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,44,47,50] (by decide +kernel)
def tT149ah:Shape:= ⟨6446967820480750934,133735985461047398400,207906861020737996800⟩
theorem fT149ah:Front rootT149 vT149 tT149ah 90 30 57:=
front93 [36,43,50] (by decide +kernel)
theorem gT149ah:Back rootT149 tT149ah 123 2 29:=
back93 [5,8,10,12,14,15,17,19,22,26] (by decide +kernel)
def tT149bl:Shape:= ⟨12893472024686557867,78665341832096494934,111802695877152486400⟩
theorem fT149bl:Front rootT149 vT149 tT149bl 123 2 29:=
front93 [8,15] (by decide +kernel)
theorem gT149bl:Back rootT149 tT149bl 33 2 57:=
back93 [5,8,15,29,36,43,50,52,53,54] (by decide +kernel)
def tT149bh:Shape:= ⟨6446967820480750934,42744160755275400534,61283379250926370134⟩
theorem fT149bh:Front rootT149 vT149 tT149bh 123 30 57:=
front93 [43,50] (by decide +kernel)
theorem gT149bh:Back rootT149 tT149bh 33 2 29:=
back93 [5,8,10,12,14,15,17,19,22,23,24,26] (by decide +kernel)
theorem checkT149 (ha:Ray a):PairCheck rootT149 vT149 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT149 124 59 z ≤ dot vT149 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 124 at hb
  change x.j + y.j ≤ 59 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT149a :x.j ≤ 29
    · exact pair fT149al gT149al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT149ah gT149ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT149b :x.j ≤ 29
    · exact pair fT149bl gT149bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT149bh gT149bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT149:Packing rootT149 vT149:=
  ⟨checkT149 (Or.inl rfl),checkT149 (Or.inr (Or.inl rfl)),checkT149 (Or.inr (Or.inr rfl))⟩
def Yft:Pass86.Tag:=⟨rootT149,vT149,by decide,by decide,packT149⟩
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
def vT150:Shape:= ⟨775410476692817203200,3874178316172730572800,90006076532234649600⟩
def rootT150:Shape:= ⟨131,60,18⟩
def tT150al:Shape:= ⟨12893472024686557867,125984746004455133867,182963543671774020267⟩
theorem fT150al:Front rootT150 vT150 tT150al 90 2 30:=
front93 [9,16] (by decide +kernel)
theorem gT150al:Back rootT150 tT150al 107 2 54:=
back93 [5,8,10,12,14,15,19,22,25,28,32,35,38,41,43,45,47,48,50,51,53] (by decide +kernel)
def tT150ah:Shape:= ⟨6446967820480750934,141285944673850521600,219606412772212761600⟩
theorem fT150ah:Front rootT150 vT150 tT150ah 90 31 58:=
front93 [37,44,51] (by decide +kernel)
theorem gT150ah:Back rootT150 tT150ah 130 2 29:=
back93 [5,8,10,12,14,15,17,19,22,26] (by decide +kernel)
def tT150b:Shape:= ⟨12893472024686557867,78665341832096494934,111802695877152486400⟩
theorem fT150b:Front rootT150 vT150 tT150b 130 2 58:=
front93 [9,16,30,37,44,48,51,53,55] (by decide +kernel)
theorem gT150b:Back rootT150 tT150b 40 2 58:=
back93 [5,9,16,23,30,37,44,48,51,53,55,57] (by decide +kernel)
theorem checkT150 (ha:Ray a):PairCheck rootT150 vT150 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT150 131 60 z ≤ dot vT150 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 131 at hb
  change x.j + y.j ≤ 60 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT150a :x.j ≤ 30
    · exact pair fT150al gT150al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT150ah gT150ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fT150b gT150b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT150:Packing rootT150 vT150:=
  ⟨checkT150 (Or.inl rfl),checkT150 (Or.inr (Or.inl rfl)),checkT150 (Or.inr (Or.inr rfl))⟩
def Yfu:Pass86.Tag:=⟨rootT150,vT150,by decide,by decide,packT150⟩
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
def vT151:Shape:= ⟨596723600080359014400,3694771120015144396800,72987896596920883200⟩
def rootT151:Shape:= ⟨145,53,16⟩
def tT151al:Shape:= ⟨11460900703220025600,124096469859391027200,182836392981863500800⟩
theorem fT151al:Front rootT151 vT151 tT151al 90 2 26:=
front93 [8,14] (by decide +kernel)
theorem gT151al:Back rootT151 tT151al 108 2 50:=
back93 [5,8,11,14,17,20,23,26,29,32,35,38,41,44,47] (by decide +kernel)
def tT151ah:Shape:= ⟨5730710763630451200,156385863099456768000,243005516275162291200⟩
theorem fT151ah:Front rootT151 vT151 tT151ah 90 27 51:=
front93 [33,39,45] (by decide +kernel)
theorem gT151ah:Back rootT151 tT151ah 144 2 26:=
back93 [5,8,11,14,17,20,23] (by decide +kernel)
def tT151bl:Shape:= ⟨11460900703220025600,72671401032941529600,103554008891727225600⟩
theorem fT151bl:Front rootT151 vT151 tT151bl 144 2 26:=
front93 [8,14] (by decide +kernel)
theorem gT151bl:Back rootT151 tT151bl 54 2 51:=
back93 [5,8,11,14,20,26,30,33,36,38,39,41,42,44,45,47,48] (by decide +kernel)
def tT151bh:Shape:= ⟨5730710763630451200,61248084774305203200,92582708041915315200⟩
theorem fT151bh:Front rootT151 vT151 tT151bh 144 27 51:=
front93 [39,45,47,48] (by decide +kernel)
theorem gT151bh:Back rootT151 tT151bh 54 2 26:=
back93 [5,8,11,14,17,20,23] (by decide +kernel)
theorem checkT151 (ha:Ray a):PairCheck rootT151 vT151 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT151 145 53 z ≤ dot vT151 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 145 at hb
  change x.j + y.j ≤ 53 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT151a :x.j ≤ 26
    · exact pair fT151al gT151al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT151ah gT151ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT151b :x.j ≤ 26
    · exact pair fT151bl gT151bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT151bh gT151bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT151:Packing rootT151 vT151:=
  ⟨checkT151 (Or.inl rfl),checkT151 (Or.inr (Or.inl rfl)),checkT151 (Or.inr (Or.inr rfl))⟩
def Yfv:Pass86.Tag:=⟨rootT151,vT151,by decide,by decide,packT151⟩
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
def vT152:Shape:= ⟨670502023064976384000,3986505005197130496000,73383093453328128000⟩
def rootT152:Shape:= ⟨147,56,17⟩
def tT152al:Shape:= ⟨12177185803092841412,129328051492623829836,189521851125563366400⟩
theorem fT152al:Front rootT152 vT152 tT152al 90 2 28:=
front93 [8,15] (by decide +kernel)
theorem gT152al:Back rootT152 tT152al 112 2 52:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,43,44,45,46,47,48,49,50,51] (by decide +kernel)
def tT152ah:Shape:= ⟨6446967820480750934,158542994303114803200,246348245347012224000⟩
theorem fT152ah:Front rootT152 vT152 tT152ah 90 29 54:=
front93 [41,48] (by decide +kernel)
theorem gT152ah:Back rootT152 tT152ah 146 2 27:=
back93 [5,8,11,14,16,18,20,21,23,24,26] (by decide +kernel)
def tT152bl:Shape:= ⟨12177185803092841412,75989310864961536000,108160290405508083953⟩
theorem fT152bl:Front rootT152 vT152 tT152bl 146 2 28:=
front93 [8,15] (by decide +kernel)
theorem gT152bl:Back rootT152 tT152bl 56 2 54:=
back93 [5,8,10,12,15,19,22,25,28,32,35,38,41,43,45,47,48,50,51] (by decide +kernel)
def tT152bh:Shape:= ⟨6446967820480750934,64598340639040034134,95925437113765248000⟩
theorem fT152bh:Front rootT152 vT152 tT152bh 146 29 54:=
front93 [41,48,50,51] (by decide +kernel)
theorem gT152bh:Back rootT152 tT152bh 56 2 27:=
back93 [5,8,11,14,16,18,20,21,23,24,26] (by decide +kernel)
theorem checkT152 (ha:Ray a):PairCheck rootT152 vT152 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT152 147 56 z ≤ dot vT152 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 147 at hb
  change x.j + y.j ≤ 56 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT152a :x.j ≤ 28
    · exact pair fT152al gT152al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT152ah gT152ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT152b :x.j ≤ 28
    · exact pair fT152bl gT152bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT152bh gT152bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT152:Packing rootT152 vT152:=
  ⟨checkT152 (Or.inl rfl),checkT152 (Or.inr (Or.inl rfl)),checkT152 (Or.inr (Or.inr rfl))⟩
def Yfw:Pass86.Tag:=⟨rootT152,vT152,by decide,by decide,packT152⟩
end
end Koala6979.Solve12.Packs
