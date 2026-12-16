import ProximityPrize.SubmissionLower.Tray93_2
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
def vT90:Shape:= ⟨722190554768511590400,3608408050322931302400,44558411436501811200⟩
def rootT90:Shape:= ⟨126,58,18⟩
def tT90al:Shape:= ⟨12177185803092841412,120755753891749532612,175492055230901281130⟩
theorem fT90al:Front rootT90 vT90 tT90al 90 2 29:=
front93 [8,15] (by decide +kernel)
theorem gT90al:Back rootT90 tT90al 103 2 53:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,44,47,50] (by decide +kernel)
def tT90ah:Shape:= ⟨6446967820480750934,135893116664705433600,211249590092587929600⟩
theorem fT90ah:Front rootT90 vT90 tT90ah 90 30 56:=
front93 [36,43,50,53] (by decide +kernel)
theorem gT90ah:Back rootT90 tT90ah 125 2 28:=
back93 [5,8,10,12,14,15,17,19,22,25,26,27] (by decide +kernel)
def tT90bll:Shape:= ⟨12177185803092841412,74395606915167292236,105763277025504623436⟩
theorem fT90bll:Front rootT90 vT90 tT90bll 125 2 15:=
front93 [8] (by decide +kernel)
theorem gT90bll:Back rootT90 tT90bll 35 2 51:=
back93 [5,8,14,26,33,39,45,48,50] (by decide +kernel)
def tT90blh:Shape:= ⟨10028334830112153600,61582204858213346743,87644755305081940115⟩
theorem fT90blh:Front rootT90 vT90 tT90blh 125 16 29:=
front93 [] (by decide +kernel)
theorem gT90blh:Back rootT90 tT90blh 35 2 42:=
back93 [4,7,12,17,22,32,37,40,41] (by decide +kernel)
def tT90bh:Shape:= ⟨6446967820480750934,44644524223428846934,64148561355513941334⟩
theorem fT90bh:Front rootT90 vT90 tT90bh 125 30 56:=
front93 [43,50,53] (by decide +kernel)
theorem gT90bh:Back rootT90 tT90bh 35 2 28:=
back93 [5,8,10,12,14,15,17,19,22,23,24,25,26,27] (by decide +kernel)
theorem checkT90 (ha:Ray a):PairCheck rootT90 vT90 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT90 126 58 z ≤ dot vT90 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 126 at hb
  change x.j + y.j ≤ 58 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT90a :x.j ≤ 29
    · exact pair fT90al gT90al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT90ah gT90ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT90b :x.j ≤ 29
    · by_cases hT90bl :x.j ≤ 15
      · exact pair fT90bll gT90bll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT90blh gT90blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT90bh gT90bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT90:Packing rootT90 vT90:=
  ⟨checkT90 (Or.inl rfl),checkT90 (Or.inr (Or.inl rfl)),checkT90 (Or.inr (Or.inr rfl))⟩
def Ydm:Pass86.Tag:=⟨rootT90,vT90,by decide,by decide,packT90⟩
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
def vT91:Shape:= ⟨775410476692817203200,4279996685872176076800,97416019437710745600⟩
def rootT91:Shape:= ⟨146,60,18⟩
def tT91al:Shape:= ⟨12893472024686557867,133605713982686941867,194535944733338265600⟩
theorem fT91al:Front rootT91 vT91 tT91al 90 2 30:=
front93 [9,16] (by decide +kernel)
theorem gT91al:Back rootT91 tT91al 115 2 54:=
back93 [5,8,10,12,14,15,17,19,22,25,28,32,35,38,41,43,45,47,48,50,51,53] (by decide +kernel)
def tT91ah:Shape:= ⟨6446967820480750934,157464428701285785600,244676880811087257600⟩
theorem fT91ah:Front rootT91 vT91 tT91ah 90 31 58:=
front93 [44,51] (by decide +kernel)
theorem gT91ah:Back rootT91 tT91ah 145 2 29:=
back93 [5,8,10,12,14,15,17,19,22,26] (by decide +kernel)
def tT91b:Shape:= ⟨12893472024686557867,78665341832096494934,111802695877152486400⟩
theorem fT91b:Front rootT91 vT91 tT91b 145 2 58:=
front93 [9,16,30,37,44,48,51,53,55] (by decide +kernel)
theorem gT91b:Back rootT91 tT91b 55 2 58:=
back93 [5,7,9,13,16,23,27,30,34,37,41,44,46,48,51,53,55,57] (by decide +kernel)
theorem checkT91 (ha:Ray a):PairCheck rootT91 vT91 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT91 146 60 z ≤ dot vT91 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 146 at hb
  change x.j + y.j ≤ 60 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT91a :x.j ≤ 30
    · exact pair fT91al gT91al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT91ah gT91ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fT91b gT91b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT91:Packing rootT91 vT91:=
  ⟨checkT91 (Or.inl rfl),checkT91 (Or.inr (Or.inl rfl)),checkT91 (Or.inr (Or.inr rfl))⟩
def Ydn:Pass86.Tag:=⟨rootT91,vT91,by decide,by decide,packT91⟩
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
def vT92:Shape:= ⟨670502023064976384000,3608844446625666048000,67455140607219456000⟩
def rootT92:Shape:= ⟨132,56,17⟩
def tT92al:Shape:= ⟨12177185803092841412,122660708914166043106,178357236712832906542⟩
theorem fT92al:Front rootT92 vT92 tT92al 90 2 28:=
front93 [8,15] (by decide +kernel)
theorem gT92al:Back rootT92 tT92al 105 2 52:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,43,44,45,46,47,48,49,50,51] (by decide +kernel)
def tT92ah:Shape:= ⟨6446967820480750934,142364510275679539200,221277777308137728000⟩
theorem fT92ah:Front rootT92 vT92 tT92ah 90 29 54:=
front93 [35,41,48] (by decide +kernel)
theorem gT92ah:Back rootT92 tT92ah 131 2 27:=
back93 [5,8,11,14,16,18,20,21,23,24,26] (by decide +kernel)
def tT92bl:Shape:= ⟨12177185803092841412,74395606915167292236,105763277025504623436⟩
theorem fT92bl:Front rootT92 vT92 tT92bl 131 2 28:=
front93 [8,15] (by decide +kernel)
theorem gT92bl:Back rootT92 tT92bl 41 2 54:=
back93 [5,8,12,15,22,28,35,41,45,48,50,51] (by decide +kernel)
def tT92bh:Shape:= ⟨6446967820480750934,50345614627889186134,72744107669276654934⟩
theorem fT92bh:Front rootT92 vT92 tT92bh 131 29 54:=
front93 [41,48] (by decide +kernel)
theorem gT92bh:Back rootT92 tT92bh 41 2 27:=
back93 [5,8,11,14,16,18,20,21,23,24,26] (by decide +kernel)
theorem checkT92 (ha:Ray a):PairCheck rootT92 vT92 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT92 132 56 z ≤ dot vT92 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 132 at hb
  change x.j + y.j ≤ 56 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT92a :x.j ≤ 28
    · exact pair fT92al gT92al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT92ah gT92ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT92b :x.j ≤ 28
    · exact pair fT92bl gT92bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT92bh gT92bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT92:Packing rootT92 vT92:=
  ⟨checkT92 (Or.inl rfl),checkT92 (Or.inr (Or.inl rfl)),checkT92 (Or.inr (Or.inr rfl))⟩
def Ydo:Pass86.Tag:=⟨rootT92,vT92,by decide,by decide,packT92⟩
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
def vT93:Shape:= ⟨803131929706738176000,3743157991235369472000,43372821360037478400⟩
def rootT93:Shape:= ⟨123,61,19⟩
def tT93al:Shape:= ⟨12893472024686557867,122174262015339229867,177233180785742762667⟩
theorem fT93al:Front rootT93 vT93 tT93al 90 2 30:=
front93 [9,16,23] (by decide +kernel)
theorem gT93al:Back rootT93 tT93al 103 2 54:=
back93 [5,8,10,12,14,15,19,22,25,28,32,35,38,41,43,45,47,48,50,51,53] (by decide +kernel)
def tT93ahl:Shape:= ⟨7163232505033175040,132657419859218380800,206235496484813030400⟩
theorem fT93ahl:Front rootT93 vT93 tT93ahl 90 31 45:=
front93 [38] (by decide +kernel)
theorem gT93ahl:Back rootT93 tT93ahl 122 2 30:=
back93 [5,7,9,11,13,16,20,23,25,27,29] (by decide +kernel)
def tT93ahh:Shape:= ⟨3582031125505044480,132657419859218380800,206235496484813030400⟩
theorem fT93ahh:Front rootT93 vT93 tT93ahh 90 46 59:=
front93 [52,56] (by decide +kernel)
theorem gT93ahh:Back rootT93 tT93ahh 122 2 15:=
back93 [5,8,10,12,14] (by decide +kernel)
def tT93bll:Shape:= ⟨12177185803092841412,74395606915167292236,105763277025504623436⟩
theorem fT93bll:Front rootT93 vT93 tT93bll 122 2 16:=
front93 [] (by decide +kernel)
theorem gT93bll:Back rootT93 tT93bll 32 2 51:=
back93 [5,8,14,26,33,39,45,48,50] (by decide +kernel)
def tT93blh:Shape:= ⟨10028334830112153600,61582204858213346743,87644755305081940115⟩
theorem fT93blh:Front rootT93 vT93 tT93blh 122 17 30:=
front93 [] (by decide +kernel)
theorem gT93blh:Back rootT93 tT93blh 32 2 44:=
back93 [4,7,12,18,23,29,34,37,39,41,42] (by decide +kernel)
def tT93bhl:Shape:= ⟨7163232505033175040,44480040096376135680,63485612649506165760⟩
theorem fT93bhl:Front rootT93 vT93 tT93bhl 122 31 45:=
front93 [] (by decide +kernel)
theorem gT93bhl:Back rootT93 tT93bhl 32 2 30:=
back93 [5,7,9,13,16,20,23,25,27,29] (by decide +kernel)
def tT93bhh:Shape:= ⟨3582031125505044480,35959707215696609280,55812688251566054400⟩
theorem fT93bhh:Front rootT93 vT93 tT93bhh 122 46 59:=
front93 [52,56] (by decide +kernel)
theorem gT93bhh:Back rootT93 tT93bhh 32 2 15:=
back93 [5,8,10,11,12,14] (by decide +kernel)
theorem checkT93 (ha:Ray a):PairCheck rootT93 vT93 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT93 123 61 z ≤ dot vT93 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 123 at hb
  change x.j + y.j ≤ 61 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT93a :x.j ≤ 30
    · exact pair fT93al gT93al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT93ah :x.j ≤ 45
      · exact pair fT93ahl gT93ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT93ahh gT93ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT93b :x.j ≤ 30
    · by_cases hT93bl :x.j ≤ 16
      · exact pair fT93bll gT93bll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT93blh gT93blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT93bh :x.j ≤ 45
      · exact pair fT93bhl gT93bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT93bhh gT93bhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT93:Packing rootT93 vT93:=
  ⟨checkT93 (Or.inl rfl),checkT93 (Or.inr (Or.inl rfl)),checkT93 (Or.inr (Or.inr rfl))⟩
def Ydp:Pass86.Tag:=⟨rootT93,vT93,by decide,by decide,packT93⟩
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
def vT94:Shape:= ⟨803131929706738176000,3798353899905498316800,43965616398269644800⟩
def rootT94:Shape:= ⟨125,61,19⟩
def tT94al:Shape:= ⟨12893472024686557867,123126883012618205867,178665771507250577067⟩
theorem fT94al:Front rootT94 vT94 tT94al 90 2 30:=
front93 [9,16] (by decide +kernel)
theorem gT94al:Back rootT94 tT94al 104 2 54:=
back93 [5,8,10,12,14,15,19,22,25,28,32,35,38,41,43,45,47,48,50,51,53] (by decide +kernel)
def tT94ahl:Shape:= ⟨7163232505033175040,134814551062876416000,209578225556662963200⟩
theorem fT94ahl:Front rootT94 vT94 tT94ahl 90 31 45:=
front93 [38] (by decide +kernel)
theorem gT94ahl:Back rootT94 tT94ahl 124 2 30:=
back93 [5,7,9,11,13,16,20,23,25,27,29] (by decide +kernel)
def tT94ahh:Shape:= ⟨3582031125505044480,134814551062876416000,209578225556662963200⟩
theorem fT94ahh:Front rootT94 vT94 tT94ahh 90 46 59:=
front93 [52,56] (by decide +kernel)
theorem gT94ahh:Back rootT94 tT94ahh 124 2 15:=
back93 [5,8,10,12,14] (by decide +kernel)
def tT94bll:Shape:= ⟨12177185803092841412,74395606915167292236,105763277025504623436⟩
theorem fT94bll:Front rootT94 vT94 tT94bll 124 2 16:=
front93 [] (by decide +kernel)
theorem gT94bll:Back rootT94 tT94bll 34 2 51:=
back93 [5,8,14,26,33,39,45,48,50] (by decide +kernel)
def tT94blh:Shape:= ⟨10028334830112153600,61582204858213346743,87644755305081940115⟩
theorem fT94blh:Front rootT94 vT94 tT94blh 124 17 30:=
front93 [] (by decide +kernel)
theorem gT94blh:Back rootT94 tT94blh 34 2 44:=
back93 [4,7,12,18,23,29,34,37,39,41,42] (by decide +kernel)
def tT94bhl:Shape:= ⟨7163232505033175040,45124430809466511360,64456589787111459840⟩
theorem fT94bhl:Front rootT94 vT94 tT94bhl 124 31 45:=
front93 [] (by decide +kernel)
theorem gT94bhl:Back rootT94 tT94bhl 34 2 30:=
back93 [5,7,9,11,13,16,20,23,25,26,27,29] (by decide +kernel)
def tT94bhh:Shape:= ⟨3582031125505044480,37852265041602846720,59155417323415987200⟩
theorem fT94bhh:Front rootT94 vT94 tT94bhh 124 46 59:=
front93 [52,56] (by decide +kernel)
theorem gT94bhh:Back rootT94 tT94bhh 34 2 15:=
back93 [5,8,10,11,12,14] (by decide +kernel)
theorem checkT94 (ha:Ray a):PairCheck rootT94 vT94 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT94 125 61 z ≤ dot vT94 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 125 at hb
  change x.j + y.j ≤ 61 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT94a :x.j ≤ 30
    · exact pair fT94al gT94al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT94ah :x.j ≤ 45
      · exact pair fT94ahl gT94ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT94ahh gT94ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT94b :x.j ≤ 30
    · by_cases hT94bl :x.j ≤ 16
      · exact pair fT94bll gT94bll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT94blh gT94blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT94bh :x.j ≤ 45
      · exact pair fT94bhl gT94bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT94bhh gT94bhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT94:Packing rootT94 vT94:=
  ⟨checkT94 (Or.inl rfl),checkT94 (Or.inr (Or.inl rfl)),checkT94 (Or.inr (Or.inr rfl))⟩
def Ydq:Pass86.Tag:=⟨rootT94,vT94,by decide,by decide,packT94⟩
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
def vT95:Shape:= ⟨596723600080359014400,3552302438930889676800,70616715458477414400⟩
def rootT95:Shape:= ⟨139,53,16⟩
def tT95al:Shape:= ⟨11460900703220025600,121239521591254944000,177822299374088601600⟩
theorem fT95al:Front rootT95 vT95 tT95al 90 2 26:=
front93 [8,14] (by decide +kernel)
theorem gT95al:Back rootT95 tT95al 105 2 50:=
back93 [5,8,11,14,17,20,23,26,29,32,35,38,41,44,47] (by decide +kernel)
def tT95ah:Shape:= ⟨5730710763630451200,149914469488482662400,232977329059612492800⟩
theorem fT95ah:Front rootT95 vT95 tT95ah 90 27 51:=
front93 [33,39,45] (by decide +kernel)
theorem gT95ah:Back rootT95 tT95ah 138 2 26:=
back93 [5,8,11,14,17,20,23] (by decide +kernel)
def tT95bl:Shape:= ⟨11460900703220025600,70125259891088832000,99723819503891059200⟩
theorem fT95bl:Front rootT95 vT95 tT95bl 138 2 26:=
front93 [8,14] (by decide +kernel)
theorem gT95bl:Back rootT95 tT95bl 48 2 51:=
back93 [5,8,14,20,26,30,33,36,39,42,45,47,48] (by decide +kernel)
def tT95bh:Shape:= ⟨5730710763630451200,55550653264648243200,82554520826365516800⟩
theorem fT95bh:Front rootT95 vT95 tT95bh 138 27 51:=
front93 [39,45,47,48] (by decide +kernel)
theorem gT95bh:Back rootT95 tT95bh 48 2 26:=
back93 [5,8,11,14,17,20,23] (by decide +kernel)
theorem checkT95 (ha:Ray a):PairCheck rootT95 vT95 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT95 139 53 z ≤ dot vT95 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 139 at hb
  change x.j + y.j ≤ 53 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT95a :x.j ≤ 26
    · exact pair fT95al gT95al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT95ah gT95ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT95b :x.j ≤ 26
    · exact pair fT95bl gT95bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT95bh gT95bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT95:Packing rootT95 vT95:=
  ⟨checkT95 (Or.inl rfl),checkT95 (Or.inr (Or.inl rfl)),checkT95 (Or.inr (Or.inr rfl))⟩
def Ydr:Pass86.Tag:=⟨rootT95,vT95,by decide,by decide,packT95⟩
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
def vT96:Shape:= ⟨722190554768511590400,4288707512875838361600,52264746933519974400⟩
def rootT96:Shape:= ⟨152,58,18⟩
def tT96al:Shape:= ⟨12177185803092841412,133137961537456850824,196207309269263232000⟩
theorem fT96al:Front rootT96 vT96 tT96al 90 2 29:=
front93 [8,15] (by decide +kernel)
theorem gT96al:Back rootT96 tT96al 116 2 53:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,44,47,50] (by decide +kernel)
def tT96ah:Shape:= ⟨6446967820480750934,163935822312259891200,254705068026637056000⟩
theorem fT96ah:Front rootT96 vT96 tT96ah 90 30 56:=
front93 [43,50,53] (by decide +kernel)
theorem gT96ah:Back rootT96 tT96ah 151 2 28:=
back93 [5,8,10,12,14,15,17,19,22,25,26,27] (by decide +kernel)
def tT96blll:Shape:= ⟨12177185803092841412,80751698421002812236,115323244110337147483⟩
theorem fT96blll:Front rootT96 vT96 tT96blll 151 2 8:=
front93 [] (by decide +kernel)
theorem gT96blll:Back rootT96 tT96blll 61 2 52:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,43,46,47,48,49,50,51] (by decide +kernel)
def tT96bllh:Shape:= ⟨11460900703220025600,79337613658592390400,113582144231719651200⟩
theorem fT96bllh:Front rootT96 vT96 tT96bllh 151 9 15:=
front93 [] (by decide +kernel)
theorem gT96bllh:Back rootT96 tT96bllh 61 2 49:=
back93 [4,7,10,13,16,19,22,25,28,31,34,37,40,43,44,45,46,47,48] (by decide +kernel)
def tT96blh:Shape:= ⟨10028334830112153600,76503260926291989943,110100046663544327315⟩
theorem fT96blh:Front rootT96 vT96 tT96blh 151 16 29:=
front93 [] (by decide +kernel)
theorem gT96blh:Back rootT96 tT96blh 61 2 42:=
back93 [4,7,10,12,17,20,22,25,27,29,30,32,35,37,38,39,40,41] (by decide +kernel)
def tT96bhl:Shape:= ⟨6446967820480750934,69349249309423650134,104282259793390080000⟩
theorem fT96bhl:Front rootT96 vT96 tT96bhl 151 30 43:=
front93 [] (by decide +kernel)
theorem gT96bhl:Back rootT96 tT96bhl 61 2 28:=
back93 [5,8,10,12,14,15,17,19,20,21,22,23,24,25,26,27] (by decide +kernel)
def tT96bhhl:Shape:= ⟨2865873228782361600,66864918147648307200,104282259793390080000⟩
theorem fT96bhhl:Front rootT96 vT96 tT96bhhl 151 44 50:=
front93 [] (by decide +kernel)
theorem gT96bhhl:Back rootT96 tT96bhhl 61 2 14:=
back93 [5,8,11] (by decide +kernel)
def tT96bhhhl:Shape:= ⟨1433969331251712000,66864918147648307200,104282259793390080000⟩
theorem fT96bhhhl:Front rootT96 vT96 tT96bhhhl 151 51 53:=
front93 [] (by decide +kernel)
theorem gT96bhhhl:Back rootT96 tT96bhhhl 61 2 7:=
back93 [4,5,6] (by decide +kernel)
def tT96bhhhhlla:Shape:= ⟨979771007352268800,66864918147648307200,104282259793390080000⟩
theorem fT96bhhhhlla:Front rootT96 vT96 tT96bhhhhlla 121 54 54:=
front93 [] (by decide +kernel)
theorem gT96bhhhhlla:Back rootT96 tT96bhhhhlla 61 2 4:=
back93 [] (by decide +kernel)
def tT96bhhhhllb:Shape:= ⟨979771007352268800,33429384490948761600,52469959179716121600⟩
theorem fT96bhhhhllb:Front rootT96 vT96 tT96bhhhhllb 151 54 54:=
front93 [] (by decide +kernel)
theorem gT96bhhhhllb:Back rootT96 tT96bhhhhllb 30 2 4:=
back93 [] (by decide +kernel)
def tT96bhhhhlh:Shape:= ⟨979771007352268800,66864918147648307200,104282259793390080000⟩
theorem fT96bhhhhlh:Front rootT96 vT96 tT96bhhhhlh 151 55 55:=
front93 [] (by decide +kernel)
theorem gT96bhhhhlh:Back rootT96 tT96bhhhhlh 61 2 3:=
back93 [] (by decide +kernel)
def tT96bhhhhh:Shape:= ⟨979771007352268800,66864918147648307200,104282259793390080000⟩
theorem fT96bhhhhh:Front rootT96 vT96 tT96bhhhhh 151 56 56:=
front93 [] (by decide +kernel)
theorem gT96bhhhhh:Back rootT96 tT96bhhhhh 61 2 2:=
back93 [] (by decide +kernel)
theorem checkT96 (ha:Ray a):PairCheck rootT96 vT96 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT96 152 58 z ≤ dot vT96 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 152 at hb
  change x.j + y.j ≤ 58 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT96a :x.j ≤ 29
    · exact pair fT96al gT96al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT96ah gT96ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT96b :x.j ≤ 29
    · by_cases hT96bl :x.j ≤ 15
      · by_cases hT96bll :x.j ≤ 8
        · exact pair fT96blll gT96blll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · exact pair fT96bllh gT96bllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT96blh gT96blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT96bh :x.j ≤ 43
      · exact pair fT96bhl gT96bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · by_cases hT96bhh :x.j ≤ 50
        · exact pair fT96bhhl gT96bhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · by_cases hT96bhhh :x.j ≤ 53
          · exact pair fT96bhhhl gT96bhhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
          · by_cases hT96bhhhh :x.j ≤ 55
            · by_cases hT96bhhhhl :x.j ≤ 54
              · by_cases hT96bhhhhll :x.b ≤ 121
                · exact pair fT96bhhhhlla gT96bhhhhlla hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
                · exact pair fT96bhhhhllb gT96bhhhhllb hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
              · exact pair fT96bhhhhlh gT96bhhhhlh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
            · exact pair fT96bhhhhh gT96bhhhhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT96:Packing rootT96 vT96:=
  ⟨checkT96 (Or.inl rfl),checkT96 (Or.inr (Or.inl rfl)),checkT96 (Or.inr (Or.inr rfl))⟩
def Yds:Pass86.Tag:=⟨rootT96,vT96,by decide,by decide,packT96⟩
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
def vT97:Shape:= ⟨748578217221759283200,3940089845682809088000,68640731176441190400⟩
def rootT97:Shape:= ⟨136,59,18⟩
def tT97al:Shape:= ⟨12177185803092841412,125518141447790808848,182836392981863500800⟩
theorem fT97al:Front rootT97 vT97 tT97al 90 2 29:=
front93 [15] (by decide +kernel)
theorem gT97al:Back rootT97 tT97al 108 2 53:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,44,47,50] (by decide +kernel)
def tT97ah:Shape:= ⟨6446967820480750934,146678772682995609600,227963235451837593600⟩
theorem fT97ah:Front rootT97 vT97 tT97ah 90 30 57:=
front93 [36,43,50] (by decide +kernel)
theorem gT97ah:Back rootT97 tT97ah 135 2 29:=
back93 [5,8,10,12,14,15,17,19,22,26] (by decide +kernel)
def tT97bl:Shape:= ⟨12893472024686557867,78665341832096494934,111802695877152486400⟩
theorem fT97bl:Front rootT97 vT97 tT97bl 135 2 29:=
front93 [8,15] (by decide +kernel)
theorem gT97bl:Back rootT97 tT97bl 45 2 57:=
back93 [5,8,12,15,22,29,36,43,50,52,53,54] (by decide +kernel)
def tT97bh:Shape:= ⟨6446967820480750934,54146341564196078934,78474471878451797334⟩
theorem fT97bh:Front rootT97 vT97 tT97bh 135 30 57:=
front93 [43,50,52,54] (by decide +kernel)
theorem gT97bh:Back rootT97 tT97bh 45 2 29:=
back93 [5,8,10,12,14,15,17,19,20,21,22,23,24,26] (by decide +kernel)
theorem checkT97 (ha:Ray a):PairCheck rootT97 vT97 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT97 136 59 z ≤ dot vT97 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 136 at hb
  change x.j + y.j ≤ 59 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT97a :x.j ≤ 29
    · exact pair fT97al gT97al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT97ah gT97ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT97b :x.j ≤ 29
    · exact pair fT97bl gT97bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT97bh gT97bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT97:Packing rootT97 vT97:=
  ⟨checkT97 (Or.inl rfl),checkT97 (Or.inr (Or.inl rfl)),checkT97 (Or.inr (Or.inr rfl))⟩
def Ydt:Pass86.Tag:=⟨rootT97,vT97,by decide,by decide,packT97⟩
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
def vT98:Shape:= ⟨722190554768511590400,3870061689766357094400,47522386627662643200⟩
def rootT98:Shape:= ⟨136,58,18⟩
def tT98al:Shape:= ⟨12177185803092841412,125518141447790808848,182836392981863500800⟩
theorem fT98al:Front rootT98 vT98 tT98al 90 2 29:=
front93 [8,15] (by decide +kernel)
theorem gT98al:Back rootT98 tT98al 108 2 53:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,44,47,50] (by decide +kernel)
def tT98ah:Shape:= ⟨6446967820480750934,146678772682995609600,227963235451837593600⟩
theorem fT98ah:Front rootT98 vT98 tT98ah 90 30 56:=
front93 [36,43,50,53] (by decide +kernel)
theorem gT98ah:Back rootT98 tT98ah 135 2 28:=
back93 [5,8,10,12,14,15,17,19,22,25,26,27] (by decide +kernel)
def tT98blll:Shape:= ⟨10744616949412290560,65854178338431262720,93684315578318653440⟩
theorem fT98blll:Front rootT98 vT98 tT98blll 135 2 8:=
front93 [] (by decide +kernel)
theorem gT98blll:Back rootT98 tT98blll 45 2 47:=
back93 [4,7,10,13,16,19,24,27,30,33,36,39,42,44,45] (by decide +kernel)
def tT98bllh:Shape:= ⟨11460900703220025600,70125259891088832000,99723819503891059200⟩
theorem fT98bllh:Front rootT98 vT98 tT98bllh 135 9 15:=
front93 [] (by decide +kernel)
theorem gT98bllh:Back rootT98 tT98bllh 45 2 49:=
back93 [4,7,10,13,19,25,31,37,43,46,47,48] (by decide +kernel)
def tT98blh:Shape:= ⟨10028334830112153600,61582204858213346743,87644755305081940115⟩
theorem fT98blh:Front rootT98 vT98 tT98blh 135 16 29:=
front93 [] (by decide +kernel)
theorem gT98blh:Back rootT98 tT98blh 45 2 42:=
back93 [4,7,10,12,17,22,25,27,32,35,37,38,39,40,41] (by decide +kernel)
def tT98bh:Shape:= ⟨6446967820480750934,54146341564196078934,78474471878451797334⟩
theorem fT98bh:Front rootT98 vT98 tT98bh 135 30 56:=
front93 [43,50,53] (by decide +kernel)
theorem gT98bh:Back rootT98 tT98bh 45 2 28:=
back93 [5,8,10,12,14,15,17,19,20,21,22,23,24,25,26,27] (by decide +kernel)
theorem checkT98 (ha:Ray a):PairCheck rootT98 vT98 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT98 136 58 z ≤ dot vT98 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 136 at hb
  change x.j + y.j ≤ 58 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT98a :x.j ≤ 29
    · exact pair fT98al gT98al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT98ah gT98ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT98b :x.j ≤ 29
    · by_cases hT98bl :x.j ≤ 15
      · by_cases hT98bll :x.j ≤ 8
        · exact pair fT98blll gT98blll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · exact pair fT98bllh gT98bllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT98blh gT98blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT98bh gT98bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT98:Packing rootT98 vT98:=
  ⟨checkT98 (Or.inl rfl),checkT98 (Or.inr (Or.inl rfl)),checkT98 (Or.inr (Or.inr rfl))⟩
def Ydu:Pass86.Tag:=⟨rootT98,vT98,by decide,by decide,packT98⟩
end
end Koala6979.Solve12.Packs
