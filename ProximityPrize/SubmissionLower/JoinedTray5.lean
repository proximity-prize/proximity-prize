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
def vT324:Shape:= ⟨748578217221759283200,3301450782591141734400,59156006622667315200⟩
def rootT324:Shape:= ⟨112,59,18⟩
def tT324al:Shape:= ⟨12177185803092841412,114088411313291745883,165463920044140592189⟩
theorem fT324al:Front rootT324 vT324 tT324al 90 2 29:=
front93 [8,15,22] (by decide +kernel)
theorem gT324al:Back rootT324 tT324al 96 2 53:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,44,47,50] (by decide +kernel)
def tT324ah:Shape:= ⟨6446967820480750934,120793198239099187200,187850486589638400000⟩
theorem fT324ah:Front rootT324 vT324 tT324ah 90 30 57:=
front93 [33,36,43,50] (by decide +kernel)
theorem gT324ah:Back rootT324 tT324ah 111 2 29:=
back93 [5,8,10,12,14,15,17,19,22,26] (by decide +kernel)
def tT324bl:Shape:= ⟨12893472024686557867,78665341832096494934,111802695877152486400⟩
theorem fT324bl:Front rootT324 vT324 tT324bl 111 2 29:=
front93 [8,15] (by decide +kernel)
theorem gT324bl:Back rootT324 tT324bl 21 2 57:=
back93 [8,15,29,36,43,50,52,53,54] (by decide +kernel)
def tT324bh:Shape:= ⟨6446967820480750934,40198552722181188267,57445451334516838400⟩
theorem fT324bh:Front rootT324 vT324 tT324bh 111 30 57:=
front93 [43,50] (by decide +kernel)
theorem gT324bh:Back rootT324 tT324bh 21 2 29:=
back93 [5,8,12,15,19,22,26] (by decide +kernel)
theorem checkT324 (ha:Ray a):PairCheck rootT324 vT324 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT324 112 59 z ≤ dot vT324 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 112 at hb
  change x.j + y.j ≤ 59 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT324a :x.j ≤ 29
    · exact pair fT324al gT324al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT324ah gT324ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT324b :x.j ≤ 29
    · exact pair fT324bl gT324bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT324bh gT324bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT324:Packing rootT324 vT324:=
  ⟨checkT324 (Or.inl rfl),checkT324 (Or.inr (Or.inl rfl)),checkT324 (Or.inr (Or.inr rfl))⟩
def Ymm:Pass86.Tag:=⟨rootT324,vT324,by decide,by decide,packT324⟩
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
def vT325:Shape:= ⟨830952182550707712000,4116590745997270579200,67455140607219456000⟩
def rootT325:Shape:= ⟨134,62,19⟩
def tT325al:Shape:= ⟨12893472024686557867,128842608996292061867,187261315836297463467⟩
theorem fT325al:Front rootT325 vT325 tT325al 90 2 31:=
front93 [9,16] (by decide +kernel)
theorem gT325al:Back rootT325 tT325al 110 2 54:=
back93 [5,8,10,12,14,15,19,22,25,28,32,35,38,41,43,45,47,48,50,51,53] (by decide +kernel)
def tT325ah:Shape:= ⟨7163232505033175040,144521641479337574400,224620506379987660800⟩
theorem fT325ah:Front rootT325 vT325 tT325ah 90 32 60:=
front93 [39,46,53,55,57] (by decide +kernel)
theorem gT325ah:Back rootT325 tT325ah 133 2 30:=
back93 [5,7,9,11,13,16,20,23,25,27,29] (by decide +kernel)
def tT325bl:Shape:= ⟨13609759190887348548,82934561290373691285,117842082164618706190⟩
theorem fT325bl:Front rootT325 vT325 tT325bl 133 2 31:=
front93 [5,9,16] (by decide +kernel)
theorem gT325bl:Back rootT325 tT325bl 43 2 60:=
back93 [5,9,16,24,31,39,46,53,55,56,57] (by decide +kernel)
def tT325bh:Shape:= ⟨7163232505033175040,53680457089921075200,77349908662340782080⟩
theorem fT325bh:Front rootT325 vT325 tT325bh 133 32 60:=
front93 [46,53,55,57] (by decide +kernel)
theorem gT325bh:Back rootT325 tT325bh 43 2 30:=
back93 [5,7,9,11,13,16,20,23,25,26,27,29] (by decide +kernel)
theorem checkT325 (ha:Ray a):PairCheck rootT325 vT325 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT325 134 62 z ≤ dot vT325 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 134 at hb
  change x.j + y.j ≤ 62 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT325a :x.j ≤ 31
    · exact pair fT325al gT325al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT325ah gT325ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT325b :x.j ≤ 31
    · exact pair fT325bl gT325bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT325bh gT325bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT325:Packing rootT325 vT325:=
  ⟨checkT325 (Or.inl rfl),checkT325 (Or.inr (Or.inl rfl)),checkT325 (Or.inr (Or.inr rfl))⟩
def Ymn:Pass86.Tag:=⟨rootT325,vT325,by decide,by decide,packT325⟩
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
def vT326:Shape:= ⟨505153056986825011200,3514766975367212851200,52857541971752140800⟩
def rootT326:Shape:= ⟨151,49,15⟩
def tT326all:Shape:= ⟨8595777129542272000,103150671138099097600,156094560407064038400⟩
theorem fT326all:Front rootT326 vT326 tT326all 90 2 13:=
front93 [] (by decide +kernel)
theorem gT326all:Back rootT326 tT326all 92 2 38:=
back93 [4,5,6,8,9,11,14,16,20,23,25,29,32,34,35,36] (by decide +kernel)
def tT326alh:Shape:= ⟨7879502737005325964,117557501433612134400,182836392981863500800⟩
theorem fT326alh:Front rootT326 vT326 tT326alh 90 14 24:=
front93 [] (by decide +kernel)
theorem gT326alh:Back rootT326 tT326alh 108 2 35:=
back93 [4,5,6,8,10,14,16,18,20,21,23,25,26,27,29,31,32,33] (by decide +kernel)
def tT326ahl:Shape:= ⟨5730710763630451200,136971682266534451200,212920954628512896000⟩
theorem fT326ahl:Front rootT326 vT326 tT326ahl 90 25 36:=
front93 [] (by decide +kernel)
theorem gT326ahl:Back rootT326 tT326ahl 126 2 24:=
back93 [4,5,6,7,10,13,16,19,22,23] (by decide +kernel)
def tT326ahh:Shape:= ⟨2865873228782361600,155307297497627750400,241334151739237324800⟩
theorem fT326ahh:Front rootT326 vT326 tT326ahh 90 37 47:=
front93 [42] (by decide +kernel)
theorem gT326ahh:Back rootT326 tT326ahh 143 2 12:=
back93 [4,5,6,7,10,11] (by decide +kernel)
def tT326blllllla:Shape:= ⟨8595777129542272000,72705827436407910400,105185551232247577600⟩
theorem fT326blllllla:Front rootT326 vT326 tT326blllllla 120 2 2:=
front93 [] (by decide +kernel)
theorem gT326blllllla:Back rootT326 tT326blllllla 60 2 37:=
back93 [4,5,6,8,10,13,15,17,19,22,24,26,28,29,30,31,32,33,35] (by decide +kernel)
def tT326bllllllba:Shape:= ⟨10028334830112153600,61582204858213346743,87644755305081940115⟩
theorem fT326bllllllba:Front rootT326 vT326 tT326bllllllba 135 2 2:=
front93 [] (by decide +kernel)
theorem gT326bllllllba:Back rootT326 tT326bllllllba 30 2 42:=
back93 [4,7,12,22,32,37,40,41] (by decide +kernel)
def tT326bllllllbba:Shape:= ⟨10028334830112153600,61582204858213346743,87644755305081940115⟩
theorem fT326bllllllbba:Front rootT326 vT326 tT326bllllllbba 143 2 2:=
front93 [] (by decide +kernel)
theorem gT326bllllllbba:Back rootT326 tT326bllllllbba 15 2 44:=
back93 [7,12,23,29,34,37,39,41,42] (by decide +kernel)
def tT326bllllllbbb:Shape:= ⟨5014464603497472000,31621307132825746286,45364227141909262629⟩
theorem fT326bllllllbbb:Front rootT326 vT326 tT326bllllllbbb 150 2 2:=
front93 [] (by decide +kernel)
theorem gT326bllllllbbb:Back rootT326 tT326bllllllbbb 7 2 21:=
back93 [4,6,11,16,19,20] (by decide +kernel)
def tT326blllllh:Shape:= ⟨10744616949412290560,76969472086994247680,110408485357589043200⟩
theorem fT326blllllh:Front rootT326 vT326 tT326blllllh 150 3 3:=
front93 [] (by decide +kernel)
theorem gT326blllllh:Back rootT326 tT326blllllh 60 2 46:=
back93 [4,7,10,13,16,19,22,24,27,30,35,38,41,44] (by decide +kernel)
def tT326bllllh:Shape:= ⟨10744616949412290560,76969472086994247680,110408485357589043200⟩
theorem fT326bllllh:Front rootT326 vT326 tT326bllllh 150 4 4:=
front93 [] (by decide +kernel)
theorem gT326bllllh:Back rootT326 tT326bllllh 60 2 45:=
back93 [4,7,10,12,15,18,23,26,29,32,34,37,40,41,42,43,44] (by decide +kernel)
def tT326blllh:Shape:= ⟨10028334830112153600,75551336861356514743,108667455847526235429⟩
theorem fT326blllh:Front rootT326 vT326 tT326blllh 150 5 7:=
front93 [] (by decide +kernel)
theorem gT326blllh:Back rootT326 tT326blllh 60 2 44:=
back93 [4,7,10,12,15,18,23,26,29,32,34,37,38,39,41,42] (by decide +kernel)
def tT326bllh:Shape:= ⟨9312054722513675816,74130358874588585354,106926473846647106954⟩
theorem fT326bllh:Front rootT326 vT326 tT326bllh 150 8 13:=
front93 [] (by decide +kernel)
theorem gT326bllh:Back rootT326 tT326bllh 60 2 41:=
back93 [4,6,8,9,11,14,16,19,21,23,24,26,29,31,34,35,36,38,39] (by decide +kernel)
def tT326blh:Shape:= ⟨7879502737005325964,71276773423701922910,103444704200640265310⟩
theorem fT326blh:Front rootT326 vT326 tT326blh 150 14 24:=
front93 [] (by decide +kernel)
theorem gT326blh:Back rootT326 tT326blh 60 2 35:=
back93 [4,5,6,8,10,14,16,18,20,21,23,25,26,27,29,31,32,33] (by decide +kernel)
def tT326bhl:Shape:= ⟨5730710763630451200,66945516283962163200,102610895257465113600⟩
theorem fT326bhl:Front rootT326 vT326 tT326bhl 150 25 36:=
front93 [] (by decide +kernel)
theorem gT326bhl:Back rootT326 tT326bhl 60 2 24:=
back93 [4,5,6,7,10,13,16,17,18,19,20,21,22,23] (by decide +kernel)
def tT326bhhl:Shape:= ⟨2865873228782361600,65786352545819289600,102610895257465113600⟩
theorem fT326bhhl:Front rootT326 vT326 tT326bhhl 150 37 42:=
front93 [39] (by decide +kernel)
theorem gT326bhhl:Back rootT326 tT326bhhl 60 2 12:=
back93 [4,5,6,7,8,9,10,11] (by decide +kernel)
def tT326bhhhll:Shape:= ⟨1433969331251712000,65786352545819289600,102610895257465113600⟩
theorem fT326bhhhll:Front rootT326 vT326 tT326bhhhll 150 43 44:=
front93 [] (by decide +kernel)
theorem gT326bhhhll:Back rootT326 tT326bhhhll 60 2 6:=
back93 [4,5] (by decide +kernel)
def tT326bhhhlha:Shape:= ⟨979771007352268800,65786352545819289600,102610895257465113600⟩
theorem fT326bhhhlha:Front rootT326 vT326 tT326bhhhlha 120 45 45:=
front93 [] (by decide +kernel)
theorem gT326bhhhlha:Back rootT326 tT326bhhhlha 60 2 4:=
back93 [] (by decide +kernel)
def tT326bhhhlhb:Shape:= ⟨979771007352268800,33429384490948761600,52469959179716121600⟩
theorem fT326bhhhlhb:Front rootT326 vT326 tT326bhhhlhb 150 45 45:=
front93 [] (by decide +kernel)
theorem gT326bhhhlhb:Back rootT326 tT326bhhhlhb 30 2 4:=
back93 [] (by decide +kernel)
def tT326bhhhh:Shape:= ⟨979771007352268800,65786352545819289600,102610895257465113600⟩
theorem fT326bhhhh:Front rootT326 vT326 tT326bhhhh 150 46 47:=
front93 [] (by decide +kernel)
theorem gT326bhhhh:Back rootT326 tT326bhhhh 60 2 3:=
back93 [] (by decide +kernel)
theorem checkT326 (ha:Ray a):PairCheck rootT326 vT326 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT326 151 49 z ≤ dot vT326 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 151 at hb
  change x.j + y.j ≤ 49 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT326a :x.j ≤ 24
    · by_cases hT326al :x.j ≤ 13
      · exact pair fT326all gT326all hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT326alh gT326alh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT326ah :x.j ≤ 36
      · exact pair fT326ahl gT326ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT326ahh gT326ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT326b :x.j ≤ 24
    · by_cases hT326bl :x.j ≤ 13
      · by_cases hT326bll :x.j ≤ 7
        · by_cases hT326blll :x.j ≤ 4
          · by_cases hT326bllll :x.j ≤ 3
            · by_cases hT326blllll :x.j ≤ 2
              · by_cases hT326bllllll :x.b ≤ 120
                · exact pair fT326blllllla gT326blllllla hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
                · by_cases hT326bllllllb :x.b ≤ 135
                  · exact pair fT326bllllllba gT326bllllllba hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
                  · by_cases hT326bllllllbb :x.b ≤ 143
                    · exact pair fT326bllllllbba gT326bllllllbba hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
                    · exact pair fT326bllllllbbb gT326bllllllbbb hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
              · exact pair fT326blllllh gT326blllllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
            · exact pair fT326bllllh gT326bllllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
          · exact pair fT326blllh gT326blllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · exact pair fT326bllh gT326bllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT326blh gT326blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT326bh :x.j ≤ 36
      · exact pair fT326bhl gT326bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · by_cases hT326bhh :x.j ≤ 42
        · exact pair fT326bhhl gT326bhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · by_cases hT326bhhh :x.j ≤ 45
          · by_cases hT326bhhhl :x.j ≤ 44
            · exact pair fT326bhhhll gT326bhhhll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
            · by_cases hT326bhhhlh :x.b ≤ 120
              · exact pair fT326bhhhlha gT326bhhhlha hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
              · exact pair fT326bhhhlhb gT326bhhhlhb hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
          · exact pair fT326bhhhh gT326bhhhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT326:Packing rootT326 vT326:=
  ⟨checkT326 (Or.inl rfl),checkT326 (Or.inr (Or.inl rfl)),checkT326 (Or.inr (Or.inr rfl))⟩
def Ymo:Pass86.Tag:=⟨rootT326,vT326,by decide,by decide,packT326⟩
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
def vT327:Shape:= ⟨573201118408555008000,3016369419093750988800,43076423840921395200⟩
def rootT327:Shape:= ⟨119,52,16⟩
def tT327all:Shape:= ⟨9312054722513675816,90308966799701062893,131280518275111301908⟩
theorem fT327all:Front rootT327 vT327 tT327all 90 2 14:=
front93 [] (by decide +kernel)
theorem gT327all:Back rootT327 tT327all 77 2 39:=
back93 [4,5,6,8,9,11,14,16,20,23,25,28,30,32,33,35,37,38] (by decide +kernel)
def tT327alh:Shape:= ⟨8595777129542272000,106004875235132646400,161108654014838937600⟩
theorem fT327alh:Front rootT327 vT327 tT327alh 90 15 26:=
front93 [] (by decide +kernel)
theorem gT327alh:Back rootT327 tT327alh 95 2 37:=
back93 [4,5,6,8,10,13,15,17,19,22,24,26,28,29,30,31,32,33,35] (by decide +kernel)
def tT327ah:Shape:= ⟨5730710763630451200,128343157451902310400,199550038341113164800⟩
theorem fT327ah:Front rootT327 vT327 tT327ah 90 27 50:=
front93 [32,38,44,47] (by decide +kernel)
theorem gT327ah:Back rootT327 tT327ah 118 2 25:=
back93 [4,5,6,7,10,13,16,19,22,23,24] (by decide +kernel)
def tT327blll:Shape:= ⟨10028334830112153600,61582204858213346743,87644755305081940115⟩
theorem fT327blll:Front rootT327 vT327 tT327blll 118 2 8:=
front93 [] (by decide +kernel)
theorem gT327blll:Back rootT327 tT327blll 28 2 42:=
back93 [4,7,12,22,32,37,40,41] (by decide +kernel)
def tT327bllh:Shape:= ⟨10028334830112153600,61582204858213346743,87644755305081940115⟩
theorem fT327bllh:Front rootT327 vT327 tT327bllh 118 9 14:=
front93 [] (by decide +kernel)
theorem gT327bllh:Back rootT327 tT327bllh 28 2 43:=
back93 [4,7,12,22,28,33,38,41] (by decide +kernel)
def tT327blh:Shape:= ⟨8595777129542272000,53034690187536128000,75565409367951283200⟩
theorem fT327blh:Front rootT327 vT327 tT327blh 118 15 26:=
front93 [] (by decide +kernel)
theorem gT327blh:Back rootT327 tT327blh 28 2 37:=
back93 [4,6,10,15,19,24,28,31,33,35] (by decide +kernel)
def tT327bh:Shape:= ⟨5730710763630451200,36559214899125043200,52379983718353536000⟩
theorem fT327bh:Front rootT327 vT327 tT327bh 118 27 50:=
front93 [38,44,47] (by decide +kernel)
theorem gT327bh:Back rootT327 tT327bh 28 2 25:=
back93 [4,7,10,13,16,19,20,21,22,23,24] (by decide +kernel)
theorem checkT327 (ha:Ray a):PairCheck rootT327 vT327 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT327 119 52 z ≤ dot vT327 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 119 at hb
  change x.j + y.j ≤ 52 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT327a :x.j ≤ 26
    · by_cases hT327al :x.j ≤ 14
      · exact pair fT327all gT327all hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT327alh gT327alh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT327ah gT327ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT327b :x.j ≤ 26
    · by_cases hT327bl :x.j ≤ 14
      · by_cases hT327bll :x.j ≤ 8
        · exact pair fT327blll gT327blll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · exact pair fT327bllh gT327bllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT327blh gT327blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT327bh gT327bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT327:Packing rootT327 vT327:=
  ⟨checkT327 (Or.inl rfl),checkT327 (Or.inr (Or.inl rfl)),checkT327 (Or.inr (Or.inr rfl))⟩
def Ymp:Pass86.Tag:=⟨rootT327,vT327,by decide,by decide,packT327⟩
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
def vT328:Shape:= ⟨830952182550707712000,3695952475704150835200,61527187761110784000⟩
def rootT328:Shape:= ⟨119,62,19⟩
def tT328al:Shape:= ⟨12893472024686557867,122174262015339229867,177233180785742762667⟩
theorem fT328al:Front rootT328 vT328 tT328al 90 2 31:=
front93 [9,16,24] (by decide +kernel)
theorem gT328al:Back rootT328 tT328al 103 2 54:=
back93 [5,8,10,12,14,15,19,22,25,28,32,35,38,41,43,45,47,48,50,51,53] (by decide +kernel)
def tT328ah:Shape:= ⟨7163232505033175040,128343157451902310400,199550038341113164800⟩
theorem fT328ah:Front rootT328 vT328 tT328ah 90 32 60:=
front93 [39,46,53,55,57] (by decide +kernel)
theorem gT328ah:Back rootT328 tT328ah 118 2 30:=
back93 [5,7,9,11,13,16,20,23,25,27,29] (by decide +kernel)
def tT328bl:Shape:= ⟨13609759190887348548,82934561290373691285,117842082164618706190⟩
theorem fT328bl:Front rootT328 vT328 tT328bl 118 2 31:=
front93 [5,9,16] (by decide +kernel)
theorem gT328bl:Back rootT328 tT328bl 28 2 60:=
back93 [5,9,16,31,39,46,53,55,56,57] (by decide +kernel)
def tT328bh:Shape:= ⟨7163232505033175040,44480040096376135680,63485612649506165760⟩
theorem fT328bh:Front rootT328 vT328 tT328bh 118 32 60:=
front93 [46,53,55,57] (by decide +kernel)
theorem gT328bh:Back rootT328 tT328bh 28 2 30:=
back93 [5,7,9,13,16,23,25,27,29] (by decide +kernel)
theorem checkT328 (ha:Ray a):PairCheck rootT328 vT328 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT328 119 62 z ≤ dot vT328 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 119 at hb
  change x.j + y.j ≤ 62 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT328a :x.j ≤ 31
    · exact pair fT328al gT328al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT328ah gT328ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT328b :x.j ≤ 31
    · exact pair fT328bl gT328bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT328bh gT328bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT328:Packing rootT328 vT328:=
  ⟨checkT328 (Or.inl rfl),checkT328 (Or.inr (Or.inl rfl)),checkT328 (Or.inr (Or.inr rfl))⟩
def Ymq:Pass86.Tag:=⟨rootT328,vT328,by decide,by decide,packT328⟩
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
def vT329:Shape:= ⟨830952182550707712000,3836165232468524083200,63503172043147008000⟩
def rootT329:Shape:= ⟨124,62,19⟩
def tT329al:Shape:= ⟨12893472024686557867,124079504009897181867,180098362228758391467⟩
theorem fT329al:Front rootT329 vT329 tT329al 90 2 31:=
front93 [9,16,24] (by decide +kernel)
theorem gT329al:Back rootT329 tT329al 105 2 54:=
back93 [5,8,10,12,14,15,19,22,25,28,32,35,38,41,43,45,47,48,50,51,53] (by decide +kernel)
def tT329ah:Shape:= ⟨7163232505033175040,133735985461047398400,207906861020737996800⟩
theorem fT329ah:Front rootT329 vT329 tT329ah 90 32 60:=
front93 [39,46,53,55,57] (by decide +kernel)
theorem gT329ah:Back rootT329 tT329ah 123 2 30:=
back93 [5,7,9,11,13,16,20,23,25,27,29] (by decide +kernel)
def tT329bl:Shape:= ⟨13609759190887348548,82934561290373691285,117842082164618706190⟩
theorem fT329bl:Front rootT329 vT329 tT329bl 123 2 31:=
front93 [5,9,16] (by decide +kernel)
theorem gT329bl:Back rootT329 tT329bl 33 2 60:=
back93 [5,9,16,31,39,46,53,55,56,57] (by decide +kernel)
def tT329bh:Shape:= ⟨7163232505033175040,44480040096376135680,63485612649506165760⟩
theorem fT329bh:Front rootT329 vT329 tT329bh 123 32 60:=
front93 [46,53,55,57] (by decide +kernel)
theorem gT329bh:Back rootT329 tT329bh 33 2 30:=
back93 [5,7,9,13,16,20,23,25,26,27,29] (by decide +kernel)
theorem checkT329 (ha:Ray a):PairCheck rootT329 vT329 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT329 124 62 z ≤ dot vT329 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 124 at hb
  change x.j + y.j ≤ 62 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT329a :x.j ≤ 31
    · exact pair fT329al gT329al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT329ah gT329ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT329b :x.j ≤ 31
    · exact pair fT329bl gT329bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT329bh gT329bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT329:Packing rootT329 vT329:=
  ⟨checkT329 (Or.inl rfl),checkT329 (Or.inr (Or.inl rfl)),checkT329 (Or.inr (Or.inr rfl))⟩
def Ymr:Pass86.Tag:=⟨rootT329,vT329,by decide,by decide,packT329⟩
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
def vT330:Shape:= ⟨620690678769973248000,3161966733211467571200,85560110788948992000⟩
def rootT330:Shape:= ⟨120,54,16⟩
def tT330al:Shape:= ⟨11460900703220025600,113620992876225388800,165155411694537840000⟩
theorem fT330al:Front rootT330 vT330 tT330al 90 2 27:=
front93 [8,14,21] (by decide +kernel)
theorem gT330al:Back rootT330 tT330al 97 2 51:=
back93 [5,8,11,14,17,20,23,26,28,30,32,33,35,36,38,39,41,42,44,45,47,48] (by decide +kernel)
def tT330ah:Shape:= ⟨5730710763630451200,129421723053731328000,201221402877038131200⟩
theorem fT330ah:Front rootT330 vT330 tT330ah 90 28 52:=
front93 [34,40,46] (by decide +kernel)
theorem gT330ah:Back rootT330 tT330ah 119 2 26:=
back93 [5,8,11,14,17,20,23] (by decide +kernel)
def tT330b:Shape:= ⟨11460900703220025600,70125259891088832000,99723819503891059200⟩
theorem fT330b:Front rootT330 vT330 tT330b 119 2 52:=
front93 [8,14,21,27,34,40,43,46,47,48,49] (by decide +kernel)
theorem gT330b:Back rootT330 tT330b 29 2 52:=
back93 [5,8,14,21,27,34,40,43,46,47,48,49,51] (by decide +kernel)
theorem checkT330 (ha:Ray a):PairCheck rootT330 vT330 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT330 120 54 z ≤ dot vT330 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 120 at hb
  change x.j + y.j ≤ 54 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT330a :x.j ≤ 27
    · exact pair fT330al gT330al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT330ah gT330ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fT330b gT330b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT330:Packing rootT330 vT330:=
  ⟨checkT330 (Or.inl rfl),checkT330 (Or.inr (Or.inl rfl)),checkT330 (Or.inr (Or.inr rfl))⟩
def Yms:Pass86.Tag:=⟨rootT330,vT330,by decide,by decide,packT330⟩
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
def vT331:Shape:= ⟨695901692145312460800,3188893639553218252800,81608141239361740800⟩
def rootT331:Shape:= ⟨113,57,17⟩
def tT331al:Shape:= ⟨12177185803092841412,113135933802083490636,164031329303174779483⟩
theorem fT331al:Front rootT331 vT331 tT331al 90 2 28:=
front93 [8,15,22] (by decide +kernel)
theorem gT331al:Back rootT331 tT331al 95 2 52:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,43,44,45,46,47,48,49,50,51] (by decide +kernel)
def tT331ah:Shape:= ⟨6446967820480750934,121871763840928204800,189521851125563366400⟩
theorem fT331ah:Front rootT331 vT331 tT331ah 90 29 55:=
front93 [35,39,42,49] (by decide +kernel)
theorem gT331ah:Back rootT331 tT331ah 112 2 28:=
back93 [5,8,10,12,14,15,17,19,22,25,26,27] (by decide +kernel)
def tT331b:Shape:= ⟨12177185803092841412,74395606915167292236,105763277025504623436⟩
theorem fT331b:Front rootT331 vT331 tT331b 112 2 55:=
front93 [8,15,28,35,42,46,49,50,51,52] (by decide +kernel)
theorem gT331b:Back rootT331 tT331b 22 2 55:=
back93 [8,15,28,35,42,46,49,50,51,52,54] (by decide +kernel)
theorem checkT331 (ha:Ray a):PairCheck rootT331 vT331 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT331 113 57 z ≤ dot vT331 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 113 at hb
  change x.j + y.j ≤ 57 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT331a :x.j ≤ 28
    · exact pair fT331al gT331al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT331ah gT331ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fT331b gT331b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT331:Packing rootT331 vT331:=
  ⟨checkT331 (Or.inl rfl),checkT331 (Or.inr (Or.inl rfl)),checkT331 (Or.inr (Or.inr rfl))⟩
def Ymt:Pass86.Tag:=⟨rootT331,vT331,by decide,by decide,packT331⟩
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
def vT332:Shape:= ⟨803131929706738176000,4764282301632753100800,54339529567332556800⟩
def rootT332:Shape:= ⟨160,61,19⟩
def tT332al:Shape:= ⟨12893472024686557867,140274060963639773867,206235496484813030400⟩
theorem fT332al:Front rootT332 vT332 tT332al 90 2 30:=
front93 [9,16] (by decide +kernel)
theorem gT332al:Back rootT332 tT332al 122 2 54:=
back93 [5,8,10,12,14,15,17,19,22,25,28,32,35,38,41,43,45,47,48,50,51,53] (by decide +kernel)
def tT332ahl:Shape:= ⟨7163232505033175040,156385863099456768000,243005516275162291200⟩
theorem fT332ahl:Front rootT332 vT332 tT332ahl 90 31 45:=
front93 [] (by decide +kernel)
theorem gT332ahl:Back rootT332 tT332ahl 144 2 30:=
back93 [5,7,9,11,13,16,20,23,25,27,29] (by decide +kernel)
def tT332ahh:Shape:= ⟨3582031125505044480,172564347126892032000,268075984314036787200⟩
theorem fT332ahh:Front rootT332 vT332 tT332ahh 90 46 59:=
front93 [52,56] (by decide +kernel)
theorem gT332ahh:Back rootT332 tT332ahh 159 2 15:=
back93 [5,8,10,12,14] (by decide +kernel)
def tT332blll:Shape:= ⟨12893472024686557867,89785148107854045867,128525096254477073067⟩
theorem fT332blll:Front rootT332 vT332 tT332blll 159 2 9:=
front93 [] (by decide +kernel)
theorem gT332blll:Back rootT332 tT332blll 69 2 55:=
back93 [5,8,10,12,15,19,22,25,28,32,35,37,39,42,44,46,49,50,51,52,53,54] (by decide +kernel)
def tT332bllh:Shape:= ⟨12177185803092841412,88371518510668854212,126783970038063649130⟩
theorem fT332bllh:Front rootT332 vT332 tT332bllh 159 10 16:=
front93 [] (by decide +kernel)
theorem gT332bllh:Back rootT332 tT332bllh 69 2 51:=
back93 [5,8,11,14,17,20,23,26,28,30,33,36,39,41,42,44,45,47,48,50] (by decide +kernel)
def tT332blh:Shape:= ⟨10028334830112153600,84118653445775791543,121560773191689062400⟩
theorem fT332blh:Front rootT332 vT332 tT332blh 159 17 30:=
front93 [] (by decide +kernel)
theorem gT332blh:Back rootT332 tT332blh 69 2 44:=
back93 [4,7,10,12,14,15,18,23,26,29,32,34,37,38,39,41,42] (by decide +kernel)
def tT332bhl:Shape:= ⟨7163232505033175040,78397866344567592960,117653176080789811200⟩
theorem fT332bhl:Front rootT332 vT332 tT332bhl 159 31 45:=
front93 [] (by decide +kernel)
theorem gT332bhl:Back rootT332 tT332bhl 69 2 30:=
back93 [5,7,9,11,13,16,20,23,25,26,27,29] (by decide +kernel)
def tT332bhhl:Shape:= ⟨3582031125505044480,75493442962280448000,117653176080789811200⟩
theorem fT332bhhl:Front rootT332 vT332 tT332bhhl 159 46 52:=
front93 [] (by decide +kernel)
theorem gT332bhhl:Back rootT332 tT332bhhl 69 2 15:=
back93 [5,8,10,11,12,14] (by decide +kernel)
def tT332bhhhl:Shape:= ⟨1433969331251712000,75493442962280448000,117653176080789811200⟩
theorem fT332bhhhl:Front rootT332 vT332 tT332bhhhl 159 53 56:=
front93 [] (by decide +kernel)
theorem gT332bhhhl:Back rootT332 tT332bhhhl 69 2 8:=
back93 [5] (by decide +kernel)
def tT332bhhhhlla:Shape:= ⟨979771007352268800,75493442962280448000,117653176080789811200⟩
theorem fT332bhhhhlla:Front rootT332 vT332 tT332bhhhhlla 125 57 57:=
front93 [] (by decide +kernel)
theorem gT332bhhhhlla:Back rootT332 tT332bhhhhlla 69 2 4:=
back93 [] (by decide +kernel)
def tT332bhhhhllb:Shape:= ⟨979771007352268800,37743646898264832000,59155417323415987200⟩
theorem fT332bhhhhllb:Front rootT332 vT332 tT332bhhhhllb 159 57 57:=
front93 [] (by decide +kernel)
theorem gT332bhhhhllb:Back rootT332 tT332bhhhhllb 34 2 4:=
back93 [] (by decide +kernel)
def tT332bhhhhlh:Shape:= ⟨979771007352268800,75493442962280448000,117653176080789811200⟩
theorem fT332bhhhhlh:Front rootT332 vT332 tT332bhhhhlh 159 58 58:=
front93 [] (by decide +kernel)
theorem gT332bhhhhlh:Back rootT332 tT332bhhhhlh 69 2 3:=
back93 [] (by decide +kernel)
def tT332bhhhhh:Shape:= ⟨979771007352268800,75493442962280448000,117653176080789811200⟩
theorem fT332bhhhhh:Front rootT332 vT332 tT332bhhhhh 159 59 59:=
front93 [] (by decide +kernel)
theorem gT332bhhhhh:Back rootT332 tT332bhhhhh 69 2 2:=
back93 [] (by decide +kernel)
theorem checkT332 (ha:Ray a):PairCheck rootT332 vT332 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT332 160 61 z ≤ dot vT332 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 160 at hb
  change x.j + y.j ≤ 61 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT332a :x.j ≤ 30
    · exact pair fT332al gT332al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT332ah :x.j ≤ 45
      · exact pair fT332ahl gT332ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT332ahh gT332ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT332b :x.j ≤ 30
    · by_cases hT332bl :x.j ≤ 16
      · by_cases hT332bll :x.j ≤ 9
        · exact pair fT332blll gT332blll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · exact pair fT332bllh gT332bllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT332blh gT332blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT332bh :x.j ≤ 45
      · exact pair fT332bhl gT332bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · by_cases hT332bhh :x.j ≤ 52
        · exact pair fT332bhhl gT332bhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · by_cases hT332bhhh :x.j ≤ 56
          · exact pair fT332bhhhl gT332bhhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
          · by_cases hT332bhhhh :x.j ≤ 58
            · by_cases hT332bhhhhl :x.j ≤ 57
              · by_cases hT332bhhhhll :x.b ≤ 125
                · exact pair fT332bhhhhlla gT332bhhhhlla hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
                · exact pair fT332bhhhhllb gT332bhhhhllb hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
              · exact pair fT332bhhhhlh gT332bhhhhlh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
            · exact pair fT332bhhhhh gT332bhhhhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT332:Packing rootT332 vT332:=
  ⟨checkT332 (Or.inl rfl),checkT332 (Or.inr (Or.inl rfl)),checkT332 (Or.inr (Or.inr rfl))⟩
def Ymu:Pass86.Tag:=⟨rootT332,vT332,by decide,by decide,packT332⟩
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
