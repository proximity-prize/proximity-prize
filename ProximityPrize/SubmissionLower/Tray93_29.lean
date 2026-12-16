import ProximityPrize.SubmissionLower.Tray93_21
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
def vT261:Shape:= ⟨695901692145312460800,3675711023748800870400,90994068919631462400⟩
def rootT261:Shape:= ⟨132,57,17⟩
def tT261al:Shape:= ⟨12177185803092841412,122660708914166043106,178357236712832906542⟩
theorem fT261al:Front rootT261 vT261 tT261al 90 2 28:=
front93 [8,15] (by decide +kernel)
theorem gT261al:Back rootT261 tT261al 105 2 52:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,43,44,45,46,47,48,49,50,51] (by decide +kernel)
def tT261ah:Shape:= ⟨6446967820480750934,142364510275679539200,221277777308137728000⟩
theorem fT261ah:Front rootT261 vT261 tT261ah 90 29 55:=
front93 [35,42,49] (by decide +kernel)
theorem gT261ah:Back rootT261 tT261ah 131 2 28:=
back93 [5,8,10,12,14,15,17,19,22,25,26,27] (by decide +kernel)
def tT261b:Shape:= ⟨12177185803092841412,74395606915167292236,105763277025504623436⟩
theorem fT261b:Front rootT261 vT261 tT261b 131 2 55:=
front93 [8,15,28,35,42,46,49,50,51,52] (by decide +kernel)
theorem gT261b:Back rootT261 tT261b 41 2 55:=
back93 [5,8,12,15,22,28,35,42,46,49,50,51,52,54] (by decide +kernel)
theorem checkT261 (ha:Ray a):PairCheck rootT261 vT261 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT261 132 57 z ≤ dot vT261 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 132 at hb
  change x.j + y.j ≤ 57 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT261a :x.j ≤ 28
    · exact pair fT261al gT261al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT261ah gT261ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fT261b gT261b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT261:Packing rootT261 vT261:=
  ⟨checkT261 (Or.inl rfl),checkT261 (Or.inr (Or.inl rfl)),checkT261 (Or.inr (Or.inr rfl))⟩
def Ykb:Pass86.Tag:=⟨rootT261,vT261,by decide,by decide,packT261⟩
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
def vT262:Shape:= ⟨803131929706738176000,4460704803947044454400,51079156857055641600⟩
def rootT262:Shape:= ⟨149,61,19⟩
def tT262al:Shape:= ⟨12893472024686557867,134558334979965917867,196207309269263232000⟩
theorem fT262al:Front rootT262 vT262 tT262al 90 2 30:=
front93 [9,16] (by decide +kernel)
theorem gT262al:Back rootT262 tT262al 116 2 54:=
back93 [5,8,10,12,14,15,17,19,22,25,28,32,35,38,41,43,45,47,48,50,51,53] (by decide +kernel)
def tT262ahl:Shape:= ⟨7163232505033175040,150993035090311680000,234648693595537459200⟩
theorem fT262ahl:Front rootT262 vT262 tT262ahl 90 31 45:=
front93 [] (by decide +kernel)
theorem gT262ahl:Back rootT262 tT262ahl 139 2 30:=
back93 [5,7,9,11,13,16,20,23,25,27,29] (by decide +kernel)
def tT262ahh:Shape:= ⟨3582031125505044480,160700125506772838400,249690974418862156800⟩
theorem fT262ahh:Front rootT262 vT262 tT262ahh 90 46 59:=
front93 [52,56] (by decide +kernel)
theorem gT262ahh:Back rootT262 tT262ahh 148 2 15:=
back93 [5,8,10,12,14] (by decide +kernel)
def tT262blll:Shape:= ⟨12177185803092841412,77894265887378046495,111025471887439709365⟩
theorem fT262blll:Front rootT262 vT262 tT262blll 148 2 9:=
front93 [] (by decide +kernel)
theorem gT262blll:Back rootT262 tT262blll 58 2 52:=
back93 [5,8,11,14,18,21,24,27,31,34,37,40,43,46,47,48,49,50,51] (by decide +kernel)
def tT262bllh:Shape:= ⟨12177185803092841412,77894265887378046495,111025471887439709365⟩
theorem fT262bllh:Front rootT262 vT262 tT262bllh 148 10 16:=
front93 [] (by decide +kernel)
theorem gT262bllh:Back rootT262 tT262bllh 58 2 51:=
back93 [5,8,11,14,20,26,30,33,36,39,41,42,44,45,47,48,50] (by decide +kernel)
def tT262blh:Shape:= ⟨10028334830112153600,73647488731485564343,105802274215490051658⟩
theorem fT262blh:Front rootT262 vT262 tT262blh 148 17 30:=
front93 [] (by decide +kernel)
theorem gT262blh:Back rootT262 tT262blh 58 2 44:=
back93 [4,7,10,12,15,18,23,26,29,32,34,37,38,39,41,42] (by decide +kernel)
def tT262bhl:Shape:= ⟨7163232505033175040,67940500890678681600,99268166185615180800⟩
theorem fT262bhl:Front rootT262 vT262 tT262bhl 148 31 45:=
front93 [] (by decide +kernel)
theorem gT262bhl:Back rootT262 tT262bhl 58 2 30:=
back93 [5,7,9,11,13,16,20,23,25,26,27,29] (by decide +kernel)
def tT262bhhl:Shape:= ⟨3582031125505044480,63629221342161254400,99268166185615180800⟩
theorem fT262bhhl:Front rootT262 vT262 tT262bhhl 148 46 52:=
front93 [] (by decide +kernel)
theorem gT262bhhl:Back rootT262 tT262bhhl 58 2 15:=
back93 [5,8,10,11,12,14] (by decide +kernel)
def tT262bhhhl:Shape:= ⟨1433969331251712000,63629221342161254400,99268166185615180800⟩
theorem fT262bhhhl:Front rootT262 vT262 tT262bhhhl 148 53 56:=
front93 [] (by decide +kernel)
theorem gT262bhhhl:Back rootT262 tT262bhhhl 58 2 8:=
back93 [5] (by decide +kernel)
def tT262bhhhhlla:Shape:= ⟨979771007352268800,63629221342161254400,99268166185615180800⟩
theorem fT262bhhhhlla:Front rootT262 vT262 tT262bhhhhlla 119 57 57:=
front93 [] (by decide +kernel)
theorem gT262bhhhhlla:Back rootT262 tT262bhhhhlla 58 2 4:=
back93 [] (by decide +kernel)
def tT262bhhhhllb:Shape:= ⟨979771007352268800,32350818889119744000,50798594643791155200⟩
theorem fT262bhhhhllb:Front rootT262 vT262 tT262bhhhhllb 148 57 57:=
front93 [] (by decide +kernel)
theorem gT262bhhhhllb:Back rootT262 tT262bhhhhllb 29 2 4:=
back93 [] (by decide +kernel)
def tT262bhhhhlh:Shape:= ⟨979771007352268800,63629221342161254400,99268166185615180800⟩
theorem fT262bhhhhlh:Front rootT262 vT262 tT262bhhhhlh 148 58 58:=
front93 [] (by decide +kernel)
theorem gT262bhhhhlh:Back rootT262 tT262bhhhhlh 58 2 3:=
back93 [] (by decide +kernel)
def tT262bhhhhh:Shape:= ⟨979771007352268800,63629221342161254400,99268166185615180800⟩
theorem fT262bhhhhh:Front rootT262 vT262 tT262bhhhhh 148 59 59:=
front93 [] (by decide +kernel)
theorem gT262bhhhhh:Back rootT262 tT262bhhhhh 58 2 2:=
back93 [] (by decide +kernel)
theorem checkT262 (ha:Ray a):PairCheck rootT262 vT262 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT262 149 61 z ≤ dot vT262 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 149 at hb
  change x.j + y.j ≤ 61 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT262a :x.j ≤ 30
    · exact pair fT262al gT262al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT262ah :x.j ≤ 45
      · exact pair fT262ahl gT262ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT262ahh gT262ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT262b :x.j ≤ 30
    · by_cases hT262bl :x.j ≤ 16
      · by_cases hT262bll :x.j ≤ 9
        · exact pair fT262blll gT262blll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · exact pair fT262bllh gT262bllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT262blh gT262blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT262bh :x.j ≤ 45
      · exact pair fT262bhl gT262bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · by_cases hT262bhh :x.j ≤ 52
        · exact pair fT262bhhl gT262bhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · by_cases hT262bhhh :x.j ≤ 56
          · exact pair fT262bhhhl gT262bhhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
          · by_cases hT262bhhhh :x.j ≤ 58
            · by_cases hT262bhhhhl :x.j ≤ 57
              · by_cases hT262bhhhhll :x.b ≤ 119
                · exact pair fT262bhhhhlla gT262bhhhhlla hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
                · exact pair fT262bhhhhllb gT262bhhhhllb hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
              · exact pair fT262bhhhhlh gT262bhhhhlh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
            · exact pair fT262bhhhhh gT262bhhhhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT262:Packing rootT262 vT262:=
  ⟨checkT262 (Or.inl rfl),checkT262 (Or.inr (Or.inl rfl)),checkT262 (Or.inr (Or.inr rfl))⟩
def Ykc:Pass86.Tag:=⟨rootT262,vT262,by decide,by decide,packT262⟩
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
def vT263:Shape:= ⟨549777436566799564800,3549412596996555264000,98898008018805964800⟩
def rootT263:Shape:= ⟨146,51,15⟩
def tT263al:Shape:= ⟨10744616949412290560,121719729885004943360,181165028445938534400⟩
theorem fT263al:Front rootT263 vT263 tT263al 90 2 25:=
front93 [7,13] (by decide +kernel)
theorem gT263al:Back rootT263 tT263al 107 2 49:=
back93 [4,5,6,7,10,13,16,19,22,25,28,31,34,37,38,39,40,41,42,43,44,45,46,48] (by decide +kernel)
def tT263ah:Shape:= ⟨5730710763630451200,155307297497627750400,241334151739237324800⟩
theorem fT263ah:Front rootT263 vT263 tT263ah 90 26 49:=
front93 [31,37,43] (by decide +kernel)
theorem gT263ah:Back rootT263 tT263ah 143 2 25:=
back93 [4,5,6,7,10,13,16,19,22,23,24] (by decide +kernel)
def tT263b:Shape:= ⟨10744616949412290560,72208806363801620480,103245531419264000000⟩
theorem fT263b:Front rootT263 vT263 tT263b 145 2 49:=
front93 [7,13,25,31,37,40,43,44,45,46] (by decide +kernel)
theorem gT263b:Back rootT263 tT263b 55 2 49:=
back93 [4,7,10,13,16,19,22,25,28,31,34,37,40,41,42,43,44,45,46,48] (by decide +kernel)
theorem checkT263 (ha:Ray a):PairCheck rootT263 vT263 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT263 146 51 z ≤ dot vT263 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 146 at hb
  change x.j + y.j ≤ 51 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT263a :x.j ≤ 25
    · exact pair fT263al gT263al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT263ah gT263ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fT263b gT263b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT263:Packing rootT263 vT263:=
  ⟨checkT263 (Or.inl rfl),checkT263 (Or.inr (Or.inl rfl)),checkT263 (Or.inr (Or.inr rfl))⟩
def Ykd:Pass86.Tag:=⟨rootT263,vT263,by decide,by decide,packT263⟩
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
def vT264:Shape:= ⟨505153056986825011200,3230488269328911206400,49004374223243059200⟩
def rootT264:Shape:= ⟨138,49,15⟩
def tT264all:Shape:= ⟨8595777129542272000,96490861578354150400,144395008655589273600⟩
theorem fT264all:Front rootT264 vT264 tT264all 90 2 13:=
front93 [] (by decide +kernel)
theorem gT264all:Back rootT264 tT264all 85 2 38:=
back93 [4,5,6,8,9,11,14,16,20,23,25,29,32,34,35,36] (by decide +kernel)
def tT264alh:Shape:= ⟨7879502737005325964,111221660456558703710,172808205766313702400⟩
theorem fT264alh:Front rootT264 vT264 tT264alh 90 14 24:=
front93 [] (by decide +kernel)
theorem gT264alh:Back rootT264 tT264alh 102 2 35:=
back93 [4,5,6,8,10,14,16,18,20,21,23,25,26,27,29,31,32,33] (by decide +kernel)
def tT264ahl:Shape:= ⟨5730710763630451200,130500288655560345600,202892767412963097600⟩
theorem fT264ahl:Front rootT264 vT264 tT264ahl 90 25 36:=
front93 [] (by decide +kernel)
theorem gT264ahl:Back rootT264 tT264ahl 120 2 24:=
back93 [4,5,6,7,10,13,16,19,22,23] (by decide +kernel)
def tT264ahh:Shape:= ⟨2865873228782361600,147757338284824627200,229634599987762560000⟩
theorem fT264ahh:Front rootT264 vT264 tT264ahh 90 37 47:=
front93 [42] (by decide +kernel)
theorem gT264ahh:Back rootT264 tT264ahh 136 2 12:=
back93 [4,5,6,7,10,11] (by decide +kernel)
def tT264bllll:Shape:= ⟨10028334830112153600,63176324017195337143,90043775239291040915⟩
theorem fT264bllll:Front rootT264 vT264 tT264bllll 137 2 4:=
front93 [] (by decide +kernel)
theorem gT264bllll:Back rootT264 tT264bllll 47 2 44:=
back93 [4,7,10,12,15,18,23,26,29,32,34,37,38,39,41,42] (by decide +kernel)
def tT264blllh:Shape:= ⟨10028334830112153600,63176324017195337143,90043775239291040915⟩
theorem fT264blllh:Front rootT264 vT264 tT264blllh 137 5 7:=
front93 [] (by decide +kernel)
theorem gT264blllh:Back rootT264 tT264blllh 47 2 44:=
back93 [4,7,10,12,15,18,23,26,29,32,34,37,38,39,41,42] (by decide +kernel)
def tT264bllh:Shape:= ⟨9312054722513675816,61758482225973161354,88302792813115663754⟩
theorem fT264bllh:Front rootT264 vT264 tT264bllh 137 8 13:=
front93 [] (by decide +kernel)
theorem gT264bllh:Back rootT264 tT264bllh 47 2 41:=
back93 [4,6,8,9,11,14,16,19,21,26,29,31,34,35,36,38,39] (by decide +kernel)
def tT264blh:Shape:= ⟨7879502737005325964,58912879818293871710,84821022084536552728⟩
theorem fT264blh:Front rootT264 vT264 tT264blh 137 14 24:=
front93 [] (by decide +kernel)
theorem gT264blh:Back rootT264 tT264blh 47 2 35:=
back93 [4,6,8,10,14,16,18,20,21,23,25,27,29,31,32,33] (by decide +kernel)
def tT264bhl:Shape:= ⟨5730710763630451200,54601081346372083200,80883156290440550400⟩
theorem fT264bhl:Front rootT264 vT264 tT264bhl 137 25 36:=
front93 [] (by decide +kernel)
theorem gT264bhl:Back rootT264 tT264bhl 47 2 24:=
back93 [4,5,6,7,10,13,16,17,18,19,20,21,22,23] (by decide +kernel)
def tT264bhhl:Shape:= ⟨2865873228782361600,51764999722042060800,80883156290440550400⟩
theorem fT264bhhl:Front rootT264 vT264 tT264bhhl 137 37 42:=
front93 [] (by decide +kernel)
theorem gT264bhhl:Back rootT264 tT264bhhl 47 2 12:=
back93 [4,5,6,7,8,9,10,11] (by decide +kernel)
def tT264bhhhll:Shape:= ⟨1433969331251712000,51764999722042060800,80883156290440550400⟩
theorem fT264bhhhll:Front rootT264 vT264 tT264bhhhll 137 43 44:=
front93 [] (by decide +kernel)
theorem gT264bhhhll:Back rootT264 tT264bhhhll 47 2 6:=
back93 [4,5] (by decide +kernel)
def tT264bhhhlha:Shape:= ⟨979771007352268800,51764999722042060800,80883156290440550400⟩
theorem fT264bhhhlha:Front rootT264 vT264 tT264bhhhlha 114 45 45:=
front93 [] (by decide +kernel)
theorem gT264bhhhlha:Back rootT264 tT264bhhhlha 47 2 4:=
back93 [] (by decide +kernel)
def tT264bhhhlhb:Shape:= ⟨979771007352268800,25879425278145638400,40770407428241356800⟩
theorem fT264bhhhlhb:Front rootT264 vT264 tT264bhhhlhb 137 45 45:=
front93 [] (by decide +kernel)
theorem gT264bhhhlhb:Back rootT264 tT264bhhhlhb 23 2 4:=
back93 [] (by decide +kernel)
def tT264bhhhh:Shape:= ⟨979771007352268800,51764999722042060800,80883156290440550400⟩
theorem fT264bhhhh:Front rootT264 vT264 tT264bhhhh 137 46 47:=
front93 [] (by decide +kernel)
theorem gT264bhhhh:Back rootT264 tT264bhhhh 47 2 3:=
back93 [] (by decide +kernel)
theorem checkT264 (ha:Ray a):PairCheck rootT264 vT264 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT264 138 49 z ≤ dot vT264 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 138 at hb
  change x.j + y.j ≤ 49 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT264a :x.j ≤ 24
    · by_cases hT264al :x.j ≤ 13
      · exact pair fT264all gT264all hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT264alh gT264alh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT264ah :x.j ≤ 36
      · exact pair fT264ahl gT264ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT264ahh gT264ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT264b :x.j ≤ 24
    · by_cases hT264bl :x.j ≤ 13
      · by_cases hT264bll :x.j ≤ 7
        · by_cases hT264blll :x.j ≤ 4
          · exact pair fT264bllll gT264bllll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
          · exact pair fT264blllh gT264blllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · exact pair fT264bllh gT264bllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT264blh gT264blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT264bh :x.j ≤ 36
      · exact pair fT264bhl gT264bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · by_cases hT264bhh :x.j ≤ 42
        · exact pair fT264bhhl gT264bhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · by_cases hT264bhhh :x.j ≤ 45
          · by_cases hT264bhhhl :x.j ≤ 44
            · exact pair fT264bhhhll gT264bhhhll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
            · by_cases hT264bhhhlh :x.b ≤ 114
              · exact pair fT264bhhhlha gT264bhhhlha hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
              · exact pair fT264bhhhlhb gT264bhhhlhb hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
          · exact pair fT264bhhhh gT264bhhhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT264:Packing rootT264 vT264:=
  ⟨checkT264 (Or.inl rfl),checkT264 (Or.inr (Or.inl rfl)),checkT264 (Or.inr (Or.inr rfl))⟩
def Yke:Pass86.Tag:=⟨rootT264,vT264,by decide,by decide,packT264⟩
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
def vT265:Shape:= ⟨527242948267907174400,3455442062224811827200,73383093453328128000⟩
def rootT265:Shape:= ⟨145,50,15⟩
def tT265al:Shape:= ⟨10744616949412290560,121719729885004943360,181165028445938534400⟩
theorem fT265al:Front rootT265 vT265 tT265al 90 2 25:=
front93 [7,13] (by decide +kernel)
theorem gT265al:Back rootT265 tT265al 107 2 48:=
back93 [4,5,6,7,10,13,16,19,22,25,28,31,34,37,38,39,40,41,42,43,44,45,46] (by decide +kernel)
def tT265ah:Shape:= ⟨5730710763630451200,153150166293969715200,237991422667387392000⟩
theorem fT265ah:Front rootT265 vT265 tT265ah 90 26 48:=
front93 [31,37,43] (by decide +kernel)
theorem gT265ah:Back rootT265 tT265ah 141 2 24:=
back93 [4,5,6,7,10,13,16,19,22,23] (by decide +kernel)
def tT265bl:Shape:= ⟨10744616949412290560,71256673219163095040,101812940631598991360⟩
theorem fT265bl:Front rootT265 vT265 tT265bl 144 2 25:=
front93 [7,13] (by decide +kernel)
theorem gT265bl:Back rootT265 tT265bl 54 2 48:=
back93 [4,7,10,13,16,19,22,25,28,31,34,37,40,41,42,43,44,45,46] (by decide +kernel)
def tT265bh:Shape:= ⟨5730710763630451200,61248084774305203200,92582708041915315200⟩
theorem fT265bh:Front rootT265 vT265 tT265bh 144 26 48:=
front93 [37,43] (by decide +kernel)
theorem gT265bh:Back rootT265 tT265bh 54 2 24:=
back93 [4,5,6,7,10,13,16,17,18,19,20,21,22,23] (by decide +kernel)
theorem checkT265 (ha:Ray a):PairCheck rootT265 vT265 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT265 145 50 z ≤ dot vT265 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 145 at hb
  change x.j + y.j ≤ 50 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT265a :x.j ≤ 25
    · exact pair fT265al gT265al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT265ah gT265ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT265b :x.j ≤ 25
    · exact pair fT265bl gT265bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT265bh gT265bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT265:Packing rootT265 vT265:=
  ⟨checkT265 (Or.inl rfl),checkT265 (Or.inr (Or.inl rfl)),checkT265 (Or.inr (Or.inr rfl))⟩
def Ykf:Pass86.Tag:=⟨rootT265,vT265,by decide,by decide,packT265⟩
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
def vT266:Shape:= ⟨830952182550707712000,4032463091938646630400,66269550037997721600⟩
def rootT266:Shape:= ⟨131,62,19⟩
def tT266al:Shape:= ⟨12893472024686557867,127889987999013085867,185828725114789649067⟩
theorem fT266al:Front rootT266 vT266 tT266al 90 2 31:=
front93 [9,16] (by decide +kernel)
theorem gT266al:Back rootT266 tT266al 109 2 54:=
back93 [5,8,10,12,14,15,19,22,25,28,32,35,38,41,43,45,47,48,50,51,53] (by decide +kernel)
def tT266ah:Shape:= ⟨7163232505033175040,141285944673850521600,219606412772212761600⟩
theorem fT266ah:Front rootT266 vT266 tT266ah 90 32 60:=
front93 [39,46,53,55,57] (by decide +kernel)
theorem gT266ah:Back rootT266 tT266ah 130 2 30:=
back93 [5,7,9,11,13,16,20,23,25,27,29] (by decide +kernel)
def tT266bl:Shape:= ⟨13609759190887348548,82934561290373691285,117842082164618706190⟩
theorem fT266bl:Front rootT266 vT266 tT266bl 130 2 31:=
front93 [5,9,16] (by decide +kernel)
theorem gT266bl:Back rootT266 tT266bl 40 2 60:=
back93 [5,9,16,24,31,39,46,53,55,56,57] (by decide +kernel)
def tT266bh:Shape:= ⟨7163232505033175040,50828448329769553920,73052135703931008000⟩
theorem fT266bh:Front rootT266 vT266 tT266bh 130 32 60:=
front93 [46,53,55,57] (by decide +kernel)
theorem gT266bh:Back rootT266 tT266bh 40 2 30:=
back93 [5,7,9,11,13,16,20,23,25,26,27,29] (by decide +kernel)
theorem checkT266 (ha:Ray a):PairCheck rootT266 vT266 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT266 131 62 z ≤ dot vT266 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 131 at hb
  change x.j + y.j ≤ 62 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT266a :x.j ≤ 31
    · exact pair fT266al gT266al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT266ah gT266ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT266b :x.j ≤ 31
    · exact pair fT266bl gT266bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT266bh gT266bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT266:Packing rootT266 vT266:=
  ⟨checkT266 (Or.inl rfl),checkT266 (Or.inr (Or.inl rfl)),checkT266 (Or.inr (Or.inr rfl))⟩
def Ykg:Pass86.Tag:=⟨rootT266,vT266,by decide,by decide,packT266⟩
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
def vT267:Shape:= ⟨573201118408555008000,3132870334908245452800,44558411436501811200⟩
def rootT267:Shape:= ⟨124,52,16⟩
def tT267all:Shape:= ⟨9312054722513675816,93164015257073853047,136038185975964441600⟩
theorem fT267all:Front rootT267 vT267 tT267all 90 2 14:=
front93 [] (by decide +kernel)
theorem gT267all:Back rootT267 tT267all 80 2 39:=
back93 [4,5,6,8,9,11,14,16,20,23,25,28,30,32,33,35,37,38] (by decide +kernel)
def tT267alh:Shape:= ⟨8595777129542272000,108859079332166195200,166122747622613836800⟩
theorem fT267alh:Front rootT267 vT267 tT267alh 90 15 26:=
front93 [] (by decide +kernel)
theorem gT267alh:Back rootT267 tT267alh 98 2 37:=
back93 [4,5,6,8,10,13,15,17,19,22,24,26,28,29,30,31,32,33,35] (by decide +kernel)
def tT267ah:Shape:= ⟨5730710763630451200,133735985461047398400,207906861020737996800⟩
theorem fT267ah:Front rootT267 vT267 tT267ah 90 27 50:=
front93 [32,38,44,47] (by decide +kernel)
theorem gT267ah:Back rootT267 tT267ah 123 2 25:=
back93 [4,5,6,7,10,13,16,19,22,23,24] (by decide +kernel)
def tT267blll:Shape:= ⟨10028334830112153600,61582204858213346743,87644755305081940115⟩
theorem fT267blll:Front rootT267 vT267 tT267blll 123 2 8:=
front93 [] (by decide +kernel)
theorem gT267blll:Back rootT267 tT267blll 33 2 44:=
back93 [4,7,12,18,23,29,34,37,39,41,42] (by decide +kernel)
def tT267bllh:Shape:= ⟨10028334830112153600,61582204858213346743,87644755305081940115⟩
theorem fT267bllh:Front rootT267 vT267 tT267bllh 123 9 14:=
front93 [] (by decide +kernel)
theorem gT267bllh:Back rootT267 tT267bllh 33 2 43:=
back93 [4,7,12,17,22,28,33,38,41] (by decide +kernel)
def tT267blh:Shape:= ⟨8595777129542272000,53034690187536128000,75565409367951283200⟩
theorem fT267blh:Front rootT267 vT267 tT267blh 123 15 26:=
front93 [] (by decide +kernel)
theorem gT267blh:Back rootT267 tT267blh 33 2 37:=
back93 [4,6,10,15,19,24,28,31,33,35] (by decide +kernel)
def tT267bh:Shape:= ⟨5730710763630451200,41307074490505843200,59542939393304928000⟩
theorem fT267bh:Front rootT267 vT267 tT267bh 123 27 50:=
front93 [38,44,47] (by decide +kernel)
theorem gT267bh:Back rootT267 tT267bh 33 2 25:=
back93 [4,7,10,13,16,19,20,21,22,23,24] (by decide +kernel)
theorem checkT267 (ha:Ray a):PairCheck rootT267 vT267 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT267 124 52 z ≤ dot vT267 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 124 at hb
  change x.j + y.j ≤ 52 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT267a :x.j ≤ 26
    · by_cases hT267al :x.j ≤ 14
      · exact pair fT267all gT267all hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT267alh gT267alh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT267ah gT267ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT267b :x.j ≤ 26
    · by_cases hT267bl :x.j ≤ 14
      · by_cases hT267bll :x.j ≤ 8
        · exact pair fT267blll gT267blll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · exact pair fT267bllh gT267bllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT267blh gT267blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT267bh gT267bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT267:Packing rootT267 vT267:=
  ⟨checkT267 (Or.inl rfl),checkT267 (Or.inr (Or.inl rfl)),checkT267 (Or.inr (Or.inr rfl))⟩
def Ykh:Pass86.Tag:=⟨rootT267,vT267,by decide,by decide,packT267⟩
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
def vT268:Shape:= ⟨830952182550707712000,4200718400055894528000,68640731176441190400⟩
def rootT268:Shape:= ⟨137,62,19⟩
def tT268al:Shape:= ⟨12893472024686557867,130747850990850013867,190126497279313092267⟩
theorem fT268al:Front rootT268 vT268 tT268al 90 2 31:=
front93 [16] (by decide +kernel)
theorem gT268al:Back rootT268 tT268al 112 2 54:=
back93 [5,8,10,12,14,15,17,19,22,25,28,32,35,38,41,43,45,47,48,50,51,53] (by decide +kernel)
def tT268ah:Shape:= ⟨7163232505033175040,147757338284824627200,229634599987762560000⟩
theorem fT268ah:Front rootT268 vT268 tT268ah 90 32 60:=
front93 [39,46,53,55,57] (by decide +kernel)
theorem gT268ah:Back rootT268 tT268ah 136 2 30:=
back93 [5,7,9,11,13,16,20,23,25,27,29] (by decide +kernel)
def tT268bl:Shape:= ⟨13609759190887348548,82934561290373691285,117842082164618706190⟩
theorem fT268bl:Front rootT268 vT268 tT268bl 136 2 31:=
front93 [5,9,16] (by decide +kernel)
theorem gT268bl:Back rootT268 tT268bl 46 2 60:=
back93 [5,9,16,24,31,39,46,53,55,56,57] (by decide +kernel)
def tT268bh:Shape:= ⟨7163232505033175040,56532465850072596480,81647681620750556160⟩
theorem fT268bh:Front rootT268 vT268 tT268bh 136 32 60:=
front93 [46,53,55,57] (by decide +kernel)
theorem gT268bh:Back rootT268 tT268bh 46 2 30:=
back93 [5,7,9,11,13,16,20,23,25,26,27,29] (by decide +kernel)
theorem checkT268 (ha:Ray a):PairCheck rootT268 vT268 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT268 137 62 z ≤ dot vT268 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 137 at hb
  change x.j + y.j ≤ 62 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT268a :x.j ≤ 31
    · exact pair fT268al gT268al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT268ah gT268ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT268b :x.j ≤ 31
    · exact pair fT268bl gT268bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT268bh gT268bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT268:Packing rootT268 vT268:=
  ⟨checkT268 (Or.inl rfl),checkT268 (Or.inr (Or.inl rfl)),checkT268 (Or.inr (Or.inr rfl))⟩
def Yki:Pass86.Tag:=⟨rootT268,vT268,by decide,by decide,packT268⟩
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
def vT269:Shape:= ⟨527242948267907174400,3522378631594773657600,74568684022549862400⟩
def rootT269:Shape:= ⟨148,50,15⟩
def tT269al:Shape:= ⟨10744616949412290560,122671863029643468800,182836392981863500800⟩
theorem fT269al:Front rootT269 vT269 tT269al 90 2 25:=
front93 [7,13] (by decide +kernel)
theorem gT269al:Back rootT269 tT269al 108 2 48:=
back93 [4,5,6,7,10,13,16,19,22,25,28,31,34,37,38,39,40,41,42,43,44,45,46] (by decide +kernel)
def tT269ah:Shape:= ⟨5730710763630451200,155307297497627750400,241334151739237324800⟩
theorem fT269ah:Front rootT269 vT269 tT269ah 90 26 48:=
front93 [37,43] (by decide +kernel)
theorem gT269ah:Back rootT269 tT269ah 143 2 24:=
back93 [4,5,6,7,10,13,16,19,22,23] (by decide +kernel)
def tT269bl:Shape:= ⟨10744616949412290560,74113072653078671360,106110712994594017280⟩
theorem fT269bl:Front rootT269 vT269 tT269bl 147 2 25:=
front93 [7,13] (by decide +kernel)
theorem gT269bl:Back rootT269 tT269bl 57 2 48:=
back93 [4,7,10,13,16,19,22,25,28,31,34,37,40,41,42,43,44,45,46] (by decide +kernel)
def tT269bh:Shape:= ⟨5730710763630451200,64096800529133683200,97596801649690214400⟩
theorem fT269bh:Front rootT269 vT269 tT269bh 147 26 48:=
front93 [37,43,44,45,46] (by decide +kernel)
theorem gT269bh:Back rootT269 tT269bh 57 2 24:=
back93 [4,5,6,7,10,13,16,17,18,19,20,21,22,23] (by decide +kernel)
theorem checkT269 (ha:Ray a):PairCheck rootT269 vT269 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT269 148 50 z ≤ dot vT269 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 148 at hb
  change x.j + y.j ≤ 50 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT269a :x.j ≤ 25
    · exact pair fT269al gT269al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT269ah gT269ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT269b :x.j ≤ 25
    · exact pair fT269bl gT269bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT269bh gT269bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT269:Packing rootT269 vT269:=
  ⟨checkT269 (Or.inl rfl),checkT269 (Or.inr (Or.inl rfl)),checkT269 (Or.inr (Or.inr rfl))⟩
def Ykj:Pass86.Tag:=⟨rootT269,vT269,by decide,by decide,packT269⟩
end
end Koala6979.Solve12.Packs
