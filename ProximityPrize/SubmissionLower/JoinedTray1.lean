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
def vT234:Shape:= ⟨830952182550707712000,3667909924351276185600,61131990904703539200⟩
def rootT234:Shape:= ⟨118,62,19⟩
def tT234al:Shape:= ⟨12893472024686557867,121221641018060253867,175800590064234948267⟩
theorem fT234al:Front rootT234 vT234 tT234al 90 2 31:=
front93 [9,16,24] (by decide +kernel)
theorem gT234al:Back rootT234 tT234al 102 2 54:=
back93 [5,8,10,12,14,15,19,22,25,28,32,35,38,41,43,45,47,48,50,51,53] (by decide +kernel)
def tT234ah:Shape:= ⟨7163232505033175040,127264591850073292800,197878673805188198400⟩
theorem fT234ah:Front rootT234 vT234 tT234ah 90 32 60:=
front93 [39,46,53,55,57] (by decide +kernel)
theorem gT234ah:Back rootT234 tT234ah 117 2 30:=
back93 [5,7,9,11,13,16,20,23,25,26,27,29] (by decide +kernel)
def tT234bl:Shape:= ⟨13609759190887348548,82934561290373691285,117842082164618706190⟩
theorem fT234bl:Front rootT234 vT234 tT234bl 117 2 31:=
front93 [5,9,16] (by decide +kernel)
theorem gT234bl:Back rootT234 tT234bl 27 2 60:=
back93 [5,9,16,31,39,46,53,55,56,57] (by decide +kernel)
def tT234bh:Shape:= ⟨7163232505033175040,44480040096376135680,63485612649506165760⟩
theorem fT234bh:Front rootT234 vT234 tT234bh 117 32 60:=
front93 [46,53,55,57] (by decide +kernel)
theorem gT234bh:Back rootT234 tT234bh 27 2 30:=
back93 [5,9,13,16,23,25,27,29] (by decide +kernel)
theorem checkT234 (ha:Ray a):PairCheck rootT234 vT234 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT234 118 62 z ≤ dot vT234 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 118 at hb
  change x.j + y.j ≤ 62 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT234a :x.j ≤ 31
    · exact pair fT234al gT234al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT234ah gT234ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT234b :x.j ≤ 31
    · exact pair fT234bl gT234bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT234bh gT234bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT234:Packing rootT234 vT234:=
  ⟨checkT234 (Or.inl rfl),checkT234 (Or.inr (Or.inl rfl)),checkT234 (Or.inr (Or.inr rfl))⟩
def Yja:Pass86.Tag:=⟨rootT234,vT234,by decide,by decide,packT234⟩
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
def vT235:Shape:= ⟨803131929706738176000,4543498666952237721600,51968349414403891200⟩
def rootT235:Shape:= ⟨152,61,19⟩
def tT235al:Shape:= ⟨12893472024686557867,136463576974523869867,199550038341113164800⟩
theorem fT235al:Front rootT235 vT235 tT235al 90 2 30:=
front93 [9,16] (by decide +kernel)
theorem gT235al:Back rootT235 tT235al 118 2 54:=
back93 [5,8,10,12,14,15,17,19,22,25,28,32,35,38,41,43,45,47,48,50,51,53] (by decide +kernel)
def tT235ahl:Shape:= ⟨7163232505033175040,152071600692140697600,236320058131462425600⟩
theorem fT235ahl:Front rootT235 vT235 tT235ahl 90 31 45:=
front93 [] (by decide +kernel)
theorem gT235ahl:Back rootT235 tT235ahl 140 2 30:=
back93 [5,7,9,11,13,16,20,23,25,27,29] (by decide +kernel)
def tT235ahh:Shape:= ⟨3582031125505044480,163935822312259891200,254705068026637056000⟩
theorem fT235ahh:Front rootT235 vT235 tT235ahh 90 46 59:=
front93 [52,56] (by decide +kernel)
theorem gT235ahh:Back rootT235 tT235ahh 151 2 15:=
back93 [5,8,10,12,14] (by decide +kernel)
def tT235blll:Shape:= ⟨12177185803092841412,80751698421002812236,115323244110337147483⟩
theorem fT235blll:Front rootT235 vT235 tT235blll 151 2 9:=
front93 [] (by decide +kernel)
theorem gT235blll:Back rootT235 tT235blll 61 2 53:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,44,47,50] (by decide +kernel)
def tT235bllh:Shape:= ⟨12177185803092841412,80751698421002812236,115323244110337147483⟩
theorem fT235bllh:Front rootT235 vT235 tT235bllh 151 10 16:=
front93 [] (by decide +kernel)
theorem gT235bllh:Back rootT235 tT235bllh 61 2 51:=
back93 [5,8,11,14,17,20,26,30,33,36,39,41,42,44,45,47,48,50] (by decide +kernel)
def tT235blh:Shape:= ⟨10028334830112153600,76503260926291989943,110100046663544327315⟩
theorem fT235blh:Front rootT235 vT235 tT235blh 151 17 30:=
front93 [] (by decide +kernel)
theorem gT235blh:Back rootT235 tT235blh 61 2 44:=
back93 [4,7,10,12,15,18,23,26,29,32,34,37,38,39,41,42] (by decide +kernel)
def tT235bhl:Shape:= ⟨7163232505033175040,70792509650830202880,104282259793390080000⟩
theorem fT235bhl:Front rootT235 vT235 tT235bhl 151 31 45:=
front93 [] (by decide +kernel)
theorem gT235bhl:Back rootT235 tT235bhl 61 2 30:=
back93 [5,7,9,11,13,16,20,23,25,26,27,29] (by decide +kernel)
def tT235bhhl:Shape:= ⟨3582031125505044480,66864918147648307200,104282259793390080000⟩
theorem fT235bhhl:Front rootT235 vT235 tT235bhhl 151 46 52:=
front93 [] (by decide +kernel)
theorem gT235bhhl:Back rootT235 tT235bhhl 61 2 15:=
back93 [5,8,10,11,12,14] (by decide +kernel)
def tT235bhhhl:Shape:= ⟨1433969331251712000,66864918147648307200,104282259793390080000⟩
theorem fT235bhhhl:Front rootT235 vT235 tT235bhhhl 151 53 56:=
front93 [] (by decide +kernel)
theorem gT235bhhhl:Back rootT235 tT235bhhhl 61 2 8:=
back93 [5] (by decide +kernel)
def tT235bhhhhlla:Shape:= ⟨979771007352268800,66864918147648307200,104282259793390080000⟩
theorem fT235bhhhhlla:Front rootT235 vT235 tT235bhhhhlla 121 57 57:=
front93 [] (by decide +kernel)
theorem gT235bhhhhlla:Back rootT235 tT235bhhhhlla 61 2 4:=
back93 [] (by decide +kernel)
def tT235bhhhhllb:Shape:= ⟨979771007352268800,33429384490948761600,52469959179716121600⟩
theorem fT235bhhhhllb:Front rootT235 vT235 tT235bhhhhllb 151 57 57:=
front93 [] (by decide +kernel)
theorem gT235bhhhhllb:Back rootT235 tT235bhhhhllb 30 2 4:=
back93 [] (by decide +kernel)
def tT235bhhhhlh:Shape:= ⟨979771007352268800,66864918147648307200,104282259793390080000⟩
theorem fT235bhhhhlh:Front rootT235 vT235 tT235bhhhhlh 151 58 58:=
front93 [] (by decide +kernel)
theorem gT235bhhhhlh:Back rootT235 tT235bhhhhlh 61 2 3:=
back93 [] (by decide +kernel)
def tT235bhhhhh:Shape:= ⟨979771007352268800,66864918147648307200,104282259793390080000⟩
theorem fT235bhhhhh:Front rootT235 vT235 tT235bhhhhh 151 59 59:=
front93 [] (by decide +kernel)
theorem gT235bhhhhh:Back rootT235 tT235bhhhhh 61 2 2:=
back93 [] (by decide +kernel)
theorem checkT235 (ha:Ray a):PairCheck rootT235 vT235 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT235 152 61 z ≤ dot vT235 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 152 at hb
  change x.j + y.j ≤ 61 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT235a :x.j ≤ 30
    · exact pair fT235al gT235al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT235ah :x.j ≤ 45
      · exact pair fT235ahl gT235ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT235ahh gT235ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT235b :x.j ≤ 30
    · by_cases hT235bl :x.j ≤ 16
      · by_cases hT235bll :x.j ≤ 9
        · exact pair fT235blll gT235blll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · exact pair fT235bllh gT235bllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT235blh gT235blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT235bh :x.j ≤ 45
      · exact pair fT235bhl gT235bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · by_cases hT235bhh :x.j ≤ 52
        · exact pair fT235bhhl gT235bhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · by_cases hT235bhhh :x.j ≤ 56
          · exact pair fT235bhhhl gT235bhhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
          · by_cases hT235bhhhh :x.j ≤ 58
            · by_cases hT235bhhhhl :x.j ≤ 57
              · by_cases hT235bhhhhll :x.b ≤ 121
                · exact pair fT235bhhhhlla gT235bhhhhlla hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
                · exact pair fT235bhhhhllb gT235bhhhhllb hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
              · exact pair fT235bhhhhlh gT235bhhhhlh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
            · exact pair fT235bhhhhh gT235bhhhhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT235:Packing rootT235 vT235:=
  ⟨checkT235 (Or.inl rfl),checkT235 (Or.inr (Or.inl rfl)),checkT235 (Or.inr (Or.inr rfl))⟩
def Yjb:Pass86.Tag:=⟨rootT235,vT235,by decide,by decide,packT235⟩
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
def vT236:Shape:= ⟨645546951002450534400,4134897539262713548800,53746734529100390400⟩
def rootT236:Shape:= ⟨156,55,17⟩
def tT236all:Shape:= ⟨9312054722513675816,108390940363062067200,162780018550763904000⟩
theorem fT236all:Front rootT236 vT236 tT236all 90 2 14:=
front93 [] (by decide +kernel)
theorem gT236all:Back rootT236 tT236all 96 2 39:=
back93 [4,5,6,8,9,11,14,16,20,23,25,28,30,32,33,35,37,38] (by decide +kernel)
def tT236alh:Shape:= ⟨9312054722513675816,126472913926423071508,194535944733338265600⟩
theorem fT236alh:Front rootT236 vT236 tT236alh 90 15 27:=
front93 [] (by decide +kernel)
theorem gT236alh:Back rootT236 tT236alh 115 2 40:=
back93 [4,5,6,8,9,11,14,16,19,21,23,24,26,29,31,32,33,34,35,36,38] (by decide +kernel)
def tT236ahl:Shape:= ⟨6446967820480750934,146678772682995609600,227963235451837593600⟩
theorem fT236ahl:Front rootT236 vT236 tT236ahl 90 28 40:=
front93 [] (by decide +kernel)
theorem gT236ahl:Back rootT236 tT236ahl 135 2 27:=
back93 [5,8,11,14,16,18,20,21,23,24,26] (by decide +kernel)
def tT236ahh:Shape:= ⟨2865873228782361600,167171519117746944000,259719161634411955200⟩
theorem fT236ahh:Front rootT236 vT236 tT236ahh 90 41 53:=
front93 [47] (by decide +kernel)
theorem gT236ahh:Back rootT236 tT236ahh 154 2 14:=
back93 [5,8,11] (by decide +kernel)
def tT236blllll:Shape:= ⟨11460900703220025600,83146878016107168000,119312507283143894400⟩
theorem fT236blllll:Front rootT236 vT236 tT236blllll 155 2 3:=
front93 [] (by decide +kernel)
theorem gT236blllll:Back rootT236 tT236blllll 65 2 49:=
back93 [4,7,10,13,16,19,22,25,28,31,34,37,40,43,44,45,46,47,48] (by decide +kernel)
def tT236bllllh:Shape:= ⟨12177185803092841412,84561608465835833224,121053607074200398306⟩
theorem fT236bllllh:Front rootT236 vT236 tT236bllllh 155 4 5:=
front93 [] (by decide +kernel)
theorem gT236bllllh:Back rootT236 tT236bllllh 65 2 51:=
back93 [5,8,11,14,17,20,26,30,33,36,39,41,42,44,45,47,48,50] (by decide +kernel)
def tT236blllh:Shape:= ⟨11460900703220025600,83146878016107168000,119312507283143894400⟩
theorem fT236blllh:Front rootT236 vT236 tT236blllh 155 6 8:=
front93 [] (by decide +kernel)
theorem gT236blllh:Back rootT236 tT236blllh 65 2 49:=
back93 [4,7,10,13,16,19,22,25,28,31,34,37,40,43,44,45,46,47,48] (by decide +kernel)
def tT236bllh:Shape:= ⟨10744616949412290560,81730137810186874880,117571439295914086400⟩
theorem fT236bllh:Front rootT236 vT236 tT236bllh 155 9 14:=
front93 [] (by decide +kernel)
theorem gT236bllh:Back rootT236 tT236bllh 65 2 46:=
back93 [4,7,10,13,16,19,22,24,27,30,32,33,35,38,41,44] (by decide +kernel)
def tT236blh:Shape:= ⟨9312054722513675816,78888772970209902277,114089428090313046647⟩
theorem fT236blh:Front rootT236 vT236 tT236blh 155 15 27:=
front93 [] (by decide +kernel)
theorem gT236blh:Back rootT236 tT236blh 65 2 40:=
back93 [4,6,8,9,11,14,16,19,21,23,24,26,29,31,34,35,36,38] (by decide +kernel)
def tT236bhl:Shape:= ⟨6446967820480750934,73149976245730542934,110967717937089945600⟩
theorem fT236bhl:Front rootT236 vT236 tT236bhl 155 28 40:=
front93 [] (by decide +kernel)
theorem gT236bhl:Back rootT236 tT236bhl 65 2 27:=
back93 [5,8,11,14,16,18,20,21,23,24,26] (by decide +kernel)
def tT236bhhl:Shape:= ⟨2865873228782361600,71179180554964377600,110967717937089945600⟩
theorem fT236bhhl:Front rootT236 vT236 tT236bhhl 155 41 47:=
front93 [] (by decide +kernel)
theorem gT236bhhl:Back rootT236 tT236bhhl 65 2 14:=
back93 [5,8,11] (by decide +kernel)
def tT236bhhhl:Shape:= ⟨1433969331251712000,71179180554964377600,110967717937089945600⟩
theorem fT236bhhhl:Front rootT236 vT236 tT236bhhhl 155 48 50:=
front93 [] (by decide +kernel)
theorem gT236bhhhl:Back rootT236 tT236bhhhl 65 2 7:=
back93 [4,5,6] (by decide +kernel)
def tT236bhhhhlla:Shape:= ⟨979771007352268800,71179180554964377600,110967717937089945600⟩
theorem fT236bhhhhlla:Front rootT236 vT236 tT236bhhhhlla 123 51 51:=
front93 [] (by decide +kernel)
theorem gT236bhhhhlla:Back rootT236 tT236bhhhhlla 65 2 4:=
back93 [] (by decide +kernel)
def tT236bhhhhllb:Shape:= ⟨979771007352268800,35586515694606796800,55812688251566054400⟩
theorem fT236bhhhhllb:Front rootT236 vT236 tT236bhhhhllb 155 51 51:=
front93 [] (by decide +kernel)
theorem gT236bhhhhllb:Back rootT236 tT236bhhhhllb 32 2 4:=
back93 [] (by decide +kernel)
def tT236bhhhhlh:Shape:= ⟨979771007352268800,71179180554964377600,110967717937089945600⟩
theorem fT236bhhhhlh:Front rootT236 vT236 tT236bhhhhlh 155 52 52:=
front93 [] (by decide +kernel)
theorem gT236bhhhhlh:Back rootT236 tT236bhhhhlh 65 2 3:=
back93 [] (by decide +kernel)
def tT236bhhhhh:Shape:= ⟨979771007352268800,71179180554964377600,110967717937089945600⟩
theorem fT236bhhhhh:Front rootT236 vT236 tT236bhhhhh 155 53 53:=
front93 [] (by decide +kernel)
theorem gT236bhhhhh:Back rootT236 tT236bhhhhh 65 2 2:=
back93 [] (by decide +kernel)
theorem checkT236 (ha:Ray a):PairCheck rootT236 vT236 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT236 156 55 z ≤ dot vT236 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 156 at hb
  change x.j + y.j ≤ 55 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT236a :x.j ≤ 27
    · by_cases hT236al :x.j ≤ 14
      · exact pair fT236all gT236all hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT236alh gT236alh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT236ah :x.j ≤ 40
      · exact pair fT236ahl gT236ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT236ahh gT236ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT236b :x.j ≤ 27
    · by_cases hT236bl :x.j ≤ 14
      · by_cases hT236bll :x.j ≤ 8
        · by_cases hT236blll :x.j ≤ 5
          · by_cases hT236bllll :x.j ≤ 3
            · exact pair fT236blllll gT236blllll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
            · exact pair fT236bllllh gT236bllllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
          · exact pair fT236blllh gT236blllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · exact pair fT236bllh gT236bllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT236blh gT236blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT236bh :x.j ≤ 40
      · exact pair fT236bhl gT236bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · by_cases hT236bhh :x.j ≤ 47
        · exact pair fT236bhhl gT236bhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · by_cases hT236bhhh :x.j ≤ 50
          · exact pair fT236bhhhl gT236bhhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
          · by_cases hT236bhhhh :x.j ≤ 52
            · by_cases hT236bhhhhl :x.j ≤ 51
              · by_cases hT236bhhhhll :x.b ≤ 123
                · exact pair fT236bhhhhlla gT236bhhhhlla hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
                · exact pair fT236bhhhhllb gT236bhhhhllb hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
              · exact pair fT236bhhhhlh gT236bhhhhlh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
            · exact pair fT236bhhhhh gT236bhhhhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT236:Packing rootT236 vT236:=
  ⟨checkT236 (Or.inl rfl),checkT236 (Or.inr (Or.inl rfl)),checkT236 (Or.inr (Or.inr rfl))⟩
def Yjc:Pass86.Tag:=⟨rootT236,vT236,by decide,by decide,packT236⟩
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
def vT237:Shape:= ⟨803131929706738176000,4239921169266529075200,48707976704126976000⟩
def rootT237:Shape:= ⟨141,61,19⟩
def tT237al:Shape:= ⟨12893472024686557867,130747850990850013867,190126497279313092267⟩
theorem fT237al:Front rootT237 vT237 tT237al 90 2 30:=
front93 [9,16] (by decide +kernel)
theorem gT237al:Back rootT237 tT237al 112 2 54:=
back93 [5,8,10,12,14,15,17,19,22,25,28,32,35,38,41,43,45,47,48,50,51,53] (by decide +kernel)
def tT237ahl:Shape:= ⟨7163232505033175040,146678772682995609600,227963235451837593600⟩
theorem fT237ahl:Front rootT237 vT237 tT237ahl 90 31 45:=
front93 [38] (by decide +kernel)
theorem gT237ahl:Back rootT237 tT237ahl 135 2 30:=
back93 [5,7,9,11,13,16,20,23,25,27,29] (by decide +kernel)
def tT237ahh:Shape:= ⟨3582031125505044480,152071600692140697600,236320058131462425600⟩
theorem fT237ahh:Front rootT237 vT237 tT237ahh 90 46 59:=
front93 [52,56] (by decide +kernel)
theorem gT237ahh:Back rootT237 tT237ahh 140 2 15:=
back93 [5,8,10,12,14] (by decide +kernel)
def tT237bll:Shape:= ⟨12893472024686557867,78665341832096494934,111802695877152486400⟩
theorem fT237bll:Front rootT237 vT237 tT237bll 140 2 16:=
front93 [9] (by decide +kernel)
theorem gT237bll:Back rootT237 tT237bll 50 2 56:=
back93 [5,8,12,15,22,29,36,43,50,53] (by decide +kernel)
def tT237blh:Shape:= ⟨10028334830112153600,66032096212001762743,94341547687345316572⟩
theorem fT237blh:Front rootT237 vT237 tT237blh 140 17 30:=
front93 [] (by decide +kernel)
theorem gT237blh:Back rootT237 tT237blh 50 2 44:=
back93 [4,7,10,12,15,18,23,26,29,32,34,37,38,39,41,42] (by decide +kernel)
def tT237bhl:Shape:= ⟨7163232505033175040,60335144196941291520,87378045565296921600⟩
theorem fT237bhl:Front rootT237 vT237 tT237bhl 140 31 45:=
front93 [] (by decide +kernel)
theorem gT237bhl:Back rootT237 tT237bhl 50 2 30:=
back93 [5,7,9,11,13,16,20,23,25,26,27,29] (by decide +kernel)
def tT237bhh:Shape:= ⟨3582031125505044480,55000696527529113600,85897249898215449600⟩
theorem fT237bhh:Front rootT237 vT237 tT237bhh 140 46 59:=
front93 [52,56] (by decide +kernel)
theorem gT237bhh:Back rootT237 tT237bhh 50 2 15:=
back93 [5,8,10,11,12,14] (by decide +kernel)
theorem checkT237 (ha:Ray a):PairCheck rootT237 vT237 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT237 141 61 z ≤ dot vT237 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 141 at hb
  change x.j + y.j ≤ 61 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT237a :x.j ≤ 30
    · exact pair fT237al gT237al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT237ah :x.j ≤ 45
      · exact pair fT237ahl gT237ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT237ahh gT237ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT237b :x.j ≤ 30
    · by_cases hT237bl :x.j ≤ 16
      · exact pair fT237bll gT237bll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT237blh gT237blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT237bh :x.j ≤ 45
      · exact pair fT237bhl gT237bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT237bhh gT237bhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT237:Packing rootT237 vT237:=
  ⟨checkT237 (Or.inl rfl),checkT237 (Or.inr (Or.inl rfl)),checkT237 (Or.inr (Or.inr rfl))⟩
def Yjd:Pass86.Tag:=⟨rootT237,vT237,by decide,by decide,packT237⟩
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
def vT238:Shape:= ⟨645546951002450534400,4085431992155472076800,53153939490868224000⟩
def rootT238:Shape:= ⟨154,55,17⟩
def tT238all:Shape:= ⟨9312054722513675816,107439257543937803816,161108654014838937600⟩
theorem fT238all:Front rootT238 vT238 tT238all 90 2 14:=
front93 [] (by decide +kernel)
theorem gT238all:Back rootT238 tT238all 95 2 39:=
back93 [4,5,6,8,9,11,14,16,20,23,25,28,30,32,33,35,37,38] (by decide +kernel)
def tT238alh:Shape:= ⟨9312054722513675816,125521231107298808124,192864580197413299200⟩
theorem fT238alh:Front rootT238 vT238 tT238alh 90 15 27:=
front93 [] (by decide +kernel)
theorem gT238alh:Back rootT238 tT238alh 114 2 40:=
back93 [4,5,6,8,9,11,14,16,19,21,23,24,26,29,31,32,33,34,35,36,38] (by decide +kernel)
def tT238ahl:Shape:= ⟨6446967820480750934,145600207081166592000,226291870915912627200⟩
theorem fT238ahl:Front rootT238 vT238 tT238ahl 90 28 40:=
front93 [] (by decide +kernel)
theorem gT238ahl:Back rootT238 tT238ahl 134 2 27:=
back93 [5,8,11,14,16,18,20,21,23,24,26] (by decide +kernel)
def tT238ahh:Shape:= ⟨2865873228782361600,166092953515917926400,258047797098486988800⟩
theorem fT238ahh:Front rootT238 vT238 tT238ahh 90 41 53:=
front93 [47] (by decide +kernel)
theorem gT238ahh:Back rootT238 tT238ahh 153 2 14:=
back93 [5,8,11] (by decide +kernel)
def tT238bllll:Shape:= ⟨11460900703220025600,81242245837349779200,116447325757431772800⟩
theorem fT238bllll:Front rootT238 vT238 tT238bllll 153 2 5:=
front93 [] (by decide +kernel)
theorem gT238bllll:Back rootT238 tT238bllll 63 2 50:=
back93 [5,8,11,14,17,20,23,26,29,32,35,38,41,44,47] (by decide +kernel)
def tT238blllh:Shape:= ⟨11460900703220025600,81242245837349779200,116447325757431772800⟩
theorem fT238blllh:Front rootT238 vT238 tT238blllh 153 6 8:=
front93 [] (by decide +kernel)
theorem gT238blllh:Back rootT238 tT238blllh 63 2 49:=
back93 [4,7,10,13,16,19,22,25,28,31,34,37,40,43,44,45,46,47,48] (by decide +kernel)
def tT238bllh:Shape:= ⟨10744616949412290560,79825871520909824000,114706257720584069120⟩
theorem fT238bllh:Front rootT238 vT238 tT238bllh 153 9 14:=
front93 [] (by decide +kernel)
theorem gT238bllh:Back rootT238 tT238bllh 63 2 46:=
back93 [4,7,10,13,16,19,22,24,27,30,35,38,41,44] (by decide +kernel)
def tT238blh:Shape:= ⟨9312054722513675816,76985407331961375508,111224246392846670770⟩
theorem fT238blh:Front rootT238 vT238 tT238blh 153 15 27:=
front93 [] (by decide +kernel)
theorem gT238blh:Back rootT238 tT238blh 63 2 40:=
back93 [4,6,8,9,11,14,16,19,21,23,24,26,29,31,34,35,36,38] (by decide +kernel)
def tT238bhl:Shape:= ⟨6446967820480750934,71249612777577096534,107624988865240012800⟩
theorem fT238bhl:Front rootT238 vT238 tT238bhl 153 28 40:=
front93 [] (by decide +kernel)
theorem gT238bhl:Back rootT238 tT238bhl 63 2 27:=
back93 [5,8,11,14,16,18,20,21,23,24,26] (by decide +kernel)
def tT238bhhl:Shape:= ⟨2865873228782361600,69022049351306342400,107624988865240012800⟩
theorem fT238bhhl:Front rootT238 vT238 tT238bhhl 153 41 47:=
front93 [] (by decide +kernel)
theorem gT238bhhl:Back rootT238 tT238bhhl 63 2 14:=
back93 [5,8,11] (by decide +kernel)
def tT238bhhhl:Shape:= ⟨1433969331251712000,69022049351306342400,107624988865240012800⟩
theorem fT238bhhhl:Front rootT238 vT238 tT238bhhhl 153 48 50:=
front93 [] (by decide +kernel)
theorem gT238bhhhl:Back rootT238 tT238bhhhl 63 2 7:=
back93 [4,5,6] (by decide +kernel)
def tT238bhhhhlla:Shape:= ⟨979771007352268800,69022049351306342400,107624988865240012800⟩
theorem fT238bhhhhlla:Front rootT238 vT238 tT238bhhhhlla 122 51 51:=
front93 [] (by decide +kernel)
theorem gT238bhhhhlla:Back rootT238 tT238bhhhhlla 63 2 4:=
back93 [] (by decide +kernel)
def tT238bhhhhllb:Shape:= ⟨979771007352268800,34507950092777779200,54141323715641088000⟩
theorem fT238bhhhhllb:Front rootT238 vT238 tT238bhhhhllb 153 51 51:=
front93 [] (by decide +kernel)
theorem gT238bhhhhllb:Back rootT238 tT238bhhhhllb 31 2 4:=
back93 [] (by decide +kernel)
def tT238bhhhhlh:Shape:= ⟨979771007352268800,69022049351306342400,107624988865240012800⟩
theorem fT238bhhhhlh:Front rootT238 vT238 tT238bhhhhlh 153 52 52:=
front93 [] (by decide +kernel)
theorem gT238bhhhhlh:Back rootT238 tT238bhhhhlh 63 2 3:=
back93 [] (by decide +kernel)
def tT238bhhhhh:Shape:= ⟨979771007352268800,69022049351306342400,107624988865240012800⟩
theorem fT238bhhhhh:Front rootT238 vT238 tT238bhhhhh 153 53 53:=
front93 [] (by decide +kernel)
theorem gT238bhhhhh:Back rootT238 tT238bhhhhh 63 2 2:=
back93 [] (by decide +kernel)
theorem checkT238 (ha:Ray a):PairCheck rootT238 vT238 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT238 154 55 z ≤ dot vT238 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 154 at hb
  change x.j + y.j ≤ 55 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT238a :x.j ≤ 27
    · by_cases hT238al :x.j ≤ 14
      · exact pair fT238all gT238all hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT238alh gT238alh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT238ah :x.j ≤ 40
      · exact pair fT238ahl gT238ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT238ahh gT238ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT238b :x.j ≤ 27
    · by_cases hT238bl :x.j ≤ 14
      · by_cases hT238bll :x.j ≤ 8
        · by_cases hT238blll :x.j ≤ 5
          · exact pair fT238bllll gT238bllll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
          · exact pair fT238blllh gT238blllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · exact pair fT238bllh gT238bllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT238blh gT238blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT238bh :x.j ≤ 40
      · exact pair fT238bhl gT238bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · by_cases hT238bhh :x.j ≤ 47
        · exact pair fT238bhhl gT238bhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · by_cases hT238bhhh :x.j ≤ 50
          · exact pair fT238bhhhl gT238bhhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
          · by_cases hT238bhhhh :x.j ≤ 52
            · by_cases hT238bhhhhl :x.j ≤ 51
              · by_cases hT238bhhhhll :x.b ≤ 122
                · exact pair fT238bhhhhlla gT238bhhhhlla hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
                · exact pair fT238bhhhhllb gT238bhhhhllb hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
              · exact pair fT238bhhhhlh gT238bhhhhlh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
            · exact pair fT238bhhhhh gT238bhhhhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT238:Packing rootT238 vT238:=
  ⟨checkT238 (Or.inl rfl),checkT238 (Or.inr (Or.inl rfl)),checkT238 (Or.inr (Or.inr rfl))⟩
def Yje:Pass86.Tag:=⟨rootT238,vT238,by decide,by decide,packT238⟩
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
def vT239:Shape:= ⟨596723600080359014400,3457323318208053196800,69035928032848435200⟩
def rootT239:Shape:= ⟨135,53,16⟩
def tT239al:Shape:= ⟨11460900703220025600,119334889412497555200,174479570302238668800⟩
theorem fT239al:Front rootT239 vT239 tT239al 90 2 26:=
front93 [8,14] (by decide +kernel)
theorem gT239al:Back rootT239 tT239al 103 2 50:=
back93 [5,8,11,14,17,20,23,26,29,32,35,38,41,44,47] (by decide +kernel)
def tT239ah:Shape:= ⟨5730710763630451200,145600207081166592000,226291870915912627200⟩
theorem fT239ah:Front rootT239 vT239 tT239ah 90 27 51:=
front93 [33,39,45] (by decide +kernel)
theorem gT239ah:Back rootT239 tT239ah 134 2 26:=
back93 [5,8,11,14,17,20,23] (by decide +kernel)
def tT239bl:Shape:= ⟨11460900703220025600,70125259891088832000,99723819503891059200⟩
theorem fT239bl:Front rootT239 vT239 tT239bl 134 2 26:=
front93 [8,14] (by decide +kernel)
theorem gT239bl:Back rootT239 tT239bl 44 2 51:=
back93 [5,8,14,20,26,33,39,42,45,47,48] (by decide +kernel)
def tT239bh:Shape:= ⟨5730710763630451200,51752365591543603200,75869062682665651200⟩
theorem fT239bh:Front rootT239 vT239 tT239bh 134 27 51:=
front93 [39,45] (by decide +kernel)
theorem gT239bh:Back rootT239 tT239bh 44 2 26:=
back93 [5,8,11,14,17,20,23] (by decide +kernel)
theorem checkT239 (ha:Ray a):PairCheck rootT239 vT239 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT239 135 53 z ≤ dot vT239 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 135 at hb
  change x.j + y.j ≤ 53 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT239a :x.j ≤ 26
    · exact pair fT239al gT239al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT239ah gT239ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT239b :x.j ≤ 26
    · exact pair fT239bl gT239bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT239bh gT239bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT239:Packing rootT239 vT239:=
  ⟨checkT239 (Or.inl rfl),checkT239 (Or.inr (Or.inl rfl)),checkT239 (Or.inr (Or.inr rfl))⟩
def Yjf:Pass86.Tag:=⟨rootT239,vT239,by decide,by decide,packT239⟩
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
def vT240:Shape:= ⟨830952182550707712000,3723995027057025484800,61922384617518028800⟩
def rootT240:Shape:= ⟨120,62,19⟩
def tT240al:Shape:= ⟨12893472024686557867,122174262015339229867,177233180785742762667⟩
theorem fT240al:Front rootT240 vT240 tT240al 90 2 31:=
front93 [9,16,24] (by decide +kernel)
theorem gT240al:Back rootT240 tT240al 103 2 54:=
back93 [5,8,10,12,14,15,19,22,25,28,32,35,38,41,43,45,47,48,50,51,53] (by decide +kernel)
def tT240ah:Shape:= ⟨7163232505033175040,129421723053731328000,201221402877038131200⟩
theorem fT240ah:Front rootT240 vT240 tT240ah 90 32 60:=
front93 [39,46,53,55,57] (by decide +kernel)
theorem gT240ah:Back rootT240 tT240ah 119 2 30:=
back93 [5,7,9,11,13,16,20,23,25,27,29] (by decide +kernel)
def tT240bl:Shape:= ⟨13609759190887348548,82934561290373691285,117842082164618706190⟩
theorem fT240bl:Front rootT240 vT240 tT240bl 119 2 31:=
front93 [5,9,16] (by decide +kernel)
theorem gT240bl:Back rootT240 tT240bl 29 2 60:=
back93 [5,9,16,31,39,46,53,55,56,57] (by decide +kernel)
def tT240bh:Shape:= ⟨7163232505033175040,44480040096376135680,63485612649506165760⟩
theorem fT240bh:Front rootT240 vT240 tT240bh 119 32 60:=
front93 [46,53,55,57] (by decide +kernel)
theorem gT240bh:Back rootT240 tT240bh 29 2 30:=
back93 [5,7,9,13,16,20,23,25,27,29] (by decide +kernel)
theorem checkT240 (ha:Ray a):PairCheck rootT240 vT240 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT240 120 62 z ≤ dot vT240 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 120 at hb
  change x.j + y.j ≤ 62 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT240a :x.j ≤ 31
    · exact pair fT240al gT240al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT240ah gT240ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT240b :x.j ≤ 31
    · exact pair fT240bl gT240bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT240bh gT240bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT240:Packing rootT240 vT240:=
  ⟨checkT240 (Or.inl rfl),checkT240 (Or.inr (Or.inl rfl)),checkT240 (Or.inr (Or.inr rfl))⟩
def Yjg:Pass86.Tag:=⟨rootT240,vT240,by decide,by decide,packT240⟩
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
def vT241:Shape:= ⟨549777436566799564800,3685953317843340288000,101861985180996403200⟩
def rootT241:Shape:= ⟨152,51,15⟩
def tT241al:Shape:= ⟨10744616949412290560,124576129318920519680,186179122053713433600⟩
theorem fT241al:Front rootT241 vT241 tT241al 90 2 25:=
front93 [7,13] (by decide +kernel)
theorem gT241al:Back rootT241 tT241al 110 2 49:=
back93 [4,5,6,7,10,13,16,19,22,25,28,31,34,37,38,39,40,41,42,43,44,45,46,48] (by decide +kernel)
def tT241ah:Shape:= ⟨5730710763630451200,158542994303114803200,246348245347012224000⟩
theorem fT241ah:Front rootT241 vT241 tT241ah 90 26 49:=
front93 [37,43] (by decide +kernel)
theorem gT241ah:Back rootT241 tT241ah 146 2 25:=
back93 [4,5,6,7,10,13,16,19,22,23,24] (by decide +kernel)
def tT241b:Shape:= ⟨10744616949412290560,77921605231632773120,111841076145254051840⟩
theorem fT241b:Front rootT241 vT241 tT241b 151 2 49:=
front93 [7,13,25,31,37,40,43,44,45,46] (by decide +kernel)
theorem gT241b:Back rootT241 tT241b 61 2 49:=
back93 [4,7,10,13,16,19,22,25,28,31,34,37,40,41,42,43,44,45,46,48] (by decide +kernel)
theorem checkT241 (ha:Ray a):PairCheck rootT241 vT241 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT241 152 51 z ≤ dot vT241 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 152 at hb
  change x.j + y.j ≤ 51 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT241a :x.j ≤ 25
    · exact pair fT241al gT241al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT241ah gT241ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fT241b gT241b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT241:Packing rootT241 vT241:=
  ⟨checkT241 (Or.inl rfl),checkT241 (Or.inr (Or.inl rfl)),checkT241 (Or.inr (Or.inr rfl))⟩
def Yjh:Pass86.Tag:=⟨rootT241,vT241,by decide,by decide,packT241⟩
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
def vT242:Shape:= ⟨549777436566799564800,3663196531035542784000,101367988987297996800⟩
def rootT242:Shape:= ⟨151,51,15⟩
def tT242al:Shape:= ⟨10744616949412290560,124576129318920519680,186179122053713433600⟩
theorem fT242al:Front rootT242 vT242 tT242al 90 2 25:=
front93 [7,13] (by decide +kernel)
theorem gT242al:Back rootT242 tT242al 110 2 49:=
back93 [4,5,6,7,10,13,16,19,22,25,28,31,34,37,38,39,40,41,42,43,44,45,46,48] (by decide +kernel)
def tT242ah:Shape:= ⟨5730710763630451200,158542994303114803200,246348245347012224000⟩
theorem fT242ah:Front rootT242 vT242 tT242ah 90 26 49:=
front93 [37,43] (by decide +kernel)
theorem gT242ah:Back rootT242 tT242ah 146 2 25:=
back93 [4,5,6,7,10,13,16,19,22,23,24] (by decide +kernel)
def tT242b:Shape:= ⟨10744616949412290560,76969472086994247680,110408485357589043200⟩
theorem fT242b:Front rootT242 vT242 tT242b 150 2 49:=
front93 [7,13,25,31,37,40,43,44,45,46] (by decide +kernel)
theorem gT242b:Back rootT242 tT242b 60 2 49:=
back93 [4,7,10,13,16,19,22,25,28,31,34,37,40,41,42,43,44,45,46,48] (by decide +kernel)
theorem checkT242 (ha:Ray a):PairCheck rootT242 vT242 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT242 151 51 z ≤ dot vT242 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 151 at hb
  change x.j + y.j ≤ 51 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT242a :x.j ≤ 25
    · exact pair fT242al gT242al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT242ah gT242ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fT242b gT242b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT242:Packing rootT242 vT242:=
  ⟨checkT242 (Or.inl rfl),checkT242 (Or.inr (Or.inl rfl)),checkT242 (Or.inr (Or.inr rfl))⟩
def Yji:Pass86.Tag:=⟨rootT242,vT242,by decide,by decide,packT242⟩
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
def vT360:Shape:= ⟨722190554768511590400,3189762227213450035200,39816051130644480000⟩
def rootT360:Shape:= ⟨110,58,18⟩
def tT360al:Shape:= ⟨12177185803092841412,113135933802083490636,164031329303174779483⟩
theorem fT360al:Front rootT360 vT360 tT360al 90 2 29:=
front93 [8,15,22] (by decide +kernel)
theorem gT360al:Back rootT360 tT360al 95 2 53:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,44,47,50] (by decide +kernel)
def tT360ah:Shape:= ⟨6446967820480750934,118636067035441152000,184507757517788467200⟩
theorem fT360ah:Front rootT360 vT360 tT360ah 90 30 56:=
front93 [33,36,43,50,53] (by decide +kernel)
theorem gT360ah:Back rootT360 tT360ah 109 2 28:=
back93 [5,8,10,12,14,15,17,19,22,25,26,27] (by decide +kernel)
def tT360bll:Shape:= ⟨10744616949412290560,65854178338431262720,93684315578318653440⟩
theorem fT360bll:Front rootT360 vT360 tT360bll 109 2 15:=
front93 [] (by decide +kernel)
theorem gT360bll:Back rootT360 tT360bll 19 2 46:=
back93 [7,13,24,35,41,44] (by decide +kernel)
def tT360blh:Shape:= ⟨10028334830112153600,61582204858213346743,87644755305081940115⟩
theorem fT360blh:Front rootT360 vT360 tT360blh 109 16 29:=
front93 [] (by decide +kernel)
theorem gT360blh:Back rootT360 tT360blh 19 2 42:=
back93 [7,12,22,32,37,40,41] (by decide +kernel)
def tT360bh:Shape:= ⟨6446967820480750934,40198552722181188267,57445451334516838400⟩
theorem fT360bh:Front rootT360 vT360 tT360bh 109 30 56:=
front93 [43,50,53] (by decide +kernel)
theorem gT360bh:Back rootT360 tT360bh 19 2 28:=
back93 [5,8,15,19,22,25,26,27] (by decide +kernel)
theorem checkT360 (ha:Ray a):PairCheck rootT360 vT360 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT360 110 58 z ≤ dot vT360 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 110 at hb
  change x.j + y.j ≤ 58 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT360a :x.j ≤ 29
    · exact pair fT360al gT360al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT360ah gT360ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT360b :x.j ≤ 29
    · by_cases hT360bl :x.j ≤ 15
      · exact pair fT360bll gT360bll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT360blh gT360blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT360bh gT360bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT360:Packing rootT360 vT360:=
  ⟨checkT360 (Or.inl rfl),checkT360 (Or.inr (Or.inl rfl)),checkT360 (Or.inr (Or.inr rfl))⟩
def Ynw:Pass86.Tag:=⟨rootT360,vT360,by decide,by decide,packT360⟩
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
def vT361:Shape:= ⟨722190554768511590400,2875777859881339084800,36259280901251481600⟩
def rootT361:Shape:= ⟨98,58,18⟩
def tT361al:Shape:= ⟨12177185803092841412,107421068734833959153,155435784857379903248⟩
theorem fT361al:Front rootT361 vT361 tT361al 90 2 29:=
front93 [5,8,12,15,19,22] (by decide +kernel)
theorem gT361al:Back rootT361 tT361al 89 2 53:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,44,47,50] (by decide +kernel)
def tT361ah:Shape:= ⟨6446967820480750934,105693279813492940800,164451383086688870400⟩
theorem fT361ah:Front rootT361 vT361 tT361ah 90 30 56:=
front93 [31,33,36,40,43,47,50,53] (by decide +kernel)
theorem gT361ah:Back rootT361 tT361ah 97 2 28:=
back93 [5,8,10,12,14,15,17,19,22,23,24,25,26,27] (by decide +kernel)
def tT361b:Shape:= ⟨5014464603497472000,31621307132825746286,45364227141909262629⟩
theorem fT361b:Front rootT361 vT361 tT361b 97 2 56:=
front93 [29,43,50,53] (by decide +kernel)
theorem gT361b:Back rootT361 tT361b 7 2 21:=
back93 [4,6,11,16,19,20] (by decide +kernel)
theorem checkT361 (ha:Ray a):PairCheck rootT361 vT361 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT361 98 58 z ≤ dot vT361 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 98 at hb
  change x.j + y.j ≤ 58 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT361a :x.j ≤ 29
    · exact pair fT361al gT361al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT361ah gT361ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fT361b gT361b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT361:Packing rootT361 vT361:=
  ⟨checkT361 (Or.inl rfl),checkT361 (Or.inr (Or.inl rfl)),checkT361 (Or.inr (Or.inr rfl))⟩
def Ynx:Pass86.Tag:=⟨rootT361,vT361,by decide,by decide,packT361⟩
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
def vT362:Shape:= ⟨722190554768511590400,2823447131992653926400,35666485863019315200⟩
def rootT362:Shape:= ⟨96,58,18⟩
def tT362al:Shape:= ⟨12177185803092841412,106468591223625703906,154003194116414090542⟩
theorem fT362al:Front rootT362 vT362 tT362al 90 2 29:=
front93 [5,8,12,15,19,22,26] (by decide +kernel)
theorem gT362al:Back rootT362 tT362al 88 2 53:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,44,47,50] (by decide +kernel)
def tT362ah:Shape:= ⟨6446967820480750934,103536148609834905600,161108654014838937600⟩
theorem fT362ah:Front rootT362 vT362 tT362ah 90 30 56:=
front93 [31,33,36,38,40,43,47,50,53] (by decide +kernel)
theorem gT362ah:Back rootT362 tT362ah 95 2 28:=
back93 [5,8,10,12,14,15,17,19,20,21,22,23,24,25,26,27] (by decide +kernel)
def tT362b:Shape:= ⟨3582031125505044480,23006005967562178560,33280598782291230720⟩
theorem fT362b:Front rootT362 vT362 tT362b 95 2 56:=
front93 [29,43,50] (by decide +kernel)
theorem gT362b:Back rootT362 tT362b 5 2 15:=
back93 [5,8,10,12,14] (by decide +kernel)
theorem checkT362 (ha:Ray a):PairCheck rootT362 vT362 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT362 96 58 z ≤ dot vT362 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 96 at hb
  change x.j + y.j ≤ 58 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT362a :x.j ≤ 29
    · exact pair fT362al gT362al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT362ah gT362ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fT362b gT362b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT362:Packing rootT362 vT362:=
  ⟨checkT362 (Or.inl rfl),checkT362 (Or.inr (Or.inl rfl)),checkT362 (Or.inr (Or.inr rfl))⟩
def Yny:Pass86.Tag:=⟨rootT362,vT362,by decide,by decide,packT362⟩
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
def vT363:Shape:= ⟨748578217221759283200,3061961133931766476800,55599234915002112000⟩
def rootT363:Shape:= ⟨103,59,18⟩
def tT363al:Shape:= ⟨12177185803092841412,110278501268458724895,159733557080277341365⟩
theorem fT363al:Front rootT363 vT363 tT363al 90 2 29:=
front93 [8,12,15,22] (by decide +kernel)
theorem gT363al:Back rootT363 tT363al 92 2 53:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,44,47,50] (by decide +kernel)
def tT363ah:Shape:= ⟨6446967820480750934,111086107822638028800,172808205766313702400⟩
theorem fT363ah:Front rootT363 vT363 tT363ah 90 30 57:=
front93 [33,36,40,43,47,50] (by decide +kernel)
theorem gT363ah:Back rootT363 tT363ah 102 2 29:=
back93 [5,8,10,12,14,15,17,19,22,23,24,26] (by decide +kernel)
def tT363b:Shape:= ⟨8595777129542272000,53034690187536128000,75565409367951283200⟩
theorem fT363b:Front rootT363 vT363 tT363b 102 2 57:=
front93 [29,43,50,52,54] (by decide +kernel)
theorem gT363b:Back rootT363 tT363b 12 2 36:=
back93 [6,10,19,24,28,32,34,35] (by decide +kernel)
theorem checkT363 (ha:Ray a):PairCheck rootT363 vT363 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT363 103 59 z ≤ dot vT363 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 103 at hb
  change x.j + y.j ≤ 59 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT363a :x.j ≤ 29
    · exact pair fT363al gT363al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT363ah gT363ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fT363b gT363b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT363:Packing rootT363 vT363:=
  ⟨checkT363 (Or.inl rfl),checkT363 (Or.inr (Or.inl rfl)),checkT363 (Or.inr (Or.inr rfl))⟩
def Ynz:Pass86.Tag:=⟨rootT363,vT363,by decide,by decide,packT363⟩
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
def vT364:Shape:= ⟨722190554768511590400,3058935407491737139200,38334063535064064000⟩
def rootT364:Shape:= ⟨105,58,18⟩
def tT364al:Shape:= ⟨12177185803092841412,111230978779666980142,161166147821243154071⟩
theorem fT364al:Front rootT364 vT364 tT364al 90 2 29:=
front93 [8,15,22] (by decide +kernel)
theorem gT364al:Back rootT364 tT364al 93 2 53:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,44,47,50] (by decide +kernel)
def tT364ah:Shape:= ⟨6446967820480750934,113243239026296064000,176150934838163635200⟩
theorem fT364ah:Front rootT364 vT364 tT364ah 90 30 56:=
front93 [33,36,40,43,50,53] (by decide +kernel)
theorem gT364ah:Back rootT364 tT364ah 104 2 28:=
back93 [5,8,10,12,14,15,17,19,22,23,24,25,26,27] (by decide +kernel)
def tT364bl:Shape:= ⟨10028334830112153600,61582204858213346743,87644755305081940115⟩
theorem fT364bl:Front rootT364 vT364 tT364bl 104 2 29:=
front93 [15] (by decide +kernel)
theorem gT364bl:Back rootT364 tT364bl 14 2 42:=
back93 [7,12,22,32,37,40,41] (by decide +kernel)
def tT364bh:Shape:= ⟨6446967820480750934,40198552722181188267,57445451334516838400⟩
theorem fT364bh:Front rootT364 vT364 tT364bh 104 30 56:=
front93 [43,50,53] (by decide +kernel)
theorem gT364bh:Back rootT364 tT364bh 14 2 28:=
back93 [5,8,15,19,22,25,26,27] (by decide +kernel)
theorem checkT364 (ha:Ray a):PairCheck rootT364 vT364 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT364 105 58 z ≤ dot vT364 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 105 at hb
  change x.j + y.j ≤ 58 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT364a :x.j ≤ 29
    · exact pair fT364al gT364al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT364ah gT364ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT364b :x.j ≤ 29
    · exact pair fT364bl gT364bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT364bh gT364bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT364:Packing rootT364 vT364:=
  ⟨checkT364 (Or.inl rfl),checkT364 (Or.inr (Or.inl rfl)),checkT364 (Or.inr (Or.inr rfl))⟩
def Yoa:Pass86.Tag:=⟨rootT364,vT364,by decide,by decide,packT364⟩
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
def vT365:Shape:= ⟨748578217221759283200,2928911329121002444800,53623250632965888000⟩
def rootT365:Shape:= ⟨98,59,18⟩
def tT365al:Shape:= ⟨12177185803092841412,107421068734833959153,155435784857379903248⟩
theorem fT365al:Front rootT365 vT365 tT365al 90 2 29:=
front93 [5,8,12,15,19,22] (by decide +kernel)
theorem gT365al:Back rootT365 tT365al 89 2 53:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,44,47,50] (by decide +kernel)
def tT365ah:Shape:= ⟨6446967820480750934,105693279813492940800,164451383086688870400⟩
theorem fT365ah:Front rootT365 vT365 tT365ah 90 30 57:=
front93 [31,33,36,40,43,47,50,52,54] (by decide +kernel)
theorem gT365ah:Back rootT365 tT365ah 97 2 29:=
back93 [5,8,10,12,14,15,17,19,22,23,24,26] (by decide +kernel)
def tT365b:Shape:= ⟨5014464603497472000,31621307132825746286,45364227141909262629⟩
theorem fT365b:Front rootT365 vT365 tT365b 97 2 57:=
front93 [29,43,50] (by decide +kernel)
theorem gT365b:Back rootT365 tT365b 7 2 21:=
back93 [4,6,11,16,19,20] (by decide +kernel)
theorem checkT365 (ha:Ray a):PairCheck rootT365 vT365 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT365 98 59 z ≤ dot vT365 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 98 at hb
  change x.j + y.j ≤ 59 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT365a :x.j ≤ 29
    · exact pair fT365al gT365al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT365ah gT365ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fT365b gT365b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT365:Packing rootT365 vT365:=
  ⟨checkT365 (Or.inl rfl),checkT365 (Or.inr (Or.inl rfl)),checkT365 (Or.inr (Or.inr rfl))⟩
def Yob:Pass86.Tag:=⟨rootT365,vT365,by decide,by decide,packT365⟩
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
def vT366:Shape:= ⟨670502023064976384000,3759908670054251827200,69826321745662924800⟩
def rootT366:Shape:= ⟨138,56,17⟩
def tT366al:Shape:= ⟨12177185803092841412,125518141447790808848,182836392981863500800⟩
theorem fT366al:Front rootT366 vT366 tT366al 90 2 28:=
front93 [8,15] (by decide +kernel)
theorem gT366al:Back rootT366 tT366al 108 2 52:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,43,44,45,46,47,48,49,50,51] (by decide +kernel)
def tT366ah:Shape:= ⟨6446967820480750934,148835903886653644800,231305964523687526400⟩
theorem fT366ah:Front rootT366 vT366 tT366ah 90 29 54:=
front93 [35,41,48] (by decide +kernel)
theorem gT366ah:Back rootT366 tT366ah 137 2 27:=
back93 [5,8,11,14,16,18,20,21,23,24,26] (by decide +kernel)
def tT366bl:Shape:= ⟨12177185803092841412,74395606915167292236,105763277025504623436⟩
theorem fT366bl:Front rootT366 vT366 tT366bl 137 2 28:=
front93 [8,15] (by decide +kernel)
theorem gT366bl:Back rootT366 tT366bl 47 2 54:=
back93 [5,8,12,15,22,28,35,41,45,48,50,51] (by decide +kernel)
def tT366bh:Shape:= ⟨6446967820480750934,56046705032349525334,81339653983039368534⟩
theorem fT366bh:Front rootT366 vT366 tT366bh 137 29 54:=
front93 [41,48,50,51] (by decide +kernel)
theorem gT366bh:Back rootT366 tT366bh 47 2 27:=
back93 [5,8,11,14,16,18,20,21,23,24,26] (by decide +kernel)
theorem checkT366 (ha:Ray a):PairCheck rootT366 vT366 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT366 138 56 z ≤ dot vT366 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 138 at hb
  change x.j + y.j ≤ 56 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT366a :x.j ≤ 28
    · exact pair fT366al gT366al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT366ah gT366ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT366b :x.j ≤ 28
    · exact pair fT366bl gT366bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT366bh gT366bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT366:Packing rootT366 vT366:=
  ⟨checkT366 (Or.inl rfl),checkT366 (Or.inr (Or.inl rfl)),checkT366 (Or.inr (Or.inr rfl))⟩
def Yoc:Pass86.Tag:=⟨rootT366,vT366,by decide,by decide,packT366⟩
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
def vT367:Shape:= ⟨748578217221759283200,2875691407196696832000,52832856920151398400⟩
def rootT367:Shape:= ⟨96,59,18⟩
def tT367al:Shape:= ⟨12177185803092841412,106468591223625703906,154003194116414090542⟩
theorem fT367al:Front rootT367 vT367 tT367al 90 2 29:=
front93 [5,8,12,15,19,22] (by decide +kernel)
theorem gT367al:Back rootT367 tT367al 88 2 53:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,44,47,50] (by decide +kernel)
def tT367ah:Shape:= ⟨6446967820480750934,103536148609834905600,161108654014838937600⟩
theorem fT367ah:Front rootT367 vT367 tT367ah 90 30 57:=
front93 [31,33,36,40,43,47,50,52,53,54] (by decide +kernel)
theorem gT367ah:Back rootT367 tT367ah 95 2 29:=
back93 [5,8,10,12,14,15,17,19,20,21,22,23,24,26] (by decide +kernel)
def tT367b:Shape:= ⟨3582031125505044480,23006005967562178560,33280598782291230720⟩
theorem fT367b:Front rootT367 vT367 tT367b 95 2 57:=
front93 [29,43,50] (by decide +kernel)
theorem gT367b:Back rootT367 tT367b 5 2 15:=
back93 [5,8,10,12,14] (by decide +kernel)
theorem checkT367 (ha:Ray a):PairCheck rootT367 vT367 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT367 96 59 z ≤ dot vT367 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 96 at hb
  change x.j + y.j ≤ 59 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT367a :x.j ≤ 29
    · exact pair fT367al gT367al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT367ah gT367ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fT367b gT367b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT367:Packing rootT367 vT367:=
  ⟨checkT367 (Or.inl rfl),checkT367 (Or.inr (Or.inl rfl)),checkT367 (Or.inr (Or.inr rfl))⟩
def Yod:Pass86.Tag:=⟨rootT367,vT367,by decide,by decide,packT367⟩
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
def vT368:Shape:= ⟨748578217221759283200,3274840821628988928000,58760809766260070400⟩
def rootT368:Shape:= ⟨111,59,18⟩
def tT368al:Shape:= ⟨12177185803092841412,114088411313291745883,165463920044140592189⟩
theorem fT368al:Front rootT368 vT368 tT368al 90 2 29:=
front93 [8,15,22] (by decide +kernel)
theorem gT368al:Back rootT368 tT368al 96 2 53:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,44,47,50] (by decide +kernel)
def tT368ah:Shape:= ⟨6446967820480750934,119714632637270169600,186179122053713433600⟩
theorem fT368ah:Front rootT368 vT368 tT368ah 90 30 57:=
front93 [33,36,43,50] (by decide +kernel)
theorem gT368ah:Back rootT368 tT368ah 110 2 29:=
back93 [5,8,10,12,14,15,17,19,22,26] (by decide +kernel)
def tT368bl:Shape:= ⟨12893472024686557867,78665341832096494934,111802695877152486400⟩
theorem fT368bl:Front rootT368 vT368 tT368bl 110 2 29:=
front93 [8,15] (by decide +kernel)
theorem gT368bl:Back rootT368 tT368bl 20 2 57:=
back93 [8,15,29,36,43,50,52,53,54] (by decide +kernel)
def tT368bh:Shape:= ⟨6446967820480750934,40198552722181188267,57445451334516838400⟩
theorem fT368bh:Front rootT368 vT368 tT368bh 110 30 57:=
front93 [43,50] (by decide +kernel)
theorem gT368bh:Back rootT368 tT368bh 20 2 29:=
back93 [5,8,12,15,19,22,26] (by decide +kernel)
theorem checkT368 (ha:Ray a):PairCheck rootT368 vT368 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT368 111 59 z ≤ dot vT368 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 111 at hb
  change x.j + y.j ≤ 59 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT368a :x.j ≤ 29
    · exact pair fT368al gT368al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT368ah gT368ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT368b :x.j ≤ 29
    · exact pair fT368bl gT368bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT368bh gT368bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT368:Packing rootT368 vT368:=
  ⟨checkT368 (Or.inl rfl),checkT368 (Or.inr (Or.inl rfl)),checkT368 (Or.inr (Or.inr rfl))⟩
def Yoe:Pass86.Tag:=⟨rootT368,vT368,by decide,by decide,packT368⟩
end
end Koala6979.Solve12.Packs
