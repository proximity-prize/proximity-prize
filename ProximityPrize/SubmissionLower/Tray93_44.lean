import ProximityPrize.SubmissionLower.Tray93_36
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
def vT396:Shape:= ⟨695901692145312460800,3445113315445630156800,86548103176345804800⟩
def rootT396:Shape:= ⟨123,57,17⟩
def tT396al:Shape:= ⟨12177185803092841412,117898321358124766871,171194283008003843012⟩
theorem fT396al:Front rootT396 vT396 tT396al 90 2 28:=
front93 [8,15] (by decide +kernel)
theorem gT396al:Back rootT396 tT396al 100 2 52:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,43,44,45,46,47,48,49,50,51] (by decide +kernel)
def tT396ah:Shape:= ⟨6446967820480750934,132657419859218380800,206235496484813030400⟩
theorem fT396ah:Front rootT396 vT396 tT396ah 90 29 55:=
front93 [35,42,49] (by decide +kernel)
theorem gT396ah:Back rootT396 tT396ah 122 2 28:=
back93 [5,8,10,12,14,15,17,19,22,25,26,27] (by decide +kernel)
def tT396b:Shape:= ⟨12177185803092841412,74395606915167292236,105763277025504623436⟩
theorem fT396b:Front rootT396 vT396 tT396b 122 2 55:=
front93 [8,15,28,35,42,46,49,50,51,52] (by decide +kernel)
theorem gT396b:Back rootT396 tT396b 32 2 55:=
back93 [5,8,15,28,35,42,46,49,50,51,52,54] (by decide +kernel)
theorem checkT396 (ha:Ray a):PairCheck rootT396 vT396 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT396 123 57 z ≤ dot vT396 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 123 at hb
  change x.j + y.j ≤ 57 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT396a :x.j ≤ 28
    · exact pair fT396al gT396al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT396ah gT396ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fT396b gT396b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT396:Packing rootT396 vT396:=
  ⟨checkT396 (Or.inl rfl),checkT396 (Or.inr (Or.inl rfl)),checkT396 (Or.inr (Or.inr rfl))⟩
def Ypg:Pass86.Tag:=⟨rootT396,vT396,by decide,by decide,packT396⟩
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
def vT397:Shape:= ⟨722190554768511590400,3399085138768190668800,42187231283573145600⟩
def rootT397:Shape:= ⟨118,58,18⟩
def tT397al:Shape:= ⟨12177185803092841412,116945843846916511624,169761692267038030306⟩
theorem fT397al:Front rootT397 vT397 tT397al 90 2 29:=
front93 [8,15,22] (by decide +kernel)
theorem gT397al:Back rootT397 tT397al 99 2 53:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,44,47,50] (by decide +kernel)
def tT397ah:Shape:= ⟨6446967820480750934,127264591850073292800,197878673805188198400⟩
theorem fT397ah:Front rootT397 vT397 tT397ah 90 30 56:=
front93 [36,43,50,53] (by decide +kernel)
theorem gT397ah:Back rootT397 tT397ah 117 2 28:=
back93 [5,8,10,12,14,15,17,19,22,25,26,27] (by decide +kernel)
def tT397bll:Shape:= ⟨11460900703220025600,70125259891088832000,99723819503891059200⟩
theorem fT397bll:Front rootT397 vT397 tT397bll 117 2 15:=
front93 [] (by decide +kernel)
theorem gT397bll:Back rootT397 tT397bll 27 2 48:=
back93 [4,7,13,25,31,37,43,46,47] (by decide +kernel)
def tT397blh:Shape:= ⟨10028334830112153600,61582204858213346743,87644755305081940115⟩
theorem fT397blh:Front rootT397 vT397 tT397blh 117 16 29:=
front93 [] (by decide +kernel)
theorem gT397blh:Back rootT397 tT397blh 27 2 42:=
back93 [4,7,12,22,32,37,40,41] (by decide +kernel)
def tT397bh:Shape:= ⟨6446967820480750934,40198552722181188267,57445451334516838400⟩
theorem fT397bh:Front rootT397 vT397 tT397bh 117 30 56:=
front93 [43,50,53] (by decide +kernel)
theorem gT397bh:Back rootT397 tT397bh 27 2 28:=
back93 [5,8,10,12,15,19,22,25,26,27] (by decide +kernel)
theorem checkT397 (ha:Ray a):PairCheck rootT397 vT397 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT397 118 58 z ≤ dot vT397 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 118 at hb
  change x.j + y.j ≤ 58 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT397a :x.j ≤ 29
    · exact pair fT397al gT397al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT397ah gT397ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT397b :x.j ≤ 29
    · by_cases hT397bl :x.j ≤ 15
      · exact pair fT397bll gT397bll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT397blh gT397blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT397bh gT397bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT397:Packing rootT397 vT397:=
  ⟨checkT397 (Or.inl rfl),checkT397 (Or.inr (Or.inl rfl)),checkT397 (Or.inr (Or.inr rfl))⟩
def Yph:Pass86.Tag:=⟨rootT397,vT397,by decide,by decide,packT397⟩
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
def vT398:Shape:= ⟨803131929706738176000,4267519123601593497600,49004374223243059200⟩
def rootT398:Shape:= ⟨142,61,19⟩
def tT398al:Shape:= ⟨12893472024686557867,131700471988128989867,191559088000820906667⟩
theorem fT398al:Front rootT398 vT398 tT398al 90 2 30:=
front93 [9,16] (by decide +kernel)
theorem gT398al:Back rootT398 tT398al 113 2 54:=
back93 [5,8,10,12,14,15,17,19,22,25,28,32,35,38,41,43,45,47,48,50,51,53] (by decide +kernel)
def tT398ahl:Shape:= ⟨7163232505033175040,146678772682995609600,227963235451837593600⟩
theorem fT398ahl:Front rootT398 vT398 tT398ahl 90 31 45:=
front93 [38] (by decide +kernel)
theorem gT398ahl:Back rootT398 tT398ahl 135 2 30:=
back93 [5,7,9,11,13,16,20,23,25,27,29] (by decide +kernel)
def tT398ahh:Shape:= ⟨3582031125505044480,153150166293969715200,237991422667387392000⟩
theorem fT398ahh:Front rootT398 vT398 tT398ahh 90 46 59:=
front93 [52,56] (by decide +kernel)
theorem gT398ahh:Back rootT398 tT398ahh 141 2 15:=
back93 [5,8,10,12,14] (by decide +kernel)
def tT398bll:Shape:= ⟨12893472024686557867,78665341832096494934,111802695877152486400⟩
theorem fT398bll:Front rootT398 vT398 tT398bll 141 2 16:=
front93 [9] (by decide +kernel)
theorem gT398bll:Back rootT398 tT398bll 51 2 56:=
back93 [5,8,12,15,22,29,36,43,50,53] (by decide +kernel)
def tT398blh:Shape:= ⟨10028334830112153600,66984020276937237943,95774138503363408458⟩
theorem fT398blh:Front rootT398 vT398 tT398blh 141 17 30:=
front93 [] (by decide +kernel)
theorem gT398blh:Back rootT398 tT398blh 51 2 44:=
back93 [4,7,10,12,15,18,23,26,29,32,34,37,38,39,41,42] (by decide +kernel)
def tT398bhl:Shape:= ⟨7163232505033175040,61285813783658465280,88810636551433512960⟩
theorem fT398bhl:Front rootT398 vT398 tT398bhl 141 31 45:=
front93 [] (by decide +kernel)
theorem gT398bhl:Back rootT398 tT398bhl 51 2 30:=
back93 [5,7,9,11,13,16,20,23,25,26,27,29] (by decide +kernel)
def tT398bhhl:Shape:= ⟨3582031125505044480,56079262129358131200,87568614434140416000⟩
theorem fT398bhhl:Front rootT398 vT398 tT398bhhl 141 46 52:=
front93 [] (by decide +kernel)
theorem gT398bhhl:Back rootT398 tT398bhhl 51 2 15:=
back93 [5,8,10,11,12,14] (by decide +kernel)
def tT398bhhhl:Shape:= ⟨1433969331251712000,56079262129358131200,87568614434140416000⟩
theorem fT398bhhhl:Front rootT398 vT398 tT398bhhhl 141 53 56:=
front93 [] (by decide +kernel)
theorem gT398bhhhl:Back rootT398 tT398bhhhl 51 2 8:=
back93 [5] (by decide +kernel)
def tT398bhhhhlla:Shape:= ⟨979771007352268800,56079262129358131200,87568614434140416000⟩
theorem fT398bhhhhlla:Front rootT398 vT398 tT398bhhhhlla 116 57 57:=
front93 [] (by decide +kernel)
theorem gT398bhhhhlla:Back rootT398 tT398bhhhhlla 51 2 4:=
back93 [] (by decide +kernel)
def tT398bhhhhllb:Shape:= ⟨979771007352268800,28036556481803673600,44113136500091289600⟩
theorem fT398bhhhhllb:Front rootT398 vT398 tT398bhhhhllb 141 57 57:=
front93 [] (by decide +kernel)
theorem gT398bhhhhllb:Back rootT398 tT398bhhhhllb 25 2 4:=
back93 [] (by decide +kernel)
def tT398bhhhhlh:Shape:= ⟨979771007352268800,56079262129358131200,87568614434140416000⟩
theorem fT398bhhhhlh:Front rootT398 vT398 tT398bhhhhlh 141 58 58:=
front93 [] (by decide +kernel)
theorem gT398bhhhhlh:Back rootT398 tT398bhhhhlh 51 2 3:=
back93 [] (by decide +kernel)
def tT398bhhhhh:Shape:= ⟨979771007352268800,56079262129358131200,87568614434140416000⟩
theorem fT398bhhhhh:Front rootT398 vT398 tT398bhhhhh 141 59 59:=
front93 [] (by decide +kernel)
theorem gT398bhhhhh:Back rootT398 tT398bhhhhh 51 2 2:=
back93 [] (by decide +kernel)
theorem checkT398 (ha:Ray a):PairCheck rootT398 vT398 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT398 142 61 z ≤ dot vT398 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 142 at hb
  change x.j + y.j ≤ 61 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT398a :x.j ≤ 30
    · exact pair fT398al gT398al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT398ah :x.j ≤ 45
      · exact pair fT398ahl gT398ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT398ahh gT398ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT398b :x.j ≤ 30
    · by_cases hT398bl :x.j ≤ 16
      · exact pair fT398bll gT398bll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT398blh gT398blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT398bh :x.j ≤ 45
      · exact pair fT398bhl gT398bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · by_cases hT398bhh :x.j ≤ 52
        · exact pair fT398bhhl gT398bhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · by_cases hT398bhhh :x.j ≤ 56
          · exact pair fT398bhhhl gT398bhhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
          · by_cases hT398bhhhh :x.j ≤ 58
            · by_cases hT398bhhhhl :x.j ≤ 57
              · by_cases hT398bhhhhll :x.b ≤ 116
                · exact pair fT398bhhhhlla gT398bhhhhlla hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
                · exact pair fT398bhhhhllb gT398bhhhhllb hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
              · exact pair fT398bhhhhlh gT398bhhhhlh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
            · exact pair fT398bhhhhh gT398bhhhhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT398:Packing rootT398 vT398:=
  ⟨checkT398 (Or.inl rfl),checkT398 (Or.inr (Or.inl rfl)),checkT398 (Or.inr (Or.inr rfl))⟩
def Ypi:Pass86.Tag:=⟨rootT398,vT398,by decide,by decide,packT398⟩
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
def vT399:Shape:= ⟨830952182550707712000,3611824821645526886400,60341597191889049600⟩
def rootT399:Shape:= ⟨116,62,19⟩
def tT399al:Shape:= ⟨12893472024686557867,120269020020781277867,174367999342727133867⟩
theorem fT399al:Front rootT399 vT399 tT399al 90 2 31:=
front93 [9,16,24] (by decide +kernel)
theorem gT399al:Back rootT399 tT399al 101 2 54:=
back93 [5,8,10,12,14,15,19,22,25,28,32,35,38,41,43,45,47,48,50,51,53] (by decide +kernel)
def tT399ah:Shape:= ⟨7163232505033175040,125107460646415257600,194535944733338265600⟩
theorem fT399ah:Front rootT399 vT399 tT399ah 90 32 60:=
front93 [39,46,53,55,57] (by decide +kernel)
theorem gT399ah:Back rootT399 tT399ah 115 2 30:=
back93 [5,7,9,11,13,16,20,23,25,26,27,29] (by decide +kernel)
def tT399bl:Shape:= ⟨13609759190887348548,82934561290373691285,117842082164618706190⟩
theorem fT399bl:Front rootT399 vT399 tT399bl 115 2 31:=
front93 [5,9,16] (by decide +kernel)
theorem gT399bl:Back rootT399 tT399bl 25 2 60:=
back93 [5,9,16,31,39,46,53,55,56,57] (by decide +kernel)
def tT399bh:Shape:= ⟨7163232505033175040,44480040096376135680,63485612649506165760⟩
theorem fT399bh:Front rootT399 vT399 tT399bh 115 32 60:=
front93 [46,53,55,57] (by decide +kernel)
theorem gT399bh:Back rootT399 tT399bh 25 2 30:=
back93 [5,9,13,16,23,25,27,29] (by decide +kernel)
theorem checkT399 (ha:Ray a):PairCheck rootT399 vT399 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT399 116 62 z ≤ dot vT399 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 116 at hb
  change x.j + y.j ≤ 62 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT399a :x.j ≤ 31
    · exact pair fT399al gT399al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT399ah gT399ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT399b :x.j ≤ 31
    · exact pair fT399bl gT399bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT399bh gT399bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT399:Packing rootT399 vT399:=
  ⟨checkT399 (Or.inl rfl),checkT399 (Or.inr (Or.inl rfl)),checkT399 (Or.inr (Or.inr rfl))⟩
def Ypj:Pass86.Tag:=⟨rootT399,vT399,by decide,by decide,packT399⟩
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
def vT400:Shape:= ⟨830952182550707712000,3583782270292652236800,59946400335481804800⟩
def rootT400:Shape:= ⟨115,62,19⟩
def tT400al:Shape:= ⟨12893472024686557867,120269020020781277867,174367999342727133867⟩
theorem fT400al:Front rootT400 vT400 tT400al 90 2 31:=
front93 [5,9,16,24] (by decide +kernel)
theorem gT400al:Back rootT400 tT400al 101 2 54:=
back93 [5,8,10,12,14,15,19,22,25,28,32,35,38,41,43,45,47,48,50,51,53] (by decide +kernel)
def tT400ah:Shape:= ⟨7163232505033175040,124028895044586240000,192864580197413299200⟩
theorem fT400ah:Front rootT400 vT400 tT400ah 90 32 60:=
front93 [39,46,53,55,57] (by decide +kernel)
theorem gT400ah:Back rootT400 tT400ah 114 2 30:=
back93 [5,7,9,11,13,16,20,23,25,26,27,29] (by decide +kernel)
def tT400bl:Shape:= ⟨13609759190887348548,82934561290373691285,117842082164618706190⟩
theorem fT400bl:Front rootT400 vT400 tT400bl 114 2 31:=
front93 [5,9,16] (by decide +kernel)
theorem gT400bl:Back rootT400 tT400bl 24 2 60:=
back93 [5,9,16,31,39,46,53,55,56,57] (by decide +kernel)
def tT400bh:Shape:= ⟨7163232505033175040,44480040096376135680,63485612649506165760⟩
theorem fT400bh:Front rootT400 vT400 tT400bh 114 32 60:=
front93 [46,53,55,57] (by decide +kernel)
theorem gT400bh:Back rootT400 tT400bh 24 2 30:=
back93 [5,9,16,23,25,27,29] (by decide +kernel)
theorem checkT400 (ha:Ray a):PairCheck rootT400 vT400 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT400 115 62 z ≤ dot vT400 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 115 at hb
  change x.j + y.j ≤ 62 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT400a :x.j ≤ 31
    · exact pair fT400al gT400al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT400ah gT400ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT400b :x.j ≤ 31
    · exact pair fT400bl gT400bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT400bh gT400bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT400:Packing rootT400 vT400:=
  ⟨checkT400 (Or.inl rfl),checkT400 (Or.inr (Or.inl rfl)),checkT400 (Or.inr (Or.inr rfl))⟩
def Ypk:Pass86.Tag:=⟨rootT400,vT400,by decide,by decide,packT400⟩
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
def vT401:Shape:= ⟨620690678769973248000,2774936698035158016000,77656171689774489600⟩
def rootT401:Shape:= ⟨104,54,16⟩
def tT401al:Shape:= ⟨11460900703220025600,106002464161195833600,153694685591689353600⟩
theorem fT401al:Front rootT401 vT401 tT401al 90 2 27:=
front93 [8,14,21] (by decide +kernel)
theorem gT401al:Back rootT401 tT401al 89 2 51:=
back93 [5,8,11,14,17,20,23,26,28,30,32,33,35,36,38,39,41,42,44,45,47,48] (by decide +kernel)
def tT401ah:Shape:= ⟨5730710763630451200,112164673424467046400,174479570302238668800⟩
theorem fT401ah:Front rootT401 vT401 tT401ah 90 28 52:=
front93 [31,34,37,40,43,46] (by decide +kernel)
theorem gT401ah:Back rootT401 tT401ah 103 2 26:=
back93 [5,8,11,14,17,20,23] (by decide +kernel)
def tT401b:Shape:= ⟨9312054722513675816,57309133620998080985,81605125680873771324⟩
theorem fT401b:Front rootT401 vT401 tT401b 103 2 52:=
front93 [14,27,40,46,49] (by decide +kernel)
theorem gT401b:Back rootT401 tT401b 13 2 39:=
back93 [6,11,20,25,30,35,37,38] (by decide +kernel)
theorem checkT401 (ha:Ray a):PairCheck rootT401 vT401 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT401 104 54 z ≤ dot vT401 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 104 at hb
  change x.j + y.j ≤ 54 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT401a :x.j ≤ 27
    · exact pair fT401al gT401al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT401ah gT401ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fT401b gT401b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT401:Packing rootT401 vT401:=
  ⟨checkT401 (Or.inl rfl),checkT401 (Or.inr (Or.inl rfl)),checkT401 (Or.inr (Or.inr rfl))⟩
def Ypl:Pass86.Tag:=⟨rootT401,vT401,by decide,by decide,packT401⟩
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
def vT402:Shape:= ⟨620690678769973248000,2799126075233677363200,78150167883472896000⟩
def rootT402:Shape:= ⟨105,54,16⟩
def tT402al:Shape:= ⟨11460900703220025600,106954780250574528000,155127276354545414400⟩
theorem fT402al:Front rootT402 vT402 tT402al 90 2 27:=
front93 [8,14,21] (by decide +kernel)
theorem gT402al:Back rootT402 tT402al 90 2 51:=
back93 [5,8,11,14,17,20,23,26,28,30,32,33,35,36,38,39,41,42,44,45,47,48] (by decide +kernel)
def tT402ah:Shape:= ⟨5730710763630451200,113243239026296064000,176150934838163635200⟩
theorem fT402ah:Front rootT402 vT402 tT402ah 90 28 52:=
front93 [31,34,37,40,43,46] (by decide +kernel)
theorem gT402ah:Back rootT402 tT402ah 104 2 26:=
back93 [5,8,11,14,17,20,23] (by decide +kernel)
def tT402b:Shape:= ⟨10028334830112153600,61582204858213346743,87644755305081940115⟩
theorem fT402b:Front rootT402 vT402 tT402b 104 2 52:=
front93 [14,27,34,40,46,49] (by decide +kernel)
theorem gT402b:Back rootT402 tT402b 14 2 42:=
back93 [7,12,22,32,37,40,41] (by decide +kernel)
theorem checkT402 (ha:Ray a):PairCheck rootT402 vT402 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT402 105 54 z ≤ dot vT402 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 105 at hb
  change x.j + y.j ≤ 54 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT402a :x.j ≤ 27
    · exact pair fT402al gT402al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT402ah gT402ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fT402b gT402b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT402:Packing rootT402 vT402:=
  ⟨checkT402 (Or.inl rfl),checkT402 (Or.inr (Or.inl rfl)),checkT402 (Or.inr (Or.inr rfl))⟩
def Ypm:Pass86.Tag:=⟨rootT402,vT402,by decide,by decide,packT402⟩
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
def vT403:Shape:= ⟨620690678769973248000,2823315452432196710400,78644164077171302400⟩
def rootT403:Shape:= ⟨106,54,16⟩
def tT403al:Shape:= ⟨11460900703220025600,106954780250574528000,155127276354545414400⟩
theorem fT403al:Front rootT403 vT403 tT403al 90 2 27:=
front93 [8,14,21] (by decide +kernel)
theorem gT403al:Back rootT403 tT403al 90 2 51:=
back93 [5,8,11,14,17,20,23,26,28,30,32,33,35,36,38,39,41,42,44,45,47,48] (by decide +kernel)
def tT403ah:Shape:= ⟨5730710763630451200,114321804628125081600,177822299374088601600⟩
theorem fT403ah:Front rootT403 vT403 tT403ah 90 28 52:=
front93 [31,34,37,40,43,46] (by decide +kernel)
theorem gT403ah:Back rootT403 tT403ah 105 2 26:=
back93 [5,8,11,14,17,20,23] (by decide +kernel)
def tT403b:Shape:= ⟨10744616949412290560,65854178338431262720,93684315578318653440⟩
theorem fT403b:Front rootT403 vT403 tT403b 105 2 52:=
front93 [14,27,34,40,43,46,47,48,49] (by decide +kernel)
theorem gT403b:Back rootT403 tT403b 15 2 45:=
back93 [7,12,23,29,34,40,43,44] (by decide +kernel)
theorem checkT403 (ha:Ray a):PairCheck rootT403 vT403 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT403 106 54 z ≤ dot vT403 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 106 at hb
  change x.j + y.j ≤ 54 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT403a :x.j ≤ 27
    · exact pair fT403al gT403al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT403ah gT403ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fT403b gT403b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT403:Packing rootT403 vT403:=
  ⟨checkT403 (Or.inl rfl),checkT403 (Or.inr (Or.inl rfl)),checkT403 (Or.inr (Or.inr rfl))⟩
def Ypn:Pass86.Tag:=⟨rootT403,vT403,by decide,by decide,packT403⟩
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
def vT404:Shape:= ⟨620690678769973248000,2847504829630716057600,79138160270869708800⟩
def rootT404:Shape:= ⟨107,54,16⟩
def tT404al:Shape:= ⟨11460900703220025600,107907096339953222400,156559867117401475200⟩
theorem fT404al:Front rootT404 vT404 tT404al 90 2 27:=
front93 [8,14,21] (by decide +kernel)
theorem gT404al:Back rootT404 tT404al 91 2 51:=
back93 [5,8,11,14,17,20,23,26,28,30,32,33,35,36,38,39,41,42,44,45,47,48] (by decide +kernel)
def tT404ah:Shape:= ⟨5730710763630451200,115400370229954099200,179493663910013568000⟩
theorem fT404ah:Front rootT404 vT404 tT404ah 90 28 52:=
front93 [31,34,37,40,46] (by decide +kernel)
theorem gT404ah:Back rootT404 tT404ah 106 2 26:=
back93 [5,8,11,14,17,20,23] (by decide +kernel)
def tT404b:Shape:= ⟨11460900703220025600,70125259891088832000,99723819503891059200⟩
theorem fT404b:Front rootT404 vT404 tT404b 106 2 52:=
front93 [8,14,21,27,34,40,43,46,47,48,49] (by decide +kernel)
theorem gT404b:Back rootT404 tT404b 16 2 48:=
back93 [7,13,25,31,37,43,46,47] (by decide +kernel)
theorem checkT404 (ha:Ray a):PairCheck rootT404 vT404 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT404 107 54 z ≤ dot vT404 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 107 at hb
  change x.j + y.j ≤ 54 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT404a :x.j ≤ 27
    · exact pair fT404al gT404al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT404ah gT404ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fT404b gT404b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT404:Packing rootT404 vT404:=
  ⟨checkT404 (Or.inl rfl),checkT404 (Or.inr (Or.inl rfl)),checkT404 (Or.inr (Or.inr rfl))⟩
def Ypo:Pass86.Tag:=⟨rootT404,vT404,by decide,by decide,packT404⟩
end
end Koala6979.Solve12.Packs
