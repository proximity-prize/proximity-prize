import ProximityPrize.SubmissionLower.Tray93_23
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
def vT279:Shape:= ⟨748578217221759283200,3514330470288364185600,62317581473925273600⟩
def rootT279:Shape:= ⟨120,59,18⟩
def tT279al:Shape:= ⟨12177185803092841412,117898321358124766871,171194283008003843012⟩
theorem fT279al:Front rootT279 vT279 tT279al 90 2 29:=
front93 [8,15] (by decide +kernel)
theorem gT279al:Back rootT279 tT279al 100 2 53:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,44,47,50] (by decide +kernel)
def tT279ah:Shape:= ⟨6446967820480750934,129421723053731328000,201221402877038131200⟩
theorem fT279ah:Front rootT279 vT279 tT279ah 90 30 57:=
front93 [36,43,50] (by decide +kernel)
theorem gT279ah:Back rootT279 tT279ah 119 2 29:=
back93 [5,8,10,12,14,15,17,19,22,26] (by decide +kernel)
def tT279bl:Shape:= ⟨12893472024686557867,78665341832096494934,111802695877152486400⟩
theorem fT279bl:Front rootT279 vT279 tT279bl 119 2 29:=
front93 [8,15] (by decide +kernel)
theorem gT279bl:Back rootT279 tT279bl 29 2 57:=
back93 [5,8,15,29,36,43,50,52,53,54] (by decide +kernel)
def tT279bh:Shape:= ⟨6446967820480750934,40198552722181188267,57445451334516838400⟩
theorem fT279bh:Front rootT279 vT279 tT279bh 119 30 57:=
front93 [43,50] (by decide +kernel)
theorem gT279bh:Back rootT279 tT279bh 29 2 29:=
back93 [5,8,10,12,15,19,22,26] (by decide +kernel)
theorem checkT279 (ha:Ray a):PairCheck rootT279 vT279 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT279 120 59 z ≤ dot vT279 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 120 at hb
  change x.j + y.j ≤ 59 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT279a :x.j ≤ 29
    · exact pair fT279al gT279al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT279ah gT279ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT279b :x.j ≤ 29
    · exact pair fT279bl gT279bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT279bh gT279bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT279:Packing rootT279 vT279:=
  ⟨checkT279 (Or.inl rfl),checkT279 (Or.inr (Or.inl rfl)),checkT279 (Or.inr (Or.inr rfl))⟩
def Ykt:Pass86.Tag:=⟨rootT279,vT279,by decide,by decide,packT279⟩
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
def vT280:Shape:= ⟨775410476692817203200,3441305388493322035200,82102137433060147200⟩
def rootT280:Shape:= ⟨115,60,18⟩
def tT280al:Shape:= ⟨12893472024686557867,118363778026223325867,171502817899711505067⟩
theorem fT280al:Front rootT280 vT280 tT280al 90 2 30:=
front93 [9,16,23] (by decide +kernel)
theorem gT280al:Back rootT280 tT280al 99 2 54:=
back93 [5,8,10,12,14,15,19,22,25,28,32,35,38,41,43,45,47,48,50,51,53] (by decide +kernel)
def tT280ah:Shape:= ⟨6446967820480750934,124028895044586240000,192864580197413299200⟩
theorem fT280ah:Front rootT280 vT280 tT280ah 90 31 58:=
front93 [37,44,51] (by decide +kernel)
theorem gT280ah:Back rootT280 tT280ah 114 2 29:=
back93 [5,8,10,12,14,15,17,19,22,26] (by decide +kernel)
def tT280b:Shape:= ⟨12893472024686557867,78665341832096494934,111802695877152486400⟩
theorem fT280b:Front rootT280 vT280 tT280b 114 2 58:=
front93 [9,16,30,37,44,48,51,53,55] (by decide +kernel)
theorem gT280b:Back rootT280 tT280b 24 2 58:=
back93 [5,9,16,23,30,37,44,48,51,53,55,57] (by decide +kernel)
theorem checkT280 (ha:Ray a):PairCheck rootT280 vT280 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT280 115 60 z ≤ dot vT280 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 115 at hb
  change x.j + y.j ≤ 60 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT280a :x.j ≤ 30
    · exact pair fT280al gT280al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT280ah gT280ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fT280b gT280b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT280:Packing rootT280 vT280:=
  ⟨checkT280 (Or.inl rfl),checkT280 (Or.inr (Or.inl rfl)),checkT280 (Or.inr (Or.inr rfl))⟩
def Yku:Pass86.Tag:=⟨rootT280,vT280,by decide,by decide,packT280⟩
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
def vT281:Shape:= ⟨803131929706738176000,4350312986606786764800,49893566780591308800⟩
def rootT281:Shape:= ⟨145,61,19⟩
def tT281al:Shape:= ⟨12893472024686557867,132653092985407965867,192991678722328721067⟩
theorem fT281al:Front rootT281 vT281 tT281al 90 2 30:=
front93 [9,16] (by decide +kernel)
theorem gT281al:Back rootT281 tT281al 114 2 54:=
back93 [5,8,10,12,14,15,17,19,22,25,28,32,35,38,41,43,45,47,48,50,51,53] (by decide +kernel)
def tT281ahl:Shape:= ⟨7163232505033175040,148835903886653644800,231305964523687526400⟩
theorem fT281ahl:Front rootT281 vT281 tT281ahl 90 31 45:=
front93 [] (by decide +kernel)
theorem gT281ahl:Back rootT281 tT281ahl 137 2 30:=
back93 [5,7,9,11,13,16,20,23,25,27,29] (by decide +kernel)
def tT281ahh:Shape:= ⟨3582031125505044480,156385863099456768000,243005516275162291200⟩
theorem fT281ahh:Front rootT281 vT281 tT281ahh 90 46 59:=
front93 [52,56] (by decide +kernel)
theorem gT281ahh:Back rootT281 tT281ahh 144 2 15:=
back93 [5,8,10,12,14] (by decide +kernel)
def tT281blll:Shape:= ⟨12177185803092841412,74395606915167292236,105763277025504623436⟩
theorem fT281blll:Front rootT281 vT281 tT281blll 144 2 9:=
front93 [] (by decide +kernel)
theorem gT281blll:Back rootT281 tT281blll 54 2 51:=
back93 [5,8,11,14,20,26,30,33,36,39,42,44,45,47,48,50] (by decide +kernel)
def tT281bllh:Shape:= ⟨12177185803092841412,74395606915167292236,105763277025504623436⟩
theorem fT281bllh:Front rootT281 vT281 tT281bllh 144 10 16:=
front93 [] (by decide +kernel)
theorem gT281bllh:Back rootT281 tT281bllh 54 2 51:=
back93 [5,8,11,14,20,26,30,33,36,39,42,44,45,47,48,50] (by decide +kernel)
def tT281blh:Shape:= ⟨10028334830112153600,69839792471743663543,100071910951417684115⟩
theorem fT281blh:Front rootT281 vT281 tT281blh 144 17 30:=
front93 [] (by decide +kernel)
theorem gT281blh:Back rootT281 tT281blh 54 2 44:=
back93 [4,7,10,12,15,18,23,26,29,32,34,37,38,39,41,42] (by decide +kernel)
def tT281bhl:Shape:= ⟨7163232505033175040,64137822543809986560,93108409509843287040⟩
theorem fT281bhl:Front rootT281 vT281 tT281bhl 144 31 45:=
front93 [] (by decide +kernel)
theorem gT281bhl:Back rootT281 tT281bhl 54 2 30:=
back93 [5,7,9,11,13,16,20,23,25,26,27,29] (by decide +kernel)
def tT281bhhl:Shape:= ⟨3582031125505044480,59314958934845184000,92582708041915315200⟩
theorem fT281bhhl:Front rootT281 vT281 tT281bhhl 144 46 52:=
front93 [] (by decide +kernel)
theorem gT281bhhl:Back rootT281 tT281bhhl 54 2 15:=
back93 [5,8,10,11,12,14] (by decide +kernel)
def tT281bhhhl:Shape:= ⟨1433969331251712000,59314958934845184000,92582708041915315200⟩
theorem fT281bhhhl:Front rootT281 vT281 tT281bhhhl 144 53 56:=
front93 [] (by decide +kernel)
theorem gT281bhhhl:Back rootT281 tT281bhhhl 54 2 8:=
back93 [5] (by decide +kernel)
def tT281bhhhhlla:Shape:= ⟨979771007352268800,59314958934845184000,92582708041915315200⟩
theorem fT281bhhhhlla:Front rootT281 vT281 tT281bhhhhlla 117 57 57:=
front93 [] (by decide +kernel)
theorem gT281bhhhhlla:Back rootT281 tT281bhhhhlla 54 2 4:=
back93 [] (by decide +kernel)
def tT281bhhhhllb:Shape:= ⟨979771007352268800,30193687685461708800,47455865571941222400⟩
theorem fT281bhhhhllb:Front rootT281 vT281 tT281bhhhhllb 144 57 57:=
front93 [] (by decide +kernel)
theorem gT281bhhhhllb:Back rootT281 tT281bhhhhllb 27 2 4:=
back93 [] (by decide +kernel)
def tT281bhhhhlh:Shape:= ⟨979771007352268800,59314958934845184000,92582708041915315200⟩
theorem fT281bhhhhlh:Front rootT281 vT281 tT281bhhhhlh 144 58 58:=
front93 [] (by decide +kernel)
theorem gT281bhhhhlh:Back rootT281 tT281bhhhhlh 54 2 3:=
back93 [] (by decide +kernel)
def tT281bhhhhh:Shape:= ⟨979771007352268800,59314958934845184000,92582708041915315200⟩
theorem fT281bhhhhh:Front rootT281 vT281 tT281bhhhhh 144 59 59:=
front93 [] (by decide +kernel)
theorem gT281bhhhhh:Back rootT281 tT281bhhhhh 54 2 2:=
back93 [] (by decide +kernel)
theorem checkT281 (ha:Ray a):PairCheck rootT281 vT281 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT281 145 61 z ≤ dot vT281 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 145 at hb
  change x.j + y.j ≤ 61 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT281a :x.j ≤ 30
    · exact pair fT281al gT281al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT281ah :x.j ≤ 45
      · exact pair fT281ahl gT281ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT281ahh gT281ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT281b :x.j ≤ 30
    · by_cases hT281bl :x.j ≤ 16
      · by_cases hT281bll :x.j ≤ 9
        · exact pair fT281blll gT281blll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · exact pair fT281bllh gT281bllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT281blh gT281blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT281bh :x.j ≤ 45
      · exact pair fT281bhl gT281bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · by_cases hT281bhh :x.j ≤ 52
        · exact pair fT281bhhl gT281bhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · by_cases hT281bhhh :x.j ≤ 56
          · exact pair fT281bhhhl gT281bhhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
          · by_cases hT281bhhhh :x.j ≤ 58
            · by_cases hT281bhhhhl :x.j ≤ 57
              · by_cases hT281bhhhhll :x.b ≤ 117
                · exact pair fT281bhhhhlla gT281bhhhhlla hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
                · exact pair fT281bhhhhllb gT281bhhhhllb hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
              · exact pair fT281bhhhhlh gT281bhhhhlh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
            · exact pair fT281bhhhhh gT281bhhhhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT281:Packing rootT281 vT281:=
  ⟨checkT281 (Or.inl rfl),checkT281 (Or.inr (Or.inl rfl)),checkT281 (Or.inr (Or.inr rfl))⟩
def Ykv:Pass86.Tag:=⟨rootT281,vT281,by decide,by decide,packT281⟩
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
def vT282:Shape:= ⟨803131929706738176000,4488302758282108876800,51375554376171724800⟩
def rootT282:Shape:= ⟨150,61,19⟩
def tT282al:Shape:= ⟨12893472024686557867,135510955977244893867,197878673805188198400⟩
theorem fT282al:Front rootT282 vT282 tT282al 90 2 30:=
front93 [9,16] (by decide +kernel)
theorem gT282al:Back rootT282 tT282al 117 2 54:=
back93 [5,8,10,12,14,15,17,19,22,25,28,32,35,38,41,43,45,47,48,50,51,53] (by decide +kernel)
def tT282ahl:Shape:= ⟨7163232505033175040,150993035090311680000,234648693595537459200⟩
theorem fT282ahl:Front rootT282 vT282 tT282ahl 90 31 45:=
front93 [] (by decide +kernel)
theorem gT282ahl:Back rootT282 tT282ahl 139 2 30:=
back93 [5,7,9,11,13,16,20,23,25,27,29] (by decide +kernel)
def tT282ahh:Shape:= ⟨3582031125505044480,161778691108601856000,251362338954787123200⟩
theorem fT282ahh:Front rootT282 vT282 tT282ahh 90 46 59:=
front93 [52,56] (by decide +kernel)
theorem gT282ahh:Back rootT282 tT282ahh 149 2 15:=
back93 [5,8,10,12,14] (by decide +kernel)
def tT282blll:Shape:= ⟨12177185803092841412,78846743398586301742,112458062628405522071⟩
theorem fT282blll:Front rootT282 vT282 tT282blll 149 2 9:=
front93 [] (by decide +kernel)
theorem gT282blll:Back rootT282 tT282blll 59 2 52:=
back93 [5,8,11,14,18,21,24,27,31,34,37,40,43,46,47,48,49,50,51] (by decide +kernel)
def tT282bllh:Shape:= ⟨12177185803092841412,78846743398586301742,112458062628405522071⟩
theorem fT282bllh:Front rootT282 vT282 tT282bllh 149 10 16:=
front93 [] (by decide +kernel)
theorem gT282bllh:Back rootT282 tT282bllh 59 2 51:=
back93 [5,8,11,14,20,26,30,33,36,39,41,42,44,45,47,48,50] (by decide +kernel)
def tT282blh:Shape:= ⟨10028334830112153600,74599412796421039543,107234865031508143543⟩
theorem fT282blh:Front rootT282 vT282 tT282blh 149 17 30:=
front93 [] (by decide +kernel)
theorem gT282blh:Back rootT282 tT282blh 59 2 44:=
back93 [4,7,10,12,15,18,23,26,29,32,34,37,38,39,41,42] (by decide +kernel)
def tT282bhl:Shape:= ⟨7163232505033175040,68891170477395855360,100939530721540147200⟩
theorem fT282bhl:Front rootT282 vT282 tT282bhl 149 31 45:=
front93 [] (by decide +kernel)
theorem gT282bhl:Back rootT282 tT282bhl 59 2 30:=
back93 [5,7,9,11,13,16,20,23,25,26,27,29] (by decide +kernel)
def tT282bhhl:Shape:= ⟨3582031125505044480,64707786943990272000,100939530721540147200⟩
theorem fT282bhhl:Front rootT282 vT282 tT282bhhl 149 46 52:=
front93 [] (by decide +kernel)
theorem gT282bhhl:Back rootT282 tT282bhhl 59 2 15:=
back93 [5,8,10,11,12,14] (by decide +kernel)
def tT282bhhhl:Shape:= ⟨1433969331251712000,64707786943990272000,100939530721540147200⟩
theorem fT282bhhhl:Front rootT282 vT282 tT282bhhhl 149 53 56:=
front93 [] (by decide +kernel)
theorem gT282bhhhl:Back rootT282 tT282bhhhl 59 2 8:=
back93 [5] (by decide +kernel)
def tT282bhhhhlla:Shape:= ⟨979771007352268800,64707786943990272000,100939530721540147200⟩
theorem fT282bhhhhlla:Front rootT282 vT282 tT282bhhhhlla 120 57 57:=
front93 [] (by decide +kernel)
theorem gT282bhhhhlla:Back rootT282 tT282bhhhhlla 59 2 4:=
back93 [] (by decide +kernel)
def tT282bhhhhllb:Shape:= ⟨979771007352268800,32350818889119744000,50798594643791155200⟩
theorem fT282bhhhhllb:Front rootT282 vT282 tT282bhhhhllb 149 57 57:=
front93 [] (by decide +kernel)
theorem gT282bhhhhllb:Back rootT282 tT282bhhhhllb 29 2 4:=
back93 [] (by decide +kernel)
def tT282bhhhhlh:Shape:= ⟨979771007352268800,64707786943990272000,100939530721540147200⟩
theorem fT282bhhhhlh:Front rootT282 vT282 tT282bhhhhlh 149 58 58:=
front93 [] (by decide +kernel)
theorem gT282bhhhhlh:Back rootT282 tT282bhhhhlh 59 2 3:=
back93 [] (by decide +kernel)
def tT282bhhhhh:Shape:= ⟨979771007352268800,64707786943990272000,100939530721540147200⟩
theorem fT282bhhhhh:Front rootT282 vT282 tT282bhhhhh 149 59 59:=
front93 [] (by decide +kernel)
theorem gT282bhhhhh:Back rootT282 tT282bhhhhh 59 2 2:=
back93 [] (by decide +kernel)
theorem checkT282 (ha:Ray a):PairCheck rootT282 vT282 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT282 150 61 z ≤ dot vT282 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 150 at hb
  change x.j + y.j ≤ 61 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT282a :x.j ≤ 30
    · exact pair fT282al gT282al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT282ah :x.j ≤ 45
      · exact pair fT282ahl gT282ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT282ahh gT282ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT282b :x.j ≤ 30
    · by_cases hT282bl :x.j ≤ 16
      · by_cases hT282bll :x.j ≤ 9
        · exact pair fT282blll gT282blll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · exact pair fT282bllh gT282bllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT282blh gT282blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT282bh :x.j ≤ 45
      · exact pair fT282bhl gT282bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · by_cases hT282bhh :x.j ≤ 52
        · exact pair fT282bhhl gT282bhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · by_cases hT282bhhh :x.j ≤ 56
          · exact pair fT282bhhhl gT282bhhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
          · by_cases hT282bhhhh :x.j ≤ 58
            · by_cases hT282bhhhhl :x.j ≤ 57
              · by_cases hT282bhhhhll :x.b ≤ 120
                · exact pair fT282bhhhhlla gT282bhhhhlla hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
                · exact pair fT282bhhhhllb gT282bhhhhllb hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
              · exact pair fT282bhhhhlh gT282bhhhhlh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
            · exact pair fT282bhhhhh gT282bhhhhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT282:Packing rootT282 vT282:=
  ⟨checkT282 (Or.inl rfl),checkT282 (Or.inr (Or.inl rfl)),checkT282 (Or.inr (Or.inr rfl))⟩
def Ykw:Pass86.Tag:=⟨rootT282,vT282,by decide,by decide,packT282⟩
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
def vT283:Shape:= ⟨527242948267907174400,2986886076635079014400,65083959468775987200⟩
def rootT283:Shape:= ⟨124,50,15⟩
def tT283al:Shape:= ⟨10744616949412290560,111246265293981163520,162780018550763904000⟩
theorem fT283al:Front rootT283 vT283 tT283al 90 2 25:=
front93 [7,13] (by decide +kernel)
theorem gT283al:Back rootT283 tT283al 96 2 48:=
back93 [4,5,6,7,10,13,16,19,22,25,28,31,34,37,40,41,42,43,44,45,46] (by decide +kernel)
def tT283ah:Shape:= ⟨5730710763630451200,133735985461047398400,207906861020737996800⟩
theorem fT283ah:Front rootT283 vT283 tT283ah 90 26 48:=
front93 [31,37,43] (by decide +kernel)
theorem gT283ah:Back rootT283 tT283ah 123 2 24:=
back93 [4,5,6,7,10,13,16,19,22,23] (by decide +kernel)
def tT283bl:Shape:= ⟨10744616949412290560,65854178338431262720,93684315578318653440⟩
theorem fT283bl:Front rootT283 vT283 tT283bl 123 2 25:=
front93 [7,13] (by decide +kernel)
theorem gT283bl:Back rootT283 tT283bl 33 2 48:=
back93 [4,7,13,19,25,31,37,40,43,44,45,46] (by decide +kernel)
def tT283bh:Shape:= ⟨5730710763630451200,41307074490505843200,59542939393304928000⟩
theorem fT283bh:Front rootT283 vT283 tT283bh 123 26 48:=
front93 [37,43] (by decide +kernel)
theorem gT283bh:Back rootT283 tT283bh 33 2 24:=
back93 [4,7,10,13,16,19,20,21,22,23] (by decide +kernel)
theorem checkT283 (ha:Ray a):PairCheck rootT283 vT283 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT283 124 50 z ≤ dot vT283 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 124 at hb
  change x.j + y.j ≤ 50 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT283a :x.j ≤ 25
    · exact pair fT283al gT283al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT283ah gT283ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT283b :x.j ≤ 25
    · exact pair fT283bl gT283bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT283bh gT283bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT283:Packing rootT283 vT283:=
  ⟨checkT283 (Or.inl rfl),checkT283 (Or.inr (Or.inl rfl)),checkT283 (Or.inr (Or.inr rfl))⟩
def Ykx:Pass86.Tag:=⟨rootT283,vT283,by decide,by decide,packT283⟩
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
def vT284:Shape:= ⟨695901692145312460800,3778198894105765632000,92970053694425088000⟩
def rootT284:Shape:= ⟨136,57,17⟩
def tT284al:Shape:= ⟨12177185803092841412,124565663936582553600,181222418194764531953⟩
theorem fT284al:Front rootT284 vT284 tT284al 90 2 28:=
front93 [8,15] (by decide +kernel)
theorem gT284al:Back rootT284 tT284al 107 2 52:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,43,44,45,46,47,48,49,50,51] (by decide +kernel)
def tT284ah:Shape:= ⟨6446967820480750934,146678772682995609600,227963235451837593600⟩
theorem fT284ah:Front rootT284 vT284 tT284ah 90 29 55:=
front93 [35,42,49] (by decide +kernel)
theorem gT284ah:Back rootT284 tT284ah 135 2 28:=
back93 [5,8,10,12,14,15,17,19,22,25,26,27] (by decide +kernel)
def tT284b:Shape:= ⟨12177185803092841412,74395606915167292236,105763277025504623436⟩
theorem fT284b:Front rootT284 vT284 tT284b 135 2 55:=
front93 [8,15,28,35,42,46,49,50,51,52] (by decide +kernel)
theorem gT284b:Back rootT284 tT284b 45 2 55:=
back93 [5,8,12,15,22,28,35,42,46,49,50,51,52,54] (by decide +kernel)
theorem checkT284 (ha:Ray a):PairCheck rootT284 vT284 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT284 136 57 z ≤ dot vT284 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 136 at hb
  change x.j + y.j ≤ 57 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT284a :x.j ≤ 28
    · exact pair fT284al gT284al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT284ah gT284ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fT284b gT284b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT284:Packing rootT284 vT284:=
  ⟨checkT284 (Or.inl rfl),checkT284 (Or.inr (Or.inl rfl)),checkT284 (Or.inr (Or.inr rfl))⟩
def Yky:Pass86.Tag:=⟨rootT284,vT284,by decide,by decide,packT284⟩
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
def vT285:Shape:= ⟨748578217221759283200,3487720509326211379200,61922384617518028800⟩
def rootT285:Shape:= ⟨119,59,18⟩
def tT285al:Shape:= ⟨12177185803092841412,117898321358124766871,171194283008003843012⟩
theorem fT285al:Front rootT285 vT285 tT285al 90 2 29:=
front93 [8,15] (by decide +kernel)
theorem gT285al:Back rootT285 tT285al 100 2 53:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,44,47,50] (by decide +kernel)
def tT285ah:Shape:= ⟨6446967820480750934,128343157451902310400,199550038341113164800⟩
theorem fT285ah:Front rootT285 vT285 tT285ah 90 30 57:=
front93 [36,43,50] (by decide +kernel)
theorem gT285ah:Back rootT285 tT285ah 118 2 29:=
back93 [5,8,10,12,14,15,17,19,22,26] (by decide +kernel)
def tT285bl:Shape:= ⟨12893472024686557867,78665341832096494934,111802695877152486400⟩
theorem fT285bl:Front rootT285 vT285 tT285bl 118 2 29:=
front93 [8,15] (by decide +kernel)
theorem gT285bl:Back rootT285 tT285bl 28 2 57:=
back93 [5,8,15,29,36,43,50,52,53,54] (by decide +kernel)
def tT285bh:Shape:= ⟨6446967820480750934,40198552722181188267,57445451334516838400⟩
theorem fT285bh:Front rootT285 vT285 tT285bh 118 30 57:=
front93 [43,50] (by decide +kernel)
theorem gT285bh:Back rootT285 tT285bh 28 2 29:=
back93 [5,8,10,12,15,19,22,26] (by decide +kernel)
theorem checkT285 (ha:Ray a):PairCheck rootT285 vT285 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT285 119 59 z ≤ dot vT285 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 119 at hb
  change x.j + y.j ≤ 59 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT285a :x.j ≤ 29
    · exact pair fT285al gT285al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT285ah gT285ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT285b :x.j ≤ 29
    · exact pair fT285bl gT285bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT285bh gT285bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT285:Packing rootT285 vT285:=
  ⟨checkT285 (Or.inl rfl),checkT285 (Or.inr (Or.inl rfl)),checkT285 (Or.inr (Or.inr rfl))⟩
def Ykz:Pass86.Tag:=⟨rootT285,vT285,by decide,by decide,packT285⟩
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
def vT286:Shape:= ⟨803131929706738176000,4377910940941851187200,50189964299707392000⟩
def rootT286:Shape:= ⟨146,61,19⟩
def tT286al:Shape:= ⟨12893472024686557867,133605713982686941867,194535944733338265600⟩
theorem fT286al:Front rootT286 vT286 tT286al 90 2 30:=
front93 [9,16] (by decide +kernel)
theorem gT286al:Back rootT286 tT286al 115 2 54:=
back93 [5,8,10,12,14,15,17,19,22,25,28,32,35,38,41,43,45,47,48,50,51,53] (by decide +kernel)
def tT286ahl:Shape:= ⟨7163232505033175040,148835903886653644800,231305964523687526400⟩
theorem fT286ahl:Front rootT286 vT286 tT286ahl 90 31 45:=
front93 [] (by decide +kernel)
theorem gT286ahl:Back rootT286 tT286ahl 137 2 30:=
back93 [5,7,9,11,13,16,20,23,25,27,29] (by decide +kernel)
def tT286ahh:Shape:= ⟨3582031125505044480,157464428701285785600,244676880811087257600⟩
theorem fT286ahh:Front rootT286 vT286 tT286ahh 90 46 59:=
front93 [52,56] (by decide +kernel)
theorem gT286ahh:Back rootT286 tT286ahh 145 2 15:=
back93 [5,8,10,12,14] (by decide +kernel)
def tT286blll:Shape:= ⟨12177185803092841412,75036833353753280753,106727699664542271248⟩
theorem fT286blll:Front rootT286 vT286 tT286blll 145 2 9:=
front93 [] (by decide +kernel)
theorem gT286blll:Back rootT286 tT286blll 55 2 51:=
back93 [5,8,11,14,20,26,30,33,36,39,42,44,45,47,48,50] (by decide +kernel)
def tT286bllh:Shape:= ⟨12177185803092841412,75036833353753280753,106727699664542271248⟩
theorem fT286bllh:Front rootT286 vT286 tT286bllh 145 10 16:=
front93 [] (by decide +kernel)
theorem gT286bllh:Back rootT286 tT286bllh 55 2 51:=
back93 [5,8,11,14,20,26,30,33,36,39,42,44,45,47,48,50] (by decide +kernel)
def tT286blh:Shape:= ⟨10028334830112153600,70791716536679138743,101504501767435776000⟩
theorem fT286blh:Front rootT286 vT286 tT286blh 145 17 30:=
front93 [] (by decide +kernel)
theorem gT286blh:Back rootT286 tT286blh 55 2 44:=
back93 [4,7,10,12,15,18,23,26,29,32,34,37,38,39,41,42] (by decide +kernel)
def tT286bhl:Shape:= ⟨7163232505033175040,65088492130527160320,94541000495979878400⟩
theorem fT286bhl:Front rootT286 vT286 tT286bhl 145 31 45:=
front93 [] (by decide +kernel)
theorem gT286bhl:Back rootT286 tT286bhl 55 2 30:=
back93 [5,7,9,11,13,16,20,23,25,26,27,29] (by decide +kernel)
def tT286bhhl:Shape:= ⟨3582031125505044480,60393524536674201600,94254072577840281600⟩
theorem fT286bhhl:Front rootT286 vT286 tT286bhhl 145 46 52:=
front93 [] (by decide +kernel)
theorem gT286bhhl:Back rootT286 tT286bhhl 55 2 15:=
back93 [5,8,10,11,12,14] (by decide +kernel)
def tT286bhhhl:Shape:= ⟨1433969331251712000,60393524536674201600,94254072577840281600⟩
theorem fT286bhhhl:Front rootT286 vT286 tT286bhhhl 145 53 56:=
front93 [] (by decide +kernel)
theorem gT286bhhhl:Back rootT286 tT286bhhhl 55 2 8:=
back93 [5] (by decide +kernel)
def tT286bhhhhlla:Shape:= ⟨979771007352268800,60393524536674201600,94254072577840281600⟩
theorem fT286bhhhhlla:Front rootT286 vT286 tT286bhhhhlla 118 57 57:=
front93 [] (by decide +kernel)
theorem gT286bhhhhlla:Back rootT286 tT286bhhhhlla 55 2 4:=
back93 [] (by decide +kernel)
def tT286bhhhhllb:Shape:= ⟨979771007352268800,30193687685461708800,47455865571941222400⟩
theorem fT286bhhhhllb:Front rootT286 vT286 tT286bhhhhllb 145 57 57:=
front93 [] (by decide +kernel)
theorem gT286bhhhhllb:Back rootT286 tT286bhhhhllb 27 2 4:=
back93 [] (by decide +kernel)
def tT286bhhhhlh:Shape:= ⟨979771007352268800,60393524536674201600,94254072577840281600⟩
theorem fT286bhhhhlh:Front rootT286 vT286 tT286bhhhhlh 145 58 58:=
front93 [] (by decide +kernel)
theorem gT286bhhhhlh:Back rootT286 tT286bhhhhlh 55 2 3:=
back93 [] (by decide +kernel)
def tT286bhhhhh:Shape:= ⟨979771007352268800,60393524536674201600,94254072577840281600⟩
theorem fT286bhhhhh:Front rootT286 vT286 tT286bhhhhh 145 59 59:=
front93 [] (by decide +kernel)
theorem gT286bhhhhh:Back rootT286 tT286bhhhhh 55 2 2:=
back93 [] (by decide +kernel)
theorem checkT286 (ha:Ray a):PairCheck rootT286 vT286 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT286 146 61 z ≤ dot vT286 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 146 at hb
  change x.j + y.j ≤ 61 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT286a :x.j ≤ 30
    · exact pair fT286al gT286al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT286ah :x.j ≤ 45
      · exact pair fT286ahl gT286ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT286ahh gT286ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT286b :x.j ≤ 30
    · by_cases hT286bl :x.j ≤ 16
      · by_cases hT286bll :x.j ≤ 9
        · exact pair fT286blll gT286blll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · exact pair fT286bllh gT286bllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT286blh gT286blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT286bh :x.j ≤ 45
      · exact pair fT286bhl gT286bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · by_cases hT286bhh :x.j ≤ 52
        · exact pair fT286bhhl gT286bhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · by_cases hT286bhhh :x.j ≤ 56
          · exact pair fT286bhhhl gT286bhhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
          · by_cases hT286bhhhh :x.j ≤ 58
            · by_cases hT286bhhhhl :x.j ≤ 57
              · by_cases hT286bhhhhll :x.b ≤ 118
                · exact pair fT286bhhhhlla gT286bhhhhlla hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
                · exact pair fT286bhhhhllb gT286bhhhhllb hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
              · exact pair fT286bhhhhlh gT286bhhhhlh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
            · exact pair fT286bhhhhh gT286bhhhhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT286:Packing rootT286 vT286:=
  ⟨checkT286 (Or.inl rfl),checkT286 (Or.inr (Or.inl rfl)),checkT286 (Or.inr (Or.inr rfl))⟩
def Yla:Pass86.Tag:=⟨rootT286,vT286,by decide,by decide,packT286⟩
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
def vT287:Shape:= ⟨483161965535791411200,3693820275376293427200,108283935699075686400⟩
def rootT287:Shape:= ⟨164,48,14⟩
def tT287al:Shape:= ⟨10028334830112153600,127907160432807650743,194535944733338265600⟩
theorem fT287al:Front rootT287 vT287 tT287al 90 2 24:=
front93 [7,13] (by decide +kernel)
theorem gT287al:Back rootT287 tT287al 115 2 46:=
back93 [4,5,6,7,10,13,16,19,22,24,26,27,29,30,32,33,35,38,41,44] (by decide +kernel)
def tT287ah:Shape:= ⟨5014464603497472000,160700125506772838400,249690974418862156800⟩
theorem fT287ah:Front rootT287 vT287 tT287ah 90 25 46:=
front93 [35,41] (by decide +kernel)
theorem gT287ah:Back rootT287 tT287ah 148 2 23:=
back93 [4,5,6,7,10,12,14,15,17,18,20,21] (by decide +kernel)
def tT287b:Shape:= ⟨10028334830112153600,87926349705517692343,127291136455761429943⟩
theorem fT287b:Front rootT287 vT287 tT287b 163 2 46:=
front93 [7,13,24,30,35,38,41,44] (by decide +kernel)
theorem gT287b:Back rootT287 tT287b 73 2 46:=
back93 [4,5,6,7,10,13,16,19,22,24,26,27,29,30,32,33,35,38,41,44] (by decide +kernel)
theorem checkT287 (ha:Ray a):PairCheck rootT287 vT287 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT287 164 48 z ≤ dot vT287 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 164 at hb
  change x.j + y.j ≤ 48 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT287a :x.j ≤ 24
    · exact pair fT287al gT287al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT287ah gT287ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fT287b gT287b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT287:Packing rootT287 vT287:=
  ⟨checkT287 (Or.inl rfl),checkT287 (Or.inr (Or.inl rfl)),checkT287 (Or.inr (Or.inr rfl))⟩
def Ylb:Pass86.Tag:=⟨rootT287,vT287,by decide,by decide,packT287⟩
end
end Koala6979.Solve12.Packs
