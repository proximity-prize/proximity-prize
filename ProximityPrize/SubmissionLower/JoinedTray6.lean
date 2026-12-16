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
