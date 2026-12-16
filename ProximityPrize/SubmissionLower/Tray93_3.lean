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
def vT27:Shape:= ⟨695901692145312460800,3880686764462730393600,94946038469218713600⟩
def rootT27:Shape:= ⟨140,57,17⟩
def tT27al:Shape:= ⟨12177185803092841412,126470618958999064095,184507757517788467200⟩
theorem fT27al:Front rootT27 vT27 tT27al 90 2 28:=
front93 [8,15] (by decide +kernel)
theorem gT27al:Back rootT27 tT27al 109 2 52:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,43,44,45,46,47,48,49,50,51] (by decide +kernel)
def tT27ah:Shape:= ⟨6446967820480750934,150993035090311680000,234648693595537459200⟩
theorem fT27ah:Front rootT27 vT27 tT27ah 90 29 55:=
front93 [35,42,49] (by decide +kernel)
theorem gT27ah:Back rootT27 tT27ah 139 2 28:=
back93 [5,8,10,12,14,15,17,19,22,25,26,27] (by decide +kernel)
def tT27b:Shape:= ⟨12177185803092841412,74395606915167292236,105763277025504623436⟩
theorem fT27b:Front rootT27 vT27 tT27b 139 2 55:=
front93 [8,15,28,35,42,46,49,50,51,52] (by decide +kernel)
theorem gT27b:Back rootT27 tT27b 49 2 55:=
back93 [5,8,12,15,19,22,28,35,39,42,46,49,50,51,52,54] (by decide +kernel)
theorem checkT27 (ha:Ray a):PairCheck rootT27 vT27 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT27 140 57 z ≤ dot vT27 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 140 at hb
  change x.j + y.j ≤ 57 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT27a :x.j ≤ 28
    · exact pair fT27al gT27al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT27ah gT27ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fT27b gT27b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT27:Packing rootT27 vT27:=
  ⟨checkT27 (Or.inl rfl),checkT27 (Or.inr (Or.inl rfl)),checkT27 (Or.inr (Or.inr rfl))⟩
def Ybb:Pass86.Tag:=⟨rootT27,vT27,by decide,by decide,packT27⟩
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
def vT28:Shape:= ⟨645546951002450534400,3887569803726506188800,50782759337939558400⟩
def rootT28:Shape:= ⟨146,55,17⟩
def tT28all:Shape:= ⟨9312054722513675816,103632526267440750277,154423195871139072000⟩
theorem fT28all:Front rootT28 vT28 tT28all 90 2 14:=
front93 [] (by decide +kernel)
theorem gT28all:Back rootT28 tT28all 91 2 39:=
back93 [4,5,6,8,9,11,14,16,20,23,25,28,30,32,33,35,37,38] (by decide +kernel)
def tT28alh:Shape:= ⟨9312054722513675816,121714499830801754585,186179122053713433600⟩
theorem fT28alh:Front rootT28 vT28 tT28alh 90 15 27:=
front93 [] (by decide +kernel)
theorem gT28alh:Back rootT28 tT28alh 110 2 40:=
back93 [4,5,6,8,9,11,14,16,19,21,23,24,26,29,31,32,33,34,35,36,38] (by decide +kernel)
def tT28ahl:Shape:= ⟨6446967820480750934,141285944673850521600,219606412772212761600⟩
theorem fT28ahl:Front rootT28 vT28 tT28ahl 90 28 40:=
front93 [] (by decide +kernel)
theorem gT28ahl:Back rootT28 tT28ahl 130 2 27:=
back93 [5,8,11,14,16,18,20,21,23,24,26] (by decide +kernel)
def tT28ahh:Shape:= ⟨2865873228782361600,157464428701285785600,244676880811087257600⟩
theorem fT28ahh:Front rootT28 vT28 tT28ahh 90 41 53:=
front93 [47] (by decide +kernel)
theorem gT28ahh:Back rootT28 tT28ahh 145 2 14:=
back93 [5,8,11] (by decide +kernel)
def tT28blll:Shape:= ⟨11460900703220025600,73623717122320224000,104986599654583286400⟩
theorem fT28blll:Front rootT28 vT28 tT28blll 145 2 8:=
front93 [] (by decide +kernel)
theorem gT28blll:Back rootT28 tT28blll 55 2 50:=
back93 [5,8,11,14,17,20,26,29,32,35,38,41,44,47] (by decide +kernel)
def tT28bllh:Shape:= ⟨10744616949412290560,72208806363801620480,103245531419264000000⟩
theorem fT28bllh:Front rootT28 vT28 tT28bllh 145 9 14:=
front93 [] (by decide +kernel)
theorem gT28bllh:Back rootT28 tT28bllh 55 2 46:=
back93 [4,7,10,13,16,19,22,24,27,30,35,38,41,44] (by decide +kernel)
def tT28blh:Shape:= ⟨9312054722513675816,69371944778967268431,99763519602981167262⟩
theorem fT28blh:Front rootT28 vT28 tT28blh 145 15 27:=
front93 [] (by decide +kernel)
theorem gT28blh:Back rootT28 tT28blh 55 2 40:=
back93 [4,6,8,9,11,14,16,19,21,26,29,31,34,35,36,38] (by decide +kernel)
def tT28bhl:Shape:= ⟨6446967820480750934,63648158904963310934,94254072577840281600⟩
theorem fT28bhl:Front rootT28 vT28 tT28bhl 145 28 40:=
front93 [] (by decide +kernel)
theorem gT28bhl:Back rootT28 tT28bhl 55 2 27:=
back93 [5,8,11,14,16,18,20,21,23,24,26] (by decide +kernel)
def tT28bhhl:Shape:= ⟨2865873228782361600,60393524536674201600,94254072577840281600⟩
theorem fT28bhhl:Front rootT28 vT28 tT28bhhl 145 41 47:=
front93 [] (by decide +kernel)
theorem gT28bhhl:Back rootT28 tT28bhhl 55 2 14:=
back93 [5,8,11] (by decide +kernel)
def tT28bhhhl:Shape:= ⟨1433969331251712000,60393524536674201600,94254072577840281600⟩
theorem fT28bhhhl:Front rootT28 vT28 tT28bhhhl 145 48 50:=
front93 [] (by decide +kernel)
theorem gT28bhhhl:Back rootT28 tT28bhhhl 55 2 7:=
back93 [4,5,6] (by decide +kernel)
def tT28bhhhhlla:Shape:= ⟨979771007352268800,60393524536674201600,94254072577840281600⟩
theorem fT28bhhhhlla:Front rootT28 vT28 tT28bhhhhlla 118 51 51:=
front93 [] (by decide +kernel)
theorem gT28bhhhhlla:Back rootT28 tT28bhhhhlla 55 2 4:=
back93 [] (by decide +kernel)
def tT28bhhhhllb:Shape:= ⟨979771007352268800,30193687685461708800,47455865571941222400⟩
theorem fT28bhhhhllb:Front rootT28 vT28 tT28bhhhhllb 145 51 51:=
front93 [] (by decide +kernel)
theorem gT28bhhhhllb:Back rootT28 tT28bhhhhllb 27 2 4:=
back93 [] (by decide +kernel)
def tT28bhhhhlh:Shape:= ⟨979771007352268800,60393524536674201600,94254072577840281600⟩
theorem fT28bhhhhlh:Front rootT28 vT28 tT28bhhhhlh 145 52 52:=
front93 [] (by decide +kernel)
theorem gT28bhhhhlh:Back rootT28 tT28bhhhhlh 55 2 3:=
back93 [] (by decide +kernel)
def tT28bhhhhh:Shape:= ⟨979771007352268800,60393524536674201600,94254072577840281600⟩
theorem fT28bhhhhh:Front rootT28 vT28 tT28bhhhhh 145 53 53:=
front93 [] (by decide +kernel)
theorem gT28bhhhhh:Back rootT28 tT28bhhhhh 55 2 2:=
back93 [] (by decide +kernel)
theorem checkT28 (ha:Ray a):PairCheck rootT28 vT28 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT28 146 55 z ≤ dot vT28 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 146 at hb
  change x.j + y.j ≤ 55 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT28a :x.j ≤ 27
    · by_cases hT28al :x.j ≤ 14
      · exact pair fT28all gT28all hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT28alh gT28alh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT28ah :x.j ≤ 40
      · exact pair fT28ahl gT28ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT28ahh gT28ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT28b :x.j ≤ 27
    · by_cases hT28bl :x.j ≤ 14
      · by_cases hT28bll :x.j ≤ 8
        · exact pair fT28blll gT28blll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · exact pair fT28bllh gT28bllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT28blh gT28blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT28bh :x.j ≤ 40
      · exact pair fT28bhl gT28bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · by_cases hT28bhh :x.j ≤ 47
        · exact pair fT28bhhl gT28bhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · by_cases hT28bhhh :x.j ≤ 50
          · exact pair fT28bhhhl gT28bhhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
          · by_cases hT28bhhhh :x.j ≤ 52
            · by_cases hT28bhhhhl :x.j ≤ 51
              · by_cases hT28bhhhhll :x.b ≤ 118
                · exact pair fT28bhhhhlla gT28bhhhhlla hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
                · exact pair fT28bhhhhllb gT28bhhhhllb hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
              · exact pair fT28bhhhhlh gT28bhhhhlh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
            · exact pair fT28bhhhhh gT28bhhhhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT28:Packing rootT28 vT28:=
  ⟨checkT28 (Or.inl rfl),checkT28 (Or.inr (Or.inl rfl)),checkT28 (Or.inr (Or.inr rfl))⟩
def Ybc:Pass86.Tag:=⟨rootT28,vT28,by decide,by decide,packT28⟩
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
def vT29:Shape:= ⟨722190554768511590400,4262542148931495782400,51968349414403891200⟩
def rootT29:Shape:= ⟨151,58,18⟩
def tT29al:Shape:= ⟨12177185803092841412,133137961537456850824,196207309269263232000⟩
theorem fT29al:Front rootT29 vT29 tT29al 90 2 29:=
front93 [8,15] (by decide +kernel)
theorem gT29al:Back rootT29 tT29al 116 2 53:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,44,47,50] (by decide +kernel)
def tT29ah:Shape:= ⟨6446967820480750934,162857256710430873600,253033703490712089600⟩
theorem fT29ah:Front rootT29 vT29 tT29ah 90 30 56:=
front93 [43,50,53] (by decide +kernel)
theorem gT29ah:Back rootT29 tT29ah 150 2 28:=
back93 [5,8,10,12,14,15,17,19,22,25,26,27] (by decide +kernel)
def tT29blll:Shape:= ⟨12177185803092841412,79799220909794556989,113890653369371334777⟩
theorem fT29blll:Front rootT29 vT29 tT29blll 150 2 8:=
front93 [] (by decide +kernel)
theorem gT29blll:Back rootT29 tT29blll 60 2 52:=
back93 [5,8,11,14,18,21,24,27,31,34,37,40,43,46,47,48,49,50,51] (by decide +kernel)
def tT29bllh:Shape:= ⟨11460900703220025600,78385297569213696000,112149553468863590400⟩
theorem fT29bllh:Front rootT29 vT29 tT29bllh 150 9 15:=
front93 [] (by decide +kernel)
theorem gT29bllh:Back rootT29 tT29bllh 60 2 49:=
back93 [4,7,10,13,16,19,22,25,28,31,34,37,40,43,44,45,46,47,48] (by decide +kernel)
def tT29blh:Shape:= ⟨10028334830112153600,75551336861356514743,108667455847526235429⟩
theorem fT29blh:Front rootT29 vT29 tT29blh 150 16 29:=
front93 [] (by decide +kernel)
theorem gT29blh:Back rootT29 tT29blh 60 2 42:=
back93 [4,7,10,12,17,20,22,25,27,29,30,32,35,37,38,39,40,41] (by decide +kernel)
def tT29bhl:Shape:= ⟨6446967820480750934,68399067575346926934,102610895257465113600⟩
theorem fT29bhl:Front rootT29 vT29 tT29bhl 150 30 43:=
front93 [] (by decide +kernel)
theorem gT29bhl:Back rootT29 tT29bhl 60 2 28:=
back93 [5,8,10,12,14,15,17,19,20,21,22,23,24,25,26,27] (by decide +kernel)
def tT29bhhl:Shape:= ⟨2865873228782361600,65786352545819289600,102610895257465113600⟩
theorem fT29bhhl:Front rootT29 vT29 tT29bhhl 150 44 50:=
front93 [] (by decide +kernel)
theorem gT29bhhl:Back rootT29 tT29bhhl 60 2 14:=
back93 [5,8,11] (by decide +kernel)
def tT29bhhhl:Shape:= ⟨1433969331251712000,65786352545819289600,102610895257465113600⟩
theorem fT29bhhhl:Front rootT29 vT29 tT29bhhhl 150 51 53:=
front93 [] (by decide +kernel)
theorem gT29bhhhl:Back rootT29 tT29bhhhl 60 2 7:=
back93 [4,5,6] (by decide +kernel)
def tT29bhhhhlla:Shape:= ⟨979771007352268800,65786352545819289600,102610895257465113600⟩
theorem fT29bhhhhlla:Front rootT29 vT29 tT29bhhhhlla 120 54 54:=
front93 [] (by decide +kernel)
theorem gT29bhhhhlla:Back rootT29 tT29bhhhhlla 60 2 4:=
back93 [] (by decide +kernel)
def tT29bhhhhllb:Shape:= ⟨979771007352268800,33429384490948761600,52469959179716121600⟩
theorem fT29bhhhhllb:Front rootT29 vT29 tT29bhhhhllb 150 54 54:=
front93 [] (by decide +kernel)
theorem gT29bhhhhllb:Back rootT29 tT29bhhhhllb 30 2 4:=
back93 [] (by decide +kernel)
def tT29bhhhhlh:Shape:= ⟨979771007352268800,65786352545819289600,102610895257465113600⟩
theorem fT29bhhhhlh:Front rootT29 vT29 tT29bhhhhlh 150 55 55:=
front93 [] (by decide +kernel)
theorem gT29bhhhhlh:Back rootT29 tT29bhhhhlh 60 2 3:=
back93 [] (by decide +kernel)
def tT29bhhhhh:Shape:= ⟨979771007352268800,65786352545819289600,102610895257465113600⟩
theorem fT29bhhhhh:Front rootT29 vT29 tT29bhhhhh 150 56 56:=
front93 [] (by decide +kernel)
theorem gT29bhhhhh:Back rootT29 tT29bhhhhh 60 2 2:=
back93 [] (by decide +kernel)
theorem checkT29 (ha:Ray a):PairCheck rootT29 vT29 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT29 151 58 z ≤ dot vT29 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 151 at hb
  change x.j + y.j ≤ 58 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT29a :x.j ≤ 29
    · exact pair fT29al gT29al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT29ah gT29ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT29b :x.j ≤ 29
    · by_cases hT29bl :x.j ≤ 15
      · by_cases hT29bll :x.j ≤ 8
        · exact pair fT29blll gT29blll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · exact pair fT29bllh gT29bllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT29blh gT29blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT29bh :x.j ≤ 43
      · exact pair fT29bhl gT29bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · by_cases hT29bhh :x.j ≤ 50
        · exact pair fT29bhhl gT29bhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · by_cases hT29bhhh :x.j ≤ 53
          · exact pair fT29bhhhl gT29bhhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
          · by_cases hT29bhhhh :x.j ≤ 55
            · by_cases hT29bhhhhl :x.j ≤ 54
              · by_cases hT29bhhhhll :x.b ≤ 120
                · exact pair fT29bhhhhlla gT29bhhhhlla hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
                · exact pair fT29bhhhhllb gT29bhhhhllb hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
              · exact pair fT29bhhhhlh gT29bhhhhlh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
            · exact pair fT29bhhhhh gT29bhhhhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT29:Packing rootT29 vT29:=
  ⟨checkT29 (Or.inl rfl),checkT29 (Or.inr (Or.inl rfl)),checkT29 (Or.inr (Or.inr rfl))⟩
def Ybd:Pass86.Tag:=⟨rootT29,vT29,by decide,by decide,packT29⟩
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
def vT30:Shape:= ⟨775410476692817203200,4090614780012434841600,93958046081821900800⟩
def rootT30:Shape:= ⟨139,60,18⟩
def tT30al:Shape:= ⟨12893472024686557867,129795229993571037867,188693906557805277867⟩
theorem fT30al:Front rootT30 vT30 tT30al 90 2 30:=
front93 [9,16] (by decide +kernel)
theorem gT30al:Back rootT30 tT30al 111 2 54:=
back93 [5,8,10,12,14,15,17,19,22,25,28,32,35,38,41,43,45,47,48,50,51,53] (by decide +kernel)
def tT30ah:Shape:= ⟨6446967820480750934,149914469488482662400,232977329059612492800⟩
theorem fT30ah:Front rootT30 vT30 tT30ah 90 31 58:=
front93 [44,51] (by decide +kernel)
theorem gT30ah:Back rootT30 tT30ah 138 2 29:=
back93 [5,8,10,12,14,15,17,19,22,26] (by decide +kernel)
def tT30b:Shape:= ⟨12893472024686557867,78665341832096494934,111802695877152486400⟩
theorem fT30b:Front rootT30 vT30 tT30b 138 2 58:=
front93 [9,16,30,37,44,48,51,53,55] (by decide +kernel)
theorem gT30b:Back rootT30 tT30b 48 2 58:=
back93 [5,9,13,16,23,30,37,44,48,51,53,55,57] (by decide +kernel)
theorem checkT30 (ha:Ray a):PairCheck rootT30 vT30 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT30 139 60 z ≤ dot vT30 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 139 at hb
  change x.j + y.j ≤ 60 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT30a :x.j ≤ 30
    · exact pair fT30al gT30al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT30ah gT30ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fT30b gT30b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT30:Packing rootT30 vT30:=
  ⟨checkT30 (Or.inl rfl),checkT30 (Or.inr (Or.inl rfl)),checkT30 (Or.inr (Or.inr rfl))⟩
def Ybe:Pass86.Tag:=⟨rootT30,vT30,by decide,by decide,packT30⟩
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
def vT31:Shape:= ⟨722190554768511590400,3896227053710699673600,47818784146778726400⟩
def rootT31:Shape:= ⟨137,58,18⟩
def tT31al:Shape:= ⟨12177185803092841412,126470618958999064095,184507757517788467200⟩
theorem fT31al:Front rootT31 vT31 tT31al 90 2 29:=
front93 [8,15] (by decide +kernel)
theorem gT31al:Back rootT31 tT31al 109 2 53:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,44,47,50] (by decide +kernel)
def tT31ah:Shape:= ⟨6446967820480750934,147757338284824627200,229634599987762560000⟩
theorem fT31ah:Front rootT31 vT31 tT31ah 90 30 56:=
front93 [36,43,50,53] (by decide +kernel)
theorem gT31ah:Back rootT31 tT31ah 136 2 28:=
back93 [5,8,10,12,14,15,17,19,22,25,26,27] (by decide +kernel)
def tT31blll:Shape:= ⟨11460900703220025600,70125259891088832000,99723819503891059200⟩
theorem fT31blll:Front rootT31 vT31 tT31blll 136 2 8:=
front93 [] (by decide +kernel)
theorem gT31blll:Back rootT31 tT31blll 46 2 48:=
back93 [4,7,10,13,19,25,31,37,43,46,47] (by decide +kernel)
def tT31bllh:Shape:= ⟨11460900703220025600,70125259891088832000,99723819503891059200⟩
theorem fT31bllh:Front rootT31 vT31 tT31bllh 136 9 15:=
front93 [] (by decide +kernel)
theorem gT31bllh:Back rootT31 tT31bllh 46 2 49:=
back93 [4,7,10,13,19,25,31,37,43,46,47,48] (by decide +kernel)
def tT31blh:Shape:= ⟨10028334830112153600,62224399952259861943,88611184423272949029⟩
theorem fT31blh:Front rootT31 vT31 tT31blh 136 16 29:=
front93 [] (by decide +kernel)
theorem gT31blh:Back rootT31 tT31blh 46 2 42:=
back93 [4,7,10,12,17,20,22,25,27,32,35,37,38,39,40,41] (by decide +kernel)
def tT31bhl:Shape:= ⟨6446967820480750934,55096523298272802134,79907062930745582934⟩
theorem fT31bhl:Front rootT31 vT31 tT31bhl 136 30 43:=
front93 [] (by decide +kernel)
theorem gT31bhl:Back rootT31 tT31bhl 46 2 28:=
back93 [5,8,10,12,14,15,17,19,20,21,22,23,24,25,26,27] (by decide +kernel)
def tT31bhh:Shape:= ⟨2865873228782361600,50686434120213043200,79211791754515584000⟩
theorem fT31bhh:Front rootT31 vT31 tT31bhh 136 44 56:=
front93 [50,53] (by decide +kernel)
theorem gT31bhh:Back rootT31 tT31bhh 46 2 14:=
back93 [5,8,11] (by decide +kernel)
theorem checkT31 (ha:Ray a):PairCheck rootT31 vT31 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT31 137 58 z ≤ dot vT31 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 137 at hb
  change x.j + y.j ≤ 58 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT31a :x.j ≤ 29
    · exact pair fT31al gT31al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT31ah gT31ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT31b :x.j ≤ 29
    · by_cases hT31bl :x.j ≤ 15
      · by_cases hT31bll :x.j ≤ 8
        · exact pair fT31blll gT31blll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · exact pair fT31bllh gT31bllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT31blh gT31blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT31bh :x.j ≤ 43
      · exact pair fT31bhl gT31bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT31bhh gT31bhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT31:Packing rootT31 vT31:=
  ⟨checkT31 (Or.inl rfl),checkT31 (Or.inr (Or.inl rfl)),checkT31 (Or.inr (Or.inr rfl))⟩
def Ybf:Pass86.Tag:=⟨rootT31,vT31,by decide,by decide,packT31⟩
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
def vT32:Shape:= ⟨722190554768511590400,3948557781599384832000,48411579185010892800⟩
def rootT32:Shape:= ⟨139,58,18⟩
def tT32al:Shape:= ⟨12177185803092841412,127423096470207319342,186179122053713433600⟩
theorem fT32al:Front rootT32 vT32 tT32al 90 2 29:=
front93 [8,15] (by decide +kernel)
theorem gT32al:Back rootT32 tT32al 110 2 53:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,44,47,50] (by decide +kernel)
def tT32ah:Shape:= ⟨6446967820480750934,149914469488482662400,232977329059612492800⟩
theorem fT32ah:Front rootT32 vT32 tT32ah 90 30 56:=
front93 [36,43,50,53] (by decide +kernel)
theorem gT32ah:Back rootT32 tT32ah 138 2 28:=
back93 [5,8,10,12,14,15,17,19,22,25,26,27] (by decide +kernel)
def tT32blll:Shape:= ⟨11460900703220025600,70125259891088832000,99723819503891059200⟩
theorem fT32blll:Front rootT32 vT32 tT32blll 138 2 8:=
front93 [] (by decide +kernel)
theorem gT32blll:Back rootT32 tT32blll 48 2 48:=
back93 [4,7,10,13,19,25,31,37,40,43,46,47] (by decide +kernel)
def tT32bllh:Shape:= ⟨11460900703220025600,70125259891088832000,99723819503891059200⟩
theorem fT32bllh:Front rootT32 vT32 tT32bllh 138 9 15:=
front93 [] (by decide +kernel)
theorem gT32bllh:Back rootT32 tT32bllh 48 2 49:=
back93 [4,7,10,13,19,25,31,37,40,43,46,47,48] (by decide +kernel)
def tT32blh:Shape:= ⟨10028334830112153600,64128248082130812343,91476366055309132800⟩
theorem fT32blh:Front rootT32 vT32 tT32blh 138 16 29:=
front93 [] (by decide +kernel)
theorem gT32blh:Back rootT32 tT32blh 48 2 42:=
back93 [4,7,10,12,17,20,22,25,27,32,35,37,38,39,40,41] (by decide +kernel)
def tT32bhl:Shape:= ⟨6446967820480750934,56996886766426248534,82772245035333154134⟩
theorem fT32bhl:Front rootT32 vT32 tT32bhl 138 30 43:=
front93 [] (by decide +kernel)
theorem gT32bhl:Back rootT32 tT32bhl 48 2 28:=
back93 [5,8,10,12,14,15,17,19,20,21,22,23,24,25,26,27] (by decide +kernel)
def tT32bhh:Shape:= ⟨2865873228782361600,52843565323871078400,82554520826365516800⟩
theorem fT32bhh:Front rootT32 vT32 tT32bhh 138 44 56:=
front93 [50,53] (by decide +kernel)
theorem gT32bhh:Back rootT32 tT32bhh 48 2 14:=
back93 [5,8,11] (by decide +kernel)
theorem checkT32 (ha:Ray a):PairCheck rootT32 vT32 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT32 139 58 z ≤ dot vT32 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 139 at hb
  change x.j + y.j ≤ 58 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT32a :x.j ≤ 29
    · exact pair fT32al gT32al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT32ah gT32ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT32b :x.j ≤ 29
    · by_cases hT32bl :x.j ≤ 15
      · by_cases hT32bll :x.j ≤ 8
        · exact pair fT32blll gT32blll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · exact pair fT32bllh gT32bllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT32blh gT32blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT32bh :x.j ≤ 43
      · exact pair fT32bhl gT32bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT32bhh gT32bhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT32:Packing rootT32 vT32:=
  ⟨checkT32 (Or.inl rfl),checkT32 (Or.inr (Or.inl rfl)),checkT32 (Or.inr (Or.inr rfl))⟩
def Ybg:Pass86.Tag:=⟨rootT32,vT32,by decide,by decide,packT32⟩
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
def vT33:Shape:= ⟨775410476692817203200,4171778453952323942400,95440034662917120000⟩
def rootT33:Shape:= ⟨142,60,18⟩
def tT33al:Shape:= ⟨12893472024686557867,131700471988128989867,191559088000820906667⟩
theorem fT33al:Front rootT33 vT33 tT33al 90 2 30:=
front93 [9,16] (by decide +kernel)
theorem gT33al:Back rootT33 tT33al 113 2 54:=
back93 [5,8,10,12,14,15,17,19,22,25,28,32,35,38,41,43,45,47,48,50,51,53] (by decide +kernel)
def tT33ah:Shape:= ⟨6446967820480750934,153150166293969715200,237991422667387392000⟩
theorem fT33ah:Front rootT33 vT33 tT33ah 90 31 58:=
front93 [44,51] (by decide +kernel)
theorem gT33ah:Back rootT33 tT33ah 141 2 29:=
back93 [5,8,10,12,14,15,17,19,22,26] (by decide +kernel)
def tT33b:Shape:= ⟨12893472024686557867,78665341832096494934,111802695877152486400⟩
theorem fT33b:Front rootT33 vT33 tT33b 141 2 58:=
front93 [9,16,30,37,44,48,51,53,55] (by decide +kernel)
theorem gT33b:Back rootT33 tT33b 51 2 58:=
back93 [5,7,9,13,16,23,30,37,44,48,51,53,55,57] (by decide +kernel)
theorem checkT33 (ha:Ray a):PairCheck rootT33 vT33 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT33 142 60 z ≤ dot vT33 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 142 at hb
  change x.j + y.j ≤ 60 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT33a :x.j ≤ 30
    · exact pair fT33al gT33al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT33ah gT33ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fT33b gT33b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT33:Packing rootT33 vT33:=
  ⟨checkT33 (Or.inl rfl),checkT33 (Or.inr (Or.inl rfl)),checkT33 (Or.inr (Or.inr rfl))⟩
def Ybh:Pass86.Tag:=⟨rootT33,vT33,by decide,by decide,packT33⟩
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
def vT34:Shape:= ⟨775410476692817203200,4063560222032471808000,93464049888123494400⟩
def rootT34:Shape:= ⟨138,60,18⟩
def tT34al:Shape:= ⟨12893472024686557867,129795229993571037867,188693906557805277867⟩
theorem fT34al:Front rootT34 vT34 tT34al 90 2 30:=
front93 [9,16] (by decide +kernel)
theorem gT34al:Back rootT34 tT34al 111 2 54:=
back93 [5,8,10,12,14,15,17,19,22,25,28,32,35,38,41,43,45,47,48,50,51,53] (by decide +kernel)
def tT34ah:Shape:= ⟨6446967820480750934,148835903886653644800,231305964523687526400⟩
theorem fT34ah:Front rootT34 vT34 tT34ah 90 31 58:=
front93 [37,44,51] (by decide +kernel)
theorem gT34ah:Back rootT34 tT34ah 137 2 29:=
back93 [5,8,10,12,14,15,17,19,22,26] (by decide +kernel)
def tT34b:Shape:= ⟨12893472024686557867,78665341832096494934,111802695877152486400⟩
theorem fT34b:Front rootT34 vT34 tT34b 137 2 58:=
front93 [9,16,30,37,44,48,51,53,55] (by decide +kernel)
theorem gT34b:Back rootT34 tT34b 47 2 58:=
back93 [5,9,16,23,30,37,44,48,51,53,55,57] (by decide +kernel)
theorem checkT34 (ha:Ray a):PairCheck rootT34 vT34 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT34 138 60 z ≤ dot vT34 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 138 at hb
  change x.j + y.j ≤ 60 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT34a :x.j ≤ 30
    · exact pair fT34al gT34al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT34ah gT34ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fT34b gT34b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT34:Packing rootT34 vT34:=
  ⟨checkT34 (Or.inl rfl),checkT34 (Or.inr (Or.inl rfl)),checkT34 (Or.inr (Or.inr rfl))⟩
def Ybi:Pass86.Tag:=⟨rootT34,vT34,by decide,by decide,packT34⟩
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
def vT35:Shape:= ⟨722190554768511590400,4000888509488069990400,49004374223243059200⟩
def rootT35:Shape:= ⟨141,58,18⟩
def tT35al:Shape:= ⟨12177185803092841412,128375573981415574589,187850486589638400000⟩
theorem fT35al:Front rootT35 vT35 tT35al 90 2 29:=
front93 [8,15] (by decide +kernel)
theorem gT35al:Back rootT35 tT35al 111 2 53:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,44,47,50] (by decide +kernel)
def tT35ah:Shape:= ⟨6446967820480750934,152071600692140697600,236320058131462425600⟩
theorem fT35ah:Front rootT35 vT35 tT35ah 90 30 56:=
front93 [36,43,50,53] (by decide +kernel)
theorem gT35ah:Back rootT35 tT35ah 140 2 28:=
back93 [5,8,10,12,14,15,17,19,22,25,26,27] (by decide +kernel)
def tT35blll:Shape:= ⟨11460900703220025600,70125259891088832000,99723819503891059200⟩
theorem fT35blll:Front rootT35 vT35 tT35blll 140 2 8:=
front93 [] (by decide +kernel)
theorem gT35blll:Back rootT35 tT35blll 50 2 49:=
back93 [4,7,10,13,16,19,22,25,28,31,34,37,40,43,46,47,48] (by decide +kernel)
def tT35bllh:Shape:= ⟨11460900703220025600,70125259891088832000,99723819503891059200⟩
theorem fT35bllh:Front rootT35 vT35 tT35bllh 140 9 15:=
front93 [] (by decide +kernel)
theorem gT35bllh:Back rootT35 tT35bllh 50 2 49:=
back93 [4,7,10,13,16,19,22,25,28,31,34,37,40,43,46,47,48] (by decide +kernel)
def tT35blh:Shape:= ⟨10028334830112153600,66032096212001762743,94341547687345316572⟩
theorem fT35blh:Front rootT35 vT35 tT35blh 140 16 29:=
front93 [] (by decide +kernel)
theorem gT35blh:Back rootT35 tT35blh 50 2 42:=
back93 [4,7,10,12,17,20,22,25,27,32,35,37,38,39,40,41] (by decide +kernel)
def tT35bhl:Shape:= ⟨6446967820480750934,58897250234579694934,85897249898215449600⟩
theorem fT35bhl:Front rootT35 vT35 tT35bhl 140 30 43:=
front93 [] (by decide +kernel)
theorem gT35bhl:Back rootT35 tT35bhl 50 2 28:=
back93 [5,8,10,12,14,15,17,19,20,21,22,23,24,25,26,27] (by decide +kernel)
def tT35bhhl:Shape:= ⟨2865873228782361600,55000696527529113600,85897249898215449600⟩
theorem fT35bhhl:Front rootT35 vT35 tT35bhhl 140 44 50:=
front93 [] (by decide +kernel)
theorem gT35bhhl:Back rootT35 tT35bhhl 50 2 14:=
back93 [5,8,11] (by decide +kernel)
def tT35bhhhl:Shape:= ⟨1433969331251712000,55000696527529113600,85897249898215449600⟩
theorem fT35bhhhl:Front rootT35 vT35 tT35bhhhl 140 51 53:=
front93 [] (by decide +kernel)
theorem gT35bhhhl:Back rootT35 tT35bhhhl 50 2 7:=
back93 [4,5,6] (by decide +kernel)
def tT35bhhhhlla:Shape:= ⟨979771007352268800,55000696527529113600,85897249898215449600⟩
theorem fT35bhhhhlla:Front rootT35 vT35 tT35bhhhhlla 115 54 54:=
front93 [] (by decide +kernel)
theorem gT35bhhhhlla:Back rootT35 tT35bhhhhlla 50 2 4:=
back93 [] (by decide +kernel)
def tT35bhhhhllb:Shape:= ⟨979771007352268800,28036556481803673600,44113136500091289600⟩
theorem fT35bhhhhllb:Front rootT35 vT35 tT35bhhhhllb 140 54 54:=
front93 [] (by decide +kernel)
theorem gT35bhhhhllb:Back rootT35 tT35bhhhhllb 25 2 4:=
back93 [] (by decide +kernel)
def tT35bhhhhlh:Shape:= ⟨979771007352268800,55000696527529113600,85897249898215449600⟩
theorem fT35bhhhhlh:Front rootT35 vT35 tT35bhhhhlh 140 55 55:=
front93 [] (by decide +kernel)
theorem gT35bhhhhlh:Back rootT35 tT35bhhhhlh 50 2 3:=
back93 [] (by decide +kernel)
def tT35bhhhhh:Shape:= ⟨979771007352268800,55000696527529113600,85897249898215449600⟩
theorem fT35bhhhhh:Front rootT35 vT35 tT35bhhhhh 140 56 56:=
front93 [] (by decide +kernel)
theorem gT35bhhhhh:Back rootT35 tT35bhhhhh 50 2 2:=
back93 [] (by decide +kernel)
theorem checkT35 (ha:Ray a):PairCheck rootT35 vT35 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT35 141 58 z ≤ dot vT35 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 141 at hb
  change x.j + y.j ≤ 58 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT35a :x.j ≤ 29
    · exact pair fT35al gT35al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT35ah gT35ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT35b :x.j ≤ 29
    · by_cases hT35bl :x.j ≤ 15
      · by_cases hT35bll :x.j ≤ 8
        · exact pair fT35blll gT35blll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · exact pair fT35bllh gT35bllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT35blh gT35blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT35bh :x.j ≤ 43
      · exact pair fT35bhl gT35bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · by_cases hT35bhh :x.j ≤ 50
        · exact pair fT35bhhl gT35bhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · by_cases hT35bhhh :x.j ≤ 53
          · exact pair fT35bhhhl gT35bhhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
          · by_cases hT35bhhhh :x.j ≤ 55
            · by_cases hT35bhhhhl :x.j ≤ 54
              · by_cases hT35bhhhhll :x.b ≤ 115
                · exact pair fT35bhhhhlla gT35bhhhhlla hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
                · exact pair fT35bhhhhllb gT35bhhhhllb hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
              · exact pair fT35bhhhhlh gT35bhhhhlh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
            · exact pair fT35bhhhhh gT35bhhhhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT35:Packing rootT35 vT35:=
  ⟨checkT35 (Or.inl rfl),checkT35 (Or.inr (Or.inl rfl)),checkT35 (Or.inr (Or.inr rfl))⟩
def Ybj:Pass86.Tag:=⟨rootT35,vT35,by decide,by decide,packT35⟩
end
end Koala6979.Solve12.Packs
