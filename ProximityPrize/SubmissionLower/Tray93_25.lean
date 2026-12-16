import ProximityPrize.SubmissionLower.Tray93_17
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
def vT225:Shape:= ⟨775410476692817203200,4388214917792028211200,99392004212504371200⟩
def rootT225:Shape:= ⟨150,60,18⟩
def tT225al:Shape:= ⟨12893472024686557867,135510955977244893867,197878673805188198400⟩
theorem fT225al:Front rootT225 vT225 tT225al 90 2 30:=
front93 [9,16] (by decide +kernel)
theorem gT225al:Back rootT225 tT225al 117 2 54:=
back93 [5,8,10,12,14,15,17,19,22,25,28,32,35,38,41,43,45,47,48,50,51,53] (by decide +kernel)
def tT225ah:Shape:= ⟨6446967820480750934,161778691108601856000,251362338954787123200⟩
theorem fT225ah:Front rootT225 vT225 tT225ah 90 31 58:=
front93 [44,51] (by decide +kernel)
theorem gT225ah:Back rootT225 tT225ah 149 2 29:=
back93 [5,8,10,12,14,15,17,19,22,26] (by decide +kernel)
def tT225b:Shape:= ⟨12893472024686557867,80258938135064285867,114199189039398929067⟩
theorem fT225b:Front rootT225 vT225 tT225b 149 2 58:=
front93 [9,16,30,37,44,48,51,53,55] (by decide +kernel)
theorem gT225b:Back rootT225 tT225b 59 2 58:=
back93 [5,7,9,13,16,20,23,27,30,34,37,41,44,46,48,50,51,53,55,57] (by decide +kernel)
theorem checkT225 (ha:Ray a):PairCheck rootT225 vT225 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT225 150 60 z ≤ dot vT225 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 150 at hb
  change x.j + y.j ≤ 60 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT225a :x.j ≤ 30
    · exact pair fT225al gT225al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT225ah gT225ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fT225b gT225b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT225:Packing rootT225 vT225:=
  ⟨checkT225 (Or.inl rfl),checkT225 (Or.inr (Or.inl rfl)),checkT225 (Or.inr (Or.inr rfl))⟩
def Yir:Pass86.Tag:=⟨rootT225,vT225,by decide,by decide,packT225⟩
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
def vT226:Shape:= ⟨573201118408555008000,3761975280306515558400,52561144452636057600⟩
def rootT226:Shape:= ⟨151,52,16⟩
def tT226all:Shape:= ⟨9312054722513675816,105535891905689277047,157765924942989004800⟩
theorem fT226all:Front rootT226 vT226 tT226all 90 2 14:=
front93 [] (by decide +kernel)
theorem gT226all:Back rootT226 tT226all 93 2 39:=
back93 [4,5,6,8,9,11,14,16,20,23,25,28,30,32,33,35,37,38] (by decide +kernel)
def tT226alh:Shape:= ⟨8595777129542272000,121227297085978240000,187850486589638400000⟩
theorem fT226alh:Front rootT226 vT226 tT226alh 90 15 26:=
front93 [] (by decide +kernel)
theorem gT226alh:Back rootT226 tT226alh 111 2 37:=
back93 [4,5,6,8,10,13,15,17,19,22,24,26,28,29,30,31,32,33,35] (by decide +kernel)
def tT226ah:Shape:= ⟨5730710763630451200,159621559904943820800,248019609882937190400⟩
theorem fT226ah:Front rootT226 vT226 tT226ah 90 27 50:=
front93 [38,44,47] (by decide +kernel)
theorem gT226ah:Back rootT226 tT226ah 147 2 25:=
back93 [4,5,6,7,10,13,16,19,22,23,24] (by decide +kernel)
def tT226blllll:Shape:= ⟨10744616949412290560,76969472086994247680,110408485357589043200⟩
theorem fT226blllll:Front rootT226 vT226 tT226blllll 150 2 3:=
front93 [] (by decide +kernel)
theorem gT226blllll:Back rootT226 tT226blllll 60 2 47:=
back93 [4,7,10,13,16,19,22,24,27,30,33,35,36,38,39,41,42,44,45] (by decide +kernel)
def tT226bllllh:Shape:= ⟨11460900703220025600,78385297569213696000,112149553468863590400⟩
theorem fT226bllllh:Front rootT226 vT226 tT226bllllh 150 4 5:=
front93 [] (by decide +kernel)
theorem gT226bllllh:Back rootT226 tT226bllllh 60 2 48:=
back93 [4,7,10,13,16,19,22,25,28,31,34,37,40,43,44,45,46,47] (by decide +kernel)
def tT226blllh:Shape:= ⟨10744616949412290560,76969472086994247680,110408485357589043200⟩
theorem fT226blllh:Front rootT226 vT226 tT226blllh 150 6 8:=
front93 [] (by decide +kernel)
theorem gT226blllh:Back rootT226 tT226blllh 60 2 46:=
back93 [4,7,10,13,16,19,22,24,27,30,35,38,41,44] (by decide +kernel)
def tT226bllh:Shape:= ⟨10028334830112153600,75551336861356514743,108667455847526235429⟩
theorem fT226bllh:Front rootT226 vT226 tT226bllh 150 9 14:=
front93 [] (by decide +kernel)
theorem gT226bllh:Back rootT226 tT226bllh 60 2 43:=
back93 [4,7,10,12,17,20,22,25,28,31,33,35,36,38,41] (by decide +kernel)
def tT226blh:Shape:= ⟨8595777129542272000,72705827436407910400,105185551232247577600⟩
theorem fT226blh:Front rootT226 vT226 tT226blh 150 15 26:=
front93 [] (by decide +kernel)
theorem gT226blh:Back rootT226 tT226blh 60 2 37:=
back93 [4,5,6,8,10,13,15,17,19,22,24,26,28,29,30,31,32,33,35] (by decide +kernel)
def tT226bhl:Shape:= ⟨5730710763630451200,66945516283962163200,102610895257465113600⟩
theorem fT226bhl:Front rootT226 vT226 tT226bhl 150 27 38:=
front93 [] (by decide +kernel)
theorem gT226bhl:Back rootT226 tT226bhl 60 2 25:=
back93 [4,5,6,7,10,13,16,17,18,19,20,21,22,23,24] (by decide +kernel)
def tT226bhhl:Shape:= ⟨2865873228782361600,65786352545819289600,102610895257465113600⟩
theorem fT226bhhl:Front rootT226 vT226 tT226bhhl 150 39 44:=
front93 [] (by decide +kernel)
theorem gT226bhhl:Back rootT226 tT226bhhl 60 2 13:=
back93 [4,5,6,7,8,9,10,11,12] (by decide +kernel)
def tT226bhhhl:Shape:= ⟨1433969331251712000,65786352545819289600,102610895257465113600⟩
theorem fT226bhhhl:Front rootT226 vT226 tT226bhhhl 150 45 47:=
front93 [] (by decide +kernel)
theorem gT226bhhhl:Back rootT226 tT226bhhhl 60 2 7:=
back93 [4,5,6] (by decide +kernel)
def tT226bhhhhlla:Shape:= ⟨979771007352268800,65786352545819289600,102610895257465113600⟩
theorem fT226bhhhhlla:Front rootT226 vT226 tT226bhhhhlla 120 48 48:=
front93 [] (by decide +kernel)
theorem gT226bhhhhlla:Back rootT226 tT226bhhhhlla 60 2 4:=
back93 [] (by decide +kernel)
def tT226bhhhhllb:Shape:= ⟨979771007352268800,33429384490948761600,52469959179716121600⟩
theorem fT226bhhhhllb:Front rootT226 vT226 tT226bhhhhllb 150 48 48:=
front93 [] (by decide +kernel)
theorem gT226bhhhhllb:Back rootT226 tT226bhhhhllb 30 2 4:=
back93 [] (by decide +kernel)
def tT226bhhhhlh:Shape:= ⟨979771007352268800,65786352545819289600,102610895257465113600⟩
theorem fT226bhhhhlh:Front rootT226 vT226 tT226bhhhhlh 150 49 49:=
front93 [] (by decide +kernel)
theorem gT226bhhhhlh:Back rootT226 tT226bhhhhlh 60 2 3:=
back93 [] (by decide +kernel)
def tT226bhhhhh:Shape:= ⟨979771007352268800,65786352545819289600,102610895257465113600⟩
theorem fT226bhhhhh:Front rootT226 vT226 tT226bhhhhh 150 50 50:=
front93 [] (by decide +kernel)
theorem gT226bhhhhh:Back rootT226 tT226bhhhhh 60 2 2:=
back93 [] (by decide +kernel)
theorem checkT226 (ha:Ray a):PairCheck rootT226 vT226 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT226 151 52 z ≤ dot vT226 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 151 at hb
  change x.j + y.j ≤ 52 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT226a :x.j ≤ 26
    · by_cases hT226al :x.j ≤ 14
      · exact pair fT226all gT226all hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT226alh gT226alh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT226ah gT226ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT226b :x.j ≤ 26
    · by_cases hT226bl :x.j ≤ 14
      · by_cases hT226bll :x.j ≤ 8
        · by_cases hT226blll :x.j ≤ 5
          · by_cases hT226bllll :x.j ≤ 3
            · exact pair fT226blllll gT226blllll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
            · exact pair fT226bllllh gT226bllllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
          · exact pair fT226blllh gT226blllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · exact pair fT226bllh gT226bllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT226blh gT226blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT226bh :x.j ≤ 38
      · exact pair fT226bhl gT226bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · by_cases hT226bhh :x.j ≤ 44
        · exact pair fT226bhhl gT226bhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · by_cases hT226bhhh :x.j ≤ 47
          · exact pair fT226bhhhl gT226bhhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
          · by_cases hT226bhhhh :x.j ≤ 49
            · by_cases hT226bhhhhl :x.j ≤ 48
              · by_cases hT226bhhhhll :x.b ≤ 120
                · exact pair fT226bhhhhlla gT226bhhhhlla hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
                · exact pair fT226bhhhhllb gT226bhhhhllb hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
              · exact pair fT226bhhhhlh gT226bhhhhlh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
            · exact pair fT226bhhhhh gT226bhhhhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT226:Packing rootT226 vT226:=
  ⟨checkT226 (Or.inl rfl),checkT226 (Or.inr (Or.inl rfl)),checkT226 (Or.inr (Or.inr rfl))⟩
def Yis:Pass86.Tag:=⟨rootT226,vT226,by decide,by decide,packT226⟩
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
def vT227:Shape:= ⟨748578217221759283200,4365849221077253990400,74963880878957107200⟩
def rootT227:Shape:= ⟨152,59,18⟩
def tT227al:Shape:= ⟨12177185803092841412,133137961537456850824,196207309269263232000⟩
theorem fT227al:Front rootT227 vT227 tT227al 90 2 29:=
front93 [15] (by decide +kernel)
theorem gT227al:Back rootT227 tT227al 116 2 53:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,44,47,50] (by decide +kernel)
def tT227ah:Shape:= ⟨6446967820480750934,163935822312259891200,254705068026637056000⟩
theorem fT227ah:Front rootT227 vT227 tT227ah 90 30 57:=
front93 [43,50] (by decide +kernel)
theorem gT227ah:Back rootT227 tT227ah 151 2 29:=
back93 [5,8,10,12,14,15,17,19,22,26] (by decide +kernel)
def tT227bl:Shape:= ⟨12893472024686557867,82164180129622237867,117064370482414557867⟩
theorem fT227bl:Front rootT227 vT227 tT227bl 151 2 29:=
front93 [8,15] (by decide +kernel)
theorem gT227bl:Back rootT227 tT227bl 61 2 57:=
back93 [5,8,10,12,15,19,22,26,29,33,36,40,43,47,50,52,53,54] (by decide +kernel)
def tT227bh:Shape:= ⟨6446967820480750934,69349249309423650134,104282259793390080000⟩
theorem fT227bh:Front rootT227 vT227 tT227bh 151 30 57:=
front93 [43,50,52,53,54] (by decide +kernel)
theorem gT227bh:Back rootT227 tT227bh 61 2 29:=
back93 [5,8,10,12,14,15,17,19,20,21,22,23,24,26] (by decide +kernel)
theorem checkT227 (ha:Ray a):PairCheck rootT227 vT227 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT227 152 59 z ≤ dot vT227 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 152 at hb
  change x.j + y.j ≤ 59 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT227a :x.j ≤ 29
    · exact pair fT227al gT227al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT227ah gT227ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT227b :x.j ≤ 29
    · exact pair fT227bl gT227bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT227bh gT227bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT227:Packing rootT227 vT227:=
  ⟨checkT227 (Or.inl rfl),checkT227 (Or.inr (Or.inl rfl)),checkT227 (Or.inr (Or.inr rfl))⟩
def Yit:Pass86.Tag:=⟨rootT227,vT227,by decide,by decide,packT227⟩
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
def vT228:Shape:= ⟨670502023064976384000,4187923969768578201600,76544668304586086400⟩
def rootT228:Shape:= ⟨155,56,17⟩
def tT228al:Shape:= ⟨12177185803092841412,133137961537456850824,196207309269263232000⟩
theorem fT228al:Front rootT228 vT228 tT228al 90 2 28:=
front93 [8,15] (by decide +kernel)
theorem gT228al:Back rootT228 tT228al 116 2 52:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,43,44,45,46,47,48,49,50,51] (by decide +kernel)
def tT228ah:Shape:= ⟨6446967820480750934,167171519117746944000,259719161634411955200⟩
theorem fT228ah:Front rootT228 vT228 tT228ah 90 29 54:=
front93 [41,48] (by decide +kernel)
theorem gT228ah:Back rootT228 tT228ah 154 2 27:=
back93 [5,8,11,14,16,18,20,21,23,24,26] (by decide +kernel)
def tT228bl:Shape:= ⟨12177185803092841412,83609130954627577977,119621016333234585600⟩
theorem fT228bl:Front rootT228 vT228 tT228bl 154 2 28:=
front93 [8,15] (by decide +kernel)
theorem gT228bl:Back rootT228 tT228bl 64 2 54:=
back93 [5,8,10,12,15,19,22,25,28,32,35,38,41,43,45,47,48,50,51] (by decide +kernel)
def tT228bh:Shape:= ⟨6446967820480750934,72199794511653819734,109296353401164979200⟩
theorem fT228bh:Front rootT228 vT228 tT228bh 154 29 54:=
front93 [41,45,48,50,51] (by decide +kernel)
theorem gT228bh:Back rootT228 tT228bh 64 2 27:=
back93 [5,8,11,14,16,18,20,21,23,24,26] (by decide +kernel)
theorem checkT228 (ha:Ray a):PairCheck rootT228 vT228 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT228 155 56 z ≤ dot vT228 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 155 at hb
  change x.j + y.j ≤ 56 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT228a :x.j ≤ 28
    · exact pair fT228al gT228al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT228ah gT228ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT228b :x.j ≤ 28
    · exact pair fT228bl gT228bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT228bh gT228bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT228:Packing rootT228 vT228:=
  ⟨checkT228 (Or.inl rfl),checkT228 (Or.inr (Or.inl rfl)),checkT228 (Or.inr (Or.inr rfl))⟩
def Yiu:Pass86.Tag:=⟨rootT228,vT228,by decide,by decide,packT228⟩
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
def vT229:Shape:= ⟨803131929706738176000,3467178447884725248000,40408846168876646400⟩
def rootT229:Shape:= ⟨113,61,19⟩
def tT229al:Shape:= ⟨12893472024686557867,117411157028944349867,170070227178203690667⟩
theorem fT229al:Front rootT229 vT229 tT229al 90 2 30:=
front93 [9,16,23] (by decide +kernel)
theorem gT229al:Back rootT229 tT229al 98 2 54:=
back93 [5,8,10,12,14,15,19,22,25,28,32,35,38,41,43,45,47,48,50,51,53] (by decide +kernel)
def tT229ahl:Shape:= ⟨7163232505033175040,121871763840928204800,189521851125563366400⟩
theorem fT229ahl:Front rootT229 vT229 tT229ahl 90 31 45:=
front93 [38] (by decide +kernel)
theorem gT229ahl:Back rootT229 tT229ahl 112 2 30:=
back93 [5,7,9,11,13,16,20,23,25,26,27,29] (by decide +kernel)
def tT229ahh:Shape:= ⟨3582031125505044480,121871763840928204800,189521851125563366400⟩
theorem fT229ahh:Front rootT229 vT229 tT229ahh 90 46 59:=
front93 [52,56] (by decide +kernel)
theorem gT229ahh:Back rootT229 tT229ahh 112 2 15:=
back93 [5,8,10,12,14] (by decide +kernel)
def tT229bll:Shape:= ⟨11460900703220025600,70125259891088832000,99723819503891059200⟩
theorem fT229bll:Front rootT229 vT229 tT229bll 112 2 16:=
front93 [] (by decide +kernel)
theorem gT229bll:Back rootT229 tT229bll 22 2 48:=
back93 [4,7,13,25,31,37,43,46,47] (by decide +kernel)
def tT229blh:Shape:= ⟨10028334830112153600,61582204858213346743,87644755305081940115⟩
theorem fT229blh:Front rootT229 vT229 tT229blh 112 17 30:=
front93 [] (by decide +kernel)
theorem gT229blh:Back rootT229 tT229blh 22 2 44:=
back93 [4,7,12,23,29,34,37,39,41,42] (by decide +kernel)
def tT229bhl:Shape:= ⟨7163232505033175040,44480040096376135680,63485612649506165760⟩
theorem fT229bhl:Front rootT229 vT229 tT229bhl 112 31 45:=
front93 [] (by decide +kernel)
theorem gT229bhl:Back rootT229 tT229bhl 22 2 30:=
back93 [5,9,16,23,25,27,29] (by decide +kernel)
def tT229bhh:Shape:= ⟨3582031125505044480,26496918086165422080,39099042892316390400⟩
theorem fT229bhh:Front rootT229 vT229 tT229bhh 112 46 59:=
front93 [52,56] (by decide +kernel)
theorem gT229bhh:Back rootT229 tT229bhh 22 2 15:=
back93 [5,8,10,11,12,14] (by decide +kernel)
theorem checkT229 (ha:Ray a):PairCheck rootT229 vT229 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT229 113 61 z ≤ dot vT229 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 113 at hb
  change x.j + y.j ≤ 61 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT229a :x.j ≤ 30
    · exact pair fT229al gT229al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT229ah :x.j ≤ 45
      · exact pair fT229ahl gT229ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT229ahh gT229ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT229b :x.j ≤ 30
    · by_cases hT229bl :x.j ≤ 16
      · exact pair fT229bll gT229bll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT229blh gT229blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT229bh :x.j ≤ 45
      · exact pair fT229bhl gT229bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT229bhh gT229bhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT229:Packing rootT229 vT229:=
  ⟨checkT229 (Or.inl rfl),checkT229 (Or.inr (Or.inl rfl)),checkT229 (Or.inr (Or.inr rfl))⟩
def Yiv:Pass86.Tag:=⟨rootT229,vT229,by decide,by decide,packT229⟩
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
def vT230:Shape:= ⟨527242948267907174400,3343881113274875443200,71407109171291904000⟩
def rootT230:Shape:= ⟨140,50,15⟩
def tT230al:Shape:= ⟨10744616949412290560,118863330451089367040,176150934838163635200⟩
theorem fT230al:Front rootT230 vT230 tT230al 90 2 25:=
front93 [7,13] (by decide +kernel)
theorem gT230al:Back rootT230 tT230al 104 2 48:=
back93 [4,5,6,7,10,13,16,19,22,25,28,31,34,37,38,39,40,41,42,43,44,45,46] (by decide +kernel)
def tT230ah:Shape:= ⟨5730710763630451200,150993035090311680000,234648693595537459200⟩
theorem fT230ah:Front rootT230 vT230 tT230ah 90 26 48:=
front93 [31,37,43] (by decide +kernel)
theorem gT230ah:Back rootT230 tT230ah 139 2 24:=
back93 [4,5,6,7,10,13,16,19,22,23] (by decide +kernel)
def tT230bl:Shape:= ⟨10744616949412290560,66496007495970467840,94649986693273948160⟩
theorem fT230bl:Front rootT230 vT230 tT230bl 139 2 25:=
front93 [7,13] (by decide +kernel)
theorem gT230bl:Back rootT230 tT230bl 49 2 48:=
back93 [4,7,10,13,16,19,22,25,28,31,34,37,40,41,42,43,44,45,46] (by decide +kernel)
def tT230bh:Shape:= ⟨5730710763630451200,56500225182924403200,84225885362290483200⟩
theorem fT230bh:Front rootT230 vT230 tT230bh 139 26 48:=
front93 [37,43] (by decide +kernel)
theorem gT230bh:Back rootT230 tT230bh 49 2 24:=
back93 [4,5,6,7,10,13,16,17,18,19,20,21,22,23] (by decide +kernel)
theorem checkT230 (ha:Ray a):PairCheck rootT230 vT230 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT230 140 50 z ≤ dot vT230 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 140 at hb
  change x.j + y.j ≤ 50 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT230a :x.j ≤ 25
    · exact pair fT230al gT230al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT230ah gT230ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT230b :x.j ≤ 25
    · exact pair fT230bl gT230bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT230bh gT230bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT230:Packing rootT230 vT230:=
  ⟨checkT230 (Or.inl rfl),checkT230 (Or.inr (Or.inl rfl)),checkT230 (Or.inr (Or.inr rfl))⟩
def Yiw:Pass86.Tag:=⟨rootT230,vT230,by decide,by decide,packT230⟩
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
def vT231:Shape:= ⟨527242948267907174400,3254632354114926336000,69826321745662924800⟩
def rootT231:Shape:= ⟨136,50,15⟩
def tT231al:Shape:= ⟨10744616949412290560,116959064161812316160,172808205766313702400⟩
theorem fT231al:Front rootT231 vT231 tT231al 90 2 25:=
front93 [7,13] (by decide +kernel)
theorem gT231al:Back rootT231 tT231al 102 2 48:=
back93 [4,5,6,7,10,13,16,19,22,25,28,31,34,37,38,39,40,41,42,43,44,45,46] (by decide +kernel)
def tT231ah:Shape:= ⟨5730710763630451200,146678772682995609600,227963235451837593600⟩
theorem fT231ah:Front rootT231 vT231 tT231ah 90 26 48:=
front93 [31,37,43] (by decide +kernel)
theorem gT231ah:Back rootT231 tT231ah 135 2 24:=
back93 [4,5,6,7,10,13,16,19,22,23] (by decide +kernel)
def tT231bl:Shape:= ⟨10744616949412290560,65854178338431262720,93684315578318653440⟩
theorem fT231bl:Front rootT231 vT231 tT231bl 135 2 25:=
front93 [7,13] (by decide +kernel)
theorem gT231bl:Back rootT231 tT231bl 45 2 48:=
back93 [4,7,10,13,16,19,25,31,34,37,40,43,44,45,46] (by decide +kernel)
def tT231bh:Shape:= ⟨5730710763630451200,52701937509819763200,77540427218590617600⟩
theorem fT231bh:Front rootT231 vT231 tT231bh 135 26 48:=
front93 [37,43] (by decide +kernel)
theorem gT231bh:Back rootT231 tT231bh 45 2 24:=
back93 [4,5,6,7,10,13,16,17,18,19,20,21,22,23] (by decide +kernel)
theorem checkT231 (ha:Ray a):PairCheck rootT231 vT231 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT231 136 50 z ≤ dot vT231 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 136 at hb
  change x.j + y.j ≤ 50 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT231a :x.j ≤ 25
    · exact pair fT231al gT231al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT231ah gT231ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT231b :x.j ≤ 25
    · exact pair fT231bl gT231bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT231bh gT231bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT231:Packing rootT231 vT231:=
  ⟨checkT231 (Or.inl rfl),checkT231 (Or.inr (Or.inl rfl)),checkT231 (Or.inr (Or.inr rfl))⟩
def Yix:Pass86.Tag:=⟨rootT231,vT231,by decide,by decide,packT231⟩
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
def vT232:Shape:= ⟨748578217221759283200,3354670704515447347200,59946400335481804800⟩
def rootT232:Shape:= ⟨114,59,18⟩
def tT232al:Shape:= ⟨12177185803092841412,115040888824500001130,166896510785106404895⟩
theorem fT232al:Front rootT232 vT232 tT232al 90 2 29:=
front93 [8,15,22] (by decide +kernel)
theorem gT232al:Back rootT232 tT232al 97 2 53:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,44,47,50] (by decide +kernel)
def tT232ah:Shape:= ⟨6446967820480750934,122950329442757222400,191193215661488332800⟩
theorem fT232ah:Front rootT232 vT232 tT232ah 90 30 57:=
front93 [33,36,43,50] (by decide +kernel)
theorem gT232ah:Back rootT232 tT232ah 113 2 29:=
back93 [5,8,10,12,14,15,17,19,22,26] (by decide +kernel)
def tT232bl:Shape:= ⟨12893472024686557867,78665341832096494934,111802695877152486400⟩
theorem fT232bl:Front rootT232 vT232 tT232bl 113 2 29:=
front93 [8,15] (by decide +kernel)
theorem gT232bl:Back rootT232 tT232bl 23 2 57:=
back93 [8,15,29,36,43,50,52,53,54] (by decide +kernel)
def tT232bh:Shape:= ⟨6446967820480750934,40198552722181188267,57445451334516838400⟩
theorem fT232bh:Front rootT232 vT232 tT232bh 113 30 57:=
front93 [43,50] (by decide +kernel)
theorem gT232bh:Back rootT232 tT232bh 23 2 29:=
back93 [5,8,12,15,19,22,26] (by decide +kernel)
theorem checkT232 (ha:Ray a):PairCheck rootT232 vT232 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT232 114 59 z ≤ dot vT232 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 114 at hb
  change x.j + y.j ≤ 59 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT232a :x.j ≤ 29
    · exact pair fT232al gT232al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT232ah gT232ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT232b :x.j ≤ 29
    · exact pair fT232bl gT232bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT232bh gT232bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT232:Packing rootT232 vT232:=
  ⟨checkT232 (Or.inl rfl),checkT232 (Or.inr (Or.inl rfl)),checkT232 (Or.inr (Or.inr rfl))⟩
def Yiy:Pass86.Tag:=⟨rootT232,vT232,by decide,by decide,packT232⟩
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
def vT233:Shape:= ⟨748578217221759283200,3673990236061281024000,64688762612368742400⟩
def rootT233:Shape:= ⟨126,59,18⟩
def tT233al:Shape:= ⟨12177185803092841412,120755753891749532612,175492055230901281130⟩
theorem fT233al:Front rootT233 vT233 tT233al 90 2 29:=
front93 [8,15] (by decide +kernel)
theorem gT233al:Back rootT233 tT233al 103 2 53:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,44,47,50] (by decide +kernel)
def tT233ah:Shape:= ⟨6446967820480750934,135893116664705433600,211249590092587929600⟩
theorem fT233ah:Front rootT233 vT233 tT233ah 90 30 57:=
front93 [36,43,50] (by decide +kernel)
theorem gT233ah:Back rootT233 tT233ah 125 2 29:=
back93 [5,8,10,12,14,15,17,19,22,26] (by decide +kernel)
def tT233bl:Shape:= ⟨12893472024686557867,78665341832096494934,111802695877152486400⟩
theorem fT233bl:Front rootT233 vT233 tT233bl 125 2 29:=
front93 [8,15] (by decide +kernel)
theorem gT233bl:Back rootT233 tT233bl 35 2 57:=
back93 [5,8,15,29,36,43,50,52,53,54] (by decide +kernel)
def tT233bh:Shape:= ⟨6446967820480750934,44644524223428846934,64148561355513941334⟩
theorem fT233bh:Front rootT233 vT233 tT233bh 125 30 57:=
front93 [43,50] (by decide +kernel)
theorem gT233bh:Back rootT233 tT233bh 35 2 29:=
back93 [5,8,10,12,14,15,17,19,22,23,24,26] (by decide +kernel)
theorem checkT233 (ha:Ray a):PairCheck rootT233 vT233 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT233 126 59 z ≤ dot vT233 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 126 at hb
  change x.j + y.j ≤ 59 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT233a :x.j ≤ 29
    · exact pair fT233al gT233al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT233ah gT233ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT233b :x.j ≤ 29
    · exact pair fT233bl gT233bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT233bh gT233bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT233:Packing rootT233 vT233:=
  ⟨checkT233 (Or.inl rfl),checkT233 (Or.inr (Or.inl rfl)),checkT233 (Or.inr (Or.inr rfl))⟩
def Yiz:Pass86.Tag:=⟨rootT233,vT233,by decide,by decide,packT233⟩
end
end Koala6979.Solve12.Packs
