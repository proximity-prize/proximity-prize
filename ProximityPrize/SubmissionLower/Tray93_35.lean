import ProximityPrize.SubmissionLower.Tray93_27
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
def vT315:Shape:= ⟨775410476692817203200,3657741852333026304000,86054106982647398400⟩
def rootT315:Shape:= ⟨123,60,18⟩
def tT315al:Shape:= ⟨12893472024686557867,122174262015339229867,177233180785742762667⟩
theorem fT315al:Front rootT315 vT315 tT315al 90 2 30:=
front93 [9,16,23] (by decide +kernel)
theorem gT315al:Back rootT315 tT315al 103 2 54:=
back93 [5,8,10,12,14,15,19,22,25,28,32,35,38,41,43,45,47,48,50,51,53] (by decide +kernel)
def tT315ah:Shape:= ⟨6446967820480750934,132657419859218380800,206235496484813030400⟩
theorem fT315ah:Front rootT315 vT315 tT315ah 90 31 58:=
front93 [37,44,51] (by decide +kernel)
theorem gT315ah:Back rootT315 tT315ah 122 2 29:=
back93 [5,8,10,12,14,15,17,19,22,26] (by decide +kernel)
def tT315b:Shape:= ⟨12893472024686557867,78665341832096494934,111802695877152486400⟩
theorem fT315b:Front rootT315 vT315 tT315b 122 2 58:=
front93 [9,16,30,37,44,48,51,53,55] (by decide +kernel)
theorem gT315b:Back rootT315 tT315b 32 2 58:=
back93 [5,9,16,23,30,37,44,48,51,53,55,57] (by decide +kernel)
theorem checkT315 (ha:Ray a):PairCheck rootT315 vT315 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT315 123 60 z ≤ dot vT315 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 123 at hb
  change x.j + y.j ≤ 60 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT315a :x.j ≤ 30
    · exact pair fT315al gT315al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT315ah gT315ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fT315b gT315b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT315:Packing rootT315 vT315:=
  ⟨checkT315 (Or.inl rfl),checkT315 (Or.inr (Or.inl rfl)),checkT315 (Or.inr (Or.inr rfl))⟩
def Ymd:Pass86.Tag:=⟨rootT315,vT315,by decide,by decide,packT315⟩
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
def vT316:Shape:= ⟨775410476692817203200,3414250830513359001600,81608141239361740800⟩
def rootT316:Shape:= ⟨114,60,18⟩
def tT316al:Shape:= ⟨12893472024686557867,118363778026223325867,171502817899711505067⟩
theorem fT316al:Front rootT316 vT316 tT316al 90 2 30:=
front93 [5,9,16,23] (by decide +kernel)
theorem gT316al:Back rootT316 tT316al 99 2 54:=
back93 [5,8,10,12,14,15,19,22,25,28,32,35,38,41,43,45,47,48,50,51,53] (by decide +kernel)
def tT316ah:Shape:= ⟨6446967820480750934,122950329442757222400,191193215661488332800⟩
theorem fT316ah:Front rootT316 vT316 tT316ah 90 31 58:=
front93 [37,44,51] (by decide +kernel)
theorem gT316ah:Back rootT316 tT316ah 113 2 29:=
back93 [5,8,10,12,14,15,17,19,22,26] (by decide +kernel)
def tT316b:Shape:= ⟨12893472024686557867,78665341832096494934,111802695877152486400⟩
theorem fT316b:Front rootT316 vT316 tT316b 113 2 58:=
front93 [9,16,30,37,44,48,51,53,55] (by decide +kernel)
theorem gT316b:Back rootT316 tT316b 23 2 58:=
back93 [5,9,16,23,30,37,44,48,51,53,55,57] (by decide +kernel)
theorem checkT316 (ha:Ray a):PairCheck rootT316 vT316 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT316 114 60 z ≤ dot vT316 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 114 at hb
  change x.j + y.j ≤ 60 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT316a :x.j ≤ 30
    · exact pair fT316al gT316al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT316ah gT316ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fT316b gT316b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT316:Packing rootT316 vT316:=
  ⟨checkT316 (Or.inl rfl),checkT316 (Or.inr (Or.inl rfl)),checkT316 (Or.inr (Or.inr rfl))⟩
def Yme:Pass86.Tag:=⟨rootT316,vT316,by decide,by decide,packT316⟩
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
def vT317:Shape:= ⟨803131929706738176000,4405508895276915609600,50486361818823475200⟩
def rootT317:Shape:= ⟨147,61,19⟩
def tT317al:Shape:= ⟨12893472024686557867,133605713982686941867,194535944733338265600⟩
theorem fT317al:Front rootT317 vT317 tT317al 90 2 30:=
front93 [9,16] (by decide +kernel)
theorem gT317al:Back rootT317 tT317al 115 2 54:=
back93 [5,8,10,12,14,15,17,19,22,25,28,32,35,38,41,43,45,47,48,50,51,53] (by decide +kernel)
def tT317ahl:Shape:= ⟨7163232505033175040,149914469488482662400,232977329059612492800⟩
theorem fT317ahl:Front rootT317 vT317 tT317ahl 90 31 45:=
front93 [] (by decide +kernel)
theorem gT317ahl:Back rootT317 tT317ahl 138 2 30:=
back93 [5,7,9,11,13,16,20,23,25,27,29] (by decide +kernel)
def tT317ahh:Shape:= ⟨3582031125505044480,158542994303114803200,246348245347012224000⟩
theorem fT317ahh:Front rootT317 vT317 tT317ahh 90 46 59:=
front93 [52,56] (by decide +kernel)
theorem gT317ahh:Back rootT317 tT317ahh 146 2 15:=
back93 [5,8,10,12,14] (by decide +kernel)
def tT317blll:Shape:= ⟨12177185803092841412,75989310864961536000,108160290405508083953⟩
theorem fT317blll:Front rootT317 vT317 tT317blll 146 2 9:=
front93 [] (by decide +kernel)
theorem gT317blll:Back rootT317 tT317blll 56 2 51:=
back93 [5,8,11,14,20,26,30,33,36,39,42,44,45,47,48,50] (by decide +kernel)
def tT317bllh:Shape:= ⟨12177185803092841412,75989310864961536000,108160290405508083953⟩
theorem fT317bllh:Front rootT317 vT317 tT317bllh 146 10 16:=
front93 [] (by decide +kernel)
theorem gT317bllh:Back rootT317 tT317bllh 56 2 51:=
back93 [5,8,11,14,20,26,30,33,36,39,42,44,45,47,48,50] (by decide +kernel)
def tT317blh:Shape:= ⟨10028334830112153600,71743640601614613943,102937092583453867886⟩
theorem fT317blh:Front rootT317 vT317 tT317blh 146 17 30:=
front93 [] (by decide +kernel)
theorem gT317blh:Back rootT317 tT317blh 56 2 44:=
back93 [4,7,10,12,15,18,23,26,29,32,34,37,38,39,41,42] (by decide +kernel)
def tT317bhl:Shape:= ⟨7163232505033175040,66039161717244334080,95973591482116469760⟩
theorem fT317bhl:Front rootT317 vT317 tT317bhl 146 31 45:=
front93 [] (by decide +kernel)
theorem gT317bhl:Back rootT317 tT317bhl 56 2 30:=
back93 [5,7,9,11,13,16,20,23,25,26,27,29] (by decide +kernel)
def tT317bhhl:Shape:= ⟨3582031125505044480,61472090138503219200,95925437113765248000⟩
theorem fT317bhhl:Front rootT317 vT317 tT317bhhl 146 46 52:=
front93 [] (by decide +kernel)
theorem gT317bhhl:Back rootT317 tT317bhhl 56 2 15:=
back93 [5,8,10,11,12,14] (by decide +kernel)
def tT317bhhhl:Shape:= ⟨1433969331251712000,61472090138503219200,95925437113765248000⟩
theorem fT317bhhhl:Front rootT317 vT317 tT317bhhhl 146 53 56:=
front93 [] (by decide +kernel)
theorem gT317bhhhl:Back rootT317 tT317bhhhl 56 2 8:=
back93 [5] (by decide +kernel)
def tT317bhhhhlla:Shape:= ⟨979771007352268800,61472090138503219200,95925437113765248000⟩
theorem fT317bhhhhlla:Front rootT317 vT317 tT317bhhhhlla 118 57 57:=
front93 [] (by decide +kernel)
theorem gT317bhhhhlla:Back rootT317 tT317bhhhhlla 56 2 4:=
back93 [] (by decide +kernel)
def tT317bhhhhllb:Shape:= ⟨979771007352268800,31272253287290726400,49127230107866188800⟩
theorem fT317bhhhhllb:Front rootT317 vT317 tT317bhhhhllb 146 57 57:=
front93 [] (by decide +kernel)
theorem gT317bhhhhllb:Back rootT317 tT317bhhhhllb 28 2 4:=
back93 [] (by decide +kernel)
def tT317bhhhhlh:Shape:= ⟨979771007352268800,61472090138503219200,95925437113765248000⟩
theorem fT317bhhhhlh:Front rootT317 vT317 tT317bhhhhlh 146 58 58:=
front93 [] (by decide +kernel)
theorem gT317bhhhhlh:Back rootT317 tT317bhhhhlh 56 2 3:=
back93 [] (by decide +kernel)
def tT317bhhhhh:Shape:= ⟨979771007352268800,61472090138503219200,95925437113765248000⟩
theorem fT317bhhhhh:Front rootT317 vT317 tT317bhhhhh 146 59 59:=
front93 [] (by decide +kernel)
theorem gT317bhhhhh:Back rootT317 tT317bhhhhh 56 2 2:=
back93 [] (by decide +kernel)
theorem checkT317 (ha:Ray a):PairCheck rootT317 vT317 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT317 147 61 z ≤ dot vT317 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 147 at hb
  change x.j + y.j ≤ 61 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT317a :x.j ≤ 30
    · exact pair fT317al gT317al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT317ah :x.j ≤ 45
      · exact pair fT317ahl gT317ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT317ahh gT317ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT317b :x.j ≤ 30
    · by_cases hT317bl :x.j ≤ 16
      · by_cases hT317bll :x.j ≤ 9
        · exact pair fT317blll gT317blll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · exact pair fT317bllh gT317bllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT317blh gT317blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT317bh :x.j ≤ 45
      · exact pair fT317bhl gT317bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · by_cases hT317bhh :x.j ≤ 52
        · exact pair fT317bhhl gT317bhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · by_cases hT317bhhh :x.j ≤ 56
          · exact pair fT317bhhhl gT317bhhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
          · by_cases hT317bhhhh :x.j ≤ 58
            · by_cases hT317bhhhhl :x.j ≤ 57
              · by_cases hT317bhhhhll :x.b ≤ 118
                · exact pair fT317bhhhhlla gT317bhhhhlla hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
                · exact pair fT317bhhhhllb gT317bhhhhllb hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
              · exact pair fT317bhhhhlh gT317bhhhhlh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
            · exact pair fT317bhhhhh gT317bhhhhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT317:Packing rootT317 vT317:=
  ⟨checkT317 (Or.inl rfl),checkT317 (Or.inr (Or.inl rfl)),checkT317 (Or.inr (Or.inr rfl))⟩
def Ymf:Pass86.Tag:=⟨rootT317,vT317,by decide,by decide,packT317⟩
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
def vT318:Shape:= ⟨620690678769973248000,3984405557961125376000,102355981374694809600⟩
def rootT318:Shape:= ⟨154,54,16⟩
def tT318al:Shape:= ⟨11460900703220025600,129810366395663193600,192864580197413299200⟩
theorem fT318al:Front rootT318 vT318 tT318al 90 2 27:=
front93 [8,14,21] (by decide +kernel)
theorem gT318al:Back rootT318 tT318al 114 2 51:=
back93 [5,8,11,14,17,20,23,26,28,30,32,33,35,36,38,39,41,42,44,45,47,48] (by decide +kernel)
def tT318ah:Shape:= ⟨5730710763630451200,165014387914088908800,256376432562562022400⟩
theorem fT318ah:Front rootT318 vT318 tT318ah 90 28 52:=
front93 [40,46] (by decide +kernel)
theorem gT318ah:Back rootT318 tT318ah 152 2 26:=
back93 [5,8,11,14,17,20,23] (by decide +kernel)
def tT318b:Shape:= ⟨11460900703220025600,81242245837349779200,116447325757431772800⟩
theorem fT318b:Front rootT318 vT318 tT318b 153 2 52:=
front93 [8,14,21,27,34,40,43,46,47,48,49] (by decide +kernel)
theorem gT318b:Back rootT318 tT318b 63 2 52:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,43,44,45,46,47,48,49,51] (by decide +kernel)
theorem checkT318 (ha:Ray a):PairCheck rootT318 vT318 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT318 154 54 z ≤ dot vT318 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 154 at hb
  change x.j + y.j ≤ 54 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT318a :x.j ≤ 27
    · exact pair fT318al gT318al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT318ah gT318ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fT318b gT318b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT318:Packing rootT318 vT318:=
  ⟨checkT318 (Or.inl rfl),checkT318 (Or.inr (Or.inl rfl)),checkT318 (Or.inr (Or.inr rfl))⟩
def Ymg:Pass86.Tag:=⟨rootT318,vT318,by decide,by decide,packT318⟩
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
def vT319:Shape:= ⟨748578217221759283200,3381280665477600153600,60341597191889049600⟩
def rootT319:Shape:= ⟨115,59,18⟩
def tT319al:Shape:= ⟨12177185803092841412,115993366335708256377,168329101526072217600⟩
theorem fT319al:Front rootT319 vT319 tT319al 90 2 29:=
front93 [8,15,22] (by decide +kernel)
theorem gT319al:Back rootT319 tT319al 98 2 53:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,44,47,50] (by decide +kernel)
def tT319ah:Shape:= ⟨6446967820480750934,124028895044586240000,192864580197413299200⟩
theorem fT319ah:Front rootT319 vT319 tT319ah 90 30 57:=
front93 [36,43,50] (by decide +kernel)
theorem gT319ah:Back rootT319 tT319ah 114 2 29:=
back93 [5,8,10,12,14,15,17,19,22,26] (by decide +kernel)
def tT319bl:Shape:= ⟨12893472024686557867,78665341832096494934,111802695877152486400⟩
theorem fT319bl:Front rootT319 vT319 tT319bl 114 2 29:=
front93 [8,15] (by decide +kernel)
theorem gT319bl:Back rootT319 tT319bl 24 2 57:=
back93 [8,15,29,36,43,50,52,53,54] (by decide +kernel)
def tT319bh:Shape:= ⟨6446967820480750934,40198552722181188267,57445451334516838400⟩
theorem fT319bh:Front rootT319 vT319 tT319bh 114 30 57:=
front93 [43,50] (by decide +kernel)
theorem gT319bh:Back rootT319 tT319bh 24 2 29:=
back93 [5,8,12,15,19,22,26] (by decide +kernel)
theorem checkT319 (ha:Ray a):PairCheck rootT319 vT319 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT319 115 59 z ≤ dot vT319 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 115 at hb
  change x.j + y.j ≤ 59 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT319a :x.j ≤ 29
    · exact pair fT319al gT319al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT319ah gT319ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT319b :x.j ≤ 29
    · exact pair fT319bl gT319bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT319bh gT319bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT319:Packing rootT319 vT319:=
  ⟨checkT319 (Or.inl rfl),checkT319 (Or.inr (Or.inl rfl)),checkT319 (Or.inr (Or.inr rfl))⟩
def Ymh:Pass86.Tag:=⟨rootT319,vT319,by decide,by decide,packT319⟩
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
def vT320:Shape:= ⟨645546951002450534400,2947724408688918220800,39519653611528396800⟩
def rootT320:Shape:= ⟨108,55,17⟩
def tT320all:Shape:= ⟨9312054722513675816,85550552704079745970,124117564031445362216⟩
theorem fT320all:Front rootT320 vT320 tT320all 90 2 14:=
front93 [] (by decide +kernel)
theorem gT320all:Back rootT320 tT320all 72 2 39:=
back93 [4,5,6,8,9,11,14,16,20,23,25,28,30,32,33,35,37,38] (by decide +kernel)
def tT320alh:Shape:= ⟨9312054722513675816,103632526267440750277,154423195871139072000⟩
theorem fT320alh:Front rootT320 vT320 tT320alh 90 15 27:=
front93 [21] (by decide +kernel)
theorem gT320alh:Back rootT320 tT320alh 91 2 40:=
back93 [4,5,6,8,9,11,14,16,19,21,23,24,26,29,31,32,33,34,35,36,38] (by decide +kernel)
def tT320ahl:Shape:= ⟨6446967820480750934,116478935831783116800,181165028445938534400⟩
theorem fT320ahl:Front rootT320 vT320 tT320ahl 90 28 40:=
front93 [31,34] (by decide +kernel)
theorem gT320ahl:Back rootT320 tT320ahl 107 2 27:=
back93 [5,8,11,14,16,18,20,21,23,24,26] (by decide +kernel)
def tT320ahh:Shape:= ⟨2865873228782361600,116478935831783116800,181165028445938534400⟩
theorem fT320ahh:Front rootT320 vT320 tT320ahh 90 41 53:=
front93 [47] (by decide +kernel)
theorem gT320ahh:Back rootT320 tT320ahh 107 2 14:=
back93 [5,8,11] (by decide +kernel)
def tT320bll:Shape:= ⟨10028334830112153600,61582204858213346743,87644755305081940115⟩
theorem fT320bll:Front rootT320 vT320 tT320bll 107 2 14:=
front93 [] (by decide +kernel)
theorem gT320bll:Back rootT320 tT320bll 17 2 44:=
back93 [7,12,23,29,34,37,39,41,42] (by decide +kernel)
def tT320blh:Shape:= ⟨9312054722513675816,57309133620998080985,81605125680873771324⟩
theorem fT320blh:Front rootT320 vT320 tT320blh 107 15 27:=
front93 [] (by decide +kernel)
theorem gT320blh:Back rootT320 tT320blh 17 2 40:=
back93 [6,11,21,26,31,34,36,38] (by decide +kernel)
def tT320bhl:Shape:= ⟨6446967820480750934,40198552722181188267,57445451334516838400⟩
theorem fT320bhl:Front rootT320 vT320 tT320bhl 107 28 40:=
front93 [] (by decide +kernel)
theorem gT320bhl:Back rootT320 tT320bhl 17 2 27:=
back93 [5,8,14,18,21,24,26] (by decide +kernel)
def tT320bhh:Shape:= ⟨2865873228782361600,20266247281899648000,30742220212691558400⟩
theorem fT320bhh:Front rootT320 vT320 tT320bhh 107 41 53:=
front93 [47] (by decide +kernel)
theorem gT320bhh:Back rootT320 tT320bhh 17 2 14:=
back93 [5,8,11] (by decide +kernel)
theorem checkT320 (ha:Ray a):PairCheck rootT320 vT320 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT320 108 55 z ≤ dot vT320 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 108 at hb
  change x.j + y.j ≤ 55 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT320a :x.j ≤ 27
    · by_cases hT320al :x.j ≤ 14
      · exact pair fT320all gT320all hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT320alh gT320alh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT320ah :x.j ≤ 40
      · exact pair fT320ahl gT320ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT320ahh gT320ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT320b :x.j ≤ 27
    · by_cases hT320bl :x.j ≤ 14
      · exact pair fT320bll gT320bll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT320blh gT320blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT320bh :x.j ≤ 40
      · exact pair fT320bhl gT320bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT320bhh gT320bhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT320:Packing rootT320 vT320:=
  ⟨checkT320 (Or.inl rfl),checkT320 (Or.inr (Or.inl rfl)),checkT320 (Or.inr (Or.inr rfl))⟩
def Ymi:Pass86.Tag:=⟨rootT320,vT320,by decide,by decide,packT320⟩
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
def vT321:Shape:= ⟨859217032412487475200,3843933327098529177600,85066114595250585600⟩
def rootT321:Shape:= ⟨122,63,19⟩
def tT321al:Shape:= ⟨12893472024686557867,123126883012618205867,178665771507250577067⟩
theorem fT321al:Front rootT321 vT321 tT321al 90 2 31:=
front93 [9,16,24] (by decide +kernel)
theorem gT321al:Back rootT321 tT321al 104 2 54:=
back93 [5,8,10,12,14,15,19,22,25,28,32,35,38,41,43,45,47,48,50,51,53] (by decide +kernel)
def tT321ah:Shape:= ⟨7163232505033175040,131578854257389363200,204564131948888064000⟩
theorem fT321ah:Front rootT321 vT321 tT321ah 90 32 61:=
front93 [39,46,54,58] (by decide +kernel)
theorem gT321ah:Back rootT321 tT321ah 121 2 31:=
back93 [5,7,9,11,13,16,20,22,24,26,28,29,30] (by decide +kernel)
def tT321b:Shape:= ⟨13609759190887348548,82934561290373691285,117842082164618706190⟩
theorem fT321b:Front rootT321 vT321 tT321b 121 2 61:=
front93 [9,16,31,39,46,50,52,54,56,58] (by decide +kernel)
theorem gT321b:Back rootT321 tT321b 31 2 61:=
back93 [5,9,16,31,39,46,50,52,54,56,58,60] (by decide +kernel)
theorem checkT321 (ha:Ray a):PairCheck rootT321 vT321 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT321 122 63 z ≤ dot vT321 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 122 at hb
  change x.j + y.j ≤ 63 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT321a :x.j ≤ 31
    · exact pair fT321al gT321al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT321ah gT321ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fT321b gT321b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT321:Packing rootT321 vT321:=
  ⟨checkT321 (Or.inl rfl),checkT321 (Or.inr (Or.inl rfl)),checkT321 (Or.inr (Or.inr rfl))⟩
def Ymj:Pass86.Tag:=⟨rootT321,vT321,by decide,by decide,packT321⟩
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
def vT322:Shape:= ⟨549777436566799564800,2912222566378225152000,85066114595250585600⟩
def rootT322:Shape:= ⟨118,51,15⟩
def tT322al:Shape:= ⟨10744616949412290560,108389865860065587200,157765924942989004800⟩
theorem fT322al:Front rootT322 vT322 tT322al 90 2 25:=
front93 [7,13] (by decide +kernel)
theorem gT322al:Back rootT322 tT322al 93 2 49:=
back93 [4,5,6,7,10,13,16,19,22,25,28,31,34,37,38,39,40,41,42,43,44,45,46,48] (by decide +kernel)
def tT322ah:Shape:= ⟨5730710763630451200,127264591850073292800,197878673805188198400⟩
theorem fT322ah:Front rootT322 vT322 tT322ah 90 26 49:=
front93 [31,37,43] (by decide +kernel)
theorem gT322ah:Back rootT322 tT322ah 117 2 25:=
back93 [4,5,6,7,10,13,16,19,22,23,24] (by decide +kernel)
def tT322b:Shape:= ⟨10744616949412290560,65854178338431262720,93684315578318653440⟩
theorem fT322b:Front rootT322 vT322 tT322b 117 2 49:=
front93 [7,13,25,31,37,40,43,44,45,46] (by decide +kernel)
theorem gT322b:Back rootT322 tT322b 27 2 49:=
back93 [4,7,13,25,31,37,40,43,44,45,46,48] (by decide +kernel)
theorem checkT322 (ha:Ray a):PairCheck rootT322 vT322 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT322 118 51 z ≤ dot vT322 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 118 at hb
  change x.j + y.j ≤ 51 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT322a :x.j ≤ 25
    · exact pair fT322al gT322al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT322ah gT322ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fT322b gT322b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT322:Packing rootT322 vT322:=
  ⟨checkT322 (Or.inl rfl),checkT322 (Or.inr (Or.inl rfl)),checkT322 (Or.inr (Or.inr rfl))⟩
def Ymk:Pass86.Tag:=⟨rootT322,vT322,by decide,by decide,packT322⟩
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
def vT323:Shape:= ⟨775410476692817203200,3603632736373100236800,85066114595250585600⟩
def rootT323:Shape:= ⟨121,60,18⟩
def tT323al:Shape:= ⟨12893472024686557867,121221641018060253867,175800590064234948267⟩
theorem fT323al:Front rootT323 vT323 tT323al 90 2 30:=
front93 [9,16,23] (by decide +kernel)
theorem gT323al:Back rootT323 tT323al 102 2 54:=
back93 [5,8,10,12,14,15,19,22,25,28,32,35,38,41,43,45,47,48,50,51,53] (by decide +kernel)
def tT323ah:Shape:= ⟨6446967820480750934,130500288655560345600,202892767412963097600⟩
theorem fT323ah:Front rootT323 vT323 tT323ah 90 31 58:=
front93 [37,44,51] (by decide +kernel)
theorem gT323ah:Back rootT323 tT323ah 120 2 29:=
back93 [5,8,10,12,14,15,17,19,22,26] (by decide +kernel)
def tT323b:Shape:= ⟨12893472024686557867,78665341832096494934,111802695877152486400⟩
theorem fT323b:Front rootT323 vT323 tT323b 120 2 58:=
front93 [9,16,30,37,44,48,51,53,55] (by decide +kernel)
theorem gT323b:Back rootT323 tT323b 30 2 58:=
back93 [5,9,16,23,30,37,44,48,51,53,55,57] (by decide +kernel)
theorem checkT323 (ha:Ray a):PairCheck rootT323 vT323 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT323 121 60 z ≤ dot vT323 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 121 at hb
  change x.j + y.j ≤ 60 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT323a :x.j ≤ 30
    · exact pair fT323al gT323al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT323ah gT323ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fT323b gT323b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT323:Packing rootT323 vT323:=
  ⟨checkT323 (Or.inl rfl),checkT323 (Or.inr (Or.inl rfl)),checkT323 (Or.inr (Or.inr rfl))⟩
def Yml:Pass86.Tag:=⟨rootT323,vT323,by decide,by decide,packT323⟩
end
end Koala6979.Solve12.Packs
