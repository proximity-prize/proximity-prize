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
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
namespace Koala6979.Solve12.Packs
noncomputable section
open K1_13 (Shape InBox)
open Proof07 (dot Packing PairCheck)
variable {a:Shape}
def vT405:Shape:= ⟨803131929706738176000,4295117077936657920000,49300771742359142400⟩
def rootT405:Shape:= ⟨143,61,19⟩
def tT405al:Shape:= ⟨12893472024686557867,131700471988128989867,191559088000820906667⟩
theorem fT405al:Front rootT405 vT405 tT405al 90 2 30:=
front93 [9,16] (by decide +kernel)
theorem gT405al:Back rootT405 tT405al 113 2 54:=
back93 [5,8,10,12,14,15,17,19,22,25,28,32,35,38,41,43,45,47,48,50,51,53] (by decide +kernel)
def tT405ahl:Shape:= ⟨7163232505033175040,147757338284824627200,229634599987762560000⟩
theorem fT405ahl:Front rootT405 vT405 tT405ahl 90 31 45:=
front93 [38] (by decide +kernel)
theorem gT405ahl:Back rootT405 tT405ahl 136 2 30:=
back93 [5,7,9,11,13,16,20,23,25,27,29] (by decide +kernel)
def tT405ahh:Shape:= ⟨3582031125505044480,154228731895798732800,239662787203312358400⟩
theorem fT405ahh:Front rootT405 vT405 tT405ahh 90 46 59:=
front93 [52,56] (by decide +kernel)
theorem gT405ahh:Back rootT405 tT405ahh 142 2 15:=
back93 [5,8,10,12,14] (by decide +kernel)
def tT405blll:Shape:= ⟨11460900703220025600,70766768854184140800,100688827366015104000⟩
theorem fT405blll:Front rootT405 vT405 tT405blll 142 2 9:=
front93 [] (by decide +kernel)
theorem gT405blll:Back rootT405 tT405blll 52 2 50:=
back93 [5,8,11,14,20,26,32,35,38,41,44,47] (by decide +kernel)
def tT405bllh:Shape:= ⟨12177185803092841412,74395606915167292236,105763277025504623436⟩
theorem fT405bllh:Front rootT405 vT405 tT405bllh 142 10 16:=
front93 [] (by decide +kernel)
theorem gT405bllh:Back rootT405 tT405bllh 52 2 51:=
back93 [5,8,11,14,20,26,30,33,36,39,42,45,48,50] (by decide +kernel)
def tT405blh:Shape:= ⟨10028334830112153600,67935944341872713143,97206729319381500343⟩
theorem fT405blh:Front rootT405 vT405 tT405blh 142 17 30:=
front93 [] (by decide +kernel)
theorem gT405blh:Back rootT405 tT405blh 52 2 44:=
back93 [4,7,10,12,15,18,23,26,29,32,34,37,38,39,41,42] (by decide +kernel)
def tT405bhl:Shape:= ⟨7163232505033175040,62236483370375639040,90243227537570104320⟩
theorem fT405bhl:Front rootT405 vT405 tT405bhl 142 31 45:=
front93 [] (by decide +kernel)
theorem gT405bhl:Back rootT405 tT405bhl 52 2 30:=
back93 [5,7,9,11,13,16,20,23,25,26,27,29] (by decide +kernel)
def tT405bhhl:Shape:= ⟨3582031125505044480,57157827731187148800,89239978970065382400⟩
theorem fT405bhhl:Front rootT405 vT405 tT405bhhl 142 46 52:=
front93 [] (by decide +kernel)
theorem gT405bhhl:Back rootT405 tT405bhhl 52 2 15:=
back93 [5,8,10,11,12,14] (by decide +kernel)
def tT405bhhhl:Shape:= ⟨1433969331251712000,57157827731187148800,89239978970065382400⟩
theorem fT405bhhhl:Front rootT405 vT405 tT405bhhhl 142 53 56:=
front93 [] (by decide +kernel)
theorem gT405bhhhl:Back rootT405 tT405bhhhl 52 2 8:=
back93 [5] (by decide +kernel)
def tT405bhhhhlla:Shape:= ⟨979771007352268800,57157827731187148800,89239978970065382400⟩
theorem fT405bhhhhlla:Front rootT405 vT405 tT405bhhhhlla 116 57 57:=
front93 [] (by decide +kernel)
theorem gT405bhhhhlla:Back rootT405 tT405bhhhhlla 52 2 4:=
back93 [] (by decide +kernel)
def tT405bhhhhllb:Shape:= ⟨979771007352268800,29115122083632691200,45784501036016256000⟩
theorem fT405bhhhhllb:Front rootT405 vT405 tT405bhhhhllb 142 57 57:=
front93 [] (by decide +kernel)
theorem gT405bhhhhllb:Back rootT405 tT405bhhhhllb 26 2 4:=
back93 [] (by decide +kernel)
def tT405bhhhhlh:Shape:= ⟨979771007352268800,57157827731187148800,89239978970065382400⟩
theorem fT405bhhhhlh:Front rootT405 vT405 tT405bhhhhlh 142 58 58:=
front93 [] (by decide +kernel)
theorem gT405bhhhhlh:Back rootT405 tT405bhhhhlh 52 2 3:=
back93 [] (by decide +kernel)
def tT405bhhhhh:Shape:= ⟨979771007352268800,57157827731187148800,89239978970065382400⟩
theorem fT405bhhhhh:Front rootT405 vT405 tT405bhhhhh 142 59 59:=
front93 [] (by decide +kernel)
theorem gT405bhhhhh:Back rootT405 tT405bhhhhh 52 2 2:=
back93 [] (by decide +kernel)
theorem checkT405 (ha:Ray a):PairCheck rootT405 vT405 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT405 143 61 z ≤ dot vT405 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 143 at hb
  change x.j + y.j ≤ 61 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT405a :x.j ≤ 30
    · exact pair fT405al gT405al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT405ah :x.j ≤ 45
      · exact pair fT405ahl gT405ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT405ahh gT405ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT405b :x.j ≤ 30
    · by_cases hT405bl :x.j ≤ 16
      · by_cases hT405bll :x.j ≤ 9
        · exact pair fT405blll gT405blll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · exact pair fT405bllh gT405bllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT405blh gT405blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT405bh :x.j ≤ 45
      · exact pair fT405bhl gT405bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · by_cases hT405bhh :x.j ≤ 52
        · exact pair fT405bhhl gT405bhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · by_cases hT405bhhh :x.j ≤ 56
          · exact pair fT405bhhhl gT405bhhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
          · by_cases hT405bhhhh :x.j ≤ 58
            · by_cases hT405bhhhhl :x.j ≤ 57
              · by_cases hT405bhhhhll :x.b ≤ 116
                · exact pair fT405bhhhhlla gT405bhhhhlla hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
                · exact pair fT405bhhhhllb gT405bhhhhllb hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
              · exact pair fT405bhhhhlh gT405bhhhhlh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
            · exact pair fT405bhhhhh gT405bhhhhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT405:Packing rootT405 vT405:=
  ⟨checkT405 (Or.inl rfl),checkT405 (Or.inr (Or.inl rfl)),checkT405 (Or.inr (Or.inr rfl))⟩
def Ypp:Pass86.Tag:=⟨rootT405,vT405,by decide,by decide,packT405⟩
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
def vT406:Shape:= ⟨645546951002450534400,2824060540920814540800,38037666015947980800⟩
def rootT406:Shape:= ⟨103,55,17⟩
def tT406all:Shape:= ⟨9312054722513675816,82695504246706955816,119819791485245798400⟩
theorem fT406all:Front rootT406 vT406 tT406all 90 2 14:=
front93 [] (by decide +kernel)
theorem gT406all:Back rootT406 tT406all 69 2 39:=
back93 [4,5,6,8,9,11,14,16,20,23,25,28,30,32,33,35,37,38] (by decide +kernel)
def tT406alh:Shape:= ⟨9312054722513675816,101729160629192223508,151080466799289139200⟩
theorem fT406alh:Front rootT406 vT406 tT406alh 90 15 27:=
front93 [21] (by decide +kernel)
theorem gT406alh:Back rootT406 tT406alh 89 2 40:=
back93 [4,5,6,8,9,11,14,16,19,21,23,24,26,29,31,32,33,34,35,36,38] (by decide +kernel)
def tT406ahl:Shape:= ⟨6446967820480750934,111086107822638028800,172808205766313702400⟩
theorem fT406ahl:Front rootT406 vT406 tT406ahl 90 28 40:=
front93 [31,34,37] (by decide +kernel)
theorem gT406ahl:Back rootT406 tT406ahl 102 2 27:=
back93 [5,8,11,14,16,18,20,21,23,24,26] (by decide +kernel)
def tT406ahh:Shape:= ⟨2865873228782361600,111086107822638028800,172808205766313702400⟩
theorem fT406ahh:Front rootT406 vT406 tT406ahh 90 41 53:=
front93 [44,47,50] (by decide +kernel)
theorem gT406ahh:Back rootT406 tT406ahh 102 2 14:=
back93 [5,8,11] (by decide +kernel)
def tT406bl:Shape:= ⟨8595777129542272000,53034690187536128000,75565409367951283200⟩
theorem fT406bl:Front rootT406 vT406 tT406bl 102 2 27:=
front93 [] (by decide +kernel)
theorem gT406bl:Back rootT406 tT406bl 12 2 36:=
back93 [6,10,19,24,28,32,34,35] (by decide +kernel)
def tT406bhl:Shape:= ⟨6446967820480750934,40198552722181188267,57445451334516838400⟩
theorem fT406bhl:Front rootT406 vT406 tT406bhl 102 28 40:=
front93 [] (by decide +kernel)
theorem gT406bhl:Back rootT406 tT406bhl 12 2 27:=
back93 [8,14,18,21,24,26] (by decide +kernel)
def tT406bhh:Shape:= ⟨2865873228782361600,18666245992757913600,27236756086567142400⟩
theorem fT406bhh:Front rootT406 vT406 tT406bhh 102 41 53:=
front93 [47] (by decide +kernel)
theorem gT406bhh:Back rootT406 tT406bhh 12 2 14:=
back93 [5,8,11] (by decide +kernel)
theorem checkT406 (ha:Ray a):PairCheck rootT406 vT406 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT406 103 55 z ≤ dot vT406 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 103 at hb
  change x.j + y.j ≤ 55 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT406a :x.j ≤ 27
    · by_cases hT406al :x.j ≤ 14
      · exact pair fT406all gT406all hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT406alh gT406alh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT406ah :x.j ≤ 40
      · exact pair fT406ahl gT406ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT406ahh gT406ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT406b :x.j ≤ 27
    · exact pair fT406bl gT406bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT406bh :x.j ≤ 40
      · exact pair fT406bhl gT406bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT406bhh gT406bhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT406:Packing rootT406 vT406:=
  ⟨checkT406 (Or.inl rfl),checkT406 (Or.inr (Or.inl rfl)),checkT406 (Or.inr (Or.inr rfl))⟩
def Ypq:Pass86.Tag:=⟨rootT406,vT406,by decide,by decide,packT406⟩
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
def vT407:Shape:= ⟨645546951002450534400,2873526088028056012800,38630461054180147200⟩
def rootT407:Shape:= ⟨105,55,17⟩
def tT407all:Shape:= ⟨9312054722513675816,83647187065831219200,121252382333978986339⟩
theorem fT407all:Front rootT407 vT407 tT407all 90 2 14:=
front93 [] (by decide +kernel)
theorem gT407all:Back rootT407 tT407all 70 2 39:=
back93 [4,5,6,8,9,11,14,16,20,23,25,28,30,32,33,35,37,38] (by decide +kernel)
def tT407alh:Shape:= ⟨9312054722513675816,102680843448316486893,152751831335214105600⟩
theorem fT407alh:Front rootT407 vT407 tT407alh 90 15 27:=
front93 [21] (by decide +kernel)
theorem gT407alh:Back rootT407 tT407alh 90 2 40:=
back93 [4,5,6,8,9,11,14,16,19,21,23,24,26,29,31,32,33,34,35,36,38] (by decide +kernel)
def tT407ahl:Shape:= ⟨6446967820480750934,113243239026296064000,176150934838163635200⟩
theorem fT407ahl:Front rootT407 vT407 tT407ahl 90 28 40:=
front93 [31,34,37] (by decide +kernel)
theorem gT407ahl:Back rootT407 tT407ahl 104 2 27:=
back93 [5,8,11,14,16,18,20,21,23,24,26] (by decide +kernel)
def tT407ahh:Shape:= ⟨2865873228782361600,113243239026296064000,176150934838163635200⟩
theorem fT407ahh:Front rootT407 vT407 tT407ahh 90 41 53:=
front93 [44,47] (by decide +kernel)
theorem gT407ahh:Back rootT407 tT407ahh 104 2 14:=
back93 [5,8,11] (by decide +kernel)
def tT407bl:Shape:= ⟨10028334830112153600,61582204858213346743,87644755305081940115⟩
theorem fT407bl:Front rootT407 vT407 tT407bl 104 2 27:=
front93 [14] (by decide +kernel)
theorem gT407bl:Back rootT407 tT407bl 14 2 42:=
back93 [7,12,22,32,37,40,41] (by decide +kernel)
def tT407bhl:Shape:= ⟨6446967820480750934,40198552722181188267,57445451334516838400⟩
theorem fT407bhl:Front rootT407 vT407 tT407bhl 104 28 40:=
front93 [] (by decide +kernel)
theorem gT407bhl:Back rootT407 tT407bhl 14 2 27:=
back93 [5,8,14,18,21,24,26] (by decide +kernel)
def tT407bhh:Shape:= ⟨2865873228782361600,18666245992757913600,27236756086567142400⟩
theorem fT407bhh:Front rootT407 vT407 tT407bhh 104 41 53:=
front93 [47] (by decide +kernel)
theorem gT407bhh:Back rootT407 tT407bhh 14 2 14:=
back93 [5,8,11] (by decide +kernel)
theorem checkT407 (ha:Ray a):PairCheck rootT407 vT407 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT407 105 55 z ≤ dot vT407 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 105 at hb
  change x.j + y.j ≤ 55 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT407a :x.j ≤ 27
    · by_cases hT407al :x.j ≤ 14
      · exact pair fT407all gT407all hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT407alh gT407alh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT407ah :x.j ≤ 40
      · exact pair fT407ahl gT407ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT407ahh gT407ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT407b :x.j ≤ 27
    · exact pair fT407bl gT407bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT407bh :x.j ≤ 40
      · exact pair fT407bhl gT407bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT407bhh gT407bhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT407:Packing rootT407 vT407:=
  ⟨checkT407 (Or.inl rfl),checkT407 (Or.inr (Or.inl rfl)),checkT407 (Or.inr (Or.inr rfl))⟩
def Ypr:Pass86.Tag:=⟨rootT407,vT407,by decide,by decide,packT407⟩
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
def vT408:Shape:= ⟨645546951002450534400,2898258861581676748800,38926858573296230400⟩
def rootT408:Shape:= ⟨106,55,17⟩
def tT408all:Shape:= ⟨9312054722513675816,84598869884955482585,122684973182712174277⟩
theorem fT408all:Front rootT408 vT408 tT408all 90 2 14:=
front93 [] (by decide +kernel)
theorem gT408all:Back rootT408 tT408all 71 2 39:=
back93 [4,5,6,8,9,11,14,16,20,23,25,28,30,32,33,35,37,38] (by decide +kernel)
def tT408alh:Shape:= ⟨9312054722513675816,102680843448316486893,152751831335214105600⟩
theorem fT408alh:Front rootT408 vT408 tT408alh 90 15 27:=
front93 [21] (by decide +kernel)
theorem gT408alh:Back rootT408 tT408alh 90 2 40:=
back93 [4,5,6,8,9,11,14,16,19,21,23,24,26,29,31,32,33,34,35,36,38] (by decide +kernel)
def tT408ahl:Shape:= ⟨6446967820480750934,114321804628125081600,177822299374088601600⟩
theorem fT408ahl:Front rootT408 vT408 tT408ahl 90 28 40:=
front93 [31,34,37] (by decide +kernel)
theorem gT408ahl:Back rootT408 tT408ahl 105 2 27:=
back93 [5,8,11,14,16,18,20,21,23,24,26] (by decide +kernel)
def tT408ahh:Shape:= ⟨2865873228782361600,114321804628125081600,177822299374088601600⟩
theorem fT408ahh:Front rootT408 vT408 tT408ahh 90 41 53:=
front93 [44,47] (by decide +kernel)
theorem gT408ahh:Back rootT408 tT408ahh 105 2 14:=
back93 [5,8,11] (by decide +kernel)
def tT408bl:Shape:= ⟨10744616949412290560,65854178338431262720,93684315578318653440⟩
theorem fT408bl:Front rootT408 vT408 tT408bl 105 2 27:=
front93 [14] (by decide +kernel)
theorem gT408bl:Back rootT408 tT408bl 15 2 45:=
back93 [7,12,23,29,34,40,43,44] (by decide +kernel)
def tT408bhl:Shape:= ⟨6446967820480750934,40198552722181188267,57445451334516838400⟩
theorem fT408bhl:Front rootT408 vT408 tT408bhl 105 28 40:=
front93 [] (by decide +kernel)
theorem gT408bhl:Back rootT408 tT408bhl 15 2 27:=
back93 [5,8,14,18,21,24,26] (by decide +kernel)
def tT408bhh:Shape:= ⟨2865873228782361600,18666245992757913600,27399491140841625600⟩
theorem fT408bhh:Front rootT408 vT408 tT408bhh 105 41 53:=
front93 [47] (by decide +kernel)
theorem gT408bhh:Back rootT408 tT408bhh 15 2 14:=
back93 [5,8,11] (by decide +kernel)
theorem checkT408 (ha:Ray a):PairCheck rootT408 vT408 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT408 106 55 z ≤ dot vT408 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 106 at hb
  change x.j + y.j ≤ 55 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT408a :x.j ≤ 27
    · by_cases hT408al :x.j ≤ 14
      · exact pair fT408all gT408all hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT408alh gT408alh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT408ah :x.j ≤ 40
      · exact pair fT408ahl gT408ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT408ahh gT408ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT408b :x.j ≤ 27
    · exact pair fT408bl gT408bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT408bh :x.j ≤ 40
      · exact pair fT408bhl gT408bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT408bhh gT408bhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT408:Packing rootT408 vT408:=
  ⟨checkT408 (Or.inl rfl),checkT408 (Or.inr (Or.inl rfl)),checkT408 (Or.inr (Or.inr rfl))⟩
def Yps:Pass86.Tag:=⟨rootT408,vT408,by decide,by decide,packT408⟩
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
def vT409:Shape:= ⟨645546951002450534400,2922991635135297484800,39223256092412313600⟩
def rootT409:Shape:= ⟨107,55,17⟩
def tT409all:Shape:= ⟨9312054722513675816,84598869884955482585,122684973182712174277⟩
theorem fT409all:Front rootT409 vT409 tT409all 90 2 14:=
front93 [] (by decide +kernel)
theorem gT409all:Back rootT409 tT409all 71 2 39:=
back93 [4,5,6,8,9,11,14,16,20,23,25,28,30,32,33,35,37,38] (by decide +kernel)
def tT409alh:Shape:= ⟨9312054722513675816,103632526267440750277,154423195871139072000⟩
theorem fT409alh:Front rootT409 vT409 tT409alh 90 15 27:=
front93 [21] (by decide +kernel)
theorem gT409alh:Back rootT409 tT409alh 91 2 40:=
back93 [4,5,6,8,9,11,14,16,19,21,23,24,26,29,31,32,33,34,35,36,38] (by decide +kernel)
def tT409ahl:Shape:= ⟨6446967820480750934,115400370229954099200,179493663910013568000⟩
theorem fT409ahl:Front rootT409 vT409 tT409ahl 90 28 40:=
front93 [31,34] (by decide +kernel)
theorem gT409ahl:Back rootT409 tT409ahl 106 2 27:=
back93 [5,8,11,14,16,18,20,21,23,24,26] (by decide +kernel)
def tT409ahh:Shape:= ⟨2865873228782361600,115400370229954099200,179493663910013568000⟩
theorem fT409ahh:Front rootT409 vT409 tT409ahh 90 41 53:=
front93 [47] (by decide +kernel)
theorem gT409ahh:Back rootT409 tT409ahh 106 2 14:=
back93 [5,8,11] (by decide +kernel)
def tT409bl:Shape:= ⟨11460900703220025600,70125259891088832000,99723819503891059200⟩
theorem fT409bl:Front rootT409 vT409 tT409bl 106 2 27:=
front93 [14] (by decide +kernel)
theorem gT409bl:Back rootT409 tT409bl 16 2 48:=
back93 [7,13,25,31,37,43,46,47] (by decide +kernel)
def tT409bhl:Shape:= ⟨6446967820480750934,40198552722181188267,57445451334516838400⟩
theorem fT409bhl:Front rootT409 vT409 tT409bhl 106 28 40:=
front93 [] (by decide +kernel)
theorem gT409bhl:Back rootT409 tT409bhl 16 2 27:=
back93 [5,8,14,18,21,24,26] (by decide +kernel)
def tT409bhh:Shape:= ⟨2865873228782361600,19322163705828556800,29070855676766592000⟩
theorem fT409bhh:Front rootT409 vT409 tT409bhh 106 41 53:=
front93 [47] (by decide +kernel)
theorem gT409bhh:Back rootT409 tT409bhh 16 2 14:=
back93 [5,8,11] (by decide +kernel)
theorem checkT409 (ha:Ray a):PairCheck rootT409 vT409 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT409 107 55 z ≤ dot vT409 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 107 at hb
  change x.j + y.j ≤ 55 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT409a :x.j ≤ 27
    · by_cases hT409al :x.j ≤ 14
      · exact pair fT409all gT409all hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT409alh gT409alh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT409ah :x.j ≤ 40
      · exact pair fT409ahl gT409ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT409ahh gT409ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT409b :x.j ≤ 27
    · exact pair fT409bl gT409bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT409bh :x.j ≤ 40
      · exact pair fT409bhl gT409bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT409bhh gT409bhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT409:Packing rootT409 vT409:=
  ⟨checkT409 (Or.inl rfl),checkT409 (Or.inr (Or.inl rfl)),checkT409 (Or.inr (Or.inr rfl))⟩
def Ypt:Pass86.Tag:=⟨rootT409,vT409,by decide,by decide,packT409⟩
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
def vT410:Shape:= ⟨670502023064976384000,2954232811768461004800,57180022340631091200⟩
def rootT410:Shape:= ⟨106,56,17⟩
def tT410al:Shape:= ⟨12177185803092841412,110278501268458724895,159733557080277341365⟩
theorem fT410al:Front rootT410 vT410 tT410al 90 2 28:=
front93 [8,15,22] (by decide +kernel)
theorem gT410al:Back rootT410 tT410al 92 2 52:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,43,44,45,46,47,48,49,50,51] (by decide +kernel)
def tT410ah:Shape:= ⟨6446967820480750934,114321804628125081600,177822299374088601600⟩
theorem fT410ah:Front rootT410 vT410 tT410ah 90 29 54:=
front93 [32,35,41,45,48] (by decide +kernel)
theorem gT410ah:Back rootT410 tT410ah 105 2 27:=
back93 [5,8,11,14,16,18,20,21,23,24,26] (by decide +kernel)
def tT410bl:Shape:= ⟨10744616949412290560,65854178338431262720,93684315578318653440⟩
theorem fT410bl:Front rootT410 vT410 tT410bl 105 2 28:=
front93 [15] (by decide +kernel)
theorem gT410bl:Back rootT410 tT410bl 15 2 45:=
back93 [7,12,23,29,34,40,43,44] (by decide +kernel)
def tT410bh:Shape:= ⟨6446967820480750934,40198552722181188267,57445451334516838400⟩
theorem fT410bh:Front rootT410 vT410 tT410bh 105 29 54:=
front93 [41,48] (by decide +kernel)
theorem gT410bh:Back rootT410 tT410bh 15 2 27:=
back93 [5,8,14,18,21,24,26] (by decide +kernel)
theorem checkT410 (ha:Ray a):PairCheck rootT410 vT410 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT410 106 56 z ≤ dot vT410 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 106 at hb
  change x.j + y.j ≤ 56 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT410a :x.j ≤ 28
    · exact pair fT410al gT410al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT410ah gT410ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT410b :x.j ≤ 28
    · exact pair fT410bl gT410bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT410bh gT410bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT410:Packing rootT410 vT410:=
  ⟨checkT410 (Or.inl rfl),checkT410 (Or.inr (Or.inl rfl)),checkT410 (Or.inr (Or.inr rfl))⟩
def Ypu:Pass86.Tag:=⟨rootT410,vT410,by decide,by decide,packT410⟩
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
def vT411:Shape:= ⟨830952182550707712000,4425058810878891724800,71802306027699148800⟩
def rootT411:Shape:= ⟨145,62,19⟩
def tT411al:Shape:= ⟨12893472024686557867,134558334979965917867,196207309269263232000⟩
theorem fT411al:Front rootT411 vT411 tT411al 90 2 31:=
front93 [16] (by decide +kernel)
theorem gT411al:Back rootT411 tT411al 116 2 54:=
back93 [5,8,10,12,14,15,17,19,22,25,28,32,35,38,41,43,45,47,48,50,51,53] (by decide +kernel)
def tT411ah:Shape:= ⟨7163232505033175040,156385863099456768000,243005516275162291200⟩
theorem fT411ah:Front rootT411 vT411 tT411ah 90 32 60:=
front93 [39,46,53,55,57] (by decide +kernel)
theorem gT411ah:Back rootT411 tT411ah 144 2 30:=
back93 [5,7,9,11,13,16,20,23,25,27,29] (by decide +kernel)
def tT411bl:Shape:= ⟨13609759190887348548,82934561290373691285,117842082164618706190⟩
theorem fT411bl:Front rootT411 vT411 tT411bl 144 2 31:=
front93 [5,9,16] (by decide +kernel)
theorem gT411bl:Back rootT411 tT411bl 54 2 60:=
back93 [5,7,9,13,16,20,24,31,35,39,46,53,55,56,57] (by decide +kernel)
def tT411bh:Shape:= ⟨7163232505033175040,64137822543809986560,93108409509843287040⟩
theorem fT411bh:Front rootT411 vT411 tT411bh 144 32 60:=
front93 [46,53,55,57] (by decide +kernel)
theorem gT411bh:Back rootT411 tT411bh 54 2 30:=
back93 [5,7,9,11,13,16,20,23,25,26,27,29] (by decide +kernel)
theorem checkT411 (ha:Ray a):PairCheck rootT411 vT411 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT411 145 62 z ≤ dot vT411 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 145 at hb
  change x.j + y.j ≤ 62 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT411a :x.j ≤ 31
    · exact pair fT411al gT411al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT411ah gT411ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT411b :x.j ≤ 31
    · exact pair fT411bl gT411bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT411bh gT411bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT411:Packing rootT411 vT411:=
  ⟨checkT411 (Or.inl rfl),checkT411 (Or.inr (Or.inl rfl)),checkT411 (Or.inr (Or.inr rfl))⟩
def Ypv:Pass86.Tag:=⟨rootT411,vT411,by decide,by decide,packT411⟩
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
def vT412:Shape:= ⟨670502023064976384000,3130474405768477747200,59946400335481804800⟩
def rootT412:Shape:= ⟨113,56,17⟩
def tT412al:Shape:= ⟨12177185803092841412,113135933802083490636,164031329303174779483⟩
theorem fT412al:Front rootT412 vT412 tT412al 90 2 28:=
front93 [8,15,22] (by decide +kernel)
theorem gT412al:Back rootT412 tT412al 95 2 52:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,43,44,45,46,47,48,49,50,51] (by decide +kernel)
def tT412ah:Shape:= ⟨6446967820480750934,121871763840928204800,189521851125563366400⟩
theorem fT412ah:Front rootT412 vT412 tT412ah 90 29 54:=
front93 [35,41,48] (by decide +kernel)
theorem gT412ah:Back rootT412 tT412ah 112 2 27:=
back93 [5,8,11,14,16,18,20,21,23,24,26] (by decide +kernel)
def tT412bl:Shape:= ⟨12177185803092841412,74395606915167292236,105763277025504623436⟩
theorem fT412bl:Front rootT412 vT412 tT412bl 112 2 28:=
front93 [8,15] (by decide +kernel)
theorem gT412bl:Back rootT412 tT412bl 22 2 54:=
back93 [8,15,28,35,41,45,48,50,51] (by decide +kernel)
def tT412bh:Shape:= ⟨6446967820480750934,40198552722181188267,57445451334516838400⟩
theorem fT412bh:Front rootT412 vT412 tT412bh 112 29 54:=
front93 [41,48] (by decide +kernel)
theorem gT412bh:Back rootT412 tT412bh 22 2 27:=
back93 [5,8,14,18,21,24,26] (by decide +kernel)
theorem checkT412 (ha:Ray a):PairCheck rootT412 vT412 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT412 113 56 z ≤ dot vT412 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 113 at hb
  change x.j + y.j ≤ 56 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT412a :x.j ≤ 28
    · exact pair fT412al gT412al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT412ah gT412ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT412b :x.j ≤ 28
    · exact pair fT412bl gT412bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT412bh gT412bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT412:Packing rootT412 vT412:=
  ⟨checkT412 (Or.inl rfl),checkT412 (Or.inr (Or.inl rfl)),checkT412 (Or.inr (Or.inr rfl))⟩
def Ypw:Pass86.Tag:=⟨rootT412,vT412,by decide,by decide,packT412⟩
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
def vT413:Shape:= ⟨695901692145312460800,3137649704374735872000,80620148851964928000⟩
def rootT413:Shape:= ⟨111,57,17⟩
def tT413al:Shape:= ⟨12177185803092841412,112183456290875235389,162598738562208966777⟩
theorem fT413al:Front rootT413 vT413 tT413al 90 2 28:=
front93 [8,15,22] (by decide +kernel)
theorem gT413al:Back rootT413 tT413al 94 2 52:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,43,44,45,46,47,48,49,50,51] (by decide +kernel)
def tT413ah:Shape:= ⟨6446967820480750934,119714632637270169600,186179122053713433600⟩
theorem fT413ah:Front rootT413 vT413 tT413ah 90 29 55:=
front93 [35,39,42,49] (by decide +kernel)
theorem gT413ah:Back rootT413 tT413ah 110 2 28:=
back93 [5,8,10,12,14,15,17,19,22,25,26,27] (by decide +kernel)
def tT413b:Shape:= ⟨12177185803092841412,74395606915167292236,105763277025504623436⟩
theorem fT413b:Front rootT413 vT413 tT413b 110 2 55:=
front93 [8,15,28,35,42,46,49,50,51,52] (by decide +kernel)
theorem gT413b:Back rootT413 tT413b 20 2 55:=
back93 [8,15,28,35,42,46,49,50,51,52,54] (by decide +kernel)
theorem checkT413 (ha:Ray a):PairCheck rootT413 vT413 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT413 111 57 z ≤ dot vT413 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 111 at hb
  change x.j + y.j ≤ 57 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT413a :x.j ≤ 28
    · exact pair fT413al gT413al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT413ah gT413ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fT413b gT413b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT413:Packing rootT413 vT413:=
  ⟨checkT413 (Or.inl rfl),checkT413 (Or.inr (Or.inl rfl)),checkT413 (Or.inr (Or.inr rfl))⟩
def Ypx:Pass86.Tag:=⟨rootT413,vT413,by decide,by decide,packT413⟩
end
end Koala6979.Solve12.Packs
