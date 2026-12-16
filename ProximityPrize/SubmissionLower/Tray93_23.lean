import ProximityPrize.SubmissionLower.Tray93_15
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
def vT207:Shape:= ⟨775410476692817203200,4361160359812065177600,98898008018805964800⟩
def rootT207:Shape:= ⟨149,60,18⟩
def tT207al:Shape:= ⟨12893472024686557867,134558334979965917867,196207309269263232000⟩
theorem fT207al:Front rootT207 vT207 tT207al 90 2 30:=
front93 [9,16] (by decide +kernel)
theorem gT207al:Back rootT207 tT207al 116 2 54:=
back93 [5,8,10,12,14,15,17,19,22,25,28,32,35,38,41,43,45,47,48,50,51,53] (by decide +kernel)
def tT207ah:Shape:= ⟨6446967820480750934,160700125506772838400,249690974418862156800⟩
theorem fT207ah:Front rootT207 vT207 tT207ah 90 31 58:=
front93 [44,51] (by decide +kernel)
theorem gT207ah:Back rootT207 tT207ah 148 2 29:=
back93 [5,8,10,12,14,15,17,19,22,26] (by decide +kernel)
def tT207b:Shape:= ⟨12893472024686557867,79306317137785309867,112766598317891114667⟩
theorem fT207b:Front rootT207 vT207 tT207b 148 2 58:=
front93 [9,16,30,37,44,48,51,53,55] (by decide +kernel)
theorem gT207b:Back rootT207 tT207b 58 2 58:=
back93 [5,7,9,13,16,20,23,27,30,34,37,41,44,46,48,50,51,53,55,57] (by decide +kernel)
theorem checkT207 (ha:Ray a):PairCheck rootT207 vT207 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT207 149 60 z ≤ dot vT207 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 149 at hb
  change x.j + y.j ≤ 60 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT207a :x.j ≤ 30
    · exact pair fT207al gT207al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT207ah gT207ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fT207b gT207b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT207:Packing rootT207 vT207:=
  ⟨checkT207 (Or.inl rfl),checkT207 (Or.inr (Or.inl rfl)),checkT207 (Or.inr (Or.inr rfl))⟩
def Yhz:Pass86.Tag:=⟨rootT207,vT207,by decide,by decide,packT207⟩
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
def vT208:Shape:= ⟨775410476692817203200,4334105801832102144000,98404011825107558400⟩
def rootT208:Shape:= ⟨148,60,18⟩
def tT208al:Shape:= ⟨12893472024686557867,134558334979965917867,196207309269263232000⟩
theorem fT208al:Front rootT208 vT208 tT208al 90 2 30:=
front93 [9,16] (by decide +kernel)
theorem gT208al:Back rootT208 tT208al 116 2 54:=
back93 [5,8,10,12,14,15,17,19,22,25,28,32,35,38,41,43,45,47,48,50,51,53] (by decide +kernel)
def tT208ah:Shape:= ⟨6446967820480750934,159621559904943820800,248019609882937190400⟩
theorem fT208ah:Front rootT208 vT208 tT208ah 90 31 58:=
front93 [44,51] (by decide +kernel)
theorem gT208ah:Back rootT208 tT208ah 147 2 29:=
back93 [5,8,10,12,14,15,17,19,22,26] (by decide +kernel)
def tT208b:Shape:= ⟨12893472024686557867,78665341832096494934,111802695877152486400⟩
theorem fT208b:Front rootT208 vT208 tT208b 147 2 58:=
front93 [9,16,30,37,44,48,51,53,55] (by decide +kernel)
theorem gT208b:Back rootT208 tT208b 57 2 58:=
back93 [5,7,9,13,16,20,23,27,30,34,37,41,44,46,48,50,51,53,55,57] (by decide +kernel)
theorem checkT208 (ha:Ray a):PairCheck rootT208 vT208 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT208 148 60 z ≤ dot vT208 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 148 at hb
  change x.j + y.j ≤ 60 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT208a :x.j ≤ 30
    · exact pair fT208al gT208al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT208ah gT208ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fT208b gT208b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT208:Packing rootT208 vT208:=
  ⟨checkT208 (Or.inl rfl),checkT208 (Or.inr (Or.inl rfl)),checkT208 (Or.inr (Or.inr rfl))⟩
def Yia:Pass86.Tag:=⟨rootT208,vT208,by decide,by decide,packT208⟩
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
def vT209:Shape:= ⟨483161965535791411200,3331308936286007193600,99886000406202777600⟩
def rootT209:Shape:= ⟨147,48,14⟩
def tT209al:Shape:= ⟨10028334830112153600,119339843848388373943,179493663910013568000⟩
theorem fT209al:Front rootT209 vT209 tT209al 90 2 24:=
front93 [7,13] (by decide +kernel)
theorem gT209al:Back rootT209 tT209al 106 2 46:=
back93 [4,5,6,7,10,13,16,19,22,24,26,27,29,30,32,33,35,38,41,44] (by decide +kernel)
def tT209ah:Shape:= ⟨5014464603497472000,150993035090311680000,234648693595537459200⟩
theorem fT209ah:Front rootT209 vT209 tT209ah 90 25 46:=
front93 [35,41] (by decide +kernel)
theorem gT209ah:Back rootT209 tT209ah 139 2 23:=
back93 [4,5,6,7,10,12,14,15,17,18,20,21] (by decide +kernel)
def tT209b:Shape:= ⟨10028334830112153600,71743640601614613943,102937092583453867886⟩
theorem fT209b:Front rootT209 vT209 tT209b 146 2 46:=
front93 [7,13,24,30,35,38,41,44] (by decide +kernel)
theorem gT209b:Back rootT209 tT209b 56 2 46:=
back93 [4,7,10,13,16,19,22,24,27,30,32,33,35,38,41,44] (by decide +kernel)
theorem checkT209 (ha:Ray a):PairCheck rootT209 vT209 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT209 147 48 z ≤ dot vT209 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 147 at hb
  change x.j + y.j ≤ 48 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT209a :x.j ≤ 24
    · exact pair fT209al gT209al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT209ah gT209ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fT209b gT209b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT209:Packing rootT209 vT209:=
  ⟨checkT209 (Or.inl rfl),checkT209 (Or.inr (Or.inl rfl)),checkT209 (Or.inr (Or.inr rfl))⟩
def Yib:Pass86.Tag:=⟨rootT209,vT209,by decide,by decide,packT209⟩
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
def vT210:Shape:= ⟨695901692145312460800,3803820861695006822400,93464049888123494400⟩
def rootT210:Shape:= ⟨137,57,17⟩
def tT210al:Shape:= ⟨12177185803092841412,124565663936582553600,181222418194764531953⟩
theorem fT210al:Front rootT210 vT210 tT210al 90 2 28:=
front93 [8,15] (by decide +kernel)
theorem gT210al:Back rootT210 tT210al 107 2 52:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,43,44,45,46,47,48,49,50,51] (by decide +kernel)
def tT210ah:Shape:= ⟨6446967820480750934,147757338284824627200,229634599987762560000⟩
theorem fT210ah:Front rootT210 vT210 tT210ah 90 29 55:=
front93 [35,42,49] (by decide +kernel)
theorem gT210ah:Back rootT210 tT210ah 136 2 28:=
back93 [5,8,10,12,14,15,17,19,22,25,26,27] (by decide +kernel)
def tT210b:Shape:= ⟨12177185803092841412,74395606915167292236,105763277025504623436⟩
theorem fT210b:Front rootT210 vT210 tT210b 136 2 55:=
front93 [8,15,28,35,42,46,49,50,51,52] (by decide +kernel)
theorem gT210b:Back rootT210 tT210b 46 2 55:=
back93 [5,8,12,15,22,28,35,42,46,49,50,51,52,54] (by decide +kernel)
theorem checkT210 (ha:Ray a):PairCheck rootT210 vT210 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT210 137 57 z ≤ dot vT210 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 137 at hb
  change x.j + y.j ≤ 57 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT210a :x.j ≤ 28
    · exact pair fT210al gT210al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT210ah gT210ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fT210b gT210b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT210:Packing rootT210 vT210:=
  ⟨checkT210 (Or.inl rfl),checkT210 (Or.inr (Or.inl rfl)),checkT210 (Or.inr (Or.inr rfl))⟩
def Yic:Pass86.Tag:=⟨rootT210,vT210,by decide,by decide,packT210⟩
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
def vT211:Shape:= ⟨645546951002450534400,4035966445048230604800,52561144452636057600⟩
def rootT211:Shape:= ⟨152,55,17⟩
def tT211all:Shape:= ⟨9312054722513675816,106487574724813540431,159437289478913971200⟩
theorem fT211all:Front rootT211 vT211 tT211all 90 2 14:=
front93 [] (by decide +kernel)
theorem gT211all:Back rootT211 tT211all 94 2 39:=
back93 [4,5,6,8,9,11,14,16,20,23,25,28,30,32,33,35,37,38] (by decide +kernel)
def tT211alh:Shape:= ⟨9312054722513675816,124569548288174544739,191193215661488332800⟩
theorem fT211alh:Front rootT211 vT211 tT211alh 90 15 27:=
front93 [] (by decide +kernel)
theorem gT211alh:Back rootT211 tT211alh 113 2 40:=
back93 [4,5,6,8,9,11,14,16,19,21,23,24,26,29,31,32,33,34,35,36,38] (by decide +kernel)
def tT211ahl:Shape:= ⟨6446967820480750934,144521641479337574400,224620506379987660800⟩
theorem fT211ahl:Front rootT211 vT211 tT211ahl 90 28 40:=
front93 [] (by decide +kernel)
theorem gT211ahl:Back rootT211 tT211ahl 133 2 27:=
back93 [5,8,11,14,16,18,20,21,23,24,26] (by decide +kernel)
def tT211ahh:Shape:= ⟨2865873228782361600,163935822312259891200,254705068026637056000⟩
theorem fT211ahh:Front rootT211 vT211 tT211ahh 90 41 53:=
front93 [47] (by decide +kernel)
theorem gT211ahh:Back rootT211 tT211ahh 151 2 14:=
back93 [5,8,11] (by decide +kernel)
def tT211bllll:Shape:= ⟨11460900703220025600,79337613658592390400,113582144231719651200⟩
theorem fT211bllll:Front rootT211 vT211 tT211bllll 151 2 5:=
front93 [] (by decide +kernel)
theorem gT211bllll:Back rootT211 tT211bllll 61 2 49:=
back93 [4,7,10,13,16,19,22,25,28,31,34,37,40,43,44,45,46,47,48] (by decide +kernel)
def tT211blllh:Shape:= ⟨11460900703220025600,79337613658592390400,113582144231719651200⟩
theorem fT211blllh:Front rootT211 vT211 tT211blllh 151 6 8:=
front93 [] (by decide +kernel)
theorem gT211blllh:Back rootT211 tT211blllh 61 2 49:=
back93 [4,7,10,13,16,19,22,25,28,31,34,37,40,43,44,45,46,47,48] (by decide +kernel)
def tT211bllh:Shape:= ⟨10744616949412290560,77921605231632773120,111841076145254051840⟩
theorem fT211bllh:Front rootT211 vT211 tT211bllh 151 9 14:=
front93 [] (by decide +kernel)
theorem gT211bllh:Back rootT211 tT211bllh 61 2 46:=
back93 [4,7,10,13,16,19,22,24,27,30,35,38,41,44] (by decide +kernel)
def tT211blh:Shape:= ⟨9312054722513675816,75082041693712848739,108359064695380294893⟩
theorem fT211blh:Front rootT211 vT211 tT211blh 151 15 27:=
front93 [] (by decide +kernel)
theorem gT211blh:Back rootT211 tT211blh 61 2 40:=
back93 [4,6,8,9,11,14,16,19,21,23,24,26,29,31,34,35,36,38] (by decide +kernel)
def tT211bhl:Shape:= ⟨6446967820480750934,69349249309423650134,104282259793390080000⟩
theorem fT211bhl:Front rootT211 vT211 tT211bhl 151 28 40:=
front93 [] (by decide +kernel)
theorem gT211bhl:Back rootT211 tT211bhl 61 2 27:=
back93 [5,8,11,14,16,18,20,21,23,24,26] (by decide +kernel)
def tT211bhhl:Shape:= ⟨2865873228782361600,66864918147648307200,104282259793390080000⟩
theorem fT211bhhl:Front rootT211 vT211 tT211bhhl 151 41 47:=
front93 [] (by decide +kernel)
theorem gT211bhhl:Back rootT211 tT211bhhl 61 2 14:=
back93 [5,8,11] (by decide +kernel)
def tT211bhhhl:Shape:= ⟨1433969331251712000,66864918147648307200,104282259793390080000⟩
theorem fT211bhhhl:Front rootT211 vT211 tT211bhhhl 151 48 50:=
front93 [] (by decide +kernel)
theorem gT211bhhhl:Back rootT211 tT211bhhhl 61 2 7:=
back93 [4,5,6] (by decide +kernel)
def tT211bhhhhlla:Shape:= ⟨979771007352268800,66864918147648307200,104282259793390080000⟩
theorem fT211bhhhhlla:Front rootT211 vT211 tT211bhhhhlla 121 51 51:=
front93 [] (by decide +kernel)
theorem gT211bhhhhlla:Back rootT211 tT211bhhhhlla 61 2 4:=
back93 [] (by decide +kernel)
def tT211bhhhhllb:Shape:= ⟨979771007352268800,33429384490948761600,52469959179716121600⟩
theorem fT211bhhhhllb:Front rootT211 vT211 tT211bhhhhllb 151 51 51:=
front93 [] (by decide +kernel)
theorem gT211bhhhhllb:Back rootT211 tT211bhhhhllb 30 2 4:=
back93 [] (by decide +kernel)
def tT211bhhhhlh:Shape:= ⟨979771007352268800,66864918147648307200,104282259793390080000⟩
theorem fT211bhhhhlh:Front rootT211 vT211 tT211bhhhhlh 151 52 52:=
front93 [] (by decide +kernel)
theorem gT211bhhhhlh:Back rootT211 tT211bhhhhlh 61 2 3:=
back93 [] (by decide +kernel)
def tT211bhhhhh:Shape:= ⟨979771007352268800,66864918147648307200,104282259793390080000⟩
theorem fT211bhhhhh:Front rootT211 vT211 tT211bhhhhh 151 53 53:=
front93 [] (by decide +kernel)
theorem gT211bhhhhh:Back rootT211 tT211bhhhhh 61 2 2:=
back93 [] (by decide +kernel)
theorem checkT211 (ha:Ray a):PairCheck rootT211 vT211 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT211 152 55 z ≤ dot vT211 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 152 at hb
  change x.j + y.j ≤ 55 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT211a :x.j ≤ 27
    · by_cases hT211al :x.j ≤ 14
      · exact pair fT211all gT211all hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT211alh gT211alh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT211ah :x.j ≤ 40
      · exact pair fT211ahl gT211ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT211ahh gT211ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT211b :x.j ≤ 27
    · by_cases hT211bl :x.j ≤ 14
      · by_cases hT211bll :x.j ≤ 8
        · by_cases hT211blll :x.j ≤ 5
          · exact pair fT211bllll gT211bllll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
          · exact pair fT211blllh gT211blllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · exact pair fT211bllh gT211bllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT211blh gT211blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT211bh :x.j ≤ 40
      · exact pair fT211bhl gT211bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · by_cases hT211bhh :x.j ≤ 47
        · exact pair fT211bhhl gT211bhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · by_cases hT211bhhh :x.j ≤ 50
          · exact pair fT211bhhhl gT211bhhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
          · by_cases hT211bhhhh :x.j ≤ 52
            · by_cases hT211bhhhhl :x.j ≤ 51
              · by_cases hT211bhhhhll :x.b ≤ 121
                · exact pair fT211bhhhhlla gT211bhhhhlla hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
                · exact pair fT211bhhhhllb gT211bhhhhllb hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
              · exact pair fT211bhhhhlh gT211bhhhhlh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
            · exact pair fT211bhhhhh gT211bhhhhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT211:Packing rootT211 vT211:=
  ⟨checkT211 (Or.inl rfl),checkT211 (Or.inr (Or.inl rfl)),checkT211 (Or.inr (Or.inr rfl))⟩
def Yid:Pass86.Tag:=⟨rootT211,vT211,by decide,by decide,packT211⟩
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
def vT212:Shape:= ⟨803131929706738176000,4129529351926271385600,47522386627662643200⟩
def rootT212:Shape:= ⟨137,61,19⟩
def tT212al:Shape:= ⟨12893472024686557867,128842608996292061867,187261315836297463467⟩
theorem fT212al:Front rootT212 vT212 tT212al 90 2 30:=
front93 [9,16] (by decide +kernel)
theorem gT212al:Back rootT212 tT212al 110 2 54:=
back93 [5,8,10,12,14,15,19,22,25,28,32,35,38,41,43,45,47,48,50,51,53] (by decide +kernel)
def tT212ahl:Shape:= ⟨7163232505033175040,144521641479337574400,224620506379987660800⟩
theorem fT212ahl:Front rootT212 vT212 tT212ahl 90 31 45:=
front93 [38] (by decide +kernel)
theorem gT212ahl:Back rootT212 tT212ahl 133 2 30:=
back93 [5,7,9,11,13,16,20,23,25,27,29] (by decide +kernel)
def tT212ahh:Shape:= ⟨3582031125505044480,147757338284824627200,229634599987762560000⟩
theorem fT212ahh:Front rootT212 vT212 tT212ahh 90 46 59:=
front93 [52,56] (by decide +kernel)
theorem gT212ahh:Back rootT212 tT212ahh 136 2 15:=
back93 [5,8,10,12,14] (by decide +kernel)
def tT212bll:Shape:= ⟨12893472024686557867,78665341832096494934,111802695877152486400⟩
theorem fT212bll:Front rootT212 vT212 tT212bll 136 2 16:=
front93 [9] (by decide +kernel)
theorem gT212bll:Back rootT212 tT212bll 46 2 55:=
back93 [5,8,12,15,22,28,35,42,49,52,53,54] (by decide +kernel)
def tT212blh:Shape:= ⟨10028334830112153600,62224399952259861943,88611184423272949029⟩
theorem fT212blh:Front rootT212 vT212 tT212blh 136 17 30:=
front93 [] (by decide +kernel)
theorem gT212blh:Back rootT212 tT212blh 46 2 44:=
back93 [4,7,10,12,15,18,23,26,29,32,34,37,38,39,41,42] (by decide +kernel)
def tT212bhl:Shape:= ⟨7163232505033175040,56532465850072596480,81647681620750556160⟩
theorem fT212bhl:Front rootT212 vT212 tT212bhl 136 31 45:=
front93 [] (by decide +kernel)
theorem gT212bhl:Back rootT212 tT212bhl 46 2 30:=
back93 [5,7,9,11,13,16,20,23,25,26,27,29] (by decide +kernel)
def tT212bhh:Shape:= ⟨3582031125505044480,50686434120213043200,79211791754515584000⟩
theorem fT212bhh:Front rootT212 vT212 tT212bhh 136 46 59:=
front93 [52,56] (by decide +kernel)
theorem gT212bhh:Back rootT212 tT212bhh 46 2 15:=
back93 [5,8,10,11,12,14] (by decide +kernel)
theorem checkT212 (ha:Ray a):PairCheck rootT212 vT212 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT212 137 61 z ≤ dot vT212 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 137 at hb
  change x.j + y.j ≤ 61 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT212a :x.j ≤ 30
    · exact pair fT212al gT212al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT212ah :x.j ≤ 45
      · exact pair fT212ahl gT212ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT212ahh gT212ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT212b :x.j ≤ 30
    · by_cases hT212bl :x.j ≤ 16
      · exact pair fT212bll gT212bll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT212blh gT212blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT212bh :x.j ≤ 45
      · exact pair fT212bhl gT212bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT212bhh gT212bhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT212:Packing rootT212 vT212:=
  ⟨checkT212 (Or.inl rfl),checkT212 (Or.inr (Or.inl rfl)),checkT212 (Or.inr (Or.inr rfl))⟩
def Yie:Pass86.Tag:=⟨rootT212,vT212,by decide,by decide,packT212⟩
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
def vT213:Shape:= ⟨573201118408555008000,3156170518071144345600,44854808955617894400⟩
def rootT213:Shape:= ⟨125,52,16⟩
def tT213all:Shape:= ⟨9312054722513675816,93164015257073853047,136038185975964441600⟩
theorem fT213all:Front rootT213 vT213 tT213all 90 2 14:=
front93 [] (by decide +kernel)
theorem gT213all:Back rootT213 tT213all 80 2 39:=
back93 [4,5,6,8,9,11,14,16,20,23,25,28,30,32,33,35,37,38] (by decide +kernel)
def tT213alh:Shape:= ⟨8595777129542272000,108859079332166195200,166122747622613836800⟩
theorem fT213alh:Front rootT213 vT213 tT213alh 90 15 26:=
front93 [] (by decide +kernel)
theorem gT213alh:Back rootT213 tT213alh 98 2 37:=
back93 [4,5,6,8,10,13,15,17,19,22,24,26,28,29,30,31,32,33,35] (by decide +kernel)
def tT213ah:Shape:= ⟨5730710763630451200,134814551062876416000,209578225556662963200⟩
theorem fT213ah:Front rootT213 vT213 tT213ah 90 27 50:=
front93 [32,38,44,47] (by decide +kernel)
theorem gT213ah:Back rootT213 tT213ah 124 2 25:=
back93 [4,5,6,7,10,13,16,19,22,23,24] (by decide +kernel)
def tT213blll:Shape:= ⟨10028334830112153600,61582204858213346743,87644755305081940115⟩
theorem fT213blll:Front rootT213 vT213 tT213blll 124 2 8:=
front93 [] (by decide +kernel)
theorem gT213blll:Back rootT213 tT213blll 34 2 44:=
back93 [4,7,12,18,23,29,34,37,39,41,42] (by decide +kernel)
def tT213bllh:Shape:= ⟨10028334830112153600,61582204858213346743,87644755305081940115⟩
theorem fT213bllh:Front rootT213 vT213 tT213bllh 124 9 14:=
front93 [] (by decide +kernel)
theorem gT213bllh:Back rootT213 tT213bllh 34 2 43:=
back93 [4,7,12,17,22,28,33,38,41] (by decide +kernel)
def tT213blh:Shape:= ⟨8595777129542272000,53034690187536128000,75565409367951283200⟩
theorem fT213blh:Front rootT213 vT213 tT213blh 124 15 26:=
front93 [] (by decide +kernel)
theorem gT213blh:Back rootT213 tT213blh 34 2 37:=
back93 [4,6,10,13,15,19,24,28,31,33,35] (by decide +kernel)
def tT213bh:Shape:= ⟨5730710763630451200,42256646408782003200,60975530528295206400⟩
theorem fT213bh:Front rootT213 vT213 tT213bh 124 27 50:=
front93 [38,44,47] (by decide +kernel)
theorem gT213bh:Back rootT213 tT213bh 34 2 25:=
back93 [4,7,10,13,16,19,20,21,22,23,24] (by decide +kernel)
theorem checkT213 (ha:Ray a):PairCheck rootT213 vT213 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT213 125 52 z ≤ dot vT213 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 125 at hb
  change x.j + y.j ≤ 52 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT213a :x.j ≤ 26
    · by_cases hT213al :x.j ≤ 14
      · exact pair fT213all gT213all hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT213alh gT213alh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT213ah gT213ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT213b :x.j ≤ 26
    · by_cases hT213bl :x.j ≤ 14
      · by_cases hT213bll :x.j ≤ 8
        · exact pair fT213blll gT213blll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · exact pair fT213bllh gT213bllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT213blh gT213blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT213bh gT213bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT213:Packing rootT213 vT213:=
  ⟨checkT213 (Or.inl rfl),checkT213 (Or.inr (Or.inl rfl)),checkT213 (Or.inr (Or.inr rfl))⟩
def Yif:Pass86.Tag:=⟨rootT213,vT213,by decide,by decide,packT213⟩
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
def vT214:Shape:= ⟨670502023064976384000,3533312334911373158400,66269550037997721600⟩
def rootT214:Shape:= ⟨129,56,17⟩
def tT214al:Shape:= ⟨12177185803092841412,120755753891749532612,175492055230901281130⟩
theorem fT214al:Front rootT214 vT214 tT214al 90 2 28:=
front93 [8,15] (by decide +kernel)
theorem gT214al:Back rootT214 tT214al 103 2 52:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,43,44,45,46,47,48,49,50,51] (by decide +kernel)
def tT214ah:Shape:= ⟨6446967820480750934,139128813470192486400,216263683700362828800⟩
theorem fT214ah:Front rootT214 vT214 tT214ah 90 29 54:=
front93 [35,41,48] (by decide +kernel)
theorem gT214ah:Back rootT214 tT214ah 128 2 27:=
back93 [5,8,11,14,16,18,20,21,23,24,26] (by decide +kernel)
def tT214bl:Shape:= ⟨12177185803092841412,74395606915167292236,105763277025504623436⟩
theorem fT214bl:Front rootT214 vT214 tT214bl 128 2 28:=
front93 [8,15] (by decide +kernel)
theorem gT214bl:Back rootT214 tT214bl 38 2 54:=
back93 [5,8,15,22,28,35,41,45,48,50,51] (by decide +kernel)
def tT214bh:Shape:= ⟨6446967820480750934,47495069425659016534,68446334512395298134⟩
theorem fT214bh:Front rootT214 vT214 tT214bh 128 29 54:=
front93 [41,48] (by decide +kernel)
theorem gT214bh:Back rootT214 tT214bh 38 2 27:=
back93 [5,8,11,14,16,18,20,21,23,24,26] (by decide +kernel)
theorem checkT214 (ha:Ray a):PairCheck rootT214 vT214 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT214 129 56 z ≤ dot vT214 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 129 at hb
  change x.j + y.j ≤ 56 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT214a :x.j ≤ 28
    · exact pair fT214al gT214al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT214ah gT214ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT214b :x.j ≤ 28
    · exact pair fT214bl gT214bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT214bh gT214bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT214:Packing rootT214 vT214:=
  ⟨checkT214 (Or.inl rfl),checkT214 (Or.inr (Or.inl rfl)),checkT214 (Or.inr (Or.inr rfl))⟩
def Yig:Pass86.Tag:=⟨rootT214,vT214,by decide,by decide,packT214⟩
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
def vT215:Shape:= ⟨803131929706738176000,4184725260596400230400,48115181665894809600⟩
def rootT215:Shape:= ⟨139,61,19⟩
def tT215al:Shape:= ⟨12893472024686557867,129795229993571037867,188693906557805277867⟩
theorem fT215al:Front rootT215 vT215 tT215al 90 2 30:=
front93 [9,16] (by decide +kernel)
theorem gT215al:Back rootT215 tT215al 111 2 54:=
back93 [5,8,10,12,14,15,17,19,22,25,28,32,35,38,41,43,45,47,48,50,51,53] (by decide +kernel)
def tT215ahl:Shape:= ⟨7163232505033175040,145600207081166592000,226291870915912627200⟩
theorem fT215ahl:Front rootT215 vT215 tT215ahl 90 31 45:=
front93 [38] (by decide +kernel)
theorem gT215ahl:Back rootT215 tT215ahl 134 2 30:=
back93 [5,7,9,11,13,16,20,23,25,27,29] (by decide +kernel)
def tT215ahh:Shape:= ⟨3582031125505044480,149914469488482662400,232977329059612492800⟩
theorem fT215ahh:Front rootT215 vT215 tT215ahh 90 46 59:=
front93 [52,56] (by decide +kernel)
theorem gT215ahh:Back rootT215 tT215ahh 138 2 15:=
back93 [5,8,10,12,14] (by decide +kernel)
def tT215bll:Shape:= ⟨12893472024686557867,78665341832096494934,111802695877152486400⟩
theorem fT215bll:Front rootT215 vT215 tT215bll 138 2 16:=
front93 [9] (by decide +kernel)
theorem gT215bll:Back rootT215 tT215bll 48 2 55:=
back93 [5,8,12,15,22,28,35,42,49,52,53,54] (by decide +kernel)
def tT215blh:Shape:= ⟨10028334830112153600,64128248082130812343,91476366055309132800⟩
theorem fT215blh:Front rootT215 vT215 tT215blh 138 17 30:=
front93 [] (by decide +kernel)
theorem gT215blh:Back rootT215 tT215blh 48 2 44:=
back93 [4,7,10,12,15,18,23,26,29,32,34,37,38,39,41,42] (by decide +kernel)
def tT215bhl:Shape:= ⟨7163232505033175040,58433805023506944000,84512863593023738880⟩
theorem fT215bhl:Front rootT215 vT215 tT215bhl 138 31 45:=
front93 [] (by decide +kernel)
theorem gT215bhl:Back rootT215 tT215bhl 48 2 30:=
back93 [5,7,9,11,13,16,20,23,25,26,27,29] (by decide +kernel)
def tT215bhh:Shape:= ⟨3582031125505044480,52843565323871078400,82554520826365516800⟩
theorem fT215bhh:Front rootT215 vT215 tT215bhh 138 46 59:=
front93 [52,56] (by decide +kernel)
theorem gT215bhh:Back rootT215 tT215bhh 48 2 15:=
back93 [5,8,10,11,12,14] (by decide +kernel)
theorem checkT215 (ha:Ray a):PairCheck rootT215 vT215 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT215 139 61 z ≤ dot vT215 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 139 at hb
  change x.j + y.j ≤ 61 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT215a :x.j ≤ 30
    · exact pair fT215al gT215al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT215ah :x.j ≤ 45
      · exact pair fT215ahl gT215ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT215ahh gT215ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT215b :x.j ≤ 30
    · by_cases hT215bl :x.j ≤ 16
      · exact pair fT215bll gT215bll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT215blh gT215blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT215bh :x.j ≤ 45
      · exact pair fT215bhl gT215bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT215bhh gT215bhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT215:Packing rootT215 vT215:=
  ⟨checkT215 (Or.inl rfl),checkT215 (Or.inr (Or.inl rfl)),checkT215 (Or.inr (Or.inr rfl))⟩
def Yih:Pass86.Tag:=⟨rootT215,vT215,by decide,by decide,packT215⟩
end
end Koala6979.Solve12.Packs
