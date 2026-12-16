import ProximityPrize.SubmissionLower.Tray93_22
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
def vT270:Shape:= ⟨830952182550707712000,3948335437880022681600,65083959468775987200⟩
def rootT270:Shape:= ⟨128,62,19⟩
def tT270al:Shape:= ⟨12893472024686557867,125984746004455133867,182963543671774020267⟩
theorem fT270al:Front rootT270 vT270 tT270al 90 2 31:=
front93 [9,16] (by decide +kernel)
theorem gT270al:Back rootT270 tT270al 107 2 54:=
back93 [5,8,10,12,14,15,19,22,25,28,32,35,38,41,43,45,47,48,50,51,53] (by decide +kernel)
def tT270ah:Shape:= ⟨7163232505033175040,138050247868363468800,214592319164437862400⟩
theorem fT270ah:Front rootT270 vT270 tT270ah 90 32 60:=
front93 [39,46,53,55,57] (by decide +kernel)
theorem gT270ah:Back rootT270 tT270ah 127 2 30:=
back93 [5,7,9,11,13,16,20,23,25,27,29] (by decide +kernel)
def tT270bl:Shape:= ⟨13609759190887348548,82934561290373691285,117842082164618706190⟩
theorem fT270bl:Front rootT270 vT270 tT270bl 127 2 31:=
front93 [5,9,16] (by decide +kernel)
theorem gT270bl:Back rootT270 tT270bl 37 2 60:=
back93 [5,9,16,24,31,39,46,53,55,56,57] (by decide +kernel)
def tT270bh:Shape:= ⟨7163232505033175040,47976439569618032640,68754362745521233920⟩
theorem fT270bh:Front rootT270 vT270 tT270bh 127 32 60:=
front93 [46,53,55,57] (by decide +kernel)
theorem gT270bh:Back rootT270 tT270bh 37 2 30:=
back93 [5,7,9,11,13,16,20,23,25,26,27,29] (by decide +kernel)
theorem checkT270 (ha:Ray a):PairCheck rootT270 vT270 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT270 128 62 z ≤ dot vT270 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 128 at hb
  change x.j + y.j ≤ 62 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT270a :x.j ≤ 31
    · exact pair fT270al gT270al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT270ah gT270ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT270b :x.j ≤ 31
    · exact pair fT270bl gT270bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT270bh gT270bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT270:Packing rootT270 vT270:=
  ⟨checkT270 (Or.inl rfl),checkT270 (Or.inr (Or.inl rfl)),checkT270 (Or.inr (Or.inr rfl))⟩
def Ykk:Pass86.Tag:=⟨rootT270,vT270,by decide,by decide,packT270⟩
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
def vT271:Shape:= ⟨645546951002450534400,3813371483065643980800,49893566780591308800⟩
def rootT271:Shape:= ⟨143,55,17⟩
def tT271all:Shape:= ⟨9312054722513675816,101729160629192223508,151080466799289139200⟩
theorem fT271all:Front rootT271 vT271 tT271all 90 2 14:=
front93 [] (by decide +kernel)
theorem gT271all:Back rootT271 tT271all 89 2 39:=
back93 [4,5,6,8,9,11,14,16,20,23,25,28,30,32,33,35,37,38] (by decide +kernel)
def tT271alh:Shape:= ⟨9312054722513675816,120762817011677491200,184507757517788467200⟩
theorem fT271alh:Front rootT271 vT271 tT271alh 90 15 27:=
front93 [] (by decide +kernel)
theorem gT271alh:Back rootT271 tT271alh 109 2 40:=
back93 [4,5,6,8,9,11,14,16,19,21,23,24,26,29,31,32,33,34,35,36,38] (by decide +kernel)
def tT271ahl:Shape:= ⟨6446967820480750934,139128813470192486400,216263683700362828800⟩
theorem fT271ahl:Front rootT271 vT271 tT271ahl 90 28 40:=
front93 [] (by decide +kernel)
theorem gT271ahl:Back rootT271 tT271ahl 128 2 27:=
back93 [5,8,11,14,16,18,20,21,23,24,26] (by decide +kernel)
def tT271ahh:Shape:= ⟨2865873228782361600,154228731895798732800,239662787203312358400⟩
theorem fT271ahh:Front rootT271 vT271 tT271ahh 90 41 53:=
front93 [47] (by decide +kernel)
theorem gT271ahh:Back rootT271 tT271ahh 142 2 14:=
back93 [5,8,11] (by decide +kernel)
def tT271blll:Shape:= ⟨11460900703220025600,70766768854184140800,100688827366015104000⟩
theorem fT271blll:Front rootT271 vT271 tT271blll 142 2 8:=
front93 [] (by decide +kernel)
theorem gT271blll:Back rootT271 tT271blll 52 2 49:=
back93 [4,7,10,13,16,19,22,25,28,31,34,37,40,43,44,45,46,47,48] (by decide +kernel)
def tT271bllh:Shape:= ⟨10744616949412290560,69352406929886044160,98947759056268974080⟩
theorem fT271bllh:Front rootT271 vT271 tT271bllh 142 9 14:=
front93 [] (by decide +kernel)
theorem gT271bllh:Back rootT271 tT271bllh 52 2 46:=
back93 [4,7,10,13,16,19,22,24,27,30,35,38,41,44] (by decide +kernel)
def tT271blh:Shape:= ⟨9312054722513675816,66516896321594478277,95465747056781603447⟩
theorem fT271blh:Front rootT271 vT271 tT271blh 142 15 27:=
front93 [] (by decide +kernel)
theorem gT271blh:Back rootT271 tT271blh 52 2 40:=
back93 [4,6,8,9,11,14,16,19,21,26,29,31,34,35,36,38] (by decide +kernel)
def tT271bhl:Shape:= ⟨6446967820480750934,60797613702733141334,89239978970065382400⟩
theorem fT271bhl:Front rootT271 vT271 tT271bhl 142 28 40:=
front93 [] (by decide +kernel)
theorem gT271bhl:Back rootT271 tT271bhl 52 2 27:=
back93 [5,8,11,14,16,18,20,21,23,24,26] (by decide +kernel)
def tT271bhhl:Shape:= ⟨2865873228782361600,57157827731187148800,89239978970065382400⟩
theorem fT271bhhl:Front rootT271 vT271 tT271bhhl 142 41 47:=
front93 [] (by decide +kernel)
theorem gT271bhhl:Back rootT271 tT271bhhl 52 2 14:=
back93 [5,8,11] (by decide +kernel)
def tT271bhhhl:Shape:= ⟨1433969331251712000,57157827731187148800,89239978970065382400⟩
theorem fT271bhhhl:Front rootT271 vT271 tT271bhhhl 142 48 50:=
front93 [] (by decide +kernel)
theorem gT271bhhhl:Back rootT271 tT271bhhhl 52 2 7:=
back93 [4,5,6] (by decide +kernel)
def tT271bhhhhlla:Shape:= ⟨979771007352268800,57157827731187148800,89239978970065382400⟩
theorem fT271bhhhhlla:Front rootT271 vT271 tT271bhhhhlla 116 51 51:=
front93 [] (by decide +kernel)
theorem gT271bhhhhlla:Back rootT271 tT271bhhhhlla 52 2 4:=
back93 [] (by decide +kernel)
def tT271bhhhhllb:Shape:= ⟨979771007352268800,29115122083632691200,45784501036016256000⟩
theorem fT271bhhhhllb:Front rootT271 vT271 tT271bhhhhllb 142 51 51:=
front93 [] (by decide +kernel)
theorem gT271bhhhhllb:Back rootT271 tT271bhhhhllb 26 2 4:=
back93 [] (by decide +kernel)
def tT271bhhhhlh:Shape:= ⟨979771007352268800,57157827731187148800,89239978970065382400⟩
theorem fT271bhhhhlh:Front rootT271 vT271 tT271bhhhhlh 142 52 52:=
front93 [] (by decide +kernel)
theorem gT271bhhhhlh:Back rootT271 tT271bhhhhlh 52 2 3:=
back93 [] (by decide +kernel)
def tT271bhhhhh:Shape:= ⟨979771007352268800,57157827731187148800,89239978970065382400⟩
theorem fT271bhhhhh:Front rootT271 vT271 tT271bhhhhh 142 53 53:=
front93 [] (by decide +kernel)
theorem gT271bhhhhh:Back rootT271 tT271bhhhhh 52 2 2:=
back93 [] (by decide +kernel)
theorem checkT271 (ha:Ray a):PairCheck rootT271 vT271 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT271 143 55 z ≤ dot vT271 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 143 at hb
  change x.j + y.j ≤ 55 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT271a :x.j ≤ 27
    · by_cases hT271al :x.j ≤ 14
      · exact pair fT271all gT271all hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT271alh gT271alh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT271ah :x.j ≤ 40
      · exact pair fT271ahl gT271ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT271ahh gT271ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT271b :x.j ≤ 27
    · by_cases hT271bl :x.j ≤ 14
      · by_cases hT271bll :x.j ≤ 8
        · exact pair fT271blll gT271blll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · exact pair fT271bllh gT271bllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT271blh gT271blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT271bh :x.j ≤ 40
      · exact pair fT271bhl gT271bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · by_cases hT271bhh :x.j ≤ 47
        · exact pair fT271bhhl gT271bhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · by_cases hT271bhhh :x.j ≤ 50
          · exact pair fT271bhhhl gT271bhhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
          · by_cases hT271bhhhh :x.j ≤ 52
            · by_cases hT271bhhhhl :x.j ≤ 51
              · by_cases hT271bhhhhll :x.b ≤ 116
                · exact pair fT271bhhhhlla gT271bhhhhlla hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
                · exact pair fT271bhhhhllb gT271bhhhhllb hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
              · exact pair fT271bhhhhlh gT271bhhhhlh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
            · exact pair fT271bhhhhh gT271bhhhhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT271:Packing rootT271 vT271:=
  ⟨checkT271 (Or.inl rfl),checkT271 (Or.inr (Or.inl rfl)),checkT271 (Or.inr (Or.inr rfl))⟩
def Ykl:Pass86.Tag:=⟨rootT271,vT271,by decide,by decide,packT271⟩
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
def vT272:Shape:= ⟨670502023064976384000,4213101340340009164800,76939865160993331200⟩
def rootT272:Shape:= ⟨156,56,17⟩
def tT272al:Shape:= ⟨12177185803092841412,134090439048665106071,197878673805188198400⟩
theorem fT272al:Front rootT272 vT272 tT272al 90 2 28:=
front93 [8,15] (by decide +kernel)
theorem gT272al:Back rootT272 tT272al 117 2 52:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,43,44,45,46,47,48,49,50,51] (by decide +kernel)
def tT272ah:Shape:= ⟨6446967820480750934,168250084719575961600,261390526170336921600⟩
theorem fT272ah:Front rootT272 vT272 tT272ah 90 29 54:=
front93 [41,48] (by decide +kernel)
theorem gT272ah:Back rootT272 tT272ah 155 2 27:=
back93 [5,8,11,14,16,18,20,21,23,24,26] (by decide +kernel)
def tT272bl:Shape:= ⟨12177185803092841412,84561608465835833224,121053607074200398306⟩
theorem fT272bl:Front rootT272 vT272 tT272bl 155 2 28:=
front93 [8,15] (by decide +kernel)
theorem gT272bl:Back rootT272 tT272bl 65 2 54:=
back93 [5,8,10,12,15,19,22,25,28,32,35,38,41,43,45,47,48,50,51] (by decide +kernel)
def tT272bh:Shape:= ⟨6446967820480750934,73149976245730542934,110967717937089945600⟩
theorem fT272bh:Front rootT272 vT272 tT272bh 155 29 54:=
front93 [41,45,48,50,51] (by decide +kernel)
theorem gT272bh:Back rootT272 tT272bh 65 2 27:=
back93 [5,8,11,14,16,18,20,21,23,24,26] (by decide +kernel)
theorem checkT272 (ha:Ray a):PairCheck rootT272 vT272 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT272 156 56 z ≤ dot vT272 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 156 at hb
  change x.j + y.j ≤ 56 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT272a :x.j ≤ 28
    · exact pair fT272al gT272al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT272ah gT272ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT272b :x.j ≤ 28
    · exact pair fT272bl gT272bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT272bh gT272bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT272:Packing rootT272 vT272:=
  ⟨checkT272 (Or.inl rfl),checkT272 (Or.inr (Or.inl rfl)),checkT272 (Or.inr (Or.inr rfl))⟩
def Ykm:Pass86.Tag:=⟨rootT272,vT272,by decide,by decide,packT272⟩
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
def vT273:Shape:= ⟨803131929706738176000,3439580493549660825600,40112448649760563200⟩
def rootT273:Shape:= ⟨112,61,19⟩
def tT273al:Shape:= ⟨12893472024686557867,117411157028944349867,170070227178203690667⟩
theorem fT273al:Front rootT273 vT273 tT273al 90 2 30:=
front93 [5,9,16,23] (by decide +kernel)
theorem gT273al:Back rootT273 tT273al 98 2 54:=
back93 [5,8,10,12,14,15,19,22,25,28,32,35,38,41,43,45,47,48,50,51,53] (by decide +kernel)
def tT273ahl:Shape:= ⟨7163232505033175040,120793198239099187200,187850486589638400000⟩
theorem fT273ahl:Front rootT273 vT273 tT273ahl 90 31 45:=
front93 [38] (by decide +kernel)
theorem gT273ahl:Back rootT273 tT273ahl 111 2 30:=
back93 [5,7,9,11,13,16,20,23,25,26,27,29] (by decide +kernel)
def tT273ahh:Shape:= ⟨3582031125505044480,120793198239099187200,187850486589638400000⟩
theorem fT273ahh:Front rootT273 vT273 tT273ahh 90 46 59:=
front93 [52,56] (by decide +kernel)
theorem gT273ahh:Back rootT273 tT273ahh 111 2 15:=
back93 [5,8,10,12,14] (by decide +kernel)
def tT273bll:Shape:= ⟨10744616949412290560,65854178338431262720,93684315578318653440⟩
theorem fT273bll:Front rootT273 vT273 tT273bll 111 2 16:=
front93 [] (by decide +kernel)
theorem gT273bll:Back rootT273 tT273bll 21 2 47:=
back93 [4,7,13,24,30,36,39,42,44,45] (by decide +kernel)
def tT273blh:Shape:= ⟨10028334830112153600,61582204858213346743,87644755305081940115⟩
theorem fT273blh:Front rootT273 vT273 tT273blh 111 17 30:=
front93 [] (by decide +kernel)
theorem gT273blh:Back rootT273 tT273blh 21 2 44:=
back93 [4,7,12,23,29,34,37,39,41,42] (by decide +kernel)
def tT273bhl:Shape:= ⟨7163232505033175040,44480040096376135680,63485612649506165760⟩
theorem fT273bhl:Front rootT273 vT273 tT273bhl 111 31 45:=
front93 [] (by decide +kernel)
theorem gT273bhl:Back rootT273 tT273bhl 21 2 30:=
back93 [5,9,16,23,25,27,29] (by decide +kernel)
def tT273bhh:Shape:= ⟨3582031125505044480,25550639173212303360,37427678356391424000⟩
theorem fT273bhh:Front rootT273 vT273 tT273bhh 111 46 59:=
front93 [52,56] (by decide +kernel)
theorem gT273bhh:Back rootT273 tT273bhh 21 2 15:=
back93 [5,8,10,11,12,14] (by decide +kernel)
theorem checkT273 (ha:Ray a):PairCheck rootT273 vT273 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT273 112 61 z ≤ dot vT273 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 112 at hb
  change x.j + y.j ≤ 61 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT273a :x.j ≤ 30
    · exact pair fT273al gT273al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT273ah :x.j ≤ 45
      · exact pair fT273ahl gT273ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT273ahh gT273ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT273b :x.j ≤ 30
    · by_cases hT273bl :x.j ≤ 16
      · exact pair fT273bll gT273bll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT273blh gT273blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT273bh :x.j ≤ 45
      · exact pair fT273bhl gT273bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT273bhh gT273bhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT273:Packing rootT273 vT273:=
  ⟨checkT273 (Or.inl rfl),checkT273 (Or.inr (Or.inl rfl)),checkT273 (Or.inr (Or.inr rfl))⟩
def Ykn:Pass86.Tag:=⟨rootT273,vT273,by decide,by decide,packT273⟩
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
def vT274:Shape:= ⟨775410476692817203200,3738905526272915404800,87536095563742617600⟩
def rootT274:Shape:= ⟨126,60,18⟩
def tT274al:Shape:= ⟨12893472024686557867,124079504009897181867,180098362228758391467⟩
theorem fT274al:Front rootT274 vT274 tT274al 90 2 30:=
front93 [9,16,23] (by decide +kernel)
theorem gT274al:Back rootT274 tT274al 105 2 54:=
back93 [5,8,10,12,14,15,19,22,25,28,32,35,38,41,43,45,47,48,50,51,53] (by decide +kernel)
def tT274ah:Shape:= ⟨6446967820480750934,135893116664705433600,211249590092587929600⟩
theorem fT274ah:Front rootT274 vT274 tT274ah 90 31 58:=
front93 [37,44,51] (by decide +kernel)
theorem gT274ah:Back rootT274 tT274ah 125 2 29:=
back93 [5,8,10,12,14,15,17,19,22,26] (by decide +kernel)
def tT274b:Shape:= ⟨12893472024686557867,78665341832096494934,111802695877152486400⟩
theorem fT274b:Front rootT274 vT274 tT274b 125 2 58:=
front93 [9,16,30,37,44,48,51,53,55] (by decide +kernel)
theorem gT274b:Back rootT274 tT274b 35 2 58:=
back93 [5,9,16,23,30,37,44,48,51,53,55,57] (by decide +kernel)
theorem checkT274 (ha:Ray a):PairCheck rootT274 vT274 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT274 126 60 z ≤ dot vT274 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 126 at hb
  change x.j + y.j ≤ 60 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT274a :x.j ≤ 30
    · exact pair fT274al gT274al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT274ah gT274ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fT274b gT274b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT274:Packing rootT274 vT274:=
  ⟨checkT274 (Or.inl rfl),checkT274 (Or.inr (Or.inl rfl)),checkT274 (Or.inr (Or.inr rfl))⟩
def Yko:Pass86.Tag:=⟨rootT274,vT274,by decide,by decide,packT274⟩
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
def vT275:Shape:= ⟨722190554768511590400,3425250502712533248000,42483628802689228800⟩
def rootT275:Shape:= ⟨119,58,18⟩
def tT275al:Shape:= ⟨12177185803092841412,117898321358124766871,171194283008003843012⟩
theorem fT275al:Front rootT275 vT275 tT275al 90 2 29:=
front93 [8,15,22] (by decide +kernel)
theorem gT275al:Back rootT275 tT275al 100 2 53:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,44,47,50] (by decide +kernel)
def tT275ah:Shape:= ⟨6446967820480750934,128343157451902310400,199550038341113164800⟩
theorem fT275ah:Front rootT275 vT275 tT275ah 90 30 56:=
front93 [36,43,50,53] (by decide +kernel)
theorem gT275ah:Back rootT275 tT275ah 118 2 28:=
back93 [5,8,10,12,14,15,17,19,22,25,26,27] (by decide +kernel)
def tT275bll:Shape:= ⟨11460900703220025600,70125259891088832000,99723819503891059200⟩
theorem fT275bll:Front rootT275 vT275 tT275bll 118 2 15:=
front93 [] (by decide +kernel)
theorem gT275bll:Back rootT275 tT275bll 28 2 48:=
back93 [4,7,13,25,31,37,43,46,47] (by decide +kernel)
def tT275blh:Shape:= ⟨10028334830112153600,61582204858213346743,87644755305081940115⟩
theorem fT275blh:Front rootT275 vT275 tT275blh 118 16 29:=
front93 [] (by decide +kernel)
theorem gT275blh:Back rootT275 tT275blh 28 2 42:=
back93 [4,7,12,22,32,37,40,41] (by decide +kernel)
def tT275bh:Shape:= ⟨6446967820480750934,40198552722181188267,57445451334516838400⟩
theorem fT275bh:Front rootT275 vT275 tT275bh 118 30 56:=
front93 [43,50,53] (by decide +kernel)
theorem gT275bh:Back rootT275 tT275bh 28 2 28:=
back93 [5,8,10,12,15,19,22,25,26,27] (by decide +kernel)
theorem checkT275 (ha:Ray a):PairCheck rootT275 vT275 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT275 119 58 z ≤ dot vT275 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 119 at hb
  change x.j + y.j ≤ 58 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT275a :x.j ≤ 29
    · exact pair fT275al gT275al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT275ah gT275ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT275b :x.j ≤ 29
    · by_cases hT275bl :x.j ≤ 15
      · exact pair fT275bll gT275bll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT275blh gT275blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT275bh gT275bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT275:Packing rootT275 vT275:=
  ⟨checkT275 (Or.inl rfl),checkT275 (Or.inr (Or.inl rfl)),checkT275 (Or.inr (Or.inr rfl))⟩
def Ykp:Pass86.Tag:=⟨rootT275,vT275,by decide,by decide,packT275⟩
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
def vT276:Shape:= ⟨645546951002450534400,2848793314474435276800,38334063535064064000⟩
def rootT276:Shape:= ⟨104,55,17⟩
def tT276all:Shape:= ⟨9312054722513675816,83647187065831219200,121252382333978986339⟩
theorem fT276all:Front rootT276 vT276 tT276all 90 2 14:=
front93 [] (by decide +kernel)
theorem gT276all:Back rootT276 tT276all 70 2 39:=
back93 [4,5,6,8,9,11,14,16,20,23,25,28,30,32,33,35,37,38] (by decide +kernel)
def tT276alh:Shape:= ⟨9312054722513675816,101729160629192223508,151080466799289139200⟩
theorem fT276alh:Front rootT276 vT276 tT276alh 90 15 27:=
front93 [21] (by decide +kernel)
theorem gT276alh:Back rootT276 tT276alh 89 2 40:=
back93 [4,5,6,8,9,11,14,16,19,21,23,24,26,29,31,32,33,34,35,36,38] (by decide +kernel)
def tT276ahl:Shape:= ⟨6446967820480750934,112164673424467046400,174479570302238668800⟩
theorem fT276ahl:Front rootT276 vT276 tT276ahl 90 28 40:=
front93 [31,34,37] (by decide +kernel)
theorem gT276ahl:Back rootT276 tT276ahl 103 2 27:=
back93 [5,8,11,14,16,18,20,21,23,24,26] (by decide +kernel)
def tT276ahh:Shape:= ⟨2865873228782361600,112164673424467046400,174479570302238668800⟩
theorem fT276ahh:Front rootT276 vT276 tT276ahh 90 41 53:=
front93 [44,47] (by decide +kernel)
theorem gT276ahh:Back rootT276 tT276ahh 103 2 14:=
back93 [5,8,11] (by decide +kernel)
def tT276bl:Shape:= ⟨9312054722513675816,57309133620998080985,81605125680873771324⟩
theorem fT276bl:Front rootT276 vT276 tT276bl 103 2 27:=
front93 [14] (by decide +kernel)
theorem gT276bl:Back rootT276 tT276bl 13 2 39:=
back93 [6,11,20,25,30,35,37,38] (by decide +kernel)
def tT276bhl:Shape:= ⟨6446967820480750934,40198552722181188267,57445451334516838400⟩
theorem fT276bhl:Front rootT276 vT276 tT276bhl 103 28 40:=
front93 [] (by decide +kernel)
theorem gT276bhl:Back rootT276 tT276bhl 13 2 27:=
back93 [5,8,14,18,21,24,26] (by decide +kernel)
def tT276bhh:Shape:= ⟨2865873228782361600,18666245992757913600,27236756086567142400⟩
theorem fT276bhh:Front rootT276 vT276 tT276bhh 103 41 53:=
front93 [47] (by decide +kernel)
theorem gT276bhh:Back rootT276 tT276bhh 13 2 14:=
back93 [5,8,11] (by decide +kernel)
theorem checkT276 (ha:Ray a):PairCheck rootT276 vT276 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT276 104 55 z ≤ dot vT276 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 104 at hb
  change x.j + y.j ≤ 55 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT276a :x.j ≤ 27
    · by_cases hT276al :x.j ≤ 14
      · exact pair fT276all gT276all hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT276alh gT276alh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT276ah :x.j ≤ 40
      · exact pair fT276ahl gT276ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT276ahh gT276ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT276b :x.j ≤ 27
    · exact pair fT276bl gT276bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT276bh :x.j ≤ 40
      · exact pair fT276bhl gT276bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT276bhh gT276bhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT276:Packing rootT276 vT276:=
  ⟨checkT276 (Or.inl rfl),checkT276 (Or.inr (Or.inl rfl)),checkT276 (Or.inr (Or.inr rfl))⟩
def Ykq:Pass86.Tag:=⟨rootT276,vT276,by decide,by decide,packT276⟩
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
def vT277:Shape:= ⟨722190554768511590400,3163596863269107456000,39519653611528396800⟩
def rootT277:Shape:= ⟨109,58,18⟩
def tT277al:Shape:= ⟨12177185803092841412,113135933802083490636,164031329303174779483⟩
theorem fT277al:Front rootT277 vT277 tT277al 90 2 29:=
front93 [8,15,22] (by decide +kernel)
theorem gT277al:Back rootT277 tT277al 95 2 53:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,44,47,50] (by decide +kernel)
def tT277ah:Shape:= ⟨6446967820480750934,117557501433612134400,182836392981863500800⟩
theorem fT277ah:Front rootT277 vT277 tT277ah 90 30 56:=
front93 [33,36,43,50,53] (by decide +kernel)
theorem gT277ah:Back rootT277 tT277ah 108 2 28:=
back93 [5,8,10,12,14,15,17,19,22,25,26,27] (by decide +kernel)
def tT277bll:Shape:= ⟨10744616949412290560,65854178338431262720,93684315578318653440⟩
theorem fT277bll:Front rootT277 vT277 tT277bll 108 2 15:=
front93 [] (by decide +kernel)
theorem gT277bll:Back rootT277 tT277bll 18 2 45:=
back93 [7,12,23,29,34,40,43,44] (by decide +kernel)
def tT277blh:Shape:= ⟨10028334830112153600,61582204858213346743,87644755305081940115⟩
theorem fT277blh:Front rootT277 vT277 tT277blh 108 16 29:=
front93 [] (by decide +kernel)
theorem gT277blh:Back rootT277 tT277blh 18 2 42:=
back93 [7,12,22,32,37,40,41] (by decide +kernel)
def tT277bh:Shape:= ⟨6446967820480750934,40198552722181188267,57445451334516838400⟩
theorem fT277bh:Front rootT277 vT277 tT277bh 108 30 56:=
front93 [43,50,53] (by decide +kernel)
theorem gT277bh:Back rootT277 tT277bh 18 2 28:=
back93 [5,8,15,19,22,25,26,27] (by decide +kernel)
theorem checkT277 (ha:Ray a):PairCheck rootT277 vT277 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT277 109 58 z ≤ dot vT277 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 109 at hb
  change x.j + y.j ≤ 58 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT277a :x.j ≤ 29
    · exact pair fT277al gT277al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT277ah gT277ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT277b :x.j ≤ 29
    · by_cases hT277bl :x.j ≤ 15
      · exact pair fT277bll gT277bll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT277blh gT277blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT277bh gT277bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT277:Packing rootT277 vT277:=
  ⟨checkT277 (Or.inl rfl),checkT277 (Or.inr (Or.inl rfl)),checkT277 (Or.inr (Or.inr rfl))⟩
def Ykr:Pass86.Tag:=⟨rootT277,vT277,by decide,by decide,packT277⟩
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
def vT278:Shape:= ⟨830952182550707712000,3976377989232897331200,65479156325183232000⟩
def rootT278:Shape:= ⟨129,62,19⟩
def tT278al:Shape:= ⟨12893472024686557867,126937367001734109867,184396134393281834667⟩
theorem fT278al:Front rootT278 vT278 tT278al 90 2 31:=
front93 [9,16] (by decide +kernel)
theorem gT278al:Back rootT278 tT278al 108 2 54:=
back93 [5,8,10,12,14,15,19,22,25,28,32,35,38,41,43,45,47,48,50,51,53] (by decide +kernel)
def tT278ah:Shape:= ⟨7163232505033175040,139128813470192486400,216263683700362828800⟩
theorem fT278ah:Front rootT278 vT278 tT278ah 90 32 60:=
front93 [39,46,53,55,57] (by decide +kernel)
theorem gT278ah:Back rootT278 tT278ah 128 2 30:=
back93 [5,7,9,11,13,16,20,23,25,27,29] (by decide +kernel)
def tT278bl:Shape:= ⟨13609759190887348548,82934561290373691285,117842082164618706190⟩
theorem fT278bl:Front rootT278 vT278 tT278bl 128 2 31:=
front93 [5,9,16] (by decide +kernel)
theorem gT278bl:Back rootT278 tT278bl 38 2 60:=
back93 [5,9,16,24,31,39,46,53,55,56,57] (by decide +kernel)
def tT278bh:Shape:= ⟨7163232505033175040,48927109156335206400,70186953731657825280⟩
theorem fT278bh:Front rootT278 vT278 tT278bh 128 32 60:=
front93 [46,53,55,57] (by decide +kernel)
theorem gT278bh:Back rootT278 tT278bh 38 2 30:=
back93 [5,7,9,11,13,16,20,23,25,26,27,29] (by decide +kernel)
theorem checkT278 (ha:Ray a):PairCheck rootT278 vT278 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT278 129 62 z ≤ dot vT278 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 129 at hb
  change x.j + y.j ≤ 62 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT278a :x.j ≤ 31
    · exact pair fT278al gT278al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT278ah gT278ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT278b :x.j ≤ 31
    · exact pair fT278bl gT278bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT278bh gT278bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT278:Packing rootT278 vT278:=
  ⟨checkT278 (Or.inl rfl),checkT278 (Or.inr (Or.inl rfl)),checkT278 (Or.inr (Or.inr rfl))⟩
def Yks:Pass86.Tag:=⟨rootT278,vT278,by decide,by decide,packT278⟩
end
end Koala6979.Solve12.Packs
