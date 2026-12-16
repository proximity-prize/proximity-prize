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
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
namespace Koala6979.Solve12.Packs
noncomputable section
open K1_13 (Shape InBox)
open Proof07 (dot Packing PairCheck)
variable {a:Shape}
def vT288:Shape:= ⟨775410476692817203200,4442324033751954278400,100379996599901184000⟩
def rootT288:Shape:= ⟨152,60,18⟩
def tT288al:Shape:= ⟨12893472024686557867,136463576974523869867,199550038341113164800⟩
theorem fT288al:Front rootT288 vT288 tT288al 90 2 30:=
front93 [9,16] (by decide +kernel)
theorem gT288al:Back rootT288 tT288al 118 2 54:=
back93 [5,8,10,12,14,15,17,19,22,25,28,32,35,38,41,43,45,47,48,50,51,53] (by decide +kernel)
def tT288ah:Shape:= ⟨6446967820480750934,163935822312259891200,254705068026637056000⟩
theorem fT288ah:Front rootT288 vT288 tT288ah 90 31 58:=
front93 [44,51] (by decide +kernel)
theorem gT288ah:Back rootT288 tT288ah 151 2 29:=
back93 [5,8,10,12,14,15,17,19,22,26] (by decide +kernel)
def tT288b:Shape:= ⟨12893472024686557867,82164180129622237867,117064370482414557867⟩
theorem fT288b:Front rootT288 vT288 tT288b 151 2 58:=
front93 [9,16,30,37,44,48,51,53,55] (by decide +kernel)
theorem gT288b:Back rootT288 tT288b 61 2 58:=
back93 [5,7,9,13,16,20,23,27,30,34,37,41,44,46,48,50,51,53,55,57] (by decide +kernel)
theorem checkT288 (ha:Ray a):PairCheck rootT288 vT288 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT288 152 60 z ≤ dot vT288 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 152 at hb
  change x.j + y.j ≤ 60 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT288a :x.j ≤ 30
    · exact pair fT288al gT288al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT288ah gT288ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fT288b gT288b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT288:Packing rootT288 vT288:=
  ⟨checkT288 (Or.inl rfl),checkT288 (Or.inr (Or.inl rfl)),checkT288 (Or.inr (Or.inr rfl))⟩
def Ylc:Pass86.Tag:=⟨rootT288,vT288,by decide,by decide,packT288⟩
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
def vT289:Shape:= ⟨859217032412487475200,3815446178727844300800,84572118401552179200⟩
def rootT289:Shape:= ⟨121,63,19⟩
def tT289al:Shape:= ⟨12893472024686557867,123126883012618205867,178665771507250577067⟩
theorem fT289al:Front rootT289 vT289 tT289al 90 2 31:=
front93 [9,16,24] (by decide +kernel)
theorem gT289al:Back rootT289 tT289al 104 2 54:=
back93 [5,8,10,12,14,15,19,22,25,28,32,35,38,41,43,45,47,48,50,51,53] (by decide +kernel)
def tT289ah:Shape:= ⟨7163232505033175040,130500288655560345600,202892767412963097600⟩
theorem fT289ah:Front rootT289 vT289 tT289ah 90 32 61:=
front93 [39,46,54,58] (by decide +kernel)
theorem gT289ah:Back rootT289 tT289ah 120 2 31:=
back93 [5,7,9,11,13,16,20,22,24,26,28,29,30] (by decide +kernel)
def tT289b:Shape:= ⟨13609759190887348548,82934561290373691285,117842082164618706190⟩
theorem fT289b:Front rootT289 vT289 tT289b 120 2 61:=
front93 [9,16,31,39,46,50,52,54,56,58] (by decide +kernel)
theorem gT289b:Back rootT289 tT289b 30 2 61:=
back93 [5,9,16,31,39,46,50,52,54,56,58,60] (by decide +kernel)
theorem checkT289 (ha:Ray a):PairCheck rootT289 vT289 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT289 121 63 z ≤ dot vT289 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 121 at hb
  change x.j + y.j ≤ 63 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT289a :x.j ≤ 31
    · exact pair fT289al gT289al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT289ah gT289ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fT289b gT289b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT289:Packing rootT289 vT289:=
  ⟨checkT289 (Or.inl rfl),checkT289 (Or.inr (Or.inl rfl)),checkT289 (Or.inr (Or.inr rfl))⟩
def Yld:Pass86.Tag:=⟨rootT289,vT289,by decide,by decide,packT289⟩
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
def vT290:Shape:= ⟨748578217221759283200,4392459182039406796800,75359077735364352000⟩
def rootT290:Shape:= ⟨153,59,18⟩
def tT290al:Shape:= ⟨12177185803092841412,134090439048665106071,197878673805188198400⟩
theorem fT290al:Front rootT290 vT290 tT290al 90 2 29:=
front93 [15] (by decide +kernel)
theorem gT290al:Back rootT290 tT290al 117 2 53:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,44,47,50] (by decide +kernel)
def tT290ah:Shape:= ⟨6446967820480750934,165014387914088908800,256376432562562022400⟩
theorem fT290ah:Front rootT290 vT290 tT290ah 90 30 57:=
front93 [43,50] (by decide +kernel)
theorem gT290ah:Back rootT290 tT290ah 152 2 29:=
back93 [5,8,10,12,14,15,17,19,22,26] (by decide +kernel)
def tT290bl:Shape:= ⟨12893472024686557867,83116801126901213867,118496961203922372267⟩
theorem fT290bl:Front rootT290 vT290 tT290bl 152 2 29:=
front93 [8,15] (by decide +kernel)
theorem gT290bl:Back rootT290 tT290bl 62 2 57:=
back93 [5,8,10,12,15,19,22,26,29,33,36,40,43,47,50,52,53,54] (by decide +kernel)
def tT290bh:Shape:= ⟨6446967820480750934,70299431043500373334,105953624329315046400⟩
theorem fT290bh:Front rootT290 vT290 tT290bh 152 30 57:=
front93 [43,50,52,53,54] (by decide +kernel)
theorem gT290bh:Back rootT290 tT290bh 62 2 29:=
back93 [5,8,10,12,14,15,17,19,20,21,22,23,24,26] (by decide +kernel)
theorem checkT290 (ha:Ray a):PairCheck rootT290 vT290 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT290 153 59 z ≤ dot vT290 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 153 at hb
  change x.j + y.j ≤ 59 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT290a :x.j ≤ 29
    · exact pair fT290al gT290al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT290ah gT290ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT290b :x.j ≤ 29
    · exact pair fT290bl gT290bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT290bh gT290bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT290:Packing rootT290 vT290:=
  ⟨checkT290 (Or.inl rfl),checkT290 (Or.inr (Or.inl rfl)),checkT290 (Or.inr (Or.inr rfl))⟩
def Yle:Pass86.Tag:=⟨rootT290,vT290,by decide,by decide,packT290⟩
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
def vT291:Shape:= ⟨483161965535791411200,3587199293290915123200,105813954730583654400⟩
def rootT291:Shape:= ⟨159,48,14⟩
def tT291al:Shape:= ⟨10028334830112153600,125051388238001225143,189521851125563366400⟩
theorem fT291al:Front rootT291 vT291 tT291al 90 2 24:=
front93 [7,13] (by decide +kernel)
theorem gT291al:Back rootT291 tT291al 112 2 46:=
back93 [4,5,6,7,10,13,16,19,22,24,26,27,29,30,32,33,35,38,41,44] (by decide +kernel)
def tT291ah:Shape:= ⟨5014464603497472000,157464428701285785600,244676880811087257600⟩
theorem fT291ah:Front rootT291 vT291 tT291ah 90 25 46:=
front93 [35,41] (by decide +kernel)
theorem gT291ah:Back rootT291 tT291ah 145 2 23:=
back93 [4,5,6,7,10,12,14,15,17,18,20,21] (by decide +kernel)
def tT291b:Shape:= ⟨10028334830112153600,83166729380840316343,120128182375670970515⟩
theorem fT291b:Front rootT291 vT291 tT291b 158 2 46:=
front93 [7,13,24,30,35,38,41,44] (by decide +kernel)
theorem gT291b:Back rootT291 tT291b 68 2 46:=
back93 [4,7,10,13,16,19,22,24,26,27,29,30,32,33,35,38,41,44] (by decide +kernel)
theorem checkT291 (ha:Ray a):PairCheck rootT291 vT291 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT291 159 48 z ≤ dot vT291 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 159 at hb
  change x.j + y.j ≤ 48 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT291a :x.j ≤ 24
    · exact pair fT291al gT291al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT291ah gT291ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fT291b gT291b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT291:Packing rootT291 vT291:=
  ⟨checkT291 (Or.inl rfl),checkT291 (Or.inr (Or.inl rfl)),checkT291 (Or.inr (Or.inr rfl))⟩
def Ylf:Pass86.Tag:=⟨rootT291,vT291,by decide,by decide,packT291⟩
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
def vT292:Shape:= ⟨803131929706738176000,4433106849611980032000,50782759337939558400⟩
def rootT292:Shape:= ⟨148,61,19⟩
def tT292al:Shape:= ⟨12893472024686557867,134558334979965917867,196207309269263232000⟩
theorem fT292al:Front rootT292 vT292 tT292al 90 2 30:=
front93 [9,16] (by decide +kernel)
theorem gT292al:Back rootT292 tT292al 116 2 54:=
back93 [5,8,10,12,14,15,17,19,22,25,28,32,35,38,41,43,45,47,48,50,51,53] (by decide +kernel)
def tT292ahl:Shape:= ⟨7163232505033175040,149914469488482662400,232977329059612492800⟩
theorem fT292ahl:Front rootT292 vT292 tT292ahl 90 31 45:=
front93 [] (by decide +kernel)
theorem gT292ahl:Back rootT292 tT292ahl 138 2 30:=
back93 [5,7,9,11,13,16,20,23,25,27,29] (by decide +kernel)
def tT292ahh:Shape:= ⟨3582031125505044480,159621559904943820800,248019609882937190400⟩
theorem fT292ahh:Front rootT292 vT292 tT292ahh 90 46 59:=
front93 [52,56] (by decide +kernel)
theorem gT292ahh:Back rootT292 tT292ahh 147 2 15:=
back93 [5,8,10,12,14] (by decide +kernel)
def tT292blll:Shape:= ⟨12177185803092841412,76941788376169791248,109592881146473896659⟩
theorem fT292blll:Front rootT292 vT292 tT292blll 147 2 9:=
front93 [] (by decide +kernel)
theorem gT292blll:Back rootT292 tT292blll 57 2 52:=
back93 [5,8,11,14,18,21,24,27,31,34,37,40,43,46,47,48,49,50,51] (by decide +kernel)
def tT292bllh:Shape:= ⟨12177185803092841412,76941788376169791248,109592881146473896659⟩
theorem fT292bllh:Front rootT292 vT292 tT292bllh 147 10 16:=
front93 [] (by decide +kernel)
theorem gT292bllh:Back rootT292 tT292bllh 57 2 51:=
back93 [5,8,11,14,20,26,30,33,36,39,42,44,45,47,48,50] (by decide +kernel)
def tT292blh:Shape:= ⟨10028334830112153600,72695564666550089143,104369683399471959772⟩
theorem fT292blh:Front rootT292 vT292 tT292blh 147 17 30:=
front93 [] (by decide +kernel)
theorem gT292blh:Back rootT292 tT292blh 57 2 44:=
back93 [4,7,10,12,15,18,23,26,29,32,34,37,38,39,41,42] (by decide +kernel)
def tT292bhl:Shape:= ⟨7163232505033175040,66989831303961507840,97596801649690214400⟩
theorem fT292bhl:Front rootT292 vT292 tT292bhl 147 31 45:=
front93 [] (by decide +kernel)
theorem gT292bhl:Back rootT292 tT292bhl 57 2 30:=
back93 [5,7,9,11,13,16,20,23,25,26,27,29] (by decide +kernel)
def tT292bhhl:Shape:= ⟨3582031125505044480,62550655740332236800,97596801649690214400⟩
theorem fT292bhhl:Front rootT292 vT292 tT292bhhl 147 46 52:=
front93 [] (by decide +kernel)
theorem gT292bhhl:Back rootT292 tT292bhhl 57 2 15:=
back93 [5,8,10,11,12,14] (by decide +kernel)
def tT292bhhhl:Shape:= ⟨1433969331251712000,62550655740332236800,97596801649690214400⟩
theorem fT292bhhhl:Front rootT292 vT292 tT292bhhhl 147 53 56:=
front93 [] (by decide +kernel)
theorem gT292bhhhl:Back rootT292 tT292bhhhl 57 2 8:=
back93 [5] (by decide +kernel)
def tT292bhhhhlla:Shape:= ⟨979771007352268800,62550655740332236800,97596801649690214400⟩
theorem fT292bhhhhlla:Front rootT292 vT292 tT292bhhhhlla 119 57 57:=
front93 [] (by decide +kernel)
theorem gT292bhhhhlla:Back rootT292 tT292bhhhhlla 57 2 4:=
back93 [] (by decide +kernel)
def tT292bhhhhllb:Shape:= ⟨979771007352268800,31272253287290726400,49127230107866188800⟩
theorem fT292bhhhhllb:Front rootT292 vT292 tT292bhhhhllb 147 57 57:=
front93 [] (by decide +kernel)
theorem gT292bhhhhllb:Back rootT292 tT292bhhhhllb 28 2 4:=
back93 [] (by decide +kernel)
def tT292bhhhhlh:Shape:= ⟨979771007352268800,62550655740332236800,97596801649690214400⟩
theorem fT292bhhhhlh:Front rootT292 vT292 tT292bhhhhlh 147 58 58:=
front93 [] (by decide +kernel)
theorem gT292bhhhhlh:Back rootT292 tT292bhhhhlh 57 2 3:=
back93 [] (by decide +kernel)
def tT292bhhhhh:Shape:= ⟨979771007352268800,62550655740332236800,97596801649690214400⟩
theorem fT292bhhhhh:Front rootT292 vT292 tT292bhhhhh 147 59 59:=
front93 [] (by decide +kernel)
theorem gT292bhhhhh:Back rootT292 tT292bhhhhh 57 2 2:=
back93 [] (by decide +kernel)
theorem checkT292 (ha:Ray a):PairCheck rootT292 vT292 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT292 148 61 z ≤ dot vT292 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 148 at hb
  change x.j + y.j ≤ 61 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT292a :x.j ≤ 30
    · exact pair fT292al gT292al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT292ah :x.j ≤ 45
      · exact pair fT292ahl gT292ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT292ahh gT292ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT292b :x.j ≤ 30
    · by_cases hT292bl :x.j ≤ 16
      · by_cases hT292bll :x.j ≤ 9
        · exact pair fT292blll gT292blll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · exact pair fT292bllh gT292bllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT292blh gT292blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT292bh :x.j ≤ 45
      · exact pair fT292bhl gT292bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · by_cases hT292bhh :x.j ≤ 52
        · exact pair fT292bhhl gT292bhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · by_cases hT292bhhh :x.j ≤ 56
          · exact pair fT292bhhhl gT292bhhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
          · by_cases hT292bhhhh :x.j ≤ 58
            · by_cases hT292bhhhhl :x.j ≤ 57
              · by_cases hT292bhhhhll :x.b ≤ 119
                · exact pair fT292bhhhhlla gT292bhhhhlla hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
                · exact pair fT292bhhhhllb gT292bhhhhllb hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
              · exact pair fT292bhhhhlh gT292bhhhhlh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
            · exact pair fT292bhhhhh gT292bhhhhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT292:Packing rootT292 vT292:=
  ⟨checkT292 (Or.inl rfl),checkT292 (Or.inr (Or.inl rfl)),checkT292 (Or.inr (Or.inr rfl))⟩
def Ylg:Pass86.Tag:=⟨rootT292,vT292,by decide,by decide,packT292⟩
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
def vT293:Shape:= ⟨596723600080359014400,3789750240737980876800,74568684022549862400⟩
def rootT293:Shape:= ⟨149,53,16⟩
def tT293al:Shape:= ⟨11460900703220025600,126001102038148416000,186179122053713433600⟩
theorem fT293al:Front rootT293 vT293 tT293al 90 2 26:=
front93 [8,14] (by decide +kernel)
theorem gT293al:Back rootT293 tT293al 110 2 50:=
back93 [5,8,11,14,17,20,23,26,29,32,35,38,41,44,47] (by decide +kernel)
def tT293ah:Shape:= ⟨5730710763630451200,160700125506772838400,249690974418862156800⟩
theorem fT293ah:Front rootT293 vT293 tT293ah 90 27 51:=
front93 [33,39,45] (by decide +kernel)
theorem gT293ah:Back rootT293 tT293ah 148 2 26:=
back93 [5,8,11,14,17,20,23] (by decide +kernel)
def tT293bl:Shape:= ⟨11460900703220025600,76480665390456307200,109284371943151468800⟩
theorem fT293bl:Front rootT293 vT293 tT293bl 148 2 26:=
front93 [8,14] (by decide +kernel)
theorem gT293bl:Back rootT293 tT293bl 58 2 51:=
back93 [5,8,11,14,17,20,26,28,30,33,36,38,39,41,42,44,45,47,48] (by decide +kernel)
def tT293bh:Shape:= ⟨5730710763630451200,65046372447409843200,99268166185615180800⟩
theorem fT293bh:Front rootT293 vT293 tT293bh 148 27 51:=
front93 [39,45,47,48] (by decide +kernel)
theorem gT293bh:Back rootT293 tT293bh 58 2 26:=
back93 [5,8,11,14,17,20,23] (by decide +kernel)
theorem checkT293 (ha:Ray a):PairCheck rootT293 vT293 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT293 149 53 z ≤ dot vT293 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 149 at hb
  change x.j + y.j ≤ 53 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT293a :x.j ≤ 26
    · exact pair fT293al gT293al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT293ah gT293ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT293b :x.j ≤ 26
    · exact pair fT293bl gT293bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT293bh gT293bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT293:Packing rootT293 vT293:=
  ⟨checkT293 (Or.inl rfl),checkT293 (Or.inr (Or.inl rfl)),checkT293 (Or.inr (Or.inr rfl))⟩
def Ylh:Pass86.Tag:=⟨rootT293,vT293,by decide,by decide,packT293⟩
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
def vT294:Shape:= ⟨573201118408555008000,3109570151745346560000,44262013917385728000⟩
def rootT294:Shape:= ⟨123,52,16⟩
def tT294all:Shape:= ⟨9312054722513675816,92212332437949589662,134366821440039475200⟩
theorem fT294all:Front rootT294 vT294 tT294all 90 2 14:=
front93 [] (by decide +kernel)
theorem gT294all:Back rootT294 tT294all 79 2 39:=
back93 [4,5,6,8,9,11,14,16,20,23,25,28,30,32,33,35,37,38] (by decide +kernel)
def tT294alh:Shape:= ⟨8595777129542272000,107907677966488345600,164451383086688870400⟩
theorem fT294alh:Front rootT294 vT294 tT294alh 90 15 26:=
front93 [] (by decide +kernel)
theorem gT294alh:Back rootT294 tT294alh 97 2 37:=
back93 [4,5,6,8,10,13,15,17,19,22,24,26,28,29,30,31,32,33,35] (by decide +kernel)
def tT294ah:Shape:= ⟨5730710763630451200,132657419859218380800,206235496484813030400⟩
theorem fT294ah:Front rootT294 vT294 tT294ah 90 27 50:=
front93 [32,38,44,47] (by decide +kernel)
theorem gT294ah:Back rootT294 tT294ah 122 2 25:=
back93 [4,5,6,7,10,13,16,19,22,23,24] (by decide +kernel)
def tT294blll:Shape:= ⟨10028334830112153600,61582204858213346743,87644755305081940115⟩
theorem fT294blll:Front rootT294 vT294 tT294blll 122 2 8:=
front93 [] (by decide +kernel)
theorem gT294blll:Back rootT294 tT294blll 32 2 43:=
back93 [4,7,12,17,22,28,33,38,41] (by decide +kernel)
def tT294bllh:Shape:= ⟨10028334830112153600,61582204858213346743,87644755305081940115⟩
theorem fT294bllh:Front rootT294 vT294 tT294bllh 122 9 14:=
front93 [] (by decide +kernel)
theorem gT294bllh:Back rootT294 tT294bllh 32 2 43:=
back93 [4,7,12,17,22,28,33,38,41] (by decide +kernel)
def tT294blh:Shape:= ⟨8595777129542272000,53034690187536128000,75565409367951283200⟩
theorem fT294blh:Front rootT294 vT294 tT294blh 122 15 26:=
front93 [] (by decide +kernel)
theorem gT294blh:Back rootT294 tT294blh 32 2 37:=
back93 [4,6,10,15,19,24,28,31,33,35] (by decide +kernel)
def tT294bh:Shape:= ⟨5730710763630451200,40357502572229683200,58110348258314649600⟩
theorem fT294bh:Front rootT294 vT294 tT294bh 122 27 50:=
front93 [38,44,47] (by decide +kernel)
theorem gT294bh:Back rootT294 tT294bh 32 2 25:=
back93 [4,7,10,13,16,19,20,21,22,23,24] (by decide +kernel)
theorem checkT294 (ha:Ray a):PairCheck rootT294 vT294 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT294 123 52 z ≤ dot vT294 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 123 at hb
  change x.j + y.j ≤ 52 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT294a :x.j ≤ 26
    · by_cases hT294al :x.j ≤ 14
      · exact pair fT294all gT294all hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT294alh gT294alh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT294ah gT294ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT294b :x.j ≤ 26
    · by_cases hT294bl :x.j ≤ 14
      · by_cases hT294bll :x.j ≤ 8
        · exact pair fT294blll gT294blll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · exact pair fT294bllh gT294bllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT294blh gT294blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT294bh gT294bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT294:Packing rootT294 vT294:=
  ⟨checkT294 (Or.inl rfl),checkT294 (Or.inr (Or.inl rfl)),checkT294 (Or.inr (Or.inr rfl))⟩
def Yli:Pass86.Tag:=⟨rootT294,vT294,by decide,by decide,packT294⟩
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
def vT295:Shape:= ⟨830952182550707712000,3808122681115649433600,63107975186739763200⟩
def rootT295:Shape:= ⟨123,62,19⟩
def tT295al:Shape:= ⟨12893472024686557867,124079504009897181867,180098362228758391467⟩
theorem fT295al:Front rootT295 vT295 tT295al 90 2 31:=
front93 [9,16,24] (by decide +kernel)
theorem gT295al:Back rootT295 tT295al 105 2 54:=
back93 [5,8,10,12,14,15,19,22,25,28,32,35,38,41,43,45,47,48,50,51,53] (by decide +kernel)
def tT295ah:Shape:= ⟨7163232505033175040,132657419859218380800,206235496484813030400⟩
theorem fT295ah:Front rootT295 vT295 tT295ah 90 32 60:=
front93 [39,46,53,55,57] (by decide +kernel)
theorem gT295ah:Back rootT295 tT295ah 122 2 30:=
back93 [5,7,9,11,13,16,20,23,25,27,29] (by decide +kernel)
def tT295bl:Shape:= ⟨13609759190887348548,82934561290373691285,117842082164618706190⟩
theorem fT295bl:Front rootT295 vT295 tT295bl 122 2 31:=
front93 [5,9,16] (by decide +kernel)
theorem gT295bl:Back rootT295 tT295bl 32 2 60:=
back93 [5,9,16,31,39,46,53,55,56,57] (by decide +kernel)
def tT295bh:Shape:= ⟨7163232505033175040,44480040096376135680,63485612649506165760⟩
theorem fT295bh:Front rootT295 vT295 tT295bh 122 32 60:=
front93 [46,53,55,57] (by decide +kernel)
theorem gT295bh:Back rootT295 tT295bh 32 2 30:=
back93 [5,7,9,13,16,20,23,25,27,29] (by decide +kernel)
theorem checkT295 (ha:Ray a):PairCheck rootT295 vT295 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT295 123 62 z ≤ dot vT295 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 123 at hb
  change x.j + y.j ≤ 62 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT295a :x.j ≤ 31
    · exact pair fT295al gT295al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT295ah gT295ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT295b :x.j ≤ 31
    · exact pair fT295bl gT295bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT295bh gT295bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT295:Packing rootT295 vT295:=
  ⟨checkT295 (Or.inl rfl),checkT295 (Or.inr (Or.inl rfl)),checkT295 (Or.inr (Or.inr rfl))⟩
def Ylj:Pass86.Tag:=⟨rootT295,vT295,by decide,by decide,packT295⟩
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
def vT296:Shape:= ⟨670502023064976384000,3734731299482820864000,69431124889255680000⟩
def rootT296:Shape:= ⟨137,56,17⟩
def tT296al:Shape:= ⟨12177185803092841412,124565663936582553600,181222418194764531953⟩
theorem fT296al:Front rootT296 vT296 tT296al 90 2 28:=
front93 [8,15] (by decide +kernel)
theorem gT296al:Back rootT296 tT296al 107 2 52:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,43,44,45,46,47,48,49,50,51] (by decide +kernel)
def tT296ah:Shape:= ⟨6446967820480750934,147757338284824627200,229634599987762560000⟩
theorem fT296ah:Front rootT296 vT296 tT296ah 90 29 54:=
front93 [35,41,48] (by decide +kernel)
theorem gT296ah:Back rootT296 tT296ah 136 2 27:=
back93 [5,8,11,14,16,18,20,21,23,24,26] (by decide +kernel)
def tT296bl:Shape:= ⟨12177185803092841412,74395606915167292236,105763277025504623436⟩
theorem fT296bl:Front rootT296 vT296 tT296bl 136 2 28:=
front93 [8,15] (by decide +kernel)
theorem gT296bl:Back rootT296 tT296bl 46 2 54:=
back93 [5,8,12,15,22,28,35,41,45,48,50,51] (by decide +kernel)
def tT296bh:Shape:= ⟨6446967820480750934,55096523298272802134,79907062930745582934⟩
theorem fT296bh:Front rootT296 vT296 tT296bh 136 29 54:=
front93 [41,48,50,51] (by decide +kernel)
theorem gT296bh:Back rootT296 tT296bh 46 2 27:=
back93 [5,8,11,14,16,18,20,21,23,24,26] (by decide +kernel)
theorem checkT296 (ha:Ray a):PairCheck rootT296 vT296 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT296 137 56 z ≤ dot vT296 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 137 at hb
  change x.j + y.j ≤ 56 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT296a :x.j ≤ 28
    · exact pair fT296al gT296al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT296ah gT296ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT296b :x.j ≤ 28
    · exact pair fT296bl gT296bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT296bh gT296bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT296:Packing rootT296 vT296:=
  ⟨checkT296 (Or.inl rfl),checkT296 (Or.inr (Or.inl rfl)),checkT296 (Or.inr (Or.inr rfl))⟩
def Ylk:Pass86.Tag:=⟨rootT296,vT296,by decide,by decide,packT296⟩
end
end Koala6979.Solve12.Packs
