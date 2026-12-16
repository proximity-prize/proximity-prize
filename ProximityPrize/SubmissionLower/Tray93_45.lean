import ProximityPrize.SubmissionLower.Tray93_37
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
