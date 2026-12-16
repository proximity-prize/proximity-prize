import ProximityPrize.SubmissionLower.Tray93_4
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
def vT108:Shape:= ⟨748578217221759283200,3647380275099128217600,64293565755961497600⟩
def rootT108:Shape:= ⟨125,59,18⟩
def tT108al:Shape:= ⟨12177185803092841412,120755753891749532612,175492055230901281130⟩
theorem fT108al:Front rootT108 vT108 tT108al 90 2 29:=
front93 [8,15] (by decide +kernel)
theorem gT108al:Back rootT108 tT108al 103 2 53:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,44,47,50] (by decide +kernel)
def tT108ah:Shape:= ⟨6446967820480750934,134814551062876416000,209578225556662963200⟩
theorem fT108ah:Front rootT108 vT108 tT108ah 90 30 57:=
front93 [36,43,50] (by decide +kernel)
theorem gT108ah:Back rootT108 tT108ah 124 2 29:=
back93 [5,8,10,12,14,15,17,19,22,26] (by decide +kernel)
def tT108bl:Shape:= ⟨12893472024686557867,78665341832096494934,111802695877152486400⟩
theorem fT108bl:Front rootT108 vT108 tT108bl 124 2 29:=
front93 [8,15] (by decide +kernel)
theorem gT108bl:Back rootT108 tT108bl 34 2 57:=
back93 [5,8,15,29,36,43,50,52,53,54] (by decide +kernel)
def tT108bh:Shape:= ⟨6446967820480750934,43694342489352123734,62715970303220155734⟩
theorem fT108bh:Front rootT108 vT108 tT108bh 124 30 57:=
front93 [43,50] (by decide +kernel)
theorem gT108bh:Back rootT108 tT108bh 34 2 29:=
back93 [5,8,10,12,14,15,17,19,22,23,24,26] (by decide +kernel)
theorem checkT108 (ha:Ray a):PairCheck rootT108 vT108 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT108 125 59 z ≤ dot vT108 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 125 at hb
  change x.j + y.j ≤ 59 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT108a :x.j ≤ 29
    · exact pair fT108al gT108al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT108ah gT108ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT108b :x.j ≤ 29
    · exact pair fT108bl gT108bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT108bh gT108bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT108:Packing rootT108 vT108:=
  ⟨checkT108 (Or.inl rfl),checkT108 (Or.inr (Or.inl rfl)),checkT108 (Or.inr (Or.inr rfl))⟩
def Yee:Pass86.Tag:=⟨rootT108,vT108,by decide,by decide,packT108⟩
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
def vT109:Shape:= ⟨596723600080359014400,3362344197485216716800,67455140607219456000⟩
def rootT109:Shape:= ⟨131,53,16⟩
def tT109al:Shape:= ⟨11460900703220025600,117430257233740166400,171136841230388736000⟩
theorem fT109al:Front rootT109 vT109 tT109al 90 2 26:=
front93 [8,14] (by decide +kernel)
theorem gT109al:Back rootT109 tT109al 101 2 50:=
back93 [5,8,11,14,17,20,23,26,29,32,35,38,41,44,47] (by decide +kernel)
def tT109ah:Shape:= ⟨5730710763630451200,141285944673850521600,219606412772212761600⟩
theorem fT109ah:Front rootT109 vT109 tT109ah 90 27 51:=
front93 [33,39,45] (by decide +kernel)
theorem gT109ah:Back rootT109 tT109ah 130 2 26:=
back93 [5,8,11,14,17,20,23] (by decide +kernel)
def tT109bl:Shape:= ⟨11460900703220025600,70125259891088832000,99723819503891059200⟩
theorem fT109bl:Front rootT109 vT109 tT109bl 130 2 26:=
front93 [8,14] (by decide +kernel)
theorem gT109bl:Back rootT109 tT109bl 40 2 51:=
back93 [5,8,14,20,26,33,39,42,45,47,48] (by decide +kernel)
def tT109bh:Shape:= ⟨5730710763630451200,47954077918438963200,69571077338236876800⟩
theorem fT109bh:Front rootT109 vT109 tT109bh 130 27 51:=
front93 [39,45] (by decide +kernel)
theorem gT109bh:Back rootT109 tT109bh 40 2 26:=
back93 [5,8,11,14,17,20,23] (by decide +kernel)
theorem checkT109 (ha:Ray a):PairCheck rootT109 vT109 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT109 131 53 z ≤ dot vT109 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 131 at hb
  change x.j + y.j ≤ 53 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT109a :x.j ≤ 26
    · exact pair fT109al gT109al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT109ah gT109ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT109b :x.j ≤ 26
    · exact pair fT109bl gT109bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT109bh gT109bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT109:Packing rootT109 vT109:=
  ⟨checkT109 (Or.inl rfl),checkT109 (Or.inr (Or.inl rfl)),checkT109 (Or.inr (Or.inr rfl))⟩
def Yef:Pass86.Tag:=⟨rootT109,vT109,by decide,by decide,packT109⟩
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
def vT110:Shape:= ⟨645546951002450534400,3689707615297540300800,48411579185010892800⟩
def rootT110:Shape:= ⟨138,55,17⟩
def tT110all:Shape:= ⟨9312054722513675816,99825794990943696739,147737737727439206400⟩
theorem fT110all:Front rootT110 vT110 tT110all 90 2 14:=
front93 [] (by decide +kernel)
theorem gT110all:Back rootT110 tT110all 87 2 39:=
back93 [4,5,6,8,9,11,14,16,20,23,25,28,30,32,33,35,37,38] (by decide +kernel)
def tT110alh:Shape:= ⟨9312054722513675816,117907768554304701047,179493663910013568000⟩
theorem fT110alh:Front rootT110 vT110 tT110alh 90 15 27:=
front93 [] (by decide +kernel)
theorem gT110alh:Back rootT110 tT110alh 106 2 40:=
back93 [4,5,6,8,9,11,14,16,19,21,23,24,26,29,31,32,33,34,35,36,38] (by decide +kernel)
def tT110ahl:Shape:= ⟨6446967820480750934,136971682266534451200,212920954628512896000⟩
theorem fT110ahl:Front rootT110 vT110 tT110ahl 90 28 40:=
front93 [] (by decide +kernel)
theorem gT110ahl:Back rootT110 tT110ahl 126 2 27:=
back93 [5,8,11,14,16,18,20,21,23,24,26] (by decide +kernel)
def tT110ahh:Shape:= ⟨2865873228782361600,148835903886653644800,231305964523687526400⟩
theorem fT110ahh:Front rootT110 vT110 tT110ahh 90 41 53:=
front93 [47] (by decide +kernel)
theorem gT110ahh:Back rootT110 tT110ahh 137 2 14:=
back93 [5,8,11] (by decide +kernel)
def tT110blll:Shape:= ⟨11460900703220025600,70125259891088832000,99723819503891059200⟩
theorem fT110blll:Front rootT110 vT110 tT110blll 137 2 8:=
front93 [] (by decide +kernel)
theorem gT110blll:Back rootT110 tT110blll 47 2 48:=
back93 [4,7,10,13,19,25,31,37,43,46,47] (by decide +kernel)
def tT110bllh:Shape:= ⟨10744616949412290560,65854178338431262720,93684315578318653440⟩
theorem fT110bllh:Front rootT110 vT110 tT110bllh 137 9 14:=
front93 [] (by decide +kernel)
theorem gT110bllh:Back rootT110 tT110bllh 47 2 46:=
back93 [4,7,10,13,16,19,22,24,27,30,35,38,41,44] (by decide +kernel)
def tT110blh:Shape:= ⟨9312054722513675816,61758482225973161354,88302792813115663754⟩
theorem fT110blh:Front rootT110 vT110 tT110blh 137 15 27:=
front93 [] (by decide +kernel)
theorem gT110blh:Back rootT110 tT110blh 47 2 40:=
back93 [4,6,8,9,11,14,16,19,21,26,29,31,34,35,36,38] (by decide +kernel)
def tT110bhl:Shape:= ⟨6446967820480750934,56046705032349525334,81339653983039368534⟩
theorem fT110bhl:Front rootT110 vT110 tT110bhl 137 28 40:=
front93 [] (by decide +kernel)
theorem gT110bhl:Back rootT110 tT110bhl 47 2 27:=
back93 [5,8,11,14,16,18,20,21,23,24,26] (by decide +kernel)
def tT110bhh:Shape:= ⟨2865873228782361600,51764999722042060800,80883156290440550400⟩
theorem fT110bhh:Front rootT110 vT110 tT110bhh 137 41 53:=
front93 [47,50] (by decide +kernel)
theorem gT110bhh:Back rootT110 tT110bhh 47 2 14:=
back93 [5,8,11] (by decide +kernel)
theorem checkT110 (ha:Ray a):PairCheck rootT110 vT110 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT110 138 55 z ≤ dot vT110 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 138 at hb
  change x.j + y.j ≤ 55 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT110a :x.j ≤ 27
    · by_cases hT110al :x.j ≤ 14
      · exact pair fT110all gT110all hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT110alh gT110alh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT110ah :x.j ≤ 40
      · exact pair fT110ahl gT110ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT110ahh gT110ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT110b :x.j ≤ 27
    · by_cases hT110bl :x.j ≤ 14
      · by_cases hT110bll :x.j ≤ 8
        · exact pair fT110blll gT110blll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · exact pair fT110bllh gT110bllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT110blh gT110blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT110bh :x.j ≤ 40
      · exact pair fT110bhl gT110bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT110bhh gT110bhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT110:Packing rootT110 vT110:=
  ⟨checkT110 (Or.inl rfl),checkT110 (Or.inr (Or.inl rfl)),checkT110 (Or.inr (Or.inr rfl))⟩
def Yeg:Pass86.Tag:=⟨rootT110,vT110,by decide,by decide,packT110⟩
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
def vT111:Shape:= ⟨748578217221759283200,3461110548364058572800,61527187761110784000⟩
def rootT111:Shape:= ⟨118,59,18⟩
def tT111al:Shape:= ⟨12177185803092841412,116945843846916511624,169761692267038030306⟩
theorem fT111al:Front rootT111 vT111 tT111al 90 2 29:=
front93 [8,15] (by decide +kernel)
theorem gT111al:Back rootT111 tT111al 99 2 53:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,44,47,50] (by decide +kernel)
def tT111ah:Shape:= ⟨6446967820480750934,127264591850073292800,197878673805188198400⟩
theorem fT111ah:Front rootT111 vT111 tT111ah 90 30 57:=
front93 [36,43,50] (by decide +kernel)
theorem gT111ah:Back rootT111 tT111ah 117 2 29:=
back93 [5,8,10,12,14,15,17,19,22,26] (by decide +kernel)
def tT111bl:Shape:= ⟨12893472024686557867,78665341832096494934,111802695877152486400⟩
theorem fT111bl:Front rootT111 vT111 tT111bl 117 2 29:=
front93 [8,15] (by decide +kernel)
theorem gT111bl:Back rootT111 tT111bl 27 2 57:=
back93 [5,8,15,29,36,43,50,52,53,54] (by decide +kernel)
def tT111bh:Shape:= ⟨6446967820480750934,40198552722181188267,57445451334516838400⟩
theorem fT111bh:Front rootT111 vT111 tT111bh 117 30 57:=
front93 [43,50] (by decide +kernel)
theorem gT111bh:Back rootT111 tT111bh 27 2 29:=
back93 [5,8,10,12,15,19,22,26] (by decide +kernel)
theorem checkT111 (ha:Ray a):PairCheck rootT111 vT111 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT111 118 59 z ≤ dot vT111 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 118 at hb
  change x.j + y.j ≤ 59 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT111a :x.j ≤ 29
    · exact pair fT111al gT111al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT111ah gT111ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT111b :x.j ≤ 29
    · exact pair fT111bl gT111bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT111bh gT111bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT111:Packing rootT111 vT111:=
  ⟨checkT111 (Or.inl rfl),checkT111 (Or.inr (Or.inl rfl)),checkT111 (Or.inr (Or.inr rfl))⟩
def Yeh:Pass86.Tag:=⟨rootT111,vT111,by decide,by decide,packT111⟩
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
def vT112:Shape:= ⟨748578217221759283200,3886869923758503475200,67850337463626700800⟩
def rootT112:Shape:= ⟨134,59,18⟩
def tT112al:Shape:= ⟨12177185803092841412,124565663936582553600,181222418194764531953⟩
theorem fT112al:Front rootT112 vT112 tT112al 90 2 29:=
front93 [15] (by decide +kernel)
theorem gT112al:Back rootT112 tT112al 107 2 53:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,44,47,50] (by decide +kernel)
def tT112ah:Shape:= ⟨6446967820480750934,144521641479337574400,224620506379987660800⟩
theorem fT112ah:Front rootT112 vT112 tT112ah 90 30 57:=
front93 [36,43,50] (by decide +kernel)
theorem gT112ah:Back rootT112 tT112ah 133 2 29:=
back93 [5,8,10,12,14,15,17,19,22,26] (by decide +kernel)
def tT112bl:Shape:= ⟨12893472024686557867,78665341832096494934,111802695877152486400⟩
theorem fT112bl:Front rootT112 vT112 tT112bl 133 2 29:=
front93 [8,15] (by decide +kernel)
theorem gT112bl:Back rootT112 tT112bl 43 2 57:=
back93 [5,8,12,15,22,29,36,43,50,52,53,54] (by decide +kernel)
def tT112bh:Shape:= ⟨6446967820480750934,52245978096042632534,75609289773864226134⟩
theorem fT112bh:Front rootT112 vT112 tT112bh 133 30 57:=
front93 [43,50,52,54] (by decide +kernel)
theorem gT112bh:Back rootT112 tT112bh 43 2 29:=
back93 [5,8,10,12,14,15,17,19,20,21,22,23,24,26] (by decide +kernel)
theorem checkT112 (ha:Ray a):PairCheck rootT112 vT112 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT112 134 59 z ≤ dot vT112 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 134 at hb
  change x.j + y.j ≤ 59 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT112a :x.j ≤ 29
    · exact pair fT112al gT112al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT112ah gT112ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT112b :x.j ≤ 29
    · exact pair fT112bl gT112bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT112bh gT112bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT112:Packing rootT112 vT112:=
  ⟨checkT112 (Or.inl rfl),checkT112 (Or.inr (Or.inl rfl)),checkT112 (Or.inr (Or.inr rfl))⟩
def Yei:Pass86.Tag:=⟨rootT112,vT112,by decide,by decide,packT112⟩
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
def vT113:Shape:= ⟨748578217221759283200,3700600197023433830400,65083959468775987200⟩
def rootT113:Shape:= ⟨127,59,18⟩
def tT113al:Shape:= ⟨12177185803092841412,121708231402957787859,176924645971867093836⟩
theorem fT113al:Front rootT113 vT113 tT113al 90 2 29:=
front93 [8,15] (by decide +kernel)
theorem gT113al:Back rootT113 tT113al 104 2 53:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,44,47,50] (by decide +kernel)
def tT113ah:Shape:= ⟨6446967820480750934,136971682266534451200,212920954628512896000⟩
theorem fT113ah:Front rootT113 vT113 tT113ah 90 30 57:=
front93 [36,43,50] (by decide +kernel)
theorem gT113ah:Back rootT113 tT113ah 126 2 29:=
back93 [5,8,10,12,14,15,17,19,22,26] (by decide +kernel)
def tT113bl:Shape:= ⟨12893472024686557867,78665341832096494934,111802695877152486400⟩
theorem fT113bl:Front rootT113 vT113 tT113bl 126 2 29:=
front93 [8,15] (by decide +kernel)
theorem gT113bl:Back rootT113 tT113bl 36 2 57:=
back93 [5,8,15,29,36,43,50,52,53,54] (by decide +kernel)
def tT113bh:Shape:= ⟨6446967820480750934,45594705957505570134,65581152407807726934⟩
theorem fT113bh:Front rootT113 vT113 tT113bh 126 30 57:=
front93 [43,50] (by decide +kernel)
theorem gT113bh:Back rootT113 tT113bh 36 2 29:=
back93 [5,8,10,12,14,15,17,19,22,23,24,26] (by decide +kernel)
theorem checkT113 (ha:Ray a):PairCheck rootT113 vT113 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT113 127 59 z ≤ dot vT113 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 127 at hb
  change x.j + y.j ≤ 59 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT113a :x.j ≤ 29
    · exact pair fT113al gT113al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT113ah gT113ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT113b :x.j ≤ 29
    · exact pair fT113bl gT113bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT113bh gT113bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT113:Packing rootT113 vT113:=
  ⟨checkT113 (Or.inl rfl),checkT113 (Or.inr (Or.inl rfl)),checkT113 (Or.inr (Or.inr rfl))⟩
def Yej:Pass86.Tag:=⟨rootT113,vT113,by decide,by decide,packT113⟩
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
def vT114:Shape:= ⟨722190554768511590400,3843896325822014515200,47225989108546560000⟩
def rootT114:Shape:= ⟨135,58,18⟩
def tT114al:Shape:= ⟨12177185803092841412,125518141447790808848,182836392981863500800⟩
theorem fT114al:Front rootT114 vT114 tT114al 90 2 29:=
front93 [8,15] (by decide +kernel)
theorem gT114al:Back rootT114 tT114al 108 2 53:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,44,47,50] (by decide +kernel)
def tT114ah:Shape:= ⟨6446967820480750934,145600207081166592000,226291870915912627200⟩
theorem fT114ah:Front rootT114 vT114 tT114ah 90 30 56:=
front93 [36,43,50,53] (by decide +kernel)
theorem gT114ah:Back rootT114 tT114ah 134 2 28:=
back93 [5,8,10,12,14,15,17,19,22,25,26,27] (by decide +kernel)
def tT114bll:Shape:= ⟨12177185803092841412,74395606915167292236,105763277025504623436⟩
theorem fT114bll:Front rootT114 vT114 tT114bll 134 2 15:=
front93 [8] (by decide +kernel)
theorem gT114bll:Back rootT114 tT114bll 44 2 53:=
back93 [5,8,14,21,27,34,40,47,50] (by decide +kernel)
def tT114blh:Shape:= ⟨10028334830112153600,61582204858213346743,87644755305081940115⟩
theorem fT114blh:Front rootT114 vT114 tT114blh 134 16 29:=
front93 [] (by decide +kernel)
theorem gT114blh:Back rootT114 tT114blh 44 2 42:=
back93 [4,7,10,12,17,22,25,27,32,35,37,40,41] (by decide +kernel)
def tT114bh:Shape:= ⟨6446967820480750934,53196159830119355734,77041880826158011734⟩
theorem fT114bh:Front rootT114 vT114 tT114bh 134 30 56:=
front93 [43,50,53] (by decide +kernel)
theorem gT114bh:Back rootT114 tT114bh 44 2 28:=
back93 [5,8,10,12,14,15,17,19,20,21,22,23,24,25,26,27] (by decide +kernel)
theorem checkT114 (ha:Ray a):PairCheck rootT114 vT114 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT114 135 58 z ≤ dot vT114 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 135 at hb
  change x.j + y.j ≤ 58 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT114a :x.j ≤ 29
    · exact pair fT114al gT114al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT114ah gT114ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT114b :x.j ≤ 29
    · by_cases hT114bl :x.j ≤ 15
      · exact pair fT114bll gT114bll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT114blh gT114blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT114bh gT114bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT114:Packing rootT114 vT114:=
  ⟨checkT114 (Or.inl rfl),checkT114 (Or.inr (Or.inl rfl)),checkT114 (Or.inr (Or.inr rfl))⟩
def Yek:Pass86.Tag:=⟨rootT114,vT114,by decide,by decide,packT114⟩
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
def vT115:Shape:= ⟨722190554768511590400,3529911958489903564800,43669218879153561600⟩
def rootT115:Shape:= ⟨123,58,18⟩
def tT115al:Shape:= ⟨12177185803092841412,119803276380541277365,174059464489935468424⟩
theorem fT115al:Front rootT115 vT115 tT115al 90 2 29:=
front93 [8,15] (by decide +kernel)
theorem gT115al:Back rootT115 tT115al 102 2 53:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,44,47,50] (by decide +kernel)
def tT115ah:Shape:= ⟨6446967820480750934,132657419859218380800,206235496484813030400⟩
theorem fT115ah:Front rootT115 vT115 tT115ah 90 30 56:=
front93 [36,43,50,53] (by decide +kernel)
theorem gT115ah:Back rootT115 tT115ah 122 2 28:=
back93 [5,8,10,12,14,15,17,19,22,25,26,27] (by decide +kernel)
def tT115bll:Shape:= ⟨11460900703220025600,70125259891088832000,99723819503891059200⟩
theorem fT115bll:Front rootT115 vT115 tT115bll 122 2 15:=
front93 [] (by decide +kernel)
theorem gT115bll:Back rootT115 tT115bll 32 2 50:=
back93 [5,8,14,26,32,38,44,47] (by decide +kernel)
def tT115blh:Shape:= ⟨10028334830112153600,61582204858213346743,87644755305081940115⟩
theorem fT115blh:Front rootT115 vT115 tT115blh 122 16 29:=
front93 [] (by decide +kernel)
theorem gT115blh:Back rootT115 tT115blh 32 2 42:=
back93 [4,7,12,17,22,32,37,40,41] (by decide +kernel)
def tT115bh:Shape:= ⟨6446967820480750934,41793979021198677334,59850788198632584534⟩
theorem fT115bh:Front rootT115 vT115 tT115bh 122 30 56:=
front93 [43,50,53] (by decide +kernel)
theorem gT115bh:Back rootT115 tT115bh 32 2 28:=
back93 [5,8,10,12,14,15,17,19,22,23,24,25,26,27] (by decide +kernel)
theorem checkT115 (ha:Ray a):PairCheck rootT115 vT115 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT115 123 58 z ≤ dot vT115 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 123 at hb
  change x.j + y.j ≤ 58 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT115a :x.j ≤ 29
    · exact pair fT115al gT115al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT115ah gT115ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT115b :x.j ≤ 29
    · by_cases hT115bl :x.j ≤ 15
      · exact pair fT115bll gT115bll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT115blh gT115blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT115bh gT115bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT115:Packing rootT115 vT115:=
  ⟨checkT115 (Or.inl rfl),checkT115 (Or.inr (Or.inl rfl)),checkT115 (Or.inr (Or.inr rfl))⟩
def Yel:Pass86.Tag:=⟨rootT115,vT115,by decide,by decide,packT115⟩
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
def vT116:Shape:= ⟨722190554768511590400,3817730961877671936000,46929591589430476800⟩
def rootT116:Shape:= ⟨134,58,18⟩
def tT116al:Shape:= ⟨12177185803092841412,124565663936582553600,181222418194764531953⟩
theorem fT116al:Front rootT116 vT116 tT116al 90 2 29:=
front93 [8,15] (by decide +kernel)
theorem gT116al:Back rootT116 tT116al 107 2 53:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,44,47,50] (by decide +kernel)
def tT116ah:Shape:= ⟨6446967820480750934,144521641479337574400,224620506379987660800⟩
theorem fT116ah:Front rootT116 vT116 tT116ah 90 30 56:=
front93 [36,43,50,53] (by decide +kernel)
theorem gT116ah:Back rootT116 tT116ah 133 2 28:=
back93 [5,8,10,12,14,15,17,19,22,25,26,27] (by decide +kernel)
def tT116bll:Shape:= ⟨12177185803092841412,74395606915167292236,105763277025504623436⟩
theorem fT116bll:Front rootT116 vT116 tT116bll 133 2 15:=
front93 [8] (by decide +kernel)
theorem gT116bll:Back rootT116 tT116bll 43 2 53:=
back93 [5,8,14,21,27,34,40,47,50] (by decide +kernel)
def tT116blh:Shape:= ⟨10028334830112153600,61582204858213346743,87644755305081940115⟩
theorem fT116blh:Front rootT116 vT116 tT116blh 133 16 29:=
front93 [] (by decide +kernel)
theorem gT116blh:Back rootT116 tT116blh 43 2 42:=
back93 [4,7,10,12,17,22,25,27,32,35,37,40,41] (by decide +kernel)
def tT116bh:Shape:= ⟨6446967820480750934,52245978096042632534,75609289773864226134⟩
theorem fT116bh:Front rootT116 vT116 tT116bh 133 30 56:=
front93 [43,50,53] (by decide +kernel)
theorem gT116bh:Back rootT116 tT116bh 43 2 28:=
back93 [5,8,10,12,14,15,17,19,20,21,22,23,24,25,26,27] (by decide +kernel)
theorem checkT116 (ha:Ray a):PairCheck rootT116 vT116 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT116 134 58 z ≤ dot vT116 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 134 at hb
  change x.j + y.j ≤ 58 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT116a :x.j ≤ 29
    · exact pair fT116al gT116al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT116ah gT116ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT116b :x.j ≤ 29
    · by_cases hT116bl :x.j ≤ 15
      · exact pair fT116bll gT116bll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT116blh gT116blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT116bh gT116bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT116:Packing rootT116 vT116:=
  ⟨checkT116 (Or.inl rfl),checkT116 (Or.inr (Or.inl rfl)),checkT116 (Or.inr (Or.inr rfl))⟩
def Yem:Pass86.Tag:=⟨rootT116,vT116,by decide,by decide,packT116⟩
end
end Koala6979.Solve12.Packs
