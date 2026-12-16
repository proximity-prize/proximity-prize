import ProximityPrize.SubmissionLower.Tray93_0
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
def vT72:Shape:= ⟨695901692145312460800,3752576926516524441600,92476057500726681600⟩
def rootT72:Shape:= ⟨135,57,17⟩
def tT72al:Shape:= ⟨12177185803092841412,123613186425374298353,179789827453798719248⟩
theorem fT72al:Front rootT72 vT72 tT72al 90 2 28:=
front93 [8,15] (by decide +kernel)
theorem gT72al:Back rootT72 tT72al 106 2 52:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,43,44,45,46,47,48,49,50,51] (by decide +kernel)
def tT72ah:Shape:= ⟨6446967820480750934,145600207081166592000,226291870915912627200⟩
theorem fT72ah:Front rootT72 vT72 tT72ah 90 29 55:=
front93 [35,42,49] (by decide +kernel)
theorem gT72ah:Back rootT72 tT72ah 134 2 28:=
back93 [5,8,10,12,14,15,17,19,22,25,26,27] (by decide +kernel)
def tT72b:Shape:= ⟨12177185803092841412,74395606915167292236,105763277025504623436⟩
theorem fT72b:Front rootT72 vT72 tT72b 134 2 55:=
front93 [8,15,28,35,42,46,49,50,51,52] (by decide +kernel)
theorem gT72b:Back rootT72 tT72b 44 2 55:=
back93 [5,8,12,15,22,28,35,42,46,49,50,51,52,54] (by decide +kernel)
theorem checkT72 (ha:Ray a):PairCheck rootT72 vT72 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT72 135 57 z ≤ dot vT72 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 135 at hb
  change x.j + y.j ≤ 57 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT72a :x.j ≤ 28
    · exact pair fT72al gT72al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT72ah gT72ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fT72b gT72b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT72:Packing rootT72 vT72:=
  ⟨checkT72 (Or.inl rfl),checkT72 (Or.inr (Or.inl rfl)),checkT72 (Or.inr (Or.inr rfl))⟩
def Ycu:Pass86.Tag:=⟨rootT72,vT72,by decide,by decide,packT72⟩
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
def vT73:Shape:= ⟨620690678769973248000,3718322408777412556800,96922023244012339200⟩
def rootT73:Shape:= ⟨143,54,16⟩
def tT73al:Shape:= ⟨11460900703220025600,125048785948769721600,184507757517788467200⟩
theorem fT73al:Front rootT73 vT73 tT73al 90 2 27:=
front93 [8,14,21] (by decide +kernel)
theorem gT73al:Back rootT73 tT73al 109 2 51:=
back93 [5,8,11,14,17,20,23,26,28,30,32,33,35,36,38,39,41,42,44,45,47,48] (by decide +kernel)
def tT73ah:Shape:= ⟨5730710763630451200,154228731895798732800,239662787203312358400⟩
theorem fT73ah:Front rootT73 vT73 tT73ah 90 28 52:=
front93 [34,40,46] (by decide +kernel)
theorem gT73ah:Back rootT73 tT73ah 142 2 26:=
back93 [5,8,11,14,17,20,23] (by decide +kernel)
def tT73b:Shape:= ⟨11460900703220025600,70766768854184140800,100688827366015104000⟩
theorem fT73b:Front rootT73 vT73 tT73b 142 2 52:=
front93 [8,14,21,27,34,40,43,46,47,48,49] (by decide +kernel)
theorem gT73b:Back rootT73 tT73b 52 2 52:=
back93 [5,8,11,14,18,21,24,27,31,34,37,40,43,44,45,46,47,48,49,51] (by decide +kernel)
theorem checkT73 (ha:Ray a):PairCheck rootT73 vT73 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT73 143 54 z ≤ dot vT73 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 143 at hb
  change x.j + y.j ≤ 54 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT73a :x.j ≤ 27
    · exact pair fT73al gT73al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT73ah gT73ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fT73b gT73b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT73:Packing rootT73 vT73:=
  ⟨checkT73 (Or.inl rfl),checkT73 (Or.inr (Or.inl rfl)),checkT73 (Or.inr (Or.inr rfl))⟩
def Ycv:Pass86.Tag:=⟨rootT73,vT73,by decide,by decide,packT73⟩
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
def vT74:Shape:= ⟨670502023064976384000,3634021817197097011200,67850337463626700800⟩
def rootT74:Shape:= ⟨133,56,17⟩
def tT74al:Shape:= ⟨12177185803092841412,122660708914166043106,178357236712832906542⟩
theorem fT74al:Front rootT74 vT74 tT74al 90 2 28:=
front93 [8,15] (by decide +kernel)
theorem gT74al:Back rootT74 tT74al 105 2 52:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,43,44,45,46,47,48,49,50,51] (by decide +kernel)
def tT74ah:Shape:= ⟨6446967820480750934,143443075877508556800,222949141844062694400⟩
theorem fT74ah:Front rootT74 vT74 tT74ah 90 29 54:=
front93 [35,41,48] (by decide +kernel)
theorem gT74ah:Back rootT74 tT74ah 132 2 27:=
back93 [5,8,11,14,16,18,20,21,23,24,26] (by decide +kernel)
def tT74bl:Shape:= ⟨12177185803092841412,74395606915167292236,105763277025504623436⟩
theorem fT74bl:Front rootT74 vT74 tT74bl 132 2 28:=
front93 [8,15] (by decide +kernel)
theorem gT74bl:Back rootT74 tT74bl 42 2 54:=
back93 [5,8,12,15,22,28,35,41,45,48,50,51] (by decide +kernel)
def tT74bh:Shape:= ⟨6446967820480750934,51295796361965909334,74176698721570440534⟩
theorem fT74bh:Front rootT74 vT74 tT74bh 132 29 54:=
front93 [41,48] (by decide +kernel)
theorem gT74bh:Back rootT74 tT74bh 42 2 27:=
back93 [5,8,11,14,16,18,20,21,23,24,26] (by decide +kernel)
theorem checkT74 (ha:Ray a):PairCheck rootT74 vT74 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT74 133 56 z ≤ dot vT74 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 133 at hb
  change x.j + y.j ≤ 56 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT74a :x.j ≤ 28
    · exact pair fT74al gT74al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT74ah gT74ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT74b :x.j ≤ 28
    · exact pair fT74bl gT74bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT74bh gT74bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT74:Packing rootT74 vT74:=
  ⟨checkT74 (Or.inl rfl),checkT74 (Or.inr (Or.inl rfl)),checkT74 (Or.inr (Or.inr rfl))⟩
def Ycw:Pass86.Tag:=⟨rootT74,vT74,by decide,by decide,packT74⟩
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
def vT75:Shape:= ⟨803131929706738176000,3881147762910691584000,44854808955617894400⟩
def rootT75:Shape:= ⟨128,61,19⟩
def tT75al:Shape:= ⟨12893472024686557867,125032125007176157867,181530952950266205867⟩
theorem fT75al:Front rootT75 vT75 tT75al 90 2 30:=
front93 [9,16] (by decide +kernel)
theorem gT75al:Back rootT75 tT75al 106 2 54:=
back93 [5,8,10,12,14,15,19,22,25,28,32,35,38,41,43,45,47,48,50,51,53] (by decide +kernel)
def tT75ahl:Shape:= ⟨7163232505033175040,138050247868363468800,214592319164437862400⟩
theorem fT75ahl:Front rootT75 vT75 tT75ahl 90 31 45:=
front93 [38] (by decide +kernel)
theorem gT75ahl:Back rootT75 tT75ahl 127 2 30:=
back93 [5,7,9,11,13,16,20,23,25,27,29] (by decide +kernel)
def tT75ahh:Shape:= ⟨3582031125505044480,138050247868363468800,214592319164437862400⟩
theorem fT75ahh:Front rootT75 vT75 tT75ahh 90 46 59:=
front93 [52,56] (by decide +kernel)
theorem gT75ahh:Back rootT75 tT75ahh 127 2 15:=
back93 [5,8,10,12,14] (by decide +kernel)
def tT75bll:Shape:= ⟨12177185803092841412,74395606915167292236,105763277025504623436⟩
theorem fT75bll:Front rootT75 vT75 tT75bll 127 2 16:=
front93 [] (by decide +kernel)
theorem gT75bll:Back rootT75 tT75bll 37 2 52:=
back93 [5,8,14,21,27,34,40,46,49,50,51] (by decide +kernel)
def tT75blh:Shape:= ⟨10028334830112153600,61582204858213346743,87644755305081940115⟩
theorem fT75blh:Front rootT75 vT75 tT75blh 127 17 30:=
front93 [] (by decide +kernel)
theorem gT75blh:Back rootT75 tT75blh 37 2 44:=
back93 [4,7,12,18,23,29,34,37,39,41,42] (by decide +kernel)
def tT75bhl:Shape:= ⟨7163232505033175040,47976439569618032640,68754362745521233920⟩
theorem fT75bhl:Front rootT75 vT75 tT75bhl 127 31 45:=
front93 [] (by decide +kernel)
theorem gT75bhl:Back rootT75 tT75bhl 37 2 30:=
back93 [5,7,9,11,13,16,20,23,25,26,27,29] (by decide +kernel)
def tT75bhh:Shape:= ⟨3582031125505044480,40979343703751884800,64169510931190886400⟩
theorem fT75bhh:Front rootT75 vT75 tT75bhh 127 46 59:=
front93 [52,56] (by decide +kernel)
theorem gT75bhh:Back rootT75 tT75bhh 37 2 15:=
back93 [5,8,10,11,12,14] (by decide +kernel)
theorem checkT75 (ha:Ray a):PairCheck rootT75 vT75 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT75 128 61 z ≤ dot vT75 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 128 at hb
  change x.j + y.j ≤ 61 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT75a :x.j ≤ 30
    · exact pair fT75al gT75al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT75ah :x.j ≤ 45
      · exact pair fT75ahl gT75ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT75ahh gT75ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT75b :x.j ≤ 30
    · by_cases hT75bl :x.j ≤ 16
      · exact pair fT75bll gT75bll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT75blh gT75blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT75bh :x.j ≤ 45
      · exact pair fT75bhl gT75bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT75bhh gT75bhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT75:Packing rootT75 vT75:=
  ⟨checkT75 (Or.inl rfl),checkT75 (Or.inr (Or.inl rfl)),checkT75 (Or.inr (Or.inr rfl))⟩
def Ycx:Pass86.Tag:=⟨rootT75,vT75,by decide,by decide,packT75⟩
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
def vT76:Shape:= ⟨620690678769973248000,3887648049167047987200,100379996599901184000⟩
def rootT76:Shape:= ⟨150,54,16⟩
def tT76al:Shape:= ⟨11460900703220025600,127905734216905804800,189521851125563366400⟩
theorem fT76al:Front rootT76 vT76 tT76al 90 2 27:=
front93 [8,14,21] (by decide +kernel)
theorem gT76al:Back rootT76 tT76al 112 2 51:=
back93 [5,8,11,14,17,20,23,26,28,30,32,33,35,36,38,39,41,42,44,45,47,48] (by decide +kernel)
def tT76ah:Shape:= ⟨5730710763630451200,161778691108601856000,251362338954787123200⟩
theorem fT76ah:Front rootT76 vT76 tT76ah 90 28 52:=
front93 [40,46] (by decide +kernel)
theorem gT76ah:Back rootT76 tT76ah 149 2 26:=
back93 [5,8,11,14,17,20,23] (by decide +kernel)
def tT76b:Shape:= ⟨11460900703220025600,77432981479835001600,110716962706007529600⟩
theorem fT76b:Front rootT76 vT76 tT76b 149 2 52:=
front93 [8,14,21,27,34,40,43,46,47,48,49] (by decide +kernel)
theorem gT76b:Back rootT76 tT76b 59 2 52:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,43,44,45,46,47,48,49,51] (by decide +kernel)
theorem checkT76 (ha:Ray a):PairCheck rootT76 vT76 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT76 150 54 z ≤ dot vT76 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 150 at hb
  change x.j + y.j ≤ 54 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT76a :x.j ≤ 27
    · exact pair fT76al gT76al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT76ah gT76ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fT76b gT76b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT76:Packing rootT76 vT76:=
  ⟨checkT76 (Or.inl rfl),checkT76 (Or.inr (Or.inl rfl)),checkT76 (Or.inr (Or.inr rfl))⟩
def Ycy:Pass86.Tag:=⟨rootT76,vT76,by decide,by decide,packT76⟩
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
def vT77:Shape:= ⟨722190554768511590400,3922392417655042252800,48115181665894809600⟩
def rootT77:Shape:= ⟨138,58,18⟩
def tT77al:Shape:= ⟨12177185803092841412,126470618958999064095,184507757517788467200⟩
theorem fT77al:Front rootT77 vT77 tT77al 90 2 29:=
front93 [8,15] (by decide +kernel)
theorem gT77al:Back rootT77 tT77al 109 2 53:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,44,47,50] (by decide +kernel)
def tT77ah:Shape:= ⟨6446967820480750934,148835903886653644800,231305964523687526400⟩
theorem fT77ah:Front rootT77 vT77 tT77ah 90 30 56:=
front93 [36,43,50,53] (by decide +kernel)
theorem gT77ah:Back rootT77 tT77ah 137 2 28:=
back93 [5,8,10,12,14,15,17,19,22,25,26,27] (by decide +kernel)
def tT77blll:Shape:= ⟨11460900703220025600,70125259891088832000,99723819503891059200⟩
theorem fT77blll:Front rootT77 vT77 tT77blll 137 2 8:=
front93 [] (by decide +kernel)
theorem gT77blll:Back rootT77 tT77blll 47 2 48:=
back93 [4,7,10,13,19,25,31,37,43,46,47] (by decide +kernel)
def tT77bllh:Shape:= ⟨11460900703220025600,70125259891088832000,99723819503891059200⟩
theorem fT77bllh:Front rootT77 vT77 tT77bllh 137 9 15:=
front93 [] (by decide +kernel)
theorem gT77bllh:Back rootT77 tT77bllh 47 2 49:=
back93 [4,7,10,13,19,25,31,37,43,46,47,48] (by decide +kernel)
def tT77blh:Shape:= ⟨10028334830112153600,63176324017195337143,90043775239291040915⟩
theorem fT77blh:Front rootT77 vT77 tT77blh 137 16 29:=
front93 [] (by decide +kernel)
theorem gT77blh:Back rootT77 tT77blh 47 2 42:=
back93 [4,7,10,12,17,20,22,25,27,32,35,37,38,39,40,41] (by decide +kernel)
def tT77bhl:Shape:= ⟨6446967820480750934,56046705032349525334,81339653983039368534⟩
theorem fT77bhl:Front rootT77 vT77 tT77bhl 137 30 43:=
front93 [] (by decide +kernel)
theorem gT77bhl:Back rootT77 tT77bhl 47 2 28:=
back93 [5,8,10,12,14,15,17,19,20,21,22,23,24,25,26,27] (by decide +kernel)
def tT77bhh:Shape:= ⟨2865873228782361600,51764999722042060800,80883156290440550400⟩
theorem fT77bhh:Front rootT77 vT77 tT77bhh 137 44 56:=
front93 [50,53] (by decide +kernel)
theorem gT77bhh:Back rootT77 tT77bhh 47 2 14:=
back93 [5,8,11] (by decide +kernel)
theorem checkT77 (ha:Ray a):PairCheck rootT77 vT77 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT77 138 58 z ≤ dot vT77 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 138 at hb
  change x.j + y.j ≤ 58 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT77a :x.j ≤ 29
    · exact pair fT77al gT77al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT77ah gT77ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT77b :x.j ≤ 29
    · by_cases hT77bl :x.j ≤ 15
      · by_cases hT77bll :x.j ≤ 8
        · exact pair fT77blll gT77blll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · exact pair fT77bllh gT77bllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT77blh gT77blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT77bh :x.j ≤ 43
      · exact pair fT77bhl gT77bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT77bhh gT77bhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT77:Packing rootT77 vT77:=
  ⟨checkT77 (Or.inl rfl),checkT77 (Or.inr (Or.inl rfl)),checkT77 (Or.inr (Or.inr rfl))⟩
def Ycz:Pass86.Tag:=⟨rootT77,vT77,by decide,by decide,packT77⟩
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
def vT78:Shape:= ⟨803131929706738176000,3908745717245756006400,45151206474733977600⟩
def rootT78:Shape:= ⟨129,61,19⟩
def tT78al:Shape:= ⟨12893472024686557867,125032125007176157867,181530952950266205867⟩
theorem fT78al:Front rootT78 vT78 tT78al 90 2 30:=
front93 [9,16] (by decide +kernel)
theorem gT78al:Back rootT78 tT78al 106 2 54:=
back93 [5,8,10,12,14,15,19,22,25,28,32,35,38,41,43,45,47,48,50,51,53] (by decide +kernel)
def tT78ahl:Shape:= ⟨7163232505033175040,139128813470192486400,216263683700362828800⟩
theorem fT78ahl:Front rootT78 vT78 tT78ahl 90 31 45:=
front93 [38] (by decide +kernel)
theorem gT78ahl:Back rootT78 tT78ahl 128 2 30:=
back93 [5,7,9,11,13,16,20,23,25,27,29] (by decide +kernel)
def tT78ahh:Shape:= ⟨3582031125505044480,139128813470192486400,216263683700362828800⟩
theorem fT78ahh:Front rootT78 vT78 tT78ahh 90 46 59:=
front93 [52,56] (by decide +kernel)
theorem gT78ahh:Back rootT78 tT78ahh 128 2 15:=
back93 [5,8,10,12,14] (by decide +kernel)
def tT78bll:Shape:= ⟨12177185803092841412,74395606915167292236,105763277025504623436⟩
theorem fT78bll:Front rootT78 vT78 tT78bll 128 2 16:=
front93 [] (by decide +kernel)
theorem gT78bll:Back rootT78 tT78bll 38 2 52:=
back93 [5,8,14,21,27,34,40,46,49,50,51] (by decide +kernel)
def tT78blh:Shape:= ⟨10028334830112153600,61582204858213346743,87644755305081940115⟩
theorem fT78blh:Front rootT78 vT78 tT78blh 128 17 30:=
front93 [] (by decide +kernel)
theorem gT78blh:Back rootT78 tT78blh 38 2 44:=
back93 [4,7,10,12,18,23,29,34,37,39,41,42] (by decide +kernel)
def tT78bhl:Shape:= ⟨7163232505033175040,48927109156335206400,70186953731657825280⟩
theorem fT78bhl:Front rootT78 vT78 tT78bhl 128 31 45:=
front93 [] (by decide +kernel)
theorem gT78bhl:Back rootT78 tT78bhl 38 2 30:=
back93 [5,7,9,11,13,16,20,23,25,26,27,29] (by decide +kernel)
def tT78bhh:Shape:= ⟨3582031125505044480,42057909305580902400,65840875467115852800⟩
theorem fT78bhh:Front rootT78 vT78 tT78bhh 128 46 59:=
front93 [52,56] (by decide +kernel)
theorem gT78bhh:Back rootT78 tT78bhh 38 2 15:=
back93 [5,8,10,11,12,14] (by decide +kernel)
theorem checkT78 (ha:Ray a):PairCheck rootT78 vT78 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT78 129 61 z ≤ dot vT78 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 129 at hb
  change x.j + y.j ≤ 61 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT78a :x.j ≤ 30
    · exact pair fT78al gT78al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT78ah :x.j ≤ 45
      · exact pair fT78ahl gT78ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT78ahh gT78ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT78b :x.j ≤ 30
    · by_cases hT78bl :x.j ≤ 16
      · exact pair fT78bll gT78bll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT78blh gT78blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT78bh :x.j ≤ 45
      · exact pair fT78bhl gT78bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT78bhh gT78bhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT78:Packing rootT78 vT78:=
  ⟨checkT78 (Or.inl rfl),checkT78 (Or.inr (Or.inl rfl)),checkT78 (Or.inr (Or.inr rfl))⟩
def Yda:Pass86.Tag:=⟨rootT78,vT78,by decide,by decide,packT78⟩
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
def vT79:Shape:= ⟨695901692145312460800,3983174634819695155200,96922023244012339200⟩
def rootT79:Shape:= ⟨144,57,17⟩
def tT79al:Shape:= ⟨12177185803092841412,128375573981415574589,187850486589638400000⟩
theorem fT79al:Front rootT79 vT79 tT79al 90 2 28:=
front93 [8,15] (by decide +kernel)
theorem gT79al:Back rootT79 tT79al 111 2 52:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,43,44,45,46,47,48,49,50,51] (by decide +kernel)
def tT79ah:Shape:= ⟨6446967820480750934,155307297497627750400,241334151739237324800⟩
theorem fT79ah:Front rootT79 vT79 tT79ah 90 29 55:=
front93 [35,42,49] (by decide +kernel)
theorem gT79ah:Back rootT79 tT79ah 143 2 28:=
back93 [5,8,10,12,14,15,17,19,22,25,26,27] (by decide +kernel)
def tT79b:Shape:= ⟨12177185803092841412,74395606915167292236,105763277025504623436⟩
theorem fT79b:Front rootT79 vT79 tT79b 143 2 55:=
front93 [8,15,28,35,42,46,49,50,51,52] (by decide +kernel)
theorem gT79b:Back rootT79 tT79b 53 2 55:=
back93 [5,8,10,12,15,19,22,28,32,35,39,42,46,49,50,51,52,54] (by decide +kernel)
theorem checkT79 (ha:Ray a):PairCheck rootT79 vT79 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT79 144 57 z ≤ dot vT79 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 144 at hb
  change x.j + y.j ≤ 57 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT79a :x.j ≤ 28
    · exact pair fT79al gT79al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT79ah gT79ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fT79b gT79b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT79:Packing rootT79 vT79:=
  ⟨checkT79 (Or.inl rfl),checkT79 (Or.inr (Or.inl rfl)),checkT79 (Or.inr (Or.inr rfl))⟩
def Ydb:Pass86.Tag:=⟨rootT79,vT79,by decide,by decide,packT79⟩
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
def vT80:Shape:= ⟨645546951002450534400,4060699218601851340800,52857541971752140800⟩
def rootT80:Shape:= ⟨153,55,17⟩
def tT80all:Shape:= ⟨9312054722513675816,106487574724813540431,159437289478913971200⟩
theorem fT80all:Front rootT80 vT80 tT80all 90 2 14:=
front93 [] (by decide +kernel)
theorem gT80all:Back rootT80 tT80all 94 2 39:=
back93 [4,5,6,8,9,11,14,16,20,23,25,28,30,32,33,35,37,38] (by decide +kernel)
def tT80alh:Shape:= ⟨9312054722513675816,125521231107298808124,192864580197413299200⟩
theorem fT80alh:Front rootT80 vT80 tT80alh 90 15 27:=
front93 [] (by decide +kernel)
theorem gT80alh:Back rootT80 tT80alh 114 2 40:=
back93 [4,5,6,8,9,11,14,16,19,21,23,24,26,29,31,32,33,34,35,36,38] (by decide +kernel)
def tT80ahl:Shape:= ⟨6446967820480750934,144521641479337574400,224620506379987660800⟩
theorem fT80ahl:Front rootT80 vT80 tT80ahl 90 28 40:=
front93 [] (by decide +kernel)
theorem gT80ahl:Back rootT80 tT80ahl 133 2 27:=
back93 [5,8,11,14,16,18,20,21,23,24,26] (by decide +kernel)
def tT80ahh:Shape:= ⟨2865873228782361600,165014387914088908800,256376432562562022400⟩
theorem fT80ahh:Front rootT80 vT80 tT80ahh 90 41 53:=
front93 [47] (by decide +kernel)
theorem gT80ahh:Back rootT80 tT80ahh 152 2 14:=
back93 [5,8,11] (by decide +kernel)
def tT80bllll:Shape:= ⟨11460900703220025600,80289929747971084800,115014734994575712000⟩
theorem fT80bllll:Front rootT80 vT80 tT80bllll 152 2 5:=
front93 [] (by decide +kernel)
theorem gT80bllll:Back rootT80 tT80bllll 62 2 50:=
back93 [5,8,11,14,17,20,23,26,29,32,35,38,41,44,47] (by decide +kernel)
def tT80blllh:Shape:= ⟨11460900703220025600,80289929747971084800,115014734994575712000⟩
theorem fT80blllh:Front rootT80 vT80 tT80blllh 152 6 8:=
front93 [] (by decide +kernel)
theorem gT80blllh:Back rootT80 tT80blllh 62 2 49:=
back93 [4,7,10,13,16,19,22,25,28,31,34,37,40,43,44,45,46,47,48] (by decide +kernel)
def tT80bllh:Shape:= ⟨10744616949412290560,78873738376271298560,113273666932919060480⟩
theorem fT80bllh:Front rootT80 vT80 tT80bllh 152 9 14:=
front93 [] (by decide +kernel)
theorem gT80bllh:Back rootT80 tT80bllh 62 2 46:=
back93 [4,7,10,13,16,19,22,24,27,30,35,38,41,44] (by decide +kernel)
def tT80blh:Shape:= ⟨9312054722513675816,76033724512837112124,109791655544113482831⟩
theorem fT80blh:Front rootT80 vT80 tT80blh 152 15 27:=
front93 [] (by decide +kernel)
theorem gT80blh:Back rootT80 tT80blh 62 2 40:=
back93 [4,6,8,9,11,14,16,19,21,23,24,26,29,31,34,35,36,38] (by decide +kernel)
def tT80bhl:Shape:= ⟨6446967820480750934,70299431043500373334,105953624329315046400⟩
theorem fT80bhl:Front rootT80 vT80 tT80bhl 152 28 40:=
front93 [] (by decide +kernel)
theorem gT80bhl:Back rootT80 tT80bhl 62 2 27:=
back93 [5,8,11,14,16,18,20,21,23,24,26] (by decide +kernel)
def tT80bhhl:Shape:= ⟨2865873228782361600,67943483749477324800,105953624329315046400⟩
theorem fT80bhhl:Front rootT80 vT80 tT80bhhl 152 41 47:=
front93 [] (by decide +kernel)
theorem gT80bhhl:Back rootT80 tT80bhhl 62 2 14:=
back93 [5,8,11] (by decide +kernel)
def tT80bhhhl:Shape:= ⟨1433969331251712000,67943483749477324800,105953624329315046400⟩
theorem fT80bhhhl:Front rootT80 vT80 tT80bhhhl 152 48 50:=
front93 [] (by decide +kernel)
theorem gT80bhhhl:Back rootT80 tT80bhhhl 62 2 7:=
back93 [4,5,6] (by decide +kernel)
def tT80bhhhhlla:Shape:= ⟨979771007352268800,67943483749477324800,105953624329315046400⟩
theorem fT80bhhhhlla:Front rootT80 vT80 tT80bhhhhlla 121 51 51:=
front93 [] (by decide +kernel)
theorem gT80bhhhhlla:Back rootT80 tT80bhhhhlla 62 2 4:=
back93 [] (by decide +kernel)
def tT80bhhhhllb:Shape:= ⟨979771007352268800,34507950092777779200,54141323715641088000⟩
theorem fT80bhhhhllb:Front rootT80 vT80 tT80bhhhhllb 152 51 51:=
front93 [] (by decide +kernel)
theorem gT80bhhhhllb:Back rootT80 tT80bhhhhllb 31 2 4:=
back93 [] (by decide +kernel)
def tT80bhhhhlh:Shape:= ⟨979771007352268800,67943483749477324800,105953624329315046400⟩
theorem fT80bhhhhlh:Front rootT80 vT80 tT80bhhhhlh 152 52 52:=
front93 [] (by decide +kernel)
theorem gT80bhhhhlh:Back rootT80 tT80bhhhhlh 62 2 3:=
back93 [] (by decide +kernel)
def tT80bhhhhh:Shape:= ⟨979771007352268800,67943483749477324800,105953624329315046400⟩
theorem fT80bhhhhh:Front rootT80 vT80 tT80bhhhhh 152 53 53:=
front93 [] (by decide +kernel)
theorem gT80bhhhhh:Back rootT80 tT80bhhhhh 62 2 2:=
back93 [] (by decide +kernel)
theorem checkT80 (ha:Ray a):PairCheck rootT80 vT80 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT80 153 55 z ≤ dot vT80 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 153 at hb
  change x.j + y.j ≤ 55 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT80a :x.j ≤ 27
    · by_cases hT80al :x.j ≤ 14
      · exact pair fT80all gT80all hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT80alh gT80alh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT80ah :x.j ≤ 40
      · exact pair fT80ahl gT80ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT80ahh gT80ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT80b :x.j ≤ 27
    · by_cases hT80bl :x.j ≤ 14
      · by_cases hT80bll :x.j ≤ 8
        · by_cases hT80blll :x.j ≤ 5
          · exact pair fT80bllll gT80bllll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
          · exact pair fT80blllh gT80blllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · exact pair fT80bllh gT80bllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT80blh gT80blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT80bh :x.j ≤ 40
      · exact pair fT80bhl gT80bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · by_cases hT80bhh :x.j ≤ 47
        · exact pair fT80bhhl gT80bhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · by_cases hT80bhhh :x.j ≤ 50
          · exact pair fT80bhhhl gT80bhhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
          · by_cases hT80bhhhh :x.j ≤ 52
            · by_cases hT80bhhhhl :x.j ≤ 51
              · by_cases hT80bhhhhll :x.b ≤ 121
                · exact pair fT80bhhhhlla gT80bhhhhlla hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
                · exact pair fT80bhhhhllb gT80bhhhhllb hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
              · exact pair fT80bhhhhlh gT80bhhhhlh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
            · exact pair fT80bhhhhh gT80bhhhhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT80:Packing rootT80 vT80:=
  ⟨checkT80 (Or.inl rfl),checkT80 (Or.inr (Or.inl rfl)),checkT80 (Or.inr (Or.inr rfl))⟩
def Ydc:Pass86.Tag:=⟨rootT80,vT80,by decide,by decide,packT80⟩
end
end Koala6979.Solve12.Packs
