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
def vT18:Shape:= ⟨670502023064976384000,4011682375768561459200,73778290309735372800⟩
def rootT18:Shape:= ⟨148,56,17⟩
def tT18al:Shape:= ⟨12177185803092841412,130280529003832085083,191193215661488332800⟩
theorem fT18al:Front rootT18 vT18 tT18al 90 2 28:=
front93 [8,15] (by decide +kernel)
theorem gT18al:Back rootT18 tT18al 113 2 52:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,43,44,45,46,47,48,49,50,51] (by decide +kernel)
def tT18ah:Shape:= ⟨6446967820480750934,159621559904943820800,248019609882937190400⟩
theorem fT18ah:Front rootT18 vT18 tT18ah 90 29 54:=
front93 [41,48] (by decide +kernel)
theorem gT18ah:Back rootT18 tT18ah 147 2 27:=
back93 [5,8,11,14,16,18,20,21,23,24,26] (by decide +kernel)
def tT18bl:Shape:= ⟨12177185803092841412,76941788376169791248,109592881146473896659⟩
theorem fT18bl:Front rootT18 vT18 tT18bl 147 2 28:=
front93 [8,15] (by decide +kernel)
theorem gT18bl:Back rootT18 tT18bl 57 2 54:=
back93 [5,8,10,12,15,19,22,25,28,32,35,38,41,43,45,47,48,50,51] (by decide +kernel)
def tT18bh:Shape:= ⟨6446967820480750934,65548522373116757334,97596801649690214400⟩
theorem fT18bh:Front rootT18 vT18 tT18bh 147 29 54:=
front93 [41,48,50,51] (by decide +kernel)
theorem gT18bh:Back rootT18 tT18bh 57 2 27:=
back93 [5,8,11,14,16,18,20,21,23,24,26] (by decide +kernel)
theorem checkT18 (ha:Ray a):PairCheck rootT18 vT18 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT18 148 56 z ≤ dot vT18 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 148 at hb
  change x.j + y.j ≤ 56 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT18a :x.j ≤ 28
    · exact pair fT18al gT18al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT18ah gT18ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT18b :x.j ≤ 28
    · exact pair fT18bl gT18bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT18bh gT18bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT18:Packing rootT18 vT18:=
  ⟨checkT18 (Or.inl rfl),checkT18 (Or.inr (Or.inl rfl)),checkT18 (Or.inr (Or.inr rfl))⟩
def Yas:Pass86.Tag:=⟨rootT18,vT18,by decide,by decide,packT18⟩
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
def vT19:Shape:= ⟨775410476692817203200,4036505664052508774400,92970053694425088000⟩
def rootT19:Shape:= ⟨137,60,18⟩
def tT19al:Shape:= ⟨12893472024686557867,128842608996292061867,187261315836297463467⟩
theorem fT19al:Front rootT19 vT19 tT19al 90 2 30:=
front93 [9,16] (by decide +kernel)
theorem gT19al:Back rootT19 tT19al 110 2 54:=
back93 [5,8,10,12,14,15,19,22,25,28,32,35,38,41,43,45,47,48,50,51,53] (by decide +kernel)
def tT19ah:Shape:= ⟨6446967820480750934,147757338284824627200,229634599987762560000⟩
theorem fT19ah:Front rootT19 vT19 tT19ah 90 31 58:=
front93 [37,44,51] (by decide +kernel)
theorem gT19ah:Back rootT19 tT19ah 136 2 29:=
back93 [5,8,10,12,14,15,17,19,22,26] (by decide +kernel)
def tT19b:Shape:= ⟨12893472024686557867,78665341832096494934,111802695877152486400⟩
theorem fT19b:Front rootT19 vT19 tT19b 136 2 58:=
front93 [9,16,30,37,44,48,51,53,55] (by decide +kernel)
theorem gT19b:Back rootT19 tT19b 46 2 58:=
back93 [5,9,16,23,30,37,44,48,51,53,55,57] (by decide +kernel)
theorem checkT19 (ha:Ray a):PairCheck rootT19 vT19 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT19 137 60 z ≤ dot vT19 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 137 at hb
  change x.j + y.j ≤ 60 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT19a :x.j ≤ 30
    · exact pair fT19al gT19al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT19ah gT19ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fT19b gT19b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT19:Packing rootT19 vT19:=
  ⟨checkT19 (Or.inl rfl),checkT19 (Or.inr (Or.inl rfl)),checkT19 (Or.inr (Or.inr rfl))⟩
def Yat:Pass86.Tag:=⟨rootT19,vT19,by decide,by decide,packT19⟩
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
def vT20:Shape:= ⟨748578217221759283200,3966699806644961894400,69035928032848435200⟩
def rootT20:Shape:= ⟨137,59,18⟩
def tT20al:Shape:= ⟨12177185803092841412,126470618958999064095,184507757517788467200⟩
theorem fT20al:Front rootT20 vT20 tT20al 90 2 29:=
front93 [15] (by decide +kernel)
theorem gT20al:Back rootT20 tT20al 109 2 53:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,44,47,50] (by decide +kernel)
def tT20ah:Shape:= ⟨6446967820480750934,147757338284824627200,229634599987762560000⟩
theorem fT20ah:Front rootT20 vT20 tT20ah 90 30 57:=
front93 [36,43,50] (by decide +kernel)
theorem gT20ah:Back rootT20 tT20ah 136 2 29:=
back93 [5,8,10,12,14,15,17,19,22,26] (by decide +kernel)
def tT20bl:Shape:= ⟨12893472024686557867,78665341832096494934,111802695877152486400⟩
theorem fT20bl:Front rootT20 vT20 tT20bl 136 2 29:=
front93 [8,15] (by decide +kernel)
theorem gT20bl:Back rootT20 tT20bl 46 2 57:=
back93 [5,8,12,15,22,29,36,43,50,52,53,54] (by decide +kernel)
def tT20bh:Shape:= ⟨6446967820480750934,55096523298272802134,79907062930745582934⟩
theorem fT20bh:Front rootT20 vT20 tT20bh 136 30 57:=
front93 [43,50,52,54] (by decide +kernel)
theorem gT20bh:Back rootT20 tT20bh 46 2 29:=
back93 [5,8,10,12,14,15,17,19,20,21,22,23,24,26] (by decide +kernel)
theorem checkT20 (ha:Ray a):PairCheck rootT20 vT20 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT20 137 59 z ≤ dot vT20 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 137 at hb
  change x.j + y.j ≤ 59 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT20a :x.j ≤ 29
    · exact pair fT20al gT20al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT20ah gT20ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT20b :x.j ≤ 29
    · exact pair fT20bl gT20bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT20bh gT20bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT20:Packing rootT20 vT20:=
  ⟨checkT20 (Or.inl rfl),checkT20 (Or.inr (Or.inl rfl)),checkT20 (Or.inr (Or.inr rfl))⟩
def Yau:Pass86.Tag:=⟨rootT20,vT20,by decide,by decide,packT20⟩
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
def vT21:Shape:= ⟨775410476692817203200,4117669337992397875200,94452042275520307200⟩
def rootT21:Shape:= ⟨140,60,18⟩
def tT21al:Shape:= ⟨12893472024686557867,130747850990850013867,190126497279313092267⟩
theorem fT21al:Front rootT21 vT21 tT21al 90 2 30:=
front93 [9,16] (by decide +kernel)
theorem gT21al:Back rootT21 tT21al 112 2 54:=
back93 [5,8,10,12,14,15,17,19,22,25,28,32,35,38,41,43,45,47,48,50,51,53] (by decide +kernel)
def tT21ah:Shape:= ⟨6446967820480750934,150993035090311680000,234648693595537459200⟩
theorem fT21ah:Front rootT21 vT21 tT21ah 90 31 58:=
front93 [44,51] (by decide +kernel)
theorem gT21ah:Back rootT21 tT21ah 139 2 29:=
back93 [5,8,10,12,14,15,17,19,22,26] (by decide +kernel)
def tT21b:Shape:= ⟨12893472024686557867,78665341832096494934,111802695877152486400⟩
theorem fT21b:Front rootT21 vT21 tT21b 139 2 58:=
front93 [9,16,30,37,44,48,51,53,55] (by decide +kernel)
theorem gT21b:Back rootT21 tT21b 49 2 58:=
back93 [5,9,13,16,23,30,37,44,48,51,53,55,57] (by decide +kernel)
theorem checkT21 (ha:Ray a):PairCheck rootT21 vT21 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT21 140 60 z ≤ dot vT21 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 140 at hb
  change x.j + y.j ≤ 60 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT21a :x.j ≤ 30
    · exact pair fT21al gT21al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT21ah gT21ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fT21b gT21b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT21:Packing rootT21 vT21:=
  ⟨checkT21 (Or.inl rfl),checkT21 (Or.inr (Or.inl rfl)),checkT21 (Or.inr (Or.inr rfl))⟩
def Yav:Pass86.Tag:=⟨rootT21,vT21,by decide,by decide,packT21⟩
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
def vT22:Shape:= ⟨775410476692817203200,4144723895972360908800,94946038469218713600⟩
def rootT22:Shape:= ⟨141,60,18⟩
def tT22al:Shape:= ⟨12893472024686557867,130747850990850013867,190126497279313092267⟩
theorem fT22al:Front rootT22 vT22 tT22al 90 2 30:=
front93 [9,16] (by decide +kernel)
theorem gT22al:Back rootT22 tT22al 112 2 54:=
back93 [5,8,10,12,14,15,17,19,22,25,28,32,35,38,41,43,45,47,48,50,51,53] (by decide +kernel)
def tT22ah:Shape:= ⟨6446967820480750934,152071600692140697600,236320058131462425600⟩
theorem fT22ah:Front rootT22 vT22 tT22ah 90 31 58:=
front93 [44,51] (by decide +kernel)
theorem gT22ah:Back rootT22 tT22ah 140 2 29:=
back93 [5,8,10,12,14,15,17,19,22,26] (by decide +kernel)
def tT22b:Shape:= ⟨12893472024686557867,78665341832096494934,111802695877152486400⟩
theorem fT22b:Front rootT22 vT22 tT22b 140 2 58:=
front93 [9,16,30,37,44,48,51,53,55] (by decide +kernel)
theorem gT22b:Back rootT22 tT22b 50 2 58:=
back93 [5,7,9,13,16,23,30,37,44,48,51,53,55,57] (by decide +kernel)
theorem checkT22 (ha:Ray a):PairCheck rootT22 vT22 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT22 141 60 z ≤ dot vT22 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 141 at hb
  change x.j + y.j ≤ 60 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT22a :x.j ≤ 30
    · exact pair fT22al gT22al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT22ah gT22ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fT22b gT22b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT22:Packing rootT22 vT22:=
  ⟨checkT22 (Or.inl rfl),checkT22 (Or.inr (Or.inl rfl)),checkT22 (Or.inr (Or.inr rfl))⟩
def Yaw:Pass86.Tag:=⟨rootT22,vT22,by decide,by decide,packT22⟩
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
def vT23:Shape:= ⟨748578217221759283200,4073139650493573120000,70616715458477414400⟩
def rootT23:Shape:= ⟨141,59,18⟩
def tT23al:Shape:= ⟨12177185803092841412,128375573981415574589,187850486589638400000⟩
theorem fT23al:Front rootT23 vT23 tT23al 90 2 29:=
front93 [15] (by decide +kernel)
theorem gT23al:Back rootT23 tT23al 111 2 53:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,44,47,50] (by decide +kernel)
def tT23ah:Shape:= ⟨6446967820480750934,152071600692140697600,236320058131462425600⟩
theorem fT23ah:Front rootT23 vT23 tT23ah 90 30 57:=
front93 [36,43,50] (by decide +kernel)
theorem gT23ah:Back rootT23 tT23ah 140 2 29:=
back93 [5,8,10,12,14,15,17,19,22,26] (by decide +kernel)
def tT23bl:Shape:= ⟨12893472024686557867,78665341832096494934,111802695877152486400⟩
theorem fT23bl:Front rootT23 vT23 tT23bl 140 2 29:=
front93 [8,15] (by decide +kernel)
theorem gT23bl:Back rootT23 tT23bl 50 2 57:=
back93 [5,8,12,15,22,29,36,43,50,52,53,54] (by decide +kernel)
def tT23bh:Shape:= ⟨6446967820480750934,58897250234579694934,85897249898215449600⟩
theorem fT23bh:Front rootT23 vT23 tT23bh 140 30 57:=
front93 [43,50,52,54] (by decide +kernel)
theorem gT23bh:Back rootT23 tT23bh 50 2 29:=
back93 [5,8,10,12,14,15,17,19,20,21,22,23,24,26] (by decide +kernel)
theorem checkT23 (ha:Ray a):PairCheck rootT23 vT23 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT23 141 59 z ≤ dot vT23 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 141 at hb
  change x.j + y.j ≤ 59 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT23a :x.j ≤ 29
    · exact pair fT23al gT23al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT23ah gT23ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT23b :x.j ≤ 29
    · exact pair fT23bl gT23bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT23bh gT23bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT23:Packing rootT23 vT23:=
  ⟨checkT23 (Or.inl rfl),checkT23 (Or.inr (Or.inl rfl)),checkT23 (Or.inr (Or.inr rfl))⟩
def Yax:Pass86.Tag:=⟨rootT23,vT23,by decide,by decide,packT23⟩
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
def vT24:Shape:= ⟨748578217221759283200,4019919728569267507200,69826321745662924800⟩
def rootT24:Shape:= ⟨139,59,18⟩
def tT24al:Shape:= ⟨12177185803092841412,127423096470207319342,186179122053713433600⟩
theorem fT24al:Front rootT24 vT24 tT24al 90 2 29:=
front93 [15] (by decide +kernel)
theorem gT24al:Back rootT24 tT24al 110 2 53:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,44,47,50] (by decide +kernel)
def tT24ah:Shape:= ⟨6446967820480750934,149914469488482662400,232977329059612492800⟩
theorem fT24ah:Front rootT24 vT24 tT24ah 90 30 57:=
front93 [36,43,50] (by decide +kernel)
theorem gT24ah:Back rootT24 tT24ah 138 2 29:=
back93 [5,8,10,12,14,15,17,19,22,26] (by decide +kernel)
def tT24bl:Shape:= ⟨12893472024686557867,78665341832096494934,111802695877152486400⟩
theorem fT24bl:Front rootT24 vT24 tT24bl 138 2 29:=
front93 [8,15] (by decide +kernel)
theorem gT24bl:Back rootT24 tT24bl 48 2 57:=
back93 [5,8,12,15,22,29,36,43,50,52,53,54] (by decide +kernel)
def tT24bh:Shape:= ⟨6446967820480750934,56996886766426248534,82772245035333154134⟩
theorem fT24bh:Front rootT24 vT24 tT24bh 138 30 57:=
front93 [43,50,52,54] (by decide +kernel)
theorem gT24bh:Back rootT24 tT24bh 48 2 29:=
back93 [5,8,10,12,14,15,17,19,20,21,22,23,24,26] (by decide +kernel)
theorem checkT24 (ha:Ray a):PairCheck rootT24 vT24 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT24 139 59 z ≤ dot vT24 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 139 at hb
  change x.j + y.j ≤ 59 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT24a :x.j ≤ 29
    · exact pair fT24al gT24al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT24ah gT24ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT24b :x.j ≤ 29
    · exact pair fT24bl gT24bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT24bh gT24bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT24:Packing rootT24 vT24:=
  ⟨checkT24 (Or.inl rfl),checkT24 (Or.inr (Or.inl rfl)),checkT24 (Or.inr (Or.inr rfl))⟩
def Yay:Pass86.Tag:=⟨rootT24,vT24,by decide,by decide,packT24⟩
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
def vT25:Shape:= ⟨695901692145312460800,4111284472765901107200,99392004212504371200⟩
def rootT25:Shape:= ⟨149,57,17⟩
def tT25al:Shape:= ⟨12177185803092841412,130280529003832085083,191193215661488332800⟩
theorem fT25al:Front rootT25 vT25 tT25al 90 2 28:=
front93 [8,15] (by decide +kernel)
theorem gT25al:Back rootT25 tT25al 113 2 52:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,43,44,45,46,47,48,49,50,51] (by decide +kernel)
def tT25ah:Shape:= ⟨6446967820480750934,160700125506772838400,249690974418862156800⟩
theorem fT25ah:Front rootT25 vT25 tT25ah 90 29 55:=
front93 [35,42,49] (by decide +kernel)
theorem gT25ah:Back rootT25 tT25ah 148 2 28:=
back93 [5,8,10,12,14,15,17,19,22,25,26,27] (by decide +kernel)
def tT25b:Shape:= ⟨12177185803092841412,77894265887378046495,111025471887439709365⟩
theorem fT25b:Front rootT25 vT25 tT25b 148 2 55:=
front93 [8,15,28,35,42,46,49,50,51,52] (by decide +kernel)
theorem gT25b:Back rootT25 tT25b 58 2 55:=
back93 [5,8,10,12,15,19,22,25,28,32,35,37,39,41,42,44,46,47,48,49,50,51,52,54] (by decide +kernel)
theorem checkT25 (ha:Ray a):PairCheck rootT25 vT25 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT25 149 57 z ≤ dot vT25 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 149 at hb
  change x.j + y.j ≤ 57 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT25a :x.j ≤ 28
    · exact pair fT25al gT25al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT25ah gT25ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fT25b gT25b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT25:Packing rootT25 vT25:=
  ⟨checkT25 (Or.inl rfl),checkT25 (Or.inr (Or.inl rfl)),checkT25 (Or.inr (Or.inr rfl))⟩
def Yaz:Pass86.Tag:=⟨rootT25,vT25,by decide,by decide,packT25⟩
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
def vT26:Shape:= ⟨695901692145312460800,4034418569998177536000,97910015631409152000⟩
def rootT26:Shape:= ⟨146,57,17⟩
def tT26al:Shape:= ⟨12177185803092841412,129328051492623829836,189521851125563366400⟩
theorem fT26al:Front rootT26 vT26 tT26al 90 2 28:=
front93 [8,15] (by decide +kernel)
theorem gT26al:Back rootT26 tT26al 112 2 52:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,43,44,45,46,47,48,49,50,51] (by decide +kernel)
def tT26ah:Shape:= ⟨6446967820480750934,157464428701285785600,244676880811087257600⟩
theorem fT26ah:Front rootT26 vT26 tT26ah 90 29 55:=
front93 [35,42,49] (by decide +kernel)
theorem gT26ah:Back rootT26 tT26ah 145 2 28:=
back93 [5,8,10,12,14,15,17,19,22,25,26,27] (by decide +kernel)
def tT26b:Shape:= ⟨12177185803092841412,75036833353753280753,106727699664542271248⟩
theorem fT26b:Front rootT26 vT26 tT26b 145 2 55:=
front93 [8,15,28,35,42,46,49,50,51,52] (by decide +kernel)
theorem gT26b:Back rootT26 tT26b 55 2 55:=
back93 [5,8,10,12,15,19,22,25,28,32,35,37,39,42,44,46,47,48,49,50,51,52,54] (by decide +kernel)
theorem checkT26 (ha:Ray a):PairCheck rootT26 vT26 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT26 146 57 z ≤ dot vT26 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 146 at hb
  change x.j + y.j ≤ 57 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT26a :x.j ≤ 28
    · exact pair fT26al gT26al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT26ah gT26ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fT26b gT26b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT26:Packing rootT26 vT26:=
  ⟨checkT26 (Or.inl rfl),checkT26 (Or.inr (Or.inl rfl)),checkT26 (Or.inr (Or.inr rfl))⟩
def Yba:Pass86.Tag:=⟨rootT26,vT26,by decide,by decide,packT26⟩
end
end Koala6979.Solve12.Packs
