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
def vT36:Shape:= ⟨695901692145312460800,4162528407944383488000,100379996599901184000⟩
def rootT36:Shape:= ⟨151,57,17⟩
def tT36al:Shape:= ⟨12177185803092841412,131233006515040340330,192864580197413299200⟩
theorem fT36al:Front rootT36 vT36 tT36al 90 2 28:=
front93 [8,15] (by decide +kernel)
theorem gT36al:Back rootT36 tT36al 114 2 52:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,43,44,45,46,47,48,49,50,51] (by decide +kernel)
def tT36ah:Shape:= ⟨6446967820480750934,162857256710430873600,253033703490712089600⟩
theorem fT36ah:Front rootT36 vT36 tT36ah 90 29 55:=
front93 [35,42,49] (by decide +kernel)
theorem gT36ah:Back rootT36 tT36ah 150 2 28:=
back93 [5,8,10,12,14,15,17,19,22,25,26,27] (by decide +kernel)
def tT36b:Shape:= ⟨12177185803092841412,79799220909794556989,113890653369371334777⟩
theorem fT36b:Front rootT36 vT36 tT36b 150 2 55:=
front93 [8,15,28,35,42,46,49,50,51,52] (by decide +kernel)
theorem gT36b:Back rootT36 tT36b 60 2 55:=
back93 [5,8,10,12,15,19,22,25,28,32,35,37,39,41,42,44,46,47,48,49,50,51,52,54] (by decide +kernel)
theorem checkT36 (ha:Ray a):PairCheck rootT36 vT36 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT36 151 57 z ≤ dot vT36 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 151 at hb
  change x.j + y.j ≤ 57 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT36a :x.j ≤ 28
    · exact pair fT36al gT36al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT36ah gT36ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fT36b gT36b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT36:Packing rootT36 vT36:=
  ⟨checkT36 (Or.inl rfl),checkT36 (Or.inr (Or.inl rfl)),checkT36 (Or.inr (Or.inr rfl))⟩
def Ybk:Pass86.Tag:=⟨rootT36,vT36,by decide,by decide,packT36⟩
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
def vT37:Shape:= ⟨670502023064976384000,3885795522911406643200,71802306027699148800⟩
def rootT37:Shape:= ⟨143,56,17⟩
def tT37al:Shape:= ⟨12177185803092841412,127423096470207319342,186179122053713433600⟩
theorem fT37al:Front rootT37 vT37 tT37al 90 2 28:=
front93 [8,15] (by decide +kernel)
theorem gT37al:Back rootT37 tT37al 110 2 52:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,43,46,47,48,49,50,51] (by decide +kernel)
def tT37ah:Shape:= ⟨6446967820480750934,154228731895798732800,239662787203312358400⟩
theorem fT37ah:Front rootT37 vT37 tT37ah 90 29 54:=
front93 [41,48] (by decide +kernel)
theorem gT37ah:Back rootT37 tT37ah 142 2 27:=
back93 [5,8,11,14,16,18,20,21,23,24,26] (by decide +kernel)
def tT37bl:Shape:= ⟨12177185803092841412,74395606915167292236,105763277025504623436⟩
theorem fT37bl:Front rootT37 vT37 tT37bl 142 2 28:=
front93 [8,15] (by decide +kernel)
theorem gT37bl:Back rootT37 tT37bl 52 2 54:=
back93 [5,8,10,12,15,19,22,28,35,41,43,45,48,50,51] (by decide +kernel)
def tT37bh:Shape:= ⟨6446967820480750934,60797613702733141334,89239978970065382400⟩
theorem fT37bh:Front rootT37 vT37 tT37bh 142 29 54:=
front93 [41,48,50,51] (by decide +kernel)
theorem gT37bh:Back rootT37 tT37bh 52 2 27:=
back93 [5,8,11,14,16,18,20,21,23,24,26] (by decide +kernel)
theorem checkT37 (ha:Ray a):PairCheck rootT37 vT37 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT37 143 56 z ≤ dot vT37 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 143 at hb
  change x.j + y.j ≤ 56 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT37a :x.j ≤ 28
    · exact pair fT37al gT37al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT37ah gT37ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT37b :x.j ≤ 28
    · exact pair fT37bl gT37bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT37bh gT37bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT37:Packing rootT37 vT37:=
  ⟨checkT37 (Or.inl rfl),checkT37 (Or.inr (Or.inl rfl)),checkT37 (Or.inr (Or.inr rfl))⟩
def Ybl:Pass86.Tag:=⟨rootT37,vT37,by decide,by decide,packT37⟩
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
def vT38:Shape:= ⟨670502023064976384000,4062037116911423385600,74568684022549862400⟩
def rootT38:Shape:= ⟨150,56,17⟩
def tT38al:Shape:= ⟨12177185803092841412,131233006515040340330,192864580197413299200⟩
theorem fT38al:Front rootT38 vT38 tT38al 90 2 28:=
front93 [8,15] (by decide +kernel)
theorem gT38al:Back rootT38 tT38al 114 2 52:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,43,44,45,46,47,48,49,50,51] (by decide +kernel)
def tT38ah:Shape:= ⟨6446967820480750934,161778691108601856000,251362338954787123200⟩
theorem fT38ah:Front rootT38 vT38 tT38ah 90 29 54:=
front93 [41,48] (by decide +kernel)
theorem gT38ah:Back rootT38 tT38ah 149 2 27:=
back93 [5,8,11,14,16,18,20,21,23,24,26] (by decide +kernel)
def tT38bl:Shape:= ⟨12177185803092841412,78846743398586301742,112458062628405522071⟩
theorem fT38bl:Front rootT38 vT38 tT38bl 149 2 28:=
front93 [8,15] (by decide +kernel)
theorem gT38bl:Back rootT38 tT38bl 59 2 54:=
back93 [5,8,10,12,15,19,22,25,28,32,35,38,41,43,45,47,48,50,51] (by decide +kernel)
def tT38bh:Shape:= ⟨6446967820480750934,67448885841270203734,100939530721540147200⟩
theorem fT38bh:Front rootT38 vT38 tT38bh 149 29 54:=
front93 [41,48,50,51] (by decide +kernel)
theorem gT38bh:Back rootT38 tT38bh 59 2 27:=
back93 [5,8,11,14,16,18,20,21,23,24,26] (by decide +kernel)
theorem checkT38 (ha:Ray a):PairCheck rootT38 vT38 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT38 150 56 z ≤ dot vT38 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 150 at hb
  change x.j + y.j ≤ 56 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT38a :x.j ≤ 28
    · exact pair fT38al gT38al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT38ah gT38ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT38b :x.j ≤ 28
    · exact pair fT38bl gT38bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT38bh gT38bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT38:Packing rootT38 vT38:=
  ⟨checkT38 (Or.inl rfl),checkT38 (Or.inr (Or.inl rfl)),checkT38 (Or.inr (Or.inr rfl))⟩
def Ybm:Pass86.Tag:=⟨rootT38,vT38,by decide,by decide,packT38⟩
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
def vT39:Shape:= ⟨722190554768511590400,3974723145543727411200,48707976704126976000⟩
def rootT39:Shape:= ⟨140,58,18⟩
def tT39al:Shape:= ⟨12177185803092841412,127423096470207319342,186179122053713433600⟩
theorem fT39al:Front rootT39 vT39 tT39al 90 2 29:=
front93 [8,15] (by decide +kernel)
theorem gT39al:Back rootT39 tT39al 110 2 53:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,44,47,50] (by decide +kernel)
def tT39ah:Shape:= ⟨6446967820480750934,150993035090311680000,234648693595537459200⟩
theorem fT39ah:Front rootT39 vT39 tT39ah 90 30 56:=
front93 [36,43,50,53] (by decide +kernel)
theorem gT39ah:Back rootT39 tT39ah 139 2 28:=
back93 [5,8,10,12,14,15,17,19,22,25,26,27] (by decide +kernel)
def tT39blll:Shape:= ⟨11460900703220025600,70125259891088832000,99723819503891059200⟩
theorem fT39blll:Front rootT39 vT39 tT39blll 139 2 8:=
front93 [] (by decide +kernel)
theorem gT39blll:Back rootT39 tT39blll 49 2 48:=
back93 [4,7,10,13,16,19,25,31,34,37,40,43,46,47] (by decide +kernel)
def tT39bllh:Shape:= ⟨11460900703220025600,70125259891088832000,99723819503891059200⟩
theorem fT39bllh:Front rootT39 vT39 tT39bllh 139 9 15:=
front93 [] (by decide +kernel)
theorem gT39bllh:Back rootT39 tT39bllh 49 2 49:=
back93 [4,7,10,13,16,19,25,31,34,37,40,43,46,47,48] (by decide +kernel)
def tT39blh:Shape:= ⟨10028334830112153600,65080172147066287543,92908956871327224686⟩
theorem fT39blh:Front rootT39 vT39 tT39blh 139 16 29:=
front93 [] (by decide +kernel)
theorem gT39blh:Back rootT39 tT39blh 49 2 42:=
back93 [4,7,10,12,17,20,22,25,27,32,35,37,38,39,40,41] (by decide +kernel)
def tT39bhl:Shape:= ⟨6446967820480750934,57947068500502971734,84225885362290483200⟩
theorem fT39bhl:Front rootT39 vT39 tT39bhl 139 30 43:=
front93 [] (by decide +kernel)
theorem gT39bhl:Back rootT39 tT39bhl 49 2 28:=
back93 [5,8,10,12,14,15,17,19,20,21,22,23,24,25,26,27] (by decide +kernel)
def tT39bhh:Shape:= ⟨2865873228782361600,53922130925700096000,84225885362290483200⟩
theorem fT39bhh:Front rootT39 vT39 tT39bhh 139 44 56:=
front93 [50,53] (by decide +kernel)
theorem gT39bhh:Back rootT39 tT39bhh 49 2 14:=
back93 [5,8,11] (by decide +kernel)
theorem checkT39 (ha:Ray a):PairCheck rootT39 vT39 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT39 140 58 z ≤ dot vT39 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 140 at hb
  change x.j + y.j ≤ 58 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT39a :x.j ≤ 29
    · exact pair fT39al gT39al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT39ah gT39ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT39b :x.j ≤ 29
    · by_cases hT39bl :x.j ≤ 15
      · by_cases hT39bll :x.j ≤ 8
        · exact pair fT39blll gT39blll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · exact pair fT39bllh gT39bllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT39blh gT39blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT39bh :x.j ≤ 43
      · exact pair fT39bhl gT39bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT39bhh gT39bhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT39:Packing rootT39 vT39:=
  ⟨checkT39 (Or.inl rfl),checkT39 (Or.inr (Or.inl rfl)),checkT39 (Or.inr (Or.inr rfl))⟩
def Ybn:Pass86.Tag:=⟨rootT39,vT39,by decide,by decide,packT39⟩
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
def vT40:Shape:= ⟨748578217221759283200,4046529689531420313600,70221518602070169600⟩
def rootT40:Shape:= ⟨140,59,18⟩
def tT40al:Shape:= ⟨12177185803092841412,127423096470207319342,186179122053713433600⟩
theorem fT40al:Front rootT40 vT40 tT40al 90 2 29:=
front93 [15] (by decide +kernel)
theorem gT40al:Back rootT40 tT40al 110 2 53:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,44,47,50] (by decide +kernel)
def tT40ah:Shape:= ⟨6446967820480750934,150993035090311680000,234648693595537459200⟩
theorem fT40ah:Front rootT40 vT40 tT40ah 90 30 57:=
front93 [36,43,50] (by decide +kernel)
theorem gT40ah:Back rootT40 tT40ah 139 2 29:=
back93 [5,8,10,12,14,15,17,19,22,26] (by decide +kernel)
def tT40bl:Shape:= ⟨12893472024686557867,78665341832096494934,111802695877152486400⟩
theorem fT40bl:Front rootT40 vT40 tT40bl 139 2 29:=
front93 [8,15] (by decide +kernel)
theorem gT40bl:Back rootT40 tT40bl 49 2 57:=
back93 [5,8,12,15,22,29,36,43,50,52,53,54] (by decide +kernel)
def tT40bh:Shape:= ⟨6446967820480750934,57947068500502971734,84225885362290483200⟩
theorem fT40bh:Front rootT40 vT40 tT40bh 139 30 57:=
front93 [43,50,52,54] (by decide +kernel)
theorem gT40bh:Back rootT40 tT40bh 49 2 29:=
back93 [5,8,10,12,14,15,17,19,20,21,22,23,24,26] (by decide +kernel)
theorem checkT40 (ha:Ray a):PairCheck rootT40 vT40 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT40 140 59 z ≤ dot vT40 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 140 at hb
  change x.j + y.j ≤ 59 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT40a :x.j ≤ 29
    · exact pair fT40al gT40al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT40ah gT40ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT40b :x.j ≤ 29
    · exact pair fT40bl gT40bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT40bh gT40bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT40:Packing rootT40 vT40:=
  ⟨checkT40 (Or.inl rfl),checkT40 (Or.inr (Or.inl rfl)),checkT40 (Or.inr (Or.inr rfl))⟩
def Ybo:Pass86.Tag:=⟨rootT40,vT40,by decide,by decide,packT40⟩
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
def vT41:Shape:= ⟨803131929706738176000,3853549808575627161600,44558411436501811200⟩
def rootT41:Shape:= ⟨127,61,19⟩
def tT41al:Shape:= ⟨12893472024686557867,124079504009897181867,180098362228758391467⟩
theorem fT41al:Front rootT41 vT41 tT41al 90 2 30:=
front93 [9,16] (by decide +kernel)
theorem gT41al:Back rootT41 tT41al 105 2 54:=
back93 [5,8,10,12,14,15,19,22,25,28,32,35,38,41,43,45,47,48,50,51,53] (by decide +kernel)
def tT41ahl:Shape:= ⟨7163232505033175040,136971682266534451200,212920954628512896000⟩
theorem fT41ahl:Front rootT41 vT41 tT41ahl 90 31 45:=
front93 [38] (by decide +kernel)
theorem gT41ahl:Back rootT41 tT41ahl 126 2 30:=
back93 [5,7,9,11,13,16,20,23,25,27,29] (by decide +kernel)
def tT41ahh:Shape:= ⟨3582031125505044480,136971682266534451200,212920954628512896000⟩
theorem fT41ahh:Front rootT41 vT41 tT41ahh 90 46 59:=
front93 [52,56] (by decide +kernel)
theorem gT41ahh:Back rootT41 tT41ahh 126 2 15:=
back93 [5,8,10,12,14] (by decide +kernel)
def tT41bll:Shape:= ⟨12177185803092841412,74395606915167292236,105763277025504623436⟩
theorem fT41bll:Front rootT41 vT41 tT41bll 126 2 16:=
front93 [] (by decide +kernel)
theorem gT41bll:Back rootT41 tT41bll 36 2 52:=
back93 [5,8,14,21,27,34,40,46,49,50,51] (by decide +kernel)
def tT41blh:Shape:= ⟨10028334830112153600,61582204858213346743,87644755305081940115⟩
theorem fT41blh:Front rootT41 vT41 tT41blh 126 17 30:=
front93 [] (by decide +kernel)
theorem gT41blh:Back rootT41 tT41blh 36 2 44:=
back93 [4,7,12,18,23,29,34,37,39,41,42] (by decide +kernel)
def tT41bhl:Shape:= ⟨7163232505033175040,47025769982900858880,67321771759384642560⟩
theorem fT41bhl:Front rootT41 vT41 tT41bhl 126 31 45:=
front93 [] (by decide +kernel)
theorem gT41bhl:Back rootT41 tT41bhl 36 2 30:=
back93 [5,7,9,11,13,16,20,23,25,26,27,29] (by decide +kernel)
def tT41bhh:Shape:= ⟨3582031125505044480,39900778101922867200,62498146395265920000⟩
theorem fT41bhh:Front rootT41 vT41 tT41bhh 126 46 59:=
front93 [52,56] (by decide +kernel)
theorem gT41bhh:Back rootT41 tT41bhh 36 2 15:=
back93 [5,8,10,11,12,14] (by decide +kernel)
theorem checkT41 (ha:Ray a):PairCheck rootT41 vT41 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT41 127 61 z ≤ dot vT41 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 127 at hb
  change x.j + y.j ≤ 61 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT41a :x.j ≤ 30
    · exact pair fT41al gT41al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT41ah :x.j ≤ 45
      · exact pair fT41ahl gT41ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT41ahh gT41ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT41b :x.j ≤ 30
    · by_cases hT41bl :x.j ≤ 16
      · exact pair fT41bll gT41bll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT41blh gT41blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT41bh :x.j ≤ 45
      · exact pair fT41bhl gT41bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT41bhh gT41bhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT41:Packing rootT41 vT41:=
  ⟨checkT41 (Or.inl rfl),checkT41 (Or.inr (Or.inl rfl)),checkT41 (Or.inr (Or.inr rfl))⟩
def Ybp:Pass86.Tag:=⟨rootT41,vT41,by decide,by decide,packT41⟩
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
def vT42:Shape:= ⟨645546951002450534400,4011233671494609868800,52264746933519974400⟩
def rootT42:Shape:= ⟨151,55,17⟩
def tT42all:Shape:= ⟨9312054722513675816,105535891905689277047,157765924942989004800⟩
theorem fT42all:Front rootT42 vT42 tT42all 90 2 14:=
front93 [] (by decide +kernel)
theorem gT42all:Back rootT42 tT42all 93 2 39:=
back93 [4,5,6,8,9,11,14,16,20,23,25,28,30,32,33,35,37,38] (by decide +kernel)
def tT42alh:Shape:= ⟨9312054722513675816,124569548288174544739,191193215661488332800⟩
theorem fT42alh:Front rootT42 vT42 tT42alh 90 15 27:=
front93 [] (by decide +kernel)
theorem gT42alh:Back rootT42 tT42alh 113 2 40:=
back93 [4,5,6,8,9,11,14,16,19,21,23,24,26,29,31,32,33,34,35,36,38] (by decide +kernel)
def tT42ahl:Shape:= ⟨6446967820480750934,143443075877508556800,222949141844062694400⟩
theorem fT42ahl:Front rootT42 vT42 tT42ahl 90 28 40:=
front93 [] (by decide +kernel)
theorem gT42ahl:Back rootT42 tT42ahl 132 2 27:=
back93 [5,8,11,14,16,18,20,21,23,24,26] (by decide +kernel)
def tT42ahh:Shape:= ⟨2865873228782361600,162857256710430873600,253033703490712089600⟩
theorem fT42ahh:Front rootT42 vT42 tT42ahh 90 41 53:=
front93 [47] (by decide +kernel)
theorem gT42ahh:Back rootT42 tT42ahh 150 2 14:=
back93 [5,8,11] (by decide +kernel)
def tT42bllll:Shape:= ⟨11460900703220025600,78385297569213696000,112149553468863590400⟩
theorem fT42bllll:Front rootT42 vT42 tT42bllll 150 2 5:=
front93 [] (by decide +kernel)
theorem gT42bllll:Back rootT42 tT42bllll 60 2 49:=
back93 [4,7,10,13,16,19,22,25,28,31,34,37,40,43,44,45,46,47,48] (by decide +kernel)
def tT42blllh:Shape:= ⟨11460900703220025600,78385297569213696000,112149553468863590400⟩
theorem fT42blllh:Front rootT42 vT42 tT42blllh 150 6 8:=
front93 [] (by decide +kernel)
theorem gT42blllh:Back rootT42 tT42blllh 60 2 49:=
back93 [4,7,10,13,16,19,22,25,28,31,34,37,40,43,44,45,46,47,48] (by decide +kernel)
def tT42bllh:Shape:= ⟨10744616949412290560,76969472086994247680,110408485357589043200⟩
theorem fT42bllh:Front rootT42 vT42 tT42bllh 150 9 14:=
front93 [] (by decide +kernel)
theorem gT42bllh:Back rootT42 tT42bllh 60 2 46:=
back93 [4,7,10,13,16,19,22,24,27,30,35,38,41,44] (by decide +kernel)
def tT42blh:Shape:= ⟨9312054722513675816,74130358874588585354,106926473846647106954⟩
theorem fT42blh:Front rootT42 vT42 tT42blh 150 15 27:=
front93 [] (by decide +kernel)
theorem gT42blh:Back rootT42 tT42blh 60 2 40:=
back93 [4,6,8,9,11,14,16,19,21,23,24,26,29,31,34,35,36,38] (by decide +kernel)
def tT42bhl:Shape:= ⟨6446967820480750934,68399067575346926934,102610895257465113600⟩
theorem fT42bhl:Front rootT42 vT42 tT42bhl 150 28 40:=
front93 [] (by decide +kernel)
theorem gT42bhl:Back rootT42 tT42bhl 60 2 27:=
back93 [5,8,11,14,16,18,20,21,23,24,26] (by decide +kernel)
def tT42bhhl:Shape:= ⟨2865873228782361600,65786352545819289600,102610895257465113600⟩
theorem fT42bhhl:Front rootT42 vT42 tT42bhhl 150 41 47:=
front93 [] (by decide +kernel)
theorem gT42bhhl:Back rootT42 tT42bhhl 60 2 14:=
back93 [5,8,11] (by decide +kernel)
def tT42bhhhl:Shape:= ⟨1433969331251712000,65786352545819289600,102610895257465113600⟩
theorem fT42bhhhl:Front rootT42 vT42 tT42bhhhl 150 48 50:=
front93 [] (by decide +kernel)
theorem gT42bhhhl:Back rootT42 tT42bhhhl 60 2 7:=
back93 [4,5,6] (by decide +kernel)
def tT42bhhhhlla:Shape:= ⟨979771007352268800,65786352545819289600,102610895257465113600⟩
theorem fT42bhhhhlla:Front rootT42 vT42 tT42bhhhhlla 120 51 51:=
front93 [] (by decide +kernel)
theorem gT42bhhhhlla:Back rootT42 tT42bhhhhlla 60 2 4:=
back93 [] (by decide +kernel)
def tT42bhhhhllb:Shape:= ⟨979771007352268800,33429384490948761600,52469959179716121600⟩
theorem fT42bhhhhllb:Front rootT42 vT42 tT42bhhhhllb 150 51 51:=
front93 [] (by decide +kernel)
theorem gT42bhhhhllb:Back rootT42 tT42bhhhhllb 30 2 4:=
back93 [] (by decide +kernel)
def tT42bhhhhlh:Shape:= ⟨979771007352268800,65786352545819289600,102610895257465113600⟩
theorem fT42bhhhhlh:Front rootT42 vT42 tT42bhhhhlh 150 52 52:=
front93 [] (by decide +kernel)
theorem gT42bhhhhlh:Back rootT42 tT42bhhhhlh 60 2 3:=
back93 [] (by decide +kernel)
def tT42bhhhhh:Shape:= ⟨979771007352268800,65786352545819289600,102610895257465113600⟩
theorem fT42bhhhhh:Front rootT42 vT42 tT42bhhhhh 150 53 53:=
front93 [] (by decide +kernel)
theorem gT42bhhhhh:Back rootT42 tT42bhhhhh 60 2 2:=
back93 [] (by decide +kernel)
theorem checkT42 (ha:Ray a):PairCheck rootT42 vT42 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT42 151 55 z ≤ dot vT42 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 151 at hb
  change x.j + y.j ≤ 55 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT42a :x.j ≤ 27
    · by_cases hT42al :x.j ≤ 14
      · exact pair fT42all gT42all hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT42alh gT42alh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT42ah :x.j ≤ 40
      · exact pair fT42ahl gT42ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT42ahh gT42ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT42b :x.j ≤ 27
    · by_cases hT42bl :x.j ≤ 14
      · by_cases hT42bll :x.j ≤ 8
        · by_cases hT42blll :x.j ≤ 5
          · exact pair fT42bllll gT42bllll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
          · exact pair fT42blllh gT42blllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · exact pair fT42bllh gT42bllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT42blh gT42blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT42bh :x.j ≤ 40
      · exact pair fT42bhl gT42bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · by_cases hT42bhh :x.j ≤ 47
        · exact pair fT42bhhl gT42bhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · by_cases hT42bhhh :x.j ≤ 50
          · exact pair fT42bhhhl gT42bhhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
          · by_cases hT42bhhhh :x.j ≤ 52
            · by_cases hT42bhhhhl :x.j ≤ 51
              · by_cases hT42bhhhhll :x.b ≤ 120
                · exact pair fT42bhhhhlla gT42bhhhhlla hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
                · exact pair fT42bhhhhllb gT42bhhhhllb hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
              · exact pair fT42bhhhhlh gT42bhhhhlh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
            · exact pair fT42bhhhhh gT42bhhhhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT42:Packing rootT42 vT42:=
  ⟨checkT42 (Or.inl rfl),checkT42 (Or.inr (Or.inl rfl)),checkT42 (Or.inr (Or.inr rfl))⟩
def Ybq:Pass86.Tag:=⟨rootT42,vT42,by decide,by decide,packT42⟩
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
def vT43:Shape:= ⟨695901692145312460800,4136906440355142297600,99886000406202777600⟩
def rootT43:Shape:= ⟨150,57,17⟩
def tT43al:Shape:= ⟨12177185803092841412,131233006515040340330,192864580197413299200⟩
theorem fT43al:Front rootT43 vT43 tT43al 90 2 28:=
front93 [8,15] (by decide +kernel)
theorem gT43al:Back rootT43 tT43al 114 2 52:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,43,44,45,46,47,48,49,50,51] (by decide +kernel)
def tT43ah:Shape:= ⟨6446967820480750934,161778691108601856000,251362338954787123200⟩
theorem fT43ah:Front rootT43 vT43 tT43ah 90 29 55:=
front93 [35,42,49] (by decide +kernel)
theorem gT43ah:Back rootT43 tT43ah 149 2 28:=
back93 [5,8,10,12,14,15,17,19,22,25,26,27] (by decide +kernel)
def tT43b:Shape:= ⟨12177185803092841412,78846743398586301742,112458062628405522071⟩
theorem fT43b:Front rootT43 vT43 tT43b 149 2 55:=
front93 [8,15,28,35,42,46,49,50,51,52] (by decide +kernel)
theorem gT43b:Back rootT43 tT43b 59 2 55:=
back93 [5,8,10,12,15,19,22,25,28,32,35,37,39,41,42,44,46,47,48,49,50,51,52,54] (by decide +kernel)
theorem checkT43 (ha:Ray a):PairCheck rootT43 vT43 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT43 150 57 z ≤ dot vT43 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 150 at hb
  change x.j + y.j ≤ 57 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT43a :x.j ≤ 28
    · exact pair fT43al gT43al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT43ah gT43ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fT43b gT43b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT43:Packing rootT43 vT43:=
  ⟨checkT43 (Or.inl rfl),checkT43 (Or.inr (Or.inl rfl)),checkT43 (Or.inr (Or.inr rfl))⟩
def Ybr:Pass86.Tag:=⟨rootT43,vT43,by decide,by decide,packT43⟩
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
def vT44:Shape:= ⟨803131929706738176000,3991539580250949273600,46040399032082227200⟩
def rootT44:Shape:= ⟨132,61,19⟩
def tT44al:Shape:= ⟨12893472024686557867,126937367001734109867,184396134393281834667⟩
theorem fT44al:Front rootT44 vT44 tT44al 90 2 30:=
front93 [9,16] (by decide +kernel)
theorem gT44al:Back rootT44 tT44al 108 2 54:=
back93 [5,8,10,12,14,15,19,22,25,28,32,35,38,41,43,45,47,48,50,51,53] (by decide +kernel)
def tT44ahl:Shape:= ⟨7163232505033175040,141285944673850521600,219606412772212761600⟩
theorem fT44ahl:Front rootT44 vT44 tT44ahl 90 31 45:=
front93 [38] (by decide +kernel)
theorem gT44ahl:Back rootT44 tT44ahl 130 2 30:=
back93 [5,7,9,11,13,16,20,23,25,27,29] (by decide +kernel)
def tT44ahh:Shape:= ⟨3582031125505044480,142364510275679539200,221277777308137728000⟩
theorem fT44ahh:Front rootT44 vT44 tT44ahh 90 46 59:=
front93 [52,56] (by decide +kernel)
theorem gT44ahh:Back rootT44 tT44ahh 131 2 15:=
back93 [5,8,10,12,14] (by decide +kernel)
def tT44bll:Shape:= ⟨12177185803092841412,74395606915167292236,105763277025504623436⟩
theorem fT44bll:Front rootT44 vT44 tT44bll 131 2 16:=
front93 [] (by decide +kernel)
theorem gT44bll:Back rootT44 tT44bll 41 2 53:=
back93 [5,8,14,21,27,34,40,47,50] (by decide +kernel)
def tT44blh:Shape:= ⟨10028334830112153600,61582204858213346743,87644755305081940115⟩
theorem fT44blh:Front rootT44 vT44 tT44blh 131 17 30:=
front93 [] (by decide +kernel)
theorem gT44blh:Back rootT44 tT44blh 41 2 44:=
back93 [4,7,10,12,15,18,23,29,34,37,39,41,42] (by decide +kernel)
def tT44bhl:Shape:= ⟨7163232505033175040,51779117916486727680,74484726690067599360⟩
theorem fT44bhl:Front rootT44 vT44 tT44bhl 131 31 45:=
front93 [] (by decide +kernel)
theorem gT44bhl:Back rootT44 tT44bhl 41 2 30:=
back93 [5,7,9,11,13,16,20,23,25,26,27,29] (by decide +kernel)
def tT44bhh:Shape:= ⟨3582031125505044480,45293606111067955200,70854969074890752000⟩
theorem fT44bhh:Front rootT44 vT44 tT44bhh 131 46 59:=
front93 [52,56] (by decide +kernel)
theorem gT44bhh:Back rootT44 tT44bhh 41 2 15:=
back93 [5,8,10,11,12,14] (by decide +kernel)
theorem checkT44 (ha:Ray a):PairCheck rootT44 vT44 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT44 132 61 z ≤ dot vT44 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 132 at hb
  change x.j + y.j ≤ 61 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT44a :x.j ≤ 30
    · exact pair fT44al gT44al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT44ah :x.j ≤ 45
      · exact pair fT44ahl gT44ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT44ahh gT44ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT44b :x.j ≤ 30
    · by_cases hT44bl :x.j ≤ 16
      · exact pair fT44bll gT44bll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT44blh gT44blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT44bh :x.j ≤ 45
      · exact pair fT44bhl gT44bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT44bhh gT44bhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT44:Packing rootT44 vT44:=
  ⟨checkT44 (Or.inl rfl),checkT44 (Or.inr (Or.inl rfl)),checkT44 (Or.inr (Or.inr rfl))⟩
def Ybs:Pass86.Tag:=⟨rootT44,vT44,by decide,by decide,packT44⟩
end
end Koala6979.Solve12.Packs
