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
def vT0:Shape:= ⟨748578217221759283200,4126359572417878732800,71407109171291904000⟩
def rootT0:Shape:= ⟨143,59,18⟩
def tT0al:Shape:= ⟨12177185803092841412,129328051492623829836,189521851125563366400⟩
theorem fT0al:Front rootT0 vT0 tT0al 90 2 29:=
front93 [15] (by decide +kernel)
theorem gT0al:Back rootT0 tT0al 112 2 53:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,44,47,50] (by decide +kernel)
def tT0ah:Shape:= ⟨6446967820480750934,154228731895798732800,239662787203312358400⟩
theorem fT0ah:Front rootT0 vT0 tT0ah 90 30 57:=
front93 [36,43,50] (by decide +kernel)
theorem gT0ah:Back rootT0 tT0ah 142 2 29:=
back93 [5,8,10,12,14,15,17,19,22,26] (by decide +kernel)
def tT0bl:Shape:= ⟨12893472024686557867,78665341832096494934,111802695877152486400⟩
theorem fT0bl:Front rootT0 vT0 tT0bl 142 2 29:=
front93 [8,15] (by decide +kernel)
theorem gT0bl:Back rootT0 tT0bl 52 2 57:=
back93 [5,8,12,15,22,29,33,36,43,50,52,53,54] (by decide +kernel)
def tT0bh:Shape:= ⟨6446967820480750934,60797613702733141334,89239978970065382400⟩
theorem fT0bh:Front rootT0 vT0 tT0bh 142 30 57:=
front93 [43,50,52,54] (by decide +kernel)
theorem gT0bh:Back rootT0 tT0bh 52 2 29:=
back93 [5,8,10,12,14,15,17,19,20,21,22,23,24,26] (by decide +kernel)
theorem checkT0 (ha:Ray a):PairCheck rootT0 vT0 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT0 143 59 z ≤ dot vT0 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 143 at hb
  change x.j + y.j ≤ 59 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT0a :x.j ≤ 29
    · exact pair fT0al gT0al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT0ah gT0ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT0b :x.j ≤ 29
    · exact pair fT0bl gT0bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT0bh gT0bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT0:Packing rootT0 vT0:=
  ⟨checkT0 (Or.inl rfl),checkT0 (Or.inr (Or.inl rfl)),checkT0 (Or.inr (Or.inr rfl))⟩
def Yaa:Pass86.Tag:=⟨rootT0,vT0,by decide,by decide,packT0⟩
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
def vT1:Shape:= ⟨748578217221759283200,4206189455304337152000,72592699740513638400⟩
def rootT1:Shape:= ⟨146,59,18⟩
def tT1al:Shape:= ⟨12177185803092841412,130280529003832085083,191193215661488332800⟩
theorem fT1al:Front rootT1 vT1 tT1al 90 2 29:=
front93 [15] (by decide +kernel)
theorem gT1al:Back rootT1 tT1al 113 2 53:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,44,47,50] (by decide +kernel)
def tT1ah:Shape:= ⟨6446967820480750934,157464428701285785600,244676880811087257600⟩
theorem fT1ah:Front rootT1 vT1 tT1ah 90 30 57:=
front93 [36,43,50] (by decide +kernel)
theorem gT1ah:Back rootT1 tT1ah 145 2 29:=
back93 [5,8,10,12,14,15,17,19,22,26] (by decide +kernel)
def tT1bl:Shape:= ⟨12893472024686557867,78665341832096494934,111802695877152486400⟩
theorem fT1bl:Front rootT1 vT1 tT1bl 145 2 29:=
front93 [8,15] (by decide +kernel)
theorem gT1bl:Back rootT1 tT1bl 55 2 57:=
back93 [5,8,10,12,15,19,22,29,33,36,40,43,47,50,52,53,54] (by decide +kernel)
def tT1bh:Shape:= ⟨6446967820480750934,63648158904963310934,94254072577840281600⟩
theorem fT1bh:Front rootT1 vT1 tT1bh 145 30 57:=
front93 [43,50,52,54] (by decide +kernel)
theorem gT1bh:Back rootT1 tT1bh 55 2 29:=
back93 [5,8,10,12,14,15,17,19,20,21,22,23,24,26] (by decide +kernel)
theorem checkT1 (ha:Ray a):PairCheck rootT1 vT1 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT1 146 59 z ≤ dot vT1 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 146 at hb
  change x.j + y.j ≤ 59 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT1a :x.j ≤ 29
    · exact pair fT1al gT1al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT1ah gT1ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT1b :x.j ≤ 29
    · exact pair fT1bl gT1bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT1bh gT1bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT1:Packing rootT1 vT1:=
  ⟨checkT1 (Or.inl rfl),checkT1 (Or.inr (Or.inl rfl)),checkT1 (Or.inr (Or.inr rfl))⟩
def Yab:Pass86.Tag:=⟨rootT1,vT1,by decide,by decide,packT1⟩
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
def vT2:Shape:= ⟨722190554768511590400,4184046057098468044800,51079156857055641600⟩
def rootT2:Shape:= ⟨148,58,18⟩
def tT2al:Shape:= ⟨12177185803092841412,131233006515040340330,192864580197413299200⟩
theorem fT2al:Front rootT2 vT2 tT2al 90 2 29:=
front93 [8,15] (by decide +kernel)
theorem gT2al:Back rootT2 tT2al 114 2 53:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,44,47,50] (by decide +kernel)
def tT2ah:Shape:= ⟨6446967820480750934,159621559904943820800,248019609882937190400⟩
theorem fT2ah:Front rootT2 vT2 tT2ah 90 30 56:=
front93 [43,50,53] (by decide +kernel)
theorem gT2ah:Back rootT2 tT2ah 147 2 28:=
back93 [5,8,10,12,14,15,17,19,22,25,26,27] (by decide +kernel)
def tT2blll:Shape:= ⟨12177185803092841412,76941788376169791248,109592881146473896659⟩
theorem fT2blll:Front rootT2 vT2 tT2blll 147 2 8:=
front93 [] (by decide +kernel)
theorem gT2blll:Back rootT2 tT2blll 57 2 51:=
back93 [5,8,11,14,20,26,30,33,36,39,42,44,45,47,48,50] (by decide +kernel)
def tT2bllh:Shape:= ⟨11460900703220025600,75528349301077612800,107851781180295408000⟩
theorem fT2bllh:Front rootT2 vT2 tT2bllh 147 9 15:=
front93 [] (by decide +kernel)
theorem gT2bllh:Back rootT2 tT2bllh 57 2 49:=
back93 [4,7,10,13,16,19,22,25,28,31,34,37,40,43,44,45,46,47,48] (by decide +kernel)
def tT2blh:Shape:= ⟨10028334830112153600,72695564666550089143,104369683399471959772⟩
theorem fT2blh:Front rootT2 vT2 tT2blh 147 16 29:=
front93 [] (by decide +kernel)
theorem gT2blh:Back rootT2 tT2blh 57 2 42:=
back93 [4,7,10,12,17,20,22,25,27,32,35,37,38,39,40,41] (by decide +kernel)
def tT2bhl:Shape:= ⟨6446967820480750934,65548522373116757334,97596801649690214400⟩
theorem fT2bhl:Front rootT2 vT2 tT2bhl 147 30 43:=
front93 [] (by decide +kernel)
theorem gT2bhl:Back rootT2 tT2bhl 57 2 28:=
back93 [5,8,10,12,14,15,17,19,20,21,22,23,24,25,26,27] (by decide +kernel)
def tT2bhhl:Shape:= ⟨2865873228782361600,62550655740332236800,97596801649690214400⟩
theorem fT2bhhl:Front rootT2 vT2 tT2bhhl 147 44 50:=
front93 [] (by decide +kernel)
theorem gT2bhhl:Back rootT2 tT2bhhl 57 2 14:=
back93 [5,8,11] (by decide +kernel)
def tT2bhhhl:Shape:= ⟨1433969331251712000,62550655740332236800,97596801649690214400⟩
theorem fT2bhhhl:Front rootT2 vT2 tT2bhhhl 147 51 53:=
front93 [] (by decide +kernel)
theorem gT2bhhhl:Back rootT2 tT2bhhhl 57 2 7:=
back93 [4,5,6] (by decide +kernel)
def tT2bhhhhlla:Shape:= ⟨979771007352268800,62550655740332236800,97596801649690214400⟩
theorem fT2bhhhhlla:Front rootT2 vT2 tT2bhhhhlla 119 54 54:=
front93 [] (by decide +kernel)
theorem gT2bhhhhlla:Back rootT2 tT2bhhhhlla 57 2 4:=
back93 [] (by decide +kernel)
def tT2bhhhhllb:Shape:= ⟨979771007352268800,31272253287290726400,49127230107866188800⟩
theorem fT2bhhhhllb:Front rootT2 vT2 tT2bhhhhllb 147 54 54:=
front93 [] (by decide +kernel)
theorem gT2bhhhhllb:Back rootT2 tT2bhhhhllb 28 2 4:=
back93 [] (by decide +kernel)
def tT2bhhhhlh:Shape:= ⟨979771007352268800,62550655740332236800,97596801649690214400⟩
theorem fT2bhhhhlh:Front rootT2 vT2 tT2bhhhhlh 147 55 55:=
front93 [] (by decide +kernel)
theorem gT2bhhhhlh:Back rootT2 tT2bhhhhlh 57 2 3:=
back93 [] (by decide +kernel)
def tT2bhhhhh:Shape:= ⟨979771007352268800,62550655740332236800,97596801649690214400⟩
theorem fT2bhhhhh:Front rootT2 vT2 tT2bhhhhh 147 56 56:=
front93 [] (by decide +kernel)
theorem gT2bhhhhh:Back rootT2 tT2bhhhhh 57 2 2:=
back93 [] (by decide +kernel)
theorem checkT2 (ha:Ray a):PairCheck rootT2 vT2 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT2 148 58 z ≤ dot vT2 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 148 at hb
  change x.j + y.j ≤ 58 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT2a :x.j ≤ 29
    · exact pair fT2al gT2al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT2ah gT2ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT2b :x.j ≤ 29
    · by_cases hT2bl :x.j ≤ 15
      · by_cases hT2bll :x.j ≤ 8
        · exact pair fT2blll gT2blll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · exact pair fT2bllh gT2bllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT2blh gT2blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT2bh :x.j ≤ 43
      · exact pair fT2bhl gT2bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · by_cases hT2bhh :x.j ≤ 50
        · exact pair fT2bhhl gT2bhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · by_cases hT2bhhh :x.j ≤ 53
          · exact pair fT2bhhhl gT2bhhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
          · by_cases hT2bhhhh :x.j ≤ 55
            · by_cases hT2bhhhhl :x.j ≤ 54
              · by_cases hT2bhhhhll :x.b ≤ 119
                · exact pair fT2bhhhhlla gT2bhhhhlla hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
                · exact pair fT2bhhhhllb gT2bhhhhllb hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
              · exact pair fT2bhhhhlh gT2bhhhhlh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
            · exact pair fT2bhhhhh gT2bhhhhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT2:Packing rootT2 vT2:=
  ⟨checkT2 (Or.inl rfl),checkT2 (Or.inr (Or.inl rfl)),checkT2 (Or.inr (Or.inr rfl))⟩
def Yac:Pass86.Tag:=⟨rootT2,vT2,by decide,by decide,packT2⟩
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
def vT3:Shape:= ⟨748578217221759283200,4179579494342184345600,72197502884106393600⟩
def rootT3:Shape:= ⟨145,59,18⟩
def tT3al:Shape:= ⟨12177185803092841412,130280529003832085083,191193215661488332800⟩
theorem fT3al:Front rootT3 vT3 tT3al 90 2 29:=
front93 [15] (by decide +kernel)
theorem gT3al:Back rootT3 tT3al 113 2 53:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,44,47,50] (by decide +kernel)
def tT3ah:Shape:= ⟨6446967820480750934,156385863099456768000,243005516275162291200⟩
theorem fT3ah:Front rootT3 vT3 tT3ah 90 30 57:=
front93 [36,43,50] (by decide +kernel)
theorem gT3ah:Back rootT3 tT3ah 144 2 29:=
back93 [5,8,10,12,14,15,17,19,22,26] (by decide +kernel)
def tT3bl:Shape:= ⟨12893472024686557867,78665341832096494934,111802695877152486400⟩
theorem fT3bl:Front rootT3 vT3 tT3bl 144 2 29:=
front93 [8,15] (by decide +kernel)
theorem gT3bl:Back rootT3 tT3bl 54 2 57:=
back93 [5,8,12,15,19,22,29,33,36,40,43,47,50,52,53,54] (by decide +kernel)
def tT3bh:Shape:= ⟨6446967820480750934,62697977170886587734,92582708041915315200⟩
theorem fT3bh:Front rootT3 vT3 tT3bh 144 30 57:=
front93 [43,50,52,54] (by decide +kernel)
theorem gT3bh:Back rootT3 tT3bh 54 2 29:=
back93 [5,8,10,12,14,15,17,19,20,21,22,23,24,26] (by decide +kernel)
theorem checkT3 (ha:Ray a):PairCheck rootT3 vT3 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT3 145 59 z ≤ dot vT3 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 145 at hb
  change x.j + y.j ≤ 59 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT3a :x.j ≤ 29
    · exact pair fT3al gT3al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT3ah gT3ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT3b :x.j ≤ 29
    · exact pair fT3bl gT3bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT3bh gT3bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT3:Packing rootT3 vT3:=
  ⟨checkT3 (Or.inl rfl),checkT3 (Or.inr (Or.inl rfl)),checkT3 (Or.inr (Or.inr rfl))⟩
def Yad:Pass86.Tag:=⟨rootT3,vT3,by decide,by decide,packT3⟩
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
def vT4:Shape:= ⟨748578217221759283200,4152969533380031539200,71802306027699148800⟩
def rootT4:Shape:= ⟨144,59,18⟩
def tT4al:Shape:= ⟨12177185803092841412,129328051492623829836,189521851125563366400⟩
theorem fT4al:Front rootT4 vT4 tT4al 90 2 29:=
front93 [15] (by decide +kernel)
theorem gT4al:Back rootT4 tT4al 112 2 53:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,44,47,50] (by decide +kernel)
def tT4ah:Shape:= ⟨6446967820480750934,155307297497627750400,241334151739237324800⟩
theorem fT4ah:Front rootT4 vT4 tT4ah 90 30 57:=
front93 [36,43,50] (by decide +kernel)
theorem gT4ah:Back rootT4 tT4ah 143 2 29:=
back93 [5,8,10,12,14,15,17,19,22,26] (by decide +kernel)
def tT4bl:Shape:= ⟨12893472024686557867,78665341832096494934,111802695877152486400⟩
theorem fT4bl:Front rootT4 vT4 tT4bl 143 2 29:=
front93 [8,15] (by decide +kernel)
theorem gT4bl:Back rootT4 tT4bl 53 2 57:=
back93 [5,8,12,15,19,22,29,33,36,40,43,50,52,53,54] (by decide +kernel)
def tT4bh:Shape:= ⟨6446967820480750934,61747795436809864534,90911343505990348800⟩
theorem fT4bh:Front rootT4 vT4 tT4bh 143 30 57:=
front93 [43,50,52,54] (by decide +kernel)
theorem gT4bh:Back rootT4 tT4bh 53 2 29:=
back93 [5,8,10,12,14,15,17,19,20,21,22,23,24,26] (by decide +kernel)
theorem checkT4 (ha:Ray a):PairCheck rootT4 vT4 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT4 144 59 z ≤ dot vT4 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 144 at hb
  change x.j + y.j ≤ 59 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT4a :x.j ≤ 29
    · exact pair fT4al gT4al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT4ah gT4ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT4b :x.j ≤ 29
    · exact pair fT4bl gT4bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT4bh gT4bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT4:Packing rootT4 vT4:=
  ⟨checkT4 (Or.inl rfl),checkT4 (Or.inr (Or.inl rfl)),checkT4 (Or.inr (Or.inr rfl))⟩
def Yae:Pass86.Tag:=⟨rootT4,vT4,by decide,by decide,packT4⟩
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
def vT5:Shape:= ⟨722190554768511590400,4131715329209782886400,50486361818823475200⟩
def rootT5:Shape:= ⟨146,58,18⟩
def tT5al:Shape:= ⟨12177185803092841412,130280529003832085083,191193215661488332800⟩
theorem fT5al:Front rootT5 vT5 tT5al 90 2 29:=
front93 [8,15] (by decide +kernel)
theorem gT5al:Back rootT5 tT5al 113 2 53:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,44,47,50] (by decide +kernel)
def tT5ah:Shape:= ⟨6446967820480750934,157464428701285785600,244676880811087257600⟩
theorem fT5ah:Front rootT5 vT5 tT5ah 90 30 56:=
front93 [36,43,50,53] (by decide +kernel)
theorem gT5ah:Back rootT5 tT5ah 145 2 28:=
back93 [5,8,10,12,14,15,17,19,22,25,26,27] (by decide +kernel)
def tT5blll:Shape:= ⟨11460900703220025600,73623717122320224000,104986599654583286400⟩
theorem fT5blll:Front rootT5 vT5 tT5blll 145 2 8:=
front93 [] (by decide +kernel)
theorem gT5blll:Back rootT5 tT5blll 55 2 50:=
back93 [5,8,11,14,17,20,26,29,32,35,38,41,44,47] (by decide +kernel)
def tT5bllh:Shape:= ⟨11460900703220025600,73623717122320224000,104986599654583286400⟩
theorem fT5bllh:Front rootT5 vT5 tT5bllh 145 9 15:=
front93 [] (by decide +kernel)
theorem gT5bllh:Back rootT5 tT5bllh 55 2 49:=
back93 [4,7,10,13,16,19,22,25,28,31,34,37,40,43,44,45,46,47,48] (by decide +kernel)
def tT5blh:Shape:= ⟨10028334830112153600,70791716536679138743,101504501767435776000⟩
theorem fT5blh:Front rootT5 vT5 tT5blh 145 16 29:=
front93 [] (by decide +kernel)
theorem gT5blh:Back rootT5 tT5blh 55 2 42:=
back93 [4,7,10,12,17,20,22,25,27,32,35,37,38,39,40,41] (by decide +kernel)
def tT5bhl:Shape:= ⟨6446967820480750934,63648158904963310934,94254072577840281600⟩
theorem fT5bhl:Front rootT5 vT5 tT5bhl 145 30 43:=
front93 [] (by decide +kernel)
theorem gT5bhl:Back rootT5 tT5bhl 55 2 28:=
back93 [5,8,10,12,14,15,17,19,20,21,22,23,24,25,26,27] (by decide +kernel)
def tT5bhhl:Shape:= ⟨2865873228782361600,60393524536674201600,94254072577840281600⟩
theorem fT5bhhl:Front rootT5 vT5 tT5bhhl 145 44 50:=
front93 [] (by decide +kernel)
theorem gT5bhhl:Back rootT5 tT5bhhl 55 2 14:=
back93 [5,8,11] (by decide +kernel)
def tT5bhhhl:Shape:= ⟨1433969331251712000,60393524536674201600,94254072577840281600⟩
theorem fT5bhhhl:Front rootT5 vT5 tT5bhhhl 145 51 53:=
front93 [] (by decide +kernel)
theorem gT5bhhhl:Back rootT5 tT5bhhhl 55 2 7:=
back93 [4,5,6] (by decide +kernel)
def tT5bhhhhlla:Shape:= ⟨979771007352268800,60393524536674201600,94254072577840281600⟩
theorem fT5bhhhhlla:Front rootT5 vT5 tT5bhhhhlla 118 54 54:=
front93 [] (by decide +kernel)
theorem gT5bhhhhlla:Back rootT5 tT5bhhhhlla 55 2 4:=
back93 [] (by decide +kernel)
def tT5bhhhhllb:Shape:= ⟨979771007352268800,30193687685461708800,47455865571941222400⟩
theorem fT5bhhhhllb:Front rootT5 vT5 tT5bhhhhllb 145 54 54:=
front93 [] (by decide +kernel)
theorem gT5bhhhhllb:Back rootT5 tT5bhhhhllb 27 2 4:=
back93 [] (by decide +kernel)
def tT5bhhhhlh:Shape:= ⟨979771007352268800,60393524536674201600,94254072577840281600⟩
theorem fT5bhhhhlh:Front rootT5 vT5 tT5bhhhhlh 145 55 55:=
front93 [] (by decide +kernel)
theorem gT5bhhhhlh:Back rootT5 tT5bhhhhlh 55 2 3:=
back93 [] (by decide +kernel)
def tT5bhhhhh:Shape:= ⟨979771007352268800,60393524536674201600,94254072577840281600⟩
theorem fT5bhhhhh:Front rootT5 vT5 tT5bhhhhh 145 56 56:=
front93 [] (by decide +kernel)
theorem gT5bhhhhh:Back rootT5 tT5bhhhhh 55 2 2:=
back93 [] (by decide +kernel)
theorem checkT5 (ha:Ray a):PairCheck rootT5 vT5 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT5 146 58 z ≤ dot vT5 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 146 at hb
  change x.j + y.j ≤ 58 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT5a :x.j ≤ 29
    · exact pair fT5al gT5al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT5ah gT5ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT5b :x.j ≤ 29
    · by_cases hT5bl :x.j ≤ 15
      · by_cases hT5bll :x.j ≤ 8
        · exact pair fT5blll gT5blll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · exact pair fT5bllh gT5bllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT5blh gT5blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT5bh :x.j ≤ 43
      · exact pair fT5bhl gT5bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · by_cases hT5bhh :x.j ≤ 50
        · exact pair fT5bhhl gT5bhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · by_cases hT5bhhh :x.j ≤ 53
          · exact pair fT5bhhhl gT5bhhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
          · by_cases hT5bhhhh :x.j ≤ 55
            · by_cases hT5bhhhhl :x.j ≤ 54
              · by_cases hT5bhhhhll :x.b ≤ 118
                · exact pair fT5bhhhhlla gT5bhhhhlla hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
                · exact pair fT5bhhhhllb gT5bhhhhllb hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
              · exact pair fT5bhhhhlh gT5bhhhhlh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
            · exact pair fT5bhhhhh gT5bhhhhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT5:Packing rootT5 vT5:=
  ⟨checkT5 (Or.inl rfl),checkT5 (Or.inr (Or.inl rfl)),checkT5 (Or.inr (Or.inr rfl))⟩
def Yaf:Pass86.Tag:=⟨rootT5,vT5,by decide,by decide,packT5⟩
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
def vT6:Shape:= ⟨695901692145312460800,4085662505176659916800,98898008018805964800⟩
def rootT6:Shape:= ⟨148,57,17⟩
def tT6al:Shape:= ⟨12177185803092841412,130280529003832085083,191193215661488332800⟩
theorem fT6al:Front rootT6 vT6 tT6al 90 2 28:=
front93 [8,15] (by decide +kernel)
theorem gT6al:Back rootT6 tT6al 113 2 52:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,43,44,45,46,47,48,49,50,51] (by decide +kernel)
def tT6ah:Shape:= ⟨6446967820480750934,159621559904943820800,248019609882937190400⟩
theorem fT6ah:Front rootT6 vT6 tT6ah 90 29 55:=
front93 [35,42,49] (by decide +kernel)
theorem gT6ah:Back rootT6 tT6ah 147 2 28:=
back93 [5,8,10,12,14,15,17,19,22,25,26,27] (by decide +kernel)
def tT6b:Shape:= ⟨12177185803092841412,76941788376169791248,109592881146473896659⟩
theorem fT6b:Front rootT6 vT6 tT6b 147 2 55:=
front93 [8,15,28,35,42,46,49,50,51,52] (by decide +kernel)
theorem gT6b:Back rootT6 tT6b 57 2 55:=
back93 [5,8,10,12,15,19,22,25,28,32,35,37,39,42,44,46,47,48,49,50,51,52,54] (by decide +kernel)
theorem checkT6 (ha:Ray a):PairCheck rootT6 vT6 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT6 148 57 z ≤ dot vT6 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 148 at hb
  change x.j + y.j ≤ 57 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT6a :x.j ≤ 28
    · exact pair fT6al gT6al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT6ah gT6ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fT6b gT6b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT6:Packing rootT6 vT6:=
  ⟨checkT6 (Or.inl rfl),checkT6 (Or.inr (Or.inl rfl)),checkT6 (Or.inr (Or.inr rfl))⟩
def Yag:Pass86.Tag:=⟨rootT6,vT6,by decide,by decide,packT6⟩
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
def vT7:Shape:= ⟨748578217221759283200,4259409377228642764800,73383093453328128000⟩
def rootT7:Shape:= ⟨148,59,18⟩
def tT7al:Shape:= ⟨12177185803092841412,131233006515040340330,192864580197413299200⟩
theorem fT7al:Front rootT7 vT7 tT7al 90 2 29:=
front93 [15] (by decide +kernel)
theorem gT7al:Back rootT7 tT7al 114 2 53:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,44,47,50] (by decide +kernel)
def tT7ah:Shape:= ⟨6446967820480750934,159621559904943820800,248019609882937190400⟩
theorem fT7ah:Front rootT7 vT7 tT7ah 90 30 57:=
front93 [43,50] (by decide +kernel)
theorem gT7ah:Back rootT7 tT7ah 147 2 29:=
back93 [5,8,10,12,14,15,17,19,22,26] (by decide +kernel)
def tT7bl:Shape:= ⟨12893472024686557867,78665341832096494934,111802695877152486400⟩
theorem fT7bl:Front rootT7 vT7 tT7bl 147 2 29:=
front93 [8,15] (by decide +kernel)
theorem gT7bl:Back rootT7 tT7bl 57 2 57:=
back93 [5,8,10,12,15,19,22,26,29,33,36,40,43,47,50,52,53,54] (by decide +kernel)
def tT7bh:Shape:= ⟨6446967820480750934,65548522373116757334,97596801649690214400⟩
theorem fT7bh:Front rootT7 vT7 tT7bh 147 30 57:=
front93 [43,50,52,54] (by decide +kernel)
theorem gT7bh:Back rootT7 tT7bh 57 2 29:=
back93 [5,8,10,12,14,15,17,19,20,21,22,23,24,26] (by decide +kernel)
theorem checkT7 (ha:Ray a):PairCheck rootT7 vT7 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT7 148 59 z ≤ dot vT7 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 148 at hb
  change x.j + y.j ≤ 59 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT7a :x.j ≤ 29
    · exact pair fT7al gT7al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT7ah gT7ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT7b :x.j ≤ 29
    · exact pair fT7bl gT7bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT7bh gT7bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT7:Packing rootT7 vT7:=
  ⟨checkT7 (Or.inl rfl),checkT7 (Or.inr (Or.inl rfl)),checkT7 (Or.inr (Or.inr rfl))⟩
def Yah:Pass86.Tag:=⟨rootT7,vT7,by decide,by decide,packT7⟩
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
def vT8:Shape:= ⟨722190554768511590400,4157880693154125465600,50782759337939558400⟩
def rootT8:Shape:= ⟨147,58,18⟩
def tT8al:Shape:= ⟨12177185803092841412,131233006515040340330,192864580197413299200⟩
theorem fT8al:Front rootT8 vT8 tT8al 90 2 29:=
front93 [8,15] (by decide +kernel)
theorem gT8al:Back rootT8 tT8al 114 2 53:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,44,47,50] (by decide +kernel)
def tT8ah:Shape:= ⟨6446967820480750934,158542994303114803200,246348245347012224000⟩
theorem fT8ah:Front rootT8 vT8 tT8ah 90 30 56:=
front93 [36,43,50,53] (by decide +kernel)
theorem gT8ah:Back rootT8 tT8ah 146 2 28:=
back93 [5,8,10,12,14,15,17,19,22,25,26,27] (by decide +kernel)
def tT8blll:Shape:= ⟨12177185803092841412,75989310864961536000,108160290405508083953⟩
theorem fT8blll:Front rootT8 vT8 tT8blll 146 2 8:=
front93 [] (by decide +kernel)
theorem gT8blll:Back rootT8 tT8blll 56 2 51:=
back93 [5,8,11,14,20,26,30,33,36,39,42,44,45,47,48,50] (by decide +kernel)
def tT8bllh:Shape:= ⟨11460900703220025600,74576033211698918400,106419190417439347200⟩
theorem fT8bllh:Front rootT8 vT8 tT8bllh 146 9 15:=
front93 [] (by decide +kernel)
theorem gT8bllh:Back rootT8 tT8bllh 56 2 49:=
back93 [4,7,10,13,16,19,22,25,28,31,34,37,40,43,44,45,46,47,48] (by decide +kernel)
def tT8blh:Shape:= ⟨10028334830112153600,71743640601614613943,102937092583453867886⟩
theorem fT8blh:Front rootT8 vT8 tT8blh 146 16 29:=
front93 [] (by decide +kernel)
theorem gT8blh:Back rootT8 tT8blh 56 2 42:=
back93 [4,7,10,12,17,20,22,25,27,32,35,37,38,39,40,41] (by decide +kernel)
def tT8bhl:Shape:= ⟨6446967820480750934,64598340639040034134,95925437113765248000⟩
theorem fT8bhl:Front rootT8 vT8 tT8bhl 146 30 43:=
front93 [] (by decide +kernel)
theorem gT8bhl:Back rootT8 tT8bhl 56 2 28:=
back93 [5,8,10,12,14,15,17,19,20,21,22,23,24,25,26,27] (by decide +kernel)
def tT8bhhl:Shape:= ⟨2865873228782361600,61472090138503219200,95925437113765248000⟩
theorem fT8bhhl:Front rootT8 vT8 tT8bhhl 146 44 50:=
front93 [] (by decide +kernel)
theorem gT8bhhl:Back rootT8 tT8bhhl 56 2 14:=
back93 [5,8,11] (by decide +kernel)
def tT8bhhhl:Shape:= ⟨1433969331251712000,61472090138503219200,95925437113765248000⟩
theorem fT8bhhhl:Front rootT8 vT8 tT8bhhhl 146 51 53:=
front93 [] (by decide +kernel)
theorem gT8bhhhl:Back rootT8 tT8bhhhl 56 2 7:=
back93 [4,5,6] (by decide +kernel)
def tT8bhhhhlla:Shape:= ⟨979771007352268800,61472090138503219200,95925437113765248000⟩
theorem fT8bhhhhlla:Front rootT8 vT8 tT8bhhhhlla 118 54 54:=
front93 [] (by decide +kernel)
theorem gT8bhhhhlla:Back rootT8 tT8bhhhhlla 56 2 4:=
back93 [] (by decide +kernel)
def tT8bhhhhllb:Shape:= ⟨979771007352268800,31272253287290726400,49127230107866188800⟩
theorem fT8bhhhhllb:Front rootT8 vT8 tT8bhhhhllb 146 54 54:=
front93 [] (by decide +kernel)
theorem gT8bhhhhllb:Back rootT8 tT8bhhhhllb 28 2 4:=
back93 [] (by decide +kernel)
def tT8bhhhhlh:Shape:= ⟨979771007352268800,61472090138503219200,95925437113765248000⟩
theorem fT8bhhhhlh:Front rootT8 vT8 tT8bhhhhlh 146 55 55:=
front93 [] (by decide +kernel)
theorem gT8bhhhhlh:Back rootT8 tT8bhhhhlh 56 2 3:=
back93 [] (by decide +kernel)
def tT8bhhhhh:Shape:= ⟨979771007352268800,61472090138503219200,95925437113765248000⟩
theorem fT8bhhhhh:Front rootT8 vT8 tT8bhhhhh 146 56 56:=
front93 [] (by decide +kernel)
theorem gT8bhhhhh:Back rootT8 tT8bhhhhh 56 2 2:=
back93 [] (by decide +kernel)
theorem checkT8 (ha:Ray a):PairCheck rootT8 vT8 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT8 147 58 z ≤ dot vT8 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 147 at hb
  change x.j + y.j ≤ 58 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT8a :x.j ≤ 29
    · exact pair fT8al gT8al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT8ah gT8ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT8b :x.j ≤ 29
    · by_cases hT8bl :x.j ≤ 15
      · by_cases hT8bll :x.j ≤ 8
        · exact pair fT8blll gT8blll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · exact pair fT8bllh gT8bllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT8blh gT8blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT8bh :x.j ≤ 43
      · exact pair fT8bhl gT8bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · by_cases hT8bhh :x.j ≤ 50
        · exact pair fT8bhhl gT8bhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · by_cases hT8bhhh :x.j ≤ 53
          · exact pair fT8bhhhl gT8bhhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
          · by_cases hT8bhhhh :x.j ≤ 55
            · by_cases hT8bhhhhl :x.j ≤ 54
              · by_cases hT8bhhhhll :x.b ≤ 118
                · exact pair fT8bhhhhlla gT8bhhhhlla hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
                · exact pair fT8bhhhhllb gT8bhhhhllb hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
              · exact pair fT8bhhhhlh gT8bhhhhlh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
            · exact pair fT8bhhhhh gT8bhhhhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT8:Packing rootT8 vT8:=
  ⟨checkT8 (Or.inl rfl),checkT8 (Or.inr (Or.inl rfl)),checkT8 (Or.inr (Or.inr rfl))⟩
def Yai:Pass86.Tag:=⟨rootT8,vT8,by decide,by decide,packT8⟩
end
end Koala6979.Solve12.Packs
