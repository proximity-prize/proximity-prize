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
def vT9:Shape:= ⟨722190554768511590400,4079384601321097728000,49893566780591308800⟩
def rootT9:Shape:= ⟨144,58,18⟩
def tT9al:Shape:= ⟨12177185803092841412,129328051492623829836,189521851125563366400⟩
theorem fT9al:Front rootT9 vT9 tT9al 90 2 29:=
front93 [8,15] (by decide +kernel)
theorem gT9al:Back rootT9 tT9al 112 2 53:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,44,47,50] (by decide +kernel)
def tT9ah:Shape:= ⟨6446967820480750934,155307297497627750400,241334151739237324800⟩
theorem fT9ah:Front rootT9 vT9 tT9ah 90 30 56:=
front93 [36,43,50,53] (by decide +kernel)
theorem gT9ah:Back rootT9 tT9ah 143 2 28:=
back93 [5,8,10,12,14,15,17,19,22,25,26,27] (by decide +kernel)
def tT9blll:Shape:= ⟨11460900703220025600,71719084943562835200,102121418128871164800⟩
theorem fT9blll:Front rootT9 vT9 tT9blll 143 2 8:=
front93 [] (by decide +kernel)
theorem gT9blll:Back rootT9 tT9blll 53 2 50:=
back93 [5,8,11,14,20,26,32,35,38,41,44,47] (by decide +kernel)
def tT9bllh:Shape:= ⟨11460900703220025600,71719084943562835200,102121418128871164800⟩
theorem fT9bllh:Front rootT9 vT9 tT9bllh 143 9 15:=
front93 [] (by decide +kernel)
theorem gT9bllh:Back rootT9 tT9bllh 53 2 49:=
back93 [4,7,10,13,16,19,22,25,28,31,34,37,40,43,44,45,46,47,48] (by decide +kernel)
def tT9blh:Shape:= ⟨10028334830112153600,68887868406808188343,98639320135399592229⟩
theorem fT9blh:Front rootT9 vT9 tT9blh 143 16 29:=
front93 [] (by decide +kernel)
theorem gT9blh:Back rootT9 tT9blh 53 2 42:=
back93 [4,7,10,12,17,20,22,25,27,32,35,37,38,39,40,41] (by decide +kernel)
def tT9bhl:Shape:= ⟨6446967820480750934,61747795436809864534,90911343505990348800⟩
theorem fT9bhl:Front rootT9 vT9 tT9bhl 143 30 43:=
front93 [] (by decide +kernel)
theorem gT9bhl:Back rootT9 tT9bhl 53 2 28:=
back93 [5,8,10,12,14,15,17,19,20,21,22,23,24,25,26,27] (by decide +kernel)
def tT9bhhl:Shape:= ⟨2865873228782361600,58236393333016166400,90911343505990348800⟩
theorem fT9bhhl:Front rootT9 vT9 tT9bhhl 143 44 50:=
front93 [] (by decide +kernel)
theorem gT9bhhl:Back rootT9 tT9bhhl 53 2 14:=
back93 [5,8,11] (by decide +kernel)
def tT9bhhhl:Shape:= ⟨1433969331251712000,58236393333016166400,90911343505990348800⟩
theorem fT9bhhhl:Front rootT9 vT9 tT9bhhhl 143 51 53:=
front93 [] (by decide +kernel)
theorem gT9bhhhl:Back rootT9 tT9bhhhl 53 2 7:=
back93 [4,5,6] (by decide +kernel)
def tT9bhhhhlla:Shape:= ⟨979771007352268800,58236393333016166400,90911343505990348800⟩
theorem fT9bhhhhlla:Front rootT9 vT9 tT9bhhhhlla 117 54 54:=
front93 [] (by decide +kernel)
theorem gT9bhhhhlla:Back rootT9 tT9bhhhhlla 53 2 4:=
back93 [] (by decide +kernel)
def tT9bhhhhllb:Shape:= ⟨979771007352268800,29115122083632691200,45784501036016256000⟩
theorem fT9bhhhhllb:Front rootT9 vT9 tT9bhhhhllb 143 54 54:=
front93 [] (by decide +kernel)
theorem gT9bhhhhllb:Back rootT9 tT9bhhhhllb 26 2 4:=
back93 [] (by decide +kernel)
def tT9bhhhhlh:Shape:= ⟨979771007352268800,58236393333016166400,90911343505990348800⟩
theorem fT9bhhhhlh:Front rootT9 vT9 tT9bhhhhlh 143 55 55:=
front93 [] (by decide +kernel)
theorem gT9bhhhhlh:Back rootT9 tT9bhhhhlh 53 2 3:=
back93 [] (by decide +kernel)
def tT9bhhhhh:Shape:= ⟨979771007352268800,58236393333016166400,90911343505990348800⟩
theorem fT9bhhhhh:Front rootT9 vT9 tT9bhhhhh 143 56 56:=
front93 [] (by decide +kernel)
theorem gT9bhhhhh:Back rootT9 tT9bhhhhh 53 2 2:=
back93 [] (by decide +kernel)
theorem checkT9 (ha:Ray a):PairCheck rootT9 vT9 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT9 144 58 z ≤ dot vT9 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 144 at hb
  change x.j + y.j ≤ 58 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT9a :x.j ≤ 29
    · exact pair fT9al gT9al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT9ah gT9ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT9b :x.j ≤ 29
    · by_cases hT9bl :x.j ≤ 15
      · by_cases hT9bll :x.j ≤ 8
        · exact pair fT9blll gT9blll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · exact pair fT9bllh gT9bllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT9blh gT9blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT9bh :x.j ≤ 43
      · exact pair fT9bhl gT9bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · by_cases hT9bhh :x.j ≤ 50
        · exact pair fT9bhhl gT9bhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · by_cases hT9bhhh :x.j ≤ 53
          · exact pair fT9bhhhl gT9bhhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
          · by_cases hT9bhhhh :x.j ≤ 55
            · by_cases hT9bhhhhl :x.j ≤ 54
              · by_cases hT9bhhhhll :x.b ≤ 117
                · exact pair fT9bhhhhlla gT9bhhhhlla hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
                · exact pair fT9bhhhhllb gT9bhhhhllb hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
              · exact pair fT9bhhhhlh gT9bhhhhlh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
            · exact pair fT9bhhhhh gT9bhhhhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT9:Packing rootT9 vT9:=
  ⟨checkT9 (Or.inl rfl),checkT9 (Or.inr (Or.inl rfl)),checkT9 (Or.inr (Or.inr rfl))⟩
def Yaj:Pass86.Tag:=⟨rootT9,vT9,by decide,by decide,packT9⟩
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
def vT10:Shape:= ⟨748578217221759283200,4232799416266489958400,72987896596920883200⟩
def rootT10:Shape:= ⟨147,59,18⟩
def tT10al:Shape:= ⟨12177185803092841412,131233006515040340330,192864580197413299200⟩
theorem fT10al:Front rootT10 vT10 tT10al 90 2 29:=
front93 [15] (by decide +kernel)
theorem gT10al:Back rootT10 tT10al 114 2 53:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,44,47,50] (by decide +kernel)
def tT10ah:Shape:= ⟨6446967820480750934,158542994303114803200,246348245347012224000⟩
theorem fT10ah:Front rootT10 vT10 tT10ah 90 30 57:=
front93 [43,50] (by decide +kernel)
theorem gT10ah:Back rootT10 tT10ah 146 2 29:=
back93 [5,8,10,12,14,15,17,19,22,26] (by decide +kernel)
def tT10bl:Shape:= ⟨12893472024686557867,78665341832096494934,111802695877152486400⟩
theorem fT10bl:Front rootT10 vT10 tT10bl 146 2 29:=
front93 [8,15] (by decide +kernel)
theorem gT10bl:Back rootT10 tT10bl 56 2 57:=
back93 [5,8,10,12,15,19,22,29,33,36,40,43,47,50,52,53,54] (by decide +kernel)
def tT10bh:Shape:= ⟨6446967820480750934,64598340639040034134,95925437113765248000⟩
theorem fT10bh:Front rootT10 vT10 tT10bh 146 30 57:=
front93 [43,50,52,54] (by decide +kernel)
theorem gT10bh:Back rootT10 tT10bh 56 2 29:=
back93 [5,8,10,12,14,15,17,19,20,21,22,23,24,26] (by decide +kernel)
theorem checkT10 (ha:Ray a):PairCheck rootT10 vT10 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT10 147 59 z ≤ dot vT10 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 147 at hb
  change x.j + y.j ≤ 59 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT10a :x.j ≤ 29
    · exact pair fT10al gT10al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT10ah gT10ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT10b :x.j ≤ 29
    · exact pair fT10bl gT10bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT10bh gT10bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT10:Packing rootT10 vT10:=
  ⟨checkT10 (Or.inl rfl),checkT10 (Or.inr (Or.inl rfl)),checkT10 (Or.inr (Or.inr rfl))⟩
def Yak:Pass86.Tag:=⟨rootT10,vT10,by decide,by decide,packT10⟩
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
def vT11:Shape:= ⟨722190554768511590400,4210211421042810624000,51375554376171724800⟩
def rootT11:Shape:= ⟨149,58,18⟩
def tT11al:Shape:= ⟨12177185803092841412,132185484026248595577,194535944733338265600⟩
theorem fT11al:Front rootT11 vT11 tT11al 90 2 29:=
front93 [8,15] (by decide +kernel)
theorem gT11al:Back rootT11 tT11al 115 2 53:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,44,47,50] (by decide +kernel)
def tT11ah:Shape:= ⟨6446967820480750934,160700125506772838400,249690974418862156800⟩
theorem fT11ah:Front rootT11 vT11 tT11ah 90 30 56:=
front93 [43,50,53] (by decide +kernel)
theorem gT11ah:Back rootT11 tT11ah 148 2 28:=
back93 [5,8,10,12,14,15,17,19,22,25,26,27] (by decide +kernel)
def tT11blll:Shape:= ⟨12177185803092841412,77894265887378046495,111025471887439709365⟩
theorem fT11blll:Front rootT11 vT11 tT11blll 148 2 8:=
front93 [] (by decide +kernel)
theorem gT11blll:Back rootT11 tT11blll 58 2 51:=
back93 [5,8,11,14,20,26,30,33,36,39,41,42,44,45,47,48,50] (by decide +kernel)
def tT11bllh:Shape:= ⟨11460900703220025600,76480665390456307200,109284371943151468800⟩
theorem fT11bllh:Front rootT11 vT11 tT11bllh 148 9 15:=
front93 [] (by decide +kernel)
theorem gT11bllh:Back rootT11 tT11bllh 58 2 49:=
back93 [4,7,10,13,16,19,22,25,28,31,34,37,40,43,44,45,46,47,48] (by decide +kernel)
def tT11blh:Shape:= ⟨10028334830112153600,73647488731485564343,105802274215490051658⟩
theorem fT11blh:Front rootT11 vT11 tT11blh 148 16 29:=
front93 [] (by decide +kernel)
theorem gT11blh:Back rootT11 tT11blh 58 2 42:=
back93 [4,7,10,12,17,20,22,25,27,29,30,32,35,37,38,39,40,41] (by decide +kernel)
def tT11bhl:Shape:= ⟨6446967820480750934,66498704107193480534,99268166185615180800⟩
theorem fT11bhl:Front rootT11 vT11 tT11bhl 148 30 43:=
front93 [] (by decide +kernel)
theorem gT11bhl:Back rootT11 tT11bhl 58 2 28:=
back93 [5,8,10,12,14,15,17,19,20,21,22,23,24,25,26,27] (by decide +kernel)
def tT11bhhl:Shape:= ⟨2865873228782361600,63629221342161254400,99268166185615180800⟩
theorem fT11bhhl:Front rootT11 vT11 tT11bhhl 148 44 50:=
front93 [] (by decide +kernel)
theorem gT11bhhl:Back rootT11 tT11bhhl 58 2 14:=
back93 [5,8,11] (by decide +kernel)
def tT11bhhhl:Shape:= ⟨1433969331251712000,63629221342161254400,99268166185615180800⟩
theorem fT11bhhhl:Front rootT11 vT11 tT11bhhhl 148 51 53:=
front93 [] (by decide +kernel)
theorem gT11bhhhl:Back rootT11 tT11bhhhl 58 2 7:=
back93 [4,5,6] (by decide +kernel)
def tT11bhhhhlla:Shape:= ⟨979771007352268800,63629221342161254400,99268166185615180800⟩
theorem fT11bhhhhlla:Front rootT11 vT11 tT11bhhhhlla 119 54 54:=
front93 [] (by decide +kernel)
theorem gT11bhhhhlla:Back rootT11 tT11bhhhhlla 58 2 4:=
back93 [] (by decide +kernel)
def tT11bhhhhllb:Shape:= ⟨979771007352268800,32350818889119744000,50798594643791155200⟩
theorem fT11bhhhhllb:Front rootT11 vT11 tT11bhhhhllb 148 54 54:=
front93 [] (by decide +kernel)
theorem gT11bhhhhllb:Back rootT11 tT11bhhhhllb 29 2 4:=
back93 [] (by decide +kernel)
def tT11bhhhhlh:Shape:= ⟨979771007352268800,63629221342161254400,99268166185615180800⟩
theorem fT11bhhhhlh:Front rootT11 vT11 tT11bhhhhlh 148 55 55:=
front93 [] (by decide +kernel)
theorem gT11bhhhhlh:Back rootT11 tT11bhhhhlh 58 2 3:=
back93 [] (by decide +kernel)
def tT11bhhhhh:Shape:= ⟨979771007352268800,63629221342161254400,99268166185615180800⟩
theorem fT11bhhhhh:Front rootT11 vT11 tT11bhhhhh 148 56 56:=
front93 [] (by decide +kernel)
theorem gT11bhhhhh:Back rootT11 tT11bhhhhh 58 2 2:=
back93 [] (by decide +kernel)
theorem checkT11 (ha:Ray a):PairCheck rootT11 vT11 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT11 149 58 z ≤ dot vT11 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 149 at hb
  change x.j + y.j ≤ 58 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT11a :x.j ≤ 29
    · exact pair fT11al gT11al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT11ah gT11ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT11b :x.j ≤ 29
    · by_cases hT11bl :x.j ≤ 15
      · by_cases hT11bll :x.j ≤ 8
        · exact pair fT11blll gT11blll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · exact pair fT11bllh gT11bllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT11blh gT11blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT11bh :x.j ≤ 43
      · exact pair fT11bhl gT11bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · by_cases hT11bhh :x.j ≤ 50
        · exact pair fT11bhhl gT11bhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · by_cases hT11bhhh :x.j ≤ 53
          · exact pair fT11bhhhl gT11bhhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
          · by_cases hT11bhhhh :x.j ≤ 55
            · by_cases hT11bhhhhl :x.j ≤ 54
              · by_cases hT11bhhhhll :x.b ≤ 119
                · exact pair fT11bhhhhlla gT11bhhhhlla hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
                · exact pair fT11bhhhhllb gT11bhhhhllb hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
              · exact pair fT11bhhhhlh gT11bhhhhlh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
            · exact pair fT11bhhhhh gT11bhhhhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT11:Packing rootT11 vT11:=
  ⟨checkT11 (Or.inl rfl),checkT11 (Or.inr (Or.inl rfl)),checkT11 (Or.inr (Or.inr rfl))⟩
def Yal:Pass86.Tag:=⟨rootT11,vT11,by decide,by decide,packT11⟩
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
def vT12:Shape:= ⟨722190554768511590400,4105549965265440307200,50189964299707392000⟩
def rootT12:Shape:= ⟨145,58,18⟩
def tT12al:Shape:= ⟨12177185803092841412,130280529003832085083,191193215661488332800⟩
theorem fT12al:Front rootT12 vT12 tT12al 90 2 29:=
front93 [8,15] (by decide +kernel)
theorem gT12al:Back rootT12 tT12al 113 2 53:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,44,47,50] (by decide +kernel)
def tT12ah:Shape:= ⟨6446967820480750934,156385863099456768000,243005516275162291200⟩
theorem fT12ah:Front rootT12 vT12 tT12ah 90 30 56:=
front93 [36,43,50,53] (by decide +kernel)
theorem gT12ah:Back rootT12 tT12ah 144 2 28:=
back93 [5,8,10,12,14,15,17,19,22,25,26,27] (by decide +kernel)
def tT12blll:Shape:= ⟨11460900703220025600,72671401032941529600,103554008891727225600⟩
theorem fT12blll:Front rootT12 vT12 tT12blll 144 2 8:=
front93 [] (by decide +kernel)
theorem gT12blll:Back rootT12 tT12blll 54 2 50:=
back93 [5,8,11,14,20,26,32,35,38,41,44,47] (by decide +kernel)
def tT12bllh:Shape:= ⟨11460900703220025600,72671401032941529600,103554008891727225600⟩
theorem fT12bllh:Front rootT12 vT12 tT12bllh 144 9 15:=
front93 [] (by decide +kernel)
theorem gT12bllh:Back rootT12 tT12bllh 54 2 49:=
back93 [4,7,10,13,16,19,22,25,28,31,34,37,40,43,44,45,46,47,48] (by decide +kernel)
def tT12blh:Shape:= ⟨10028334830112153600,69839792471743663543,100071910951417684115⟩
theorem fT12blh:Front rootT12 vT12 tT12blh 144 16 29:=
front93 [] (by decide +kernel)
theorem gT12blh:Back rootT12 tT12blh 54 2 42:=
back93 [4,7,10,12,17,20,22,25,27,32,35,37,38,39,40,41] (by decide +kernel)
def tT12bhl:Shape:= ⟨6446967820480750934,62697977170886587734,92582708041915315200⟩
theorem fT12bhl:Front rootT12 vT12 tT12bhl 144 30 43:=
front93 [] (by decide +kernel)
theorem gT12bhl:Back rootT12 tT12bhl 54 2 28:=
back93 [5,8,10,12,14,15,17,19,20,21,22,23,24,25,26,27] (by decide +kernel)
def tT12bhhl:Shape:= ⟨2865873228782361600,59314958934845184000,92582708041915315200⟩
theorem fT12bhhl:Front rootT12 vT12 tT12bhhl 144 44 50:=
front93 [] (by decide +kernel)
theorem gT12bhhl:Back rootT12 tT12bhhl 54 2 14:=
back93 [5,8,11] (by decide +kernel)
def tT12bhhhl:Shape:= ⟨1433969331251712000,59314958934845184000,92582708041915315200⟩
theorem fT12bhhhl:Front rootT12 vT12 tT12bhhhl 144 51 53:=
front93 [] (by decide +kernel)
theorem gT12bhhhl:Back rootT12 tT12bhhhl 54 2 7:=
back93 [4,5,6] (by decide +kernel)
def tT12bhhhhlla:Shape:= ⟨979771007352268800,59314958934845184000,92582708041915315200⟩
theorem fT12bhhhhlla:Front rootT12 vT12 tT12bhhhhlla 117 54 54:=
front93 [] (by decide +kernel)
theorem gT12bhhhhlla:Back rootT12 tT12bhhhhlla 54 2 4:=
back93 [] (by decide +kernel)
def tT12bhhhhllb:Shape:= ⟨979771007352268800,30193687685461708800,47455865571941222400⟩
theorem fT12bhhhhllb:Front rootT12 vT12 tT12bhhhhllb 144 54 54:=
front93 [] (by decide +kernel)
theorem gT12bhhhhllb:Back rootT12 tT12bhhhhllb 27 2 4:=
back93 [] (by decide +kernel)
def tT12bhhhhlh:Shape:= ⟨979771007352268800,59314958934845184000,92582708041915315200⟩
theorem fT12bhhhhlh:Front rootT12 vT12 tT12bhhhhlh 144 55 55:=
front93 [] (by decide +kernel)
theorem gT12bhhhhlh:Back rootT12 tT12bhhhhlh 54 2 3:=
back93 [] (by decide +kernel)
def tT12bhhhhh:Shape:= ⟨979771007352268800,59314958934845184000,92582708041915315200⟩
theorem fT12bhhhhh:Front rootT12 vT12 tT12bhhhhh 144 56 56:=
front93 [] (by decide +kernel)
theorem gT12bhhhhh:Back rootT12 tT12bhhhhh 54 2 2:=
back93 [] (by decide +kernel)
theorem checkT12 (ha:Ray a):PairCheck rootT12 vT12 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT12 145 58 z ≤ dot vT12 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 145 at hb
  change x.j + y.j ≤ 58 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT12a :x.j ≤ 29
    · exact pair fT12al gT12al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT12ah gT12ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT12b :x.j ≤ 29
    · by_cases hT12bl :x.j ≤ 15
      · by_cases hT12bll :x.j ≤ 8
        · exact pair fT12blll gT12blll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · exact pair fT12bllh gT12bllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT12blh gT12blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT12bh :x.j ≤ 43
      · exact pair fT12bhl gT12bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · by_cases hT12bhh :x.j ≤ 50
        · exact pair fT12bhhl gT12bhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · by_cases hT12bhhh :x.j ≤ 53
          · exact pair fT12bhhhl gT12bhhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
          · by_cases hT12bhhhh :x.j ≤ 55
            · by_cases hT12bhhhhl :x.j ≤ 54
              · by_cases hT12bhhhhll :x.b ≤ 117
                · exact pair fT12bhhhhlla gT12bhhhhlla hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
                · exact pair fT12bhhhhllb gT12bhhhhllb hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
              · exact pair fT12bhhhhlh gT12bhhhhlh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
            · exact pair fT12bhhhhh gT12bhhhhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT12:Packing rootT12 vT12:=
  ⟨checkT12 (Or.inl rfl),checkT12 (Or.inr (Or.inl rfl)),checkT12 (Or.inr (Or.inr rfl))⟩
def Yam:Pass86.Tag:=⟨rootT12,vT12,by decide,by decide,packT12⟩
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
def vT13:Shape:= ⟨722190554768511590400,4027053873432412569600,49300771742359142400⟩
def rootT13:Shape:= ⟨142,58,18⟩
def tT13al:Shape:= ⟨12177185803092841412,128375573981415574589,187850486589638400000⟩
theorem fT13al:Front rootT13 vT13 tT13al 90 2 29:=
front93 [8,15] (by decide +kernel)
theorem gT13al:Back rootT13 tT13al 111 2 53:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,44,47,50] (by decide +kernel)
def tT13ah:Shape:= ⟨6446967820480750934,153150166293969715200,237991422667387392000⟩
theorem fT13ah:Front rootT13 vT13 tT13ah 90 30 56:=
front93 [36,43,50,53] (by decide +kernel)
theorem gT13ah:Back rootT13 tT13ah 141 2 28:=
back93 [5,8,10,12,14,15,17,19,22,25,26,27] (by decide +kernel)
def tT13blll:Shape:= ⟨11460900703220025600,70125259891088832000,99723819503891059200⟩
theorem fT13blll:Front rootT13 vT13 tT13blll 141 2 8:=
front93 [] (by decide +kernel)
theorem gT13blll:Back rootT13 tT13blll 51 2 49:=
back93 [4,7,10,13,16,19,22,25,28,31,34,37,40,43,44,45,46,47,48] (by decide +kernel)
def tT13bllh:Shape:= ⟨11460900703220025600,70125259891088832000,99723819503891059200⟩
theorem fT13bllh:Front rootT13 vT13 tT13bllh 141 9 15:=
front93 [] (by decide +kernel)
theorem gT13bllh:Back rootT13 tT13bllh 51 2 49:=
back93 [4,7,10,13,16,19,22,25,28,31,34,37,40,43,44,45,46,47,48] (by decide +kernel)
def tT13blh:Shape:= ⟨10028334830112153600,66984020276937237943,95774138503363408458⟩
theorem fT13blh:Front rootT13 vT13 tT13blh 141 16 29:=
front93 [] (by decide +kernel)
theorem gT13blh:Back rootT13 tT13blh 51 2 42:=
back93 [4,7,10,12,17,20,22,25,27,32,35,37,38,39,40,41] (by decide +kernel)
def tT13bhl:Shape:= ⟨6446967820480750934,59847431968656418134,87568614434140416000⟩
theorem fT13bhl:Front rootT13 vT13 tT13bhl 141 30 43:=
front93 [] (by decide +kernel)
theorem gT13bhl:Back rootT13 tT13bhl 51 2 28:=
back93 [5,8,10,12,14,15,17,19,20,21,22,23,24,25,26,27] (by decide +kernel)
def tT13bhhl:Shape:= ⟨2865873228782361600,56079262129358131200,87568614434140416000⟩
theorem fT13bhhl:Front rootT13 vT13 tT13bhhl 141 44 50:=
front93 [] (by decide +kernel)
theorem gT13bhhl:Back rootT13 tT13bhhl 51 2 14:=
back93 [5,8,11] (by decide +kernel)
def tT13bhhhl:Shape:= ⟨1433969331251712000,56079262129358131200,87568614434140416000⟩
theorem fT13bhhhl:Front rootT13 vT13 tT13bhhhl 141 51 53:=
front93 [] (by decide +kernel)
theorem gT13bhhhl:Back rootT13 tT13bhhhl 51 2 7:=
back93 [4,5,6] (by decide +kernel)
def tT13bhhhhlla:Shape:= ⟨979771007352268800,56079262129358131200,87568614434140416000⟩
theorem fT13bhhhhlla:Front rootT13 vT13 tT13bhhhhlla 116 54 54:=
front93 [] (by decide +kernel)
theorem gT13bhhhhlla:Back rootT13 tT13bhhhhlla 51 2 4:=
back93 [] (by decide +kernel)
def tT13bhhhhllb:Shape:= ⟨979771007352268800,28036556481803673600,44113136500091289600⟩
theorem fT13bhhhhllb:Front rootT13 vT13 tT13bhhhhllb 141 54 54:=
front93 [] (by decide +kernel)
theorem gT13bhhhhllb:Back rootT13 tT13bhhhhllb 25 2 4:=
back93 [] (by decide +kernel)
def tT13bhhhhlh:Shape:= ⟨979771007352268800,56079262129358131200,87568614434140416000⟩
theorem fT13bhhhhlh:Front rootT13 vT13 tT13bhhhhlh 141 55 55:=
front93 [] (by decide +kernel)
theorem gT13bhhhhlh:Back rootT13 tT13bhhhhlh 51 2 3:=
back93 [] (by decide +kernel)
def tT13bhhhhh:Shape:= ⟨979771007352268800,56079262129358131200,87568614434140416000⟩
theorem fT13bhhhhh:Front rootT13 vT13 tT13bhhhhh 141 56 56:=
front93 [] (by decide +kernel)
theorem gT13bhhhhh:Back rootT13 tT13bhhhhh 51 2 2:=
back93 [] (by decide +kernel)
theorem checkT13 (ha:Ray a):PairCheck rootT13 vT13 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT13 142 58 z ≤ dot vT13 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 142 at hb
  change x.j + y.j ≤ 58 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT13a :x.j ≤ 29
    · exact pair fT13al gT13al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT13ah gT13ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT13b :x.j ≤ 29
    · by_cases hT13bl :x.j ≤ 15
      · by_cases hT13bll :x.j ≤ 8
        · exact pair fT13blll gT13blll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · exact pair fT13bllh gT13bllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT13blh gT13blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT13bh :x.j ≤ 43
      · exact pair fT13bhl gT13bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · by_cases hT13bhh :x.j ≤ 50
        · exact pair fT13bhhl gT13bhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · by_cases hT13bhhh :x.j ≤ 53
          · exact pair fT13bhhhl gT13bhhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
          · by_cases hT13bhhhh :x.j ≤ 55
            · by_cases hT13bhhhhl :x.j ≤ 54
              · by_cases hT13bhhhhll :x.b ≤ 116
                · exact pair fT13bhhhhlla gT13bhhhhlla hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
                · exact pair fT13bhhhhllb gT13bhhhhllb hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
              · exact pair fT13bhhhhlh gT13bhhhhlh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
            · exact pair fT13bhhhhh gT13bhhhhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT13:Packing rootT13 vT13:=
  ⟨checkT13 (Or.inl rfl),checkT13 (Or.inr (Or.inl rfl)),checkT13 (Or.inr (Or.inr rfl))⟩
def Yan:Pass86.Tag:=⟨rootT13,vT13,by decide,by decide,packT13⟩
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
def vT14:Shape:= ⟨775410476692817203200,4198833011932286976000,95934030856615526400⟩
def rootT14:Shape:= ⟨143,60,18⟩
def tT14al:Shape:= ⟨12893472024686557867,131700471988128989867,191559088000820906667⟩
theorem fT14al:Front rootT14 vT14 tT14al 90 2 30:=
front93 [9,16] (by decide +kernel)
theorem gT14al:Back rootT14 tT14al 113 2 54:=
back93 [5,8,10,12,14,15,17,19,22,25,28,32,35,38,41,43,45,47,48,50,51,53] (by decide +kernel)
def tT14ah:Shape:= ⟨6446967820480750934,154228731895798732800,239662787203312358400⟩
theorem fT14ah:Front rootT14 vT14 tT14ah 90 31 58:=
front93 [44,51] (by decide +kernel)
theorem gT14ah:Back rootT14 tT14ah 142 2 29:=
back93 [5,8,10,12,14,15,17,19,22,26] (by decide +kernel)
def tT14b:Shape:= ⟨12893472024686557867,78665341832096494934,111802695877152486400⟩
theorem fT14b:Front rootT14 vT14 tT14b 142 2 58:=
front93 [9,16,30,37,44,48,51,53,55] (by decide +kernel)
theorem gT14b:Back rootT14 tT14b 52 2 58:=
back93 [5,7,9,13,16,23,27,30,37,44,48,51,53,55,57] (by decide +kernel)
theorem checkT14 (ha:Ray a):PairCheck rootT14 vT14 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT14 143 60 z ≤ dot vT14 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 143 at hb
  change x.j + y.j ≤ 60 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT14a :x.j ≤ 30
    · exact pair fT14al gT14al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT14ah gT14ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fT14b gT14b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT14:Packing rootT14 vT14:=
  ⟨checkT14 (Or.inl rfl),checkT14 (Or.inr (Or.inl rfl)),checkT14 (Or.inr (Or.inr rfl))⟩
def Yao:Pass86.Tag:=⟨rootT14,vT14,by decide,by decide,packT14⟩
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
def vT15:Shape:= ⟨722190554768511590400,4236376784987153203200,51671951895287808000⟩
def rootT15:Shape:= ⟨150,58,18⟩
def tT15al:Shape:= ⟨12177185803092841412,132185484026248595577,194535944733338265600⟩
theorem fT15al:Front rootT15 vT15 tT15al 90 2 29:=
front93 [8,15] (by decide +kernel)
theorem gT15al:Back rootT15 tT15al 115 2 53:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,44,47,50] (by decide +kernel)
def tT15ah:Shape:= ⟨6446967820480750934,161778691108601856000,251362338954787123200⟩
theorem fT15ah:Front rootT15 vT15 tT15ah 90 30 56:=
front93 [43,50,53] (by decide +kernel)
theorem gT15ah:Back rootT15 tT15ah 149 2 28:=
back93 [5,8,10,12,14,15,17,19,22,25,26,27] (by decide +kernel)
def tT15blll:Shape:= ⟨12177185803092841412,78846743398586301742,112458062628405522071⟩
theorem fT15blll:Front rootT15 vT15 tT15blll 149 2 8:=
front93 [] (by decide +kernel)
theorem gT15blll:Back rootT15 tT15blll 59 2 51:=
back93 [5,8,11,14,20,26,30,33,36,39,41,42,44,45,47,48,50] (by decide +kernel)
def tT15bllh:Shape:= ⟨11460900703220025600,77432981479835001600,110716962706007529600⟩
theorem fT15bllh:Front rootT15 vT15 tT15bllh 149 9 15:=
front93 [] (by decide +kernel)
theorem gT15bllh:Back rootT15 tT15bllh 59 2 49:=
back93 [4,7,10,13,16,19,22,25,28,31,34,37,40,43,44,45,46,47,48] (by decide +kernel)
def tT15blh:Shape:= ⟨10028334830112153600,74599412796421039543,107234865031508143543⟩
theorem fT15blh:Front rootT15 vT15 tT15blh 149 16 29:=
front93 [] (by decide +kernel)
theorem gT15blh:Back rootT15 tT15blh 59 2 42:=
back93 [4,7,10,12,17,20,22,25,27,29,30,32,35,37,38,39,40,41] (by decide +kernel)
def tT15bhl:Shape:= ⟨6446967820480750934,67448885841270203734,100939530721540147200⟩
theorem fT15bhl:Front rootT15 vT15 tT15bhl 149 30 43:=
front93 [] (by decide +kernel)
theorem gT15bhl:Back rootT15 tT15bhl 59 2 28:=
back93 [5,8,10,12,14,15,17,19,20,21,22,23,24,25,26,27] (by decide +kernel)
def tT15bhhl:Shape:= ⟨2865873228782361600,64707786943990272000,100939530721540147200⟩
theorem fT15bhhl:Front rootT15 vT15 tT15bhhl 149 44 50:=
front93 [] (by decide +kernel)
theorem gT15bhhl:Back rootT15 tT15bhhl 59 2 14:=
back93 [5,8,11] (by decide +kernel)
def tT15bhhhl:Shape:= ⟨1433969331251712000,64707786943990272000,100939530721540147200⟩
theorem fT15bhhhl:Front rootT15 vT15 tT15bhhhl 149 51 53:=
front93 [] (by decide +kernel)
theorem gT15bhhhl:Back rootT15 tT15bhhhl 59 2 7:=
back93 [4,5,6] (by decide +kernel)
def tT15bhhhhlla:Shape:= ⟨979771007352268800,64707786943990272000,100939530721540147200⟩
theorem fT15bhhhhlla:Front rootT15 vT15 tT15bhhhhlla 120 54 54:=
front93 [] (by decide +kernel)
theorem gT15bhhhhlla:Back rootT15 tT15bhhhhlla 59 2 4:=
back93 [] (by decide +kernel)
def tT15bhhhhllb:Shape:= ⟨979771007352268800,32350818889119744000,50798594643791155200⟩
theorem fT15bhhhhllb:Front rootT15 vT15 tT15bhhhhllb 149 54 54:=
front93 [] (by decide +kernel)
theorem gT15bhhhhllb:Back rootT15 tT15bhhhhllb 29 2 4:=
back93 [] (by decide +kernel)
def tT15bhhhhlh:Shape:= ⟨979771007352268800,64707786943990272000,100939530721540147200⟩
theorem fT15bhhhhlh:Front rootT15 vT15 tT15bhhhhlh 149 55 55:=
front93 [] (by decide +kernel)
theorem gT15bhhhhlh:Back rootT15 tT15bhhhhlh 59 2 3:=
back93 [] (by decide +kernel)
def tT15bhhhhh:Shape:= ⟨979771007352268800,64707786943990272000,100939530721540147200⟩
theorem fT15bhhhhh:Front rootT15 vT15 tT15bhhhhh 149 56 56:=
front93 [] (by decide +kernel)
theorem gT15bhhhhh:Back rootT15 tT15bhhhhh 59 2 2:=
back93 [] (by decide +kernel)
theorem checkT15 (ha:Ray a):PairCheck rootT15 vT15 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT15 150 58 z ≤ dot vT15 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 150 at hb
  change x.j + y.j ≤ 58 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT15a :x.j ≤ 29
    · exact pair fT15al gT15al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT15ah gT15ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT15b :x.j ≤ 29
    · by_cases hT15bl :x.j ≤ 15
      · by_cases hT15bll :x.j ≤ 8
        · exact pair fT15blll gT15blll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · exact pair fT15bllh gT15bllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT15blh gT15blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT15bh :x.j ≤ 43
      · exact pair fT15bhl gT15bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · by_cases hT15bhh :x.j ≤ 50
        · exact pair fT15bhhl gT15bhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · by_cases hT15bhhh :x.j ≤ 53
          · exact pair fT15bhhhl gT15bhhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
          · by_cases hT15bhhhh :x.j ≤ 55
            · by_cases hT15bhhhhl :x.j ≤ 54
              · by_cases hT15bhhhhll :x.b ≤ 120
                · exact pair fT15bhhhhlla gT15bhhhhlla hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
                · exact pair fT15bhhhhllb gT15bhhhhllb hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
              · exact pair fT15bhhhhlh gT15bhhhhlh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
            · exact pair fT15bhhhhh gT15bhhhhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT15:Packing rootT15 vT15:=
  ⟨checkT15 (Or.inl rfl),checkT15 (Or.inr (Or.inl rfl)),checkT15 (Or.inr (Or.inr rfl))⟩
def Yap:Pass86.Tag:=⟨rootT15,vT15,by decide,by decide,packT15⟩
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
def vT16:Shape:= ⟨748578217221759283200,4099749611455725926400,71011912314884659200⟩
def rootT16:Shape:= ⟨142,59,18⟩
def tT16al:Shape:= ⟨12177185803092841412,128375573981415574589,187850486589638400000⟩
theorem fT16al:Front rootT16 vT16 tT16al 90 2 29:=
front93 [15] (by decide +kernel)
theorem gT16al:Back rootT16 tT16al 111 2 53:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,44,47,50] (by decide +kernel)
def tT16ah:Shape:= ⟨6446967820480750934,153150166293969715200,237991422667387392000⟩
theorem fT16ah:Front rootT16 vT16 tT16ah 90 30 57:=
front93 [36,43,50] (by decide +kernel)
theorem gT16ah:Back rootT16 tT16ah 141 2 29:=
back93 [5,8,10,12,14,15,17,19,22,26] (by decide +kernel)
def tT16bl:Shape:= ⟨12893472024686557867,78665341832096494934,111802695877152486400⟩
theorem fT16bl:Front rootT16 vT16 tT16bl 141 2 29:=
front93 [8,15] (by decide +kernel)
theorem gT16bl:Back rootT16 tT16bl 51 2 57:=
back93 [5,8,12,15,22,29,36,43,50,52,53,54] (by decide +kernel)
def tT16bh:Shape:= ⟨6446967820480750934,59847431968656418134,87568614434140416000⟩
theorem fT16bh:Front rootT16 vT16 tT16bh 141 30 57:=
front93 [43,50,52,54] (by decide +kernel)
theorem gT16bh:Back rootT16 tT16bh 51 2 29:=
back93 [5,8,10,12,14,15,17,19,20,21,22,23,24,26] (by decide +kernel)
theorem checkT16 (ha:Ray a):PairCheck rootT16 vT16 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT16 142 59 z ≤ dot vT16 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 142 at hb
  change x.j + y.j ≤ 59 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT16a :x.j ≤ 29
    · exact pair fT16al gT16al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT16ah gT16ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT16b :x.j ≤ 29
    · exact pair fT16bl gT16bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT16bh gT16bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT16:Packing rootT16 vT16:=
  ⟨checkT16 (Or.inl rfl),checkT16 (Or.inr (Or.inl rfl)),checkT16 (Or.inr (Or.inr rfl))⟩
def Yaq:Pass86.Tag:=⟨rootT16,vT16,by decide,by decide,packT16⟩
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
def vT17:Shape:= ⟨722190554768511590400,4053219237376755148800,49597169261475225600⟩
def rootT17:Shape:= ⟨143,58,18⟩
def tT17al:Shape:= ⟨12177185803092841412,129328051492623829836,189521851125563366400⟩
theorem fT17al:Front rootT17 vT17 tT17al 90 2 29:=
front93 [8,15] (by decide +kernel)
theorem gT17al:Back rootT17 tT17al 112 2 53:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,44,47,50] (by decide +kernel)
def tT17ah:Shape:= ⟨6446967820480750934,154228731895798732800,239662787203312358400⟩
theorem fT17ah:Front rootT17 vT17 tT17ah 90 30 56:=
front93 [36,43,50,53] (by decide +kernel)
theorem gT17ah:Back rootT17 tT17ah 142 2 28:=
back93 [5,8,10,12,14,15,17,19,22,25,26,27] (by decide +kernel)
def tT17blll:Shape:= ⟨11460900703220025600,70766768854184140800,100688827366015104000⟩
theorem fT17blll:Front rootT17 vT17 tT17blll 142 2 8:=
front93 [] (by decide +kernel)
theorem gT17blll:Back rootT17 tT17blll 52 2 49:=
back93 [4,7,10,13,16,19,22,25,28,31,34,37,40,43,44,45,46,47,48] (by decide +kernel)
def tT17bllh:Shape:= ⟨11460900703220025600,70766768854184140800,100688827366015104000⟩
theorem fT17bllh:Front rootT17 vT17 tT17bllh 142 9 15:=
front93 [] (by decide +kernel)
theorem gT17bllh:Back rootT17 tT17bllh 52 2 49:=
back93 [4,7,10,13,16,19,22,25,28,31,34,37,40,43,44,45,46,47,48] (by decide +kernel)
def tT17blh:Shape:= ⟨10028334830112153600,67935944341872713143,97206729319381500343⟩
theorem fT17blh:Front rootT17 vT17 tT17blh 142 16 29:=
front93 [] (by decide +kernel)
theorem gT17blh:Back rootT17 tT17blh 52 2 42:=
back93 [4,7,10,12,17,20,22,25,27,32,35,37,38,39,40,41] (by decide +kernel)
def tT17bhl:Shape:= ⟨6446967820480750934,60797613702733141334,89239978970065382400⟩
theorem fT17bhl:Front rootT17 vT17 tT17bhl 142 30 43:=
front93 [] (by decide +kernel)
theorem gT17bhl:Back rootT17 tT17bhl 52 2 28:=
back93 [5,8,10,12,14,15,17,19,20,21,22,23,24,25,26,27] (by decide +kernel)
def tT17bhhl:Shape:= ⟨2865873228782361600,57157827731187148800,89239978970065382400⟩
theorem fT17bhhl:Front rootT17 vT17 tT17bhhl 142 44 50:=
front93 [] (by decide +kernel)
theorem gT17bhhl:Back rootT17 tT17bhhl 52 2 14:=
back93 [5,8,11] (by decide +kernel)
def tT17bhhhl:Shape:= ⟨1433969331251712000,57157827731187148800,89239978970065382400⟩
theorem fT17bhhhl:Front rootT17 vT17 tT17bhhhl 142 51 53:=
front93 [] (by decide +kernel)
theorem gT17bhhhl:Back rootT17 tT17bhhhl 52 2 7:=
back93 [4,5,6] (by decide +kernel)
def tT17bhhhhlla:Shape:= ⟨979771007352268800,57157827731187148800,89239978970065382400⟩
theorem fT17bhhhhlla:Front rootT17 vT17 tT17bhhhhlla 116 54 54:=
front93 [] (by decide +kernel)
theorem gT17bhhhhlla:Back rootT17 tT17bhhhhlla 52 2 4:=
back93 [] (by decide +kernel)
def tT17bhhhhllb:Shape:= ⟨979771007352268800,29115122083632691200,45784501036016256000⟩
theorem fT17bhhhhllb:Front rootT17 vT17 tT17bhhhhllb 142 54 54:=
front93 [] (by decide +kernel)
theorem gT17bhhhhllb:Back rootT17 tT17bhhhhllb 26 2 4:=
back93 [] (by decide +kernel)
def tT17bhhhhlh:Shape:= ⟨979771007352268800,57157827731187148800,89239978970065382400⟩
theorem fT17bhhhhlh:Front rootT17 vT17 tT17bhhhhlh 142 55 55:=
front93 [] (by decide +kernel)
theorem gT17bhhhhlh:Back rootT17 tT17bhhhhlh 52 2 3:=
back93 [] (by decide +kernel)
def tT17bhhhhh:Shape:= ⟨979771007352268800,57157827731187148800,89239978970065382400⟩
theorem fT17bhhhhh:Front rootT17 vT17 tT17bhhhhh 142 56 56:=
front93 [] (by decide +kernel)
theorem gT17bhhhhh:Back rootT17 tT17bhhhhh 52 2 2:=
back93 [] (by decide +kernel)
theorem checkT17 (ha:Ray a):PairCheck rootT17 vT17 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT17 143 58 z ≤ dot vT17 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 143 at hb
  change x.j + y.j ≤ 58 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT17a :x.j ≤ 29
    · exact pair fT17al gT17al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT17ah gT17ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT17b :x.j ≤ 29
    · by_cases hT17bl :x.j ≤ 15
      · by_cases hT17bll :x.j ≤ 8
        · exact pair fT17blll gT17blll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · exact pair fT17bllh gT17bllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT17blh gT17blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT17bh :x.j ≤ 43
      · exact pair fT17bhl gT17bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · by_cases hT17bhh :x.j ≤ 50
        · exact pair fT17bhhl gT17bhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · by_cases hT17bhhh :x.j ≤ 53
          · exact pair fT17bhhhl gT17bhhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
          · by_cases hT17bhhhh :x.j ≤ 55
            · by_cases hT17bhhhhl :x.j ≤ 54
              · by_cases hT17bhhhhll :x.b ≤ 116
                · exact pair fT17bhhhhlla gT17bhhhhlla hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
                · exact pair fT17bhhhhllb gT17bhhhhllb hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
              · exact pair fT17bhhhhlh gT17bhhhhlh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
            · exact pair fT17bhhhhh gT17bhhhhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT17:Packing rootT17 vT17:=
  ⟨checkT17 (Or.inl rfl),checkT17 (Or.inr (Or.inl rfl)),checkT17 (Or.inr (Or.inr rfl))⟩
def Yar:Pass86.Tag:=⟨rootT17,vT17,by decide,by decide,packT17⟩
end
end Koala6979.Solve12.Packs
