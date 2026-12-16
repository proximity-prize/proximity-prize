import ProximityPrize.SubmissionLower.Tray93_11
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
def vT171:Shape:= ⟨722190554768511590400,4314872876820180940800,52561144452636057600⟩
def rootT171:Shape:= ⟨153,58,18⟩
def tT171al:Shape:= ⟨12177185803092841412,134090439048665106071,197878673805188198400⟩
theorem fT171al:Front rootT171 vT171 tT171al 90 2 29:=
front93 [8,15] (by decide +kernel)
theorem gT171al:Back rootT171 tT171al 117 2 53:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,44,47,50] (by decide +kernel)
def tT171ah:Shape:= ⟨6446967820480750934,165014387914088908800,256376432562562022400⟩
theorem fT171ah:Front rootT171 vT171 tT171ah 90 30 56:=
front93 [43,50,53] (by decide +kernel)
theorem gT171ah:Back rootT171 tT171ah 152 2 28:=
back93 [5,8,10,12,14,15,17,19,22,25,26,27] (by decide +kernel)
def tT171blll:Shape:= ⟨12177185803092841412,81704175932211067483,116755834851302960189⟩
theorem fT171blll:Front rootT171 vT171 tT171blll 152 2 8:=
front93 [] (by decide +kernel)
theorem gT171blll:Back rootT171 tT171blll 62 2 52:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,43,46,47,48,49,50,51] (by decide +kernel)
def tT171bllh:Shape:= ⟨11460900703220025600,80289929747971084800,115014734994575712000⟩
theorem fT171bllh:Front rootT171 vT171 tT171bllh 152 9 15:=
front93 [] (by decide +kernel)
theorem gT171bllh:Back rootT171 tT171bllh 62 2 49:=
back93 [4,7,10,13,16,19,22,25,28,31,34,37,40,43,44,45,46,47,48] (by decide +kernel)
def tT171blh:Shape:= ⟨10028334830112153600,77455184991227465143,111532637479562419200⟩
theorem fT171blh:Front rootT171 vT171 tT171blh 152 16 29:=
front93 [] (by decide +kernel)
theorem gT171blh:Back rootT171 tT171blh 62 2 42:=
back93 [4,7,10,12,17,20,22,25,27,29,30,32,35,37,38,39,40,41] (by decide +kernel)
def tT171bhl:Shape:= ⟨6446967820480750934,70299431043500373334,105953624329315046400⟩
theorem fT171bhl:Front rootT171 vT171 tT171bhl 152 30 43:=
front93 [] (by decide +kernel)
theorem gT171bhl:Back rootT171 tT171bhl 62 2 28:=
back93 [5,8,10,12,14,15,17,19,20,21,22,23,24,25,26,27] (by decide +kernel)
def tT171bhhl:Shape:= ⟨2865873228782361600,67943483749477324800,105953624329315046400⟩
theorem fT171bhhl:Front rootT171 vT171 tT171bhhl 152 44 50:=
front93 [] (by decide +kernel)
theorem gT171bhhl:Back rootT171 tT171bhhl 62 2 14:=
back93 [5,8,11] (by decide +kernel)
def tT171bhhhl:Shape:= ⟨1433969331251712000,67943483749477324800,105953624329315046400⟩
theorem fT171bhhhl:Front rootT171 vT171 tT171bhhhl 152 51 53:=
front93 [] (by decide +kernel)
theorem gT171bhhhl:Back rootT171 tT171bhhhl 62 2 7:=
back93 [4,5,6] (by decide +kernel)
def tT171bhhhhlla:Shape:= ⟨979771007352268800,67943483749477324800,105953624329315046400⟩
theorem fT171bhhhhlla:Front rootT171 vT171 tT171bhhhhlla 121 54 54:=
front93 [] (by decide +kernel)
theorem gT171bhhhhlla:Back rootT171 tT171bhhhhlla 62 2 4:=
back93 [] (by decide +kernel)
def tT171bhhhhllb:Shape:= ⟨979771007352268800,34507950092777779200,54141323715641088000⟩
theorem fT171bhhhhllb:Front rootT171 vT171 tT171bhhhhllb 152 54 54:=
front93 [] (by decide +kernel)
theorem gT171bhhhhllb:Back rootT171 tT171bhhhhllb 31 2 4:=
back93 [] (by decide +kernel)
def tT171bhhhhlh:Shape:= ⟨979771007352268800,67943483749477324800,105953624329315046400⟩
theorem fT171bhhhhlh:Front rootT171 vT171 tT171bhhhhlh 152 55 55:=
front93 [] (by decide +kernel)
theorem gT171bhhhhlh:Back rootT171 tT171bhhhhlh 62 2 3:=
back93 [] (by decide +kernel)
def tT171bhhhhh:Shape:= ⟨979771007352268800,67943483749477324800,105953624329315046400⟩
theorem fT171bhhhhh:Front rootT171 vT171 tT171bhhhhh 152 56 56:=
front93 [] (by decide +kernel)
theorem gT171bhhhhh:Back rootT171 tT171bhhhhh 62 2 2:=
back93 [] (by decide +kernel)
theorem checkT171 (ha:Ray a):PairCheck rootT171 vT171 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT171 153 58 z ≤ dot vT171 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 153 at hb
  change x.j + y.j ≤ 58 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT171a :x.j ≤ 29
    · exact pair fT171al gT171al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT171ah gT171ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT171b :x.j ≤ 29
    · by_cases hT171bl :x.j ≤ 15
      · by_cases hT171bll :x.j ≤ 8
        · exact pair fT171blll gT171blll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · exact pair fT171bllh gT171bllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT171blh gT171blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT171bh :x.j ≤ 43
      · exact pair fT171bhl gT171bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · by_cases hT171bhh :x.j ≤ 50
        · exact pair fT171bhhl gT171bhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · by_cases hT171bhhh :x.j ≤ 53
          · exact pair fT171bhhhl gT171bhhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
          · by_cases hT171bhhhh :x.j ≤ 55
            · by_cases hT171bhhhhl :x.j ≤ 54
              · by_cases hT171bhhhhll :x.b ≤ 121
                · exact pair fT171bhhhhlla gT171bhhhhlla hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
                · exact pair fT171bhhhhllb gT171bhhhhllb hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
              · exact pair fT171bhhhhlh gT171bhhhhlh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
            · exact pair fT171bhhhhh gT171bhhhhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT171:Packing rootT171 vT171:=
  ⟨checkT171 (Or.inl rfl),checkT171 (Or.inr (Or.inl rfl)),checkT171 (Or.inr (Or.inr rfl))⟩
def Ygp:Pass86.Tag:=⟨rootT171,vT171,by decide,by decide,packT171⟩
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
def vT172:Shape:= ⟨549777436566799564800,3594926170612150272000,99886000406202777600⟩
def rootT172:Shape:= ⟨148,51,15⟩
def tT172al:Shape:= ⟨10744616949412290560,122671863029643468800,182836392981863500800⟩
theorem fT172al:Front rootT172 vT172 tT172al 90 2 25:=
front93 [7,13] (by decide +kernel)
theorem gT172al:Back rootT172 tT172al 108 2 49:=
back93 [4,5,6,7,10,13,16,19,22,25,28,31,34,37,38,39,40,41,42,43,44,45,46,48] (by decide +kernel)
def tT172ah:Shape:= ⟨5730710763630451200,156385863099456768000,243005516275162291200⟩
theorem fT172ah:Front rootT172 vT172 tT172ah 90 26 49:=
front93 [37,43] (by decide +kernel)
theorem gT172ah:Back rootT172 tT172ah 144 2 25:=
back93 [4,5,6,7,10,13,16,19,22,23,24] (by decide +kernel)
def tT172b:Shape:= ⟨10744616949412290560,74113072653078671360,106110712994594017280⟩
theorem fT172b:Front rootT172 vT172 tT172b 147 2 49:=
front93 [7,13,25,31,37,40,43,44,45,46] (by decide +kernel)
theorem gT172b:Back rootT172 tT172b 57 2 49:=
back93 [4,7,10,13,16,19,22,25,28,31,34,37,40,41,42,43,44,45,46,48] (by decide +kernel)
theorem checkT172 (ha:Ray a):PairCheck rootT172 vT172 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT172 148 51 z ≤ dot vT172 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 148 at hb
  change x.j + y.j ≤ 51 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT172a :x.j ≤ 25
    · exact pair fT172al gT172al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT172ah gT172ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fT172b gT172b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT172:Packing rootT172 vT172:=
  ⟨checkT172 (Or.inl rfl),checkT172 (Or.inr (Or.inl rfl)),checkT172 (Or.inr (Or.inr rfl))⟩
def Ygq:Pass86.Tag:=⟨rootT172,vT172,by decide,by decide,packT172⟩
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
def vT173:Shape:= ⟨695901692145312460800,3317003477499424204800,84078122207853772800⟩
def rootT173:Shape:= ⟨118,57,17⟩
def tT173al:Shape:= ⟨12177185803092841412,115993366335708256377,168329101526072217600⟩
theorem fT173al:Front rootT173 vT173 tT173al 90 2 28:=
front93 [8,15,22] (by decide +kernel)
theorem gT173al:Back rootT173 tT173al 98 2 52:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,43,44,45,46,47,48,49,50,51] (by decide +kernel)
def tT173ah:Shape:= ⟨6446967820480750934,127264591850073292800,197878673805188198400⟩
theorem fT173ah:Front rootT173 vT173 tT173ah 90 29 55:=
front93 [35,42,49] (by decide +kernel)
theorem gT173ah:Back rootT173 tT173ah 117 2 28:=
back93 [5,8,10,12,14,15,17,19,22,25,26,27] (by decide +kernel)
def tT173b:Shape:= ⟨12177185803092841412,74395606915167292236,105763277025504623436⟩
theorem fT173b:Front rootT173 vT173 tT173b 117 2 55:=
front93 [8,15,28,35,42,46,49,50,51,52] (by decide +kernel)
theorem gT173b:Back rootT173 tT173b 27 2 55:=
back93 [5,8,15,28,35,42,46,49,50,51,52,54] (by decide +kernel)
theorem checkT173 (ha:Ray a):PairCheck rootT173 vT173 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT173 118 57 z ≤ dot vT173 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 118 at hb
  change x.j + y.j ≤ 57 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT173a :x.j ≤ 28
    · exact pair fT173al gT173al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT173ah gT173ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fT173b gT173b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT173:Packing rootT173 vT173:=
  ⟨checkT173 (Or.inl rfl),checkT173 (Or.inr (Or.inl rfl)),checkT173 (Or.inr (Or.inr rfl))⟩
def Ygr:Pass86.Tag:=⟨rootT173,vT173,by decide,by decide,packT173⟩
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
def vT174:Shape:= ⟨695901692145312460800,3419491347856388966400,86054106982647398400⟩
def rootT174:Shape:= ⟨122,57,17⟩
def tT174al:Shape:= ⟨12177185803092841412,117898321358124766871,171194283008003843012⟩
theorem fT174al:Front rootT174 vT174 tT174al 90 2 28:=
front93 [8,15] (by decide +kernel)
theorem gT174al:Back rootT174 tT174al 100 2 52:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,43,44,45,46,47,48,49,50,51] (by decide +kernel)
def tT174ah:Shape:= ⟨6446967820480750934,131578854257389363200,204564131948888064000⟩
theorem fT174ah:Front rootT174 vT174 tT174ah 90 29 55:=
front93 [35,42,49] (by decide +kernel)
theorem gT174ah:Back rootT174 tT174ah 121 2 28:=
back93 [5,8,10,12,14,15,17,19,22,25,26,27] (by decide +kernel)
def tT174b:Shape:= ⟨12177185803092841412,74395606915167292236,105763277025504623436⟩
theorem fT174b:Front rootT174 vT174 tT174b 121 2 55:=
front93 [8,15,28,35,42,46,49,50,51,52] (by decide +kernel)
theorem gT174b:Back rootT174 tT174b 31 2 55:=
back93 [5,8,15,28,35,42,46,49,50,51,52,54] (by decide +kernel)
theorem checkT174 (ha:Ray a):PairCheck rootT174 vT174 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT174 122 57 z ≤ dot vT174 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 122 at hb
  change x.j + y.j ≤ 57 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT174a :x.j ≤ 28
    · exact pair fT174al gT174al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT174ah gT174ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fT174b gT174b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT174:Packing rootT174 vT174:=
  ⟨checkT174 (Or.inl rfl),checkT174 (Or.inr (Or.inl rfl)),checkT174 (Or.inr (Or.inr rfl))⟩
def Ygs:Pass86.Tag:=⟨rootT174,vT174,by decide,by decide,packT174⟩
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
def vT175:Shape:= ⟨527242948267907174400,3589315200964735488000,75754274591771596800⟩
def rootT175:Shape:= ⟨151,50,15⟩
def tT175al:Shape:= ⟨10744616949412290560,124576129318920519680,186179122053713433600⟩
theorem fT175al:Front rootT175 vT175 tT175al 90 2 25:=
front93 [7,13] (by decide +kernel)
theorem gT175al:Back rootT175 tT175al 110 2 48:=
back93 [4,5,6,7,10,13,16,19,22,25,28,31,34,37,38,39,40,41,42,43,44,45,46] (by decide +kernel)
def tT175ah:Shape:= ⟨5730710763630451200,156385863099456768000,243005516275162291200⟩
theorem fT175ah:Front rootT175 vT175 tT175ah 90 26 48:=
front93 [37,43] (by decide +kernel)
theorem gT175ah:Back rootT175 tT175ah 144 2 24:=
back93 [4,5,6,7,10,13,16,19,22,23] (by decide +kernel)
def tT175bl:Shape:= ⟨10744616949412290560,76969472086994247680,110408485357589043200⟩
theorem fT175bl:Front rootT175 vT175 tT175bl 150 2 25:=
front93 [7,13] (by decide +kernel)
theorem gT175bl:Back rootT175 tT175bl 60 2 48:=
back93 [4,7,10,13,16,19,22,25,28,31,34,37,40,41,42,43,44,45,46] (by decide +kernel)
def tT175bh:Shape:= ⟨5730710763630451200,66945516283962163200,102610895257465113600⟩
theorem fT175bh:Front rootT175 vT175 tT175bh 150 26 48:=
front93 [37,43,44,45,46] (by decide +kernel)
theorem gT175bh:Back rootT175 tT175bh 60 2 24:=
back93 [4,5,6,7,10,13,16,17,18,19,20,21,22,23] (by decide +kernel)
theorem checkT175 (ha:Ray a):PairCheck rootT175 vT175 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT175 151 50 z ≤ dot vT175 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 151 at hb
  change x.j + y.j ≤ 50 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT175a :x.j ≤ 25
    · exact pair fT175al gT175al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT175ah gT175ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT175b :x.j ≤ 25
    · exact pair fT175bl gT175bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT175bh gT175bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT175:Packing rootT175 vT175:=
  ⟨checkT175 (Or.inl rfl),checkT175 (Or.inr (Or.inl rfl)),checkT175 (Or.inr (Or.inr rfl))⟩
def Ygt:Pass86.Tag:=⟨rootT175,vT175,by decide,by decide,packT175⟩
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
def vT176:Shape:= ⟨670502023064976384000,3910972893482837606400,72197502884106393600⟩
def rootT176:Shape:= ⟨144,56,17⟩
def tT176al:Shape:= ⟨12177185803092841412,128375573981415574589,187850486589638400000⟩
theorem fT176al:Front rootT176 vT176 tT176al 90 2 28:=
front93 [8,15] (by decide +kernel)
theorem gT176al:Back rootT176 tT176al 111 2 52:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,43,44,45,46,47,48,49,50,51] (by decide +kernel)
def tT176ah:Shape:= ⟨6446967820480750934,155307297497627750400,241334151739237324800⟩
theorem fT176ah:Front rootT176 vT176 tT176ah 90 29 54:=
front93 [41,48] (by decide +kernel)
theorem gT176ah:Back rootT176 tT176ah 143 2 27:=
back93 [5,8,11,14,16,18,20,21,23,24,26] (by decide +kernel)
def tT176bl:Shape:= ⟨12177185803092841412,74395606915167292236,105763277025504623436⟩
theorem fT176bl:Front rootT176 vT176 tT176bl 143 2 28:=
front93 [8,15] (by decide +kernel)
theorem gT176bl:Back rootT176 tT176bl 53 2 54:=
back93 [5,8,10,12,15,19,22,28,32,35,41,43,45,47,48,50,51] (by decide +kernel)
def tT176bh:Shape:= ⟨6446967820480750934,61747795436809864534,90911343505990348800⟩
theorem fT176bh:Front rootT176 vT176 tT176bh 143 29 54:=
front93 [41,48,50,51] (by decide +kernel)
theorem gT176bh:Back rootT176 tT176bh 53 2 27:=
back93 [5,8,11,14,16,18,20,21,23,24,26] (by decide +kernel)
theorem checkT176 (ha:Ray a):PairCheck rootT176 vT176 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT176 144 56 z ≤ dot vT176 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 144 at hb
  change x.j + y.j ≤ 56 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT176a :x.j ≤ 28
    · exact pair fT176al gT176al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT176ah gT176ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT176b :x.j ≤ 28
    · exact pair fT176bl gT176bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT176bh gT176bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT176:Packing rootT176 vT176:=
  ⟨checkT176 (Or.inl rfl),checkT176 (Or.inr (Or.inl rfl)),checkT176 (Or.inr (Or.inr rfl))⟩
def Ygu:Pass86.Tag:=⟨rootT176,vT176,by decide,by decide,packT176⟩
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
def vT177:Shape:= ⟨596723600080359014400,3219875516400961996800,65083959468775987200⟩
def rootT177:Shape:= ⟨125,53,16⟩
def tT177al:Shape:= ⟨11460900703220025600,114573308965604083200,166588002457393900800⟩
theorem fT177al:Front rootT177 vT177 tT177al 90 2 26:=
front93 [8,14] (by decide +kernel)
theorem gT177al:Back rootT177 tT177al 98 2 50:=
back93 [5,8,11,14,17,20,23,26,29,32,35,38,41,44,47] (by decide +kernel)
def tT177ah:Shape:= ⟨5730710763630451200,134814551062876416000,209578225556662963200⟩
theorem fT177ah:Front rootT177 vT177 tT177ah 90 27 51:=
front93 [33,39,45] (by decide +kernel)
theorem gT177ah:Back rootT177 tT177ah 124 2 26:=
back93 [5,8,11,14,17,20,23] (by decide +kernel)
def tT177bl:Shape:= ⟨11460900703220025600,70125259891088832000,99723819503891059200⟩
theorem fT177bl:Front rootT177 vT177 tT177bl 124 2 26:=
front93 [8,14] (by decide +kernel)
theorem gT177bl:Back rootT177 tT177bl 34 2 51:=
back93 [5,8,14,26,33,39,42,45,47,48] (by decide +kernel)
def tT177bh:Shape:= ⟨5730710763630451200,42256646408782003200,60975530528295206400⟩
theorem fT177bh:Front rootT177 vT177 tT177bh 124 27 51:=
front93 [39,45] (by decide +kernel)
theorem gT177bh:Back rootT177 tT177bh 34 2 26:=
back93 [5,8,11,14,17,20,23] (by decide +kernel)
theorem checkT177 (ha:Ray a):PairCheck rootT177 vT177 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT177 125 53 z ≤ dot vT177 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 125 at hb
  change x.j + y.j ≤ 53 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT177a :x.j ≤ 26
    · exact pair fT177al gT177al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT177ah gT177ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT177b :x.j ≤ 26
    · exact pair fT177bl gT177bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT177bh gT177bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT177:Packing rootT177 vT177:=
  ⟨checkT177 (Or.inl rfl),checkT177 (Or.inr (Or.inl rfl)),checkT177 (Or.inr (Or.inr rfl))⟩
def Ygv:Pass86.Tag:=⟨rootT177,vT177,by decide,by decide,packT177⟩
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
def vT178:Shape:= ⟨775410476692817203200,4307051243852139110400,97910015631409152000⟩
def rootT178:Shape:= ⟨147,60,18⟩
def tT178al:Shape:= ⟨12893472024686557867,133605713982686941867,194535944733338265600⟩
theorem fT178al:Front rootT178 vT178 tT178al 90 2 30:=
front93 [9,16] (by decide +kernel)
theorem gT178al:Back rootT178 tT178al 115 2 54:=
back93 [5,8,10,12,14,15,17,19,22,25,28,32,35,38,41,43,45,47,48,50,51,53] (by decide +kernel)
def tT178ah:Shape:= ⟨6446967820480750934,158542994303114803200,246348245347012224000⟩
theorem fT178ah:Front rootT178 vT178 tT178ah 90 31 58:=
front93 [44,51] (by decide +kernel)
theorem gT178ah:Back rootT178 tT178ah 146 2 29:=
back93 [5,8,10,12,14,15,17,19,22,26] (by decide +kernel)
def tT178b:Shape:= ⟨12893472024686557867,78665341832096494934,111802695877152486400⟩
theorem fT178b:Front rootT178 vT178 tT178b 146 2 58:=
front93 [9,16,30,37,44,48,51,53,55] (by decide +kernel)
theorem gT178b:Back rootT178 tT178b 56 2 58:=
back93 [5,7,9,13,16,20,23,27,30,34,37,41,44,46,48,50,51,53,55,57] (by decide +kernel)
theorem checkT178 (ha:Ray a):PairCheck rootT178 vT178 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT178 147 60 z ≤ dot vT178 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 147 at hb
  change x.j + y.j ≤ 60 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT178a :x.j ≤ 30
    · exact pair fT178al gT178al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT178ah gT178ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fT178b gT178b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT178:Packing rootT178 vT178:=
  ⟨checkT178 (Or.inl rfl),checkT178 (Or.inr (Or.inl rfl)),checkT178 (Or.inr (Or.inr rfl))⟩
def Ygw:Pass86.Tag:=⟨rootT178,vT178,by decide,by decide,packT178⟩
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
def vT179:Shape:= ⟨695901692145312460800,3855064796873489203200,94452042275520307200⟩
def rootT179:Shape:= ⟨139,57,17⟩
def tT179al:Shape:= ⟨12177185803092841412,125518141447790808848,182836392981863500800⟩
theorem fT179al:Front rootT179 vT179 tT179al 90 2 28:=
front93 [8,15] (by decide +kernel)
theorem gT179al:Back rootT179 tT179al 108 2 52:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,43,44,45,46,47,48,49,50,51] (by decide +kernel)
def tT179ah:Shape:= ⟨6446967820480750934,149914469488482662400,232977329059612492800⟩
theorem fT179ah:Front rootT179 vT179 tT179ah 90 29 55:=
front93 [35,42,49] (by decide +kernel)
theorem gT179ah:Back rootT179 tT179ah 138 2 28:=
back93 [5,8,10,12,14,15,17,19,22,25,26,27] (by decide +kernel)
def tT179b:Shape:= ⟨12177185803092841412,74395606915167292236,105763277025504623436⟩
theorem fT179b:Front rootT179 vT179 tT179b 138 2 55:=
front93 [8,15,28,35,42,46,49,50,51,52] (by decide +kernel)
theorem gT179b:Back rootT179 tT179b 48 2 55:=
back93 [5,8,12,15,22,28,35,39,42,46,49,50,51,52,54] (by decide +kernel)
theorem checkT179 (ha:Ray a):PairCheck rootT179 vT179 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT179 139 57 z ≤ dot vT179 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 139 at hb
  change x.j + y.j ≤ 57 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT179a :x.j ≤ 28
    · exact pair fT179al gT179al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT179ah gT179ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fT179b gT179b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT179:Packing rootT179 vT179:=
  ⟨checkT179 (Or.inl rfl),checkT179 (Or.inr (Or.inl rfl)),checkT179 (Or.inr (Or.inr rfl))⟩
def Ygx:Pass86.Tag:=⟨rootT179,vT179,by decide,by decide,packT179⟩
end
end Koala6979.Solve12.Packs
