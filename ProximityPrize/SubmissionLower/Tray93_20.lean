import ProximityPrize.SubmissionLower.Tray93_12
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
def vT180:Shape:= ⟨549777436566799564800,3435628662957567744000,96428027050313932800⟩
def rootT180:Shape:= ⟨141,51,15⟩
def tT180al:Shape:= ⟨10744616949412290560,119815463595727892480,177822299374088601600⟩
theorem fT180al:Front rootT180 vT180 tT180al 90 2 25:=
front93 [7,13] (by decide +kernel)
theorem gT180al:Back rootT180 tT180al 105 2 49:=
back93 [4,5,6,7,10,13,16,19,22,25,28,31,34,37,38,39,40,41,42,43,44,45,46,48] (by decide +kernel)
def tT180ah:Shape:= ⟨5730710763630451200,152071600692140697600,236320058131462425600⟩
theorem fT180ah:Front rootT180 vT180 tT180ah 90 26 49:=
front93 [31,37,43] (by decide +kernel)
theorem gT180ah:Back rootT180 tT180ah 140 2 25:=
back93 [4,5,6,7,10,13,16,19,22,23,24] (by decide +kernel)
def tT180b:Shape:= ⟨10744616949412290560,67448140640608993280,96082577480938956800⟩
theorem fT180b:Front rootT180 vT180 tT180b 140 2 49:=
front93 [7,13,25,31,37,40,43,44,45,46] (by decide +kernel)
theorem gT180b:Back rootT180 tT180b 50 2 49:=
back93 [4,7,10,13,16,19,22,25,28,31,34,37,40,41,42,43,44,45,46,48] (by decide +kernel)
theorem checkT180 (ha:Ray a):PairCheck rootT180 vT180 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT180 141 51 z ≤ dot vT180 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 141 at hb
  change x.j + y.j ≤ 51 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT180a :x.j ≤ 25
    · exact pair fT180al gT180al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT180ah gT180ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fT180b gT180b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT180:Packing rootT180 vT180:=
  ⟨checkT180 (Or.inl rfl),checkT180 (Or.inr (Or.inl rfl)),checkT180 (Or.inr (Or.inr rfl))⟩
def Ygy:Pass86.Tag:=⟨rootT180,vT180,by decide,by decide,packT180⟩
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
def vT181:Shape:= ⟨645546951002450534400,3961768124387368396800,51671951895287808000⟩
def rootT181:Shape:= ⟨149,55,17⟩
def tT181all:Shape:= ⟨9312054722513675816,104584209086565013662,156094560407064038400⟩
theorem fT181all:Front rootT181 vT181 tT181all 90 2 14:=
front93 [] (by decide +kernel)
theorem gT181all:Back rootT181 tT181all 92 2 39:=
back93 [4,5,6,8,9,11,14,16,20,23,25,28,30,32,33,35,37,38] (by decide +kernel)
def tT181alh:Shape:= ⟨9312054722513675816,123617865469050281354,189521851125563366400⟩
theorem fT181alh:Front rootT181 vT181 tT181alh 90 15 27:=
front93 [] (by decide +kernel)
theorem gT181alh:Back rootT181 tT181alh 112 2 40:=
back93 [4,5,6,8,9,11,14,16,19,21,23,24,26,29,31,32,33,34,35,36,38] (by decide +kernel)
def tT181ahl:Shape:= ⟨6446967820480750934,142364510275679539200,221277777308137728000⟩
theorem fT181ahl:Front rootT181 vT181 tT181ahl 90 28 40:=
front93 [] (by decide +kernel)
theorem gT181ahl:Back rootT181 tT181ahl 131 2 27:=
back93 [5,8,11,14,16,18,20,21,23,24,26] (by decide +kernel)
def tT181ahh:Shape:= ⟨2865873228782361600,160700125506772838400,249690974418862156800⟩
theorem fT181ahh:Front rootT181 vT181 tT181ahh 90 41 53:=
front93 [47] (by decide +kernel)
theorem gT181ahh:Back rootT181 tT181ahh 148 2 14:=
back93 [5,8,11] (by decide +kernel)
def tT181bllll:Shape:= ⟨11460900703220025600,76480665390456307200,109284371943151468800⟩
theorem fT181bllll:Front rootT181 vT181 tT181bllll 148 2 5:=
front93 [] (by decide +kernel)
theorem gT181bllll:Back rootT181 tT181bllll 58 2 48:=
back93 [4,7,10,13,16,19,22,25,28,31,34,37,40,43,44,45,46,47] (by decide +kernel)
def tT181blllh:Shape:= ⟨11460900703220025600,76480665390456307200,109284371943151468800⟩
theorem fT181blllh:Front rootT181 vT181 tT181blllh 148 6 8:=
front93 [] (by decide +kernel)
theorem gT181blllh:Back rootT181 tT181blllh 58 2 49:=
back93 [4,7,10,13,16,19,22,25,28,31,34,37,40,43,44,45,46,47,48] (by decide +kernel)
def tT181bllh:Shape:= ⟨10744616949412290560,75065205797717196800,107543303782259025920⟩
theorem fT181bllh:Front rootT181 vT181 tT181bllh 148 9 14:=
front93 [] (by decide +kernel)
theorem gT181bllh:Back rootT181 tT181bllh 58 2 46:=
back93 [4,7,10,13,16,19,22,24,27,30,35,38,41,44] (by decide +kernel)
def tT181blh:Shape:= ⟨9312054722513675816,72226993236340058585,104061292149180731077⟩
theorem fT181blh:Front rootT181 vT181 tT181blh 148 15 27:=
front93 [] (by decide +kernel)
theorem gT181blh:Back rootT181 tT181blh 58 2 40:=
back93 [4,6,8,9,11,14,16,19,21,26,29,31,34,35,36,38] (by decide +kernel)
def tT181bhl:Shape:= ⟨6446967820480750934,66498704107193480534,99268166185615180800⟩
theorem fT181bhl:Front rootT181 vT181 tT181bhl 148 28 40:=
front93 [] (by decide +kernel)
theorem gT181bhl:Back rootT181 tT181bhl 58 2 27:=
back93 [5,8,11,14,16,18,20,21,23,24,26] (by decide +kernel)
def tT181bhhl:Shape:= ⟨2865873228782361600,63629221342161254400,99268166185615180800⟩
theorem fT181bhhl:Front rootT181 vT181 tT181bhhl 148 41 47:=
front93 [] (by decide +kernel)
theorem gT181bhhl:Back rootT181 tT181bhhl 58 2 14:=
back93 [5,8,11] (by decide +kernel)
def tT181bhhhl:Shape:= ⟨1433969331251712000,63629221342161254400,99268166185615180800⟩
theorem fT181bhhhl:Front rootT181 vT181 tT181bhhhl 148 48 50:=
front93 [] (by decide +kernel)
theorem gT181bhhhl:Back rootT181 tT181bhhhl 58 2 7:=
back93 [4,5,6] (by decide +kernel)
def tT181bhhhhlla:Shape:= ⟨979771007352268800,63629221342161254400,99268166185615180800⟩
theorem fT181bhhhhlla:Front rootT181 vT181 tT181bhhhhlla 119 51 51:=
front93 [] (by decide +kernel)
theorem gT181bhhhhlla:Back rootT181 tT181bhhhhlla 58 2 4:=
back93 [] (by decide +kernel)
def tT181bhhhhllb:Shape:= ⟨979771007352268800,32350818889119744000,50798594643791155200⟩
theorem fT181bhhhhllb:Front rootT181 vT181 tT181bhhhhllb 148 51 51:=
front93 [] (by decide +kernel)
theorem gT181bhhhhllb:Back rootT181 tT181bhhhhllb 29 2 4:=
back93 [] (by decide +kernel)
def tT181bhhhhlh:Shape:= ⟨979771007352268800,63629221342161254400,99268166185615180800⟩
theorem fT181bhhhhlh:Front rootT181 vT181 tT181bhhhhlh 148 52 52:=
front93 [] (by decide +kernel)
theorem gT181bhhhhlh:Back rootT181 tT181bhhhhlh 58 2 3:=
back93 [] (by decide +kernel)
def tT181bhhhhh:Shape:= ⟨979771007352268800,63629221342161254400,99268166185615180800⟩
theorem fT181bhhhhh:Front rootT181 vT181 tT181bhhhhh 148 53 53:=
front93 [] (by decide +kernel)
theorem gT181bhhhhh:Back rootT181 tT181bhhhhh 58 2 2:=
back93 [] (by decide +kernel)
theorem checkT181 (ha:Ray a):PairCheck rootT181 vT181 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT181 149 55 z ≤ dot vT181 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 149 at hb
  change x.j + y.j ≤ 55 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT181a :x.j ≤ 27
    · by_cases hT181al :x.j ≤ 14
      · exact pair fT181all gT181all hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT181alh gT181alh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT181ah :x.j ≤ 40
      · exact pair fT181ahl gT181ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT181ahh gT181ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT181b :x.j ≤ 27
    · by_cases hT181bl :x.j ≤ 14
      · by_cases hT181bll :x.j ≤ 8
        · by_cases hT181blll :x.j ≤ 5
          · exact pair fT181bllll gT181bllll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
          · exact pair fT181blllh gT181blllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · exact pair fT181bllh gT181bllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT181blh gT181blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT181bh :x.j ≤ 40
      · exact pair fT181bhl gT181bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · by_cases hT181bhh :x.j ≤ 47
        · exact pair fT181bhhl gT181bhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · by_cases hT181bhhh :x.j ≤ 50
          · exact pair fT181bhhhl gT181bhhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
          · by_cases hT181bhhhh :x.j ≤ 52
            · by_cases hT181bhhhhl :x.j ≤ 51
              · by_cases hT181bhhhhll :x.b ≤ 119
                · exact pair fT181bhhhhlla gT181bhhhhlla hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
                · exact pair fT181bhhhhllb gT181bhhhhllb hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
              · exact pair fT181bhhhhlh gT181bhhhhlh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
            · exact pair fT181bhhhhh gT181bhhhhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT181:Packing rootT181 vT181:=
  ⟨checkT181 (Or.inl rfl),checkT181 (Or.inr (Or.inl rfl)),checkT181 (Or.inr (Or.inr rfl))⟩
def Ygz:Pass86.Tag:=⟨rootT181,vT181,by decide,by decide,packT181⟩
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
def vT182:Shape:= ⟨722190554768511590400,3739234870044644198400,46040399032082227200⟩
def rootT182:Shape:= ⟨131,58,18⟩
def tT182al:Shape:= ⟨12177185803092841412,123613186425374298353,179789827453798719248⟩
theorem fT182al:Front rootT182 vT182 tT182al 90 2 29:=
front93 [8,15] (by decide +kernel)
theorem gT182al:Back rootT182 tT182al 106 2 53:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,44,47,50] (by decide +kernel)
def tT182ah:Shape:= ⟨6446967820480750934,141285944673850521600,219606412772212761600⟩
theorem fT182ah:Front rootT182 vT182 tT182ah 90 30 56:=
front93 [36,43,50,53] (by decide +kernel)
theorem gT182ah:Back rootT182 tT182ah 130 2 28:=
back93 [5,8,10,12,14,15,17,19,22,25,26,27] (by decide +kernel)
def tT182bll:Shape:= ⟨12177185803092841412,74395606915167292236,105763277025504623436⟩
theorem fT182bll:Front rootT182 vT182 tT182bll 130 2 15:=
front93 [8] (by decide +kernel)
theorem gT182bll:Back rootT182 tT182bll 40 2 52:=
back93 [5,8,14,21,27,34,40,46,49,50,51] (by decide +kernel)
def tT182blh:Shape:= ⟨10028334830112153600,61582204858213346743,87644755305081940115⟩
theorem fT182blh:Front rootT182 vT182 tT182blh 130 16 29:=
front93 [] (by decide +kernel)
theorem gT182blh:Back rootT182 tT182blh 40 2 42:=
back93 [4,7,10,12,17,22,27,32,37,40,41] (by decide +kernel)
def tT182bh:Shape:= ⟨6446967820480750934,49395432893812462934,71311516616982869334⟩
theorem fT182bh:Front rootT182 vT182 tT182bh 130 30 56:=
front93 [43,50,53] (by decide +kernel)
theorem gT182bh:Back rootT182 tT182bh 40 2 28:=
back93 [5,8,10,12,14,15,17,19,22,23,24,25,26,27] (by decide +kernel)
theorem checkT182 (ha:Ray a):PairCheck rootT182 vT182 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT182 131 58 z ≤ dot vT182 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 131 at hb
  change x.j + y.j ≤ 58 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT182a :x.j ≤ 29
    · exact pair fT182al gT182al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT182ah gT182ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT182b :x.j ≤ 29
    · by_cases hT182bl :x.j ≤ 15
      · exact pair fT182bll gT182bll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT182blh gT182blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT182bh gT182bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT182:Packing rootT182 vT182:=
  ⟨checkT182 (Or.inl rfl),checkT182 (Or.inr (Or.inl rfl)),checkT182 (Or.inr (Or.inr rfl))⟩
def Yha:Pass86.Tag:=⟨rootT182,vT182,by decide,by decide,packT182⟩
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
def vT183:Shape:= ⟨722190554768511590400,3660738778211616460800,45151206474733977600⟩
def rootT183:Shape:= ⟨128,58,18⟩
def tT183al:Shape:= ⟨12177185803092841412,121708231402957787859,176924645971867093836⟩
theorem fT183al:Front rootT183 vT183 tT183al 90 2 29:=
front93 [8,15] (by decide +kernel)
theorem gT183al:Back rootT183 tT183al 104 2 53:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,44,47,50] (by decide +kernel)
def tT183ah:Shape:= ⟨6446967820480750934,138050247868363468800,214592319164437862400⟩
theorem fT183ah:Front rootT183 vT183 tT183ah 90 30 56:=
front93 [36,43,50,53] (by decide +kernel)
theorem gT183ah:Back rootT183 tT183ah 127 2 28:=
back93 [5,8,10,12,14,15,17,19,22,25,26,27] (by decide +kernel)
def tT183bll:Shape:= ⟨12177185803092841412,74395606915167292236,105763277025504623436⟩
theorem fT183bll:Front rootT183 vT183 tT183bll 127 2 15:=
front93 [8] (by decide +kernel)
theorem gT183bll:Back rootT183 tT183bll 37 2 51:=
back93 [5,8,14,26,33,39,45,48,50] (by decide +kernel)
def tT183blh:Shape:= ⟨10028334830112153600,61582204858213346743,87644755305081940115⟩
theorem fT183blh:Front rootT183 vT183 tT183blh 127 16 29:=
front93 [] (by decide +kernel)
theorem gT183blh:Back rootT183 tT183blh 37 2 42:=
back93 [4,7,12,17,22,27,32,37,40,41] (by decide +kernel)
def tT183bh:Shape:= ⟨6446967820480750934,46544887691582293334,67013743460101512534⟩
theorem fT183bh:Front rootT183 vT183 tT183bh 127 30 56:=
front93 [43,50,53] (by decide +kernel)
theorem gT183bh:Back rootT183 tT183bh 37 2 28:=
back93 [5,8,10,12,14,15,17,19,22,23,24,25,26,27] (by decide +kernel)
theorem checkT183 (ha:Ray a):PairCheck rootT183 vT183 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT183 128 58 z ≤ dot vT183 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 128 at hb
  change x.j + y.j ≤ 58 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT183a :x.j ≤ 29
    · exact pair fT183al gT183al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT183ah gT183ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT183b :x.j ≤ 29
    · by_cases hT183bl :x.j ≤ 15
      · exact pair fT183bll gT183bll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT183blh gT183blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT183bh gT183bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT183:Packing rootT183 vT183:=
  ⟨checkT183 (Or.inl rfl),checkT183 (Or.inr (Or.inl rfl)),checkT183 (Or.inr (Or.inr rfl))⟩
def Yhb:Pass86.Tag:=⟨rootT183,vT183,by decide,by decide,packT183⟩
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
def vT184:Shape:= ⟨645546951002450534400,3590776521083057356800,47225989108546560000⟩
def rootT184:Shape:= ⟨134,55,17⟩
def tT184all:Shape:= ⟨9312054722513675816,97922429352695169970,144395008655589273600⟩
theorem fT184all:Front rootT184 vT184 tT184all 90 2 14:=
front93 [] (by decide +kernel)
theorem gT184all:Back rootT184 tT184all 85 2 39:=
back93 [4,5,6,8,9,11,14,16,20,23,25,28,30,32,33,35,37,38] (by decide +kernel)
def tT184alh:Shape:= ⟨9312054722513675816,116004402916056174277,176150934838163635200⟩
theorem fT184alh:Front rootT184 vT184 tT184alh 90 15 27:=
front93 [] (by decide +kernel)
theorem gT184alh:Back rootT184 tT184alh 104 2 40:=
back93 [4,5,6,8,9,11,14,16,19,21,23,24,26,29,31,32,33,34,35,36,38] (by decide +kernel)
def tT184ahl:Shape:= ⟨6446967820480750934,134814551062876416000,209578225556662963200⟩
theorem fT184ahl:Front rootT184 vT184 tT184ahl 90 28 40:=
front93 [34] (by decide +kernel)
theorem gT184ahl:Back rootT184 tT184ahl 124 2 27:=
back93 [5,8,11,14,16,18,20,21,23,24,26] (by decide +kernel)
def tT184ahh:Shape:= ⟨2865873228782361600,144521641479337574400,224620506379987660800⟩
theorem fT184ahh:Front rootT184 vT184 tT184ahh 90 41 53:=
front93 [47] (by decide +kernel)
theorem gT184ahh:Back rootT184 tT184ahh 133 2 14:=
back93 [5,8,11] (by decide +kernel)
def tT184blll:Shape:= ⟨10744616949412290560,65854178338431262720,93684315578318653440⟩
theorem fT184blll:Front rootT184 vT184 tT184blll 133 2 8:=
front93 [] (by decide +kernel)
theorem gT184blll:Back rootT184 tT184blll 43 2 47:=
back93 [4,7,10,13,19,24,30,33,36,39,42,44,45] (by decide +kernel)
def tT184bllh:Shape:= ⟨10744616949412290560,65854178338431262720,93684315578318653440⟩
theorem fT184bllh:Front rootT184 vT184 tT184bllh 133 9 14:=
front93 [] (by decide +kernel)
theorem gT184bllh:Back rootT184 tT184bllh 43 2 46:=
back93 [4,7,10,13,19,24,30,35,41,44] (by decide +kernel)
def tT184blh:Shape:= ⟨9312054722513675816,57951750949476107816,82572429418182912000⟩
theorem fT184blh:Front rootT184 vT184 tT184blh 133 15 27:=
front93 [] (by decide +kernel)
theorem gT184blh:Back rootT184 tT184blh 43 2 40:=
back93 [4,6,8,9,11,14,16,19,21,26,29,31,34,35,36,38] (by decide +kernel)
def tT184bhl:Shape:= ⟨6446967820480750934,52245978096042632534,75609289773864226134⟩
theorem fT184bhl:Front rootT184 vT184 tT184bhl 133 28 40:=
front93 [] (by decide +kernel)
theorem gT184bhl:Back rootT184 tT184bhl 43 2 27:=
back93 [5,8,11,14,16,18,20,21,23,24,26] (by decide +kernel)
def tT184bhh:Shape:= ⟨2865873228782361600,47450737314725990400,74197698146740684800⟩
theorem fT184bhh:Front rootT184 vT184 tT184bhh 133 41 53:=
front93 [47,50] (by decide +kernel)
theorem gT184bhh:Back rootT184 tT184bhh 43 2 14:=
back93 [5,8,11] (by decide +kernel)
theorem checkT184 (ha:Ray a):PairCheck rootT184 vT184 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT184 134 55 z ≤ dot vT184 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 134 at hb
  change x.j + y.j ≤ 55 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT184a :x.j ≤ 27
    · by_cases hT184al :x.j ≤ 14
      · exact pair fT184all gT184all hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT184alh gT184alh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT184ah :x.j ≤ 40
      · exact pair fT184ahl gT184ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT184ahh gT184ahh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT184b :x.j ≤ 27
    · by_cases hT184bl :x.j ≤ 14
      · by_cases hT184bll :x.j ≤ 8
        · exact pair fT184blll gT184blll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · exact pair fT184bllh gT184bllh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT184blh gT184blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hT184bh :x.j ≤ 40
      · exact pair fT184bhl gT184bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fT184bhh gT184bhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT184:Packing rootT184 vT184:=
  ⟨checkT184 (Or.inl rfl),checkT184 (Or.inr (Or.inl rfl)),checkT184 (Or.inr (Or.inr rfl))⟩
def Yhc:Pass86.Tag:=⟨rootT184,vT184,by decide,by decide,packT184⟩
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
def vT185:Shape:= ⟨670502023064976384000,3054942294054184857600,58760809766260070400⟩
def rootT185:Shape:= ⟨110,56,17⟩
def tT185al:Shape:= ⟨12177185803092841412,112183456290875235389,162598738562208966777⟩
theorem fT185al:Front rootT185 vT185 tT185al 90 2 28:=
front93 [8,15,22] (by decide +kernel)
theorem gT185al:Back rootT185 tT185al 94 2 52:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,43,44,45,46,47,48,49,50,51] (by decide +kernel)
def tT185ah:Shape:= ⟨6446967820480750934,118636067035441152000,184507757517788467200⟩
theorem fT185ah:Front rootT185 vT185 tT185ah 90 29 54:=
front93 [35,41,45,48] (by decide +kernel)
theorem gT185ah:Back rootT185 tT185ah 109 2 27:=
back93 [5,8,11,14,16,18,20,21,23,24,26] (by decide +kernel)
def tT185bl:Shape:= ⟨12177185803092841412,74395606915167292236,105763277025504623436⟩
theorem fT185bl:Front rootT185 vT185 tT185bl 109 2 28:=
front93 [8,15] (by decide +kernel)
theorem gT185bl:Back rootT185 tT185bl 19 2 54:=
back93 [8,15,28,35,41,45,48,50,51] (by decide +kernel)
def tT185bh:Shape:= ⟨6446967820480750934,40198552722181188267,57445451334516838400⟩
theorem fT185bh:Front rootT185 vT185 tT185bh 109 29 54:=
front93 [41,48] (by decide +kernel)
theorem gT185bh:Back rootT185 tT185bh 19 2 27:=
back93 [5,8,14,18,21,24,26] (by decide +kernel)
theorem checkT185 (ha:Ray a):PairCheck rootT185 vT185 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT185 110 56 z ≤ dot vT185 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 110 at hb
  change x.j + y.j ≤ 56 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT185a :x.j ≤ 28
    · exact pair fT185al gT185al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT185ah gT185ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT185b :x.j ≤ 28
    · exact pair fT185bl gT185bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT185bh gT185bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT185:Packing rootT185 vT185:=
  ⟨checkT185 (Or.inl rfl),checkT185 (Or.inr (Or.inl rfl)),checkT185 (Or.inr (Or.inr rfl))⟩
def Yhd:Pass86.Tag:=⟨rootT185,vT185,by decide,by decide,packT185⟩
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
def vT186:Shape:= ⟨695901692145312460800,4239394310712107059200,101861985180996403200⟩
def rootT186:Shape:= ⟨154,57,17⟩
def tT186al:Shape:= ⟨12177185803092841412,133137961537456850824,196207309269263232000⟩
theorem fT186al:Front rootT186 vT186 tT186al 90 2 28:=
front93 [8,15] (by decide +kernel)
theorem gT186al:Back rootT186 tT186al 116 2 52:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,43,44,45,46,47,48,49,50,51] (by decide +kernel)
def tT186ah:Shape:= ⟨6446967820480750934,166092953515917926400,258047797098486988800⟩
theorem fT186ah:Front rootT186 vT186 tT186ah 90 29 55:=
front93 [35,42,49] (by decide +kernel)
theorem gT186ah:Back rootT186 tT186ah 153 2 28:=
back93 [5,8,10,12,14,15,17,19,22,25,26,27] (by decide +kernel)
def tT186b:Shape:= ⟨12177185803092841412,82656653443419322730,118188425592268772895⟩
theorem fT186b:Front rootT186 vT186 tT186b 153 2 55:=
front93 [8,15,28,35,42,46,49,50,51,52] (by decide +kernel)
theorem gT186b:Back rootT186 tT186b 63 2 55:=
back93 [5,8,10,12,15,19,22,25,28,32,35,37,39,41,42,44,46,47,48,49,50,51,52,54] (by decide +kernel)
theorem checkT186 (ha:Ray a):PairCheck rootT186 vT186 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT186 154 57 z ≤ dot vT186 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 154 at hb
  change x.j + y.j ≤ 57 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT186a :x.j ≤ 28
    · exact pair fT186al gT186al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT186ah gT186ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact pair fT186b gT186b hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT186:Packing rootT186 vT186:=
  ⟨checkT186 (Or.inl rfl),checkT186 (Or.inr (Or.inl rfl)),checkT186 (Or.inr (Or.inr rfl))⟩
def Yhe:Pass86.Tag:=⟨rootT186,vT186,by decide,by decide,packT186⟩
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
def vT187:Shape:= ⟨748578217221759283200,3807040040872045056000,66664746894404966400⟩
def rootT187:Shape:= ⟨131,59,18⟩
def tT187al:Shape:= ⟨12177185803092841412,123613186425374298353,179789827453798719248⟩
theorem fT187al:Front rootT187 vT187 tT187al 90 2 29:=
front93 [8,15] (by decide +kernel)
theorem gT187al:Back rootT187 tT187al 106 2 53:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,44,47,50] (by decide +kernel)
def tT187ah:Shape:= ⟨6446967820480750934,141285944673850521600,219606412772212761600⟩
theorem fT187ah:Front rootT187 vT187 tT187ah 90 30 57:=
front93 [36,43,50] (by decide +kernel)
theorem gT187ah:Back rootT187 tT187ah 130 2 29:=
back93 [5,8,10,12,14,15,17,19,22,26] (by decide +kernel)
def tT187bl:Shape:= ⟨12893472024686557867,78665341832096494934,111802695877152486400⟩
theorem fT187bl:Front rootT187 vT187 tT187bl 130 2 29:=
front93 [8,15] (by decide +kernel)
theorem gT187bl:Back rootT187 tT187bl 40 2 57:=
back93 [5,8,15,22,29,36,43,50,52,53,54] (by decide +kernel)
def tT187bh:Shape:= ⟨6446967820480750934,49395432893812462934,71311516616982869334⟩
theorem fT187bh:Front rootT187 vT187 tT187bh 130 30 57:=
front93 [43,50,52,54] (by decide +kernel)
theorem gT187bh:Back rootT187 tT187bh 40 2 29:=
back93 [5,8,10,12,14,15,17,19,22,23,24,26] (by decide +kernel)
theorem checkT187 (ha:Ray a):PairCheck rootT187 vT187 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT187 131 59 z ≤ dot vT187 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 131 at hb
  change x.j + y.j ≤ 59 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT187a :x.j ≤ 29
    · exact pair fT187al gT187al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT187ah gT187ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT187b :x.j ≤ 29
    · exact pair fT187bl gT187bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT187bh gT187bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT187:Packing rootT187 vT187:=
  ⟨checkT187 (Or.inl rfl),checkT187 (Or.inr (Or.inl rfl)),checkT187 (Or.inr (Or.inr rfl))⟩
def Yhf:Pass86.Tag:=⟨rootT187,vT187,by decide,by decide,packT187⟩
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
def vT188:Shape:= ⟨670502023064976384000,4162746599197147238400,76149471448178841600⟩
def rootT188:Shape:= ⟨154,56,17⟩
def tT188al:Shape:= ⟨12177185803092841412,133137961537456850824,196207309269263232000⟩
theorem fT188al:Front rootT188 vT188 tT188al 90 2 28:=
front93 [8,15] (by decide +kernel)
theorem gT188al:Back rootT188 tT188al 116 2 52:=
back93 [5,8,11,14,16,18,21,24,27,31,34,37,40,43,44,45,46,47,48,49,50,51] (by decide +kernel)
def tT188ah:Shape:= ⟨6446967820480750934,166092953515917926400,258047797098486988800⟩
theorem fT188ah:Front rootT188 vT188 tT188ah 90 29 54:=
front93 [41,48] (by decide +kernel)
theorem gT188ah:Back rootT188 tT188ah 153 2 27:=
back93 [5,8,11,14,16,18,20,21,23,24,26] (by decide +kernel)
def tT188bl:Shape:= ⟨12177185803092841412,82656653443419322730,118188425592268772895⟩
theorem fT188bl:Front rootT188 vT188 tT188bl 153 2 28:=
front93 [8,15] (by decide +kernel)
theorem gT188bl:Back rootT188 tT188bl 63 2 54:=
back93 [5,8,10,12,15,19,22,25,28,32,35,38,41,43,45,47,48,50,51] (by decide +kernel)
def tT188bh:Shape:= ⟨6446967820480750934,71249612777577096534,107624988865240012800⟩
theorem fT188bh:Front rootT188 vT188 tT188bh 153 29 54:=
front93 [41,45,48,50,51] (by decide +kernel)
theorem gT188bh:Back rootT188 tT188bh 63 2 27:=
back93 [5,8,11,14,16,18,20,21,23,24,26] (by decide +kernel)
theorem checkT188 (ha:Ray a):PairCheck rootT188 vT188 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootT188 154 56 z ≤ dot vT188 z):=by
      unfold Three
      decide +kernel
    exact (below hx hx.1.1 hx.1.2.1 ha).trans (test.atRay ha)
  intro y hy hb hj hle
  change x.b + y.b ≤ 154 at hb
  change x.j + y.j ≤ 56 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hT188a :x.j ≤ 28
    · exact pair fT188al gT188al hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT188ah gT188ah hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hT188b :x.j ≤ 28
    · exact pair fT188bl gT188bl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pair fT188bh gT188bh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packT188:Packing rootT188 vT188:=
  ⟨checkT188 (Or.inl rfl),checkT188 (Or.inr (Or.inl rfl)),checkT188 (Or.inr (Or.inr rfl))⟩
def Yhg:Pass86.Tag:=⟨rootT188,vT188,by decide,by decide,packT188⟩
end
end Koala6979.Solve12.Packs
