import ProximityPrize.SubmissionBinaryLower.TAsymJet70
import ProximityPrize.SubmissionBinaryLower.TwoBand69
import ProximityPrize.SubmissionBinaryLower.Root67
import ProximityPrize.SubmissionBinaryLower.JGrid53
set_option Elab.async false
set_option linter.all false
section
section
set_option maxHeartbeats 3200000
set_option maxRecDepth 5200
namespace ProximityPrize.SubmissionBinaryLower.ucw
open Polynomial ubl
local notation (priority := high) "X" => Polynomial.X
local notation "emb" => (algebraMap BF64 Fld)
section
def uvw:List BF64:=[HE 15106501456131604877,HE 16495366075478174036,HE 6968005807143142718,HE 6599959795977431681]
def uth:List BF64:=[HE 955542819736927190,HE 4208519503648908298,HE 13021120317473202487,HE 9281985181368909573,HE 12352434683252023807,HE 7747691223880749925,HE 16575778242268773647,HE 18064842067500897013,HE 14562687645878116690,HE 9703962476141050970,HE 854866226662789113,HE 3242185458614496027,HE 8483308108332748046,HE 16496163080682504988,HE 7171768176953493829,HE 6853309722230355048,HE 758289552086356379,HE 1]
private theorem K5:Ai1=plus uvw (shift 4 uth):=by decide+kernel
theorem M5j:LY=linear emb uvw+(linear emb uth)^(2^4):=by
 have t:=DnC (φ:=C) 21 le_rfl (X:Fld[X])
 rw[Dmq,K5,Agc,BXK,upX] at t
 simpa only [linear,eval₂_C_X] using t.symm
end
end ProximityPrize.SubmissionBinaryLower.ucw
end
end
section
set_option maxHeartbeats 5500000
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.ucG
open ucw Polynomial ubl ubY ucB ubQ ube
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "emb" => (algebraMap BF64 K)
attribute [local irreducible] LY
variable {D:Mt} {s:Ra D} {p q:K[X]} {R T:E}
def JiJ (heightU denZ m:ℤ):Prop:=
 4*denZ+8<=heightU/\
 (116480<=heightU \/
  (14*heightU<=68*denZ/\ 2097152<=18*heightU+4*denZ) \/
  (59*heightU<=4194400+52*denZ/\ 239*heightU<=16777216+196*denZ/\ 48*m<=2097152+8*denZ+17*heightU/\
   (63*heightU<=4194304+268*denZ \/128*m<=4194304+65*heightU+12*denZ)/\
   (301*heightU<=20971520+236*denZ \/2560*m<=20971520+1923*heightU+52*denZ)) \/
  (heightU<=116480/\ 240*m<=2097152+130*heightU+12*denZ))
theorem SNS (A:Ym s p q R T)
  (B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q)
  (J e:K[X]) (jn:J≠0) (en:e≠0)
  (gd:A.WT B=J^(2^2)) (ed:B.den=e^(2^2))
  (num:2^2*J.natDegree=524288+B.den.natDegree)
  (ON:Finset L):
  let U:=ACN (C A.eta) B.num B.den
  JiJ U.natDegree B.den.natDegree (AM7 (A.WT B) U ON):=by
 intro U
 obtain ⟨S,a,f,dy,sep,dz,bound⟩:=urb A B 2 J e jn en gd ed num ON uvw uth 131072
  (by decide) (udv emb uvw 3 (by decide) (by decide+kernel)) M5j
 change S.U.natDegree=U.natDegree at dy
 change B.den.natDegree=4*S.e.natDegree at dz
 change ∀ M:ℕ,Witness S M->AM7 (A.WT B) U ON<=(M:ℤ) at bound
 have t:S.U.natDegree=max (16*S.e.natDegree+8) (16*a.natDegree):=f.top
 unfold JiJ
 let v:=S.U.natDegree-16*S.e.natDegree
 constructor
 .omega
 by_cases Qm:116480<=S.U.natDegree
 .left;omega
 right
 by_cases lo:2097152<=18*S.U.natDegree+4*B.den.natDegree/\ 14*S.U.natDegree<=68*B.den.natDegree
 .left;omega
 right
 have hd:(linear emb uth).natDegree=131072:=
   udv emb uth 17 (by decide) (by decide+kernel)
 have hn:(linear emb uth)≠0:=by intro hz;rw[hz,natDegree_zero] at hd;omega
 let d:=S.e.natDegree
 let c:=S.U.natDegree/16
 let k:=c+2*d
 let u:=2*c+d
 have hv:S.U.natDegree=16*d+v:=by unfold v d;omega
 have cc:max d a.natDegree<=c:=by unfold c d;omega
 have pk:d+u<=c+k:=by unfold u k c;omega
 let M:=(131072+S.U.natDegree+k)/3
 have MG:Cut S M:=by
  by_cases uu:u<v
  .have ku:k<v:=by unfold u c at uu;unfold k c;omega
   have hu:v+u<131072:=by unfold u c;omega
   exact f.uDy9 (d:=d) rfl hv hd hn cc 1 u k 3 M (by decide) (by decide)
    pk uu ku hu (.inl le_rfl) (by unfold M;omega) (by unfold k u;omega)
  exact f.asym70 hd c u k M cc (by unfold u c;omega)
   (by unfold u c at uu ⊢;omega) pk (by unfold u k c;omega) (by decide)
   (by unfold M;omega) (by unfold k u;omega)
 let y:=S.U.natDegree/16
 let k₁:=(4*y+12*d)/8
 let Bs8:=(3*y+11*d)/8
 by_cases stop:S.U.natDegree<=M+k₁/\ S.U.natDegree<=M+Bs8
 .let j:=AM7 (A.WT B) U ON
  have ApB:63*(S.U.natDegree:ℤ)<=4194304+268*(B.den.natDegree:ℤ) \/
      128*j<=4194304+65*(S.U.natDegree:ℤ)+12*(B.den.natDegree:ℤ):=by
   let K2:=(y+3*d)/2
   let K4:=y+K2-d
   let K3:=(131072+2*S.U.natDegree+K2)/4
   by_cases Yw:131072+K2<2*v
   .right
    have qa:Cut S K3:=by
     apply f.uDy9 (d:=d) rfl hv hd hn (by simpa only[y,c] using cc) 2 K4 K2 4 K3
     .decide
     .decide
     .unfold K4 d at*;omega
     .unfold K4 K2 y d v at*;omega
     .unfold K2 y d v at*;omega
     .unfold K4 K2 y d v at*;omega
     .exact Or.inr Yw
     .unfold K3;omega
     .unfold K4 K2 d;omega
    have KX:=bound _ (f.witness qa)
    unfold K3 K2 y d at KX
    unfold j
    omega
   left
   unfold K2 y d v at Yw
   omega
  have step:301*(S.U.natDegree:ℤ)<=20971520+236*(B.den.natDegree:ℤ) \/
      2560*j<=20971520+1923*(S.U.natDegree:ℤ)+52*(B.den.natDegree:ℤ):=by
   let K2:=(3*y+13*d)/10
   let K3:=(131072+12*S.U.natDegree+K2)/16
   by_cases vK:M+K2<S.U.natDegree
   .right
    have wa:Witness S K3:=by
     apply f.u7a hd y (y+K2-d) K2 12 16 K3
     .unfold d;omega
     .unfold y;omega
     .intro b db div
      exact EgI f sep (f.witness MG) vK db div
     .simpa only[y,c] using cc
     .unfold K3 K2 y d;omega
     .decide
     .decide
     .unfold K3;omega
     .unfold K2;omega
    have KX:=bound _ wa
    unfold K3 K2 y d at KX
    unfold j
    omega
   left
   unfold M k c K2 y d at vK
   omega
  have KX:=bound _ (f.witness MG)
  obtain ⟨stop₁,stop₀⟩:=stop
  unfold M k c d at KX stop₁ stop₀
  unfold k₁ y d at stop₁
  unfold Bs8 y d at stop₀
  left
  exact ⟨by omega,by omega,by omega,dy ▸ ApB,dy ▸ step⟩
 have few:max S.e.natDegree a.natDegree<=y:=by unfold y;omega
 let DJc:=(5*y+11*d)/6
 let DcY:=(131072+DJc+10*S.U.natDegree)/16
 have Cfy:Witness S DcY:=by
  apply f.u7a hd y (y+DJc-d) DJc 10 16 DcY
  .unfold d;omega
  .unfold y;omega
  .intro b db div
   by_cases short:S.U.natDegree<=M+k₁
   .have vK:M+Bs8<S.U.natDegree:=by omega
    let ARP:=(131072+Bs8+10*S.U.natDegree)/14
    have AQi:Witness S ARP:=by
     apply f.u7a hd y (y+Bs8-d) Bs8 10 14 ARP
     .unfold d;omega
     .unfold y;omega
     .intro a da ha
      exact EgI f sep (f.witness MG) vK da ha
     .exact few
     .unfold ARP Bs8 y d;omega
     .decide
     .decide
     .unfold ARP;omega
     .unfold Bs8;omega
    exact EgI f sep AQi (by unfold ARP Bs8 DJc M k c y at*;omega) db div
   let BNg:=(131072+k₁+11*S.U.natDegree)/16
   have AzK:Witness S BNg:=by
    apply f.u7a hd y (y+k₁-d) k₁ 11 16 BNg
    .unfold d;omega
    .unfold y;omega
    .intro a da ha
     exact EgI f sep (f.witness MG) (by omega:M+k₁<S.U.natDegree) da ha
    .exact few
    .unfold BNg k₁ y;omega
    .decide
    .decide
    .unfold BNg;omega
    .unfold k₁;omega
   exact EgI f sep AzK (by unfold BNg k₁ DJc y;omega) db div
  .exact few
  .unfold DcY DJc y;omega
  .decide
  .decide
  .unfold DcY;omega
  .unfold DJc;omega
 let k₂:=(6*y+10*d)/4
 let BDx:=(131072+k₂+9*S.U.natDegree)/16
 have vK:DcY+k₂<S.U.natDegree:=by
  unfold DcY DJc k₂ y
  omega
 have CFP:Witness S BDx:=by
  apply f.u7a hd y (y+k₂-d) k₂ 9 16 BDx
  .unfold d;omega
  .unfold y;omega
  .intro b db div
   exact EgI f sep Cfy vK db div
  .exact few
  .unfold BDx k₂ y;omega
  .decide
  .decide
  .unfold BDx;omega
  .unfold k₂;omega
 let Cmh:=2*y+3*d
 by_cases full:S.U.natDegree<=BDx+Cmh
 .left
  have KX:=bound _ CFP
  unfold BDx k₂ y d at KX
  unfold BDx Cmh k₂ y d at full
  omega
 right
 let D3v:=(131072+Cmh+8*S.U.natDegree)/15
 have Ctw:Witness S D3v:=by
  apply f.u7a hd y (y+Cmh-d) Cmh 8 15 D3v
  .unfold d;omega
  .unfold y;omega
  .intro b db div
   exact EgI f sep CFP (by omega:BDx+Cmh<S.U.natDegree) db div
  .exact few
  .unfold D3v Cmh y;omega
  .decide
  .decide
  .unfold D3v;omega
  .unfold Cmh;omega
 have KX:=bound _ Ctw
 unfold D3v Cmh y d at KX
 omega
end ProximityPrize.SubmissionBinaryLower.ucG
end
