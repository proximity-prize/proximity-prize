import ProximityPrize.SubmissionBinaryLower.TAsymJet70
import ProximityPrize.SubmissionBinaryLower.TwoBand69
set_option Elab.async false
set_option linter.all false
section
section
set_option maxHeartbeats 3200000
set_option maxRecDepth 5200
namespace ProximityPrize.SubmissionBinaryLower.Fq
open Polynomial ubl
local notation (priority:=high) "X" => Polynomial.X
local notation "emb" => (algebraMap BF64 Fld)
section
def uvw:List BF64:=[iU 15106501456131604877,iU 16495366075478174036,iU 6968005807143142718,iU 6599959795977431681]
def uth:List BF64:=[iU 955542819736927190,iU 4208519503648908298,iU 13021120317473202487,iU 9281985181368909573,iU 12352434683252023807,iU 7747691223880749925,iU 16575778242268773647,iU 18064842067500897013,iU 14562687645878116690,iU 9703962476141050970,iU 854866226662789113,iU 3242185458614496027,iU 8483308108332748046,iU 16496163080682504988,iU 7171768176953493829,iU 6853309722230355048,iU 758289552086356379,iU 1]
private lemma mlA:aou=plus uvw (shift 4 uth):=by decide+kernel
lemma hSU:jF=linear emb uvw+(linear emb uth)^(2^4):=by
 have t:=bzq (φ:=C) 21 le_rfl (X:Fld[X])
 rw[by2,mlA,afO,avk,upX] at t
 simpa only[linear,eval₂_C_X] using t.symm
end
end ProximityPrize.SubmissionBinaryLower.Fq
end
end
section
set_option maxHeartbeats 5500000
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.DE
open Fq Polynomial ubl lY Fl ubQ jZ
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "emb" => (algebraMap BF64 K)
attribute [local irreducible] jF
variable {D:kA}{s:pX D}{p q:K[X]}{R T:E}
def fmg(a b m:ℤ):Prop:=
 4*b+8<=a /\
 (116480<=a \/
  (14*a<=68*b/\2097152<=18*a+4*b) \/
  (59*a<=4194400+52*b/\239*a<=16777216+196*b/\48*m<=2097152+8*b+17*a /\
   (63*a<=4194304+268*b\/128*m<=4194304+65*a+12*b) /\
   (301*a<=20971520+236*b\/2560*m<=20971520+1923*a+52*b)) \/
  (a<=116480/\240*m<=2097152+130*a+12*b))
lemma lZj(A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
  (J e:K[X])(jn:J≠0)(en:e≠0)
  (gd:A.tA B=J^(2^2))(ed:B.den=e^(2^2))
  (num:2^2*J.natDegree=524288+B.den.natDegree)
  (G:Finset L):
  let U:=Kr (C A.eta) B.num B.den
  fmg U.natDegree B.den.natDegree (Sw (A.tA B) U G):=by
 intro U
 obtain⟨S,a,f,dy,sep,dz,bound⟩:=urb A B 2 J e jn en gd ed num G uvw uth 131072
  (by decide) (Kt emb uvw 3 (by decide) (by decide+kernel)) hSU
 change S.U.natDegree=U.natDegree at dy
 change B.den.natDegree=4*S.e.natDegree at dz
 change ∀ M:ℕ,Witness S M->Sw (A.tA B) U G<=(M:ℤ) at bound
 have t:S.U.natDegree=max (16*S.e.natDegree+8) (16*a.natDegree):=f.top
 unfold fmg
 let v:=S.U.natDegree-16*S.e.natDegree
 constructor
 ·omega
 by_cases wm:116480<=S.U.natDegree
 ·left;omega
 right
 by_cases lo:2097152<=18*S.U.natDegree+4*B.den.natDegree/\14*S.U.natDegree<=68*B.den.natDegree
 ·left;omega
 right
 have W:(linear emb uth).natDegree=131072:=
   Kt emb uth 17 (by decide) (by decide+kernel)
 have hn:(linear emb uth)≠0:=by intro hz;rw[hz,natDegree_zero] at W;omega
 let d:=S.e.natDegree
 let c:=S.U.natDegree/16
 let k:=c+2*d
 let u:=2*c+d
 have hv:S.U.natDegree=16*d+v:=by unfold v d;omega
 have cc:max d a.natDegree<=c:=by unfold c d;omega
 have pk:d+u<=c+k:=by unfold u k c;omega
 let M:=(131072+S.U.natDegree+k)/3
 have i:Pb S M:=by
  by_cases uu:u<v
  ·have ku:k<v:=by unfold u c at uu;unfold k c;omega
   have hu:v+u<131072:=by unfold u c;omega
   exact f.hWH (d:=d) rfl hv W hn cc 1 u k 3 M (by decide) (by decide)
    pk uu ku hu (.inl le_rfl) (by unfold M;omega) (by unfold k u;omega)
  exact f.f8r W c u k M cc (by unfold u c;omega)
   (by unfold u c at uu ⊢;omega) pk (by unfold u k c;omega) (by decide)
   (by unfold M;omega) (by unfold k u;omega)
 let y:=S.U.natDegree/16
 let l:=(4*y+12*d)/8
 let m:=(3*y+11*d)/8
 by_cases wg:S.U.natDegree<=M+l /\ S.U.natDegree<=M+m
 ·let j:=Sw (A.tA B) U G
  have wd:63*(S.U.natDegree:ℤ)<=4194304+268*(B.den.natDegree:ℤ) \/
      128*j<=4194304+65*(S.U.natDegree:ℤ)+12*(B.den.natDegree:ℤ):=by
   let g:=(y+3*d)/2
   let P:=y+g-d
   let h:=(131072+2*S.U.natDegree+g)/4
   by_cases wb:131072+g<2*v
   ·right
    have qa:Pb S h:=by
     apply f.hWH (d:=d) rfl hv W hn (by simpa only[y,c] using cc) 2 P g 4 h
     ·decide
     ·decide
     ·unfold P d at *;omega
     ·unfold P g y d v at *;omega
     ·unfold g y d v at *;omega
     ·unfold P g y d v at *;omega
     ·exact Or.inr wb
     ·unfold h;omega
     ·unfold P g d;omega
    have D:=bound _ (f.witness qa)
    unfold h g y d at D
    unfold j
    omega
   left
   unfold g y d v at wb
   omega
  have wf:301*(S.U.natDegree:ℤ)<=20971520+236*(B.den.natDegree:ℤ) \/
      2560*j<=20971520+1923*(S.U.natDegree:ℤ)+52*(B.den.natDegree:ℤ):=by
   let g:=(3*y+13*d)/10
   let h:=(131072+12*S.U.natDegree+g)/16
   by_cases z:M+g<S.U.natDegree
   ·right
    have wa:Witness S h:=by
     apply f.u7a W y (y+g-d) g 12 16 h
     ·unfold d;omega
     ·unfold y;omega
     ·intro b F O
      exact bWp f sep (f.witness i) z F O
     ·simpa only[y,c] using cc
     ·unfold h g y d;omega
     ·decide
     ·decide
     ·unfold h;omega
     ·unfold g;omega
    have D:=bound _ wa
    unfold h g y d at D
    unfold j
    omega
   left
   unfold M k c g y d at z
   omega
  have D:=bound _ (f.witness i)
  obtain⟨stop₁,stop₀⟩:=wg
  unfold M k c d at D stop₁ stop₀
  unfold l y d at stop₁
  unfold m y d at stop₀
  left
  exact⟨by omega,by omega,by omega,dy ▸ wd,dy ▸ wf⟩
 have V:max S.e.natDegree a.natDegree<=y:=by unfold y;omega
 let w:=(5*y+11*d)/6
 let x:=(131072+w+10*S.U.natDegree)/16
 have wj:Witness S x:=by
  apply f.u7a W y (y+w-d) w 10 16 x
  ·unfold d;omega
  ·unfold y;omega
  ·intro b F O
   by_cases wl:S.U.natDegree<=M+l
   ·have z:M+m<S.U.natDegree:=by omega
    let H:=(131072+m+10*S.U.natDegree)/14
    have wh:Witness S H:=by
     apply f.u7a W y (y+m-d) m 10 14 H
     ·unfold d;omega
     ·unfold y;omega
     ·intro a da ha
      exact bWp f sep (f.witness i) z da ha
     ·exact V
     ·unfold H m y d;omega
     ·decide
     ·decide
     ·unfold H;omega
     ·unfold m;omega
    exact bWp f sep wh (by unfold H m w M k c y at *;omega) F O
   let I:=(131072+l+11*S.U.natDegree)/16
   have wi:Witness S I:=by
    apply f.u7a W y (y+l-d) l 11 16 I
    ·unfold d;omega
    ·unfold y;omega
    ·intro a da ha
     exact bWp f sep (f.witness i) (by omega:M+l<S.U.natDegree) da ha
    ·exact V
    ·unfold I l y;omega
    ·decide
    ·decide
    ·unfold I;omega
    ·unfold l;omega
   exact bWp f sep wi (by unfold I l w y;omega) F O
  ·exact V
  ·unfold x w y;omega
  ·decide
  ·decide
  ·unfold x;omega
  ·unfold w;omega
 let n:=(6*y+10*d)/4
 let r:=(131072+n+9*S.U.natDegree)/16
 have z:x+n<S.U.natDegree:=by
  unfold x w n y
  omega
 have wc:Witness S r:=by
  apply f.u7a W y (y+n-d) n 9 16 r
  ·unfold d;omega
  ·unfold y;omega
  ·intro b F O
   exact bWp f sep wj z F O
  ·exact V
  ·unfold r n y;omega
  ·decide
  ·decide
  ·unfold r;omega
  ·unfold n;omega
 let o:=2*y+3*d
 by_cases we:S.U.natDegree<=r+o
 ·left
  have D:=bound _ wc
  unfold r n y d at D
  unfold r o n y d at we
  omega
 right
 let N:=(131072+o+8*S.U.natDegree)/15
 have wk:Witness S N:=by
  apply f.u7a W y (y+o-d) o 8 15 N
  ·unfold d;omega
  ·unfold y;omega
  ·intro b F O
   exact bWp f sep wc (by omega:r+o<S.U.natDegree) F O
  ·exact V
  ·unfold N o y;omega
  ·decide
  ·decide
  ·unfold N;omega
  ·unfold o;omega
 have D:=bound _ wk
 unfold N o y d at D
 omega
