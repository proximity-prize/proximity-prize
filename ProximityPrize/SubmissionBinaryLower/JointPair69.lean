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
def uvw : List BF64 := [elt 15106501456131604877, elt 16495366075478174036, elt 6968005807143142718, elt 6599959795977431681]
def uth : List BF64 := [elt 955542819736927190, elt 4208519503648908298, elt 13021120317473202487, elt 9281985181368909573, elt 12352434683252023807, elt 7747691223880749925, elt 16575778242268773647, elt 18064842067500897013, elt 14562687645878116690, elt 9703962476141050970, elt 854866226662789113, elt 3242185458614496027, elt 8483308108332748046, elt 16496163080682504988, elt 7171768176953493829, elt 6853309722230355048, elt 758289552086356379, elt 1]
private theorem uDJJ:row21=plus uvw (shift 4 uth):=by decide +kernel
theorem uBOG:Ndom=linear emb uvw+(linear emb uth)^(2^4):=by
 have t:=tower_eq (φ:=C) 21 le_rfl (X:Fld[X])
 rw[tower_row,uDJJ,lplus,lshift,upX] at t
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
attribute [local irreducible] Ndom
variable {D:ubN} {s:ubh D} {p q:K[X]} {R T:E}
def uAYe (heightU denZ m:ℤ) : Prop :=
 4*denZ+8<=heightU /\
 (116480<=heightU \/
  (14*heightU<=68*denZ /\ 2097152<=18*heightU+4*denZ) \/
  (59*heightU<=4194400+52*denZ /\ 239*heightU<=16777216+196*denZ /\ 48*m<=2097152+8*denZ+17*heightU /\
   (63*heightU<=4194304+268*denZ \/ 128*m<=4194304+65*heightU+12*denZ) /\
   (301*heightU<=20971520+236*denZ \/ 2560*m<=20971520+1923*heightU+52*denZ)) \/
  (heightU<=116480 /\ 240*m<=2097152+130*heightU+12*denZ))
theorem uCRO (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (J e:K[X]) (jn:J≠0) (en:e≠0)
  (gd:A.secondG B=J^(2^2)) (ed:B.den=e^(2^2))
  (num:2^2*J.natDegree=524288+B.den.natDegree)
  (sites:Finset L):
  let U:=alphaY (C A.eta) B.num B.den
  uAYe U.natDegree B.den.natDegree (Mass (A.secondG B) U sites):=by
 intro U
 obtain ⟨S,a,f,dy,sep,dz,bound⟩:=urb A B 2 J e jn en gd ed num sites uvw uth 131072
  (by decide) (udv emb uvw 3 (by decide) (by decide +kernel)) uBOG
 change S.U.natDegree=U.natDegree at dy
 change B.den.natDegree=4*S.e.natDegree at dz
 change ∀ M:ℕ,Witness S M->Mass (A.secondG B) U sites<=(M:ℤ) at bound
 have t:S.U.natDegree=max (16*S.e.natDegree+8) (16*a.natDegree):=f.top
 unfold uAYe
 let v:=S.U.natDegree-16*S.e.natDegree
 constructor
 .omega
 by_cases big:116480<=S.U.natDegree
 .left;omega
 right
 by_cases lo:2097152<=18*S.U.natDegree+4*B.den.natDegree /\ 14*S.U.natDegree<=68*B.den.natDegree
 .left;omega
 right
 have hd:(linear emb uth).natDegree=131072:=
   udv emb uth 17 (by decide) (by decide +kernel)
 have hn:(linear emb uth)≠0:=by intro hz;rw[hz,natDegree_zero] at hd;omega
 let d:=S.e.natDegree
 let c:=S.U.natDegree/16
 let k:=c+2*d
 let u:=2*c+d
 have hv:S.U.natDegree=16*d+v:=by unfold v d;omega
 have cc:max d a.natDegree<=c:=by unfold c d;omega
 have pk:d+u<=c+k:=by unfold u k c;omega
 let M:=(131072+S.U.natDegree+k)/3
 have cut:Cut S M:=by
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
 let k₀:=(3*y+11*d)/8
 by_cases stop:S.U.natDegree<=M+k₁ /\ S.U.natDegree<=M+k₀
 .let j:=Mass (A.secondG B) U sites
  have axis : 63*(S.U.natDegree:ℤ)<=4194304+268*(B.den.natDegree:ℤ) \/
      128*j<=4194304+65*(S.U.natDegree:ℤ)+12*(B.den.natDegree:ℤ):=by
   let kₐ:=(y+3*d)/2
   let uₐ:=y+kₐ-d
   let Wₐ:=(131072+2*S.U.natDegree+kₐ)/4
   by_cases wide:131072+kₐ<2*v
   .right
    have qa:Cut S Wₐ:=by
     apply f.uDy9 (d:=d) rfl hv hd hn (by simpa only[y,c] using cc) 2 uₐ kₐ 4 Wₐ
     .decide
     .decide
     .unfold uₐ d at *;omega
     .unfold uₐ kₐ y d v at *;omega
     .unfold kₐ y d v at *;omega
     .unfold uₐ kₐ y d v at *;omega
     .exact Or.inr wide
     .unfold Wₐ;omega
     .unfold uₐ kₐ d;omega
    have pay:=bound _ (f.witness qa)
    unfold Wₐ kₐ y d at pay
    unfold j
    omega
   left
   unfold kₐ y d v at wide
   omega
  have step : 301*(S.U.natDegree:ℤ)<=20971520+236*(B.den.natDegree:ℤ) \/
      2560*j<=20971520+1923*(S.U.natDegree:ℤ)+52*(B.den.natDegree:ℤ):=by
   let kₐ:=(3*y+13*d)/10
   let Wₐ:=(131072+12*S.U.natDegree+kₐ)/16
   by_cases room:M+kₐ<S.U.natDegree
   .right
    have wa:Witness S Wₐ:=by
     apply f.u7a hd y (y+kₐ-d) kₐ 12 16 Wₐ
     .unfold d;omega
     .unfold y;omega
     .intro b db div
      exact uABo f sep (f.witness cut) room db div
     .simpa only[y,c] using cc
     .unfold Wₐ kₐ y d;omega
     .decide
     .decide
     .unfold Wₐ;omega
     .unfold kₐ;omega
    have pay:=bound _ wa
    unfold Wₐ kₐ y d at pay
    unfold j
    omega
   left
   unfold M k c kₐ y d at room
   omega
  have pay:=bound _ (f.witness cut)
  obtain ⟨stop₁,stop₀⟩:=stop
  unfold M k c d at pay stop₁ stop₀
  unfold k₁ y d at stop₁
  unfold k₀ y d at stop₀
  left
  exact ⟨by omega,by omega,by omega,dy ▸ axis,dy ▸ step⟩
 have few:max S.e.natDegree a.natDegree<=y:=by unfold y;omega
 let k₃:=(5*y+11*d)/6
 let M₃:=(131072+k₃+10*S.U.natDegree)/16
 have w₃:Witness S M₃:=by
  apply f.u7a hd y (y+k₃-d) k₃ 10 16 M₃
  .unfold d;omega
  .unfold y;omega
  .intro b db div
   by_cases short:S.U.natDegree<=M+k₁
   .have room:M+k₀<S.U.natDegree:=by omega
    let M₀:=(131072+k₀+10*S.U.natDegree)/14
    have w₀:Witness S M₀:=by
     apply f.u7a hd y (y+k₀-d) k₀ 10 14 M₀
     .unfold d;omega
     .unfold y;omega
     .intro a da ha
      exact uABo f sep (f.witness cut) room da ha
     .exact few
     .unfold M₀ k₀ y d;omega
     .decide
     .decide
     .unfold M₀;omega
     .unfold k₀;omega
    exact uABo f sep w₀ (by unfold M₀ k₀ k₃ M k c y at *;omega) db div
   let M₁:=(131072+k₁+11*S.U.natDegree)/16
   have w₁:Witness S M₁:=by
    apply f.u7a hd y (y+k₁-d) k₁ 11 16 M₁
    .unfold d;omega
    .unfold y;omega
    .intro a da ha
     exact uABo f sep (f.witness cut) (by omega : M+k₁<S.U.natDegree) da ha
    .exact few
    .unfold M₁ k₁ y;omega
    .decide
    .decide
    .unfold M₁;omega
    .unfold k₁;omega
   exact uABo f sep w₁ (by unfold M₁ k₁ k₃ y;omega) db div
  .exact few
  .unfold M₃ k₃ y;omega
  .decide
  .decide
  .unfold M₃;omega
  .unfold k₃;omega
 let k₂:=(6*y+10*d)/4
 let M₂:=(131072+k₂+9*S.U.natDegree)/16
 have room:M₃+k₂<S.U.natDegree:=by
  unfold M₃ k₃ k₂ y
  omega
 have w₂:Witness S M₂:=by
  apply f.u7a hd y (y+k₂-d) k₂ 9 16 M₂
  .unfold d;omega
  .unfold y;omega
  .intro b db div
   exact uABo f sep w₃ room db div
  .exact few
  .unfold M₂ k₂ y;omega
  .decide
  .decide
  .unfold M₂;omega
  .unfold k₂;omega
 let k₄:=2*y+3*d
 by_cases full:S.U.natDegree<=M₂+k₄
 .left
  have pay:=bound _ w₂
  unfold M₂ k₂ y d at pay
  unfold M₂ k₄ k₂ y d at full
  omega
 right
 let M₄:=(131072+k₄+8*S.U.natDegree)/15
 have w₄:Witness S M₄:=by
  apply f.u7a hd y (y+k₄-d) k₄ 8 15 M₄
  .unfold d;omega
  .unfold y;omega
  .intro b db div
   exact uABo f sep w₂ (by omega : M₂+k₄<S.U.natDegree) db div
  .exact few
  .unfold M₄ k₄ y;omega
  .decide
  .decide
  .unfold M₄;omega
  .unfold k₄;omega
 have pay:=bound _ w₄
 unfold M₄ k₄ y d at pay
 omega
end ProximityPrize.SubmissionBinaryLower.ucG
end
