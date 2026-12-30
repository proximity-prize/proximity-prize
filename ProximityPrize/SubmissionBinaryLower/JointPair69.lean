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
def uvw:List BF64:=[elt 0xd1a5130963a5418d,elt 0xe4eb500ca8e7e954,elt 0x60b3545d0fa0453e,elt 0x5b97c47763182a81]
def uth:List BF64:=[elt 0xd42c521c2183bd6,elt 0x3a67aa30dd4be40a,elt 0xb4b44ff09c9ca137,elt 0x80d03c5829eeff05,elt 0xab6ca9e5fe73a1ff,elt 0x6b85541e7cd2d365,elt 0xe608fe7d36143d0f,elt 0xfab3362614ec92f5,elt 0xca190f41eb88e152,elt 0x86ab6675501b7c5a,elt 0xbdd184dcab6cff9,elt 0x2cfe8e7f2ca76b1b,elt 0x75bac3c72d5d4d0e,elt 0xe4ee24ebe4fe831c,elt 0x63873d28c6c38945,elt 0x5f1bd8e1c9457468,elt 0xa85fc547cff519b,elt 1]
private lemma uDJJ:row21=plus uvw (shift 4 uth):=by decide +kernel
lemma uBOG:Ndom=linear emb uvw+(linear emb uth)^(2^4):=by
 have t:=tower_eq (φ:=C) 21 le_rfl (X:Fld[X]);rw[tower_row,uDJJ,lplus,lshift,upX] at t;simpa only [linear,eval₂_C_X] using t.symm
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
def uAYe (a b m:ℤ) : Prop :=
 4*b+8<=a /\
 (116480<=a \/
  (14*a<=68*b /\ 2097152<=18*a+4*b) \/
  (59*a<=4194400+52*b /\ 239*a<=16777216+196*b /\ 48*m<=2097152+8*b+17*a /\
   (63*a<=4194304+268*b \/ 128*m<=4194304+65*a+12*b) /\
   (301*a<=20971520+236*b \/ 2560*m<=20971520+1923*a+52*b)) \/
  (a<=116480 /\ 240*m<=2097152+130*a+12*b))
lemma uCRO (A:NativeAlphaData s p q R T)(B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)(J e:K[X])(jn:J≠0)(en:e≠0)(gd:A.secondG B=J^(2^2))(ed:B.den=e^(2^2))(num:2^2*J.natDegree=524288+B.den.natDegree)(ae:Finset L):
  let U:=alphaY (C A.eta) B.num B.den
  uAYe U.natDegree B.den.natDegree (Mass (A.secondG B) U ae):=by
 intro U
 obtain ⟨S,a,f,dy,sep,dz,bound⟩:=urb A B 2 J e jn en gd ed num ae uvw uth 131072
  (by decide) (udv emb uvw 3 (by decide) (by decide +kernel)) uBOG
 change S.U.natDegree=U.natDegree at dy;change B.den.natDegree=4*S.e.natDegree at dz;change ∀ M:ℕ,Witness S M->Mass (A.secondG B) U ae<=(M:ℤ) at bound;have t:S.U.natDegree=max (16*S.e.natDegree+8) (16*a.natDegree):=f.top;unfold uAYe;let v:=S.U.natDegree-16*S.e.natDegree;constructor
 .omega
 by_cases big:116480<=S.U.natDegree
 .left;omega
 right
 by_cases lo:2097152<=18*S.U.natDegree+4*B.den.natDegree /\ 14*S.U.natDegree<=68*B.den.natDegree
 .left;omega
 right
 have l:(linear emb uth).natDegree=131072:=
   udv emb uth 17 (by decide) (by decide +kernel)
 have hn:(linear emb uth)≠0:=by intro hz;rw[hz,natDegree_zero] at l;omega
 let d:=S.e.natDegree;let c:=S.U.natDegree/16;let k:=c+2*d;let u:=2*c+d;have hv:S.U.natDegree=16*d+v:=by unfold v d;omega
 have cc:max d a.natDegree<=c:=by unfold c d;omega
 have pk:d+u<=c+k:=by unfold u k c;omega
 let M:=(131072+S.U.natDegree+k)/3
 have cut:Cut S M:=by
  by_cases uu:u<v
  .have ku:k<v:=by unfold u c at uu;unfold k c;omega
   have hu:v+u<131072:=by unfold u c;omega
   exact f.uDy9 (d:=d) rfl hv l hn cc 1 u k 3 M (by decide) (by decide)
    pk uu ku hu (.inl le_rfl) (by unfold M;omega) (by unfold k u;omega)
  exact f.asym70 l c u k M cc (by unfold u c;omega)
   (by unfold u c at uu ⊢;omega) pk (by unfold u k c;omega) (by decide)
   (by unfold M;omega) (by unfold k u;omega)
 let y:=S.U.natDegree/16;let i:=(4*y+12*d)/8;let m:=(3*y+11*d)/8
 by_cases ak:S.U.natDegree<=M+i /\ S.U.natDegree<=M+m
 .let j:=Mass (A.secondG B) U ae
  have ah : 63*(S.U.natDegree:ℤ)<=4194304+268*(B.den.natDegree:ℤ) \/
      128*j<=4194304+65*(S.U.natDegree:ℤ)+12*(B.den.natDegree:ℤ):=by
   let g:=(y+3*d)/2;let uₐ:=y+g-d;let h:=(131072+2*S.U.natDegree+g)/4
   by_cases af:131072+g<2*v
   .right
    have qa:Cut S h:=by
     apply f.uDy9 (d:=d) rfl hv l hn (by simpa only[y,c] using cc) 2 uₐ g 4 h
     .decide
     .decide
     .unfold uₐ d at *;omega
     .unfold uₐ g y d v at *;omega
     .unfold g y d v at *;omega
     .unfold uₐ g y d v at *;omega
     .exact Or.inr af
     .unfold h;omega
     .unfold uₐ g d;omega
    have pay:=bound _ (f.witness qa);unfold h g y d at pay;unfold j;omega
   left
   unfold g y d v at af;omega
  have aj : 301*(S.U.natDegree:ℤ)<=20971520+236*(B.den.natDegree:ℤ) \/
      2560*j<=20971520+1923*(S.U.natDegree:ℤ)+52*(B.den.natDegree:ℤ):=by
   let g:=(3*y+13*d)/10;let h:=(131072+12*S.U.natDegree+g)/16
   by_cases z:M+g<S.U.natDegree
   .right
    have wa:Witness S h:=by
     apply f.u7a l y (y+g-d) g 12 16 h
     .unfold d;omega
     .unfold y;omega
     .intro b db div
      exact uABo f sep (f.witness cut) z db div
     .simpa only[y,c] using cc
     .unfold h g y d;omega
     .decide
     .decide
     .unfold h;omega
     .unfold g;omega
    have pay:=bound _ wa;unfold h g y d at pay;unfold j;omega
   left
   unfold M k c g y d at z;omega
  have pay:=bound _ (f.witness cut);obtain ⟨stop₁,stop₀⟩:=ak;unfold M k c d at pay stop₁ stop₀;unfold i y d at stop₁;unfold m y d at stop₀
  left
  exact ⟨by omega,by omega,by omega,dy ▸ ah,dy ▸ aj⟩
 have ad:max S.e.natDegree a.natDegree<=y:=by unfold y;omega
 let w:=(5*y+11*d)/6;let x:=(131072+w+10*S.U.natDegree)/16
 have an:Witness S x:=by
  apply f.u7a l y (y+w-d) w 10 16 x
  .unfold d;omega
  .unfold y;omega
  .intro b db div
   by_cases ap:S.U.natDegree<=M+i
   .have z:M+m<S.U.natDegree:=by omega
    let aa:=(131072+m+10*S.U.natDegree)/14
    have al:Witness S aa:=by
     apply f.u7a l y (y+m-d) m 10 14 aa
     .unfold d;omega
     .unfold y;omega
     .intro a da ha
      exact uABo f sep (f.witness cut) z da ha
     .exact ad
     .unfold aa m y d;omega
     .decide
     .decide
     .unfold aa;omega
     .unfold m;omega
    exact uABo f sep al (by unfold aa m w M k c y at *;omega) db div
   let ab:=(131072+i+11*S.U.natDegree)/16
   have am:Witness S ab:=by
    apply f.u7a l y (y+i-d) i 11 16 ab
    .unfold d;omega
    .unfold y;omega
    .intro a da ha
     exact uABo f sep (f.witness cut) (by omega:M+i<S.U.natDegree) da ha
    .exact ad
    .unfold ab i y;omega
    .decide
    .decide
    .unfold ab;omega
    .unfold i;omega
   exact uABo f sep am (by unfold ab i w y;omega) db div
  .exact ad
  .unfold x w y;omega
  .decide
  .decide
  .unfold x;omega
  .unfold w;omega
 let n:=(6*y+10*d)/4;let r:=(131072+n+9*S.U.natDegree)/16
 have z:x+n<S.U.natDegree:=by
  unfold x w n y;omega
 have ag:Witness S r:=by
  apply f.u7a l y (y+n-d) n 9 16 r
  .unfold d;omega
  .unfold y;omega
  .intro b db div
   exact uABo f sep an z db div
  .exact ad
  .unfold r n y;omega
  .decide
  .decide
  .unfold r;omega
  .unfold n;omega
 let o:=2*y+3*d
 by_cases ai:S.U.natDegree<=r+o
 .left
  have pay:=bound _ ag;unfold r n y d at pay;unfold r o n y d at ai;omega
 right
 let ac:=(131072+o+8*S.U.natDegree)/15
 have ao:Witness S ac:=by
  apply f.u7a l y (y+o-d) o 8 15 ac
  .unfold d;omega
  .unfold y;omega
  .intro b db div
   exact uABo f sep ag (by omega : r+o<S.U.natDegree) db div
  .exact ad
  .unfold ac o y;omega
  .decide
  .decide
  .unfold ac;omega
  .unfold o;omega
 have pay:=bound _ ao;unfold ac o y d at pay;omega
end ProximityPrize.SubmissionBinaryLower.ucG
end
