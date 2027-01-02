import ProximityPrize.SubmissionBinaryLower.Z45OuterExteriorJetCap1_6430
import ProximityPrize.SubmissionBinaryLower.TZH4New66
set_option linter.all false

set_option Elab.async false

local notation:max "Q0" h:max => (by clear * - h;omega)
local notation:max "Q1" h:max g:max => (by clear * - h g;omega)
local notation:max "Q2" h:max g:max i:max => (by clear * - h g i;omega)
local notation:max "Q3" h:max g:max i:max u:max v:max => (by clear * - h g i u v;omega)
local notation:max "Q4" h:max g:max i:max u:max => (by clear * - h g i u;omega)
local notation "oQ" => (by omega)
set_option Elab.async false
set_option linter.all false
private abbrev _2 {a b:Prop}(x:a)(y:b):=And.intro x y
private abbrev _q {a b c:Prop}(x:a)(y:b)(z:c):=And.intro x (And.intro y z)
private abbrev _8 {a b c d e f g h:Prop}(x1:a)(x2:b)(x3:c)(x4:d)(x5:e)(x6:f)(x7:g)(x8:h):=And.intro (And.intro (And.intro x1 x2) (And.intro x3 x4)) (And.intro (And.intro x5 x6) (And.intro x7 x8))
private abbrev _6 {a b c d e f g h j k l m n o p q:Prop}(x1:a)(x2:b)(x3:c)(x4:d)(x5:e)(x6:f)(x7:g)(x8:h)(r:j)(s:k)(t:l)(u:m)(v:n)(w:o)(x:p)(y:q):=_2 (_8 x1 x2 x3 x4 x5 x6 x7 x8) (_8 r s t u v w x y)
open ProximityPrize.SubmissionBinaryLower.ar2
namespace fKI
abbrev Wa:_F:=(_p (_s (_s (_n 1) lT) oI))
abbrev Wb:_F:=(_p (_s (_a (_s (_s (_m 2 oW) oD) (_m 4 oI)) (_m 3 lT)) qE))
abbrev Wc:_F:=(_p (_s (_n 1) oA))
abbrev Wd:_F:=(_p (_a oH (_m 8 rM)))
abbrev We:_F:=(_p (_a (_s (_s oD (_m 2 oH)) pR) oJ))
abbrev Wf:_F:=(_p (_g (_a (_s (_s oD (_m 2 oH)) pR) oJ)))
abbrev Wg:_F:=(_p (_s (_s (_a (_m 2 oJ) lT) (_m 4 oI)) oD))
abbrev Wh:_F:=(_p (_s (_a (_a (_s (_a (_m 4 oH) (_m 4 oJ)) (_m 2 oA)) (_m 5 lT)) (_n 2)) (_m 5 oD)))
abbrev Wi:_F:=(jQ (_p (_a oH (_m 24 rM))) (jQ (Bp (_p (_a (_m 8 rM) oH)) (Bp (_p (_s (_m (-8) rM) oH)) (_p (_s (_s oH (_m 3 pI)) (_n 1))))) (Bp (_p (_a (_m 16 rM) oH)) (Bp (_p (_s (_m (-16) rM) oH)) (_p (_s (_s oH (_m 3 pI)) (_n 1)))))))
abbrev Wj:_F:=(jQ (_p (_a oH (_m 24 rM))) (jQ (_p (_s (_a (_m 8 rM) oH) (_n 1))) (jQ (_p (_s (_s (_m (-8) rM) oH) (_n 1))) (jQ (_p (_s (_m 9 oH) (_m 8 (_a (_s oW oJ) oD)))) (_p (_s (_m 8 (_a (_s oW oJ) oD)) (_m 11 oH)))))))
abbrev Wk:_F:=(_p (_s (_s oJ oA) (_m 2 sZ)))
abbrev Wl:_F:=(_p (_g (_s (_s oJ oA) (_m 2 sZ))))
abbrev Wm:_F:=(jQ (_p (_s (_s (_a (_s (_s (_m 3 oJ) (_m 2 oH)) pR) (_m 2 lT)) (_m 3 oI)) (_n 1))) (_p (_s (_m 3 pI) oH)))
abbrev Wn:_F:=(jQ (_p (_g oI)) (Bp (_p (_s pR (_n 1))) (_p (_s (_n 1) pR))))
abbrev Wo:_F:=(_p (_a oW lT))
abbrev Wp:_F:=(_p (_a (_a (_a (_s rX (_m 8 oW)) (_m 4 oD)) (_n 34)) (_m 31 lT)))
abbrev Wq:_F:=(_p (_s oH (_n 128)))
abbrev Wr:_F:=(_p (_s (_a oW lT) (_m 3 oI)))
abbrev Ws:_F:=(_p (_s (_s (_s (_a (_m 3 oW) (_m 3 lT)) oJ) (_m 4 oI)) qE))
abbrev Wt:_F:=(_p (_s (_s (_a (_a rM oJ) (_m 2 lT)) oH) oA))
abbrev Wu:_F:=(jQ (_p (_g lT)) (_p (_g oA)))
abbrev Wv:_F:=(jQ (_p (_g oI)) (_p (_g oA)))
abbrev Ww:_F:=(jQ (_p (_a (_s (_a rM oW) oJ) oD)) (_p (_s (_a (_s rM oW) oJ) oD)))
abbrev Wx:_F:=(_p (_s (_a (_a oD (_m 2 oW)) (_m 3 lT)) (_m 3 oI)))
abbrev Wy:_F:=(jQ (_p (_s (_a (_a rM oJ) (_m 2 lT)) oA)) (_p (_a (_a rM oW) lT)))
abbrev Wz:_F:=(_p (_s (_a (_a oW oD) lT) oI))
abbrev WA:_F:=(jQ (_p (_g oI)) (_p (_s oJ (_n 2))))
abbrev WB:_F:=(jQ (_p (_g oA)) (jQ (_p (_s oJ (_n 3))) (_p (_s (_n 1) oJ))))
abbrev WC:_F:=(jQ (_p (_s oJ (_n 1))) (_p (_g oA)))
abbrev WD:_F:=(jQ (_p (_s rM oH)) (_p (_s oJ (_n 15))))
abbrev WE:_F:=(_p (_a (_s (_a oJ lT) oH) rM))
abbrev WF:_F:=(_p (_s (_a (_s oW oJ) oD) (_m 16 tR)))
abbrev WG:_F:=(_p (_g (_s (_a (_s oW oJ) oD) (_m 16 tR))))
abbrev WH:_F:=(_p (_s (_a (_n 1) (_m 2 Dl)) pR))
abbrev WI:_F:=(_p (_s (_n (-1)) (_a (_a (_a (_a (_a (_a (_a (_m 11 oW) (_m 11 oJ)) (_m (-19) oA)) (_m (-2) oD)) (_m (-11) oH)) (_m 25 lT)) (_m (-30) oI)) (_m 11 rM))))
abbrev WJ:_F:=(_p (_s (_n (-1)) (_a (_a (_a (_a (_a (_a (_a (_m 11 oW) (_m 11 oJ)) (_m (-22) oA)) (_m (-2) oD)) (_m (-11) oH)) (_m 23 lT)) (_m (-28) oI)) (_m 11 rM))))
abbrev WK:_F:=(_p (_s (_n (-1)) (_a (_a (_a (_a (_a (_a (_a (_m 152 oW) (_m 152 oJ)) (_m (-304) oA)) (_m (-28) oD)) (_m (-152) oH)) (_m 390 lT)) (_m (-368) oI)) (_m 152 rM))))
abbrev WL:_F:=(jQ (_p (_g oI)) (Bp (_p (_s oJ (_n 2))) (_p (_g oD))))
abbrev WM:_F:=(_p (_s (_n (-1)) (_a (_a (_a (_a (_a (_a (_a (_m 57 oW) (_m 57 oJ)) (_m (-15) oA)) (_m (-11) oD)) (_m (-57) oH)) (_m 129 lT)) (_m (-138) oI)) (_m 57 rM))))
abbrev WN:_F:=(jQ (_p (_a (_s rM oH) oJ)) (jQ (_p (_g lT)) (_p (_s oJ (_n 3)))))
abbrev WO:_F:=(_p (_s (_n (-1)) (_a (_a (_a (_a (_a (_a (_a (_a (_m 19 oW) (_m 21 oJ)) (_m 6 oA)) (_m (-3) oD)) (_m (-21) oH)) (_m 38 lT)) (_m (-49) oI)) (_m 21 rM)) (_m 1 rX))))
end fKI
open fKI
section ProofsTLongDeep69
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 1800000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D d:ℤ}{j l:ℕ}
private lemma wz(O:Site i b v k r e w)(Q:0<=a)(q:g%16=0)
  (u:(k-r+w)%2=0)(L:4∣d)(R:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (G:g=0)(A:w<=r+i)(zero:w<0 -> -w<=k)(P:v=1->2<=r/\w<=0/\(w<0->1-w<=k))(zl:-(k-r+w)<=d\/k-r+w<=d)(c:(i=1\/v=1)->e=0)(f:r=1->w=1->k<=1)(db:-64<=d)(S:512∣g)(U:64∣d)(V:64∣k-r+w):
  0<=16*k+16*r-32*e-3*w-16*g+32*i-45*v+16*d:=by
 rcases O with ⟨I,B,p,x,J,C,E,D,N,K,t⟩
 have m:i=0->r=1->w<=0:=by
  intro H M
  clear*-H M A f u t p x
  lia
 clear*-I B p x J C E D N K t u G A zero P zl c m
 have o:i=0/\v=0\/e=0:=by lia
 clear c
 subst g
 rcases zl with y|y
 ·rcases o with ⟨j,l⟩|s
  ·by_cases h:r=1<;>lia
  ·omega
 ·by_cases h:w<0
  ·rcases o with ⟨j,l⟩|s<;>lia
  ·rcases o with ⟨j,l⟩|s
   ·have T:e<=k:=by by_cases z:k=0<;>lia
    omega
   ·by_cases n:k<0
    ·have W:1<=w:=by omega
     lia
    ·omega
private lemma wA(J:Site i b v k r e w)(K:0<=a)(n:g%16=0)
  (T:(k-r+w)%2=0)(H:4∣d)(y:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (o:4<=g)(U:v=1->e=1)(P:g<=r)(A:2*g<=w+r\/2*g-i<=r)(O:5*g<=4*r\/2*g<=w+r)(wf:w<=r+i\/w=2*g+a-r)(W:w<=2*r+i)(db:-64<=d)(B:512∣g)(Q:64∣d)(R:64∣k-r+w):
  0<=16*k+16*r+6*e-3*w-16*g+32*i-45*v+16*d:=by
 rcases J with ⟨D,L,x,V,E,z,N,M,S,G,I⟩
 have p:0<=i:=Q0 D
 have q:0<=b:=Q0 x
 have s:0<=1-i-v:=Q0 E
 have t:0<=e:=Q0 z
 have C:0<=k+i:=Q0 G
 have u:0<=2*k-w-4*v+3*i-b:=Q0 I
 have j:0<=g+8*d:=Q1 y o
 have l:0<=g-512:=Q1 B o
 have m:0<=r-g:=by omega
 have c:0<=w+r-2*g\/0<=r+i-2*g:=by lia
 by_contra! f
 have h:0 <=-1-((16)*k+(16)*r+(6)*e+-3*w+-16*g+(32)*i+-45*v+(16)*d):=Q0 f
 obtain c|c:=c
 ·linarith only[h,p,j,l,q,m,c,s,t,u]
 ·linarith only[h,p,j,l,q,c,s,t,C,u]
private lemma wB(P:Site i b v k r e w)(Q:0<=a)(I:g%16=0)
  (V:(k-r+w)%2=0)(O:4∣d)(S:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (T:4<=g)(C:v=1->e=1)(y:k=r-w)(E:v=1->2<=r)(z:g-d<=r+i)(db:-64<=d)(s:512∣g)(A:64∣d)(U:64∣k-r+w):
  0<=16*k+16*r+6*e-3*w-16*g+32*i-45*v+16*d:=by
 rcases P with ⟨l,R,h,D,m,j,q,p,B,x,n⟩
 have M:0<=i:=Q0 l
 have J:0<=b:=Q0 h
 have N:0<=1-i-v:=Q0 m
 have K:0<=e:=Q0 j
 have L:0<=2*k-w-4*v+3*i-b:=Q0 n
 have t:0<=r+i-g+d:=by clear*-l h D m j q p B x n z y E s A C;omega
 have G:0<=r-3*v:=by clear*-l h D m j q p B x n z y E s A C;omega
 have H:0<=k+i-3*v:=by clear*-l h D m j q p B x n z y E s A C;omega
 have c:0<=d-g\/0<=r-15:=by clear*-l h D m j q p B x n z y E s A C;omega
 have u:0<=3*k+3*i-r-4*v-b:=by clear*-l h D m j q p B x n z y E s A C;omega
 by_contra! f
 have o:0 <=-1-((16)*k+(16)*r+(6)*e+-3*w+-16*g+(32)*i+-45*v+(16)*d):=Q0 f
 obtain c|c:=c
 ·linarith only[o,J,t,G,H,c,u,K,L]
 ·linarith only[o,M,J,t,c,u,N,K,L]
private lemma wC(U:Site i b v k r e w)(n:0<=a)(D:g%16=0)
  (te:(k-r+w)%2=0)(l:4∣d)(J:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (E:4<=g)(ve:v=1->e=1)(m:w=2*g+a-r)(F:w<=2*r+i-4*v)(va:v=1->a=1)(W:5*w<=4*g+4*r-2*e+5*i+2)
  (C:24*d < -g->(8*d=-g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w))) \/
   (16*d=-g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w))) \/
   (d=-2/\g<=40/\(k-r+w)%4=2))(db:-64<=d)(M:512∣g)(H:64∣d)(pt:64∣k-r+w):
  0<=16*k+16*r+6*e-3*w-16*g+32*i-45*v+16*d:=by
 rcases U with ⟨G,bi,I,V,S,p,eu,L,rn,k0,T⟩
 have N:0<=i:=Q0 G
 have O:0<=b:=Q0 I
 have P:0<=1-i-v:=Q0 S
 have Q:0<=e:=Q0 p
 have R:0<=2*k-w-4*v+3*i-b:=Q0 T
 have q:0<=a:=Q0 n
 have s:0<=g+8*d:=Q1 J E
 have t:0<=g-512:=Q1 M E
 have j:0<=w-2*g-a+r/\0 <=-(w-2*g-a+r):=by omega
 have u:0<=2*r+i-4*v-w:=by omega
 have x:0<=4*g+4*r-2*e+5*i+2-5*w:=by omega
 have y:0<=g+24*d\/0<=8*d+g/\0 <=-8*d-g/\0<=g-3*(g/3)-1\/0<=16*d+g/\0 <=-16*d-g/\0<=g-3*(g/3)-1:=by clear*-C H;lia
 have z:0<=g+24*d\/0<=8*d+g-1\/0 <=-8*d-g-1\/0<=9*g-8*(k-r+w)\/0<=8*(k-r+w)-11*g:=Q1 C H
 have A:0<=3*r-2*g-a+2*i-3*v-1\/0<=3*(g/3)-g:=by
  by_cases h:0<=3*r-2*g-a+2*i-3*v-1
  ·exact Or.inl h
  have B:i=0/\v=0/\w=2*r:=by clear*-h m F G V;lia
  have c:a+e<=1:=Q2 W m B
  have l:3*(r-e)=2*g+a-3*e:=Q1 m B
  have K:a=e:=Q3 L l c n p
  have ze:a=0/\e=0:=Q4 K c n p
  right
  clear*-ze m B
  omega
 by_contra! f
 have o:0 <=-1-((16)*k+(16)*r+(6)*e+-3*w+-16*g+(32)*i+-45*v+(16)*d):=Q0 f
 exact Hc 17 (_B 5 (_B 2 (_B 1 (_L g) (_L r)) (_B 3 (_L e) (_B 4 (_L i) (_L w)))) (_B 8 (_B 6 (_L k) (_B 7 (_L v) (_L d))) (_B 9 (_L b) (_B 10 (_L a) (_L (g/3)))))) (_B 9 (_B 4 (_B 2 (_B 1 (_L (_p (_s (_n (-1)) (_a (_a (_a (_a (_a (_a (_a (_m 16 oW) (_m 16 oJ)) (_m 6 oA)) (_m (-3) oD)) (_m (-16) oH)) (_m 32 lT)) (_m (-45) oI)) (_m 16 rM))))) (_L (_p lT))) (_B 3 (_L (_p pR)) (_L Wd))) (_B 6 (_B 5 (_L (_p (_s oH (_n 512)))) (_L (_p qE))) (_B 7 (_L We) (_B 8 (_L Wf) (_L Wg))))) (_B 13 (_B 11 (_B 10 (_L Wh) (_L Wi)) (_B 12 (_L Wj) (_L Wm))) (_B 15 (_B 14 (_L Wa) (_L (_p oA))) (_B 16 (_L Wb) (_B 17 (_L _0) (_L _0)))))) (_J 10 (_V 11 0x1200a3f883860281425d420050828601200a146010050828292012400) (_J 10 (_J 12 (_J 11 (_V 3 0x10b03100204) (_J 11 (_Z 16 11) (_J 11 (_Z 3 11) (_J 11 (_V 11 0xcc0f780e540d0b0be806cc0505042803e80270011400) (_V 9 0x80e0b0c020b010903080b07020302010100))))) (_Z 17 12)) (_V 11 0x1200a3f883890281425d420050828601200a143010050828292012400))) 16 (_6 o N q s t O j.1 (_2 j.2 u) x y z A P Q R (_2 iX iX)) (by decide+kernel)
lemma lRB(o:g=0->(i=1\/v=1)->e=0)(m:g=0->r=1->w=1->k<=1)(O:Frame j l i b v k r e w g a z u n D)(T:4<=j)(U:1<=l)(J:l+3<=j)(h:2<=l)(G:l=6):
  0<=16*k+16*r-32*e-3*w-16*g+32*i-45*v+16*((2:ℤ)^l*D)+38*(if 0<g then e else 0):=by
 obtain⟨st,an,zn,gd,zd,ord,lo,cs⟩:=O
 have c:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ T) gd
 have M:g%8=0:=by omega
 have c:=Int.dvd_iff_emod_eq_zero.mp c
 have z4:4∣z:=dvd_trans (show (2:ℤ)^2∣2^j from pow_dvd_pow _ oQ) zd
 have L:=upM j l g (2^l) u D z (k-r+w) (.inl J) rfl gd zd (by linarith only[ord]) lo
 have q:=L.2 h
 have f:4∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^2∣2^l from pow_dvd_pow _ h) _
 have y:(k-r+w)%2=0:=by
  have S:(2:ℤ)∣2^l:=by simpa using pow_dvd_pow (2:ℤ) U
  have hm:(2:ℤ)∣2^l*u:=dvd_mul_of_dvd_left S _
  omega
 have s:512∣g:=dvd_trans (show (2:ℤ)^9∣2^j from pow_dvd_pow _ oQ) gd
 have zp:512∣z:=dvd_trans (show (2:ℤ)^9∣2^j from pow_dvd_pow _ oQ) zd
 have t:64∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^6∣2^l from pow_dvd_pow _ oQ) _
 have x:64∣k-r+w:=by
  have W:64∣(2:ℤ)^l*u:=dvd_mul_of_dvd_left (show (2:ℤ)^6∣2^l from pow_dvd_pow _ oQ) _
  rw[ord] at W
  omega
 have p:-64<=(2:ℤ)^l*D:=by rw[G];norm_num;omega
 rcases cs with ⟨C,wi,zero,z3,zl⟩|⟨E,zz,H,V⟩
 ·rw[if_neg (by omega: ¬0<g),mul_zero,add_zero]
  exact wz st an c y f q C wi zero z3 zl (o C) (m C) p s t x
 rcases V with ⟨P,B,N,wf,wc⟩|⟨F,lg,vr,un,np,wa⟩|⟨wm,wv,wp,va⟩
 ·have d:=wA st an c y f q E H P B N wf wc p s t x
  rw[if_pos (by omega:0<g)]
  linarith only[d]
 ·have d:=wB st an c y f q E H F vr lg p s t x
  rw[if_pos (by omega:0<g)]
  linarith only[d]
 have K:24*((2:ℤ)^l*D) < -g->(8*((2:ℤ)^l*D)=-g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w))) \/
   (16*((2:ℤ)^l*D)=-g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w))) \/
   (((2:ℤ)^l*D)=-2/\g<=40/\(k-r+w)%4=2):=by
  intro A
  have I:=upK j l g (2^l) u D oQ (.inl J) rfl gd (by lia) lo A
  rw[zz,zero_add] at ord
  rw[ord] at I
  rcases I with h|h|⟨Q,hg,R⟩
  ·exact Or.inl h
  ·exact Or.inr (Or.inl h)
  ·exact Or.inr (Or.inr ⟨Q,by omega,R⟩)
 have d:=wC st an c y f q E H wm wv va wp K p s t x
 rw[if_pos (by omega:0<g)]
 linarith only[d]
end ProximityPrize.SubmissionBinaryLower.T60
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 1800000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D d:ℤ}{j l:ℕ}
private lemma wP(O:Site i b v k r e w)(Q:0<=a)(q:g%16=0)
  (u:(k-r+w)%2=0)(L:4∣d)(R:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (G:g=0)(A:w<=r+i)(zero:w<0 -> -w<=k)(P:v=1->2<=r/\w<=0/\(w<0->1-w<=k))(zl:-(k-r+w)<=d\/k-r+w<=d)(c:(i=1\/v=1)->e=0)(f:r=1->w=1->k<=1)(db:-64<=d)(S:512∣g)(U:64∣d)(V:64∣k-r+w):
  0<=461*k+461*r-922*e-87*w-461*g+1185*i-1207*v+461*d:=by
 rcases O with ⟨I,B,p,x,J,C,E,D,N,K,t⟩
 have m:i=0->r=1->w<=0:=by
  intro H M
  clear*-H M A f u t p x
  omega
 clear*-I B p x J C E D N K t u G A zero P zl c m
 have o:i=0/\v=0\/e=0:=by omega
 clear c
 subst g
 rcases zl with y|y
 ·rcases o with ⟨j,l⟩|s
  ·by_cases h:r=1<;>lia
  ·omega
 ·by_cases h:w<0
  ·rcases o with ⟨j,l⟩|s<;>lia
  ·rcases o with ⟨j,l⟩|s
   ·have T:e<=k:=by by_cases z:k=0<;>omega
    omega
   ·by_cases n:k<0
    ·have W:1<=w:=by omega
     lia
    ·lia
private lemma wQ(J:Site i b v k r e w)(K:0<=a)(n:g%16=0)
  (T:(k-r+w)%2=0)(H:4∣d)(y:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (o:4<=g)(U:v=1->e=1)(P:g<=r)(A:2*g<=w+r\/2*g-i<=r)(O:5*g<=4*r\/2*g<=w+r)(wf:w<=r+i\/w=2*g+a-r)(W:w<=2*r+i)(db:-64<=d)(B:512∣g)(Q:64∣d)(R:64∣k-r+w):
  0<=461*k+461*r-263*e-87*w-461*g+1185*i-1207*v+461*d:=by
 rcases J with ⟨D,L,x,V,E,M,z,N,S,G,I⟩
 have p:0<=i:=Q0 D
 have q:0<=b:=Q0 x
 have s:0<=1-i-v:=Q0 E
 have t:0<=1-e:=Q0 z
 have C:0<=k+i:=Q0 G
 have u:0<=2*k-w-4*v+3*i-b:=Q0 I
 have j:0<=g+8*d:=Q1 y o
 have l:0<=g-512:=Q1 B o
 have m:0<=r-g:=by omega
 have c:0<=w+r-2*g\/0<=r+i-2*g:=by omega
 by_contra! f
 have h:0 <=-1-((461)*k+(461)*r+-263*e+-87*w+-461*g+(1185)*i+-1207*v+(461)*d):=Q0 f
 obtain c|c:=c
 ·linarith only[h,p,j,l,q,m,c,s,t,u]
 ·linarith only[h,p,j,l,q,c,s,t,C,u]
private lemma wR(R:Site i b v k r e w)(S:0<=a)(J:g%16=0)
  (F:(k-r+w)%2=0)(Q:4∣d)(U:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (V:4<=g)(z:v=1->e=1)(t:k=r-w)(B:v=1->2<=r)(u:g-d<=r+i)(db:-64<=d)(s:512∣g)(x:64∣d)(W:64∣k-r+w):
  0<=461*k+461*r-263*e-87*w-461*g+1185*i-1207*v+461*d:=by
 rcases R with ⟨l,T,h,A,m,j,q,p,y,n,o⟩
 have M:0<=i:=Q0 l
 have K:0<=b:=Q0 h
 have N:0<=1-i-v:=Q0 m
 have O:0<=e:=Q0 j
 have P:0<=k+i:=Q0 n
 have L:0<=2*k-w-4*v+3*i-b:=Q0 o
 have E:0<=r+i-g+d:=by clear*-l h A m j q p y n o u t B s x z;omega
 have D:0<=d+r+2*i-g-e:=by clear*-l h A m j q p y n o u t B s x z;omega
 have G:0<=r-3*v:=by clear*-l h A m j q p y n o u t B s x z;omega
 have H:0<=k+i-3*v:=by clear*-l h A m j q p y n o u t B s x z;omega
 have c:0<=d-g\/0<=r-15:=by clear*-l h A m j q p y n o u t B s x z;omega
 have I:0<=3*k+3*i-r-4*v-b:=by clear*-l h A m j q p y n o u t B s x z;omega
 by_contra! f
 have C:0 <=-1-((461)*k+(461)*r+-263*e+-87*w+-461*g+(1185)*i+-1207*v+(461)*d):=Q0 f
 obtain c|c:=c
 ·linarith only[C,K,E,D,G,H,c,P,L]
 ·linarith only[C,M,K,D,c,I,N,O,L]
private lemma wS(st:Site i b v k r e w)(o:0<=a)(G:g%16=0)
  (te:(k-r+w)%2=0)(m:4∣d)(O:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (J:4<=g)(ve:v=1->e=1)(n:w=2*g+a-r)(wv:w<=2*r+i-4*v)(va:v=1->a=1)(wp:5*w<=4*g+4*r-2*e+5*i+2)
  (E:24*d < -g->(8*d=-g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w))) \/
   (16*d=-g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w))) \/
   (d=-2/\g<=40/\(k-r+w)%4=2))(db:-64<=d)(R:512∣g)(L:64∣d)(pt:64∣k-r+w):
  0<=461*k+461*r-263*e-87*w-461*g+1185*i-1207*v+461*d:=by
 rcases st with ⟨K,bi,N,M,iv,H,Q,I,rn,k0,so⟩
 have S:0<=i:=Q0 K
 have T:0<=b:=Q0 N
 have U:0<=v:=Q0 M
 have V:0<=1-i-v:=Q0 iv
 have W:0<=1-e:=Q0 Q
 have F:0<=2*k-w-4*v+3*i-b:=Q0 so
 have q:0<=a:=Q0 o
 have j:0<=r-e-2*((r-e)/2)/\0 <=-(r-e-2*((r-e)/2)):=Q0 I
 have s:0<=g+8*d:=Q1 O J
 have t:0<=d+64:=Q0 db
 have u:0<=g-512:=Q1 R J
 have l:0<=w-2*g-a+r/\0 <=-(w-2*g-a+r):=by omega
 have x:0<=2*r+i-4*v-w:=by omega
 have y:0<=4*g+4*r-2*e+5*i+2-5*w:=by omega
 have z:0 <=-v\/0<=a-1/\0<=1-a:=by lia
 have A:0<=g+24*d\/0<=8*d+g/\0 <=-8*d-g/\0<=g-3*(g/3)-1\/0<=16*d+g/\0 <=-16*d-g/\0<=g-3*(g/3)-1:=by clear*-E L;lia
 have B:0<=g+24*d\/0<=8*d+g-1\/0 <=-8*d-g-1\/0<=9*g-8*(k-r+w)\/0<=8*(k-r+w)-11*g:=Q1 E L
 have C:0<=3*r-2*g-a+2*i-3*v-1\/0<=3*(g/3)-g:=by
  by_cases h:0<=3*r-2*g-a+2*i-3*v-1
  ·exact Or.inl h
  have D:i=0/\v=0/\w=2*r:=Q3 h n wv K M
  have c:a+e<=1:=Q2 wp n D
  have m:3*(r-e)=2*g+a-3*e:=Q1 n D
  have P:a=e:=Q3 I m c o H
  have ze:a=0/\e=0:=Q4 P c o H
  right
  clear*-ze n D
  omega
 by_contra! f
 have p:0 <=-1-((461)*k+(461)*r+-263*e+-87*w+-461*g+(1185)*i+-1207*v+(461)*d):=Q0 f
 exact Hc 25 (_B 6 (_B 3 (_B 1 (_L g) (_B 2 (_L r) (_L e))) (_B 4 (_L i) (_B 5 (_L w) (_L k)))) (_B 9 (_B 7 (_L v) (_B 8 (_L d) (_L b))) (_B 10 (_L a) (_B 11 (_L (g/3)) (_L ((r-e)/2)))))) (_B 14 (_B 7 (_B 3 (_B 1 (_L (_p (_s (_n (-1)) (_a (_a (_a (_a (_a (_a (_a (_m 461 oW) (_m 461 oJ)) (_m (-263) oA)) (_m (-87) oD)) (_m (-461) oH)) (_m 1185 lT)) (_m (-1207) oI)) (_m 461 rM))))) (_B 2 (_L (_p lT)) (_L (_p pR)))) (_B 5 (_B 4 (_L Wk) (_L Wl)) (_B 6 (_L Wd) (_L (_p (_a rM (_n 64))))))) (_B 10 (_B 8 (_L (_p (_s oH (_n 512)))) (_B 9 (_L (_p qE)) (_L We))) (_B 12 (_B 11 (_L Wf) (_L Wg)) (_B 13 (_L Wh) (_L Wn))))) (_B 21 (_B 17 (_B 15 (_L Wi) (_B 16 (_L Wj) (_L (_p oI)))) (_B 19 (_B 18 (_L Wm) (_L Wa)) (_B 20 (_L Wc) (_L Wb)))) (_B 24 (_B 22 (_L _0) (_B 23 (_L _0) (_L _0))) (_B 26 (_B 25 (_L _0) (_L _0)) (_B 27 (_L _0) (_L _0)))))) (_J 14 (_V 11 0x40d40a510df029305670a380cf828c140a0a2d327028940d40a2014c42874c9c0a099a302814800) (_J 14 (_J 17 (_J 15 (_V 3 0x10f03150207) (_J 15 (_Z 21 15) (_J 15 (_Z 5 15) (_J 15 (_V 11 0x24c029408380a4fe049fc3c29c028909300a20d01c07342850a700a0829c02810800) (_C 1 341 (_V 10 0x267029708380a4c4a1029111d40a40073428f11200a28198828701cd0a1405902820800) (_C 11 170 (_V 4 0x218011701130104) (_C 9 1 (_V 10 0x36a029931500a6096e029105670a3c2c6c29533600a2a104028618a80a0c8ea02811800) (_C 1 342 (_V 11 0x11d40a68059029910700a604a1029111d40a40073428f11200a28198828701cd0a1420e02830800) (_J 13 (_V 9 0x4b900a681b6029309010a3ca5f4295bc980a34448028c0193f00e198e202812800) (_Z 27 25)))))))))) (_Z 22 17)) (_V 11 0x81a80a521be029310350a3819f028c28140a2e64e028981a80a2013ec28799380a0b34602819000))) 21 (_6 p (_2 S q) (_2 j.1 j.2) (_2 s t) u (_2 T l.1) (_2 l.2 x) (_2 y z) A (_2 B U) (_2 C V) (_2 W F) iX (_2 iX iX) (_2 iX iX) (_2 iX iX)) (by decide+kernel)
lemma lRC(o:g=0->(i=1\/v=1)->e=0)(m:g=0->r=1->w=1->k<=1)(O:Frame j l i b v k r e w g a z u n D)(T:4<=j)(U:1<=l)(J:l+3<=j)(h:2<=l)(G:l=6):
  0<=461*k+461*r-922*e-87*w-461*g+1185*i-1207*v+461*((2:ℤ)^l*D)+659*(if 0<g then e else 0):=by
 obtain⟨st,an,zn,gd,zd,ord,lo,cs⟩:=O
 have c:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ T) gd
 have M:g%8=0:=by omega
 have c:=Int.dvd_iff_emod_eq_zero.mp c
 have z4:4∣z:=dvd_trans (show (2:ℤ)^2∣2^j from pow_dvd_pow _ oQ) zd
 have L:=upM j l g (2^l) u D z (k-r+w) (.inl J) rfl gd zd (by linarith only[ord]) lo
 have q:=L.2 h
 have f:4∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^2∣2^l from pow_dvd_pow _ h) _
 have y:(k-r+w)%2=0:=by
  have S:(2:ℤ)∣2^l:=by simpa using pow_dvd_pow (2:ℤ) U
  have hm:(2:ℤ)∣2^l*u:=dvd_mul_of_dvd_left S _
  omega
 have s:512∣g:=dvd_trans (show (2:ℤ)^9∣2^j from pow_dvd_pow _ oQ) gd
 have zp:512∣z:=dvd_trans (show (2:ℤ)^9∣2^j from pow_dvd_pow _ oQ) zd
 have t:64∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^6∣2^l from pow_dvd_pow _ oQ) _
 have x:64∣k-r+w:=by
  have W:64∣(2:ℤ)^l*u:=dvd_mul_of_dvd_left (show (2:ℤ)^6∣2^l from pow_dvd_pow _ oQ) _
  rw[ord] at W
  omega
 have p:-64<=(2:ℤ)^l*D:=by rw[G];norm_num;omega
 rcases cs with ⟨C,wi,zero,z3,zl⟩|⟨E,zz,H,V⟩
 ·rw[if_neg (by omega: ¬0<g),mul_zero,add_zero]
  exact wP st an c y f q C wi zero z3 zl (o C) (m C) p s t x
 rcases V with ⟨P,B,N,wf,wc⟩|⟨F,lg,vr,un,np,wa⟩|⟨wm,wv,wp,va⟩
 ·have d:=wQ st an c y f q E H P B N wf wc p s t x
  rw[if_pos (by omega:0<g)]
  linarith only[d]
 ·have d:=wR st an c y f q E H F vr lg p s t x
  rw[if_pos (by omega:0<g)]
  linarith only[d]
 have K:24*((2:ℤ)^l*D) < -g->(8*((2:ℤ)^l*D)=-g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w))) \/
   (16*((2:ℤ)^l*D)=-g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w))) \/
   (((2:ℤ)^l*D)=-2/\g<=40/\(k-r+w)%4=2):=by
  intro A
  have I:=upK j l g (2^l) u D oQ (.inl J) rfl gd oQ lo A
  rw[zz,zero_add] at ord
  rw[ord] at I
  rcases I with h|h|⟨Q,hg,R⟩
  ·exact Or.inl h
  ·exact Or.inr (Or.inl h)
  ·exact Or.inr (Or.inr ⟨Q,by omega,R⟩)
 have d:=wS st an c y f q E H wm wv va wp K p s t x
 rw[if_pos (by omega:0<g)]
 linarith only[d]
end ProximityPrize.SubmissionBinaryLower.T60
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 1800000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D d:ℤ}{j l:ℕ}
private lemma wn(st:Site i b v k r e w)(an:0<=a)(Q:g%16=0)
  (T:(k-r+w)%2=0)(wa:4∣d)(dp:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (W:g=0)(U:w<=r+i)(zero:w<0 -> -w<=k)(P:v=1->2<=r/\w<=0/\(w<0->1-w<=k))(zl:-(k-r+w)<=d\/k-r+w<=d)(q:(i=1\/v=1)->e=0)(N:r=1->w=1->k<=1)(db:-64<=d)(gp:512∣g)(pd:64∣d)(pt:64∣k-r+w){cash:ℤ}(s:0<=cash)(c:8*k-4*w-34-31*i<=cash):
  0<=23*k+30*r-53*e-2*w-30*g+64*i-43*v+30*d+1*cash:=by
 rcases st with ⟨f,bi,x,m,l,V,t,y,S,p,O⟩
 have R:i≠1/\v≠1\/e=0:=by by_cases h:i=1\/v=1;exact Or.inr (q h);push Not at h;exact Or.inl h
 have F:0<=i:=Q0 f
 have h2:0<=b:=Q0 x
 have h3:0<=v:=Q0 m
 have h4:0<=1-i-v:=Q0 l
 have h6:0<=1-e:=Q0 t
 have h8:0<=k+i:=Q0 p
 have h9:0<=2*k-w-4*v+3*i-b:=Q0 O
 have n:0<=k-r+w-64*((k-r+w)/64)/\0 <=-(k-r+w-64*((k-r+w)/64)):=Q0 pt
 have z:0<=d+64:=Q0 db
 have A:0 <=-i\/0 <=-e:=Q4 R f l m
 have B:0 <=-v\/0 <=-e:=Q4 R f l m
 have o:0<=g/\0 <=-(g):=Q0 W
 have C:0<=r+i-w:=Q0 U
 have D:0<=d+k-r+w\/0<=d-k+r-w:=Q0 zl
 have E:0<=w+2*k+3*i-e:=by clear*-f T y t zero p;omega
 have G:0<=w+2*k+3*i-3*v:=by clear*-f m l P zero p O x;omega
 have H:0<=r-e:=Q4 y t V S
 have I:0<=r-2*v:=Q3 l f m P S
 have J:0<=d+r+2*i-e\/0<=d+k+i:=by clear*-zl U zero f T y t p;omega
 have K:0<=k+w+i-v:=by clear*-f p zero P O x m l;omega
 have L:0<=cash:=Q1 s c
 have M:0<=cash-8*k+4*w+34+31*i:=Q1 s c
 by_contra! j
 have u:0 <=-1-((23)*k+(30)*r+-53*e+-2*w+-30*g+(64)*i+-43*v+(30)*d+(1)*cash):=by clear*-j;lia
 exact Hc 18 (_B 8 (_B 4 (_B 2 (_B 1 (_L g) (_L r)) (_B 3 (_L e) (_L i))) (_B 6 (_B 5 (_L w) (_L k)) (_B 7 (_L v) (_L d)))) (_B 12 (_B 10 (_B 9 (_L b) (_L (0:ℤ))) (_B 11 (_L (0:ℤ)) (_L (0:ℤ)))) (_B 14 (_B 13 (_L cash) (_L (0:ℤ))) (_B 15 (_L (0:ℤ)) (_B 16 (_L (0:ℤ)) (_L ((k-r+w)/64))))))) (_B 14 (_B 7 (_B 3 (_B 1 (_L (_p (_s (_n (-1)) (_a (_a (_a (_a (_a (_a (_a (_a (_m 23 oW) (_m 30 oJ)) (_m (-53) oA)) (_m (-2) oD)) (_m (-30) oH)) (_m 64 lT)) (_m (-43) oI)) (_m 30 rM)) (_m 1 rX))))) (_B 2 (_L (_p lT)) (_L (_p (_s (_a (_s oW oJ) oD) (_m 64 tS)))))) (_B 5 (_B 4 (_L (_p (_g (_s (_a (_s oW oJ) oD) (_m 64 tS))))) (_L (_p (_a rM (_n 64))))) (_B 6 (_L Wu) (_L Wv)))) (_B 10 (_B 8 (_L (_p qE)) (_B 9 (_L (_p oH)) (_L (_p (_g oH))))) (_B 12 (_B 11 (_L (_p (_s (_a oJ lT) oD))) (_L Ww)) (_B 13 (_L (_p (_s (_a (_a oD (_m 2 oW)) (_m 3 lT)) oA))) (_L Wx))))) (_B 21 (_B 17 (_B 15 (_L (_p (_s oJ oA))) (_B 16 (_L (_p (_s oJ (_m 2 oI)))) (_L (_p oI)))) (_B 19 (_B 18 (_L Wy) (_L Wz)) (_B 20 (_L (_p rX)) (_L Wp)))) (_B 25 (_B 23 (_B 22 (_L Wa) (_L Wc)) (_B 24 (_L Wo) (_L Wb))) (_B 27 (_B 26 (_L _0) (_L _0)) (_B 28 (_L _0) (_L _0)))))) (_J 11 (_J 6 (_C 5 63 (_J 5 (_C 16 0 (_C 4 0 (_V 10 0x646c070029a0113350e1e0b1e092b06070340010100) (_V 12 0x1b46c780029a35186a1602137e103c0b3c0935071f0578030200)) (_V 5 0x401a0119010a01050102)) (_C 16 0 (_V 11 0xe0029a02132b0f0d0e3c0b320a3c095d050e034e010200) (_V 11 0x801a08150214270f090e3c0b4a0a3c09610502020200))) (_V 10 0x4191d160114180e1b0b210a1e092b0603040100)) (_C 16 0 (_V 11 0xe0029902132b0f0d0e3c0b320a3c095d060e034e010200) (_V 11 0x801908150214270f090e3c0b4a0a3c09610602020200))) (_J 6 (_J 5 (_C 2 0 (_V 9 0x7c1903130912280d230c5a0b5a092a050300) (_C 5 2 (_C 5 0 (_V 7 0x41b011901180410010c01070605) (_J 17 (_V 9 0x191b191601131c11020b1e092b0608010100) (_C 16 (-1) (_V 11 0x10e0029c151a01dd0a5808501c4fd0480438291010e0a263c1804382830900) (_V 11 0x1c0029c191b191601131c0e1e0b1e092b061c0240010100)))) (_V 9 0x251a3516011418121e0b1e09130609010100))) (_V 9 0x2a17031333121a0d070c5a0b5a0998050300)) (_V 9 0x2a17031333121a0d070c5a0b5a0998060300))) 25 (_6 u (_2 F n.1) (_2 n.2 z) (_2 A B) h2 (_2 o.1 o.2) (_2 C D) (_2 E G) H (_2 I h3) (_2 J K) (_2 L M) (_2 h4 h6) (_2 h8 h9) (_2 iX iX) (_2 iX iX)) (by decide+kernel)
private lemma wo(M:Site i b v k r e w)(O:0<=a)(s:g%16=0)
  (te:(k-r+w)%2=0)(K:4∣d)(A:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (t:4<=g)(ve:v=1->e=1)(T:g<=r)(C:2*g<=w+r\/2*g-i<=r)(S:5*g<=4*r\/2*g<=w+r)(wf:w<=r+i\/w=2*g+a-r)(wc:w<=2*r+i)(db:-64<=d)(D:512∣g)(V:64∣d)(W:64∣k-r+w){cash:ℤ}(p:0<=cash)(c:8*k-4*w-34-31*i<=cash):
  0<=23*k+30*r+24*e-2*w-30*g+64*i-43*v+30*d+1*cash:=by
 rcases M with ⟨U,P,z,N,I,B,R,Q,F,J,L⟩
 have u:0<=b:=Q0 z
 have E:0<=v:=Q0 N
 have G:0<=1-i-v:=Q0 I
 have x:0<=e:=Q0 B
 have H:0<=k+i:=Q0 J
 have y:0<=2*k-w-4*v+3*i-b:=Q0 L
 have l:0<=g+8*d:=Q1 A t
 have m:0<=g-512:=Q1 D t
 have q:0<=r-g:=by omega
 have f:0<=w+r-2*g\/0<=r+i-2*g:=by lia
 have n:0<=cash:=Q1 p c
 have o:0<=cash-8*k+4*w+34+31*i:=Q1 p c
 by_contra! h
 have j:0 <=-1-((23)*k+(30)*r+(24)*e+-2*w+-30*g+(64)*i+-43*v+(30)*d+(1)*cash):=Q0 h
 obtain f|f:=f
 ·linarith only[j,l,m,u,q,f,n,o,E,x,y]
 ·linarith only[j,l,m,u,f,n,o,G,x,H,y]
private lemma wq(Q:Site i b v k r e w)(R:0<=a)(K:g%16=0)
  (W:(k-r+w)%2=0)(P:4∣d)(T:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (U:4<=g)(z:v=1->e=1)(t:k=r-w)(B:v=1->2<=r)(u:g-d<=r+i)(db:-64<=d)(p:512∣g)(x:64∣d)(V:64∣k-r+w){cash:ℤ}(J:0<=cash)(f:8*k-4*w-34-31*i<=cash):
  0<=23*k+30*r+24*e-2*w-30*g+64*i-43*v+30*d+1*cash:=by
 rcases Q with ⟨q,S,h,A,s,j,o,n,y,l,m⟩
 have L:0<=b:=Q0 h
 have M:0<=e:=Q0 j
 have N:0<=k+i:=Q0 l
 have O:0<=2*k-w-4*v+3*i-b:=Q0 m
 have D:0<=r+i-g+d:=by clear*-q h A s j o n y l m u t B p x z;omega
 have E:0<=d+r+2*i-g-e:=by clear*-q h A s j o n y l m u t B p x z;omega
 have G:0<=r-3*v:=by clear*-q h A s j o n y l m u t B p x z;omega
 have H:0<=3*k+3*i-r-4*v-b:=by clear*-q h A s j o n y l m u t B p x z;omega
 have I:0<=cash:=Q1 J f
 by_contra! c
 have C:0 <=-1-((23)*k+(30)*r+(24)*e+-2*w+-30*g+(64)*i+-43*v+(30)*d+(1)*cash):=Q0 c
 linarith only[C,L,D,E,G,H,I,M,N,O]
private lemma wr(Q:Site i b v k r e w)(C:0<=a)(z:g%16=0)
  (te:(k-r+w)%2=0)(O:4∣d)(E:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (A:4<=g)(ve:v=1->e=1)(wm:w=2*g+a-r)(wv:w<=2*r+i-4*v)(va:v=1->a=1)(wp:5*w<=4*g+4*r-2*e+5*i+2)
  (y:24*d < -g->(8*d=-g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w))) \/
   (16*d=-g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w))) \/
   (d=-2/\g<=40/\(k-r+w)%4=2))(db:-64<=d)(H:512∣g)(B:64∣d)(F:64∣k-r+w){cash:ℤ}(j:0<=cash)(c:8*k-4*w-34-31*i<=cash):
  0<=23*k+30*r+24*e-2*w-30*g+64*i-43*v+30*d+1*cash:=by
 rcases Q with ⟨V,S,D,R,N,G,U,T,rn,W,P⟩
 have I:0<=b:=Q0 D
 have J:0<=v:=Q0 R
 have K:0<=1-i-v:=Q0 N
 have L:0<=e:=Q0 G
 have M:0<=2*k-w-4*v+3*i-b:=Q0 P
 have m:0<=a:=Q0 C
 have n:0<=g+8*d:=Q1 E A
 have o:0<=g-512:=Q1 H A
 have h:0<=w-2*g-a+r/\0 <=-(w-2*g-a+r):=by omega
 have p:0<=2*r+i-4*v-w:=by omega
 have q:0<=4*g+4*r-2*e+5*i+2-5*w:=by omega
 have s:0<=g+24*d\/0<=8*d+g/\0 <=-8*d-g/\0<=g-3*(g/3)-1\/0<=16*d+g/\0 <=-16*d-g/\0<=g-3*(g/3)-1:=by clear*-y B;lia
 have t:0<=g+24*d\/0<=8*d+g-1\/0 <=-8*d-g-1\/0<=9*g-8*(k-r+w)\/0<=8*(k-r+w)-11*g:=Q1 y B
 have u:0<=cash:=Q1 j c
 have x:0<=cash-8*k+4*w+34+31*i:=Q1 j c
 by_contra! f
 have l:0 <=-1-((23)*k+(30)*r+(24)*e+-2*w+-30*g+(64)*i+-43*v+(30)*d+(1)*cash):=Q0 f
 exact Hc 24 (_B 6 (_B 3 (_B 1 (_L g) (_B 2 (_L r) (_L e))) (_B 4 (_L i) (_B 5 (_L w) (_L k)))) (_B 9 (_B 7 (_L v) (_B 8 (_L d) (_L b))) (_B 11 (_B 10 (_L a) (_L (g/3))) (_B 12 (_L (0:ℤ)) (_L cash))))) (_B 9 (_B 4 (_B 2 (_B 1 (_L (_p (_s (_n (-1)) (_a (_a (_a (_a (_a (_a (_a (_a (_m 23 oW) (_m 30 oJ)) (_m 24 oA)) (_m (-2) oD)) (_m (-30) oH)) (_m 64 lT)) (_m (-43) oI)) (_m 30 rM)) (_m 1 rX))))) (_L (_p pR))) (_B 3 (_L Wd) (_L (_p (_s oH (_n 512)))))) (_B 6 (_B 5 (_L (_p qE)) (_L We)) (_B 7 (_L Wf) (_B 8 (_L Wg) (_L Wh))))) (_B 14 (_B 11 (_B 10 (_L Wi) (_L Wj)) (_B 12 (_L (_p oI)) (_B 13 (_L (_p rX)) (_L Wp)))) (_B 16 (_B 15 (_L Wa) (_L (_p oA))) (_B 17 (_L Wb) (_B 18 (_L _0) (_L _0)))))) (_J 9 (_V 12 0x4fba0a42b2b028f028c0a340e0028c3ae40a2c1e3c2890dc60a21f9402854fba0a1022442837e500a041830280) (_J 9 (_J 10 (_V 3 0x10a03110203) (_J 10 (_Z 17 10) (_J 10 (_Z 2 10) (_J 10 (_V 12 0x2b00a400f0028f100d180c04080a2ca4280da028502b00a10640e58080da02812800) (_V 10 0xaa028f600e180d06280a2d7428d02009d028705035a021800))))) (_V 12 0x9f740a4005656038f05180a341c0028c75c80a2c5ab42891b8c0a23f2802859f740a10264c283fca00a043060280))) 17 (_6 l m n o I h.1 h.2 (_2 p q) s t J (_2 u x) K L M (_2 iX iX)) (by decide+kernel)
lemma lRD(q:g=0->(i=1\/v=1)->e=0)(p:g=0->r=1->w=1->k<=1)(Q:Frame j l i b v k r e w g a z u n D)(V:4<=j)(W:1<=l)(L:l+3<=j)(h:2<=l)(I:l=6){cash:ℤ}(o:0<=cash)(d:8*k-4*w-34-31*i<=cash):
  0<=23*k+30*r-53*e-2*w-30*g+64*i-43*v+30*((2:ℤ)^l*D)+77*(if 0<g then e else 0)+1*cash:=by
 obtain⟨st,an,zn,gd,zd,ord,lo,cs⟩:=Q
 have c:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ V) gd
 have O:g%8=0:=by omega
 have c:=Int.dvd_iff_emod_eq_zero.mp c
 have z4:4∣z:=dvd_trans (show (2:ℤ)^2∣2^j from pow_dvd_pow _ oQ) zd
 have N:=upM j l g (2^l) u D z (k-r+w) (.inl L) rfl gd zd (by linarith only[ord]) lo
 have t:=N.2 h
 have m:4∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^2∣2^l from pow_dvd_pow _ h) _
 have B:(k-r+w)%2=0:=by
  have U:(2:ℤ)∣2^l:=by simpa using pow_dvd_pow (2:ℤ) W
  have hm:(2:ℤ)∣2^l*u:=dvd_mul_of_dvd_left U _
  omega
 have x:512∣g:=dvd_trans (show (2:ℤ)^9∣2^j from pow_dvd_pow _ oQ) gd
 have zp:512∣z:=dvd_trans (show (2:ℤ)^9∣2^j from pow_dvd_pow _ oQ) zd
 have y:64∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^6∣2^l from pow_dvd_pow _ oQ) _
 have A:64∣k-r+w:=by
  have hu:64∣(2:ℤ)^l*u:=dvd_mul_of_dvd_left (show (2:ℤ)^6∣2^l from pow_dvd_pow _ oQ) _
  rw[ord] at hu
  omega
 have s:-64<=(2:ℤ)^l*D:=by rw[I];norm_num;omega
 rcases cs with ⟨G,wi,zero,z3,zl⟩|⟨H,zz,J,F⟩
 ·rw[if_neg (by omega: ¬0<g),mul_zero,add_zero]
  exact wn st an c B m t G wi zero z3 zl (q G) (p G) s x y A o d
 rcases F with ⟨R,E,P,wf,wc⟩|⟨kn,lg,vr,un,np,wa⟩|⟨wm,wv,wp,va⟩
 ·have f:=wo st an c B m t H J R E P wf wc s x y A o d
  rw[if_pos (by omega:0<g)]
  linarith only[f]
 ·have f:=wq st an c B m t H J kn vr lg s x y A o d
  rw[if_pos (by omega:0<g)]
  linarith only[f]
 have M:24*((2:ℤ)^l*D) < -g->(8*((2:ℤ)^l*D)=-g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w))) \/
   (16*((2:ℤ)^l*D)=-g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w))) \/
   (((2:ℤ)^l*D)=-2/\g<=40/\(k-r+w)%4=2):=by
  intro C
  have K:=upK j l g (2^l) u D oQ (.inl L) rfl gd oQ lo C
  rw[zz,zero_add] at ord
  rw[ord] at K
  rcases K with h|h|⟨S,hg,T⟩
  ·exact Or.inl h
  ·exact Or.inr (Or.inl h)
  ·exact Or.inr (Or.inr ⟨S,by omega,T⟩)
 have f:=wr st an c B m t H J wm wv va wp M s x y A o d
 rw[if_pos (by omega:0<g)]
 linarith only[f]
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTLongDeep69
section ProofsTLongBroad69
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 1800000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D d:ℤ}{j l:ℕ}
private lemma wu(P:Site i b v k r e w)(R:0<=a)(s:g%16=0)
  (x:(k-r+w)%2=0)(M:4∣d)(S:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (H:g=0)(B:w<=r+i)(zero:w<0 -> -w<=k)(Q:v=1->2<=r/\w<=0/\(w<0->1-w<=k))(zl:-(k-r+w)<=d\/k-r+w<=d)(c:(i=1\/v=1)->e=0)(f:r=1->w=1->k<=1)(U:128∣g)(F:16∣d)(pt:16∣k-r+w):
  0<=11*k+11*r-19*e-2*w-11*g+25*i-30*v+11*d:=by
 rcases P with ⟨J,C,q,A,K,D,G,E,O,L,u⟩
 have o:i=0->r=1->w<=0:=by
  intro I N
  clear*-I N B f x u q A
  omega
 clear*-J C q A K D G E O L u x H B zero Q zl c o
 have p:i=0/\v=0\/e=0:=by omega
 clear c
 subst g
 rcases zl with y|y
 ·rcases p with ⟨j,l⟩|t
  ·by_cases h:r=1<;>lia
  ·omega
 ·by_cases h:w<0
  ·have T:e<=k+w:=by
    have m:=zero h
    by_cases V:k+w=0<;>omega
   rcases p with ⟨j,l⟩|t<;>lia
  ·rcases p with ⟨j,l⟩|t
   ·have W:e<=k:=by by_cases z:k=0<;>omega
    lia
   ·by_cases n:k<0
    ·have pw:1<=w:=by omega
     lia
    ·omega
private lemma ww(I:Site i b v k r e w)(J:0<=a)(n:g%16=0)
  (T:(k-r+w)%2=0)(G:4∣d)(x:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (A:4<=g)(U:v=1->e=1)(P:g<=r)(z:2*g<=w+r\/2*g-i<=r)(N:5*g<=4*r\/2*g<=w+r)(wf:w<=r+i\/w=2*g+a-r)(W:w<=2*r+i)(O:128∣g)(Q:16∣d)(R:16∣k-r+w):
  0<=11*k+11*r-19*e-2*w-11*g+25*i-30*v+11*d:=by
 rcases I with ⟨C,K,u,V,D,L,y,M,S,E,H⟩
 have o:0<=i:=Q0 C
 have p:0<=b:=Q0 u
 have q:0<=1-i-v:=Q0 D
 have s:0<=1-e:=Q0 y
 have B:0<=k+i:=Q0 E
 have t:0<=2*k-w-4*v+3*i-b:=Q0 H
 have j:0<=g+8*d:=Q1 x A
 have l:0<=g-128:=by omega
 have m:0<=r-g:=by omega
 have c:0<=w+r-2*g\/0<=r+i-2*g:=by lia
 by_contra! f
 have h:0 <=-1-((11)*k+(11)*r+-19*e+-2*w+-11*g+(25)*i+-30*v+(11)*d):=Q0 f
 obtain c|c:=c
 ·linarith only[h,o,j,l,m,p,c,q,s,t]
 ·linarith only[h,o,j,l,p,c,q,s,B,t]
private lemma wx(V:Site i b v k r e w)(W:0<=a)(M:g%16=0)
  (te:(k-r+w)%2=0)(U:4∣d)(dp:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (ge:4<=g)(y:v=1->e=1)(s:k=r-w)(z:v=1->2<=r)(t:g-d<=r+i)(q:128∣g)(u:16∣d)(pt:16∣k-r+w):
  0<=11*k+11*r-19*e-2*w-11*g+25*i-30*v+11*d:=by
 rcases V with ⟨h,F,c,n,j,o,f,p,x,l,m⟩
 have N:0<=i:=Q0 h
 have O:0<=b:=Q0 c
 have P:0<=v:=Q0 n
 have Q:0<=1-i-v:=Q0 j
 have R:0<=1-e:=Q0 f
 have S:0<=k+i:=Q0 l
 have T:0<=2*k-w-4*v+3*i-b:=Q0 m
 have B:0<=k-r+w/\0 <=-(k-r+w):=by clear*-h c n j o f p x l m t s z q u y;omega
 have D:0 <=-v\/0<=r-2:=by clear*-h c n j o f p x l m t s z q u y;omega
 have E:0<=d+r+2*i-g-e:=by clear*-h c n j o f p x l m t s z q u y;omega
 have G:0<=r-3*v:=by clear*-h c n j o f p x l m t s z q u y;omega
 have H:0<=k+i-3*v:=by clear*-h c n j o f p x l m t s z q u y;omega
 have I:0 <=-e\/0<=r-3\/0<=1-r:=by clear*-h c n j o f p x l m t s z q u y;omega
 have J:0<=r-1\/0 <=-e:=by clear*-h c n j o f p x l m t s z q u y;omega
 have K:0<=d-g\/0<=r-15:=by clear*-h c n j o f p x l m t s z q u y;omega
 have L:0<=3*k+3*i-r-4*v-b:=by clear*-h c n j o f p x l m t s z q u y;omega
 by_contra! A
 have C:0 <=-1-((11)*k+(11)*r+-19*e+-2*w+-11*g+(25)*i+-30*v+(11)*d):=Q0 A
 exact Hc 12 (_B 4 (_B 2 (_B 1 (_L g) (_L r)) (_B 3 (_L e) (_L i))) (_B 6 (_B 5 (_L w) (_L k)) (_B 7 (_L v) (_B 8 (_L d) (_L b))))) (_B 10 (_B 5 (_B 2 (_B 1 (_L WI) (_L (_p lT))) (_B 3 (_L (_p (_a (_s oW oJ) oD))) (_B 4 (_L (_p (_g (_a (_s oW oJ) oD)))) (_L (_p qE))))) (_B 7 (_B 6 (_L WA) (_L Wt)) (_B 8 (_L (_p (_s oJ (_m 3 oI)))) (_B 9 (_L Wr) (_L WB))))) (_B 15 (_B 12 (_B 11 (_L WC) (_L (_p oI))) (_B 13 (_L WD) (_B 14 (_L Ws) (_L Wa)))) (_B 17 (_B 16 (_L Wc) (_L Wo)) (_B 18 (_L Wb) (_B 19 (_L _0) (_L _0)))))) (_J 12 (_J 10 (_C 3 0 (_J 9 (_V 9 0x911370c360a5f092608090401033c010500) (_J 9 (_V 9 0x9115f0f370c36092608090401033c010500) (_J 5 (_C 5 0 (_V 6 0x3130312010d040b010a0104) (_V 8 0xd13080f02090b061e05020303010100)) (_Z 5 9)))) (_V 9 0x4a120611390f260e070d210c280a0d040300)) (_V 9 0x2110410010d050c0d0a0607060603040100)) (_V 9 0x611180f260e070d070c21060d0408010300)) 18 (_6 C N B.1 (_2 B.2 O) D E G (_2 H I) J P K (_2 L Q) R S T (_2 iX iX)) (by decide+kernel)
private lemma wy(U:Site i b v k r e w)(n:0<=a)(C:g%16=0)
  (te:(k-r+w)%2=0)(l:4∣d)(I:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (M:4<=g)(ve:v=1->e=1)(m:w=2*g+a-r)(F:w<=2*r+i-4*v)(va:v=1->a=1)(W:5*w<=4*g+4*r-2*e+5*i+2)
  (B:24*d < -g->(8*d=-g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w))) \/
   (16*d=-g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w))) \/
   (d=-2/\g<=40/\(k-r+w)%4=2))(gp:128∣g)(G:16∣d)(pt:16∣k-r+w):
  0<=11*k+11*r-19*e-2*w-11*g+25*i-30*v+11*d:=by
 rcases U with ⟨E,bi,H,V,S,D,L,K,rn,k0,T⟩
 have N:0<=i:=Q0 E
 have O:0<=b:=Q0 H
 have P:0<=1-i-v:=Q0 S
 have Q:0<=1-e:=Q0 L
 have R:0<=2*k-w-4*v+3*i-b:=Q0 T
 have p:0<=a:=Q0 n
 have q:0<=g+8*d:=Q1 I M
 have s:0<=g-128:=by omega
 have j:0<=w-2*g-a+r/\0 <=-(w-2*g-a+r):=by omega
 have t:0<=2*r+i-4*v-w:=by omega
 have u:0<=4*g+4*r-2*e+5*i+2-5*w:=by omega
 have x:0<=g+24*d\/0<=8*d+g/\0 <=-8*d-g/\0<=g-3*(g/3)-1\/0<=16*d+g/\0 <=-16*d-g/\0<=g-3*(g/3)-1:=by clear*-B G;lia
 have y:0<=g+24*d\/0<=8*d+g-1\/0 <=-8*d-g-1\/0<=9*g-8*(k-r+w)\/0<=8*(k-r+w)-11*g:=Q1 B G
 have z:0<=3*r-2*g-a+2*i-3*v-1\/0<=3*(g/3)-g:=by
  by_cases h:0<=3*r-2*g-a+2*i-3*v-1
  ·exact Or.inl h
  have A:i=0/\v=0/\w=2*r:=Q3 h m F E V
  have c:a+e<=1:=Q2 W m A
  have l:3*(r-e)=2*g+a-3*e:=Q1 m A
  have J:a=e:=Q3 K l c n D
  have ze:a=0/\e=0:=Q4 J c n D
  right
  clear*-ze m A
  omega
 by_contra! f
 have o:0 <=-1-((11)*k+(11)*r+-19*e+-2*w+-11*g+(25)*i+-30*v+(11)*d):=Q0 f
 exact Hc 15 (_B 5 (_B 2 (_B 1 (_L g) (_L r)) (_B 3 (_L e) (_B 4 (_L i) (_L w)))) (_B 8 (_B 6 (_L k) (_B 7 (_L v) (_L d))) (_B 9 (_L b) (_B 10 (_L a) (_L (g/3)))))) (_B 9 (_B 4 (_B 2 (_B 1 (_L WI) (_L (_p lT))) (_B 3 (_L (_p pR)) (_L Wd))) (_B 6 (_B 5 (_L Wq) (_L We)) (_B 7 (_L Wf) (_B 8 (_L (_p qE)) (_L Wg))))) (_B 13 (_B 11 (_B 10 (_L Wh) (_L Wi)) (_B 12 (_L Wj) (_L Wm))) (_B 15 (_B 14 (_L Wa) (_L Wc)) (_B 16 (_L Wb) (_B 17 (_L _0) (_L _0)))))) (_J 12 (_J 11 (_V 11 0x2103c072028e300c0b0b0c08840760050d04900260011800) (_J 11 (_J 10 (_V 11 0x2103c072028e0c0d3c0c0b0a840754050d04900260011800) (_J 10 (_Z 16 11) (_V 11 0x1603c04c028e080d280c0b0a580738050504600240011000))) (_J 11 (_Z 3 11) (_J 11 (_V 11 0x380f980e100d030b3807400502040b03400230010800) (_V 10 0x6a028ed00c210b10091808d0060204210350011800))))) (_J 10 (_V 11 0x2103c070028e0b0a04093008840798050d04980288011800) (_J 10 (_Z 17 12) (_Z 17 12)))) 16 (_6 o N p q s j.1 j.2 (_2 O t) u x y z P Q R (_2 iX iX)) (by decide+kernel)
lemma lRy(m:g=0->(i=1\/v=1)->e=0)(f:g=0->r=1->w=1->k<=1)(L:Frame j l i b v k r e w g a z u n D)(Q:4<=j)(R:1<=l)(G:l+3<=j)(h:2<=l)(W:4<=l):
  0<=11*k+11*r-19*e-2*w-11*g+25*i-30*v+11*((2:ℤ)^l*D):=by
 obtain⟨st,an,zn,gd,zd,ord,lo,cs⟩:=L
 have c:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ Q) gd
 have J:g%8=0:=by omega
 have c:=Int.dvd_iff_emod_eq_zero.mp c
 have z4:4∣z:=dvd_trans (show (2:ℤ)^2∣2^j from pow_dvd_pow _ oQ) zd
 have I:=upM j l g (2^l) u D z (k-r+w) (.inl G) rfl gd zd (by linarith only[ord]) lo
 have o:=I.2 h
 have d:4∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^2∣2^l from pow_dvd_pow _ h) _
 have t:(k-r+w)%2=0:=by
  have P:(2:ℤ)∣2^l:=by simpa using pow_dvd_pow (2:ℤ) R
  have hm:(2:ℤ)∣2^l*u:=dvd_mul_of_dvd_left P _
  omega
 have p:128∣g:=dvd_trans (show (2:ℤ)^7∣2^j from pow_dvd_pow _ oQ) gd
 have zp:128∣z:=dvd_trans (show (2:ℤ)^7∣2^j from pow_dvd_pow _ oQ) zd
 have q:16∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^4∣2^l from pow_dvd_pow _ oQ) _
 have s:16∣k-r+w:=by
  have T:16∣(2:ℤ)^l*u:=dvd_mul_of_dvd_left (show (2:ℤ)^4∣2^l from pow_dvd_pow _ oQ) _
  rw[ord] at T
  omega
 rcases cs with ⟨A,wi,zero,z3,zl⟩|⟨B,zz,C,S⟩
 ·exact wu st an c t d o A wi zero z3 zl (m A) (f A) p q s
 rcases S with ⟨M,y,K,wf,wc⟩|⟨U,V,vr,un,np,F⟩|⟨wm,wv,wp,va⟩
 ·exact ww st an c t d o B C M y K wf wc p q s
 ·exact wx st an c t d o B C U vr V p q s
 have H:24*((2:ℤ)^l*D) < -g->(8*((2:ℤ)^l*D)=-g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w))) \/
   (16*((2:ℤ)^l*D)=-g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w))) \/
   (((2:ℤ)^l*D)=-2/\g<=40/\(k-r+w)%4=2):=by
  intro x
  have E:=upK j l g (2^l) u D oQ (.inl G) rfl gd oQ lo x
  rw[zz,zero_add] at ord
  rw[ord] at E
  rcases E with h|h|⟨N,hg,O⟩
  ·exact Or.inl h
  ·exact Or.inr (Or.inl h)
  ·exact Or.inr (Or.inr ⟨N,by omega,O⟩)
 exact wy st an c t d o B C wm wv va wp H p q s
end ProximityPrize.SubmissionBinaryLower.T60
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 1800000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D d:ℤ}{j l:ℕ}
private lemma wL(P:Site i b v k r e w)(R:0<=a)(s:g%16=0)
  (x:(k-r+w)%2=0)(M:4∣d)(S:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (H:g=0)(B:w<=r+i)(zero:w<0 -> -w<=k)(Q:v=1->2<=r/\w<=0/\(w<0->1-w<=k))(zl:-(k-r+w)<=d\/k-r+w<=d)(c:(i=1\/v=1)->e=0)(f:r=1->w=1->k<=1)(U:128∣g)(F:16∣d)(pt:16∣k-r+w):
  0<=11*k+11*r-22*e-2*w-11*g+23*i-28*v+11*d:=by
 rcases P with ⟨J,C,q,A,K,D,G,E,O,L,u⟩
 have o:i=0->r=1->w<=0:=by
  intro I N
  clear*-I N B f x u q A
  omega
 clear*-J C q A K D G E O L u x H B zero Q zl c o
 have p:i=0/\v=0\/e=0:=by omega
 clear c
 subst g
 rcases zl with y|y
 ·rcases p with ⟨j,l⟩|t
  ·by_cases h:r=1<;>lia
  ·omega
 ·by_cases h:w<0
  ·have T:e<=k+w:=by
    have m:=zero h
    by_cases V:k+w=0<;>omega
   rcases p with ⟨j,l⟩|t<;>lia
  ·rcases p with ⟨j,l⟩|t
   ·have W:e<=k:=by by_cases z:k=0<;>omega
    omega
   ·by_cases n:k<0
    ·have pw:1<=w:=by omega
     lia
    ·omega
private lemma wM(I:Site i b v k r e w)(J:0<=a)(n:g%16=0)
  (T:(k-r+w)%2=0)(G:4∣d)(x:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (A:4<=g)(U:v=1->e=1)(P:g<=r)(z:2*g<=w+r\/2*g-i<=r)(N:5*g<=4*r\/2*g<=w+r)(wf:w<=r+i\/w=2*g+a-r)(W:w<=2*r+i)(O:128∣g)(Q:16∣d)(R:16∣k-r+w):
  0<=11*k+11*r-22*e-2*w-11*g+23*i-28*v+11*d:=by
 rcases I with ⟨C,K,u,V,D,L,y,M,S,E,H⟩
 have o:0<=i:=Q0 C
 have p:0<=b:=Q0 u
 have q:0<=1-i-v:=Q0 D
 have s:0<=1-e:=Q0 y
 have B:0<=k+i:=Q0 E
 have t:0<=2*k-w-4*v+3*i-b:=Q0 H
 have j:0<=g+8*d:=Q1 x A
 have l:0<=g-128:=by omega
 have m:0<=r-g:=by omega
 have c:0<=w+r-2*g\/0<=r+i-2*g:=by omega
 by_contra! f
 have h:0 <=-1-((11)*k+(11)*r+-22*e+-2*w+-11*g+(23)*i+-28*v+(11)*d):=Q0 f
 obtain c|c:=c
 ·linarith only[h,o,j,l,m,p,c,q,s,t]
 ·linarith only[h,o,j,l,p,c,q,s,B,t]
private lemma wN(W:Site i b v k r e w)(F:0<=a)(N:g%16=0)
  (te:(k-r+w)%2=0)(V:4∣d)(dp:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (ge:4<=g)(y:v=1->e=1)(s:k=r-w)(z:v=1->2<=r)(t:g-d<=r+i)(q:128∣g)(u:16∣d)(pt:16∣k-r+w):
  0<=11*k+11*r-22*e-2*w-11*g+23*i-28*v+11*d:=by
 rcases W with ⟨h,bi,c,n,j,o,f,p,x,l,m⟩
 have O:0<=i:=Q0 h
 have P:0<=b:=Q0 c
 have Q:0<=v:=Q0 n
 have R:0<=1-i-v:=Q0 j
 have S:0<=1-e:=Q0 f
 have T:0<=k+i:=Q0 l
 have U:0<=2*k-w-4*v+3*i-b:=Q0 m
 have B:0<=k-r+w/\0 <=-(k-r+w):=by clear*-h c n j o f p x l m t s z q u y;omega
 have D:0 <=-v\/0<=r-2:=by clear*-h c n j o f p x l m t s z q u y;omega
 have E:0<=r+i-g+d:=by clear*-h c n j o f p x l m t s z q u y;omega
 have G:0<=d+r+2*i-g-e:=by clear*-h c n j o f p x l m t s z q u y;omega
 have H:0<=r-3*v:=by clear*-h c n j o f p x l m t s z q u y;omega
 have I:0<=k+i-3*v:=by clear*-h c n j o f p x l m t s z q u y;omega
 have J:0 <=-e\/0<=r-3\/0<=1-r:=by clear*-h c n j o f p x l m t s z q u y;omega
 have K:0<=r-1\/0 <=-e:=by clear*-h c n j o f p x l m t s z q u y;omega
 have L:0<=d-g\/0<=r-15:=by clear*-h c n j o f p x l m t s z q u y;omega
 have M:0<=3*k+3*i-r-4*v-b:=by clear*-h c n j o f p x l m t s z q u y;omega
 by_contra! A
 have C:0 <=-1-((11)*k+(11)*r+-22*e+-2*w+-11*g+(23)*i+-28*v+(11)*d):=Q0 A
 exact Hc 12 (_B 4 (_B 2 (_B 1 (_L g) (_L r)) (_B 3 (_L e) (_L i))) (_B 6 (_B 5 (_L w) (_L k)) (_B 7 (_L v) (_B 8 (_L d) (_L b))))) (_B 10 (_B 5 (_B 2 (_B 1 (_L WJ) (_L (_p lT))) (_B 3 (_L (_p (_a (_s oW oJ) oD))) (_B 4 (_L (_p (_g (_a (_s oW oJ) oD)))) (_L (_p qE))))) (_B 7 (_B 6 (_L WA) (_L WE)) (_B 8 (_L Wt) (_B 9 (_L (_p (_s oJ (_m 3 oI)))) (_L Wr))))) (_B 15 (_B 12 (_B 11 (_L WB) (_L WC)) (_B 13 (_L (_p oI)) (_B 14 (_L WD) (_L Ws)))) (_B 18 (_B 16 (_L Wa) (_B 17 (_L Wc) (_L Wo))) (_B 19 (_L Wb) (_B 20 (_L _0) (_L _0)))))) (_J 13 (_J 11 (_C 3 0 (_J 10 (_V 9 0xa12010e370d380b6e0a20090b0432010500) (_J 10 (_V 9 0xa126e10010e370d380a20090b0432010500) (_C 5 0 (_V 6 0x3140313010e040c010b0104) (_J 5 (_V 8 0xd140b10020a0b071c05020301010100) (_Z 5 10))))) (_V 9 0x3e1306124210200f070e210d280b0d040300)) (_V 9 0xe122b11020e2a0d770b2c08230710040700)) (_V 9 0x6122510200f070e070d1d0704060d040300)) 19 (_6 C O B.1 (_2 B.2 P) D E G (_2 H I) J K Q (_2 L M) R (_2 S T) U (_2 iX iX)) (by decide+kernel)
private lemma wO(st:Site i b v k r e w)(p:0<=a)(E:g%16=0)
  (te:(k-r+w)%2=0)(n:4∣d)(M:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (P:4<=g)(ve:v=1->e=1)(o:w=2*g+a-r)(wv:w<=2*r+i-4*v)(va:v=1->a=1)(wp:5*w<=4*g+4*r-2*e+5*i+2)
  (D:24*d < -g->(8*d=-g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w))) \/
   (16*d=-g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w))) \/
   (d=-2/\g<=40/\(k-r+w)%4=2))(gp:128∣g)(J:16∣d)(F:16∣k-r+w):
  0<=11*k+11*r-22*e-2*w-11*g+23*i-28*v+11*d:=by
 rcases st with ⟨I,bi,L,K,W,G,O,H,rn,k0,so⟩
 have Q:0<=i:=Q0 I
 have R:0<=b:=Q0 L
 have S:0<=v:=Q0 K
 have T:0<=1-i-v:=Q0 W
 have U:0<=1-e:=Q0 O
 have V:0<=2*k-w-4*v+3*i-b:=Q0 so
 have s:0<=a:=Q0 p
 have j:0<=r-e-2*((r-e)/2)/\0 <=-(r-e-2*((r-e)/2)):=Q0 H
 have l:0<=k-r+w-16*((k-r+w)/16)/\0 <=-(k-r+w-16*((k-r+w)/16)):=Q0 F
 have t:0<=g+8*d:=Q1 M P
 have u:0<=g-128:=by omega
 have m:0<=w-2*g-a+r/\0 <=-(w-2*g-a+r):=by omega
 have x:0<=2*r+i-4*v-w:=by omega
 have y:0<=4*g+4*r-2*e+5*i+2-5*w:=by omega
 have z:0<=g+24*d\/0<=8*d+g/\0 <=-8*d-g/\0<=g-3*(g/3)-1\/0<=16*d+g/\0 <=-16*d-g/\0<=g-3*(g/3)-1:=by clear*-D J;lia
 have A:0<=g+24*d\/0<=8*d+g-1\/0 <=-8*d-g-1\/0<=9*g-8*(k-r+w)\/0<=8*(k-r+w)-11*g:=Q1 D J
 have B:0<=3*r-2*g-a+2*i-3*v-1\/0<=3*(g/3)-g:=by
  by_cases h:0<=3*r-2*g-a+2*i-3*v-1
  ·exact Or.inl h
  have C:i=0/\v=0/\w=2*r:=Q3 h o wv I K
  have c:a+e<=1:=Q2 wp o C
  have n:3*(r-e)=2*g+a-3*e:=Q1 o C
  have N:a=e:=Q3 H n c p G
  have ze:a=0/\e=0:=Q4 N c p G
  right
  clear*-ze o C
  omega
 by_contra! f
 have q:0 <=-1-((11)*k+(11)*r+-22*e+-2*w+-11*g+(23)*i+-28*v+(11)*d):=Q0 f
 exact Hc 19 (_B 7 (_B 3 (_B 1 (_L g) (_B 2 (_L r) (_L e))) (_B 5 (_B 4 (_L i) (_L w)) (_B 6 (_L k) (_L v)))) (_B 10 (_B 8 (_L d) (_B 9 (_L b) (_L a))) (_B 12 (_B 11 (_L (g/3)) (_L ((r-e)/2))) (_B 13 (_L (0:ℤ)) (_L ((k-r+w)/16)))))) (_B 12 (_B 6 (_B 3 (_B 1 (_L WJ) (_B 2 (_L (_p lT)) (_L (_p pR)))) (_B 4 (_L Wk) (_B 5 (_L Wl) (_L WF)))) (_B 9 (_B 7 (_L WG) (_B 8 (_L Wd) (_L Wq))) (_B 10 (_L We) (_B 11 (_L Wf) (_L (_p qE)))))) (_B 18 (_B 15 (_B 13 (_L Wg) (_B 14 (_L Wh) (_L Wi))) (_B 16 (_L Wj) (_B 17 (_L (_p oI)) (_L Wm)))) (_B 21 (_B 19 (_L Wa) (_B 20 (_L Wc) (_L Wb))) (_B 23 (_B 22 (_L _0) (_L _0)) (_B 24 (_L _0) (_L _0)))))) (_J 17 (_J 15 (_V 11 0x21050082029330110b0f040d840b68090d08980228011800) (_J 15 (_J 14 (_V 11 0x21050082029330110b0e040d840b68090d08980228011800) (_J 14 (_Z 21 15) (_V 11 0x160500580293281118100b0e580b38090508600218011000))) (_J 15 (_Z 7 15) (_J 15 (_V 10 0x3814b013030f380b400902080b07400210010800) (_C 11 42 (_V 11 0x4015d013501170100b0f180c500a16080b0720040800) (_C 6 0 (_C 5 91 (_V 10 0xa4029704c00a58160029560129f0f01080a350031341c0b002833800) (_C 13 11 (_V 11 0x16002986817e01690156813090f0b0758064803b8010800) (_V 11 0x1000a60554029309f80a44042029001690a3ec03427e028a016b0a1c401560040420280))) (_V 10 0x605807c0293e811210f100de80a0208210708011800))))))) (_J 14 (_V 11 0x2105008002930b0e080d240c840ba0090d08a00250011800) (_J 14 (_Z 22 17) (_Z 22 17)))) 21 (_6 q (_2 Q s) j.1 (_2 j.2 l.1) l.2 (_2 t u) m.1 (_2 m.2 R) x (_2 y z) A (_2 S B) T (_2 U V) (_2 iX iX) (_2 iX iX)) (by decide+kernel)
lemma lRz(m:g=0->(i=1\/v=1)->e=0)(f:g=0->r=1->w=1->k<=1)(L:Frame j l i b v k r e w g a z u n D)(Q:4<=j)(R:1<=l)(G:l+3<=j)(h:2<=l)(W:4<=l):
  0<=11*k+11*r-22*e-2*w-11*g+23*i-28*v+11*((2:ℤ)^l*D):=by
 obtain⟨st,an,zn,gd,zd,ord,lo,cs⟩:=L
 have c:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ Q) gd
 have J:g%8=0:=by omega
 have c:=Int.dvd_iff_emod_eq_zero.mp c
 have z4:4∣z:=dvd_trans (show (2:ℤ)^2∣2^j from pow_dvd_pow _ oQ) zd
 have I:=upM j l g (2^l) u D z (k-r+w) (.inl G) rfl gd zd (by linarith only[ord]) lo
 have o:=I.2 h
 have d:4∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^2∣2^l from pow_dvd_pow _ h) _
 have t:(k-r+w)%2=0:=by
  have P:(2:ℤ)∣2^l:=by simpa using pow_dvd_pow (2:ℤ) R
  have hm:(2:ℤ)∣2^l*u:=dvd_mul_of_dvd_left P _
  omega
 have p:128∣g:=dvd_trans (show (2:ℤ)^7∣2^j from pow_dvd_pow _ oQ) gd
 have zp:128∣z:=dvd_trans (show (2:ℤ)^7∣2^j from pow_dvd_pow _ oQ) zd
 have q:16∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^4∣2^l from pow_dvd_pow _ oQ) _
 have s:16∣k-r+w:=by
  have T:16∣(2:ℤ)^l*u:=dvd_mul_of_dvd_left (show (2:ℤ)^4∣2^l from pow_dvd_pow _ oQ) _
  rw[ord] at T
  omega
 rcases cs with ⟨A,wi,zero,z3,zl⟩|⟨B,zz,C,S⟩
 ·exact wL st an c t d o A wi zero z3 zl (m A) (f A) p q s
 rcases S with ⟨M,y,K,wf,wc⟩|⟨U,V,vr,un,np,F⟩|⟨wm,wv,wp,va⟩
 ·exact wM st an c t d o B C M y K wf wc p q s
 ·exact wN st an c t d o B C U vr V p q s
 have H:24*((2:ℤ)^l*D) < -g->(8*((2:ℤ)^l*D)=-g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w))) \/
   (16*((2:ℤ)^l*D)=-g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w))) \/
   (((2:ℤ)^l*D)=-2/\g<=40/\(k-r+w)%4=2):=by
  intro x
  have E:=upK j l g (2^l) u D oQ (.inl G) rfl gd oQ lo x
  rw[zz,zero_add] at ord
  rw[ord] at E
  rcases E with h|h|⟨N,hg,O⟩
  ·exact Or.inl h
  ·exact Or.inr (Or.inl h)
  ·exact Or.inr (Or.inr ⟨N,by omega,O⟩)
 exact wO st an c t d o B C wm wv va wp H p q s
end ProximityPrize.SubmissionBinaryLower.T60
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 1800000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D d:ℤ}{j l:ℕ}
private lemma wh(P:Site i b v k r e w)(R:0<=a)(s:g%16=0)
  (x:(k-r+w)%2=0)(M:4∣d)(S:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (H:g=0)(B:w<=r+i)(zero:w<0 -> -w<=k)(Q:v=1->2<=r/\w<=0/\(w<0->1-w<=k))(zl:-(k-r+w)<=d\/k-r+w<=d)(c:(i=1\/v=1)->e=0)(f:r=1->w=1->k<=1)(U:128∣g)(F:16∣d)(pt:16∣k-r+w):
  0<=152*k+152*r-304*e-28*w-152*g+390*i-368*v+152*d:=by
 rcases P with ⟨J,C,q,A,K,D,G,E,O,L,u⟩
 have o:i=0->r=1->w<=0:=by
  intro I N
  clear*-I N B f x u q A
  omega
 clear*-J C q A K D G E O L u x H B zero Q zl c o
 have p:i=0/\v=0\/e=0:=by omega
 clear c
 subst g
 rcases zl with y|y
 ·rcases p with ⟨j,l⟩|t
  ·by_cases h:r=1<;>lia
  ·omega
 ·by_cases h:w<0
  ·have T:e<=k+w:=by
    have m:=zero h
    by_cases V:k+w=0<;>omega
   rcases p with ⟨j,l⟩|t<;>lia
  ·rcases p with ⟨j,l⟩|t
   ·have W:e<=k:=by by_cases z:k=0<;>omega
    omega
   ·by_cases n:k<0
    ·have pw:1<=w:=by omega
     lia
    ·omega
private lemma wj(I:Site i b v k r e w)(J:0<=a)(n:g%16=0)
  (T:(k-r+w)%2=0)(G:4∣d)(x:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (A:4<=g)(U:v=1->e=1)(P:g<=r)(z:2*g<=w+r\/2*g-i<=r)(N:5*g<=4*r\/2*g<=w+r)(wf:w<=r+i\/w=2*g+a-r)(W:w<=2*r+i)(O:128∣g)(Q:16∣d)(R:16∣k-r+w):
  0<=152*k+152*r-304*e-28*w-152*g+390*i-368*v+152*d:=by
 rcases I with ⟨C,K,u,V,D,L,y,M,S,E,H⟩
 have o:0<=i:=Q0 C
 have p:0<=b:=Q0 u
 have q:0<=1-i-v:=Q0 D
 have s:0<=1-e:=Q0 y
 have B:0<=k+i:=Q0 E
 have t:0<=2*k-w-4*v+3*i-b:=Q0 H
 have j:0<=g+8*d:=Q1 x A
 have l:0<=g-128:=by omega
 have m:0<=r-g:=by omega
 have c:0<=w+r-2*g\/0<=r+i-2*g:=by omega
 by_contra! f
 have h:0 <=-1-((152)*k+(152)*r+-304*e+-28*w+-152*g+(390)*i+-368*v+(152)*d):=Q0 f
 obtain c|c:=c
 ·linarith only[h,o,j,l,m,p,c,q,s,t]
 ·linarith only[h,o,j,l,p,c,q,s,B,t]
private lemma wk(V:Site i b v k r e w)(W:0<=a)(M:g%16=0)
  (te:(k-r+w)%2=0)(U:4∣d)(dp:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (ge:4<=g)(y:v=1->e=1)(s:k=r-w)(z:v=1->2<=r)(t:g-d<=r+i)(q:128∣g)(u:16∣d)(pt:16∣k-r+w):
  0<=152*k+152*r-304*e-28*w-152*g+390*i-368*v+152*d:=by
 rcases V with ⟨h,F,c,n,j,o,f,p,x,l,m⟩
 have N:0<=i:=Q0 h
 have O:0<=b:=Q0 c
 have P:0<=v:=Q0 n
 have Q:0<=1-i-v:=Q0 j
 have R:0<=1-e:=Q0 f
 have S:0<=k+i:=Q0 l
 have T:0<=2*k-w-4*v+3*i-b:=Q0 m
 have B:0<=k-r+w/\0 <=-(k-r+w):=by clear*-h c n j o f p x l m t s z q u y;omega
 have D:0 <=-v\/0<=r-2:=by clear*-h c n j o f p x l m t s z q u y;omega
 have E:0<=d+r+2*i-g-e:=by clear*-h c n j o f p x l m t s z q u y;omega
 have G:0<=r-3*v:=by clear*-h c n j o f p x l m t s z q u y;omega
 have H:0<=k+i-3*v:=by clear*-h c n j o f p x l m t s z q u y;omega
 have I:0 <=-e\/0<=r-3\/0<=1-r:=by clear*-h c n j o f p x l m t s z q u y;omega
 have J:0<=r-1\/0 <=-e:=by clear*-h c n j o f p x l m t s z q u y;omega
 have K:0<=d-g\/0<=r-15:=by clear*-h c n j o f p x l m t s z q u y;omega
 have L:0<=3*k+3*i-r-4*v-b:=by clear*-h c n j o f p x l m t s z q u y;omega
 by_contra! A
 have C:0 <=-1-((152)*k+(152)*r+-304*e+-28*w+-152*g+(390)*i+-368*v+(152)*d):=Q0 A
 exact Hc 16 (_B 4 (_B 2 (_B 1 (_L g) (_L r)) (_B 3 (_L e) (_L i))) (_B 6 (_B 5 (_L w) (_L k)) (_B 7 (_L v) (_B 8 (_L d) (_L b))))) (_B 10 (_B 5 (_B 2 (_B 1 (_L WK) (_L (_p lT))) (_B 3 (_L (_p (_a (_s oW oJ) oD))) (_B 4 (_L (_p (_g (_a (_s oW oJ) oD)))) (_L (_p qE))))) (_B 7 (_B 6 (_L WA) (_L Wt)) (_B 8 (_L (_p (_s oJ (_m 3 oI)))) (_B 9 (_L Wr) (_L WB))))) (_B 15 (_B 12 (_B 11 (_L WC) (_L (_p oI))) (_B 13 (_L WD) (_B 14 (_L Ws) (_L Wa)))) (_B 17 (_B 16 (_L Wc) (_L Wo)) (_B 18 (_L Wb) (_B 19 (_L _0) (_L _0)))))) (_J 12 (_J 10 (_C 3 0 (_J 9 (_V 9 0x2304480340be028c03180a2817c028901800a22b01010682810500) (_J 9 (_V 9 0x2304417c028f200d02f80a300c6028901800a22b01010682810500) (_C 5 0 (_V 6 0x3130312010d040b010a0104) (_J 5 (_V 8 0x2d04e603c7026601805c02851c0356010100) (_Z 5 9))))) (_V 9 0x1520a48704404c028f800e200d980cb80a3c040100)) (_V 9 0xc41101470a41cc34052428c05710a2806f028702df0a1804dc2840700)) (_V 9 0x1c11980f800e200d200c98063c0422010100)) 18 (_6 C N B.1 (_2 B.2 O) D E G (_2 H I) J P K (_2 L Q) R S T (_2 iX iX)) (by decide+kernel)
private lemma wl(st:Site i b v k r e w)(q:0<=a)(H:g%16=0)
  (te:(k-r+w)%2=0)(o:4∣d)(P:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (K:4<=g)(ve:v=1->e=1)(p:w=2*g+a-r)(wv:w<=2*r+i-4*v)(va:v=1->a=1)(wp:5*w<=4*g+4*r-2*e+5*i+2)
  (G:24*d < -g->(8*d=-g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w))) \/
   (16*d=-g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w))) \/
   (d=-2/\g<=40/\(k-r+w)%4=2))(S:128∣g)(M:16∣d)(pt:16∣k-r+w):
  0<=152*k+152*r-304*e-28*w-152*g+390*i-368*v+152*d:=by
 rcases st with ⟨L,bi,O,N,iv,I,R,J,rn,k0,so⟩
 have T:0<=i:=Q0 L
 have U:0<=b:=Q0 O
 have V:0<=v:=Q0 N
 have W:0<=1-i-v:=Q0 iv
 have F:0<=1-e:=Q0 R
 have h9:0<=2*k-w-4*v+3*i-b:=Q0 so
 have t:0<=a:=Q0 q
 have j:0<=r-e-2*((r-e)/2)/\0 <=-(r-e-2*((r-e)/2)):=Q0 J
 have l:0<=g-128*(g/128)/\0 <=-(g-128*(g/128)):=Q1 S K
 have u:0<=g+8*d:=Q1 P K
 have x:0<=g-128:=by omega
 have m:0<=w-2*g-a+r/\0 <=-(w-2*g-a+r):=by omega
 have y:0<=2*r+i-4*v-w:=by omega
 have z:0<=4*g+4*r-2*e+5*i+2-5*w:=by omega
 have A:0 <=-v\/0<=a-1/\0<=1-a:=by lia
 have n:0<=g-3*(g/3)/\0<=2-g+3*(g/3):=by omega
 have B:0<=g+24*d\/0<=8*d+g/\0 <=-8*d-g/\0<=g-3*(g/3)-1\/0<=16*d+g/\0 <=-16*d-g/\0<=g-3*(g/3)-1:=by clear*-G M;lia
 have C:0<=g+24*d\/0<=8*d+g-1\/0 <=-8*d-g-1\/0<=9*g-8*(k-r+w)\/0<=8*(k-r+w)-11*g:=Q1 G M
 have D:0<=3*r-2*g-a+2*i-3*v-1\/0<=3*(g/3)-g:=by
  by_cases h:0<=3*r-2*g-a+2*i-3*v-1
  ·exact Or.inl h
  have E:i=0/\v=0/\w=2*r:=Q3 h p wv L N
  have c:a+e<=1:=Q2 wp p E
  have o:3*(r-e)=2*g+a-3*e:=Q1 p E
  have Q:a=e:=Q3 J o c q I
  have ze:a=0/\e=0:=Q4 Q c q I
  right
  clear*-ze p E
  omega
 by_contra! f
 have s:0 <=-1-((152)*k+(152)*r+-304*e+-28*w+-152*g+(390)*i+-368*v+(152)*d):=Q0 f
 exact Hc 19 (_B 9 (_B 4 (_B 2 (_B 1 (_L g) (_L r)) (_B 3 (_L e) (_L i))) (_B 6 (_B 5 (_L w) (_L k)) (_B 7 (_L v) (_B 8 (_L d) (_L b))))) (_B 13 (_B 11 (_B 10 (_L a) (_L (g/3))) (_B 12 (_L ((r-e)/2)) (_L (0:ℤ)))) (_B 15 (_B 14 (_L (0:ℤ)) (_L (0:ℤ))) (_B 16 (_L (0:ℤ)) (_B 17 (_L (0:ℤ)) (_L (g/128))))))) (_B 15 (_B 7 (_B 3 (_B 1 (_L WK) (_B 2 (_L (_p lT)) (_L (_p pR)))) (_B 5 (_B 4 (_L Wk) (_L Wl)) (_B 6 (_L (_p (_s oH (_m 128 DP)))) (_L (_p (_g (_s oH (_m 128 DP)))))))) (_B 11 (_B 9 (_B 8 (_L Wd) (_L Wq)) (_B 10 (_L We) (_L Wf))) (_B 13 (_B 12 (_L (_p qE)) (_L Wg)) (_B 14 (_L Wh) (_L Wn))))) (_B 23 (_B 19 (_B 17 (_B 16 (_L (_p (_s oH (_m 3 pI)))) (_L (_p (_a (_s (_n 2) oH) (_m 3 pI))))) (_B 18 (_L Wi) (_L Wj))) (_B 21 (_B 20 (_L (_p oI)) (_L Wm)) (_B 22 (_L Wa) (_L Wc)))) (_B 27 (_B 25 (_B 24 (_L Wb) (_L _0)) (_B 26 (_L _0) (_L _0))) (_B 29 (_B 28 (_L _0) (_L _0)) (_B 30 (_L _0) (_L _0)))))) (_J 20 (_J 18 (_V 11 0x2ac0a5c2980296c0143912280d02ac0a2c09e02893f0803380a080da82810900) (_J 18 (_J 17 (_V 11 0x2ac0a5c2980296c0143911280d02ac0a2c09e02893f0803380a080da82810900) (_J 17 (_Z 24 18) (_V 11 0x1c80a5c1c80296d014f013391101c80a2c0480289170801f00a0808b02810600))) (_J 18 (_Z 7 18) (_J 18 (_V 11 0x1e40a5c17c029660131a1201e40a2c08a02890f085f0702280a0807c82810500) (_J 14 (_C 11 42 (_V 11 0x328600654296c314d9131312b40a4408130765040f020100) (_C 0 128 (_V 10 0x6a1901400a6120584c4805c028e240d1307a003d2010100) (_C 10 42 (_V 3 0x31a01190110) (_J 17 (_V 10 0x1180a6455e029601f00a50063c292851101bc0a34186028c01f00a0835682811500) (_J 17 (_C 7 (-17) (_C 17 1 (_V 4 0x81d801e01070106) (_V 11 0x1000a780d6029601900a51804ce4487034064028a39070205e6010300)) (_V 4 0x81d031a011c011b)) (_V 10 0x2dc644e4029608a00a500558292ab11e80d08200a2a000816902811200)))))) (_C 11 42 (_V 9 0x1219071605150513050e010d050906080904) (_C 17 1 (_V 12 0x1cc0029a02b80a6408d029601700a50e44ab060087028a3907e606015c0a0c06c82810300) (_V 11 0x40029a03900a580790294015c0a4ce448e060087028a39070205ca010300)))))))) (_J 17 (_V 11 0x2ac0a5c29002963911380d900c02ac0a2c0d602893f0803580a0810282810900) (_J 17 (_Z 25 20) (_Z 25 20)))) 24 (_6 s (_2 T t) (_2 j.1 j.2) (_2 l.1 l.2) (_2 u x) (_2 m.1 m.2) (_2 U y) (_2 z A) (_2 n.1 n.2) (_2 B C) (_2 V D) (_2 W F) (_2 h9 iX) (_2 iX iX) (_2 iX iX) (_2 iX iX)) (by decide+kernel)
lemma lRA(m:g=0->(i=1\/v=1)->e=0)(f:g=0->r=1->w=1->k<=1)(L:Frame j l i b v k r e w g a z u n D)(Q:4<=j)(R:1<=l)(G:l+3<=j)(h:2<=l)(W:4<=l):
  0<=152*k+152*r-304*e-28*w-152*g+390*i-368*v+152*((2:ℤ)^l*D):=by
 obtain⟨st,an,zn,gd,zd,ord,lo,cs⟩:=L
 have c:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ Q) gd
 have J:g%8=0:=by omega
 have c:=Int.dvd_iff_emod_eq_zero.mp c
 have z4:4∣z:=dvd_trans (show (2:ℤ)^2∣2^j from pow_dvd_pow _ oQ) zd
 have I:=upM j l g (2^l) u D z (k-r+w) (.inl G) rfl gd zd (by linarith only[ord]) lo
 have o:=I.2 h
 have d:4∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^2∣2^l from pow_dvd_pow _ h) _
 have t:(k-r+w)%2=0:=by
  have P:(2:ℤ)∣2^l:=by simpa using pow_dvd_pow (2:ℤ) R
  have hm:(2:ℤ)∣2^l*u:=dvd_mul_of_dvd_left P _
  omega
 have p:128∣g:=dvd_trans (show (2:ℤ)^7∣2^j from pow_dvd_pow _ oQ) gd
 have zp:128∣z:=dvd_trans (show (2:ℤ)^7∣2^j from pow_dvd_pow _ oQ) zd
 have q:16∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^4∣2^l from pow_dvd_pow _ oQ) _
 have s:16∣k-r+w:=by
  have T:16∣(2:ℤ)^l*u:=dvd_mul_of_dvd_left (show (2:ℤ)^4∣2^l from pow_dvd_pow _ oQ) _
  rw[ord] at T
  omega
 rcases cs with ⟨A,wi,zero,z3,zl⟩|⟨B,zz,C,S⟩
 ·exact wh st an c t d o A wi zero z3 zl (m A) (f A) p q s
 rcases S with ⟨M,y,K,wf,wc⟩|⟨U,V,vr,un,np,F⟩|⟨wm,wv,wp,va⟩
 ·exact wj st an c t d o B C M y K wf wc p q s
 ·exact wk st an c t d o B C U vr V p q s
 have H:24*((2:ℤ)^l*D) < -g->(8*((2:ℤ)^l*D)=-g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w))) \/
   (16*((2:ℤ)^l*D)=-g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w))) \/
   (((2:ℤ)^l*D)=-2/\g<=40/\(k-r+w)%4=2):=by
  intro x
  have E:=upK j l g (2^l) u D oQ (.inl G) rfl gd oQ lo x
  rw[zz,zero_add] at ord
  rw[ord] at E
  rcases E with h|h|⟨N,hg,O⟩
  ·exact Or.inl h
  ·exact Or.inr (Or.inl h)
  ·exact Or.inr (Or.inr ⟨N,by omega,O⟩)
 exact wl st an c t d o B C wm wv va wp H p q s
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTLongBroad69
section ProofsTLongLow69
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 1800000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D d:ℤ}{j l:ℕ}
private lemma wD(O:Site i b v k r e w)(Q:0<=a)(q:g%16=0)
  (u:(k-r+w)%2=0)(L:4∣d)(R:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (G:g=0)(A:w<=r+i)(zero:w<0 -> -w<=k)(P:v=1->2<=r/\w<=0/\(w<0->1-w<=k))(zl:-(k-r+w)<=d\/k-r+w<=d)(c:(i=1\/v=1)->e=0)(f:r=1->w=1->k<=1)(db:-32<=d)(S:256∣g)(U:32∣d)(V:32∣k-r+w):
  0<=21*k+21*r-42*e-4*w-21*g+28*i-58*v+21*d:=by
 rcases O with ⟨I,B,p,x,J,C,E,D,N,K,t⟩
 have m:i=0->r=1->w<=0:=by
  intro H M
  clear*-H M A f u t p x
  omega
 clear*-I B p x J C E D N K t u G A zero P zl c m
 have o:i=0/\v=0\/e=0:=by omega
 clear c
 subst g
 rcases zl with y|y
 ·rcases o with ⟨j,l⟩|s
  ·by_cases h:r=1<;>lia
  ·omega
 ·by_cases h:w<0
  ·rcases o with ⟨j,l⟩|s<;>lia
  ·rcases o with ⟨j,l⟩|s
   ·have T:e<=k:=by by_cases z:k=0<;>omega
    omega
   ·by_cases n:k<0
    ·have W:1<=w:=by omega
     lia
    ·omega
private lemma wE(J:Site i b v k r e w)(K:0<=a)(n:g%16=0)
  (T:(k-r+w)%2=0)(H:4∣d)(y:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (o:4<=g)(U:v=1->e=1)(P:g<=r)(A:2*g<=w+r\/2*g-i<=r)(O:5*g<=4*r\/2*g<=w+r)(wf:w<=r+i\/w=2*g+a-r)(W:w<=2*r+i)(db:-32<=d)(B:256∣g)(Q:32∣d)(R:32∣k-r+w):
  0<=21*k+21*r+6*e-4*w-21*g+28*i-58*v+21*d:=by
 rcases J with ⟨D,L,x,V,E,z,N,M,S,G,I⟩
 have p:0<=i:=Q0 D
 have q:0<=b:=Q0 x
 have s:0<=1-i-v:=Q0 E
 have t:0<=e:=Q0 z
 have C:0<=k+i:=Q0 G
 have u:0<=2*k-w-4*v+3*i-b:=Q0 I
 have j:0<=g+8*d:=Q1 y o
 have l:0<=g-256:=Q1 B o
 have m:0<=r-g:=by omega
 have c:0<=w+r-2*g\/0<=r+i-2*g:=by lia
 by_contra! f
 have h:0 <=-1-((21)*k+(21)*r+(6)*e+-4*w+-21*g+(28)*i+-58*v+(21)*d):=Q0 f
 obtain c|c:=c
 ·linarith only[h,p,j,l,q,m,c,s,t,u]
 ·linarith only[h,p,j,l,q,c,s,t,C,u]
private lemma wF(P:Site i b v k r e w)(Q:0<=a)(H:g%16=0)
  (V:(k-r+w)%2=0)(O:4∣d)(S:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (T:4<=g)(C:v=1->e=1)(z:k=r-w)(E:v=1->2<=r)(A:g-d<=r+i)(db:-32<=d)(x:256∣g)(B:32∣d)(U:32∣k-r+w):
  0<=21*k+21*r+6*e-4*w-21*g+28*i-58*v+21*d:=by
 rcases P with ⟨o,R,j,D,p,l,u,t,q,y,s⟩
 have L:0<=i:=Q0 o
 have I:0<=b:=Q0 j
 have M:0<=1-i-v:=Q0 p
 have J:0<=e:=Q0 l
 have N:0<=r:=Q0 q
 have K:0<=2*k-w-4*v+3*i-b:=Q0 s
 have m:0<=r+i-g+d:=by clear*-o j D p l u t q y s A z E x B C;omega
 have G:0<=r-3*v:=by clear*-o j D p l u t q y s A z E x B C;omega
 have c:0<=d-g\/0<=r-15:=by clear*-o j D p l u t q y s A z E x B C;omega
 have n:0<=3*k+3*i-r-4*v-b:=by clear*-o j D p l u t q y s A z E x B C;omega
 by_contra! f
 have h:0 <=-1-((21)*k+(21)*r+(6)*e+-4*w+-21*g+(28)*i+-58*v+(21)*d):=Q0 f
 obtain c|c:=c
 ·linarith only[h,I,m,G,c,n,J,N,K]
 ·linarith only[h,L,I,m,c,n,M,J,K]
private lemma wG(st:Site i b v k r e w)(o:0<=a)(J:g%16=0)
  (te:(k-r+w)%2=0)(n:4∣d)(Q:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (L:4<=g)(ve:v=1->e=1)(p:w=2*g+a-r)(wv:w<=2*r+i-4*v)(va:v=1->a=1)(wp:5*w<=4*g+4*r-2*e+5*i+2)
  (I:24*d < -g->(8*d=-g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w))) \/
   (16*d=-g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w))) \/
   (d=-2/\g<=40/\(k-r+w)%4=2))(db:-32<=d)(T:256∣g)(N:32∣d)(pt:32∣k-r+w):
  0<=21*k+21*r+6*e-4*w-21*g+28*i-58*v+21*d:=by
 rcases st with ⟨M,bi,P,O,iv,s,S,K,rn,k0,so⟩
 have U:0<=i:=Q0 M
 have V:0<=b:=Q0 P
 have W:0<=v:=Q0 O
 have F:0<=1-i-v:=Q0 iv
 have h5:0<=e:=Q0 s
 have h6:0<=1-e:=Q0 S
 have h9:0<=2*k-w-4*v+3*i-b:=Q0 so
 have t:0<=a:=Q0 o
 have j:0<=r-e-2*((r-e)/2)/\0 <=-(r-e-2*((r-e)/2)):=Q0 K
 have l:0<=a-2*(a/2)/\0<=1+2*(a/2)-a:=Q0 o
 have u:0<=g+8*d:=Q1 Q L
 have x:0<=d+32:=Q0 db
 have y:0<=g-256:=Q1 T L
 have z:0 <=-v\/0<=e-1:=by lia
 have m:0<=w-2*g-a+r/\0 <=-(w-2*g-a+r):=by omega
 have A:0<=2*r+i-4*v-w:=by omega
 have B:0<=4*g+4*r-2*e+5*i+2-5*w:=by omega
 have C:0 <=-v\/0<=a-1/\0<=1-a:=by lia
 have D:0<=g+24*d\/0<=8*d+g/\0 <=-8*d-g/\0<=g-3*(g/3)-1\/0<=16*d+g/\0 <=-16*d-g/\0<=g-3*(g/3)-1:=by clear*-I N;lia
 have E:0<=g+24*d\/0<=8*d+g-1\/0 <=-8*d-g-1\/0<=9*g-8*(k-r+w)\/0<=8*(k-r+w)-11*g:=Q1 I N
 have G:0<=3*r-2*g-a+2*i-3*v-1\/0<=3*(g/3)-g:=by
  by_cases h:0<=3*r-2*g-a+2*i-3*v-1
  ·exact Or.inl h
  have H:i=0/\v=0/\w=2*r:=Q3 h p wv M O
  have c:a+e<=1:=Q2 wp p H
  have n:3*(r-e)=2*g+a-3*e:=Q1 p H
  have R:a=e:=Q3 K n c o s
  have ze:a=0/\e=0:=Q4 R c o s
  right
  clear*-ze p H
  omega
 by_contra! f
 have q:0 <=-1-((21)*k+(21)*r+(6)*e+-4*w+-21*g+(28)*i+-58*v+(21)*d):=Q0 f
 exact Hc 19 (_B 7 (_B 3 (_B 1 (_L g) (_B 2 (_L r) (_L e))) (_B 5 (_B 4 (_L i) (_L w)) (_B 6 (_L k) (_L v)))) (_B 11 (_B 9 (_B 8 (_L d) (_L b)) (_B 10 (_L a) (_L (g/3)))) (_B 13 (_B 12 (_L ((r-e)/2)) (_L (0:ℤ))) (_B 14 (_L (0:ℤ)) (_L (a/2)))))) (_B 16 (_B 8 (_B 4 (_B 2 (_B 1 (_L (_p (_s (_n (-1)) (_a (_a (_a (_a (_a (_a (_a (_m 21 oW) (_m 21 oJ)) (_m 6 oA)) (_m (-4) oD)) (_m (-21) oH)) (_m 28 lT)) (_m (-58) oI)) (_m 21 rM))))) (_L (_p lT))) (_B 3 (_L (_p pR)) (_L Wk))) (_B 6 (_B 5 (_L Wl) (_L (_p (_s pR (_m 2 Dl))))) (_B 7 (_L WH) (_L Wd)))) (_B 12 (_B 10 (_B 9 (_L (_p (_a rM (_n 32)))) (_L (_p (_s oH (_n 256))))) (_B 11 (_L (jQ (_p (_g oI)) (_p (_s oA (_n 1))))) (_L (_p qE)))) (_B 14 (_B 13 (_L We) (_L Wf)) (_B 15 (_L Wg) (_L Wh))))) (_B 24 (_B 20 (_B 18 (_B 17 (_L Wn) (_L Wi)) (_B 19 (_L Wj) (_L (_p oI)))) (_B 22 (_B 21 (_L Wm) (_L Wa)) (_B 23 (_L (_p oA)) (_L Wc)))) (_B 28 (_B 26 (_B 25 (_L Wb) (_L _0)) (_B 27 (_L _0) (_L _0))) (_B 30 (_B 29 (_L _0) (_L _0)) (_B 31 (_L _0) (_B 32 (_L _0) (_L _0))))))) (_J 17 (_V 11 0x3f0632058040029515111c0f200e01480a33f02c4c2405202821800) (_J 17 (_J 20 (_C 1 170 (_V 6 0x31b02150114051302090102) (_J 18 (_V 3 0x11203190209) (_J 18 (_Z 25 18) (_J 18 (_Z 7 18) (_J 18 (_V 11 0x2180a63c05807a029501380a4c7448098028c02180a2c2825a41c09802822800) (_C 11 85 (_C 3 0 (_V 11 0xa61d681cbe146a131512020fbe0d2209150734040800) (_C 4 342 (_V 10 0x320780ac029d601c01800a6c074029515122a09150730040800) (_V 9 0x51e081c0217051505130419010f20080404))) (_C 14 1 (_C 14 0 (_V 12 0x2700a78134029c03580a5806c0294691201350a64040028e02e80a3433c028801380a1809a02832800) (_C 5 181 (_C 3 0 (_V 8 0x2820281f101c18160512080f17090803) (_V 12 0x2b00a80064029d04300a70092029601d00a5454480544299c80d0b300a23201808602830800)) (_J 10 (_V 11 0xfc7c687848586450946430358c28059c2880d0522010300) (_V 12 0x2700a74134029c01b00a51a44804d429901000a380ba028d03580a2833c028801380a1809a02832800)))) (_J 16 (_V 11 0x1b8029d05e00a580a60295bd120db80a40086028f03700a30c022dc1c0dc02854800) (_V 3 0x21d011e0105))))))))) (_Z 26 20)) (_V 11 0x1f80a60064029602000a54fc44e03d00380a4028c01f80a2c44240a402823000))) 25 (_6 (_2 q U) (_2 t j.1) (_2 j.2 l.1) (_2 l.2 u) (_2 x y) (_2 z V) (_2 m.1 m.2) (_2 A B) (_2 C D) (_2 E W) (_2 G F) (_2 h5 h6) (_2 h9 iX) (_2 iX iX) (_2 iX iX) (_q iX iX iX)) (by decide+kernel)
lemma lQV(o:g=0->(i=1\/v=1)->e=0)(m:g=0->r=1->w=1->k<=1)(O:Frame j l i b v k r e w g a z u n D)(T:4<=j)(U:1<=l)(J:l+3<=j)(h:2<=l)(G:l=5):
  0<=21*k+21*r-42*e-4*w-21*g+28*i-58*v+21*((2:ℤ)^l*D)+48*(if 0<g then e else 0):=by
 obtain⟨st,an,zn,gd,zd,ord,lo,cs⟩:=O
 have c:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ T) gd
 have M:g%8=0:=by omega
 have c:=Int.dvd_iff_emod_eq_zero.mp c
 have z4:4∣z:=dvd_trans (show (2:ℤ)^2∣2^j from pow_dvd_pow _ oQ) zd
 have L:=upM j l g (2^l) u D z (k-r+w) (.inl J) rfl gd zd (by linarith only[ord]) lo
 have q:=L.2 h
 have f:4∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^2∣2^l from pow_dvd_pow _ h) _
 have y:(k-r+w)%2=0:=by
  have S:(2:ℤ)∣2^l:=by simpa using pow_dvd_pow (2:ℤ) U
  have hm:(2:ℤ)∣2^l*u:=dvd_mul_of_dvd_left S _
  omega
 have s:256∣g:=dvd_trans (show (2:ℤ)^8∣2^j from pow_dvd_pow _ oQ) gd
 have zp:256∣z:=dvd_trans (show (2:ℤ)^8∣2^j from pow_dvd_pow _ oQ) zd
 have t:32∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^5∣2^l from pow_dvd_pow _ oQ) _
 have x:32∣k-r+w:=by
  have W:32∣(2:ℤ)^l*u:=dvd_mul_of_dvd_left (show (2:ℤ)^5∣2^l from pow_dvd_pow _ oQ) _
  rw[ord] at W
  omega
 have p:-32<=(2:ℤ)^l*D:=by rw[G];norm_num;omega
 rcases cs with ⟨C,wi,zero,z3,zl⟩|⟨E,zz,H,V⟩
 ·rw[if_neg (by omega: ¬0<g),mul_zero,add_zero]
  exact wD st an c y f q C wi zero z3 zl (o C) (m C) p s t x
 rcases V with ⟨P,B,N,wf,wc⟩|⟨F,lg,vr,un,np,wa⟩|⟨wm,wv,wp,va⟩
 ·have d:=wE st an c y f q E H P B N wf wc p s t x
  rw[if_pos (by omega:0<g)]
  linarith only[d]
 ·have d:=wF st an c y f q E H F vr lg p s t x
  rw[if_pos (by omega:0<g)]
  linarith only[d]
 have K:24*((2:ℤ)^l*D) < -g->(8*((2:ℤ)^l*D)=-g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w))) \/
   (16*((2:ℤ)^l*D)=-g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w))) \/
   (((2:ℤ)^l*D)=-2/\g<=40/\(k-r+w)%4=2):=by
  intro A
  have I:=upK j l g (2^l) u D oQ (.inl J) rfl gd oQ lo A
  rw[zz,zero_add] at ord
  rw[ord] at I
  rcases I with h|h|⟨Q,hg,R⟩
  ·exact Or.inl h
  ·exact Or.inr (Or.inl h)
  ·exact Or.inr (Or.inr ⟨Q,by omega,R⟩)
 have d:=wG st an c y f q E H wm wv va wp K p s t x
 rw[if_pos (by omega:0<g)]
 linarith only[d]
end ProximityPrize.SubmissionBinaryLower.T60
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 1800000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D d:ℤ}{j l:ℕ}
private lemma wT(O:Site i b v k r e w)(Q:0<=a)(q:g%16=0)
  (u:(k-r+w)%2=0)(L:4∣d)(R:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (G:g=0)(A:w<=r+i)(zero:w<0 -> -w<=k)(P:v=1->2<=r/\w<=0/\(w<0->1-w<=k))(zl:-(k-r+w)<=d\/k-r+w<=d)(c:(i=1\/v=1)->e=0)(f:r=1->w=1->k<=1)(db:-32<=d)(S:256∣g)(U:32∣d)(V:32∣k-r+w):
  0<=83*k+83*r-166*e-16*w-83*g+99*i-202*v+83*d:=by
 rcases O with ⟨I,B,p,x,J,C,E,D,N,K,t⟩
 have m:i=0->r=1->w<=0:=by
  intro H M
  clear*-H M A f u t p x
  omega
 clear*-I B p x J C E D N K t u G A zero P zl c m
 have o:i=0/\v=0\/e=0:=by omega
 clear c
 subst g
 rcases zl with y|y
 ·rcases o with ⟨j,l⟩|s
  ·by_cases h:r=1<;>lia
  ·omega
 ·by_cases h:w<0
  ·rcases o with ⟨j,l⟩|s<;>lia
  ·rcases o with ⟨j,l⟩|s
   ·have T:e<=k:=by by_cases z:k=0<;>omega
    omega
   ·by_cases n:k<0
    ·have W:1<=w:=by omega
     lia
    ·omega
private lemma wU(J:Site i b v k r e w)(K:0<=a)(n:g%16=0)
  (T:(k-r+w)%2=0)(H:4∣d)(y:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (o:4<=g)(U:v=1->e=1)(P:g<=r)(A:2*g<=w+r\/2*g-i<=r)(O:5*g<=4*r\/2*g<=w+r)(wf:w<=r+i\/w=2*g+a-r)(W:w<=2*r+i)(db:-32<=d)(B:256∣g)(Q:32∣d)(R:32∣k-r+w):
  0<=83*k+83*r+67*e-16*w-83*g+99*i-202*v+83*d:=by
 rcases J with ⟨D,L,x,V,E,z,N,M,S,G,I⟩
 have p:0<=i:=Q0 D
 have q:0<=b:=Q0 x
 have s:0<=1-i-v:=Q0 E
 have t:0<=e:=Q0 z
 have C:0<=k+i:=Q0 G
 have u:0<=2*k-w-4*v+3*i-b:=Q0 I
 have j:0<=g+8*d:=Q1 y o
 have l:0<=g-256:=Q1 B o
 have m:0<=r-g:=by omega
 have c:0<=w+r-2*g\/0<=r+i-2*g:=by omega
 by_contra! f
 have h:0 <=-1-((83)*k+(83)*r+(67)*e+-16*w+-83*g+(99)*i+-202*v+(83)*d):=Q0 f
 obtain c|c:=c
 ·linarith only[h,p,j,l,q,m,c,s,t,u]
 ·linarith only[h,p,j,l,q,c,s,t,C,u]
private lemma wV(P:Site i b v k r e w)(Q:0<=a)(H:g%16=0)
  (V:(k-r+w)%2=0)(O:4∣d)(S:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (T:4<=g)(C:v=1->e=1)(z:k=r-w)(D:v=1->2<=r)(A:g-d<=r+i)(db:-32<=d)(u:256∣g)(B:32∣d)(U:32∣k-r+w):
  0<=83*k+83*r+67*e-16*w-83*g+99*i-202*v+83*d:=by
 rcases P with ⟨x,R,j,q,n,l,t,s,o,y,p⟩
 have I:0<=b:=Q0 j
 have L:0<=v:=Q0 q
 have M:0<=1-i-v:=Q0 n
 have J:0<=e:=Q0 l
 have N:0<=r:=Q0 o
 have K:0<=2*k-w-4*v+3*i-b:=Q0 p
 have E:0<=r+i-g+d:=by clear*-x j q n l t s o y p A z D u B C;omega
 have G:0<=r-3*v:=by clear*-x j q n l t s o y p A z D u B C;omega
 have c:0<=d-g\/0<=r-15:=by clear*-x j q n l t s o y p A z D u B C;omega
 have m:0<=3*k+3*i-r-4*v-b:=by clear*-x j q n l t s o y p A z D u B C;omega
 by_contra! f
 have h:0 <=-1-((83)*k+(83)*r+(67)*e+-16*w+-83*g+(99)*i+-202*v+(83)*d):=Q0 f
 obtain c|c:=c
 ·linarith only[h,I,G,c,m,J,N,K]
 ·linarith only[h,I,E,L,c,m,M,J,K]
private lemma wW(st:Site i b v k r e w)(p:0<=a)(K:g%16=0)
  (te:(k-r+w)%2=0)(o:4∣d)(R:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (M:4<=g)(ve:v=1->e=1)(q:w=2*g+a-r)(wv:w<=2*r+i-4*v)(va:v=1->a=1)(wp:5*w<=4*g+4*r-2*e+5*i+2)
  (J:24*d < -g->(8*d=-g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w))) \/
   (16*d=-g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w))) \/
   (d=-2/\g<=40/\(k-r+w)%4=2))(db:-32<=d)(U:256∣g)(O:32∣d)(pt:32∣k-r+w):
  0<=83*k+83*r+67*e-16*w-83*g+99*i-202*v+83*d:=by
 rcases st with ⟨N,bi,Q,P,iv,t,T,L,rn,k0,so⟩
 have V:0<=i:=Q0 N
 have W:0<=b:=Q0 Q
 have F:0<=v:=Q0 P
 have h4:0<=1-i-v:=Q0 iv
 have h5:0<=e:=Q0 t
 have h6:0<=1-e:=Q0 T
 have h9:0<=2*k-w-4*v+3*i-b:=Q0 so
 have u:0<=a:=Q0 p
 have j:0<=r-e-2*((r-e)/2)/\0 <=-(r-e-2*((r-e)/2)):=Q0 L
 have l:0<=a-2*(a/2)/\0<=1+2*(a/2)-a:=Q0 p
 have m:0<=k-r+w-32*((k-r+w)/32)/\0 <=-(k-r+w-32*((k-r+w)/32)):=Q0 pt
 have x:0<=g+8*d:=Q1 R M
 have y:0<=d+32:=Q0 db
 have z:0<=g-256:=Q1 U M
 have A:0 <=-v\/0<=e-1:=by lia
 have n:0<=w-2*g-a+r/\0 <=-(w-2*g-a+r):=by omega
 have B:0<=2*r+i-4*v-w:=by omega
 have C:0<=4*g+4*r-2*e+5*i+2-5*w:=by omega
 have D:0 <=-v\/0<=a-1/\0<=1-a:=by lia
 have E:0<=g+24*d\/0<=8*d+g/\0 <=-8*d-g/\0<=g-3*(g/3)-1\/0<=16*d+g/\0 <=-16*d-g/\0<=g-3*(g/3)-1:=by clear*-J O;lia
 have G:0<=g+24*d\/0<=8*d+g-1\/0 <=-8*d-g-1\/0<=9*g-8*(k-r+w)\/0<=8*(k-r+w)-11*g:=Q1 J O
 have H:0<=3*r-2*g-a+2*i-3*v-1\/0<=3*(g/3)-g:=by
  by_cases h:0<=3*r-2*g-a+2*i-3*v-1
  ·exact Or.inl h
  have I:i=0/\v=0/\w=2*r:=Q3 h q wv N P
  have c:a+e<=1:=Q2 wp q I
  have o:3*(r-e)=2*g+a-3*e:=Q1 q I
  have S:a=e:=Q3 L o c p t
  have ze:a=0/\e=0:=Q4 S c p t
  right
  clear*-ze q I
  omega
 by_contra! f
 have s:0 <=-1-((83)*k+(83)*r+(67)*e+-16*w+-83*g+(99)*i+-202*v+(83)*d):=Q0 f
 exact Hc 22 (_B 8 (_B 4 (_B 2 (_B 1 (_L g) (_L r)) (_B 3 (_L e) (_L i))) (_B 6 (_B 5 (_L w) (_L k)) (_B 7 (_L v) (_L d)))) (_B 12 (_B 10 (_B 9 (_L b) (_L a)) (_B 11 (_L (g/3)) (_L ((r-e)/2)))) (_B 14 (_B 13 (_L (0:ℤ)) (_L (0:ℤ))) (_B 15 (_L (a/2)) (_L ((k-r+w)/32)))))) (_B 17 (_B 8 (_B 4 (_B 2 (_B 1 (_L (_p (_s (_n (-1)) (_a (_a (_a (_a (_a (_a (_a (_m 83 oW) (_m 83 oJ)) (_m 67 oA)) (_m (-16) oD)) (_m (-83) oH)) (_m 99 lT)) (_m (-202) oI)) (_m 83 rM))))) (_L (_p lT))) (_B 3 (_L (_p pR)) (_L Wk))) (_B 6 (_B 5 (_L Wl) (_L (_p (_s pR (_m 2 Dl))))) (_B 7 (_L WH) (_L (_p (_s (_a (_s oW oJ) oD) (_m 32 tP))))))) (_B 12 (_B 10 (_B 9 (_L (_p (_g (_s (_a (_s oW oJ) oD) (_m 32 tP))))) (_L Wd)) (_B 11 (_L (_p (_a rM (_n 32)))) (_L (_p (_s oH (_n 256)))))) (_B 14 (_B 13 (_L (jQ (_p (_g oI)) (_p (_s oA (_n 1))))) (_L (_p qE))) (_B 15 (_L We) (_B 16 (_L Wf) (_L Wg)))))) (_B 26 (_B 21 (_B 19 (_B 18 (_L Wh) (_L Wn)) (_B 20 (_L Wi) (_L Wj))) (_B 23 (_B 22 (_L (_p oI)) (_L Wm)) (_B 24 (_L Wa) (_B 25 (_L (_p oA)) (_L Wc))))) (_B 30 (_B 28 (_B 27 (_L Wb) (_L _0)) (_B 29 (_L _0) (_L _0))) (_B 32 (_B 31 (_L _0) (_L _0)) (_B 33 (_L _0) (_B 34 (_L _0) (_L _0))))))) (_J 19 (_V 11 0xbac0a6859c029810280a5c1820295f91301cc0a4440a028e0bac0a373c2c40a02824800) (_J 19 (_J 22 (_C 1 170 (_V 6 0x31d021701160515020b0102) (_C 15 11 (_C 11 85 (_J 20 (_V 3 0x114031b020b) (_J 20 (_Z 27 20) (_J 20 (_Z 9 20) (_J 20 (_V 11 0x281f041a14190c171c1501140c0e040d0f0b14040c02) (_C 3 0 (_V 11 0xc602a004300a7c046029d03180a580be0295531403180a3e982d4c2408602840800) (_C 14 0 (_V 12 0x6300a8425a02a004300a7c298029d06500a5d4c5014dc29b03180a3cb14028a03180a1808602840800) (_V 10 0xa21121f0719051705150111050e060b05050904))))))) (_C 5 181 (_J 20 (_V 3 0x114031b020b) (_J 20 (_Z 27 20) (_J 20 (_Z 9 20) (_J 20 (_V 11 0x6a029a02180a60078029702300a545c50078028e01a80a34182d4c2407802820800) (_C 3 0 (_V 8 0x28212820101f181805140811170b0803) (_C 5 180 (_V 9 0x2822101f18182817281505140811170b0803) (_V 11 0x18c8804b42a1861f02000a7a1863285d4c6c0bac28a100843030100))))))) (_J 12 (_V 11 0x6320861f02000a7a18614c6f28300bac28a1008430363010100) (_J 18 (_V 10 0x19f0a800af829f01df0a6c0fc8292101102ce0a30425c28a015f0a0c067c2810500) (_J 20 (_V 3 0x114031b020b) (_J 20 (_Z 27 20) (_J 20 (_Z 9 20) (_J 20 (_V 10 0x8480a8032802976314047b0a6c086029202180a3810c028c29080a284b402811000) (_V 11 0x1a600a7c1840296019f0a501d0c29b06100a840d602900c200a3c5ea028c47100a2834c02832800))))))))) (_V 9 0x1f200a7ba460041829501390a6c404764402b0428af9070300))) (_Z 28 22)) (_V 11 0x7c80a68324029808600a5c4000295f91303980a40218028e07c80a34dc2c21802823000))) 27 (_6 (_2 s V) (_2 u j.1) (_2 j.2 l.1) (_2 l.2 m.1) (_2 m.2 x) (_2 y z) (_2 A W) (_q n.1 n.2 B) (_2 C D) (_2 E G) (_2 F H) (_q h4 h5 h6) (_2 h9 iX) (_2 iX iX) (_2 iX iX) (_q iX iX iX)) (by decide+kernel)
lemma lQW(o:g=0->(i=1\/v=1)->e=0)(m:g=0->r=1->w=1->k<=1)(O:Frame j l i b v k r e w g a z u n D)(T:4<=j)(U:1<=l)(J:l+3<=j)(h:2<=l)(G:l=5):
  0<=83*k+83*r-166*e-16*w-83*g+99*i-202*v+83*((2:ℤ)^l*D)+233*(if 0<g then e else 0):=by
 obtain⟨st,an,zn,gd,zd,ord,lo,cs⟩:=O
 have c:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ T) gd
 have M:g%8=0:=by omega
 have c:=Int.dvd_iff_emod_eq_zero.mp c
 have z4:4∣z:=dvd_trans (show (2:ℤ)^2∣2^j from pow_dvd_pow _ oQ) zd
 have L:=upM j l g (2^l) u D z (k-r+w) (.inl J) rfl gd zd (by linarith only[ord]) lo
 have q:=L.2 h
 have f:4∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^2∣2^l from pow_dvd_pow _ h) _
 have y:(k-r+w)%2=0:=by
  have S:(2:ℤ)∣2^l:=by simpa using pow_dvd_pow (2:ℤ) U
  have hm:(2:ℤ)∣2^l*u:=dvd_mul_of_dvd_left S _
  omega
 have s:256∣g:=dvd_trans (show (2:ℤ)^8∣2^j from pow_dvd_pow _ oQ) gd
 have zp:256∣z:=dvd_trans (show (2:ℤ)^8∣2^j from pow_dvd_pow _ oQ) zd
 have t:32∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^5∣2^l from pow_dvd_pow _ oQ) _
 have x:32∣k-r+w:=by
  have W:32∣(2:ℤ)^l*u:=dvd_mul_of_dvd_left (show (2:ℤ)^5∣2^l from pow_dvd_pow _ oQ) _
  rw[ord] at W
  omega
 have p:-32<=(2:ℤ)^l*D:=by rw[G];norm_num;omega
 rcases cs with ⟨C,wi,zero,z3,zl⟩|⟨E,zz,H,V⟩
 ·rw[if_neg (by omega: ¬0<g),mul_zero,add_zero]
  exact wT st an c y f q C wi zero z3 zl (o C) (m C) p s t x
 rcases V with ⟨P,B,N,wf,wc⟩|⟨F,lg,vr,un,np,wa⟩|⟨wm,wv,wp,va⟩
 ·have d:=wU st an c y f q E H P B N wf wc p s t x
  rw[if_pos (by omega:0<g)]
  linarith only[d]
 ·have d:=wV st an c y f q E H F vr lg p s t x
  rw[if_pos (by omega:0<g)]
  linarith only[d]
 have K:24*((2:ℤ)^l*D) < -g->(8*((2:ℤ)^l*D)=-g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w))) \/
   (16*((2:ℤ)^l*D)=-g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w))) \/
   (((2:ℤ)^l*D)=-2/\g<=40/\(k-r+w)%4=2):=by
  intro A
  have I:=upK j l g (2^l) u D oQ (.inl J) rfl gd oQ lo A
  rw[zz,zero_add] at ord
  rw[ord] at I
  rcases I with h|h|⟨Q,hg,R⟩
  ·exact Or.inl h
  ·exact Or.inr (Or.inl h)
  ·exact Or.inr (Or.inr ⟨Q,by omega,R⟩)
 have d:=wW st an c y f q E H wm wv va wp K p s t x
 rw[if_pos (by omega:0<g)]
 linarith only[d]
end ProximityPrize.SubmissionBinaryLower.T60
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 1800000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D d:ℤ}{j l:ℕ}
private lemma wZ(st:Site i b v k r e w)(an:0<=a)(S:g%16=0)
  (te:(k-r+w)%2=0)(wa:4∣d)(dp:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (g0:g=0)(F:w<=r+i)(zero:w<0 -> -w<=k)(u:v=1->2<=r/\w<=0/\(w<0->1-w<=k))(zl:-(k-r+w)<=d\/k-r+w<=d)(s:(i=1\/v=1)->e=0)(Q:r=1->w=1->k<=1)(db:-32<=d)(gp:256∣g)(pd:32∣d)(pt:32∣k-r+w){cash:ℤ}(t:0<=cash)(c:8*k-4*w-34-31*i<=cash):
  0<=7*k+32*r-29*e+7*w-32*g+52*i-52*v+32*d+5*cash:=by
 rcases st with ⟨f,bi,R,l,j,T,z,y,V,P,W⟩
 have U:i≠1/\v≠1\/e=0:=by by_cases h:i=1\/v=1;exact Or.inr (s h);push Not at h;exact Or.inl h
 have h0:0<=i:=Q0 f
 have h3:0<=v:=Q0 l
 have h4:0<=1-i-v:=Q0 j
 have h5:0<=e:=Q0 T
 have h6:0<=1-e:=Q0 z
 have n:0<=r-e-2*((r-e)/2)/\0 <=-(r-e-2*((r-e)/2)):=Q0 y
 have o:0<=d-32*(d/32)/\0 <=-(d-32*(d/32)):=Q0 pd
 have p:0<=k-r+w-32*((k-r+w)/32)/\0 <=-(k-r+w-32*((k-r+w)/32)):=Q0 pt
 have A:0<=d+32:=Q0 db
 have B:0 <=-i\/0 <=-e:=Q4 U f j l
 have C:0 <=-v\/0 <=-e:=Q4 U f j l
 have q:0<=g/\0 <=-(g):=Q0 g0
 have D:0<=r+i-w:=Q0 F
 have E:0 <=-v\/0<=r-2/\0 <=-w:=Q4 l f j u
 have G:0 <=-v\/0<=w\/0<=k+w-1:=Q4 l f j u
 have H:0<=d+k-r+w\/0<=d-k+r-w:=Q0 zl
 have I:0<=w+2*k+3*i-3*v:=by clear*-f l j u zero P W R;omega
 have J:0<=r-e:=Q4 y z T V
 have K:0<=r-2*v:=Q3 j f l u V
 have L:0<=d+r+2*i-e\/0<=d+k+i:=by clear*-zl F zero f te y z P;omega
 have M:0<=k+w+i-v:=by clear*-f P zero u W R l j;omega
 have N:0<=cash:=Q1 t c
 have O:0<=cash-8*k+4*w+34+31*i:=Q1 t c
 by_contra! m
 have x:0 <=-1-((7)*k+(32)*r+-29*e+(7)*w+-32*g+(52)*i+-52*v+(32)*d+(5)*cash):=Q0 m
 exact Hc 15 (_B 9 (_B 4 (_B 2 (_B 1 (_L g) (_L r)) (_B 3 (_L e) (_L i))) (_B 6 (_B 5 (_L w) (_L k)) (_B 7 (_L v) (_B 8 (_L d) (_L (0:ℤ)))))) (_B 14 (_B 11 (_B 10 (_L (0:ℤ)) (_L (0:ℤ))) (_B 12 (_L ((r-e)/2)) (_B 13 (_L cash) (_L (0:ℤ))))) (_B 16 (_B 15 (_L (0:ℤ)) (_L ((k-r+w)/32))) (_B 17 (_L (0:ℤ)) (_B 18 (_L (0:ℤ)) (_L (d/32))))))) (_B 16 (_B 8 (_B 4 (_B 2 (_B 1 (_L (_p (_s (_n (-1)) (_a (_a (_a (_a (_a (_a (_a (_a (_m 7 oW) (_m 32 oJ)) (_m (-29) oA)) (_m 7 oD)) (_m (-32) oH)) (_m 52 lT)) (_m (-52) oI)) (_m 32 rM)) (_m 5 rX))))) (_L (_p lT))) (_B 3 (_L Wk) (_L Wl))) (_B 6 (_B 5 (_L (_p (_s rM (_m 32 DO)))) (_L (_p (_g (_s rM (_m 32 DO)))))) (_B 7 (_L (_p (_s (_a (_s oW oJ) oD) (_m 32 tP)))) (_L (_p (_g (_s (_a (_s oW oJ) oD) (_m 32 tP)))))))) (_B 12 (_B 10 (_B 9 (_L (_p (_a rM (_n 32)))) (_L Wu)) (_B 11 (_L Wv) (_L (_p oH)))) (_B 14 (_B 13 (_L (_p (_g oH))) (_L (_p (_s (_a oJ lT) oD)))) (_B 15 (_L WL) (_L (jQ (_p (_g oI)) (jQ (_p oD) (_p (_s (_a oW oD) (_n 1)))))))))) (_B 24 (_B 20 (_B 18 (_B 17 (_L Ww) (_L Wx)) (_B 19 (_L (_p (_s oJ oA))) (_L (_p (_s oJ (_m 2 oI)))))) (_B 22 (_B 21 (_L (_p oI)) (_L Wy)) (_B 23 (_L Wz) (_L (_p rX))))) (_B 28 (_B 26 (_B 25 (_L Wp) (_L Wa)) (_B 27 (_L (_p oA)) (_L Wc))) (_B 30 (_B 29 (_L _0) (_L _0)) (_B 31 (_L _0) (_B 32 (_L _0) (_L _0))))))) (_J 16 (_C 15 0 (_J 10 (_V 10 0xc8029c05170a131d122010200c200a190734010100) (_V 10 0xc8029c05171a130d122010200c100a190734010100)) (_V 11 0x78029c0a1ba31905186f14131220103c0d200c0f060100)) (_J 10 (_C 2 0 (_V 8 0x1d1c051727162010200c0d0a0d010100) (_C 7 (-1) (_J 9 (_C 18 (-1) (_J 21 (_V 8 0x31c051707162015200c2d0a13090100) (_V 11 0x1e0029e1d1b051813163c152010200c210ab6093c050100)) (_V 3 0x201e011d0104)) (_Z 9 28)) (_V 9 0x201d031c051707162012200c2d0a2d010100))) (_J 14 (_V 8 0x517271620100d0e200c1d0a0d010100) (_J 15 (_V 8 0x517271620100d0f200c1d0a0d010100) (_J 15 (_V 8 0x5170d160d1120100d0f200c1d0a0100) (_C 1 33 (_C 7 (-1) (_C 18 (-1) (_C 11 16 (_V 7 0x220201f0110010f010a01050103) (_V 4 0x220011d011a0102)) (_V 3 0x201f011e0104)) (_V 9 0x401e0a170e162d13130e400c3a0a5a010200)) (_V 9 0x201d2d1905170716200c1d0a20085a010100))))))) 28 (_6 (_2 x h0) (_2 n.1 n.2) (_2 o.1 o.2) (_2 p.1 p.2) (_2 A B) (_2 C q.1) (_2 q.2 D) (_2 E G) (_2 H I) (_2 J K) (_2 h3 L) (_2 M N) (_2 O h4) (_2 h5 h6) (_2 iX iX) (_q iX iX iX)) (by decide+kernel)
private lemma w0(M:Site i b v k r e w)(O:0<=a)(s:g%16=0)
  (te:(k-r+w)%2=0)(K:4∣d)(z:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (t:4<=g)(ve:v=1->e=1)(T:g<=r)(B:2*g<=w+r\/2*g-i<=r)(S:5*g<=4*r\/2*g<=w+r)(wf:w<=r+i\/w=2*g+a-r)(wc:w<=2*r+i)(db:-32<=d)(C:256∣g)(V:32∣d)(W:32∣k-r+w){cash:ℤ}(p:0<=cash)(c:8*k-4*w-34-31*i<=cash):
  0<=7*k+32*r+23*e+7*w-32*g+52*i-52*v+32*d+5*cash:=by
 rcases M with ⟨U,P,y,N,I,A,R,Q,F,J,L⟩
 have D:0<=b:=Q0 y
 have E:0<=v:=Q0 N
 have u:0<=1-i-v:=Q0 I
 have x:0<=e:=Q0 A
 have G:0<=k+i:=Q0 J
 have H:0<=2*k-w-4*v+3*i-b:=Q0 L
 have l:0<=g+8*d:=Q1 z t
 have m:0<=g-256:=Q1 C t
 have q:0<=r-g:=by omega
 have f:0<=w+r-2*g\/0<=r+i-2*g:=by lia
 have n:0<=cash:=Q1 p c
 have o:0<=cash-8*k+4*w+34+31*i:=Q1 p c
 by_contra! h
 have j:0 <=-1-((7)*k+(32)*r+(23)*e+(7)*w+-32*g+(52)*i+-52*v+(32)*d+(5)*cash):=Q0 h
 obtain f|f:=f
 ·linarith only[j,l,m,D,q,f,n,o,u,x,H]
 ·linarith only[j,l,m,f,n,o,E,u,x,G]
private lemma w1(S:Site i b v k r e w)(T:0<=a)(N:g%16=0)
  (te:(k-r+w)%2=0)(R:4∣d)(V:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (W:4<=g)(A:v=1->e=1)(t:k=r-w)(C:v=1->2<=r)(u:g-d<=r+i)(db:-32<=d)(q:256∣g)(x:32∣d)(F:32∣k-r+w){cash:ℤ}(I:0<=cash)(c:8*k-4*w-34-31*i<=cash):
  0<=7*k+32*r+23*e+7*w-32*g+52*i-52*v+32*d+5*cash:=by
 rcases S with ⟨l,U,n,B,m,j,p,o,y,s,z⟩
 have O:0<=i:=Q0 l
 have P:0<=1-i-v:=Q0 m
 have Q:0<=e:=Q0 j
 have f:0 <=-v\/0<=e-1:=by clear*-l n B m j p o y s z u t C q x A;omega
 have E:0<=k-r+w/\0 <=-(k-r+w):=by clear*-l n B m j p o y s z u t C q x A;omega
 have J:0<=r+i-g+d:=by clear*-l n B m j p o y s z u t C q x A;omega
 have K:0<=d+r+2*i-g-e:=by clear*-l n B m j p o y s z u t C q x A;omega
 have G:0<=r-3*v:=by clear*-l n B m j p o y s z u t C q x A;omega
 have L:0<=k+i-3*v:=by clear*-l n B m j p o y s z u t C q x A;omega
 have H:0<=cash:=Q1 I c
 have M:0<=cash-8*k+4*w+34+31*i:=Q1 I c
 by_contra! h
 have D:0 <=-1-((7)*k+(32)*r+(23)*e+(7)*w+-32*g+(52)*i+-52*v+(32)*d+(5)*cash):=Q0 h
 obtain f|f:=f
 ·linarith only[D,O,f,E,J,G,H,Q]
 ·linarith only[D,f,E,K,G,L,H,M,P]
private lemma w2(T:Site i b v k r e w)(E:0<=a)(B:g%16=0)
  (te:(k-r+w)%2=0)(R:4∣d)(H:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (C:4<=g)(ve:v=1->e=1)(wm:w=2*g+a-r)(wv:w<=2*r+i-4*v)(va:v=1->a=1)(wp:5*w<=4*g+4*r-2*e+5*i+2)
  (A:24*d < -g->(8*d=-g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w))) \/
   (16*d=-g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w))) \/
   (d=-2/\g<=40/\(k-r+w)%4=2))(db:-32<=d)(K:256∣g)(D:32∣d)(pt:32∣k-r+w){cash:ℤ}(l:0<=cash)(c:8*k-4*w-34-31*i<=cash):
  0<=7*k+32*r+23*e+7*w-32*g+52*i-52*v+32*d+5*cash:=by
 rcases T with ⟨F,V,G,U,Q,I,W,J,rn,k0,S⟩
 have L:0<=b:=Q0 G
 have M:0<=v:=Q0 U
 have N:0<=1-i-v:=Q0 Q
 have O:0<=e:=Q0 I
 have P:0<=2*k-w-4*v+3*i-b:=Q0 S
 have n:0<=a:=Q0 E
 have h:0<=r-e-2*((r-e)/2)/\0 <=-(r-e-2*((r-e)/2)):=Q0 J
 have o:0<=g+8*d:=Q1 H C
 have p:0<=d+32:=Q0 db
 have q:0<=g-256:=Q1 K C
 have j:0<=w-2*g-a+r/\0 <=-(w-2*g-a+r):=by omega
 have s:0<=2*r+i-4*v-w:=by omega
 have t:0<=4*g+4*r-2*e+5*i+2-5*w:=by omega
 have u:0<=g+24*d\/0<=8*d+g/\0 <=-8*d-g/\0<=g-3*(g/3)-1\/0<=16*d+g/\0 <=-16*d-g/\0<=g-3*(g/3)-1:=by clear*-A D;lia
 have x:0<=g+24*d\/0<=8*d+g-1\/0 <=-8*d-g-1\/0<=9*g-8*(k-r+w)\/0<=8*(k-r+w)-11*g:=Q1 A D
 have y:0<=cash:=Q1 l c
 have z:0<=cash-8*k+4*w+34+31*i:=Q1 l c
 by_contra! f
 have m:0 <=-1-((7)*k+(32)*r+(23)*e+(7)*w+-32*g+(52)*i+-52*v+(32)*d+(5)*cash):=Q0 f
 exact Hc 26 (_B 6 (_B 3 (_B 1 (_L g) (_B 2 (_L r) (_L e))) (_B 4 (_L i) (_B 5 (_L w) (_L k)))) (_B 9 (_B 7 (_L v) (_B 8 (_L d) (_L b))) (_B 11 (_B 10 (_L a) (_L (g/3))) (_B 12 (_L ((r-e)/2)) (_L cash))))) (_B 11 (_B 5 (_B 2 (_B 1 (_L (_p (_s (_n (-1)) (_a (_a (_a (_a (_a (_a (_a (_a (_m 7 oW) (_m 32 oJ)) (_m 23 oA)) (_m 7 oD)) (_m (-32) oH)) (_m 52 lT)) (_m (-52) oI)) (_m 32 rM)) (_m 5 rX))))) (_L (_p pR))) (_B 3 (_L Wk) (_B 4 (_L Wl) (_L Wd)))) (_B 8 (_B 6 (_L (_p (_a rM (_n 32)))) (_B 7 (_L (_p (_s oH (_n 256)))) (_L (_p qE)))) (_B 9 (_L We) (_B 10 (_L Wf) (_L Wg))))) (_B 17 (_B 14 (_B 12 (_L Wh) (_B 13 (_L Wi) (_L Wj))) (_B 15 (_L (_p oI)) (_B 16 (_L (_p rX)) (_L Wp)))) (_B 20 (_B 18 (_L Wa) (_B 19 (_L (_p oA)) (_L Wb))) (_B 21 (_L _0) (_B 22 (_L _0) (_L _0)))))) (_J 12 (_V 12 0x55542934b960a480a182900d880a3c112028cde0b14690a28e9d828815550a1c19b02863a760a040cd8280) (_J 12 (_J 13 (_V 3 0x10d03140206) (_J 13 (_Z 20 13) (_J 13 (_Z 4 13) (_J 13 (_V 12 0x66c80a4f502029244400a441ee029026600a3c27a428dd7b80a219b202870a5f0a189380284d7b80a0424e0280) (_C 11 85 (_V 11 0x1b80a581460291281009900a38bc34482c061828a9d062004dc030800) (_V 11 0x7604039601d4900e4805758039110400a40456028f16210a35fe5429427000a2c134ea0385ec080a081ae0280)))))) (_V 12 0x55542934b960a480a182900d880a3c19b028cde0b14690a28e9d828815550a1c11202863a760a040cd8280))) 20 (_6 m n h.1 (_2 h.2 o) p (_2 q L) j.1 (_2 j.2 s) t (_2 u x) M (_2 y z) N (_2 O P) iX (_2 iX iX)) (by decide+kernel)
lemma lQX(q:g=0->(i=1\/v=1)->e=0)(p:g=0->r=1->w=1->k<=1)(Q:Frame j l i b v k r e w g a z u n D)(V:4<=j)(W:1<=l)(L:l+3<=j)(h:2<=l)(I:l=5){cash:ℤ}(o:0<=cash)(d:8*k-4*w-34-31*i<=cash):
  0<=7*k+32*r-29*e+7*w-32*g+52*i-52*v+32*((2:ℤ)^l*D)+52*(if 0<g then e else 0)+5*cash:=by
 obtain⟨st,an,zn,gd,zd,ord,lo,cs⟩:=Q
 have c:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ V) gd
 have O:g%8=0:=by omega
 have c:=Int.dvd_iff_emod_eq_zero.mp c
 have z4:4∣z:=dvd_trans (show (2:ℤ)^2∣2^j from pow_dvd_pow _ oQ) zd
 have N:=upM j l g (2^l) u D z (k-r+w) (.inl L) rfl gd zd (by linarith only[ord]) lo
 have t:=N.2 h
 have m:4∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^2∣2^l from pow_dvd_pow _ h) _
 have B:(k-r+w)%2=0:=by
  have U:(2:ℤ)∣2^l:=by simpa using pow_dvd_pow (2:ℤ) W
  have hm:(2:ℤ)∣2^l*u:=dvd_mul_of_dvd_left U _
  omega
 have x:256∣g:=dvd_trans (show (2:ℤ)^8∣2^j from pow_dvd_pow _ oQ) gd
 have zp:256∣z:=dvd_trans (show (2:ℤ)^8∣2^j from pow_dvd_pow _ oQ) zd
 have y:32∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^5∣2^l from pow_dvd_pow _ oQ) _
 have A:32∣k-r+w:=by
  have hu:32∣(2:ℤ)^l*u:=dvd_mul_of_dvd_left (show (2:ℤ)^5∣2^l from pow_dvd_pow _ oQ) _
  rw[ord] at hu
  omega
 have s:-32<=(2:ℤ)^l*D:=by rw[I];norm_num;omega
 rcases cs with ⟨G,wi,zero,z3,zl⟩|⟨H,zz,J,F⟩
 ·rw[if_neg (by omega: ¬0<g),mul_zero,add_zero]
  exact wZ st an c B m t G wi zero z3 zl (q G) (p G) s x y A o d
 rcases F with ⟨R,E,P,wf,wc⟩|⟨kn,lg,vr,un,np,wa⟩|⟨wm,wv,wp,va⟩
 ·have f:=w0 st an c B m t H J R E P wf wc s x y A o d
  rw[if_pos (by omega:0<g)]
  linarith only[f]
 ·have f:=w1 st an c B m t H J kn vr lg s x y A o d
  rw[if_pos (by omega:0<g)]
  linarith only[f]
 have M:24*((2:ℤ)^l*D) < -g->(8*((2:ℤ)^l*D)=-g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w))) \/
   (16*((2:ℤ)^l*D)=-g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w))) \/
   (((2:ℤ)^l*D)=-2/\g<=40/\(k-r+w)%4=2):=by
  intro C
  have K:=upK j l g (2^l) u D oQ (.inl L) rfl gd oQ lo C
  rw[zz,zero_add] at ord
  rw[ord] at K
  rcases K with h|h|⟨S,hg,T⟩
  ·exact Or.inl h
  ·exact Or.inr (Or.inl h)
  ·exact Or.inr (Or.inr ⟨S,by omega,T⟩)
 have f:=w2 st an c B m t H J wm wv va wp M s x y A o d
 rw[if_pos (by omega:0<g)]
 linarith only[f]
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTLongLow69
section ProofsTLongArc69
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 1800000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D d:ℤ}{j l:ℕ}
private lemma wb(O:Site i b v k r e w)(Q:0<=a)(q:g%16=0)
  (u:(k-r+w)%2=0)(L:4∣d)(R:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (G:g=0)(A:w<=r+i)(zero:w<0 -> -w<=k)(P:v=1->2<=r/\w<=0/\(w<0->1-w<=k))(zl:-(k-r+w)<=d\/k-r+w<=d)(c:(i=1\/v=1)->e=0)(f:r=1->w=1->k<=1)(db:-16<=d)(S:128∣g)(U:16∣d)(V:16∣k-r+w):
  0<=26*k+26*r-52*e-5*w-26*g+47*i-79*v+26*d:=by
 rcases O with ⟨I,B,p,x,J,C,E,D,N,K,t⟩
 have m:i=0->r=1->w<=0:=by
  intro H M
  clear*-H M A f u t p x
  omega
 clear*-I B p x J C E D N K t u G A zero P zl c m
 have o:i=0/\v=0\/e=0:=by omega
 clear c
 subst g
 rcases zl with y|y
 ·rcases o with ⟨j,l⟩|s
  ·by_cases h:r=1<;>lia
  ·omega
 ·by_cases h:w<0
  ·rcases o with ⟨j,l⟩|s<;>lia
  ·rcases o with ⟨j,l⟩|s
   ·have T:e<=k:=by by_cases z:k=0<;>omega
    omega
   ·by_cases n:k<0
    ·have W:1<=w:=by omega
     lia
    ·omega
private lemma wd(I:Site i b v k r e w)(J:0<=a)(n:g%16=0)
  (T:(k-r+w)%2=0)(G:4∣d)(x:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (A:4<=g)(U:v=1->e=1)(P:g<=r)(z:2*g<=w+r\/2*g-i<=r)(N:5*g<=4*r\/2*g<=w+r)(wf:w<=r+i\/w=2*g+a-r)(W:w<=2*r+i)(db:-16<=d)(O:128∣g)(Q:16∣d)(R:16∣k-r+w):
  0<=26*k+26*r+5*e-5*w-26*g+47*i-79*v+26*d:=by
 rcases I with ⟨C,K,u,V,D,y,M,L,S,E,H⟩
 have o:0<=i:=Q0 C
 have p:0<=b:=Q0 u
 have q:0<=1-i-v:=Q0 D
 have s:0<=e:=Q0 y
 have B:0<=k+i:=Q0 E
 have t:0<=2*k-w-4*v+3*i-b:=Q0 H
 have j:0<=g+8*d:=Q1 x A
 have l:0<=g-128:=by omega
 have m:0<=r-g:=by omega
 have c:0<=w+r-2*g\/0<=r+i-2*g:=by omega
 by_contra! f
 have h:0 <=-1-((26)*k+(26)*r+(5)*e+-5*w+-26*g+(47)*i+-79*v+(26)*d):=Q0 f
 obtain c|c:=c
 ·linarith only[h,o,j,l,p,m,c,q,s,t]
 ·linarith only[h,o,j,l,p,c,q,s,B,t]
private lemma ws(Q:Site i b v k r e w)(R:0<=a)(I:g%16=0)
  (W:(k-r+w)%2=0)(P:4∣d)(T:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (U:4<=g)(B:v=1->e=1)(x:k=r-w)(D:v=1->2<=r)(y:g-d<=r+i)(db:-16<=d)(t:128∣g)(z:16∣d)(V:16∣k-r+w):
  0<=26*k+26*r+5*e-5*w-26*g+47*i-79*v+26*d:=by
 rcases Q with ⟨l,S,h,C,m,j,s,q,A,n,o⟩
 have M:0<=i:=Q0 l
 have J:0<=b:=Q0 h
 have N:0<=1-i-v:=Q0 m
 have K:0<=e:=Q0 j
 have O:0<=k+i:=Q0 n
 have L:0<=2*k-w-4*v+3*i-b:=Q0 o
 have E:0<=r+i-g+d:=by clear*-l h C m j s q A n o y x D t z B;omega
 have G:0<=d+r+2*i-g-e:=by clear*-l h C m j s q A n o y x D t z B;omega
 have H:0<=r-3*v:=by clear*-l h C m j s q A n o y x D t z B;omega
 have c:0<=d-g\/0<=r-15:=by clear*-l h C m j s q A n o y x D t z B;omega
 have u:0<=3*k+3*i-r-4*v-b:=by clear*-l h C m j s q A n o y x D t z B;omega
 by_contra! f
 have p:0 <=-1-((26)*k+(26)*r+(5)*e+-5*w+-26*g+(47)*i+-79*v+(26)*d):=Q0 f
 obtain c|c:=c
 ·linarith only[p,J,E,H,c,u,K,O,L]
 ·linarith only[p,M,J,G,c,u,N,K,L]
private lemma wt(st:Site i b v k r e w)(o:0<=a)(H:g%16=0)
  (te:(k-r+w)%2=0)(m:4∣d)(N:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (Q:4<=g)(ve:v=1->e=1)(n:w=2*g+a-r)(wv:w<=2*r+i-4*v)(va:v=1->a=1)(wp:5*w<=4*g+4*r-2*e+5*i+2)
  (G:24*d < -g->(8*d=-g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w))) \/
   (16*d=-g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w))) \/
   (d=-2/\g<=40/\(k-r+w)%4=2))(db:-16<=d)(gp:128∣g)(K:16∣d)(pt:16∣k-r+w):
  0<=26*k+26*r+5*e-5*w-26*g+47*i-79*v+26*d:=by
 rcases st with ⟨J,bi,M,L,iv,q,P,I,rn,k0,so⟩
 have R:0<=i:=Q0 J
 have S:0<=b:=Q0 M
 have T:0<=v:=Q0 L
 have U:0<=1-i-v:=Q0 iv
 have V:0<=e:=Q0 q
 have W:0<=1-e:=Q0 P
 have F:0<=2*k-w-4*v+3*i-b:=Q0 so
 have s:0<=a:=Q0 o
 have j:0<=r-e-2*((r-e)/2)/\0 <=-(r-e-2*((r-e)/2)):=Q0 I
 have t:0<=g+8*d:=Q1 N Q
 have u:0<=d+16:=by omega
 have x:0<=g-128:=by omega
 have l:0<=w-2*g-a+r/\0 <=-(w-2*g-a+r):=by omega
 have y:0<=2*r+i-4*v-w:=by omega
 have z:0<=4*g+4*r-2*e+5*i+2-5*w:=by omega
 have A:0 <=-v\/0<=a-1/\0<=1-a:=by lia
 have B:0<=g+24*d\/0<=8*d+g/\0 <=-8*d-g/\0<=g-3*(g/3)-1\/0<=16*d+g/\0 <=-16*d-g/\0<=g-3*(g/3)-1:=by clear*-G K;lia
 have C:0<=g+24*d\/0<=8*d+g-1\/0 <=-8*d-g-1\/0<=9*g-8*(k-r+w)\/0<=8*(k-r+w)-11*g:=Q1 G K
 have D:0<=3*r-2*g-a+2*i-3*v-1\/0<=3*(g/3)-g:=by
  by_cases h:0<=3*r-2*g-a+2*i-3*v-1
  ·exact Or.inl h
  have E:i=0/\v=0/\w=2*r:=Q3 h n wv J L
  have c:a+e<=1:=Q2 wp n E
  have m:3*(r-e)=2*g+a-3*e:=Q1 n E
  have O:a=e:=Q3 I m c o q
  have ze:a=0/\e=0:=Q4 O c o q
  right
  clear*-ze n E
  omega
 by_contra! f
 have p:0 <=-1-((26)*k+(26)*r+(5)*e+-5*w+-26*g+(47)*i+-79*v+(26)*d):=Q0 f
 exact Hc 18 (_B 6 (_B 3 (_B 1 (_L g) (_B 2 (_L r) (_L e))) (_B 4 (_L i) (_B 5 (_L w) (_L k)))) (_B 9 (_B 7 (_L v) (_B 8 (_L d) (_L b))) (_B 10 (_L a) (_B 11 (_L (g/3)) (_L ((r-e)/2)))))) (_B 13 (_B 6 (_B 3 (_B 1 (_L (_p (_s (_n (-1)) (_a (_a (_a (_a (_a (_a (_a (_m 26 oW) (_m 26 oJ)) (_m 5 oA)) (_m (-5) oD)) (_m (-26) oH)) (_m 47 lT)) (_m (-79) oI)) (_m 26 rM))))) (_B 2 (_L (_p lT)) (_L (_p pR)))) (_B 4 (_L Wk) (_B 5 (_L Wl) (_L Wd)))) (_B 9 (_B 7 (_L (_p (_a rM (_n 16)))) (_B 8 (_L Wq) (_L (_p qE)))) (_B 11 (_B 10 (_L We) (_L Wf)) (_B 12 (_L Wg) (_L Wh))))) (_B 20 (_B 16 (_B 14 (_L Wn) (_B 15 (_L Wi) (_L Wj))) (_B 18 (_B 17 (_L (_p oI)) (_L Wm)) (_B 19 (_L Wa) (_L (_p oA))))) (_B 23 (_B 21 (_L Wc) (_B 22 (_L Wb) (_L _0))) (_B 25 (_B 24 (_L _0) (_L _0)) (_B 26 (_L _0) (_L _0)))))) (_J 14 (_V 11 0x9c153c1324120d0e480ba8099c080b07a8023c010c00) (_J 14 (_J 17 (_C 11 42 (_J 15 (_V 3 0x10f03160207) (_J 15 (_Z 22 15) (_J 15 (_Z 5 15) (_J 15 (_V 11 0x2818041514140c121c10010f0c0904080f0714040c02) (_V 11 0x50181414401174100d0f3c0b400a1a070d0528040400))))) (_J 15 (_V 3 0x10f03160207) (_J 15 (_Z 22 15) (_J 15 (_Z 5 15) (_J 15 (_V 11 0x14c0a55904ff048483c05e0289014c0a20141d041405e0282c4011400) (_J 13 (_C 1 86 (_C 3 0 (_V 10 0x3c1a281914137c1138100d0f7c0a1a070d050400) (_V 10 0x50029a04400a600df0293410f012d0a5818b028d7c0c0b700a1808802831400)) (_V 9 0x2200a640570293410f012d0a5818b028d7c0c0b700a1805002811400)) (_V 11 0x1280a63e04c06d0291410f25167419440b02280a280cc028694031400))))))) (_Z 23 17)) (_V 11 0x6815281318120d0e300b700968080307700228010800))) 22 (_6 p (_2 R s) j.1 (_2 j.2 t) u (_2 x S) (_2 l.1 l.2) (_2 y z) A (_2 B C) (_2 T D) (_2 U V) W (_2 F iX) (_2 iX iX) (_2 iX iX)) (by decide+kernel)
lemma lRv(o:g=0->(i=1\/v=1)->e=0)(m:g=0->r=1->w=1->k<=1)(O:Frame j l i b v k r e w g a z u n D)(T:4<=j)(U:1<=l)(J:l+3<=j)(h:2<=l)(G:l=4):
  0<=26*k+26*r-52*e-5*w-26*g+47*i-79*v+26*((2:ℤ)^l*D)+57*(if 0<g then e else 0):=by
 obtain⟨st,an,zn,gd,zd,ord,lo,cs⟩:=O
 have c:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ T) gd
 have M:g%8=0:=by omega
 have c:=Int.dvd_iff_emod_eq_zero.mp c
 have z4:4∣z:=dvd_trans (show (2:ℤ)^2∣2^j from pow_dvd_pow _ oQ) zd
 have L:=upM j l g (2^l) u D z (k-r+w) (.inl J) rfl gd zd (by linarith only[ord]) lo
 have q:=L.2 h
 have f:4∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^2∣2^l from pow_dvd_pow _ h) _
 have y:(k-r+w)%2=0:=by
  have S:(2:ℤ)∣2^l:=by simpa using pow_dvd_pow (2:ℤ) U
  have hm:(2:ℤ)∣2^l*u:=dvd_mul_of_dvd_left S _
  omega
 have s:128∣g:=dvd_trans (show (2:ℤ)^7∣2^j from pow_dvd_pow _ oQ) gd
 have zp:128∣z:=dvd_trans (show (2:ℤ)^7∣2^j from pow_dvd_pow _ oQ) zd
 have t:16∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^4∣2^l from pow_dvd_pow _ oQ) _
 have x:16∣k-r+w:=by
  have W:16∣(2:ℤ)^l*u:=dvd_mul_of_dvd_left (show (2:ℤ)^4∣2^l from pow_dvd_pow _ oQ) _
  rw[ord] at W
  omega
 have p:-16<=(2:ℤ)^l*D:=by rw[G];norm_num;omega
 rcases cs with ⟨C,wi,zero,z3,zl⟩|⟨E,zz,H,V⟩
 ·rw[if_neg (by omega: ¬0<g),mul_zero,add_zero]
  exact wb st an c y f q C wi zero z3 zl (o C) (m C) p s t x
 rcases V with ⟨P,B,N,wf,wc⟩|⟨F,lg,vr,un,np,wa⟩|⟨wm,wv,wp,va⟩
 ·have d:=wd st an c y f q E H P B N wf wc p s t x
  rw[if_pos (by omega:0<g)]
  linarith only[d]
 ·have d:=ws st an c y f q E H F vr lg p s t x
  rw[if_pos (by omega:0<g)]
  linarith only[d]
 have K:24*((2:ℤ)^l*D) < -g->(8*((2:ℤ)^l*D)=-g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w))) \/
   (16*((2:ℤ)^l*D)=-g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w))) \/
   (((2:ℤ)^l*D)=-2/\g<=40/\(k-r+w)%4=2):=by
  intro A
  have I:=upK j l g (2^l) u D oQ (.inl J) rfl gd oQ lo A
  rw[zz,zero_add] at ord
  rw[ord] at I
  rcases I with h|h|⟨Q,hg,R⟩
  ·exact Or.inl h
  ·exact Or.inr (Or.inl h)
  ·exact Or.inr (Or.inr ⟨Q,by omega,R⟩)
 have d:=wt st an c y f q E H wm wv va wp K p s t x
 rw[if_pos (by omega:0<g)]
 linarith only[d]
end ProximityPrize.SubmissionBinaryLower.T60
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 1800000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D d:ℤ}{j l:ℕ}
private lemma wH(O:Site i b v k r e w)(Q:0<=a)(q:g%16=0)
  (u:(k-r+w)%2=0)(L:4∣d)(R:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (G:g=0)(A:w<=r+i)(zero:w<0 -> -w<=k)(P:v=1->2<=r/\w<=0/\(w<0->1-w<=k))(zl:-(k-r+w)<=d\/k-r+w<=d)(c:(i=1\/v=1)->e=0)(f:r=1->w=1->k<=1)(db:-16<=d)(S:128∣g)(U:16∣d)(V:16∣k-r+w):
  0<=57*k+57*r-114*e-11*w-57*g+129*i-138*v+57*d:=by
 rcases O with ⟨I,B,p,x,J,C,E,D,N,K,t⟩
 have m:i=0->r=1->w<=0:=by
  intro H M
  clear*-H M A f u t p x
  omega
 clear*-I B p x J C E D N K t u G A zero P zl c m
 have o:i=0/\v=0\/e=0:=by omega
 clear c
 subst g
 rcases zl with y|y
 ·rcases o with ⟨j,l⟩|s
  ·by_cases h:r=1<;>lia
  ·omega
 ·by_cases h:w<0
  ·rcases o with ⟨j,l⟩|s<;>lia
  ·rcases o with ⟨j,l⟩|s
   ·have T:e<=k:=by by_cases z:k=0<;>omega
    omega
   ·by_cases n:k<0
    ·have W:1<=w:=by omega
     lia
    ·omega
private lemma wI(I:Site i b v k r e w)(J:0<=a)(n:g%16=0)
  (T:(k-r+w)%2=0)(G:4∣d)(x:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (A:4<=g)(U:v=1->e=1)(P:g<=r)(z:2*g<=w+r\/2*g-i<=r)(N:5*g<=4*r\/2*g<=w+r)(wf:w<=r+i\/w=2*g+a-r)(W:w<=2*r+i)(db:-16<=d)(O:128∣g)(Q:16∣d)(R:16∣k-r+w):
  0<=57*k+57*r-15*e-11*w-57*g+129*i-138*v+57*d:=by
 rcases I with ⟨C,K,u,V,D,L,y,M,S,E,H⟩
 have o:0<=i:=Q0 C
 have p:0<=b:=Q0 u
 have q:0<=1-i-v:=Q0 D
 have s:0<=1-e:=Q0 y
 have B:0<=k+i:=Q0 E
 have t:0<=2*k-w-4*v+3*i-b:=Q0 H
 have j:0<=g+8*d:=Q1 x A
 have l:0<=g-128:=by omega
 have m:0<=r-g:=by omega
 have c:0<=w+r-2*g\/0<=r+i-2*g:=by omega
 by_contra! f
 have h:0 <=-1-((57)*k+(57)*r+-15*e+-11*w+-57*g+(129)*i+-138*v+(57)*d):=Q0 f
 obtain c|c:=c
 ·linarith only[h,o,j,l,p,m,c,q,s,t]
 ·linarith only[h,o,j,l,p,c,q,s,B,t]
private lemma wJ(O:Site i b v k r e w)(P:0<=a)(I:g%16=0)
  (U:(k-r+w)%2=0)(N:4∣d)(R:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (S:4<=g)(y:v=1->e=1)(s:k=r-w)(A:v=1->2<=r)(t:g-d<=r+i)(db:-16<=d)(p:128∣g)(u:16∣d)(T:16∣k-r+w):
  0<=57*k+57*r-15*e-11*w-57*g+129*i-138*v+57*d:=by
 rcases O with ⟨q,Q,f,z,h,m,o,n,x,j,l⟩
 have J:0<=b:=Q0 f
 have K:0<=1-i-v:=Q0 h
 have L:0<=k+i:=Q0 j
 have M:0<=2*k-w-4*v+3*i-b:=Q0 l
 have C:0<=r+i-g+d:=by clear*-q f z h m o n x j l t s A p u y;omega
 have D:0<=d+r+2*i-g-e:=by clear*-q f z h m o n x j l t s A p u y;omega
 have E:0<=k+i-3*v:=by clear*-q f z h m o n x j l t s A p u y;omega
 have G:0<=d-g+r\/0 <=-i\/0<=r-3:=by clear*-q f z h m o n x j l t s A p u y;omega
 have H:0<=3*k+3*i-r-4*v-b:=by clear*-q f z h m o n x j l t s A p u y;omega
 by_contra! c
 have B:0 <=-1-((57)*k+(57)*r+-15*e+-11*w+-57*g+(129)*i+-138*v+(57)*d):=Q0 c
 exact Hc 14 (_B 4 (_B 2 (_B 1 (_L g) (_L r)) (_B 3 (_L e) (_L i))) (_B 6 (_B 5 (_L w) (_L k)) (_B 7 (_L v) (_B 8 (_L d) (_L b))))) (_B 5 (_B 2 (_B 1 (_L WM) (_L (_p qE))) (_B 3 (_L WE) (_B 4 (_L Wt) (_L Wr)))) (_B 7 (_B 6 (_L WN) (_L Ws)) (_B 8 (_L Wa) (_B 9 (_L Wo) (_L Wb))))) (_J 5 (_V 8 0x21090b0821055e042d035d0221010300) (_J 5 (_V 8 0x21090b0821055e042d037e0221010300) (_V 9 0x37093707160616056d044b03d2024d010500))) 10 (_8 B J C (_2 D E) G H K (_2 L M)) (by decide+kernel)
private lemma wK(st:Site i b v k r e w)(o:0<=a)(H:g%16=0)
  (te:(k-r+w)%2=0)(m:4∣d)(N:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (Q:4<=g)(ve:v=1->e=1)(n:w=2*g+a-r)(wv:w<=2*r+i-4*v)(va:v=1->a=1)(wp:5*w<=4*g+4*r-2*e+5*i+2)
  (G:24*d < -g->(8*d=-g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w))) \/
   (16*d=-g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w))) \/
   (d=-2/\g<=40/\(k-r+w)%4=2))(db:-16<=d)(gp:128∣g)(K:16∣d)(pt:16∣k-r+w):
  0<=57*k+57*r-15*e-11*w-57*g+129*i-138*v+57*d:=by
 rcases st with ⟨J,bi,M,L,iv,q,P,I,rn,k0,F⟩
 have R:0<=i:=Q0 J
 have S:0<=b:=Q0 M
 have T:0<=v:=Q0 L
 have U:0<=e:=Q0 q
 have V:0<=1-e:=Q0 P
 have W:0<=2*k-w-4*v+3*i-b:=Q0 F
 have s:0<=a:=Q0 o
 have j:0<=r-e-2*((r-e)/2)/\0 <=-(r-e-2*((r-e)/2)):=Q0 I
 have t:0<=g+8*d:=Q1 N Q
 have u:0<=d+16:=by omega
 have x:0<=g-128:=by omega
 have l:0<=w-2*g-a+r/\0 <=-(w-2*g-a+r):=by omega
 have y:0<=2*r+i-4*v-w:=by omega
 have z:0<=4*g+4*r-2*e+5*i+2-5*w:=by omega
 have A:0 <=-v\/0<=a-1/\0<=1-a:=by lia
 have B:0<=g+24*d\/0<=8*d+g/\0 <=-8*d-g/\0<=g-3*(g/3)-1\/0<=16*d+g/\0 <=-16*d-g/\0<=g-3*(g/3)-1:=by clear*-G K;lia
 have C:0<=g+24*d\/0<=8*d+g-1\/0 <=-8*d-g-1\/0<=9*g-8*(k-r+w)\/0<=8*(k-r+w)-11*g:=Q1 G K
 have D:0<=3*r-2*g-a+2*i-3*v-1\/0<=3*(g/3)-g:=by
  by_cases h:0<=3*r-2*g-a+2*i-3*v-1
  ·exact Or.inl h
  have E:i=0/\v=0/\w=2*r:=Q3 h n wv J L
  have c:a+e<=1:=Q2 wp n E
  have m:3*(r-e)=2*g+a-3*e:=Q1 n E
  have O:a=e:=Q3 I m c o q
  have ze:a=0/\e=0:=Q4 O c o q
  right
  clear*-ze n E
  omega
 by_contra! f
 have p:0 <=-1-((57)*k+(57)*r+-15*e+-11*w+-57*g+(129)*i+-138*v+(57)*d):=Q0 f
 exact Hc 19 (_B 6 (_B 3 (_B 1 (_L g) (_B 2 (_L r) (_L e))) (_B 4 (_L i) (_B 5 (_L w) (_L k)))) (_B 9 (_B 7 (_L v) (_B 8 (_L d) (_L b))) (_B 10 (_L a) (_B 11 (_L (g/3)) (_L ((r-e)/2)))))) (_B 14 (_B 7 (_B 3 (_B 1 (_L WM) (_B 2 (_L (_p lT)) (_L (_p pR)))) (_B 5 (_B 4 (_L Wk) (_L Wl)) (_B 6 (_L Wd) (_L (_p (_a rM (_n 16))))))) (_B 10 (_B 8 (_L Wq) (_B 9 (_L (_p qE)) (_L We))) (_B 12 (_B 11 (_L Wf) (_L Wg)) (_B 13 (_L Wh) (_L Wn))))) (_B 21 (_B 17 (_B 15 (_L Wi) (_B 16 (_L Wj) (_L (_p oI)))) (_B 19 (_B 18 (_L Wm) (_L (_p oA))) (_B 20 (_L Wc) (_L Wb)))) (_B 25 (_B 23 (_B 22 (_L _0) (_L _0)) (_B 24 (_L _0) (_L _0))) (_B 27 (_B 26 (_L _0) (_L _0)) (_B 28 (_L _0) (_L _0)))))) (_J 14 (_V 11 0x201029402e00a4eac3ab03006c028b09f80a2420102888d0709f80a081cc02814800) (_J 14 (_J 17 (_J 15 (_V 3 0x10f03150207) (_J 15 (_Z 21 15) (_J 15 (_Z 5 15) (_J 15 (_V 11 0x5b00a50096029301300a413c3c19c028905b00a20501c047428506700a080c602812800) (_C 5 91 (_C 11 42 (_V 11 0x58029801280a4c07a029102480a40e43ce02c07a028a72073905b0040800) (_C 9 1 (_V 11 0x86029903c00a6006a029708100a441bc029001190a3c28a028a01080a1b0c1407802832000) (_C 4 171 (_V 6 0x101a08190817010f08091b07) (_J 13 (_C 3 0 (_C 5 90 (_V 7 0xa1b021a081c0412010f020c0307) (_V 10 0x14069c8706c46b8570c343c306c28178828681010200)) (_V 10 0x9880a6c16c029802980a48047428fd915010c0a30159028b0fb00a180b602832800)) (_Z 27 25))))) (_V 9 0xb017781301700a448c3d1c5405c028a04000a1804a02810800)))))) (_Z 22 17)) (_V 11 0x402029405c00a4c080428e01580a300d8028b13f00a2440202886f0713f00a0839802819000))) 21 (_6 p (_2 R s) (_2 j.1 j.2) (_2 t u) x (_2 S l.1) (_2 l.2 y) (_2 z A) B (_2 C T) (_2 D U) (_2 V W) (_2 iX iX) (_2 iX iX) (_2 iX iX) (_2 iX iX)) (by decide+kernel)
lemma lRw(o:g=0->(i=1\/v=1)->e=0)(m:g=0->r=1->w=1->k<=1)(O:Frame j l i b v k r e w g a z u n D)(T:4<=j)(U:1<=l)(J:l+3<=j)(h:2<=l)(G:l=4):
  0<=57*k+57*r-114*e-11*w-57*g+129*i-138*v+57*((2:ℤ)^l*D)+99*(if 0<g then e else 0):=by
 obtain⟨st,an,zn,gd,zd,ord,lo,cs⟩:=O
 have c:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ T) gd
 have M:g%8=0:=by omega
 have c:=Int.dvd_iff_emod_eq_zero.mp c
 have z4:4∣z:=dvd_trans (show (2:ℤ)^2∣2^j from pow_dvd_pow _ oQ) zd
 have L:=upM j l g (2^l) u D z (k-r+w) (.inl J) rfl gd zd (by linarith only[ord]) lo
 have q:=L.2 h
 have f:4∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^2∣2^l from pow_dvd_pow _ h) _
 have y:(k-r+w)%2=0:=by
  have S:(2:ℤ)∣2^l:=by simpa using pow_dvd_pow (2:ℤ) U
  have hm:(2:ℤ)∣2^l*u:=dvd_mul_of_dvd_left S _
  omega
 have s:128∣g:=dvd_trans (show (2:ℤ)^7∣2^j from pow_dvd_pow _ oQ) gd
 have zp:128∣z:=dvd_trans (show (2:ℤ)^7∣2^j from pow_dvd_pow _ oQ) zd
 have t:16∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^4∣2^l from pow_dvd_pow _ oQ) _
 have x:16∣k-r+w:=by
  have W:16∣(2:ℤ)^l*u:=dvd_mul_of_dvd_left (show (2:ℤ)^4∣2^l from pow_dvd_pow _ oQ) _
  rw[ord] at W
  omega
 have p:-16<=(2:ℤ)^l*D:=by rw[G];norm_num;omega
 rcases cs with ⟨C,wi,zero,z3,zl⟩|⟨E,zz,H,V⟩
 ·rw[if_neg (by omega: ¬0<g),mul_zero,add_zero]
  exact wH st an c y f q C wi zero z3 zl (o C) (m C) p s t x
 rcases V with ⟨P,B,N,wf,wc⟩|⟨F,lg,vr,un,np,wa⟩|⟨wm,wv,wp,va⟩
 ·have d:=wI st an c y f q E H P B N wf wc p s t x
  rw[if_pos (by omega:0<g)]
  linarith only[d]
 ·have d:=wJ st an c y f q E H F vr lg p s t x
  rw[if_pos (by omega:0<g)]
  linarith only[d]
 have K:24*((2:ℤ)^l*D) < -g->(8*((2:ℤ)^l*D)=-g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w))) \/
   (16*((2:ℤ)^l*D)=-g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w))) \/
   (((2:ℤ)^l*D)=-2/\g<=40/\(k-r+w)%4=2):=by
  intro A
  have I:=upK j l g (2^l) u D oQ (.inl J) rfl gd oQ lo A
  rw[zz,zero_add] at ord
  rw[ord] at I
  rcases I with h|h|⟨Q,hg,R⟩
  ·exact Or.inl h
  ·exact Or.inr (Or.inl h)
  ·exact Or.inr (Or.inr ⟨Q,by omega,R⟩)
 have d:=wK st an c y f q E H wm wv va wp K p s t x
 rw[if_pos (by omega:0<g)]
 linarith only[d]
end ProximityPrize.SubmissionBinaryLower.T60
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 1800000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D d:ℤ}{j l:ℕ}
private lemma wX(st:Site i b v k r e w)(an:0<=a)(T:g%16=0)
  (W:(k-r+w)%2=0)(wa:4∣d)(dp:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (g0:g=0)(F:w<=r+i)(zero:w<0 -> -w<=k)(y:v=1->2<=r/\w<=0/\(w<0->1-w<=k))(zl:-(k-r+w)<=d\/k-r+w<=d)(s:(i=1\/v=1)->e=0)(R:r=1->w=1->k<=1)(db:-16<=d)(gp:128∣g)(pd:16∣d)(pt:16∣k-r+w){cash:ℤ}(t:0<=cash)(c:8*k-4*w-34-31*i<=cash):
  0<=19*k+21*r-40*e-3*w-21*g+38*i-49*v+21*d+1*cash:=by
 rcases st with ⟨f,bi,A,m,l,en,x,u,V,n,S⟩
 have U:i≠1/\v≠1\/e=0:=by by_cases h:i=1\/v=1;exact Or.inr (s h);push Not at h;exact Or.inl h
 have h0:0<=i:=Q0 f
 have h2:0<=b:=Q0 A
 have h3:0<=v:=Q0 m
 have h4:0<=1-i-v:=Q0 l
 have h6:0<=1-e:=Q0 x
 have h8:0<=k+i:=Q0 n
 have h9:0<=2*k-w-4*v+3*i-b:=Q0 S
 have o:0<=r-e-2*((r-e)/2)/\0 <=-(r-e-2*((r-e)/2)):=Q0 u
 have p:0<=k-r+w-16*((k-r+w)/16)/\0 <=-(k-r+w-16*((k-r+w)/16)):=Q0 pt
 have B:0<=d+16:=Q0 db
 have C:0 <=-i\/0 <=-e:=Q4 U f m l
 have D:0 <=-v\/0 <=-e:=Q4 U f m l
 have q:0<=g/\0 <=-(g):=Q0 g0
 have E:0<=r+i-w:=Q0 F
 have G:0 <=-v\/0<=r-2/\0 <=-w:=Q4 m f l y
 have H:0<=d+k-r+w\/0<=d-k+r-w:=Q0 zl
 have I:0<=w+2*k+3*i-e:=by clear*-f W u x zero n;omega
 have J:0<=w+2*k+3*i-3*v:=by clear*-f m l y zero n S A;omega
 have K:0<=r-e:=Q4 u x en V
 have L:0<=r-2*v:=Q3 l f m y V
 have M:0<=d+r+2*i-e\/0<=d+k+i:=by clear*-zl F zero f W u x n;omega
 have N:0<=k+w+i:=Q2 f n zero
 have O:0<=k+w+i-v:=by clear*-f n zero y S A m l;omega
 have P:0<=cash:=Q1 t c
 have Q:0<=cash-8*k+4*w+34+31*i:=Q1 t c
 by_contra! j
 have z:0 <=-1-((19)*k+(21)*r+-40*e+-3*w+-21*g+(38)*i+-49*v+(21)*d+(1)*cash):=by clear*-j;lia
 exact Hc 14 (_B 7 (_B 3 (_B 1 (_L g) (_B 2 (_L r) (_L e))) (_B 5 (_B 4 (_L i) (_L w)) (_B 6 (_L k) (_L v)))) (_B 10 (_B 8 (_L d) (_B 9 (_L b) (_L (0:ℤ)))) (_B 12 (_B 11 (_L (0:ℤ)) (_L ((r-e)/2))) (_B 13 (_L cash) (_L ((k-r+w)/16)))))) (_B 16 (_B 8 (_B 4 (_B 2 (_B 1 (_L (_p (_s (_n (-1)) (_a (_a (_a (_a (_a (_a (_a (_a (_m 19 oW) (_m 21 oJ)) (_m (-40) oA)) (_m (-3) oD)) (_m (-21) oH)) (_m 38 lT)) (_m (-49) oI)) (_m 21 rM)) (_m 1 rX))))) (_L (_p lT))) (_B 3 (_L Wk) (_L Wl))) (_B 6 (_B 5 (_L WF) (_L WG)) (_B 7 (_L (_p (_a rM (_n 16)))) (_L Wu)))) (_B 12 (_B 10 (_B 9 (_L Wv) (_L (_p qE))) (_B 11 (_L (_p oH)) (_L (_p (_g oH))))) (_B 14 (_B 13 (_L (_p (_s (_a oJ lT) oD))) (_L WL)) (_B 15 (_L Ww) (_L (_p (_s (_a (_a oD (_m 2 oW)) (_m 3 lT)) oA))))))) (_B 24 (_B 20 (_B 18 (_B 17 (_L Wx) (_L (_p (_s oJ oA)))) (_B 19 (_L (_p (_s oJ (_m 2 oI)))) (_L (_p oI)))) (_B 22 (_B 21 (_L Wy) (_L (_p (_a (_a oW oD) lT)))) (_B 23 (_L Wz) (_L (_p rX))))) (_B 28 (_B 26 (_B 25 (_L Wp) (_L Wa)) (_B 27 (_L Wc) (_L Wo))) (_B 30 (_B 29 (_L Wb) (_L _0)) (_B 31 (_L _0) (_L _0)))))) (_J 14 (_J 7 (_J 8 (_C 5 0 (_V 11 0x2e1d161c011727132811150e020c150b16091e070100) (_C 13 0 (_V 11 0x60029e161d161a01171211150e150b3108180526010100) (_V 11 0x601e1a1a01180e11150e220c150b31081b0706040100))) (_J 13 (_C 13 0 (_V 11 0x201d01171212150e0d0d160c150b2808020510010100) (_V 11 0x601d01180e12150e150d220c150b28081b0706040100)) (_V 10 0x11803176212540e641d460d540ba00879010400))) (_C 13 0 (_V 12 0x98029d0d1c061779127e0e5d0c7e0b0d09f007260560010600) (_V 11 0x601d1b1901180b120311150e220c150b250706040100))) (_J 7 (_J 8 (_C 2 0 (_V 10 0x241d011c01170f10040f150e150b010916070100) (_C 5 0 (_V 7 0x41e011d011c0413010f01090607) (_J 20 (_V 9 0x161e161a01171214030e150b310802010100) (_C 13 (-1) (_V 11 0x54029f011e281a011712161514150b1f08010715050100) (_V 11 0x48029f161e161a01171211150e150b3108120426010100))))) (_V 10 0x11c01170f10040f150e150b0109240816070100)) (_C 3 0 (_V 10 0x161d011c01170f10040f150e150b010924070100) (_C 13 (-1) (_C 11 7 (_V 8 0x21f101e011901150113010701050103) (_V 12 0x2a1f351d031c0d1b25190117150b03091307150615020100)) (_V 11 0x48029e1d1d161b0d1901171212150e150b280712040100))))) 29 (_6 (_2 z h0) (_2 o.1 o.2) (_2 p.1 p.2) (_2 B C) (_2 D h2) (_2 q.1 q.2) (_2 E G) (_2 H I) (_2 J K) (_2 L h3) (_2 M N) (_2 O P) (_2 Q h4) (_2 h6 h8) (_2 h9 iX) (_2 iX iX)) (by decide+kernel)
private lemma wY(K:Site i b v k r e w)(L:0<=a)(s:g%16=0)
  (W:(k-r+w)%2=0)(I:4∣d)(A:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (D:4<=g)(F:v=1->e=1)(R:g<=r)(C:2*g<=w+r\/2*g-i<=r)(P:5*g<=4*r\/2*g<=w+r)(wf:w<=r+i\/w=2*g+a-r)(wc:w<=2*r+i)(db:-16<=d)(Q:128∣g)(T:16∣d)(U:16∣k-r+w){cash:ℤ}(p:0<=cash)(c:8*k-4*w-34-31*i<=cash):
  0<=19*k+21*r+6*e-3*w-21*g+38*i-49*v+21*d+1*cash:=by
 rcases K with ⟨S,M,z,vn,G,B,O,N,V,H,J⟩
 have t:0<=b:=Q0 z
 have u:0<=1-i-v:=Q0 G
 have x:0<=e:=Q0 B
 have E:0<=k+i:=Q0 H
 have y:0<=2*k-w-4*v+3*i-b:=Q0 J
 have l:0<=g+8*d:=Q1 A D
 have m:0<=g-128:=by omega
 have q:0<=r-g:=by omega
 have f:0<=w+r-2*g\/0<=r+i-2*g:=by lia
 have n:0<=cash:=Q1 p c
 have o:0<=cash-8*k+4*w+34+31*i:=Q1 p c
 by_contra! h
 have j:0 <=-1-((19)*k+(21)*r+(6)*e+-3*w+-21*g+(38)*i+-49*v+(21)*d+(1)*cash):=Q0 h
 obtain f|f:=f
 ·linarith only[j,l,m,t,q,f,n,o,u,x,y]
 ·linarith only[j,l,m,t,f,n,o,u,x,E,y]
private lemma we(R:Site i b v k r e w)(S:0<=a)(K:g%16=0)
  (F:(k-r+w)%2=0)(Q:4∣d)(U:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (V:4<=g)(z:v=1->e=1)(t:k=r-w)(B:v=1->2<=r)(u:g-d<=r+i)(db:-16<=d)(q:128∣g)(x:16∣d)(W:16∣k-r+w){cash:ℤ}(J:0<=cash)(f:8*k-4*w-34-31*i<=cash):
  0<=19*k+21*r+6*e-3*w-21*g+38*i-49*v+21*d+1*cash:=by
 rcases R with ⟨s,T,h,A,l,j,p,o,y,m,n⟩
 have L:0<=b:=Q0 h
 have M:0<=1-i-v:=Q0 l
 have N:0<=e:=Q0 j
 have O:0<=k+i:=Q0 m
 have P:0<=2*k-w-4*v+3*i-b:=Q0 n
 have D:0<=r+i-g+d:=by clear*-s h A l j p o y m n u t B q x z;omega
 have E:0<=k+i-3*v:=by clear*-s h A l j p o y m n u t B q x z;omega
 have G:0<=d-g+r\/0 <=-i\/0<=r-3:=by clear*-s h A l j p o y m n u t B q x z;omega
 have H:0<=3*k+3*i-r-4*v-b:=by clear*-s h A l j p o y m n u t B q x z;omega
 have I:0<=cash:=Q1 J f
 by_contra! c
 have C:0 <=-1-((19)*k+(21)*r+(6)*e+-3*w+-21*g+(38)*i+-49*v+(21)*d+(1)*cash):=Q0 c
 exact Hc 12 (_B 6 (_B 3 (_B 1 (_L g) (_B 2 (_L r) (_L e))) (_B 4 (_L i) (_B 5 (_L w) (_L k)))) (_B 9 (_B 7 (_L v) (_B 8 (_L d) (_L b))) (_B 11 (_B 10 (_L (0:ℤ)) (_L (0:ℤ))) (_B 12 (_L (0:ℤ)) (_L cash))))) (_B 5 (_B 2 (_B 1 (_L WO) (_L (_p qE))) (_B 3 (_L WE) (_B 4 (_L Wr) (_L WN)))) (_B 8 (_B 6 (_L Ws) (_B 7 (_L (_p rX)) (_L Wa))) (_B 9 (_L (_p oA)) (_B 10 (_L Wo) (_L Wb))))) (_J 4 (_V 9 0x90a0209120803060f042503300209010300) (_J 4 (_V 9 0x90a0209120803060f0425033f0209010300) (_V 10 0xf0a1e0819070506070507042c03690216010500))) 11 (_8 C L D (_2 E G) H (_2 I M) N (_2 O P)) (by decide+kernel)
private lemma wg(st:Site i b v k r e w)(s:0<=a)(N:g%16=0)
  (te:(k-r+w)%2=0)(p:4∣d)(T:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (V:4<=g)(ve:v=1->e=1)(t:w=2*g+a-r)(wv:w<=2*r+i-4*v)(va:v=1->a=1)(wp:5*w<=4*g+4*r-2*e+5*i+2)
  (M:24*d < -g->(8*d=-g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w))) \/
   (16*d=-g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w))) \/
   (d=-2/\g<=40/\(k-r+w)%4=2))(db:-16<=d)(gp:128∣g)(Q:16∣d)(pt:16∣k-r+w){cash:ℤ}(q:0<=cash)(c:8*k-4*w-34-31*i<=cash):
  0<=19*k+21*r+6*e-3*w-21*g+38*i-49*v+21*d+1*cash:=by
 rcases st with ⟨P,bi,S,R,iv,x,eu,O,rn,k0,so⟩
 have W:0<=i:=Q0 P
 have F:0<=b:=Q0 S
 have h3:0<=v:=Q0 R
 have h4:0<=1-i-v:=Q0 iv
 have h5:0<=e:=Q0 x
 have h9:0<=2*k-w-4*v+3*i-b:=Q0 so
 have y:0<=a:=Q0 s
 have l:0<=r-e-2*((r-e)/2)/\0 <=-(r-e-2*((r-e)/2)):=Q0 O
 have m:0<=a-2*(a/2)/\0<=1+2*(a/2)-a:=Q0 s
 have n:0<=k-r+w-16*((k-r+w)/16)/\0 <=-(k-r+w-16*((k-r+w)/16)):=Q0 pt
 have z:0<=g+8*d:=Q1 T V
 have A:0<=d+16:=by omega
 have B:0<=g-128:=by omega
 have o:0<=w-2*g-a+r/\0 <=-(w-2*g-a+r):=by omega
 have C:0<=2*r+i-4*v-w:=by omega
 have D:0<=4*g+4*r-2*e+5*i+2-5*w:=by omega
 have E:0 <=-v\/0<=a-1/\0<=1-a:=by lia
 have G:0<=g+24*d\/0<=8*d+g/\0 <=-8*d-g/\0<=g-3*(g/3)-1\/0<=16*d+g/\0 <=-16*d-g/\0<=g-3*(g/3)-1:=by clear*-M Q;lia
 have H:0<=g+24*d\/0<=8*d+g-1\/0 <=-8*d-g-1\/0<=9*g-8*(k-r+w)\/0<=8*(k-r+w)-11*g:=Q1 M Q
 have I:0<=3*r-2*g-a+2*i-3*v-1\/0<=3*(g/3)-g:=by
  by_cases j:0<=3*r-2*g-a+2*i-3*v-1
  ·exact Or.inl j
  have L:i=0/\v=0/\w=2*r:=Q3 j t wv P R
  have f:a+e<=1:=Q2 wp t L
  have p:3*(r-e)=2*g+a-3*e:=Q1 t L
  have U:a=e:=Q3 O p f s x
  have ze:a=0/\e=0:=Q4 U f s x
  right
  clear*-ze t L
  omega
 have J:0<=cash:=Q1 q c
 have K:0<=cash-8*k+4*w+34+31*i:=Q1 q c
 by_contra! h
 have u:0 <=-1-((19)*k+(21)*r+(6)*e+-3*w+-21*g+(38)*i+-49*v+(21)*d+(1)*cash):=Q0 h
 exact Hc 23 (_B 7 (_B 3 (_B 1 (_L g) (_B 2 (_L r) (_L e))) (_B 5 (_B 4 (_L i) (_L w)) (_B 6 (_L k) (_L v)))) (_B 11 (_B 9 (_B 8 (_L d) (_L b)) (_B 10 (_L a) (_L (g/3)))) (_B 13 (_B 12 (_L ((r-e)/2)) (_L cash)) (_B 14 (_L ((k-r+w)/16)) (_L (a/2)))))) (_B 17 (_B 8 (_B 4 (_B 2 (_B 1 (_L WO) (_L (_p lT))) (_B 3 (_L (_p pR)) (_L Wk))) (_B 6 (_B 5 (_L Wl) (_L (_p (_s pR (_m 2 Dl))))) (_B 7 (_L WH) (_L WF)))) (_B 12 (_B 10 (_B 9 (_L WG) (_L Wd)) (_B 11 (_L (_p (_a rM (_n 16)))) (_L Wq))) (_B 14 (_B 13 (_L (_p qE)) (_L We)) (_B 15 (_L Wf) (_B 16 (_L Wg) (_L Wh)))))) (_B 25 (_B 21 (_B 19 (_B 18 (_L Wn) (_L Wi)) (_B 20 (_L Wj) (_L (_p oI)))) (_B 23 (_B 22 (_L Wm) (_L (_p rX))) (_B 24 (_L Wp) (_L Wa)))) (_B 29 (_B 27 (_B 26 (_L (_p oA)) (_L Wb)) (_B 28 (_L _0) (_L _0))) (_B 31 (_B 30 (_L _0) (_L _0)) (_B 32 (_L _0) (_B 33 (_L _0) (_L _0))))))) (_J 18 (_V 12 0x1f6d029a615c0a67b05c2fb02960b3d0a4828982901fa20a3e977028d7db40a3028ac28ba5dc0a083360280) (_J 18 (_J 21 (_C 13 11 (_C 1 85 (_C 11 42 (_J 19 (_V 3 0x113031b020b) (_J 19 (_Z 27 19) (_J 19 (_Z 9 19) (_J 19 (_V 9 0x141e041a0c181c1401130c0d040c0f0b0c02) (_V 12 0x1200a7c605805c029502780a50e44ec03c058028e5c0b3f09900410021800))))) (_V 4 0x21f011e01190103)) (_C 14 0 (_J 19 (_V 3 0x113031b020b) (_J 19 (_Z 27 19) (_J 19 (_Z 9 19) (_J 19 (_V 12 0x1f00a6bc064a0586050744c098028d01f00a30282da424098028220012800) (_V 12 0xb3c029f2fc80a7845c0299801702680a58bde029507670a4c622c29b45f00a3804058038a16780a180ba0280))))) (_C 5 90 (_J 19 (_V 3 0x113031b020b) (_J 19 (_Z 27 19) (_J 19 (_Z 9 19) (_J 19 (_V 13 0x130029f01f00a6bc064a0586050744c098028d01f00a30282da424098028520012800) (_C 3 0 (_V 10 0x88217820101f3019081518140f131810550b0805) (_V 10 0xa280a840e0029e02500a641ea029828165f1301f30a6ec0404b8028a2800)))))) (_J 17 (_V 13 0xaf60a800cb029f23700a7407f82994e17071601960a540f3429b0b830a44958428a02370a2006582855500) (_V 3 0x21f01210105))))) (_V 12 0x8e8029d01160a647858069829502c60a6cc440cc3c05b028e18a60a2808e82873a021e00)) (_Z 28 21)) (_V 12 0x156029a04280a66405af4499040063028f07280a34156028c330b07280a0807602819000))) 27 (_6 (_2 u W) (_2 y l.1) (_2 l.2 m.1) (_2 m.2 n.1) (_2 n.2 z) (_2 A B) (_2 F o.1) (_q o.2 C D) (_2 E G) (_2 H h3) (_2 I J) (_2 K h4) (_2 h5 h9) (_2 iX iX) (_2 iX iX) (_q iX iX iX)) (by decide+kernel)
lemma lRx(q:g=0->(i=1\/v=1)->e=0)(p:g=0->r=1->w=1->k<=1)(Q:Frame j l i b v k r e w g a z u n D)(V:4<=j)(W:1<=l)(L:l+3<=j)(h:2<=l)(I:l=4){cash:ℤ}(o:0<=cash)(d:8*k-4*w-34-31*i<=cash):
  0<=19*k+21*r-40*e-3*w-21*g+38*i-49*v+21*((2:ℤ)^l*D)+46*(if 0<g then e else 0)+1*cash:=by
 obtain⟨st,an,zn,gd,zd,ord,lo,cs⟩:=Q
 have c:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ V) gd
 have O:g%8=0:=by omega
 have c:=Int.dvd_iff_emod_eq_zero.mp c
 have z4:4∣z:=dvd_trans (show (2:ℤ)^2∣2^j from pow_dvd_pow _ oQ) zd
 have N:=upM j l g (2^l) u D z (k-r+w) (.inl L) rfl gd zd (by linarith only[ord]) lo
 have t:=N.2 h
 have m:4∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^2∣2^l from pow_dvd_pow _ h) _
 have B:(k-r+w)%2=0:=by
  have U:(2:ℤ)∣2^l:=by simpa using pow_dvd_pow (2:ℤ) W
  have hm:(2:ℤ)∣2^l*u:=dvd_mul_of_dvd_left U _
  omega
 have x:128∣g:=dvd_trans (show (2:ℤ)^7∣2^j from pow_dvd_pow _ oQ) gd
 have zp:128∣z:=dvd_trans (show (2:ℤ)^7∣2^j from pow_dvd_pow _ oQ) zd
 have y:16∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^4∣2^l from pow_dvd_pow _ oQ) _
 have A:16∣k-r+w:=by
  have hu:16∣(2:ℤ)^l*u:=dvd_mul_of_dvd_left (show (2:ℤ)^4∣2^l from pow_dvd_pow _ oQ) _
  rw[ord] at hu
  omega
 have s:-16<=(2:ℤ)^l*D:=by rw[I];norm_num;omega
 rcases cs with ⟨G,wi,zero,z3,zl⟩|⟨H,zz,J,F⟩
 ·rw[if_neg (by omega: ¬0<g),mul_zero,add_zero]
  exact wX st an c B m t G wi zero z3 zl (q G) (p G) s x y A o d
 rcases F with ⟨R,E,P,wf,wc⟩|⟨kn,lg,vr,un,np,wa⟩|⟨wm,wv,wp,va⟩
 ·have f:=wY st an c B m t H J R E P wf wc s x y A o d
  rw[if_pos (by omega:0<g)]
  linarith only[f]
 ·have f:=we st an c B m t H J kn vr lg s x y A o d
  rw[if_pos (by omega:0<g)]
  linarith only[f]
 have M:24*((2:ℤ)^l*D) < -g->(8*((2:ℤ)^l*D)=-g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w))) \/
   (16*((2:ℤ)^l*D)=-g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w))) \/
   (((2:ℤ)^l*D)=-2/\g<=40/\(k-r+w)%4=2):=by
  intro C
  have K:=upK j l g (2^l) u D oQ (.inl L) rfl gd oQ lo C
  rw[zz,zero_add] at ord
  rw[ord] at K
  rcases K with h|h|⟨S,hg,T⟩
  ·exact Or.inl h
  ·exact Or.inr (Or.inl h)
  ·exact Or.inr (Or.inr ⟨S,by omega,T⟩)
 have f:=wg st an c B m t H J wm wv va wp M s x y A o d
 rw[if_pos (by omega:0<g)]
 linarith only[f]
