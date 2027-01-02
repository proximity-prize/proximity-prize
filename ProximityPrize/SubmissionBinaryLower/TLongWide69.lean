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
namespace fLH
abbrev Wa:_F:=(_p (_s (_s (_n 1) oD) oW))
abbrev Wb:_F:=(_p (_s (_a (_s (_s (_m 2 lT) rM) (_m 4 oW)) (_m 3 oD)) qE))
abbrev Wc:_F:=(_p (_s (_n 1) oI))
abbrev Wd:_F:=(_p (_s (_s oH oI) (_m 2 pR)))
abbrev We:_F:=(_p (_g (_s (_s oH oI) (_m 2 pR))))
abbrev Wf:_F:=(_p (_a lT oD))
abbrev Wk:_F:=(_p (_a oA (_m 8 oJ)))
abbrev Wl:_F:=(_p (_a (_s (_s rM (_m 2 oA)) pI) oH))
abbrev Wm:_F:=(_p (_g (_a (_s (_s rM (_m 2 oA)) pI) oH)))
abbrev Wn:_F:=(_p (_s (_s (_a (_m 2 oH) oD) (_m 4 oW)) rM))
abbrev Wg:_F:=(_p (_s (_a (_a (_s (_a (_m 4 oA) (_m 4 oH)) (_m 2 oI)) (_m 5 oD)) (_n 2)) (_m 5 rM)))
abbrev Wh:_F:=(jQ (_p (_a oA (_m 24 oJ))) (jQ (Bp (_p (_a (_m 8 oJ) oA)) (Bp (_p (_s (_m (-8) oJ) oA)) (_p (_s (_s oA (_m 3 sZ)) (_n 1))))) (Bp (_p (_a (_m 16 oJ) oA)) (Bp (_p (_s (_m (-16) oJ) oA)) (_p (_s (_s oA (_m 3 sZ)) (_n 1)))))))
abbrev Wi:_F:=(jQ (_p (_a oA (_m 24 oJ))) (jQ (_p (_s (_a (_m 8 oJ) oA) (_n 1))) (jQ (_p (_s (_s (_m (-8) oJ) oA) (_n 1))) (jQ (_p (_s (_m 9 oA) (_m 8 (_a (_s lT oH) rM)))) (_p (_s (_m 8 (_a (_s lT oH) rM)) (_m 11 oA)))))))
abbrev Wj:_F:=(jQ (_p (_s (_s (_a (_s (_s (_m 3 oH) (_m 2 oA)) pI) (_m 2 oD)) (_m 3 oW)) (_n 1))) (_p (_s (_m 3 sZ) oA)))
abbrev Wo:_F:=(_p (_s (_s (_a (_a oJ oH) (_m 2 oD)) oA) oI))
abbrev Wp:_F:=(jQ (_p (_g oW)) (Bp (_p (_s pI (_n 1))) (_p (_s (_n 1) pI))))
abbrev Wq:_F:=(jQ (_p (_g oD)) (_p (_g oI)))
abbrev Wr:_F:=(jQ (_p (_g oW)) (_p (_g oI)))
abbrev Ws:_F:=(_p (_s (_a oH oD) rM))
abbrev Wt:_F:=(jQ (_p (_g oW)) (Bp (_p (_s oH (_n 2))) (_p (_g rM))))
abbrev Wu:_F:=(jQ (_p (_a (_s (_a oJ lT) oH) rM)) (_p (_s (_a (_s oJ lT) oH) rM)))
abbrev Wv:_F:=(_p (_s (_a (_a rM (_m 2 lT)) (_m 3 oD)) oI))
abbrev Ww:_F:=(_p (_s (_a (_a rM (_m 2 lT)) (_m 3 oD)) (_m 3 oW)))
abbrev Wx:_F:=(_p (_s oH (_m 2 oW)))
abbrev Wy:_F:=(_p (_s (_a lT oD) (_m 3 oW)))
abbrev Wz:_F:=(jQ (_p (_g oW)) (_p (_s oI (_n 1))))
abbrev WA:_F:=(_p (_s (_a (_a lT rM) oD) oW))
abbrev WB:_F:=(_p (_a (_s (_a oH oD) oA) oJ))
abbrev WC:_F:=(_p (_s (_n (-1)) (_a (_a (_a (_a (_a (_a (_a (_m 31 lT) (_m 31 oH)) (_m (-14) oI)) (_m (-6) rM)) (_m (-31) oA)) (_m 63 oD)) (_m (-75) oW)) (_m 31 oJ))))
abbrev WD:_F:=(_p (_s (_n (-1)) (_a (_a (_a (_a (_a (_a (_a (_m 30 lT) (_m 30 oH)) (_m (-13) oI)) (_m (-6) rM)) (_m (-30) oA)) (_m 62 oD)) (_m (-73) oW)) (_m 30 oJ))))
abbrev WE:_F:=(_p (_s (_n (-1)) (_a (_a (_a (_a (_a (_a (_a (_m 16 lT) (_m 16 oH)) (_m (-17) oI)) (_m (-3) rM)) (_m (-16) oA)) (_m 40 oD)) (_m (-64) oW)) (_m 16 oJ))))
abbrev WF:_F:=(_p (_s (_s (_s (_a (_m 3 lT) (_m 3 oD)) oH) (_m 4 oW)) qE))
abbrev WG:_F:=(_p (_s (_n (-1)) (_a (_a (_a (_a (_a (_a (_a (_m 24 lT) (_m 23 oH)) (_m (-12) oI)) (_m (-5) rM)) (_m (-23) oA)) (_m 50 oD)) (_m (-64) oW)) (_m 23 oJ))))
abbrev WH:_F:=(jQ (_p (_a (_s oJ oA) oH)) (jQ (_p (_g oD)) (_p (_s oH (_n 3)))))
end fLH
open fLH
section ProofsTLongWide69
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 1800000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D d:ℤ}{j l:ℕ}
private lemma wj(O:Site i b v k r e w)(Q:0<=a)(q:g%16=0)
  (u:(k-r+w)%2=0)(L:4∣d)(R:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (G:g=0)(A:w<=r+i)(zero:w<0 -> -w<=k)(P:v=1->2<=r/\w<=0/\(w<0->1-w<=k))(zl:-(k-r+w)<=d\/k-r+w<=d)(c:(i=1\/v=1)->e=0)(f:r=1->w=1->k<=1)(db:-128<=d)(S:1024∣g)(U:128∣d)(V:128∣k-r+w):
  0<=16*k+16*r-32*e-3*w-16*g+40*i-64*v+16*d:=by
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
private lemma wk(I:Site i b v k r e w)(J:0<=a)(n:g%16=0)
  (T:(k-r+w)%2=0)(G:4∣d)(x:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (A:4<=g)(U:v=1->e=1)(P:g<=r)(z:2*g<=w+r\/2*g-i<=r)(N:5*g<=4*r\/2*g<=w+r)(wf:w<=r+i\/w=2*g+a-r)(W:w<=2*r+i)(db:-128<=d)(O:1024∣g)(Q:128∣d)(R:128∣k-r+w):
  0<=16*k+16*r-17*e-3*w-16*g+40*i-64*v+16*d:=by
 rcases I with ⟨C,K,u,V,D,L,y,M,S,E,H⟩
 have o:0<=i:=Q0 C
 have p:0<=b:=Q0 u
 have q:0<=1-i-v:=Q0 D
 have s:0<=1-e:=Q0 y
 have B:0<=k+i:=Q0 E
 have t:0<=2*k-w-4*v+3*i-b:=Q0 H
 have j:0<=g+8*d:=Q1 x A
 have l:0<=g-1024:=by omega
 have m:0<=r-g:=by omega
 have c:0<=w+r-2*g\/0<=r+i-2*g:=by lia
 by_contra! f
 have h:0 <=-1-((16)*k+(16)*r+-17*e+-3*w+-16*g+(40)*i+-64*v+(16)*d):=Q0 f
 obtain c|c:=c
 ·linarith only[h,o,j,l,p,m,c,q,s,t]
 ·linarith only[h,o,j,l,p,c,q,s,B,t]
private lemma wl(S:Site i b v k r e w)(T:0<=a)(L:g%16=0)
  (te:(k-r+w)%2=0)(R:4∣d)(V:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (W:4<=g)(x:v=1->e=1)(q:k=r-w)(z:v=1->2<=r)(s:g-d<=r+i)(db:-128<=d)(o:1024∣g)(t:128∣d)(F:128∣k-r+w):
  0<=16*k+16*r-17*e-3*w-16*g+40*i-64*v+16*d:=by
 rcases S with ⟨h,U,c,y,j,m,f,n,u,p,l⟩
 have M:0<=i:=Q0 h
 have N:0<=b:=Q0 c
 have O:0<=1-i-v:=Q0 j
 have P:0<=1-e:=Q0 f
 have Q:0<=2*k-w-4*v+3*i-b:=Q0 l
 have B:0<=k-r+w/\0 <=-(k-r+w):=by clear*-h c y j m f n u p l s q z o t x;omega
 have D:0 <=-v\/0<=r-2:=by clear*-h c y j m f n u p l s q z o t x;omega
 have E:0<=d+r+2*i-g-e:=by clear*-h c y j m f n u p l s q z o t x;omega
 have G:0<=r-3*v:=by clear*-h c y j m f n u p l s q z o t x;omega
 have H:0<=k+i-3*v:=by clear*-h c y j m f n u p l s q z o t x;omega
 have I:0<=r-1\/0 <=-e:=by clear*-h c y j m f n u p l s q z o t x;omega
 have J:0<=d-g\/0<=r-15:=by clear*-h c y j m f n u p l s q z o t x;omega
 have K:0<=3*k+3*i-r-4*v-b:=by clear*-h c y j m f n u p l s q z o t x;omega
 by_contra! A
 have C:0 <=-1-((16)*k+(16)*r+-17*e+-3*w+-16*g+(40)*i+-64*v+(16)*d):=Q0 A
 exact Hc 13 (_B 4 (_B 2 (_B 1 (_L r) (_L d)) (_B 3 (_L g) (_L k))) (_B 6 (_B 5 (_L i) (_L v)) (_B 7 (_L e) (_B 8 (_L w) (_L b))))) (_B 7 (_B 3 (_B 1 (_L WE) (_B 2 (_L (_p oD)) (_L (_p qE)))) (_B 5 (_B 4 (_L (_p (_a (_s lT oH) rM))) (_L (_p (_g (_a (_s lT oH) rM))))) (_B 6 (_L (jQ (_p (_g oW)) (_p (_s oH (_n 2))))) (_L Wo)))) (_B 11 (_B 9 (_B 8 (_L (_p (_s oH (_m 3 oW)))) (_L Wy)) (_B 10 (_L (jQ (_p (_s oH (_n 1))) (_p (_g oI)))) (_L (jQ (_p (_s oJ oA)) (_p (_s oH (_n 15))))))) (_B 13 (_B 12 (_L WF) (_L Wa)) (_B 14 (_L Wc) (_L Wb))))) (_J 10 (_J 5 (_J 9 (_V 9 0x120e270d140b210a35093f06e80526020600) (_V 9 0x10e160a1a0949080b072a060b0401020400)) (_V 8 0x330d300a39080707200509043f010300)) (_V 9 0x90e030d740c0a0b0a0a3006130253010300)) 15 (_8 C (_2 M N) (_2 B.1 B.2) (_2 D E) (_2 G H) (_2 I J) (_2 K O) (_2 P Q)) (by decide+kernel)
private lemma wn(F:Site i b v k r e w)(o:0<=a)(G:g%16=0)
  (te:(k-r+w)%2=0)(m:4∣d)(M:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (P:4<=g)(ve:v=1->e=1)(n:w=2*g+a-r)(wv:w<=2*r+i-4*v)(va:v=1->a=1)(wp:5*w<=4*g+4*r-2*e+5*i+2)
  (E:24*d < -g->(8*d=-g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w))) \/
   (16*d=-g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w))) \/
   (d=-2/\g<=40/\(k-r+w)%4=2))(db:-128<=d)(gp:1024∣g)(K:128∣d)(pt:128∣k-r+w):
  0<=16*k+16*r-17*e-3*w-16*g+40*i-64*v+16*d:=by
 rcases F with ⟨J,bi,L,vn,V,H,O,I,rn,k0,W⟩
 have Q:0<=i:=Q0 J
 have R:0<=b:=Q0 L
 have S:0<=1-i-v:=Q0 V
 have T:0<=1-e:=Q0 O
 have U:0<=2*k-w-4*v+3*i-b:=Q0 W
 have q:0<=a:=Q0 o
 have j:0<=r-e-2*((r-e)/2)/\0 <=-(r-e-2*((r-e)/2)):=Q0 I
 have s:0<=g+8*d:=Q1 M P
 have t:0<=d+128:=by omega
 have u:0<=g-1024:=by omega
 have l:0<=w-2*g-a+r/\0 <=-(w-2*g-a+r):=by omega
 have x:0<=2*r+i-4*v-w:=by omega
 have y:0<=4*g+4*r-2*e+5*i+2-5*w:=by omega
 have z:0 <=-v\/0<=a-1/\0<=1-a:=by lia
 have A:0<=g+24*d\/0<=8*d+g/\0 <=-8*d-g/\0<=g-3*(g/3)-1\/0<=16*d+g/\0 <=-16*d-g/\0<=g-3*(g/3)-1:=by clear*-E K;lia
 have B:0<=g+24*d\/0<=8*d+g-1\/0 <=-8*d-g-1\/0<=9*g-8*(k-r+w)\/0<=8*(k-r+w)-11*g:=Q1 E K
 have C:0<=3*r-2*g-a+2*i-3*v-1\/0<=3*(g/3)-g:=by
  by_cases h:0<=3*r-2*g-a+2*i-3*v-1
  ·exact Or.inl h
  have D:i=0/\v=0/\w=2*r:=by clear*-h n wv J vn;lia
  have c:a+e<=1:=Q2 wp n D
  have m:3*(r-e)=2*g+a-3*e:=Q1 n D
  have N:a=e:=Q3 I m c o H
  have ze:a=0/\e=0:=Q4 N c o H
  right
  clear*-ze n D
  omega
 by_contra! f
 have p:0 <=-1-((16)*k+(16)*r+-17*e+-3*w+-16*g+(40)*i+-64*v+(16)*d):=Q0 f
 exact Hc 18 (_B 6 (_B 3 (_B 1 (_L r) (_B 2 (_L d) (_L g))) (_B 4 (_L k) (_B 5 (_L i) (_L v)))) (_B 9 (_B 7 (_L e) (_B 8 (_L w) (_L b))) (_B 10 (_L ((r-e)/2)) (_B 11 (_L a) (_L (g/3)))))) (_B 12 (_B 6 (_B 3 (_B 1 (_L WE) (_B 2 (_L (_p oD)) (_L (_p pI)))) (_B 4 (_L Wd) (_B 5 (_L We) (_L Wk)))) (_B 9 (_B 7 (_L (_p (_a oJ (_n 128)))) (_B 8 (_L (_p (_s oA (_n 1024)))) (_L (_p qE)))) (_B 10 (_L Wl) (_B 11 (_L Wm) (_L Wn))))) (_B 18 (_B 15 (_B 13 (_L Wg) (_B 14 (_L Wp) (_L Wh))) (_B 16 (_L Wi) (_B 17 (_L Wj) (_L Wa)))) (_B 21 (_B 19 (_L Wc) (_B 20 (_L Wb) (_L _0))) (_B 23 (_B 22 (_L _0) (_L _0)) (_B 24 (_L _0) (_L _0)))))) (_J 14 (_V 11 0x181333123411020e0b0b1a09180802071a0259010300) (_J 14 (_J 16 (_J 15 (_V 3 0x10f03140207) (_J 15 (_Z 20 15) (_J 15 (_Z 5 15) (_J 15 (_V 11 0x3304c055029201d00a442c3fa0273020141ca017a0080a302811400) (_J 13 (_C 3 725 (_V 10 0x181634123c100b0f4c0d080c3c0a110708050400) (_V 10 0x181644123410050f0914640d340a880638010400)) (_C 6 0 (_V 9 0x11170410020f02160d0b060a020513010100) (_C 9 341 (_V 11 0x72188e1260100a0f090d080b570a26070a0539040500) (_V 11 0x19860885d0044083c80504c584c280440286330368010100)))))))) (_Z 21 16)) (_V 11 0x181333123411030e0b0b1a09180801071a0259010300))) 20 (_6 p (_2 Q q) j.1 (_2 j.2 s) t (_2 u R) l.1 (_2 l.2 x) y (_2 z A) B (_2 C S) T (_2 U iX) (_2 iX iX) (_2 iX iX)) (by decide+kernel)
lemma lQ3(o:g=0->(i=1\/v=1)->e=0)(m:g=0->r=1->w=1->k<=1)(O:Frame j l i b v k r e w g a z u n D)(T:4<=j)(U:1<=l)(J:l+3<=j)(h:2<=l)(G:l=7):
  0<=16*k+16*r-32*e-3*w-16*g+40*i-64*v+16*((2:ℤ)^l*D)+15*(if 0<g then e else 0):=by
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
 have s:1024∣g:=dvd_trans (show (2:ℤ)^10∣2^j from pow_dvd_pow _ oQ) gd
 have zp:1024∣z:=dvd_trans (show (2:ℤ)^10∣2^j from pow_dvd_pow _ oQ) zd
 have t:128∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^7∣2^l from pow_dvd_pow _ oQ) _
 have x:128∣k-r+w:=by
  have W:128∣(2:ℤ)^l*u:=dvd_mul_of_dvd_left (show (2:ℤ)^7∣2^l from pow_dvd_pow _ oQ) _
  rw[ord] at W
  omega
 have p:-128<=(2:ℤ)^l*D:=by rw[G];norm_num;omega
 rcases cs with ⟨C,wi,zero,z3,zl⟩|⟨E,zz,H,V⟩
 ·rw[if_neg (by omega: ¬0<g),mul_zero,add_zero]
  exact wj st an c y f q C wi zero z3 zl (o C) (m C) p s t x
 rcases V with ⟨P,B,N,wf,wc⟩|⟨F,lg,vr,un,np,wa⟩|⟨wm,wv,wp,va⟩
 ·have d:=wk st an c y f q E H P B N wf wc p s t x
  rw[if_pos (by omega:0<g)]
  linarith only[d]
 ·have d:=wl st an c y f q E H F vr lg p s t x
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
 have d:=wn st an c y f q E H wm wv va wp K p s t x
 rw[if_pos (by omega:0<g)]
 linarith only[d]
end ProximityPrize.SubmissionBinaryLower.T60
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 1800000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D d:ℤ}{j l:ℕ}
private lemma wt(O:Site i b v k r e w)(Q:0<=a)(q:g%16=0)
  (u:(k-r+w)%2=0)(L:4∣d)(R:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (G:g=0)(A:w<=r+i)(zero:w<0 -> -w<=k)(P:v=1->2<=r/\w<=0/\(w<0->1-w<=k))(zl:-(k-r+w)<=d\/k-r+w<=d)(c:(i=1\/v=1)->e=0)(f:r=1->w=1->k<=1)(db:-128<=d)(S:1024∣g)(U:128∣d)(V:128∣k-r+w):
  0<=13*k+13*r-26*e-2*w-13*g+15*i-31*v+13*d:=by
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
private lemma wu(I:Site i b v k r e w)(J:0<=a)(n:g%16=0)
  (T:(k-r+w)%2=0)(G:4∣d)(x:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (A:4<=g)(U:v=1->e=1)(P:g<=r)(z:2*g<=w+r\/2*g-i<=r)(N:5*g<=4*r\/2*g<=w+r)(wf:w<=r+i\/w=2*g+a-r)(W:w<=2*r+i)(db:-128<=d)(O:1024∣g)(Q:128∣d)(R:128∣k-r+w):
  0<=13*k+13*r+11*e-2*w-13*g+15*i-31*v+13*d:=by
 rcases I with ⟨C,K,u,V,D,y,M,L,S,E,H⟩
 have o:0<=i:=Q0 C
 have p:0<=b:=Q0 u
 have q:0<=1-i-v:=Q0 D
 have s:0<=e:=Q0 y
 have B:0<=k+i:=Q0 E
 have t:0<=2*k-w-4*v+3*i-b:=Q0 H
 have j:0<=g+8*d:=Q1 x A
 have l:0<=g-1024:=by omega
 have m:0<=r-g:=by omega
 have c:0<=w+r-2*g\/0<=r+i-2*g:=by omega
 by_contra! f
 have h:0 <=-1-((13)*k+(13)*r+(11)*e+-2*w+-13*g+(15)*i+-31*v+(13)*d):=Q0 f
 obtain c|c:=c
 ·linarith only[h,o,j,l,p,m,c,q,s,t]
 ·linarith only[h,o,j,l,p,c,q,s,B,t]
private lemma ww(Q:Site i b v k r e w)(R:0<=a)(H:g%16=0)
  (W:(k-r+w)%2=0)(P:4∣d)(T:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (U:4<=g)(B:v=1->e=1)(y:k=r-w)(C:v=1->2<=r)(z:g-d<=r+i)(db:-128<=d)(u:1024∣g)(A:128∣d)(V:128∣k-r+w):
  0<=13*k+13*r+11*e-2*w-13*g+15*i-31*v+13*d:=by
 rcases Q with ⟨x,S,j,q,m,l,t,s,o,n,p⟩
 have I:0<=b:=Q0 j
 have L:0<=v:=Q0 q
 have M:0<=1-i-v:=Q0 m
 have J:0<=e:=Q0 l
 have N:0<=r:=Q0 o
 have O:0<=k+i:=Q0 n
 have K:0<=2*k-w-4*v+3*i-b:=Q0 p
 have D:0<=r+i-g+d:=by clear*-x j q m l t s o n p z y C u A B;omega
 have E:0<=r-3*v:=by clear*-x j q m l t s o n p z y C u A B;omega
 have c:0<=d-g\/0<=r-15:=by clear*-x j q m l t s o n p z y C u A B;omega
 have G:0<=3*k+3*i-r-4*v-b:=by clear*-x j q m l t s o n p z y C u A B;omega
 by_contra! f
 have h:0 <=-1-((13)*k+(13)*r+(11)*e+-2*w+-13*g+(15)*i+-31*v+(13)*d):=Q0 f
 obtain c|c:=c
 ·linarith only[h,I,E,c,J,N,O,K]
 ·linarith only[h,I,D,L,c,G,M,J,K]
private lemma wx(G:Site i b v k r e w)(p:0<=a)(o:g%16=0)
  (S:(k-r+w)%2=0)(D:4∣d)(s:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (u:4<=g)(U:v=1->e=1)(V:w=2*g+a-r)(F:w<=2*r+i-4*v)(T:v=1->a=1)(W:5*w<=4*g+4*r-2*e+5*i+2)
  (J:24*d < -g->(8*d=-g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w))) \/
   (16*d=-g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w))) \/
   (d=-2/\g<=40/\(k-r+w)%4=2))(db:-128<=d)(M:1024∣g)(P:128∣d)(Q:128∣k-r+w):
  0<=13*k+13*r+11*e-2*w-13*g+15*i-31*v+13*d:=by
 rcases G with ⟨N,I,q,H,C,t,L,K,R,O,E⟩
 have x:0<=b:=Q0 q
 have y:0<=v:=Q0 H
 have z:0<=1-i-v:=Q0 C
 have A:0<=e:=Q0 t
 have B:0<=2*k-w-4*v+3*i-b:=Q0 E
 have h:0<=a:=Q0 p
 have j:0<=g+8*d:=Q1 s u
 have l:0<=g-1024:=by omega
 have m:0<=w-2*g-a+r/\0 <=-(w-2*g-a+r):=by omega
 have n:0<=2*r+i-4*v-w:=by omega
 by_contra! c
 have f:0 <=-1-((13)*k+(13)*r+(11)*e+-2*w+-13*g+(15)*i+-31*v+(13)*d):=Q0 c
 linarith only[f,h,j,l,x,m,n,y,z,A,B]
lemma lQ4(o:g=0->(i=1\/v=1)->e=0)(m:g=0->r=1->w=1->k<=1)(O:Frame j l i b v k r e w g a z u n D)(T:4<=j)(U:1<=l)(J:l+3<=j)(h:2<=l)(G:l=7):
  0<=13*k+13*r-26*e-2*w-13*g+15*i-31*v+13*((2:ℤ)^l*D)+37*(if 0<g then e else 0):=by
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
 have s:1024∣g:=dvd_trans (show (2:ℤ)^10∣2^j from pow_dvd_pow _ oQ) gd
 have zp:1024∣z:=dvd_trans (show (2:ℤ)^10∣2^j from pow_dvd_pow _ oQ) zd
 have t:128∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^7∣2^l from pow_dvd_pow _ oQ) _
 have x:128∣k-r+w:=by
  have W:128∣(2:ℤ)^l*u:=dvd_mul_of_dvd_left (show (2:ℤ)^7∣2^l from pow_dvd_pow _ oQ) _
  rw[ord] at W
  omega
 have p:-128<=(2:ℤ)^l*D:=by rw[G];norm_num;omega
 rcases cs with ⟨C,wi,zero,z3,zl⟩|⟨E,zz,H,V⟩
 ·rw[if_neg (by omega: ¬0<g),mul_zero,add_zero]
  exact wt st an c y f q C wi zero z3 zl (o C) (m C) p s t x
 rcases V with ⟨P,B,N,wf,wc⟩|⟨F,lg,vr,un,np,wa⟩|⟨wm,wv,wp,va⟩
 ·have d:=wu st an c y f q E H P B N wf wc p s t x
  rw[if_pos (by omega:0<g)]
  linarith only[d]
 ·have d:=ww st an c y f q E H F vr lg p s t x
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
 have d:=wx st an c y f q E H wm wv va wp K p s t x
 rw[if_pos (by omega:0<g)]
 linarith only[d]
end ProximityPrize.SubmissionBinaryLower.T60
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 1800000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D d:ℤ}{j l:ℕ}
private lemma wC(O:Site i b v k r e w)(Q:0<=a)(q:g%16=0)
  (u:(k-r+w)%2=0)(L:4∣d)(R:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (G:g=0)(A:w<=r+i)(zero:w<0 -> -w<=k)(P:v=1->2<=r/\w<=0/\(w<0->1-w<=k))(zl:-(k-r+w)<=d\/k-r+w<=d)(c:(i=1\/v=1)->e=0)(f:r=1->w=1->k<=1)(db:-128<=d)(S:1024∣g)(U:128∣d)(V:128∣k-r+w):
  0<=7000*k+7000*r-14000*e-1322*w-7000*g+12008*i-17061*v+7000*d:=by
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
private lemma wD(I:Site i b v k r e w)(J:0<=a)(n:g%16=0)
  (T:(k-r+w)%2=0)(G:4∣d)(x:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (A:4<=g)(U:v=1->e=1)(P:g<=r)(z:2*g<=w+r\/2*g-i<=r)(N:5*g<=4*r\/2*g<=w+r)(wf:w<=r+i\/w=2*g+a-r)(W:w<=2*r+i)(db:-128<=d)(O:1024∣g)(Q:128∣d)(R:128∣k-r+w):
  0<=7000*k+7000*r+5678*e-1322*w-7000*g+12008*i-17061*v+7000*d:=by
 rcases I with ⟨C,K,u,V,D,y,M,L,S,E,H⟩
 have o:0<=i:=Q0 C
 have p:0<=b:=Q0 u
 have q:0<=1-i-v:=Q0 D
 have s:0<=e:=Q0 y
 have B:0<=k+i:=Q0 E
 have t:0<=2*k-w-4*v+3*i-b:=Q0 H
 have j:0<=g+8*d:=Q1 x A
 have l:0<=g-1024:=by omega
 have m:0<=r-g:=by omega
 have c:0<=w+r-2*g\/0<=r+i-2*g:=by omega
 by_contra! f
 have h:0 <=-1-((7000)*k+(7000)*r+(5678)*e+-1322*w+-7000*g+(12008)*i+-17061*v+(7000)*d):=Q0 f
 obtain c|c:=c
 ·linarith only[h,o,j,l,p,m,c,q,s,t]
 ·linarith only[h,o,j,l,p,c,q,s,B,t]
private lemma wE(P:Site i b v k r e w)(Q:0<=a)(H:g%16=0)
  (V:(k-r+w)%2=0)(O:4∣d)(S:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (T:4<=g)(C:v=1->e=1)(z:k=r-w)(E:v=1->2<=r)(A:g-d<=r+i)(db:-128<=d)(x:1024∣g)(B:128∣d)(U:128∣k-r+w):
  0<=7000*k+7000*r+5678*e-1322*w-7000*g+12008*i-17061*v+7000*d:=by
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
 have h:0 <=-1-((7000)*k+(7000)*r+(5678)*e+-1322*w+-7000*g+(12008)*i+-17061*v+(7000)*d):=Q0 f
 obtain c|c:=c
 ·linarith only[h,I,m,G,c,n,J,N,K]
 ·linarith only[h,L,I,m,c,n,M,J,K]
private lemma wF(st:Site i b v k r e w)(o:0<=a)(J:g%16=0)
  (te:(k-r+w)%2=0)(n:4∣d)(P:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (S:4<=g)(ve:v=1->e=1)(p:w=2*g+a-r)(wv:w<=2*r+i-4*v)(va:v=1->a=1)(wp:5*w<=4*g+4*r-2*e+5*i+2)
  (I:24*d < -g->(8*d=-g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w))) \/
   (16*d=-g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w))) \/
   (d=-2/\g<=40/\(k-r+w)%4=2))(db:-128<=d)(gp:1024∣g)(M:128∣d)(pt:128∣k-r+w):
  0<=7000*k+7000*r+5678*e-1322*w-7000*g+12008*i-17061*v+7000*d:=by
 rcases st with ⟨L,bi,O,N,iv,s,R,K,rn,k0,so⟩
 have T:0<=i:=Q0 L
 have U:0<=b:=Q0 O
 have V:0<=v:=Q0 N
 have W:0<=1-i-v:=Q0 iv
 have F:0<=e:=Q0 s
 have h6:0<=1-e:=Q0 R
 have h9:0<=2*k-w-4*v+3*i-b:=Q0 so
 have t:0<=a:=Q0 o
 have j:0<=r-e-2*((r-e)/2)/\0 <=-(r-e-2*((r-e)/2)):=Q0 K
 have l:0<=a-2*(a/2)/\0<=1+2*(a/2)-a:=Q0 o
 have u:0<=g+8*d:=Q1 P S
 have x:0<=d+128:=by omega
 have y:0<=g-1024:=by omega
 have z:0 <=-v\/0<=e-1:=by lia
 have m:0<=w-2*g-a+r/\0 <=-(w-2*g-a+r):=by omega
 have A:0<=2*r+i-4*v-w:=by omega
 have B:0<=4*g+4*r-2*e+5*i+2-5*w:=by omega
 have C:0 <=-v\/0<=a-1/\0<=1-a:=by lia
 have D:0<=g+24*d\/0<=8*d+g/\0 <=-8*d-g/\0<=g-3*(g/3)-1\/0<=16*d+g/\0 <=-16*d-g/\0<=g-3*(g/3)-1:=by clear*-I M;lia
 have E:0<=g+24*d\/0<=8*d+g-1\/0 <=-8*d-g-1\/0<=9*g-8*(k-r+w)\/0<=8*(k-r+w)-11*g:=Q1 I M
 have G:0<=3*r-2*g-a+2*i-3*v-1\/0<=3*(g/3)-g:=by
  by_cases h:0<=3*r-2*g-a+2*i-3*v-1
  ·exact Or.inl h
  have H:i=0/\v=0/\w=2*r:=Q3 h p wv L N
  have c:a+e<=1:=Q2 wp p H
  have n:3*(r-e)=2*g+a-3*e:=Q1 p H
  have Q:a=e:=Q3 K n c o s
  have ze:a=0/\e=0:=Q4 Q c o s
  right
  clear*-ze p H
  omega
 by_contra! f
 have q:0 <=-1-((7000)*k+(7000)*r+(5678)*e+-1322*w+-7000*g+(12008)*i+-17061*v+(7000)*d):=Q0 f
 exact Hc 29 (_B 7 (_B 3 (_B 1 (_L r) (_B 2 (_L d) (_L g))) (_B 5 (_B 4 (_L k) (_L i)) (_B 6 (_L v) (_L e)))) (_B 10 (_B 8 (_L w) (_B 9 (_L b) (_L ((r-e)/2)))) (_B 12 (_B 11 (_L a) (_L (g/3))) (_B 13 (_L (0:ℤ)) (_L (a/2)))))) (_B 17 (_B 8 (_B 4 (_B 2 (_B 1 (_L (_p (_s (_n (-1)) (_a (_a (_a (_a (_a (_a (_a (_m 7000 lT) (_m 7000 oH)) (_m 5678 oI)) (_m (-1322) rM)) (_m (-7000) oA)) (_m 12008 oD)) (_m (-17061) oW)) (_m 7000 oJ))))) (_L (_p oD))) (_B 3 (_L (_p pI)) (_L Wd))) (_B 6 (_B 5 (_L We) (_L (_p (_s pI (_m 2 tR))))) (_B 7 (_L (_p (_s (_a (_n 1) (_m 2 tR)) pI))) (_L Wk)))) (_B 12 (_B 10 (_B 9 (_L (_p (_a oJ (_n 128)))) (_L (_p (_s oA (_n 1024))))) (_B 11 (_L Wz) (_L (_p qE)))) (_B 14 (_B 13 (_L Wl) (_L Wm)) (_B 15 (_L Wn) (_B 16 (_L Wg) (_L Wp)))))) (_B 25 (_B 21 (_B 19 (_B 18 (_L Wh) (_L Wi)) (_B 20 (_L (_p oW)) (_L Wj))) (_B 23 (_B 22 (_L Wa) (_L (_p oI))) (_B 24 (_L Wc) (_L Wb)))) (_B 29 (_B 27 (_B 26 (_L _0) (_L _0)) (_B 28 (_L _0) (_L _0))) (_B 31 (_B 30 (_L _0) (_L _0)) (_B 32 (_L _0) (_B 33 (_L _0) (_L _0))))))) (_J 17 (_V 11 0x19a280e600baaa83965cea0a5488b829128a30a3d09cc28e020cde0e300668a038b20b20a240833783821e00) (_J 17 (_J 20 (_C 0 682 (_V 6 0x31b02150114051302090102) (_C 10 2 (_J 18 (_V 3 0x11203190209) (_J 18 (_Z 25 18) (_J 18 (_Z 7 18) (_J 18 (_V 11 0xae640a637730296361c0a5554e8293096b0a4b186028cae640a2c0f3c289222e0a1f18602820a00) (_C 13 0 (_C 7 1365 (_C 9 341 (_V 11 0x2c5c0a7c243829e1df60a6c5dd029403b70a4c0dac29217740a341b58289036b0a1c58b82840100) (_J 10 (_V 10 0x1b58029f20820a793378296036b0a490a9428a06d60a240dac28736b00a0cbba02810100) (_V 12 0x6d6829f06e00a781b5829d16370a500dac29219a20a348f6c28a036b0a1c0dac2860dad0a0c09e82810100))) (_C 4 0 (_V 9 0x21f031e041d011403130419030d20080206) (_C 9 341 (_V 12 0x1c63429f41040a75b58029b2c5c0a810a94295036b0a48db0c29920820a340745c038820820a1858b82840100) (_V 12 0x1c63429f41040a76b9902a06d600a590a94295036b0a48db0c29920820a340745c038820820a195cc82830100)))) (_C 9 341 (_V 12 0x124fd839e032a6e0e77dfec297014d390e54445c292718d0a3c0654dc38c0186680e24445c2870195370e140927ec3840500) (_J 10 (_V 11 0xae640a78820829c6d600a580dac29236c30a64820828d42a50a280745c038857320a0cbba02810100) (_V 11 0x291a0a78292c29c16370a500dac2920a550a64820828d2abb0a29b800288148d0a0c09e82810100)))))))) (_C 13 1 (_J 18 (_V 3 0x11203190209) (_J 18 (_Z 25 18) (_J 18 (_Z 7 18) (_J 18 (_V 11 0xc6180a72b990298ddcc0a58d870295553a0a4c25ac292c6180a32b99028b03cf0a2488b82870a00) (_C 9 342 (_J 16 (_C 6 0 (_C 0 683 (_V 8 0x51c0920021605150513010f050c0609) (_C 4 0 (_V 8 0x121e051c0521071f010f050c06090904) (_V 11 0x41040a74bba02a157320a8058b8296036b0a48db0c29942a50a40820828d01d1700e2082082860100))) (_V 10 0x23da029c0176020e7c37482951ec30a480927ec39057320a3e3da028c03900a2079442870900)) (_Z 31 28)) (_V 12 0x2b99029e41040a75b58029642a50a540dac29236c30a64820828d01d1700e20820828657320a0dc6342810100)))))) (_C 0 684 (_V 9 0x91e0a1d021605150513010f050c06090505) (_J 16 (_J 18 (_V 3 0x11203190209) (_J 18 (_Z 25 18) (_J 18 (_Z 7 18) (_J 18 (_V 11 0xc6180a72b990298ddcc0a58d870295553a0a4c25ac292c6180a32b99028b03cf0a2488b82870a00) (_V 9 0x8f680a7abfa829611170a493b0c299014d390e40820828f02fed00e211ff82810500))))) (_Z 31 28)))))) (_Z 26 20)) (_V 11 0x19a280e600baaa83965cea0a54cd1429128a30a3d09cc28e020cde0e300668a038b0f9b0a240833783821e00))) 25 (_6 (_2 q T) (_2 t j.1) (_2 j.2 l.1) (_2 l.2 u) (_2 x y) (_2 z U) (_2 m.1 m.2) (_q A B C) (_2 D E) (_2 V G) (_2 W F) (_2 h6 h9) (_2 iX iX) (_2 iX iX) (_2 iX iX) (_q iX iX iX)) (by decide+kernel)
lemma lRO(o:g=0->(i=1\/v=1)->e=0)(m:g=0->r=1->w=1->k<=1)(O:Frame j l i b v k r e w g a z u n D)(T:4<=j)(U:1<=l)(J:l+3<=j)(h:2<=l)(G:l=7):
  0<=7000*k+7000*r-14000*e-1322*w-7000*g+12008*i-17061*v+7000*((2:ℤ)^l*D)+19678*(if 0<g then e else 0):=by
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
 have s:1024∣g:=dvd_trans (show (2:ℤ)^10∣2^j from pow_dvd_pow _ oQ) gd
 have zp:1024∣z:=dvd_trans (show (2:ℤ)^10∣2^j from pow_dvd_pow _ oQ) zd
 have t:128∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^7∣2^l from pow_dvd_pow _ oQ) _
 have x:128∣k-r+w:=by
  have W:128∣(2:ℤ)^l*u:=dvd_mul_of_dvd_left (show (2:ℤ)^7∣2^l from pow_dvd_pow _ oQ) _
  rw[ord] at W
  omega
 have p:-128<=(2:ℤ)^l*D:=by rw[G];norm_num;omega
 rcases cs with ⟨C,wi,zero,z3,zl⟩|⟨E,zz,H,V⟩
 ·rw[if_neg (by omega: ¬0<g),mul_zero,add_zero]
  exact wC st an c y f q C wi zero z3 zl (o C) (m C) p s t x
 rcases V with ⟨P,B,N,wf,wc⟩|⟨F,lg,vr,un,np,wa⟩|⟨wm,wv,wp,va⟩
 ·have d:=wD st an c y f q E H P B N wf wc p s t x
  rw[if_pos (by omega:0<g)]
  linarith only[d]
 ·have d:=wE st an c y f q E H F vr lg p s t x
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
 have d:=wF st an c y f q E H wm wv va wp K p s t x
 rw[if_pos (by omega:0<g)]
 linarith only[d]
set_option maxHeartbeats 3200000
private lemma wK(x:Site i b v k r e w)(z:0<=a)(m:g%16=0)
  (I:(k-r+w)%2=0)(s:4∣d)(A:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (n:g=0)(y:w<=r+i)(zero:w<0 -> -w<=k)(J:v=1->2<=r/\w<=0/\(w<0->1-w<=k))(zl:-(k-r+w)<=d\/k-r+w<=d)(o:(i=1\/v=1)->e=0)(l:r=1->w=1->k<=1)(B:128∣g)(G:16∣d)(H:16∣k-r+w){cash:ℤ}(j:0<=cash)(c:8*k-4*w-34-31*i<=cash):
  0<=13*k+20*r-33*e-20*g+50*i-36*v+20*d+2*cash:=by
 obtain⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩:=x
 have p:2*v+e<=k+i:=by omega
 have q:e+v<=k+w:=by by_cases C:v=1<;>by_cases D:i=1<;>lia
 by_cases E:k-r+w<=0
 ·have f:k-r+w<=d:=by lia
  linarith only[f,p,q,n,ii,vn,j]
 have h:16<=k-r+w:=by omega
 have f:-(k-r+w)<=d:=by lia
 have u:e<=r:=by omega
 have t:i+e+v<=1:=by lia
 linarith only[f,h,y,t,ii,vn,eu,en,rn,u,c,n]
private lemma wL(n:Site i b v k r e w)(o:0<=a)(h:g%16=0)
  (z:(k-r+w)%2=0)(l:4∣d)(p:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (s:4<=g)(A:v=1->e=1)(u:g<=r)(c:2*g<=w+r\/2*g-i<=r)(q:5*g<=4*r\/2*g<=w+r)(wf:w<=r+i\/w=2*g+a-r)(B:w<=2*r+i)(t:128∣g)(x:16∣d)(y:16∣k-r+w){cash:ℤ}(m:0<=cash)(f:8*k-4*w-34-31*i<=cash):
  0<=13*k+20*r-33*e-20*g+50*i-36*v+20*d+2*cash:=by
 obtain⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩:=n
 rcases c with j|j<;>lia
private lemma wM(l:Site i b v k r e w)(m:0<=a)(f:g%16=0)
  (A:(k-r+w)%2=0)(h:4∣d)(n:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (o:4<=g)(B:v=1->e=1)(u:k=r-w)(C:v=1->2<=r)(x:g-d<=r+i)(p:128∣g)(y:16∣d)(z:16∣k-r+w){cash:ℤ}(j:0<=cash)(c:8*k-4*w-34-31*i<=cash):
  0<=13*k+20*r-33*e-20*g+50*i-36*v+20*d+2*cash:=by
 obtain⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩:=l
 by_cases t:g<=d<;>by_cases s:r<=1<;>by_cases q:e=0<;>lia
private lemma wN(s:Site i b v k r e w)(l:0<=a)(m:g%16=0)
  (t:(k-r+w)%2=0)(q:4∣d)(z:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (A:4<=g)(H:v=1->e=1)(n:w=2*g+a-r)(y:w<=2*r+i-4*v)(G:v=1->a=1)(x:5*w<=4*g+4*r-2*e+5*i+2)
  (o:24*d < -g->(8*d=-g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w))) \/
   (16*d=-g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w))) \/
   (d=-2/\g<=40/\(k-r+w)%4=2))(B:128∣g)(C:16∣d)(D:16∣k-r+w){cash:ℤ}(f:0<=cash)(c:8*k-4*w-34-31*i<=cash):
  0<=13*k+20*r-33*e-20*g+50*i-36*v+20*d+2*cash:=by
 obtain⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩:=s
 have h:128<=g:=by omega
 by_cases p:24*d < -g
 ·rcases o p with j|j|j
  ·obtain⟨d0,_,dl|dl⟩:=j
   ·linarith only[h,d0,dl,n,so,l,bn,iv,ii,vn,eu,f]
   ·by_cases u:g=128
    ·by_cases E:i=1<;>by_cases t:e=1<;>lia
    linarith only[h,d0,dl,n,l,so,bn,iv,ii,vn,eu,en,f,c,y,x,show 256<=g by lia]
  ·lia
  ·omega
 lia
lemma lQ2(p:g=0->(i=1\/v=1)->e=0)(o:g=0->r=1->w=1->k<=1)(N:Frame j l i b v k r e w g a z u n D)(S:4<=j)(T:1<=l)(I:l+3<=j)(h:2<=l)(wa:4<=l){cash:ℤ}(m:0<=cash)(d:8*k-4*w-34-31*i<=cash):
  0<=13*k+20*r-33*e-20*g+50*i-36*v+20*((2:ℤ)^l*D)+2*cash:=by
 obtain⟨st,an,zn,gd,zd,ord,lo,cs⟩:=N
 have c:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ S) gd
 have L:g%8=0:=by omega
 have c:=Int.dvd_iff_emod_eq_zero.mp c
 have z4:4∣z:=dvd_trans (show (2:ℤ)^2∣2^j from pow_dvd_pow _ oQ) zd
 have K:=upM j l g (2^l) u D z (k-r+w) (.inl I) rfl gd zd (by linarith only[ord]) lo
 have q:=K.2 h
 have f:4∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^2∣2^l from pow_dvd_pow _ h) _
 have y:(k-r+w)%2=0:=by
  have R:(2:ℤ)∣2^l:=by simpa using pow_dvd_pow (2:ℤ) T
  have hm:(2:ℤ)∣2^l*u:=dvd_mul_of_dvd_left R _
  omega
 have s:128∣g:=dvd_trans (show (2:ℤ)^7∣2^j from pow_dvd_pow _ oQ) gd
 have zp:128∣z:=dvd_trans (show (2:ℤ)^7∣2^j from pow_dvd_pow _ oQ) zd
 have t:16∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^4∣2^l from pow_dvd_pow _ oQ) _
 have x:16∣k-r+w:=by
  have V:16∣(2:ℤ)^l*u:=dvd_mul_of_dvd_left (show (2:ℤ)^4∣2^l from pow_dvd_pow _ oQ) _
  rw[ord] at V
  omega
 rcases cs with ⟨C,wi,zero,z3,zl⟩|⟨E,zz,G,U⟩
 ·exact wK st an c y f q C wi zero z3 zl (p C) (o C) s t x m d
 rcases U with ⟨O,B,M,wf,wc⟩|⟨W,F,vr,un,np,wb⟩|⟨wm,wv,wp,va⟩
 ·exact wL st an c y f q E G O B M wf wc s t x m d
 ·exact wM st an c y f q E G W vr F s t x m d
 have J:24*((2:ℤ)^l*D) < -g->(8*((2:ℤ)^l*D)=-g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w))) \/
   (16*((2:ℤ)^l*D)=-g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w))) \/
   (((2:ℤ)^l*D)=-2/\g<=40/\(k-r+w)%4=2):=by
  intro A
  have H:=upK j l g (2^l) u D oQ (.inl I) rfl gd oQ lo A
  rw[zz,zero_add] at ord
  rw[ord] at H
  rcases H with h|h|⟨P,hg,Q⟩
  ·exact Or.inl h
  ·exact Or.inr (Or.inl h)
  ·exact Or.inr (Or.inr ⟨P,by omega,Q⟩)
 exact wN st an c y f q E G wm wv va wp J s t x m d
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTLongWide69
section ProofsTLongShort69
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 1800000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D d:ℤ}{j l:ℕ}
private lemma wd(O:Site i b v k r e w)(P:0<=a)(z:g%16=0)
  (F:(k-r+w)%2=0)(M:4∣d)(R:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (U:g=0)(wi:w<=r+i)(zero:w<0 -> -w<=k)(z3:v=1->2<=r/\w<=0/\(w<0->1-w<=k))(zl:-(k-r+w)<=d\/k-r+w<=d)(j:(i=1\/v=1)->e=0)(db:-8<=d):
  0<=24*k+23*r-14*e-5*w-23*g+50*i-64*v+23*d:=by
 rcases O with ⟨J,Q,A,vn,K,S,B,T,W,L,N⟩
 have V:i≠1/\v≠1\/e=0:=by by_cases h:i=1\/v=1;exact Or.inr (j h);push Not at h;exact Or.inl h
 have C:0<=i:=Q0 J
 have D:0<=b:=Q0 A
 have E:0<=1-i-v:=Q0 K
 have G:0<=1-e:=Q0 B
 have H:0<=k+i:=Q0 L
 have I:0<=2*k-w-4*v+3*i-b:=Q0 N
 have m:0 <=-i\/0 <=-e:=by omega
 have n:0 <=-v\/0 <=-e:=by omega
 have f:0<=g/\0 <=-(g):=by omega
 have o:0<=r+i-w:=by omega
 have p:0 <=-v\/0<=r-2/\0 <=-w:=by lia
 have q:0<=d+k-r+w\/0<=d-k+r-w:=by lia
 have s:0<=w+2*k+3*i-e:=by lia
 have t:0<=w+2*k+3*i-3*v:=by lia
 have u:0<=r-e:=by omega
 have x:0<=r-2*v:=by omega
 have y:0<=k+w+i-v:=by lia
 by_contra! c
 have l:0 <=-1-((24)*k+(23)*r+-14*e+-5*w+-23*g+(50)*i+-64*v+(23)*d):=by clear*-c;lia
 exact Hc 14 (_B 4 (_B 2 (_B 1 (_L r) (_L d)) (_B 3 (_L g) (_L k))) (_B 6 (_B 5 (_L i) (_L v)) (_B 7 (_L e) (_B 8 (_L w) (_L b))))) (_B 10 (_B 5 (_B 2 (_B 1 (_L (_p (_s (_n (-1)) (_a (_a (_a (_a (_a (_a (_a (_m 24 lT) (_m 23 oH)) (_m (-14) oI)) (_m (-5) rM)) (_m (-23) oA)) (_m 50 oD)) (_m (-64) oW)) (_m 23 oJ))))) (_L (_p oD))) (_B 3 (_L Wq) (_B 4 (_L Wr) (_L (_p oA))))) (_B 7 (_B 6 (_L (_p (_g oA))) (_L (_p qE))) (_B 8 (_L Ws) (_B 9 (_L Wt) (_L Wu))))) (_B 15 (_B 12 (_B 11 (_L Wv) (_L Ww)) (_B 13 (_L (_p (_s oH oI))) (_B 14 (_L Wx) (_L WA)))) (_B 17 (_B 16 (_L Wa) (_L Wc)) (_B 18 (_L Wf) (_B 19 (_L Wb) (_L _0)))))) (_J 9 (_J 8 (_V 10 0x112090d1c0c2e096a08370701062e052a010200) (_V 10 0x1121c103e0d2e0937131e0801062e0561010200)) (_J 2 (_J 3 (_V 9 0xb121b0b380a5c090b065c05830352020400) (_V 9 0x2112d40b250a01140a24841804502858303f6020c00)) (_C 4 0 (_V 9 0xf6132112d40b250a01140a248418045028583020c00) (_V 8 0x31131d112e0f120e170917050e020100)))) 19 (_6 l C m (_2 n f.1) f.2 D o (_2 p q) s t u (_2 x y) E G H (_2 I iX)) (by decide+kernel)
private lemma we(G:Site i b v k r e w)(H:0<=a)(n:g%16=0)
  (Q:(k-r+w)%2=0)(D:4∣d)(J:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (N:4<=g)(R:v=1->e=1)(O:g<=r)(y:2*g<=w+r\/2*g-i<=r)(M:5*g<=4*r\/2*g<=w+r)(wf:w<=r+i\/w=2*g+a-r)(T:w<=2*r+i)(db:-8<=d):
  0<=24*k+23*r-12*e-5*w-23*g+50*i-64*v+23*d:=by
 rcases G with ⟨A,I,u,S,B,K,x,L,P,C,E⟩
 have o:0<=i:=Q0 A
 have p:0<=b:=Q0 u
 have q:0<=1-i-v:=Q0 B
 have s:0<=1-e:=Q0 x
 have z:0<=k+i:=Q0 C
 have t:0<=2*k-w-4*v+3*i-b:=Q0 E
 have j:0<=g+8*d:=by lia
 have l:0<=g-32:=by omega
 have m:0<=r-g:=by omega
 have c:0<=w+r-2*g\/0<=r+i-2*g:=by omega
 by_contra! f
 have h:0 <=-1-((24)*k+(23)*r+-12*e+-5*w+-23*g+(50)*i+-64*v+(23)*d):=Q0 f
 obtain c|c:=c
 ·linarith only[h,o,j,l,p,m,c,q,s,t]
 ·linarith only[h,o,j,l,p,c,q,s,z,t]
private lemma wg(J:Site i b v k r e w)(K:0<=a)(q:g%16=0)
  (S:(k-r+w)%2=0)(H:4∣d)(M:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (N:4<=g)(T:v=1->e=1)(P:k=r-w)(V:v=1->2<=r)(Q:g-d<=r+i)(db:-8<=d):
  0<=24*k+23*r-12*e-5*w-23*g+50*i-64*v+23*d:=by
 rcases J with ⟨E,L,s,U,G,t,x,u,R,O,I⟩
 have y:0<=i:=Q0 E
 have z:0<=b:=Q0 s
 have A:0<=1-i-v:=Q0 G
 have B:0<=e:=Q0 t
 have C:0<=1-e:=Q0 x
 have D:0<=2*k-w-4*v+3*i-b:=Q0 I
 have f:0<=r-e-2*((r-e)/2)/\0 <=-(r-e-2*((r-e)/2)):=Q0 u
 have h:0<=k-r+w/\0 <=-(k-r+w):=by omega
 have l:0<=r+i-g+d:=by omega
 have m:0<=d+r+2*i-g-e:=by omega
 have n:0<=k+i-3*v:=by omega
 have o:0<=r-1\/0 <=-e:=by omega
 have p:0<=d-g+r\/0 <=-i\/0<=r-3:=by omega
 by_contra! c
 have j:0 <=-1-((24)*k+(23)*r+-12*e+-5*w+-23*g+(50)*i+-64*v+(23)*d):=Q0 c
 exact Hc 13 (_B 5 (_B 2 (_B 1 (_L r) (_L d)) (_B 3 (_L g) (_B 4 (_L k) (_L i)))) (_B 7 (_B 6 (_L v) (_L e)) (_B 8 (_L w) (_B 9 (_L b) (_L ((r-e)/2)))))) (_B 10 (_B 5 (_B 2 (_B 1 (_L WG) (_L (_p oD))) (_B 3 (_L Wd) (_B 4 (_L We) (_L (_p qE))))) (_B 7 (_B 6 (_L (_p (_a (_s lT oH) rM))) (_L (_p (_g (_a (_s lT oH) rM))))) (_B 8 (_L WB) (_B 9 (_L Wo) (_L Wy))))) (_B 15 (_B 12 (_B 11 (_L (jQ (_p (_s oH (_n 1))) (_p (_g oI)))) (_L WH)) (_B 13 (_L Wa) (_B 14 (_L (_p oI)) (_L Wc)))) (_B 18 (_B 16 (_L Wb) (_B 17 (_L _0) (_L _0))) (_B 19 (_L _0) (_B 20 (_L _0) (_L _0)))))) (_C 0 5 (_C 7 2 (_C 9 2 (_C 3 2 (_C 5 0 (_J 11 (_J 10 (_V 9 0x98143a0f090e4b0b1c0a3f081c053a040600) (_V 8 0x4140a0f190b030a1c0915080a040200)) (_J 11 (_V 8 0x214050f0e0b0e090c080b0705040100) (_V 9 0x2c140e11050f0e0b0c080b070e0505040100))) (_V 4 0x4140113010c0109)) (_V 9 0x15131412110c250922080c070a060a030200)) (_V 4 0x2120110010d0102)) (_V 8 0x7110c0f050e100c070810070c040100)) (_V 9 0xe101d0f4c0c240821070e051d0422010300)) 16 (_6 j y f.1 (_2 f.2 z) h.1 h.2 l (_2 m n) o p A (_2 B C) D (_2 iX iX) iX (_2 iX iX)) (by decide+kernel)
private lemma wh(st:Site i b v k r e w)(n:0<=a)(O:g%16=0)
  (te:(k-r+w)%2=0)(h:4∣d)(dp:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (ge:4<=g)(ve:v=1->e=1)(l:w=2*g+a-r)(Q:w<=2*r+i-4*v)(va:v=1->a=1)(P:5*w<=4*g+4*r-2*e+5*i+2)
  (bl:24*d < -g->(8*d=-g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w))) \/
   (16*d=-g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w))) \/
   (d=-2/\g<=40/\(k-r+w)%4=2))(db:-8<=d):
  0<=24*k+23*r-12*e-5*w-23*g+50*i-64*v+23*d:=by
 rcases st with ⟨L,bi,R,M,iv,o,S,u,rn,k0,so⟩
 have T:0<=i:=Q0 L
 have U:0<=b:=Q0 R
 have V:0<=v:=Q0 M
 have W:0<=1-i-v:=Q0 iv
 have F:0<=e:=Q0 o
 have h6:0<=1-e:=Q0 S
 have h9:0<=2*k-w-4*v+3*i-b:=Q0 so
 have x:0<=a:=Q0 n
 have p:0<=r-e-2*((r-e)/2)/\0 <=-(r-e-2*((r-e)/2)):=Q0 u
 have y:0<=g+8*d:=by omega
 have z:0<=d+8:=by omega
 have A:0<=g-32:=by omega
 have B:0 <=-v\/0<=e-1:=by lia
 have q:0<=w-2*g-a+r/\0 <=-(w-2*g-a+r):=by omega
 have C:0<=2*r+i-4*v-w:=by omega
 have D:0<=4*g+4*r-2*e+5*i+2-5*w:=by omega
 have E:0 <=-v\/0<=a-1/\0<=1-a:=by lia
 have G:0<=g+24*d\/0<=8*d+g/\0 <=-8*d-g/\0<=g-3*(g/3)-1\/0<=16*d+g/\0 <=-16*d-g/\0<=g-3*(g/3)-1:=by lia
 have H:0<=g+24*d\/0<=8*d+g-1\/0 <=-8*d-g-1\/0<=9*g-8*(k-r+w)\/0<=8*(k-r+w)-11*g:=by lia
 have I:0<=3*r-2*g-a+2*i-3*v-1\/0 <=-e:=by
  by_cases f:0<=3*r-2*g-a+2*i-3*v-1
  ·exact Or.inl f
  have m:i=0/\v=0/\w=2*r:=Q3 f l Q L M
  have c:a+e<=1:=Q2 P l m
  have h:3*(r-e)=2*g+a-3*e:=Q1 l m
  have t:a=e:=Q3 u h c n o
  have N:a=0/\e=0:=Q4 t c n o
  right;clear*-N;omega
 have J:0<=3*r-2*g-a+2*i-3*v-1\/0<=3*(g/3)-g:=by
  by_cases f:0<=3*r-2*g-a+2*i-3*v-1
  ·exact Or.inl f
  have m:i=0/\v=0/\w=2*r:=Q3 f l Q L M
  have c:a+e<=1:=Q2 P l m
  have h:3*(r-e)=2*g+a-3*e:=Q1 l m
  have t:a=e:=Q3 u h c n o
  have N:a=0/\e=0:=Q4 t c n o
  right
  clear*-N l m
  omega
 have K:0<=g-64\/0<=32-g:=by omega
 by_contra! j
 have s:0 <=-1-((24)*k+(23)*r+-12*e+-5*w+-23*g+(50)*i+-64*v+(23)*d):=Q0 j
 exact Hc 18 (_B 6 (_B 3 (_B 1 (_L r) (_B 2 (_L d) (_L g))) (_B 4 (_L k) (_B 5 (_L i) (_L v)))) (_B 9 (_B 7 (_L e) (_B 8 (_L w) (_L b))) (_B 10 (_L ((r-e)/2)) (_B 11 (_L a) (_L (g/3)))))) (_B 16 (_B 8 (_B 4 (_B 2 (_B 1 (_L WG) (_L (_p oD))) (_B 3 (_L (_p pI)) (_L Wd))) (_B 6 (_B 5 (_L We) (_L Wk)) (_B 7 (_L (_p (_a oJ (_n 8)))) (_L (_p (_s oA (_n 32))))))) (_B 12 (_B 10 (_B 9 (_L Wz) (_L (_p qE))) (_B 11 (_L Wl) (_L Wm))) (_B 14 (_B 13 (_L Wn) (_L Wg)) (_B 15 (_L Wp) (_L Wh))))) (_B 24 (_B 20 (_B 18 (_B 17 (_L Wi) (_L (jQ (_p (_s (_s (_a (_s (_s (_m 3 oH) (_m 2 oA)) pI) (_m 2 oD)) (_m 3 oW)) (_n 1))) (_p (_g oI))))) (_B 19 (_L (_p oW)) (_L Wj))) (_B 22 (_B 21 (_L (jQ (_p (_s oA (_n 64))) (_p (_s (_n 32) oA)))) (_L Wa)) (_B 23 (_L (_p oI)) (_L Wc)))) (_B 28 (_B 26 (_B 25 (_L Wb) (_L _0)) (_B 27 (_L _0) (_L _0))) (_B 30 (_B 29 (_L _0) (_L _0)) (_B 31 (_L _0) (_B 32 (_L _0) (_L _0))))))) (_J 15 (_V 11 0xd8029803200a5d143c8034048028c03b80a280d80289330703b80a0808c02814800) (_J 15 (_J 19 (_J 8 (_J 16 (_V 3 0x11003190207) (_J 16 (_Z 25 16) (_J 16 (_Z 5 16) (_J 16 (_C 6 0 (_V 11 0x78029b02600a6080400a6028a02600a260020141dcc140a60282b0012800) (_C 9 11 (_V 11 0x281c041814170c151c1201100c0a04090f0714040c02) (_J 20 (_C 9 23 (_V 11 0x281d041814170c150f141c1201100c0a040914040c02) (_V 12 0x201d041b0c180919070a0c0910085f06100307020e010100)) (_V 12 0x40029c201b60185f14380a6009800817058003380270010800)))) (_J 20 (_C 0 43 (_C 3 45 (_C 7 85 (_V 6 0x101d081c1b140110080a0802) (_C 9 21 (_C 4 0 (_V 10 0x2c1e1c1d201c411f05130f1204100b0d050b1604) (_C 3 44 (_V 9 0x320808056305004802923110300dc00c17050800) (_V 10 0x12081b47c905c344cac643c31742006742860d020300))) (_V 4 0x21e011b01160103))) (_V 10 0x1c80a70080029b04200a5c20c029302900a4b3c4020c028bfd05d0015800)) (_V 9 0x771b02170f1042191d0d01400a200a0c28669010500)) (_V 10 0xc817051401dc0a4d2040b034077028b6c0845051c011800)))))) (_J 14 (_J 16 (_V 3 0x11003190207) (_J 16 (_Z 25 16) (_J 16 (_Z 5 16) (_J 16 (_C 9 11 (_V 11 0x281b041814170c151c1201100c0a04090f0714040c02) (_J 20 (_C 9 23 (_V 11 0x281c041814170c150f141c1201100c0a040914040c02) (_V 12 0x201c0c180919100e070a0c0904085f06100307020e010100)) (_V 12 0x40029b60185f14800e380a6009200817058003380270010800))) (_J 20 (_C 0 43 (_C 3 45 (_C 0 42 (_V 6 0x31d02150214011305120102) (_C 4 0 (_V 9 0x181c1c1e111404130c120310040d040b0808) (_V 9 0x771d691e02170f10421901400a3874340a0c2860500))) (_V 10 0x1c80a70080029b04200a5c20c029302900a4b3c4020c028bfd05d0015800)) (_V 9 0x771b02170f10421901400a3874340a0c28669010500)) (_V 10 0xc817051401dc0a4d2041b038b034077028b45051c011800)))))) (_J 16 (_V 3 0x11003190207) (_J 16 (_Z 25 16) (_J 16 (_Z 5 16) (_J 16 (_V 11 0x2600a6007802978015201002980a380a6028a02600a24141dcc1404c02812800) (_J 20 (_C 0 43 (_C 3 44 (_V 9 0x481d5015331450120910080e100d080a2008) (_C 4 0 (_V 6 0x21e031c021401130312010e) (_V 10 0x328792074905d4054ac6434387030342806742860300))) (_V 10 0x241c2417401309101019171b570bc50616010300)) (_V 10 0x400297051402300a4e40492040e06c403409a028b45051800)))))))) (_Z 26 19)) (_J 17 (_V 10 0x2400a60090029701000a45143c054028a02400a242c1c0940282a0013000) (_V 11 0x2400a60040029202400a45143c040028c02500a2809002890b0702500a0806802813000)))) 25 (_6 (_2 s T) (_2 x p.1) (_2 p.2 y) (_2 z A) (_2 B U) (_2 q.1 q.2) (_2 C D) (_2 E G) (_2 H I) (_2 V J) (_2 K W) (_2 F h6) (_2 h9 iX) (_2 iX iX) (_2 iX iX) (_q iX iX iX)) (by decide+kernel)
lemma hKa(o:g=0->(i=1\/v=1)->e=0)(K:Frame j l i b v k r e w g a z u n D)(P:4<=j)(Q:1<=l)(E:l+3<=j)(h:2<=l)(m:l<=3):
  0<=24*k+23*r-14*e-5*w-23*g+50*i-64*v+23*((2:ℤ)^l*D)+2*(if 0<g then e else 0):=by
 obtain⟨st,an,zn,gd,zd,ord,lo,cs⟩:=K
 have c:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ P) gd
 have I:g%8=0:=by omega
 have c:=Int.dvd_iff_emod_eq_zero.mp c
 have z4:4∣z:=dvd_trans (show (2:ℤ)^2∣2^j from pow_dvd_pow _ oQ) zd
 have H:=upM j l g (2^l) u D z (k-r+w) (.inl E) rfl gd zd (by linarith only[ord]) lo
 have q:=H.2 h
 have f:4∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^2∣2^l from pow_dvd_pow _ h) _
 have s:(k-r+w)%2=0:=by
  have O:(2:ℤ)∣2^l:=by simpa using pow_dvd_pow (2:ℤ) Q
  have hm:(2:ℤ)∣2^l*u:=dvd_mul_of_dvd_left O _
  omega
 have p:-8<=(2:ℤ)^l*D:=by
  have up:(2:ℤ)^l<=2^3:=pow_le_pow_right₀ (by decide) m
  have w:=mul_le_mul_of_nonneg_left (show -1<=D by omega) (show 0<=(2:ℤ)^l by positivity)
  rw[mul_neg_one] at w
  omega
 rcases cs with ⟨B,wi,zero,z3,zl⟩|⟨y,zz,A,R⟩
 ·rw[if_neg (by omega: ¬0<g),mul_zero,add_zero]
  exact wd st an c s f q B wi zero z3 zl (o B) p
 rcases R with ⟨L,x,J,wf,F⟩|⟨S,T,W,un,np,U⟩|⟨wm,wv,wp,V⟩
 ·have d:=we st an c s f q y A L x J wf F p
  rw[if_pos (by omega:0<g)]
  linarith only[d]
 ·have d:=wg st an c s f q y A S W T p
  rw[if_pos (by omega:0<g)]
  linarith only[d]
 have G:24*((2:ℤ)^l*D) < -g->(8*((2:ℤ)^l*D)=-g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w))) \/
   (16*((2:ℤ)^l*D)=-g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w))) \/
   (((2:ℤ)^l*D)=-2/\g<=40/\(k-r+w)%4=2):=by
  intro t
  have C:=upK j l g (2^l) u D oQ (.inl E) rfl gd oQ lo t
  rw[zz,zero_add] at ord
  rw[ord] at C
  rcases C with h|h|⟨M,hg,N⟩
  ·exact Or.inl h
  ·exact Or.inr (Or.inl h)
  ·exact Or.inr (Or.inr ⟨M,by omega,N⟩)
 have d:=wh st an c s f q y A wm wv V wp G p
 rw[if_pos (by omega:0<g)]
 linarith only[d]
end ProximityPrize.SubmissionBinaryLower.T60
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 1800000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D d:ℤ}{j l:ℕ}
private lemma wo(O:Site i b v k r e w)(P:0<=a)(z:g%16=0)
  (F:(k-r+w)%2=0)(M:4∣d)(R:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (U:g=0)(wi:w<=r+i)(zero:w<0 -> -w<=k)(z3:v=1->2<=r/\w<=0/\(w<0->1-w<=k))(zl:-(k-r+w)<=d\/k-r+w<=d)(j:(i=1\/v=1)->e=0)(db:-8<=d):
  0<=31*k+31*r-14*e-6*w-31*g+63*i-75*v+31*d:=by
 rcases O with ⟨J,Q,A,vn,K,S,B,T,W,L,N⟩
 have V:i≠1/\v≠1\/e=0:=by by_cases h:i=1\/v=1;exact Or.inr (j h);push Not at h;exact Or.inl h
 have C:0<=i:=Q0 J
 have D:0<=b:=Q0 A
 have E:0<=1-i-v:=Q0 K
 have G:0<=1-e:=Q0 B
 have H:0<=k+i:=Q0 L
 have I:0<=2*k-w-4*v+3*i-b:=Q0 N
 have m:0 <=-i\/0 <=-e:=by omega
 have n:0 <=-v\/0 <=-e:=by omega
 have f:0<=g/\0 <=-(g):=by omega
 have o:0<=r+i-w:=by omega
 have p:0 <=-v\/0<=r-2/\0 <=-w:=by omega
 have q:0<=d+k-r+w\/0<=d-k+r-w:=by lia
 have s:0<=w+2*k+3*i-e:=by lia
 have t:0<=w+2*k+3*i-3*v:=by lia
 have u:0<=r-e:=by omega
 have x:0<=r-2*v:=by omega
 have y:0<=k+w+i-v:=by lia
 by_contra! c
 have l:0 <=-1-((31)*k+(31)*r+-14*e+-6*w+-31*g+(63)*i+-75*v+(31)*d):=by clear*-c;lia
 exact Hc 12 (_B 4 (_B 2 (_B 1 (_L r) (_L d)) (_B 3 (_L g) (_L k))) (_B 6 (_B 5 (_L i) (_L v)) (_B 7 (_L e) (_B 8 (_L w) (_L b))))) (_B 10 (_B 5 (_B 2 (_B 1 (_L WC) (_L (_p oD))) (_B 3 (_L Wq) (_B 4 (_L Wr) (_L (_p oA))))) (_B 7 (_B 6 (_L (_p (_g oA))) (_L (_p qE))) (_B 8 (_L Ws) (_B 9 (_L Wt) (_L Wu))))) (_B 15 (_B 12 (_B 11 (_L Wv) (_L Ww)) (_B 13 (_L (_p (_s oH oI))) (_B 14 (_L Wx) (_L WA)))) (_B 17 (_B 16 (_L Wa) (_L Wc)) (_B 18 (_L Wf) (_B 19 (_L Wb) (_L _0)))))) (_J 9 (_J 8 (_V 8 0xb0d0e0c1f09350825071f051a010100) (_V 8 0x1c104b0d3e094a1331083e057e010200)) (_J 2 (_J 3 (_V 9 0x3120e0b0e0a1f0903061f0515031e020100) (_V 9 0x312150b070a1f0903061f0507031e020100)) (_C 4 0 (_V 9 0x1e130312150b070a1f0903061f0507020100) (_V 8 0x33132511320f190e1f091f050e020100)))) 19 (_6 l C m (_2 n f.1) f.2 D o (_2 p q) s t u (_2 x y) E G H (_2 I iX)) (by decide+kernel)
private lemma wq(G:Site i b v k r e w)(H:0<=a)(n:g%16=0)
  (Q:(k-r+w)%2=0)(D:4∣d)(J:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (N:4<=g)(R:v=1->e=1)(O:g<=r)(y:2*g<=w+r\/2*g-i<=r)(M:5*g<=4*r\/2*g<=w+r)(wf:w<=r+i\/w=2*g+a-r)(T:w<=2*r+i)(db:-8<=d):
  0<=31*k+31*r-14*e-6*w-31*g+63*i-75*v+31*d:=by
 rcases G with ⟨A,I,u,S,B,K,x,L,P,C,E⟩
 have o:0<=i:=Q0 A
 have p:0<=b:=Q0 u
 have q:0<=1-i-v:=Q0 B
 have s:0<=1-e:=Q0 x
 have z:0<=k+i:=Q0 C
 have t:0<=2*k-w-4*v+3*i-b:=Q0 E
 have j:0<=g+8*d:=by lia
 have l:0<=g-32:=by omega
 have m:0<=r-g:=by omega
 have c:0<=w+r-2*g\/0<=r+i-2*g:=by omega
 by_contra! f
 have h:0 <=-1-((31)*k+(31)*r+-14*e+-6*w+-31*g+(63)*i+-75*v+(31)*d):=Q0 f
 obtain c|c:=c
 ·linarith only[h,o,j,l,p,m,c,q,s,t]
 ·linarith only[h,o,j,l,p,c,q,s,z,t]
private lemma wr(D:Site i b v k r e w)(E:0<=a)(o:g%16=0)
  (P:(k-r+w)%2=0)(B:4∣d)(H:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (K:4<=g)(Q:v=1->e=1)(M:k=r-w)(S:v=1->2<=r)(N:g-d<=r+i)(db:-8<=d):
  0<=31*k+31*r-14*e-6*w-31*g+63*i-75*v+31*d:=by
 rcases D with ⟨L,G,p,R,z,I,q,J,O,A,C⟩
 have s:0<=b:=Q0 p
 have t:0<=1-i-v:=Q0 z
 have u:0<=1-e:=Q0 q
 have x:0<=k+i:=Q0 A
 have y:0<=2*k-w-4*v+3*i-b:=Q0 C
 have f:0<=k-r+w/\0 <=-(k-r+w):=by omega
 have j:0<=r+i-g+d:=by omega
 have l:0<=d+r+2*i-g-e:=by omega
 have m:0<=k+i-3*v:=by omega
 have n:0<=d-g+r\/0 <=-i\/0<=r-3:=by omega
 by_contra! c
 have h:0 <=-1-((31)*k+(31)*r+-14*e+-6*w+-31*g+(63)*i+-75*v+(31)*d):=Q0 c
 exact Hc 13 (_B 4 (_B 2 (_B 1 (_L r) (_L d)) (_B 3 (_L g) (_L k))) (_B 6 (_B 5 (_L i) (_L v)) (_B 7 (_L e) (_B 8 (_L w) (_L b))))) (_B 6 (_B 3 (_B 1 (_L WC) (_B 2 (_L (_p qE)) (_L (_p (_a (_s lT oH) rM))))) (_B 4 (_L (_p (_g (_a (_s lT oH) rM)))) (_B 5 (_L WB) (_L Wo)))) (_B 9 (_B 7 (_L Wy) (_B 8 (_L WH) (_L Wa))) (_B 11 (_B 10 (_L Wc) (_L Wf)) (_B 12 (_L Wb) (_L _0))))) (_C 4 0 (_V 8 0x130c060b020a11060e05110406010100) (_J 7 (_V 8 0x1a0c060b020a0e091f07110606010100) (_J 7 (_Z 7 12) (_V 9 0x140c250b4d0813072a053304130225010300)))) 12 (_8 h (_2 s f.1) f.2 (_2 j l) m (_2 n t) (_2 u x) (_2 y iX)) (by decide+kernel)
private lemma ws(W:Site i b v k r e w)(o:0<=a)(G:g%16=0)
  (te:(k-r+w)%2=0)(m:4∣d)(dp:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (ge:4<=g)(ve:v=1->e=1)(n:w=2*g+a-r)(wv:w<=2*r+i-4*v)(va:v=1->a=1)(F:5*w<=4*g+4*r-2*e+5*i+2)
  (bl:24*d < -g->(8*d=-g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w))) \/
   (16*d=-g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w))) \/
   (d=-2/\g<=40/\(k-r+w)%4=2))(db:-8<=d):
  0<=31*k+31*r-14*e-6*w-31*g+63*i-75*v+31*d:=by
 rcases W with ⟨J,bi,L,K,U,H,N,I,rn,k0,V⟩
 have O:0<=i:=Q0 J
 have P:0<=b:=Q0 L
 have Q:0<=v:=Q0 K
 have R:0<=1-i-v:=Q0 U
 have S:0<=1-e:=Q0 N
 have T:0<=2*k-w-4*v+3*i-b:=Q0 V
 have q:0<=a:=Q0 o
 have j:0<=r-e-2*((r-e)/2)/\0 <=-(r-e-2*((r-e)/2)):=Q0 I
 have s:0<=g+8*d:=by omega
 have t:0<=d+8:=by omega
 have u:0<=g-32:=by omega
 have l:0<=w-2*g-a+r/\0 <=-(w-2*g-a+r):=by omega
 have x:0<=2*r+i-4*v-w:=by omega
 have y:0<=4*g+4*r-2*e+5*i+2-5*w:=by omega
 have z:0<=g+24*d\/0<=8*d+g/\0 <=-8*d-g/\0<=g-3*(g/3)-1\/0<=16*d+g/\0 <=-16*d-g/\0<=g-3*(g/3)-1:=by lia
 have A:0<=g+24*d\/0<=8*d+g-1\/0 <=-8*d-g-1\/0<=9*g-8*(k-r+w)\/0<=8*(k-r+w)-11*g:=by omega
 have B:0<=g+24*d\/0<=16*d+g-1\/0 <=-16*d-g-1\/0<=21*g-16*(k-r+w)\/0<=16*(k-r+w)-23*g:=by lia
 have C:0<=3*r-2*g-a+2*i-3*v-1\/0<=3*(g/3)-g:=by
  by_cases h:0<=3*r-2*g-a+2*i-3*v-1
  ·exact Or.inl h
  have E:i=0/\v=0/\w=2*r:=Q3 h n wv J K
  have c:a+e<=1:=Q2 F n E
  have m:3*(r-e)=2*g+a-3*e:=Q1 n E
  have M:a=e:=Q3 I m c o H
  have ze:a=0/\e=0:=Q4 M c o H
  right
  clear*-ze n E
  omega
 have D:0<=g-64\/0<=32-g:=by omega
 by_contra! f
 have p:0 <=-1-((31)*k+(31)*r+-14*e+-6*w+-31*g+(63)*i+-75*v+(31)*d):=Q0 f
 exact Hc 17 (_B 6 (_B 3 (_B 1 (_L r) (_B 2 (_L d) (_L g))) (_B 4 (_L k) (_B 5 (_L i) (_L v)))) (_B 9 (_B 7 (_L e) (_B 8 (_L w) (_L b))) (_B 10 (_L ((r-e)/2)) (_B 11 (_L a) (_L (g/3)))))) (_B 13 (_B 6 (_B 3 (_B 1 (_L WC) (_B 2 (_L (_p oD)) (_L (_p pI)))) (_B 4 (_L Wd) (_B 5 (_L We) (_L Wk)))) (_B 9 (_B 7 (_L (_p (_a oJ (_n 8)))) (_B 8 (_L (_p (_s oA (_n 32)))) (_L (_p qE)))) (_B 11 (_B 10 (_L Wl) (_L Wm)) (_B 12 (_L Wn) (_L Wg))))) (_B 20 (_B 16 (_B 14 (_L Wh) (_B 15 (_L Wi) (_L (jQ (_p (_a oA (_m 24 oJ))) (jQ (_p (_s (_a (_m 16 oJ) oA) (_n 1))) (jQ (_p (_s (_s (_m (-16) oJ) oA) (_n 1))) (jQ (_p (_s (_m 21 oA) (_m 16 (_a (_s lT oH) rM)))) (_p (_s (_m 16 (_a (_s lT oH) rM)) (_m 23 oA)))))))))) (_B 18 (_B 17 (_L (_p oW)) (_L Wj)) (_B 19 (_L (jQ (_p (_s oA (_n 64))) (_p (_s (_n 32) oA)))) (_L Wa)))) (_B 23 (_B 21 (_L Wc) (_B 22 (_L Wb) (_L _0))) (_B 25 (_B 24 (_L _0) (_L _0)) (_B 26 (_L _0) (_L _0)))))) (_J 13 (_V 11 0x45c0a540cd02945d0d5e0cea0b056c0a2411702884b07056c0a0807902814800) (_J 13 (_J 17 (_J 14 (_V 3 0x10e03160207) (_J 14 (_Z 22 14) (_J 14 (_Z 5 14) (_J 14 (_C 6 0 (_V 11 0x8c029803180a56a040ac380e0028903180a20281e6c140e0028290012800) (_C 9 11 (_V 11 0x2819041514140c131c10010e0c0904080f0714040c02) (_J 18 (_V 11 0xc6029502300a50284aa040ac380e0028903180a226c140e0028290012800) (_V 12 0x5602993c187c1568137f124c097c081f05ac034c02ec010800)))) (_J 18 (_C 0 42 (_V 6 0x31802130212011105100102) (_C 4 0 (_C 3 45 (_V 10 0x3c0680480299a81201000a46a040f438e030040028a1f050800) (_V 9 0x18069c05320444c389c5b202808c028668010800)) (_V 9 0xba0299f01802180a4c7c3a0c58e030402c14402860800))) (_V 10 0x50140212d01138101f0e100c080bd00a1f050800)))))) (_Z 23 17)) (_J 15 (_V 3 0x20f03160107) (_J 15 (_Z 22 15) (_J 15 (_Z 13 15) (_J 15 (_V 11 0x18c029504600a5005402902b0f9b0d07000a2418c02882e0707000a0804802815000) (_V 10 0x48141f0f1f0d4c0c012c0a2d6024e81d600805202811000))))))) 22 (_6 p (_2 O q) j.1 (_2 j.2 s) t (_2 u P) (_2 l.1 l.2) (_2 x y) z (_2 A B) (_2 Q C) (_2 D R) S (_2 T iX) (_2 iX iX) (_2 iX iX)) (by decide+kernel)
lemma lQZ(m:g=0->(i=1\/v=1)->e=0)(J:Frame j l i b v k r e w g a z u n D)(O:4<=j)(P:1<=l)(C:l+3<=j)(h:2<=l)(f:l<=3):
  0<=31*k+31*r-14*e-6*w-31*g+63*i-75*v+31*((2:ℤ)^l*D):=by
 obtain⟨st,an,zn,gd,zd,ord,lo,cs⟩:=J
 have c:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ O) gd
 have H:g%8=0:=by omega
 have c:=Int.dvd_iff_emod_eq_zero.mp c
 have z4:4∣z:=dvd_trans (show (2:ℤ)^2∣2^j from pow_dvd_pow _ oQ) zd
 have G:=upM j l g (2^l) u D z (k-r+w) (.inl C) rfl gd zd (by linarith only[ord]) lo
 have p:=G.2 h
 have d:4∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^2∣2^l from pow_dvd_pow _ h) _
 have q:(k-r+w)%2=0:=by
  have N:(2:ℤ)∣2^l:=by simpa using pow_dvd_pow (2:ℤ) P
  have hm:(2:ℤ)∣2^l*u:=dvd_mul_of_dvd_left N _
  omega
 have o:-8<=(2:ℤ)^l*D:=by
  have up:(2:ℤ)^l<=2^3:=pow_le_pow_right₀ (by decide) f
  have w:=mul_le_mul_of_nonneg_left (show -1<=D by omega) (show 0<=(2:ℤ)^l by positivity)
  rw[mul_neg_one] at w
  omega
 rcases cs with ⟨A,wi,zero,z3,zl⟩|⟨x,zz,y,Q⟩
 ·exact wo st an c q d p A wi zero z3 zl (m A) o
 rcases Q with ⟨K,t,I,F,W⟩|⟨R,S,V,un,np,T⟩|⟨wm,wv,wp,U⟩
 ·exact wq st an c q d p x y K t I F W o
 ·exact wr st an c q d p x y R V S o
 have E:24*((2:ℤ)^l*D) < -g->(8*((2:ℤ)^l*D)=-g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w))) \/
   (16*((2:ℤ)^l*D)=-g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w))) \/
   (((2:ℤ)^l*D)=-2/\g<=40/\(k-r+w)%4=2):=by
  intro s
  have B:=upK j l g (2^l) u D oQ (.inl C) rfl gd oQ lo s
  rw[zz,zero_add] at ord
  rw[ord] at B
  rcases B with h|h|⟨L,hg,M⟩
  ·exact Or.inl h
  ·exact Or.inr (Or.inl h)
  ·exact Or.inr (Or.inr ⟨L,by omega,M⟩)
 exact ws st an c q d p x y wm wv U wp E o
end ProximityPrize.SubmissionBinaryLower.T60
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 1800000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D d:ℤ}{j l:ℕ}
private lemma wy(st:Site i b v k r e w)(an:0<=a)(K:g%16=0)
  (te:(k-r+w)%2=0)(W:4∣d)(dp:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (P:g=0)(wi:w<=r+i)(zero:w<0 -> -w<=k)(p:v=1->2<=r/\w<=0/\(w<0->1-w<=k))(zl:-(k-r+w)<=d\/k-r+w<=d)(n:(i=1\/v=1)->e=0)(I:r=1->w=1->k<=1)(db:-4<=d)(gp:32∣g)(pd:4∣d)(pt:4∣k-r+w){cash:ℤ}(F:0<=cash)(u:8*k-4*w-34-31*i<=cash):
  0<=30*k+30*r-13*e-6*w-30*g+62*i-73*v+30*d:=by
 rcases st with ⟨c,bi,s,l,j,O,t,L,N,o,J⟩
 have M:i≠1/\v≠1\/e=0:=by by_cases h:i=1\/v=1;exact Or.inr (n h);push Not at h;exact Or.inl h
 have Q:0<=i:=Q0 c
 have R:0<=b:=Q0 s
 have S:0<=1-i-v:=Q0 j
 have T:0<=1-e:=Q0 t
 have U:0<=k+i:=Q0 o
 have V:0<=2*k-w-4*v+3*i-b:=Q0 J
 have x:0 <=-i\/0 <=-e:=Q4 M c j l
 have y:0 <=-v\/0 <=-e:=Q4 M c j l
 have m:0<=g/\0 <=-(g):=Q0 P
 have z:0<=r+i-w:=Q0 wi
 have A:0 <=-v\/0<=r-2/\0 <=-w:=Q4 l c j p
 have B:0<=d+k-r+w\/0<=d-k+r-w:=Q0 zl
 have C:0<=w+2*k+3*i-e:=by clear*-c te L t zero o;omega
 have D:0<=w+2*k+3*i-3*v:=by clear*-c l j p zero o J s;omega
 have E:0<=r-e:=Q4 L t O N
 have G:0<=r-2*v:=Q3 j c l p N
 have H:0<=k+w+i-v:=by clear*-c o zero p J s l j;omega
 by_contra! f
 have q:0 <=-1-((30)*k+(30)*r+-13*e+-6*w+-30*g+(62)*i+-73*v+(30)*d):=Q0 f
 exact Hc 13 (_B 4 (_B 2 (_B 1 (_L r) (_L d)) (_B 3 (_L g) (_L k))) (_B 6 (_B 5 (_L i) (_L v)) (_B 7 (_L e) (_B 8 (_L w) (_L b))))) (_B 10 (_B 5 (_B 2 (_B 1 (_L WD) (_L (_p oD))) (_B 3 (_L Wq) (_B 4 (_L Wr) (_L (_p qE))))) (_B 7 (_B 6 (_L (_p oA)) (_L (_p (_g oA)))) (_B 8 (_L Ws) (_B 9 (_L Wt) (_L Wu))))) (_B 15 (_B 12 (_B 11 (_L Wv) (_L Ww)) (_B 13 (_L (_p (_s oH oI))) (_B 14 (_L Wx) (_L WA)))) (_B 17 (_B 16 (_L Wa) (_L Wc)) (_B 18 (_L Wf) (_B 19 (_L Wb) (_L _0)))))) (_J 9 (_J 8 (_V 8 0xb0d0d0c1e09330824071e061a010100) (_V 8 0x1a10490d3c0948132f083c067c010200)) (_J 2 (_J 3 (_V 9 0x3120e0b0d0a1e091e06030413031c020100) (_V 9 0x9123d0b140a5a095a060904130354020300)) (_C 4 0 (_V 9 0x541309123d0b140a5a095a06090413020300) (_V 8 0x33132411310f180e1e091e060d020100)))) 19 (_6 q Q x (_2 y R) m.1 m.2 z (_2 A B) C D E (_2 G H) S T U (_2 V iX)) (by decide+kernel)
private lemma wz(K:Site i b v k r e w)(L:0<=a)(o:g%16=0)
  (V:(k-r+w)%2=0)(H:4∣d)(y:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (B:4<=g)(W:v=1->e=1)(R:g<=r)(A:2*g<=w+r\/2*g-i<=r)(P:5*g<=4*r\/2*g<=w+r)(wf:w<=r+i\/w=2*g+a-r)(wc:w<=2*r+i)(db:-4<=d)(Q:32∣g)(S:4∣d)(T:4∣k-r+w){cash:ℤ}(I:0<=cash)(m:8*k-4*w-34-31*i<=cash):
  0<=30*k+30*r-13*e-6*w-30*g+62*i-73*v+30*d:=by
 rcases K with ⟨D,M,x,F,E,N,z,O,U,G,J⟩
 have p:0<=i:=Q0 D
 have q:0<=b:=Q0 x
 have s:0<=1-i-v:=Q0 E
 have t:0<=1-e:=Q0 z
 have C:0<=k+i:=Q0 G
 have u:0<=2*k-w-4*v+3*i-b:=Q0 J
 have j:0<=g+8*d:=Q1 y B
 have l:0<=g-32:=by omega
 have n:0<=r-g:=by omega
 have c:0<=w+r-2*g\/0<=r+i-2*g:=by omega
 by_contra! f
 have h:0 <=-1-((30)*k+(30)*r+-13*e+-6*w+-30*g+(62)*i+-73*v+(30)*d):=Q0 f
 obtain c|c:=c
 ·linarith only[h,p,j,l,q,n,c,s,t,u]
 ·linarith only[h,p,j,l,q,c,s,t,C,u]
private lemma wA(S:Site i b v k r e w)(T:0<=a)(K:g%16=0)
  (te:(k-r+w)%2=0)(Q:4∣d)(V:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (W:4<=g)(y:v=1->e=1)(t:k=r-w)(A:v=1->2<=r)(u:g-d<=r+i)(db:-4<=d)(q:32∣g)(x:4∣d)(F:4∣k-r+w){cash:ℤ}(R:0<=cash)(C:8*k-4*w-34-31*i<=cash):
  0<=30*k+30*r-13*e-6*w-30*g+62*i-73*v+30*d:=by
 rcases S with ⟨s,U,f,z,h,n,p,o,l,j,m⟩
 have L:0<=b:=Q0 f
 have M:0<=1-i-v:=Q0 h
 have N:0<=r:=Q0 l
 have O:0<=k+i:=Q0 j
 have P:0<=2*k-w-4*v+3*i-b:=Q0 m
 have D:0 <=-v\/0<=e-1:=by clear*-s f z h n p o l j m u t A q x y;omega
 have E:0<=r+i-g+d:=by clear*-s f z h n p o l j m u t A q x y;omega
 have G:0<=d+r+2*i-g-e:=by clear*-s f z h n p o l j m u t A q x y;omega
 have H:0<=r-3*v:=by clear*-s f z h n p o l j m u t A q x y;omega
 have I:0<=d-g\/0<=r-3:=by clear*-s f z h n p o l j m u t A q x y;omega
 have J:0<=3*k+3*i-r-4*v-b:=by clear*-s f z h n p o l j m u t A q x y;omega
 by_contra! c
 have B:0 <=-1-((30)*k+(30)*r+-13*e+-6*w+-30*g+(62)*i+-73*v+(30)*d):=Q0 c
 exact Hc 12 (_B 4 (_B 2 (_B 1 (_L r) (_L d)) (_B 3 (_L g) (_L k))) (_B 6 (_B 5 (_L i) (_L v)) (_B 7 (_L e) (_B 8 (_L w) (_L b))))) (_B 6 (_B 3 (_B 1 (_L WD) (_B 2 (_L Wz) (_L (_p qE)))) (_B 4 (_L WB) (_B 5 (_L Wo) (_L (_p (_s oH (_m 3 oW))))))) (_B 9 (_B 7 (_L (jQ (_p (_s oJ oA)) (_p (_s oH (_n 3))))) (_B 8 (_L WF) (_L Wa))) (_B 10 (_L (_p oH)) (_B 11 (_L Wf) (_L Wb))))) (_J 6 (_V 8 0x120b360a020933063105270412020300) (_J 1 (_V 9 0x60b1108060706060d0411030c0208010100) (_V 9 0x60b190806070606150409030c0208010100))) 12 (_8 B (_2 D L) E (_2 G H) I (_2 J M) N (_2 O P)) (by decide+kernel)
private lemma wB(st:Site i b v k r e w)(p:0<=a)(J:g%16=0)
  (te:(k-r+w)%2=0)(n:4∣d)(P:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (S:4<=g)(ve:v=1->e=1)(o:w=2*g+a-r)(wv:w<=2*r+i-4*v)(va:v=1->a=1)(wp:5*w<=4*g+4*r-2*e+5*i+2)
  (I:24*d < -g->(8*d=-g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w))) \/
   (16*d=-g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w))) \/
   (d=-2/\g<=40/\(k-r+w)%4=2))(db:-4<=d)(gp:32∣g)(H:4∣d)(pt:4∣k-r+w){cash:ℤ}(wa:0<=cash)(s:8*k-4*w-34-31*i<=cash):
  0<=30*k+30*r-13*e-6*w-30*g+62*i-73*v+30*d:=by
 rcases st with ⟨M,bi,O,N,iv,K,R,L,rn,k0,so⟩
 have T:0<=i:=Q0 M
 have U:0<=b:=Q0 O
 have V:0<=v:=Q0 N
 have W:0<=1-i-v:=Q0 iv
 have F:0<=1-e:=Q0 R
 have h9:0<=2*k-w-4*v+3*i-b:=Q0 so
 have t:0<=a:=Q0 p
 have j:0<=r-e-2*((r-e)/2)/\0 <=-(r-e-2*((r-e)/2)):=Q0 L
 have l:0<=d-4*(d/4)/\0 <=-(d-4*(d/4)):=Q0 H
 have u:0<=g+8*d:=Q1 P S
 have x:0<=d+4:=by omega
 have y:0<=g-32:=by omega
 have m:0<=w-2*g-a+r/\0 <=-(w-2*g-a+r):=by omega
 have z:0<=2*r+i-4*v-w:=by omega
 have A:0<=4*g+4*r-2*e+5*i+2-5*w:=by omega
 have B:0 <=-v\/0<=a-1/\0<=1-a:=by lia
 have C:0<=g+24*d\/0<=8*d+g/\0 <=-8*d-g/\0<=g-3*(g/3)-1\/0<=16*d+g/\0 <=-16*d-g/\0<=g-3*(g/3)-1:=by clear*-I H;lia
 have D:0<=g+24*d\/0<=8*d+g-1\/0 <=-8*d-g-1\/0<=9*g-8*(k-r+w)\/0<=8*(k-r+w)-11*g:=Q1 I H
 have E:0<=3*r-2*g-a+2*i-3*v-1\/0<=3*(g/3)-g:=by
  by_cases h:0<=3*r-2*g-a+2*i-3*v-1
  ·exact Or.inl h
  have G:i=0/\v=0/\w=2*r:=Q3 h o wv M N
  have c:a+e<=1:=Q2 wp o G
  have n:3*(r-e)=2*g+a-3*e:=Q1 o G
  have Q:a=e:=Q3 L n c p K
  have ze:a=0/\e=0:=Q4 Q c p K
  right
  clear*-ze o G
  omega
 by_contra! f
 have q:0 <=-1-((30)*k+(30)*r+-13*e+-6*w+-30*g+(62)*i+-73*v+(30)*d):=Q0 f
 exact Hc 16 (_B 7 (_B 3 (_B 1 (_L r) (_B 2 (_L d) (_L g))) (_B 5 (_B 4 (_L k) (_L i)) (_B 6 (_L v) (_L e)))) (_B 11 (_B 9 (_B 8 (_L w) (_L b)) (_B 10 (_L ((r-e)/2)) (_L a))) (_B 13 (_B 12 (_L (g/3)) (_L (0:ℤ))) (_B 14 (_L (0:ℤ)) (_L (d/4)))))) (_B 14 (_B 7 (_B 3 (_B 1 (_L WD) (_B 2 (_L (_p oD)) (_L (_p pI)))) (_B 5 (_B 4 (_L Wd) (_L We)) (_B 6 (_L (_p (_s oJ (_m 4 Dl)))) (_L (_p (_g (_s oJ (_m 4 Dl)))))))) (_B 10 (_B 8 (_L Wk) (_B 9 (_L (_p (_a oJ (_n 4)))) (_L (_p (_s oA (_n 32)))))) (_B 12 (_B 11 (_L (_p qE)) (_L Wl)) (_B 13 (_L Wm) (_L Wn))))) (_B 21 (_B 17 (_B 15 (_L Wg) (_B 16 (_L Wp) (_L Wh))) (_B 19 (_B 18 (_L Wi) (_L (_p oW))) (_B 20 (_L Wj) (_L Wa)))) (_B 24 (_B 22 (_L Wc) (_B 23 (_L Wb) (_L _0))) (_B 26 (_B 25 (_L _0) (_L _0)) (_B 27 (_L _0) (_L _0)))))) (_J 16 (_V 11 0x3c162a150510050e0d0d4a0b3c0a03094a021e010400) (_J 16 (_J 19 (_J 17 (_V 3 0x11103170209) (_J 17 (_Z 23 17) (_J 17 (_Z 7 17) (_J 17 (_C 6 0 (_V 10 0x41029901800a593048544406c028b01800a292c1c06c028258011400) (_C 9 11 (_V 11 0x281a041614150c141c1201110c0b040a0f0914040c02) (_J 15 (_V 12 0x2a1a08190f160c170d0f090b0f0a7e081503090211010100) (_V 10 0x60029601040a553048544406c028f01b00a2c060028a4b0758011400)))) (_C 3 21 (_V 9 0x36064205006402923911340ef40d95091e070800) (_C 9 10 (_V 11 0x701a2819a015f813a0121911f80c05091e0738040800) (_J 15 (_V 11 0x1b06a8c4c7844285d7c3c643a8c30050028836032d010800) (_V 11 0x1380a68053029378122d114117641b01b00a300dc02889c0350010c00)))))))) (_Z 24 19)) (_J 19 (_C 14 (-1) (_V 12 0x8190f160d15071308120210090b0f0a0206100203010100) (_V 4 0x4019011701091005)) (_Z 24 19)))) 23 (_6 q (_2 T t) (_2 j.1 j.2) (_2 l.1 l.2) u (_2 x y) (_2 U m.1) (_2 m.2 z) A (_2 B C) (_2 D V) (_2 E W) F (_2 h9 iX) (_2 iX iX) (_2 iX iX)) (by decide+kernel)
lemma lQ0(p:g=0->(i=1\/v=1)->e=0)(o:g=0->r=1->w=1->k<=1)(P:Frame j l i b v k r e w g a z u n D)(U:4<=j)(V:1<=l)(K:l+3<=j)(h:2<=l)(H:l=2){cash:ℤ}(m:0<=cash)(d:8*k-4*w-34-31*i<=cash):
  0<=30*k+30*r-13*e-6*w-30*g+62*i-73*v+30*((2:ℤ)^l*D):=by
 obtain⟨st,an,zn,gd,zd,ord,lo,cs⟩:=P
 have c:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ U) gd
 have N:g%8=0:=by omega
 have c:=Int.dvd_iff_emod_eq_zero.mp c
 have z4:4∣z:=dvd_trans (show (2:ℤ)^2∣2^j from pow_dvd_pow _ oQ) zd
 have M:=upM j l g (2^l) u D z (k-r+w) (.inl K) rfl gd zd (by linarith only[ord]) lo
 have s:=M.2 h
 have f:4∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^2∣2^l from pow_dvd_pow _ h) _
 have A:(k-r+w)%2=0:=by
  have T:(2:ℤ)∣2^l:=by simpa using pow_dvd_pow (2:ℤ) V
  have hm:(2:ℤ)∣2^l*u:=dvd_mul_of_dvd_left T _
  omega
 have t:32∣g:=dvd_trans (show (2:ℤ)^5∣2^j from pow_dvd_pow _ oQ) gd
 have zp:32∣z:=dvd_trans (show (2:ℤ)^5∣2^j from pow_dvd_pow _ oQ) zd
 have x:4∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^2∣2^l from pow_dvd_pow _ oQ) _
 have y:4∣k-r+w:=by
  have F:4∣(2:ℤ)^l*u:=dvd_mul_of_dvd_left (show (2:ℤ)^2∣2^l from pow_dvd_pow _ oQ) _
  rw[ord] at F
  omega
 have q:-4<=(2:ℤ)^l*D:=by rw[H];norm_num;omega
 rcases cs with ⟨E,wi,zero,z3,zl⟩|⟨G,zz,I,W⟩
 ·exact wy st an c A f s E wi zero z3 zl (p E) (o E) q t x y m d
 rcases W with ⟨Q,C,O,wf,wc⟩|⟨kn,lg,vr,un,np,wa⟩|⟨wm,wv,wp,va⟩
 ·exact wz st an c A f s G I Q C O wf wc q t x y m d
 ·exact wA st an c A f s G I kn vr lg q t x y m d
 have L:24*((2:ℤ)^l*D) < -g->(8*((2:ℤ)^l*D)=-g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w))) \/
   (16*((2:ℤ)^l*D)=-g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w))) \/
   (((2:ℤ)^l*D)=-2/\g<=40/\(k-r+w)%4=2):=by
  intro B
  have J:=upK j l g (2^l) u D oQ (.inl K) rfl gd oQ lo B
  rw[zz,zero_add] at ord
  rw[ord] at J
  rcases J with h|h|⟨R,hg,S⟩
  ·exact Or.inl h
  ·exact Or.inr (Or.inl h)
  ·exact Or.inr (Or.inr ⟨R,by omega,S⟩)
 exact wB st an c A f s G I wm wv va wp L q t x y m d
end ProximityPrize.SubmissionBinaryLower.T60
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 1800000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D d:ℤ}{j l:ℕ}
private lemma wG(st:Site i b v k r e w)(an:0<=a)(Q:g%16=0)
  (te:(k-r+w)%2=0)(wa:4∣d)(dp:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (V:g=0)(wi:w<=r+i)(zero:w<0 -> -w<=k)(O:v=1->2<=r/\w<=0/\(w<0->1-w<=k))(zl:-(k-r+w)<=d\/k-r+w<=d)(q:(i=1\/v=1)->e=0)(N:r=1->w=1->k<=1)(db:-8<=d)(gp:64∣g)(pd:8∣d)(pt:8∣k-r+w){cash:ℤ}(s:0<=cash)(c:8*k-4*w-34-31*i<=cash):
  0<=135*k+150*r-75*e-21*w-150*g+276*i-350*v+150*d+4*cash:=by
 rcases st with ⟨f,bi,P,m,l,R,y,x,T,t,U⟩
 have S:i≠1/\v≠1\/e=0:=by by_cases h:i=1\/v=1;exact Or.inr (q h);push Not at h;exact Or.inl h
 have W:0<=i:=Q0 f
 have F:0<=b:=Q0 P
 have h3:0<=v:=Q0 m
 have h4:0<=1-i-v:=Q0 l
 have h5:0<=e:=Q0 R
 have h6:0<=1-e:=Q0 y
 have h8:0<=k+i:=Q0 t
 have h9:0<=2*k-w-4*v+3*i-b:=Q0 U
 have n:0<=r-e-2*((r-e)/2)/\0 <=-(r-e-2*((r-e)/2)):=Q0 x
 have o:0<=k-r+w-8*((k-r+w)/8)/\0 <=-(k-r+w-8*((k-r+w)/8)):=Q0 pt
 have z:0<=d+8:=Q0 db
 have A:0 <=-i\/0 <=-e:=Q4 S f l m
 have B:0 <=-v\/0 <=-e:=Q4 S f l m
 have p:0<=g/\0 <=-(g):=Q0 V
 have C:0<=r+i-w:=Q0 wi
 have D:0 <=-v\/0<=r-2/\0 <=-w:=Q4 m f l O
 have E:0<=d+k-r+w\/0<=d-k+r-w:=Q0 zl
 have G:0<=w+2*k+3*i-e:=by clear*-f te x y zero t;omega
 have H:0<=w+2*k+3*i-3*v:=by clear*-f m l O zero t U P;omega
 have I:0<=r-e:=Q4 x y R T
 have J:0<=r-2*v:=Q3 l f m O T
 have K:0<=k+w+i:=Q2 f t zero
 have L:0<=cash:=Q1 s c
 have M:0<=cash-8*k+4*w+34+31*i:=Q1 s c
 by_contra! j
 have u:0 <=-1-((135)*k+(150)*r+-75*e+-21*w+-150*g+(276)*i+-350*v+(150)*d+(4)*cash):=by clear*-j;lia
 exact Hc 17 (_B 8 (_B 4 (_B 2 (_B 1 (_L r) (_L d)) (_B 3 (_L g) (_L k))) (_B 6 (_B 5 (_L i) (_L v)) (_B 7 (_L e) (_L w)))) (_B 12 (_B 10 (_B 9 (_L b) (_L ((r-e)/2))) (_B 11 (_L (0:ℤ)) (_L (0:ℤ)))) (_B 14 (_B 13 (_L cash) (_L (0:ℤ))) (_B 15 (_L (0:ℤ)) (_L ((k-r+w)/8)))))) (_B 15 (_B 7 (_B 3 (_B 1 (_L (_p (_s (_n (-1)) (_a (_a (_a (_a (_a (_a (_a (_a (_m 135 lT) (_m 150 oH)) (_m (-75) oI)) (_m (-21) rM)) (_m (-150) oA)) (_m 276 oD)) (_m (-350) oW)) (_m 150 oJ)) (_m 4 rX))))) (_B 2 (_L (_p oD)) (_L Wd))) (_B 5 (_B 4 (_L We) (_L (_p (_s (_a (_s lT oH) rM) (_m 8 tP))))) (_B 6 (_L (_p (_g (_s (_a (_s lT oH) rM) (_m 8 tP))))) (_L (_p (_a oJ (_n 8))))))) (_B 11 (_B 9 (_B 8 (_L Wq) (_L Wr)) (_B 10 (_L (_p qE)) (_L (_p oA)))) (_B 13 (_B 12 (_L (_p (_g oA))) (_L Ws)) (_B 14 (_L Wt) (_L Wu))))) (_B 23 (_B 19 (_B 17 (_B 16 (_L Wv) (_L Ww)) (_B 18 (_L (_p (_s oH oI))) (_L Wx))) (_B 21 (_B 20 (_L (_p oW)) (_L (_p (_a (_a lT rM) oD)))) (_B 22 (_L (_p rX)) (_L (_p (_a (_a (_a (_s rX (_m 8 lT)) (_m 4 rM)) (_n 34)) (_m 31 oD))))))) (_B 27 (_B 25 (_B 24 (_L Wa) (_L (_p oI))) (_B 26 (_L Wc) (_L Wf))) (_B 29 (_B 28 (_L Wb) (_L _0)) (_B 30 (_L _0) (_L _0)))))) (_J 14 (_J 13 (_C 3 7 (_C 4 0 (_C 15 0 (_V 11 0x781e041536124b11960ef20d9c0c960b0f0578010100) (_V 5 0x81e011d011c010c0104)) (_V 10 0x781d041536124b11870ef20d9c0c960b0f060100)) (_V 10 0xd070105898492c45cc38044828d980c960b23060100)) (_V 10 0x9602990f16111505780a4812c028e05940a700fa028d04b00a2c1b3c2810800)) (_J 7 (_J 8 (_V 10 0x6c6c4057cc4004b028f02580a38096028b1b0902330a2009782870400) (_V 10 0x511b3015050c0a40054428f07080a381c2028b510902330a201c682870c00)) (_C 4 0 (_V 10 0x71a0a71446cc054143029001510a3c1c2028e07080a2d442408cc2870c00) (_C 15 (-1) (_C 9 3 (_V 8 0x21e081d011701140113010701050103) (_V 12 0x4b029e01820a70546d74692c6004282970415960b1509960696020100)) (_V 12 0x362029d01680a70b86c052829a0c1501b10a48070828e01c20a2cb827841c06c42840300))))) 28 (_6 u (_2 W n.1) (_2 n.2 o.1) (_2 o.2 z) (_2 A B) (_2 F p.1) (_2 p.2 C) (_2 D E) (_2 G H) (_2 I J) (_2 h3 K) (_2 L M) (_2 h4 h5) (_2 h6 h8) (_2 h9 iX) (_2 iX iX)) (by decide+kernel)
private lemma wH(K:Site i b v k r e w)(L:0<=a)(s:g%16=0)
  (W:(k-r+w)%2=0)(I:4∣d)(A:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (D:4<=g)(F:v=1->e=1)(R:g<=r)(C:2*g<=w+r\/2*g-i<=r)(P:5*g<=4*r\/2*g<=w+r)(wf:w<=r+i\/w=2*g+a-r)(wc:w<=2*r+i)(db:-8<=d)(Q:64∣g)(T:8∣d)(U:8∣k-r+w){cash:ℤ}(p:0<=cash)(c:8*k-4*w-34-31*i<=cash):
  0<=135*k+150*r-75*e-21*w-150*g+276*i-350*v+150*d+4*cash:=by
 rcases K with ⟨S,M,z,vn,G,N,B,O,V,H,J⟩
 have t:0<=b:=Q0 z
 have u:0<=1-i-v:=Q0 G
 have x:0<=1-e:=Q0 B
 have E:0<=k+i:=Q0 H
 have y:0<=2*k-w-4*v+3*i-b:=Q0 J
 have l:0<=g+8*d:=Q1 A D
 have m:0<=g-64:=by omega
 have q:0<=r-g:=by omega
 have f:0<=w+r-2*g\/0<=r+i-2*g:=by lia
 have n:0<=cash:=Q1 p c
 have o:0<=cash-8*k+4*w+34+31*i:=Q1 p c
 by_contra! h
 have j:0 <=-1-((135)*k+(150)*r+-75*e+-21*w+-150*g+(276)*i+-350*v+(150)*d+(4)*cash):=Q0 h
 obtain f|f:=f
 ·linarith only[j,l,m,t,q,f,n,o,u,x,y]
 ·linarith only[j,l,m,t,f,n,o,u,x,E,y]
private lemma wI(T:Site i b v k r e w)(U:0<=a)(L:g%16=0)
  (te:(k-r+w)%2=0)(S:4∣d)(W:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (F:4<=g)(B:v=1->e=1)(y:k=r-w)(D:v=1->2<=r)(z:g-d<=r+i)(db:-8<=d)(u:64∣g)(A:8∣d)(pt:8∣k-r+w){cash:ℤ}(K:0<=cash)(m:8*k-4*w-34-31*i<=cash):
  0<=135*k+150*r-75*e-21*w-150*g+276*i-350*v+150*d+4*cash:=by
 rcases T with ⟨x,V,j,C,n,s,l,t,p,o,q⟩
 have M:0<=b:=Q0 j
 have h4:0<=1-i-v:=Q0 n
 have P:0<=1-e:=Q0 l
 have Q:0<=r:=Q0 p
 have R:0<=k+i:=Q0 o
 have N:0<=2*k-w-4*v+3*i-b:=Q0 q
 have O:0<=r+i-g+d:=by clear*-x j C n s l t p o q z y D u A B;omega
 have G:0<=d+r+2*i-g-e:=by clear*-x j C n s l t p o q z y D u A B;omega
 have H:0<=k+i-3*v:=by clear*-x j C n s l t p o q z y D u A B;omega
 have c:0<=r-1\/0 <=-e:=by clear*-x j C n s l t p o q z y D u A B;omega
 have f:0<=d-g\/0<=r-7:=by clear*-x j C n s l t p o q z y D u A B;omega
 have J:0<=3*k+3*i-r-4*v-b:=by clear*-x j C n s l t p o q z y D u A B;omega
 have I:0<=cash:=Q1 K m
 by_contra! h
 have E:0 <=-1-((135)*k+(150)*r+-75*e+-21*w+-150*g+(276)*i+-350*v+(150)*d+(4)*cash):=Q0 h
 obtain f|f:=f
 ·obtain c|c:=c
  ·linarith only[E,M,G,H,c,f,J,I,P,N]
  ·linarith only[E,M,G,H,c,f,I,Q,R,N]
 ·first | linarith | omega
private lemma wJ(st:Site i b v k r e w)(I:0<=a)(P:g%16=0)
  (te:(k-r+w)%2=0)(E:4∣d)(V:32∣g/\(k-r+w)%4=0/\(0<g -> -g<=8*d))
  (ge:4<=g)(ve:v=1->e=1)(H:w=2*g+a-r)(wv:w<=2*r+i-4*v)(va:v=1->a=1)(wp:5*w<=4*g+4*r-2*e+5*i+2)
  (O:24*d < -g->(8*d=-g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w))) \/
   (16*d=-g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w))) \/
   (d=-2/\g<=40/\(k-r+w)%4=2))(db:-8<=d)(gp:64∣g)(S:8∣d)(pt:8∣k-r+w){cash:ℤ}(N:0<=cash)(t:8*k-4*w-34-31*i<=cash):
  0<=135*k+150*r-75*e-21*w-150*g+276*i-350*v+150*d+4*cash:=by
 rcases st with ⟨ii,bi,U,T,iv,J,F,Q,rn,k0,so⟩
 have h2:0<=b:=Q0 U
 have R:0<=v:=Q0 T
 have G:0<=1-i-v:=Q0 iv
 have h5:0<=e:=Q0 J
 have h6:0<=1-e:=Q0 F
 have h9:0<=2*k-w-4*v+3*i-b:=Q0 so
 have K:0<=a:=Q0 I
 have A:0<=r-e-2*((r-e)/2)/\0 <=-(r-e-2*((r-e)/2)):=Q0 Q
 have u:0<=g+8*d:=Q1 V ge
 have B:0<=d+8:=by omega
 have m:0<=g-64:=by omega
 have C:0<=w-2*g-a+r/\0 <=-(w-2*g-a+r):=by omega
 have L:0<=2*r+i-4*v-w:=by omega
 have n:0<=4*g+4*r-2*e+5*i+2-5*w:=by omega
 have f:0<=g+24*d\/0<=8*d+g/\0 <=-8*d-g/\0<=g-3*(g/3)-1\/0<=16*d+g/\0 <=-16*d-g/\0<=g-3*(g/3)-1:=by clear*-O S;lia
 have c:0<=g+24*d\/0<=8*d+g-1\/0 <=-8*d-g-1\/0<=9*g-8*(k-r+w)\/0<=8*(k-r+w)-11*g:=Q1 O S
 have h:0<=3*r-2*g-a+2*i-3*v-1\/0<=3*(g/3)-g:=by
  by_cases z:0<=3*r-2*g-a+2*i-3*v-1
  ·exact Or.inl z
  have M:i=0/\v=0/\w=2*r:=Q3 z H wv ii T
  have j:a+e<=1:=Q2 wp H M
  have E:3*(r-e)=2*g+a-3*e:=Q1 H M
  have W:a=e:=Q3 Q E j I J
  have ze:a=0/\e=0:=Q4 W j I J
  right
  clear*-ze H M
  omega
 have o:0<=cash:=Q1 N t
 by_contra! s
 have l:0 <=-1-((135)*k+(150)*r+-75*e+-21*w+-150*g+(276)*i+-350*v+(150)*d+(4)*cash):=Q0 s
 obtain f|f|f:=f
 ·first | linarith | omega
 ·obtain h|h:=h
  ·obtain c|c|c|c|c:=c
   ·linarith only[m,f,c]
   ·linarith only[f,c]
   ·linarith only[u,c]
   ·first | linarith | omega
   ·obtain p|p:=lt_or_ge r 43
    ·linarith only[K,m,C,L,R,G,p]
    ·obtain D|D:=lt_or_ge k 46
     ·obtain q|q:=lt_or_ge i 1
      ·linarith only[l,u,m,C,n,c,R,h,o,D,q]
      ·obtain x|x:=lt_or_ge ((r-e)/2) 22
       ·obtain y|y:=lt_or_ge k 45
        ·linarith only[l,A,u,m,n,c,o,G,p,x,y]
        ·linarith only[l,B,n,f,o,G,h6,p,q,y]
       ·linarith only[l,A,B,n,f,c,o,G,h5,q,x]
     ·first | linarith | omega
  ·linarith only[f,h]
 ·first | linarith | omega
lemma lQ1(p:g=0->(i=1\/v=1)->e=0)(o:g=0->r=1->w=1->k<=1)(P:Frame j l i b v k r e w g a z u n D)(U:4<=j)(V:1<=l)(K:l+3<=j)(h:2<=l)(H:l=3){cash:ℤ}(m:0<=cash)(d:8*k-4*w-34-31*i<=cash):
  0<=135*k+150*r-75*e-21*w-150*g+276*i-350*v+150*((2:ℤ)^l*D)+4*cash:=by
 obtain⟨st,an,zn,gd,zd,ord,lo,cs⟩:=P
 have c:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ U) gd
 have N:g%8=0:=by omega
 have c:=Int.dvd_iff_emod_eq_zero.mp c
 have z4:4∣z:=dvd_trans (show (2:ℤ)^2∣2^j from pow_dvd_pow _ oQ) zd
 have M:=upM j l g (2^l) u D z (k-r+w) (.inl K) rfl gd zd (by linarith only[ord]) lo
 have s:=M.2 h
 have f:4∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^2∣2^l from pow_dvd_pow _ h) _
 have A:(k-r+w)%2=0:=by
  have T:(2:ℤ)∣2^l:=by simpa using pow_dvd_pow (2:ℤ) V
  have hm:(2:ℤ)∣2^l*u:=dvd_mul_of_dvd_left T _
  omega
 have t:64∣g:=dvd_trans (show (2:ℤ)^6∣2^j from pow_dvd_pow _ oQ) gd
 have zp:64∣z:=dvd_trans (show (2:ℤ)^6∣2^j from pow_dvd_pow _ oQ) zd
 have x:8∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^3∣2^l from pow_dvd_pow _ oQ) _
 have y:8∣k-r+w:=by
  have F:8∣(2:ℤ)^l*u:=dvd_mul_of_dvd_left (show (2:ℤ)^3∣2^l from pow_dvd_pow _ oQ) _
  rw[ord] at F
  omega
 have q:-8<=(2:ℤ)^l*D:=by rw[H];norm_num;omega
 rcases cs with ⟨E,wi,zero,z3,zl⟩|⟨G,zz,I,W⟩
 ·exact wG st an c A f s E wi zero z3 zl (p E) (o E) q t x y m d
 rcases W with ⟨Q,C,O,wf,wc⟩|⟨kn,lg,vr,un,np,wa⟩|⟨wm,wv,wp,va⟩
 ·exact wH st an c A f s G I Q C O wf wc q t x y m d
 ·exact wI st an c A f s G I kn vr lg q t x y m d
 have L:24*((2:ℤ)^l*D) < -g->(8*((2:ℤ)^l*D)=-g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w))) \/
   (16*((2:ℤ)^l*D)=-g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w))) \/
   (((2:ℤ)^l*D)=-2/\g<=40/\(k-r+w)%4=2):=by
  intro B
  have J:=upK j l g (2^l) u D oQ (.inl K) rfl gd oQ lo B
  rw[zz,zero_add] at ord
  rw[ord] at J
  rcases J with h|h|⟨R,hg,S⟩
  ·exact Or.inl h
  ·exact Or.inr (Or.inl h)
  ·exact Or.inr (Or.inr ⟨R,by omega,S⟩)
 exact wJ st an c A f s G I wm wv va wp L q t x y m d
