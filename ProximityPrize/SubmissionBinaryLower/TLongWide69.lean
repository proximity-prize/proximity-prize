import ProximityPrize.SubmissionBinaryLower.TZH4New66
import ProximityPrize.SubmissionBinaryLower.TerminalCompanion6407
import ProximityPrize.SubmissionBinaryLower.BetaLocal0Step63
set_option Elab.async false
set_option linter.all false
private abbrev _2{a b:Prop}(x:a)(y:b):=And.intro x y
private abbrev _q{a b c:Prop}(x:a)(y:b)(z:c):=And.intro x (And.intro y z)
private abbrev _8{a b c d e f g h:Prop}(x1:a)(x2:b)(x3:c)(x4:d)(x5:e)(x6:f)(x7:g)(x8:h):=And.intro (And.intro (And.intro x1 x2) (And.intro x3 x4)) (And.intro (And.intro x5 x6) (And.intro x7 x8))
private abbrev _6{a b c d e f g h i j k l m n o p:Prop}(x1:a)(x2:b)(x3:c)(x4:d)(x5:e)(x6:f)(x7:g)(x8:h)(q:i)(r:j)(s:k)(t:l)(v:m)(w:n)(x:o)(y:p):=_2 (_8 x1 x2 x3 x4 x5 x6 x7 x8) (_8 q r s t v w x y)
open ProximityPrize.SubmissionBinaryLower.CutSumF
private abbrev _cq8ea_0:_F:=(_p (_s (_s (_n 1) _v4) _v5))
private abbrev _cq8ea_1:_F:=(_p (_s (_a (_s (_s (_m 2 _v3) _v7) (_m 4 _v5)) (_m 3 _v4)) _v8))
private abbrev _cq8ea_2:_F:=(_p (_s (_n 1) _v6))
private abbrev _cq8ea_3:_F:=(_p (_s (_s _v0 _v6) (_m 2 _v9)))
private abbrev _cq8ea_4:_F:=(_p (_g (_s (_s _v0 _v6) (_m 2 _v9))))
private abbrev _cq8ea_5:_F:=(_p (_a _v3 _v4))
private abbrev _cq8ea_6:_F:=(_p (_a _v2 (_m 8 _v1)))
private abbrev _cq8ea_7:_F:=(_p (_a (_s (_s _v7 (_m 2 _v2)) _v10) _v0))
private abbrev _cq8ea_8:_F:=(_p (_g (_a (_s (_s _v7 (_m 2 _v2)) _v10) _v0)))
private abbrev _cq8ea_9:_F:=(_p (_s (_s (_a (_m 2 _v0) _v4) (_m 4 _v5)) _v7))
private abbrev _cq8ea_10:_F:=(_p (_s (_a (_a (_s (_a (_m 4 _v2) (_m 4 _v0)) (_m 2 _v6)) (_m 5 _v4)) (_n 2)) (_m 5 _v7)))
private abbrev _cq8ea_11:_F:=(_al (_p (_a _v2 (_m 24 _v1))) (_al (_bo (_p (_a (_m 8 _v1) _v2)) (_bo (_p (_s (_m (-8) _v1) _v2)) (_p (_s (_s _v2 (_m 3 _v11)) (_n 1))))) (_bo (_p (_a (_m 16 _v1) _v2)) (_bo (_p (_s (_m (-16) _v1) _v2)) (_p (_s (_s _v2 (_m 3 _v11)) (_n 1)))))))
private abbrev _cq8ea_12:_F:=(_al (_p (_a _v2 (_m 24 _v1))) (_al (_p (_s (_a (_m 8 _v1) _v2) (_n 1))) (_al (_p (_s (_s (_m (-8) _v1) _v2) (_n 1))) (_al (_p (_s (_m 9 _v2) (_m 8 (_a (_s _v3 _v0) _v7)))) (_p (_s (_m 8 (_a (_s _v3 _v0) _v7)) (_m 11 _v2)))))))
private abbrev _cq8ea_13:_F:=(_al (_p (_s (_s (_a (_s (_s (_m 3 _v0) (_m 2 _v2)) _v10) (_m 2 _v4)) (_m 3 _v5)) (_n 1))) (_p (_s (_m 3 _v11) _v2)))
private abbrev _cq8ea_14:_F:=(_p (_s (_s (_a (_a _v1 _v0) (_m 2 _v4)) _v2) _v6))
private abbrev _cq8ea_15:_F:=(_al (_p (_g _v5)) (_bo (_p (_s _v10 (_n 1))) (_p (_s (_n 1) _v10))))
private abbrev _cq8ea_16:_F:=(_al (_p (_g _v4)) (_p (_g _v6)))
private abbrev _cq8ea_17:_F:=(_al (_p (_g _v5)) (_p (_g _v6)))
private abbrev _cq8ea_18:_F:=(_p (_s (_a _v0 _v4) _v7))
private abbrev _cq8ea_19:_F:=(_al (_p (_g _v5)) (_bo (_p (_s _v0 (_n 2))) (_p (_g _v7))))
private abbrev _cq8ea_20:_F:=(_al (_p (_a (_s (_a _v1 _v3) _v0) _v7)) (_p (_s (_a (_s _v1 _v3) _v0) _v7)))
private abbrev _cq8ea_21:_F:=(_p (_s (_a (_a _v7 (_m 2 _v3)) (_m 3 _v4)) _v6))
private abbrev _cq8ea_22:_F:=(_p (_s (_a (_a _v7 (_m 2 _v3)) (_m 3 _v4)) (_m 3 _v5)))
private abbrev _cq8ea_23:_F:=(_p (_s _v0 (_m 2 _v5)))
private abbrev _cq8ea_24:_F:=(_p (_s (_a _v3 _v4) (_m 3 _v5)))
private abbrev _cq8ea_25:_F:=(_al (_p (_g _v5)) (_p (_s _v6 (_n 1))))
private abbrev _cq8ea_26:_F:=(_p (_s (_a (_a _v3 _v7) _v4) _v5))
private abbrev _cq8ea_27:_F:=(_p (_a (_s (_a _v0 _v4) _v2) _v1))
private abbrev _cq8ea_28:_F:=(_p (_s (_n (-1)) (_a (_a (_a (_a (_a (_a (_a (_m 31 _v3) (_m 31 _v0)) (_m (-14) _v6)) (_m (-6) _v7)) (_m (-31) _v2)) (_m 63 _v4)) (_m (-75) _v5)) (_m 31 _v1))))
private abbrev _cq8ea_29:_F:=(_p (_s (_n (-1)) (_a (_a (_a (_a (_a (_a (_a (_m 30 _v3) (_m 30 _v0)) (_m (-13) _v6)) (_m (-6) _v7)) (_m (-30) _v2)) (_m 62 _v4)) (_m (-73) _v5)) (_m 30 _v1))))
private abbrev _cq8ea_30:_F:=(_p (_s (_n (-1)) (_a (_a (_a (_a (_a (_a (_a (_m 16 _v3) (_m 16 _v0)) (_m (-17) _v6)) (_m (-3) _v7)) (_m (-16) _v2)) (_m 40 _v4)) (_m (-64) _v5)) (_m 16 _v1))))
private abbrev _cq8ea_31:_F:=(_p (_s (_s (_s (_a (_m 3 _v3) (_m 3 _v4)) _v0) (_m 4 _v5)) _v8))
private abbrev _cq8ea_32:_F:=(_p (_s (_n (-1)) (_a (_a (_a (_a (_a (_a (_a (_m 24 _v3) (_m 23 _v0)) (_m (-12) _v6)) (_m (-5) _v7)) (_m (-23) _v2)) (_m 50 _v4)) (_m (-64) _v5)) (_m 23 _v1))))
private abbrev _cq8ea_33:_F:=(_al (_p (_a (_s _v1 _v2) _v0)) (_al (_p (_g _v4)) (_p (_s _v0 (_n 3)))))
section ProofsTLongWide69
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
private abbrev _TDP(g k r w d:ℤ):=32∣g/\(k-r+w)%4=0/\(0<g->-g<=8*d)
private lemma _t4{i v:ℤ}(h:i+v<=1):0<=1-i-v:=by omega
private lemma _t6{e:ℤ}(h:e<=1):0<=1-e:=by omega
private lemma _t8{i k:ℤ}(h:-i<=k):0<=k+i:=by omega
private lemma _t9{v i b k w:ℤ}(h:4*v-3*i+b<=2*k-w):0<=2*k-w-4*v+3*i-b:=by omega
private lemma _t11{r e:ℤ}(h:(r-e)%2=0):0<=r-e-2*((r-e)/2)/\0<=-(r-e-2*((r-e)/2)):=by omega
private lemma _t16{g k r w d:ℤ}(h:_TDP g k r w d)(a:4<=g):0<=g+8*d:=by omega
set_option maxHeartbeats 1800000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D d:ℤ}{j l:ℕ}
private lemma uCUS(s:Site i b v k r e w)(an:0<=a)(x:g%16=0)(j:(k-r+w)%2=0)(aa:4∣d)(dp:_TDP g k r w d)(p:g=0)(wi:w<=r+i)(m:w<0 -> -w<=k)(t:v=1->2<=r/\w<=0/\(w<0->1-w<=k))(zl:-(k-r+w)<=d\/k-r+w<=d)(f:(i=1\/v=1)->e=0)(l:r=1->w=1->k<=1)(db:-128<=d)(gp:1024∣g)(pd:128∣d)(pt:128∣k-r+w) :
  0<=16*k+16*r-32*e-3*w-16*g+40*i-64*v+16*d:=by
 rcases s with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have o: i=0->r=1->w<=0:=by
  intro q r0;clear*-q r0 wi l j so bn vn
  lia
 clear*-ii bi bn vn iv en eu er rn k0 so j p wi m t zl f o;have c:i=0/\v=0\/e=0:=by lia
 clear f;subst g;rcases zl with y|y
 .rcases c with ⟨ii0,vv0⟩|e0
  .by_cases h:r=1 <;> lia
  .omega
 .by_cases h:w<0
  .rcases c with ⟨ii0,vv0⟩|e0 <;> lia
  .rcases c with ⟨ii0,vv0⟩|e0
   .have he:e<=k:=by by_cases z:k=0 <;> lia
    omega
   .by_cases n:k<0
    .have pw:1<=w:=by omega
     lia
    .omega
private lemma uCUT(h:Site i b v k r e w)(n:0<=a)(j:g%16=0)(x:(k-r+w)%2=0)(m:4∣d)(c:_TDP g k r w d)(f:4<=g)(y:v=1->e=1)(q:g<=r)(l:2*g<=w+r\/2*g-i<=r)(o:5*g<=4*r\/2*g<=w+r)(z:w<=r+i\/w=2*g+a-r)(wc:w<=2*r+i)(db:-128<=d)(p:1024∣g)(s:128∣d)(t:128∣k-r+w) :
  0<=16*k+16*r-17*e-3*w-16*g+40*i-64*v+16*d:=by
 rcases h with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩;have h0:=ii;have h2:=bn;have h4:=_t4 iv;have h6:=_t6 eu;have h8:=_t8 k0;have h9:=_t9 so;have h16:=_t16 c f;have h18:0<=g-1024:=by omega
 have h20:0<=r-g:=by omega
 have h21:0<=w+r-2*g\/0<=r+i-2*g:=by lia
 by_contra! bad65
 have bad:0 <=-1-((16)*k+(16)*r+(-17)*e+(-3)*w+(-16)*g+(40)*i+(-64)*v+(16)*d):=by clear*-bad65;omega
 obtain h21|h21:=h21
 .linarith only[bad,h0,h16,h18,h2,h20,h21,h4,h6,h9]
 .linarith only[bad,h0,h16,h18,h2,h21,h4,h6,h8,h9]
private lemma uCUU(n:Site i b v k r e w)(q:0<=a)(o:g%16=0)(y:(k-r+w)%2=0)(p:4∣d)(s:_TDP g k r w d)(t:4<=g)(l:v=1->e=1)(f:k=r-w)(m:v=1->2<=r)(h:g-d<=r+i)(db:-128<=d)(c:1024∣g)(j:128∣d)(x:128∣k-r+w) :
  0<=16*k+16*r-17*e-3*w-16*g+40*i-64*v+16*d:=by
 rcases n with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩;have h0:=ii;have h2:=bn;have h4:=_t4 iv;have h6:=_t6 eu;have h9:=_t9 so;have h20:0<=k-r+w/\0 <=-(k-r+w):=by clear*-ii bn vn iv en eu er rn k0 so h f m c j l;omega
 have h21:0 <=-v\/0<=r-2:=by clear*-ii bn vn iv en eu er rn k0 so h f m c j l;omega
 have h23:0<=d+r+2*i-g-e:=by clear*-ii bn vn iv en eu er rn k0 so h f m c j l;omega
 have h24:0<=r-3*v:=by clear*-ii bn vn iv en eu er rn k0 so h f m c j l;omega
 have h25:0<=k+i-3*v:=by clear*-ii bn vn iv en eu er rn k0 so h f m c j l;omega
 have h30:0<=r-1\/0 <=-e:=by clear*-ii bn vn iv en eu er rn k0 so h f m c j l;omega
 have h34:0<=d-g\/0<=r-15:=by clear*-ii bn vn iv en eu er rn k0 so h f m c j l;omega
 have h36:0<=3*k+3*i-r-4*v-b:=by clear*-ii bn vn iv en eu er rn k0 so h f m c j l;omega
 by_contra! bad65
 have bad:0 <=-1-((16)*k+(16)*r+(-17)*e+(-3)*w+(-16)*g+(40)*i+(-64)*v+(16)*d):=by clear*-bad65;omega
 exact _go 13 (_B 4 (_B 2 (_B 1 (_L r) (_L d)) (_B 3 (_L g) (_L k))) (_B 6 (_B 5 (_L i) (_L v)) (_B 7 (_L e) (_B 8 (_L w) (_L b))))) (_B 7 (_B 3 (_B 1 (_L _cq8ea_30) (_B 2 (_L (_p _v4)) (_L (_p _v8)))) (_B 5 (_B 4 (_L (_p (_a (_s _v3 _v0) _v7))) (_L (_p (_g (_a (_s _v3 _v0) _v7))))) (_B 6 (_L (_al (_p (_g _v5)) (_p (_s _v0 (_n 2))))) (_L _cq8ea_14)))) (_B 11 (_B 9 (_B 8 (_L (_p (_s _v0 (_m 3 _v5)))) (_L _cq8ea_24)) (_B 10 (_L (_al (_p (_s _v0 (_n 1))) (_p (_g _v6)))) (_L (_al (_p (_s _v1 _v2)) (_p (_s _v0 (_n 15))))))) (_B 13 (_B 12 (_L _cq8ea_31) (_L _cq8ea_0)) (_B 14 (_L _cq8ea_2) (_L _cq8ea_1))))) (_J 10 (_J 5 (_J 9 (_V 9 0x120e270d140b210a35093f06e80526020600) (_V 9 0x10e160a1a0949080b072a060b0401020400)) (_V 8 0x330d300a39080707200509043f010300)) (_V 9 0x90e030d740c0a0b0a0a3006130253010300)) 15 (_8 bad (_2 h0 h2) (_2 h20.1 h20.2) (_2 h21 h23) (_2 h24 h25) (_2 h30 h34) (_2 h36 h4) (_2 h6 h9)) (by decide +kernel)
private lemma uCUV(s:Site i b v k r e w)(f:0<=a)(t:g%16=0)(z:(k-r+w)%2=0)(l:4∣d)(o:_TDP g k r w d)(q:4<=g)(ve:v=1->e=1)(c:w=2*g+a-r)(wv:w<=2*r+i-4*v)(va:v=1->a=1)(wp:5*w<=4*g+4*r-2*e+5*i+2)(m:24*d < -g->(8*d=-g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w))) \/
   (16*d=-g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w))) \/
   (d=-2/\g<=40/\(k-r+w)%4=2))(db:-128<=d)(x:1024∣g)(n:128∣d)(y:128∣k-r+w) :
  0<=16*k+16*r-17*e-3*w-16*g+40*i-64*v+16*d:=by
 rcases s with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩;have h0:=ii;have h2:=bn;have h4:=_t4 iv;have h6:=_t6 eu;have h9:=_t9 so;have h10:=f;have h11:=_t11 er;have h16:=_t16 o q;have h17:0<=d+128:=by omega
 have h18:0<=g-1024:=by omega
 have h20:0<=w-2*g-a+r/\0 <=-(w-2*g-a+r):=by omega
 have h21:0<=2*r+i-4*v-w:=by omega
 have h22:0<=4*g+4*r-2*e+5*i+2-5*w:=by omega
 have h23:0 <=-v\/0<=a-1/\0<=1-a:=by lia
 have h25:0<=g+24*d\/0<=8*d+g/\0 <=-8*d-g/\0<=g-3*(g/3)-1\/0<=16*d+g/\0 <=-16*d-g/\0<=g-3*(g/3)-1:=by clear*-m n;lia
 have h26:0<=g+24*d\/0<=8*d+g-1\/0 <=-8*d-g-1\/0<=9*g-8*(k-r+w)\/0<=8*(k-r+w)-11*g:=by clear*-m n;omega
 have h31:0<=3*r-2*g-a+2*i-3*v-1\/0<=3*(g/3)-g:=by
  by_cases cap:0<=3*r-2*g-a+2*i-3*v-1
  .exact Or.inl cap
  have h:i=0/\v=0/\w=2*r:=by clear*-cap c wv ii vn;lia
  have j:a+e<=1:=by clear*-wp c h;omega
  have l:3*(r-e)=2*g+a-3*e:=by clear*-c h;omega
  have p:a=e:=by clear*-er l j f en;omega
  have ze:a=0/\e=0:=by clear*-p j f en;omega
  right
  clear*-ze c h;omega
 by_contra! bad65
 have bad:0 <=-1-((16)*k+(16)*r+(-17)*e+(-3)*w+(-16)*g+(40)*i+(-64)*v+(16)*d):=by clear*-bad65;omega
 exact _go 18 (_B 6 (_B 3 (_B 1 (_L r) (_B 2 (_L d) (_L g))) (_B 4 (_L k) (_B 5 (_L i) (_L v)))) (_B 9 (_B 7 (_L e) (_B 8 (_L w) (_L b))) (_B 10 (_L ((r-e)/2)) (_B 11 (_L a) (_L (g/3)))))) (_B 12 (_B 6 (_B 3 (_B 1 (_L _cq8ea_30) (_B 2 (_L (_p _v4)) (_L (_p _v10)))) (_B 4 (_L _cq8ea_3) (_B 5 (_L _cq8ea_4) (_L _cq8ea_6)))) (_B 9 (_B 7 (_L (_p (_a _v1 (_n 128)))) (_B 8 (_L (_p (_s _v2 (_n 1024)))) (_L (_p _v8)))) (_B 10 (_L _cq8ea_7) (_B 11 (_L _cq8ea_8) (_L _cq8ea_9))))) (_B 18 (_B 15 (_B 13 (_L _cq8ea_10) (_B 14 (_L _cq8ea_15) (_L _cq8ea_11))) (_B 16 (_L _cq8ea_12) (_B 17 (_L _cq8ea_13) (_L _cq8ea_0)))) (_B 21 (_B 19 (_L _cq8ea_2) (_B 20 (_L _cq8ea_1) (_L _0))) (_B 23 (_B 22 (_L _0) (_L _0)) (_B 24 (_L _0) (_L _0)))))) (_J 14 (_V 11 0x181333123411020e0b0b1a09180802071a0259010300) (_J 14 (_J 16 (_J 15 (_V 3 0x10f03140207) (_J 15 (_Z 20 15) (_J 15 (_Z 5 15) (_J 15 (_V 11 0x3304c055029201d00a442c3fa0273020141ca017a0080a302811400) (_J 13 (_C 3 725 (_V 10 0x181634123c100b0f4c0d080c3c0a110708050400) (_V 10 0x181644123410050f0914640d340a880638010400)) (_C 6 0 (_V 9 0x11170410020f02160d0b060a020513010100) (_C 9 341 (_V 11 0x72188e1260100a0f090d080b570a26070a0539040500) (_V 11 0x19860885d0044083c80504c584c280440286330368010100)))))))) (_Z 21 16)) (_V 11 0x181333123411030e0b0b1a09180801071a0259010300))) 20 (_6 bad (_2 h0 h10) h11.1 (_2 h11.2 h16) h17 (_2 h18 h2) h20.1 (_2 h20.2 h21) h22 (_2 h23 h25) h26 (_2 h31 h4) h6 (_2 h9 _r0) (_2 _r0 _r0) (_2 _r0 _r0)) (by decide +kernel)
lemma uCG8(y:g=0->(i=1\/v=1)->e=0)(x:g=0->r=1->w=1->k<=1)(ft:Frame j l i b v k r e w g a z u n D)(hj:4<=j)(hl:1<=l)(t:l+3<=j)(h:2<=l)(ab:l=7) :
  0<=16*k+16*r-32*e-3*w-16*g+40*i-64*v+16*((2:ℤ)^l*D)+15*(if 0<g then e else 0):=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft;have c:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ hj) gd;have ac:g%8=0:=by omega
 have c:=Int.dvd_iff_emod_eq_zero.mp c;have z4:4∣z:=dvd_trans (show (2:ℤ)^2∣2^j from pow_dvd_pow _ (by omega)) zd
 have de:=upM j l g (2^l) u D z (k-r+w) (.inl t) rfl gd zd (by linarith only[ord]) lo
 have f:=de.2 h;have d:4∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^2∣2^l from pow_dvd_pow _ h) _
 have q:(k-r+w)%2=0:=by
  have he:(2:ℤ)∣2^l:=by simpa using pow_dvd_pow (2:ℤ) hl
  have hm: (2:ℤ)∣2^l*u:=dvd_mul_of_dvd_left he _;omega
 have m:1024∣g:=dvd_trans (show (2:ℤ)^10∣2^j from pow_dvd_pow _ (by omega)) gd
 have zp:1024∣z:=dvd_trans (show (2:ℤ)^10∣2^j from pow_dvd_pow _ (by omega)) zd
 have o:128∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^7∣2^l from pow_dvd_pow _ (by omega)) _
 have p:128∣k-r+w:=by
  have hu:128∣(2:ℤ)^l*u:=dvd_mul_of_dvd_left (show (2:ℤ)^7∣2^l from pow_dvd_pow _ (by omega)) _
  rw[ord] at hu;omega
 have db:-128<=(2:ℤ)^l*D:=by rw[ab];norm_num;omega
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 .rw[if_neg (by omega : ¬0<g),mul_zero,add_zero]
  exact uCUS st an c q d f g0 wi zero z3 zl (y g0) (x g0) db m o p
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 .have pay:=uCUT st an c q d f ge ve gr far fd wf wc db m o p
  rw[if_pos (by omega:0<g)]
  linarith only[pay]
 .have pay:=uCUU st an c q d f ge ve kn vr lg db m o p
  rw[if_pos (by omega:0<g)]
  linarith only[pay]
 have bl:24*((2:ℤ)^l*D) < -g->(8*((2:ℤ)^l*D)=-g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w))) \/
   (16*((2:ℤ)^l*D)=-g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w))) \/
   (((2:ℤ)^l*D)=-2/\g<=40/\(k-r+w)%4=2):=by
  intro aa;have s:=upK j l g (2^l) u D (by omega) (.inl t) rfl gd (by omega) lo aa
  rw[zz,zero_add] at ord;rw[ord] at s;rcases s with h|h|⟨h1,hg,h2⟩
  .exact Or.inl h
  .exact Or.inr (Or.inl h)
  .exact Or.inr (Or.inr ⟨h1,by omega,h2⟩)
 have pay:=uCUV st an c q d f ge ve wm wv va wp bl db m o p;rw[if_pos (by omega:0<g)]
 linarith only[pay]
end ProximityPrize.SubmissionBinaryLower.T60
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 1800000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D d:ℤ}{j l:ℕ}
private lemma uCUu(s:Site i b v k r e w)(an:0<=a)(x:g%16=0)(j:(k-r+w)%2=0)(aa:4∣d)(dp:_TDP g k r w d)(p:g=0)(wi:w<=r+i)(m:w<0 -> -w<=k)(t:v=1->2<=r/\w<=0/\(w<0->1-w<=k))(zl:-(k-r+w)<=d\/k-r+w<=d)(f:(i=1\/v=1)->e=0)(l:r=1->w=1->k<=1)(db:-128<=d)(gp:1024∣g)(pd:128∣d)(pt:128∣k-r+w) :
  0<=13*k+13*r-26*e-2*w-13*g+15*i-31*v+13*d:=by
 rcases s with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have o: i=0->r=1->w<=0:=by
  intro q r0;clear*-q r0 wi l j so bn vn;omega
 clear*-ii bi bn vn iv en eu er rn k0 so j p wi m t zl f o;have c:i=0/\v=0\/e=0:=by omega
 clear f;subst g;rcases zl with y|y
 .rcases c with ⟨ii0,vv0⟩|e0
  .by_cases h:r=1 <;> lia
  .omega
 .by_cases h:w<0
  .rcases c with ⟨ii0,vv0⟩|e0 <;> lia
  .rcases c with ⟨ii0,vv0⟩|e0
   .have he:e<=k:=by by_cases z:k=0 <;> omega
    omega
   .by_cases n:k<0
    .have pw:1<=w:=by omega
     lia
    .omega
private lemma uCUv(h:Site i b v k r e w)(n:0<=a)(j:g%16=0)(x:(k-r+w)%2=0)(m:4∣d)(c:_TDP g k r w d)(f:4<=g)(y:v=1->e=1)(q:g<=r)(l:2*g<=w+r\/2*g-i<=r)(o:5*g<=4*r\/2*g<=w+r)(z:w<=r+i\/w=2*g+a-r)(wc:w<=2*r+i)(db:-128<=d)(p:1024∣g)(s:128∣d)(t:128∣k-r+w) :
  0<=13*k+13*r+11*e-2*w-13*g+15*i-31*v+13*d:=by
 rcases h with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩;have h0:=ii;have h2:=bn;have h4:=_t4 iv;have h5:=en;have h8:=_t8 k0;have h9:=_t9 so;have h16:=_t16 c f;have h18:0<=g-1024:=by omega
 have h20:0<=r-g:=by omega
 have h21:0<=w+r-2*g\/0<=r+i-2*g:=by omega
 by_contra! bad65
 have bad:0 <=-1-((13)*k+(13)*r+(11)*e+(-2)*w+(-13)*g+(15)*i+(-31)*v+(13)*d):=by clear*-bad65;omega
 obtain h21|h21:=h21
 .linarith only[bad,h0,h16,h18,h2,h20,h21,h4,h5,h9]
 .linarith only[bad,h0,h16,h18,h2,h21,h4,h5,h8,h9]
private lemma uCUw(n:Site i b v k r e w)(q:0<=a)(o:g%16=0)(y:(k-r+w)%2=0)(p:4∣d)(s:_TDP g k r w d)(t:4<=g)(l:v=1->e=1)(f:k=r-w)(m:v=1->2<=r)(h:g-d<=r+i)(db:-128<=d)(c:1024∣g)(j:128∣d)(x:128∣k-r+w) :
  0<=13*k+13*r+11*e-2*w-13*g+15*i-31*v+13*d:=by
 rcases n with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩;have h2:=bn;have h3:=vn;have h4:=_t4 iv;have h5:=en;have h7:0<=r:=by clear*-rn;omega
 have h8:=_t8 k0;have h9:=_t9 so;have h22:0<=r+i-g+d:=by clear*-ii bn vn iv en eu er rn k0 so h f m c j l;omega
 have h24:0<=r-3*v:=by clear*-ii bn vn iv en eu er rn k0 so h f m c j l;omega
 have h34:0<=d-g\/0<=r-15:=by clear*-ii bn vn iv en eu er rn k0 so h f m c j l;omega
 have h36:0<=3*k+3*i-r-4*v-b:=by clear*-ii bn vn iv en eu er rn k0 so h f m c j l;omega
 by_contra! bad65
 have bad:0 <=-1-((13)*k+(13)*r+(11)*e+(-2)*w+(-13)*g+(15)*i+(-31)*v+(13)*d):=by clear*-bad65;omega
 obtain h34|h34:=h34
 .linarith only[bad,h2,h24,h34,h5,h7,h8,h9]
 .linarith only[bad,h2,h22,h3,h34,h36,h4,h5,h9]
private lemma uCUx(j:Site i b v k r e w)(c:0<=a)(l:g%16=0)(s:(k-r+w)%2=0)(m:4∣d)(f:_TDP g k r w d)(h:4<=g)(x:v=1->e=1)(y:w=2*g+a-r)(wv:w<=2*r+i-4*v)(t:v=1->a=1)(wp:5*w<=4*g+4*r-2*e+5*i+2)(n:24*d < -g->(8*d=-g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w))) \/
   (16*d=-g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w))) \/
   (d=-2/\g<=40/\(k-r+w)%4=2))(db:-128<=d)(o:1024∣g)(p:128∣d)(q:128∣k-r+w) :
  0<=13*k+13*r+11*e-2*w-13*g+15*i-31*v+13*d:=by
 rcases j with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩;have h2:=bn;have h3:=vn;have h4:=_t4 iv;have h5:=en;have h9:=_t9 so;have h10:=c;have h16:=_t16 f h;have h18:0<=g-1024:=by omega
 have h20:0<=w-2*g-a+r/\0 <=-(w-2*g-a+r):=by omega
 have h21:0<=2*r+i-4*v-w:=by omega
 by_contra! bad65
 have bad:0 <=-1-((13)*k+(13)*r+(11)*e+(-2)*w+(-13)*g+(15)*i+(-31)*v+(13)*d):=by clear*-bad65;omega
 linarith only[bad,h10,h16,h18,h2,h20,h21,h3,h4,h5,h9]
lemma uCG9(y:g=0->(i=1\/v=1)->e=0)(x:g=0->r=1->w=1->k<=1)(ft:Frame j l i b v k r e w g a z u n D)(hj:4<=j)(hl:1<=l)(t:l+3<=j)(h:2<=l)(ab:l=7) :
  0<=13*k+13*r-26*e-2*w-13*g+15*i-31*v+13*((2:ℤ)^l*D)+37*(if 0<g then e else 0):=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft;have c:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ hj) gd;have ac:g%8=0:=by omega
 have c:=Int.dvd_iff_emod_eq_zero.mp c;have z4:4∣z:=dvd_trans (show (2:ℤ)^2∣2^j from pow_dvd_pow _ (by omega)) zd
 have de:=upM j l g (2^l) u D z (k-r+w) (.inl t) rfl gd zd (by linarith only[ord]) lo
 have f:=de.2 h;have d:4∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^2∣2^l from pow_dvd_pow _ h) _
 have q:(k-r+w)%2=0:=by
  have he:(2:ℤ)∣2^l:=by simpa using pow_dvd_pow (2:ℤ) hl
  have hm: (2:ℤ)∣2^l*u:=dvd_mul_of_dvd_left he _;omega
 have m:1024∣g:=dvd_trans (show (2:ℤ)^10∣2^j from pow_dvd_pow _ (by omega)) gd
 have zp:1024∣z:=dvd_trans (show (2:ℤ)^10∣2^j from pow_dvd_pow _ (by omega)) zd
 have o:128∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^7∣2^l from pow_dvd_pow _ (by omega)) _
 have p:128∣k-r+w:=by
  have hu:128∣(2:ℤ)^l*u:=dvd_mul_of_dvd_left (show (2:ℤ)^7∣2^l from pow_dvd_pow _ (by omega)) _
  rw[ord] at hu;omega
 have db:-128<=(2:ℤ)^l*D:=by rw[ab];norm_num;omega
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 .rw[if_neg (by omega : ¬0<g),mul_zero,add_zero]
  exact uCUu st an c q d f g0 wi zero z3 zl (y g0) (x g0) db m o p
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 .have pay:=uCUv st an c q d f ge ve gr far fd wf wc db m o p
  rw[if_pos (by omega:0<g)]
  linarith only[pay]
 .have pay:=uCUw st an c q d f ge ve kn vr lg db m o p
  rw[if_pos (by omega:0<g)]
  linarith only[pay]
 have bl:24*((2:ℤ)^l*D) < -g->(8*((2:ℤ)^l*D)=-g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w))) \/
   (16*((2:ℤ)^l*D)=-g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w))) \/
   (((2:ℤ)^l*D)=-2/\g<=40/\(k-r+w)%4=2):=by
  intro aa;have s:=upK j l g (2^l) u D (by omega) (.inl t) rfl gd (by omega) lo aa
  rw[zz,zero_add] at ord;rw[ord] at s;rcases s with h|h|⟨h1,hg,h2⟩
  .exact Or.inl h
  .exact Or.inr (Or.inl h)
  .exact Or.inr (Or.inr ⟨h1,by omega,h2⟩)
 have pay:=uCUx st an c q d f ge ve wm wv va wp bl db m o p;rw[if_pos (by omega:0<g)]
 linarith only[pay]
end ProximityPrize.SubmissionBinaryLower.T60
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 1800000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D d:ℤ}{j l:ℕ}
private lemma uCVI(s:Site i b v k r e w)(an:0<=a)(x:g%16=0)(j:(k-r+w)%2=0)(aa:4∣d)(dp:_TDP g k r w d)(p:g=0)(wi:w<=r+i)(m:w<0 -> -w<=k)(t:v=1->2<=r/\w<=0/\(w<0->1-w<=k))(zl:-(k-r+w)<=d\/k-r+w<=d)(f:(i=1\/v=1)->e=0)(l:r=1->w=1->k<=1)(db:-128<=d)(gp:1024∣g)(pd:128∣d)(pt:128∣k-r+w) :
  0<=7000*k+7000*r-14000*e-1322*w-7000*g+12008*i-17061*v+7000*d:=by
 rcases s with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have o: i=0->r=1->w<=0:=by
  intro q r0;clear*-q r0 wi l j so bn vn;omega
 clear*-ii bi bn vn iv en eu er rn k0 so j p wi m t zl f o;have c:i=0/\v=0\/e=0:=by omega
 clear f;subst g;rcases zl with y|y
 .rcases c with ⟨ii0,vv0⟩|e0
  .by_cases h:r=1 <;> lia
  .omega
 .by_cases h:w<0
  .rcases c with ⟨ii0,vv0⟩|e0 <;> lia
  .rcases c with ⟨ii0,vv0⟩|e0
   .have he:e<=k:=by by_cases z:k=0 <;> omega
    omega
   .by_cases n:k<0
    .have pw:1<=w:=by omega
     lia
    .omega
private lemma uCVJ(h:Site i b v k r e w)(n:0<=a)(j:g%16=0)(x:(k-r+w)%2=0)(m:4∣d)(c:_TDP g k r w d)(f:4<=g)(y:v=1->e=1)(q:g<=r)(l:2*g<=w+r\/2*g-i<=r)(o:5*g<=4*r\/2*g<=w+r)(z:w<=r+i\/w=2*g+a-r)(wc:w<=2*r+i)(db:-128<=d)(p:1024∣g)(s:128∣d)(t:128∣k-r+w) :
  0<=7000*k+7000*r+5678*e-1322*w-7000*g+12008*i-17061*v+7000*d:=by
 rcases h with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩;have h0:=ii;have h2:=bn;have h4:=_t4 iv;have h5:=en;have h8:=_t8 k0;have h9:=_t9 so;have h16:=_t16 c f;have h18:0<=g-1024:=by omega
 have h20:0<=r-g:=by omega
 have h21:0<=w+r-2*g\/0<=r+i-2*g:=by omega
 by_contra! bad65
 have bad:0 <=-1-((7000)*k+(7000)*r+(5678)*e+(-1322)*w+(-7000)*g+(12008)*i+(-17061)*v+(7000)*d):=by clear*-bad65;omega
 obtain h21|h21:=h21
 .linarith only[bad,h0,h16,h18,h2,h20,h21,h4,h5,h9]
 .linarith only[bad,h0,h16,h18,h2,h21,h4,h5,h8,h9]
private lemma uCVK(n:Site i b v k r e w)(q:0<=a)(o:g%16=0)(y:(k-r+w)%2=0)(p:4∣d)(s:_TDP g k r w d)(t:4<=g)(l:v=1->e=1)(f:k=r-w)(m:v=1->2<=r)(h:g-d<=r+i)(db:-128<=d)(c:1024∣g)(j:128∣d)(x:128∣k-r+w) :
  0<=7000*k+7000*r+5678*e-1322*w-7000*g+12008*i-17061*v+7000*d:=by
 rcases n with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩;have h0:=ii;have h2:=bn;have h4:=_t4 iv;have h5:=en;have h7:0<=r:=by clear*-rn;omega
 have h9:=_t9 so;have h22:0<=r+i-g+d:=by clear*-ii bn vn iv en eu er rn k0 so h f m c j l;omega
 have h24:0<=r-3*v:=by clear*-ii bn vn iv en eu er rn k0 so h f m c j l;omega
 have h34:0<=d-g\/0<=r-15:=by clear*-ii bn vn iv en eu er rn k0 so h f m c j l;omega
 have h36:0<=3*k+3*i-r-4*v-b:=by clear*-ii bn vn iv en eu er rn k0 so h f m c j l;omega
 by_contra! bad65
 have bad:0 <=-1-((7000)*k+(7000)*r+(5678)*e+(-1322)*w+(-7000)*g+(12008)*i+(-17061)*v+(7000)*d):=by clear*-bad65;omega
 obtain h34|h34:=h34
 .linarith only[bad,h2,h22,h24,h34,h36,h5,h7,h9]
 .linarith only[bad,h0,h2,h22,h34,h36,h4,h5,h9]
private lemma uCVL(s:Site i b v k r e w)(c:0<=a)(t:g%16=0)(z:(k-r+w)%2=0)(l:4∣d)(o:_TDP g k r w d)(q:4<=g)(ve:v=1->e=1)(f:w=2*g+a-r)(wv:w<=2*r+i-4*v)(va:v=1->a=1)(wp:5*w<=4*g+4*r-2*e+5*i+2)(m:24*d < -g->(8*d=-g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w))) \/
   (16*d=-g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w))) \/
   (d=-2/\g<=40/\(k-r+w)%4=2))(db:-128<=d)(x:1024∣g)(n:128∣d)(y:128∣k-r+w) :
  0<=7000*k+7000*r+5678*e-1322*w-7000*g+12008*i-17061*v+7000*d:=by
 rcases s with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩;have h0:=ii;have h2:=bn;have h3:=vn;have h4:=_t4 iv;have h5:=en;have h6:=_t6 eu;have h9:=_t9 so;have h10:=c;have h11:=_t11 er;have h12:0<=a-2*(a/2)/\0<=1+2*(a/2)-a:=by clear*-c;omega
 have h16:=_t16 o q;have h17:0<=d+128:=by omega
 have h18:0<=g-1024:=by omega
 have h19:0 <=-v\/0<=e-1:=by lia
 have h20:0<=w-2*g-a+r/\0 <=-(w-2*g-a+r):=by omega
 have h21:0<=2*r+i-4*v-w:=by omega
 have h22:0<=4*g+4*r-2*e+5*i+2-5*w:=by omega
 have h23:0 <=-v\/0<=a-1/\0<=1-a:=by lia
 have h25:0<=g+24*d\/0<=8*d+g/\0 <=-8*d-g/\0<=g-3*(g/3)-1\/0<=16*d+g/\0 <=-16*d-g/\0<=g-3*(g/3)-1:=by clear*-m n;lia
 have h26:0<=g+24*d\/0<=8*d+g-1\/0 <=-8*d-g-1\/0<=9*g-8*(k-r+w)\/0<=8*(k-r+w)-11*g:=by clear*-m n;omega
 have h31:0<=3*r-2*g-a+2*i-3*v-1\/0<=3*(g/3)-g:=by
  by_cases cap:0<=3*r-2*g-a+2*i-3*v-1
  .exact Or.inl cap
  have h:i=0/\v=0/\w=2*r:=by clear*-cap f wv ii vn;omega
  have j:a+e<=1:=by clear*-wp f h;omega
  have l:3*(r-e)=2*g+a-3*e:=by clear*-f h;omega
  have p:a=e:=by clear*-er l j c en;omega
  have ze:a=0/\e=0:=by clear*-p j c en;omega
  right
  clear*-ze f h;omega
 by_contra! bad65
 have bad:0 <=-1-((7000)*k+(7000)*r+(5678)*e+(-1322)*w+(-7000)*g+(12008)*i+(-17061)*v+(7000)*d):=by clear*-bad65;omega
 exact _go 29 (_B 7 (_B 3 (_B 1 (_L r) (_B 2 (_L d) (_L g))) (_B 5 (_B 4 (_L k) (_L i)) (_B 6 (_L v) (_L e)))) (_B 10 (_B 8 (_L w) (_B 9 (_L b) (_L ((r-e)/2)))) (_B 12 (_B 11 (_L a) (_L (g/3))) (_B 13 (_L (0:ℤ)) (_L (a/2)))))) (_B 17 (_B 8 (_B 4 (_B 2 (_B 1 (_L (_p (_s (_n (-1)) (_a (_a (_a (_a (_a (_a (_a (_m 7000 _v3) (_m 7000 _v0)) (_m 5678 _v6)) (_m (-1322) _v7)) (_m (-7000) _v2)) (_m 12008 _v4)) (_m (-17061) _v5)) (_m 7000 _v1))))) (_L (_p _v4))) (_B 3 (_L (_p _v10)) (_L _cq8ea_3))) (_B 6 (_B 5 (_L _cq8ea_4) (_L (_p (_s _v10 (_m 2 _v13))))) (_B 7 (_L (_p (_s (_a (_n 1) (_m 2 _v13)) _v10))) (_L _cq8ea_6)))) (_B 12 (_B 10 (_B 9 (_L (_p (_a _v1 (_n 128)))) (_L (_p (_s _v2 (_n 1024))))) (_B 11 (_L _cq8ea_25) (_L (_p _v8)))) (_B 14 (_B 13 (_L _cq8ea_7) (_L _cq8ea_8)) (_B 15 (_L _cq8ea_9) (_B 16 (_L _cq8ea_10) (_L _cq8ea_15)))))) (_B 25 (_B 21 (_B 19 (_B 18 (_L _cq8ea_11) (_L _cq8ea_12)) (_B 20 (_L (_p _v5)) (_L _cq8ea_13))) (_B 23 (_B 22 (_L _cq8ea_0) (_L (_p _v6))) (_B 24 (_L _cq8ea_2) (_L _cq8ea_1)))) (_B 29 (_B 27 (_B 26 (_L _0) (_L _0)) (_B 28 (_L _0) (_L _0))) (_B 31 (_B 30 (_L _0) (_L _0)) (_B 32 (_L _0) (_B 33 (_L _0) (_L _0))))))) (_J 17 (_V 11 0x19a280e600baaa83965cea0a5488b829128a30a3d09cc28e020cde0e300668a038b20b20a240833783821e00) (_J 17 (_J 20 (_C 0 682 (_V 6 0x31b02150114051302090102) (_C 10 2 (_J 18 (_V 3 0x11203190209) (_J 18 (_Z 25 18) (_J 18 (_Z 7 18) (_J 18 (_V 11 0xae640a637730296361c0a5554e8293096b0a4b186028cae640a2c0f3c289222e0a1f18602820a00) (_C 13 0 (_C 7 1365 (_C 9 341 (_V 11 0x2c5c0a7c243829e1df60a6c5dd029403b70a4c0dac29217740a341b58289036b0a1c58b82840100) (_J 10 (_V 10 0x1b58029f20820a793378296036b0a490a9428a06d60a240dac28736b00a0cbba02810100) (_V 12 0x6d6829f06e00a781b5829d16370a500dac29219a20a348f6c28a036b0a1c0dac2860dad0a0c09e82810100))) (_C 4 0 (_V 9 0x21f031e041d011403130419030d20080206) (_C 9 341 (_V 12 0x1c63429f41040a75b58029b2c5c0a810a94295036b0a48db0c29920820a340745c038820820a1858b82840100) (_V 12 0x1c63429f41040a76b9902a06d600a590a94295036b0a48db0c29920820a340745c038820820a195cc82830100)))) (_C 9 341 (_V 12 0x124fd839e032a6e0e77dfec297014d390e54445c292718d0a3c0654dc38c0186680e24445c2870195370e140927ec3840500) (_J 10 (_V 11 0xae640a78820829c6d600a580dac29236c30a64820828d42a50a280745c038857320a0cbba02810100) (_V 11 0x291a0a78292c29c16370a500dac2920a550a64820828d2abb0a29b800288148d0a0c09e82810100)))))))) (_C 13 1 (_J 18 (_V 3 0x11203190209) (_J 18 (_Z 25 18) (_J 18 (_Z 7 18) (_J 18 (_V 11 0xc6180a72b990298ddcc0a58d870295553a0a4c25ac292c6180a32b99028b03cf0a2488b82870a00) (_C 9 342 (_J 16 (_C 6 0 (_C 0 683 (_V 8 0x51c0920021605150513010f050c0609) (_C 4 0 (_V 8 0x121e051c0521071f010f050c06090904) (_V 11 0x41040a74bba02a157320a8058b8296036b0a48db0c29942a50a40820828d01d1700e2082082860100))) (_V 10 0x23da029c0176020e7c37482951ec30a480927ec39057320a3e3da028c03900a2079442870900)) (_Z 31 28)) (_V 12 0x2b99029e41040a75b58029642a50a540dac29236c30a64820828d01d1700e20820828657320a0dc6342810100)))))) (_C 0 684 (_V 9 0x91e0a1d021605150513010f050c06090505) (_J 16 (_J 18 (_V 3 0x11203190209) (_J 18 (_Z 25 18) (_J 18 (_Z 7 18) (_J 18 (_V 11 0xc6180a72b990298ddcc0a58d870295553a0a4c25ac292c6180a32b99028b03cf0a2488b82870a00) (_V 9 0x8f680a7abfa829611170a493b0c299014d390e40820828f02fed00e211ff82810500))))) (_Z 31 28)))))) (_Z 26 20)) (_V 11 0x19a280e600baaa83965cea0a54cd1429128a30a3d09cc28e020cde0e300668a038b0f9b0a240833783821e00))) 25 (_6 (_2 bad h0) (_2 h10 h11.1) (_2 h11.2 h12.1) (_2 h12.2 h16) (_2 h17 h18) (_2 h19 h2) (_2 h20.1 h20.2) (_q h21 h22 h23) (_2 h25 h26) (_2 h3 h31) (_2 h4 h5) (_2 h6 h9) (_2 _r0 _r0) (_2 _r0 _r0) (_2 _r0 _r0) (_q _r0 _r0 _r0)) (by decide +kernel)
lemma uCHA(y:g=0->(i=1\/v=1)->e=0)(x:g=0->r=1->w=1->k<=1)(ft:Frame j l i b v k r e w g a z u n D)(hj:4<=j)(hl:1<=l)(t:l+3<=j)(h:2<=l)(ab:l=7) :
  0<=7000*k+7000*r-14000*e-1322*w-7000*g+12008*i-17061*v+7000*((2:ℤ)^l*D)+19678*(if 0<g then e else 0):=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft;have c:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ hj) gd;have ac:g%8=0:=by omega
 have c:=Int.dvd_iff_emod_eq_zero.mp c;have z4:4∣z:=dvd_trans (show (2:ℤ)^2∣2^j from pow_dvd_pow _ (by omega)) zd
 have de:=upM j l g (2^l) u D z (k-r+w) (.inl t) rfl gd zd (by linarith only[ord]) lo
 have f:=de.2 h;have d:4∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^2∣2^l from pow_dvd_pow _ h) _
 have q:(k-r+w)%2=0:=by
  have he:(2:ℤ)∣2^l:=by simpa using pow_dvd_pow (2:ℤ) hl
  have hm: (2:ℤ)∣2^l*u:=dvd_mul_of_dvd_left he _;omega
 have m:1024∣g:=dvd_trans (show (2:ℤ)^10∣2^j from pow_dvd_pow _ (by omega)) gd
 have zp:1024∣z:=dvd_trans (show (2:ℤ)^10∣2^j from pow_dvd_pow _ (by omega)) zd
 have o:128∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^7∣2^l from pow_dvd_pow _ (by omega)) _
 have p:128∣k-r+w:=by
  have hu:128∣(2:ℤ)^l*u:=dvd_mul_of_dvd_left (show (2:ℤ)^7∣2^l from pow_dvd_pow _ (by omega)) _
  rw[ord] at hu;omega
 have db:-128<=(2:ℤ)^l*D:=by rw[ab];norm_num;omega
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 .rw[if_neg (by omega : ¬0<g),mul_zero,add_zero]
  exact uCVI st an c q d f g0 wi zero z3 zl (y g0) (x g0) db m o p
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 .have pay:=uCVJ st an c q d f ge ve gr far fd wf wc db m o p
  rw[if_pos (by omega:0<g)]
  linarith only[pay]
 .have pay:=uCVK st an c q d f ge ve kn vr lg db m o p
  rw[if_pos (by omega:0<g)]
  linarith only[pay]
 have bl:24*((2:ℤ)^l*D) < -g->(8*((2:ℤ)^l*D)=-g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w))) \/
   (16*((2:ℤ)^l*D)=-g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w))) \/
   (((2:ℤ)^l*D)=-2/\g<=40/\(k-r+w)%4=2):=by
  intro aa;have s:=upK j l g (2^l) u D (by omega) (.inl t) rfl gd (by omega) lo aa
  rw[zz,zero_add] at ord;rw[ord] at s;rcases s with h|h|⟨h1,hg,h2⟩
  .exact Or.inl h
  .exact Or.inr (Or.inl h)
  .exact Or.inr (Or.inr ⟨h1,by omega,h2⟩)
 have pay:=uCVL st an c q d f ge ve wm wv va wp bl db m o p;rw[if_pos (by omega:0<g)]
 linarith only[pay]
set_option maxHeartbeats 3200000
private lemma uD0N(m:Site i b v k r e w)(x:0<=a)(o:g%16=0)(te:(k-r+w)%2=0)(s:4∣d)(y:_TDP g k r w d)(f:g=0)(wi:w<=r+i)(q:w<0 -> -w<=k)(z3:v=1->2<=r/\w<=0/\(w<0->1-w<=k))(zl:-(k-r+w)<=d\/k-r+w<=d)(p:(i=1\/v=1)->e=0)(n:r=1->w=1->k<=1)(z:128∣g)(pd:16∣d)(pt:16∣k-r+w){cash:ℤ}(j:0<=cash)(h:8*k-4*w-34-31*i<=cash) :
  0<=13*k+20*r-33*e-20*g+50*i-36*v+20*d+2*cash:=by
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩:=m;have h1:2*v+e<=k+i:=by omega
 have h2:e+v<=k+w:=by by_cases hv:v=1 <;> by_cases hz:i=1 <;> lia
 by_cases lg:k-r+w<=0
 .have c:k-r+w<=d:=by lia
  linarith only[c,h1,h2,f,ii,vn,j]
 have big:16<=k-r+w:=by omega
 have c:-(k-r+w)<=d:=by lia
 have l:e<=r:=by omega
 have t:i+e+v<=1:=by lia
 linarith only[c,big,wi,t,ii,vn,eu,en,rn,l,h,f]
private lemma uD0O(f:Site i b v k r e w)(n:0<=a)(j:g%16=0)(z:(k-r+w)%2=0)(l:4∣d)(o:_TDP g k r w d)(q:4<=g)(ve:v=1->e=1)(t:g<=r)(c:2*g<=w+r\/2*g-i<=r)(p:5*g<=4*r\/2*g<=w+r)(wf:w<=r+i\/w=2*g+a-r)(wc:w<=2*r+i)(s:128∣g)(x:16∣d)(y:16∣k-r+w){cash:ℤ}(m:0<=cash)(h:8*k-4*w-34-31*i<=cash) :
  0<=13*k+20*r-33*e-20*g+50*i-36*v+20*d+2*cash:=by
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩:=f;rcases c with ff|ff <;> lia
private lemma uD0P(c:Site i b v k r e w)(m:0<=a)(h:g%16=0)(te:(k-r+w)%2=0)(j:4∣d)(n:_TDP g k r w d)(o:4<=g)(ve:v=1->e=1)(t:k=r-w)(vr:v=1->2<=r)(x:g-d<=r+i)(p:128∣g)(y:16∣d)(z:16∣k-r+w){cash:ℤ}(l:0<=cash)(f:8*k-4*w-34-31*i<=cash) :
  0<=13*k+20*r-33*e-20*g+50*i-36*v+20*d+2*cash:=by
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩:=c
 by_cases s:g<=d <;> by_cases q:r<=1 <;> by_cases he:e=0 <;> lia
private lemma uD0Q(o:Site i b v k r e w)(f:0<=a)(q:g%16=0)(p:(k-r+w)%2=0)(s:4∣d)(t:_TDP g k r w d)(x:4<=g)(ve:v=1->e=1)(j:w=2*g+a-r)(wv:w<=2*r+i-4*v)(va:v=1->a=1)(wp:5*w<=4*g+4*r-2*e+5*i+2)(m:24*d < -g->(8*d=-g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w))) \/
   (16*d=-g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w))) \/
   (d=-2/\g<=40/\(k-r+w)%4=2))(y:128∣g)(z:16∣d)(pt:16∣k-r+w){cash:ℤ}(c:0<=cash)(l:8*k-4*w-34-31*i<=cash) :
  0<=13*k+20*r-33*e-20*g+50*i-36*v+20*d+2*cash:=by
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩:=o;have h:128<=g:=by omega
 by_cases n:24*d < -g
 .rcases m n with hh|hh|hh
  .obtain ⟨d0,_,dl|dl⟩:=hh
   .linarith only[h,d0,dl,j,so,f,bn,iv,ii,vn,eu,c]
   .by_cases u:g=128
    .by_cases ti:i=1 <;> by_cases p:e=1 <;> lia
    linarith only[h,d0,dl,j,f,so,bn,iv,ii,vn,eu,en,c,l,wv,wp,show 256<=g by lia]
  .lia
  .omega
 lia
lemma uCG7(ab:g=0->(i=1\/v=1)->e=0)(aa:g=0->r=1->w=1->k<=1)(ft:Frame j l i b v k r e w g a z u n D)(hj:4<=j)(hl:1<=l)(y:l+3<=j)(h:2<=l)(ae:4<=l){cash:ℤ}(m:0<=cash)(d:8*k-4*w-34-31*i<=cash) :
  0<=13*k+20*r-33*e-20*g+50*i-36*v+20*((2:ℤ)^l*D)+2*cash:=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft;have c:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ hj) gd;have ad:g%8=0:=by omega
 have c:=Int.dvd_iff_emod_eq_zero.mp c;have z4:4∣z:=dvd_trans (show (2:ℤ)^2∣2^j from pow_dvd_pow _ (by omega)) zd
 have de:=upM j l g (2^l) u D z (k-r+w) (.inl y) rfl gd zd (by linarith only[ord]) lo
 have o:=de.2 h;have f:4∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^2∣2^l from pow_dvd_pow _ h) _
 have t:(k-r+w)%2=0:=by
  have he:(2:ℤ)∣2^l:=by simpa using pow_dvd_pow (2:ℤ) hl
  have hm: (2:ℤ)∣2^l*u:=dvd_mul_of_dvd_left he _;omega
 have p:128∣g:=dvd_trans (show (2:ℤ)^7∣2^j from pow_dvd_pow _ (by omega)) gd
 have zp:128∣z:=dvd_trans (show (2:ℤ)^7∣2^j from pow_dvd_pow _ (by omega)) zd
 have q:16∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^4∣2^l from pow_dvd_pow _ (by omega)) _
 have s:16∣k-r+w:=by
  have hu:16∣(2:ℤ)^l*u:=dvd_mul_of_dvd_left (show (2:ℤ)^4∣2^l from pow_dvd_pow _ (by omega)) _
  rw[ord] at hu;omega
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 .exact uD0N st an c t f o g0 wi zero z3 zl (ab g0) (aa g0) p q s m d
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 .exact uD0O st an c t f o ge ve gr far fd wf wc p q s m d
 .exact uD0P st an c t f o ge ve kn vr lg p q s m d
 have bl:24*((2:ℤ)^l*D) < -g->(8*((2:ℤ)^l*D)=-g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w))) \/
   (16*((2:ℤ)^l*D)=-g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w))) \/
   (((2:ℤ)^l*D)=-2/\g<=40/\(k-r+w)%4=2):=by
  intro ac;have x:=upK j l g (2^l) u D (by omega) (.inl y) rfl gd (by omega) lo ac
  rw[zz,zero_add] at ord;rw[ord] at x;rcases x with h|h|⟨h1,hg,h2⟩
  .exact Or.inl h
  .exact Or.inr (Or.inl h)
  .exact Or.inr (Or.inr ⟨h1,by omega,h2⟩)
 exact uD0Q st an c t f o ge ve wm wv va wp bl p q s m d
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTLongWide69
section ProofsTLongShort69
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 1800000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D d:ℤ}{j l:ℕ}
private lemma uCUO(f:Site i b v k r e w)(n:0<=a)(j:g%16=0)(s:(k-r+w)%2=0)(m:4∣d)(o:_TDP g k r w d)(p:g=0)(wi:w<=r+i)(l:w<0 -> -w<=k)(t:v=1->2<=r/\w<=0/\(w<0->1-w<=k))(zl:-(k-r+w)<=d\/k-r+w<=d)(c:(i=1\/v=1)->e=0)(db:-8<=d) :
  0<=24*k+23*r-14*e-5*w-23*g+50*i-64*v+23*d:=by
 rcases f with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩;have q:i≠1/\v≠1\/e=0:=by by_cases h:i=1\/v=1;exact Or.inr (c h);push Not at h;exact Or.inl h
 have h0:=ii;have h2:=bn;have h4:=_t4 iv;have h6:=_t6 eu;have h8:=_t8 k0;have h9:=_t9 so;have h17:0 <=-i\/0 <=-e:=by omega
 have h18:0 <=-v\/0 <=-e:=by omega
 have h19:0<=g/\0 <=-(g):=by omega
 have h20:0<=r+i-w:=by omega
 have h22:0 <=-v\/0<=r-2/\0 <=-w:=by lia
 have h24:0<=d+k-r+w\/0<=d-k+r-w:=by lia
 have h25:0<=w+2*k+3*i-e:=by lia
 have h26:0<=w+2*k+3*i-3*v:=by lia
 have h27:0<=r-e:=by omega
 have h28:0<=r-2*v:=by omega
 have h31:0<=k+w+i-v:=by lia
 by_contra! bad65
 have bad:0 <=-1-((24)*k+(23)*r+(-14)*e+(-5)*w+(-23)*g+(50)*i+(-64)*v+(23)*d):=by clear*-bad65;lia
 exact _go 14 (_B 4 (_B 2 (_B 1 (_L r) (_L d)) (_B 3 (_L g) (_L k))) (_B 6 (_B 5 (_L i) (_L v)) (_B 7 (_L e) (_B 8 (_L w) (_L b))))) (_B 10 (_B 5 (_B 2 (_B 1 (_L (_p (_s (_n (-1)) (_a (_a (_a (_a (_a (_a (_a (_m 24 _v3) (_m 23 _v0)) (_m (-14) _v6)) (_m (-5) _v7)) (_m (-23) _v2)) (_m 50 _v4)) (_m (-64) _v5)) (_m 23 _v1))))) (_L (_p _v4))) (_B 3 (_L _cq8ea_16) (_B 4 (_L _cq8ea_17) (_L (_p _v2))))) (_B 7 (_B 6 (_L (_p (_g _v2))) (_L (_p _v8))) (_B 8 (_L _cq8ea_18) (_B 9 (_L _cq8ea_19) (_L _cq8ea_20))))) (_B 15 (_B 12 (_B 11 (_L _cq8ea_21) (_L _cq8ea_22)) (_B 13 (_L (_p (_s _v0 _v6))) (_B 14 (_L _cq8ea_23) (_L _cq8ea_26)))) (_B 17 (_B 16 (_L _cq8ea_0) (_L _cq8ea_2)) (_B 18 (_L _cq8ea_5) (_B 19 (_L _cq8ea_1) (_L _0)))))) (_J 9 (_J 8 (_V 10 0x112090d1c0c2e096a08370701062e052a010200) (_V 10 0x1121c103e0d2e0937131e0801062e0561010200)) (_J 2 (_J 3 (_V 9 0xb121b0b380a5c090b065c05830352020400) (_V 9 0x2112d40b250a01140a24841804502858303f6020c00)) (_C 4 0 (_V 9 0xf6132112d40b250a01140a248418045028583020c00) (_V 8 0x31131d112e0f120e170917050e020100)))) 19 (_6 bad h0 h17 (_2 h18 h19.1) h19.2 h2 h20 (_2 h22 h24) h25 h26 h27 (_2 h28 h31) h4 h6 h8 (_2 h9 _r0)) (by decide +kernel)
private lemma uCUP(c:Site i b v k r e w)(l:0<=a)(f:g%16=0)(q:(k-r+w)%2=0)(j:4∣d)(m:_TDP g k r w d)(o:4<=g)(s:v=1->e=1)(p:g<=r)(h:2*g<=w+r\/2*g-i<=r)(n:5*g<=4*r\/2*g<=w+r)(t:w<=r+i\/w=2*g+a-r)(wc:w<=2*r+i)(db:-8<=d) :
  0<=24*k+23*r-12*e-5*w-23*g+50*i-64*v+23*d:=by
 rcases c with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩;have h0:=ii;have h2:=bn;have h4:=_t4 iv;have h6:=_t6 eu;have h8:=_t8 k0;have h9:=_t9 so;have h16:0<=g+8*d:=by lia
 have h18:0<=g-32:=by omega
 have h20:0<=r-g:=by omega
 have h21:0<=w+r-2*g\/0<=r+i-2*g:=by omega
 by_contra! bad65
 have bad:0 <=-1-((24)*k+(23)*r+(-12)*e+(-5)*w+(-23)*g+(50)*i+(-64)*v+(23)*d):=by clear*-bad65;omega
 obtain h21|h21:=h21
 .linarith only[bad,h0,h16,h18,h2,h20,h21,h4,h6,h9]
 .linarith only[bad,h0,h16,h18,h2,h21,h4,h6,h8,h9]
private lemma uCUQ(c:Site i b v k r e w)(j:0<=a)(f:g%16=0)(p:(k-r+w)%2=0)(h:4∣d)(l:_TDP g k r w d)(m:4<=g)(q:v=1->e=1)(n:k=r-w)(s:v=1->2<=r)(o:g-d<=r+i)(db:-8<=d) :
  0<=24*k+23*r-12*e-5*w-23*g+50*i-64*v+23*d:=by
 rcases c with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩;have h0:=ii;have h2:=bn;have h4:=_t4 iv;have h5:=en;have h6:=_t6 eu;have h9:=_t9 so;have h11:=_t11 er;have h20:0<=k-r+w/\0 <=-(k-r+w):=by omega
 have h22:0<=r+i-g+d:=by omega
 have h23:0<=d+r+2*i-g-e:=by omega
 have h25:0<=k+i-3*v:=by omega
 have h30:0<=r-1\/0 <=-e:=by omega
 have h33:0<=d-g+r\/0 <=-i\/0<=r-3:=by omega
 by_contra! bad65
 have bad:0 <=-1-((24)*k+(23)*r+(-12)*e+(-5)*w+(-23)*g+(50)*i+(-64)*v+(23)*d):=by clear*-bad65;omega
 exact _go 13 (_B 5 (_B 2 (_B 1 (_L r) (_L d)) (_B 3 (_L g) (_B 4 (_L k) (_L i)))) (_B 7 (_B 6 (_L v) (_L e)) (_B 8 (_L w) (_B 9 (_L b) (_L ((r-e)/2)))))) (_B 10 (_B 5 (_B 2 (_B 1 (_L _cq8ea_32) (_L (_p _v4))) (_B 3 (_L _cq8ea_3) (_B 4 (_L _cq8ea_4) (_L (_p _v8))))) (_B 7 (_B 6 (_L (_p (_a (_s _v3 _v0) _v7))) (_L (_p (_g (_a (_s _v3 _v0) _v7))))) (_B 8 (_L _cq8ea_27) (_B 9 (_L _cq8ea_14) (_L _cq8ea_24))))) (_B 15 (_B 12 (_B 11 (_L (_al (_p (_s _v0 (_n 1))) (_p (_g _v6)))) (_L _cq8ea_33)) (_B 13 (_L _cq8ea_0) (_B 14 (_L (_p _v6)) (_L _cq8ea_2)))) (_B 18 (_B 16 (_L _cq8ea_1) (_B 17 (_L _0) (_L _0))) (_B 19 (_L _0) (_B 20 (_L _0) (_L _0)))))) (_C 0 5 (_C 7 2 (_C 9 2 (_C 3 2 (_C 5 0 (_J 11 (_J 10 (_V 9 0x98143a0f090e4b0b1c0a3f081c053a040600) (_V 8 0x4140a0f190b030a1c0915080a040200)) (_J 11 (_V 8 0x214050f0e0b0e090c080b0705040100) (_V 9 0x2c140e11050f0e0b0c080b070e0505040100))) (_V 4 0x4140113010c0109)) (_V 9 0x15131412110c250922080c070a060a030200)) (_V 4 0x2120110010d0102)) (_V 8 0x7110c0f050e100c070810070c040100)) (_V 9 0xe101d0f4c0c240821070e051d0422010300)) 16 (_6 bad h0 h11.1 (_2 h11.2 h2) h20.1 h20.2 h22 (_2 h23 h25) h30 h33 h4 (_2 h5 h6) h9 (_2 _r0 _r0) _r0 (_2 _r0 _r0)) (by decide +kernel)
private lemma uCUR(n:Site i b v k r e w)(j:0<=a)(o:g%16=0)(t:(k-r+w)%2=0)(l:4∣d)(q:_TDP g k r w d)(s:4<=g)(y:v=1->e=1)(c:w=2*g+a-r)(wv:w<=2*r+i-4*v)(x:v=1->a=1)(wp:5*w<=4*g+4*r-2*e+5*i+2)(p:24*d < -g->(8*d=-g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w))) \/
   (16*d=-g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w))) \/
   (d=-2/\g<=40/\(k-r+w)%4=2))(db:-8<=d) :
  0<=24*k+23*r-12*e-5*w-23*g+50*i-64*v+23*d:=by
 rcases n with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩;have h0:=ii;have h2:=bn;have h3:=vn;have h4:=_t4 iv;have h5:=en;have h6:=_t6 eu;have h9:=_t9 so;have h10:=j;have h11:=_t11 er;have h16:0<=g+8*d:=by omega
 have h17:0<=d+8:=by omega
 have h18:0<=g-32:=by omega
 have h19:0 <=-v\/0<=e-1:=by lia
 have h20:0<=w-2*g-a+r/\0 <=-(w-2*g-a+r):=by omega
 have h21:0<=2*r+i-4*v-w:=by omega
 have h22:0<=4*g+4*r-2*e+5*i+2-5*w:=by omega
 have h23:0 <=-v\/0<=a-1/\0<=1-a:=by lia
 have h25:0<=g+24*d\/0<=8*d+g/\0 <=-8*d-g/\0<=g-3*(g/3)-1\/0<=16*d+g/\0 <=-16*d-g/\0<=g-3*(g/3)-1:=by lia
 have h26:0<=g+24*d\/0<=8*d+g-1\/0 <=-8*d-g-1\/0<=9*g-8*(k-r+w)\/0<=8*(k-r+w)-11*g:=by lia
 have h28:0<=3*r-2*g-a+2*i-3*v-1\/0 <=-e:=by
  by_cases cap:0<=3*r-2*g-a+2*i-3*v-1
  .exact Or.inl cap
  have f:i=0/\v=0/\w=2*r:=by clear*-cap c wv ii vn;omega
  have h:a+e<=1:=by clear*-wp c f;omega
  have l:3*(r-e)=2*g+a-3*e:=by clear*-c f;omega
  have m:a=e:=by clear*-er l h j en;omega
  have ze:a=0/\e=0:=by clear*-m h j en;omega
  right;clear*-ze;omega
 have h31:0<=3*r-2*g-a+2*i-3*v-1\/0<=3*(g/3)-g:=by
  by_cases cap:0<=3*r-2*g-a+2*i-3*v-1
  .exact Or.inl cap
  have f:i=0/\v=0/\w=2*r:=by clear*-cap c wv ii vn;omega
  have h:a+e<=1:=by clear*-wp c f;omega
  have l:3*(r-e)=2*g+a-3*e:=by clear*-c f;omega
  have m:a=e:=by clear*-er l h j en;omega
  have ze:a=0/\e=0:=by clear*-m h j en;omega
  right
  clear*-ze c f;omega
 have h33:0<=g-64\/0<=32-g:=by omega
 by_contra! bad65
 have bad:0 <=-1-((24)*k+(23)*r+(-12)*e+(-5)*w+(-23)*g+(50)*i+(-64)*v+(23)*d):=by clear*-bad65;omega
 exact _go 18 (_B 6 (_B 3 (_B 1 (_L r) (_B 2 (_L d) (_L g))) (_B 4 (_L k) (_B 5 (_L i) (_L v)))) (_B 9 (_B 7 (_L e) (_B 8 (_L w) (_L b))) (_B 10 (_L ((r-e)/2)) (_B 11 (_L a) (_L (g/3)))))) (_B 16 (_B 8 (_B 4 (_B 2 (_B 1 (_L _cq8ea_32) (_L (_p _v4))) (_B 3 (_L (_p _v10)) (_L _cq8ea_3))) (_B 6 (_B 5 (_L _cq8ea_4) (_L _cq8ea_6)) (_B 7 (_L (_p (_a _v1 (_n 8)))) (_L (_p (_s _v2 (_n 32))))))) (_B 12 (_B 10 (_B 9 (_L _cq8ea_25) (_L (_p _v8))) (_B 11 (_L _cq8ea_7) (_L _cq8ea_8))) (_B 14 (_B 13 (_L _cq8ea_9) (_L _cq8ea_10)) (_B 15 (_L _cq8ea_15) (_L _cq8ea_11))))) (_B 24 (_B 20 (_B 18 (_B 17 (_L _cq8ea_12) (_L (_al (_p (_s (_s (_a (_s (_s (_m 3 _v0) (_m 2 _v2)) _v10) (_m 2 _v4)) (_m 3 _v5)) (_n 1))) (_p (_g _v6))))) (_B 19 (_L (_p _v5)) (_L _cq8ea_13))) (_B 22 (_B 21 (_L (_al (_p (_s _v2 (_n 64))) (_p (_s (_n 32) _v2)))) (_L _cq8ea_0)) (_B 23 (_L (_p _v6)) (_L _cq8ea_2)))) (_B 28 (_B 26 (_B 25 (_L _cq8ea_1) (_L _0)) (_B 27 (_L _0) (_L _0))) (_B 30 (_B 29 (_L _0) (_L _0)) (_B 31 (_L _0) (_B 32 (_L _0) (_L _0))))))) (_J 15 (_V 11 0xd8029803200a5d143c8034048028c03b80a280d80289330703b80a0808c02814800) (_J 15 (_J 19 (_J 8 (_J 16 (_V 3 0x11003190207) (_J 16 (_Z 25 16) (_J 16 (_Z 5 16) (_J 16 (_C 6 0 (_V 11 0x78029b02600a6080400a6028a02600a260020141dcc140a60282b0012800) (_C 9 11 (_V 11 0x281c041814170c151c1201100c0a04090f0714040c02) (_J 20 (_C 9 23 (_V 11 0x281d041814170c150f141c1201100c0a040914040c02) (_V 12 0x201d041b0c180919070a0c0910085f06100307020e010100)) (_V 12 0x40029c201b60185f14380a6009800817058003380270010800)))) (_J 20 (_C 0 43 (_C 3 45 (_C 7 85 (_V 6 0x101d081c1b140110080a0802) (_C 9 21 (_C 4 0 (_V 10 0x2c1e1c1d201c411f05130f1204100b0d050b1604) (_C 3 44 (_V 9 0x320808056305004802923110300dc00c17050800) (_V 10 0x12081b47c905c344cac643c31742006742860d020300))) (_V 4 0x21e011b01160103))) (_V 10 0x1c80a70080029b04200a5c20c029302900a4b3c4020c028bfd05d0015800)) (_V 9 0x771b02170f1042191d0d01400a200a0c28669010500)) (_V 10 0xc817051401dc0a4d2040b034077028b6c0845051c011800)))))) (_J 14 (_J 16 (_V 3 0x11003190207) (_J 16 (_Z 25 16) (_J 16 (_Z 5 16) (_J 16 (_C 9 11 (_V 11 0x281b041814170c151c1201100c0a04090f0714040c02) (_J 20 (_C 9 23 (_V 11 0x281c041814170c150f141c1201100c0a040914040c02) (_V 12 0x201c0c180919100e070a0c0904085f06100307020e010100)) (_V 12 0x40029b60185f14800e380a6009200817058003380270010800))) (_J 20 (_C 0 43 (_C 3 45 (_C 0 42 (_V 6 0x31d02150214011305120102) (_C 4 0 (_V 9 0x181c1c1e111404130c120310040d040b0808) (_V 9 0x771d691e02170f10421901400a3874340a0c2860500))) (_V 10 0x1c80a70080029b04200a5c20c029302900a4b3c4020c028bfd05d0015800)) (_V 9 0x771b02170f10421901400a3874340a0c28669010500)) (_V 10 0xc817051401dc0a4d2041b038b034077028b45051c011800)))))) (_J 16 (_V 3 0x11003190207) (_J 16 (_Z 25 16) (_J 16 (_Z 5 16) (_J 16 (_V 11 0x2600a6007802978015201002980a380a6028a02600a24141dcc1404c02812800) (_J 20 (_C 0 43 (_C 3 44 (_V 9 0x481d5015331450120910080e100d080a2008) (_C 4 0 (_V 6 0x21e031c021401130312010e) (_V 10 0x328792074905d4054ac6434387030342806742860300))) (_V 10 0x241c2417401309101019171b570bc50616010300)) (_V 10 0x400297051402300a4e40492040e06c403409a028b45051800)))))))) (_Z 26 19)) (_J 17 (_V 10 0x2400a60090029701000a45143c054028a02400a242c1c0940282a0013000) (_V 11 0x2400a60040029202400a45143c040028c02500a2809002890b0702500a0806802813000)))) 25 (_6 (_2 bad h0) (_2 h10 h11.1) (_2 h11.2 h16) (_2 h17 h18) (_2 h19 h2) (_2 h20.1 h20.2) (_2 h21 h22) (_2 h23 h25) (_2 h26 h28) (_2 h3 h31) (_2 h33 h4) (_2 h5 h6) (_2 h9 _r0) (_2 _r0 _r0) (_2 _r0 _r0) (_q _r0 _r0 _r0)) (by decide +kernel)
lemma uAv0(s:g=0->(i=1\/v=1)->e=0)(y:Frame j l i b v k r e w g a z u n D)(hj:4<=j)(hl:1<=l)(p:l+3<=j)(h:2<=l)(q:l<=3) :
  0<=24*k+23*r-14*e-5*w-23*g+50*i-64*v+23*((2:ℤ)^l*D)+2*(if 0<g then e else 0):=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=y;have c:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ hj) gd;have aa:g%8=0:=by omega
 have c:=Int.dvd_iff_emod_eq_zero.mp c;have z4:4∣z:=dvd_trans (show (2:ℤ)^2∣2^j from pow_dvd_pow _ (by omega)) zd
 have de:=upM j l g (2^l) u D z (k-r+w) (.inl p) rfl gd zd (by linarith only[ord]) lo
 have f:=de.2 h;have d:4∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^2∣2^l from pow_dvd_pow _ h) _
 have m:(k-r+w)%2=0:=by
  have he:(2:ℤ)∣2^l:=by simpa using pow_dvd_pow (2:ℤ) hl
  have hm: (2:ℤ)∣2^l*u:=dvd_mul_of_dvd_left he _;omega
 have db:-8<=(2:ℤ)^l*D:=by
  have up:(2:ℤ)^l<=2^3:=pow_le_pow_right₀ (by decide) q
  have w:=mul_le_mul_of_nonneg_left (show -1<=D by omega) (show 0<=(2:ℤ)^l by positivity)
  rw[mul_neg_one] at w;omega
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 .rw[if_neg (by omega : ¬0<g),mul_zero,add_zero]
  exact uCUO st an c m d f g0 wi zero z3 zl (s g0) db
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 .have pay:=uCUP st an c m d f ge ve gr far fd wf wc db
  rw[if_pos (by omega:0<g)]
  linarith only[pay]
 .have pay:=uCUQ st an c m d f ge ve kn vr lg db
  rw[if_pos (by omega:0<g)]
  linarith only[pay]
 have x:24*((2:ℤ)^l*D) < -g->(8*((2:ℤ)^l*D)=-g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w))) \/
   (16*((2:ℤ)^l*D)=-g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w))) \/
   (((2:ℤ)^l*D)=-2/\g<=40/\(k-r+w)%4=2):=by
  intro t;have o:=upK j l g (2^l) u D (by omega) (.inl p) rfl gd (by omega) lo t
  rw[zz,zero_add] at ord;rw[ord] at o;rcases o with h|h|⟨h1,hg,h2⟩
  .exact Or.inl h
  .exact Or.inr (Or.inl h)
  .exact Or.inr (Or.inr ⟨h1,by omega,h2⟩)
 have pay:=uCUR st an c m d f ge ve wm wv va wp x db;rw[if_pos (by omega:0<g)]
 linarith only[pay]
end ProximityPrize.SubmissionBinaryLower.T60
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 1800000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D d:ℤ}{j l:ℕ}
private lemma uCUq(f:Site i b v k r e w)(n:0<=a)(j:g%16=0)(s:(k-r+w)%2=0)(m:4∣d)(o:_TDP g k r w d)(p:g=0)(wi:w<=r+i)(l:w<0 -> -w<=k)(t:v=1->2<=r/\w<=0/\(w<0->1-w<=k))(zl:-(k-r+w)<=d\/k-r+w<=d)(c:(i=1\/v=1)->e=0)(db:-8<=d) :
  0<=31*k+31*r-14*e-6*w-31*g+63*i-75*v+31*d:=by
 rcases f with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩;have q:i≠1/\v≠1\/e=0:=by by_cases h:i=1\/v=1;exact Or.inr (c h);push Not at h;exact Or.inl h
 have h0:=ii;have h2:=bn;have h4:=_t4 iv;have h6:=_t6 eu;have h8:=_t8 k0;have h9:=_t9 so;have h17:0 <=-i\/0 <=-e:=by omega
 have h18:0 <=-v\/0 <=-e:=by omega
 have h19:0<=g/\0 <=-(g):=by omega
 have h20:0<=r+i-w:=by omega
 have h22:0 <=-v\/0<=r-2/\0 <=-w:=by omega
 have h24:0<=d+k-r+w\/0<=d-k+r-w:=by lia
 have h25:0<=w+2*k+3*i-e:=by lia
 have h26:0<=w+2*k+3*i-3*v:=by lia
 have h27:0<=r-e:=by omega
 have h28:0<=r-2*v:=by omega
 have h31:0<=k+w+i-v:=by lia
 by_contra! bad65
 have bad:0 <=-1-((31)*k+(31)*r+(-14)*e+(-6)*w+(-31)*g+(63)*i+(-75)*v+(31)*d):=by clear*-bad65;lia
 exact _go 12 (_B 4 (_B 2 (_B 1 (_L r) (_L d)) (_B 3 (_L g) (_L k))) (_B 6 (_B 5 (_L i) (_L v)) (_B 7 (_L e) (_B 8 (_L w) (_L b))))) (_B 10 (_B 5 (_B 2 (_B 1 (_L _cq8ea_28) (_L (_p _v4))) (_B 3 (_L _cq8ea_16) (_B 4 (_L _cq8ea_17) (_L (_p _v2))))) (_B 7 (_B 6 (_L (_p (_g _v2))) (_L (_p _v8))) (_B 8 (_L _cq8ea_18) (_B 9 (_L _cq8ea_19) (_L _cq8ea_20))))) (_B 15 (_B 12 (_B 11 (_L _cq8ea_21) (_L _cq8ea_22)) (_B 13 (_L (_p (_s _v0 _v6))) (_B 14 (_L _cq8ea_23) (_L _cq8ea_26)))) (_B 17 (_B 16 (_L _cq8ea_0) (_L _cq8ea_2)) (_B 18 (_L _cq8ea_5) (_B 19 (_L _cq8ea_1) (_L _0)))))) (_J 9 (_J 8 (_V 8 0xb0d0e0c1f09350825071f051a010100) (_V 8 0x1c104b0d3e094a1331083e057e010200)) (_J 2 (_J 3 (_V 9 0x3120e0b0e0a1f0903061f0515031e020100) (_V 9 0x312150b070a1f0903061f0507031e020100)) (_C 4 0 (_V 9 0x1e130312150b070a1f0903061f0507020100) (_V 8 0x33132511320f190e1f091f050e020100)))) 19 (_6 bad h0 h17 (_2 h18 h19.1) h19.2 h2 h20 (_2 h22 h24) h25 h26 h27 (_2 h28 h31) h4 h6 h8 (_2 h9 _r0)) (by decide +kernel)
private lemma uCUr(c:Site i b v k r e w)(l:0<=a)(f:g%16=0)(q:(k-r+w)%2=0)(j:4∣d)(m:_TDP g k r w d)(o:4<=g)(s:v=1->e=1)(p:g<=r)(h:2*g<=w+r\/2*g-i<=r)(n:5*g<=4*r\/2*g<=w+r)(t:w<=r+i\/w=2*g+a-r)(wc:w<=2*r+i)(db:-8<=d) :
  0<=31*k+31*r-14*e-6*w-31*g+63*i-75*v+31*d:=by
 rcases c with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩;have h0:=ii;have h2:=bn;have h4:=_t4 iv;have h6:=_t6 eu;have h8:=_t8 k0;have h9:=_t9 so;have h16:0<=g+8*d:=by lia
 have h18:0<=g-32:=by omega
 have h20:0<=r-g:=by omega
 have h21:0<=w+r-2*g\/0<=r+i-2*g:=by omega
 by_contra! bad65
 have bad:0 <=-1-((31)*k+(31)*r+(-14)*e+(-6)*w+(-31)*g+(63)*i+(-75)*v+(31)*d):=by clear*-bad65;omega
 obtain h21|h21:=h21
 .linarith only[bad,h0,h16,h18,h2,h20,h21,h4,h6,h9]
 .linarith only[bad,h0,h16,h18,h2,h21,h4,h6,h8,h9]
private lemma uCUs(c:Site i b v k r e w)(j:0<=a)(f:g%16=0)(p:(k-r+w)%2=0)(h:4∣d)(l:_TDP g k r w d)(m:4<=g)(q:v=1->e=1)(n:k=r-w)(s:v=1->2<=r)(o:g-d<=r+i)(db:-8<=d) :
  0<=31*k+31*r-14*e-6*w-31*g+63*i-75*v+31*d:=by
 rcases c with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩;have h2:=bn;have h4:=_t4 iv;have h6:=_t6 eu;have h8:=_t8 k0;have h9:=_t9 so;have h20:0<=k-r+w/\0 <=-(k-r+w):=by omega
 have h22:0<=r+i-g+d:=by omega
 have h23:0<=d+r+2*i-g-e:=by omega
 have h25:0<=k+i-3*v:=by omega
 have h33:0<=d-g+r\/0 <=-i\/0<=r-3:=by omega
 by_contra! bad65
 have bad:0 <=-1-((31)*k+(31)*r+(-14)*e+(-6)*w+(-31)*g+(63)*i+(-75)*v+(31)*d):=by clear*-bad65;omega
 exact _go 13 (_B 4 (_B 2 (_B 1 (_L r) (_L d)) (_B 3 (_L g) (_L k))) (_B 6 (_B 5 (_L i) (_L v)) (_B 7 (_L e) (_B 8 (_L w) (_L b))))) (_B 6 (_B 3 (_B 1 (_L _cq8ea_28) (_B 2 (_L (_p _v8)) (_L (_p (_a (_s _v3 _v0) _v7))))) (_B 4 (_L (_p (_g (_a (_s _v3 _v0) _v7)))) (_B 5 (_L _cq8ea_27) (_L _cq8ea_14)))) (_B 9 (_B 7 (_L _cq8ea_24) (_B 8 (_L _cq8ea_33) (_L _cq8ea_0))) (_B 11 (_B 10 (_L _cq8ea_2) (_L _cq8ea_5)) (_B 12 (_L _cq8ea_1) (_L _0))))) (_C 4 0 (_V 8 0x130c060b020a11060e05110406010100) (_J 7 (_V 8 0x1a0c060b020a0e091f07110606010100) (_J 7 (_Z 7 12) (_V 9 0x140c250b4d0813072a053304130225010300)))) 12 (_8 bad (_2 h2 h20.1) h20.2 (_2 h22 h23) h25 (_2 h33 h4) (_2 h6 h8) (_2 h9 _r0)) (by decide +kernel)
private lemma uCUt(n:Site i b v k r e w)(f:0<=a)(o:g%16=0)(t:(k-r+w)%2=0)(l:4∣d)(q:_TDP g k r w d)(s:4<=g)(y:v=1->e=1)(c:w=2*g+a-r)(wv:w<=2*r+i-4*v)(x:v=1->a=1)(wp:5*w<=4*g+4*r-2*e+5*i+2)(p:24*d < -g->(8*d=-g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w))) \/
   (16*d=-g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w))) \/
   (d=-2/\g<=40/\(k-r+w)%4=2))(db:-8<=d) :
  0<=31*k+31*r-14*e-6*w-31*g+63*i-75*v+31*d:=by
 rcases n with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩;have h0:=ii;have h2:=bn;have h3:=vn;have h4:=_t4 iv;have h6:=_t6 eu;have h9:=_t9 so;have h10:=f;have h11:=_t11 er;have h16:0<=g+8*d:=by omega
 have h17:0<=d+8:=by omega
 have h18:0<=g-32:=by omega
 have h20:0<=w-2*g-a+r/\0 <=-(w-2*g-a+r):=by omega
 have h21:0<=2*r+i-4*v-w:=by omega
 have h22:0<=4*g+4*r-2*e+5*i+2-5*w:=by omega
 have h25:0<=g+24*d\/0<=8*d+g/\0 <=-8*d-g/\0<=g-3*(g/3)-1\/0<=16*d+g/\0 <=-16*d-g/\0<=g-3*(g/3)-1:=by lia
 have h26:0<=g+24*d\/0<=8*d+g-1\/0 <=-8*d-g-1\/0<=9*g-8*(k-r+w)\/0<=8*(k-r+w)-11*g:=by omega
 have h27:0<=g+24*d\/0<=16*d+g-1\/0 <=-16*d-g-1\/0<=21*g-16*(k-r+w)\/0<=16*(k-r+w)-23*g:=by lia
 have h31:0<=3*r-2*g-a+2*i-3*v-1\/0<=3*(g/3)-g:=by
  by_cases cap:0<=3*r-2*g-a+2*i-3*v-1
  .exact Or.inl cap
  have h:i=0/\v=0/\w=2*r:=by clear*-cap c wv ii vn;omega
  have j:a+e<=1:=by clear*-wp c h;omega
  have l:3*(r-e)=2*g+a-3*e:=by clear*-c h;omega
  have m:a=e:=by clear*-er l j f en;omega
  have ze:a=0/\e=0:=by clear*-m j f en;omega
  right
  clear*-ze c h;omega
 have h33:0<=g-64\/0<=32-g:=by omega
 by_contra! bad65
 have bad:0 <=-1-((31)*k+(31)*r+(-14)*e+(-6)*w+(-31)*g+(63)*i+(-75)*v+(31)*d):=by clear*-bad65;omega
 exact _go 17 (_B 6 (_B 3 (_B 1 (_L r) (_B 2 (_L d) (_L g))) (_B 4 (_L k) (_B 5 (_L i) (_L v)))) (_B 9 (_B 7 (_L e) (_B 8 (_L w) (_L b))) (_B 10 (_L ((r-e)/2)) (_B 11 (_L a) (_L (g/3)))))) (_B 13 (_B 6 (_B 3 (_B 1 (_L _cq8ea_28) (_B 2 (_L (_p _v4)) (_L (_p _v10)))) (_B 4 (_L _cq8ea_3) (_B 5 (_L _cq8ea_4) (_L _cq8ea_6)))) (_B 9 (_B 7 (_L (_p (_a _v1 (_n 8)))) (_B 8 (_L (_p (_s _v2 (_n 32)))) (_L (_p _v8)))) (_B 11 (_B 10 (_L _cq8ea_7) (_L _cq8ea_8)) (_B 12 (_L _cq8ea_9) (_L _cq8ea_10))))) (_B 20 (_B 16 (_B 14 (_L _cq8ea_11) (_B 15 (_L _cq8ea_12) (_L (_al (_p (_a _v2 (_m 24 _v1))) (_al (_p (_s (_a (_m 16 _v1) _v2) (_n 1))) (_al (_p (_s (_s (_m (-16) _v1) _v2) (_n 1))) (_al (_p (_s (_m 21 _v2) (_m 16 (_a (_s _v3 _v0) _v7)))) (_p (_s (_m 16 (_a (_s _v3 _v0) _v7)) (_m 23 _v2)))))))))) (_B 18 (_B 17 (_L (_p _v5)) (_L _cq8ea_13)) (_B 19 (_L (_al (_p (_s _v2 (_n 64))) (_p (_s (_n 32) _v2)))) (_L _cq8ea_0)))) (_B 23 (_B 21 (_L _cq8ea_2) (_B 22 (_L _cq8ea_1) (_L _0))) (_B 25 (_B 24 (_L _0) (_L _0)) (_B 26 (_L _0) (_L _0)))))) (_J 13 (_V 11 0x45c0a540cd02945d0d5e0cea0b056c0a2411702884b07056c0a0807902814800) (_J 13 (_J 17 (_J 14 (_V 3 0x10e03160207) (_J 14 (_Z 22 14) (_J 14 (_Z 5 14) (_J 14 (_C 6 0 (_V 11 0x8c029803180a56a040ac380e0028903180a20281e6c140e0028290012800) (_C 9 11 (_V 11 0x2819041514140c131c10010e0c0904080f0714040c02) (_J 18 (_V 11 0xc6029502300a50284aa040ac380e0028903180a226c140e0028290012800) (_V 12 0x5602993c187c1568137f124c097c081f05ac034c02ec010800)))) (_J 18 (_C 0 42 (_V 6 0x31802130212011105100102) (_C 4 0 (_C 3 45 (_V 10 0x3c0680480299a81201000a46a040f438e030040028a1f050800) (_V 9 0x18069c05320444c389c5b202808c028668010800)) (_V 9 0xba0299f01802180a4c7c3a0c58e030402c14402860800))) (_V 10 0x50140212d01138101f0e100c080bd00a1f050800)))))) (_Z 23 17)) (_J 15 (_V 3 0x20f03160107) (_J 15 (_Z 22 15) (_J 15 (_Z 13 15) (_J 15 (_V 11 0x18c029504600a5005402902b0f9b0d07000a2418c02882e0707000a0804802815000) (_V 10 0x48141f0f1f0d4c0c012c0a2d6024e81d600805202811000))))))) 22 (_6 bad (_2 h0 h10) h11.1 (_2 h11.2 h16) h17 (_2 h18 h2) (_2 h20.1 h20.2) (_2 h21 h22) h25 (_2 h26 h27) (_2 h3 h31) (_2 h33 h4) h6 (_2 h9 _r0) (_2 _r0 _r0) (_2 _r0 _r0)) (by decide +kernel)
lemma uCG4(s:g=0->(i=1\/v=1)->e=0)(y:Frame j l i b v k r e w g a z u n D)(hj:4<=j)(hl:1<=l)(p:l+3<=j)(h:2<=l)(q:l<=3) :
  0<=31*k+31*r-14*e-6*w-31*g+63*i-75*v+31*((2:ℤ)^l*D):=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=y;have c:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ hj) gd;have aa:g%8=0:=by omega
 have c:=Int.dvd_iff_emod_eq_zero.mp c;have z4:4∣z:=dvd_trans (show (2:ℤ)^2∣2^j from pow_dvd_pow _ (by omega)) zd
 have de:=upM j l g (2^l) u D z (k-r+w) (.inl p) rfl gd zd (by linarith only[ord]) lo
 have f:=de.2 h;have d:4∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^2∣2^l from pow_dvd_pow _ h) _
 have m:(k-r+w)%2=0:=by
  have he:(2:ℤ)∣2^l:=by simpa using pow_dvd_pow (2:ℤ) hl
  have hm: (2:ℤ)∣2^l*u:=dvd_mul_of_dvd_left he _;omega
 have db:-8<=(2:ℤ)^l*D:=by
  have up:(2:ℤ)^l<=2^3:=pow_le_pow_right₀ (by decide) q
  have w:=mul_le_mul_of_nonneg_left (show -1<=D by omega) (show 0<=(2:ℤ)^l by positivity)
  rw[mul_neg_one] at w;omega
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 .exact uCUq st an c m d f g0 wi zero z3 zl (s g0) db
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 .exact uCUr st an c m d f ge ve gr far fd wf wc db
 .exact uCUs st an c m d f ge ve kn vr lg db
 have x:24*((2:ℤ)^l*D) < -g->(8*((2:ℤ)^l*D)=-g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w))) \/
   (16*((2:ℤ)^l*D)=-g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w))) \/
   (((2:ℤ)^l*D)=-2/\g<=40/\(k-r+w)%4=2):=by
  intro t;have o:=upK j l g (2^l) u D (by omega) (.inl p) rfl gd (by omega) lo t
  rw[zz,zero_add] at ord;rw[ord] at o;rcases o with h|h|⟨h1,hg,h2⟩
  .exact Or.inl h
  .exact Or.inr (Or.inl h)
  .exact Or.inr (Or.inr ⟨h1,by omega,h2⟩)
 exact uCUt st an c m d f ge ve wm wv va wp x db
end ProximityPrize.SubmissionBinaryLower.T60
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 1800000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D d:ℤ}{j l:ℕ}
private lemma uCVE(n:Site i b v k r e w)(y:0<=a)(s:g%16=0)(o:(k-r+w)%2=0)(t:4∣d)(z:_TDP g k r w d)(m:g=0)(wi:w<=r+i)(f:w<0 -> -w<=k)(c:v=1->2<=r/\w<=0/\(w<0->1-w<=k))(zl:-(k-r+w)<=d\/k-r+w<=d)(l:(i=1\/v=1)->e=0)(q:r=1->w=1->k<=1)(db:-4<=d)(gp:32∣g)(pd:4∣d)(pt:4∣k-r+w){cash:ℤ}(x:0<=cash)(p:8*k-4*w-34-31*i<=cash) :
  0<=30*k+30*r-13*e-6*w-30*g+62*i-73*v+30*d:=by
 rcases n with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩;have j:i≠1/\v≠1\/e=0:=by by_cases h:i=1\/v=1;exact Or.inr (l h);push Not at h;exact Or.inl h
 have h0:=ii;have h2:=bn;have h4:=_t4 iv;have h6:=_t6 eu;have h8:=_t8 k0;have h9:=_t9 so;have h17:0 <=-i\/0 <=-e:=by clear*-j ii iv vn;omega
 have h19:0 <=-v\/0 <=-e:=by clear*-j ii iv vn;omega
 have h20:0<=g/\0 <=-(g):=by clear*-m;omega
 have h21:0<=r+i-w:=by clear*-wi;omega
 have h23:0 <=-v\/0<=r-2/\0 <=-w:=by clear*-vn ii iv c;omega
 have h25:0<=d+k-r+w\/0<=d-k+r-w:=by clear*-zl;omega
 have h26:0<=w+2*k+3*i-e:=by clear*-ii o er eu f k0;omega
 have h27:0<=w+2*k+3*i-3*v:=by clear*-ii vn iv c f k0 so bn;omega
 have h28:0<=r-e:=by clear*-er eu en rn;omega
 have h29:0<=r-2*v:=by clear*-iv ii vn c rn;omega
 have h32:0<=k+w+i-v:=by clear*-ii k0 f c so bn vn iv;omega
 by_contra! bad65
 have bad:0 <=-1-((30)*k+(30)*r+(-13)*e+(-6)*w+(-30)*g+(62)*i+(-73)*v+(30)*d):=by clear*-bad65;omega
 exact _go 13 (_B 4 (_B 2 (_B 1 (_L r) (_L d)) (_B 3 (_L g) (_L k))) (_B 6 (_B 5 (_L i) (_L v)) (_B 7 (_L e) (_B 8 (_L w) (_L b))))) (_B 10 (_B 5 (_B 2 (_B 1 (_L _cq8ea_29) (_L (_p _v4))) (_B 3 (_L _cq8ea_16) (_B 4 (_L _cq8ea_17) (_L (_p _v8))))) (_B 7 (_B 6 (_L (_p _v2)) (_L (_p (_g _v2)))) (_B 8 (_L _cq8ea_18) (_B 9 (_L _cq8ea_19) (_L _cq8ea_20))))) (_B 15 (_B 12 (_B 11 (_L _cq8ea_21) (_L _cq8ea_22)) (_B 13 (_L (_p (_s _v0 _v6))) (_B 14 (_L _cq8ea_23) (_L _cq8ea_26)))) (_B 17 (_B 16 (_L _cq8ea_0) (_L _cq8ea_2)) (_B 18 (_L _cq8ea_5) (_B 19 (_L _cq8ea_1) (_L _0)))))) (_J 9 (_J 8 (_V 8 0xb0d0d0c1e09330824071e061a010100) (_V 8 0x1a10490d3c0948132f083c067c010200)) (_J 2 (_J 3 (_V 9 0x3120e0b0d0a1e091e06030413031c020100) (_V 9 0x9123d0b140a5a095a060904130354020300)) (_C 4 0 (_V 9 0x541309123d0b140a5a095a06090413020300) (_V 8 0x33132411310f180e1e091e060d020100)))) 19 (_6 bad h0 h17 (_2 h19 h2) h20.1 h20.2 h21 (_2 h23 h25) h26 h27 h28 (_2 h29 h32) h4 h6 h8 (_2 h9 _r0)) (by decide +kernel)
private lemma uCVF(h:Site i b v k r e w)(p:0<=a)(l:g%16=0)(z:(k-r+w)%2=0)(n:4∣d)(c:_TDP g k r w d)(f:4<=g)(ve:v=1->e=1)(t:g<=r)(m:2*g<=w+r\/2*g-i<=r)(q:5*g<=4*r\/2*g<=w+r)(wf:w<=r+i\/w=2*g+a-r)(wc:w<=2*r+i)(db:-4<=d)(s:32∣g)(x:4∣d)(y:4∣k-r+w){cash:ℤ}(o:0<=cash)(j:8*k-4*w-34-31*i<=cash) :
  0<=30*k+30*r-13*e-6*w-30*g+62*i-73*v+30*d:=by
 rcases h with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩;have h0:=ii;have h2:=bn;have h4:=_t4 iv;have h6:=_t6 eu;have h8:=_t8 k0;have h9:=_t9 so;have h16:=_t16 c f;have h18:0<=g-32:=by omega
 have h20:0<=r-g:=by omega
 have h21:0<=w+r-2*g\/0<=r+i-2*g:=by omega
 by_contra! bad65
 have bad:0 <=-1-((30)*k+(30)*r+(-13)*e+(-6)*w+(-30)*g+(62)*i+(-73)*v+(30)*d):=by clear*-bad65;omega
 obtain h21|h21:=h21
 .linarith only[bad,h0,h16,h18,h2,h20,h21,h4,h6,h9]
 .linarith only[bad,h0,h16,h18,h2,h21,h4,h6,h8,h9]
private lemma uCVG(n:Site i b v k r e w)(t:0<=a)(p:g%16=0)(te:(k-r+w)%2=0)(q:4∣d)(x:_TDP g k r w d)(y:4<=g)(l:v=1->e=1)(f:k=r-w)(m:v=1->2<=r)(h:g-d<=r+i)(db:-4<=d)(c:32∣g)(j:4∣d)(z:4∣k-r+w){cash:ℤ}(s:0<=cash)(o:8*k-4*w-34-31*i<=cash) :
  0<=30*k+30*r-13*e-6*w-30*g+62*i-73*v+30*d:=by
 rcases n with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩;have h2:=bn;have h4:=_t4 iv;have h7:0<=r:=by clear*-rn;omega
 have h8:=_t8 k0;have h9:=_t9 so;have h19:0 <=-v\/0<=e-1:=by clear*-ii bn vn iv en eu er rn k0 so h f m c j l;omega
 have h22:0<=r+i-g+d:=by clear*-ii bn vn iv en eu er rn k0 so h f m c j l;omega
 have h23:0<=d+r+2*i-g-e:=by clear*-ii bn vn iv en eu er rn k0 so h f m c j l;omega
 have h24:0<=r-3*v:=by clear*-ii bn vn iv en eu er rn k0 so h f m c j l;omega
 have h34:0<=d-g\/0<=r-3:=by clear*-ii bn vn iv en eu er rn k0 so h f m c j l;omega
 have h36:0<=3*k+3*i-r-4*v-b:=by clear*-ii bn vn iv en eu er rn k0 so h f m c j l;omega
 by_contra! bad65
 have bad:0 <=-1-((30)*k+(30)*r+(-13)*e+(-6)*w+(-30)*g+(62)*i+(-73)*v+(30)*d):=by clear*-bad65;omega
 exact _go 12 (_B 4 (_B 2 (_B 1 (_L r) (_L d)) (_B 3 (_L g) (_L k))) (_B 6 (_B 5 (_L i) (_L v)) (_B 7 (_L e) (_B 8 (_L w) (_L b))))) (_B 6 (_B 3 (_B 1 (_L _cq8ea_29) (_B 2 (_L _cq8ea_25) (_L (_p _v8)))) (_B 4 (_L _cq8ea_27) (_B 5 (_L _cq8ea_14) (_L (_p (_s _v0 (_m 3 _v5))))))) (_B 9 (_B 7 (_L (_al (_p (_s _v1 _v2)) (_p (_s _v0 (_n 3))))) (_B 8 (_L _cq8ea_31) (_L _cq8ea_0))) (_B 10 (_L (_p _v0)) (_B 11 (_L _cq8ea_5) (_L _cq8ea_1))))) (_J 6 (_V 8 0x120b360a020933063105270412020300) (_J 1 (_V 9 0x60b1108060706060d0411030c0208010100) (_V 9 0x60b190806070606150409030c0208010100))) 12 (_8 bad (_2 h19 h2) h22 (_2 h23 h24) h34 (_2 h36 h4) h7 (_2 h8 h9)) (by decide +kernel)
private lemma uCVH(s:Site i b v k r e w)(f:0<=a)(x:g%16=0)(te:(k-r+w)%2=0)(m:4∣d)(o:_TDP g k r w d)(q:4<=g)(ve:v=1->e=1)(c:w=2*g+a-r)(wv:w<=2*r+i-4*v)(va:v=1->a=1)(wp:5*w<=4*g+4*r-2*e+5*i+2)(n:24*d < -g->(8*d=-g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w))) \/
   (16*d=-g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w))) \/
   (d=-2/\g<=40/\(k-r+w)%4=2))(db:-4<=d)(z:32∣g)(j:4∣d)(pt:4∣k-r+w){cash:ℤ}(y:0<=cash)(t:8*k-4*w-34-31*i<=cash) :
  0<=30*k+30*r-13*e-6*w-30*g+62*i-73*v+30*d:=by
 rcases s with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩;have h0:=ii;have h2:=bn;have h3:=vn;have h4:=_t4 iv;have h6:=_t6 eu;have h9:=_t9 so;have h10:=f;have h11:=_t11 er;have h14:0<=d-4*(d/4)/\0 <=-(d-4*(d/4)):=by clear*-j;omega
 have h16:=_t16 o q;have h17:0<=d+4:=by omega
 have h18:0<=g-32:=by omega
 have h20:0<=w-2*g-a+r/\0 <=-(w-2*g-a+r):=by omega
 have h21:0<=2*r+i-4*v-w:=by omega
 have h22:0<=4*g+4*r-2*e+5*i+2-5*w:=by omega
 have h23:0 <=-v\/0<=a-1/\0<=1-a:=by lia
 have h25:0<=g+24*d\/0<=8*d+g/\0 <=-8*d-g/\0<=g-3*(g/3)-1\/0<=16*d+g/\0 <=-16*d-g/\0<=g-3*(g/3)-1:=by clear*-n j;lia
 have h26:0<=g+24*d\/0<=8*d+g-1\/0 <=-8*d-g-1\/0<=9*g-8*(k-r+w)\/0<=8*(k-r+w)-11*g:=by clear*-n j;omega
 have h31:0<=3*r-2*g-a+2*i-3*v-1\/0<=3*(g/3)-g:=by
  by_cases cap:0<=3*r-2*g-a+2*i-3*v-1
  .exact Or.inl cap
  have h:i=0/\v=0/\w=2*r:=by clear*-cap c wv ii vn;omega
  have l:a+e<=1:=by clear*-wp c h;omega
  have m:3*(r-e)=2*g+a-3*e:=by clear*-c h;omega
  have p:a=e:=by clear*-er m l f en;omega
  have ze:a=0/\e=0:=by clear*-p l f en;omega
  right
  clear*-ze c h;omega
 by_contra! bad65
 have bad:0 <=-1-((30)*k+(30)*r+(-13)*e+(-6)*w+(-30)*g+(62)*i+(-73)*v+(30)*d):=by clear*-bad65;omega
 exact _go 16 (_B 7 (_B 3 (_B 1 (_L r) (_B 2 (_L d) (_L g))) (_B 5 (_B 4 (_L k) (_L i)) (_B 6 (_L v) (_L e)))) (_B 11 (_B 9 (_B 8 (_L w) (_L b)) (_B 10 (_L ((r-e)/2)) (_L a))) (_B 13 (_B 12 (_L (g/3)) (_L (0:ℤ))) (_B 14 (_L (0:ℤ)) (_L (d/4)))))) (_B 14 (_B 7 (_B 3 (_B 1 (_L _cq8ea_29) (_B 2 (_L (_p _v4)) (_L (_p _v10)))) (_B 5 (_B 4 (_L _cq8ea_3) (_L _cq8ea_4)) (_B 6 (_L (_p (_s _v1 (_m 4 _v14)))) (_L (_p (_g (_s _v1 (_m 4 _v14)))))))) (_B 10 (_B 8 (_L _cq8ea_6) (_B 9 (_L (_p (_a _v1 (_n 4)))) (_L (_p (_s _v2 (_n 32)))))) (_B 12 (_B 11 (_L (_p _v8)) (_L _cq8ea_7)) (_B 13 (_L _cq8ea_8) (_L _cq8ea_9))))) (_B 21 (_B 17 (_B 15 (_L _cq8ea_10) (_B 16 (_L _cq8ea_15) (_L _cq8ea_11))) (_B 19 (_B 18 (_L _cq8ea_12) (_L (_p _v5))) (_B 20 (_L _cq8ea_13) (_L _cq8ea_0)))) (_B 24 (_B 22 (_L _cq8ea_2) (_B 23 (_L _cq8ea_1) (_L _0))) (_B 26 (_B 25 (_L _0) (_L _0)) (_B 27 (_L _0) (_L _0)))))) (_J 16 (_V 11 0x3c162a150510050e0d0d4a0b3c0a03094a021e010400) (_J 16 (_J 19 (_J 17 (_V 3 0x11103170209) (_J 17 (_Z 23 17) (_J 17 (_Z 7 17) (_J 17 (_C 6 0 (_V 10 0x41029901800a593048544406c028b01800a292c1c06c028258011400) (_C 9 11 (_V 11 0x281a041614150c141c1201110c0b040a0f0914040c02) (_J 15 (_V 12 0x2a1a08190f160c170d0f090b0f0a7e081503090211010100) (_V 10 0x60029601040a553048544406c028f01b00a2c060028a4b0758011400)))) (_C 3 21 (_V 9 0x36064205006402923911340ef40d95091e070800) (_C 9 10 (_V 11 0x701a2819a015f813a0121911f80c05091e0738040800) (_J 15 (_V 11 0x1b06a8c4c7844285d7c3c643a8c30050028836032d010800) (_V 11 0x1380a68053029378122d114117641b01b00a300dc02889c0350010c00)))))))) (_Z 24 19)) (_J 19 (_C 14 (-1) (_V 12 0x8190f160d15071308120210090b0f0a0206100203010100) (_V 4 0x4019011701091005)) (_Z 24 19)))) 23 (_6 bad (_2 h0 h10) (_2 h11.1 h11.2) (_2 h14.1 h14.2) h16 (_2 h17 h18) (_2 h2 h20.1) (_2 h20.2 h21) h22 (_2 h23 h25) (_2 h26 h3) (_2 h31 h4) h6 (_2 h9 _r0) (_2 _r0 _r0) (_2 _r0 _r0)) (by decide +kernel)
lemma uCG5(ab:g=0->(i=1\/v=1)->e=0)(aa:g=0->r=1->w=1->k<=1)(ft:Frame j l i b v k r e w g a z u n D)(hj:4<=j)(hl:1<=l)(y:l+3<=j)(h:2<=l)(ad:l=2){cash:ℤ}(m:0<=cash)(d:8*k-4*w-34-31*i<=cash) :
  0<=30*k+30*r-13*e-6*w-30*g+62*i-73*v+30*((2:ℤ)^l*D):=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft;have c:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ hj) gd;have ae:g%8=0:=by omega
 have c:=Int.dvd_iff_emod_eq_zero.mp c;have z4:4∣z:=dvd_trans (show (2:ℤ)^2∣2^j from pow_dvd_pow _ (by omega)) zd
 have de:=upM j l g (2^l) u D z (k-r+w) (.inl y) rfl gd zd (by linarith only[ord]) lo
 have o:=de.2 h;have f:4∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^2∣2^l from pow_dvd_pow _ h) _
 have t:(k-r+w)%2=0:=by
  have he:(2:ℤ)∣2^l:=by simpa using pow_dvd_pow (2:ℤ) hl
  have hm: (2:ℤ)∣2^l*u:=dvd_mul_of_dvd_left he _;omega
 have p:32∣g:=dvd_trans (show (2:ℤ)^5∣2^j from pow_dvd_pow _ (by omega)) gd
 have zp:32∣z:=dvd_trans (show (2:ℤ)^5∣2^j from pow_dvd_pow _ (by omega)) zd
 have q:4∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^2∣2^l from pow_dvd_pow _ (by omega)) _
 have s:4∣k-r+w:=by
  have hu:4∣(2:ℤ)^l*u:=dvd_mul_of_dvd_left (show (2:ℤ)^2∣2^l from pow_dvd_pow _ (by omega)) _
  rw[ord] at hu;omega
 have db:-4<=(2:ℤ)^l*D:=by rw[ad];norm_num;omega
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 .exact uCVE st an c t f o g0 wi zero z3 zl (ab g0) (aa g0) db p q s m d
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 .exact uCVF st an c t f o ge ve gr far fd wf wc db p q s m d
 .exact uCVG st an c t f o ge ve kn vr lg db p q s m d
 have bl:24*((2:ℤ)^l*D) < -g->(8*((2:ℤ)^l*D)=-g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w))) \/
   (16*((2:ℤ)^l*D)=-g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w))) \/
   (((2:ℤ)^l*D)=-2/\g<=40/\(k-r+w)%4=2):=by
  intro ac;have x:=upK j l g (2^l) u D (by omega) (.inl y) rfl gd (by omega) lo ac
  rw[zz,zero_add] at ord;rw[ord] at x;rcases x with h|h|⟨h1,hg,h2⟩
  .exact Or.inl h
  .exact Or.inr (Or.inl h)
  .exact Or.inr (Or.inr ⟨h1,by omega,h2⟩)
 exact uCVH st an c t f o ge ve wm wv va wp bl db p q s m d
end ProximityPrize.SubmissionBinaryLower.T60
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 1800000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D d:ℤ}{j l:ℕ}
private lemma uCVM(q:Site i b v k r e w)(z:0<=a)(x:g%16=0)(s:(k-r+w)%2=0)(y:4∣d)(dp:_TDP g k r w d)(o:g=0)(wi:w<=r+i)(c:w<0 -> -w<=k)(f:v=1->2<=r/\w<=0/\(w<0->1-w<=k))(zl:-(k-r+w)<=d\/k-r+w<=d)(n:(i=1\/v=1)->e=0)(t:r=1->w=1->k<=1)(db:-8<=d)(gp:64∣g)(pd:8∣d)(p:8∣k-r+w){cash:ℤ}(l:0<=cash)(j:8*k-4*w-34-31*i<=cash) :
  0<=135*k+150*r-75*e-21*w-150*g+276*i-350*v+150*d+4*cash:=by
 rcases q with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩;have m:i≠1/\v≠1\/e=0:=by by_cases h:i=1\/v=1;exact Or.inr (n h);push Not at h;exact Or.inl h
 have h0:=ii;have h2:=bn;have h3:=vn;have h4:=_t4 iv;have h5:=en;have h6:=_t6 eu;have h8:=_t8 k0;have h9:=_t9 so;have h11:=_t11 er;have h15:0<=k-r+w-8*((k-r+w)/8)/\0 <=-(k-r+w-8*((k-r+w)/8)):=by clear*-p;omega
 have h16:0<=d+8:=by clear*-db;omega
 have h17:0 <=-i\/0 <=-e:=by clear*-m ii iv vn;omega
 have h19:0 <=-v\/0 <=-e:=by clear*-m ii iv vn;omega
 have h20:0<=g/\0 <=-(g):=by clear*-o;omega
 have h21:0<=r+i-w:=by clear*-wi;omega
 have h23:0 <=-v\/0<=r-2/\0 <=-w:=by clear*-vn ii iv f;omega
 have h25:0<=d+k-r+w\/0<=d-k+r-w:=by clear*-zl;omega
 have h26:0<=w+2*k+3*i-e:=by clear*-ii s er eu c k0;omega
 have h27:0<=w+2*k+3*i-3*v:=by clear*-ii vn iv f c k0 so bn;omega
 have h28:0<=r-e:=by clear*-er eu en rn;omega
 have h29:0<=r-2*v:=by clear*-iv ii vn f rn;omega
 have h31:0<=k+w+i:=by clear*-ii k0 c;omega
 have h34:0<=cash:=by clear*-l j;omega
 have h35:0<=cash-8*k+4*w+34+31*i:=by clear*-l j;omega
 by_contra! bad65
 have bad:0 <=-1-((135)*k+(150)*r+(-75)*e+(-21)*w+(-150)*g+(276)*i+(-350)*v+(150)*d+(4)*cash):=by clear*-bad65;lia
 exact _go 17 (_B 8 (_B 4 (_B 2 (_B 1 (_L r) (_L d)) (_B 3 (_L g) (_L k))) (_B 6 (_B 5 (_L i) (_L v)) (_B 7 (_L e) (_L w)))) (_B 12 (_B 10 (_B 9 (_L b) (_L ((r-e)/2))) (_B 11 (_L (0:ℤ)) (_L (0:ℤ)))) (_B 14 (_B 13 (_L cash) (_L (0:ℤ))) (_B 15 (_L (0:ℤ)) (_L ((k-r+w)/8)))))) (_B 15 (_B 7 (_B 3 (_B 1 (_L (_p (_s (_n (-1)) (_a (_a (_a (_a (_a (_a (_a (_a (_m 135 _v3) (_m 150 _v0)) (_m (-75) _v6)) (_m (-21) _v7)) (_m (-150) _v2)) (_m 276 _v4)) (_m (-350) _v5)) (_m 150 _v1)) (_m 4 _v12))))) (_B 2 (_L (_p _v4)) (_L _cq8ea_3))) (_B 5 (_B 4 (_L _cq8ea_4) (_L (_p (_s (_a (_s _v3 _v0) _v7) (_m 8 _v15))))) (_B 6 (_L (_p (_g (_s (_a (_s _v3 _v0) _v7) (_m 8 _v15))))) (_L (_p (_a _v1 (_n 8))))))) (_B 11 (_B 9 (_B 8 (_L _cq8ea_16) (_L _cq8ea_17)) (_B 10 (_L (_p _v8)) (_L (_p _v2)))) (_B 13 (_B 12 (_L (_p (_g _v2))) (_L _cq8ea_18)) (_B 14 (_L _cq8ea_19) (_L _cq8ea_20))))) (_B 23 (_B 19 (_B 17 (_B 16 (_L _cq8ea_21) (_L _cq8ea_22)) (_B 18 (_L (_p (_s _v0 _v6))) (_L _cq8ea_23))) (_B 21 (_B 20 (_L (_p _v5)) (_L (_p (_a (_a _v3 _v7) _v4)))) (_B 22 (_L (_p _v12)) (_L (_p (_a (_a (_a (_s _v12 (_m 8 _v3)) (_m 4 _v7)) (_n 34)) (_m 31 _v4))))))) (_B 27 (_B 25 (_B 24 (_L _cq8ea_0) (_L (_p _v6))) (_B 26 (_L _cq8ea_2) (_L _cq8ea_5))) (_B 29 (_B 28 (_L _cq8ea_1) (_L _0)) (_B 30 (_L _0) (_L _0)))))) (_J 14 (_J 13 (_C 3 7 (_C 4 0 (_C 15 0 (_V 11 0x781e041536124b11960ef20d9c0c960b0f0578010100) (_V 5 0x81e011d011c010c0104)) (_V 10 0x781d041536124b11870ef20d9c0c960b0f060100)) (_V 10 0xd070105898492c45cc38044828d980c960b23060100)) (_V 10 0x9602990f16111505780a4812c028e05940a700fa028d04b00a2c1b3c2810800)) (_J 7 (_J 8 (_V 10 0x6c6c4057cc4004b028f02580a38096028b1b0902330a2009782870400) (_V 10 0x511b3015050c0a40054428f07080a381c2028b510902330a201c682870c00)) (_C 4 0 (_V 10 0x71a0a71446cc054143029001510a3c1c2028e07080a2d442408cc2870c00) (_C 15 (-1) (_C 9 3 (_V 8 0x21e081d011701140113010701050103) (_V 12 0x4b029e01820a70546d74692c6004282970415960b1509960696020100)) (_V 12 0x362029d01680a70b86c052829a0c1501b10a48070828e01c20a2cb827841c06c42840300))))) 28 (_6 bad (_2 h0 h11.1) (_2 h11.2 h15.1) (_2 h15.2 h16) (_2 h17 h19) (_2 h2 h20.1) (_2 h20.2 h21) (_2 h23 h25) (_2 h26 h27) (_2 h28 h29) (_2 h3 h31) (_2 h34 h35) (_2 h4 h5) (_2 h6 h8) (_2 h9 _r0) (_2 _r0 _r0)) (by decide +kernel)
private lemma uCVN(l:Site i b v k r e w)(p:0<=a)(m:g%16=0)(z:(k-r+w)%2=0)(o:4∣d)(h:_TDP g k r w d)(j:4<=g)(ve:v=1->e=1)(t:g<=r)(n:2*g<=w+r\/2*g-i<=r)(q:5*g<=4*r\/2*g<=w+r)(wf:w<=r+i\/w=2*g+a-r)(wc:w<=2*r+i)(db:-8<=d)(s:64∣g)(x:8∣d)(y:8∣k-r+w){cash:ℤ}(f:0<=cash)(c:8*k-4*w-34-31*i<=cash) :
  0<=135*k+150*r-75*e-21*w-150*g+276*i-350*v+150*d+4*cash:=by
 rcases l with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩;have h2:=bn;have h4:=_t4 iv;have h6:=_t6 eu;have h8:=_t8 k0;have h9:=_t9 so;have h16:=_t16 h j;have h18:0<=g-64:=by omega
 have h20:0<=r-g:=by omega
 have h21:0<=w+r-2*g\/0<=r+i-2*g:=by lia
 have h25:0<=cash:=by clear*-f c;omega
 have h26:0<=cash-8*k+4*w+34+31*i:=by clear*-f c;omega
 by_contra! bad65
 have bad:0 <=-1-((135)*k+(150)*r+(-75)*e+(-21)*w+(-150)*g+(276)*i+(-350)*v+(150)*d+(4)*cash):=by clear*-bad65;omega
 obtain h21|h21:=h21
 .linarith only[bad,h16,h18,h2,h20,h21,h25,h26,h4,h6,h9]
 .linarith only[bad,h16,h18,h2,h21,h25,h26,h4,h6,h8,h9]
private lemma uCVO(p:Site i b v k r e w)(t:0<=a)(q:g%16=0)(te:(k-r+w)%2=0)(s:4∣d)(x:_TDP g k r w d)(y:4<=g)(l:v=1->e=1)(f:k=r-w)(m:v=1->2<=r)(h:g-d<=r+i)(db:-8<=d)(c:64∣g)(j:8∣d)(z:8∣k-r+w){cash:ℤ}(o:0<=cash)(n:8*k-4*w-34-31*i<=cash) :
  0<=135*k+150*r-75*e-21*w-150*g+276*i-350*v+150*d+4*cash:=by
 rcases p with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩;have h2:=bn;have h4:=_t4 iv;have h6:=_t6 eu;have h7:0<=r:=by clear*-rn;omega
 have h8:=_t8 k0;have h9:=_t9 so;have h22:0<=r+i-g+d:=by clear*-ii bn vn iv en eu er rn k0 so h f m c j l;omega
 have h23:0<=d+r+2*i-g-e:=by clear*-ii bn vn iv en eu er rn k0 so h f m c j l;omega
 have h25:0<=k+i-3*v:=by clear*-ii bn vn iv en eu er rn k0 so h f m c j l;omega
 have h30:0<=r-1\/0 <=-e:=by clear*-ii bn vn iv en eu er rn k0 so h f m c j l;omega
 have h34:0<=d-g\/0<=r-7:=by clear*-ii bn vn iv en eu er rn k0 so h f m c j l;omega
 have h36:0<=3*k+3*i-r-4*v-b:=by clear*-ii bn vn iv en eu er rn k0 so h f m c j l;omega
 have h37:0<=cash:=by clear*-o n;omega
 by_contra! bad65
 have bad:0 <=-1-((135)*k+(150)*r+(-75)*e+(-21)*w+(-150)*g+(276)*i+(-350)*v+(150)*d+(4)*cash):=by clear*-bad65;omega
 obtain h34|h34:=h34
 .obtain h30|h30:=h30
  .linarith only[bad,h2,h23,h25,h30,h34,h36,h37,h6,h9]
  .linarith only[bad,h2,h23,h25,h30,h34,h37,h7,h8,h9]
 .first | linarith | omega
private lemma uCVP(x:Site i b v k r e w)(f:0<=a)(y:g%16=0)(te:(k-r+w)%2=0)(l:4∣d)(q:_TDP g k r w d)(t:4<=g)(ve:v=1->e=1)(c:w=2*g+a-r)(wv:w<=2*r+i-4*v)(va:v=1->a=1)(wp:5*w<=4*g+4*r-2*e+5*i+2)(m:24*d < -g->(8*d=-g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w))) \/
   (16*d=-g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w))) \/
   (d=-2/\g<=40/\(k-r+w)%4=2))(db:-8<=d)(z:64∣g)(n:8∣d)(pt:8∣k-r+w){cash:ℤ}(p:0<=cash)(o:8*k-4*w-34-31*i<=cash) :
  0<=135*k+150*r-75*e-21*w-150*g+276*i-350*v+150*d+4*cash:=by
 rcases x with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩;have h2:=bn;have h3:=vn;have h4:=_t4 iv;have h5:=en;have h6:=_t6 eu;have h9:=_t9 so;have h10:=f;have h11:=_t11 er;have h16:=_t16 q t;have h17:0<=d+8:=by omega
 have h18:0<=g-64:=by omega
 have h20:0<=w-2*g-a+r/\0 <=-(w-2*g-a+r):=by omega
 have h21:0<=2*r+i-4*v-w:=by omega
 have h22:0<=4*g+4*r-2*e+5*i+2-5*w:=by omega
 have h25:0<=g+24*d\/0<=8*d+g/\0 <=-8*d-g/\0<=g-3*(g/3)-1\/0<=16*d+g/\0 <=-16*d-g/\0<=g-3*(g/3)-1:=by clear*-m n;lia
 have h26:0<=g+24*d\/0<=8*d+g-1\/0 <=-8*d-g-1\/0<=9*g-8*(k-r+w)\/0<=8*(k-r+w)-11*g:=by clear*-m n;omega
 have h31:0<=3*r-2*g-a+2*i-3*v-1\/0<=3*(g/3)-g:=by
  by_cases cap:0<=3*r-2*g-a+2*i-3*v-1
  .exact Or.inl cap
  have h:i=0/\v=0/\w=2*r:=by clear*-cap c wv ii vn;omega
  have j:a+e<=1:=by clear*-wp c h;omega
  have l:3*(r-e)=2*g+a-3*e:=by clear*-c h;omega
  have s:a=e:=by clear*-er l j f en;omega
  have ze:a=0/\e=0:=by clear*-s j f en;omega
  right
  clear*-ze c h;omega
 have h34:0<=cash:=by clear*-p o;omega
 by_contra! bad65
 have bad:0 <=-1-((135)*k+(150)*r+(-75)*e+(-21)*w+(-150)*g+(276)*i+(-350)*v+(150)*d+(4)*cash):=by clear*-bad65;omega
 obtain h25|h25|h25:=h25
 .first | linarith | omega
 .obtain h31|h31:=h31
  .obtain h26|h26|h26|h26|h26:=h26
   .linarith only[h18,h25,h26]
   .linarith only[h25,h26]
   .linarith only[h16,h26]
   .first | linarith | omega
   .obtain hh4|hh4:=lt_or_ge r 43
    .linarith only[h10,h18,h20,h21,h3,h4,hh4]
    .obtain hh5|hh5:=lt_or_ge k 46
     .obtain hh6|hh6:=lt_or_ge i 1
      .linarith only[bad,h16,h18,h20,h22,h26,h3,h31,h34,hh5,hh6]
      .obtain hh7|hh7:=lt_or_ge ((r-e)/2) 22
       .obtain hh8|hh8:=lt_or_ge k 45
        .linarith only[bad,h11,h16,h18,h22,h26,h34,h4,hh4,hh7,hh8]
        .linarith only[bad,h17,h22,h25,h34,h4,h6,hh4,hh6,hh8]
       .linarith only[bad,h11,h17,h22,h25,h26,h34,h4,h5,hh6,hh7]
     .first | linarith | omega
  .linarith only[h25,h31]
 .first | linarith | omega
lemma uCG6(ab:g=0->(i=1\/v=1)->e=0)(aa:g=0->r=1->w=1->k<=1)(ft:Frame j l i b v k r e w g a z u n D)(hj:4<=j)(hl:1<=l)(y:l+3<=j)(h:2<=l)(ad:l=3){cash:ℤ}(m:0<=cash)(d:8*k-4*w-34-31*i<=cash) :
  0<=135*k+150*r-75*e-21*w-150*g+276*i-350*v+150*((2:ℤ)^l*D)+4*cash:=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft;have c:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ hj) gd;have ae:g%8=0:=by omega
 have c:=Int.dvd_iff_emod_eq_zero.mp c;have z4:4∣z:=dvd_trans (show (2:ℤ)^2∣2^j from pow_dvd_pow _ (by omega)) zd
 have de:=upM j l g (2^l) u D z (k-r+w) (.inl y) rfl gd zd (by linarith only[ord]) lo
 have o:=de.2 h;have f:4∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^2∣2^l from pow_dvd_pow _ h) _
 have t:(k-r+w)%2=0:=by
  have he:(2:ℤ)∣2^l:=by simpa using pow_dvd_pow (2:ℤ) hl
  have hm: (2:ℤ)∣2^l*u:=dvd_mul_of_dvd_left he _;omega
 have p:64∣g:=dvd_trans (show (2:ℤ)^6∣2^j from pow_dvd_pow _ (by omega)) gd
 have zp:64∣z:=dvd_trans (show (2:ℤ)^6∣2^j from pow_dvd_pow _ (by omega)) zd
 have q:8∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^3∣2^l from pow_dvd_pow _ (by omega)) _
 have s:8∣k-r+w:=by
  have hu:8∣(2:ℤ)^l*u:=dvd_mul_of_dvd_left (show (2:ℤ)^3∣2^l from pow_dvd_pow _ (by omega)) _
  rw[ord] at hu;omega
 have db:-8<=(2:ℤ)^l*D:=by rw[ad];norm_num;omega
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 .exact uCVM st an c t f o g0 wi zero z3 zl (ab g0) (aa g0) db p q s m d
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 .exact uCVN st an c t f o ge ve gr far fd wf wc db p q s m d
 .exact uCVO st an c t f o ge ve kn vr lg db p q s m d
 have bl:24*((2:ℤ)^l*D) < -g->(8*((2:ℤ)^l*D)=-g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w))) \/
   (16*((2:ℤ)^l*D)=-g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w))) \/
   (((2:ℤ)^l*D)=-2/\g<=40/\(k-r+w)%4=2):=by
  intro ac;have x:=upK j l g (2^l) u D (by omega) (.inl y) rfl gd (by omega) lo ac
  rw[zz,zero_add] at ord;rw[ord] at x;rcases x with h|h|⟨h1,hg,h2⟩
  .exact Or.inl h
  .exact Or.inr (Or.inl h)
  .exact Or.inr (Or.inr ⟨h1,by omega,h2⟩)
 exact uCVP st an c t f o ge ve wm wv va wp bl db p q s m d
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTLongShort69
