import ProximityPrize.SubmissionBinaryLower.TZH4New66
import ProximityPrize.SubmissionBinaryLower.TerminalCompanion6407
set_option Elab.async false
set_option linter.all false
private abbrev _2{a b:Prop}(x:a)(y:b):=And.intro x y
private abbrev _q{a b c:Prop}(x:a)(y:b)(z:c):=And.intro x (And.intro y z)
private abbrev _8{a b c d e f g h:Prop}(x1:a)(x2:b)(x3:c)(x4:d)(x5:e)(x6:f)(x7:g)(x8:h):=And.intro (And.intro (And.intro x1 x2) (And.intro x3 x4)) (And.intro (And.intro x5 x6) (And.intro x7 x8))
private abbrev _6{a b c d e f g h i j k l m n o p:Prop}(x1:a)(x2:b)(x3:c)(x4:d)(x5:e)(x6:f)(x7:g)(x8:h)(q:i)(r:j)(s:k)(t:l)(v:m)(w:n)(x:o)(y:p):=_2 (_8 x1 x2 x3 x4 x5 x6 x7 x8) (_8 q r s t v w x y)
open ProximityPrize.SubmissionBinaryLower.CutSumF
private abbrev _cq383_0:_F:=(_p (_s (_s (_n 1) _v3) _v6))
private abbrev _cq383_1:_F:=(_p (_s (_a (_s (_s (_m 2 _v5) _v4) (_m 4 _v6)) (_m 3 _v3)) _v8))
private abbrev _cq383_2:_F:=(_p (_s (_n 1) _v2))
private abbrev _cq383_3:_F:=(_p (_a _v0 (_m 8 _v7)))
private abbrev _cq383_4:_F:=(_p (_a (_s (_s _v4 (_m 2 _v0)) _v9) _v1))
private abbrev _cq383_5:_F:=(_p (_g (_a (_s (_s _v4 (_m 2 _v0)) _v9) _v1)))
private abbrev _cq383_6:_F:=(_p (_s (_s (_a (_m 2 _v1) _v3) (_m 4 _v6)) _v4))
private abbrev _cq383_7:_F:=(_p (_s (_a (_a (_s (_a (_m 4 _v0) (_m 4 _v1)) (_m 2 _v2)) (_m 5 _v3)) (_n 2)) (_m 5 _v4)))
private abbrev _cq383_8:_F:=(_al (_p (_a _v0 (_m 24 _v7))) (_al (_bo (_p (_a (_m 8 _v7) _v0)) (_bo (_p (_s (_m (-8) _v7) _v0)) (_p (_s (_s _v0 (_m 3 _v10)) (_n 1))))) (_bo (_p (_a (_m 16 _v7) _v0)) (_bo (_p (_s (_m (-16) _v7) _v0)) (_p (_s (_s _v0 (_m 3 _v10)) (_n 1)))))))
private abbrev _cq383_9:_F:=(_al (_p (_a _v0 (_m 24 _v7))) (_al (_p (_s (_a (_m 8 _v7) _v0) (_n 1))) (_al (_p (_s (_s (_m (-8) _v7) _v0) (_n 1))) (_al (_p (_s (_m 9 _v0) (_m 8 (_a (_s _v5 _v1) _v4)))) (_p (_s (_m 8 (_a (_s _v5 _v1) _v4)) (_m 11 _v0)))))))
private abbrev _cq383_10:_F:=(_p (_s (_s _v1 _v2) (_m 2 _v11)))
private abbrev _cq383_11:_F:=(_p (_g (_s (_s _v1 _v2) (_m 2 _v11))))
private abbrev _cq383_12:_F:=(_al (_p (_s (_s (_a (_s (_s (_m 3 _v1) (_m 2 _v0)) _v9) (_m 2 _v3)) (_m 3 _v6)) (_n 1))) (_p (_s (_m 3 _v10) _v0)))
private abbrev _cq383_13:_F:=(_al (_p (_g _v6)) (_bo (_p (_s _v9 (_n 1))) (_p (_s (_n 1) _v9))))
private abbrev _cq383_14:_F:=(_p (_a _v5 _v3))
private abbrev _cq383_15:_F:=(_p (_a (_a (_a (_s _v12 (_m 8 _v5)) (_m 4 _v4)) (_n 34)) (_m 31 _v3)))
private abbrev _cq383_16:_F:=(_p (_s _v0 (_n 128)))
private abbrev _cq383_17:_F:=(_p (_s (_a _v5 _v3) (_m 3 _v6)))
private abbrev _cq383_18:_F:=(_p (_s (_s (_s (_a (_m 3 _v5) (_m 3 _v3)) _v1) (_m 4 _v6)) _v8))
private abbrev _cq383_19:_F:=(_p (_s (_s (_a (_a _v7 _v1) (_m 2 _v3)) _v0) _v2))
private abbrev _cq383_20:_F:=(_al (_p (_g _v3)) (_p (_g _v2)))
private abbrev _cq383_21:_F:=(_al (_p (_g _v6)) (_p (_g _v2)))
private abbrev _cq383_22:_F:=(_al (_p (_a (_s (_a _v7 _v5) _v1) _v4)) (_p (_s (_a (_s _v7 _v5) _v1) _v4)))
private abbrev _cq383_23:_F:=(_p (_s (_a (_a _v4 (_m 2 _v5)) (_m 3 _v3)) (_m 3 _v6)))
private abbrev _cq383_24:_F:=(_al (_p (_s (_a (_a _v7 _v1) (_m 2 _v3)) _v2)) (_p (_a (_a _v7 _v5) _v3)))
private abbrev _cq383_25:_F:=(_p (_s (_a (_a _v5 _v4) _v3) _v6))
private abbrev _cq383_26:_F:=(_al (_p (_g _v6)) (_p (_s _v1 (_n 2))))
private abbrev _cq383_27:_F:=(_al (_p (_g _v2)) (_al (_p (_s _v1 (_n 3))) (_p (_s (_n 1) _v1))))
private abbrev _cq383_28:_F:=(_al (_p (_s _v1 (_n 1))) (_p (_g _v2)))
private abbrev _cq383_29:_F:=(_al (_p (_s _v7 _v0)) (_p (_s _v1 (_n 15))))
private abbrev _cq383_30:_F:=(_p (_a (_s (_a _v1 _v3) _v0) _v7))
private abbrev _cq383_31:_F:=(_p (_s (_a (_s _v5 _v1) _v4) (_m 16 _v13)))
private abbrev _cq383_32:_F:=(_p (_g (_s (_a (_s _v5 _v1) _v4) (_m 16 _v13))))
private abbrev _cq383_33:_F:=(_p (_s (_a (_n 1) (_m 2 _v14)) _v9))
private abbrev _cq383_34:_F:=(_p (_s (_n (-1)) (_a (_a (_a (_a (_a (_a (_a (_m 11 _v5) (_m 11 _v1)) (_m (-19) _v2)) (_m (-2) _v4)) (_m (-11) _v0)) (_m 25 _v3)) (_m (-30) _v6)) (_m 11 _v7))))
private abbrev _cq383_35:_F:=(_p (_s (_n (-1)) (_a (_a (_a (_a (_a (_a (_a (_m 11 _v5) (_m 11 _v1)) (_m (-22) _v2)) (_m (-2) _v4)) (_m (-11) _v0)) (_m 23 _v3)) (_m (-28) _v6)) (_m 11 _v7))))
private abbrev _cq383_36:_F:=(_p (_s (_n (-1)) (_a (_a (_a (_a (_a (_a (_a (_m 152 _v5) (_m 152 _v1)) (_m (-304) _v2)) (_m (-28) _v4)) (_m (-152) _v0)) (_m 390 _v3)) (_m (-368) _v6)) (_m 152 _v7))))
private abbrev _cq383_37:_F:=(_al (_p (_g _v6)) (_bo (_p (_s _v1 (_n 2))) (_p (_g _v4))))
private abbrev _cq383_38:_F:=(_p (_s (_n (-1)) (_a (_a (_a (_a (_a (_a (_a (_m 57 _v5) (_m 57 _v1)) (_m (-15) _v2)) (_m (-11) _v4)) (_m (-57) _v0)) (_m 129 _v3)) (_m (-138) _v6)) (_m 57 _v7))))
private abbrev _cq383_39:_F:=(_al (_p (_a (_s _v7 _v0) _v1)) (_al (_p (_g _v3)) (_p (_s _v1 (_n 3)))))
private abbrev _cq383_40:_F:=(_p (_s (_n (-1)) (_a (_a (_a (_a (_a (_a (_a (_a (_m 19 _v5) (_m 21 _v1)) (_m 6 _v2)) (_m (-3) _v4)) (_m (-21) _v0)) (_m 38 _v3)) (_m (-49) _v6)) (_m 21 _v7)) (_m 1 _v12))))
section ProofsTLongDeep69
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
private lemma uCUG(s:Site i b v k r e w)(an:0<=a)(x:g%16=0)(j:(k-r+w)%2=0)(aa:4∣d)(dp:_TDP g k r w d)(p:g=0)(wi:w<=r+i)(m:w<0 -> -w<=k)(t:v=1->2<=r/\w<=0/\(w<0->1-w<=k))(zl:-(k-r+w)<=d\/k-r+w<=d)(f:(i=1\/v=1)->e=0)(l:r=1->w=1->k<=1)(db:-64<=d)(gp:512∣g)(pd:64∣d)(pt:64∣k-r+w) :
  0<=16*k+16*r-32*e-3*w-16*g+32*i-45*v+16*d:=by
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
private lemma uCUH(j:Site i b v k r e w)(o:0<=a)(l:g%16=0)(x:(k-r+w)%2=0)(n:4∣d)(f:_TDP g k r w d)(c:4<=g)(y:v=1->e=1)(q:g<=r)(m:2*g<=w+r\/2*g-i<=r)(p:5*g<=4*r\/2*g<=w+r)(z:w<=r+i\/w=2*g+a-r)(wc:w<=2*r+i)(db:-64<=d)(h:512∣g)(s:64∣d)(t:64∣k-r+w) :
  0<=16*k+16*r+6*e-3*w-16*g+32*i-45*v+16*d:=by
 rcases j with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩;have h0:=ii;have h2:=bn;have h4:=_t4 iv;have h5:=en;have h8:=_t8 k0;have h9:=_t9 so;have h16:=_t16 f c;have h18:0<=g-512:=by clear*-h c;omega
 have h20:0<=r-g:=by omega
 have h21:0<=w+r-2*g\/0<=r+i-2*g:=by lia
 by_contra! bad65
 have bad:0 <=-1-((16)*k+(16)*r+(6)*e+(-3)*w+(-16)*g+(32)*i+(-45)*v+(16)*d):=by clear*-bad65;omega
 obtain h21|h21:=h21
 .linarith only[bad,h0,h16,h18,h2,h20,h21,h4,h5,h9]
 .linarith only[bad,h0,h16,h18,h2,h21,h4,h5,h8,h9]
private lemma uCUI(n:Site i b v k r e w)(q:0<=a)(o:g%16=0)(y:(k-r+w)%2=0)(p:4∣d)(s:_TDP g k r w d)(t:4<=g)(l:v=1->e=1)(f:k=r-w)(m:v=1->2<=r)(h:g-d<=r+i)(db:-64<=d)(c:512∣g)(j:64∣d)(x:64∣k-r+w) :
  0<=16*k+16*r+6*e-3*w-16*g+32*i-45*v+16*d:=by
 rcases n with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩;have h0:=ii;have h2:=bn;have h4:=_t4 iv;have h5:=en;have h9:=_t9 so;have h22:0<=r+i-g+d:=by clear*-ii bn vn iv en eu er rn k0 so h f m c j l;omega
 have h24:0<=r-3*v:=by clear*-ii bn vn iv en eu er rn k0 so h f m c j l;omega
 have h25:0<=k+i-3*v:=by clear*-ii bn vn iv en eu er rn k0 so h f m c j l;omega
 have h34:0<=d-g\/0<=r-15:=by clear*-ii bn vn iv en eu er rn k0 so h f m c j l;omega
 have h36:0<=3*k+3*i-r-4*v-b:=by clear*-ii bn vn iv en eu er rn k0 so h f m c j l;omega
 by_contra! bad65
 have bad:0 <=-1-((16)*k+(16)*r+(6)*e+(-3)*w+(-16)*g+(32)*i+(-45)*v+(16)*d):=by clear*-bad65;omega
 obtain h34|h34:=h34
 .linarith only[bad,h2,h22,h24,h25,h34,h36,h5,h9]
 .linarith only[bad,h0,h2,h22,h34,h36,h4,h5,h9]
private lemma uCUJ(t:Site i b v k r e w)(f:0<=a)(x:g%16=0)(z:(k-r+w)%2=0)(l:4∣d)(p:_TDP g k r w d)(n:4<=g)(ve:v=1->e=1)(c:w=2*g+a-r)(wv:w<=2*r+i-4*v)(va:v=1->a=1)(wp:5*w<=4*g+4*r-2*e+5*i+2)(m:24*d < -g->(8*d=-g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w))) \/
   (16*d=-g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w))) \/
   (d=-2/\g<=40/\(k-r+w)%4=2))(db:-64<=d)(s:512∣g)(o:64∣d)(y:64∣k-r+w) :
  0<=16*k+16*r+6*e-3*w-16*g+32*i-45*v+16*d:=by
 rcases t with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩;have h0:=ii;have h2:=bn;have h4:=_t4 iv;have h5:=en;have h9:=_t9 so;have h10:=f;have h16:=_t16 p n;have h18:0<=g-512:=by clear*-s n;omega
 have h20:0<=w-2*g-a+r/\0 <=-(w-2*g-a+r):=by omega
 have h21:0<=2*r+i-4*v-w:=by omega
 have h22:0<=4*g+4*r-2*e+5*i+2-5*w:=by omega
 have h25:0<=g+24*d\/0<=8*d+g/\0 <=-8*d-g/\0<=g-3*(g/3)-1\/0<=16*d+g/\0 <=-16*d-g/\0<=g-3*(g/3)-1:=by clear*-m o;lia
 have h26:0<=g+24*d\/0<=8*d+g-1\/0 <=-8*d-g-1\/0<=9*g-8*(k-r+w)\/0<=8*(k-r+w)-11*g:=by clear*-m o;omega
 have h31:0<=3*r-2*g-a+2*i-3*v-1\/0<=3*(g/3)-g:=by
  by_cases cap:0<=3*r-2*g-a+2*i-3*v-1
  .exact Or.inl cap
  have h:i=0/\v=0/\w=2*r:=by clear*-cap c wv ii vn;lia
  have j:a+e<=1:=by clear*-wp c h;omega
  have l:3*(r-e)=2*g+a-3*e:=by clear*-c h;omega
  have q:a=e:=by clear*-er l j f en;omega
  have ze:a=0/\e=0:=by clear*-q j f en;omega
  right
  clear*-ze c h;omega
 by_contra! bad65
 have bad:0 <=-1-((16)*k+(16)*r+(6)*e+(-3)*w+(-16)*g+(32)*i+(-45)*v+(16)*d):=by clear*-bad65;omega
 exact _go 17 (_B 5 (_B 2 (_B 1 (_L g) (_L r)) (_B 3 (_L e) (_B 4 (_L i) (_L w)))) (_B 8 (_B 6 (_L k) (_B 7 (_L v) (_L d))) (_B 9 (_L b) (_B 10 (_L a) (_L (g/3)))))) (_B 9 (_B 4 (_B 2 (_B 1 (_L (_p (_s (_n (-1)) (_a (_a (_a (_a (_a (_a (_a (_m 16 _v5) (_m 16 _v1)) (_m 6 _v2)) (_m (-3) _v4)) (_m (-16) _v0)) (_m 32 _v3)) (_m (-45) _v6)) (_m 16 _v7))))) (_L (_p _v3))) (_B 3 (_L (_p _v9)) (_L _cq383_3))) (_B 6 (_B 5 (_L (_p (_s _v0 (_n 512)))) (_L (_p _v8))) (_B 7 (_L _cq383_4) (_B 8 (_L _cq383_5) (_L _cq383_6))))) (_B 13 (_B 11 (_B 10 (_L _cq383_7) (_L _cq383_8)) (_B 12 (_L _cq383_9) (_L _cq383_12))) (_B 15 (_B 14 (_L _cq383_0) (_L (_p _v2))) (_B 16 (_L _cq383_1) (_B 17 (_L _0) (_L _0)))))) (_J 10 (_V 11 0x1200a3f883860281425d420050828601200a146010050828292012400) (_J 10 (_J 12 (_J 11 (_V 3 0x10b03100204) (_J 11 (_Z 16 11) (_J 11 (_Z 3 11) (_J 11 (_V 11 0xcc0f780e540d0b0be806cc0505042803e80270011400) (_V 9 0x80e0b0c020b010903080b07020302010100))))) (_Z 17 12)) (_V 11 0x1200a3f883890281425d420050828601200a143010050828292012400))) 16 (_6 bad h0 h10 h16 h18 h2 h20.1 (_2 h20.2 h21) h22 h25 h26 h31 h4 h5 h9 (_2 _r0 _r0)) (by decide +kernel)
lemma uCGx(y:g=0->(i=1\/v=1)->e=0)(x:g=0->r=1->w=1->k<=1)(ft:Frame j l i b v k r e w g a z u n D)(hj:4<=j)(hl:1<=l)(t:l+3<=j)(h:2<=l)(ab:l=6) :
  0<=16*k+16*r-32*e-3*w-16*g+32*i-45*v+16*((2:ℤ)^l*D)+38*(if 0<g then e else 0):=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft;have c:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ hj) gd;have ac:g%8=0:=by omega
 have c:=Int.dvd_iff_emod_eq_zero.mp c;have z4:4∣z:=dvd_trans (show (2:ℤ)^2∣2^j from pow_dvd_pow _ (by omega)) zd
 have de:=upM j l g (2^l) u D z (k-r+w) (.inl t) rfl gd zd (by linarith only[ord]) lo
 have f:=de.2 h;have d:4∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^2∣2^l from pow_dvd_pow _ h) _
 have q:(k-r+w)%2=0:=by
  have he:(2:ℤ)∣2^l:=by simpa using pow_dvd_pow (2:ℤ) hl
  have hm: (2:ℤ)∣2^l*u:=dvd_mul_of_dvd_left he _;omega
 have m:512∣g:=dvd_trans (show (2:ℤ)^9∣2^j from pow_dvd_pow _ (by omega)) gd
 have zp:512∣z:=dvd_trans (show (2:ℤ)^9∣2^j from pow_dvd_pow _ (by omega)) zd
 have o:64∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^6∣2^l from pow_dvd_pow _ (by omega)) _
 have p:64∣k-r+w:=by
  have hu:64∣(2:ℤ)^l*u:=dvd_mul_of_dvd_left (show (2:ℤ)^6∣2^l from pow_dvd_pow _ (by omega)) _
  rw[ord] at hu;omega
 have db:-64<=(2:ℤ)^l*D:=by rw[ab];norm_num;omega
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 .rw[if_neg (by omega : ¬0<g),mul_zero,add_zero]
  exact uCUG st an c q d f g0 wi zero z3 zl (y g0) (x g0) db m o p
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 .have pay:=uCUH st an c q d f ge ve gr far fd wf wc db m o p
  rw[if_pos (by omega:0<g)]
  linarith only[pay]
 .have pay:=uCUI st an c q d f ge ve kn vr lg db m o p
  rw[if_pos (by omega:0<g)]
  linarith only[pay]
 have bl:24*((2:ℤ)^l*D) < -g->(8*((2:ℤ)^l*D)=-g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w))) \/
   (16*((2:ℤ)^l*D)=-g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w))) \/
   (((2:ℤ)^l*D)=-2/\g<=40/\(k-r+w)%4=2):=by
  intro aa;have s:=upK j l g (2^l) u D (by omega) (.inl t) rfl gd (by lia) lo aa
  rw[zz,zero_add] at ord;rw[ord] at s;rcases s with h|h|⟨h1,hg,h2⟩
  .exact Or.inl h
  .exact Or.inr (Or.inl h)
  .exact Or.inr (Or.inr ⟨h1,by omega,h2⟩)
 have pay:=uCUJ st an c q d f ge ve wm wv va wp bl db m o p;rw[if_pos (by omega:0<g)]
 linarith only[pay]
end ProximityPrize.SubmissionBinaryLower.T60
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 1800000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D d:ℤ}{j l:ℕ}
private lemma uCUe(s:Site i b v k r e w)(an:0<=a)(x:g%16=0)(j:(k-r+w)%2=0)(aa:4∣d)(dp:_TDP g k r w d)(p:g=0)(wi:w<=r+i)(m:w<0 -> -w<=k)(t:v=1->2<=r/\w<=0/\(w<0->1-w<=k))(zl:-(k-r+w)<=d\/k-r+w<=d)(f:(i=1\/v=1)->e=0)(l:r=1->w=1->k<=1)(db:-64<=d)(gp:512∣g)(pd:64∣d)(pt:64∣k-r+w) :
  0<=461*k+461*r-922*e-87*w-461*g+1185*i-1207*v+461*d:=by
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
    .lia
private lemma uCUf(j:Site i b v k r e w)(o:0<=a)(l:g%16=0)(x:(k-r+w)%2=0)(n:4∣d)(f:_TDP g k r w d)(c:4<=g)(y:v=1->e=1)(q:g<=r)(m:2*g<=w+r\/2*g-i<=r)(p:5*g<=4*r\/2*g<=w+r)(z:w<=r+i\/w=2*g+a-r)(wc:w<=2*r+i)(db:-64<=d)(h:512∣g)(s:64∣d)(t:64∣k-r+w) :
  0<=461*k+461*r-263*e-87*w-461*g+1185*i-1207*v+461*d:=by
 rcases j with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩;have h0:=ii;have h2:=bn;have h4:=_t4 iv;have h6:=_t6 eu;have h8:=_t8 k0;have h9:=_t9 so;have h16:=_t16 f c;have h18:0<=g-512:=by clear*-h c;omega
 have h20:0<=r-g:=by omega
 have h21:0<=w+r-2*g\/0<=r+i-2*g:=by omega
 by_contra! bad65
 have bad:0 <=-1-((461)*k+(461)*r+(-263)*e+(-87)*w+(-461)*g+(1185)*i+(-1207)*v+(461)*d):=by clear*-bad65;omega
 obtain h21|h21:=h21
 .linarith only[bad,h0,h16,h18,h2,h20,h21,h4,h6,h9]
 .linarith only[bad,h0,h16,h18,h2,h21,h4,h6,h8,h9]
private lemma uCUg(n:Site i b v k r e w)(q:0<=a)(o:g%16=0)(y:(k-r+w)%2=0)(p:4∣d)(s:_TDP g k r w d)(t:4<=g)(l:v=1->e=1)(f:k=r-w)(m:v=1->2<=r)(h:g-d<=r+i)(db:-64<=d)(c:512∣g)(j:64∣d)(x:64∣k-r+w) :
  0<=461*k+461*r-263*e-87*w-461*g+1185*i-1207*v+461*d:=by
 rcases n with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩;have h0:=ii;have h2:=bn;have h4:=_t4 iv;have h5:=en;have h8:=_t8 k0;have h9:=_t9 so;have h22:0<=r+i-g+d:=by clear*-ii bn vn iv en eu er rn k0 so h f m c j l;omega
 have h23:0<=d+r+2*i-g-e:=by clear*-ii bn vn iv en eu er rn k0 so h f m c j l;omega
 have h24:0<=r-3*v:=by clear*-ii bn vn iv en eu er rn k0 so h f m c j l;omega
 have h25:0<=k+i-3*v:=by clear*-ii bn vn iv en eu er rn k0 so h f m c j l;omega
 have h34:0<=d-g\/0<=r-15:=by clear*-ii bn vn iv en eu er rn k0 so h f m c j l;omega
 have h36:0<=3*k+3*i-r-4*v-b:=by clear*-ii bn vn iv en eu er rn k0 so h f m c j l;omega
 by_contra! bad65
 have bad:0 <=-1-((461)*k+(461)*r+(-263)*e+(-87)*w+(-461)*g+(1185)*i+(-1207)*v+(461)*d):=by clear*-bad65;omega
 obtain h34|h34:=h34
 .linarith only[bad,h2,h22,h23,h24,h25,h34,h8,h9]
 .linarith only[bad,h0,h2,h23,h34,h36,h4,h5,h9]
private lemma uCUh(t:Site i b v k r e w)(f:0<=a)(x:g%16=0)(z:(k-r+w)%2=0)(l:4∣d)(p:_TDP g k r w d)(n:4<=g)(ve:v=1->e=1)(c:w=2*g+a-r)(wv:w<=2*r+i-4*v)(va:v=1->a=1)(wp:5*w<=4*g+4*r-2*e+5*i+2)(m:24*d < -g->(8*d=-g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w))) \/
   (16*d=-g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w))) \/
   (d=-2/\g<=40/\(k-r+w)%4=2))(db:-64<=d)(s:512∣g)(o:64∣d)(y:64∣k-r+w) :
  0<=461*k+461*r-263*e-87*w-461*g+1185*i-1207*v+461*d:=by
 rcases t with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩;have h0:=ii;have h2:=bn;have h3:=vn;have h4:=_t4 iv;have h6:=_t6 eu;have h9:=_t9 so;have h10:=f;have h11:=_t11 er;have h16:=_t16 p n;have h17:0<=d+64:=by clear*-db;omega
 have h18:0<=g-512:=by clear*-s n;omega
 have h20:0<=w-2*g-a+r/\0 <=-(w-2*g-a+r):=by omega
 have h21:0<=2*r+i-4*v-w:=by omega
 have h22:0<=4*g+4*r-2*e+5*i+2-5*w:=by omega
 have h23:0 <=-v\/0<=a-1/\0<=1-a:=by lia
 have h25:0<=g+24*d\/0<=8*d+g/\0 <=-8*d-g/\0<=g-3*(g/3)-1\/0<=16*d+g/\0 <=-16*d-g/\0<=g-3*(g/3)-1:=by clear*-m o;lia
 have h26:0<=g+24*d\/0<=8*d+g-1\/0 <=-8*d-g-1\/0<=9*g-8*(k-r+w)\/0<=8*(k-r+w)-11*g:=by clear*-m o;omega
 have h31:0<=3*r-2*g-a+2*i-3*v-1\/0<=3*(g/3)-g:=by
  by_cases cap:0<=3*r-2*g-a+2*i-3*v-1
  .exact Or.inl cap
  have h:i=0/\v=0/\w=2*r:=by clear*-cap c wv ii vn;omega
  have j:a+e<=1:=by clear*-wp c h;omega
  have l:3*(r-e)=2*g+a-3*e:=by clear*-c h;omega
  have q:a=e:=by clear*-er l j f en;omega
  have ze:a=0/\e=0:=by clear*-q j f en;omega
  right
  clear*-ze c h;omega
 by_contra! bad65
 have bad:0 <=-1-((461)*k+(461)*r+(-263)*e+(-87)*w+(-461)*g+(1185)*i+(-1207)*v+(461)*d):=by clear*-bad65;omega
 exact _go 25 (_B 6 (_B 3 (_B 1 (_L g) (_B 2 (_L r) (_L e))) (_B 4 (_L i) (_B 5 (_L w) (_L k)))) (_B 9 (_B 7 (_L v) (_B 8 (_L d) (_L b))) (_B 10 (_L a) (_B 11 (_L (g/3)) (_L ((r-e)/2)))))) (_B 14 (_B 7 (_B 3 (_B 1 (_L (_p (_s (_n (-1)) (_a (_a (_a (_a (_a (_a (_a (_m 461 _v5) (_m 461 _v1)) (_m (-263) _v2)) (_m (-87) _v4)) (_m (-461) _v0)) (_m 1185 _v3)) (_m (-1207) _v6)) (_m 461 _v7))))) (_B 2 (_L (_p _v3)) (_L (_p _v9)))) (_B 5 (_B 4 (_L _cq383_10) (_L _cq383_11)) (_B 6 (_L _cq383_3) (_L (_p (_a _v7 (_n 64))))))) (_B 10 (_B 8 (_L (_p (_s _v0 (_n 512)))) (_B 9 (_L (_p _v8)) (_L _cq383_4))) (_B 12 (_B 11 (_L _cq383_5) (_L _cq383_6)) (_B 13 (_L _cq383_7) (_L _cq383_13))))) (_B 21 (_B 17 (_B 15 (_L _cq383_8) (_B 16 (_L _cq383_9) (_L (_p _v6)))) (_B 19 (_B 18 (_L _cq383_12) (_L _cq383_0)) (_B 20 (_L _cq383_2) (_L _cq383_1)))) (_B 24 (_B 22 (_L _0) (_B 23 (_L _0) (_L _0))) (_B 26 (_B 25 (_L _0) (_L _0)) (_B 27 (_L _0) (_L _0)))))) (_J 14 (_V 11 0x40d40a510df029305670a380cf828c140a0a2d327028940d40a2014c42874c9c0a099a302814800) (_J 14 (_J 17 (_J 15 (_V 3 0x10f03150207) (_J 15 (_Z 21 15) (_J 15 (_Z 5 15) (_J 15 (_V 11 0x24c029408380a4fe049fc3c29c028909300a20d01c07342850a700a0829c02810800) (_C 1 341 (_V 10 0x267029708380a4c4a1029111d40a40073428f11200a28198828701cd0a1405902820800) (_C 11 170 (_V 4 0x218011701130104) (_C 9 1 (_V 10 0x36a029931500a6096e029105670a3c2c6c29533600a2a104028618a80a0c8ea02811800) (_C 1 342 (_V 11 0x11d40a68059029910700a604a1029111d40a40073428f11200a28198828701cd0a1420e02830800) (_J 13 (_V 9 0x4b900a681b6029309010a3ca5f4295bc980a34448028c0193f00e198e202812800) (_Z 27 25)))))))))) (_Z 22 17)) (_V 11 0x81a80a521be029310350a3819f028c28140a2e64e028981a80a2013ec28799380a0b34602819000))) 21 (_6 bad (_2 h0 h10) (_2 h11.1 h11.2) (_2 h16 h17) h18 (_2 h2 h20.1) (_2 h20.2 h21) (_2 h22 h23) h25 (_2 h26 h3) (_2 h31 h4) (_2 h6 h9) _r0 (_2 _r0 _r0) (_2 _r0 _r0) (_2 _r0 _r0)) (by decide +kernel)
lemma uCGy(y:g=0->(i=1\/v=1)->e=0)(x:g=0->r=1->w=1->k<=1)(ft:Frame j l i b v k r e w g a z u n D)(hj:4<=j)(hl:1<=l)(t:l+3<=j)(h:2<=l)(ab:l=6) :
  0<=461*k+461*r-922*e-87*w-461*g+1185*i-1207*v+461*((2:ℤ)^l*D)+659*(if 0<g then e else 0):=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft;have c:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ hj) gd;have ac:g%8=0:=by omega
 have c:=Int.dvd_iff_emod_eq_zero.mp c;have z4:4∣z:=dvd_trans (show (2:ℤ)^2∣2^j from pow_dvd_pow _ (by omega)) zd
 have de:=upM j l g (2^l) u D z (k-r+w) (.inl t) rfl gd zd (by linarith only[ord]) lo
 have f:=de.2 h;have d:4∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^2∣2^l from pow_dvd_pow _ h) _
 have q:(k-r+w)%2=0:=by
  have he:(2:ℤ)∣2^l:=by simpa using pow_dvd_pow (2:ℤ) hl
  have hm: (2:ℤ)∣2^l*u:=dvd_mul_of_dvd_left he _;omega
 have m:512∣g:=dvd_trans (show (2:ℤ)^9∣2^j from pow_dvd_pow _ (by omega)) gd
 have zp:512∣z:=dvd_trans (show (2:ℤ)^9∣2^j from pow_dvd_pow _ (by omega)) zd
 have o:64∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^6∣2^l from pow_dvd_pow _ (by omega)) _
 have p:64∣k-r+w:=by
  have hu:64∣(2:ℤ)^l*u:=dvd_mul_of_dvd_left (show (2:ℤ)^6∣2^l from pow_dvd_pow _ (by omega)) _
  rw[ord] at hu;omega
 have db:-64<=(2:ℤ)^l*D:=by rw[ab];norm_num;omega
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 .rw[if_neg (by omega : ¬0<g),mul_zero,add_zero]
  exact uCUe st an c q d f g0 wi zero z3 zl (y g0) (x g0) db m o p
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 .have pay:=uCUf st an c q d f ge ve gr far fd wf wc db m o p
  rw[if_pos (by omega:0<g)]
  linarith only[pay]
 .have pay:=uCUg st an c q d f ge ve kn vr lg db m o p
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
 have pay:=uCUh st an c q d f ge ve wm wv va wp bl db m o p;rw[if_pos (by omega:0<g)]
 linarith only[pay]
end ProximityPrize.SubmissionBinaryLower.T60
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 1800000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D d:ℤ}{j l:ℕ}
private lemma uCU6(s:Site i b v k r e w)(z:0<=a)(x:g%16=0)(n:(k-r+w)%2=0)(y:4∣d)(dp:_TDP g k r w d)(p:g=0)(wi:w<=r+i)(c:w<0 -> -w<=k)(f:v=1->2<=r/\w<=0/\(w<0->1-w<=k))(zl:-(k-r+w)<=d\/k-r+w<=d)(o:(i=1\/v=1)->e=0)(t:r=1->w=1->k<=1)(db:-64<=d)(gp:512∣g)(pd:64∣d)(q:64∣k-r+w){cash:ℤ}(l:0<=cash)(j:8*k-4*w-34-31*i<=cash) :
  0<=23*k+30*r-53*e-2*w-30*g+64*i-43*v+30*d+1*cash:=by
 rcases s with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩;have m:i≠1/\v≠1\/e=0:=by by_cases h:i=1\/v=1;exact Or.inr (o h);push Not at h;exact Or.inl h
 have h0:=ii;have h2:=bn;have h3:=vn;have h4:=_t4 iv;have h6:=_t6 eu;have h8:=_t8 k0;have h9:=_t9 so;have h15:0<=k-r+w-64*((k-r+w)/64)/\0 <=-(k-r+w-64*((k-r+w)/64)):=by clear*-q;omega
 have h16:0<=d+64:=by clear*-db;omega
 have h17:0 <=-i\/0 <=-e:=by clear*-m ii iv vn;omega
 have h19:0 <=-v\/0 <=-e:=by clear*-m ii iv vn;omega
 have h20:0<=g/\0 <=-(g):=by clear*-p;omega
 have h21:0<=r+i-w:=by clear*-wi;omega
 have h25:0<=d+k-r+w\/0<=d-k+r-w:=by clear*-zl;omega
 have h26:0<=w+2*k+3*i-e:=by clear*-ii n er eu c k0;omega
 have h27:0<=w+2*k+3*i-3*v:=by clear*-ii vn iv f c k0 so bn;omega
 have h28:0<=r-e:=by clear*-er eu en rn;omega
 have h29:0<=r-2*v:=by clear*-iv ii vn f rn;omega
 have h30:0<=d+r+2*i-e\/0<=d+k+i:=by clear*-zl wi c ii n er eu k0;omega
 have h32:0<=k+w+i-v:=by clear*-ii k0 c f so bn vn iv;omega
 have h34:0<=cash:=by clear*-l j;omega
 have h35:0<=cash-8*k+4*w+34+31*i:=by clear*-l j;omega
 by_contra! bad65
 have bad:0 <=-1-((23)*k+(30)*r+(-53)*e+(-2)*w+(-30)*g+(64)*i+(-43)*v+(30)*d+(1)*cash):=by clear*-bad65;lia
 exact _go 18 (_B 8 (_B 4 (_B 2 (_B 1 (_L g) (_L r)) (_B 3 (_L e) (_L i))) (_B 6 (_B 5 (_L w) (_L k)) (_B 7 (_L v) (_L d)))) (_B 12 (_B 10 (_B 9 (_L b) (_L (0:ℤ))) (_B 11 (_L (0:ℤ)) (_L (0:ℤ)))) (_B 14 (_B 13 (_L cash) (_L (0:ℤ))) (_B 15 (_L (0:ℤ)) (_B 16 (_L (0:ℤ)) (_L ((k-r+w)/64))))))) (_B 14 (_B 7 (_B 3 (_B 1 (_L (_p (_s (_n (-1)) (_a (_a (_a (_a (_a (_a (_a (_a (_m 23 _v5) (_m 30 _v1)) (_m (-53) _v2)) (_m (-2) _v4)) (_m (-30) _v0)) (_m 64 _v3)) (_m (-43) _v6)) (_m 30 _v7)) (_m 1 _v12))))) (_B 2 (_L (_p _v3)) (_L (_p (_s (_a (_s _v5 _v1) _v4) (_m 64 _v16)))))) (_B 5 (_B 4 (_L (_p (_g (_s (_a (_s _v5 _v1) _v4) (_m 64 _v16))))) (_L (_p (_a _v7 (_n 64))))) (_B 6 (_L _cq383_20) (_L _cq383_21)))) (_B 10 (_B 8 (_L (_p _v8)) (_B 9 (_L (_p _v0)) (_L (_p (_g _v0))))) (_B 12 (_B 11 (_L (_p (_s (_a _v1 _v3) _v4))) (_L _cq383_22)) (_B 13 (_L (_p (_s (_a (_a _v4 (_m 2 _v5)) (_m 3 _v3)) _v2))) (_L _cq383_23))))) (_B 21 (_B 17 (_B 15 (_L (_p (_s _v1 _v2))) (_B 16 (_L (_p (_s _v1 (_m 2 _v6)))) (_L (_p _v6)))) (_B 19 (_B 18 (_L _cq383_24) (_L _cq383_25)) (_B 20 (_L (_p _v12)) (_L _cq383_15)))) (_B 25 (_B 23 (_B 22 (_L _cq383_0) (_L _cq383_2)) (_B 24 (_L _cq383_14) (_L _cq383_1))) (_B 27 (_B 26 (_L _0) (_L _0)) (_B 28 (_L _0) (_L _0)))))) (_J 11 (_J 6 (_C 5 63 (_J 5 (_C 16 0 (_C 4 0 (_V 10 0x646c070029a0113350e1e0b1e092b06070340010100) (_V 12 0x1b46c780029a35186a1602137e103c0b3c0935071f0578030200)) (_V 5 0x401a0119010a01050102)) (_C 16 0 (_V 11 0xe0029a02132b0f0d0e3c0b320a3c095d050e034e010200) (_V 11 0x801a08150214270f090e3c0b4a0a3c09610502020200))) (_V 10 0x4191d160114180e1b0b210a1e092b0603040100)) (_C 16 0 (_V 11 0xe0029902132b0f0d0e3c0b320a3c095d060e034e010200) (_V 11 0x801908150214270f090e3c0b4a0a3c09610602020200))) (_J 6 (_J 5 (_C 2 0 (_V 9 0x7c1903130912280d230c5a0b5a092a050300) (_C 5 2 (_C 5 0 (_V 7 0x41b011901180410010c01070605) (_J 17 (_V 9 0x191b191601131c11020b1e092b0608010100) (_C 16 (-1) (_V 11 0x10e0029c151a01dd0a5808501c4fd0480438291010e0a263c1804382830900) (_V 11 0x1c0029c191b191601131c0e1e0b1e092b061c0240010100)))) (_V 9 0x251a3516011418121e0b1e09130609010100))) (_V 9 0x2a17031333121a0d070c5a0b5a0998050300)) (_V 9 0x2a17031333121a0d070c5a0b5a0998060300))) 25 (_6 bad (_2 h0 h15.1) (_2 h15.2 h16) (_2 h17 h19) h2 (_2 h20.1 h20.2) (_2 h21 h25) (_2 h26 h27) h28 (_2 h29 h3) (_2 h30 h32) (_2 h34 h35) (_2 h4 h6) (_2 h8 h9) (_2 _r0 _r0) (_2 _r0 _r0)) (by decide +kernel)
private lemma uCU7(m:Site i b v k r e w)(q:0<=a)(n:g%16=0)(z:(k-r+w)%2=0)(p:4∣d)(j:_TDP g k r w d)(h:4<=g)(ve:v=1->e=1)(t:g<=r)(o:2*g<=w+r\/2*g-i<=r)(s:5*g<=4*r\/2*g<=w+r)(wf:w<=r+i\/w=2*g+a-r)(wc:w<=2*r+i)(db:-64<=d)(l:512∣g)(x:64∣d)(y:64∣k-r+w){cash:ℤ}(f:0<=cash)(c:8*k-4*w-34-31*i<=cash) :
  0<=23*k+30*r+24*e-2*w-30*g+64*i-43*v+30*d+1*cash:=by
 rcases m with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩;have h2:=bn;have h3:=vn;have h4:=_t4 iv;have h5:=en;have h8:=_t8 k0;have h9:=_t9 so;have h16:=_t16 j h;have h18:0<=g-512:=by clear*-l h;omega
 have h20:0<=r-g:=by omega
 have h21:0<=w+r-2*g\/0<=r+i-2*g:=by lia
 have h25:0<=cash:=by clear*-f c;omega
 have h26:0<=cash-8*k+4*w+34+31*i:=by clear*-f c;omega
 by_contra! bad65
 have bad:0 <=-1-((23)*k+(30)*r+(24)*e+(-2)*w+(-30)*g+(64)*i+(-43)*v+(30)*d+(1)*cash):=by clear*-bad65;omega
 obtain h21|h21:=h21
 .linarith only[bad,h16,h18,h2,h20,h21,h25,h26,h3,h5,h9]
 .linarith only[bad,h16,h18,h2,h21,h25,h26,h4,h5,h8,h9]
private lemma uCU8(p:Site i b v k r e w)(t:0<=a)(q:g%16=0)(te:(k-r+w)%2=0)(s:4∣d)(x:_TDP g k r w d)(y:4<=g)(l:v=1->e=1)(f:k=r-w)(m:v=1->2<=r)(h:g-d<=r+i)(db:-64<=d)(c:512∣g)(j:64∣d)(z:64∣k-r+w){cash:ℤ}(o:0<=cash)(n:8*k-4*w-34-31*i<=cash) :
  0<=23*k+30*r+24*e-2*w-30*g+64*i-43*v+30*d+1*cash:=by
 rcases p with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩;have h2:=bn;have h5:=en;have h8:=_t8 k0;have h9:=_t9 so;have h22:0<=r+i-g+d:=by clear*-ii bn vn iv en eu er rn k0 so h f m c j l;omega
 have h23:0<=d+r+2*i-g-e:=by clear*-ii bn vn iv en eu er rn k0 so h f m c j l;omega
 have h24:0<=r-3*v:=by clear*-ii bn vn iv en eu er rn k0 so h f m c j l;omega
 have h36:0<=3*k+3*i-r-4*v-b:=by clear*-ii bn vn iv en eu er rn k0 so h f m c j l;omega
 have h37:0<=cash:=by clear*-o n;omega
 by_contra! bad65
 have bad:0 <=-1-((23)*k+(30)*r+(24)*e+(-2)*w+(-30)*g+(64)*i+(-43)*v+(30)*d+(1)*cash):=by clear*-bad65;omega
 linarith only[bad,h2,h22,h23,h24,h36,h37,h5,h8,h9]
private lemma uCU9(p:Site i b v k r e w)(m:0<=a)(q:g%16=0)(x:(k-r+w)%2=0)(s:4∣d)(n:_TDP g k r w d)(j:4<=g)(z:v=1->e=1)(wm:w=2*g+a-r)(wv:w<=2*r+i-4*v)(y:v=1->a=1)(wp:5*w<=4*g+4*r-2*e+5*i+2)(h:24*d < -g->(8*d=-g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w))) \/
   (16*d=-g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w))) \/
   (d=-2/\g<=40/\(k-r+w)%4=2))(db:-64<=d)(o:512∣g)(l:64∣d)(t:64∣k-r+w){cash:ℤ}(f:0<=cash)(c:8*k-4*w-34-31*i<=cash) :
  0<=23*k+30*r+24*e-2*w-30*g+64*i-43*v+30*d+1*cash:=by
 rcases p with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩;have h2:=bn;have h3:=vn;have h4:=_t4 iv;have h5:=en;have h9:=_t9 so;have h10:=m;have h16:=_t16 n j;have h18:0<=g-512:=by clear*-o j;omega
 have h20:0<=w-2*g-a+r/\0 <=-(w-2*g-a+r):=by omega
 have h21:0<=2*r+i-4*v-w:=by omega
 have h22:0<=4*g+4*r-2*e+5*i+2-5*w:=by omega
 have h25:0<=g+24*d\/0<=8*d+g/\0 <=-8*d-g/\0<=g-3*(g/3)-1\/0<=16*d+g/\0 <=-16*d-g/\0<=g-3*(g/3)-1:=by clear*-h l;lia
 have h26:0<=g+24*d\/0<=8*d+g-1\/0 <=-8*d-g-1\/0<=9*g-8*(k-r+w)\/0<=8*(k-r+w)-11*g:=by clear*-h l;omega
 have h34:0<=cash:=by clear*-f c;omega
 have h35:0<=cash-8*k+4*w+34+31*i:=by clear*-f c;omega
 by_contra! bad65
 have bad:0 <=-1-((23)*k+(30)*r+(24)*e+(-2)*w+(-30)*g+(64)*i+(-43)*v+(30)*d+(1)*cash):=by clear*-bad65;omega
 exact _go 24 (_B 6 (_B 3 (_B 1 (_L g) (_B 2 (_L r) (_L e))) (_B 4 (_L i) (_B 5 (_L w) (_L k)))) (_B 9 (_B 7 (_L v) (_B 8 (_L d) (_L b))) (_B 11 (_B 10 (_L a) (_L (g/3))) (_B 12 (_L (0:ℤ)) (_L cash))))) (_B 9 (_B 4 (_B 2 (_B 1 (_L (_p (_s (_n (-1)) (_a (_a (_a (_a (_a (_a (_a (_a (_m 23 _v5) (_m 30 _v1)) (_m 24 _v2)) (_m (-2) _v4)) (_m (-30) _v0)) (_m 64 _v3)) (_m (-43) _v6)) (_m 30 _v7)) (_m 1 _v12))))) (_L (_p _v9))) (_B 3 (_L _cq383_3) (_L (_p (_s _v0 (_n 512)))))) (_B 6 (_B 5 (_L (_p _v8)) (_L _cq383_4)) (_B 7 (_L _cq383_5) (_B 8 (_L _cq383_6) (_L _cq383_7))))) (_B 14 (_B 11 (_B 10 (_L _cq383_8) (_L _cq383_9)) (_B 12 (_L (_p _v6)) (_B 13 (_L (_p _v12)) (_L _cq383_15)))) (_B 16 (_B 15 (_L _cq383_0) (_L (_p _v2))) (_B 17 (_L _cq383_1) (_B 18 (_L _0) (_L _0)))))) (_J 9 (_V 12 0x4fba0a42b2b028f028c0a340e0028c3ae40a2c1e3c2890dc60a21f9402854fba0a1022442837e500a041830280) (_J 9 (_J 10 (_V 3 0x10a03110203) (_J 10 (_Z 17 10) (_J 10 (_Z 2 10) (_J 10 (_V 12 0x2b00a400f0028f100d180c04080a2ca4280da028502b00a10640e58080da02812800) (_V 10 0xaa028f600e180d06280a2d7428d02009d028705035a021800))))) (_V 12 0x9f740a4005656038f05180a341c0028c75c80a2c5ab42891b8c0a23f2802859f740a10264c283fca00a043060280))) 17 (_6 bad h10 h16 h18 h2 h20.1 h20.2 (_2 h21 h22) h25 h26 h3 (_2 h34 h35) h4 h5 h9 (_2 _r0 _r0)) (by decide +kernel)
lemma uCGz(ab:g=0->(i=1\/v=1)->e=0)(aa:g=0->r=1->w=1->k<=1)(ft:Frame j l i b v k r e w g a z u n D)(hj:4<=j)(hl:1<=l)(y:l+3<=j)(h:2<=l)(ad:l=6){cash:ℤ}(m:0<=cash)(d:8*k-4*w-34-31*i<=cash) :
  0<=23*k+30*r-53*e-2*w-30*g+64*i-43*v+30*((2:ℤ)^l*D)+77*(if 0<g then e else 0)+1*cash:=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft;have c:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ hj) gd;have ae:g%8=0:=by omega
 have c:=Int.dvd_iff_emod_eq_zero.mp c;have z4:4∣z:=dvd_trans (show (2:ℤ)^2∣2^j from pow_dvd_pow _ (by omega)) zd
 have de:=upM j l g (2^l) u D z (k-r+w) (.inl y) rfl gd zd (by linarith only[ord]) lo
 have o:=de.2 h;have f:4∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^2∣2^l from pow_dvd_pow _ h) _
 have t:(k-r+w)%2=0:=by
  have he:(2:ℤ)∣2^l:=by simpa using pow_dvd_pow (2:ℤ) hl
  have hm: (2:ℤ)∣2^l*u:=dvd_mul_of_dvd_left he _;omega
 have p:512∣g:=dvd_trans (show (2:ℤ)^9∣2^j from pow_dvd_pow _ (by omega)) gd
 have zp:512∣z:=dvd_trans (show (2:ℤ)^9∣2^j from pow_dvd_pow _ (by omega)) zd
 have q:64∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^6∣2^l from pow_dvd_pow _ (by omega)) _
 have s:64∣k-r+w:=by
  have hu:64∣(2:ℤ)^l*u:=dvd_mul_of_dvd_left (show (2:ℤ)^6∣2^l from pow_dvd_pow _ (by omega)) _
  rw[ord] at hu;omega
 have db:-64<=(2:ℤ)^l*D:=by rw[ad];norm_num;omega
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 .rw[if_neg (by omega : ¬0<g),mul_zero,add_zero]
  exact uCU6 st an c t f o g0 wi zero z3 zl (ab g0) (aa g0) db p q s m d
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 .have pay:=uCU7 st an c t f o ge ve gr far fd wf wc db p q s m d
  rw[if_pos (by omega:0<g)]
  linarith only[pay]
 .have pay:=uCU8 st an c t f o ge ve kn vr lg db p q s m d
  rw[if_pos (by omega:0<g)]
  linarith only[pay]
 have bl:24*((2:ℤ)^l*D) < -g->(8*((2:ℤ)^l*D)=-g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w))) \/
   (16*((2:ℤ)^l*D)=-g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w))) \/
   (((2:ℤ)^l*D)=-2/\g<=40/\(k-r+w)%4=2):=by
  intro ac;have x:=upK j l g (2^l) u D (by omega) (.inl y) rfl gd (by omega) lo ac
  rw[zz,zero_add] at ord;rw[ord] at x;rcases x with h|h|⟨h1,hg,h2⟩
  .exact Or.inl h
  .exact Or.inr (Or.inl h)
  .exact Or.inr (Or.inr ⟨h1,by omega,h2⟩)
 have pay:=uCU9 st an c t f o ge ve wm wv va wp bl db p q s m d;rw[if_pos (by omega:0<g)]
 linarith only[pay]
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTLongDeep69
section ProofsTLongBroad69
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 1800000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D d:ℤ}{j l:ℕ}
private lemma uCUC(s:Site i b v k r e w)(an:0<=a)(aa:g%16=0)(l:(k-r+w)%2=0)(ab:4∣d)(dp:_TDP g k r w d)(p:g=0)(wi:w<=r+i)(j:w<0 -> -w<=k)(t:v=1->2<=r/\w<=0/\(w<0->1-w<=k))(zl:-(k-r+w)<=d\/k-r+w<=d)(f:(i=1\/v=1)->e=0)(m:r=1->w=1->k<=1)(gp:128∣g)(pd:16∣d)(pt:16∣k-r+w) :
  0<=11*k+11*r-19*e-2*w-11*g+25*i-30*v+11*d:=by
 rcases s with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have o: i=0->r=1->w<=0:=by
  intro q r0;clear*-q r0 wi m l so bn vn;omega
 clear*-ii bi bn vn iv en eu er rn k0 so l p wi j t zl f o;have c:i=0/\v=0\/e=0:=by omega
 clear f;subst g;rcases zl with y|y
 .rcases c with ⟨ii0,vv0⟩|e0
  .by_cases h:r=1 <;> lia
  .omega
 .by_cases h:w<0
  .have ep:e<=k+w:=by
    have x:=j h
    by_cases h0:k+w=0 <;> omega
   rcases c with ⟨ii0,vv0⟩|e0 <;> lia
  .rcases c with ⟨ii0,vv0⟩|e0
   .have he:e<=k:=by by_cases z:k=0 <;> omega
    lia
   .by_cases n:k<0
    .have pw:1<=w:=by omega
     lia
    .omega
private lemma uCUD(h:Site i b v k r e w)(n:0<=a)(j:g%16=0)(x:(k-r+w)%2=0)(m:4∣d)(c:_TDP g k r w d)(f:4<=g)(y:v=1->e=1)(q:g<=r)(l:2*g<=w+r\/2*g-i<=r)(o:5*g<=4*r\/2*g<=w+r)(z:w<=r+i\/w=2*g+a-r)(wc:w<=2*r+i)(p:128∣g)(s:16∣d)(t:16∣k-r+w) :
  0<=11*k+11*r-19*e-2*w-11*g+25*i-30*v+11*d:=by
 rcases h with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩;have h0:=ii;have h2:=bn;have h4:=_t4 iv;have h6:=_t6 eu;have h8:=_t8 k0;have h9:=_t9 so;have h16:=_t16 c f;have h17:0<=g-128:=by omega
 have h19:0<=r-g:=by omega
 have h20:0<=w+r-2*g\/0<=r+i-2*g:=by lia
 by_contra! bad65
 have bad:0 <=-1-((11)*k+(11)*r+(-19)*e+(-2)*w+(-11)*g+(25)*i+(-30)*v+(11)*d):=by clear*-bad65;omega
 obtain h20|h20:=h20
 .linarith only[bad,h0,h16,h17,h19,h2,h20,h4,h6,h9]
 .linarith only[bad,h0,h16,h17,h2,h20,h4,h6,h8,h9]
private lemma uCUE(n:Site i b v k r e w)(q:0<=a)(o:g%16=0)(y:(k-r+w)%2=0)(p:4∣d)(s:_TDP g k r w d)(t:4<=g)(l:v=1->e=1)(f:k=r-w)(m:v=1->2<=r)(h:g-d<=r+i)(c:128∣g)(j:16∣d)(x:16∣k-r+w) :
  0<=11*k+11*r-19*e-2*w-11*g+25*i-30*v+11*d:=by
 rcases n with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩;have h0:=ii;have h2:=bn;have h3:=vn;have h4:=_t4 iv;have h6:=_t6 eu;have h8:=_t8 k0;have h9:=_t9 so;have h19:0<=k-r+w/\0 <=-(k-r+w):=by clear*-ii bn vn iv en eu er rn k0 so h f m c j l;omega
 have h20:0 <=-v\/0<=r-2:=by clear*-ii bn vn iv en eu er rn k0 so h f m c j l;omega
 have h22:0<=d+r+2*i-g-e:=by clear*-ii bn vn iv en eu er rn k0 so h f m c j l;omega
 have h23:0<=r-3*v:=by clear*-ii bn vn iv en eu er rn k0 so h f m c j l;omega
 have h24:0<=k+i-3*v:=by clear*-ii bn vn iv en eu er rn k0 so h f m c j l;omega
 have h27:0 <=-e\/0<=r-3\/0<=1-r:=by clear*-ii bn vn iv en eu er rn k0 so h f m c j l;omega
 have h29:0<=r-1\/0 <=-e:=by clear*-ii bn vn iv en eu er rn k0 so h f m c j l;omega
 have h33:0<=d-g\/0<=r-15:=by clear*-ii bn vn iv en eu er rn k0 so h f m c j l;omega
 have h35:0<=3*k+3*i-r-4*v-b:=by clear*-ii bn vn iv en eu er rn k0 so h f m c j l;omega
 by_contra! bad65
 have bad:0 <=-1-((11)*k+(11)*r+(-19)*e+(-2)*w+(-11)*g+(25)*i+(-30)*v+(11)*d):=by clear*-bad65;omega
 exact _go 12 (_B 4 (_B 2 (_B 1 (_L g) (_L r)) (_B 3 (_L e) (_L i))) (_B 6 (_B 5 (_L w) (_L k)) (_B 7 (_L v) (_B 8 (_L d) (_L b))))) (_B 10 (_B 5 (_B 2 (_B 1 (_L _cq383_34) (_L (_p _v3))) (_B 3 (_L (_p (_a (_s _v5 _v1) _v4))) (_B 4 (_L (_p (_g (_a (_s _v5 _v1) _v4)))) (_L (_p _v8))))) (_B 7 (_B 6 (_L _cq383_26) (_L _cq383_19)) (_B 8 (_L (_p (_s _v1 (_m 3 _v6)))) (_B 9 (_L _cq383_17) (_L _cq383_27))))) (_B 15 (_B 12 (_B 11 (_L _cq383_28) (_L (_p _v6))) (_B 13 (_L _cq383_29) (_B 14 (_L _cq383_18) (_L _cq383_0)))) (_B 17 (_B 16 (_L _cq383_2) (_L _cq383_14)) (_B 18 (_L _cq383_1) (_B 19 (_L _0) (_L _0)))))) (_J 12 (_J 10 (_C 3 0 (_J 9 (_V 9 0x911370c360a5f092608090401033c010500) (_J 9 (_V 9 0x9115f0f370c36092608090401033c010500) (_J 5 (_C 5 0 (_V 6 0x3130312010d040b010a0104) (_V 8 0xd13080f02090b061e05020303010100)) (_Z 5 9)))) (_V 9 0x4a120611390f260e070d210c280a0d040300)) (_V 9 0x2110410010d050c0d0a0607060603040100)) (_V 9 0x611180f260e070d070c21060d0408010300)) 18 (_6 bad h0 h19.1 (_2 h19.2 h2) h20 h22 h23 (_2 h24 h27) h29 h3 h33 (_2 h35 h4) h6 h8 h9 (_2 _r0 _r0)) (by decide +kernel)
private lemma uCUF(s:Site i b v k r e w)(f:0<=a)(t:g%16=0)(z:(k-r+w)%2=0)(l:4∣d)(o:_TDP g k r w d)(q:4<=g)(ve:v=1->e=1)(c:w=2*g+a-r)(wv:w<=2*r+i-4*v)(va:v=1->a=1)(wp:5*w<=4*g+4*r-2*e+5*i+2)(m:24*d < -g->(8*d=-g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w))) \/
   (16*d=-g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w))) \/
   (d=-2/\g<=40/\(k-r+w)%4=2))(x:128∣g)(n:16∣d)(y:16∣k-r+w) :
  0<=11*k+11*r-19*e-2*w-11*g+25*i-30*v+11*d:=by
 rcases s with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩;have h0:=ii;have h2:=bn;have h4:=_t4 iv;have h6:=_t6 eu;have h9:=_t9 so;have h10:=f;have h16:=_t16 o q;have h17:0<=g-128:=by omega
 have h19:0<=w-2*g-a+r/\0 <=-(w-2*g-a+r):=by omega
 have h20:0<=2*r+i-4*v-w:=by omega
 have h21:0<=4*g+4*r-2*e+5*i+2-5*w:=by omega
 have h24:0<=g+24*d\/0<=8*d+g/\0 <=-8*d-g/\0<=g-3*(g/3)-1\/0<=16*d+g/\0 <=-16*d-g/\0<=g-3*(g/3)-1:=by clear*-m n;lia
 have h25:0<=g+24*d\/0<=8*d+g-1\/0 <=-8*d-g-1\/0<=9*g-8*(k-r+w)\/0<=8*(k-r+w)-11*g:=by clear*-m n;omega
 have h30:0<=3*r-2*g-a+2*i-3*v-1\/0<=3*(g/3)-g:=by
  by_cases cap:0<=3*r-2*g-a+2*i-3*v-1
  .exact Or.inl cap
  have h:i=0/\v=0/\w=2*r:=by clear*-cap c wv ii vn;omega
  have j:a+e<=1:=by clear*-wp c h;omega
  have l:3*(r-e)=2*g+a-3*e:=by clear*-c h;omega
  have p:a=e:=by clear*-er l j f en;omega
  have ze:a=0/\e=0:=by clear*-p j f en;omega
  right
  clear*-ze c h;omega
 by_contra! bad65
 have bad:0 <=-1-((11)*k+(11)*r+(-19)*e+(-2)*w+(-11)*g+(25)*i+(-30)*v+(11)*d):=by clear*-bad65;omega
 exact _go 15 (_B 5 (_B 2 (_B 1 (_L g) (_L r)) (_B 3 (_L e) (_B 4 (_L i) (_L w)))) (_B 8 (_B 6 (_L k) (_B 7 (_L v) (_L d))) (_B 9 (_L b) (_B 10 (_L a) (_L (g/3)))))) (_B 9 (_B 4 (_B 2 (_B 1 (_L _cq383_34) (_L (_p _v3))) (_B 3 (_L (_p _v9)) (_L _cq383_3))) (_B 6 (_B 5 (_L _cq383_16) (_L _cq383_4)) (_B 7 (_L _cq383_5) (_B 8 (_L (_p _v8)) (_L _cq383_6))))) (_B 13 (_B 11 (_B 10 (_L _cq383_7) (_L _cq383_8)) (_B 12 (_L _cq383_9) (_L _cq383_12))) (_B 15 (_B 14 (_L _cq383_0) (_L _cq383_2)) (_B 16 (_L _cq383_1) (_B 17 (_L _0) (_L _0)))))) (_J 12 (_J 11 (_V 11 0x2103c072028e300c0b0b0c08840760050d04900260011800) (_J 11 (_J 10 (_V 11 0x2103c072028e0c0d3c0c0b0a840754050d04900260011800) (_J 10 (_Z 16 11) (_V 11 0x1603c04c028e080d280c0b0a580738050504600240011000))) (_J 11 (_Z 3 11) (_J 11 (_V 11 0x380f980e100d030b3807400502040b03400230010800) (_V 10 0x6a028ed00c210b10091808d0060204210350011800))))) (_J 10 (_V 11 0x2103c070028e0b0a04093008840798050d04980288011800) (_J 10 (_Z 17 12) (_Z 17 12)))) 16 (_6 bad h0 h10 h16 h17 h19.1 h19.2 (_2 h2 h20) h21 h24 h25 h30 h4 h6 h9 (_2 _r0 _r0)) (by decide +kernel)
lemma uCGu(y:g=0->(i=1\/v=1)->e=0)(x:g=0->r=1->w=1->k<=1)(ft:Frame j l i b v k r e w g a z u n D)(hj:4<=j)(hl:1<=l)(t:l+3<=j)(h:2<=l)(ac:4<=l) :
  0<=11*k+11*r-19*e-2*w-11*g+25*i-30*v+11*((2:ℤ)^l*D):=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft;have c:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ hj) gd;have ab:g%8=0:=by omega
 have c:=Int.dvd_iff_emod_eq_zero.mp c;have z4:4∣z:=dvd_trans (show (2:ℤ)^2∣2^j from pow_dvd_pow _ (by omega)) zd
 have de:=upM j l g (2^l) u D z (k-r+w) (.inl t) rfl gd zd (by linarith only[ord]) lo
 have f:=de.2 h;have d:4∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^2∣2^l from pow_dvd_pow _ h) _
 have q:(k-r+w)%2=0:=by
  have he:(2:ℤ)∣2^l:=by simpa using pow_dvd_pow (2:ℤ) hl
  have hm: (2:ℤ)∣2^l*u:=dvd_mul_of_dvd_left he _;omega
 have m:128∣g:=dvd_trans (show (2:ℤ)^7∣2^j from pow_dvd_pow _ (by omega)) gd
 have zp:128∣z:=dvd_trans (show (2:ℤ)^7∣2^j from pow_dvd_pow _ (by omega)) zd
 have o:16∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^4∣2^l from pow_dvd_pow _ (by omega)) _
 have p:16∣k-r+w:=by
  have hu:16∣(2:ℤ)^l*u:=dvd_mul_of_dvd_left (show (2:ℤ)^4∣2^l from pow_dvd_pow _ (by omega)) _
  rw[ord] at hu;omega
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 .exact uCUC st an c q d f g0 wi zero z3 zl (y g0) (x g0) m o p
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 .exact uCUD st an c q d f ge ve gr far fd wf wc m o p
 .exact uCUE st an c q d f ge ve kn vr lg m o p
 have bl:24*((2:ℤ)^l*D) < -g->(8*((2:ℤ)^l*D)=-g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w))) \/
   (16*((2:ℤ)^l*D)=-g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w))) \/
   (((2:ℤ)^l*D)=-2/\g<=40/\(k-r+w)%4=2):=by
  intro aa;have s:=upK j l g (2^l) u D (by omega) (.inl t) rfl gd (by omega) lo aa
  rw[zz,zero_add] at ord;rw[ord] at s;rcases s with h|h|⟨h1,hg,h2⟩
  .exact Or.inl h
  .exact Or.inr (Or.inl h)
  .exact Or.inr (Or.inr ⟨h1,by omega,h2⟩)
 exact uCUF st an c q d f ge ve wm wv va wp bl m o p
end ProximityPrize.SubmissionBinaryLower.T60
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 1800000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D d:ℤ}{j l:ℕ}
private lemma uCUa(s:Site i b v k r e w)(an:0<=a)(aa:g%16=0)(l:(k-r+w)%2=0)(ab:4∣d)(dp:_TDP g k r w d)(p:g=0)(wi:w<=r+i)(j:w<0 -> -w<=k)(t:v=1->2<=r/\w<=0/\(w<0->1-w<=k))(zl:-(k-r+w)<=d\/k-r+w<=d)(f:(i=1\/v=1)->e=0)(m:r=1->w=1->k<=1)(gp:128∣g)(pd:16∣d)(pt:16∣k-r+w) :
  0<=11*k+11*r-22*e-2*w-11*g+23*i-28*v+11*d:=by
 rcases s with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have o: i=0->r=1->w<=0:=by
  intro q r0;clear*-q r0 wi m l so bn vn;omega
 clear*-ii bi bn vn iv en eu er rn k0 so l p wi j t zl f o;have c:i=0/\v=0\/e=0:=by omega
 clear f;subst g;rcases zl with y|y
 .rcases c with ⟨ii0,vv0⟩|e0
  .by_cases h:r=1 <;> lia
  .omega
 .by_cases h:w<0
  .have ep:e<=k+w:=by
    have x:=j h
    by_cases h0:k+w=0 <;> omega
   rcases c with ⟨ii0,vv0⟩|e0 <;> lia
  .rcases c with ⟨ii0,vv0⟩|e0
   .have he:e<=k:=by by_cases z:k=0 <;> omega
    omega
   .by_cases n:k<0
    .have pw:1<=w:=by omega
     lia
    .omega
private lemma uCUb(h:Site i b v k r e w)(n:0<=a)(j:g%16=0)(x:(k-r+w)%2=0)(m:4∣d)(c:_TDP g k r w d)(f:4<=g)(y:v=1->e=1)(q:g<=r)(l:2*g<=w+r\/2*g-i<=r)(o:5*g<=4*r\/2*g<=w+r)(z:w<=r+i\/w=2*g+a-r)(wc:w<=2*r+i)(p:128∣g)(s:16∣d)(t:16∣k-r+w) :
  0<=11*k+11*r-22*e-2*w-11*g+23*i-28*v+11*d:=by
 rcases h with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩;have h0:=ii;have h2:=bn;have h4:=_t4 iv;have h6:=_t6 eu;have h8:=_t8 k0;have h9:=_t9 so;have h16:=_t16 c f;have h17:0<=g-128:=by omega
 have h19:0<=r-g:=by omega
 have h20:0<=w+r-2*g\/0<=r+i-2*g:=by omega
 by_contra! bad65
 have bad:0 <=-1-((11)*k+(11)*r+(-22)*e+(-2)*w+(-11)*g+(23)*i+(-28)*v+(11)*d):=by clear*-bad65;omega
 obtain h20|h20:=h20
 .linarith only[bad,h0,h16,h17,h19,h2,h20,h4,h6,h9]
 .linarith only[bad,h0,h16,h17,h2,h20,h4,h6,h8,h9]
private lemma uCUc(n:Site i b v k r e w)(q:0<=a)(o:g%16=0)(y:(k-r+w)%2=0)(p:4∣d)(s:_TDP g k r w d)(t:4<=g)(l:v=1->e=1)(f:k=r-w)(m:v=1->2<=r)(h:g-d<=r+i)(c:128∣g)(j:16∣d)(x:16∣k-r+w) :
  0<=11*k+11*r-22*e-2*w-11*g+23*i-28*v+11*d:=by
 rcases n with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩;have h0:=ii;have h2:=bn;have h3:=vn;have h4:=_t4 iv;have h6:=_t6 eu;have h8:=_t8 k0;have h9:=_t9 so;have h19:0<=k-r+w/\0 <=-(k-r+w):=by clear*-ii bn vn iv en eu er rn k0 so h f m c j l;omega
 have h20:0 <=-v\/0<=r-2:=by clear*-ii bn vn iv en eu er rn k0 so h f m c j l;omega
 have h21:0<=r+i-g+d:=by clear*-ii bn vn iv en eu er rn k0 so h f m c j l;omega
 have h22:0<=d+r+2*i-g-e:=by clear*-ii bn vn iv en eu er rn k0 so h f m c j l;omega
 have h23:0<=r-3*v:=by clear*-ii bn vn iv en eu er rn k0 so h f m c j l;omega
 have h24:0<=k+i-3*v:=by clear*-ii bn vn iv en eu er rn k0 so h f m c j l;omega
 have h27:0 <=-e\/0<=r-3\/0<=1-r:=by clear*-ii bn vn iv en eu er rn k0 so h f m c j l;omega
 have h29:0<=r-1\/0 <=-e:=by clear*-ii bn vn iv en eu er rn k0 so h f m c j l;omega
 have h33:0<=d-g\/0<=r-15:=by clear*-ii bn vn iv en eu er rn k0 so h f m c j l;omega
 have h35:0<=3*k+3*i-r-4*v-b:=by clear*-ii bn vn iv en eu er rn k0 so h f m c j l;omega
 by_contra! bad65
 have bad:0 <=-1-((11)*k+(11)*r+(-22)*e+(-2)*w+(-11)*g+(23)*i+(-28)*v+(11)*d):=by clear*-bad65;omega
 exact _go 12 (_B 4 (_B 2 (_B 1 (_L g) (_L r)) (_B 3 (_L e) (_L i))) (_B 6 (_B 5 (_L w) (_L k)) (_B 7 (_L v) (_B 8 (_L d) (_L b))))) (_B 10 (_B 5 (_B 2 (_B 1 (_L _cq383_35) (_L (_p _v3))) (_B 3 (_L (_p (_a (_s _v5 _v1) _v4))) (_B 4 (_L (_p (_g (_a (_s _v5 _v1) _v4)))) (_L (_p _v8))))) (_B 7 (_B 6 (_L _cq383_26) (_L _cq383_30)) (_B 8 (_L _cq383_19) (_B 9 (_L (_p (_s _v1 (_m 3 _v6)))) (_L _cq383_17))))) (_B 15 (_B 12 (_B 11 (_L _cq383_27) (_L _cq383_28)) (_B 13 (_L (_p _v6)) (_B 14 (_L _cq383_29) (_L _cq383_18)))) (_B 18 (_B 16 (_L _cq383_0) (_B 17 (_L _cq383_2) (_L _cq383_14))) (_B 19 (_L _cq383_1) (_B 20 (_L _0) (_L _0)))))) (_J 13 (_J 11 (_C 3 0 (_J 10 (_V 9 0xa12010e370d380b6e0a20090b0432010500) (_J 10 (_V 9 0xa126e10010e370d380a20090b0432010500) (_C 5 0 (_V 6 0x3140313010e040c010b0104) (_J 5 (_V 8 0xd140b10020a0b071c05020301010100) (_Z 5 10))))) (_V 9 0x3e1306124210200f070e210d280b0d040300)) (_V 9 0xe122b11020e2a0d770b2c08230710040700)) (_V 9 0x6122510200f070e070d1d0704060d040300)) 19 (_6 bad h0 h19.1 (_2 h19.2 h2) h20 h21 h22 (_2 h23 h24) h27 h29 h3 (_2 h33 h35) h4 (_2 h6 h8) h9 (_2 _r0 _r0)) (by decide +kernel)
private lemma uCUd(t:Site i b v k r e w)(f:0<=a)(x:g%16=0)(z:(k-r+w)%2=0)(l:4∣d)(o:_TDP g k r w d)(q:4<=g)(ve:v=1->e=1)(c:w=2*g+a-r)(wv:w<=2*r+i-4*v)(va:v=1->a=1)(wp:5*w<=4*g+4*r-2*e+5*i+2)(m:24*d < -g->(8*d=-g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w))) \/
   (16*d=-g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w))) \/
   (d=-2/\g<=40/\(k-r+w)%4=2))(y:128∣g)(n:16∣d)(s:16∣k-r+w) :
  0<=11*k+11*r-22*e-2*w-11*g+23*i-28*v+11*d:=by
 rcases t with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩;have h0:=ii;have h2:=bn;have h3:=vn;have h4:=_t4 iv;have h6:=_t6 eu;have h9:=_t9 so;have h10:=f;have h11:=_t11 er;have h15:0<=k-r+w-16*((k-r+w)/16)/\0 <=-(k-r+w-16*((k-r+w)/16)):=by clear*-s;omega
 have h16:=_t16 o q;have h17:0<=g-128:=by omega
 have h19:0<=w-2*g-a+r/\0 <=-(w-2*g-a+r):=by omega
 have h20:0<=2*r+i-4*v-w:=by omega
 have h21:0<=4*g+4*r-2*e+5*i+2-5*w:=by omega
 have h24:0<=g+24*d\/0<=8*d+g/\0 <=-8*d-g/\0<=g-3*(g/3)-1\/0<=16*d+g/\0 <=-16*d-g/\0<=g-3*(g/3)-1:=by clear*-m n;lia
 have h25:0<=g+24*d\/0<=8*d+g-1\/0 <=-8*d-g-1\/0<=9*g-8*(k-r+w)\/0<=8*(k-r+w)-11*g:=by clear*-m n;omega
 have h30:0<=3*r-2*g-a+2*i-3*v-1\/0<=3*(g/3)-g:=by
  by_cases cap:0<=3*r-2*g-a+2*i-3*v-1
  .exact Or.inl cap
  have h:i=0/\v=0/\w=2*r:=by clear*-cap c wv ii vn;omega
  have j:a+e<=1:=by clear*-wp c h;omega
  have l:3*(r-e)=2*g+a-3*e:=by clear*-c h;omega
  have p:a=e:=by clear*-er l j f en;omega
  have ze:a=0/\e=0:=by clear*-p j f en;omega
  right
  clear*-ze c h;omega
 by_contra! bad65
 have bad:0 <=-1-((11)*k+(11)*r+(-22)*e+(-2)*w+(-11)*g+(23)*i+(-28)*v+(11)*d):=by clear*-bad65;omega
 exact _go 19 (_B 7 (_B 3 (_B 1 (_L g) (_B 2 (_L r) (_L e))) (_B 5 (_B 4 (_L i) (_L w)) (_B 6 (_L k) (_L v)))) (_B 10 (_B 8 (_L d) (_B 9 (_L b) (_L a))) (_B 12 (_B 11 (_L (g/3)) (_L ((r-e)/2))) (_B 13 (_L (0:ℤ)) (_L ((k-r+w)/16)))))) (_B 12 (_B 6 (_B 3 (_B 1 (_L _cq383_35) (_B 2 (_L (_p _v3)) (_L (_p _v9)))) (_B 4 (_L _cq383_10) (_B 5 (_L _cq383_11) (_L _cq383_31)))) (_B 9 (_B 7 (_L _cq383_32) (_B 8 (_L _cq383_3) (_L _cq383_16))) (_B 10 (_L _cq383_4) (_B 11 (_L _cq383_5) (_L (_p _v8)))))) (_B 18 (_B 15 (_B 13 (_L _cq383_6) (_B 14 (_L _cq383_7) (_L _cq383_8))) (_B 16 (_L _cq383_9) (_B 17 (_L (_p _v6)) (_L _cq383_12)))) (_B 21 (_B 19 (_L _cq383_0) (_B 20 (_L _cq383_2) (_L _cq383_1))) (_B 23 (_B 22 (_L _0) (_L _0)) (_B 24 (_L _0) (_L _0)))))) (_J 17 (_J 15 (_V 11 0x21050082029330110b0f040d840b68090d08980228011800) (_J 15 (_J 14 (_V 11 0x21050082029330110b0e040d840b68090d08980228011800) (_J 14 (_Z 21 15) (_V 11 0x160500580293281118100b0e580b38090508600218011000))) (_J 15 (_Z 7 15) (_J 15 (_V 10 0x3814b013030f380b400902080b07400210010800) (_C 11 42 (_V 11 0x4015d013501170100b0f180c500a16080b0720040800) (_C 6 0 (_C 5 91 (_V 10 0xa4029704c00a58160029560129f0f01080a350031341c0b002833800) (_C 13 11 (_V 11 0x16002986817e01690156813090f0b0758064803b8010800) (_V 11 0x1000a60554029309f80a44042029001690a3ec03427e028a016b0a1c401560040420280))) (_V 10 0x605807c0293e811210f100de80a0208210708011800))))))) (_J 14 (_V 11 0x2105008002930b0e080d240c840ba0090d08a00250011800) (_J 14 (_Z 22 17) (_Z 22 17)))) 21 (_6 bad (_2 h0 h10) h11.1 (_2 h11.2 h15.1) h15.2 (_2 h16 h17) h19.1 (_2 h19.2 h2) h20 (_2 h21 h24) h25 (_2 h3 h30) h4 (_2 h6 h9) (_2 _r0 _r0) (_2 _r0 _r0)) (by decide +kernel)
lemma uCGv(y:g=0->(i=1\/v=1)->e=0)(x:g=0->r=1->w=1->k<=1)(ft:Frame j l i b v k r e w g a z u n D)(hj:4<=j)(hl:1<=l)(t:l+3<=j)(h:2<=l)(ac:4<=l) :
  0<=11*k+11*r-22*e-2*w-11*g+23*i-28*v+11*((2:ℤ)^l*D):=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft;have c:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ hj) gd;have ab:g%8=0:=by omega
 have c:=Int.dvd_iff_emod_eq_zero.mp c;have z4:4∣z:=dvd_trans (show (2:ℤ)^2∣2^j from pow_dvd_pow _ (by omega)) zd
 have de:=upM j l g (2^l) u D z (k-r+w) (.inl t) rfl gd zd (by linarith only[ord]) lo
 have f:=de.2 h;have d:4∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^2∣2^l from pow_dvd_pow _ h) _
 have q:(k-r+w)%2=0:=by
  have he:(2:ℤ)∣2^l:=by simpa using pow_dvd_pow (2:ℤ) hl
  have hm: (2:ℤ)∣2^l*u:=dvd_mul_of_dvd_left he _;omega
 have m:128∣g:=dvd_trans (show (2:ℤ)^7∣2^j from pow_dvd_pow _ (by omega)) gd
 have zp:128∣z:=dvd_trans (show (2:ℤ)^7∣2^j from pow_dvd_pow _ (by omega)) zd
 have o:16∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^4∣2^l from pow_dvd_pow _ (by omega)) _
 have p:16∣k-r+w:=by
  have hu:16∣(2:ℤ)^l*u:=dvd_mul_of_dvd_left (show (2:ℤ)^4∣2^l from pow_dvd_pow _ (by omega)) _
  rw[ord] at hu;omega
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 .exact uCUa st an c q d f g0 wi zero z3 zl (y g0) (x g0) m o p
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 .exact uCUb st an c q d f ge ve gr far fd wf wc m o p
 .exact uCUc st an c q d f ge ve kn vr lg m o p
 have bl:24*((2:ℤ)^l*D) < -g->(8*((2:ℤ)^l*D)=-g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w))) \/
   (16*((2:ℤ)^l*D)=-g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w))) \/
   (((2:ℤ)^l*D)=-2/\g<=40/\(k-r+w)%4=2):=by
  intro aa;have s:=upK j l g (2^l) u D (by omega) (.inl t) rfl gd (by omega) lo aa
  rw[zz,zero_add] at ord;rw[ord] at s;rcases s with h|h|⟨h1,hg,h2⟩
  .exact Or.inl h
  .exact Or.inr (Or.inl h)
  .exact Or.inr (Or.inr ⟨h1,by omega,h2⟩)
 exact uCUd st an c q d f ge ve wm wv va wp bl m o p
end ProximityPrize.SubmissionBinaryLower.T60
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 1800000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D d:ℤ}{j l:ℕ}
private lemma uCU2(s:Site i b v k r e w)(an:0<=a)(aa:g%16=0)(l:(k-r+w)%2=0)(ab:4∣d)(dp:_TDP g k r w d)(p:g=0)(wi:w<=r+i)(j:w<0 -> -w<=k)(t:v=1->2<=r/\w<=0/\(w<0->1-w<=k))(zl:-(k-r+w)<=d\/k-r+w<=d)(f:(i=1\/v=1)->e=0)(m:r=1->w=1->k<=1)(gp:128∣g)(pd:16∣d)(pt:16∣k-r+w) :
  0<=152*k+152*r-304*e-28*w-152*g+390*i-368*v+152*d:=by
 rcases s with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have o: i=0->r=1->w<=0:=by
  intro q r0;clear*-q r0 wi m l so bn vn;omega
 clear*-ii bi bn vn iv en eu er rn k0 so l p wi j t zl f o;have c:i=0/\v=0\/e=0:=by omega
 clear f;subst g;rcases zl with y|y
 .rcases c with ⟨ii0,vv0⟩|e0
  .by_cases h:r=1 <;> lia
  .omega
 .by_cases h:w<0
  .have ep:e<=k+w:=by
    have x:=j h
    by_cases h0:k+w=0 <;> omega
   rcases c with ⟨ii0,vv0⟩|e0 <;> lia
  .rcases c with ⟨ii0,vv0⟩|e0
   .have he:e<=k:=by by_cases z:k=0 <;> omega
    omega
   .by_cases n:k<0
    .have pw:1<=w:=by omega
     lia
    .omega
private lemma uCU3(h:Site i b v k r e w)(n:0<=a)(j:g%16=0)(x:(k-r+w)%2=0)(m:4∣d)(c:_TDP g k r w d)(f:4<=g)(y:v=1->e=1)(q:g<=r)(l:2*g<=w+r\/2*g-i<=r)(o:5*g<=4*r\/2*g<=w+r)(z:w<=r+i\/w=2*g+a-r)(wc:w<=2*r+i)(p:128∣g)(s:16∣d)(t:16∣k-r+w) :
  0<=152*k+152*r-304*e-28*w-152*g+390*i-368*v+152*d:=by
 rcases h with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩;have h0:=ii;have h2:=bn;have h4:=_t4 iv;have h6:=_t6 eu;have h8:=_t8 k0;have h9:=_t9 so;have h16:=_t16 c f;have h17:0<=g-128:=by omega
 have h19:0<=r-g:=by omega
 have h20:0<=w+r-2*g\/0<=r+i-2*g:=by omega
 by_contra! bad65
 have bad:0 <=-1-((152)*k+(152)*r+(-304)*e+(-28)*w+(-152)*g+(390)*i+(-368)*v+(152)*d):=by clear*-bad65;omega
 obtain h20|h20:=h20
 .linarith only[bad,h0,h16,h17,h19,h2,h20,h4,h6,h9]
 .linarith only[bad,h0,h16,h17,h2,h20,h4,h6,h8,h9]
private lemma uCU4(n:Site i b v k r e w)(q:0<=a)(o:g%16=0)(y:(k-r+w)%2=0)(p:4∣d)(s:_TDP g k r w d)(t:4<=g)(l:v=1->e=1)(f:k=r-w)(m:v=1->2<=r)(h:g-d<=r+i)(c:128∣g)(j:16∣d)(x:16∣k-r+w) :
  0<=152*k+152*r-304*e-28*w-152*g+390*i-368*v+152*d:=by
 rcases n with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩;have h0:=ii;have h2:=bn;have h3:=vn;have h4:=_t4 iv;have h6:=_t6 eu;have h8:=_t8 k0;have h9:=_t9 so;have h19:0<=k-r+w/\0 <=-(k-r+w):=by clear*-ii bn vn iv en eu er rn k0 so h f m c j l;omega
 have h20:0 <=-v\/0<=r-2:=by clear*-ii bn vn iv en eu er rn k0 so h f m c j l;omega
 have h22:0<=d+r+2*i-g-e:=by clear*-ii bn vn iv en eu er rn k0 so h f m c j l;omega
 have h23:0<=r-3*v:=by clear*-ii bn vn iv en eu er rn k0 so h f m c j l;omega
 have h24:0<=k+i-3*v:=by clear*-ii bn vn iv en eu er rn k0 so h f m c j l;omega
 have h27:0 <=-e\/0<=r-3\/0<=1-r:=by clear*-ii bn vn iv en eu er rn k0 so h f m c j l;omega
 have h29:0<=r-1\/0 <=-e:=by clear*-ii bn vn iv en eu er rn k0 so h f m c j l;omega
 have h33:0<=d-g\/0<=r-15:=by clear*-ii bn vn iv en eu er rn k0 so h f m c j l;omega
 have h35:0<=3*k+3*i-r-4*v-b:=by clear*-ii bn vn iv en eu er rn k0 so h f m c j l;omega
 by_contra! bad65
 have bad:0 <=-1-((152)*k+(152)*r+(-304)*e+(-28)*w+(-152)*g+(390)*i+(-368)*v+(152)*d):=by clear*-bad65;omega
 exact _go 16 (_B 4 (_B 2 (_B 1 (_L g) (_L r)) (_B 3 (_L e) (_L i))) (_B 6 (_B 5 (_L w) (_L k)) (_B 7 (_L v) (_B 8 (_L d) (_L b))))) (_B 10 (_B 5 (_B 2 (_B 1 (_L _cq383_36) (_L (_p _v3))) (_B 3 (_L (_p (_a (_s _v5 _v1) _v4))) (_B 4 (_L (_p (_g (_a (_s _v5 _v1) _v4)))) (_L (_p _v8))))) (_B 7 (_B 6 (_L _cq383_26) (_L _cq383_19)) (_B 8 (_L (_p (_s _v1 (_m 3 _v6)))) (_B 9 (_L _cq383_17) (_L _cq383_27))))) (_B 15 (_B 12 (_B 11 (_L _cq383_28) (_L (_p _v6))) (_B 13 (_L _cq383_29) (_B 14 (_L _cq383_18) (_L _cq383_0)))) (_B 17 (_B 16 (_L _cq383_2) (_L _cq383_14)) (_B 18 (_L _cq383_1) (_B 19 (_L _0) (_L _0)))))) (_J 12 (_J 10 (_C 3 0 (_J 9 (_V 9 0x2304480340be028c03180a2817c028901800a22b01010682810500) (_J 9 (_V 9 0x2304417c028f200d02f80a300c6028901800a22b01010682810500) (_C 5 0 (_V 6 0x3130312010d040b010a0104) (_J 5 (_V 8 0x2d04e603c7026601805c02851c0356010100) (_Z 5 9))))) (_V 9 0x1520a48704404c028f800e200d980cb80a3c040100)) (_V 9 0xc41101470a41cc34052428c05710a2806f028702df0a1804dc2840700)) (_V 9 0x1c11980f800e200d200c98063c0422010100)) 18 (_6 bad h0 h19.1 (_2 h19.2 h2) h20 h22 h23 (_2 h24 h27) h29 h3 h33 (_2 h35 h4) h6 h8 h9 (_2 _r0 _r0)) (by decide +kernel)
private lemma uCU5(t:Site i b v k r e w)(f:0<=a)(x:g%16=0)(z:(k-r+w)%2=0)(l:4∣d)(p:_TDP g k r w d)(n:4<=g)(ve:v=1->e=1)(c:w=2*g+a-r)(wv:w<=2*r+i-4*v)(va:v=1->a=1)(wp:5*w<=4*g+4*r-2*e+5*i+2)(m:24*d < -g->(8*d=-g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w))) \/
   (16*d=-g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w))) \/
   (d=-2/\g<=40/\(k-r+w)%4=2))(s:128∣g)(o:16∣d)(y:16∣k-r+w) :
  0<=152*k+152*r-304*e-28*w-152*g+390*i-368*v+152*d:=by
 rcases t with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩;have h0:=ii;have h2:=bn;have h3:=vn;have h4:=_t4 iv;have h6:=_t6 eu;have h9:=_t9 so;have h10:=f;have h11:=_t11 er;have h13:0<=g-128*(g/128)/\0 <=-(g-128*(g/128)):=by clear*-s n;omega
 have h16:=_t16 p n;have h17:0<=g-128:=by omega
 have h19:0<=w-2*g-a+r/\0 <=-(w-2*g-a+r):=by omega
 have h20:0<=2*r+i-4*v-w:=by omega
 have h21:0<=4*g+4*r-2*e+5*i+2-5*w:=by omega
 have h22:0 <=-v\/0<=a-1/\0<=1-a:=by lia
 have h23:0<=g-3*(g/3)/\0<=2-g+3*(g/3):=by omega
 have h24:0<=g+24*d\/0<=8*d+g/\0 <=-8*d-g/\0<=g-3*(g/3)-1\/0<=16*d+g/\0 <=-16*d-g/\0<=g-3*(g/3)-1:=by clear*-m o;lia
 have h25:0<=g+24*d\/0<=8*d+g-1\/0 <=-8*d-g-1\/0<=9*g-8*(k-r+w)\/0<=8*(k-r+w)-11*g:=by clear*-m o;omega
 have h30:0<=3*r-2*g-a+2*i-3*v-1\/0<=3*(g/3)-g:=by
  by_cases cap:0<=3*r-2*g-a+2*i-3*v-1
  .exact Or.inl cap
  have h:i=0/\v=0/\w=2*r:=by clear*-cap c wv ii vn;omega
  have j:a+e<=1:=by clear*-wp c h;omega
  have l:3*(r-e)=2*g+a-3*e:=by clear*-c h;omega
  have q:a=e:=by clear*-er l j f en;omega
  have ze:a=0/\e=0:=by clear*-q j f en;omega
  right
  clear*-ze c h;omega
 by_contra! bad65
 have bad:0 <=-1-((152)*k+(152)*r+(-304)*e+(-28)*w+(-152)*g+(390)*i+(-368)*v+(152)*d):=by clear*-bad65;omega
 exact _go 19 (_B 9 (_B 4 (_B 2 (_B 1 (_L g) (_L r)) (_B 3 (_L e) (_L i))) (_B 6 (_B 5 (_L w) (_L k)) (_B 7 (_L v) (_B 8 (_L d) (_L b))))) (_B 13 (_B 11 (_B 10 (_L a) (_L (g/3))) (_B 12 (_L ((r-e)/2)) (_L (0:ℤ)))) (_B 15 (_B 14 (_L (0:ℤ)) (_L (0:ℤ))) (_B 16 (_L (0:ℤ)) (_B 17 (_L (0:ℤ)) (_L (g/128))))))) (_B 15 (_B 7 (_B 3 (_B 1 (_L _cq383_36) (_B 2 (_L (_p _v3)) (_L (_p _v9)))) (_B 5 (_B 4 (_L _cq383_10) (_L _cq383_11)) (_B 6 (_L (_p (_s _v0 (_m 128 _v17)))) (_L (_p (_g (_s _v0 (_m 128 _v17)))))))) (_B 11 (_B 9 (_B 8 (_L _cq383_3) (_L _cq383_16)) (_B 10 (_L _cq383_4) (_L _cq383_5))) (_B 13 (_B 12 (_L (_p _v8)) (_L _cq383_6)) (_B 14 (_L _cq383_7) (_L _cq383_13))))) (_B 23 (_B 19 (_B 17 (_B 16 (_L (_p (_s _v0 (_m 3 _v10)))) (_L (_p (_a (_s (_n 2) _v0) (_m 3 _v10))))) (_B 18 (_L _cq383_8) (_L _cq383_9))) (_B 21 (_B 20 (_L (_p _v6)) (_L _cq383_12)) (_B 22 (_L _cq383_0) (_L _cq383_2)))) (_B 27 (_B 25 (_B 24 (_L _cq383_1) (_L _0)) (_B 26 (_L _0) (_L _0))) (_B 29 (_B 28 (_L _0) (_L _0)) (_B 30 (_L _0) (_L _0)))))) (_J 20 (_J 18 (_V 11 0x2ac0a5c2980296c0143912280d02ac0a2c09e02893f0803380a080da82810900) (_J 18 (_J 17 (_V 11 0x2ac0a5c2980296c0143911280d02ac0a2c09e02893f0803380a080da82810900) (_J 17 (_Z 24 18) (_V 11 0x1c80a5c1c80296d014f013391101c80a2c0480289170801f00a0808b02810600))) (_J 18 (_Z 7 18) (_J 18 (_V 11 0x1e40a5c17c029660131a1201e40a2c08a02890f085f0702280a0807c82810500) (_J 14 (_C 11 42 (_V 11 0x328600654296c314d9131312b40a4408130765040f020100) (_C 0 128 (_V 10 0x6a1901400a6120584c4805c028e240d1307a003d2010100) (_C 10 42 (_V 3 0x31a01190110) (_J 17 (_V 10 0x1180a6455e029601f00a50063c292851101bc0a34186028c01f00a0835682811500) (_J 17 (_C 7 (-17) (_C 17 1 (_V 4 0x81d801e01070106) (_V 11 0x1000a780d6029601900a51804ce4487034064028a39070205e6010300)) (_V 4 0x81d031a011c011b)) (_V 10 0x2dc644e4029608a00a500558292ab11e80d08200a2a000816902811200)))))) (_C 11 42 (_V 9 0x1219071605150513050e010d050906080904) (_C 17 1 (_V 12 0x1cc0029a02b80a6408d029601700a50e44ab060087028a3907e606015c0a0c06c82810300) (_V 11 0x40029a03900a580790294015c0a4ce448e060087028a39070205ca010300)))))))) (_J 17 (_V 11 0x2ac0a5c29002963911380d900c02ac0a2c0d602893f0803580a0810282810900) (_J 17 (_Z 25 20) (_Z 25 20)))) 24 (_6 bad (_2 h0 h10) (_2 h11.1 h11.2) (_2 h13.1 h13.2) (_2 h16 h17) (_2 h19.1 h19.2) (_2 h2 h20) (_2 h21 h22) (_2 h23.1 h23.2) (_2 h24 h25) (_2 h3 h30) (_2 h4 h6) (_2 h9 _r0) (_2 _r0 _r0) (_2 _r0 _r0) (_2 _r0 _r0)) (by decide +kernel)
lemma uCGw(y:g=0->(i=1\/v=1)->e=0)(x:g=0->r=1->w=1->k<=1)(ft:Frame j l i b v k r e w g a z u n D)(hj:4<=j)(hl:1<=l)(t:l+3<=j)(h:2<=l)(ac:4<=l) :
  0<=152*k+152*r-304*e-28*w-152*g+390*i-368*v+152*((2:ℤ)^l*D):=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft;have c:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ hj) gd;have ab:g%8=0:=by omega
 have c:=Int.dvd_iff_emod_eq_zero.mp c;have z4:4∣z:=dvd_trans (show (2:ℤ)^2∣2^j from pow_dvd_pow _ (by omega)) zd
 have de:=upM j l g (2^l) u D z (k-r+w) (.inl t) rfl gd zd (by linarith only[ord]) lo
 have f:=de.2 h;have d:4∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^2∣2^l from pow_dvd_pow _ h) _
 have q:(k-r+w)%2=0:=by
  have he:(2:ℤ)∣2^l:=by simpa using pow_dvd_pow (2:ℤ) hl
  have hm: (2:ℤ)∣2^l*u:=dvd_mul_of_dvd_left he _;omega
 have m:128∣g:=dvd_trans (show (2:ℤ)^7∣2^j from pow_dvd_pow _ (by omega)) gd
 have zp:128∣z:=dvd_trans (show (2:ℤ)^7∣2^j from pow_dvd_pow _ (by omega)) zd
 have o:16∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^4∣2^l from pow_dvd_pow _ (by omega)) _
 have p:16∣k-r+w:=by
  have hu:16∣(2:ℤ)^l*u:=dvd_mul_of_dvd_left (show (2:ℤ)^4∣2^l from pow_dvd_pow _ (by omega)) _
  rw[ord] at hu;omega
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 .exact uCU2 st an c q d f g0 wi zero z3 zl (y g0) (x g0) m o p
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 .exact uCU3 st an c q d f ge ve gr far fd wf wc m o p
 .exact uCU4 st an c q d f ge ve kn vr lg m o p
 have bl:24*((2:ℤ)^l*D) < -g->(8*((2:ℤ)^l*D)=-g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w))) \/
   (16*((2:ℤ)^l*D)=-g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w))) \/
   (((2:ℤ)^l*D)=-2/\g<=40/\(k-r+w)%4=2):=by
  intro aa;have s:=upK j l g (2^l) u D (by omega) (.inl t) rfl gd (by omega) lo aa
  rw[zz,zero_add] at ord;rw[ord] at s;rcases s with h|h|⟨h1,hg,h2⟩
  .exact Or.inl h
  .exact Or.inr (Or.inl h)
  .exact Or.inr (Or.inr ⟨h1,by omega,h2⟩)
 exact uCU5 st an c q d f ge ve wm wv va wp bl m o p
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTLongBroad69
section ProofsTLongLow69
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 1800000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D d:ℤ}{j l:ℕ}
private lemma uCUK(s:Site i b v k r e w)(an:0<=a)(x:g%16=0)(j:(k-r+w)%2=0)(aa:4∣d)(dp:_TDP g k r w d)(p:g=0)(wi:w<=r+i)(m:w<0 -> -w<=k)(t:v=1->2<=r/\w<=0/\(w<0->1-w<=k))(zl:-(k-r+w)<=d\/k-r+w<=d)(f:(i=1\/v=1)->e=0)(l:r=1->w=1->k<=1)(db:-32<=d)(gp:256∣g)(pd:32∣d)(pt:32∣k-r+w) :
  0<=21*k+21*r-42*e-4*w-21*g+28*i-58*v+21*d:=by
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
private lemma uCUL(j:Site i b v k r e w)(o:0<=a)(l:g%16=0)(x:(k-r+w)%2=0)(n:4∣d)(f:_TDP g k r w d)(c:4<=g)(y:v=1->e=1)(q:g<=r)(m:2*g<=w+r\/2*g-i<=r)(p:5*g<=4*r\/2*g<=w+r)(z:w<=r+i\/w=2*g+a-r)(wc:w<=2*r+i)(db:-32<=d)(h:256∣g)(s:32∣d)(t:32∣k-r+w) :
  0<=21*k+21*r+6*e-4*w-21*g+28*i-58*v+21*d:=by
 rcases j with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩;have h0:=ii;have h2:=bn;have h4:=_t4 iv;have h5:=en;have h8:=_t8 k0;have h9:=_t9 so;have h16:=_t16 f c;have h18:0<=g-256:=by clear*-h c;omega
 have h20:0<=r-g:=by omega
 have h21:0<=w+r-2*g\/0<=r+i-2*g:=by lia
 by_contra! bad65
 have bad:0 <=-1-((21)*k+(21)*r+(6)*e+(-4)*w+(-21)*g+(28)*i+(-58)*v+(21)*d):=by clear*-bad65;omega
 obtain h21|h21:=h21
 .linarith only[bad,h0,h16,h18,h2,h20,h21,h4,h5,h9]
 .linarith only[bad,h0,h16,h18,h2,h21,h4,h5,h8,h9]
private lemma uCUM(n:Site i b v k r e w)(q:0<=a)(o:g%16=0)(y:(k-r+w)%2=0)(p:4∣d)(s:_TDP g k r w d)(t:4<=g)(l:v=1->e=1)(f:k=r-w)(m:v=1->2<=r)(h:g-d<=r+i)(db:-32<=d)(c:256∣g)(j:32∣d)(x:32∣k-r+w) :
  0<=21*k+21*r+6*e-4*w-21*g+28*i-58*v+21*d:=by
 rcases n with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩;have h0:=ii;have h2:=bn;have h4:=_t4 iv;have h5:=en;have h7:0<=r:=by clear*-rn;omega
 have h9:=_t9 so;have h22:0<=r+i-g+d:=by clear*-ii bn vn iv en eu er rn k0 so h f m c j l;omega
 have h24:0<=r-3*v:=by clear*-ii bn vn iv en eu er rn k0 so h f m c j l;omega
 have h34:0<=d-g\/0<=r-15:=by clear*-ii bn vn iv en eu er rn k0 so h f m c j l;omega
 have h36:0<=3*k+3*i-r-4*v-b:=by clear*-ii bn vn iv en eu er rn k0 so h f m c j l;omega
 by_contra! bad65
 have bad:0 <=-1-((21)*k+(21)*r+(6)*e+(-4)*w+(-21)*g+(28)*i+(-58)*v+(21)*d):=by clear*-bad65;omega
 obtain h34|h34:=h34
 .linarith only[bad,h2,h22,h24,h34,h36,h5,h7,h9]
 .linarith only[bad,h0,h2,h22,h34,h36,h4,h5,h9]
private lemma uCUN(t:Site i b v k r e w)(c:0<=a)(x:g%16=0)(z:(k-r+w)%2=0)(l:4∣d)(p:_TDP g k r w d)(n:4<=g)(ve:v=1->e=1)(f:w=2*g+a-r)(wv:w<=2*r+i-4*v)(va:v=1->a=1)(wp:5*w<=4*g+4*r-2*e+5*i+2)(m:24*d < -g->(8*d=-g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w))) \/
   (16*d=-g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w))) \/
   (d=-2/\g<=40/\(k-r+w)%4=2))(db:-32<=d)(s:256∣g)(o:32∣d)(y:32∣k-r+w) :
  0<=21*k+21*r+6*e-4*w-21*g+28*i-58*v+21*d:=by
 rcases t with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩;have h0:=ii;have h2:=bn;have h3:=vn;have h4:=_t4 iv;have h5:=en;have h6:=_t6 eu;have h9:=_t9 so;have h10:=c;have h11:=_t11 er;have h12:0<=a-2*(a/2)/\0<=1+2*(a/2)-a:=by clear*-c;omega
 have h16:=_t16 p n;have h17:0<=d+32:=by clear*-db;omega
 have h18:0<=g-256:=by clear*-s n;omega
 have h19:0 <=-v\/0<=e-1:=by lia
 have h20:0<=w-2*g-a+r/\0 <=-(w-2*g-a+r):=by omega
 have h21:0<=2*r+i-4*v-w:=by omega
 have h22:0<=4*g+4*r-2*e+5*i+2-5*w:=by omega
 have h23:0 <=-v\/0<=a-1/\0<=1-a:=by lia
 have h25:0<=g+24*d\/0<=8*d+g/\0 <=-8*d-g/\0<=g-3*(g/3)-1\/0<=16*d+g/\0 <=-16*d-g/\0<=g-3*(g/3)-1:=by clear*-m o;lia
 have h26:0<=g+24*d\/0<=8*d+g-1\/0 <=-8*d-g-1\/0<=9*g-8*(k-r+w)\/0<=8*(k-r+w)-11*g:=by clear*-m o;omega
 have h31:0<=3*r-2*g-a+2*i-3*v-1\/0<=3*(g/3)-g:=by
  by_cases cap:0<=3*r-2*g-a+2*i-3*v-1
  .exact Or.inl cap
  have h:i=0/\v=0/\w=2*r:=by clear*-cap f wv ii vn;omega
  have j:a+e<=1:=by clear*-wp f h;omega
  have l:3*(r-e)=2*g+a-3*e:=by clear*-f h;omega
  have q:a=e:=by clear*-er l j c en;omega
  have ze:a=0/\e=0:=by clear*-q j c en;omega
  right
  clear*-ze f h;omega
 by_contra! bad65
 have bad:0 <=-1-((21)*k+(21)*r+(6)*e+(-4)*w+(-21)*g+(28)*i+(-58)*v+(21)*d):=by clear*-bad65;omega
 exact _go 19 (_B 7 (_B 3 (_B 1 (_L g) (_B 2 (_L r) (_L e))) (_B 5 (_B 4 (_L i) (_L w)) (_B 6 (_L k) (_L v)))) (_B 11 (_B 9 (_B 8 (_L d) (_L b)) (_B 10 (_L a) (_L (g/3)))) (_B 13 (_B 12 (_L ((r-e)/2)) (_L (0:ℤ))) (_B 14 (_L (0:ℤ)) (_L (a/2)))))) (_B 16 (_B 8 (_B 4 (_B 2 (_B 1 (_L (_p (_s (_n (-1)) (_a (_a (_a (_a (_a (_a (_a (_m 21 _v5) (_m 21 _v1)) (_m 6 _v2)) (_m (-4) _v4)) (_m (-21) _v0)) (_m 28 _v3)) (_m (-58) _v6)) (_m 21 _v7))))) (_L (_p _v3))) (_B 3 (_L (_p _v9)) (_L _cq383_10))) (_B 6 (_B 5 (_L _cq383_11) (_L (_p (_s _v9 (_m 2 _v14))))) (_B 7 (_L _cq383_33) (_L _cq383_3)))) (_B 12 (_B 10 (_B 9 (_L (_p (_a _v7 (_n 32)))) (_L (_p (_s _v0 (_n 256))))) (_B 11 (_L (_al (_p (_g _v6)) (_p (_s _v2 (_n 1))))) (_L (_p _v8)))) (_B 14 (_B 13 (_L _cq383_4) (_L _cq383_5)) (_B 15 (_L _cq383_6) (_L _cq383_7))))) (_B 24 (_B 20 (_B 18 (_B 17 (_L _cq383_13) (_L _cq383_8)) (_B 19 (_L _cq383_9) (_L (_p _v6)))) (_B 22 (_B 21 (_L _cq383_12) (_L _cq383_0)) (_B 23 (_L (_p _v2)) (_L _cq383_2)))) (_B 28 (_B 26 (_B 25 (_L _cq383_1) (_L _0)) (_B 27 (_L _0) (_L _0))) (_B 30 (_B 29 (_L _0) (_L _0)) (_B 31 (_L _0) (_B 32 (_L _0) (_L _0))))))) (_J 17 (_V 11 0x3f0632058040029515111c0f200e01480a33f02c4c2405202821800) (_J 17 (_J 20 (_C 1 170 (_V 6 0x31b02150114051302090102) (_J 18 (_V 3 0x11203190209) (_J 18 (_Z 25 18) (_J 18 (_Z 7 18) (_J 18 (_V 11 0x2180a63c05807a029501380a4c7448098028c02180a2c2825a41c09802822800) (_C 11 85 (_C 3 0 (_V 11 0xa61d681cbe146a131512020fbe0d2209150734040800) (_C 4 342 (_V 10 0x320780ac029d601c01800a6c074029515122a09150730040800) (_V 9 0x51e081c0217051505130419010f20080404))) (_C 14 1 (_C 14 0 (_V 12 0x2700a78134029c03580a5806c0294691201350a64040028e02e80a3433c028801380a1809a02832800) (_C 5 181 (_C 3 0 (_V 8 0x2820281f101c18160512080f17090803) (_V 12 0x2b00a80064029d04300a70092029601d00a5454480544299c80d0b300a23201808602830800)) (_J 10 (_V 11 0xfc7c687848586450946430358c28059c2880d0522010300) (_V 12 0x2700a74134029c01b00a51a44804d429901000a380ba028d03580a2833c028801380a1809a02832800)))) (_J 16 (_V 11 0x1b8029d05e00a580a60295bd120db80a40086028f03700a30c022dc1c0dc02854800) (_V 3 0x21d011e0105))))))))) (_Z 26 20)) (_V 11 0x1f80a60064029602000a54fc44e03d00380a4028c01f80a2c44240a402823000))) 25 (_6 (_2 bad h0) (_2 h10 h11.1) (_2 h11.2 h12.1) (_2 h12.2 h16) (_2 h17 h18) (_2 h19 h2) (_2 h20.1 h20.2) (_2 h21 h22) (_2 h23 h25) (_2 h26 h3) (_2 h31 h4) (_2 h5 h6) (_2 h9 _r0) (_2 _r0 _r0) (_2 _r0 _r0) (_q _r0 _r0 _r0)) (by decide +kernel)
lemma uCG0(y:g=0->(i=1\/v=1)->e=0)(x:g=0->r=1->w=1->k<=1)(ft:Frame j l i b v k r e w g a z u n D)(hj:4<=j)(hl:1<=l)(t:l+3<=j)(h:2<=l)(ab:l=5) :
  0<=21*k+21*r-42*e-4*w-21*g+28*i-58*v+21*((2:ℤ)^l*D)+48*(if 0<g then e else 0):=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft;have c:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ hj) gd;have ac:g%8=0:=by omega
 have c:=Int.dvd_iff_emod_eq_zero.mp c;have z4:4∣z:=dvd_trans (show (2:ℤ)^2∣2^j from pow_dvd_pow _ (by omega)) zd
 have de:=upM j l g (2^l) u D z (k-r+w) (.inl t) rfl gd zd (by linarith only[ord]) lo
 have f:=de.2 h;have d:4∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^2∣2^l from pow_dvd_pow _ h) _
 have q:(k-r+w)%2=0:=by
  have he:(2:ℤ)∣2^l:=by simpa using pow_dvd_pow (2:ℤ) hl
  have hm: (2:ℤ)∣2^l*u:=dvd_mul_of_dvd_left he _;omega
 have m:256∣g:=dvd_trans (show (2:ℤ)^8∣2^j from pow_dvd_pow _ (by omega)) gd
 have zp:256∣z:=dvd_trans (show (2:ℤ)^8∣2^j from pow_dvd_pow _ (by omega)) zd
 have o:32∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^5∣2^l from pow_dvd_pow _ (by omega)) _
 have p:32∣k-r+w:=by
  have hu:32∣(2:ℤ)^l*u:=dvd_mul_of_dvd_left (show (2:ℤ)^5∣2^l from pow_dvd_pow _ (by omega)) _
  rw[ord] at hu;omega
 have db:-32<=(2:ℤ)^l*D:=by rw[ab];norm_num;omega
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 .rw[if_neg (by omega : ¬0<g),mul_zero,add_zero]
  exact uCUK st an c q d f g0 wi zero z3 zl (y g0) (x g0) db m o p
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 .have pay:=uCUL st an c q d f ge ve gr far fd wf wc db m o p
  rw[if_pos (by omega:0<g)]
  linarith only[pay]
 .have pay:=uCUM st an c q d f ge ve kn vr lg db m o p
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
 have pay:=uCUN st an c q d f ge ve wm wv va wp bl db m o p;rw[if_pos (by omega:0<g)]
 linarith only[pay]
end ProximityPrize.SubmissionBinaryLower.T60
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 1800000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D d:ℤ}{j l:ℕ}
private lemma uCUi(s:Site i b v k r e w)(an:0<=a)(x:g%16=0)(j:(k-r+w)%2=0)(aa:4∣d)(dp:_TDP g k r w d)(p:g=0)(wi:w<=r+i)(m:w<0 -> -w<=k)(t:v=1->2<=r/\w<=0/\(w<0->1-w<=k))(zl:-(k-r+w)<=d\/k-r+w<=d)(f:(i=1\/v=1)->e=0)(l:r=1->w=1->k<=1)(db:-32<=d)(gp:256∣g)(pd:32∣d)(pt:32∣k-r+w) :
  0<=83*k+83*r-166*e-16*w-83*g+99*i-202*v+83*d:=by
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
private lemma uCUj(j:Site i b v k r e w)(o:0<=a)(l:g%16=0)(x:(k-r+w)%2=0)(n:4∣d)(f:_TDP g k r w d)(c:4<=g)(y:v=1->e=1)(q:g<=r)(m:2*g<=w+r\/2*g-i<=r)(p:5*g<=4*r\/2*g<=w+r)(z:w<=r+i\/w=2*g+a-r)(wc:w<=2*r+i)(db:-32<=d)(h:256∣g)(s:32∣d)(t:32∣k-r+w) :
  0<=83*k+83*r+67*e-16*w-83*g+99*i-202*v+83*d:=by
 rcases j with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩;have h0:=ii;have h2:=bn;have h4:=_t4 iv;have h5:=en;have h8:=_t8 k0;have h9:=_t9 so;have h16:=_t16 f c;have h18:0<=g-256:=by clear*-h c;omega
 have h20:0<=r-g:=by omega
 have h21:0<=w+r-2*g\/0<=r+i-2*g:=by omega
 by_contra! bad65
 have bad:0 <=-1-((83)*k+(83)*r+(67)*e+(-16)*w+(-83)*g+(99)*i+(-202)*v+(83)*d):=by clear*-bad65;omega
 obtain h21|h21:=h21
 .linarith only[bad,h0,h16,h18,h2,h20,h21,h4,h5,h9]
 .linarith only[bad,h0,h16,h18,h2,h21,h4,h5,h8,h9]
private lemma uCUk(n:Site i b v k r e w)(q:0<=a)(o:g%16=0)(y:(k-r+w)%2=0)(p:4∣d)(s:_TDP g k r w d)(t:4<=g)(l:v=1->e=1)(f:k=r-w)(m:v=1->2<=r)(h:g-d<=r+i)(db:-32<=d)(c:256∣g)(j:32∣d)(x:32∣k-r+w) :
  0<=83*k+83*r+67*e-16*w-83*g+99*i-202*v+83*d:=by
 rcases n with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩;have h2:=bn;have h3:=vn;have h4:=_t4 iv;have h5:=en;have h7:0<=r:=by clear*-rn;omega
 have h9:=_t9 so;have h22:0<=r+i-g+d:=by clear*-ii bn vn iv en eu er rn k0 so h f m c j l;omega
 have h24:0<=r-3*v:=by clear*-ii bn vn iv en eu er rn k0 so h f m c j l;omega
 have h34:0<=d-g\/0<=r-15:=by clear*-ii bn vn iv en eu er rn k0 so h f m c j l;omega
 have h36:0<=3*k+3*i-r-4*v-b:=by clear*-ii bn vn iv en eu er rn k0 so h f m c j l;omega
 by_contra! bad65
 have bad:0 <=-1-((83)*k+(83)*r+(67)*e+(-16)*w+(-83)*g+(99)*i+(-202)*v+(83)*d):=by clear*-bad65;omega
 obtain h34|h34:=h34
 .linarith only[bad,h2,h24,h34,h36,h5,h7,h9]
 .linarith only[bad,h2,h22,h3,h34,h36,h4,h5,h9]
private lemma uCUl(x:Site i b v k r e w)(c:0<=a)(y:g%16=0)(z:(k-r+w)%2=0)(l:4∣d)(p:_TDP g k r w d)(n:4<=g)(ve:v=1->e=1)(f:w=2*g+a-r)(wv:w<=2*r+i-4*v)(va:v=1->a=1)(wp:5*w<=4*g+4*r-2*e+5*i+2)(m:24*d < -g->(8*d=-g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w))) \/
   (16*d=-g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w))) \/
   (d=-2/\g<=40/\(k-r+w)%4=2))(db:-32<=d)(s:256∣g)(o:32∣d)(t:32∣k-r+w) :
  0<=83*k+83*r+67*e-16*w-83*g+99*i-202*v+83*d:=by
 rcases x with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩;have h0:=ii;have h2:=bn;have h3:=vn;have h4:=_t4 iv;have h5:=en;have h6:=_t6 eu;have h9:=_t9 so;have h10:=c;have h11:=_t11 er;have h12:0<=a-2*(a/2)/\0<=1+2*(a/2)-a:=by clear*-c;omega
 have h15:0<=k-r+w-32*((k-r+w)/32)/\0 <=-(k-r+w-32*((k-r+w)/32)):=by clear*-t;omega
 have h16:=_t16 p n;have h17:0<=d+32:=by clear*-db;omega
 have h18:0<=g-256:=by clear*-s n;omega
 have h19:0 <=-v\/0<=e-1:=by lia
 have h20:0<=w-2*g-a+r/\0 <=-(w-2*g-a+r):=by omega
 have h21:0<=2*r+i-4*v-w:=by omega
 have h22:0<=4*g+4*r-2*e+5*i+2-5*w:=by omega
 have h23:0 <=-v\/0<=a-1/\0<=1-a:=by lia
 have h25:0<=g+24*d\/0<=8*d+g/\0 <=-8*d-g/\0<=g-3*(g/3)-1\/0<=16*d+g/\0 <=-16*d-g/\0<=g-3*(g/3)-1:=by clear*-m o;lia
 have h26:0<=g+24*d\/0<=8*d+g-1\/0 <=-8*d-g-1\/0<=9*g-8*(k-r+w)\/0<=8*(k-r+w)-11*g:=by clear*-m o;omega
 have h31:0<=3*r-2*g-a+2*i-3*v-1\/0<=3*(g/3)-g:=by
  by_cases cap:0<=3*r-2*g-a+2*i-3*v-1
  .exact Or.inl cap
  have h:i=0/\v=0/\w=2*r:=by clear*-cap f wv ii vn;omega
  have j:a+e<=1:=by clear*-wp f h;omega
  have l:3*(r-e)=2*g+a-3*e:=by clear*-f h;omega
  have q:a=e:=by clear*-er l j c en;omega
  have ze:a=0/\e=0:=by clear*-q j c en;omega
  right
  clear*-ze f h;omega
 by_contra! bad65
 have bad:0 <=-1-((83)*k+(83)*r+(67)*e+(-16)*w+(-83)*g+(99)*i+(-202)*v+(83)*d):=by clear*-bad65;omega
 exact _go 22 (_B 8 (_B 4 (_B 2 (_B 1 (_L g) (_L r)) (_B 3 (_L e) (_L i))) (_B 6 (_B 5 (_L w) (_L k)) (_B 7 (_L v) (_L d)))) (_B 12 (_B 10 (_B 9 (_L b) (_L a)) (_B 11 (_L (g/3)) (_L ((r-e)/2)))) (_B 14 (_B 13 (_L (0:ℤ)) (_L (0:ℤ))) (_B 15 (_L (a/2)) (_L ((k-r+w)/32)))))) (_B 17 (_B 8 (_B 4 (_B 2 (_B 1 (_L (_p (_s (_n (-1)) (_a (_a (_a (_a (_a (_a (_a (_m 83 _v5) (_m 83 _v1)) (_m 67 _v2)) (_m (-16) _v4)) (_m (-83) _v0)) (_m 99 _v3)) (_m (-202) _v6)) (_m 83 _v7))))) (_L (_p _v3))) (_B 3 (_L (_p _v9)) (_L _cq383_10))) (_B 6 (_B 5 (_L _cq383_11) (_L (_p (_s _v9 (_m 2 _v14))))) (_B 7 (_L _cq383_33) (_L (_p (_s (_a (_s _v5 _v1) _v4) (_m 32 _v15))))))) (_B 12 (_B 10 (_B 9 (_L (_p (_g (_s (_a (_s _v5 _v1) _v4) (_m 32 _v15))))) (_L _cq383_3)) (_B 11 (_L (_p (_a _v7 (_n 32)))) (_L (_p (_s _v0 (_n 256)))))) (_B 14 (_B 13 (_L (_al (_p (_g _v6)) (_p (_s _v2 (_n 1))))) (_L (_p _v8))) (_B 15 (_L _cq383_4) (_B 16 (_L _cq383_5) (_L _cq383_6)))))) (_B 26 (_B 21 (_B 19 (_B 18 (_L _cq383_7) (_L _cq383_13)) (_B 20 (_L _cq383_8) (_L _cq383_9))) (_B 23 (_B 22 (_L (_p _v6)) (_L _cq383_12)) (_B 24 (_L _cq383_0) (_B 25 (_L (_p _v2)) (_L _cq383_2))))) (_B 30 (_B 28 (_B 27 (_L _cq383_1) (_L _0)) (_B 29 (_L _0) (_L _0))) (_B 32 (_B 31 (_L _0) (_L _0)) (_B 33 (_L _0) (_B 34 (_L _0) (_L _0))))))) (_J 19 (_V 11 0xbac0a6859c029810280a5c1820295f91301cc0a4440a028e0bac0a373c2c40a02824800) (_J 19 (_J 22 (_C 1 170 (_V 6 0x31d021701160515020b0102) (_C 15 11 (_C 11 85 (_J 20 (_V 3 0x114031b020b) (_J 20 (_Z 27 20) (_J 20 (_Z 9 20) (_J 20 (_V 11 0x281f041a14190c171c1501140c0e040d0f0b14040c02) (_C 3 0 (_V 11 0xc602a004300a7c046029d03180a580be0295531403180a3e982d4c2408602840800) (_C 14 0 (_V 12 0x6300a8425a02a004300a7c298029d06500a5d4c5014dc29b03180a3cb14028a03180a1808602840800) (_V 10 0xa21121f0719051705150111050e060b05050904))))))) (_C 5 181 (_J 20 (_V 3 0x114031b020b) (_J 20 (_Z 27 20) (_J 20 (_Z 9 20) (_J 20 (_V 11 0x6a029a02180a60078029702300a545c50078028e01a80a34182d4c2407802820800) (_C 3 0 (_V 8 0x28212820101f181805140811170b0803) (_C 5 180 (_V 9 0x2822101f18182817281505140811170b0803) (_V 11 0x18c8804b42a1861f02000a7a1863285d4c6c0bac28a100843030100))))))) (_J 12 (_V 11 0x6320861f02000a7a18614c6f28300bac28a1008430363010100) (_J 18 (_V 10 0x19f0a800af829f01df0a6c0fc8292101102ce0a30425c28a015f0a0c067c2810500) (_J 20 (_V 3 0x114031b020b) (_J 20 (_Z 27 20) (_J 20 (_Z 9 20) (_J 20 (_V 10 0x8480a8032802976314047b0a6c086029202180a3810c028c29080a284b402811000) (_V 11 0x1a600a7c1840296019f0a501d0c29b06100a840d602900c200a3c5ea028c47100a2834c02832800))))))))) (_V 9 0x1f200a7ba460041829501390a6c404764402b0428af9070300))) (_Z 28 22)) (_V 11 0x7c80a68324029808600a5c4000295f91303980a40218028e07c80a34dc2c21802823000))) 27 (_6 (_2 bad h0) (_2 h10 h11.1) (_2 h11.2 h12.1) (_2 h12.2 h15.1) (_2 h15.2 h16) (_2 h17 h18) (_2 h19 h2) (_q h20.1 h20.2 h21) (_2 h22 h23) (_2 h25 h26) (_2 h3 h31) (_q h4 h5 h6) (_2 h9 _r0) (_2 _r0 _r0) (_2 _r0 _r0) (_q _r0 _r0 _r0)) (by decide +kernel)
lemma uCG1(y:g=0->(i=1\/v=1)->e=0)(x:g=0->r=1->w=1->k<=1)(ft:Frame j l i b v k r e w g a z u n D)(hj:4<=j)(hl:1<=l)(t:l+3<=j)(h:2<=l)(ab:l=5) :
  0<=83*k+83*r-166*e-16*w-83*g+99*i-202*v+83*((2:ℤ)^l*D)+233*(if 0<g then e else 0):=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft;have c:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ hj) gd;have ac:g%8=0:=by omega
 have c:=Int.dvd_iff_emod_eq_zero.mp c;have z4:4∣z:=dvd_trans (show (2:ℤ)^2∣2^j from pow_dvd_pow _ (by omega)) zd
 have de:=upM j l g (2^l) u D z (k-r+w) (.inl t) rfl gd zd (by linarith only[ord]) lo
 have f:=de.2 h;have d:4∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^2∣2^l from pow_dvd_pow _ h) _
 have q:(k-r+w)%2=0:=by
  have he:(2:ℤ)∣2^l:=by simpa using pow_dvd_pow (2:ℤ) hl
  have hm: (2:ℤ)∣2^l*u:=dvd_mul_of_dvd_left he _;omega
 have m:256∣g:=dvd_trans (show (2:ℤ)^8∣2^j from pow_dvd_pow _ (by omega)) gd
 have zp:256∣z:=dvd_trans (show (2:ℤ)^8∣2^j from pow_dvd_pow _ (by omega)) zd
 have o:32∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^5∣2^l from pow_dvd_pow _ (by omega)) _
 have p:32∣k-r+w:=by
  have hu:32∣(2:ℤ)^l*u:=dvd_mul_of_dvd_left (show (2:ℤ)^5∣2^l from pow_dvd_pow _ (by omega)) _
  rw[ord] at hu;omega
 have db:-32<=(2:ℤ)^l*D:=by rw[ab];norm_num;omega
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 .rw[if_neg (by omega : ¬0<g),mul_zero,add_zero]
  exact uCUi st an c q d f g0 wi zero z3 zl (y g0) (x g0) db m o p
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 .have pay:=uCUj st an c q d f ge ve gr far fd wf wc db m o p
  rw[if_pos (by omega:0<g)]
  linarith only[pay]
 .have pay:=uCUk st an c q d f ge ve kn vr lg db m o p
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
 have pay:=uCUl st an c q d f ge ve wm wv va wp bl db m o p;rw[if_pos (by omega:0<g)]
 linarith only[pay]
end ProximityPrize.SubmissionBinaryLower.T60
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 1800000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D d:ℤ}{j l:ℕ}
private lemma uCVA(s:Site i b v k r e w)(an:0<=a)(y:g%16=0)(t:(k-r+w)%2=0)(z:4∣d)(dp:_TDP g k r w d)(o:g=0)(wi:w<=r+i)(f:w<0 -> -w<=k)(c:v=1->2<=r/\w<=0/\(w<0->1-w<=k))(zl:-(k-r+w)<=d\/k-r+w<=d)(n:(i=1\/v=1)->e=0)(x:r=1->w=1->k<=1)(db:-32<=d)(gp:256∣g)(p:32∣d)(q:32∣k-r+w){cash:ℤ}(l:0<=cash)(j:8*k-4*w-34-31*i<=cash) :
  0<=7*k+32*r-29*e+7*w-32*g+52*i-52*v+32*d+5*cash:=by
 rcases s with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩;have m:i≠1/\v≠1\/e=0:=by by_cases h:i=1\/v=1;exact Or.inr (n h);push Not at h;exact Or.inl h
 have h0:=ii;have h3:=vn;have h4:=_t4 iv;have h5:=en;have h6:=_t6 eu;have h11:=_t11 er;have h14:0<=d-32*(d/32)/\0 <=-(d-32*(d/32)):=by clear*-p;omega
 have h15:0<=k-r+w-32*((k-r+w)/32)/\0 <=-(k-r+w-32*((k-r+w)/32)):=by clear*-q;omega
 have h16:0<=d+32:=by clear*-db;omega
 have h17:0 <=-i\/0 <=-e:=by clear*-m ii iv vn;omega
 have h19:0 <=-v\/0 <=-e:=by clear*-m ii iv vn;omega
 have h20:0<=g/\0 <=-(g):=by clear*-o;omega
 have h21:0<=r+i-w:=by clear*-wi;omega
 have h23:0 <=-v\/0<=r-2/\0 <=-w:=by clear*-vn ii iv c;omega
 have h24:0 <=-v\/0<=w\/0<=k+w-1:=by clear*-vn ii iv c;omega
 have h25:0<=d+k-r+w\/0<=d-k+r-w:=by clear*-zl;omega
 have h27:0<=w+2*k+3*i-3*v:=by clear*-ii vn iv c f k0 so bn;omega
 have h28:0<=r-e:=by clear*-er eu en rn;omega
 have h29:0<=r-2*v:=by clear*-iv ii vn c rn;omega
 have h30:0<=d+r+2*i-e\/0<=d+k+i:=by clear*-zl wi f ii t er eu k0;omega
 have h32:0<=k+w+i-v:=by clear*-ii k0 f c so bn vn iv;omega
 have h34:0<=cash:=by clear*-l j;omega
 have h35:0<=cash-8*k+4*w+34+31*i:=by clear*-l j;omega
 by_contra! bad65
 have bad:0 <=-1-((7)*k+(32)*r+(-29)*e+(7)*w+(-32)*g+(52)*i+(-52)*v+(32)*d+(5)*cash):=by clear*-bad65;omega
 exact _go 15 (_B 9 (_B 4 (_B 2 (_B 1 (_L g) (_L r)) (_B 3 (_L e) (_L i))) (_B 6 (_B 5 (_L w) (_L k)) (_B 7 (_L v) (_B 8 (_L d) (_L (0:ℤ)))))) (_B 14 (_B 11 (_B 10 (_L (0:ℤ)) (_L (0:ℤ))) (_B 12 (_L ((r-e)/2)) (_B 13 (_L cash) (_L (0:ℤ))))) (_B 16 (_B 15 (_L (0:ℤ)) (_L ((k-r+w)/32))) (_B 17 (_L (0:ℤ)) (_B 18 (_L (0:ℤ)) (_L (d/32))))))) (_B 16 (_B 8 (_B 4 (_B 2 (_B 1 (_L (_p (_s (_n (-1)) (_a (_a (_a (_a (_a (_a (_a (_a (_m 7 _v5) (_m 32 _v1)) (_m (-29) _v2)) (_m 7 _v4)) (_m (-32) _v0)) (_m 52 _v3)) (_m (-52) _v6)) (_m 32 _v7)) (_m 5 _v12))))) (_L (_p _v3))) (_B 3 (_L _cq383_10) (_L _cq383_11))) (_B 6 (_B 5 (_L (_p (_s _v7 (_m 32 _v18)))) (_L (_p (_g (_s _v7 (_m 32 _v18)))))) (_B 7 (_L (_p (_s (_a (_s _v5 _v1) _v4) (_m 32 _v15)))) (_L (_p (_g (_s (_a (_s _v5 _v1) _v4) (_m 32 _v15)))))))) (_B 12 (_B 10 (_B 9 (_L (_p (_a _v7 (_n 32)))) (_L _cq383_20)) (_B 11 (_L _cq383_21) (_L (_p _v0)))) (_B 14 (_B 13 (_L (_p (_g _v0))) (_L (_p (_s (_a _v1 _v3) _v4)))) (_B 15 (_L _cq383_37) (_L (_al (_p (_g _v6)) (_al (_p _v4) (_p (_s (_a _v5 _v4) (_n 1)))))))))) (_B 24 (_B 20 (_B 18 (_B 17 (_L _cq383_22) (_L _cq383_23)) (_B 19 (_L (_p (_s _v1 _v2))) (_L (_p (_s _v1 (_m 2 _v6)))))) (_B 22 (_B 21 (_L (_p _v6)) (_L _cq383_24)) (_B 23 (_L _cq383_25) (_L (_p _v12))))) (_B 28 (_B 26 (_B 25 (_L _cq383_15) (_L _cq383_0)) (_B 27 (_L (_p _v2)) (_L _cq383_2))) (_B 30 (_B 29 (_L _0) (_L _0)) (_B 31 (_L _0) (_B 32 (_L _0) (_L _0))))))) (_J 16 (_C 15 0 (_J 10 (_V 10 0xc8029c05170a131d122010200c200a190734010100) (_V 10 0xc8029c05171a130d122010200c100a190734010100)) (_V 11 0x78029c0a1ba31905186f14131220103c0d200c0f060100)) (_J 10 (_C 2 0 (_V 8 0x1d1c051727162010200c0d0a0d010100) (_C 7 (-1) (_J 9 (_C 18 (-1) (_J 21 (_V 8 0x31c051707162015200c2d0a13090100) (_V 11 0x1e0029e1d1b051813163c152010200c210ab6093c050100)) (_V 3 0x201e011d0104)) (_Z 9 28)) (_V 9 0x201d031c051707162012200c2d0a2d010100))) (_J 14 (_V 8 0x517271620100d0e200c1d0a0d010100) (_J 15 (_V 8 0x517271620100d0f200c1d0a0d010100) (_J 15 (_V 8 0x5170d160d1120100d0f200c1d0a0100) (_C 1 33 (_C 7 (-1) (_C 18 (-1) (_C 11 16 (_V 7 0x220201f0110010f010a01050103) (_V 4 0x220011d011a0102)) (_V 3 0x201f011e0104)) (_V 9 0x401e0a170e162d13130e400c3a0a5a010200)) (_V 9 0x201d2d1905170716200c1d0a20085a010100))))))) 28 (_6 (_2 bad h0) (_2 h11.1 h11.2) (_2 h14.1 h14.2) (_2 h15.1 h15.2) (_2 h16 h17) (_2 h19 h20.1) (_2 h20.2 h21) (_2 h23 h24) (_2 h25 h27) (_2 h28 h29) (_2 h3 h30) (_2 h32 h34) (_2 h35 h4) (_2 h5 h6) (_2 _r0 _r0) (_q _r0 _r0 _r0)) (by decide +kernel)
private lemma uCVB(m:Site i b v k r e w)(q:0<=a)(n:g%16=0)(z:(k-r+w)%2=0)(p:4∣d)(j:_TDP g k r w d)(h:4<=g)(ve:v=1->e=1)(t:g<=r)(o:2*g<=w+r\/2*g-i<=r)(s:5*g<=4*r\/2*g<=w+r)(wf:w<=r+i\/w=2*g+a-r)(wc:w<=2*r+i)(db:-32<=d)(l:256∣g)(x:32∣d)(y:32∣k-r+w){cash:ℤ}(f:0<=cash)(c:8*k-4*w-34-31*i<=cash) :
  0<=7*k+32*r+23*e+7*w-32*g+52*i-52*v+32*d+5*cash:=by
 rcases m with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩;have h2:=bn;have h3:=vn;have h4:=_t4 iv;have h5:=en;have h8:=_t8 k0;have h9:=_t9 so;have h16:=_t16 j h;have h18:0<=g-256:=by clear*-l h;omega
 have h20:0<=r-g:=by omega
 have h21:0<=w+r-2*g\/0<=r+i-2*g:=by lia
 have h25:0<=cash:=by clear*-f c;omega
 have h26:0<=cash-8*k+4*w+34+31*i:=by clear*-f c;omega
 by_contra! bad65
 have bad:0 <=-1-((7)*k+(32)*r+(23)*e+(7)*w+(-32)*g+(52)*i+(-52)*v+(32)*d+(5)*cash):=by clear*-bad65;omega
 obtain h21|h21:=h21
 .linarith only[bad,h16,h18,h2,h20,h21,h25,h26,h4,h5,h9]
 .linarith only[bad,h16,h18,h21,h25,h26,h3,h4,h5,h8]
private lemma uCVC(p:Site i b v k r e w)(t:0<=a)(q:g%16=0)(te:(k-r+w)%2=0)(s:4∣d)(x:_TDP g k r w d)(y:4<=g)(l:v=1->e=1)(f:k=r-w)(m:v=1->2<=r)(h:g-d<=r+i)(db:-32<=d)(c:256∣g)(j:32∣d)(z:32∣k-r+w){cash:ℤ}(o:0<=cash)(n:8*k-4*w-34-31*i<=cash) :
  0<=7*k+32*r+23*e+7*w-32*g+52*i-52*v+32*d+5*cash:=by
 rcases p with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩;have h0:=ii;have h4:=_t4 iv;have h5:=en;have h19:0 <=-v\/0<=e-1:=by clear*-ii bn vn iv en eu er rn k0 so h f m c j l;omega
 have h20:0<=k-r+w/\0 <=-(k-r+w):=by clear*-ii bn vn iv en eu er rn k0 so h f m c j l;omega
 have h22:0<=r+i-g+d:=by clear*-ii bn vn iv en eu er rn k0 so h f m c j l;omega
 have h23:0<=d+r+2*i-g-e:=by clear*-ii bn vn iv en eu er rn k0 so h f m c j l;omega
 have h24:0<=r-3*v:=by clear*-ii bn vn iv en eu er rn k0 so h f m c j l;omega
 have h25:0<=k+i-3*v:=by clear*-ii bn vn iv en eu er rn k0 so h f m c j l;omega
 have h37:0<=cash:=by clear*-o n;omega
 have h38:0<=cash-8*k+4*w+34+31*i:=by clear*-o n;omega
 by_contra! bad65
 have bad:0 <=-1-((7)*k+(32)*r+(23)*e+(7)*w+(-32)*g+(52)*i+(-52)*v+(32)*d+(5)*cash):=by clear*-bad65;omega
 obtain h19|h19:=h19
 .linarith only[bad,h0,h19,h20,h22,h24,h37,h5]
 .linarith only[bad,h19,h20,h23,h24,h25,h37,h38,h4]
private lemma uCVD(p:Site i b v k r e w)(m:0<=a)(q:g%16=0)(x:(k-r+w)%2=0)(s:4∣d)(n:_TDP g k r w d)(j:4<=g)(z:v=1->e=1)(wm:w=2*g+a-r)(wv:w<=2*r+i-4*v)(y:v=1->a=1)(wp:5*w<=4*g+4*r-2*e+5*i+2)(h:24*d < -g->(8*d=-g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w))) \/
   (16*d=-g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w))) \/
   (d=-2/\g<=40/\(k-r+w)%4=2))(db:-32<=d)(o:256∣g)(l:32∣d)(t:32∣k-r+w){cash:ℤ}(f:0<=cash)(c:8*k-4*w-34-31*i<=cash) :
  0<=7*k+32*r+23*e+7*w-32*g+52*i-52*v+32*d+5*cash:=by
 rcases p with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩;have h2:=bn;have h3:=vn;have h4:=_t4 iv;have h5:=en;have h9:=_t9 so;have h10:=m;have h11:=_t11 er;have h16:=_t16 n j;have h17:0<=d+32:=by clear*-db;omega
 have h18:0<=g-256:=by clear*-o j;omega
 have h20:0<=w-2*g-a+r/\0 <=-(w-2*g-a+r):=by omega
 have h21:0<=2*r+i-4*v-w:=by omega
 have h22:0<=4*g+4*r-2*e+5*i+2-5*w:=by omega
 have h25:0<=g+24*d\/0<=8*d+g/\0 <=-8*d-g/\0<=g-3*(g/3)-1\/0<=16*d+g/\0 <=-16*d-g/\0<=g-3*(g/3)-1:=by clear*-h l;lia
 have h26:0<=g+24*d\/0<=8*d+g-1\/0 <=-8*d-g-1\/0<=9*g-8*(k-r+w)\/0<=8*(k-r+w)-11*g:=by clear*-h l;omega
 have h34:0<=cash:=by clear*-f c;omega
 have h35:0<=cash-8*k+4*w+34+31*i:=by clear*-f c;omega
 by_contra! bad65
 have bad:0 <=-1-((7)*k+(32)*r+(23)*e+(7)*w+(-32)*g+(52)*i+(-52)*v+(32)*d+(5)*cash):=by clear*-bad65;omega
 exact _go 26 (_B 6 (_B 3 (_B 1 (_L g) (_B 2 (_L r) (_L e))) (_B 4 (_L i) (_B 5 (_L w) (_L k)))) (_B 9 (_B 7 (_L v) (_B 8 (_L d) (_L b))) (_B 11 (_B 10 (_L a) (_L (g/3))) (_B 12 (_L ((r-e)/2)) (_L cash))))) (_B 11 (_B 5 (_B 2 (_B 1 (_L (_p (_s (_n (-1)) (_a (_a (_a (_a (_a (_a (_a (_a (_m 7 _v5) (_m 32 _v1)) (_m 23 _v2)) (_m 7 _v4)) (_m (-32) _v0)) (_m 52 _v3)) (_m (-52) _v6)) (_m 32 _v7)) (_m 5 _v12))))) (_L (_p _v9))) (_B 3 (_L _cq383_10) (_B 4 (_L _cq383_11) (_L _cq383_3)))) (_B 8 (_B 6 (_L (_p (_a _v7 (_n 32)))) (_B 7 (_L (_p (_s _v0 (_n 256)))) (_L (_p _v8)))) (_B 9 (_L _cq383_4) (_B 10 (_L _cq383_5) (_L _cq383_6))))) (_B 17 (_B 14 (_B 12 (_L _cq383_7) (_B 13 (_L _cq383_8) (_L _cq383_9))) (_B 15 (_L (_p _v6)) (_B 16 (_L (_p _v12)) (_L _cq383_15)))) (_B 20 (_B 18 (_L _cq383_0) (_B 19 (_L (_p _v2)) (_L _cq383_1))) (_B 21 (_L _0) (_B 22 (_L _0) (_L _0)))))) (_J 12 (_V 12 0x55542934b960a480a182900d880a3c112028cde0b14690a28e9d828815550a1c19b02863a760a040cd8280) (_J 12 (_J 13 (_V 3 0x10d03140206) (_J 13 (_Z 20 13) (_J 13 (_Z 4 13) (_J 13 (_V 12 0x66c80a4f502029244400a441ee029026600a3c27a428dd7b80a219b202870a5f0a189380284d7b80a0424e0280) (_C 11 85 (_V 11 0x1b80a581460291281009900a38bc34482c061828a9d062004dc030800) (_V 11 0x7604039601d4900e4805758039110400a40456028f16210a35fe5429427000a2c134ea0385ec080a081ae0280)))))) (_V 12 0x55542934b960a480a182900d880a3c19b028cde0b14690a28e9d828815550a1c11202863a760a040cd8280))) 20 (_6 bad h10 h11.1 (_2 h11.2 h16) h17 (_2 h18 h2) h20.1 (_2 h20.2 h21) h22 (_2 h25 h26) h3 (_2 h34 h35) h4 (_2 h5 h9) _r0 (_2 _r0 _r0)) (by decide +kernel)
lemma uCG2(ab:g=0->(i=1\/v=1)->e=0)(aa:g=0->r=1->w=1->k<=1)(ft:Frame j l i b v k r e w g a z u n D)(hj:4<=j)(hl:1<=l)(y:l+3<=j)(h:2<=l)(ad:l=5){cash:ℤ}(m:0<=cash)(d:8*k-4*w-34-31*i<=cash) :
  0<=7*k+32*r-29*e+7*w-32*g+52*i-52*v+32*((2:ℤ)^l*D)+52*(if 0<g then e else 0)+5*cash:=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft;have c:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ hj) gd;have ae:g%8=0:=by omega
 have c:=Int.dvd_iff_emod_eq_zero.mp c;have z4:4∣z:=dvd_trans (show (2:ℤ)^2∣2^j from pow_dvd_pow _ (by omega)) zd
 have de:=upM j l g (2^l) u D z (k-r+w) (.inl y) rfl gd zd (by linarith only[ord]) lo
 have o:=de.2 h;have f:4∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^2∣2^l from pow_dvd_pow _ h) _
 have t:(k-r+w)%2=0:=by
  have he:(2:ℤ)∣2^l:=by simpa using pow_dvd_pow (2:ℤ) hl
  have hm: (2:ℤ)∣2^l*u:=dvd_mul_of_dvd_left he _;omega
 have p:256∣g:=dvd_trans (show (2:ℤ)^8∣2^j from pow_dvd_pow _ (by omega)) gd
 have zp:256∣z:=dvd_trans (show (2:ℤ)^8∣2^j from pow_dvd_pow _ (by omega)) zd
 have q:32∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^5∣2^l from pow_dvd_pow _ (by omega)) _
 have s:32∣k-r+w:=by
  have hu:32∣(2:ℤ)^l*u:=dvd_mul_of_dvd_left (show (2:ℤ)^5∣2^l from pow_dvd_pow _ (by omega)) _
  rw[ord] at hu;omega
 have db:-32<=(2:ℤ)^l*D:=by rw[ad];norm_num;omega
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 .rw[if_neg (by omega : ¬0<g),mul_zero,add_zero]
  exact uCVA st an c t f o g0 wi zero z3 zl (ab g0) (aa g0) db p q s m d
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 .have pay:=uCVB st an c t f o ge ve gr far fd wf wc db p q s m d
  rw[if_pos (by omega:0<g)]
  linarith only[pay]
 .have pay:=uCVC st an c t f o ge ve kn vr lg db p q s m d
  rw[if_pos (by omega:0<g)]
  linarith only[pay]
 have bl:24*((2:ℤ)^l*D) < -g->(8*((2:ℤ)^l*D)=-g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w))) \/
   (16*((2:ℤ)^l*D)=-g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w))) \/
   (((2:ℤ)^l*D)=-2/\g<=40/\(k-r+w)%4=2):=by
  intro ac;have x:=upK j l g (2^l) u D (by omega) (.inl y) rfl gd (by omega) lo ac
  rw[zz,zero_add] at ord;rw[ord] at x;rcases x with h|h|⟨h1,hg,h2⟩
  .exact Or.inl h
  .exact Or.inr (Or.inl h)
  .exact Or.inr (Or.inr ⟨h1,by omega,h2⟩)
 have pay:=uCVD st an c t f o ge ve wm wv va wp bl db p q s m d;rw[if_pos (by omega:0<g)]
 linarith only[pay]
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTLongLow69
section ProofsTLongArc69
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 1800000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D d:ℤ}{j l:ℕ}
private lemma uCT8(s:Site i b v k r e w)(an:0<=a)(x:g%16=0)(j:(k-r+w)%2=0)(aa:4∣d)(dp:_TDP g k r w d)(p:g=0)(wi:w<=r+i)(m:w<0 -> -w<=k)(t:v=1->2<=r/\w<=0/\(w<0->1-w<=k))(zl:-(k-r+w)<=d\/k-r+w<=d)(f:(i=1\/v=1)->e=0)(l:r=1->w=1->k<=1)(db:-16<=d)(gp:128∣g)(pd:16∣d)(pt:16∣k-r+w) :
  0<=26*k+26*r-52*e-5*w-26*g+47*i-79*v+26*d:=by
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
private lemma uCT9(h:Site i b v k r e w)(n:0<=a)(j:g%16=0)(x:(k-r+w)%2=0)(m:4∣d)(c:_TDP g k r w d)(f:4<=g)(y:v=1->e=1)(q:g<=r)(l:2*g<=w+r\/2*g-i<=r)(o:5*g<=4*r\/2*g<=w+r)(z:w<=r+i\/w=2*g+a-r)(wc:w<=2*r+i)(db:-16<=d)(p:128∣g)(s:16∣d)(t:16∣k-r+w) :
  0<=26*k+26*r+5*e-5*w-26*g+47*i-79*v+26*d:=by
 rcases h with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩;have h0:=ii;have h2:=bn;have h4:=_t4 iv;have h5:=en;have h8:=_t8 k0;have h9:=_t9 so;have h16:=_t16 c f;have h18:0<=g-128:=by omega
 have h20:0<=r-g:=by omega
 have h21:0<=w+r-2*g\/0<=r+i-2*g:=by omega
 by_contra! bad65
 have bad:0 <=-1-((26)*k+(26)*r+(5)*e+(-5)*w+(-26)*g+(47)*i+(-79)*v+(26)*d):=by clear*-bad65;omega
 obtain h21|h21:=h21
 .linarith only[bad,h0,h16,h18,h2,h20,h21,h4,h5,h9]
 .linarith only[bad,h0,h16,h18,h2,h21,h4,h5,h8,h9]
private lemma uCUA(n:Site i b v k r e w)(q:0<=a)(o:g%16=0)(y:(k-r+w)%2=0)(p:4∣d)(s:_TDP g k r w d)(t:4<=g)(l:v=1->e=1)(f:k=r-w)(m:v=1->2<=r)(h:g-d<=r+i)(db:-16<=d)(c:128∣g)(j:16∣d)(x:16∣k-r+w) :
  0<=26*k+26*r+5*e-5*w-26*g+47*i-79*v+26*d:=by
 rcases n with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩;have h0:=ii;have h2:=bn;have h4:=_t4 iv;have h5:=en;have h8:=_t8 k0;have h9:=_t9 so;have h22:0<=r+i-g+d:=by clear*-ii bn vn iv en eu er rn k0 so h f m c j l;omega
 have h23:0<=d+r+2*i-g-e:=by clear*-ii bn vn iv en eu er rn k0 so h f m c j l;omega
 have h24:0<=r-3*v:=by clear*-ii bn vn iv en eu er rn k0 so h f m c j l;omega
 have h34:0<=d-g\/0<=r-15:=by clear*-ii bn vn iv en eu er rn k0 so h f m c j l;omega
 have h36:0<=3*k+3*i-r-4*v-b:=by clear*-ii bn vn iv en eu er rn k0 so h f m c j l;omega
 by_contra! bad65
 have bad:0 <=-1-((26)*k+(26)*r+(5)*e+(-5)*w+(-26)*g+(47)*i+(-79)*v+(26)*d):=by clear*-bad65;omega
 obtain h34|h34:=h34
 .linarith only[bad,h2,h22,h24,h34,h36,h5,h8,h9]
 .linarith only[bad,h0,h2,h23,h34,h36,h4,h5,h9]
private lemma uCUB(s:Site i b v k r e w)(f:0<=a)(t:g%16=0)(z:(k-r+w)%2=0)(l:4∣d)(o:_TDP g k r w d)(q:4<=g)(ve:v=1->e=1)(c:w=2*g+a-r)(wv:w<=2*r+i-4*v)(va:v=1->a=1)(wp:5*w<=4*g+4*r-2*e+5*i+2)(m:24*d < -g->(8*d=-g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w))) \/
   (16*d=-g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w))) \/
   (d=-2/\g<=40/\(k-r+w)%4=2))(db:-16<=d)(x:128∣g)(n:16∣d)(y:16∣k-r+w) :
  0<=26*k+26*r+5*e-5*w-26*g+47*i-79*v+26*d:=by
 rcases s with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩;have h0:=ii;have h2:=bn;have h3:=vn;have h4:=_t4 iv;have h5:=en;have h6:=_t6 eu;have h9:=_t9 so;have h10:=f;have h11:=_t11 er;have h16:=_t16 o q;have h17:0<=d+16:=by omega
 have h18:0<=g-128:=by omega
 have h20:0<=w-2*g-a+r/\0 <=-(w-2*g-a+r):=by omega
 have h21:0<=2*r+i-4*v-w:=by omega
 have h22:0<=4*g+4*r-2*e+5*i+2-5*w:=by omega
 have h23:0 <=-v\/0<=a-1/\0<=1-a:=by lia
 have h25:0<=g+24*d\/0<=8*d+g/\0 <=-8*d-g/\0<=g-3*(g/3)-1\/0<=16*d+g/\0 <=-16*d-g/\0<=g-3*(g/3)-1:=by clear*-m n;lia
 have h26:0<=g+24*d\/0<=8*d+g-1\/0 <=-8*d-g-1\/0<=9*g-8*(k-r+w)\/0<=8*(k-r+w)-11*g:=by clear*-m n;omega
 have h31:0<=3*r-2*g-a+2*i-3*v-1\/0<=3*(g/3)-g:=by
  by_cases cap:0<=3*r-2*g-a+2*i-3*v-1
  .exact Or.inl cap
  have h:i=0/\v=0/\w=2*r:=by clear*-cap c wv ii vn;omega
  have j:a+e<=1:=by clear*-wp c h;omega
  have l:3*(r-e)=2*g+a-3*e:=by clear*-c h;omega
  have p:a=e:=by clear*-er l j f en;omega
  have ze:a=0/\e=0:=by clear*-p j f en;omega
  right
  clear*-ze c h;omega
 by_contra! bad65
 have bad:0 <=-1-((26)*k+(26)*r+(5)*e+(-5)*w+(-26)*g+(47)*i+(-79)*v+(26)*d):=by clear*-bad65;omega
 exact _go 18 (_B 6 (_B 3 (_B 1 (_L g) (_B 2 (_L r) (_L e))) (_B 4 (_L i) (_B 5 (_L w) (_L k)))) (_B 9 (_B 7 (_L v) (_B 8 (_L d) (_L b))) (_B 10 (_L a) (_B 11 (_L (g/3)) (_L ((r-e)/2)))))) (_B 13 (_B 6 (_B 3 (_B 1 (_L (_p (_s (_n (-1)) (_a (_a (_a (_a (_a (_a (_a (_m 26 _v5) (_m 26 _v1)) (_m 5 _v2)) (_m (-5) _v4)) (_m (-26) _v0)) (_m 47 _v3)) (_m (-79) _v6)) (_m 26 _v7))))) (_B 2 (_L (_p _v3)) (_L (_p _v9)))) (_B 4 (_L _cq383_10) (_B 5 (_L _cq383_11) (_L _cq383_3)))) (_B 9 (_B 7 (_L (_p (_a _v7 (_n 16)))) (_B 8 (_L _cq383_16) (_L (_p _v8)))) (_B 11 (_B 10 (_L _cq383_4) (_L _cq383_5)) (_B 12 (_L _cq383_6) (_L _cq383_7))))) (_B 20 (_B 16 (_B 14 (_L _cq383_13) (_B 15 (_L _cq383_8) (_L _cq383_9))) (_B 18 (_B 17 (_L (_p _v6)) (_L _cq383_12)) (_B 19 (_L _cq383_0) (_L (_p _v2))))) (_B 23 (_B 21 (_L _cq383_2) (_B 22 (_L _cq383_1) (_L _0))) (_B 25 (_B 24 (_L _0) (_L _0)) (_B 26 (_L _0) (_L _0)))))) (_J 14 (_V 11 0x9c153c1324120d0e480ba8099c080b07a8023c010c00) (_J 14 (_J 17 (_C 11 42 (_J 15 (_V 3 0x10f03160207) (_J 15 (_Z 22 15) (_J 15 (_Z 5 15) (_J 15 (_V 11 0x2818041514140c121c10010f0c0904080f0714040c02) (_V 11 0x50181414401174100d0f3c0b400a1a070d0528040400))))) (_J 15 (_V 3 0x10f03160207) (_J 15 (_Z 22 15) (_J 15 (_Z 5 15) (_J 15 (_V 11 0x14c0a55904ff048483c05e0289014c0a20141d041405e0282c4011400) (_J 13 (_C 1 86 (_C 3 0 (_V 10 0x3c1a281914137c1138100d0f7c0a1a070d050400) (_V 10 0x50029a04400a600df0293410f012d0a5818b028d7c0c0b700a1808802831400)) (_V 9 0x2200a640570293410f012d0a5818b028d7c0c0b700a1805002811400)) (_V 11 0x1280a63e04c06d0291410f25167419440b02280a280cc028694031400))))))) (_Z 23 17)) (_V 11 0x6815281318120d0e300b700968080307700228010800))) 22 (_6 bad (_2 h0 h10) h11.1 (_2 h11.2 h16) h17 (_2 h18 h2) (_2 h20.1 h20.2) (_2 h21 h22) h23 (_2 h25 h26) (_2 h3 h31) (_2 h4 h5) h6 (_2 h9 _r0) (_2 _r0 _r0) (_2 _r0 _r0)) (by decide +kernel)
lemma uCGr(y:g=0->(i=1\/v=1)->e=0)(x:g=0->r=1->w=1->k<=1)(ft:Frame j l i b v k r e w g a z u n D)(hj:4<=j)(hl:1<=l)(t:l+3<=j)(h:2<=l)(ab:l=4) :
  0<=26*k+26*r-52*e-5*w-26*g+47*i-79*v+26*((2:ℤ)^l*D)+57*(if 0<g then e else 0):=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft;have c:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ hj) gd;have ac:g%8=0:=by omega
 have c:=Int.dvd_iff_emod_eq_zero.mp c;have z4:4∣z:=dvd_trans (show (2:ℤ)^2∣2^j from pow_dvd_pow _ (by omega)) zd
 have de:=upM j l g (2^l) u D z (k-r+w) (.inl t) rfl gd zd (by linarith only[ord]) lo
 have f:=de.2 h;have d:4∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^2∣2^l from pow_dvd_pow _ h) _
 have q:(k-r+w)%2=0:=by
  have he:(2:ℤ)∣2^l:=by simpa using pow_dvd_pow (2:ℤ) hl
  have hm: (2:ℤ)∣2^l*u:=dvd_mul_of_dvd_left he _;omega
 have m:128∣g:=dvd_trans (show (2:ℤ)^7∣2^j from pow_dvd_pow _ (by omega)) gd
 have zp:128∣z:=dvd_trans (show (2:ℤ)^7∣2^j from pow_dvd_pow _ (by omega)) zd
 have o:16∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^4∣2^l from pow_dvd_pow _ (by omega)) _
 have p:16∣k-r+w:=by
  have hu:16∣(2:ℤ)^l*u:=dvd_mul_of_dvd_left (show (2:ℤ)^4∣2^l from pow_dvd_pow _ (by omega)) _
  rw[ord] at hu;omega
 have db:-16<=(2:ℤ)^l*D:=by rw[ab];norm_num;omega
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 .rw[if_neg (by omega : ¬0<g),mul_zero,add_zero]
  exact uCT8 st an c q d f g0 wi zero z3 zl (y g0) (x g0) db m o p
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 .have pay:=uCT9 st an c q d f ge ve gr far fd wf wc db m o p
  rw[if_pos (by omega:0<g)]
  linarith only[pay]
 .have pay:=uCUA st an c q d f ge ve kn vr lg db m o p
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
 have pay:=uCUB st an c q d f ge ve wm wv va wp bl db m o p;rw[if_pos (by omega:0<g)]
 linarith only[pay]
end ProximityPrize.SubmissionBinaryLower.T60
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 1800000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D d:ℤ}{j l:ℕ}
private lemma uCUW(s:Site i b v k r e w)(an:0<=a)(x:g%16=0)(j:(k-r+w)%2=0)(aa:4∣d)(dp:_TDP g k r w d)(p:g=0)(wi:w<=r+i)(m:w<0 -> -w<=k)(t:v=1->2<=r/\w<=0/\(w<0->1-w<=k))(zl:-(k-r+w)<=d\/k-r+w<=d)(f:(i=1\/v=1)->e=0)(l:r=1->w=1->k<=1)(db:-16<=d)(gp:128∣g)(pd:16∣d)(pt:16∣k-r+w) :
  0<=57*k+57*r-114*e-11*w-57*g+129*i-138*v+57*d:=by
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
private lemma uCUX(h:Site i b v k r e w)(n:0<=a)(j:g%16=0)(x:(k-r+w)%2=0)(m:4∣d)(c:_TDP g k r w d)(f:4<=g)(y:v=1->e=1)(q:g<=r)(l:2*g<=w+r\/2*g-i<=r)(o:5*g<=4*r\/2*g<=w+r)(z:w<=r+i\/w=2*g+a-r)(wc:w<=2*r+i)(db:-16<=d)(p:128∣g)(s:16∣d)(t:16∣k-r+w) :
  0<=57*k+57*r-15*e-11*w-57*g+129*i-138*v+57*d:=by
 rcases h with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩;have h0:=ii;have h2:=bn;have h4:=_t4 iv;have h6:=_t6 eu;have h8:=_t8 k0;have h9:=_t9 so;have h16:=_t16 c f;have h18:0<=g-128:=by omega
 have h20:0<=r-g:=by omega
 have h21:0<=w+r-2*g\/0<=r+i-2*g:=by omega
 by_contra! bad65
 have bad:0 <=-1-((57)*k+(57)*r+(-15)*e+(-11)*w+(-57)*g+(129)*i+(-138)*v+(57)*d):=by clear*-bad65;omega
 obtain h21|h21:=h21
 .linarith only[bad,h0,h16,h18,h2,h20,h21,h4,h6,h9]
 .linarith only[bad,h0,h16,h18,h2,h21,h4,h6,h8,h9]
private lemma uCUY(n:Site i b v k r e w)(q:0<=a)(o:g%16=0)(y:(k-r+w)%2=0)(p:4∣d)(s:_TDP g k r w d)(t:4<=g)(l:v=1->e=1)(f:k=r-w)(m:v=1->2<=r)(h:g-d<=r+i)(db:-16<=d)(c:128∣g)(j:16∣d)(x:16∣k-r+w) :
  0<=57*k+57*r-15*e-11*w-57*g+129*i-138*v+57*d:=by
 rcases n with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩;have h2:=bn;have h4:=_t4 iv;have h8:=_t8 k0;have h9:=_t9 so;have h22:0<=r+i-g+d:=by clear*-ii bn vn iv en eu er rn k0 so h f m c j l;omega
 have h23:0<=d+r+2*i-g-e:=by clear*-ii bn vn iv en eu er rn k0 so h f m c j l;omega
 have h25:0<=k+i-3*v:=by clear*-ii bn vn iv en eu er rn k0 so h f m c j l;omega
 have h33:0<=d-g+r\/0 <=-i\/0<=r-3:=by clear*-ii bn vn iv en eu er rn k0 so h f m c j l;omega
 have h36:0<=3*k+3*i-r-4*v-b:=by clear*-ii bn vn iv en eu er rn k0 so h f m c j l;omega
 by_contra! bad65
 have bad:0 <=-1-((57)*k+(57)*r+(-15)*e+(-11)*w+(-57)*g+(129)*i+(-138)*v+(57)*d):=by clear*-bad65;omega
 exact _go 14 (_B 4 (_B 2 (_B 1 (_L g) (_L r)) (_B 3 (_L e) (_L i))) (_B 6 (_B 5 (_L w) (_L k)) (_B 7 (_L v) (_B 8 (_L d) (_L b))))) (_B 5 (_B 2 (_B 1 (_L _cq383_38) (_L (_p _v8))) (_B 3 (_L _cq383_30) (_B 4 (_L _cq383_19) (_L _cq383_17)))) (_B 7 (_B 6 (_L _cq383_39) (_L _cq383_18)) (_B 8 (_L _cq383_0) (_B 9 (_L _cq383_14) (_L _cq383_1))))) (_J 5 (_V 8 0x21090b0821055e042d035d0221010300) (_J 5 (_V 8 0x21090b0821055e042d037e0221010300) (_V 9 0x37093707160616056d044b03d2024d010500))) 10 (_8 bad h2 h22 (_2 h23 h25) h33 h36 h4 (_2 h8 h9)) (by decide +kernel)
private lemma uCUZ(s:Site i b v k r e w)(f:0<=a)(t:g%16=0)(z:(k-r+w)%2=0)(l:4∣d)(o:_TDP g k r w d)(q:4<=g)(ve:v=1->e=1)(c:w=2*g+a-r)(wv:w<=2*r+i-4*v)(va:v=1->a=1)(wp:5*w<=4*g+4*r-2*e+5*i+2)(m:24*d < -g->(8*d=-g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w))) \/
   (16*d=-g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w))) \/
   (d=-2/\g<=40/\(k-r+w)%4=2))(db:-16<=d)(x:128∣g)(n:16∣d)(y:16∣k-r+w) :
  0<=57*k+57*r-15*e-11*w-57*g+129*i-138*v+57*d:=by
 rcases s with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩;have h0:=ii;have h2:=bn;have h3:=vn;have h5:=en;have h6:=_t6 eu;have h9:=_t9 so;have h10:=f;have h11:=_t11 er;have h16:=_t16 o q;have h17:0<=d+16:=by omega
 have h18:0<=g-128:=by omega
 have h20:0<=w-2*g-a+r/\0 <=-(w-2*g-a+r):=by omega
 have h21:0<=2*r+i-4*v-w:=by omega
 have h22:0<=4*g+4*r-2*e+5*i+2-5*w:=by omega
 have h23:0 <=-v\/0<=a-1/\0<=1-a:=by lia
 have h25:0<=g+24*d\/0<=8*d+g/\0 <=-8*d-g/\0<=g-3*(g/3)-1\/0<=16*d+g/\0 <=-16*d-g/\0<=g-3*(g/3)-1:=by clear*-m n;lia
 have h26:0<=g+24*d\/0<=8*d+g-1\/0 <=-8*d-g-1\/0<=9*g-8*(k-r+w)\/0<=8*(k-r+w)-11*g:=by clear*-m n;omega
 have h31:0<=3*r-2*g-a+2*i-3*v-1\/0<=3*(g/3)-g:=by
  by_cases cap:0<=3*r-2*g-a+2*i-3*v-1
  .exact Or.inl cap
  have h:i=0/\v=0/\w=2*r:=by clear*-cap c wv ii vn;omega
  have j:a+e<=1:=by clear*-wp c h;omega
  have l:3*(r-e)=2*g+a-3*e:=by clear*-c h;omega
  have p:a=e:=by clear*-er l j f en;omega
  have ze:a=0/\e=0:=by clear*-p j f en;omega
  right
  clear*-ze c h;omega
 by_contra! bad65
 have bad:0 <=-1-((57)*k+(57)*r+(-15)*e+(-11)*w+(-57)*g+(129)*i+(-138)*v+(57)*d):=by clear*-bad65;omega
 exact _go 19 (_B 6 (_B 3 (_B 1 (_L g) (_B 2 (_L r) (_L e))) (_B 4 (_L i) (_B 5 (_L w) (_L k)))) (_B 9 (_B 7 (_L v) (_B 8 (_L d) (_L b))) (_B 10 (_L a) (_B 11 (_L (g/3)) (_L ((r-e)/2)))))) (_B 14 (_B 7 (_B 3 (_B 1 (_L _cq383_38) (_B 2 (_L (_p _v3)) (_L (_p _v9)))) (_B 5 (_B 4 (_L _cq383_10) (_L _cq383_11)) (_B 6 (_L _cq383_3) (_L (_p (_a _v7 (_n 16))))))) (_B 10 (_B 8 (_L _cq383_16) (_B 9 (_L (_p _v8)) (_L _cq383_4))) (_B 12 (_B 11 (_L _cq383_5) (_L _cq383_6)) (_B 13 (_L _cq383_7) (_L _cq383_13))))) (_B 21 (_B 17 (_B 15 (_L _cq383_8) (_B 16 (_L _cq383_9) (_L (_p _v6)))) (_B 19 (_B 18 (_L _cq383_12) (_L (_p _v2))) (_B 20 (_L _cq383_2) (_L _cq383_1)))) (_B 25 (_B 23 (_B 22 (_L _0) (_L _0)) (_B 24 (_L _0) (_L _0))) (_B 27 (_B 26 (_L _0) (_L _0)) (_B 28 (_L _0) (_L _0)))))) (_J 14 (_V 11 0x201029402e00a4eac3ab03006c028b09f80a2420102888d0709f80a081cc02814800) (_J 14 (_J 17 (_J 15 (_V 3 0x10f03150207) (_J 15 (_Z 21 15) (_J 15 (_Z 5 15) (_J 15 (_V 11 0x5b00a50096029301300a413c3c19c028905b00a20501c047428506700a080c602812800) (_C 5 91 (_C 11 42 (_V 11 0x58029801280a4c07a029102480a40e43ce02c07a028a72073905b0040800) (_C 9 1 (_V 11 0x86029903c00a6006a029708100a441bc029001190a3c28a028a01080a1b0c1407802832000) (_C 4 171 (_V 6 0x101a08190817010f08091b07) (_J 13 (_C 3 0 (_C 5 90 (_V 7 0xa1b021a081c0412010f020c0307) (_V 10 0x14069c8706c46b8570c343c306c28178828681010200)) (_V 10 0x9880a6c16c029802980a48047428fd915010c0a30159028b0fb00a180b602832800)) (_Z 27 25))))) (_V 9 0xb017781301700a448c3d1c5405c028a04000a1804a02810800)))))) (_Z 22 17)) (_V 11 0x402029405c00a4c080428e01580a300d8028b13f00a2440202886f0713f00a0839802819000))) 21 (_6 bad (_2 h0 h10) (_2 h11.1 h11.2) (_2 h16 h17) h18 (_2 h2 h20.1) (_2 h20.2 h21) (_2 h22 h23) h25 (_2 h26 h3) (_2 h31 h5) (_2 h6 h9) (_2 _r0 _r0) (_2 _r0 _r0) (_2 _r0 _r0) (_2 _r0 _r0)) (by decide +kernel)
lemma uCGs(y:g=0->(i=1\/v=1)->e=0)(x:g=0->r=1->w=1->k<=1)(ft:Frame j l i b v k r e w g a z u n D)(hj:4<=j)(hl:1<=l)(t:l+3<=j)(h:2<=l)(ab:l=4) :
  0<=57*k+57*r-114*e-11*w-57*g+129*i-138*v+57*((2:ℤ)^l*D)+99*(if 0<g then e else 0):=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft;have c:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ hj) gd;have ac:g%8=0:=by omega
 have c:=Int.dvd_iff_emod_eq_zero.mp c;have z4:4∣z:=dvd_trans (show (2:ℤ)^2∣2^j from pow_dvd_pow _ (by omega)) zd
 have de:=upM j l g (2^l) u D z (k-r+w) (.inl t) rfl gd zd (by linarith only[ord]) lo
 have f:=de.2 h;have d:4∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^2∣2^l from pow_dvd_pow _ h) _
 have q:(k-r+w)%2=0:=by
  have he:(2:ℤ)∣2^l:=by simpa using pow_dvd_pow (2:ℤ) hl
  have hm: (2:ℤ)∣2^l*u:=dvd_mul_of_dvd_left he _;omega
 have m:128∣g:=dvd_trans (show (2:ℤ)^7∣2^j from pow_dvd_pow _ (by omega)) gd
 have zp:128∣z:=dvd_trans (show (2:ℤ)^7∣2^j from pow_dvd_pow _ (by omega)) zd
 have o:16∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^4∣2^l from pow_dvd_pow _ (by omega)) _
 have p:16∣k-r+w:=by
  have hu:16∣(2:ℤ)^l*u:=dvd_mul_of_dvd_left (show (2:ℤ)^4∣2^l from pow_dvd_pow _ (by omega)) _
  rw[ord] at hu;omega
 have db:-16<=(2:ℤ)^l*D:=by rw[ab];norm_num;omega
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 .rw[if_neg (by omega : ¬0<g),mul_zero,add_zero]
  exact uCUW st an c q d f g0 wi zero z3 zl (y g0) (x g0) db m o p
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 .have pay:=uCUX st an c q d f ge ve gr far fd wf wc db m o p
  rw[if_pos (by omega:0<g)]
  linarith only[pay]
 .have pay:=uCUY st an c q d f ge ve kn vr lg db m o p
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
 have pay:=uCUZ st an c q d f ge ve wm wv va wp bl db m o p;rw[if_pos (by omega:0<g)]
 linarith only[pay]
end ProximityPrize.SubmissionBinaryLower.T60
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 1800000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D d:ℤ}{j l:ℕ}
private lemma uCUy(s:Site i b v k r e w)(z:0<=a)(x:g%16=0)(n:(k-r+w)%2=0)(y:4∣d)(dp:_TDP g k r w d)(p:g=0)(wi:w<=r+i)(c:w<0 -> -w<=k)(f:v=1->2<=r/\w<=0/\(w<0->1-w<=k))(zl:-(k-r+w)<=d\/k-r+w<=d)(o:(i=1\/v=1)->e=0)(t:r=1->w=1->k<=1)(db:-16<=d)(gp:128∣g)(pd:16∣d)(q:16∣k-r+w){cash:ℤ}(l:0<=cash)(j:8*k-4*w-34-31*i<=cash) :
  0<=19*k+21*r-40*e-3*w-21*g+38*i-49*v+21*d+1*cash:=by
 rcases s with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩;have m:i≠1/\v≠1\/e=0:=by by_cases h:i=1\/v=1;exact Or.inr (o h);push Not at h;exact Or.inl h
 have h0:=ii;have h2:=bn;have h3:=vn;have h4:=_t4 iv;have h6:=_t6 eu;have h8:=_t8 k0;have h9:=_t9 so;have h11:=_t11 er;have h15:0<=k-r+w-16*((k-r+w)/16)/\0 <=-(k-r+w-16*((k-r+w)/16)):=by clear*-q;omega
 have h16:0<=d+16:=by clear*-db;omega
 have h17:0 <=-i\/0 <=-e:=by clear*-m ii vn iv;omega
 have h19:0 <=-v\/0 <=-e:=by clear*-m ii vn iv;omega
 have h20:0<=g/\0 <=-(g):=by clear*-p;omega
 have h21:0<=r+i-w:=by clear*-wi;omega
 have h23:0 <=-v\/0<=r-2/\0 <=-w:=by clear*-vn ii iv f;omega
 have h25:0<=d+k-r+w\/0<=d-k+r-w:=by clear*-zl;omega
 have h26:0<=w+2*k+3*i-e:=by clear*-ii n er eu c k0;omega
 have h27:0<=w+2*k+3*i-3*v:=by clear*-ii vn iv f c k0 so bn;omega
 have h28:0<=r-e:=by clear*-er eu en rn;omega
 have h29:0<=r-2*v:=by clear*-iv ii vn f rn;omega
 have h30:0<=d+r+2*i-e\/0<=d+k+i:=by clear*-zl wi c ii n er eu k0;omega
 have h31:0<=k+w+i:=by clear*-ii k0 c;omega
 have h32:0<=k+w+i-v:=by clear*-ii k0 c f so bn vn iv;omega
 have h34:0<=cash:=by clear*-l j;omega
 have h35:0<=cash-8*k+4*w+34+31*i:=by clear*-l j;omega
 by_contra! bad65
 have bad:0 <=-1-((19)*k+(21)*r+(-40)*e+(-3)*w+(-21)*g+(38)*i+(-49)*v+(21)*d+(1)*cash):=by clear*-bad65;lia
 exact _go 14 (_B 7 (_B 3 (_B 1 (_L g) (_B 2 (_L r) (_L e))) (_B 5 (_B 4 (_L i) (_L w)) (_B 6 (_L k) (_L v)))) (_B 10 (_B 8 (_L d) (_B 9 (_L b) (_L (0:ℤ)))) (_B 12 (_B 11 (_L (0:ℤ)) (_L ((r-e)/2))) (_B 13 (_L cash) (_L ((k-r+w)/16)))))) (_B 16 (_B 8 (_B 4 (_B 2 (_B 1 (_L (_p (_s (_n (-1)) (_a (_a (_a (_a (_a (_a (_a (_a (_m 19 _v5) (_m 21 _v1)) (_m (-40) _v2)) (_m (-3) _v4)) (_m (-21) _v0)) (_m 38 _v3)) (_m (-49) _v6)) (_m 21 _v7)) (_m 1 _v12))))) (_L (_p _v3))) (_B 3 (_L _cq383_10) (_L _cq383_11))) (_B 6 (_B 5 (_L _cq383_31) (_L _cq383_32)) (_B 7 (_L (_p (_a _v7 (_n 16)))) (_L _cq383_20)))) (_B 12 (_B 10 (_B 9 (_L _cq383_21) (_L (_p _v8))) (_B 11 (_L (_p _v0)) (_L (_p (_g _v0))))) (_B 14 (_B 13 (_L (_p (_s (_a _v1 _v3) _v4))) (_L _cq383_37)) (_B 15 (_L _cq383_22) (_L (_p (_s (_a (_a _v4 (_m 2 _v5)) (_m 3 _v3)) _v2))))))) (_B 24 (_B 20 (_B 18 (_B 17 (_L _cq383_23) (_L (_p (_s _v1 _v2)))) (_B 19 (_L (_p (_s _v1 (_m 2 _v6)))) (_L (_p _v6)))) (_B 22 (_B 21 (_L _cq383_24) (_L (_p (_a (_a _v5 _v4) _v3)))) (_B 23 (_L _cq383_25) (_L (_p _v12))))) (_B 28 (_B 26 (_B 25 (_L _cq383_15) (_L _cq383_0)) (_B 27 (_L _cq383_2) (_L _cq383_14))) (_B 30 (_B 29 (_L _cq383_1) (_L _0)) (_B 31 (_L _0) (_L _0)))))) (_J 14 (_J 7 (_J 8 (_C 5 0 (_V 11 0x2e1d161c011727132811150e020c150b16091e070100) (_C 13 0 (_V 11 0x60029e161d161a01171211150e150b3108180526010100) (_V 11 0x601e1a1a01180e11150e220c150b31081b0706040100))) (_J 13 (_C 13 0 (_V 11 0x201d01171212150e0d0d160c150b2808020510010100) (_V 11 0x601d01180e12150e150d220c150b28081b0706040100)) (_V 10 0x11803176212540e641d460d540ba00879010400))) (_C 13 0 (_V 12 0x98029d0d1c061779127e0e5d0c7e0b0d09f007260560010600) (_V 11 0x601d1b1901180b120311150e220c150b250706040100))) (_J 7 (_J 8 (_C 2 0 (_V 10 0x241d011c01170f10040f150e150b010916070100) (_C 5 0 (_V 7 0x41e011d011c0413010f01090607) (_J 20 (_V 9 0x161e161a01171214030e150b310802010100) (_C 13 (-1) (_V 11 0x54029f011e281a011712161514150b1f08010715050100) (_V 11 0x48029f161e161a01171211150e150b3108120426010100))))) (_V 10 0x11c01170f10040f150e150b0109240816070100)) (_C 3 0 (_V 10 0x161d011c01170f10040f150e150b010924070100) (_C 13 (-1) (_C 11 7 (_V 8 0x21f101e011901150113010701050103) (_V 12 0x2a1f351d031c0d1b25190117150b03091307150615020100)) (_V 11 0x48029e1d1d161b0d1901171212150e150b280712040100))))) 29 (_6 (_2 bad h0) (_2 h11.1 h11.2) (_2 h15.1 h15.2) (_2 h16 h17) (_2 h19 h2) (_2 h20.1 h20.2) (_2 h21 h23) (_2 h25 h26) (_2 h27 h28) (_2 h29 h3) (_2 h30 h31) (_2 h32 h34) (_2 h35 h4) (_2 h6 h8) (_2 h9 _r0) (_2 _r0 _r0)) (by decide +kernel)
private lemma uCUz(l:Site i b v k r e w)(p:0<=a)(m:g%16=0)(z:(k-r+w)%2=0)(o:4∣d)(h:_TDP g k r w d)(j:4<=g)(ve:v=1->e=1)(t:g<=r)(n:2*g<=w+r\/2*g-i<=r)(q:5*g<=4*r\/2*g<=w+r)(wf:w<=r+i\/w=2*g+a-r)(wc:w<=2*r+i)(db:-16<=d)(s:128∣g)(x:16∣d)(y:16∣k-r+w){cash:ℤ}(f:0<=cash)(c:8*k-4*w-34-31*i<=cash) :
  0<=19*k+21*r+6*e-3*w-21*g+38*i-49*v+21*d+1*cash:=by
 rcases l with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩;have h2:=bn;have h4:=_t4 iv;have h5:=en;have h8:=_t8 k0;have h9:=_t9 so;have h16:=_t16 h j;have h18:0<=g-128:=by omega
 have h20:0<=r-g:=by omega
 have h21:0<=w+r-2*g\/0<=r+i-2*g:=by lia
 have h25:0<=cash:=by clear*-f c;omega
 have h26:0<=cash-8*k+4*w+34+31*i:=by clear*-f c;omega
 by_contra! bad65
 have bad:0 <=-1-((19)*k+(21)*r+(6)*e+(-3)*w+(-21)*g+(38)*i+(-49)*v+(21)*d+(1)*cash):=by clear*-bad65;omega
 obtain h21|h21:=h21
 .linarith only[bad,h16,h18,h2,h20,h21,h25,h26,h4,h5,h9]
 .linarith only[bad,h16,h18,h2,h21,h25,h26,h4,h5,h8,h9]
private lemma uCU0(p:Site i b v k r e w)(t:0<=a)(q:g%16=0)(te:(k-r+w)%2=0)(s:4∣d)(x:_TDP g k r w d)(y:4<=g)(l:v=1->e=1)(f:k=r-w)(m:v=1->2<=r)(h:g-d<=r+i)(db:-16<=d)(c:128∣g)(j:16∣d)(z:16∣k-r+w){cash:ℤ}(o:0<=cash)(n:8*k-4*w-34-31*i<=cash) :
  0<=19*k+21*r+6*e-3*w-21*g+38*i-49*v+21*d+1*cash:=by
 rcases p with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩;have h2:=bn;have h4:=_t4 iv;have h5:=en;have h8:=_t8 k0;have h9:=_t9 so;have h22:0<=r+i-g+d:=by clear*-ii bn vn iv en eu er rn k0 so h f m c j l;omega
 have h25:0<=k+i-3*v:=by clear*-ii bn vn iv en eu er rn k0 so h f m c j l;omega
 have h33:0<=d-g+r\/0 <=-i\/0<=r-3:=by clear*-ii bn vn iv en eu er rn k0 so h f m c j l;omega
 have h36:0<=3*k+3*i-r-4*v-b:=by clear*-ii bn vn iv en eu er rn k0 so h f m c j l;omega
 have h37:0<=cash:=by clear*-o n;omega
 by_contra! bad65
 have bad:0 <=-1-((19)*k+(21)*r+(6)*e+(-3)*w+(-21)*g+(38)*i+(-49)*v+(21)*d+(1)*cash):=by clear*-bad65;omega
 exact _go 12 (_B 6 (_B 3 (_B 1 (_L g) (_B 2 (_L r) (_L e))) (_B 4 (_L i) (_B 5 (_L w) (_L k)))) (_B 9 (_B 7 (_L v) (_B 8 (_L d) (_L b))) (_B 11 (_B 10 (_L (0:ℤ)) (_L (0:ℤ))) (_B 12 (_L (0:ℤ)) (_L cash))))) (_B 5 (_B 2 (_B 1 (_L _cq383_40) (_L (_p _v8))) (_B 3 (_L _cq383_30) (_B 4 (_L _cq383_17) (_L _cq383_39)))) (_B 8 (_B 6 (_L _cq383_18) (_B 7 (_L (_p _v12)) (_L _cq383_0))) (_B 9 (_L (_p _v2)) (_B 10 (_L _cq383_14) (_L _cq383_1))))) (_J 4 (_V 9 0x90a0209120803060f042503300209010300) (_J 4 (_V 9 0x90a0209120803060f0425033f0209010300) (_V 10 0xf0a1e0819070506070507042c03690216010500))) 11 (_8 bad h2 h22 (_2 h25 h33) h36 (_2 h37 h4) h5 (_2 h8 h9)) (by decide +kernel)
private lemma uCU1(y:Site i b v k r e w)(c:0<=a)(z:g%16=0)(te:(k-r+w)%2=0)(m:4∣d)(q:_TDP g k r w d)(t:4<=g)(ve:v=1->e=1)(f:w=2*g+a-r)(wv:w<=2*r+i-4*v)(va:v=1->a=1)(wp:5*w<=4*g+4*r-2*e+5*i+2)(o:24*d < -g->(8*d=-g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w))) \/
   (16*d=-g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w))) \/
   (d=-2/\g<=40/\(k-r+w)%4=2))(db:-16<=d)(gp:128∣g)(p:16∣d)(x:16∣k-r+w){cash:ℤ}(n:0<=cash)(j:8*k-4*w-34-31*i<=cash) :
  0<=19*k+21*r+6*e-3*w-21*g+38*i-49*v+21*d+1*cash:=by
 rcases y with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩;have h0:=ii;have h2:=bn;have h3:=vn;have h4:=_t4 iv;have h5:=en;have h9:=_t9 so;have h10:=c;have h11:=_t11 er;have h12:0<=a-2*(a/2)/\0<=1+2*(a/2)-a:=by clear*-c;omega
 have h15:0<=k-r+w-16*((k-r+w)/16)/\0 <=-(k-r+w-16*((k-r+w)/16)):=by clear*-x;omega
 have h16:=_t16 q t;have h17:0<=d+16:=by omega
 have h18:0<=g-128:=by omega
 have h20:0<=w-2*g-a+r/\0 <=-(w-2*g-a+r):=by omega
 have h21:0<=2*r+i-4*v-w:=by omega
 have h22:0<=4*g+4*r-2*e+5*i+2-5*w:=by omega
 have h23:0 <=-v\/0<=a-1/\0<=1-a:=by lia
 have h25:0<=g+24*d\/0<=8*d+g/\0 <=-8*d-g/\0<=g-3*(g/3)-1\/0<=16*d+g/\0 <=-16*d-g/\0<=g-3*(g/3)-1:=by clear*-o p;lia
 have h26:0<=g+24*d\/0<=8*d+g-1\/0 <=-8*d-g-1\/0<=9*g-8*(k-r+w)\/0<=8*(k-r+w)-11*g:=by clear*-o p;omega
 have h31:0<=3*r-2*g-a+2*i-3*v-1\/0<=3*(g/3)-g:=by
  by_cases cap:0<=3*r-2*g-a+2*i-3*v-1
  .exact Or.inl cap
  have h:i=0/\v=0/\w=2*r:=by clear*-cap f wv ii vn;omega
  have l:a+e<=1:=by clear*-wp f h;omega
  have m:3*(r-e)=2*g+a-3*e:=by clear*-f h;omega
  have s:a=e:=by clear*-er m l c en;omega
  have ze:a=0/\e=0:=by clear*-s l c en;omega
  right
  clear*-ze f h;omega
 have h34:0<=cash:=by clear*-n j;omega
 have h35:0<=cash-8*k+4*w+34+31*i:=by clear*-n j;omega
 by_contra! bad65
 have bad:0 <=-1-((19)*k+(21)*r+(6)*e+(-3)*w+(-21)*g+(38)*i+(-49)*v+(21)*d+(1)*cash):=by clear*-bad65;omega
 exact _go 23 (_B 7 (_B 3 (_B 1 (_L g) (_B 2 (_L r) (_L e))) (_B 5 (_B 4 (_L i) (_L w)) (_B 6 (_L k) (_L v)))) (_B 11 (_B 9 (_B 8 (_L d) (_L b)) (_B 10 (_L a) (_L (g/3)))) (_B 13 (_B 12 (_L ((r-e)/2)) (_L cash)) (_B 14 (_L ((k-r+w)/16)) (_L (a/2)))))) (_B 17 (_B 8 (_B 4 (_B 2 (_B 1 (_L _cq383_40) (_L (_p _v3))) (_B 3 (_L (_p _v9)) (_L _cq383_10))) (_B 6 (_B 5 (_L _cq383_11) (_L (_p (_s _v9 (_m 2 _v14))))) (_B 7 (_L _cq383_33) (_L _cq383_31)))) (_B 12 (_B 10 (_B 9 (_L _cq383_32) (_L _cq383_3)) (_B 11 (_L (_p (_a _v7 (_n 16)))) (_L _cq383_16))) (_B 14 (_B 13 (_L (_p _v8)) (_L _cq383_4)) (_B 15 (_L _cq383_5) (_B 16 (_L _cq383_6) (_L _cq383_7)))))) (_B 25 (_B 21 (_B 19 (_B 18 (_L _cq383_13) (_L _cq383_8)) (_B 20 (_L _cq383_9) (_L (_p _v6)))) (_B 23 (_B 22 (_L _cq383_12) (_L (_p _v12))) (_B 24 (_L _cq383_15) (_L _cq383_0)))) (_B 29 (_B 27 (_B 26 (_L (_p _v2)) (_L _cq383_1)) (_B 28 (_L _0) (_L _0))) (_B 31 (_B 30 (_L _0) (_L _0)) (_B 32 (_L _0) (_B 33 (_L _0) (_L _0))))))) (_J 18 (_V 12 0x1f6d029a615c0a67b05c2fb02960b3d0a4828982901fa20a3e977028d7db40a3028ac28ba5dc0a083360280) (_J 18 (_J 21 (_C 13 11 (_C 1 85 (_C 11 42 (_J 19 (_V 3 0x113031b020b) (_J 19 (_Z 27 19) (_J 19 (_Z 9 19) (_J 19 (_V 9 0x141e041a0c181c1401130c0d040c0f0b0c02) (_V 12 0x1200a7c605805c029502780a50e44ec03c058028e5c0b3f09900410021800))))) (_V 4 0x21f011e01190103)) (_C 14 0 (_J 19 (_V 3 0x113031b020b) (_J 19 (_Z 27 19) (_J 19 (_Z 9 19) (_J 19 (_V 12 0x1f00a6bc064a0586050744c098028d01f00a30282da424098028220012800) (_V 12 0xb3c029f2fc80a7845c0299801702680a58bde029507670a4c622c29b45f00a3804058038a16780a180ba0280))))) (_C 5 90 (_J 19 (_V 3 0x113031b020b) (_J 19 (_Z 27 19) (_J 19 (_Z 9 19) (_J 19 (_V 13 0x130029f01f00a6bc064a0586050744c098028d01f00a30282da424098028520012800) (_C 3 0 (_V 10 0x88217820101f3019081518140f131810550b0805) (_V 10 0xa280a840e0029e02500a641ea029828165f1301f30a6ec0404b8028a2800)))))) (_J 17 (_V 13 0xaf60a800cb029f23700a7407f82994e17071601960a540f3429b0b830a44958428a02370a2006582855500) (_V 3 0x21f01210105))))) (_V 12 0x8e8029d01160a647858069829502c60a6cc440cc3c05b028e18a60a2808e82873a021e00)) (_Z 28 21)) (_V 12 0x156029a04280a66405af4499040063028f07280a34156028c330b07280a0807602819000))) 27 (_6 (_2 bad h0) (_2 h10 h11.1) (_2 h11.2 h12.1) (_2 h12.2 h15.1) (_2 h15.2 h16) (_2 h17 h18) (_2 h2 h20.1) (_q h20.2 h21 h22) (_2 h23 h25) (_2 h26 h3) (_2 h31 h34) (_2 h35 h4) (_2 h5 h9) (_2 _r0 _r0) (_2 _r0 _r0) (_q _r0 _r0 _r0)) (by decide +kernel)
lemma uCGt(ab:g=0->(i=1\/v=1)->e=0)(aa:g=0->r=1->w=1->k<=1)(ft:Frame j l i b v k r e w g a z u n D)(hj:4<=j)(hl:1<=l)(y:l+3<=j)(h:2<=l)(ad:l=4){cash:ℤ}(m:0<=cash)(d:8*k-4*w-34-31*i<=cash) :
  0<=19*k+21*r-40*e-3*w-21*g+38*i-49*v+21*((2:ℤ)^l*D)+46*(if 0<g then e else 0)+1*cash:=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft;have c:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ hj) gd;have ae:g%8=0:=by omega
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
 have db:-16<=(2:ℤ)^l*D:=by rw[ad];norm_num;omega
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 .rw[if_neg (by omega : ¬0<g),mul_zero,add_zero]
  exact uCUy st an c t f o g0 wi zero z3 zl (ab g0) (aa g0) db p q s m d
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 .have pay:=uCUz st an c t f o ge ve gr far fd wf wc db p q s m d
  rw[if_pos (by omega:0<g)]
  linarith only[pay]
 .have pay:=uCU0 st an c t f o ge ve kn vr lg db p q s m d
  rw[if_pos (by omega:0<g)]
  linarith only[pay]
 have bl:24*((2:ℤ)^l*D) < -g->(8*((2:ℤ)^l*D)=-g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w))) \/
   (16*((2:ℤ)^l*D)=-g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w))) \/
   (((2:ℤ)^l*D)=-2/\g<=40/\(k-r+w)%4=2):=by
  intro ac;have x:=upK j l g (2^l) u D (by omega) (.inl y) rfl gd (by omega) lo ac
  rw[zz,zero_add] at ord;rw[ord] at x;rcases x with h|h|⟨h1,hg,h2⟩
  .exact Or.inl h
  .exact Or.inr (Or.inl h)
  .exact Or.inr (Or.inr ⟨h1,by omega,h2⟩)
 have pay:=uCU1 st an c t f o ge ve wm wv va wp bl db p q s m d;rw[if_pos (by omega:0<g)]
 linarith only[pay]
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTLongArc69
