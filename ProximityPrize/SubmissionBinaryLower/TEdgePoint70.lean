import ProximityPrize.SubmissionBinaryLower.TEdge70
import ProximityPrize.SubmissionBinaryLower.TShiftPoint70
set_option linter.all false

set_option Elab.async false

local notation:max "Q0" h:max t:max => ((by clear * - h;omega):t)
local notation:max "Q1" h:max => (by clear * - h;omega)
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 600000
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh jZ ubQ
structure brY (h g z u n d c x:ℤ):Prop where
 cn:0<=c
 kO:g-4*h<=c
 dbl:g=8*h->g<=c
 cov:z<=x
 simple:g=0->u=1->4*h<=x
 odd:g=4*h->0<u->u%4≠2/\u%4≠3
 KI:g=4*h->u=0->0<n->2<=d/\(4<=n->6<=d)
private lemma lMh{h z u d t x:ℤ}(q:4<=h)(s:0<=z)(zd:4*h∣z)(l:h*u=z+t)
    (p:-(u%2)<=d)(n:z<=x)(k:u=1->4*h<=x):
    (0<=h*d\/0<=-t-h\/0<=t-3*h\/0<=x-4*h) /\
    (0<=-t-h\/0<=t-h\/0<=t/\0<=-t) /\
    (0<=h*d\/0<=-t-h\/0<=t-h):=by
 obtain⟨m,hm⟩:=zd
 have j:t=h*(u-4*m):=by linear_combination -l-hm
 have g:0<=h:=by omega
 have e (b:ℤ)(hb:b<=u-4*m):h*b<=t:=j ▸ mul_le_mul_of_nonneg_left hb g
 have c (b:ℤ)(hb:u-4*m<=b):t<=h*b:=j ▸ mul_le_mul_of_nonneg_left hb g
 rcases lt_trichotomy (u-4*m) 0 with a|a|a
 ·have:=c (-1) (by omega);omega
 ·rw[a,mul_zero] at j
  have:=mul_nonneg g (show 0<=d by clear*-a p;omega)
  omega
 have:=e 1 (by omega)
 by_cases f:0<=d
 ·have:=mul_nonneg g f;omega
 by_cases o:3<=u-4*m
 ·have:=e 3 o;omega
 by_cases zero:z=0
 ·have r:m=0:=by
   rw[zero] at hm
   exact(mul_eq_zero.mp hm.symm).resolve_left (by omega)
  have:=k (by omega)
  omega
 have:=Int.le_of_dvd (show 0<z by omega) (show 4*h∣z from ⟨m,hm⟩)
 omega
private lemma lMe{h g u d t:ℤ}(v:4<=h)(s:4*h<=g)(j:g=4*h\/8*h<=g)
  (b:h*u=t)(w:-(u%2)<=d)(m:g=4*h->0<u->u%4≠2/\u%4≠3):
  (0<=g-8*h\/0<=h*d\/0<=5*h-t\/0<=t-9*h) /\
  (0<=t-h\/0<=-t-h\/0<=t/\0<=-t) /\
  (0<=h*d\/0<=t-h\/0<=-t-h) /\
  (0<=h*d\/0<=t-3*h\/0<=-t-3*h\/0<=t-h/\0<=h-t\/0<=-t-h/\0<=h+t) /\
  (0<=g-8*h\/0<=-t\/0<=h-t\/0<=t-4*h) /\
  (0<=g-8*h\/0<=h*d\/0<=h-t\/0<=t-5*h):=by
 have o:0<=h:=by omega
 have c (a:ℤ)(ha:a<=u):h*a<=t:=b ▸ mul_le_mul_of_nonneg_left ha o
 have e (a:ℤ)(ha:u<=a):t<=h*a:=b ▸ mul_le_mul_of_nonneg_left ha o
 have f (l:0<=d):0<=h*d:=mul_nonneg o l
 rcases lt_trichotomy u 0 with a|a|a
 ·have:=e (-1) (by omega)
  by_cases l:0<=d
  ·have:=f l;omega
  by_cases p:u<=-3
  ·have:=e (-3) p;omega
  have r:u= -1:=by omega
  rw[r] at b
  omega
 ·have:=f (by omega)
  rw[a] at b
  omega
 have:=c 1 (by omega)
 by_cases p:u=1
 ·rw[p] at b;omega
 by_cases l:0<=d
 ·have:=f l
  rcases j with n|q
  ·have:=m n a
   have:=c 4 (by omega);omega
  omega
 have:=c 3 (by omega)
 rcases j with n|q
 ·have:=m n a
  have:=c 5 (by omega)
  by_cases k:u=5
  ·rw[k] at b;omega
  have:=c 9 (by omega);omega
 omega
lemma b91{j l:ℕ}{i b v k r e w g a z u n d c x:ℤ}
 (lj:l+2=j)(hl:2<=l)(P:Frame j l i b v k r e w g a z u n d)
 (s:g=0->(i=1\/v=1)->e=0)(o:g=0->r=1->w=1->k<=1)
 (pay:brY ((2:ℤ)^l) g z u n d c x):
 cMX i v k r e w g a c x ((2:ℤ)^l*d) ((2:ℤ)^l):=by
 let h:ℤ:=2^l
 have m:4<=h:=pow_le_pow_right₀ (by decide:(1:ℤ)<=2) hl
 have hj:(2:ℤ)^j=4*h:=by rw[<-lj,pow_add];unfold h;ring
 have gd:4*h∣g:=hj ▸ P.gd
 have zd:4*h∣z:=hj ▸ P.zd
 obtain⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,_,_,ord,lo,cs⟩:=P
 change brY h g z u n d c x at pay
 obtain⟨cn,kO,dbl,cov,simple,odd,KI⟩:=pay
 change h*u=z+k-r+w at ord
 have T:0<=h*d+h:=by
  have hh:=mul_le_mul_of_nonneg_left (Q0 lo (-1<=d)) (Q0 m (0<=h))
  clear*-hh
  omega
 change cMX i v k r e w g a c x (h*d) h
 refine⟨⟨ii,vn,Q1 iv,en,Q1 eu,rn,Q1 ki,by clear*-so bn;omega,an,cn,zn.trans cov,T,Q1 er⟩,?_⟩
 simp only[cond_true] at cs
 rcases cs with ⟨I,W,ww,vh,_⟩|⟨gp,z0,ve,K⟩
 ·have no:r=1->w=1->False:=by
   intro rr M
   clear*-I s o m rr M en eu er zd ord ii iv ki so bn vn
   have e1:e=1:=by omega
   have i0:i≠1:=fun i1=>by have:=s I (.inl i1);omega
   have kl:=o I rr M
   have hm:h∣k:=by
    have H:h∣z:=dvd_trans (dvd_mul_left _ 4) zd
    rw[show k=h*u-z by omega]
    exact dvd_sub (dvd_mul_right _ _) H
   have:=Int.le_of_dvd (show 0<k by omega) hm
   omega
  obtain⟨p,q,r0⟩:=lMh (t:=k-r+w) m zn zd (Q1 ord) lo cov (simple I)
  exact Or.inl ⟨Q1 I,Q1 W,Q1 ww,
    by clear*-vh iv ii;omega,by clear*-vh iv ii;omega,Q1 iv,by clear*-no;by_contra! nh;exact no (by omega) (by omega),
    Q1 p,Q1 q,Q1 r0⟩
 right
 have L:=Int.le_of_dvd (Q0 gp (0<g)) gd
 have f:g=4*h\/8*h<=g:=by
  clear*-m L gd
  by_cases E:g=4*h
  ·exact .inl E
  have:=Int.le_of_dvd (show 0<g-4*h by omega) (dvd_sub gd (dvd_refl _))
  omega
 have G:0<=g-12*h\/0<=4*h-g\/0<=c-g:=by
  clear*-m L gd dbl f
  by_cases E:g=8*h
  ·have:=dbl E;omega
  rcases f with q|q
  ·omega
  have H:4*h∣8*h:=⟨2,by ring⟩
  have:=Int.le_of_dvd (show 0<g-8*h by omega) (dvd_sub gd H)
  omega
 obtain⟨a18,a19,a20,a21,a22,a23⟩:=lMe (t:=k-r+w) m L f (by clear*-z0 ord;omega) lo odd
 have B:0<=e-v:=by clear*-iv ii ve en;omega
 have C:0<=g-8*h\/0<=4*h-g:=Q1 f
 have D:0<=c-g+4*h:=Q1 kO
 have A:0<=g-4*h:=Q1 L
 rcases K with ⟨ge,Q,R,M,W⟩|⟨ke,N,vl,V,np,U⟩|⟨E,up,O,av⟩
 ·exact Or.inl ⟨A,B,C,D,G,
   Q1 a18,Q1 a19,Q1 a20,
   Q1 a21,Q1 a22,Q1 a23,
   Q1 ge,Q1 Q,Q1 R,
   Q1 M,Q1 W⟩
 ·change g-h*d<=r+i at N
  have le:0<=h*d-g\/0<=r+i-h:=by
   clear*-gd N
   by_cases ok:0<g-h*d
   ·have H:h∣g-h*d:=dvd_sub (dvd_trans (dvd_mul_left _ 4) gd) (dvd_mul_right _ _)
    have:=Int.le_of_dvd ok H
    omega
   omega
  have dn:=mul_nonneg (Q0 m (0<=h)) (show 0<=d by clear*-V lo;omega)
  have y:0<=g-8*h\/(0<=h*d-2*h/\(0<=h*d-6*h\/0<=3*h-a-2*g+w+r\/0<=6*h-2*g+r+i)):=by
   clear*-m f KI V np U
   rcases f with E|hi
   ·obtain⟨floor,rise⟩:=KI E V np
    right
    have F:=mul_le_mul_of_nonneg_left floor (Q0 m (0<=h))
    refine⟨by omega,?_⟩
    by_cases J:4<=n
    ·have:=mul_le_mul_of_nonneg_left (rise J) (Q0 m (0<=h))
     omega
    have S:=mul_le_mul_of_nonneg_left (show n<=3 by omega) (Q0 m (0<=h))
    change a+2*g-w-r<=h*n\/2*g-r-i<=2*(h*n) at U
    clear*-U S
    omega
   omega
  exact Or.inr (Or.inl ⟨A,B,C,D,G,
   Q1 a18,Q1 a19,Q1 a20,
   Q1 a21,Q1 a22,Q1 a23,
   Q1 ke,Q1 N,le,by clear*-vl iv ii;omega,
   dn,Q1 y,Q1 y⟩)
 ·exact Or.inr (Or.inr ⟨A,B,C,D,G,
   Q1 a18,Q1 a19,Q1 a20,
   Q1 a21,Q1 a22,Q1 a23,
   Q1 E,Q1 up,Q1 O,
   by clear*-av iv ii;omega⟩)
lemma lMf{a:oY}{s:TerminalPointNumbers}{j l:ℕ}(q:sS)(rate:q.Tt ((2:ℤ)^l))(I:2<=l){db G dt b u n D:ℤ}
  (t:aaH a s)(S:ukf db G dt a s)
  (H:l+2=j)(p:Frame j l a.qW b a.RO s.determinantRoot
    (2*s.terminalDenominator+s.finalSource) s.finalSource (s.secondNumerator-s.firstDirection)
    s.secondNumerator s.leading s.secondDenominator u n D)
  {c x:ℤ}(bonus:brY ((2:ℤ)^l) s.secondNumerator s.secondDenominator u n D c x)
  (A:s.secondNumerator=0->(a.qW=1\/a.RO=1)->s.finalSource=0)
  (v:s.secondNumerator=0->2*s.terminalDenominator+s.finalSource=1 ->
    s.secondNumerator-s.firstDirection=1->s.determinantRoot<=1)
  (y:0<s.secondNumerator->s.crossPolynomial<s.secondNumerator ->
    0<s.leading+2*s.secondNumerator-(s.secondNumerator-s.firstDirection)-
      (2*s.terminalDenominator+s.finalSource) ->
    u=0/\n-n%2<=D/\min (s.leading+2*s.secondNumerator-(s.secondNumerator-s.firstDirection)-
      (2*s.terminalDenominator+s.finalSource)) s.ayf<=(2:ℤ)^l*n):
  q.GO db G<=q.value a.qW a.RO s.determinantRoot (2*s.terminalDenominator+s.finalSource)
  s.finalSource s.secondNumerator c x ((2:ℤ)^l*D):=by
 have ord:=p.ord
 obtain⟨hp,hd,hx,hc,cost⟩:=rate
 rcases S with ⟨rfl,rfl,_⟩|⟨rfl,_,d⟩|⟨rfl,rfl,B,m,d⟩
 ·simpa only[sS.GO,mul_zero,add_zero] using cost (b91 H I p A v bonus)
 ·obtain⟨k,r,w,e⟩:=d.paid t
  have O:(2:ℤ)*2^l∣2^j:=by
   rw[mul_comm,<-pow_succ];exact pow_dvd_pow _ (by omega)
  obtain⟨z,hz⟩:=O.trans p.zd
  have V:u=2*z:=by
   apply mul_left_cancel₀ (show (2:ℤ)^l≠0 by positivity)
   rw[ord,hz]
   linear_combination k-r+w
  have Q:=p.lo
  have P:0<=D:=by omega
  have C:=mul_nonneg hd (mul_nonneg (show (0:ℤ)<=2^l by positivity) P)
  unfold sS.GO sS.value
  rw[d.low,d.three]
  have T:=d.noG
  rw[if_neg (by omega: ¬ 0<s.secondNumerator)]
  have o:=mul_nonneg hc bonus.cn
  have f:=mul_nonneg hx (p.zn.trans bonus.cov)
  linear_combination C+o+f-q.k*k-q.r*r-q.e*e-q.g*T
 have U:=d.normalize t
 have E:0<s.secondNumerator->s.secondDenominator=0:=by
  intro h
  exact t.coprime_second.resolve_left (by omega)
 have so:=d.so t 0 (by cases a<;>decide) (by simp)
 have K:0<=a.qW:=by cases a<;>decide
 have M:=bWx (j:=j) (l:=l) (by omega) (by omega) (b:=0) (u:=u) (n:=n) U ⟨le_rfl,K⟩
   (by clear*-so d;have:=d.three;omega) p.gd p.zd
   t.second_numerator_nonneg t.second_denominator_nonneg E t.first_denominator_nonneg
   (Q1 ord) p.lo
 obtain⟨fr,ns,sh⟩:=M (by
   intro N L R
   have J:=y N L (Q1 R)
   unfold TerminalPointNumbers.ayf at J
   clear*-J
   omega)
 have h:=cost (b91 H I fr ns sh bonus)
 have f:=mul_nonneg hp (show 0<=dt-dt%2 by have:=d.pos;omega)
 rw[d.three]
 unfold sS.value at h ⊢
 unfold sS.GO
 linear_combination h+f
lemma lMg{a:oY}{s:TerminalPointNumbers}{j l:ℕ}(q:sS)(p:ℤ)(rate:q.afT p ((2:ℤ)^l))(M:2<=l){db K dt b u n D:ℤ}
  (A:aaH a s)(W:ukf db K dt a s)
  {f:ℤ}(pos:0<=f)
  (t:8*(s.determinantRoot-2*db-K)-4*(s.secondNumerator-s.firstDirection+db)-34-31*a.qW<=f)
  (L:l+2=j)(y:Frame j l a.qW b a.RO s.determinantRoot
    (2*s.terminalDenominator+s.finalSource) s.finalSource (s.secondNumerator-s.firstDirection)
    s.secondNumerator s.leading s.secondDenominator u n D)
  {c x:ℤ}(bonus:brY ((2:ℤ)^l) s.secondNumerator s.secondDenominator u n D c x)
  (G:s.secondNumerator=0->(a.qW=1\/a.RO=1)->s.finalSource=0)
  (C:s.secondNumerator=0->2*s.terminalDenominator+s.finalSource=1 ->
    s.secondNumerator-s.firstDirection=1->s.determinantRoot<=1)
  (E:0<s.secondNumerator->s.crossPolynomial<s.secondNumerator ->
    0<s.leading+2*s.secondNumerator-(s.secondNumerator-s.firstDirection)-
      (2*s.terminalDenominator+s.finalSource) ->
    u=0/\n-n%2<=D/\min (s.leading+2*s.secondNumerator-(s.secondNumerator-s.firstDirection)-
      (2*s.terminalDenominator+s.finalSource)) s.ayf<=(2:ℤ)^l*n):
  q.GO db K<=q.value a.qW a.RO s.determinantRoot (2*s.terminalDenominator+s.finalSource)
  s.finalSource s.secondNumerator c x ((2:ℤ)^l*D)+p*f:=by
 have ord:=y.ord
 obtain⟨hp,hpn,hd,hx,hc,cost⟩:=rate
 rcases W with ⟨rfl,rfl,_⟩|⟨rfl,_,d⟩|⟨rfl,rfl,B,m,d⟩
 ·simpa only[sS.GO,mul_zero,add_zero] using cost (b91 L M y G C bonus) f pos (by simpa using t)
 ·obtain⟨k,r,w,e⟩:=d.paid A
  have S:(2:ℤ)*2^l∣2^j:=by
   rw[mul_comm,<-pow_succ];exact pow_dvd_pow _ (by omega)
  obtain⟨z,hz⟩:=S.trans y.zd
  have hu:u=2*z:=by
   apply mul_left_cancel₀ (show (2:ℤ)^l≠0 by positivity)
   rw[ord,hz]
   linear_combination k-r+w
  have U:=y.lo
  have T:0<=D:=by omega
  have H:=mul_nonneg hd (mul_nonneg (show (0:ℤ)<=2^l by positivity) T)
  unfold sS.GO sS.value
  rw[d.low,d.three]
  have i:=d.noG
  rw[if_neg (by omega: ¬ 0<s.secondNumerator)]
  have v:=mul_nonneg hc bonus.cn
  have o:=mul_nonneg hx (y.zn.trans bonus.cov)
  linear_combination mul_nonneg hpn pos+H+v+o-q.k*k-q.r*r-q.e*e-q.g*i
 have F:=d.normalize A
 have J:0<s.secondNumerator->s.secondDenominator=0:=by
  intro h
  exact A.coprime_second.resolve_left (by omega)
 have so:=d.so A 0 (by cases a<;>decide) (by simp)
 have O:0<=a.qW:=by cases a<;>decide
 have Q:=bWx (j:=j) (l:=l) (by omega) (by omega) (b:=0) (u:=u) (n:=n) F ⟨le_rfl,O⟩
   (by clear*-so d;have:=d.three;omega) y.gd y.zd
   A.second_numerator_nonneg A.second_denominator_nonneg J A.first_denominator_nonneg
   (Q1 ord) y.lo
 obtain⟨fr,ns,sh⟩:=Q (by
   intro R P V
   have N:=E R P (Q1 V)
   unfold TerminalPointNumbers.ayf at N
   clear*-N
   omega)
 have I:0<=dt-dt%2:=by have:=d.pos;omega
 have h:=cost (b91 L M fr ns sh bonus) (f+4*(dt-dt%2)) (by omega) (Q1 t)
 have o:=mul_nonneg (sub_nonneg.mpr hp) I
 rw[d.three]
 unfold sS.value at h ⊢
 unfold sS.GO
 linear_combination h+o
