import ProximityPrize.SubmissionBinaryLower.AlphaScalar684
import ProximityPrize.SubmissionBinaryLower.FirstShallow6430
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ujB
set_option maxHeartbeats 1800000
set_option maxRecDepth 4600
private theorem u7z(x h:ℤ)(hx:0<=x)(hh:0<=h) :
  (max 0 (x-h)+1)/2<=x:=by
 rcases le_total 0 (x-h) with h₁ | h₁
 ·rw[max_eq_right h₁];omega
 ·rw[max_eq_left h₁];omega
set_option maxHeartbeats 7000000 in
private theorem l3f(i o g a h y m k P Q C Di R:ℤ)
  (site:i=0\/i=1)
  (orders:-i<=o/\0<=g/\0<=a/\-i<=h /\
   a+h=2*o+y/\0<=y/\y<=1)
  (plane:let th:=o+2*g
       0<=m/\m<=2*th/\2*((m+1)/2)-2*i<=k /\
        Di<=max 0 (2*m-th)+2*i)
  (payers:0<=P/\o/2<=P/\o/2<=Q /\
   o/2+(P-o/2)/2<=C/\o/2+(Q-o/2)/2<=C)
  (oddMin:min P Q<=o/2+2*g)
  (OY:let th:=o+2*g
      let e:=(m+1)/2
      th < m->th-m-i-a=2*R /\
       g-i-R-(max 0 (th-e-h-i)+1)/2<=P /\
       o+g-a-R-(max 0 (th-e-a)+1)/2<=Q)
  (neg:o=-1->a=0->k= -2->Di=2->False)
  (pos:i=0->o=1->a<=1->k=0->Di=0->False)
  (b:ℤ)(boundOne:0<=b/\b<=i)(oneSite:b=1->o=1->k= -2->Di=2->2<=a) :
  14*Di+8*o+5*(a%2)<=14*k+3*P+22*C+65*i-7*b+4*a+y:=by
 dsimp only at plane OY
 rcases orders with ⟨ho,hg,ha,hh,hah,hy,hy'⟩
 rcases plane with ⟨hm,hm',hk,hl⟩
 rcases payers with ⟨hp,hp',hq,hcp,hcq⟩
 by_cases deep:o+2*g < m
 ·let sig:=m-(o+2*g)
  let x:=o+2*g-(m+1)/2
  let e:=2*((m+1)/2)-m
  obtain⟨hr,hb,hw⟩:=OY deep
  have hx:0<=x:=by dsimp[x];clear*-hm hm';omega
  have he:e=0\/e=1:=by dsimp[e];clear*-m;omega
  have hB:=u7z x (h+i) hx (by linarith only[hh])
  rw[show x-(h+i)=x-h-i by ring] at hB
  have hA:=u7z x a hx ha
  change g-i-R-(max 0 (x-h-i)+1)/2<=P at hb
  change o+g-a-R-(max 0 (x-a)+1)/2<=Q at hw
  have ht:o+2*g=sig+2*x+e:=by dsimp[x,sig,e];ring
  have hr':2*R=-sig-i-a:=by dsimp[sig];linarith only[hr]
  have hP:2*sig+a+e-o-i<=2*P:=by linarith only[hr',ht,hB,hb]
  have hQ:2*sig+o+e+i-a<=2*Q:=by linarith only[hr',ht,hA,hw]
  have hpos:0<=2*m-(o+2*g):=by linarith only[deep,hm]
  rw[max_eq_right hpos] at hl
  have extra:0<a->0<x->2*sig+o+e+i-a+2<=2*Q:=by
   intro ap xp
   have hpa:(max 0 (x-a)+1)/2<=x-1:=by clear*-ap xp;omega
   linarith only[hr',ht,hpa,hw]
  have moreP:0<h+i->0<x->2*sig+a+e-o-i+2<=2*P:=by
   intro ap xp
   have hpb:(max 0 (x-h-i)+1)/2<=x-1:=by clear*-ap xp;omega
   linarith only[hr',ht,hpb,hb]
  have extra2:2<=a->2<=x->2*sig+o+e+i-a+4<=2*Q:=by
   intro ap xp
   have hh:(max 0 (x-a)+1)/2<=x-2:=by clear*-ap xp;omega
   linarith only[hr',ht,hh,hw]
  have more2:2<=h+i->2<=x->2*sig+a+e-o-i+4<=2*P:=by
   intro ap xp
   have hb':(max 0 (x-h-i)+1)/2<=x-2:=by clear*-ap xp;omega
   linarith only[hr',ht,hb',hb]
  have core:7*sig+4*o+2*(a%2)<=2*P+10*C+i+2*a+7*e:=by
   have cq:2*Q+o-3<=4*C:=by clear*-hcq;omega
   have si:0<=i:=by clear*-site;omega
   by_contra jR
   have e0:e=0:=by clear*-hP hQ cq jR he ho si ha;omega
   have agX:o%2=(a+i)%2:=by clear*-ht hr' e0;omega
   have c:2*Q+2*(o/2)-2<=4*C:=by clear*-hcq;omega
   have cP:2*P+2*(o/2)-2<=4*C:=by clear*-hcp;omega
   have os:sig=2*(sig/2)+o%2:=by clear*-ht e0;omega
   have ea:a%2=0\/a%2=1:=by clear*-a;omega
   have cp:P+o/2-1<=2*C:=by clear*-cP;omega
   have cp':Q+o/2-1<=2*C:=by clear*-c;omega
   by_cases xp:2<=x
   ·by_cases ap:2<=a
    ·specialize extra2 ap xp
     clear*-hP extra2 c cP jR site e0 agX ap ha ho hr' ea os
     omega
    have ea2:a=0\/a=1:=by omega
    have ih:h+i>=0:=by omega
    have ex1:=fun z=>extra z (by omega:0<x)
    have mo1:=fun z=>moreP z (by omega:0<x)
    have mo2:=fun z=>more2 z xp
    clear*-hP hQ cp cp' jR site e0 agX ea2 ho hr' ea os hah hy ih ex1 mo1 mo2
    rcases ea2 with u|u<;>rcases site with v|v<;>lia
   have cxs:x=0\/x=1:=by clear*-xp hx;omega
   have na:a≠0\/i≠1:=by
    by_contra! hh0
    have pc2:sig/2+o/2+1<=C:=by
     clear*-hh0 e0 agX os cp' hQ
     omega
    clear*-pc2 hh0 e0 agX os jR hP
    omega
   have choice:P+o/2+o%2<=sig+2*x\/Q+o/2+o%2<=sig+2*x:=by
    clear*-oddMin ht e0
    omega
   rcases choice with minP|minP<;>
    clear*-hP hQ cp cp' jR site e0 agX ha ho hr' cxs minP ea os extra moreP hah hy hh na<;>
    rcases cxs with xc|xc<;>rcases site with i0|i0<;>lia (liaSteps:=100000)
  have core81:14*sig+8*o+5*(a%2)<=3*P+22*C+2*i+4*a+14*e+y:=by
   by_cases aLc:a%2+P<=2*C+y
   ·linarith only[core,aLc]
   have o4:o<=3:=by clear*-aLc hcp hy;omega
   have aao:a%2+P-2*C-y<=2:=by clear*-site ho hah hh hcp ha hy;omega
   by_contra jR
   have eq:7*sig+4*o+2*(a%2)=2*P+10*C+i+2*a+7*e:=by clear*-core aao jR;omega
   have az:a%2=e:=by clear*-eq hr' he;omega
   have e0:e=0:=by
    have cq:2*Q+o-3<=4*C:=by clear*-hcq;omega
    clear*-hP hQ cq eq he ho site ha
    omega
   have par:o%2=i:=by clear*-hr' ht e0 az site;omega
   have cases:o= -1∨o=0∨o=1:=by clear*-ho site aLc hcp az e0 hy;omega
   have ex:7*(sig-2*C)=2*(P-2*C)+i+2*a-4*o:=by linarith only[eq,az,e0]
   generalize sig-2*C=d at ex
   clear*-site ha hh hah hy hy' hcp ex aLc az e0 par cases
   rcases cases with u|u|u<;>omega
  dsimp[sig,e] at core81
  linarith only[hl,hk,core81,boundOne.2]
 have bound:Di<=k+4*i:=by clear*-hk hl hm deep;omega
 have co:o/2<=C:=by clear*-hcp hp';omega
 by_cases one:i=0/\o=1/\a<=1
 ·obtain⟨i0,o1,a1⟩:=one
  have lt:Di<k:=by
   by_contra! b
   apply pos i0 o1 a1<;>clear*-b hm hk hl deep i0 o1<;>omega
  omega
 by_cases QZ:o= -1/\a=0
 ·obtain⟨o1,a0⟩:=QZ
  have lt:Di<k+4:=by
   by_contra! b
   apply neg o1 a0<;>clear*-b hm hk hl deep site o1 ho<;>omega
  omega
 by_cases touch:b=1/\o=1/\a<=1
 ·obtain⟨b1,o1,a1⟩:=touch
  have i1:i=1:=by clear*-b1 site boundOne;omega
  have lt:Di<k+4:=by
   by_contra! jR
   have:2<=a:=oneSite b1 o1 (by clear*-jR hm hk hl deep i1 o1;omega)
     (by clear*-jR hm hk hl deep i1 o1;omega)
   omega
  omega
 clear*-site bound co hp hp' hcp ha ho one QZ hah hh hy hy' touch boundOne
 rcases site with h|h<;>omega
theorem lPf(i o g a h y m k P Q C Di R:ℤ)
  (site:i=0\/i=1)
  (orders:-i<=o/\0<=g/\0<=a/\-i<=h /\
   a+h=2*o+y/\0<=y/\y<=1)
  (plane:let th:=o+2*g
       0<=m/\m<=2*th/\2*((m+1)/2)-2*i<=k /\
        Di<=max 0 (2*m-th)+2*i)
  (payers:0<=P/\o/2<=P/\o/2<=Q /\
   o/2+(P-o/2)/2<=C/\o/2+(Q-o/2)/2<=C)
  (oddMin:o % 2≠0->min P Q<=o/2+2*g)
  (OY:let th:=o+2*g
      let e:=(m+1)/2
      th < m->th-m-i-a=2*R /\
       g-i-R-(max 0 (th-e-h-i)+1)/2<=P /\
       o+g-a-R-(max 0 (th-e-a)+1)/2<=Q)
  (neg:o=-1->a=0->k= -2->Di=2->False)
  (pos:i=0->o=1->a<=1->k=0->Di=0->False) :
  4*Di+o+a%2<=4*k+2*P+4*C+17*i+a:=by
 dsimp only at plane OY
 rcases orders with ⟨ho,hg,ha,hh,hah,hy,hy'⟩
 rcases plane with ⟨hm,hm',hk,hl⟩
 rcases payers with ⟨hp,hp',hq,hcp,hcq⟩
 by_cases deep:o+2*g < m
 ·let sig:=m-(o+2*g)
  let x:=o+2*g-(m+1)/2
  let e:=2*((m+1)/2)-m
  obtain⟨hr,hb,hw⟩:=OY deep
  have hx:0<=x:=by dsimp[x];clear*-hm hm';omega
  have he:e=0\/e=1:=by dsimp[e];clear*-m;omega
  have hB:=u7z x (h+i) hx (by linarith only[hh])
  rw[show x-(h+i)=x-h-i by ring] at hB
  have hA:=u7z x a hx ha
  change g-i-R-(max 0 (x-h-i)+1)/2<=P at hb
  change o+g-a-R-(max 0 (x-a)+1)/2<=Q at hw
  have ht:o+2*g=sig+2*x+e:=by dsimp[x,sig,e];ring
  have hr':2*R=-sig-i-a:=by dsimp[sig];linarith only[hr]
  have hP:2*sig+a+e-o-i<=2*P:=by linarith only[hr',ht,hB,hb]
  have hQ:2*sig+o+e+i-a<=2*Q:=by linarith only[hr',ht,hA,hw]
  have hpos:0<=2*m-(o+2*g):=by linarith only[deep,hm]
  rw[max_eq_right hpos] at hl
  have extra:0<a->0<x->2*sig+o+e+i-a+2<=2*Q:=by
   intro ap xp
   have hpa:(max 0 (x-a)+1)/2<=x-1:=by clear*-ap xp;omega
   linarith only[hr',ht,hpa,hw]
  have hs:0<sig:=by unfold sig;omega
  have core:4*sig+o+a%2<=2*P+4*C+i+a+4*e:=by
   clear*-site ha ho he ht hcq hcp hP hQ oddMin hs extra hr' hx hp hp' hq
   by_contra jR
   have small:a+6*e+i<2+o%2+a%2:=by clear*-hP hQ hcq jR;omega
   have e0:e=0:=by clear*-small hs he site ha;omega
   by_cases az:a=0
   ·clear*-site az hr' hcq hcp hs hP hQ e0 jR hp hp' ho hq
    rcases site with h|h<;>omega
   have ap:0< a:=by omega
   by_cases xp:0< x
   ·have q:=extra ap xp
    clear*-ap q hP site hs e0 hcq hcp jR hr'
    rcases site with h|h<;>omega
   by_cases oo:o%2=0
   ·clear*-site hr' hcq hcp hP hQ hs oo e0 ap jR
    rcases site with h|h<;>omega
   have lim:=oddMin oo
   clear*-hP hQ hcp hcq ht xp hx hs oo e0 ap lim site jR hr'
   rcases site with h|h<;>omega
  dsimp only[sig,e] at core
  linarith only[core,hl,hk]
 ·have hc:o/2<=C:=by clear*-hcp hp';omega
  have ab:a<=2*o+1+i:=by omega
  clear*-hp hp' hc site ho ha neg pos hm hk hl deep ab
  by_contra jR
  have bound:Di<=k+4*i:=by clear*-hk hl hm deep;omega
  have exc:(i=0/\o=1/\a<=1)\/(i=1/\o= -1/\a=0):=by
   clear*-hp hc bound ho ha jR site ab
   rcases site with h|h<;>omega
  rcases exc with ⟨i0,oo,aa⟩|⟨i1,oo,aa⟩
  ·apply pos i0 oo aa
   all_goals clear*-i0 oo aa jR ha hm hk hl hp hc deep;omega
  ·apply neg oo aa
   all_goals clear*-i1 oo aa jR ha hm hk hl hp hc deep;omega
end ProximityPrize.SubmissionBinaryLower.ujB
namespace ProximityPrize.SubmissionBinaryLower.ujB
open Polynomial ubl lY ubQ ucb
open Fl Hv ucZ
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1900000
set_option maxRecDepth 6500
section NativeGlobal311
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
local notation (priority:=high) "X" => Polynomial.X
attribute [local irreducible] jF
private theorem nz(p:K[X])(pn:p≠0):ji p≠0 :=
 fun z=>pn ((IsFractionRing.injective K[X] E) (by simpa [ji] using z))
private theorem Mn:ji jF≠0:=nz _ (fun z=>by
 have h:=UZ
 rw[z,natDegree_zero] at h
 omega)
private theorem m0w(o g h y m k P Q C Di R:ℤ)
 (hh:2<=h)(ha:1+h=2*o+y)(hy:y<=1)
 (m0:0<=m)(mc:m+4<=2*(o+2*g))
 (hk:2*((m+1)/2)<=k)(hl:Di<=max 0 (2*m-(o+2*g)))
 (hp:o/2<=P)(hcp:o/2+(P-o/2)/2<=C)(hcq:o/2+(Q-o/2)/2<=C)
 (OY:o+2*g<m->o+2*g-m-1=2*R /\
  g-R-(max 0 (o+2*g-(m+1)/2-h)+1)/2<=P /\
  o+g-1-R-(max 0 (o+2*g-(m+1)/2-1)+1)/2<=Q)
 (pos:o=1->k=0->Di=0->False):
 4*Di+2*o+1<=4*k+P+6*C:=by
 have op:1<=o:=by omega
 by_cases deep:o+2*g<m
 ·obtain⟨hr,bp,bq⟩:=OY deep
  let X₀:=o+2*g-(m+1)/2
  have x:2<=X₀:=by unfold X₀;omega
  have v:(max 0 (X₀-h)+1)/2<=X₀-2:=by clear*-x hh;omega
  have u:(max 0 (X₀-1)+1)/2<=X₀-1:=by clear*-x;omega
  have p1:2*m-2*(o+2*g)+5-o<=2*P:=by unfold X₀ at v;clear*-v bp hr;omega
  have q1:2*m-2*(o+2*g)+1+o<=2*Q:=by unfold X₀ at u;clear*-u bq hr;omega
  have c1:2*Q+o-3<=4*C:=by clear*-hcq;omega
  clear*-m0 p1 q1 c1 op deep hk hl hr hcq
  by_cases oa:o>=3
  ·omega
  have oo:o=1\/o=2:=by omega
  rcases oo with rfl|rfl<;>omega
 have hm:Di<=k:=by omega
 have co:o/2<=C:=by omega
 by_cases oe:o=1
 ·have st:Di<k:=by
   by_contra! h
   apply pos oe<;>clear*-h oe hk hl deep m0<;>omega
  omega
 omega
theorem lPk{D:kA}{s:pX D}
  {p q:K[X]}{R T:E}(A:CQ s p q R T)
  (p0:s.P0≠0)(bn:D.gj 1≠0)(qn:q≠0)(r:K[X])
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative)(r2:r^2=(D.gj 1*D.gj 0).derivative)
  (Rn:R≠0)(Tn:T≠0)(norm:(D.f1.map ji).eval (Ec s)/ji (D.gj 2)=
   (ji jF)^3*R^4+(ji jF)^4*T^4)
  (Cn:A.aAP≠0)(cap:∀ i,D.k i<=3)
  (aij:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)(x:L) :
  -4*ord x (ext (Uy s q r))+ord x (ext A.lU.next)+
   ord x (ext (ji (D.gj 2)))%2 <=
   4*ord x (ext (PE p q r))+2*ord x (ext A.P) +
    4*ord x (ext A.aAP)+17*Fb D x -
    16*PA D x+ord x (ext (ji (D.gj 2))) /\
  -14*ord x (ext (Uy s q r))+10*ord x (ext A.lU.next)+
   5*(ord x (ext (ji (D.gj 2)))%2) <=
   14*ord x (ext (PE p q r))+3*ord x (ext A.P) +
    22*ord x (ext A.aAP)+65*Fb D x-7*TN D x -
    56*PA D x+5*ord x (ext (ji (D.gj 2)))+ord x (ext (ji (D.gj 1)))-ord x (ext (ji jF)) /\
  -4*ord x (ext (Uy s q r))+2*ord x (ext A.lU.next)+(
   ord x (ext (ji (D.gj 2)))%2) <=
   4*ord x (ext (PE p q r))+ord x (ext A.P) +
    6*ord x (ext A.aAP)+18*Fb D x-TN D x -
    17*PA D x+ord x (ext (ji (D.gj 2))):=by
 let a:=ext (ji (D.gj 2))
 let b:=ext (ji (D.gj 1))
 let M:=ext (ji jF)
 let v:=ext (Ec s)
 let P₀:=ext (ji p)
 let Q₀:=ext (ji q)
 let B₀:=ext (ji r)
 let P:=ext A.P
 let Q:=ext A.Q
 let C₀:=ext A.aAP
 let f₁:=ext A.lU.next
 let g:=ext (ji A.G)
 let γ:=ext (ji (C A.gamma))
 let k:=ext (PE p q r)
 let u:=ext (Uy s q r)
 let r₀:=ext R
 let Y₀:=ext (ji A.Y)
 let i₀:=Fb D x
 let c₀:=PA D x
 have aN:a≠0:=(_root_.map_ne_zero ext).mpr (nz _ D.GV)
 have bN:b≠0:=(_root_.map_ne_zero ext).mpr (nz _ bn)
 have mN:M≠0:=(_root_.map_ne_zero ext).mpr Mn
 have qN:Q₀≠0:=(_root_.map_ne_zero ext).mpr (nz _ qn)
 have kN:k≠0:=(_root_.map_ne_zero ext).mpr (ukF s p q r p2 q2 r2)
 have uN:u≠0:=(_root_.map_ne_zero ext).mpr (ukT s p0 q r q2 r2)
 have fN:f₁≠0:=(_root_.map_ne_zero ext).mpr A.lU.next_ne
 have γN:γ≠0:=(_root_.map_ne_zero ext).mpr (nz _ (C_ne_zero.mpr A.gamma_ne))
 have γ0:ord x γ=0:=uiZ x _
 have qeq:Q₀=f₁*g^2:=by
  have h:ji q=A.lU.next*(ji A.G)^2:=A.lU.wronskian
  simpa only [Q₀,f₁,g,map_mul,map_pow] using congrArg ext h
 have gN:g≠0:=fun z=>qN (by rw[qeq,z,zero_pow (by decide:(2:ℕ)≠0),mul_zero])
 have θ:=congrArg (ord x) qeq
 rw[sC x fN (pow_ne_zero _ gN),tI x gN] at θ
 change ord x Q₀=ord x f₁+2*ord x g at θ
 have Ysep:A.Y.Separable:=uic A.lU.coprime
 have YN:Y₀≠0:=(_root_.map_ne_zero ext).mpr (nz _ Ysep.ne_zero)
 have Yhi:ord x Y₀<=1:=by
  dsimp only[Y₀]
  rw[LD]
  exact_mod_cast rootMultiplicity_le_one_of_separable (Ysep.map (f:=jK)) x
 have ab:a*b=M*(f₁^2*Y₀):=by
  have aa:ji (D.gj 2)*ji (D.gj 1)=ji jF*St D:=by
   unfold St
   rw[mul_comm (ji jF),div_mul_cancel₀ _ Mn,map_mul]
  rw[A.lU.factor] at aa
  have h:ji (D.gj 2)*ji (D.gj 1)=ji jF*(A.lU.next^2*ji A.Y):=aa
  simpa only [a,b,M,f₁,Y₀,map_mul,map_pow] using congrArg ext h
 have abOrd:=congrArg (ord x) ab
 rw[sC x aN bN,sC x mN (mul_ne_zero (pow_ne_zero _ fN) YN),
  sC x (pow_ne_zero _ fN) YN,tI x fN] at abOrd
 change ord x a+ord x b=ord x M+(2*ord x f₁+ord x Y₀) at abOrd
 have det:M^2*k=P₀^2+Q₀*B₀:=by
  have h:(ji jF)^2*PE p q r=(ji p)^2+ji q*ji r:=by
   unfold PE
   rw[mul_comm ((ji jF)^2),div_mul_cancel₀ _ (pow_ne_zero _ Mn)]
  simpa only [M,k,P₀,Q₀,B₀,map_mul,map_pow,map_add] using congrArg ext h
 have quo:M^2*u=B₀+Q₀*v^2:=by
  have h:(ji jF)^2*Uy s q r=ji r+ji q*(Ec s)^2:=by
   unfold Uy
   rw[mul_comm ((ji jF)^2),div_mul_cancel₀ _ (pow_ne_zero _ Mn)]
  simpa only [M,u,B₀,Q₀,v,map_mul,map_pow,map_add] using congrArg ext h
 have poll (p:K[X]):0<=ord x (ext (ji p)):=by rw[LD];positivity
 have a0:0<=ord x a:=poll _
 have b0:0<=ord x b:=poll _
 have g0:0<=ord x g:=poll _
 have Ylo:0<=ord x Y₀:=poll _
 have pc:0<=ord x P:=A.dhO bn x (A.cN6 Cn)
 have fo:-i₀<=ord x f₁:=(A.u15 bn x).1
 obtain⟨pn,Qn,yp,yq,cp,cq⟩:=A.hIM Cn x
 have oddMin:ord x f₁ % 2≠0->min (ord x P) (ord x Q)<=ord x f₁/2+2*ord x g :=
  l5S A qn Cn x
 let shiftedV (y:K):=ext (Ec s+ji (C y))
 let shiftedP (y:K):=ext (ji (p+q*C y))
 let shiftedR (y:K):=ext (ji (r+q*(C y)^2))
 change -4*ord x u+ord x f₁+ord x a%2 <=
    4*ord x k+2*ord x P+4*ord x C₀+17*i₀-16*c₀+ord x a /\
    -14*ord x u+10*ord x f₁+5*(ord x a%2)<=14*ord x k+3*ord x P+22*ord x C₀+65*i₀-7*TN D x-56*c₀+5*ord x a+ord x b-ord x M /\
    -4*ord x u+2*ord x f₁+(ord x a%2)<=4*ord x k+ord x P+6*ord x C₀+18*i₀-TN D x-17*c₀+ord x a
 have row (e m:ℤ)(y:K)(me:ord x M=e)(sh:i₀<=e)(site:i₀=0\/i₀=1)
   (bH:-i₀<=ord x b-e)
   (m0:0<=m)(mC:m<=2*ord x Q₀)(kC:2*((m+1)/2)-2*i₀+4*c₀<=ord x k)
   (uC:-ord x u<=max 0 (2*m-ord x Q₀)+2*i₀)
   (deep:ord x Q₀ < m->shiftedV y≠0/\ord x (shiftedV y)=e-i₀-m /\
    (shiftedP y=0\/(m+1)/2+(e-i₀)<=ord x (shiftedP y)))
   (bonus:c₀≠0->c₀=1/\i₀=0/\ord x a=1/\2<=ord x b-e/\m+4<=2*ord x Q₀)
   (ad:rationalDerivative (a*shiftedV y)=0\/0<=ord x (rationalDerivative (a*shiftedV y)))
   (bd:rationalDerivative (b*shiftedV y)=0\/2*(e-i₀)<=ord x (rationalDerivative (b*shiftedV y))) :
   -4*ord x u+ord x f₁+ord x a%2 <=
    4*ord x k+2*ord x P+4*ord x C₀+17*i₀-16*c₀+ord x a /\
    -14*ord x u+10*ord x f₁+5*(ord x a%2)<=14*ord x k+3*ord x P+22*ord x C₀+65*i₀-7*TN D x-56*c₀+5*ord x a+ord x b-ord x M /\
    -4*ord x u+2*ord x f₁+(ord x a%2)<=4*ord x k+ord x P+6*ord x C₀+18*i₀-TN D x-17*c₀+ord x a:=by
  let h:=ord x b-e
  have ha:ord x a+h=2*ord x f₁+ord x Y₀:=by
   unfold h;rw[me] at abOrd;linarith only[abOrd]
  have payoff (hh:ord x f₁+2*ord x g < m) :
    ord x f₁+2*ord x g-m-i₀-ord x a=2*ord x r₀ /\
    ord x g-i₀-ord x r₀-(max 0 (ord x f₁+2*ord x g-(m+1)/2-h-i₀)+1)/2<=ord x P /\
    ord x f₁+ord x g-ord x a-ord x r₀ -
     (max 0 (ord x f₁+2*ord x g-(m+1)/2-ord x a)+1)/2<=ord x Q:=by
   obtain⟨vn,vo,py⟩:=deep (by rw[θ];exact hh)
   obtain⟨L₀,B₀,A₀⟩:=A.cqS qn y
   have L₁:Q₀*shiftedV y+shiftedP y=M*a*(γ*r₀)^2:=by
    simpa only [Q₀,shiftedV,shiftedP,M,a,γ,r₀,map_mul,map_add,map_pow] using congrArg ext L₀
   have B₁:Hj (b*shiftedV y)=Hj (b*shiftedP y/Q₀)+γ*M*r₀/g*P:=by
    have H:=congrArg ext B₀
    simp only[map_add,map_mul,map_div₀,<- uts] at H
    rw[mul_div_assoc b (shiftedP y) Q₀]
    simpa only [b,shiftedV,shiftedP,Q₀,γ,M,r₀,g,P,map_add,map_mul,map_div₀] using H
   have A₁:Hj (a*shiftedV y)=Hj (a*shiftedP y/Q₀)+γ*a*r₀/(f₁*g)*Q:=by
    have H:=congrArg ext A₀
    simp only[map_add,map_mul,map_div₀,<- uts] at H
    rw[mul_div_assoc a (shiftedP y) Q₀]
    simpa only [a,shiftedV,shiftedP,Q₀,γ,r₀,f₁,g,Q,map_add,map_mul,map_div₀] using H
   have pay:=lhw (a:=a) (b:=b) (p:=shiftedP y) (q:=Q₀)
    (v:=shiftedV y) (M:=M) (g:=g) (R:=r₀) (gamma:=γ) (f:=f₁) (P:=P) (Q:=Q)
    x aN bN qN vn mN gN γN fN pn Qn
    γ0 L₁ B₁ A₁ e i₀ m me sh m0 vo (by rw[θ];exact hh) py bd ad
   rw[θ] at pay
   exact⟨pay.1.symm,pay.2.1,pay.2.2⟩
  have hC:2*((m+1)/2)-2*i₀<=ord x k-4*c₀:=by linarith only[kC]
  rw[θ] at mC uC
  have shal:=lPn A p0 bn qn r p2 q2 r2 Rn Tn norm cap x
  have H₂:=lPf i₀ (ord x f₁) (ord x g) (ord x a) h (ord x Y₀) m
   (ord x k-4*c₀) (ord x P) (ord x Q) (ord x C₀) (-ord x u) (ord x r₀)
   site ⟨fo,g0,a0,bH,ha,Ylo,Yhi⟩ ⟨m0,mC,hC,uC⟩ ⟨pc,yp,yq,cp,cq⟩ oddMin payoff shal.1 shal.2
  have limit:=A.lPi x fN gN mN YN pn Qn
  have H₅:=l3f i₀ (ord x f₁) (ord x g) (ord x a) h (ord x Y₀) m
   (ord x k-4*c₀) (ord x P) (ord x Q) (ord x C₀) (-ord x u) (ord x r₀)
   site ⟨fo,g0,a0,bH,ha,Ylo,Yhi⟩ ⟨m0,mC,hC,uC⟩ ⟨pc,yp,yq,cp,cq⟩ limit payoff shal.1 shal.2
   (TN D x) (u0v D x) (hJk A p0 bn qn r p2 q2 r2 Rn Tn norm cap x)
  have H₆:=lPg i₀ (ord x f₁) (ord x g) (ord x a) h (ord x Y₀) m
   (ord x k-4*c₀) (ord x P) (ord x Q) (ord x C₀) (-ord x u) (ord x r₀)
   site ⟨fo,g0,a0,bH,ha,Ylo,Yhi⟩ ⟨m0,mC,hC,uC⟩ ⟨pc,yp,yq,cp,cq⟩ limit payoff shal.1 shal.2
   (TN D x) (u0v D x) (hJk A p0 bn qn r p2 q2 r2 Rn Tn norm cap x)
  refine⟨by linarith only[H₂],by linarith only[H₅,abOrd], ?_⟩
  by_cases cz:c₀=0
  ·linarith only[H₆,cz]
  obtain⟨cv,iz,az,hb,mc⟩:=bonus cz
  have hh:2<=h:=hb
  rw[θ] at mc
  rw[az] at ha
  rw[iz,az] at payoff
  rw[iz] at hC uC
  simp only[sub_zero,zero_add,mul_zero,add_zero] at hC uC payoff
  have pay65:=m0w _ _ _ _ _ _ _ _ _ _ _ hh ha Yhi m0 mc hC uC yp cp cq payoff
   (shal.2 iz · az.le)
  have on:=u0v D x
  change 0<=TN D x/\TN D x<=i₀ at on
  have ap:ord x a%2=1:=by rw[az];decide
  linarith only[pay65,cv,iz,az,on.2,ap]
 have off (e:ℤ)(me:ord x M=e)(low:i₀=e)(site:e=0\/e=1)(OT:c₀=0) :
   -4*ord x u+ord x f₁+ord x a%2 <=
    4*ord x k+2*ord x P+4*ord x C₀+17*i₀-16*c₀+ord x a /\
    -14*ord x u+10*ord x f₁+5*(ord x a%2)<=14*ord x k+3*ord x P+22*ord x C₀+65*i₀-7*TN D x-56*c₀+5*ord x a+ord x b-ord x M /\
    -4*ord x u+2*ord x f₁+(ord x a%2)<=4*ord x k+ord x P+6*ord x C₀+18*i₀-TN D x-17*c₀+ord x a:=by
  have Pv:0<=ord x (P₀^2*v):=umt s 2 0 p p2 x
  have Qv:0<=ord x (Q₀^2*v):=umt s 2 1 q q2 x
  have Bv:0<=ord x (B₀^2*v):=umt s 1 0 r r2 x
  obtain⟨m,m0,mC,kC,uC,deep⟩:=lhC (p:=P₀) (q:=Q₀) (r:=B₀) (V:=v)
   (M:=M) (k:=k) (U:=u) x qN mN kN uN det quo e me (poll _) (poll _) (poll _) Pv Qv Bv
  have ad:=u1m s 2 x
  have bd:=u1m s 1 x
  have kC':2*((m+1)/2)-2*i₀+4*c₀<=ord x k:=by rw[low,OT];simpa using kC
  have uC':-ord x u<=max 0 (2*m-ord x Q₀)+2*i₀:=by rw[low];exact uC
  have deep':ord x Q₀ < m->shiftedV 0≠0/\ord x (shiftedV 0)=e-i₀-m /\
    (shiftedP 0=0\/(m+1)/2+(e-i₀)<=ord x (shiftedP 0)):=by
   rw[low,sub_self]
   simpa only [shiftedV,shiftedP,C_0,map_zero,mul_zero,add_zero,zero_sub] using deep
  have ad':rationalDerivative (a*shiftedV 0)=0\/0<=ord x (rationalDerivative (a*shiftedV 0)):=by
   right;simpa only [shiftedV,C_0,map_zero,add_zero] using ad
  have bd':rationalDerivative (b*shiftedV 0)=0\/2*(e-i₀)<=ord x (rationalDerivative (b*shiftedV 0)):=by
   right;rw[low,sub_self,mul_zero];simpa only [shiftedV,C_0,map_zero,add_zero] using bd
  exact row e m 0 me (by rw[low]) (by rw[low];exact site) (by rw[low];linarith only[b0])
   m0 mC kC' uC' deep' (fun ne=>False.elim (ne OT)) ad' bd'
 by_cases loc:∃ j:I,x=jK (BinaryIRSProfile.domain j)
 ·obtain⟨j,ix⟩:=loc
  have me:ord x M=1:=ulo x ⟨j,ix⟩
  have cr:=upg D j x ix
  by_cases hi:2<=D.k j
  ·have low:i₀=0:=by
    unfold i₀ Fb
    apply if_neg
    intro hx
    obtain⟨i,mi,h⟩:=Finset.mem_map.mp hx
    change jK (BinaryIRSProfile.domain i)=x at h
    have ij:=BinaryIRSProfile.domain.injective ((jK).injective (h.trans ix))
    have jR:=(Finset.mem_filter.mp mi).2
    rw[ij] at jR;omega
   let y:=D.y j
   let yy:=ext (ji (C y))
   have vY:shiftedV y=v+yy:=by simp only[shiftedV,v,yy,map_add]
   have pY:shiftedP y=P₀+Q₀*yy:=by simp only[shiftedP,P₀,Q₀,yy,map_add,map_mul]
   have rY:shiftedR y=B₀+Q₀*yy^2:=by simp only[shiftedR,B₀,Q₀,yy,map_add,map_mul,map_pow]
   obtain⟨_,e₂,e₃⟩:=uuy Q₀ P₀ B₀ v yy
   have dY:M^2*k=(shiftedP y)^2+Q₀*shiftedR y:=by rw[pY,rY,e₂];exact det
   have uY:M^2*u=shiftedR y+Q₀*(shiftedV y)^2:=by rw[vY,rY,e₃];exact quo
   have OT:c₀=(if D.k j=3 then 1 else 0):=cr
   have c0:0<=c₀:=by rw[OT];split<;>omega
   have co:=dhs s j hi (cap j) (aij j) bn p q r qn p2 q2 r2 x ix
   have co':(shiftedP y=0\/1+2*c₀<=ord x (shiftedP y))/\2*c₀<=ord x Q₀ /\
     (shiftedR y=0\/2+2*c₀<=ord x (shiftedR y)) /\
     (shiftedV y≠0->ord x (shiftedV y)<=0 ->
      (shiftedP y=0\/3+4*c₀<=2*ord x (shiftedP y)+ord x (shiftedV y)) /\
      1+4*c₀<=2*ord x Q₀+ord x (shiftedV y) /\
       (shiftedR y=0\/5+4*c₀<=2*ord x (shiftedR y)+ord x (shiftedV y))):=by
    rw[OT];exact co
   obtain⟨pC,qC,rC,mix⟩:=co'
   obtain⟨m,m0,mt,kC,uC,_,ps,vs⟩:=dhw (p:=shiftedP y) (q:=Q₀)
    (r:=shiftedR y) (V:=shiftedV y) (M:=M) (k:=k) (U:=u)
    x qN mN kN uN dY uY me c₀ c0 pC qC rC mix
   have mC:m<=2*ord x Q₀:=by linarith only[mt,c0]
   have deep (hh:ord x Q₀<m):shiftedV y≠0/\ord x (shiftedV y)=1-m/\
     (shiftedP y=0\/(m+1)/2+1<=ord x (shiftedP y)):=by
    obtain⟨vn,vo⟩:=vs (by linarith only[hh,qC,c0])
    exact⟨vn,vo,ps⟩
   have bonus (ne:c₀≠0):c₀=1/\i₀=0/\ord x a=1/\2<=ord x b-1/\m+4<=2*ord x Q₀:=by
    have jk:D.k j=3:=by by_contra hn;exact ne (OT.trans (if_neg hn))
    have cv:c₀=1:=OT.trans (if_pos jk)
    refine⟨cv,low,?_,?_,by linarith only[mt,cv]⟩
    ·dsimp only[a]
     rw[ix,LD,<- eq_rootMultiplicity_map (jK).injective,
        (ujA.u2c j jk (aij j)).2.2.2]
     norm_num
    ·dsimp only[b]
     rw[ix,LD,<- eq_rootMultiplicity_map (jK).injective]
     have v:=(le_rootMultiplicity_iff bn).mpr (ujA.ul2 (D:=D) j)
     rw[jk] at v
     omega
   have b1:1<=ord x b:=by
    dsimp only[b]
    rw[ix,LD,<- eq_rootMultiplicity_map (jK).injective]
    have d:=(rootMultiplicity_pos bn).mpr (upT j hi)
    omega
   obtain⟨ad,bd⟩:=u4x s j (cap j)
   have ad':rationalDerivative (a*shiftedV y)=0\/0<=ord x (rationalDerivative (a*shiftedV y)):=by
    dsimp only[a,shiftedV]
    rw[<- map_mul,uh8,ix]
    exact uqD _ _ 0 (ad.imp_right ((by positivity:(0:ℤ)<=↑(2*D.k j-4:ℕ)).trans ·))
   have bd':rationalDerivative (b*shiftedV y)=0\/2*(1-i₀)<=ord x (rationalDerivative (b*shiftedV y)):=by
    dsimp only[b,shiftedV]
    rw[low,<- map_mul,uh8,ix]
    have d:(2:ℤ)<=↑(2*D.k j-2:ℕ):=by omega
    exact uqD _ _ 2 (bd.imp_right (d.trans ·))
   exact row 1 m y me (by rw[low];omega) (Or.inl low) (by rw[low];linarith only[b1]) m0 mC
    (by simpa only [low,mul_zero,sub_zero] using kC)
    (by simpa only [low,mul_zero,add_zero] using uC)
    (by simpa only [low,sub_zero] using deep) bonus ad' bd'
  ·have low:i₀=1:=by
    unfold i₀ Fb
    apply if_pos
    exact Finset.mem_map.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩,ix.symm⟩
   have OT:c₀=0:=by rw[show c₀=PA D x from rfl,cr,if_neg (by omega)]
   exact off 1 me low (Or.inr rfl) OT
 ·have me:ord x M=0:=usX x loc
  have low:i₀=0:=by
   unfold i₀ Fb
   apply if_neg
   intro h
   obtain⟨i,_,e⟩:=Finset.mem_map.mp h
   exact loc ⟨i,e.symm⟩
  exact off 0 me low (Or.inl rfl) (u6F D x loc)
