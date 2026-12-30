import ProximityPrize.SubmissionBinaryLower.AlphaScalar684
import ProximityPrize.SubmissionBinaryLower.FirstShallow6430
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ujB
set_option maxHeartbeats 1800000
set_option maxRecDepth 4600
private lemma u7z (x h:ℤ)(b:0<=x)(a:0<=h) :
  (max 0 (x-h)+1)/2<=x:=by
 rcases le_total 0 (x-h) with h₁ | h₁
 .rw[max_eq_right h₁];omega
 .rw[max_eq_left h₁];omega
private lemma uCXg (i o g a h y m k P Q C loss R:ℤ)(d:i=0\/i=1)(ae : -i<=o/\0<=g/\0<=a /\ -i<=h /\
   a+h=2*o+y/\0<=y/\y<=1)(aa:let th:=o+2*g
       0 <= m/\m<=2*th/\2*((m+1)/2)-2*i<=k /\
        loss <= max 0 (2*m-th)+2*i)
  (payers:0<=P/\o/2<=P/\o/2<=Q /\
   o/2+(P-o/2)/2<=C/\o/2+(Q-o/2)/2<=C)
  (oddMin:min P Q<=o/2+2*g)
  (pole:let th:=o+2*g
      let e:=(m+1)/2
      th < m -> th-m-i-a=2*R /\
       g-i-R-(max 0 (th-e-h-i)+1)/2<=P /\
       o+g-a-R-(max 0 (th-e-a)+1)/2<=Q)
  (neg:o = -1 -> a=0 -> k= -2 -> loss=2 -> False)
  (pos:i=0 -> o=1 -> a<=1 -> k=0 -> loss=0 -> False)
  (b:ℤ) (boundOne:0<=b /\ b<= i) (oneSite:b=1 -> o=1 -> k= -2 -> loss=2 -> 2<=a) :
  19*loss+11*o+7*(a%2)<=19*k+5*P+28*C+87*i-8*b+7*a:=by
 dsimp only at aa pole;rcases ae with ⟨ho,hg,ha,hh,hah,hy,hy'⟩;rcases aa with ⟨hm,hm',hk,hl⟩;rcases payers with ⟨hp,hp',hq,hcp,hcq⟩
 by_cases p:o+2*g < m
 .let f:=m-(o+2*g)
  let x:=o+2*g-(m+1)/2;let e:=2*((m+1)/2)-m;obtain ⟨hr,hb,hw⟩:=pole p;have hx:0<=x:=by dsimp[x];clear*-hm hm';omega
  have he:e=0\/e=1:=by dsimp[e];clear*-m;omega
  have hB:=u7z x (h+i) hx (by linarith only[hh])
  rw[show x-(h+i)=x-h-i by ring] at hB
  have hA:=u7z x a hx ha;change g-i-R-(max 0 (x-h-i)+1)/2<=P at hb;change o+g-a-R-(max 0 (x-a)+1)/2<=Q at hw;have r:o+2*g=f+2*x+e:=by dsimp[x,f,e];ring
  have j:2*R = -f-i-a:=by dsimp[f];linarith only[hr]
  have w:2*f+a+e-o-i<=2*P:=by linarith only[j,r,hB,hb]
  have z:2*f+o+e+i-a<=2*Q:=by linarith only[j,r,hA,hw]
  have af:0<=2*m-(o+2*g):=by linarith only[p,hm]
  rw[max_eq_right af] at hl
  have extra:0<a -> 0<x -> 2*f+o+e+i-a+2<=2*Q:=by
   intro l xp;have ag:(max 0 (x-a)+1)/2<=x-1:=by clear*-l xp;omega
   linarith only[j,r,ag,hw]
  have v:0<h+i -> 0<x -> 2*f+a+e-o-i+2<=2*P:=by
   intro l xp;have ah:(max 0 (x-h-i)+1)/2<=x-1:=by clear*-l xp;omega
   linarith only[j,r,ah,hb]
  have ac:19*f+11*o+7*(a%2)<=5*P+28*C+3*i+7*a+19*e:=by
   have cq:2*Q+o-3<=4*C:=by clear*-hcq;omega
   have c:2*Q+2*(o/2)-2<=4*C:=by clear*-hcq;omega
   have hl:2*o+i<=h+i+a:=by linarith only[hah,hy]
   have si : 0 <= i:=by clear*-d;omega
   by_contra bad
   have q:e=0:=by clear*-w z cq bad he ho si ha;omega
   have s:o%2= (a+i)%2:=by clear*-r j q;omega
   have t:2*P+2*(o/2)-2<=4*C:=by clear*-hcp;omega
   have os:f=2*(f/2)+o%2:=by clear*-r q;omega
   have ea:a%2=0\/a%2=1:=by clear*-a;omega
   by_cases xp:0<x
   .by_cases l:0<a <;> by_cases hp:0<h+i
    .specialize v hp xp
     specialize extra l xp;clear*-v extra c bad d q s l ha ho j ea t os;have n : (a+i)/2=0 \/ (a+i)/2=1 \/ 2<=(a+i)/2:=by clear*-d ha;omega
     rcases n with n|n|n <;> omega
    .specialize extra l xp
     clear*-w extra c bad d q s l ha ho j hp hl ea t os;omega
    .specialize v hp xp
     clear*-v z c bad d q s l ha ho j ea t os;have n : (a+i)/2=0 \/ (a+i)/2=1 \/ 2<=(a+i)/2:=by clear*-d ha;omega
     rcases n with n|n|n <;> omega
    .clear*-w z c bad d q s l ha ho j hp hl ea t os
     omega
   have x0:x=0:=by clear*-hx xp;omega
   rcases min_le_iff.mp oddMin with h|h <;>
    clear*-w z c bad d q s ha ho j r x0 h ea si t os hl <;> omega
  dsimp[f,e] at ac;linarith only[hl,hk,ac,boundOne.2]
 have bound:loss<=k+4*i:=by clear*-hk hl hm p;omega
 have co:o/2<=C:=by clear*-hcp hp';omega
 by_cases one:i=0/\o=1/\a<=1
 .obtain ⟨i0,o1,a1⟩:=one
  have lt:loss<k:=by
   by_contra! b
   apply pos i0 o1 a1 <;>clear*-b hm hk hl p i0 o1<;>omega
  omega
 by_cases ad:o= -1/\a=0
 .obtain ⟨o1,a0⟩:=ad
  have lt:loss<k+4:=by
   by_contra! b
   apply neg o1 a0 <;>clear*-b hm hk hl p d o1 ho<;>omega
  omega
 by_cases ab:b=1 /\ o=1 /\ a<=1
 .obtain ⟨b1,o1,a1⟩:=ab
  have i1:i=1:=by clear*-b1 d boundOne;omega
  have lt:loss<k+4:=by
   by_contra! bad
   have :2<=a:=oneSite b1 o1 (by clear*-bad hm hk hl p i1 o1;omega)
     (by clear*-bad hm hk hl p i1 o1;omega)
   omega
  omega
 clear*-d bound co hp hp' ha ho one ad hah hh hy' ab boundOne;rcases d with h|h<;>omega
lemma uCDi (i o g a h y m k P Q C loss R:ℤ)(b:i=0\/i=1)(ac : -i<=o/\0<=g/\0<=a /\ -i<=h /\
   a+h=2*o+y/\0<=y/\y<=1)(w:let th:=o+2*g
       0 <= m/\m<=2*th/\2*((m+1)/2)-2*i<=k /\
        loss <= max 0 (2*m-th)+2*i)
  (payers:0<=P/\o/2<=P/\o/2<=Q /\
   o/2+(P-o/2)/2<=C/\o/2+(Q-o/2)/2<=C)
  (oddMin:o % 2≠0 -> min P Q<=o/2+2*g)
  (pole:let th:=o+2*g
      let e:=(m+1)/2
      th < m -> th-m-i-a=2*R /\
       g-i-R-(max 0 (th-e-h-i)+1)/2<=P /\
       o+g-a-R-(max 0 (th-e-a)+1)/2<=Q)
  (neg:o = -1 -> a=0 -> k= -2 -> loss=2 -> False)
  (pos:i=0 -> o=1 -> a<=1 -> k=0 -> loss=0 -> False) :
  4*loss+o+a%2<=4*k+2*P+4*C+17*i+a:=by
 dsimp only at w pole;rcases ac with ⟨ho,hg,ha,hh,hah,hy,hy'⟩;rcases w with ⟨hm,hm',hk,hl⟩;rcases payers with ⟨hp,hp',hq,hcp,hcq⟩
 by_cases j:o+2*g < m
 .let c:=m-(o+2*g)
  let x:=o+2*g-(m+1)/2;let e:=2*((m+1)/2)-m;obtain ⟨hr,hb,hw⟩:=pole j;have v:0<=x:=by dsimp[x];clear*-hm hm';omega
  have he:e=0\/e=1:=by dsimp[e];clear*-m;omega
  have hB:=u7z x (h+i) v (by linarith only[hh])
  rw[show x-(h+i)=x-h-i by ring] at hB
  have hA:=u7z x a v ha;change g-i-R-(max 0 (x-h-i)+1)/2<=P at hb;change o+g-a-R-(max 0 (x-a)+1)/2<=Q at hw;have s:o+2*g=c+2*x+e:=by dsimp[x,c,e];ring
  have f:2*R = -c-i-a:=by dsimp[c];linarith only[hr]
  have n:2*c+a+e-o-i<=2*P:=by linarith only[f,s,hB,hb]
  have r:2*c+o+e+i-a<=2*Q:=by linarith only[f,s,hA,hw]
  have ae:0<=2*m-(o+2*g):=by linarith only[j,hm]
  rw[max_eq_right ae] at hl
  have extra:0<a -> 0<x -> 2*c+o+e+i-a+2<=2*Q:=by
   intro l xp;have af:(max 0 (x-a)+1)/2<=x-1:=by clear*-l xp;omega
   linarith only[f,s,af,hw]
  have p:0<c:=by unfold c;omega
  have z:4*c+o+a%2<=2*P+4*C+i+a+4*e:=by
   clear*-b ha ho he s hcq hcp n r oddMin p extra f v hp hp' hq
   by_contra bad
   have ad:a+6*e+i<2+o%2+a%2:=by clear*-n r hcq bad;omega
   have t:e=0:=by clear*-ad p he b ha;omega
   by_cases az:a=0
   .clear*-b az f hcq hcp p n r t bad hp hp' ho hq
    rcases b with h|h<;>omega
   have l:0< a:=by omega
   by_cases xp:0< x
   .have q:=extra l xp
    clear*-l q n b p t hcq hcp bad f;rcases b with h|h<;>omega
   by_cases d:o%2=0
   .clear*-b f hcq hcp n r p d t l bad
    rcases b with h|h<;>omega
   have ag:=oddMin d;clear*-n r hcp hcq s xp v p d t l ag b bad f;rcases b with h|h<;>omega
  dsimp only[c,e] at z;linarith only[z,hl,hk]
 .have hc:o/2<=C:=by clear*-hcp hp';omega
  have ab:a<=2*o+1+i:=by omega
  clear*-hp hp' hc b ho ha neg pos hm hk hl j ab
  by_contra bad
  have bound:loss<=k+4*i:=by clear*-hk hl hm j;omega
  have exc:(i=0/\o=1/\a<=1)\/(i=1/\o= -1/\a=0):=by
   clear*-hp hc bound ho ha bad b ab;rcases b with h|h<;>omega
  rcases exc with ⟨i0,d,aa⟩|⟨i1,d,aa⟩
  .apply pos i0 d aa
   all_goals clear*-i0 d aa bad ha hm hk hl hp hc j;omega
  .apply neg d aa
   all_goals clear*-i1 d aa bad ha hm hk hl hp hc j;omega
end ProximityPrize.SubmissionBinaryLower.ujB
namespace ProximityPrize.SubmissionBinaryLower.ujB
open Polynomial ubl ubY ubQ ucb
open ucB ucP ucZ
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
local notation (priority := high) "X" => Polynomial.X
attribute [local irreducible] Ndom
private lemma nz (p:K[X])(a:p≠0):planeMap p≠0 :=
 fun z=>a ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))
private lemma Mn:planeMap Ndom≠0:=nz _ (fun z=>by
 have h:=udu;rw[z,natDegree_zero] at h;omega)
private lemma uDy0 (o g h y m k P Q C loss R:ℤ)(n:2<=h)(w:1+h=2*o+y)(hy:y<=1)(m0:0<=m)(mc:m+4<=2*(o+2*g))(d:2*((m+1)/2)<=k)(e:loss<=max 0 (2*m-(o+2*g)))(hp:o/2<=P)(s:o/2+(P-o/2)/2<=C)(c:o/2+(Q-o/2)/2<=C)(i:o+2*g<m -> o+2*g-m-1=2*R /\
  g-R-(max 0 (o+2*g-(m+1)/2-h)+1)/2<=P /\
  o+g-1-R-(max 0 (o+2*g-(m+1)/2-1)+1)/2<=Q)(j:o=1 -> k=0 -> loss=0 -> False):
 4*loss+2*o+1<=4*k+P+6*C:=by
 have q:1<=o:=by omega
 by_cases b:o+2*g<m
 .obtain ⟨hr,bp,bq⟩:=i b
  let a:=o+2*g-(m+1)/2;have x:2<=a:=by unfold a;omega
  have v:(max 0 (a-h)+1)/2<=a-2:=by clear*-x n;omega
  have u:(max 0 (a-1)+1)/2<=a-1:=by clear*-x;omega
  have p1:2*m-2*(o+2*g)+5-o<=2*P:=by unfold a at v;clear*-v bp hr;omega
  have r:2*m-2*(o+2*g)+1+o<=2*Q:=by unfold a at u;clear*-u bq hr;omega
  have l:2*Q+o-3<=4*C:=by clear*-c;omega
  clear*-m0 p1 r l q b d e hr c
  by_cases oa:o>=3
  .omega
  have p:o=1\/o=2:=by omega
  rcases p with rfl|rfl<;>omega
 have z:loss<=k:=by omega
 have t:o/2<=C:=by omega
 by_cases f:o=1
 .have st:loss<k:=by
   by_contra! h
   apply j f <;> clear*-h f d e b m0 <;> omega
  omega
 omega
lemma uCDn {D:ubN} {s:ubh D}
  {p q:K[X]} {R T:E}(A:NativeAlphaData s p q R T)(p0:s.P0≠0)(bn:D.gj 1≠0)(qn:q≠0)(r:K[X])(p2:p ^ 2=(D.gj 2*D.gj 0).derivative)(q2:q ^ 2=(D.gj 2*D.gj 1).derivative)(r2:r ^ 2=(D.gj 1*D.gj 0).derivative)(Rn:R≠0)(Tn:T≠0)(norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)(Cn:A.discriminant≠0)(cap:∀ i,D.k i<=3)(au:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)(x:L) :
  -4*ord x (ext (ud5 s q r))+ord x (ext A.layer.next)+
   ord x (ext (planeMap (D.gj 2)))%2 <=
   4*ord x (ext (udG p q r))+2*ord x (ext A.P) +
    4*ord x (ext A.discriminant)+17*ucY D x -
    16*udQ D x+ord x (ext (planeMap (D.gj 2))) /\
  -19*ord x (ext (ud5 s q r))+11*ord x (ext A.layer.next)+
   7*(ord x (ext (planeMap (D.gj 2)))%2) <=
   19*ord x (ext (udG p q r))+5*ord x (ext A.P) +
    28*ord x (ext A.discriminant)+87*ucY D x - 8*uem D x -
    76*udQ D x+7*ord x (ext (planeMap (D.gj 2))) /\
  -4*ord x (ext (ud5 s q r))+2*ord x (ext A.layer.next)+(
   ord x (ext (planeMap (D.gj 2)))%2) <=
   4*ord x (ext (udG p q r))+ord x (ext A.P) +
    6*ord x (ext A.discriminant)+18*ucY D x-uem D x -
    17*udQ D x+ord x (ext (planeMap (D.gj 2))):=by
 let a:=ext (planeMap (D.gj 2))
 let b:=ext (planeMap (D.gj 1))
 let M:=ext (planeMap Ndom)
 let v:=ext (planeValue s)
 let ah:=ext (planeMap p)
 let n:=ext (planeMap q)
 let ae:=ext (planeMap r)
 let P:=ext A.P
 let Q:=ext A.Q
 let C₀:=ext A.discriminant
 let t:=ext A.layer.next
 let g:=ext (planeMap A.G)
 let γ:=ext (planeMap (C A.gamma))
 let k:=ext (udG p q r)
 let u:=ext (ud5 s q r)
 let ac:=ext R
 let af:=ext (planeMap A.Y)
 let c:=ucY D x
 let o:=udQ D x
 have aN:a≠0:=(_root_.map_ne_zero ext).mpr (nz _ D.ucc)
 have bN:b≠0:=(_root_.map_ne_zero ext).mpr (nz _ bn)
 have mN:M≠0:=(_root_.map_ne_zero ext).mpr Mn
 have qN:n≠0:=(_root_.map_ne_zero ext).mpr (nz _ qn)
 have kN:k≠0:=(_root_.map_ne_zero ext).mpr (ukF s p q r p2 q2 r2)
 have uN:u≠0:=(_root_.map_ne_zero ext).mpr (ukT s p0 q r q2 r2)
 have fN:t≠0:=(_root_.map_ne_zero ext).mpr A.layer.next_ne
 have γN:γ≠0:=(_root_.map_ne_zero ext).mpr (nz _ (C_ne_zero.mpr A.gamma_ne))
 have γ0:ord x γ=0:=uiZ x _
 have ax:n=t*g ^ 2:=by
  have h:planeMap q=A.layer.next*(planeMap A.G) ^ 2:=A.layer.wronskian
  simpa only [n,t,g,map_mul,map_pow] using congrArg ext h
 have gN:g≠0:=fun z=>qN (by rw[ax,z,zero_pow (by decide:(2:ℕ)≠0),mul_zero])
 have θ:=congrArg (ord x) ax
 rw[ord_mul x fN (pow_ne_zero _ gN),ord_pow x gN] at θ
 change ord x n=ord x t+2*ord x g at θ
 have av:A.Y.Separable:=uic A.layer.coprime
 have YN:af≠0:=(_root_.map_ne_zero ext).mpr (nz _ av.ne_zero)
 have am:ord x af<=1:=by
  dsimp only[af]
  rw[ucj]
  exact_mod_cast rootMultiplicity_le_one_of_separable (av.map (f:=jK)) x
 have ab:a*b=M*(t ^ 2*af):=by
  have aa:planeMap (D.gj 2)*planeMap (D.gj 1)=planeMap Ndom*udN D:=by
   unfold udN
   rw[mul_comm (planeMap Ndom),div_mul_cancel₀ _ Mn,map_mul]
  rw[A.layer.factor] at aa
  have h:planeMap (D.gj 2)*planeMap (D.gj 1)=planeMap Ndom*(A.layer.next ^ 2*planeMap A.Y):=aa
  simpa only [a,b,M,t,af,map_mul,map_pow] using congrArg ext h
 have al:=congrArg (ord x) ab
 rw[ord_mul x aN bN,ord_mul x mN (mul_ne_zero (pow_ne_zero _ fN) YN),
  ord_mul x (pow_ne_zero _ fN) YN,ord_pow x fN] at al
 change ord x a+ord x b=ord x M+(2*ord x t+ord x af) at al
 have aw:M ^ 2*k=ah ^ 2+n*ae:=by
  have h:(planeMap Ndom) ^ 2*udG p q r=(planeMap p) ^ 2+planeMap q*planeMap r:=by
   unfold udG
   rw[mul_comm ((planeMap Ndom) ^ 2),div_mul_cancel₀ _ (pow_ne_zero _ Mn)]
  simpa only [M,k,ah,n,ae,map_mul,map_pow,map_add] using congrArg ext h
 have ay:M ^ 2*u=ae+n*v ^ 2:=by
  have h:(planeMap Ndom) ^ 2*ud5 s q r=planeMap r+planeMap q*(planeValue s) ^ 2:=by
   unfold ud5
   rw[mul_comm ((planeMap Ndom) ^ 2),div_mul_cancel₀ _ (pow_ne_zero _ Mn)]
  simpa only [M,u,ae,n,v,map_mul,map_pow,map_add] using congrArg ext h
 have ai (p:K[X]):0<=ord x (ext (planeMap p)):=by rw[ucj];positivity
 have a0:0<=ord x a:=ai _
 have b0:0<=ord x b:=ai _
 have g0:0<=ord x g:=ai _
 have ao:0<=ord x af:=ai _
 have pc:0<=ord x P:=A.uAEa bn x (A.P_ne_of_discriminant_ne Cn)
 have fo : -c<=ord x t:=(A.u15 bn x).1
 obtain ⟨pn,Qn,yp,yq,cp,cq⟩:=A.uAtW Cn x
 have aB:ord x t % 2≠0 -> min (ord x P) (ord x Q)<=ord x t/2+2*ord x g :=
  uCaP A qn Cn x
 let l (y:K):=ext (planeValue s+planeMap (C y))
 let w (y:K):=ext (planeMap (p+q*C y))
 let ag (y:K):=ext (planeMap (r+q*(C y) ^ 2))
 change -4*ord x u+ord x t+ord x a%2 <=
    4*ord x k+2*ord x P+4*ord x C₀+17*c-16*o+ord x a /\
    -19*ord x u+11*ord x t+7*(ord x a%2)<=19*ord x k+5*ord x P+28*ord x C₀+87*c-8*uem D x-76*o+7*ord x a /\
    -4*ord x u+2*ord x t+(ord x a%2)<=4*ord x k+ord x P+6*ord x C₀+18*c-uem D x-17*o+ord x a
 have aA (e m:ℤ) (y:K) (me:ord x M=e) (sh:c<=e) (site:c=0\/c=1)
   (bH : -c<=ord x b-e)
   (m0:0 <= m) (mC:m<=2*ord x n) (kC:2*((m+1)/2)-2*c+4*o<=ord x k)
   (uC : -ord x u <= max 0 (2*m-ord x n)+2*c)
   (deep:ord x n < m -> l y≠0/\ord x (l y)=e-c-m /\
    (w y=0\/(m+1)/2+(e-c)<=ord x (w y)))
   (bonus:o≠0 -> o=1/\c=0/\ord x a=1/\2<=ord x b-e/\m+4<=2*ord x n)
   (ad:rationalDerivative (a*l y)=0\/0<=ord x (rationalDerivative (a*l y)))
   (bd:rationalDerivative (b*l y)=0\/2*(e-c)<=ord x (rationalDerivative (b*l y))) :
   -4*ord x u+ord x t+ord x a%2 <=
    4*ord x k+2*ord x P+4*ord x C₀+17*c-16*o+ord x a /\
    -19*ord x u+11*ord x t+7*(ord x a%2)<=19*ord x k+5*ord x P+28*ord x C₀+87*c-8*uem D x-76*o+7*ord x a /\
    -4*ord x u+2*ord x t+(ord x a%2)<=4*ord x k+ord x P+6*ord x C₀+18*c-uem D x-17*o+ord x a:=by
  let h:=ord x b-e
  have ha:ord x a+h=2*ord x t+ord x af:=by
   unfold h;rw[me] at al;linarith only[al]
  have ak (hh:ord x t+2*ord x g < m) :
    ord x t+2*ord x g-m-c-ord x a=2*ord x ac /\
    ord x g-c-ord x ac-(max 0 (ord x t+2*ord x g-(m+1)/2-h-c)+1)/2<=ord x P /\
    ord x t+ord x g-ord x a-ord x ac -
     (max 0 (ord x t+2*ord x g-(m+1)/2-ord x a)+1)/2<=ord x Q:=by
   obtain ⟨vn,vo,py⟩:=deep (by rw[θ];exact hh)
   obtain ⟨L₀,ae,A₀⟩:=A.shifted_odd_plane_equations qn y
   have aJ:n*l y+w y=M*a*(γ*ac) ^ 2:=by
    simpa only [n,l,w,M,a,γ,ac,map_mul,map_add,map_pow] using congrArg ext L₀
   have aF:rationalOdd (b*l y)=rationalOdd (b*w y/n)+γ*M*ac/g*P:=by
    have H:=congrArg ext ae
    simp only[map_add,map_mul,map_div₀,<- uts] at H
    rw[mul_div_assoc b (w y) n]
    simpa only [b,l,w,n,γ,M,ac,g,P,map_add,map_mul,map_div₀] using H
   have aE:rationalOdd (a*l y)=rationalOdd (a*w y/n)+γ*a*ac/(t*g)*Q:=by
    have H:=congrArg ext A₀
    simp only[map_add,map_mul,map_div₀,<- uts] at H
    rw[mul_div_assoc a (w y) n]
    simpa only [a,l,w,n,γ,ac,t,g,Q,map_add,map_mul,map_div₀] using H
   have pay:=uBTc (a:=a) (b:=b) (p:=w y) (q:=n)
    (v:=l y) (M:=M) (g:=g) (R:=ac) (gamma:=γ) (f:=t) (P:=P) (Q:=Q)
    x aN bN qN vn mN gN γN fN pn Qn
    γ0 aJ aF aE e c m me sh m0 vo (by rw[θ];exact hh) py bd ad
   rw[θ] at pay
   exact ⟨pay.1.symm,pay.2.1,pay.2.2⟩
  have hC:2*((m+1)/2)-2*c<=ord x k-4*o:=by linarith only[kC]
  rw[θ] at mC uC
  have aj:=uCDr A p0 bn qn r p2 q2 r2 Rn Tn norm cap x
  have aG:=uCDi c (ord x t) (ord x g) (ord x a) h (ord x af) m
   (ord x k-4*o) (ord x P) (ord x Q) (ord x C₀) (-ord x u) (ord x ac)
   site ⟨fo,g0,a0,bH,ha,ao,am⟩ ⟨m0,mC,hC,uC⟩ ⟨pc,yp,yq,cp,cq⟩ aB ak aj.1 aj.2
  have limit:=A.uCDl x fN gN mN YN pn Qn
  have aH:=uCXg c (ord x t) (ord x g) (ord x a) h (ord x af) m
   (ord x k-4*o) (ord x P) (ord x Q) (ord x C₀) (-ord x u) (ord x ac)
   site ⟨fo,g0,a0,bH,ha,ao,am⟩ ⟨m0,mC,hC,uC⟩ ⟨pc,yp,yq,cp,cq⟩ limit ak aj.1 aj.2
   (uem D x) (u0v D x) (uAu4 A p0 bn qn r p2 q2 r2 Rn Tn norm cap x)
  have aI:=uCDj c (ord x t) (ord x g) (ord x a) h (ord x af) m
   (ord x k-4*o) (ord x P) (ord x Q) (ord x C₀) (-ord x u) (ord x ac)
   site ⟨fo,g0,a0,bH,ha,ao,am⟩ ⟨m0,mC,hC,uC⟩ ⟨pc,yp,yq,cp,cq⟩ limit ak aj.1 aj.2
   (uem D x) (u0v D x) (uAu4 A p0 bn qn r p2 q2 r2 Rn Tn norm cap x)
  refine ⟨by linarith only[aG],by linarith only[aH],?_⟩
  by_cases cz:o=0
  .linarith only[aI,cz]
  obtain ⟨cv,iz,az,hb,mc⟩:=bonus cz
  have hh:2<=h:=hb
  rw[θ] at mc
  rw[az] at ha
  rw[iz,az] at ak
  rw[iz] at hC uC
  simp only[sub_zero,zero_add,mul_zero,add_zero] at hC uC ak
  have aD:=uDy0 _ _ _ _ _ _ _ _ _ _ _ hh ha am m0 mc hC uC yp cp cq ak
   (aj.2 iz · az.le)
  have on:=u0v D x
  change 0<=uem D x/\uem D x <= c at on
  have ap:ord x a%2=1:=by rw[az];decide
  linarith only[aD,cv,iz,az,on.2,ap]
 have off (e:ℤ) (me:ord x M=e) (low:c=e) (site:e=0\/e=1) (credit:o=0) :
   -4*ord x u+ord x t+ord x a%2 <=
    4*ord x k+2*ord x P+4*ord x C₀+17*c-16*o+ord x a /\
    -19*ord x u+11*ord x t+7*(ord x a%2)<=19*ord x k+5*ord x P+28*ord x C₀+87*c-8*uem D x-76*o+7*ord x a /\
    -4*ord x u+2*ord x t+(ord x a%2)<=4*ord x k+ord x P+6*ord x C₀+18*c-uem D x-17*o+ord x a:=by
  have Pv:0<=ord x (ah ^ 2*v):=umt s 2 0 p p2 x
  have Qv:0<=ord x (n ^ 2*v):=umt s 2 1 q q2 x
  have Bv:0<=ord x (ae ^ 2*v):=umt s 1 0 r r2 x
  obtain ⟨m,m0,mC,kC,uC,deep⟩:=uBTi (p:=ah) (q:=n) (r:=ae) (V:=v)
   (M:=M) (k:=k) (U:=u) x qN mN kN uN aw ay e me (ai _) (ai _) (ai _) Pv Qv Bv
  have ad:=u1m s 2 x
  have bd:=u1m s 1 x
  have aM:2*((m+1)/2)-2*c+4*o<=ord x k:=by rw[low,credit];simpa using kC
  have uC' : -ord x u <= max 0 (2*m-ord x n)+2*c:=by rw[low];exact uC
  have aC:ord x n < m -> l 0≠0/\ord x (l 0)=e-c-m /\
    (w 0=0\/(m+1)/2+(e-c)<=ord x (w 0)):=by
   rw[low,sub_self]
   simpa only [l,w,C_0,map_zero,mul_zero,add_zero,zero_sub] using deep
  have aq:rationalDerivative (a*l 0)=0\/0<=ord x (rationalDerivative (a*l 0)):=by
   right;simpa only [l,C_0,map_zero,add_zero] using ad
  have ar:rationalDerivative (b*l 0)=0\/2*(e-c)<=ord x (rationalDerivative (b*l 0)):=by
   right;rw[low,sub_self,mul_zero];simpa only [l,C_0,map_zero,add_zero] using bd
  exact aA e m 0 me (by rw[low]) (by rw[low];exact site) (by rw[low];linarith only[b0])
   m0 mC aM uC' aC (fun ne=>False.elim (ne credit)) aq ar
 by_cases an:∃ j:I,x=jK (BinaryIRSProfile.domain j)
 .obtain ⟨j,ix⟩:=an
  have me:ord x M=1:=ulo x ⟨j,ix⟩
  have cr:=upg D j x ix
  by_cases hi:2<=D.k j
  .have low:c=0:=by
    unfold c ucY
    apply if_neg
    intro hx
    obtain ⟨i,mi,h⟩:=Finset.mem_map.mp hx
    change jK (BinaryIRSProfile.domain i)=x at h
    have ij:=BinaryIRSProfile.domain.injective ((jK).injective (h.trans ix))
    have aK:=(Finset.mem_filter.mp mi).2
    rw[ij] at aK;omega
   let y:=D.y j
   let yy:=ext (planeMap (C y))
   have vY:l y=v+yy:=by simp only[l,v,yy,map_add]
   have pY:w y=ah+n*yy:=by simp only[w,ah,n,yy,map_add,map_mul]
   have rY:ag y=ae+n*yy ^ 2:=by simp only[ag,ae,n,yy,map_add,map_mul,map_pow]
   obtain ⟨_,e₂,e₃⟩:=uuy n ah ae v yy
   have dY:M ^ 2*k=(w y) ^ 2+n*ag y:=by rw[pY,rY,e₂];exact aw
   have uY:M ^ 2*u=ag y+n*(l y) ^ 2:=by rw[vY,rY,e₃];exact ay
   have credit:o=(if D.k j=3 then 1 else 0):=cr
   have c0:0 <= o:=by rw[credit];split<;>omega
   have co:=uADj s j hi (cap j) (au j) bn p q r qn p2 q2 r2 x ix
   have aL:(w y=0\/1+2*o<=ord x (w y))/\2*o<=ord x n /\
     (ag y=0\/2+2*o<=ord x (ag y)) /\
     (l y≠0 -> ord x (l y)<=0 ->
      (w y=0\/3+4*o<=2*ord x (w y)+ord x (l y)) /\
      1+4*o<=2*ord x n+ord x (l y) /\
       (ag y=0\/5+4*o<=2*ord x (ag y)+ord x (l y))):=by
    rw[credit];exact co
   obtain ⟨pC,qC,rC,mix⟩:=aL
   obtain ⟨m,m0,mt,kC,uC,_,ps,vs⟩:=uADn (p:=w y) (q:=n)
    (r:=ag y) (V:=l y) (M:=M) (k:=k) (U:=u)
    x qN mN kN uN dY uY me o c0 pC qC rC mix
   have mC:m<=2*ord x n:=by linarith only[mt,c0]
   have deep (hh:ord x n<m):l y≠0/\ord x (l y)=1-m/\
     (w y=0\/(m+1)/2+1<=ord x (w y)):=by
    obtain ⟨vn,vo⟩:=vs (by linarith only[hh,qC,c0])
    exact ⟨vn,vo,ps⟩
   have bonus (ne:o≠0):o=1/\c=0/\ord x a=1/\2<=ord x b-1/\m+4<=2*ord x n:=by
    have jk:D.k j=3:=by by_contra hn;exact ne (credit.trans (if_neg hn))
    have cv:o=1:=credit.trans (if_pos jk)
    refine ⟨cv,low,?_,?_,by linarith only[mt,cv]⟩
    .dsimp only[a]
     rw[ix,ucj,<- eq_rootMultiplicity_map (jK).injective,
        (ujA.u2c j jk (au j)).2.2.2]
     norm_num
    .dsimp only[b]
     rw[ix,ucj,<- eq_rootMultiplicity_map (jK).injective]
     have v:=(le_rootMultiplicity_iff bn).mpr (ujA.ul2 (D:=D) j)
     rw[jk] at v
     omega
   have b1:1<=ord x b:=by
    dsimp only[b]
    rw[ix,ucj,<- eq_rootMultiplicity_map (jK).injective]
    have d:=(rootMultiplicity_pos bn).mpr (upT j hi)
    omega
   obtain ⟨ad,bd⟩:=u4x s j (cap j)
   have aq:rationalDerivative (a*l y)=0\/0<=ord x (rationalDerivative (a*l y)):=by
    dsimp only[a,l]
    rw[<- map_mul,uh8,ix]
    exact uqD _ _ 0 (ad.imp_right ((by positivity:(0:ℤ)<=↑(2*D.k j-4:ℕ)).trans ·))
   have ar:rationalDerivative (b*l y)=0\/2*(1-c)<=ord x (rationalDerivative (b*l y)):=by
    dsimp only[b,l]
    rw[low,<- map_mul,uh8,ix]
    have d:(2:ℤ)<=↑(2*D.k j-2:ℕ):=by omega
    exact uqD _ _ 2 (bd.imp_right (d.trans ·))
   exact aA 1 m y me (by rw[low];omega) (Or.inl low) (by rw[low];linarith only[b1]) m0 mC
    (by simpa only [low,mul_zero,sub_zero] using kC)
    (by simpa only [low,mul_zero,add_zero] using uC)
    (by simpa only [low,sub_zero] using deep) bonus aq ar
  .have low:c=1:=by
    unfold c ucY
    apply if_pos
    exact Finset.mem_map.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩,ix.symm⟩
   have credit:o=0:=by rw[show o=udQ D x from rfl,cr,if_neg (by omega)]
   exact off 1 me low (Or.inr rfl) credit
 .have me:ord x M=0:=usX x an
  have low:c=0:=by
   unfold c ucY
   apply if_neg
   intro h
   obtain ⟨i,_,e⟩:=Finset.mem_map.mp h
   exact an ⟨i,e.symm⟩
  exact off 0 me low (Or.inl rfl) (u6F D x an)
