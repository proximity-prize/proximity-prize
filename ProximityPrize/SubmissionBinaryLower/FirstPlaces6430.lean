import ProximityPrize.SubmissionBinaryLower.AlphaScalar684
import ProximityPrize.SubmissionBinaryLower.FirstShallow6430
local notation "OC" a:arg b:arg => (by clear * - a b;omega)
local notation "OB" a:arg => (by clear * - a;omega)
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ujB
set_option maxHeartbeats 1800000
set_option maxRecDepth 4600
private theorem u7z (x h:ℤ) (hx:0<=x) (hh:0<=h):
  (max 0 (x-h)+1)/2<=x:=by
 rcases le_total 0 (x-h) with ACX | ACX
 .rw[max_eq_right ACX];omega
 .rw[max_eq_left ACX];omega
private theorem L6 (i o g a h y m k P Q C XC R:ℤ)
  (site:i=0\/i=1)
  (orders: -i<=o/\0<=g/\0<=a/\ -i<=h/\
   a+h=2*o+y/\0<=y/\y<=1)
  (Sk: let th:=o+2*g
       0<=m/\m<=2*th/\2*((m+1)/2)-2*i<=k/\
        XC<=max 0 (2*m-th)+2*i)
  (GY2:0<=P/\o/2<=P/\o/2<=Q/\
   o/2+(P-o/2)/2<=C/\o/2+(Q-o/2)/2<=C)
  (D12:min P Q<=o/2+2*g)
  (Qw:let th:=o+2*g
      let e:=(m+1)/2
      th<m ->th-m-i-a=2*R/\
       g-i-R-(max 0 (th-e-h-i)+1)/2<=P/\
       o+g-a-R-(max 0 (th-e-a)+1)/2<=Q)
  (neg:o= -1 ->a=0 ->k= -2 ->XC=2 ->False)
  (pos:i=0 ->o=1 ->a<=1 ->k=0 ->XC=0 ->False)
  (b:ℤ) (K3:0<=b/\ b<=i) (K6:b=1 ->o=1 ->k= -2 ->XC=2 ->2<=a):
  19*XC+11*o+7*(a%2)<=19*k+5*P+28*C+87*i-8*b+7*a:=by
 dsimp only at Sk Qw
 rcases orders with ⟨ho,hg,ha,hh,hah,hy,hy'⟩
 rcases Sk with ⟨hm,hm',hk,hl⟩
 rcases GY2 with ⟨hp,hp',hq,hcp,hcq⟩
 by_cases deep:o+2*g<m
 .let sig:=m-(o+2*g)
  let x:=o+2*g-(m+1)/2
  let e:=2*((m+1)/2)-m
  obtain ⟨hr,hb,hw⟩:=Qw deep
  have hx:0<=x:=by dsimp[x]; clear * - hm hm'; omega
  have he:e=0\/e=1:=by dsimp[e]; clear * - m; omega
  have hB:=u7z x (h+i) hx (by linarith only[hh])
  rw[show x-(h+i)=x-h-i by ring] at hB
  have hA:=u7z x a hx ha
  change g-i-R-(max 0 (x-h-i)+1)/2<=P at hb
  change o+g-a-R-(max 0 (x-a)+1)/2<=Q at hw
  have ht:o+2*g=sig+2*x+e:=by dsimp[x,sig,e];ring
  have hr':2*R= -sig-i-a:=by dsimp[sig];linarith only[hr]
  have hP:2*sig+a+e-o-i<=2*P:=by linarith only[hr',ht,hB,hb]
  have hQ:2*sig+o+e+i-a<=2*Q:=by linarith only[hr',ht,hA,hw]
  have AGG:0<=2*m-(o+2*g):=by linarith only[deep,hm]
  rw[max_eq_right AGG] at hl
  have extra:0<a ->0<x ->2*sig+o+e+i-a+2<=2*Q:=by
   intro ap xp
   have hpa:(max 0 (x-a)+1)/2<=x-1:=OC ap xp
   linarith only[hr',ht,hpa,hw]
  have FKm:0<h+i ->0<x ->2*sig+a+e-o-i+2<=2*P:=by
   intro ap xp
   have hpb:(max 0 (x-h-i)+1)/2<=x-1:=OC ap xp
   linarith only[hr',ht,hpb,hb]
  have core:19*sig+11*o+7*(a%2)<=5*P+28*C+3*i+7*a+19*e:=by
   have cq:2*Q+o-3<=4*C:=OB hcq
   have c:2*Q+2*(o/2)-2<=4*C:=OB hcq
   have hl:2*o+i<=h+i+a:=by linarith only[hah,hy]
   have si:0<=i:=OB site
   by_contra KG
   have e0:e=0:=by clear * - hP hQ cq KG he ho si ha;omega
   have AE6:o%2= (a+i)%2:=by clear * - ht hr' e0;omega
   have cP:2*P+2*(o/2)-2<=4*C:=OB hcp
   have os:sig=2*(sig/2)+o%2:=OC ht e0
   have ea:a%2=0\/a%2=1:=OB a
   by_cases xp:0<x
   .by_cases ap:0<a<;>by_cases hp:0<h+i
    .specialize FKm hp xp
     specialize extra ap xp
     clear * - FKm extra c KG site e0 AE6 ap ha ho hr' ea cP os
     have few:(a+i)/2=0 \/(a+i)/2=1 \/2<=(a+i)/2:=OC site ha
     rcases few with few|few|few<;>omega
    .specialize extra ap xp
     clear * - hP extra c KG site e0 AE6 ap ha ho hr' hp hl ea cP os
     omega
    .specialize FKm hp xp
     clear * - FKm hQ c KG site e0 AE6 ap ha ho hr' ea cP os
     have few:(a+i)/2=0 \/(a+i)/2=1 \/2<=(a+i)/2:=OC site ha
     rcases few with few|few|few<;>omega
    .clear * - hP hQ c KG site e0 AE6 ap ha ho hr' hp hl ea cP os
     omega
   have x0:x=0:=OC hx xp
   rcases min_le_iff.mp D12 with h|h<;>
    clear * - hP hQ c KG site e0 AE6 ha ho hr' ht x0 h ea si cP os hl <;> omega
  dsimp[sig,e] at core
  linarith only[hl,hk,core,K3.2]
 have bound:XC<=k+4*i:=by clear * - hk hl hm deep;omega
 have co:o/2<=C:=OC hcp hp'
 by_cases one:i=0/\o=1/\a<=1
 .obtain ⟨i0,o1,a1⟩:=one
  have lt:XC<k:=by
   by_contra! b
   apply pos i0 o1 a1 <;>clear * - b hm hk hl deep i0 o1<;>omega
  omega
 by_cases yL:o= -1/\a=0
 .obtain ⟨o1,a0⟩:=yL
  have lt:XC<k+4:=by
   by_contra! b
   apply neg o1 a0 <;>clear * - b hm hk hl deep site o1 ho<;>omega
  omega
 by_cases touch:b=1/\ o=1/\ a<=1
 .obtain ⟨b1,o1,a1⟩:=touch
  have i1:i=1:=by clear * - b1 site K3;omega
  have lt:XC<k+4:=by
   by_contra! KG
   have :2<=a:=K6 b1 o1 (by clear * - KG hm hk hl deep i1 o1;omega)
     (by clear * - KG hm hk hl deep i1 o1;omega)
   omega
  omega
 clear * - site bound co hp hp' ha ho one yL hah hh hy' touch K3
 rcases site with h|h<;>omega
theorem SDs (i o g a h y m k P Q C XC R:ℤ)
  (site:i=0\/i=1)
  (orders: -i<=o/\0<=g/\0<=a/\ -i<=h/\
   a+h=2*o+y/\0<=y/\y<=1)
  (Sk: let th:=o+2*g
       0<=m/\m<=2*th/\2*((m+1)/2)-2*i<=k/\
        XC<=max 0 (2*m-th)+2*i)
  (GY2:0<=P/\o/2<=P/\o/2<=Q/\
   o/2+(P-o/2)/2<=C/\o/2+(Q-o/2)/2<=C)
  (D12:o % 2≠0 ->min P Q<=o/2+2*g)
  (Qw:let th:=o+2*g
      let e:=(m+1)/2
      th<m ->th-m-i-a=2*R/\
       g-i-R-(max 0 (th-e-h-i)+1)/2<=P/\
       o+g-a-R-(max 0 (th-e-a)+1)/2<=Q)
  (neg:o= -1 ->a=0 ->k= -2 ->XC=2 ->False)
  (pos:i=0 ->o=1 ->a<=1 ->k=0 ->XC=0 ->False):
  4*XC+o+a%2<=4*k+2*P+4*C+17*i+a:=by
 dsimp only at Sk Qw
 rcases orders with ⟨ho,hg,ha,hh,hah,hy,hy'⟩
 rcases Sk with ⟨hm,hm',hk,hl⟩
 rcases GY2 with ⟨hp,hp',hq,hcp,hcq⟩
 by_cases deep:o+2*g<m
 .let sig:=m-(o+2*g)
  let x:=o+2*g-(m+1)/2
  let e:=2*((m+1)/2)-m
  obtain ⟨hr,hb,hw⟩:=Qw deep
  have hx:0<=x:=by dsimp[x]; clear * - hm hm'; omega
  have he:e=0\/e=1:=by dsimp[e]; clear * - m; omega
  have hB:=u7z x (h+i) hx (by linarith only[hh])
  rw[show x-(h+i)=x-h-i by ring] at hB
  have hA:=u7z x a hx ha
  change g-i-R-(max 0 (x-h-i)+1)/2<=P at hb
  change o+g-a-R-(max 0 (x-a)+1)/2<=Q at hw
  have ht:o+2*g=sig+2*x+e:=by dsimp[x,sig,e];ring
  have hr':2*R= -sig-i-a:=by dsimp[sig];linarith only[hr]
  have hP:2*sig+a+e-o-i<=2*P:=by linarith only[hr',ht,hB,hb]
  have hQ:2*sig+o+e+i-a<=2*Q:=by linarith only[hr',ht,hA,hw]
  have AGG:0<=2*m-(o+2*g):=by linarith only[deep,hm]
  rw[max_eq_right AGG] at hl
  have extra:0<a ->0<x ->2*sig+o+e+i-a+2<=2*Q:=by
   intro ap xp
   have hpa:(max 0 (x-a)+1)/2<=x-1:=OC ap xp
   linarith only[hr',ht,hpa,hw]
  have hs:0<sig:=by unfold sig;omega
  have core:4*sig+o+a%2<=2*P+4*C+i+a+4*e:=by
   clear * - site ha ho he ht hcq hcp hP hQ D12 hs extra hr' hx hp hp' hq
   by_contra KG
   have small:a+6*e+i<2+o%2+a%2:=by clear * - hP hQ hcq KG; omega
   have e0:e=0:=by clear * - small hs he site ha; omega
   by_cases az:a=0
   .clear * - site az hr' hcq hcp hs hP hQ e0 KG hp hp' ho hq
    rcases site with h|h<;>omega
   have ap:0<a:=by omega
   by_cases xp:0<x
   .have q:=extra ap xp
    clear * - ap q hP site hs e0 hcq hcp KG hr'
    rcases site with h|h<;>omega
   by_cases oo:o%2=0
   .clear * - site hr' hcq hcp hP hQ hs oo e0 ap KG
    rcases site with h|h<;>omega
   have lim:=D12 oo
   clear * - hP hQ hcp hcq ht xp hx hs oo e0 ap lim site KG hr'
   rcases site with h|h<;>omega
  dsimp only[sig,e] at core
  linarith only[core,hl,hk]
 .have hc:o/2<=C:=OC hcp hp'
  have ab:a<=2*o+1+i:=by omega
  clear * - hp hp' hc site ho ha neg pos hm hk hl deep ab
  by_contra KG
  have bound:XC<=k+4*i:=by clear * - hk hl hm deep; omega
  have ZJ:(i=0/\o=1/\a<=1)\/(i=1/\o= -1/\a=0):=by
   clear * - hp hc bound ho ha KG site ab
   rcases site with h|h<;>omega
  rcases ZJ with ⟨i0,oo,aa⟩|⟨i1,oo,aa⟩
  .apply pos i0 oo aa
   all_goals clear * - i0 oo aa KG ha hm hk hl hp hc deep; omega
  .apply neg oo aa
   all_goals clear * - i1 oo aa KG ha hm hk hl hp hc deep; omega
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
attribute [local irreducible] LY
private theorem nz (p:K[X]) (pn:p≠0):KT p≠0:=
 fun z=>pn ((IsFractionRing.injective K[X] E) (by simpa [KT] using z))
private theorem Mn:KT LY≠0:=nz _ (fun z=>by
 have h:=udu
 rw[z,natDegree_zero] at h
 omega)
private theorem L7 (o g h y m k P Q C XC R:ℤ)
 (hh:2<=h) (ha:1+h=2*o+y) (hy:y<=1)
 (m0:0<=m) (mc:m+4<=2*(o+2*g))
 (hk:2*((m+1)/2)<=k) (hl:XC<=max 0 (2*m-(o+2*g)))
 (hp:o/2<=P) (hcp:o/2+(P-o/2)/2<=C) (hcq:o/2+(Q-o/2)/2<=C)
 (Qw:o+2*g<m ->o+2*g-m-1=2*R/\
  g-R-(max 0 (o+2*g-(m+1)/2-h)+1)/2<=P/\
  o+g-1-R-(max 0 (o+2*g-(m+1)/2-1)+1)/2<=Q)
 (pos:o=1 ->k=0 ->XC=0 ->False):
 4*XC+2*o+1<=4*k+P+6*C:=by
 have op:1<=o:=by omega
 by_cases deep:o+2*g<m
 .obtain ⟨hr,bp,bq⟩:=Qw deep
  let Age:=o+2*g-(m+1)/2
  have x:2<=Age:=by unfold Age;omega
  have v:(max 0 (Age-h)+1)/2<=Age-2:=OC x hh
  have u:(max 0 (Age-1)+1)/2<=Age-1:=OB x
  have p1:2*m-2*(o+2*g)+5-o<=2*P:=by unfold Age at v;clear * - v bp hr;omega
  have q1:2*m-2*(o+2*g)+1+o<=2*Q:=by unfold Age at u;clear * - u bq hr;omega
  have c1:2*Q+o-3<=4*C:=OB hcq
  clear * - m0 p1 q1 c1 op deep hk hl hr hcq
  by_cases oa:o>=3
  .omega
  have oo:o=1\/o=2:=by omega
  rcases oo with rfl|rfl<;>omega
 have hm:XC<=k:=by omega
 have co:o/2<=C:=by omega
 by_cases oe:o=1
 .have st:XC<k:=by
   by_contra! h
   apply pos oe <;> clear * - h oe hk hl deep m0 <;> omega
  omega
 omega
theorem SDw {D:Mt} {s:Ra D}
  {p q:K[X]} {R T:E} (A:Ym s p q R T)
  (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0) (r:K[X])
  (p2:p ^ 2=(D.gj 2*D.gj 0).derivative)
  (q2:q ^ 2=(D.gj 2*D.gj 1).derivative) (r2:r ^ 2=(D.gj 1*D.gj 0).derivative)
  (Rn:R≠0) (Tn:T≠0) (norm:(D.f1.map KT).eval (iV s)/KT (D.gj 2)=
   (KT LY)^3*R^4+(KT LY)^4*T^4)
  (Cn:A.Bjj≠0) (Kw:∀ i,D.k i<=3)
  (ADn:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) (x:L):
  -4*ord x (ext (ud5 s q r))+ord x (ext A.Ow.next)+
   ord x (ext (KT (D.gj 2)))%2<=
   4*ord x (ext (udG p q r))+2*ord x (ext A.P)+
    4*ord x (ext A.Bjj)+17*oM D x -
    16*udQ D x+ord x (ext (KT (D.gj 2)))/\
  -19*ord x (ext (ud5 s q r))+11*ord x (ext A.Ow.next)+
   7*(ord x (ext (KT (D.gj 2)))%2)<=
   19*ord x (ext (udG p q r))+5*ord x (ext A.P)+
    28*ord x (ext A.Bjj)+87*oM D x -8*uem D x -
    76*udQ D x+7*ord x (ext (KT (D.gj 2)))/\
  -4*ord x (ext (ud5 s q r))+2*ord x (ext A.Ow.next)+(
   ord x (ext (KT (D.gj 2)))%2)<=
   4*ord x (ext (udG p q r))+ord x (ext A.P)+
    6*ord x (ext A.Bjj)+18*oM D x-uem D x -
    17*udQ D x+ord x (ext (KT (D.gj 2))):=by
 let a:=ext (KT (D.gj 2))
 let b:=ext (KT (D.gj 1))
 let M:=ext (KT LY)
 let v:=ext (iV s)
 let lN:=ext (KT p)
 let AL8:=ext (KT q)
 let APc:=ext (KT r)
 let P:=ext A.P
 let Q:=ext A.Q
 let XP:=ext A.Bjj
 let f₁:=ext A.Ow.next
 let g:=ext (KT A.G)
 let γ:=ext (KT (C A.gamma))
 let k:=ext (udG p q r)
 let u:=ext (ud5 s q r)
 let AE9:=ext R
 let Ws:=ext (KT A.Y)
 let A3g:=oM D x
 let AF5:=udQ D x
 have aN:a≠0:=(_root_.map_ne_zero ext).mpr (nz _ D.ucc)
 have bN:b≠0:=(_root_.map_ne_zero ext).mpr (nz _ bn)
 have mN:M≠0:=(_root_.map_ne_zero ext).mpr Mn
 have qN:AL8≠0:=(_root_.map_ne_zero ext).mpr (nz _ qn)
 have kN:k≠0:=(_root_.map_ne_zero ext).mpr (ukF s p q r p2 q2 r2)
 have uN:u≠0:=(_root_.map_ne_zero ext).mpr (ukT s p0 q r q2 r2)
 have fN:f₁≠0:=(_root_.map_ne_zero ext).mpr A.Ow.next_ne
 have γN:γ≠0:=(_root_.map_ne_zero ext).mpr (nz _ (C_ne_zero.mpr A.AoP))
 have γ0:ord x γ=0:=uiZ x _
 have qeq:AL8=f₁*g ^ 2:=by
  have h:KT q=A.Ow.next*(KT A.G) ^ 2:=A.Ow.tX
  simpa only [AL8,f₁,g,map_mul,map_pow] using congrArg ext h
 have gN:g≠0:=fun z=>qN (by rw[qeq,z,zero_pow (by decide:(2:ℕ)≠0),mul_zero])
 have θ:=congrArg (ord x) qeq
 rw[Tp x fN (pow_ne_zero _ gN),Vj x gN] at θ
 change ord x AL8=ord x f₁+2*ord x g at θ
 have K5:A.Y.Separable:=uic A.Ow.coprime
 have YN:Ws≠0:=(_root_.map_ne_zero ext).mpr (nz _ K5.ne_zero)
 have Yhi:ord x Ws<=1:=by
  dsimp only[Ws]
  rw[ucj]
  exact_mod_cast rootMultiplicity_le_one_of_separable (K5.map (f:=jK)) x
 have ab:a*b=M*(f₁ ^ 2*Ws):=by
  have aa:KT (D.gj 2)*KT (D.gj 1)=KT LY*udN D:=by
   unfold udN
   rw[mul_comm (KT LY),div_mul_cancel₀ _ Mn,map_mul]
  rw[A.Ow.factor] at aa
  have h:KT (D.gj 2)*KT (D.gj 1)=KT LY*(A.Ow.next ^ 2*KT A.Y):=aa
  simpa only [a,b,M,f₁,Ws,map_mul,map_pow] using congrArg ext h
 have DFb:=congrArg (ord x) ab
 rw[Tp x aN bN,Tp x mN (mul_ne_zero (pow_ne_zero _ fN) YN),
  Tp x (pow_ne_zero _ fN) YN,Vj x fN] at DFb
 change ord x a+ord x b=ord x M+(2*ord x f₁+ord x Ws) at DFb
 have det:M ^ 2*k=lN ^ 2+AL8*APc:=by
  have h:(KT LY) ^ 2*udG p q r=(KT p) ^ 2+KT q*KT r:=by
   unfold udG
   rw[mul_comm ((KT LY) ^ 2),div_mul_cancel₀ _ (pow_ne_zero _ Mn)]
  simpa only [M,k,lN,AL8,APc,map_mul,map_pow,map_add] using congrArg ext h
 have quo:M ^ 2*u=APc+AL8*v ^ 2:=by
  have h:(KT LY) ^ 2*ud5 s q r=KT r+KT q*(iV s) ^ 2:=by
   unfold ud5
   rw[mul_comm ((KT LY) ^ 2),div_mul_cancel₀ _ (pow_ne_zero _ Mn)]
  simpa only [M,u,APc,AL8,v,map_mul,map_pow,map_add] using congrArg ext h
 have poll (p:K[X]):0<=ord x (ext (KT p)):=by rw[ucj];positivity
 have a0:0<=ord x a:=poll _
 have b0:0<=ord x b:=poll _
 have g0:0<=ord x g:=poll _
 have K4:0<=ord x Ws:=poll _
 have pc:0<=ord x P:=A.G1w bn x (A.GRL Cn)
 have fo: -A3g<=ord x f₁:=(A.u15 bn x).1
 obtain ⟨pn,Qn,yp,yq,cp,cq⟩:=A.Mw0 Cn x
 have D12:ord x f₁ % 2≠0 ->min (ord x P) (ord x Q)<=ord x f₁/2+2*ord x g:=
  SSn A qn Cn x
 let shiftedV (y:K):=ext (iV s+KT (C y))
 let shiftedP (y:K):=ext (KT (p+q*C y))
 let shiftedR (y:K):=ext (KT (r+q*(C y) ^ 2))
 change -4*ord x u+ord x f₁+ord x a%2<=
    4*ord x k+2*ord x P+4*ord x XP+17*A3g-16*AF5+ord x a/\
    -19*ord x u+11*ord x f₁+7*(ord x a%2)<=19*ord x k+5*ord x P+28*ord x XP+87*A3g-8*uem D x-76*AF5+7*ord x a/\
    -4*ord x u+2*ord x f₁+(ord x a%2)<=4*ord x k+ord x P+6*ord x XP+18*A3g-uem D x-17*AF5+ord x a
 have row (e m:ℤ) (y:K) (me:ord x M=e) (sh:A3g<=e) (site:A3g=0\/A3g=1)
   (bH: -A3g<=ord x b-e)
   (m0:0<=m) (mC:m<=2*ord x AL8) (kC:2*((m+1)/2)-2*A3g+4*AF5<=ord x k)
   (uC: -ord x u<=max 0 (2*m-ord x AL8)+2*A3g)
   (deep:ord x AL8<m ->shiftedV y≠0/\ord x (shiftedV y)=e-A3g-m/\
    (shiftedP y=0\/(m+1)/2+(e-A3g)<=ord x (shiftedP y)))
   (AB3:AF5≠0 ->AF5=1/\A3g=0/\ord x a=1/\2<=ord x b-e/\m+4<=2*ord x AL8)
   (ad:Ou (a*shiftedV y)=0\/0<=ord x (Ou (a*shiftedV y)))
   (bd:Ou (b*shiftedV y)=0\/2*(e-A3g)<=ord x (Ou (b*shiftedV y))):
   -4*ord x u+ord x f₁+ord x a%2<=
    4*ord x k+2*ord x P+4*ord x XP+17*A3g-16*AF5+ord x a/\
    -19*ord x u+11*ord x f₁+7*(ord x a%2)<=19*ord x k+5*ord x P+28*ord x XP+87*A3g-8*uem D x-76*AF5+7*ord x a/\
    -4*ord x u+2*ord x f₁+(ord x a%2)<=4*ord x k+ord x P+6*ord x XP+18*A3g-uem D x-17*AF5+ord x a:=by
  let h:=ord x b-e
  have ha:ord x a+h=2*ord x f₁+ord x Ws:=by
   unfold h;rw[me] at DFb;linarith only[DFb]
  have Adh (hh:ord x f₁+2*ord x g<m):
    ord x f₁+2*ord x g-m-A3g-ord x a=2*ord x AE9/\
    ord x g-A3g-ord x AE9-(max 0 (ord x f₁+2*ord x g-(m+1)/2-h-A3g)+1)/2<=ord x P/\
    ord x f₁+ord x g-ord x a-ord x AE9 -
     (max 0 (ord x f₁+2*ord x g-(m+1)/2-ord x a)+1)/2<=ord x Q:=by
   obtain ⟨vn,vo,py⟩:=deep (by rw[θ];exact hh)
   obtain ⟨L₀,APc,AmG⟩:=A.shifted_odd_plane_equations qn y
   have At7:AL8*shiftedV y+shiftedP y=M*a*(γ*AE9) ^ 2:=by
    simpa only [AL8,shiftedV,shiftedP,M,a,γ,AE9,map_mul,map_add,map_pow] using congrArg ext L₀
   have A1p:ABB (b*shiftedV y)=ABB (b*shiftedP y/AL8)+γ*M*AE9/g*P:=by
    have H:=congrArg ext APc
    simp only[map_add,map_mul,map_div₀,<-uts] at H
    rw[mul_div_assoc b (shiftedP y) AL8]
    simpa only [b,shiftedV,shiftedP,AL8,γ,M,AE9,g,P,map_add,map_mul,map_div₀] using H
   have BXT:ABB (a*shiftedV y)=ABB (a*shiftedP y/AL8)+γ*a*AE9/(f₁*g)*Q:=by
    have H:=congrArg ext AmG
    simp only[map_add,map_mul,map_div₀,<-uts] at H
    rw[mul_div_assoc a (shiftedP y) AL8]
    simpa only [a,shiftedV,shiftedP,AL8,γ,AE9,f₁,g,Q,map_add,map_mul,map_div₀] using H
   have KX:=RiH (a:=a) (b:=b) (p:=shiftedP y) (q:=AL8)
    (v:=shiftedV y) (M:=M) (g:=g) (R:=AE9) (gamma:=γ) (f:=f₁) (P:=P) (Q:=Q)
    x aN bN qN vn mN gN γN fN pn Qn
    γ0 At7 A1p BXT e A3g m me sh m0 vo (by rw[θ];exact hh) py bd ad
   rw[θ] at KX
   exact ⟨KX.1.symm,KX.2.1,KX.2.2⟩
  have hC:2*((m+1)/2)-2*A3g<=ord x k-4*AF5:=by linarith only[kC]
  rw[θ] at mC uC
  have K2:=SDz A p0 bn qn r p2 q2 r2 Rn Tn norm Kw x
  have K9:=SDs A3g (ord x f₁) (ord x g) (ord x a) h (ord x Ws) m
   (ord x k-4*AF5) (ord x P) (ord x Q) (ord x XP) (-ord x u) (ord x AE9)
   site ⟨fo,g0,a0,bH,ha,K4,Yhi⟩ ⟨m0,mC,hC,uC⟩ ⟨pc,yp,yq,cp,cq⟩ D12 Adh K2.1 K2.2
  have limit:=A.SDu x fN gN mN YN pn Qn
  have Kj:=L6 A3g (ord x f₁) (ord x g) (ord x a) h (ord x Ws) m
   (ord x k-4*AF5) (ord x P) (ord x Q) (ord x XP) (-ord x u) (ord x AE9)
   site ⟨fo,g0,a0,bH,ha,K4,Yhi⟩ ⟨m0,mC,hC,uC⟩ ⟨pc,yp,yq,cp,cq⟩ limit Adh K2.1 K2.2
   (uem D x) (u0v D x) (MxV A p0 bn qn r p2 q2 r2 Rn Tn norm Kw x)
  have L5:=SDt A3g (ord x f₁) (ord x g) (ord x a) h (ord x Ws) m
   (ord x k-4*AF5) (ord x P) (ord x Q) (ord x XP) (-ord x u) (ord x AE9)
   site ⟨fo,g0,a0,bH,ha,K4,Yhi⟩ ⟨m0,mC,hC,uC⟩ ⟨pc,yp,yq,cp,cq⟩ limit Adh K2.1 K2.2
   (uem D x) (u0v D x) (MxV A p0 bn qn r p2 q2 r2 Rn Tn norm Kw x)
  refine ⟨by linarith only[K9],by linarith only[Kj],?_⟩
  by_cases cz:AF5=0
  .linarith only[L5,cz]
  obtain ⟨cv,iz,az,hb,mc⟩:=AB3 cz
  have hh:2<=h:=hb
  rw[θ] at mc
  rw[az] at ha
  rw[iz,az] at Adh
  rw[iz] at hC uC
  simp only[sub_zero,zero_add,mul_zero,add_zero] at hC uC Adh
  have K8:=L7 _ _ _ _ _ _ _ _ _ _ _ hh ha Yhi m0 mc hC uC yp cp cq Adh
   (K2.2 iz · az.le)
  have on:=u0v D x
  change 0<=uem D x/\uem D x<=A3g at on
  have ap:ord x a%2=1:=by rw[az];decide
  linarith only[K8,cv,iz,az,on.2,ap]
 have off (e:ℤ) (me:ord x M=e) (low:A3g=e) (site:e=0\/e=1) (AFp:AF5=0):
   -4*ord x u+ord x f₁+ord x a%2<=
    4*ord x k+2*ord x P+4*ord x XP+17*A3g-16*AF5+ord x a/\
    -19*ord x u+11*ord x f₁+7*(ord x a%2)<=19*ord x k+5*ord x P+28*ord x XP+87*A3g-8*uem D x-76*AF5+7*ord x a/\
    -4*ord x u+2*ord x f₁+(ord x a%2)<=4*ord x k+ord x P+6*ord x XP+18*A3g-uem D x-17*AF5+ord x a:=by
  have Pv:0<=ord x (lN ^ 2*v):=umt s 2 0 p p2 x
  have Qv:0<=ord x (AL8 ^ 2*v):=umt s 2 1 q q2 x
  have Bv:0<=ord x (APc ^ 2*v):=umt s 1 0 r r2 x
  obtain ⟨m,m0,mC,kC,uC,deep⟩:=RiN (p:=lN) (q:=AL8) (r:=APc) (V:=v)
   (M:=M) (k:=k) (U:=u) x qN mN kN uN det quo e me (poll _) (poll _) (poll _) Pv Qv Bv
  have ad:=u1m s 2 x
  have bd:=u1m s 1 x
  have L8:2*((m+1)/2)-2*A3g+4*AF5<=ord x k:=by rw[low,AFp];simpa using kC
  have L9: -ord x u<=max 0 (2*m-ord x AL8)+2*A3g:=by rw[low];exact uC
  have K7:ord x AL8<m ->shiftedV 0≠0/\ord x (shiftedV 0)=e-A3g-m/\
    (shiftedP 0=0\/(m+1)/2+(e-A3g)<=ord x (shiftedP 0)):=by
   rw[low,sub_self]
   simpa only [shiftedV,shiftedP,C_0,map_zero,mul_zero,add_zero,zero_sub] using deep
  have ad':Ou (a*shiftedV 0)=0\/0<=ord x (Ou (a*shiftedV 0)):=by
   right;simpa only [shiftedV,C_0,map_zero,add_zero] using ad
  have bd':Ou (b*shiftedV 0)=0\/2*(e-A3g)<=ord x (Ou (b*shiftedV 0)):=by
   right;rw[low,sub_self,mul_zero];simpa only [shiftedV,C_0,map_zero,add_zero] using bd
  exact row e m 0 me (by rw[low]) (by rw[low];exact site) (by rw[low];linarith only[b0])
   m0 mC L8 L9 K7 (fun ne=>False.elim (ne AFp)) ad' bd'
 by_cases loc:∃ j:I,x=jK (BinaryIRSProfile.domain j)
 .obtain ⟨j,ix⟩:=loc
  have me:ord x M=1:=ulo x ⟨j,ix⟩
  have cr:=upg D j x ix
  by_cases hi:2<=D.k j
  .have low:A3g=0:=by
    unfold A3g oM
    apply if_neg
    intro hx
    obtain ⟨i,mi,h⟩:=Finset.mem_map.mp hx
    change jK (BinaryIRSProfile.domain i)=x at h
    have ij:=BinaryIRSProfile.domain.injective ((jK).injective (h.trans ix))
    have KG:=(Finset.mem_filter.mp mi).2
    rw[ij] at KG;omega
   let y:=D.y j
   let yy:=ext (KT (C y))
   have vY:shiftedV y=v+yy:=by simp only[shiftedV,v,yy,map_add]
   have pY:shiftedP y=lN+AL8*yy:=by simp only[shiftedP,lN,AL8,yy,map_add,map_mul]
   have rY:shiftedR y=APc+AL8*yy ^ 2:=by simp only[shiftedR,APc,AL8,yy,map_add,map_mul,map_pow]
   obtain ⟨_,Af5,BgM⟩:=uuy AL8 lN APc v yy
   have dY:M ^ 2*k=(shiftedP y) ^ 2+AL8*shiftedR y:=by rw[pY,rY,Af5];exact det
   have uY:M ^ 2*u=shiftedR y+AL8*(shiftedV y) ^ 2:=by rw[vY,rY,BgM];exact quo
   have AFp:AF5=(if D.k j=3 then 1 else 0):=cr
   have c0:0<=AF5:=by rw[AFp];split<;>omega
   have co:=G1U s j hi (Kw j) (ADn j) bn p q r qn p2 q2 r2 x ix
   have co':(shiftedP y=0\/1+2*AF5<=ord x (shiftedP y))/\2*AF5<=ord x AL8/\
     (shiftedR y=0\/2+2*AF5<=ord x (shiftedR y))/\
     (shiftedV y≠0 ->ord x (shiftedV y)<=0 ->
      (shiftedP y=0\/3+4*AF5<=2*ord x (shiftedP y)+ord x (shiftedV y))/\
      1+4*AF5<=2*ord x AL8+ord x (shiftedV y)/\
       (shiftedR y=0\/5+4*AF5<=2*ord x (shiftedR y)+ord x (shiftedV y))):=by
    rw[AFp];exact co
   obtain ⟨pC,qC,rC,mix⟩:=co'
   obtain ⟨m,m0,mt,kC,uC,_,ps,vs⟩:=G1Y (p:=shiftedP y) (q:=AL8)
    (r:=shiftedR y) (V:=shiftedV y) (M:=M) (k:=k) (U:=u)
    x qN mN kN uN dY uY me AF5 c0 pC qC rC mix
   have mC:m<=2*ord x AL8:=by linarith only[mt,c0]
   have deep (hh:ord x AL8<m):shiftedV y≠0/\ord x (shiftedV y)=1-m/\
     (shiftedP y=0\/(m+1)/2+1<=ord x (shiftedP y)):=by
    obtain ⟨vn,vo⟩:=vs (by linarith only[hh,qC,c0])
    exact ⟨vn,vo,ps⟩
   have AB3 (ne:AF5≠0):AF5=1/\A3g=0/\ord x a=1/\2<=ord x b-1/\m+4<=2*ord x AL8:=by
    have jk:D.k j=3:=by by_contra hn;exact ne (AFp.trans (if_neg hn))
    have cv:AF5=1:=AFp.trans (if_pos jk)
    refine ⟨cv,low,?_,?_,by linarith only[mt,cv]⟩
    .dsimp only[a]
     rw[ix,ucj,<-eq_rootMultiplicity_map (jK).injective,
        (ujA.u2c j jk (ADn j)).2.2.2]
     norm_num
    .dsimp only[b]
     rw[ix,ucj,<-eq_rootMultiplicity_map (jK).injective]
     have v:=(le_rootMultiplicity_iff bn).mpr (ujA.ul2 (D:=D) j)
     rw[jk] at v
     omega
   have b1:1<=ord x b:=by
    dsimp only[b]
    rw[ix,ucj,<-eq_rootMultiplicity_map (jK).injective]
    have d:=(rootMultiplicity_pos bn).mpr (upT j hi)
    omega
   obtain ⟨ad,bd⟩:=u4x s j (Kw j)
   have ad':Ou (a*shiftedV y)=0\/0<=ord x (Ou (a*shiftedV y)):=by
    dsimp only[a,shiftedV]
    rw[<-map_mul,uh8,ix]
    exact uqD _ _ 0 (ad.imp_right ((by positivity:(0:ℤ)<=↑(2*D.k j-4:ℕ)).trans ·))
   have bd':Ou (b*shiftedV y)=0\/2*(1-A3g)<=ord x (Ou (b*shiftedV y)):=by
    dsimp only[b,shiftedV]
    rw[low,<-map_mul,uh8,ix]
    have d:(2:ℤ)<=↑(2*D.k j-2:ℕ):=by omega
    exact uqD _ _ 2 (bd.imp_right (d.trans ·))
   exact row 1 m y me (by rw[low];omega) (Or.inl low) (by rw[low];linarith only[b1]) m0 mC
    (by simpa only [low,mul_zero,sub_zero] using kC)
    (by simpa only [low,mul_zero,add_zero] using uC)
    (by simpa only [low,sub_zero] using deep) AB3 ad' bd'
  .have low:A3g=1:=by
    unfold A3g oM
    apply if_pos
    exact Finset.mem_map.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩,ix.symm⟩
   have AFp:AF5=0:=by rw[show AF5=udQ D x from rfl,cr,if_neg (by omega)]
   exact off 1 me low (Or.inr rfl) AFp
 .have me:ord x M=0:=usX x loc
  have low:A3g=0:=by
   unfold A3g oM
   apply if_neg
   intro h
   obtain ⟨i,_,e⟩:=Finset.mem_map.mp h
   exact loc ⟨i,e.symm⟩
  exact off 0 me low (Or.inl rfl) (u6F D x loc)
