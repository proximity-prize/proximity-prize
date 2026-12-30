import ProximityPrize.SubmissionBinaryLower.PriceFacts50
import ProximityPrize.SubmissionBinaryLower.TDich60
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.FifthJet.Trial
open Polynomial ubQ ufC
set_option maxHeartbeats 2500000
set_option maxRecDepth 4500
noncomputable section
variable {F:Type*} [Field F] [CharP F 2]
private lemma uDjX (d:Hasse F)(s:Coeff F)(J e P Q u z:F)(b:e*u=J)(f:P*z=Q)(m:g s u=u*z) :
  let A:=e*d.d1 J+J*d.d1 e;let B:=e*d.d2 J+J*d.d2 e;let W:=P*d.d1 Q+Q*d.d1 P;let T:=P*d.d2 Q+Q*d.d2 P
  A^3*g2 s u*P^3 =
   e^3*(A*(T*J*P+W*(d.d1 J*P+J*d.d1 P))+B*W*J*P):=by
 intro A B W T;have c:=(uATT s u d J e b).2.1;rw[m,d.m1,d.m2] at c;have j:e^3*d.d2 u=e*B+d.d1 e*A:=(uzI d J e u b).2.1;have h:e^2*d.d1 u=A:=(uzI d J e u b).1
 have k:A^3*g2 s u=e^3*(J*A*d.d2 z+(A*d.d1 J+J*B)*d.d1 z):=by
  change A^3*g2 s u=A*e^4*_+e^3*(e*B+d.d1 e*A)*_ at c;rw[c,<- b];have a:A=e*d.d1 (e*u)+e*u*d.d1 e:=by unfold A;rw[<-b]
  linear_combination e*A*z*j+(e*(e*B+d.d1 e*A)*z+e^2*A*d.d1 z)*h +
   e^2*A*d.d1 z*a+CharTwo.two_eq_zero (R:=F)*(e*A*(e*B+d.d1 e*A)*z+e^3*A*u*d.d1 e*d.d1 z)
 have i:P^2*d.d1 z=W:=(uzI d Q P z f).1;have l:P^3*d.d2 z=P*T+d.d1 P*W:=(uzI d Q P z f).2.1;rw[k];linear_combination e^3*J*A*l+e^3*(A*d.d1 J+J*B)*P*i
omit [CharP F 2] in
private lemma uBB7 {p:Place F} {u v w:F} {m:ℤ}(a:u≠0)(us:p.ord u=1)(h:p.lb (v^8+u^4*w^8) m)(e : -4 < m):p.lb (v^8+u^4*w^8) 0:=by
 obtain ⟨v0,w0⟩:=(p.u1s u a (Or.inl us) v w m).2 h;have c:=improve p (b:=0) v0 (by omega)
 have d:=improve p (b:=0) w0 (by omega)
 exact c.add (((p.power_lb a 4).mul d).weaken (by omega))
private lemma five60 (p:Place F)(s:Coeff F)(u:F) {f:F}(a:u≠0)(us:p.ord u=1)(k:f≠0)(fp:f+1≠0)(o:g s u=u/f)(b:p.ord f=5)(z:alt s u=0)(t:raw s u=0)(m:g2 s u≠0):0<=p.ord (g2 s u):=by
 have q:g s u≠0:=o.symm ▸ div_ne_zero a k;have go:p.ord (g s u) = -4:=by rw[o,p.div a k,us,b];norm_num
 have r:p.lb u 1:=Or.inr us.ge;have tw:t2 s u 1≠0:=div_ne_zero (mul_ne_zero (pow_ne_zero 3 one_ne_zero) m) q;have h:=((uBGI p s u a us q one_ne_zero (one_zero p) k fp o z tw).2.2 rfl).2.1 b;rw[t2,one_pow,one_mul,p.div m q,go] at h;have y:p.lb (g2 s u) (-3):=Or.inr (by omega)
 obtain ⟨a₀,b₀,c₀,d₀,_⟩:=p.uqY s u a (Or.inl us) (-4) (Or.inr go.ge)
 have l:p.lb (lowPart s u+u) 0:=by
  have av:=improve p (b:=0) a₀ (by omega)
  have bv:=improve p (b:=0) b₀ (by omega)
  have cv:=improve p (b:=0) c₀ (by omega)
  have dv:=improve p (b:=0) d₀ (by omega)
  exact (((av.add ((r.mul bv).weaken (by omega))).add
   (((p.power_lb a 2).mul cv).weaken (by omega))).add
    (((p.power_lb a 3).mul dv).weaken (by omega))).add (r.weaken (by omega))
 have ld:p.lb (c3 s u) (-3):=by
  by_cases n:c3 s u=0
  .exact Or.inl n
  have x:=y.mul l
  have e:g2 s u*(lowPart s u+u)=u^4*(c3 s u)^2:=by
   unfold raw at t;exact (eq_neg_of_add_eq_zero_right t).trans (CharTwo.neg_eq _)
  rw[e] at x;have v:=x.resolve_left (mul_ne_zero (pow_ne_zero 4 a) (pow_ne_zero 2 n));rw[p.mul (pow_ne_zero 4 a) (pow_ne_zero 2 n),p.pow a,p.pow n,us] at v
  right;omega
 have ud:=r.mul (uBB7 (v:=s.d) (w:=s.j) a us ld (by omega))
 have lc:=y.add (ud.weaken (by omega))
 have e:g2 s u+u*c3 s u=c2 s u:=by
  unfold g2;linear_combination CharTwo.two_eq_zero (R:=F)*(u*c3 s u)
 change p.lb (g2 s u+u*c3 s u) (-3) at lc;rw[e] at lc
 exact ((uBB7 (v:=s.c) (w:=s.i) a us lc (by omega)).add
  (ud.weaken (by omega))).resolve_left m
local notation "E" => FractionRing F[X]
local notation "φ" => algebraMap F[X] E
def Flat60 (J e:F[X])(f:E):Prop :=
 ∃ s:Coeff E,g s (φ J/φ e)=(φ J/φ e)/f /\
  raw s (φ J/φ e)=0/\alt s (φ J/φ e)=0
lemma earn60 [PerfectRing F 2] {J e:F[X]}(q:J≠0)(t:e≠0)
  {f:E}(m:f≠0)(y:f+1≠0)(hf:Flat60 J e f)(nr:hasseR J e (ratModel f).num (ratModel f).denom≠0)(x:F)(r:(J.rootMultiplicity x:ℤ)=1)(ex:(e.rootMultiplicity x:ℤ)=0)(b:ord x f=5):4<=ord x (hasseR J e (ratModel f).num (ratModel f).denom)-|ord x f|:=by
 obtain ⟨d,N⟩:=us7 F;obtain ⟨s,hg,raw0,alt0⟩:=hf;let P:=(ratModel f).num;let Q:=(ratModel f).denom;let u:=φ J/φ e;let p:=finite x
 have v:f=φ P/φ Q:=by
  apply ratModel.injective;rw[map_div₀,AlgEquiv.commutes,AlgEquiv.commutes];exact (ratModel f).num_div_denom.symm
 obtain ⟨np,nq,_,ho,_⟩:=utr f m
 have g (w:F[X]) (n:w≠0):φ w≠0 :=
  (_root_.map_ne_zero_iff (algebraMap F[X] E) (IsFractionRing.injective F[X] E)).mpr n
 have ne:=g _ t;have nj:=g _ q;have c:=g P np;have un:=div_ne_zero nj ne
 have a:=uDjX d s (φ J) (φ e) (φ P) (φ Q) u (φ Q/φ P) (mul_div_cancel₀ _ ne)
   (mul_div_cancel₀ _ c) (by rw[hg,v,div_eq_mul_inv _ (_/_),inv_div])
 dsimp only at a;let A:=(J*e).derivative
 have k:(φ A)^3*g2 s u*(φ P)^3=(φ e)^3*φ (hasseRNum J e P Q):=by
  rw[N.Wronskian J e,N.Wronskian Q P] at a;simp only[N.map1,N.map2,hasseDeriv_one] at a;unfold A hasseRNum hasseD hasseW hasseT;rw[mul_comm P Q];simp only[hasseDeriv_one,derivative_mul,map_add,map_mul] at a ⊢
  convert a using 1<;>ring
 have i:=g _ ((uw1 J e P Q q np).mp nr);have j:=mul_ne_zero (pow_ne_zero 3 ne) i;rw[<- k] at j;have w:=(mul_ne_zero_iff.mp (mul_ne_zero_iff.mp j).1);have us:p.ord u=1:=by rw[show u=φ J/φ e from rfl,p.div nj ne];change ord x (φ J) -ord x (φ e)=1;rw[ord_algebraMap,ord_algebraMap,r,ex,sub_zero]
 have aa:=five60 p s u un us m y hg b alt0 raw0 w.2;have l:=congrArg p.ord k;have an:φ A≠0:=fun h=>w.1 (by rw[h,zero_pow (by decide:3≠0)])
 rw[p.mul (mul_ne_zero w.1 w.2) (pow_ne_zero 3 c),p.mul w.1 w.2,p.pow an,p.pow c,
  p.mul (pow_ne_zero 3 ne) i,p.pow ne] at l
 have ep (z:F[X]):p.ord (φ z)=(z.rootMultiplicity x:ℤ):=ord_algebraMap x z;rw[ep,ep,ep,ex] at l;rw[b,abs_of_pos (by decide:(0:ℤ)<5)]
 change 4<=p.ord (φ (hasseRNum J e P Q)/(φ J*φ P))-5;rw[p.div i (mul_ne_zero nj c),p.mul nj c,ep J,ep P,r];have o:=ho x;rw[b] at o;change 5=(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ) at o;omega
end
end ProximityPrize.SubmissionBinaryLower.FifthJet.Trial
namespace ProximityPrize.SubmissionBinaryLower.ube
section
set_option maxHeartbeats 4300000
set_option maxRecDepth 5300
variable {K r w e v i a H G c L U V:ℤ}
def pay60 (K r w G e c L U v i:ℤ) :=
 236*K+304*r-152*e-152*w-176*G+35*L+640*i-640*v+60*c+12*U
def part60 (G H c:ℤ):=G=H\/(2*H<=G/\2*G<=3*c/\2*H<=c/\G<=c+H)
lemma Point6435.zt60 (q:Point6435 K r w e v i a H 0 c L U)(h:4*v-3*i<=2*K-w)(g:w<=r+i)(f:w<0-> -w<=K)(d:v=1->2<=r/\w<=0/\(w<0->1-w<=K))(b:4*(K-r+w) <= -H\/H<=4*(K-r+w)\/0<=L/\0<=U) :
  0<=pay60 K r w 0 e c L U v i:=by
 unfold pay60;obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩:=q;omega
lemma Point6435.ft60 (q:Point6435 K r w e v i a H G c L U)(d:16∣H)(l:4*v-3*i<=2*K-w)(b:part60 G H c)(k:w<=r)(g:2*G-i<=r\/2*G+a<=w+r) :
  0<=pay60 K r w G e c L U v i:=by
 have j:=q.hH;have f:H<=G:=by unfold part60 at b;omega
 have h:G<=r:=by have:=q.hv;have:=q.ha;omega
 unfold pay60;linarith only[l,k,j,f,h,q.hL,q.hX,q.he.2,q.hi,q.hv.2,q.hc]
lemma Point6435.nt60 (q:Point6435 K r w e v i a H G c L U)(d:16∣H)(p:4*v-3*i<=2*K-w)(j:part60 G H c)(b:K=r-w)(l:4*(a+2*G-w-r)<=V\/4*G-2*(r+i)<=V)(g:V-H<=L)(h:V-2*H<=U)(s:V=H\/V=3*H\/5*H<=V\/V<=L)(k:V<=3*H\/(4*H<=V/\3*H<=U)) :
  0<=pay60 K r w G e c L U v i:=by
 have f:=q.hH;have hi:=q.hi;have he:=q.he.2;have hv:=q.hv;have hr:=q.hr;have ha:=q.ha;have hc:=q.hc;have upper:3*w<=2*r+3*i-4*v:=by linarith only[b,p]
 have m:H<=G:=by unfold part60 at j;omega
 unfold pay60;rcases l with first|second
 .linarith only[first,g,h,q.hL,q.hX,b,upper,m,hi,f,he,hv,hr,ha,hc]
 rcases j with eq|big
 .by_cases zz:V<=3*H
  .linarith only[second,g,h,b,upper,eq,hi,f,he,hv,hr,hc,zz]
  obtain ⟨xl1,xl⟩:=k.resolve_left zz;have n:4*H<=L:=by omega
  have re:e<=r:=by have:=q.hp;have:=q.he;omega
  have o:v<=r:=by have:=q.hv1;omega
  linarith only[n,xl,b,upper,eq,hi,hr,hc,re,o]
 .linarith only[big.1,big.2.1,second,g,h,b,upper,hi,f,he,hv,hr]
lemma Point6435.mt60 (q:Point6435 K r w e v i a H G c L U)(d:16∣H)(l:4*v-3*i<=2*K-w)(j:part60 G H c)(b:w=2*G+a-r)(p:w<=2*r+i-4*v)(w5:5*w<=4*G+4*r-2*e+5*i+2)(x:G=H -> 4*(K-r+w)<=3*H\/(4*(K-r+w)=4*H/\0<=L /\ -H<=U) \/
   (4*(K-r+w)=5*H/\4*H<=U)\/7*H<=4*(K-r+w)) :
  0<=pay60 K r w G e c L U v i:=by
 let D:=2*K-w+3*i-4*v;have ds:0<=D:=by unfold D;linarith only[l]
 have n:(D-e+a-i)%2=0:=by have:=q.hp;unfold D;clear*-this b;omega
 have f:=q.hH;have hi:=q.hi;have he:=q.he;have hv:=q.hv;have hr:=q.hr;have ha:=q.ha;have hc:=q.hc;have hv1:=q.hv1;have g:=q.hL;have h:=q.hX;have z:v<=a:=by omega
 have k:D=2*K-w+3*i-4*v:=rfl;unfold pay60;rcases j with eq|⟨gg,g2,j,_⟩
 .rcases x eq with sm|⟨four,ll,uu⟩|⟨five,xx⟩|big
  .let W:=10*r-9*H-6*a+6*i-8*v
   have ws:2*D<=W:=by unfold W;linarith only[sm,b,k,eq]
   have cut:760*e<=6*H+844*a+416*i+512*v+169*W+590*D:=by
    have t:W=10*r-9*H-6*a+6*i-8*v:=rfl;clear*-ds n f hi he hv ha z ws t d
    clear_value D W
    by_cases m:a=0
    .by_cases ix:i=1
     .by_cases wz:W=0
      .have h64:64<=H:=by omega
       omega
      omega
     omega
    omega
   unfold W at cut;linarith only[eq,b,k,g,h,hc,cut]
  .linarith only[eq,b,four,ll,uu,f,ha,he.2,hi,hv.1,hc,l]
  .have cut:760*e<=28*H+844*a+416*i+512*v+928*D:=by
    clear*-ds n f hi he hv ha
    clear_value D
    by_cases m:a=0<;>omega
   linarith only[eq,b,k,five,xx,g,hc,cut]
  .by_cases vv:v=0
   .linarith only[eq,b,w5,big,f,hc,hi,ha,he.1,vv,g,h]
   have v1:v=1:=by omega
   linarith only[eq,b,p,big,f,hc,hi,he.2,v1,(hv1 v1).1,g,h]
 .have s:456*e<=338*(3*r-2*G)-102*a+858*i-504*v+15*H:=by
   have yy:a-i+4*v<=3*r-2*G:=by linarith only[b,p]
   have o:(3*r-2*G-e)%2=0:=by have:=q.hp;omega
   generalize 3*r-2*G=y at o yy ⊢
   clear*-f hi he hv ha yy o
   by_cases m:a=0<;>by_cases ix:i=0<;>omega
  linarith only[s,b,l,j,g2,g,h]
end
section
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000
open Polynomial ubl ubY ucB ubQ
open ufC
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
lemma uBTx {f:TerminalSiteKind} {n:TerminalPointNumbers}(a:TerminalPointRows f n)(j:ℕ)(y:4<=j)(b Λ h c bc:ℤ)(ad:0<=bc)(so:4*f.threeCredit-3*f.lowAllowance+bc<=n.resultantDirection):
  let H:ℤ:=((2^j:ℕ):ℤ)
  let r:=2*n.terminalDenominator+n.finalSource
  let w:=n.secondNumerator-n.firstDirection
  let δ:=f.lowAllowance
  let v:=f.threeCredit
  let G:=n.secondNumerator
  let K:=n.determinantRoot
  let e:=n.finalSource
  H∣G->H∣n.secondDenominator ->
  c=G-H*((G/H) % 2) ->
  H*b=4*(n.secondDenominator+K-r+w) ->
  -H<=Λ->(b % 2=0->0<=Λ) ->
  -2<=h->(G=0->4∣b->0<=h)->(4∣b -> -1<=h) ->
  (G/H=1→b≠6) -> (G=H→b=5->4<=h) ->
  (0<G->0<n.leading+2*G-w-r->0<G+n.firstDenominator-n.crossPolynomial ->
   b=0/\∃ ν:ℤ,0<ν /\
    4*min (n.leading+2*G-w-r) (G+n.firstDenominator-n.crossPolynomial)<=H*ν /\
    H*(ν-ν % 2)<=Λ/\ν-2<=h/\(4<=ν->3<=h)) ->
  0<=pay60 K r w G e c Λ (H*h) v δ:=by
 intro H r w δ v G K e hGdiv hzdiv hc hb hL hL0 hh hh0 hh4 no five hnear
 obtain ⟨hH,h16,_,_⟩:=H_properties j y
 obtain ⟨hc0,hGcase,hG2⟩:=unj H G c hH a.second_numerator_nonneg hGdiv hc
 obtain ⟨hr,_,hK,hs,hshift,he1,hi,hv,hv1,src⟩:=uod a
 have he:e=0\/e=1:=a.second_source_simple
 have af:0<=δ:=by clear*-hi;omega
 have hz:0<=n.secondDenominator:=a.second_denominator_nonneg
 have hX: -2*H<=H*h:=by nlinarith only[hH,hh]
 have x:0<=r:=by
  by_cases h:n.secondNumerator=0
  .exact (ul6 a h).2.1
  have l:0<n.secondNumerator:=by have:=a.second_numerator_nonneg;clear*-this h;omega
  by_cases i:n.secondNumerator<=n.crossPolynomial
  .have:=(unb a l i).2.1
   clear*-this l hi;omega
  exact (ukb a l (lt_of_not_ge i)).2.2.1
 have ah:v+δ<=1:=by
  by_cases h:v=1
  .have:=(hv1 h).1;clear*-this h;omega
  clear*-h hv hi;omega
 have q:Point6435 K r w e v δ n.leading H G c Λ (H*h):=
  ⟨hH,hc0,hL,hX,by clear*-he;omega,af,by clear*-hv ah;omega,x,a.leading_nonneg,hK,hs,
   fun h=> ⟨(hv1 h).2.1,(hv1 h).2.2.1,(hv1 h).2.2.2.1⟩,
   fun h=> by
    rcases he with h'|h'
    .rw[h'];exact x
    rw[h'];exact he1 h h',
   by unfold r e;clear*-y;omega⟩
 have g:4*v-3*δ<=2*K-w:=by
  unfold v δ K w
  linarith only[so,a.S_eq,a.det_eq,ad]
 rcases hGcase with h0|hg
 .obtain ⟨_,_,_,hw,hn,hv3⟩:=ul6 a h0
  rw[h0] at q ⊢
  refine q.zt60 g hw hn hv3 ?_
  obtain ⟨z,hz'⟩:=hzdiv
  have d:H*(b-4*z)=4*(K-r+w):=by linarith only[hb,hz']
  rcases lt_trichotomy (b-4*z) 0 with lo|eq|hi
  .left;nlinarith only[hH,lo,d]
  .right;right
   have i:4∣b:=⟨z,by omega⟩
   exact ⟨hL0 (by omega),mul_nonneg (by omega) (hh0 h0 i)⟩
  .right;left;nlinarith only[hH,hi,d]
 have gp:0<G:=by clear*-hH hg;omega
 have zz:n.secondDenominator=0:=by rcases a.coprime_second with h|h<;>clear*-h gp<;>omega
 have t:H<=G:=by clear*-hH hg;omega
 have hm:=upk hH hGdiv hc t
 have o:part60 G H c:=by
  have ch:G-H<=c:=by
   have m0:(G/H)%2<=1:=by omega
   nlinarith only[hc,hH,m0]
  unfold part60
  clear*-hm ch hH
  rcases hm with h|h|h|h<;>omega
 have p:w<=r->(2*G-δ<=r\/2*G+n.leading<=w+r)->0<=pay60 K r w G e c Λ (H*h) v δ:=
  fun hw ca=>q.ft60 h16 g o hw ca
 by_cases s:n.secondNumerator<=n.crossPolynomial
 .obtain ⟨_,h2g,hw⟩:=unb a gp s
  exact p hw (Or.inl h2g)
 obtain ⟨_,hθ,_,hLs,hv3⟩:=ukb a gp (lt_of_not_ge s)
 by_cases k:0<n.leading+2*G-w-r
 .obtain ⟨hb0,ν,hν,hMin,hΛ,hx,hx4⟩:=hnear gp k hLs
  have ag:K=r-w:=by rw[hb0,zz] at hb;linarith only[hb]
  have ac:4*(n.leading+2*G-w-r)<=H*ν\/4*G-2*(r+δ)<=H*ν:=by
   have:=a.first_denominator_nonneg
   have:=a.uiX
   rcases min_cases (n.leading+2*G-w-r) (G+n.firstDenominator-n.crossPolynomial) with h|h
   .rw[h.1] at hMin
    exact Or.inl hMin
   rw[h.1] at hMin
   right
   linarith only[a.uiX,a.first_denominator_nonneg,hr,hMin]
  apply q.nt60 h16 g o ag ac
  .have r2:ν%2<=1:=by omega
   nlinarith only[hH,hΛ,r2]
  .nlinarith only[hH,hx]
  .by_cases aa:ν%2=0
   .right;right;right;rw[aa,sub_zero] at hΛ;exact hΛ
   have hc:ν=1\/ν=3\/5<=ν:=by omega
   rcases hc with he|he|he
   .left;rw[he,mul_one]
   .right;left;rw[he,mul_comm]
   .right;right;left;nlinarith only[hH,he]
  .obtain h|h:=lt_or_ge ν 4
   .left;nlinarith only[hH,h]
   right;constructor<;>nlinarith only[hH,h,hx4 h]
 by_cases hw:w<=r
 .exact p hw (Or.inr (by clear*-k;omega))
 obtain ⟨_,_,_,_,hcase⟩:=uwK a (by clear*-hH t;omega) (lt_of_not_ge hw)
 rcases hcase with ⟨hwr,_,h2r,_,h5,_⟩|bad
 .have d:H*b=4*(K-r+w):=by linarith only[zz,hb]
  refine q.mt60 h16 g o hwr h2r h5 ?_
  intro eq
  have m:G/H=1:=by rw[eq];exact Int.ediv_self (by omega)
  have ab:b<=3\/b=4\/b=5\/7<=b:=by have:=no m;omega
  rcases ab with lt|eq4|eq5|ge
  .left;nlinarith only[d,lt,hH]
  .have ae:=hh4 (by rw[eq4])
   exact .inr (.inl ⟨by linarith only[d,congrArg (H*·) eq4],hL0 (by rw[eq4];decide),by nlinarith only[hH,ae]⟩)
  .exact .inr (.inr (.inl ⟨by linarith only[d,congrArg (H*·) eq5],by nlinarith only[hH,five eq eq5]⟩))
  .right;right;right;nlinarith only[d,hH,ge]
 exact False.elim (k bad.2.2.2.2.2.1)
