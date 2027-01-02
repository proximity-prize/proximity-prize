import ProximityPrize.SubmissionBinaryLower.PriceFacts50
import ProximityPrize.SubmissionBinaryLower.TDich60
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.Gj.KO
open Polynomial ubQ ufC
set_option maxHeartbeats 2500000
set_option maxRecDepth 4500
noncomputable section
variable {F:Type*} [Field F] [CharP F 2]
private lemma mMr(d:Om F)(s:agc F)(J e P Q u z:F)
  (b:e*u=J)(m:P*z=Q)(n:g s u=u*z):
  let A:=e*d.d1 J+J*d.d1 e
  let B:=e*d.d2 J+J*d.d2 e
  let W:=P*d.d1 Q+Q*d.d1 P
  let T:=P*d.d2 Q+Q*d.d2 P
  A^3*g2 s u*P^3=
   e^3*(A*(T*J*P+W*(d.d1 J*P+J*d.d1 P))+B*W*J*P):=by
 intro A B W T
 have c:=(eeL s u d J e b).2.1
 rw[n,d.m1,d.m2] at c
 have j:e^3*d.d2 u=e*B+d.d1 e*A:=(uzI d J e u b).2.1
 have f:e^2*d.d1 u=A:=(uzI d J e u b).1
 have k:A^3*g2 s u=e^3*(J*A*d.d2 z+(A*d.d1 J+J*B)*d.d1 z):=by
  change A^3*g2 s u=A*e^4*_+e^3*(e*B+d.d1 e*A)*_ at c
  rw[c,<- b]
  have a:A=e*d.d1 (e*u)+e*u*d.d1 e:=by unfold A;rw[<-b]
  linear_combination e*A*z*j+(e*(e*B+d.d1 e*A)*z+e^2*A*d.d1 z)*f +
   e^2*A*d.d1 z*a+CharTwo.two_eq_zero (R:=F)*(e*A*(e*B+d.d1 e*A)*z+e^3*A*u*d.d1 e*d.d1 z)
 have h:P^2*d.d1 z=W:=(uzI d Q P z m).1
 have l:P^3*d.d2 z=P*T+d.d1 P*W:=(uzI d Q P z m).2.1
 rw[k]
 linear_combination e^3*J*A*l+e^3*(A*d.d1 J+J*B)*P*h
omit [CharP F 2] in
private lemma hOI{p:ael F}{u v w:F}{m:ℤ}(a:u≠0)(e:p.ord u=1)
  (h:p.lb (v^8+u^4*w^8) m)(f:-4 < m):p.lb (v^8+u^4*w^8) 0:=by
 obtain⟨v0,w0⟩:=(p.u1s u a (Or.inl e) v w m).2 h
 have c:=aeh p (b:=0) v0 (by omega)
 have d:=aeh p (b:=0) w0 (by omega)
 exact c.add (((p.alg a 4).mul d).weaken (by omega))
private lemma ceC(p:ael F)(s:agc F)(u:F){f:F}(a:u≠0)
  (k:p.ord u=1)(q:f≠0)(K:f+1≠0)(t:g s u=u/f)(b:p.ord f=5)
  (m:alt s u=0)(e:raw s u=0)(r:g2 s u≠0):0<=p.ord (g2 s u):=by
 have x:g s u≠0:=t.symm ▸ div_ne_zero a q
 have A:p.ord (g s u)=-4:=by rw[t,p.div a q,k,b];norm_num
 have z:p.lb u 1:=Or.inr k.ge
 have M:t2 s u 1≠0:=div_ne_zero (mul_ne_zero (pow_ne_zero 3 one_ne_zero) r) x
 have h:=((hSq p s u a k x one_ne_zero (aO1 p) q K t m M).2.2 rfl).2.1 b
 rw[t2,one_pow,one_mul,p.div r x,A] at h
 have C:p.lb (g2 s u) (-3):=Or.inr (by omega)
 obtain⟨a₀,b₀,c₀,d₀,_⟩:=p.uqY s u a (Or.inl k) (-4) (Or.inr A.ge)
 have l:p.lb (awm s u+u) 0:=by
  have G:=aeh p (b:=0) a₀ (by omega)
  have H:=aeh p (b:=0) b₀ (by omega)
  have I:=aeh p (b:=0) c₀ (by omega)
  have J:=aeh p (b:=0) d₀ (by omega)
  exact(((G.add ((z.mul H).weaken (by omega))).add
   (((p.alg a 2).mul I).weaken (by omega))).add
    (((p.alg a 3).mul J).weaken (by omega))).add (z.weaken (by omega))
 have L:p.lb (c3 s u) (-3):=by
  by_cases n:c3 s u=0
  ·exact Or.inl n
  have B:=C.mul l
  have o:g2 s u*(awm s u+u)=u^4*(c3 s u)^2:=by
   unfold raw at e
   exact(eq_neg_of_add_eq_zero_right e).trans (CharTwo.neg_eq _)
  rw[o] at B
  have v:=B.resolve_left (mul_ne_zero (pow_ne_zero 4 a) (pow_ne_zero 2 n))
  rw[p.mul (pow_ne_zero 4 a) (pow_ne_zero 2 n),p.pow a,p.pow n,k] at v
  right;omega
 have D:=z.mul (hOI (v:=s.d) (w:=s.j) a k L (by omega))
 have y:=C.add (D.weaken (by omega))
 have o:g2 s u+u*c3 s u=c2 s u:=by
  unfold g2
  linear_combination CharTwo.two_eq_zero (R:=F)*(u*c3 s u)
 change p.lb (g2 s u+u*c3 s u) (-3) at y
 rw[o] at y
 exact((hOI (v:=s.c) (w:=s.i) a k y (by omega)).add
  (D.weaken (by omega))).resolve_left r
local notation "E" => FractionRing F[X]
local notation "φ" => algebraMap F[X] E
def i1Y(J e:F[X])(f:E):Prop:=
 ∃ s:agc E,g s (φ J/φ e)=(φ J/φ e)/f /\
  raw s (φ J/φ e)=0/\alt s (φ J/φ e)=0
lemma dGP[PerfectRing F 2]{J e:F[X]}(C:J≠0)(H:e≠0)
  {f:E}(v:f≠0)(K:f+1≠0)(L:i1Y J e f)
  (M:ajD J e (ratModel f).num (ratModel f).denom≠0)
  (x:F)(D:(J.rootMultiplicity x:ℤ)=1)(t:(e.rootMultiplicity x:ℤ)=0)
  (b:ord x f=5):4<=ord x (ajD J e (ratModel f).num (ratModel f).denom)-|ord x f|:=by
 obtain⟨d,N⟩:=us7 F
 obtain⟨s,hg,raw0,alt0⟩:=L
 let P:=(ratModel f).num
 let Q:=(ratModel f).denom
 let u:=φ J/φ e
 let p:=finite x
 have I:f=φ P/φ Q:=by
  apply ratModel.injective
  rw[map_div₀,AlgEquiv.commutes,AlgEquiv.commutes]
  exact(ratModel f).num_div_denom.symm
 obtain⟨np,nq,_,ho,_⟩:=utr f v
 have q (w:F[X])(n:w≠0):φ w≠0:=
  (_root_.map_ne_zero_iff (algebraMap F[X] E) (IsFractionRing.injective F[X] E)).mpr n
 have j:=q _ H
 have o:=q _ C
 have m:=q P np
 have O:=div_ne_zero o j
 have l:=mMr d s (φ J) (φ e) (φ P) (φ Q) u (φ Q/φ P) (mul_div_cancel₀ _ j)
   (mul_div_cancel₀ _ m) (by rw[hg,I,div_eq_mul_inv _ (_/_),inv_div])
 dsimp only at l
 let A:=(J*e).derivative
 have c:(φ A)^3*g2 s u*(φ P)^3=(φ e)^3*φ (al2 J e P Q):=by
  rw[N.aCG J e,N.aCG Q P] at l
  simp only[N.map1,N.map2,hasseDeriv_one] at l
  unfold A al2 Ny agH asw
  rw[mul_comm P Q]
  simp only[hasseDeriv_one,derivative_mul,map_add,map_mul] at l ⊢
  convert l using 1<;>ring
 have r:=q _ ((uw1 J e P Q C np).mp M)
 have a:=mul_ne_zero (pow_ne_zero 3 j) r
 rw[<- c] at a
 have w:=(mul_ne_zero_iff.mp (mul_ne_zero_iff.mp a).1)
 have R:p.ord u=1:=by rw[show u=φ J/φ e from rfl,p.div o j];change ord x (φ J) -ord x (φ e)=1;rw[ord_algebraMap,ord_algebraMap,D,t,sub_zero]
 have y:=ceC p s u O R v K hg b alt0 raw0 w.2
 have g:=congrArg p.ord c
 have G:φ A≠0:=fun h=>w.1 (by rw[h,zero_pow (by decide:3≠0)])
 rw[p.mul (mul_ne_zero w.1 w.2) (pow_ne_zero 3 m),p.mul w.1 w.2,p.pow G,p.pow m,
  p.mul (pow_ne_zero 3 j) r,p.pow j] at g
 have k (z:F[X]):p.ord (φ z)=(z.rootMultiplicity x:ℤ):=ord_algebraMap x z
 rw[k,k,k,t] at g
 rw[b,abs_of_pos (by decide:(0:ℤ)<5)]
 change 4<=p.ord (φ (al2 J e P Q)/(φ J*φ P))-5
 rw[p.div r (mul_ne_zero o m),p.mul o m,k J,k P,D]
 have B:=ho x
 rw[b] at B
 change 5=(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ) at B
 omega
end
end ProximityPrize.SubmissionBinaryLower.Gj.KO
namespace ProximityPrize.SubmissionBinaryLower.jZ
section
set_option maxHeartbeats 4300000
set_option maxRecDepth 5300
variable {K r w e v i a H G c L U V:ℤ}
def bap(K r w G e c L U v i:ℤ):=
 3274*K+4608*r-2834*w-2018*G-1954*e+1234*c+372*L+200*U-9672*v+10000*i
def btM(G H c:ℤ):=G=H\/(2*H<=G/\2*G<=3*c/\2*H<=c/\G<=c+H)
lemma ahX.m2p(q:ahX K r w e v i a H 0 c L U)
  (h:4*v-3*i<=2*K-w)(g:w<=r+i)(f:w<0-> -w<=K)
  (d:v=1->2<=r/\w<=0/\(w<0->1-w<=K))
  (b:4*(K-r+w) <=-H\/H<=4*(K-r+w)\/0<=L/\0<=U):
  0<=bap K r w 0 e c L U v i:=by
 unfold bap
 obtain⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩:=q
 omega
lemma ahX.kkH(q:ahX K r w e v i a H G c L U)(d:16∣H)
  (l:4*v-3*i<=2*K-w)(b:btM G H c)(k:w<=r)(g:2*G-i<=r\/2*G+a<=w+r):
  0<=bap K r w G e c L U v i:=by
 have j:=q.hH
 have f:H<=G:=by unfold btM at b;omega
 have h:G<=r:=by have:=q.hv;have:=q.ha;omega
 unfold bap
 linarith only[l,k,j,f,h,q.hL,q.hX,q.he.2,q.hi,q.hv.2,q.hc]
lemma ahX.k2s(q:ahX K r w e v i a H G c L U)(d:16∣H)
  (A:4*v-3*i<=2*K-w)(p:btM G H c)(j:K=r-w)
  (o:4*(a+2*G-w-r)<=V\/4*G-2*(r+i)<=V)(m:V-H<=L)(n:V-2*H<=U)
  (k:V=H\/V=3*H\/5*H<=V\/V<=L)(g:V<=3*H\/(4*H<=V/\3*H<=U)):
  0<=bap K r w G e c L U v i:=by
 have l:=q.hH
 have hi:=q.hi
 have he:=q.he.2
 have hv:=q.hv
 have hr:=q.hr
 have ha:=q.ha
 have hc:=q.hc
 have b:3*w<=2*r+3*i-4*v:=by linarith only[j,A]
 have u:H<=G:=by unfold btM at p;omega
 unfold bap
 rcases o with first|f
 ·linarith only[first,m,n,q.hL,q.hX,j,b,u,hi,l,he,hv,hr,ha,hc]
 rcases p with s|h
 ·by_cases t:V<=3*H
  ·linarith only[f,m,n,j,b,s,hi,l,he,hv,hr,hc,t]
  obtain⟨xl1,xl⟩:=g.resolve_left t
  have x:4*H<=L:=by omega
  have y:e<=r:=by have:=q.hp;have:=q.he;omega
  have z:v<=r:=by have:=q.hv1;omega
  linarith only[x,xl,j,b,s,hi,hr,hc,y,z,hv,he,l]
 ·linarith only[h.1,h.2.1,f,m,n,j,b,hi,l,he,hv,hr]
lemma ahX.k2q(q:ahX K r w e v i a H G c L U)(d:16∣H)
  (t:4*v-3*i<=2*K-w)(p:btM G H c)(f:w=2*G+a-r)(C:w<=2*r+i-4*v)
  (F:5*w<=4*G+4*r-2*e+5*i+2)
  (Q:G=H->4*(K-r+w)<=3*H\/(4*(K-r+w)=4*H/\0<=L/\-H<=U) \/
   (4*(K-r+w)=5*H/\4*H<=U)\/7*H<=4*(K-r+w)):
  0<=bap K r w G e c L U v i:=by
 let D:=2*K-w+3*i-4*v
 have x:0<=D:=by unfold D;linarith only[t]
 have z:(D-e+a-i)%2=0:=by have:=q.hp;unfold D;clear*-this f;omega
 have h:=q.hH
 have hi:=q.hi
 have he:=q.he
 have hv:=q.hv
 have hr:=q.hr
 have ha:=q.ha
 have hc:=q.hc
 have hv1:=q.hv1
 have m:=q.hL
 have o:=q.hX
 have T:v<=a:=by omega
 have s:D=2*K-w+3*i-4*v:=rfl
 unfold bap
 have ee:e<=D+a+i:=by clear*-x z he ha hi;clear_value D;omega
 rcases p with g|⟨gg,J,p,_⟩
 ·rcases Q g with R|⟨l,P,S⟩|⟨k,xx⟩|j
  ·linarith only[g,R,f,s,m,o,h,hi,hv,he,ha,hc,x,ee]
  ·linarith only[g,l,f,s,P,S,h,hi,hv,he,ha,hc,x,ee]
  ·linarith only[g,k,f,s,m,xx,h,hi,hv,he,ha,hc,x,ee]
  ·by_cases V:v=0
   ·have pr:e<=3*r-2*H+2*i:=by have hp:=q.hp;clear*-hp he f C V ha g hi;by_cases z:i=0<;>omega
    by_cases A:a=0
    ·linarith only[g,f,C,j,h,hc,hi,ha,he,V,m,o,pr,A]
    have pp:2<=3*r-2*H+2*i:=by have hp:=q.hp;clear*-hp he f C V ha g A F hi;by_cases z:i=0<;>omega
    by_cases aa:a=1
    ·linarith only[g,f,C,j,h,hc,hi,ha,he,V,m,o,pp,aa]
    linarith only[g,f,F,j,h,hc,hi,ha,he,V,m,o,show 2<=a by omega]
   have B:v=1:=by omega
   linarith only[g,f,C,j,h,hc,hi,he,B,(hv1 B).1,m,o]
 ·linarith only[f,t,s,x,h,hi,ha,he,hv,C,F,m,o,J,p,ee]

end
section
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000
open Polynomial ubl lY Fl ubQ
open ufC
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
lemma lhT{d:oY}{n:TerminalPointNumbers}
  (a:aaH d n)(j:ℕ)(hj:4<=j)
  (b Λ h c bc:ℤ)(V:0<=bc)
  (so:4*d.RO-3*d.qW+bc<=n.resultantDirection):
  let H:ℤ:=((2^j:ℕ):ℤ)
  let r:=2*n.terminalDenominator+n.finalSource
  let w:=n.secondNumerator-n.firstDirection
  let δ:=d.qW
  let v:=d.RO
  let G:=n.secondNumerator
  let K:=n.determinantRoot
  let e:=n.finalSource
  H∣G->H∣n.secondDenominator ->
  c=G-H*((G/H) % 2) ->
  H*b=4*(n.secondDenominator+K-r+w) ->
  -H<=Λ->(b % 2=0->0<=Λ) ->
  -2<=h->(G=0->4∣b->0<=h)->(4∣b -> -1<=h) ->
  (G/H=1->b≠6)->(G=H->b=5->4<=h) ->
  (0<G->0<n.leading+2*G-w-r->0<G+n.firstDenominator-n.crossPolynomial ->
   b=0/\∃ ν:ℤ,0<ν /\
    4*min (n.leading+2*G-w-r) (G+n.firstDenominator-n.crossPolynomial)<=H*ν /\
    H*(ν-ν % 2)<=Λ/\ν-2<=h/\(4<=ν->3<=h)) ->
  0<=bap K r w G e c Λ (H*h) v δ:=by
 intro H r w δ v G K e f y J S hL I hh wc wd no D u
 obtain⟨hH,Cl,_,_⟩:=ayb j hj
 obtain⟨hc0,hGcase,hG2⟩:=unj H G c hH a.second_numerator_nonneg f J
 obtain⟨hr,_,hK,hs,aCN,he1,N,hv,hv1,src⟩:=uod a
 have k:e=0\/e=1:=a.second_source_simple
 have we:0<=δ:=by clear*-N;omega
 have hz:0<=n.secondDenominator:=a.second_denominator_nonneg
 have hX: -2*H<=H*h:=by nlinarith only[hH,hh]
 have O:0<=r:=by
  by_cases h:n.secondNumerator=0
  ·exact(ul6 a h).2.1
  have t:0<n.secondNumerator:=by have:=a.second_numerator_nonneg;clear*-this h;omega
  by_cases T:n.secondNumerator<=n.crossPolynomial
  ·have:=(unb a t T).2.1
   clear*-this t N;omega
  exact(ukb a t (lt_of_not_ge T)).2.2.1
 have wg:v+δ<=1:=by
  by_cases h:v=1
  ·have:=(hv1 h).1;clear*-this h;omega
  clear*-h hv N;omega
 have q:ahX K r w e v δ n.leading H G c Λ (H*h):=
  ⟨hH,hc0,hL,hX,by clear*-k;omega,we,by clear*-hv wg;omega,O,a.leading_nonneg,hK,hs,
   fun h=>⟨(hv1 h).2.1,(hv1 h).2.2.1,(hv1 h).2.2.2.1⟩,
   fun h=>by
    rcases k with R|R
    ·rw[R];exact O
    rw[R];exact he1 h R,
   by unfold r e;clear*-hj;omega⟩
 have g:4*v-3*δ<=2*K-w:=by
  unfold v δ K w
  linarith only[so,a.S_eq,a.det_eq,V]
 rcases hGcase with F|hg
 ·obtain⟨_,_,_,l,hn,hv3⟩:=ul6 a F
  rw[F] at q ⊢
  refine q.m2p g l hn hv3 ?_
  obtain⟨z,hz'⟩:=y
  have x:H*(b-4*z)=4*(K-r+w):=by linarith only[S,hz']
  rcases lt_trichotomy (b-4*z) 0 with lo|i|N
  ·left;nlinarith only[hH,lo,x]
  ·right;right
   have T:4∣b:=⟨z,by omega⟩
   exact⟨I (by omega),mul_nonneg (by omega) (wc F T)⟩
  ·right;left;nlinarith only[hH,N,x]
 have Q:0<G:=by clear*-hH hg;omega
 have zz:n.secondDenominator=0:=by rcases a.coprime_second with h|h<;>clear*-h Q<;>omega
 have M:H<=G:=by clear*-hH hg;omega
 have hm:=upk hH f J M
 have W:btM G H c:=by
  have ch:G-H<=c:=by
   have m0:(G/H)%2<=1:=by omega
   nlinarith only[J,hH,m0]
  unfold btM
  clear*-hm ch hH
  rcases hm with h|h|h|h<;>omega
 have C:w<=r->(2*G-δ<=r\/2*G+n.leading<=w+r)->0<=bap K r w G e c Λ (H*h) v δ:=
  fun l ca=>q.kkH Cl g W l ca
 by_cases L:n.secondNumerator<=n.crossPolynomial
 ·obtain⟨_,h2g,l⟩:=unb a Q L
  exact C l (Or.inl h2g)
 obtain⟨_,hθ,_,hLs,hv3⟩:=ukb a Q (lt_of_not_ge L)
 by_cases p:0<n.leading+2*G-w-r
 ·obtain⟨hb0,ν,hν,hMin,hΛ,hx,hx4⟩:=u Q p hLs
  have wf:K=r-w:=by rw[hb0,zz] at S;linarith only[S]
  have P:4*(n.leading+2*G-w-r)<=H*ν\/4*G-2*(r+δ)<=H*ν:=by
   have:=a.first_denominator_nonneg
   have:=a.uiX
   rcases min_cases (n.leading+2*G-w-r) (G+n.firstDenominator-n.crossPolynomial) with h|h
   ·rw[h.1] at hMin
    exact Or.inl hMin
   rw[h.1] at hMin
   right
   linarith only[a.uiX,a.first_denominator_nonneg,hr,hMin]
  apply q.k2s Cl g W wf P
  ·have r2:ν%2<=1:=by omega
   nlinarith only[hH,hΛ,r2]
  ·nlinarith only[hH,hx]
  ·by_cases s:ν%2=0
   ·right;right;right;rw[s,sub_zero] at hΛ;exact hΛ
   have J:ν=1\/ν=3\/5<=ν:=by omega
   rcases J with k|k|k
   ·left;rw[k,mul_one]
   ·right;left;rw[k,mul_comm]
   ·right;right;left;nlinarith only[hH,k]
  ·obtain h|h:=lt_or_ge ν 4
   ·left;nlinarith only[hH,h]
   right;constructor<;>nlinarith only[hH,h,hx4 h]
 by_cases l:w<=r
 ·exact C l (Or.inr (by clear*-p;omega))
 obtain⟨_,_,_,_,hcase⟩:=uwK a (by clear*-hH M;omega) (lt_of_not_ge l)
 rcases hcase with ⟨wh,_,wa,_,h5,_⟩|U
 ·have x:H*b=4*(K-r+w):=by linarith only[zz,S]
  refine q.k2q Cl g W wh wa h5 ?_
  intro i
  have m:G/H=1:=by rw[i];exact Int.ediv_self (by omega)
  have A:b<=3\/b=4\/b=5\/7<=b:=by have:=no m;omega
  rcases A with lt|o|B|ge
  ·left;nlinarith only[x,lt,hH]
  ·have wb:=wd (by rw[o])
   exact .inr (.inl ⟨by linarith only[x,congrArg (H*·) o],I (by rw[o];decide),by nlinarith only[hH,wb]⟩)
  ·exact .inr (.inr (.inl ⟨by linarith only[x,congrArg (H*·) B],by nlinarith only[hH,D i B]⟩))
  ·right;right;right;nlinarith only[x,hH,ge]
 exact False.elim (p U.2.2.2.2.2.1)
