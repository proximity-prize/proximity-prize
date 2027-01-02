import ProximityPrize.SubmissionBinaryLower.Net4964BigK0
import ProximityPrize.SubmissionBinaryLower.Res53
import ProximityPrize.SubmissionBinaryLower.GroupOfP45256Two
set_option linter.all false

set_option Elab.async false

local notation "oQ" => (by decide)
local notation "oT" => (by omega)
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.jZ
section
set_option maxHeartbeats 3500000
set_option maxRecDepth 5000
open jY
open ubl lY Fl ubQ
open ufC
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
private lemma wF{H G c:ℤ}(a:16<=H)(d:H∣G)
  (b:c=G-H*((G/H)%2))(e:4*H<=G):4*H<=c:=by
 obtain⟨m,rfl⟩:=d
 rw[Int.mul_ediv_cancel_left m (by omega:H≠0)] at b
 have g:4<=m:=by by_contra! h;nlinarith only[h,e,a]
 have f:4<=m-m%2:=by omega
 nlinarith only[f,a,b]
private lemma wE{H b t:ℤ}(a:16<=H)(d:H*b=4*t)
  (e:4*t<=15*H):4*t<=14*H\/4*t=15*H:=by
 by_cases c:b<=14
 ·left;nlinarith only[c,a,d]
 right
 nlinarith only[e,d,a,c]
lemma uuB.lKV{D:oY}{n:TerminalPointNumbers}{d B m:ℤ}
  (raw:uuB d D n B m)(p:aaH D n):u9f 0 (2*d) d D n:=by
 intro j hj b Λ h c t bc V S P wg Q qp T wC o J y wo so wz
 intro H u i δ v G U e l we hc wb hL z hh wt wd wu g A wi cn wD k
 let r:=u-3*d+d%2
 let w:=i-d+d%2
 let K:=U-2*d
 let a:=n.leading-4*d+2*(d%2)
 have x:=raw.normalize p
 have v0:v=0:=raw.three
 have hb:H*b=4*(n.secondDenominator+K-r+w):=by
  unfold K r w
  linarith only[wb]
 let ρ:=wi+4*(d-d%2)+16*d
 have n0:0<=ρ:=by have:=raw.pos;unfold ρ;omega
 have n1:8*K-4*w-34-31*δ<=ρ:=by
  unfold ρ K w
  have:=raw.pos
  omega
 have s:bsp K r w a v δ (d%2) ρ:=by
  have h:=raw.pos
  refine⟨n0,n1,?_,?_,?_⟩
  ·unfold ρ K w r
   unfold urP at k
   split_ifs at k<;>omega
  ·intro hi
   unfold ρ K w r
   unfold K w at hi
   unfold urP at k
   split_ifs at k<;>omega
  by_cases wA:d%2=0
  ·exact Or.inl wA
  have aa:=raw.a
  have bb:=raw.b
  have cc:=raw.det
  have fb:=p.first_factor
  have fs:=p.first_source_simple
  have sc:=p.second_factor
  have de:=p.D_eq
  have cr:=p.cross_polynomial_nonneg
  have rr:n.firstCoefficient<=u:=by unfold u;omega
  unfold a r K
  change _<=U+δ at cc
  change _<=n.middle+δ at bb
  omega
 suffices hh:(P.B-P.C-4*Q)*(d%2)<=P.score K r w G e c Λ (H*h) (H*V) n.secondDenominator v δ bc
   (if 0< G then e else 0) (H*S)+Q*ρ by
  unfold Weight.score K r w ρ at hh
  unfold Weight.score
  linarith only[hh]
 let wn:=ubL
 let τ:=S
 have eq:P.score K r w G e c Λ (H*h) (H*V) n.secondDenominator v δ bc
   (if 0< G then e else 0) (H*S)=P.afy K r w G e c Λ (H*h) (H*τ)
   n.secondDenominator v δ bc (if 0< G then e else 0):=by
  unfold Weight.score Weight.afy τ
  rw[wg]
  ring
 rw[eq]
 obtain⟨hH,Cl,_,_⟩:=ayb j hj
 obtain⟨hc0,hGcase,hG2⟩:=unj H G c hH p.second_numerator_nonneg l hc
 have⟨hr0,hK,hs⟩:=x.basic p.second_numerator_nonneg
 have he:e=0\/e=1:=p.second_source_simple
 have hi:δ=0\/δ=1:=x.low
 have wx:0<=δ:=by omega
 have hz:0<=n.secondDenominator:=p.second_denominator_nonneg
 have hX: -2*H<=H*h:=by nlinarith only[hH,hh]
 have v1:v=1->False:=by omega
 have q:ahX K r w e v δ a H G c Λ (H*h):=
  ⟨hH,hc0,hL,hX,by clear*-he;omega,wx,by clear*-v0 hi;omega,hr0,x.alW,hK,hs,
   fun h=>(v1 h).elim,fun _=>by have wB:=x.agX;clear*-wB he hr0;omega,x.agX⟩
 have R:4*v-3*δ+bc<=2*K-w:=raw.so p bc y wo
 rcases hGcase with h0|hg
 ·obtain⟨O,gap,hn⟩:=x.aW6 h0
  rw[h0] at q g ⊢
  rw[ite_eq_right (lt_irrefl (0:ℤ))]
  have zz:=cfi (K-r+w) hH hz we
   (by linarith only[hb]) z (wt h0) g
  have wf:H%16=0:=Int.emod_eq_zero_of_dvd Cl
  exact T.zero q o J y R (x.zero h0) hz wz wf O gap hn (fun h=>(v1 h).elim) zz (d%2) ρ s
 have F:0<G:=by clear*-hH hg;omega
 have zz:n.secondDenominator=0:=by rcases p.coprime_second with h|h<;>clear*-h F<;>omega
 have N:H<=G:=by clear*-hH hg;omega
 have mg:1<=G/H:=(Int.le_ediv_iff_mul_le (by omega:0< H)).mpr (by rw[one_mul];exact N)
 have hm:=upk hH l hc N
 rw[ite_eq_left F]
 have wc:=x.pos F
 have W:v=1->e=1:=fun h=>(v1 h).elim
 have HZ:w<=r->(2*G-δ<=r\/2*G+a<=w+r) ->
   (P.B-P.C-4*Q)*(d%2)<=P.afy K r w G e c Λ (H*h) (H*τ) n.secondDenominator v δ bc e+Q*ρ:=by
  intro O ca
  have py:=uqu (K:=K) (r:=r) (w:=w) hH (by linarith only[hb,zz]) z
  exact T.HZ q o J y R wc W hz Cl N (by clear*-hH hm;omega) O ca py
   (cYY hH (by linarith only[hb,zz]) mg g) (d%2) ρ s
 by_cases M:n.secondNumerator<=n.crossPolynomial
 ·obtain⟨h2g,O⟩:=x.bab F M
  exact HZ O (Or.inl h2g)
 have wr:=(ukb p F (lt_of_not_ge M)).2.2.2.1
 by_cases wa:0<a+2*G-w-r
 ·have eq:n.leading+2*G-i-u=a+2*G-w-r:=by unfold a w r;ring
  rw[eq] at A
  obtain⟨hb0,ν,hν,hMin,hΛ,hx,hx4,two⟩:=A F wa wr
  have wj:K=r-w:=by rw[hb0,zz] at hb;linarith only[hb]
  have wq:3*w<=2*r+3*δ-4*v:=by
   rw[v0,mul_zero,sub_zero]
   exact x.bAx F (lt_of_not_ge M) wj
  have wm:4*(a+2*G-w-r)<=H*ν\/4*G-2*(r+δ)<=H*ν:=by
   have:=p.first_denominator_nonneg
   have:=x.first
   rcases min_cases (a+2*G-w-r) (G+n.firstDenominator-n.crossPolynomial) with h|h
   ·rw[h.1] at hMin
    exact Or.inl hMin
   rw[h.1] at hMin
   right
   linarith only[x.first,p.first_denominator_nonneg,x.pay,hMin]
  have wv:0<=Λ:=z (by rw[hb0];decide)
  have ww: -H<=H*h:=by nlinarith only[hH,wd (by rw[hb0];exact dvd_zero 4)]
  have ws:G=H\/(G=2*H/\c=G)\/(3*H<=G/\2*G<=3*c):=by
   rcases hm with f|f|f|f
   ·exact .inl f
   ·exact .inr (.inl f)
   ·exact .inr (.inr ⟨le_of_eq f.1.symm,f.2⟩)
   ·exact .inr (.inr ⟨by clear*-f hH;omega,by clear*-f hH;omega⟩)
  have nw:=aNd hH l hg (uys mg oT hν.le two) hb0 hν wm hΛ hx hx4
  exact T.KI q o J y R wc hz ws wj wq ⟨Cl,fun h=>(v1 h).elim⟩ wv ww nw (d%2) ρ s
 by_cases O:w<=r
 ·exact HZ O (Or.inr (by clear*-wa;omega))
 obtain⟨hwr,h2r₀,h5⟩:=x.bQo (hH.trans N) (lt_of_not_ge M) (le_of_not_gt wa) (lt_of_not_ge O)
 have wp:w<=2*r+δ-4*v:=by rw[v0,mul_zero,sub_zero];exact h2r₀
 ·have ht:H*b=4*(K-r+w):=by linarith only[zz,hb]
  have wl:r<w:=lt_of_not_ge O
  have wk:0<=K-r+w:=by clear*-wl hK hi;omega
  have tm:=uve hH ht z wd
  have bt:0<=b:=by by_contra! h';nlinarith only[ht,wk,h',hH]
  have lp:=uys mg bt oT g
  rw[min_eq_left bt] at lp
  have m2:2*H<=G->wn.Tj*H<=H*τ:=by
   intro mg
   have mt:2<=G/H:=(Int.le_ediv_iff_mul_le (by clear*-hH;omega:0< H)).mpr mg
   nlinarith only[lp.mult mt bt,hH]
  have ch:G-H<=c:=by
   have m0:(G/H)%2<=1:=by clear*-hH;omega
   nlinarith only[hc,hH,m0]
  have wy:G=H\/(G=2*H/\c=G)\/(G=3*H/\2*G<=3*c)\/(4*H<=G/\4*H<=c/\G-H<=c):=by
   rcases hm with f|f|f|f
   ·exact .inl f
   ·exact .inr (.inl f)
   ·exact .inr (.inr (.inl f))
   ·exact .inr (.inr (.inr ⟨f.1,wF hH l hc f.1,ch⟩))
  refine T.main q o J y R wc W hz wy wl hwr wp h5 m2 (fun _=>tm.1)
   (fun _=>tm.2.imp (fun le=>⟨le,wE hH ht le⟩) id)
   (fun hq=>a2j hH ht wk z wd (wu hq) lp hq) ?_ (d%2) ρ s
  intro hq wh
  have bg:7<=b:=by by_contra! h';nlinarith only[ht,h',hH,wh]
  rcases eq_or_lt_of_le bg with b7|b8
  ·have hp:G/H=1:=by rw[hq,Int.ediv_self (by omega:H≠0)]
   have py:=(g.2.2.1 hp).2.2.2.2.2.2.1 b7.symm
   exact .inl ⟨by rw[<-b7] at ht;omega,by nlinarith only[hH,py]⟩
  exact .inr (by nlinarith only[ht,hH,show 8<=b by omega])
end
section
open Polynomial ubl lY Fl ubQ
open ufC
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
set_option maxHeartbeats 6500000
set_option maxRecDepth 4000
section GlobalBridge
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend jK
variable {D:kA}{s:pX D}{p q r:K[X]}{R T:E}
variable {A:CQ s p q R T}
variable {B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q}
def ukf(db dt d:ℤ)(a:oY)(n:TerminalPointNumbers):Prop:=
 (db=0/\dt=0/\d=0)\/(dt=n.leading/\d=0/\byW db a n) \/
  (db=0/\dt=2*d/\∃B m:ℤ,uuB d a n B m)
lemma ukf.QZ{db dt d:ℤ}{b:oY}{n:TerminalPointNumbers}
  (a:ukf db dt d b n):uwW db dt b n:=by
 rcases a with ⟨h,j,_⟩|⟨h,_,j⟩|⟨h,j,B,m,q⟩
 ·exact .inl ⟨h,j⟩
 ·exact .inr (.inl ⟨h,j⟩)
 ·exact .inr (.inr ⟨h,d,B,m,j,q⟩)
lemma ukf.charge{db dt d:ℤ}{b:oY}{n:TerminalPointNumbers}
  (a:ukf db dt d b n)(c:aaH b n):u9f db dt d b n:=by
 rcases a with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,q⟩|⟨rfl,rfl,B,m,q⟩
 ·exact u9f.free c
 ·exact q.lna c
 ·exact q.lKV c
def um0(data:A.OR B r)(jS a T₀:K[X]):Prop:=
 ∀ (x:L)(m:ℤ)(kind:oY),ax8 D x kind ->
  aaH kind (data.Em x m) ->
  ukf (ord x (ext (ji jS))) (ord x (ext (ji a))) (ord x (ext (ji T₀)))
   kind (data.Em x m)
lemma um0.QZ{data:A.OR B r}{jS a T₀:K[X]}
  (h:um0 data jS a T₀):leY data jS a:=
 fun x m b c d=>(h x m b c d).QZ
end GlobalBridge
end
end jZ
namespace jZ.jY
open ubQ
section
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000
inductive TU where
 | g | f | p | a | even
 deriving DecidableEq
def TU.spec:TU->Spec
 | .g=>ubL
 | .f=>ubM
 | .p=>⟨-6,1,0,-2,-3,-4,1,6,-6,-6,-6,-3,-2,0,0,-6,-2,false,6,2⟩
 | .a=>⟨-6,0,-6,-4,-4,-2,0,15,-6,-6,-6,0,3,-2,-6,-6,-4,false,7,2⟩
 | .even=>ubL
def TU.zero(m:TU)(H t z L a b:ℤ):Prop:=
 match m with
 | .g=>aS9 H t L a b
 | .f=>udL H t L a b
 | .even=>t=0\/H<=2*t\/2*t<=-H
 | _=>Zero m.spec H t z L a b
def TU.HZ(m:TU)(H t G a k r w i c b:ℤ):Prop:=
 match m with
 | .g=>bt7 H t b/\(G=H->4*t=H->0<=c)/\(t<0->a+2*G<=k+2*w\/2*G+r-i<=2*k+2*w)
 | .f=>cd3 H t b/\(t<0->a+2*G<=k+2*w\/2*G+r-i<=2*k+2*w)
 | _=>m.spec.low*H+m.spec.penalty*min 0 (4*t)<=b
def TU.main(m:TU)(H t G L b a:ℤ):Prop:=
 (2*H<=G->m.spec.Tj*H<=a) /\
 (G=2*H->4*t<=9*H\/(4*t=10*H/\0<=L)\/11*H<=4*t) /\
 (G=3*H->4*t<=15*H\/(4*t=16*H/\0<=L/\-H<=b)\/17*H<=4*t) /\
 (G=H->ase m.spec H t L b a) /\
 (G=H->7*H<=4*t->(4*t=7*H/\-(match m with | .g=>8 | .f=>9 | _=>6)*H<=a)\/8*H<=4*t)
structure jA where
 n:ℤ
 b:ℤ
 v:ℤ
 k:ℤ
 r:ℤ
 e:ℤ
 w:ℤ
 a:ℤ
 c:ℤ
 j:ℤ
 p:ℤ
 t:ℤ
 g:ℤ
 z:ℤ
 l:ℤ
 x:ℤ
 s:ℤ
def jA.val(d:jA)(k r e w a G c b v i p T z L f h j:ℤ):ℤ:=
 d.n*(i-b)+d.b*b+d.v*v+d.k*k+d.r*r+d.e*e+d.w*w+d.a*a+d.c*c+d.j*j+d.p*p+d.t*T+
 d.g*G+d.z*z+d.l*L+d.x*f+d.s*h
def jA.MS(d:jA)(k r e w a G c b v i p T u z L f g j:ℤ):ℤ:=
 d.val k (r-u) e (w-u) (a-a%2+2*T-2*u) G c b v i p T z L f g j
def ubJ(P H:ℤ):Prop:=if P=2048 then P<=H else H=P
structure uba (k r e w a H G c b v i p T u z L xT:ℤ):Prop where
 q:ahX k r w e v i a H G c L xT
 b0:0<=b
 bi:b<=i
 so:4*v-3*i+b<=2*k-w
 cz:0<=z
 hg:H∣G
 hc:c=G-H*((G/H)%2)
 hd:16∣H
 pay:bOz k r w e v i a G p T u
 limit:a<=2*r+i+1
lemma uba.bGs{k r e w a H G c b v i p T u z L d:ℤ}
 (h:uba k r e w a H G c b v i p T u z L d):a-a%2<=2*r+2*i:=by
 have:=h.limit
 have:=h.q.hi
 omega
structure aUU (k r e w v i:ℤ):Prop where
 src:i=1->e=0
 hw:w<=r+i
 gap:e=1->w<r
 neg:w<0 -> -w<=k
 hv:v=1->e=0/\2<=r/\w<=0/\(w<0->1-w<=k)
structure High53 (k r e w a H G b v i:ℤ):Prop where
 hi:H<=G
 src:i+v<=e
 hw:r<w
 eq:w=2*G+a-r
 w2:w<=2*r+i-4*v
 w5:5*w<=4*G+4*r-2*e+5*i+2
structure Rules53 (m:TU)(P:ℤ)(d:jA):Prop where
 zero:∀ {k r e w a H c b v i p T u z L xT yT:ℤ},
  uba k r e w a H 0 c b v i p T u z L xT->ubJ P H->H∣4*(k-r+w) ->
  aUU k r e w v i->m.zero H (k-r+w) z L xT yT ->
  0<=d.MS k r e w a 0 c b v i p T u z L xT yT 0
 HZ:∀ {k r e w a H G c b v i p T u z L xT yT:ℤ},
  uba k r e w a H G c b v i p T u z L xT->ubJ P H->H∣4*(k-r+w) ->
  H<=G->i+v<=e->w<=r->(2*G-i<=r\/2*G+a<=w+r) ->
  (4*(k-r+w)<=H\/(4*(k-r+w)=2*H/\0<=L)\/3*H<=4*(k-r+w)) ->
  m.HZ H (k-r+w) G a k r w i xT yT ->
  0<=d.MS k r e w a G c b v i p T u z L xT yT e
 KI:∀ {k r e w a H G c b v i p T u z L xT yT:ℤ},
  uba k r e w a H G c b v i p T u z L xT->ubJ P H ->
  H<=G->i+v<=e->k=r-w->3*w<=2*r+3*i-4*v->(v=1->2<=r)->0<=L -> -H<=xT ->
  aqf m.spec G H a r w i L xT yT->0<=d.MS k r e w a G c b v i p T u z L xT yT e
 main:∀ {k r e w a H G c b v i p T u z L xT yT:ℤ},
  uba k r e w a H G c b v i p T u z L xT->ubJ P H->H∣4*(k-r+w) ->
  High53 k r e w a H G b v i->m.main H (k-r+w) G L xT yT ->
  0<=d.MS k r e w a G c b v i p T u z L xT yT e
structure dxu (k r e w a H G b v i T:ℤ):Prop extends High53 k r e w a H G b v i where
 a1I:i=0->e=0->T=0->4*G+4*r<5*w->a%4=0
lemma dxu.gbH{k r e w a H G b v i T:ℤ}
 (h:dxu k r e w a H G b v i T)(z:ℤ)(g:0<=i)(f:0<=e)(j:0<=T):
 5*w<=4*G+4*r+7*i+2*T\/a<=4*z\/4*z+4<=a:=by
 have c:=h.w5
 by_cases d:4*G+4*r+7*i+2*T<5*w
 ·have l:=h.a1I oT oT oT oT
  omega
 omega
structure aeO (P:ℤ)(d:jA):Prop where
 zero:∀ {k r e w a H c b v i p T u:ℤ},
  uba k r e w a H 0 c b v i p T u 0 0 0->ubJ P H->H∣2*(k-r+w) ->
  aUU k r e w v i->TU.even.zero H (k-r+w) 0 0 0 0 ->
  0<=d.MS k r e w a 0 c b v i p T u 0 0 0 0 0
 small:∀ {k r e w a H G c b v i p T u:ℤ},
  uba k r e w a H G c b v i p T u 0 0 0->ubJ P H->H∣2*(k-r+w) ->
  H<=G->i+v<=e->w<=r+i->0<=d.MS k r e w a G c b v i p T u 0 0 0 0 e
 main:∀ {k r e w a H G c b v i p T u:ℤ},
  uba k r e w a H G c b v i p T u 0 0 0->ubJ P H->H∣2*(k-r+w) ->
  dxu k r e w a H G b v i T->0<=d.MS k r e w a G c b v i p T u 0 0 0 0 e
end
section
set_option maxHeartbeats 1700000
section
set_option maxRecDepth 5200
namespace uba
variable {k r e w a H G c b v i p T u z L xT:ℤ}
lemma aCM(h:uba k r e w a H G c b v i p T u z L xT):
  e<=r/\0<=u/\u<=1/\2*u<=T/\v+u<=1/\v+3*u<=a/\u<=k+i/\2*u<=r+i /\
  e+u<=r+i/\0<=a-a%2/\a-a%2<=a/\a<=1+(a-a%2)/\G-H<=c /\
  5*(8*k-4*w-34-31*i)-40*r<=3*(p+8*T+4*u):=by
 have l:=h.q.hH
 have g:G-H<=c:=by
  have o:(G/H)%2<=1:=by omega
  nlinarith only[h.hc,l,o]
 have he:=h.q.he
 have hr:=h.q.hr
 have hv:=h.q.hv
 have ha:=h.q.ha
 have hi:=h.q.hi
 have m:=h.q.hK
 have hp:=h.q.hp
 have s:v<=a:=by
  by_cases y:v=1
  ·have:=(h.q.hv1 y).1;omega
  omega
 obtain⟨n,_,vz,dis,t1,_⟩:=h.pay.OY
 have j:v+u<=1:=by
  rcases dis with z|⟨z,_⟩
  ·omega
  have:=vz oT
  omega
 have f:=h.pay.pos
 have d:=h.pay.large
 clear*-g he hr hv ha hi m hp s n dis t1 j f d
 refine⟨by omega,by omega,by omega,by omega,j,by omega,by omega,by omega,
  by omega,by omega,by omega,by omega,g,?_⟩
 by_cases y:0<8*k-4*w-34-31*i
 ·have:=d y;omega
 omega
lemma fjz(h:uba k r e w a H G c b v i p T u z L xT):(T-2*u)%4=0:=by
 obtain⟨_,_,_,d,h1,h0⟩:=h.pay.OY
 omega
lemma fix(h:uba k r e w a H G c b v i p T u z L xT):
  T<=0\/(2<=T/\v<=0/\5*(8*k-4*w+a+e)-18*T+10*u<=p):=by
 obtain⟨_,even,v0,_⟩:=h.pay.OY
 by_cases z:0<T
 ·exact .inr ⟨by omega,(v0 z).le,h.pay.fixed z⟩
 exact .inl oT
lemma large(h:uba k r e w a H G c b v i p T u z L xT)(d:2<=r):
  5*(8*k-4*w-34-31*i)-40*r+66<=3*(p+8*T+4*u):=by
 by_cases x:0<8*k-4*w-34-31*i
 ·exact h.pay.large x
 have pos:=h.pay.pos
 obtain⟨tn,_,_,dis,_⟩:=h.pay.OY
 omega
lemma bucket(h:uba k r e w a H G c b v i p T u z L xT)(hg:H<=G):
  G=H\/(G=2*H/\c=G)\/(G=3*H/\2*G<=3*c)\/(4*H<=G/\4*H<=c):=by
 have d:=h.q.hH
 rcases upk d h.hg h.hc hg with g|j|l|⟨f,_⟩
 ·exact .inl g
 ·exact .inr (.inl j)
 ·exact .inr (.inr (.inl l))
 refine .inr (.inr (.inr ⟨f,?_⟩))
 have hc:=h.hc
 obtain⟨m,eq⟩:=h.hg
 rw[eq,Int.mul_ediv_cancel_left m (by omega:H≠0)] at hc
 have o:4<=m:=by by_contra! t;nlinarith only[t,f,d,eq]
 have n:4<=m-m%2:=by omega
 nlinarith only[n,d,hc]
lemma noG(h:uba k r e w a H 0 c b v i p T u z L xT)(q:aUU k r e w v i):
  e+i+v<=1/\e+2*v+2*u<=r/\e+2*v<=r-w+i/\2*v<=k+i/\0<=k+w+i/\2*w-2*i<=a/\a<=2*r+1+i:=by
 obtain⟨_,rw,vk,vw⟩:=u7u h.q q.hw q.gap q.neg q.hv
 have he:=h.q.he
 have hr:=h.q.hr
 have hi:=h.q.hi
 have hv:=h.q.hv
 have hp:=h.q.hp
 have src:=q.src
 have g:=q.hv
 obtain⟨_,_,_,_,uv,_,_,ru,_⟩:=h.aCM
 have OY:=h.pay.OY.2.2.2.1
 refine⟨?_,?_,by omega,by omega,by omega,h.pay.tight rfl⟩
 all_goals
  by_cases f:v=1
  ·have:=g f;omega
  by_cases d:i=1
  ·have:=src d;omega
  omega
lemma ceM(h:uba k r e w a H 0 c b v i p T u z L xT):
  8*k-4*w+a+e<=34+31*i-1 \/
  (2<=T/\5*(8*k-4*w+a+e)-18*T+10*u<=p) \/
  5*(8*k-4*w+a+e)-40*r+10*a-2<=3*(p+34+31*i):=by
 by_cases d:0<=8*k-4*w-34-31*i+a+e
 ·rcases h.fix with t|⟨t,_,g⟩
  ·exact .inr (.inr (h.pay.zero rfl (le_antisymm t h.pay.OY.1) d))
  exact .inr (.inl ⟨t,g⟩)
 omega
lemma outside(h:uba k r e w a H G c b v i p T u z L xT)
  (f:H<=G)(g:w<=r)(d:2*G-i<=r\/2*G+a<=w+r):
  e<=2*k-w+4*i-4*v-b+r-w/\G<=r/\H+e<=r /\
  5*(8*k-4*w-34-31*i)-40*r+66<=3*(p+8*T+4*u):=by
 obtain⟨_,co,rg,re⟩:=u0t h.q h.b0 h.bi h.so h.hd f g d
 exact⟨co,rg,re,h.large (by have:=h.q.hH;omega)⟩
lemma amH(h:uba k r e w a H G c b v i p T u z L xT)(q:High53 k r e w a H G b v i):
  2*(3*r-2*G)>=3*(a-i)+e/\e+b<=(2*k-w+3*i-4*v-b)+a+i /\
  5*(8*k-4*w-34-31*i)-40*r+66<=3*(p+8*T+4*u):=by
 have hv:=h.q.hv
 have hi:=h.q.hi
 have he:=h.q.he
 have src:=q.src
 obtain⟨_,_,_,_,t1,t2,_⟩:=u0u h.q h.b0 h.bi h.so oT oT q.eq q.w2 q.w5 _ _ rfl rfl
 have d:2<=r:=by have:=q.hi;have:=h.q.hH;have:=q.eq;have:=q.w2;have:=h.q.ha;omega
 exact⟨t1,t2,h.large d⟩
lemma udq(h:uba k r e w a H G c b v i p T u z L xT):
  (e<=r/\0<=u/\u<=1/\2*u<=T/\v+u<=1/\v+3*u<=a/\u<=k+i/\2*u<=r+i /\
  e+u<=r+i/\0<=a-a%2/\a-a%2<=a/\a<=1+(a-a%2)/\G-H<=c /\
  5*(8*k-4*w-34-31*i)-40*r<=3*(p+8*T+4*u))/\
  0<=c/\0<=z/\-H<=L/\b<=i/\0<=v/\0<=i/\4*v-3*i+b<=2*k-w/\e<=1/\-2*H<=xT/\0<=e/\i+v<=1/\0<=T/\0<=b/\0<=p/\0<=r/\a<=2*r+i+1/\0<=a/\8*k-4*w-34-31*i+a+e<=p/\2*w-r-6*i<=4*k/\-i<=k:=
 ⟨h.aCM,h.q.hc,h.cz,h.q.hL,h.bi,h.q.hv.1,h.q.hi,h.so,h.q.he.2,h.q.hX,h.q.he.1,h.q.hv.2,h.pay.OY.1,h.b0,h.pay.pos,h.q.hr,h.limit,h.q.ha,h.pay.floor,h.q.hs,h.q.hK⟩
end uba
lemma u7H{H s:ℤ}(a:16<=H)(b:H∣2*s):
  4*s<=4*H\/4*s=6*H\/8*H<=4*s:=by
 obtain⟨m,hm⟩:=b
 rcases(show m<=2\/m=3\/4<=m by omega) with l|e|g
 ·left;nlinarith only[l,a,hm]
 ·right;left;rw[e] at hm;omega
 right;right;nlinarith only[g,a,hm]
end
section
set_option maxRecDepth 6400
lemma ubV{t d:ℤ}(a:d∣t)(c:0<d)(b:ℤ):
  t<=d*b\/d*(b+1)<=t:=by
 obtain⟨j,rfl⟩:=a
 obtain h|h:=le_or_gt j b
 ·exact .inl (mul_le_mul_of_nonneg_left h c.le)
 exact .inr (mul_le_mul_of_nonneg_left oT c.le)
lemma acg(t n:ℤ):t<=n\/n+1<=t:=by omega
lemma ubj(a:ℤ):(a-a%2)%2=0:=by omega
lemma ubS{t d:ℤ}(a:t%d=0)(c:0<d)(b:ℤ):
 t<=d*b\/d*(b+1)<=t:=ubV (Int.dvd_of_emod_eq_zero a) c b
namespace uba
variable {k r e w a H G c b v i p T u z L xT:ℤ}
def avm(h:uba k r e w a H G c b v i p T u z L xT):=
 ubS h.q.hp oQ
def cAc(h:uba k r e w a H G c b v i p T u z L xT):=
 ubS h.fjz oQ
def bIY(h:uba k r e w a H G c b v i p T u z L xT):=
 ubV h.hd oQ
end uba
lemma a2L(a b:ℤ):a-a%2<=2*b\/2*(b+1)<=a-a%2:=
 ubS (show (a-a%2)%2=0 by omega) oQ b
lemma uca{G H L M:ℤ}(h:4*G-H<M->4*G<=L/\4*G<=M):
  M<=4*G-H\/(4*G<=L/\4*G<=M):=by
 obtain t|t:=le_or_gt M (4*G-H)
 ·exact .inl t
 exact .inr (h t)
lemma ucN{t H L d e y:ℤ}(b:d*H+e*min 0 (4*t)<=y)
  (c:4*t<=H\/(4*t=2*H/\0<=L)\/3*H<=4*t):
  (4*t<=0/\d*H+e*(4*t)<=y)\/(0<=4*t/\4*t<=H/\d*H<=y) \/
  (4*t=2*H/\0<=L/\d*H<=y)\/(3*H<=4*t/\d*H<=y):=by
 obtain a|a:=le_total (4*t) 0
 ·rw[min_eq_right a] at b
  exact .inl ⟨a,b⟩
 rw[min_eq_left a,mul_zero,add_zero] at b
 omega
namespace uba
variable {k r e w a H G c b v i p T u z L xT:ℤ}
lemma cEE(h:uba k r e w a H G c b v i p T u z L xT)(g:H<=G)
  (d:(G=H->4*(k-r+w)=H->0<=xT)/\(k-r+w<0->a+2*G<=k+2*w\/2*G+r-i<=2*k+2*w))(f:4*(k-r+w)=H):
  0<=xT\/2*H<=G:=by
 have:=h.q.hH
 rcases h.bucket g with h|h|h|h
 ·exact .inl (d.1 h f)
 all_goals right;omega
lemma alj(h:uba k r e w a H G c b v i p T u z L xT):
  v<=0\/(v=1/\a=1/\1<=r/\4<=2*k-w/\T<=0/\u<=0):=by
 have hv:=h.q.hv
 have hi:=h.q.hi
 have pay:=h.pay.OY
 by_cases f:v=1
 ·have t:=h.q.hv1 f
  have d:=pay.2.2.1
  have j:T<=0:=by by_contra! y;have:=d y;omega
  have g:=pay.2.2.2
  right
  omega
 omega
lemma bH7(h:uba k r e w a H G c b v i p T u z L xT):
  u<=0\/(1<=u/\2<=T/\3<=a/\2<=r+i/\1<=k+i):=by
 have pay:=h.pay.OY
 omega
lemma cVX(h:uba k r e w a H G c b v i p T u z L xT)(hv:v=1->2<=r):
  2*v<=r:=by
 have b:=h.q.hv.2
 have hi:=h.q.hi
 have hr:=h.q.hr
 by_cases a:v=1
 ·have d:=hv a;omega
 ·omega
lemma step(h:uba k r e w a H G c b v i p T u z L xT)(d:H<=G):
  G=H\/2*H<=G:=by
 have:=h.q.hH
 have:=h.bucket d
 omega
end uba
end
end
end jZ.jY
namespace jZ.jY
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
lemma moQ:aeO 32 ⟨49418186956,29640489420,-29692604089,15451326300,9270795820,-4918366499,-14215220104,0,3708318289,0,0,50000000000,100,0,0,0,0⟩:=by
 constructor
 intro k r e w a H c b v i p T u h f y hz V
 have A:=h.pay.OY.1
 have B:=h.bGs
 obtain⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.aCM;norm_num[ubJ] at f;simp only[jA.MS,jA.val,zero_mul,mul_zero,add_zero,zero_add]
 obtain⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz;change k-r+w=0\/H<=2*(k-r+w)\/2*(k-r+w)<=-H at V;rcases V with t|t|t;linarith only[f,h.q.hi,h.bi,h.q.hs,h.so,A,un,yn,h.q.hc,erz,t,B];linarith only[f,h.q.hi,h.bi,h.q.hs,h.so,A,un,yn,ay,h.q.hc,erz,az,t,B];linarith only[f,h.q.hi,h.bi,h.q.hs,h.so,A,un,yn,ay,h.q.hc,erz,az,t,B]
 intro k r e w a H G c b v i p T u h f y U z hw
 obtain⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.aCM;norm_num[ubJ] at f;simp only[jA.MS,jA.val,zero_mul,mul_zero,add_zero,zero_add];rcases ubV y (by have:=h.q.hH;omega) (0) with g|g;linarith only[f,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.q.hs,h.so,h.pay.OY.1,un,ue,h.q.hc,U,g];linarith only[f,h.q.hi,h.bi,h.q.he.2,h.q.hs,h.so,h.pay.OY.1,un,ue,h.q.hc,U,hw,g]
 intro k r e w a H G c b v i p T u h f y d
 have A:=h.pay.OY.1
 have B:=h.q.hi
 have D:=h.bi
 have F:=h.q.he.1
 have I:=h.q.hv.1
 have J:=h.so
 have K:=h.q.hc
 have M:=h.q.hp
 have N:=h.q.hs
 have Q:=h.q.he.2
 have R:=h.q.hH
 obtain⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.aCM;norm_num[ubJ] at f;simp only[jA.MS,jA.val,zero_mul,mul_zero,add_zero,zero_add]
 have U:=d.hi
 have z:=d.src
 obtain⟨lm,la,lb⟩:=h.amH d.toHigh53
 have hw:r+1<=w:=d.hw;rcases ubV y (by have:=R;omega) (2) with g|g;obtain j|j:=ubS M oQ 12;linarith only[f,B,h.b0,I,Q,J,A,un,K,U,d.eq,la,g,j];obtain n|n:=a2L a 1;obtain o|o:=acg a 2;rcases h.bucket U with s|⟨s,S⟩|⟨s,S⟩|⟨s,S⟩;obtain C|C:=acg e 0;obtain O|O:=a2L a 0;obtain x|x:=acg a 0;rcases ubV y (by have:=R;omega) (1) with P|P;linarith only[f,B,D,N,J,A,un,K,d.w5,lm,la,j,x,P];linarith only[f,B,D,F,J,A,un,cm,z,d.eq,j,s,x,P];obtain P|P:=ubS M oQ 13;linarith only[f,D,I,J,A,un,K,U,z,d.eq,g,C,x,P];linarith only[f,B,D,I,F,N,J,A,un,K,d.eq,g,o,P];obtain x|x:=ubS M oQ 13;linarith only[f,B,D,I,J,A,un,ya,K,U,d.eq,g,C,O,x];linarith only[f,B,D,I,F,N,J,A,un,K,d.eq,g,o,x];rcases ubV y (by have:=R;omega) (1) with O|O;linarith only[f,B,D,N,J,A,un,K,d.w5,lm,la,j,o,O];rcases h.alj with x|⟨x,wh,wi,wc,wj,wk⟩;linarith only[f,B,D,J,A,un,cm,d.eq,j,o,s,C,O,x]
 have wl:1<=e:=by have:=B;omega
 linarith only[f,B,D,J,A,un,K,d.w5,lm,la,g,j,C,wc];linarith only[f,B,D,N,J,A,un,yn,d.w5,lm,la,h.limit,h.bGs,j,S];linarith only[f,B,D,F,N,J,A,un,d.w5,lm,la,g,s,S];linarith only[f,B,D,F,N,J,A,un,K,cm,d.w5,lm,la,S];obtain s|s:=ubS M oQ 13;linarith only[f,B,D,I,Q,J,A,un,K,U,d.eq,g,o,s];linarith only[f,B,D,I,F,N,J,A,un,K,d.w5,g,s];obtain o|o:=ubS M oQ 13;linarith only[f,B,D,I,Q,J,A,un,ya,K,U,d.eq,g,n,o];linarith only[f,B,D,I,F,N,J,A,un,K,d.w5,g,o];rcases h.bucket U with j|⟨j,m⟩|⟨j,m⟩|⟨j,m⟩;rcases h.alj with n|⟨n,wa,wd,we,wf,wg⟩;obtain o|o:=a2L a 1;obtain s|s:=ubS M oQ 10;linarith only[f,D,Q,J,A,un,cm,d.w2,d.w5,lm,la,g,j,s];obtain C|C:=ubS M oQ 11;linarith only[f,D,F,A,un,cm,z,d.eq,d.w5,lm,g,j,n,C];linarith only[f,B,D,F,A,un,ay,cm,d.eq,d.w5,g,j,n,o,C];obtain s|s:=acg e 0;obtain C|C:=ubS M oQ 12;obtain O|O:=ubS M oQ 11;linarith only[f,D,A,un,ya,cm,z,d.w2,d.w5,lm,g,j,n,o,O];obtain x|x:=a2L a 2;linarith only[f,B,D,F,A,un,ay,cm,d.eq,d.w5,g,j,n,O,x]
 linarith only[f,D,A,un,ya,cm,z,d.eq,d.w5,g,j,n,s,C,x];obtain O|O:=ubS M oQ 22;obtain x|x:=a2L a 20;obtain P|P:=ubS M oQ 13;obtain W|W:=a2L a 4;obtain l|l:=acg a 8;linarith only[f,B,D,A,un,cm,z,d.eq,d.w5,g,j,n,C,l];linarith only[f,D,A,un,K,cm,z,d.eq,d.w5,g,n,s,P,l];linarith only[f,D,A,un,ya,cm,z,d.eq,d.w5,lm,g,j,n,P,W];obtain W|W:=a2L a 6;obtain l|l:=acg a 12;linarith only[f,B,D,A,un,cm,z,d.eq,d.w5,g,j,n,P,l];obtain m|m:=ubS M oQ 14;linarith only[f,D,F,A,un,cm,z,d.eq,d.w5,g,j,n,l,m];linarith only[f,D,F,J,A,un,cm,z,d.w5,g,j,n,m];obtain l|l:=ubS M oQ 14;linarith only[f,D,J,A,un,ya,cm,z,d.eq,d.w5,g,j,n,W,l];linarith only[f,B,D,J,A,un,cm,z,d.w5,g,j,n,l];linarith only[f,B,D,N,J,A,un,ya,K,cm,d.w5,lm,g,s,x];linarith only[f,B,D,F,N,J,A,un,cm,d.w5,lm,la,j,O];linarith only[f,D,A,un,ya,cm,z,d.w2,d.w5,lm,g,j,n,o,s]
 have wb:1<=e:=by have:=B;omega
 linarith only[f,B,D,A,un,cm,d.eq,d.w2,d.w5,g,j,n,wa,wb];linarith only[f,B,D,N,J,A,un,yn,d.w5,lm,la,h.limit,h.bGs,g,m];rcases ubV y (by have:=R;omega) (8) with n|n;obtain o|o:=ubS M oQ 31;linarith only[f,B,D,I,Q,J,A,un,d.w5,lm,la,j,m,o];linarith only[f,B,D,I,J,A,un,d.eq,d.w5,lm,la,m,n,o];linarith only[f,B,D,I,F,J,A,un,cm,d.w5,lm,la,m,n];linarith only[f,B,D,F,N,J,A,un,K,cm,d.w5,lm,la,g,m]
lemma nVs:aeO 32 ⟨3841928214,2115855192,-2345176817,1166506008,786092945,-990726757,-1115400716,246281655,278202680,0,0,50000000000,100,0,0,0,0⟩:=by
 constructor
 intro k r e w a H c b v i p T u h f o hz P
 have A:=h.pay.OY.1
 obtain⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.aCM;norm_num[ubJ] at f;simp only[jA.MS,jA.val,zero_mul,mul_zero,add_zero,zero_add]
 obtain⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz;change k-r+w=0\/H<=2*(k-r+w)\/2*(k-r+w)<=-H at P;rcases P with t|t|t;linarith only[f,h.q.hi,h.bi,h.q.hv.1,h.q.hs,h.so,A,ut,yn,h.q.hc,erz,t];linarith only[f,h.bi,h.q.hK,h.q.he.2,h.so,A,uk,ue,yn,ay,h.q.hc,erz,az,t];linarith only[f,h.bi,h.q.hK,h.q.he.2,h.so,A,uk,ue,yn,ay,h.q.hc,erz,az,t]
 intro k r e w a H G c b v i p T u h f o y ie hw
 have A:=h.pay.OY.1
 have B:=h.q.he.2
 have D:=h.q.hc
 have F:=h.q.hi
 have I:=h.bi
 have J:=h.so
 obtain⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.aCM;norm_num[ubJ] at f;simp only[jA.MS,jA.val,zero_mul,mul_zero,add_zero,zero_add];rcases ubV o (by have:=h.q.hH;omega) (0) with g|g;obtain l|l:=acg w (-1);linarith only[f,F,I,B,J,A,un,ue,yn,D,y,hw,g,l];rcases h.alj with s|⟨s,R,U,S,V,W⟩;obtain m|m:=acg w 0;rcases ubV o (by have:=h.q.hH;omega) (-1) with j|j;linarith only[f,F,I,B,h.q.hs,J,A,un,ue,yn,D,y,hw,j];linarith only[f,F,I,B,J,A,un,ue,yn,D,y,s,m,j];obtain j|j:=acg i 0;obtain z|z:=h.avm 0;linarith only[f,I,h.q.hv.1,B,J,A,ut,yn,D,y,g,m,j,z];linarith only[f,F,I,B,h.q.hs,J,A,ut,yn,D,y,hw,g,z];linarith only[f,I,h.q.hv.1,B,re,J,A,ut,yn,D,y,hw,g,j]
 have wa:1<=e:=by have:=F;omega
 linarith only[f,F,I,B,re,J,A,ue,yn,D,y,hw,g,S];linarith only[f,F,I,h.q.hv.2,B,J,A,un,ue,yn,D,y,hw,g]
 intro k r e w a H G c b v i p T u h f o d
 have A:=h.pay.OY.1
 have B:=h.q.hi
 have D:=h.q.he.2
 have F:=h.bi
 have I:=h.q.hv.1
 have J:=h.so
 have K:=h.q.hc
 have M:=h.q.hp
 have N:=h.alj
 have Q:=h.q.hH
 obtain⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.aCM;norm_num[ubJ] at f;simp only[jA.MS,jA.val,zero_mul,mul_zero,add_zero,zero_add]
 have y:=d.hi
 have ie:=d.src
 obtain⟨lm,la,lb⟩:=h.amH d.toHigh53
 have hw:r+1<=w:=d.hw;rcases ubV o (by have:=Q;omega) (2) with g|g;obtain l|l:=ubS M oQ 12;linarith only[f,h.b0,I,D,J,A,ut,yn,ay,K,y,d.eq,la,g,l];obtain s|s:=a2L a 1;obtain m|m:=acg a 2;rcases h.bucket y with j|⟨j,x⟩|⟨j,x⟩|⟨j,x⟩;obtain z|z:=acg e 0;obtain C|C:=a2L a 0;obtain O|O:=acg a 0;linarith only[f,B,F,I,J,A,ut,yn,cm,d.eq,la,g,l,j,O];obtain s8|s8:=ubS M oQ 13;linarith only[f,B,F,I,J,A,ut,yn,K,y,d.eq,g,z,O,s8];linarith only[f,B,F,I,J,A,ut,ay,K,d.eq,la,g,m,z,s8];linarith only[f,B,F,I,J,A,ut,ay,K,d.eq,la,g,l,z,C];rcases ubV o (by have:=Q;omega) (1) with C|C;linarith only[f,B,F,D,h.q.hs,A,ut,ay,K,d.w5,lm,la,l,m,C];rcases N with O|⟨O,wc,wi,wd,wj,wk⟩;linarith only[f,B,F,J,A,ut,ay,cm,d.eq,l,m,j,z,C,O]
 have wl:1<=e:=by have:=B;omega
 linarith only[f,B,F,J,A,ut,ay,K,d.w5,lm,la,g,l,wc,wd];linarith only[f,B,F,D,A,ut,ue,ay,d.w5,lm,la,g,l,m,x];linarith only[f,B,F,D,h.q.hs,A,ut,ay,d.w5,lm,la,g,m,j,x];linarith only[f,B,F,D,A,ut,ue,ay,cm,d.w5,lm,la,g,l,m,x];obtain j|j:=ubS M oQ 13;linarith only[f,B,F,I,D,J,A,ut,ay,K,y,d.eq,g,m,j];linarith only[f,B,F,I,D,h.q.hs,J,A,ut,ay,K,d.eq,la,g,j];linarith only[f,B,F,I,D,J,A,ut,ay,K,d.eq,la,g,l,s];rcases h.bucket y with l|⟨l,n⟩|⟨l,n⟩|⟨l,n⟩;rcases N with s|⟨s,R,U,S,V,W⟩;obtain m|m:=a2L a 1;obtain j|j:=ubS M oQ 10;linarith only[f,F,h.q.hv.2,D,A,ut,yn,cm,d.eq,d.w2,d.w5,lm,g,l,j];linarith only[f,B,F,A,ut,yn,ay,cm,d.eq,d.w5,lm,g,l,s,j];linarith only[f,F,h.q.hv.2,D,J,A,ut,cm,d.w2,d.w5,g,l,s,m]
 have wa:1<=e:=by have:=B;omega
 linarith only[f,B,F,D,A,ut,ay,cm,d.eq,d.w2,d.w5,g,l,s,R];linarith only[f,B,F,D,J,A,ut,uv,ue,ay,d.w5,lm,la,g,n];rcases ubV o (by have:=Q;omega) (8) with s|s;obtain m|m:=ubS M oQ 31;linarith only[f,B,F,D,A,ut,yn,ay,d.w2,d.w5,lm,la,l,n,m];rcases N with j|⟨j,x,we,wb,wf,wg⟩;obtain z|z:=a2L a 0;obtain C|C:=acg e 0;linarith only[f,B,F,J,A,ut,yn,d.eq,d.w5,lm,la,n,s,m,C];rcases ubV o (by have:=Q;omega) (7) with O|O;linarith only[f,B,F,I,D,J,A,ut,ay,d.w5,lm,la,n,m,O];linarith only[f,B,F,J,A,ut,ay,cm,d.eq,l,m,j,z,C,O];linarith only[f,B,F,I,D,J,A,ut,ya,d.eq,lm,l,n,s,z]
 have wh:1<=e:=by have:=B;omega
 linarith only[f,B,F,A,ut,ay,d.eq,d.w2,d.w5,la,n,s,m,x,wb];linarith only[f,B,F,D,J,A,ut,uv,ay,cm,d.w5,lm,la,n,s];linarith only[f,B,F,D,J,A,ut,uv,ue,ay,cm,d.w5,lm,la,n]
