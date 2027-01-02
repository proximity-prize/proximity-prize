import ProximityPrize.SubmissionBinaryLower.PackOfFourthMoveCharge47
import ProximityPrize.SubmissionBinaryLower.PDCNative47
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower.jZ.jY
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
open Gj.KO
def ubM:Spec:=⟨-15,0,0,-11,-9,-10,-2,30,-10,-3,0,-13,-2,-3,-12,-15,-6,false,6,5⟩
variable {m b ν y z H G L h K r w a i:ℤ}
lemma drQ(e:utW m z b ν y)(j:min 0 b<=ν):
  utW m z b (min 0 b) y:=by
 obtain⟨a,b0,c,d⟩:=e
 refine⟨a,b0,fun h=> ?_,fun h=>by have:=d h;omega⟩
 obtain⟨l,r,s,t,u,v,w,f,g,_⟩:=c h
 exact⟨l,r,s,t,u,v,w,f,g,by omega⟩
lemma diQ(e:1<=m)(f:0<=b)(g:0<=ν)
  (p:utW m z b ν y):Info ubM m b ν y z:=by
 obtain⟨_,_,simple,multi⟩:=p
 have a:2<=m -> -6+5*ν<=y:=by intro h;have:=multi h;omega
 have c:-15<=y:=by
  rcases eq_or_lt_of_le e with h|h
  ·have:=(simple h.symm).1;omega
  ·have:=a (by omega);omega
 constructor<;>(try simp only[ubM])<;>try omega
 all_goals try exact Or.inl trivial
 all_goals
  intro h
  obtain⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,hZ⟩:=simple h
  first | omega | (intro d;exact⟨h7 d,trivial⟩)
def udL(H t L b a:ℤ):Prop:=
 (t=0/\0<=L/\0<=b/\0<=a)\/(H<=4*t/\-9*(4*t)<=a)\/((4*t= -H\/4*t<=-2*H)/\11*(4*t)<=a)
lemma eiu(t:ℤ)(e:16<=H)(w:0<=z)(k:H∣z)(r:H*b=4*(z+t))
  (f:b%2=0->0<=L)(j:4∣b->0<=h)
  (p:utW (0/H) (z/H) b (min 0 b) y):udL H t L (H*h) (H*y):=by
 obtain⟨s,rfl⟩:=k
 have u:0<=s:=by by_contra! h;nlinarith
 rw[Int.zero_ediv,Int.mul_ediv_cancel_left s (by omega:H≠0)] at p
 let v:=b-4*s
 have c:H*v=4*t:=by unfold v;linarith
 have a:min (-9*v) (11*v)<=y:=by
  by_cases h:s=0
  ·subst s
   have:=p.1 rfl rfl
   unfold v
   split at this<;>omega
  have q:=p.2.1 rfl (by omega)
  unfold v
  omega
 rcases(show v=0\/1<=v\/v<=-1 by omega) with x|x|x
 ·have g:4∣b:=⟨s,by unfold v at x;omega⟩
  have l:=f (by omega)
  have m:=j g
  have n:0<=y:=by rw[x] at a;norm_num at a;omega
  rw[x,mul_zero] at c
  exact .inl ⟨by omega,l,mul_nonneg (by omega) m,mul_nonneg (by omega) n⟩
 ·have a:-9*v<=y:=by omega
  exact .inr (.inl ⟨by nlinarith only[e,c,x],by nlinarith only[e,a,c]⟩)
 ·have a:11*v<=y:=by omega
  have d:4*t= -H\/4*t<=-2*H:=by
   by_cases o:v= -1
   ·left;rw[o] at c;omega
   right;nlinarith only[c,e,(show v<=-2 by omega)]
  exact .inr (.inr ⟨d,by nlinarith only[e,a,c]⟩)
def cd3(H t a:ℤ):Prop:=
 (4*t<=-H/\11*(4*t)-15*H<=a)\/(0<=4*t/\-15*H<=a)
lemma eBA{t:ℤ}(a:16<=H)(c:H*b=4*t)
  (e:1<=m)(p:utW m z b (min 0 b) y):cd3 H t (H*y):=by
 have h:-15+11*min 0 b<=y:=by
  rcases eq_or_lt_of_le e with h|h
  ·have:=(p.2.2.1 h.symm).1;omega
  have:=p.2.2.2 (by omega);omega
 by_cases f:b<=-1
 ·have d:-15+11*b<=y:=by omega
  exact .inl ⟨by nlinarith only[a,c,f],by nlinarith only[a,c,d]⟩
 ·have d:-15<=y:=by omega
  exact .inr ⟨by nlinarith only[a,c,show 0<=b by omega],by nlinarith only[a,d]⟩
end ProximityPrize.SubmissionBinaryLower.jZ.jY
namespace ProximityPrize.SubmissionBinaryLower.jZ
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000
open jY
open ubl lY Fl ubQ
open ufC
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
private lemma aYY{a:oY}{n:TerminalPointNumbers}
  (c:aaH a n)(b:a.RO=1):
  n.finalSource=(if 0< n.secondNumerator then 1 else 0):=by
 apply c.originY1
 cases a<;>simp[oY.RO,oY.isNode] at b ⊢
private lemma upl{H G c:ℤ}(a:16<=H)(d:H∣G)
  (b:c=G-H*((G/H)%2))(e:4*H<=G):4*H<=c:=by
 obtain⟨m,rfl⟩:=d
 rw[Int.mul_ediv_cancel_left m (by omega:H≠0)] at b
 have g:4<=m:=by by_contra! h;nlinarith only[h,e,a]
 have f:4<=m-m%2:=by omega
 nlinarith only[f,a,b]
private lemma upj{H b t:ℤ}(a:16<=H)(d:H*b=4*t)
  (e:4*t<=15*H):4*t<=14*H\/4*t=15*H:=by
 by_cases c:b<=14
 ·left;nlinarith only[c,a,d]
 right
 nlinarith only[e,d,a,c]
private lemma uzl{a:oY}{n:TerminalPointNumbers}
  (b:aaH a n)(e:n.secondNumerator=0)(r:n.finalSource=1):
  n.secondNumerator-n.firstDirection<2*n.terminalDenominator+n.finalSource:=by
 obtain⟨wf,hr,src,hw,_,_⟩:=ul6 b e
 have p:=b.first_numerator_nonneg
 have q:=b.cross_polynomial_nonneg
 have u:=b.wronskian
 have l:=b.D_eq
 have o:=b.second_factor
 have m:=b.umD
 have s:a.qW=0:=by
  have f:a.qW=0\/a.qW=1:=by cases a<;>decide
  rcases f with h|h
  ·exact h
  exact(by have:=src h;omega)
 have d:=b.amv
 have t:=b.Di
 have c:=b.aJQ
 have g:=b.middle_plane
 have j:=b.middle_lower
 have k:=b.effective_pole_nonneg
 unfold TerminalPointNumbers.HG TerminalPointNumbers.GP at g
 omega
namespace jY
structure fSq (t:ℤ)(d:Spec)(P:Weight):Prop where
 zero:∀ {K r w e v i a H c L xT yT b z:ℤ},ahX K r w e v i a H 0 c L xT ->
  ufo t H->0<=b->b<=i->4*v-3*i+b<=2*K-w->(i=1->e=0)->0<=z->(t= -512->z=0) ->
  H%16=0->w<=r+i->(e=1->w< r)->(w<0 -> -w<=K)->(v=1->e=0/\2<=r/\w<=0/\(w<0->1-w<=K)) ->
  udL H (K-r+w) L xT yT->0<=P.afy K r w 0 e c L xT yT z v i b 0
 HZ:∀ {K r w G e v i a H c L xT yT b z:ℤ},ahX K r w e v i a H G c L xT ->
  ufo t H->0<=b->b<=i->4*v-3*i+b<=2*K-w->(i=1->e=1)->(v=1->e=1)->0<=z->16∣H->H<=G->w<=r ->
  (2*G-i<=r\/2*G+a<=w+r) ->
  (4*(K-r+w)<=H\/(4*(K-r+w)=2*H/\0<=L)\/3*H<=4*(K-r+w)) ->
  (K-r+w<0->a+2*G<=K+2*w\/2*G+r-i<=2*K+2*w) ->
  cd3 H (K-r+w) yT ->
  0<=P.afy K r w G e c L xT yT z v i b e
 KI:∀ {K r w G e v i a H c L xT yT b z:ℤ},ahX K r w e v i a H G c L xT ->
  ufo t H->0<=b->b<=i->4*v-3*i+b<=2*K-w->(i=1->e=1)->0<=z ->
  (G=H\/(G=2*H/\c=G)\/(3*H<=G/\2*G<=3*c)) ->
  K=r-w->3*w<=2*r+3*i-4*v->(16∣H/\(v=1->2<=r/\e=1))->0<=L -> -H<=xT ->
  aqf d G H a r w i L xT yT->0<=P.afy K r w G e c L xT yT z v i b e
 main:∀ {K r w G e v i a H c L xT yT b z:ℤ},ahX K r w e v i a H G c L xT ->
  ufo t H->0<=b->b<=i->4*v-3*i+b<=2*K-w->(i=1->e=1)->(v=1->e=1)->0<=z ->
  (G=H\/(G=2*H/\c=G)\/(G=3*H/\2*G<=3*c)\/(4*H<=G/\4*H<=c/\G-H<=c)) ->
  r< w->w=2*G+a-r->w<=2*r+i-4*v->5*w<=4*G+4*r-2*e+5*i+2 ->
  (2*H<=G->d.Tj*H<=yT) ->
  (G=2*H->4*(K-r+w)<=9*H\/(4*(K-r+w)=10*H/\0<=L)\/11*H<=4*(K-r+w)) ->
  (G=3*H->(4*(K-r+w)<=15*H/\(4*(K-r+w)<=14*H\/4*(K-r+w)=15*H))\/(4*(K-r+w)=16*H/\0<=L/\-H<=xT)\/17*H<=4*(K-r+w)) ->
  (G=H->ase d H (K-r+w) L xT yT) ->
  (G=H->7*H<=4*(K-r+w)->(4*(K-r+w)=7*H/\-9*H<=yT)\/8*H<=4*(K-r+w)) ->
  0<=P.afy K r w G e c L xT yT z v i b e
structure cRc (t:ℤ)(d:Spec)(P:Weight)(Q:ℤ):Prop where
 zero:∀ {K r w e v i a H c L xT yT b z:ℤ},ahX K r w e v i a H 0 c L xT ->
  ufo t H->0<=b->b<=i->4*v-3*i+b<=2*K-w->(i=1->e=0)->0<=z->(t= -512->z=0) ->
  H%16=0->w<=r+i->(e=1->w< r)->(w<0 -> -w<=K)->(v=1->e=0/\2<=r/\w<=0/\(w<0->1-w<=K)) ->
  udL H (K-r+w) L xT yT -> ∀ρ:ℤ,0<=ρ->(8*K-4*w-34-31*i<=ρ/\(P.C+20*Q<=P.B->0<8*K-4*w-34-31*i->5*(8*K-4*w-34-31*i)-40*r+66<=3*ρ))->0<=P.afy K r w 0 e c L xT yT z v i b 0+Q*ρ
 HZ:∀ {K r w G e v i a H c L xT yT b z:ℤ},ahX K r w e v i a H G c L xT ->
  ufo t H->0<=b->b<=i->4*v-3*i+b<=2*K-w->(i=1->e=1)->(v=1->e=1)->0<=z->16∣H->H<=G->w<=r ->
  (2*G-i<=r\/2*G+a<=w+r) ->
  (4*(K-r+w)<=H\/(4*(K-r+w)=2*H/\0<=L)\/3*H<=4*(K-r+w)) ->
  (K-r+w<0->a+2*G<=K+2*w\/2*G+r-i<=2*K+2*w) ->
  cd3 H (K-r+w) yT ->
  0<=P.afy K r w G e c L xT yT z v i b e
 KI:∀ {K r w G e v i a H c L xT yT b z:ℤ},ahX K r w e v i a H G c L xT ->
  ufo t H->0<=b->b<=i->4*v-3*i+b<=2*K-w->(i=1->e=1)->0<=z ->
  (G=H\/(G=2*H/\c=G)\/(3*H<=G/\2*G<=3*c)) ->
  K=r-w->3*w<=2*r+3*i-4*v->(16∣H/\(v=1->2<=r/\e=1))->0<=L -> -H<=xT ->
  aqf d G H a r w i L xT yT->0<=P.afy K r w G e c L xT yT z v i b e
 main:∀ {K r w G e v i a H c L xT yT b z:ℤ},ahX K r w e v i a H G c L xT ->
  ufo t H->0<=b->b<=i->4*v-3*i+b<=2*K-w->(i=1->e=1)->(v=1->e=1)->0<=z ->
  (G=H\/(G=2*H/\c=G)\/(G=3*H/\2*G<=3*c)\/(4*H<=G/\4*H<=c/\G-H<=c)) ->
  r< w->w=2*G+a-r->w<=2*r+i-4*v->5*w<=4*G+4*r-2*e+5*i+2 ->
  (2*H<=G->d.Tj*H<=yT) ->
  (G=2*H->4*(K-r+w)<=9*H\/(4*(K-r+w)=10*H/\0<=L)\/11*H<=4*(K-r+w)) ->
  (G=3*H->(4*(K-r+w)<=15*H/\(4*(K-r+w)<=14*H\/4*(K-r+w)=15*H))\/(4*(K-r+w)=16*H/\0<=L/\-H<=xT)\/17*H<=4*(K-r+w)) ->
  (G=H->ase d H (K-r+w) L xT yT) ->
  (G=H->7*H<=4*(K-r+w)->(4*(K-r+w)=7*H/\-9*H<=yT)\/8*H<=4*(K-r+w)) ->
  ∀ρ:ℤ,0<=ρ->8*K-4*w-34-31*i<=ρ->0<=P.afy K r w G e c L xT yT z v i b e+Q*ρ
lemma fSq.cAj{t:ℤ}{d:Spec}{P:Weight}(v:fSq t d P):cRc t d P 0:=by
 refine⟨?_,v.HZ,v.KI,?_⟩
 ·intro K r w e E i a H c L J S b z q n h j o f m l A y k x s g ρ _ _
  simpa using v.zero q n h j o f m l A y k x s g
 ·intro K r w G e E i a H c L J S b z q n h j o f C m p B I D M N O Q R u ρ _ _
  simpa using v.main q n h j o f C m p B I D M N O Q R u
end jY
lemma jY.lhR{g:oY}{n:TerminalPointNumbers}
  (d:aaH g n)
  (j:ℕ)(hj:4<=j)
  (b Λ h c:ℤ)(t:ℤ)(E:ℤ)(V:ℤ)
  (S:ℤ)(P:Weight)(wb:P.V=0)(Q:ℤ)(qp:0<=Q)(D:cRc t ubM P Q)
  (l:ufo t ((2^j:ℕ):ℤ))(s:0<=E)(u:E<=g.qW)
  (so:4*g.RO-3*g.qW+E<=n.resultantDirection)
  (wu:t= -512->n.secondDenominator=0):
  let H:ℤ:=((2^j:ℕ):ℤ)
  let r:=2*n.terminalDenominator+n.finalSource
  let w:=n.secondNumerator-n.firstDirection
  let δ:=g.qW
  let v:=g.RO
  let G:=n.secondNumerator
  let K:=n.determinantRoot
  let e:=n.finalSource
  (0< G->K-r+w<0->n.leading+2*G<=K+2*w\/2*G+r-δ<=2*K+2*w) ->
  H∣G->H∣n.secondDenominator ->
  c=G-H*((G/H) % 2) ->
  H*b=4*(n.secondDenominator+K-r+w) ->
  -H<=Λ->(b % 2=0->0<=Λ) ->
  -2<=h->(G=0->4∣b->0<=h)->(4∣b -> -1<=h) ->
  (G=H->0<b->b % 4=1->0<=h) ->
  Gj.KO.utW (G/H) (n.secondDenominator/H) b (min 0 b) S ->
  (0<G->0<n.leading+2*G-w-r->0<G+n.firstDenominator-n.crossPolynomial ->
   b=0/\∃ ν:ℤ,0<ν /\
    4*min (n.leading+2*G-w-r) (G+n.firstDenominator-n.crossPolynomial)<=H*ν /\
    H*(ν-ν % 2)<=Λ/\ν-2<=h/\(4<=ν->3<=h) /\
    Gj.KO.utW (G/H) (n.secondDenominator/H) b ν S) ->
  ∀ρ:ℤ,0<=ρ->(8*K-4*w-34-31*δ<=ρ/\(P.C+20*Q<=P.B->0<8*K-4*w-34-31*δ->5*(8*K-4*w-34-31*δ)-40*r+66<=3*ρ)) ->
  0<=P.score K r w G e c Λ (H*h) (H*V) n.secondDenominator v δ E (if 0< G then e else 0) (H*S)+Q*ρ:=by
 intro H r w δ v G K e we k F hc hb hL o hh wp R wq f U ρ qn qh
 let wk:=ubM
 let τ:=S
 have eq:P.score K r w G e c Λ (H*h) (H*V) n.secondDenominator v δ E
   (if 0< G then e else 0) (H*S)=P.afy K r w G e c Λ (H*h) (H*τ)
   n.secondDenominator v δ E (if 0< G then e else 0):=by
  unfold Weight.score Weight.afy τ
  rw[wb]
  ring
 rw[eq]
 obtain⟨hH,Cl,_,_⟩:=ayb j hj
 obtain⟨hc0,hGcase,hG2⟩:=unj H G c hH d.second_numerator_nonneg k hc
 obtain⟨hr,_,hK,hs,aCN,he1,hi,hv,hv1,src⟩:=uod d
 have he:e=0\/e=1:=d.second_source_simple
 have T:0<=δ:=by clear*-hi;omega
 have hz:0<=n.secondDenominator:=d.second_denominator_nonneg
 have hX:-2*H<=H*h:=by nlinarith only[hH,hh]
 have wg:0<=r:=by
  by_cases h:n.secondNumerator=0
  ·exact(ul6 d h).2.1
  have O:0<n.secondNumerator:=by have:=d.second_numerator_nonneg;clear*-this h;omega
  by_cases hd:n.secondNumerator<=n.crossPolynomial
  ·have:=(unb d O hd).2.1
   clear*-this O hi;omega
  exact(ukb d O (lt_of_not_ge hd)).2.2.1
 have wv:v+δ<=1:=by
  by_cases h:v=1
  ·have:=(hv1 h).1;clear*-this h;omega
  clear*-h hv hi;omega
 have q:ahX K r w e v δ n.leading H G c Λ (H*h):=
  ⟨hH,hc0,hL,hX,by clear*-he;omega,T,by clear*-hv wv;omega,wg,d.leading_nonneg,hK,hs,
   fun h=>⟨(hv1 h).2.1,(hv1 h).2.2.1,(hv1 h).2.2.2.1⟩,
   fun h=>by
    rcases he with I|I
    ·rw[I];exact wg
    rw[I];exact he1 h I,
   by unfold r e;clear*-hj;omega⟩
 have A:4*v-3*δ+E<=2*K-w:=by
  unfold v δ K w
  linarith only[so,d.S_eq,d.det_eq]
 rcases hGcase with h0|hg
 ·obtain⟨_,_,src0,z,hn,hv3⟩:=ul6 d h0
  rw[h0] at q f ⊢
  rw[ite_eq_right (lt_irrefl (0:ℤ))]
  have zz:=eiu (K-r+w) hH hz F
   (by linarith only[hb]) o (wp h0) f
  have wa:H%16=0:=Int.emod_eq_zero_of_dvd Cl
  have p:v=1->e=0:=by
   intro i
   have J:=aYY d i
   change n.secondNumerator=0 at h0
   rw[h0] at J
   simpa [e] using J
  exact D.zero q l s u A src0 hz wu wa z (uzl d h0) hn (fun h=>⟨p h,hv3 h⟩) zz ρ qn qh
 have m:0<G:=by clear*-hH hg;omega
 have zz:n.secondDenominator=0:=by rcases d.coprime_second with h|h<;>clear*-h m<;>omega
 have x:H<=G:=by clear*-hH hg;omega
 have mg:1<=G/H:=(Int.le_ediv_iff_mul_le (by omega:0< H)).mpr (by rw[one_mul];exact x)
 have hm:=upk hH k hc x
 rw[ite_eq_left m]
 have N:=src m
 have L:v=1->e=1:=by
  intro i
  have J:=aYY d i
  change 0< n.secondNumerator at m
  rw[ite_eq_left m] at J
  exact J
 have HZ:w<=r->(2*G-δ<=r\/2*G+n.leading<=w+r) ->
   0<=P.afy K r w G e c Λ (H*h) (H*τ) n.secondDenominator v δ E e:=by
  intro z ca
  have py:=uqu (K:=K) (r:=r) (w:=w) hH (by linarith only[hb,zz]) o
  exact D.HZ q l s u A N L hz Cl x z ca py (we m)
   (eBA hH (by linarith only[hb,zz]) mg f)
 by_cases wd:n.secondNumerator<=n.crossPolynomial
 ·obtain⟨_,h2g,z⟩:=unb d m wd
  exact add_nonneg (HZ z (Or.inl h2g)) (mul_nonneg qp qn)
 obtain⟨_,hθ,_,hLs,hv3⟩:=ukb d m (lt_of_not_ge wd)
 by_cases M:0<n.leading+2*G-w-r
 ·obtain⟨hb0,ν,hν,hMin,hΛ,i,hx4,two⟩:=U m M hLs
  have y:K=r-w:=by rw[hb0,zz] at hb;linarith only[hb]
  have wn:3*w<=2*r+3*δ-4*v:=by
   rcases hv with h|h
   ·by_cases wf:2*w>r+2*δ
    ·linarith only[aCN wf,hθ,y,h]
    linarith only[wf,y,hK,T,h]
   have:=(hv1 h).2.2.1
   linarith only[this,h,y,T]
  have wj:4*(n.leading+2*G-w-r)<=H*ν\/4*G-2*(r+δ)<=H*ν:=by
   have:=d.first_denominator_nonneg
   have:=d.uiX
   rcases min_cases (n.leading+2*G-w-r) (G+n.firstDenominator-n.crossPolynomial) with h|h
   ·rw[h.1] at hMin
    exact Or.inl hMin
   rw[h.1] at hMin
   right
   linarith only[d.uiX,d.first_denominator_nonneg,hr,hMin]
  have wr:0<=Λ:=o (by rw[hb0];decide)
  have ws:-H<=H*h:=by nlinarith only[hH,R (by rw[hb0];exact dvd_zero 4)]
  have wo:G=H\/(G=2*H/\c=G)\/(3*H<=G/\2*G<=3*c):=by
   rcases hm with a|a|a|a
   ·exact .inl a
   ·exact .inr (.inl a)
   ·exact .inr (.inr ⟨le_of_eq a.1.symm,a.2⟩)
   ·exact .inr (.inr ⟨by clear*-a hH;omega,by clear*-a hH;omega⟩)
  have nw:=aNd hH k hg (diQ mg (by omega) hν.le two) hb0 hν wj hΛ i hx4
  have p:v=1->e=1:=by
   intro i
   have J:=aYY d i
   change 0< n.secondNumerator at m
   rw[ite_eq_left m] at J
   exact J
  exact add_nonneg (D.KI q l s u A N hz wo y wn ⟨Cl,fun h=>⟨hv3 h,p h⟩⟩ wr ws nw) (mul_nonneg qp qn)
 by_cases z:w<=r
 ·exact add_nonneg (HZ z (Or.inr (by clear*-M;omega))) (mul_nonneg qp qn)
 obtain⟨_,_,_,_,hcase⟩:=uwK d (by clear*-hH x;omega) (lt_of_not_ge z)
 rcases hcase with ⟨ww,_,wm,_,h5,_⟩|wl
 ·have W:H*b=4*(K-r+w):=by linarith only[zz,hb]
  have wi:r<w:=lt_of_not_ge z
  have wh:0<=K-r+w:=by clear*-wi hK hi;omega
  have tm:=uve hH W o R
  have bt:0<=b:=by by_contra! I;nlinarith only[W,wh,I,hH]
  have lp:=diQ mg bt (by omega) f
  rw[min_eq_left bt] at lp
  have m2:2*H<=G->wk.Tj*H<=H*τ:=by
   intro mg
   have mt:2<=G/H:=(Int.le_ediv_iff_mul_le (by clear*-hH;omega:0< H)).mpr mg
   nlinarith only[lp.mult mt bt,hH]
  have ch:G-H<=c:=by
   have m0:(G/H)%2<=1:=by clear*-hH;omega
   nlinarith only[hc,hH,m0]
  have wt:G=H\/(G=2*H/\c=G)\/(G=3*H/\2*G<=3*c)\/(4*H<=G/\4*H<=c/\G-H<=c):=by
   rcases hm with a|a|a|a
   ·exact .inl a
   ·exact .inr (.inl a)
   ·exact .inr (.inr (.inl a))
   ·exact .inr (.inr (.inr ⟨a.1,upl hH k hc a.1,ch⟩))
  refine D.main q l s u A N L hz wt wi ww wm h5 m2 (fun _=>tm.1)
   (fun _=>tm.2.imp (fun le=>⟨le,upj hH W le⟩) id)
   (fun hq=>a2j hH W wh o R (wq hq) lp hq) ?_ ρ qn qh.1
  intro hq wc
  have bg:7<=b:=by by_contra! I;nlinarith only[W,I,hH,wc]
  rcases eq_or_lt_of_le bg with b7|b8
  ·have hp:G/H=1:=by rw[hq,Int.ediv_self (by omega:H≠0)]
   have py:=(f.2.2.1 hp).2.2.2.2.2.2.2.2.1 b7.symm
   exact .inl ⟨by rw[<-b7] at W;omega,by nlinarith only[hH,py]⟩
  exact .inr (by nlinarith only[W,hH,show 8<=b by omega])
 exact False.elim (M wl.2.2.2.2.2.1)
