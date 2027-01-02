import ProximityPrize.SubmissionBinaryLower.PayD53
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.jZ
set_option maxHeartbeats 3200000
set_option maxRecDepth 6300
open jY
open ubl lY Fl ubQ
open ufC
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
namespace jY
section
structure cvq (t:ℤ)(d:Spec)(P:Weight)(Q:ℤ):Prop where
 zero:∀ {K r w e v i a H c L xT yT b z:ℤ},ahX K r w e v i a H 0 c L xT ->
  ufo t H->0<=b->b<=i->4*v-3*i+b<=2*K-w->(i=1->e=0)->0<=z->(t= -512->z=0) ->
  H%16=0->w<=r+i->(e=1->w< r)->(w<0 -> -w<=K)->(v=1->e=0/\2<=r/\w<=0/\(w<0->1-w<=K)) ->
  aS9 H (K-r+w) L xT yT -> ∀ρ:ℤ,0<=ρ->8*K-4*w-34-31*i<=ρ->0<=P.afy K r w 0 e c L xT yT z v i b 0+Q*ρ
 HZ:∀ {K r w G e v i a H c L xT yT b z:ℤ},ahX K r w e v i a H G c L xT ->
  ufo t H->0<=b->b<=i->4*v-3*i+b<=2*K-w->(i=1->e=1)->(v=1->e=1)->0<=z->16∣H->H<=G->(G=H\/2*H<=G)->w<=r ->
  (2*G-i<=r\/2*G+a<=w+r) ->
  (4*(K-r+w)<=H\/(4*(K-r+w)=2*H/\0<=L)\/3*H<=4*(K-r+w)) ->
  bt7 H (K-r+w) yT ->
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
  (G=H->7*H<=4*(K-r+w)->(4*(K-r+w)=7*H/\-8*H<=yT)\/8*H<=4*(K-r+w)) ->
  ∀ρ:ℤ,0<=ρ->8*K-4*w-34-31*i<=ρ->0<=P.afy K r w G e c L xT yT z v i b e+Q*ρ
lemma exN.jmk{t:ℤ}{d:Spec}{P:Weight}(v:exN t d P):cvq t d P 0:=by
 refine⟨?_,v.HZ,v.KI,?_⟩
 ·intro K r w e D i a H c L I S b z q n h j o f m l y x k u s g ρ _ _
  simpa using v.zero q n h j o f m l y x k u s g
 ·intro K r w G e D i a H c L I S b z q n h j o f B m p A E C J M N O Q R ρ _ _
  simpa using v.main q n h j o f B m p A E C J M N O Q R
end
section
structure bsp (K r w a v i u ρ:ℤ):Prop where
 pos:0<=ρ
 floor:8*K-4*w-34-31*i<=ρ
 OZ:5*(8*K-4*w-34-31*i)-40*r<=3*ρ
 large:0<8*K-4*w-34-31*i->5*(8*K-4*w-34-31*i)-40*r+66<=3*ρ
 OY:u=0\/(u=1/\v=0/\3<=a/\1<=K+i/\2<=r+i)
structure b0W (t:ℤ)(d:Spec)(P:Weight)(Q:ℤ):Prop where
 zero:∀ {K r w e v i a H c L xT yT b z:ℤ},ahX K r w e v i a H 0 c L xT ->
  ufo t H->0<=b->b<=i->4*v-3*i+b<=2*K-w->(i=1->e=0)->0<=z->(t= -512->z=0) ->
  H%16=0->w<=r+i->(e=1->w< r)->(w<0 -> -w<=K)->(v=1->e=0/\2<=r/\w<=0/\(w<0->1-w<=K)) ->
  aS9 H (K-r+w) L xT yT ->
  ∀u ρ:ℤ,bsp K r w a v i u ρ->(P.B-P.C-4*Q)*u<=P.afy K r w 0 e c L xT yT z v i b 0+Q*ρ
 HZ:∀ {K r w G e v i a H c L xT yT b z:ℤ},ahX K r w e v i a H G c L xT ->
  ufo t H->0<=b->b<=i->4*v-3*i+b<=2*K-w->(i=1->e=1)->(v=1->e=1)->0<=z->16∣H->H<=G->(G=H\/2*H<=G)->w<=r ->
  (2*G-i<=r\/2*G+a<=w+r) ->
  (4*(K-r+w)<=H\/(4*(K-r+w)=2*H/\0<=L)\/3*H<=4*(K-r+w)) ->
  bt7 H (K-r+w) yT ->
  ∀u ρ:ℤ,bsp K r w a v i u ρ->(P.B-P.C-4*Q)*u<=P.afy K r w G e c L xT yT z v i b e+Q*ρ
 KI:∀ {K r w G e v i a H c L xT yT b z:ℤ},ahX K r w e v i a H G c L xT ->
  ufo t H->0<=b->b<=i->4*v-3*i+b<=2*K-w->(i=1->e=1)->0<=z ->
  (G=H\/(G=2*H/\c=G)\/(3*H<=G/\2*G<=3*c)) ->
  K=r-w->3*w<=2*r+3*i-4*v->(16∣H/\(v=1->2<=r/\e=1))->0<=L -> -H<=xT ->
  aqf d G H a r w i L xT yT -> ∀u ρ:ℤ,bsp K r w a v i u ρ->(P.B-P.C-4*Q)*u<=P.afy K r w G e c L xT yT z v i b e+Q*ρ
 main:∀ {K r w G e v i a H c L xT yT b z:ℤ},ahX K r w e v i a H G c L xT ->
  ufo t H->0<=b->b<=i->4*v-3*i+b<=2*K-w->(i=1->e=1)->(v=1->e=1)->0<=z ->
  (G=H\/(G=2*H/\c=G)\/(G=3*H/\2*G<=3*c)\/(4*H<=G/\4*H<=c/\G-H<=c)) ->
  r< w->w=2*G+a-r->w<=2*r+i-4*v->5*w<=4*G+4*r-2*e+5*i+2 ->
  (2*H<=G->d.Tj*H<=yT) ->
  (G=2*H->4*(K-r+w)<=9*H\/(4*(K-r+w)=10*H/\0<=L)\/11*H<=4*(K-r+w)) ->
  (G=3*H->(4*(K-r+w)<=15*H/\(4*(K-r+w)<=14*H\/4*(K-r+w)=15*H))\/(4*(K-r+w)=16*H/\0<=L/\-H<=xT)\/17*H<=4*(K-r+w)) ->
  (G=H->ase d H (K-r+w) L xT yT) ->
  (G=H->7*H<=4*(K-r+w)->(4*(K-r+w)=7*H/\-8*H<=yT)\/8*H<=4*(K-r+w)) ->
  ∀u ρ:ℤ,bsp K r w a v i u ρ->(P.B-P.C-4*Q)*u<=P.afy K r w G e c L xT yT z v i b e+Q*ρ
end
end jY
end ProximityPrize.SubmissionBinaryLower.jZ
namespace ProximityPrize.SubmissionBinaryLower.jZ
set_option maxHeartbeats 3200000
set_option maxRecDepth 6300
open jY
open ubl lY Fl ubQ
open ufC
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
section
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
lemma jY.lhM{g:oY}{n:TerminalPointNumbers}
  (d:aaH g n)
  (j:ℕ)(hj:4<=j)
  (b Λ h c:ℤ)(t:ℤ)(I:ℤ)(V:ℤ)
  (S:ℤ)(P:Weight)(wc:P.V=0)(Q:ℤ)(qp:0<=Q)(E:b0W t ubL P Q)
  (l:ufo t ((2^j:ℕ):ℤ))(u:0<=I)(x:I<=g.qW)
  (so:4*g.RO-3*g.qW+I<=n.resultantDirection)
  (wu:t= -512->n.secondDenominator=0):
  let H:ℤ:=((2^j:ℕ):ℤ)
  let r:=2*n.terminalDenominator+n.finalSource
  let w:=n.secondNumerator-n.firstDirection
  let δ:=g.qW
  let v:=g.RO
  let G:=n.secondNumerator
  let K:=n.determinantRoot
  let e:=n.finalSource
  H∣G->H∣n.secondDenominator ->
  c=G-H*((G/H) % 2) ->
  H*b=4*(n.secondDenominator+K-r+w) ->
  -H<=Λ->(b % 2=0->0<=Λ) ->
  -2<=h->(G=0->4∣b->0<=h)->(4∣b -> -1<=h) ->
  (G=H->0<b->b % 4=1->0<=h) ->
  Gj.KO.un2 (G/H) (n.secondDenominator/H) b (min 0 b) S ->
  (0<G->0<n.leading+2*G-w-r->0<G+n.firstDenominator-n.crossPolynomial ->
   b=0/\∃ ν:ℤ,0<ν /\
    4*min (n.leading+2*G-w-r) (G+n.firstDenominator-n.crossPolynomial)<=H*ν /\
    H*(ν-ν % 2)<=Λ/\ν-2<=h/\(4<=ν->3<=h) /\
    Gj.KO.un2 (G/H) (n.secondDenominator/H) b ν S) ->
  ∀ρ:ℤ,bsp K r w n.leading v δ 0 ρ ->
  (P.B-P.C-4*Q)*0<=P.score K r w G e c Λ (H*h) (H*V) n.secondDenominator v δ I (if 0< G then e else 0) (H*S)+Q*ρ:=by
 intro H r w δ v G K e k wa hc hb hL o hh wp T wq f W ρ m
 let wk:=ubL
 let τ:=S
 have eq:P.score K r w G e c Λ (H*h) (H*V) n.secondDenominator v δ I
   (if 0< G then e else 0) (H*S)=P.afy K r w G e c Λ (H*h) (H*τ)
   n.secondDenominator v δ I (if 0< G then e else 0):=by
  unfold Weight.score Weight.afy τ
  rw[wc]
  ring
 rw[eq]
 obtain⟨hH,Cl,_,_⟩:=ayb j hj
 obtain⟨hc0,hGcase,hG2⟩:=unj H G c hH d.second_numerator_nonneg k hc
 obtain⟨hr,_,hK,hs,aCN,he1,hi,hv,hv1,src⟩:=uod d
 have he:e=0\/e=1:=d.second_source_simple
 have U:0<=δ:=by clear*-hi;omega
 have hz:0<=n.secondDenominator:=d.second_denominator_nonneg
 have hX: -2*H<=H*h:=by nlinarith only[hH,hh]
 have wg:0<=r:=by
  by_cases h:n.secondNumerator=0
  ·exact(ul6 d h).2.1
  have R:0<n.secondNumerator:=by have:=d.second_numerator_nonneg;clear*-this h;omega
  by_cases hd:n.secondNumerator<=n.crossPolynomial
  ·have:=(unb d R hd).2.1
   clear*-this R hi;omega
  exact(ukb d R (lt_of_not_ge hd)).2.2.1
 have wv:v+δ<=1:=by
  by_cases h:v=1
  ·have:=(hv1 h).1;clear*-this h;omega
  clear*-h hv hi;omega
 have q:ahX K r w e v δ n.leading H G c Λ (H*h):=
  ⟨hH,hc0,hL,hX,by clear*-he;omega,U,by clear*-hv wv;omega,wg,d.leading_nonneg,hK,hs,
   fun h=>⟨(hv1 h).2.1,(hv1 h).2.2.1,(hv1 h).2.2.2.1⟩,
   fun h=>by
    rcases he with J|J
    ·rw[J];exact wg
    rw[J];exact he1 h J,
   by unfold r e;clear*-hj;omega⟩
 have D:4*v-3*δ+I<=2*K-w:=by
  unfold v δ K w
  linarith only[so,d.S_eq,d.det_eq]
 rcases hGcase with h0|hg
 ·obtain⟨_,_,src0,A,hn,hv3⟩:=ul6 d h0
  rw[h0] at q f ⊢
  rw[ite_eq_right (lt_irrefl (0:ℤ))]
  have zz:=cfi (K-r+w) hH hz wa
   (by linarith only[hb]) o (wp h0) f
  have wb:H%16=0:=Int.emod_eq_zero_of_dvd Cl
  have p:v=1->e=0:=by
   intro F
   have L:=aYY d F
   change n.secondNumerator=0 at h0
   rw[h0] at L
   simpa [e] using L
  exact E.zero q l u x D src0 hz wu wb A (uzl d h0) hn (fun h=>⟨p h,hv3 h⟩) zz 0 ρ m
 have s:0<G:=by clear*-hH hg;omega
 have zz:n.secondDenominator=0:=by rcases d.coprime_second with h|h<;>clear*-h s<;>omega
 have y:H<=G:=by clear*-hH hg;omega
 have mg:1<=G/H:=(Int.le_ediv_iff_mul_le (by omega:0< H)).mpr (by rw[one_mul];exact y)
 have hm:=upk hH k hc y
 rw[ite_eq_left s]
 have O:=src s
 have M:v=1->e=1:=by
  intro F
  have L:=aYY d F
  change 0< n.secondNumerator at s
  rw[ite_eq_left s] at L
  exact L
 have HZ:w<=r->(2*G-δ<=r\/2*G+n.leading<=w+r) ->
   (P.B-P.C-4*Q)*0<=P.afy K r w G e c Λ (H*h) (H*τ) n.secondDenominator v δ I e+Q*ρ:=by
  intro A ca
  have py:=uqu (K:=K) (r:=r) (w:=w) hH (by linarith only[hb,zz]) o
  exact E.HZ q l u x D O M hz Cl y (by clear*-hH hm;omega) A ca py
   (cYY hH (by linarith only[hb,zz]) mg f) 0 ρ m
 by_cases we:n.secondNumerator<=n.crossPolynomial
 ·obtain⟨_,h2g,A⟩:=unb d s we
  exact HZ A (Or.inl h2g)
 obtain⟨_,hθ,_,hLs,hv3⟩:=ukb d s (lt_of_not_ge we)
 by_cases N:0<n.leading+2*G-w-r
 ·obtain⟨hb0,ν,hν,hMin,hΛ,F,hx4,two⟩:=W s N hLs
  have z:K=r-w:=by rw[hb0,zz] at hb;linarith only[hb]
  have wn:3*w<=2*r+3*δ-4*v:=by
   rcases hv with h|h
   ·by_cases wf:2*w>r+2*δ
    ·linarith only[aCN wf,hθ,z,h]
    linarith only[wf,z,hK,U,h]
   have:=(hv1 h).2.2.1
   linarith only[this,h,z,U]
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
  have ws: -H<=H*h:=by nlinarith only[hH,T (by rw[hb0];exact dvd_zero 4)]
  have wo:G=H\/(G=2*H/\c=G)\/(3*H<=G/\2*G<=3*c):=by
   rcases hm with a|a|a|a
   ·exact .inl a
   ·exact .inr (.inl a)
   ·exact .inr (.inr ⟨le_of_eq a.1.symm,a.2⟩)
   ·exact .inr (.inr ⟨by clear*-a hH;omega,by clear*-a hH;omega⟩)
  have nw:=aNd hH k hg (uys mg (by omega) hν.le two) hb0 hν wj hΛ F hx4
  have p:v=1->e=1:=by
   intro F
   have L:=aYY d F
   change 0< n.secondNumerator at s
   rw[ite_eq_left s] at L
   exact L
  exact E.KI q l u x D O hz wo z wn ⟨Cl,fun h=>⟨hv3 h,p h⟩⟩ wr ws nw 0 ρ m
 by_cases A:w<=r
 ·exact HZ A (Or.inr (by clear*-N;omega))
 obtain⟨_,_,_,_,hcase⟩:=uwK d (by clear*-hH y;omega) (lt_of_not_ge A)
 rcases hcase with ⟨ww,_,wm,_,h5,_⟩|wl
 ·have i:H*b=4*(K-r+w):=by linarith only[zz,hb]
  have wi:r<w:=lt_of_not_ge A
  have wh:0<=K-r+w:=by clear*-wi hK hi;omega
  have tm:=uve hH i o T
  have bt:0<=b:=by by_contra! J;nlinarith only[i,wh,J,hH]
  have lp:=uys mg bt (by omega) f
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
  refine E.main q l u x D O M hz wt wi ww wm h5 m2 (fun _=>tm.1)
   (fun _=>tm.2.imp (fun le=>⟨le,upj hH i le⟩) id)
   (fun hq=>a2j hH i wh o T (wq hq) lp hq) ?_ 0 ρ m
  intro hq wd
  have bg:7<=b:=by by_contra! J;nlinarith only[i,J,hH,wd]
  rcases eq_or_lt_of_le bg with b7|b8
  ·have hp:G/H=1:=by rw[hq,Int.ediv_self (by omega:H≠0)]
   have py:=(f.2.2.1 hp).2.2.2.2.2.2.1 b7.symm
   exact .inl ⟨by rw[<-b7] at i;omega,by nlinarith only[hH,py]⟩
  exact .inr (by nlinarith only[i,hH,show 8<=b by omega])
 exact False.elim (N wl.2.2.2.2.2.1)
end
section
def u9f(db dt d:ℤ)(a:oY)(n:TerminalPointNumbers):Prop:= ∀
  (j:ℕ)(hj:4<=j)
  (b Λ h c:ℤ)(t:ℤ)(bc:ℤ)(V:ℤ)
  (S:ℤ)(P:Weight)(pzero:P.V=0)(Q:ℤ)(qp:0<=Q)(val:b0W t ubL P Q)(plus:0<=P.A/\0<=P.B/\P.C+4*Q<=P.B)
  (range:ufo t ((2^j:ℕ):ℤ))(bc0:0<=bc)(bci:bc<=a.qW)(bcz:a=.zero->bc=0)
  (so:4*a.RO-3*a.qW+bc<=n.resultantDirection)
  (hsp:t= -512->n.secondDenominator=0),
  let H:ℤ:=((2^j:ℕ):ℤ)
  let r:=2*n.terminalDenominator+n.finalSource
  let w:=n.secondNumerator-n.firstDirection
  let δ:=a.qW
  let v:=a.RO
  let G:=n.secondNumerator
  let K:=n.determinantRoot
  let e:=n.finalSource
  H∣G->H∣n.secondDenominator ->
  c=G-H*((G/H) % 2) ->
  H*b=4*(n.secondDenominator+K-r+w) ->
  -H<=Λ->(b % 2=0->0<=Λ) ->
  -2<=h->(G=0->4∣b->0<=h)->(4∣b -> -1<=h) ->
  (G=H->0<b->b % 4=1->0<=h) ->
  Gj.KO.un2 (G/H) (n.secondDenominator/H) b (min 0 b) S ->
  (0<G->0<n.leading+2*G-w-r->0<G+n.firstDenominator-n.crossPolynomial ->
   b=0/\∃ ν:ℤ,0<ν /\
    4*min (n.leading+2*G-w-r) (G+n.firstDenominator-n.crossPolynomial)<=H*ν /\
    H*(ν-ν % 2)<=Λ/\ν-2<=h/\(4<=ν->3<=h) /\
    Gj.KO.un2 (G/H) (n.secondDenominator/H) b ν S) ->
  ∀ρ:ℤ,0<=ρ->8*(K-2*db-dt)-4*(w+db)-34-31*δ<=ρ ->
  5*(8*(K-2*db-dt)-4*(w+db)-34-31*δ)-40*(r-db-dt)+urP (8*(K-2*db-dt)-4*(w+db)-34-31*δ) dt<=3*ρ ->
  0<=P.score (K-2*db-dt) (r-db-dt-d) (w+db-d) G e c Λ (H*h) (H*V) n.secondDenominator v δ bc (if 0< G then e else 0) (H*S)+Q*(ρ+4*d+8*dt)
lemma u9f.free{f:oY}{n:TerminalPointNumbers}
  (T:aaH f n):u9f 0 0 0 f n:=by
 intro j N b Λ h c t y V S P g Q U u x k m o A W q
 intro H r w δ v G K e E i C B O p M I L J D R ρ s d a
 simp only[mul_zero,sub_zero,add_zero] at d a ⊢
 have l:bsp K r w n.leading v δ 0 ρ:=by
  refine⟨s,d,?_,?_,Or.inl rfl⟩
  ·unfold urP at a;split_ifs at a<;>omega
  intro h
  unfold urP at a;split_ifs at a<;>omega
 have z:=jY.lhM T j N b Λ h c t y V S P g Q U u k m o W q
  E i C B O p M I L J D R ρ l
 simpa only[mul_zero] using z
lemma jY.l2I{a:oY}{n:TerminalPointNumbers}
  (I:aaH a n)(db:ℤ)(raw:byW db a n)
  (j:ℕ)(F:4<=j)
  (b Λ h c:ℤ)(t:ℤ)(l:ℤ)(V:ℤ)
  (S:ℤ)(P:Weight)(g:P.V=0)(Q:ℤ)(qp:0<=Q)(C:b0W t ubL P Q)(E:0<=P.A/\0<=P.B)
  (k:ufo t ((2^j:ℕ):ℤ))(J:0<=l)(o:l<=a.qW)
  (so:4*a.RO-3*a.qW+l<=n.resultantDirection)
  (z:t= -512->n.secondDenominator=0):
  let H:ℤ:=((2^j:ℕ):ℤ)
  let r:=2*n.terminalDenominator+n.finalSource
  let w:=n.secondNumerator-n.firstDirection
  let δ:=a.qW
  let v:=a.RO
  let G:=n.secondNumerator
  let K:=n.determinantRoot
  let e:=n.finalSource
  H∣G->H∣n.secondDenominator ->
  c=G-H*((G/H) % 2) ->
  H*b=4*(n.secondDenominator+K-r+w) ->
  -H<=Λ->(b % 2=0->0<=Λ) ->
  -2<=h->(G=0->4∣b->0<=h)->(4∣b -> -1<=h) ->
  (G=H->0<b->b % 4=1->0<=h) ->
  Gj.KO.un2 (G/H) (n.secondDenominator/H) b (min 0 b) S ->
  (0<G->0<n.leading+2*G-w-r->0<G+n.firstDenominator-n.crossPolynomial ->
   b=0/\∃ ν:ℤ,0<ν /\
    4*min (n.leading+2*G-w-r) (G+n.firstDenominator-n.crossPolynomial)<=H*ν /\
    H*(ν-ν % 2)<=Λ/\ν-2<=h/\(4<=ν->3<=h) /\
    Gj.KO.un2 (G/H) (n.secondDenominator/H) b ν S) ->
  ∀ρ:ℤ,0<=ρ->8*(K-2*db-n.leading)-4*(w+db)-34-31*δ<=ρ ->
  0<=P.score (K-2*db-n.leading) (r-db-n.leading) (w+db) G e c Λ (H*h) (H*V) n.secondDenominator v δ l (if 0< G then e else 0) (H*S)+Q*ρ:=by
 intro H r w δ v G K e s f D T O u U x i W d y ρ n0 n1
 obtain⟨dK,dr,dw,de⟩:=raw.paid I
 change K-2*db=_ at dK
 change r-db=_ at dr
 change w+db=_ at dw
 change e=0 at de
 have M:δ=0:=raw.low
 have v0:v=0:=raw.three
 have p:G=0:=raw.noG
 have i0:l=0:=by change l<=δ at o;omega
 have N:=x p
 rw[p] at d D
 rw[dK,dr,dw,p,de,M,v0,i0]
 have m:=I.second_denominator_nonneg
 obtain⟨hH,Cl,_,_⟩:=ayb j F
 change 16<=H at hH
 change 16∣H at Cl
 have L:c=0:=by simpa using D
 have R: -2*H<=H*h:=by nlinarith only[hH,U]
 have q:ahX 0 0 0 0 0 0 0 H 0 c Λ (H*h):=
  ⟨hH,L.ge,O,R,by decide,by decide,by decide,by decide,by decide,by decide,by decide,
   by decide,by decide,by decide⟩
 have zz:=cfi (0-0+0) hH m f
  (by linarith only[T,dK,dr,dw]) u N d
 have v:=C.zero (b:=0) q k (by decide) (by decide) (by decide)
  (by decide) m z (Int.emod_eq_zero_of_dvd Cl) (by decide) (by decide)
  (by decide) (by decide) zz 0 ρ ⟨n0,by omega,by omega,by omega,Or.inl rfl⟩
 simp only[Weight.score,Weight.afy,g,ite_self,mul_zero,zero_mul,zero_add,sub_self] at v ⊢
 linarith only[v]
lemma byW.lna{db:ℤ}{a:oY}{n:TerminalPointNumbers}
  (raw:byW db a n)(u:aaH a n):u9f db n.leading 0 a n:=by
 intro j N b Λ h c t y V S P g Q x s d k l m A T p
 intro H r w δ v G K e E U C B O o M I L J D R ρ q f _
 have z:=jY.l2I u db raw j N b Λ h c t y V S P g Q x s
  ⟨d.1,d.2.1⟩ k l m T p E U C B O o M I L J D R ρ q f
 simp only[sub_zero,mul_zero,add_zero]
 exact z.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
  (le_add_of_nonneg_right (mul_nonneg (by decide) u.leading_nonneg)) x))
