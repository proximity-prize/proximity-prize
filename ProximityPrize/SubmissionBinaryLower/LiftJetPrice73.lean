import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false
set_option linter.all false
section ProofsLiftJetPrice73
namespace ProximityPrize.SubmissionBinaryLower.jZ.jY
set_option autoImplicit false
end ProximityPrize.SubmissionBinaryLower.jZ.jY
end ProofsLiftJetPrice73
section ProofsAuxBudget70
namespace ProximityPrize.SubmissionBinaryLower.jZ
set_option maxHeartbeats 2700000
set_option maxRecDepth 7400
open jY ubQ
open ubl lY Fl
open ufC
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
namespace jY
def alL:Spec:=⟨-4,0,-4,-2,-2,0,0,12,-4,-4,-4,2,4,-2,-4,-4,-2,false,4,2⟩
def hSy(H t G L b a:ℤ):Prop:=
 (2*H<=G->alL.Tj*H<=a) /\
 (G=2*H->4*t<=9*H\/(4*t=10*H/\0<=L)\/11*H<=4*t) /\
 (G=3*H->4*t<=15*H\/(4*t=16*H/\0<=L/\-H<=b)\/17*H<=4*t) /\
 (G=H->ase alL H t L b a) /\
 (G=H->7*H<=4*t->(4*t=7*H/\-6*H<=a)\/8*H<=4*t)
structure bOf (P:ℤ)(d:jA):Prop where
 zero:∀ {k r e w a H c b v i p T u z L xT yT:ℤ},
  uba k r e w a H 0 c b v i p T u z L xT->ubJ P H->H∣4*(k-r+w) ->
  aUU k r e w v i->Zero alL H (k-r+w) z L xT yT ->
  0<=d.MS k r e w a 0 c b v i p T u z L xT yT 0
 HZ:∀ {k r e w a H G c b v i p T u z L xT yT:ℤ},
  uba k r e w a H G c b v i p T u z L xT->ubJ P H->H∣4*(k-r+w) ->
  H<=G->i+v<=e->w<=r->(2*G-i<=r\/2*G+a<=w+r) ->
  (4*(k-r+w)<=H\/(4*(k-r+w)=2*H/\0<=L)\/3*H<=4*(k-r+w)) ->
  alL.low*H+alL.penalty*min 0 (4*(k-r+w))<=yT ->
  0<=d.MS k r e w a G c b v i p T u z L xT yT e
 KI:∀ {k r e w a H G c b v i p T u z L xT yT:ℤ},
  uba k r e w a H G c b v i p T u z L xT->ubJ P H ->
  H<=G->i+v<=e->k=r-w->3*w<=2*r+3*i-4*v->(v=1->2<=r)->0<=L -> -H<=xT ->
  aqf alL G H a r w i L xT yT->0<=d.MS k r e w a G c b v i p T u z L xT yT e
 main:∀ {k r e w a H G c b v i p T u z L xT yT:ℤ},
  uba k r e w a H G c b v i p T u z L xT->ubJ P H->H∣4*(k-r+w) ->
  High53 k r e w a H G b v i->hSy H (k-r+w) G L xT yT ->
  0<=d.MS k r e w a G c b v i p T u z L xT yT e
lemma mGc{H G z b t h L S:ℤ}(f:Info alL (G/H) b 0 S z)
  (a:16<=H)(d:H*b=4*t)(y:1<=G/H)(p:0<=t)
  (g:b%2=0->0<=L)(j:4∣b-> -1<=h)(l:G=H->0<b->b%4=1->0<=h):
  hSy H t G L (H*h) (H*S):=by
 have q:=uve a d g j
 have s:0<=b:=by by_contra! k;nlinarith only[d,p,k,a]
 have m:=f
 have c (eq:G=H)(hi:7*H<=4*t):(4*t=7*H/\ -6*H<=H*S)\/8*H<=4*t:=by
  have o:7<=b:=by by_contra! k;nlinarith only[d,k,a,hi]
  rcases eq_or_lt_of_le o with r|x
  ·have v:G/H=1:=by rw[eq,Int.ediv_self (by omega:H≠0)]
   have n:=m.m7 v o
   change -4<=S at n
   exact Or.inl ⟨by rw[<-r] at d;omega,by nlinarith only[n,a]⟩
  exact Or.inr (by nlinarith only[d,a,show 8<=b by omega])
 refine⟨?_,fun _=>q.1,fun _=>q.2,fun e=>a2j a d p g j (l e) m e,
  c⟩
 intro u
 have w:2<=G/H:=(Int.le_ediv_iff_mul_le (by omega:0<H)).mpr u
 nlinarith only[m.mult w s,a]
end jY
lemma ukf.mnD{db dt δ y cash:ℤ}{f:oY}{n:TerminalPointNumbers}
  (mv:ukf db dt δ f n)(D:aaH f n)
  (E:0<=y)(I:y<=f.qW)(U:f=.zero->y=0)
  (so:4*f.RO-3*f.qW+y<=n.resultantDirection)
  (pn:0<=cash)(x:up7 f n db dt cash)
  {H b L h c S:ℤ}
  (m:16<=H)(Cl:16∣H)
  (g:H∣n.secondNumerator)(o:H∣n.secondDenominator)
  (V:c=n.secondNumerator-H*((n.secondNumerator/H)%2))
  (hb:H*b=4*(n.secondDenominator+n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+
   (n.secondNumerator-n.firstDirection)))
  (hL: -H<=L)(s:b%2=0->0<=L)(hh: -2<=h)(F:n.secondNumerator=0->4∣b->0<=h)
  (M:4∣b-> -1<=h)(wa:n.secondNumerator=H->0<b->b%4=1->0<=h)
  (l:Info alL (n.secondNumerator/H) b 0 S n.secondDenominator)
  (Q:n.secondNumerator=0->b= -1 -> -1<=h)
  (B:0<n.secondNumerator ->
   0<n.leading+2*n.secondNumerator-(n.secondNumerator-n.firstDirection)-(2*n.terminalDenominator+n.finalSource) ->
   0<n.secondNumerator+n.firstDenominator-n.crossPolynomial ->
   b=0/\∃ν:ℤ,0<ν /\
    4*min (n.leading+2*n.secondNumerator-(n.secondNumerator-n.firstDirection)-(2*n.terminalDenominator+n.finalSource))
     (n.secondNumerator+n.firstDenominator-n.crossPolynomial)<=H*ν /\
    H*(ν-ν%2)<=L/\ν-2<=h/\(4<=ν->3<=h)/\Info alL (n.secondNumerator/H) b ν S n.secondDenominator)
  {P:ℤ}{d:jA}(u:ubJ P H)(j:bOf P d):
  0<=d.Sp n db dt δ y f.RO f.qW cash c L (H*h) (H*S):=by
 obtain⟨a,pl,le,ll,lim,eq⟩:=mv.u2f D E I U so pn x
 apply jA.lift ll le
 let G:=n.secondNumerator
 let e:=n.finalSource
 let i:=f.qW
 let v:=f.RO
 let k:=n.determinantRoot-2*db-dt
 let r:=2*n.terminalDenominator+n.finalSource-db-dt-δ+δ%2
 let w:=n.secondNumerator-n.firstDirection+db-δ+δ%2
 have kt:k-r+w=n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+(G-n.firstDirection):=by
  unfold k r w G
  ring
 have z:H*b=4*(n.secondDenominator+k-r+w):=by
  unfold k r w
  linarith only[hb]
 have W:=u4U o z
 have zn:=D.second_denominator_nonneg
 obtain⟨cn,hcases,_⟩:=unj H G c m D.second_numerator_nonneg g V
 have J:uba k r e w a H G c y v i cash (2*δ) (δ%2) n.secondDenominator L (H*h):=
  pl.frame m Cl g V cn E I zn hL (by nlinarith only[m,hh]) lim
 change 0<=d.MS k r e w a G c y v i cash (2*δ) (δ%2) n.secondDenominator L (H*h)
  (H*S) (if 0<G then e else 0)
 rcases hcases with A|ge
 ·change G=0 at A
  have st:=pl.zero A
  change Info alL (G/H) b 0 S _ at l
  rw[A] at J l ⊢
  rw[ite_eq_right (lt_irrefl _)]
  exact j.zero J u W st (bsS _ m zn o (by linarith only[z])
   s (F A) (Q A) l)
 have C:H<=G:=by clear*-ge m;omega
 have p:0<G:=by omega
 have A:n.secondDenominator=0:=by
  rcases D.coprime_second with t|t
  ·exact(p.ne' t).elim
  exact t
 have N:H*b=4*(k-r+w):=by linarith only[z,A]
 have mg:1<=G/H:=(Int.le_ediv_iff_mul_le (by omega:0<H)).mpr (by rw[one_mul];exact C)
 have ie:i+v<=e:=(pl.pos p).1
 have cp:2*n.crossPolynomial<=r+i:=(pl.pos p).2
 obtain⟨eq1,eq2⟩:=eq p
 rw[ite_eq_left p]
 have HZ:w<=r->(2*G-i<=r\/2*G+a<=w+r) ->
   0<=d.MS k r e w a G c y v i cash (2*δ) (δ%2) n.secondDenominator L (H*h) (H*S) e:=by
  intro up ca
  refine j.HZ J u W C ie up ca (uqu (K:=k) (r:=r) (w:=w) m N s)
   (bG8 (K:=k) (w:=w) (r:=r) m N l)
 by_cases R:G<=n.crossPolynomial
 ·exact HZ (pl.HZ p R).2 (Or.inl (pl.HZ p R).1)
 have ps:=(ukb D p (lt_of_not_ge R)).2.2.2.1
 by_cases KI:0<a+2*G-w-r
 ·have nq:=B p
  change n.leading+2*G-(G-n.firstDirection)-(2*n.terminalDenominator+n.finalSource)=a+2*G-w-r at eq1
  change 0<n.leading+2*G-(G-n.firstDirection)-(2*n.terminalDenominator+n.finalSource)->_ at nq
  obtain⟨zero,ν,np,nm,ll,xx,xx4,extra⟩:=nq (eq1.symm ▸ KI) ps
  have kw:k=r-w:=by rw[zero,mul_zero] at N;linarith only[N]
  obtain⟨w3,v3⟩:=pl.KI p (lt_of_not_ge R) kw
  have mx:4*(a+2*G-w-r)<=H*ν\/4*G-2*(r+i)<=H*ν:=by
   change 4*min (n.leading+2*G-(G-n.firstDirection)-(2*n.terminalDenominator+n.finalSource))
    (G+n.firstDenominator-n.crossPolynomial)<=H*ν at nm
   rw[eq1] at nm
   rcases min_cases (a+2*G-w-r) (G+n.firstDenominator-n.crossPolynomial) with hq|hq
   ·rw[hq.1] at nm
    exact .inl nm
   rw[hq.1] at nm
   right
   linarith only[cp,D.first_denominator_nonneg,nm]
  have xl: -H<=H*h:=by nlinarith only[m,M (by rw[zero];exact dvd_zero 4)]
  have O:=extra
  have hs:G=H\/2*H<=G:=by
   rcases upk m g V C with q|q|q|q<;>clear*-q m<;>omega
  exact j.KI J u C ie kw w3 v3 (s (by rw[zero];decide)) xl
   (aNd m g hs O zero np mx ll xx xx4)
 by_cases T:w<=r
 ·exact HZ T (Or.inr (by clear*-KI;omega))
 obtain⟨wq,w2,w5⟩:=pl.amH (m.trans C) (lt_of_not_ge T) (.inl (le_of_not_gt KI))
 have wb:0<=k-r+w:=by
  have hk: -i<=k:=pl.basic.2.1
  have il:i+v<=1:=pl.low.2.2
  have vn:0<=v:=pl.low.2.1
  clear*-hk il vn T
  omega
 exact j.main J u W ⟨C,ie,lt_of_not_ge T,wq,w2,w5⟩ (mGc l m N mg wb s M wa)
