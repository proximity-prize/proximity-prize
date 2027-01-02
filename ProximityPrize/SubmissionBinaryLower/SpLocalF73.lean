import ProximityPrize.SubmissionBinaryLower.SpRateF73
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.jZ
open jY ubQ
open ubl lY Fl
open ufC
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ucl (Oy)
lemma ukf.hzC{db dt δ C cash:ℤ}{j:oY}{n:TerminalPointNumbers}
  (mv:ukf db dt δ j n)(M:aaH j n)
  (R:0<=C)(T:C<=j.qW)(wb:j=.zero->C=0)
  (so:4*j.RO-3*j.qW+C<=n.resultantDirection)
  (pn:0<=cash)(A:up7 j n db dt cash)
  {H b L h c S:ℤ}{m:TU}
  (u:16<=H)(Cl:16∣H)
  (l:H∣n.secondNumerator)(x:H∣n.secondDenominator)
  (hc:c=n.secondNumerator-H*((n.secondNumerator/H)%2))
  (hb:H*b=4*(n.secondDenominator+n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+
   (n.secondNumerator-n.firstDirection)))
  (hL: -H<=L)(y:b%2=0->0<=L)(hh: -2<=h)(wf:n.secondNumerator=0->4∣b->0<=h)
  (F:4∣b-> -1<=h)(W:n.secondNumerator=H->0<b->b%4=1->0<=h)
  (afp:m.afp H n.secondNumerator n.secondDenominator b (m.aOn b) S)
  (wa:m=.p\/m=.a->n.secondNumerator=0->b= -1 -> -1<=h)
  (hn:m=.f\/m=.g->0<n.secondNumerator ->
   n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+(n.secondNumerator-n.firstDirection)<0 ->
   n.leading+2*n.secondNumerator<=n.determinantRoot+2*(n.secondNumerator-n.firstDirection) \/
   n.secondNumerator+n.firstDenominator-n.crossPolynomial<=
    n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+(n.secondNumerator-n.firstDirection))
  (J:0<n.secondNumerator ->
   0<n.leading+2*n.secondNumerator-(n.secondNumerator-n.firstDirection)-(2*n.terminalDenominator+n.finalSource) ->
   0<n.secondNumerator+n.firstDenominator-n.crossPolynomial ->
   b=0/\∃ν:ℤ,0<ν /\
    4*min (n.leading+2*n.secondNumerator-(n.secondNumerator-n.firstDirection)-(2*n.terminalDenominator+n.finalSource))
     (n.secondNumerator+n.firstDenominator-n.crossPolynomial)<=H*ν /\
    H*(ν-ν%2)<=L/\ν-2<=h/\(4<=ν->3<=h)/\m.afp H n.secondNumerator n.secondDenominator b ν S)
  {P:ℤ}{d:jA}{B:ℤ}(wc:0<=db)(we:0<=dt)(wd:0<=δ)(z:ubJ P H)(o:adu m P d B):
  0<=d.Sp n db dt δ C j.RO j.qW cash c L (H*h) (H*S)+B*Oy j.qW j.RO (2*n.terminalDenominator+n.finalSource) (n.secondNumerator-n.firstDirection) n.secondNumerator:=by
 obtain⟨a,pl,le,ll,lim,eq⟩:=mv.u2f M R T wb so pn A
 apply jA.die ll le
 let G:=n.secondNumerator
 let e:=n.finalSource
 let i:=j.qW
 let v:=j.RO
 let k:=n.determinantRoot-2*db-dt
 let r:=2*n.terminalDenominator+n.finalSource-db-dt-δ+δ%2
 let w:=n.secondNumerator-n.firstDirection+db-δ+δ%2
 have kt:k-r+w=n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+(G-n.firstDirection):=by
  unfold k r w G
  ring
 have I:H*b=4*(n.secondDenominator+k-r+w):=by
  unfold k r w
  linarith only[hb]
 have hd:=u4U x I
 have zn:=M.second_denominator_nonneg
 obtain⟨cn,hcases,_⟩:=unj H G c u M.second_numerator_nonneg l hc
 have U:uba k r e w a H G c C v i cash (2*δ) (δ%2) n.secondDenominator L (H*h):=
  pl.frame u Cl l hc cn R T zn hL (by nlinarith only[u,hh]) lim
 let E:=Oy i v (2*n.terminalDenominator+n.finalSource) (G-n.firstDirection) G
 change 0<=d.MS k r e w a G c C v i cash (2*δ) (δ%2) n.secondDenominator L (H*h)
  (H*S) (if 0<G then e else 0)+B*E
 rcases hcases with D|ge
 ·change G=0 at D
  have st:=pl.zero D
  change m.afp H G _ _ _ _ at afp
  have sz:E=0:=by unfold E Oy;rw[if_pos D]
  rw[sz,mul_zero,add_zero]
  rw[D] at U afp ⊢
  rw[ite_eq_right (lt_irrefl _)]
  exact o.zero U z hd st (afp.zero u zn x (by linarith only[I])
   y (wf D) (fun pm=>wa pm D))
 have Q:H<=G:=by clear*-ge u;omega
 have s:0<G:=by omega
 have N:0<=E:=by unfold E Oy;rw[if_neg s.ne'];exact le_max_left _ _
 have O:2*r-w+2*i-4*v-δ%2<=E:=by
  unfold E Oy
  rw[if_neg s.ne']
  apply le_trans _ (le_max_right _ _)
  unfold r w
  linarith only[wc,we,wd]
 have D:n.secondDenominator=0:=by
  rcases M.coprime_second with t|t
  ·exact(s.ne' t).elim
  exact t
 have ht:H*b=4*(k-r+w):=by linarith only[I,D]
 have mg:1<=G/H:=(Int.le_ediv_iff_mul_le (by omega:0<H)).mpr (by rw[one_mul];exact Q)
 have ie:i+v<=e:=(pl.pos s).1
 have cp:2*n.crossPolynomial<=r+i:=(pl.pos s).2
 obtain⟨eq1,eq2⟩:=eq s
 rw[ite_eq_left s]
 have HZ:w<=r->(2*G-i<=r\/2*G+a<=w+r) ->
   0<=d.MS k r e w a G c C v i cash (2*δ) (δ%2) n.secondDenominator L (H*h) (H*S) e+B*E:=by
  intro up ca
  refine o.HZ N O U z hd Q ie up ca (uqu (K:=k) (r:=r) (w:=w) u ht y)
   (afp.HZ u ht mg W ?_)
  intro mf wh
  rcases hn mf s (kt ▸ wh) with V|V
  ·left
   change n.leading-(n.determinantRoot+2*(G-n.firstDirection))=a-(k+2*w) at eq2
   change n.leading+2*G<=n.determinantRoot+2*(G-n.firstDirection) at V
   linarith only[V,eq2]
  right
  change G+n.firstDenominator-n.crossPolynomial<=n.determinantRoot-
   (2*n.terminalDenominator+n.finalSource)+(G-n.firstDirection) at V
  linarith only[V,kt,cp,M.first_denominator_nonneg]
 by_cases gc:G<=n.crossPolynomial
 ·exact HZ (pl.HZ s gc).2 (Or.inl (pl.HZ s gc).1)
 have ps:=(ukb M s (lt_of_not_ge gc)).2.2.2.1
 by_cases KI:0<a+2*G-w-r
 ·have nq:=J s
  change n.leading+2*G-(G-n.firstDirection)-(2*n.terminalDenominator+n.finalSource)=a+2*G-w-r at eq1
  change 0<n.leading+2*G-(G-n.firstDirection)-(2*n.terminalDenominator+n.finalSource)->_ at nq
  obtain⟨zero,ν,np,nm,ll,xx,xx4,extra⟩:=nq (eq1.symm ▸ KI) ps
  have kw:k=r-w:=by rw[zero,mul_zero] at ht;linarith only[ht]
  obtain⟨w3,v3⟩:=pl.KI s (lt_of_not_ge gc) kw
  have mx:4*(a+2*G-w-r)<=H*ν\/4*G-2*(r+i)<=H*ν:=by
   change 4*min (n.leading+2*G-(G-n.firstDirection)-(2*n.terminalDenominator+n.finalSource))
    (G+n.firstDenominator-n.crossPolynomial)<=H*ν at nm
   rw[eq1] at nm
   rcases min_cases (a+2*G-w-r) (G+n.firstDenominator-n.crossPolynomial) with hq|hq
   ·rw[hq.1] at nm
    exact .inl nm
   rw[hq.1] at nm
   right
   linarith only[cp,M.first_denominator_nonneg,nm]
  have xl: -H<=H*h:=by nlinarith only[u,F (by rw[zero];exact dvd_zero 4)]
  obtain⟨_,info⟩:=extra.info mg zero.ge np.le
  have hs:G=H\/2*H<=G:=by
   rcases upk u l hc Q with q|q|q|q<;>clear*-q u<;>omega
  exact o.KI N O U z Q ie kw w3 v3 (y (by rw[zero];decide)) xl
   (aNd u l hs info zero np mx ll xx xx4)
 by_cases wr:w<=r
 ·exact HZ wr (Or.inr (by clear*-KI;omega))
 obtain⟨wq,w2,w5⟩:=pl.amH (u.trans Q) (lt_of_not_ge wr) (.inl (le_of_not_gt KI))
 have wg:0<=k-r+w:=by
  have hk: -i<=k:=pl.basic.2.1
  have il:i+v<=1:=pl.low.2.2
  have vn:0<=v:=pl.low.2.1
  clear*-hk il vn wr
  omega
 exact o.main N O U z hd ⟨Q,ie,lt_of_not_ge wr,wq,w2,w5⟩ (afp.main u ht mg wg y F W)
