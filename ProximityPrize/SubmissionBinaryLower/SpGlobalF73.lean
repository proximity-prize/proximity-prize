import ProximityPrize.SubmissionBinaryLower.SpRateF73
import ProximityPrize.SubmissionBinaryLower.Strong53
set_option Elab.async false
set_option linter.all false
noncomputable section
section
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.ube
open ubf ubQ
open ubl ubY ucB
open ufC
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ucl (uhd)
theorem ukf.uA33 {db dt δ bc cash:ℤ} {kind:TerminalSiteKind} {n:TerminalPointNumbers}
  (mv:ukf db dt δ kind n) (pr:TerminalPointRows kind n)
  (bc0:0<=bc) (bci:bc<=kind.lowAllowance) (bcz:kind=.zero-> bc=0)
  (so:4*kind.threeCredit-3*kind.lowAllowance+bc<=n.resultantDirection)
  (pn:0<=cash) (ticket:up7 kind n db dt cash)
  {H b L h c S:ℤ} {m:Mode53}
  (hH:16<=H) (h16:16∣H)
  (hGdiv:H∣n.secondNumerator) (hzdiv:H∣n.secondDenominator)
  (hc:c=n.secondNumerator-H*((n.secondNumerator/H)%2))
  (hb:H*b=4*(n.secondDenominator+n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+
   (n.secondNumerator-n.firstDirection)))
  (hL: -H<=L) (hL0:b%2=0->0<=L) (hh: -2<=h) (hh0:n.secondNumerator=0->4∣b->0<=h)
  (hh4:4∣b-> -1<=h) (hh1:n.secondNumerator=H->0<b->b%4=1->0<=h)
  (book:m.book H n.secondNumerator n.secondDenominator b (m.bare b) S)
  (pole:m=.p\/m=.a-> n.secondNumerator=0-> b= -1-> -1<=h)
  (hn:m=.f\/m=.g-> 0<n.secondNumerator->
   n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+(n.secondNumerator-n.firstDirection)<0->
   n.leading+2*n.secondNumerator<=n.determinantRoot+2*(n.secondNumerator-n.firstDirection)\/
   n.secondNumerator+n.firstDenominator-n.crossPolynomial<=
    n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+(n.secondNumerator-n.firstDirection))
  (hnear:0<n.secondNumerator->
   0<n.leading+2*n.secondNumerator-(n.secondNumerator-n.firstDirection)-(2*n.terminalDenominator+n.finalSource)->
   0<n.secondNumerator+n.firstDenominator-n.crossPolynomial->
   b=0/\∃ν:ℤ,0<ν/\
    4*min (n.leading+2*n.secondNumerator-(n.secondNumerator-n.firstDirection)-(2*n.terminalDenominator+n.finalSource))
     (n.secondNumerator+n.firstDenominator-n.crossPolynomial)<=H*ν/\
    H*(ν-ν%2)<=L/\ν-2<=h/\(4<=ν->3<=h)/\m.book H n.secondNumerator n.secondDenominator b ν S)
  {P:ℤ} {d:Line53} {u73:ℤ} (db0:0<=db) (dt0:0<=dt) (ds0:0<=δ) (lev:ubJ P H) (valid:weh m P d u73):
  0<=d.atSite n db dt δ bc kind.threeCredit kind.lowAllowance cash c L (H*h) (H*S)+u73*uhd kind.lowAllowance kind.threeCredit (2*n.terminalDenominator+n.finalSource) (n.secondNumerator-n.firstDirection) n.secondNumerator:=by
 obtain ⟨a,pl,le,ll,lim,eq⟩:=mv.u2f pr bc0 bci bcz so pn ticket
 apply Line53.uAF6 ll le
 let G:=n.secondNumerator
 let e:=n.finalSource
 let i:=kind.lowAllowance
 let v:=kind.threeCredit
 let k:=n.determinantRoot-2*db-dt
 let r:=2*n.terminalDenominator+n.finalSource-db-dt-δ+δ%2
 let w:=n.secondNumerator-n.firstDirection+db-δ+δ%2
 have kt:k-r+w=n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+(G-n.firstDirection):=by
  unfold k r w G
  ring
 have bet:H*b=4*(n.secondDenominator+k-r+w):=by
  unfold k r w
  linarith only[hb]
 have hd:=u4U hzdiv bet
 have zn:=pr.second_denominator_nonneg
 obtain ⟨cn,hcases,_⟩:=unj H G c hH pr.second_numerator_nonneg hGdiv hc
 have fr:uba k r e w a H G c bc v i cash (2*δ) (δ%2) n.secondDenominator L (H*h):=
  pl.frame hH h16 hGdiv hc cn bc0 bci zn hL (by nlinarith only[hH,hh]) lim
 let sp:=uhd i v (2*n.terminalDenominator+n.finalSource) (G-n.firstDirection) G
 change 0<=d.price k r e w a G c bc v i cash (2*δ) (δ%2) n.secondDenominator L (H*h)
  (H*S) (if 0<G then e else 0)+u73*sp
 rcases hcases with gz|ge
 ·change G=0 at gz
  have st:=pl.zero gz
  change m.book H G _ _ _ _ at book
  have sz:sp=0:=by unfold sp uhd;rw[if_pos gz]
  rw[sz,mul_zero,add_zero]
  rw[gz] at fr book ⊢
  rw[ite_eq_right (lt_irrefl _)]
  exact valid.zero fr lev hd st (book.zero hH zn hzdiv (by linarith only[bet])
   hL0 (hh0 gz) (fun pm=>pole pm gz))
 have hg:H<=G:=by clear*-ge hH;omega
 have gp:0<G:=by omega
 have sp0:0<=sp:=by unfold sp uhd;rw[if_neg gp.ne'];exact le_max_left _ _
 have sp1:2*r-w+2*i-4*v-δ%2<=sp:=by
  unfold sp uhd
  rw[if_neg gp.ne']
  apply le_trans _ (le_max_right _ _)
  unfold r w
  linarith only[db0,dt0,ds0]
 have gz:n.secondDenominator=0:=by
  rcases pr.coprime_second with t|t
  ·exact (gp.ne' t).elim
  exact t
 have ht:H*b=4*(k-r+w):=by linarith only[bet,gz]
 have mg:1<=G/H:=(Int.le_ediv_iff_mul_le (by omega:0<H)).mpr (by rw[one_mul];exact hg)
 have ie:i+v<=e:=(pl.pos gp).1
 have cp:2*n.crossPolynomial<=r+i:=(pl.pos gp).2
 obtain ⟨eq1,eq2⟩:=eq gp
 rw[ite_eq_left gp]
 have far:w<=r-> (2*G-i<=r\/2*G+a<=w+r)->
   0<=d.price k r e w a G c bc v i cash (2*δ) (δ%2) n.secondDenominator L (H*h) (H*S) e+u73*sp:=by
  intro up ca
  refine valid.far sp0 sp1 fr lev hd hg ie up ca (uqu (K:=k) (r:=r) (w:=w) hH ht hL0)
   (book.far hH ht mg hh1 ?_)
  intro mf neg
  rcases hn mf gp (kt ▸ neg) with h1|h1
  ·left
   change n.leading-(n.determinantRoot+2*(G-n.firstDirection))=a-(k+2*w) at eq2
   change n.leading+2*G<=n.determinantRoot+2*(G-n.firstDirection) at h1
   linarith only[h1,eq2]
  right
  change G+n.firstDenominator-n.crossPolynomial<=n.determinantRoot-
   (2*n.terminalDenominator+n.finalSource)+(G-n.firstDirection) at h1
  linarith only[h1,kt,cp,pr.first_denominator_nonneg]
 by_cases gc:G<=n.crossPolynomial
 ·exact far (pl.far gp gc).2 (Or.inl (pl.far gp gc).1)
 have ps:=(ukb pr gp (lt_of_not_ge gc)).2.2.2.1
 by_cases near:0<a+2*G-w-r
 ·have nq:=hnear gp
  change n.leading+2*G-(G-n.firstDirection)-(2*n.terminalDenominator+n.finalSource)=a+2*G-w-r at eq1
  change 0<n.leading+2*G-(G-n.firstDirection)-(2*n.terminalDenominator+n.finalSource)-> _ at nq
  obtain ⟨zero,ν,np,nm,ll,xx,xx4,extra⟩:=nq (eq1.symm ▸ near) ps
  have kw:k=r-w:=by rw[zero,mul_zero] at ht;linarith only[ht]
  obtain ⟨w3,v3⟩:=pl.near gp (lt_of_not_ge gc) kw
  have mx:4*(a+2*G-w-r)<=H*ν\/4*G-2*(r+i)<=H*ν:=by
   change 4*min (n.leading+2*G-(G-n.firstDirection)-(2*n.terminalDenominator+n.finalSource))
    (G+n.firstDenominator-n.crossPolynomial)<=H*ν at nm
   rw[eq1] at nm
   rcases min_cases (a+2*G-w-r) (G+n.firstDenominator-n.crossPolynomial) with hq|hq
   ·rw[hq.1] at nm
    exact .inl nm
   rw[hq.1] at nm
   right
   linarith only[cp,pr.first_denominator_nonneg,nm]
  have xl: -H<=H*h:=by nlinarith only[hH,hh4 (by rw[zero];exact dvd_zero 4)]
  obtain ⟨_,info⟩:=extra.info mg zero.ge np.le
  have hs:G=H\/2*H<=G:=by
   rcases upk hH hGdiv hc hg with q|q|q|q<;>clear*-q hH<;>omega
  exact valid.near sp0 sp1 fr lev hg ie kw w3 v3 (hL0 (by rw[zero];decide)) xl
   (nearCost hH hGdiv hs info zero np mx ll xx xx4)
 by_cases wr:w<=r
 ·exact far wr (Or.inr (by clear*-near;omega))
 obtain ⟨wq,w2,w5⟩:=pl.peak (hH.trans hg) (lt_of_not_ge wr) (.inl (le_of_not_gt near))
 have ht0:0<=k-r+w:=by
  have hk: -i<=k:=pl.basic.2.1
  have il:i+v<=1:=pl.low.2.2
  have vn:0<=v:=pl.low.2.1
  clear*-hk il vn wr
  omega
 exact valid.main sp0 sp1 fr lev hd ⟨hg,ie,lt_of_not_ge wr,wq,w2,w5⟩ (book.main hH ht mg ht0 hL0 hh4 hh1)
end ProximityPrize.SubmissionBinaryLower.ube
end
section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 5400
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
def uiR (m:Mode53) (P:ℤ) (db dt back δ R z K U y low b v a boost sp:ℚ):Prop:=
 ∃j c x S:ℚ,Band53 P z y j c x/\Fee53 m z y (8*z+2*K-4*U-4*R) S/\
  (m=.f-> 4*S+48*P<=24*(8*z+(y-4*z)))/\
  (∀ d:Line53,u9U m P d-> 0<=d.total P db dt (back+boost) δ R z K U y low b v a j c x S)/\
  (∀ d:Line53,ub6 m P d-> 0<=d.total P db dt back δ R z K U y low b v a j c x S)/\
  ∀ (d:Line53) (u73:ℤ),0<=d.n-> 0<=d.p-> 0<=d.l-> weh m P d u73->
    0<=d.total P db dt back δ R z K U y low b v a j c x S+u73*sp
theorem uiR.qy1 {m:Mode53} {P:ℤ} {db dt back δ R z K U y low b v a boost sp:ℚ}
 (w:uiR m P db dt back δ R z K U y low b v a boost sp):
 uARa m P db dt back δ R z K U y low b v a boost:=by
 obtain ⟨j,c,x,S,band,fee,extra,pb,p,_⟩:=w
 exact ⟨j,c,x,S,band,fee,extra,pb,p⟩
theorem uCSz {P H db dt back δ R z K U y low b v a j c x S k i p L:ℤ}
  (hk:2*k=K) (hi:i<=low) (hp:p<=back) (hl:L<= -P)
  (lev:ubJ P H)
  (d:Line53) (u73 sp:ℤ) (hn:0<=d.n) (hb:0<=d.p) (hd:0<=d.l)
  (sum:0<=d.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-d.offset*dt) (524288+z)
   c b v i p (2*δ) z L x S j+u73*sp):
  0<=d.total P db dt back δ R z K U y low b v a j c x S+(u73:ℚ)*(sp:ℚ):=by
 have ll:d.l*L<=d.l*(-P):=by
  exact mul_le_mul_of_nonneg_left hl hd
 have up:0<=d.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-d.offset*dt) (524288+z)
   c b v low back (2*δ) z (-P) x S j+u73*sp:=by
  unfold Line53.val at sum ⊢
  linarith only[sum,ll,mul_le_mul_of_nonneg_left hi hn,mul_le_mul_of_nonneg_left hp hb]
 have rat:=Int.cast_le (R:=ℚ) |>.mpr up
 unfold Line53.val at rat
 unfold Line53.total
 push_cast at rat
 rw[<- hk,Int.cast_mul,Int.cast_ofNat,mul_div_cancel_left₀ _ (by norm_num:(2:ℚ)≠0)]
 exact rat
theorem uAo2 {m:Mode53} {H db dt back δ R z K U y low b v a j c x S k i p L lift paid sp:ℤ} (inc:paid<=back+lift)
  (caps:ucG.Joint53 H z y j) (extra:H=32->y=2048->z=0->j<=1800\/c<=0) (zn:0<=z) (mn:4*z+2*H<=y)
  (cc:4*c<=4*z+y) (xx:4*x<=8*z+y) (dz:H∣z) (dy:2*H∣y) (dc:2*H∣c) (dx:H∣x)
  (hk:2*k=K) (hi:i<=low) (hp:p<=back) (hl:L<= -H)
  (fee:Fee53 m z y (8*(z:ℚ)+2*K-4*U-4*R) S)
  (ffee:m=.f-> 4*S+48*H<=24*(8*z+(y-4*z)))
  (sum:∀(P:ℤ) (d:Line53),ubJ P H-> ub6 m P d->
   0<=d.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-d.offset*dt) (524288+z)
    c b v i p (2*δ) z L x S j)
  (sumSp:∀(P:ℤ) (d:Line53) (u73:ℤ),ubJ P H-> 0<=d.n-> 0<=d.p-> 0<=d.l-> weh m P d u73->
   0<=d.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-d.offset*dt) (524288+z)
    c b v i p (2*δ) z L x S j+u73*sp)
  (sumB:∀(P:ℤ) (d:Line53),ubJ P H-> u9U m P d->
   0<=d.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-d.offset*dt) (524288+z)
    c b v i paid (2*δ) z L x S j):
  uiR m (min H 2048) db dt back δ R z K U y low b v a lift sp:=by
 have lev:ubJ (min H 2048) H:=by unfold ubJ;split<;>omega
 have ll:=le_trans hl (neg_le_neg (min_le_left H 2048))
 refine ⟨j,c,x,S,band53 caps extra zn mn cc xx dz dy dc dx,fee,?_,?_,?_,?_⟩
 ·intro hm
  have f:=ffee hm
  have fm:min H 2048<=H:=min_le_left _ _
  exact_mod_cast (show 4*S+48*min H 2048<=24*(8*z+(y-4*z)) by omega)
 ·intro d eligible
  have h:=uCSu hk hi inc ll lev d eligible (sumB _ d lev eligible)
  rw[Int.cast_add] at h
  exact h
 ·intro d eligible
  exact uAh1 hk hi hp (.inl ll) lev d eligible (sum _ d lev eligible)
 ·intro d u73 hn hb hd hv
  exact uCSz hk hi hp ll lev d u73 sp hn hb hd (sumSp _ d u73 lev hn hb hd hv)
end ProximityPrize.SubmissionBinaryLower.ube.ubf
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
def VBx (db dt back δ degR zDen degK degU degY nLow nOne nThree a:ℚ) (boost:ℚ:=0) (sp:ℚ:=0):Prop:=
 (uAYj db dt back δ degR zDen degK degU degY nLow nOne nThree/\
  uADP 16 db dt back δ degR zDen degK degU degY nLow nOne nThree a boost sp)\/
  (∃ (m:Mode53) (P:ℤ),m≠.even/\uwV P/\(m=.f-> P≠128)/\
  (m=.g-> uAYs P db dt back δ degR zDen degK degU degY nLow nOne nThree/\
   uADP P db dt back δ degR zDen degK degU degY nLow nOne nThree a boost sp)/\
  upH m P db dt back δ degR zDen degK degU degY nLow nOne nThree a/\
  (m≠.g-> uiR m P db dt back δ degR zDen degK degU degY nLow nOne nThree a boost sp))
end ProximityPrize.SubmissionBinaryLower.ube.ubf
namespace ProximityPrize.SubmissionBinaryLower.ucl
open ube
def uAZH (x:ℕ->ℚ) (z db dt back δ:ℚ) (boost:ℚ:=0):Prop:=
 ((ufj x/\lossE x/\ubf.VBx db dt back δ (x 14) ((x 18-x 19)/2) (x 10)
  (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost (x 23))\/
 (upy x/\uo1 x/\u9V x z db dt back δ))\/
 (ufj x/\lossE x/\(ubf.uiR .f 16 db dt back δ (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost (x 23)\/
  ubf.uiR .p 16 db dt back δ (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost (x 23)))
end ProximityPrize.SubmissionBinaryLower.ucl
end
