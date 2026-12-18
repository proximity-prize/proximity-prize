import ProximityPrize.SubmissionBinaryLower.Read53
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000
open Point39 B6407NativePlace
open B6401Params B6407Table4Common B6407TerminalResultant
open B6430Wall1Hasse2
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
def Point39.Line53.atSite (d:Line53) (n:TerminalPointNumbers)
  (db dt δ b v i p c L xT yT:ℤ):ℤ :=
 d.val (n.determinantRoot-2*db-dt) (2*n.terminalDenominator+n.finalSource-db-dt-δ)
  n.finalSource (n.secondNumerator-n.firstDirection+db-δ) (n.leading-n.leading%2) n.secondNumerator
  c b v i p (2*δ) n.secondDenominator L xT yT (if 0<n.secondNumerator then n.finalSource else 0)
theorem Point39.Line53.lift {n:TerminalPointNumbers} {d:Line53}
  {db dt δ b v i p c L xT yT a:ℤ} (an:0≤d.a)
  (le:a-a%2+2*(2*δ)-2*(δ%2)≤n.leading-n.leading%2)
  (pr:0≤d.price (n.determinantRoot-2*db-dt) (2*n.terminalDenominator+n.finalSource-db-dt-δ+δ%2)
  n.finalSource (n.secondNumerator-n.firstDirection+db-δ+δ%2) a n.secondNumerator
  c b v i p (2*δ) (δ%2) n.secondDenominator L xT yT (if 0<n.secondNumerator then n.finalSource else 0)):
  0≤d.atSite n db dt δ b v i p c L xT yT:=by
 unfold Line53.atSite
 rw [Line53.price,add_sub_cancel_right,add_sub_cancel_right] at pr
 unfold Line53.val at pr ⊢
 linarith only [pr,mul_le_mul_of_nonneg_left le an]
theorem TMove51.local53 {db dt δ bc cash:ℤ} {kind:TerminalSiteKind} {n:TerminalPointNumbers}
  (mv:TMove51 db dt δ kind n) (pr:TerminalPointRows kind n)
  (bc0:0≤bc) (bci:bc≤kind.lowAllowance) (bcz:kind=.zero → bc=0)
  (so:4*kind.threeCredit-3*kind.lowAllowance+bc≤n.resultantDirection)
  (pn:0≤cash) (ticket:Ticket53 kind n db dt cash)
  {H b L h c S:ℤ} {m:Mode53}
  (hH:16≤H) (h16:16∣H)
  (hGdiv:H∣n.secondNumerator) (hzdiv:H∣n.secondDenominator)
  (hc:c=n.secondNumerator-H*((n.secondNumerator/H)%2))
  (hb:H*b=4*(n.secondDenominator+n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+
   (n.secondNumerator-n.firstDirection)))
  (hL: -H≤L) (hL0:b%2=0→0≤L) (hh: -2≤h) (hh0:n.secondNumerator=0→4∣b→0≤h)
  (hh4:4∣b→ -1≤h) (hh1:n.secondNumerator=H→0<b→b%4=1→0≤h)
  (book:m.book H n.secondNumerator n.secondDenominator b (m.bare b) S)
  (pole:m=.p ∨ m=.a → n.secondNumerator=0 → b= -1 → -1≤h)
  (hn:m=.f → 0<n.secondNumerator →
   n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+(n.secondNumerator-n.firstDirection)<0 →
   n.leading+2*n.secondNumerator≤n.determinantRoot+2*(n.secondNumerator-n.firstDirection) ∨
   n.secondNumerator+n.firstDenominator-n.crossPolynomial≤
    n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+(n.secondNumerator-n.firstDirection))
  (hnear:0<n.secondNumerator →
   0<n.leading+2*n.secondNumerator-(n.secondNumerator-n.firstDirection)-(2*n.terminalDenominator+n.finalSource) →
   0<n.secondNumerator+n.firstDenominator-n.crossPolynomial →
   b=0 ∧ ∃ν:ℤ,0<ν ∧
    4*min (n.leading+2*n.secondNumerator-(n.secondNumerator-n.firstDirection)-(2*n.terminalDenominator+n.finalSource))
     (n.secondNumerator+n.firstDenominator-n.crossPolynomial)≤H*ν ∧
    H*(ν-ν%2)≤L ∧ ν-2≤h ∧ (4≤ν→3≤h) ∧ m.book H n.secondNumerator n.secondDenominator b ν S)
  {P:ℤ} {d:Line53} (an:0≤d.a) (lev:Level53 P H) (valid:Rules53 m P d):
  0≤d.atSite n db dt δ bc kind.threeCredit kind.lowAllowance cash c L (H*h) (H*S):=by
 obtain ⟨a,pl,le,eq⟩:=mv.place53 pr bc0 bci bcz so pn ticket
 apply Line53.lift an le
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
  linarith only [hb]
 have hd:=fourD53 hzdiv bet
 have zn:=pr.second_denominator_nonneg
 obtain ⟨cn,hcases,_⟩:=charge_properties H G c hH pr.second_numerator_nonneg hGdiv hc
 have fr:Frame53 k r e w a H G c bc v i cash (2*δ) (δ%2) n.secondDenominator L (H*h):=
  pl.frame hH h16 hGdiv hc cn bc0 bci zn hL (by nlinarith only [hH,hh])
 change 0≤d.price k r e w a G c bc v i cash (2*δ) (δ%2) n.secondDenominator L (H*h)
  (H*S) (if 0<G then e else 0)
 rcases hcases with gz|ge
 ·change G=0 at gz
  have st:=pl.zero gz
  change m.book H G _ _ _ _ at book
  rw [gz] at fr book ⊢
  rw [ite_eq_right (lt_irrefl _)]
  exact valid.zero fr lev hd st (book.zero hH zn hzdiv (by linarith only [bet])
   hL0 (hh0 gz) (fun pm=>pole pm gz))
 have hg:H≤G:=by clear * - ge hH;omega
 have gp:0<G:=by omega
 have gz:n.secondDenominator=0:=by
  rcases pr.coprime_second with t|t
  ·exact (gp.ne' t).elim
  exact t
 have ht:H*b=4*(k-r+w):=by linarith only [bet,gz]
 have mg:1≤G/H:=(Int.le_ediv_iff_mul_le (by omega:0<H)).mpr (by rw [one_mul];exact hg)
 have ie: i+v≤e:=(pl.pos gp).1
 have cp:2*n.crossPolynomial≤r+i:=(pl.pos gp).2
 obtain ⟨eq1,eq2⟩:=eq gp
 rw [ite_eq_left gp]
 have far:w≤r → (2*G-i≤r ∨ 2*G+a≤w+r) →
   0≤d.price k r e w a G c bc v i cash (2*δ) (δ%2) n.secondDenominator L (H*h) (H*S) e:=by
  intro up ca
  refine valid.far fr lev hd hg ie up ca (far_parity6438 (K:=k) (r:=r) (w:=w) hH ht hL0)
   (book.far hH ht mg hh1 ?_)
  intro mf neg
  rcases hn mf gp (kt ▸ neg) with h1|h1
  ·left
   change n.leading-(n.determinantRoot+2*(G-n.firstDirection))=a-(k+2*w) at eq2
   change n.leading+2*G≤n.determinantRoot+2*(G-n.firstDirection) at h1
   linarith only [h1,eq2]
  right
  change G+n.firstDenominator-n.crossPolynomial≤n.determinantRoot-
   (2*n.terminalDenominator+n.finalSource)+(G-n.firstDirection) at h1
  linarith only [h1,kt,cp,pr.first_denominator_nonneg]
 by_cases gc:G≤n.crossPolynomial
 ·exact far (pl.far gp gc).2 (Or.inl (pl.far gp gc).1)
 have ps:=(wall1_caseB_lt pr gp (lt_of_not_ge gc)).2.2.2.1
 by_cases near:0<a+2*G-w-r
 ·have nq:=hnear gp
  change n.leading+2*G-(G-n.firstDirection)-(2*n.terminalDenominator+n.finalSource)=a+2*G-w-r at eq1
  change 0<n.leading+2*G-(G-n.firstDirection)-(2*n.terminalDenominator+n.finalSource) → _ at nq
  obtain ⟨zero,ν,np,nm,ll,xx,xx4,extra⟩:=nq (eq1.symm ▸ near) ps
  have kw:k=r-w:=by rw [zero,mul_zero] at ht;linarith only [ht]
  obtain ⟨w3,v3⟩:=pl.near gp (lt_of_not_ge gc) kw
  have mx:4*(a+2*G-w-r)≤H*ν ∨ 4*G-2*(r+i)≤H*ν:=by
   change 4*min (n.leading+2*G-(G-n.firstDirection)-(2*n.terminalDenominator+n.finalSource))
    (G+n.firstDenominator-n.crossPolynomial)≤H*ν at nm
   rw [eq1] at nm
   rcases min_cases (a+2*G-w-r) (G+n.firstDenominator-n.crossPolynomial) with hq|hq
   ·rw [hq.1] at nm
    exact .inl nm
   rw [hq.1] at nm
   right
   linarith only [cp,pr.first_denominator_nonneg,nm]
  have xl: -H≤H*h:=by nlinarith only [hH,hh4 (by rw [zero];exact dvd_zero 4)]
  obtain ⟨_,info⟩:=extra.info mg zero.ge np.le
  have hs:G=H ∨ 2*H≤G:=by
   rcases charge37 hH hGdiv hc hg with q|q|q|q <;> clear * - q hH <;> omega
  exact valid.near fr lev hg ie kw w3 v3 (hL0 (by rw [zero];decide)) xl
   (nearCost hH hGdiv hs info zero np mx ll xx xx4)
 by_cases wr:w≤r
 ·exact far wr (Or.inr (by clear * - near;omega))
 obtain ⟨wq,w2,w5⟩:=pl.peak (hH.trans hg) (lt_of_not_ge wr) (.inl (le_of_not_gt near))
 have ht0:0≤k-r+w:=by
  have hk: -i≤k:=pl.basic.2.1
  have il:i+v≤1:=pl.low.2.2
  have vn:0≤v:=pl.low.2.1
  clear * - hk il vn wr
  omega
 exact valid.main fr lev hd ⟨hg,ie,lt_of_not_ge wr,wq,w2,w5⟩ (book.main hH ht mg ht0 hL0 hh4 hh1)
theorem TMove51.even53 {db dt δ bc cash:ℤ} {kind:TerminalSiteKind} {n:TerminalPointNumbers}
  (mv:TMove51 db dt δ kind n) (pr:TerminalPointRows kind n)
  (bc0:0≤bc) (bci:bc≤kind.lowAllowance) (bcz:kind=.zero → bc=0)
  (so:4*kind.threeCredit-3*kind.lowAllowance+bc≤n.resultantDirection)
  (pn:0≤cash) (ticket:Ticket53 kind n db dt cash)
  {H c:ℤ} (hH:16≤H) (h16:16∣H)
  (hGdiv:H∣n.secondNumerator)
  (hc:c=n.secondNumerator-H*((n.secondNumerator/H)%2))
  (km:H∣2*(n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+
   (n.secondNumerator-n.firstDirection)))
  {P:ℤ} {d:Line53} (an:0≤d.a) (dz:d.z=0) (lev:Level53 P H) (valid:EvenRules53 P d):
  0≤d.atSite n db dt δ bc kind.threeCredit kind.lowAllowance cash c 0 0 0:=by
 obtain ⟨a,pl,le,eq⟩:=mv.place53 pr bc0 bci bcz so pn ticket
 apply Line53.lift an le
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
 have hd:H∣2*(k-r+w):=by rw [kt];exact km
 obtain ⟨cn,hcases,_⟩:=charge_properties H G c hH pr.second_numerator_nonneg hGdiv hc
 have fr:Frame53 k r e w a H G c bc v i cash (2*δ) (δ%2) 0 0 0:=
  pl.frame hH h16 hGdiv hc cn bc0 bci le_rfl (by omega) (by omega)
 suffices vv:0≤d.price k r e w a G c bc v i cash (2*δ) (δ%2) 0 0 0 0
   (if 0<G then e else 0) by
  simpa only [Line53.price,Line53.val,dz,zero_mul] using vv
 rcases hcases with gz|ge
 ·change G=0 at gz
  have st:=pl.zero gz
  rw [gz] at fr ⊢
  rw [ite_eq_right (lt_irrefl _)]
  apply valid.zero fr lev hd st
  change k-r+w=0 ∨ H≤2*(k-r+w) ∨ 2*(k-r+w)≤ -H
  obtain ⟨s,hs⟩:=hd
  rcases (show s=0 ∨ 1≤s ∨ s≤ -1 by omega) with hr|hr|hr
  ·left;rw [hr,mul_zero] at hs;omega
  ·right;left;nlinarith only [hs,hr,hH]
  right;right;nlinarith only [hs,hr,hH]
 have hg:H≤G:=by clear * - ge hH;omega
 have gp:0<G:=by omega
 have ie: i+v≤e:=(pl.pos gp).1
 rw [ite_eq_left gp]
 by_cases up:w≤r+i
 ·exact valid.small fr lev hd hg ie up
 have hw:r<w:=by have t:0≤ i:=pl.low.1;clear * - up t;omega
 obtain ⟨wq,w2,w5⟩:=pl.peak (hH.trans hg) hw (.inr (lt_of_not_ge up))
 exact valid.main fr lev hd ⟨hg,ie,hw,wq,w2,w5⟩
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
