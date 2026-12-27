import ProximityPrize.SubmissionBinaryLower.Extra53
set_option linter.all false
set_option Elab.async false
section ProofsLiftJetPrice73
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
theorem liftJetPrice73 {mode:FifthJet.Branch} {sel:FifthJet.Trial} {P C E:ℤ} {d:Line53}
 (h:JEligible72 mode sel P d C E):JEligibleB72 mode sel P d C E:=by
 obtain ⟨a0,b0,c0,q⟩:=h
 refine ⟨a0,b0,c0,?_⟩
 have up {k r e w a G c b v i p T u z L xT yT j yW yJ:ℤ}
   (v0:0≤d.price k r e w a G c b v i p T u z L xT yT j+C*yW+E*yJ):
   0≤d.price k r e w a G c b v i (p+25*max (T-2) 0) T u z L xT yT j+C*yW+E*yJ:=by
  unfold Line53.price Line53.val at v0 ⊢
  linarith only [v0,mul_nonneg b0 (le_max_right (T-2) 0)]
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb hz cost mix jc jz _ _
  exact up (q.zero h lev hb hz cost mix jc jz)
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb hg ie hw hf hp cost mix jc
  exact up (q.far h lev hb hg ie hw hf hp cost mix jc)
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hl hx cost mix jc jl
  exact up (q.near h lev hg ie hk hs hv hl hx cost mix jc jl)
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb high cost ry my rj mj jl _
  exact up (q.main h lev hb high cost ry my rj mj jl)
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLiftJetPrice73

section ProofsAuxBudget70
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option maxHeartbeats 2700000
set_option maxRecDepth 7400
open Point39 B6407NativePlace
open B6401Params B6407Table4Common B6407TerminalResultant
open B6430Wall1Hasse2
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
namespace Point39
def solo70:Spec:=⟨-4,0,-4,-2,-2,0,0,12,-4,-4,-4,2,4,-2,-4,-4,-2,false,4,2⟩
def soloMain70 (H t G L xT yT:ℤ): Prop :=
 (2*H≤G → solo70.rest*H≤ yT) ∧
 (G=2*H → 4*t≤9*H∨(4*t=10*H∧0≤L)∨11*H≤4*t) ∧
 (G=3*H → 4*t≤15*H∨(4*t=16*H∧0≤L ∧ -H≤xT)∨17*H≤4*t) ∧
 (G=H → Main solo70 H t L xT yT) ∧
 (G=H → 7*H≤4*t → (4*t=7*H ∧ -6*H≤yT)∨8*H≤4*t)
structure SoloRules70 (P:ℤ) (d:Line53):Prop where
 zero:∀ {k r e w a H c b v i p T u z L xT yT:ℤ},
  Frame53 k r e w a H 0 c b v i p T u z L xT → Level53 P H → H∣4*(k-r+w) →
  Zero53 k r e w v i → Zero solo70 H (k-r+w) z L xT yT →
  0≤d.price k r e w a 0 c b v i p T u z L xT yT 0
 far:∀ {k r e w a H G c b v i p T u z L xT yT:ℤ},
  Frame53 k r e w a H G c b v i p T u z L xT → Level53 P H → H∣4*(k-r+w) →
  H≤G → i+v≤e → w≤r → (2*G-i≤r∨2*G+a≤w+r) →
  (4*(k-r+w)≤H∨(4*(k-r+w)=2*H∧0≤L)∨3*H≤4*(k-r+w)) →
  solo70.low*H+solo70.penalty*min 0 (4*(k-r+w))≤yT →
  0≤d.price k r e w a G c b v i p T u z L xT yT e
 near:∀ {k r e w a H G c b v i p T u z L xT yT:ℤ},
  Frame53 k r e w a H G c b v i p T u z L xT → Level53 P H →
  H≤G → i+v≤e → k=r-w → 3*w≤2*r+3*i-4*v → (v=1 → 2≤r) → 0≤L → -H≤xT →
  Near solo70 G H a r w i L xT yT → 0≤d.price k r e w a G c b v i p T u z L xT yT e
 main:∀ {k r e w a H G c b v i p T u z L xT yT:ℤ},
  Frame53 k r e w a H G c b v i p T u z L xT → Level53 P H → H∣4*(k-r+w) →
  High53 k r e w a H G b v i → soloMain70 H (k-r+w) G L xT yT →
  0≤d.price k r e w a G c b v i p T u z L xT yT e

theorem soloMainOf70 {H G z b t h L S:ℤ} (book:Info solo70 (G/H) b 0 S z)
  (hH:16≤H) (hb:H*b=4*t) (mg:1≤G/H) (ht:0≤t)
  (hL0:b%2=0→0≤L) (hh4:4∣b→ -1≤h) (hh1:G=H→0<b→b%4=1→0≤h):
  soloMain70 H t G L (H*h) (H*S):=by
 have tm:=costMainMult37 hH hb hL0 hh4
 have bt:0≤b:=by by_contra! h';nlinarith only[hb,ht,h',hH]
 have lp:=book
 have seven (eq:G=H) (hi:7*H≤4*t):(4*t=7*H∧ -6*H≤H*S)∨8*H≤4*t:=by
  have bg:7≤b:=by by_contra! h';nlinarith only[hb,h',hH,hi]
  rcases eq_or_lt_of_le bg with b7|b8
  ·have hp:G/H=1:=by rw[eq,Int.ediv_self (by omega:H≠0)]
   have bb:=lp.m7 hp bg
   change -4≤S at bb
   exact Or.inl ⟨by rw[←b7] at hb;omega,by nlinarith only[bb,hH]⟩
  exact Or.inr (by nlinarith only[hb,hH,show 8≤b by omega])
 refine ⟨?_,fun _=>tm.1,fun _=>tm.2,fun e=>mainCost hH hb ht hL0 hh4 (hh1 e) lp e,
  seven⟩
 intro ge
 have mt:2≤G/H:=(Int.le_ediv_iff_mul_le (by omega:0<H)).mpr ge
 nlinarith only[lp.mult mt bt,hH]

end Point39
theorem TMove51.singleCharge70 {db dt δ bc cash:ℤ} {kind:TerminalSiteKind} {n:TerminalPointNumbers}
  (mv:TMove51 db dt δ kind n) (pr:TerminalPointRows kind n)
  (bc0:0≤bc) (bci:bc≤kind.lowAllowance) (bcz:kind=.zero → bc=0)
  (so:4*kind.threeCredit-3*kind.lowAllowance+bc≤n.resultantDirection)
  (pn:0≤cash) (ticket:Ticket53 kind n db dt cash)
  {H b L h c S:ℤ}
  (hH:16≤H) (h16:16∣H)
  (hGdiv:H∣n.secondNumerator) (hzdiv:H∣n.secondDenominator)
  (hc:c=n.secondNumerator-H*((n.secondNumerator/H)%2))
  (hb:H*b=4*(n.secondDenominator+n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+
   (n.secondNumerator-n.firstDirection)))
  (hL: -H≤L) (hL0:b%2=0→0≤L) (hh: -2≤h) (hh0:n.secondNumerator=0→4∣b→0≤h)
  (hh4:4∣b→ -1≤h) (hh1:n.secondNumerator=H→0<b→b%4=1→0≤h)
  (book:Info solo70 (n.secondNumerator/H) b 0 S n.secondDenominator)
  (pole:n.secondNumerator=0 → b= -1 → -1≤h)
  (hnear:0<n.secondNumerator →
   0<n.leading+2*n.secondNumerator-(n.secondNumerator-n.firstDirection)-(2*n.terminalDenominator+n.finalSource) →
   0<n.secondNumerator+n.firstDenominator-n.crossPolynomial →
   b=0∧∃ν:ℤ,0<ν ∧
    4*min (n.leading+2*n.secondNumerator-(n.secondNumerator-n.firstDirection)-(2*n.terminalDenominator+n.finalSource))
     (n.secondNumerator+n.firstDenominator-n.crossPolynomial)≤H*ν ∧
    H*(ν-ν%2)≤L∧ν-2≤h∧(4≤ν→3≤h)∧Info solo70 (n.secondNumerator/H) b ν S n.secondDenominator)
  {P:ℤ} {d:Line53} (lev:Level53 P H) (valid:SoloRules70 P d):
  0≤d.atSite n db dt δ bc kind.threeCredit kind.lowAllowance cash c L (H*h) (H*S):=by
 obtain ⟨a,pl,le,ll,lim,eq⟩:=mv.place53 pr bc0 bci bcz so pn ticket
 apply Line53.lift ll le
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
 have hd:=fourD53 hzdiv bet
 have zn:=pr.second_denominator_nonneg
 obtain ⟨cn,hcases,_⟩:=charge_properties H G c hH pr.second_numerator_nonneg hGdiv hc
 have fr:Frame53 k r e w a H G c bc v i cash (2*δ) (δ%2) n.secondDenominator L (H*h):=
  pl.frame hH h16 hGdiv hc cn bc0 bci zn hL (by nlinarith only[hH,hh]) lim
 change 0≤d.price k r e w a G c bc v i cash (2*δ) (δ%2) n.secondDenominator L (H*h)
  (H*S) (if 0<G then e else 0)
 rcases hcases with gz|ge
 ·change G=0 at gz
  have st:=pl.zero gz
  change Info solo70 (G/H) b 0 S _ at book
  rw[gz] at fr book ⊢
  rw[ite_eq_right (lt_irrefl _)]
  exact valid.zero fr lev hd st (zeroCost _ hH zn hzdiv (by linarith only[bet])
   hL0 (hh0 gz) (pole gz) book)
 have hg:H≤G:=by clear * - ge hH;omega
 have gp:0<G:=by omega
 have gz:n.secondDenominator=0:=by
  rcases pr.coprime_second with t|t
  ·exact (gp.ne' t).elim
  exact t
 have ht:H*b=4*(k-r+w):=by linarith only[bet,gz]
 have mg:1≤G/H:=(Int.le_ediv_iff_mul_le (by omega:0<H)).mpr (by rw[one_mul];exact hg)
 have ie: i+v≤e:=(pl.pos gp).1
 have cp:2*n.crossPolynomial≤r+i:=(pl.pos gp).2
 obtain ⟨eq1,eq2⟩:=eq gp
 rw[ite_eq_left gp]
 have far:w≤r → (2*G-i≤r∨2*G+a≤w+r) →
   0≤d.price k r e w a G c bc v i cash (2*δ) (δ%2) n.secondDenominator L (H*h) (H*S) e:=by
  intro up ca
  refine valid.far fr lev hd hg ie up ca (far_parity6438 (K:=k) (r:=r) (w:=w) hH ht hL0)
   (farCost (K:=k) (w:=w) (r:=r) hH ht book)
 by_cases gc:G≤n.crossPolynomial
 ·exact far (pl.far gp gc).2 (Or.inl (pl.far gp gc).1)
 have ps:=(wall1_caseB_lt pr gp (lt_of_not_ge gc)).2.2.2.1
 by_cases near:0<a+2*G-w-r
 ·have nq:=hnear gp
  change n.leading+2*G-(G-n.firstDirection)-(2*n.terminalDenominator+n.finalSource)=a+2*G-w-r at eq1
  change 0<n.leading+2*G-(G-n.firstDirection)-(2*n.terminalDenominator+n.finalSource) → _ at nq
  obtain ⟨zero,ν,np,nm,ll,xx,xx4,extra⟩:=nq (eq1.symm ▸ near) ps
  have kw:k=r-w:=by rw[zero,mul_zero] at ht;linarith only[ht]
  obtain ⟨w3,v3⟩:=pl.near gp (lt_of_not_ge gc) kw
  have mx:4*(a+2*G-w-r)≤H*ν∨4*G-2*(r+i)≤H*ν:=by
   change 4*min (n.leading+2*G-(G-n.firstDirection)-(2*n.terminalDenominator+n.finalSource))
    (G+n.firstDenominator-n.crossPolynomial)≤H*ν at nm
   rw[eq1] at nm
   rcases min_cases (a+2*G-w-r) (G+n.firstDenominator-n.crossPolynomial) with hq|hq
   ·rw[hq.1] at nm
    exact .inl nm
   rw[hq.1] at nm
   right
   linarith only[cp,pr.first_denominator_nonneg,nm]
  have xl: -H≤H*h:=by nlinarith only[hH,hh4 (by rw[zero];exact dvd_zero 4)]
  have info:=extra
  have hs:G=H∨2*H≤G:=by
   rcases charge37 hH hGdiv hc hg with q|q|q|q<;>clear * - q hH<;>omega
  exact valid.near fr lev hg ie kw w3 v3 (hL0 (by rw[zero];decide)) xl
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
 exact valid.main fr lev hd ⟨hg,ie,lt_of_not_ge wr,wq,w2,w5⟩ (soloMainOf70 book hH ht mg ht0 hL0 hh4 hh1)

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end ProofsAuxBudget70
