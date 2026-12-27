import ProximityPrize.SubmissionBinaryLower.GridWitness72
set_option linter.all false
set_option maxHeartbeats 4800000
set_option maxRecDepth 6300
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
open Point39 B6407NativePlace
open B6401Params B6407Table4Common B6407TerminalResultant
open B6430Wall1Hasse2
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
namespace Point39

theorem infoJet72 {mode:FifthJet.Branch} {m b ν j V z:ℤ}
 (h:FifthJet.Local mode m b ν j V) (pole:0<z → 0≤V):
 Info (jetSpec72 mode) m b ν V z:=by
 cases mode
 ·exact eInfo h pole
 ·exact dInfo h pole
 ·simp only[FifthJet.Local] at h
  constructor <;> simp [jetSpec72,skipSpec,h.1]

theorem shiftJet72 {mode:FifthJet.Branch} {G H L b ν V:ℤ} (hH:16≤H)
 (h:FifthJet.Local mode (G/H) b ν (L/H) V):jetShift72 mode G H L:=by
 intro hm hg
 subst mode
 subst H
 rw[Int.ediv_self (by omega:G≠0)] at h
 have lo:=h.2 rfl
 constructor
 ·intro l
  exact (Int.le_ediv_iff_mul_le (by omega:0<G)).mp (lo.1 ((Int.le_ediv_iff_mul_le (by omega:0<G)).mpr (by omega)))
 ·intro l
  exact (Int.le_ediv_iff_mul_le (by omega:0<G)).mp (lo.2 ((Int.le_ediv_iff_mul_le (by omega:0<G)).mpr l))

end Point39
theorem TMove51.localTri72 {db dt δ bc cash:ℤ} {kind:TerminalSiteKind} {n:TerminalPointNumbers}
  (mv:TMove51 db dt δ kind n) (pr:TerminalPointRows kind n)
  (bc0:0≤bc) (bci:bc≤kind.lowAllowance) (bcz:kind=.zero → bc=0)
  (so:4*kind.threeCredit-3*kind.lowAllowance+bc≤n.resultantDirection)
  (pn:0≤cash) (ticket:Ticket53 kind n db dt cash)
  {H b L h c S:ℤ} {sel:FifthJet.Trial} {mode:FifthJet.Branch} {C W D V:ℤ}
  (hH:16≤H) (h16:16∣H)
  (hGdiv:H∣n.secondNumerator) (hzdiv:H∣n.secondDenominator)
  (hc:c=n.secondNumerator-H*((n.secondNumerator/H)%2))
  (hb:H*b=4*(n.secondDenominator+n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+
   (n.secondNumerator-n.firstDirection)))
  (hL: -H≤L) (hL0:b%2=0→0≤L) (hh: -2≤h) (hh0:n.secondNumerator=0→4∣b→0≤h)
  (hh4:4∣b→ -1≤h) (hh1:n.secondNumerator=H→0<b→b%4=1→0≤h)
  (book:Mode53.g.book H n.secondNumerator n.secondDenominator b (Mode53.g.bare b) S)
  (pole:n.secondNumerator=0 → b= -1 → -1≤h)
  (aux:Info (TSpec62 sel) (n.secondNumerator/H) b 0 W n.secondDenominator)
  (jinfo:Info (jetSpec72 mode) (n.secondNumerator/H) b 0 V n.secondDenominator)
  (jshift:jetShift72 mode n.secondNumerator H L)
  (three:mode=.d → sel=.psi → n.secondNumerator/H=1 → b=3 → -3≤W)
  (hnear:0<n.secondNumerator →
   0<n.leading+2*n.secondNumerator-(n.secondNumerator-n.firstDirection)-(2*n.terminalDenominator+n.finalSource) →
   0<n.secondNumerator+n.firstDenominator-n.crossPolynomial →
   b=0∧∃ν:ℤ,0<ν ∧
    4*min (n.leading+2*n.secondNumerator-(n.secondNumerator-n.firstDirection)-(2*n.terminalDenominator+n.finalSource))
     (n.secondNumerator+n.firstDenominator-n.crossPolynomial)≤H*ν ∧
    H*(ν-ν%2)≤L∧ν-2≤h∧(4≤ν→3≤h)∧Mode53.g.book H n.secondNumerator n.secondDenominator b ν S∧
    Info (TSpec62 sel) (n.secondNumerator/H) b ν W n.secondDenominator ∧
    Info (jetSpec72 mode) (n.secondNumerator/H) b ν V n.secondDenominator)
  {P:ℤ} {d:Line53} (lev:Level53 P H) (valid:TriRules72 mode sel P d C D):
  0≤d.atSite n db dt δ bc kind.threeCredit kind.lowAllowance cash c L (H*h) (H*S)+C*(H*W)+D*(H*V):=by
 obtain ⟨a,pl,le,ll,lim,eq⟩:=mv.place53 pr bc0 bci bcz so pn ticket
 rw[add_assoc]
 apply Line53.liftMix62 ll le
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
  (H*S) (if 0<G then e else 0)+(C*(H*W)+D*(H*V))
 rcases hcases with gz|ge
 ·change G=0 at gz
  have st:=pl.zero gz
  change Mode53.g.book H G _ _ _ _ at book
  change Info _ (G/H) _ _ _ _ at aux
  change Info _ (G/H) _ _ _ _ at jinfo
  rw[gz] at fr book aux jinfo ⊢
  rw[ite_eq_right (lt_irrefl _)]
  rw[← add_assoc]
  exact valid.zero fr lev hd st (book.zero hH zn hzdiv (by linarith only[bet])
   hL0 (hh0 gz) (fun _=>pole gz)) (zeroCost _ hH zn hzdiv (by linarith only[bet]) hL0 (hh0 gz) (pole gz) aux)
   (zeroCost _ hH zn hzdiv (by linarith only[bet]) hL0 (hh0 gz) (pole gz) jinfo)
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
 rw[ite_eq_left gp,← add_assoc]
 have far:w≤r → (2*G-i≤r∨2*G+a≤w+r) →
   0≤d.price k r e w a G c bc v i cash (2*δ) (δ%2) n.secondDenominator L (H*h) (H*S) e+C*(H*W)+D*(H*V):=by
  intro up ca
  refine valid.far fr lev hd hg ie up ca (far_parity6438 (K:=k) (r:=r) (w:=w) hH ht hL0)
   (book.far hH ht mg hh1 (fun h=>by cases h)) (farCost hH ht aux) (farCost hH ht jinfo)
 by_cases gc:G≤n.crossPolynomial
 ·exact far (pl.far gp gc).2 (Or.inl (pl.far gp gc).1)
 have ps:=(wall1_caseB_lt pr gp (lt_of_not_ge gc)).2.2.2.1
 by_cases near:0<a+2*G-w-r
 ·have nq:=hnear gp
  change n.leading+2*G-(G-n.firstDirection)-(2*n.terminalDenominator+n.finalSource)=a+2*G-w-r at eq1
  change 0<n.leading+2*G-(G-n.firstDirection)-(2*n.terminalDenominator+n.finalSource) → _ at nq
  obtain ⟨zero,ν,np,nm,ll,xx,xx4,extra,aux1,jet1⟩:=nq (eq1.symm ▸ near) ps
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
  obtain ⟨_,info⟩:=extra.info mg zero.ge np.le
  have hs:G=H∨2*H≤G:=by
   rcases charge37 hH hGdiv hc hg with q|q|q|q<;>clear * - q hH<;>omega
  exact valid.near fr lev hg ie kw w3 v3 (hL0 (by rw[zero];decide)) xl
   (nearCost hH hGdiv hs info zero np mx ll xx xx4) (nearCost hH hGdiv hs aux1 zero np mx ll xx xx4)
   (nearCost hH hGdiv hs jet1 zero np mx ll xx xx4) jshift
 by_cases wr:w≤r
 ·exact far wr (Or.inr (by clear * - near;omega))
 obtain ⟨wq,w2,w5⟩:=pl.peak (hH.trans hg) (lt_of_not_ge wr) (.inl (le_of_not_gt near))
 have ht0:0≤k-r+w:=by
  have hk: -i≤k:=pl.basic.2.1
  have il:i+v≤1:=pl.low.2.2
  have vn:0≤v:=pl.low.2.1
  clear * - hk il vn wr
  omega
 refine valid.main fr lev hd ⟨hg,ie,lt_of_not_ge wr,wq,w2,w5⟩ (book.main hH ht mg ht0 hL0 hh4 hh1)
  ?_ (fun eq=>mainCost hH ht ht0 hL0 hh4 (hh1 eq) aux eq)
  ?_ (fun eq=>mainCost hH ht ht0 hL0 hh4 (hh1 eq) jinfo eq) jshift ?_
 ·intro ge
  have mt:2≤G/H:=(Int.le_ediv_iff_mul_le (by omega:0<H)).mpr ge
  have bt:0≤b:=by by_contra! neg;nlinarith only[ht,ht0,neg,hH]
  nlinarith only[aux.mult mt bt,hH]
 ·intro ge
  have mt:2≤G/H:=(Int.le_ediv_iff_mul_le (by omega:0<H)).mpr ge
  have bt:0≤b:=by by_contra! neg;nlinarith only[ht,ht0,neg,hH]
  nlinarith only[jinfo.mult mt bt,hH]
 intro md ps g1 cut
 have gH:n.secondNumerator/H=1:=by change G/H=1;rw[g1,Int.ediv_self (by omega:H≠0)]
 have bb:b=3:=by
  apply mul_left_cancel₀ (by omega:H≠0)
  rw[ht,cut,mul_comm]
 nlinarith only[three md ps gH bb,hH]

namespace Point39
theorem lineSumTri72 {sel:FifthJet.Trial} {mode:FifthJet.Branch} {C W D V:ℤ} {P H db dt back δ R z K U y low b v a j c x S k i p L:ℤ}
  (hk:2*k=K) (hi:i≤low) (hp:p≤back) (hl:L≤ -P)
  (lev:Level53 P H)
  (d:Line53) (eligible:TriEligible72 mode sel P d C D)
  (sum:0≤d.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-d.offset*dt) (524288+z)
   c b v i p (2*δ) z L x S j+C*W+D*V):
  0≤d.total P db dt back δ R z K U y low b v a j c x S+C*W+D*V:=by
 obtain ⟨hn,hb,hd,ok⟩:=eligible
 have ll:d.l*L≤d.l*(-P):=by
  exact mul_le_mul_of_nonneg_left hl hd
 have up:0≤d.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-d.offset*dt) (524288+z)
   c b v low back (2*δ) z (-P) x S j+C*W+D*V:=by
  unfold Line53.val at sum ⊢
  linarith only[sum,ll,mul_le_mul_of_nonneg_left hi hn,mul_le_mul_of_nonneg_left hp hb]
 have rat:=Int.cast_le (R:=ℚ) |>.mpr up
 unfold Line53.val at rat
 unfold Line53.total
 push_cast at rat
 rw[← hk,Int.cast_mul,Int.cast_ofNat,mul_div_cancel_left₀ _ (by norm_num:(2:ℚ)≠0)]
 exact rat
theorem aggregateTri72 {sel:FifthJet.Trial} {mode:FifthJet.Branch} {W V:ℤ} {H db dt back δ R z K U y low b v a j c x S k i p L:ℤ}
  (grid:H=64 → FrameBand72 z y j)
  (caps:B6444Jet.Joint53 H z y j) (extra:H=32→y=2048→z=0→j≤1800∨c≤0) (zn:0≤z) (mn:4*z+2*H≤y)
  (cc:4*c≤4*z+y) (xx:4*x≤8*z+y) (dz:H∣z) (dy:2*H∣y) (dc:2*H∣c) (dx:H∣x)
  (hk:2*k=K) (hi:i≤low) (hp:p≤back) (hl:L≤ -H)
  (fee:Fee53 .g z y (8*(z:ℚ)+2*K-4*U-4*R) S)
  (sum:∀(P:ℤ) (d:Line53),Level53 P H → Eligible53 .g P d →
   0≤d.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-d.offset*dt) (524288+z)
    c b v i p (2*δ) z L x S j)
  (fee2:MixFee62 sel z y (8*(z:ℚ)+2*K-4*U-4*R) W)
  (sum2:∀(P:ℤ) (d:Line53) (C:ℤ),Level53 P H → MixEligible62 sel P d C →
   0≤d.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-d.offset*dt) (524288+z)
    c b v i p (2*δ) z L x S j+C*W)
  (fee3:jetFee72 mode z y V)
  (sum3:∀(P:ℤ) (d:Line53) (C D:ℤ),Level53 P H → TriEligible72 mode sel P d C D →
   0≤d.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-d.offset*dt) (524288+z)
    c b v i p (2*δ) z L x S j+C*W+D*V):
  TriGrid72 (min H 2048) db dt back δ R z K U y low b v a ∧
  ((32255≤y ∨ 320*j≤2097152+133*y ∧ (y≤17248 ∨ 576*j≤2097152+265*y)) →
   EarlyWitness72 (min H 2048) db dt back δ R z K U y low b v a):=by
 have lev:Level53 (min H 2048) H:=by unfold Level53;split<;>omega
 have hh:=le_trans hl (neg_le_neg (min_le_left H 2048))
 have large : min H 2048=2048 → ((z:ℚ)=0∧(c:ℚ)≤0∧(x:ℚ)≤0)∨8192≤(y:ℚ):=by
  intro eq
  have lg:2048≤H:=by omega
  have v:(z=0∧c≤0∧x≤0)∨8192≤y:=by
   rcases le_or_gt 8192 y with t|t
   ·exact .inr t
   have le:y≤2*H:=by
    by_contra! h
    have := Int.le_of_dvd (sub_pos.mpr h) (dvd_sub dy (dvd_refl _))
    omega
   left
   refine ⟨by omega,?_,?_⟩
   ·by_contra! h
    have:=Int.le_of_dvd h dc
    omega
   ·by_contra! h
    have:=Int.le_of_dvd h dx
    omega
  exact_mod_cast v
 refine ⟨?_,?_⟩
 ·exact ⟨mode,sel,j,c,x,S,W,V,(fun hh=>grid (by omega)),band53 caps extra zn mn cc xx dz dy dc dx,fee,
   fun d ok=>lineSum53 hk hi hp (.inl hh) lev d ok (sum _ d lev ok),fee2,
   (fun d C ok=>lineSumMix62 hk hi hp hh lev d ok (sum2 _ d C lev ok)),fee3,large,
   fun d C D ok=>lineSumTri72 hk hi hp hh lev d ok (sum3 _ d C D lev ok)⟩
 intro tight
 exact ⟨sel,j,c,x,S,W,band53 caps extra zn mn cc xx dz dy dc dx,by exact_mod_cast tight,fee,
  fun d ok=>lineSum53 hk hi hp (.inl hh) lev d ok (sum _ d lev ok),fee2,
  fun d C ok=>lineSumMix62 hk hi hp hh lev d ok (sum2 _ d C lev ok)⟩
end Point39
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
