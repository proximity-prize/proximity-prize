import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.WallLaw67
set_option linter.all false
set_option maxHeartbeats 3700000
set_option maxRecDepth 6300
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
open B6407NativePlace B6401Params B6407Table4Common B6407TerminalResultant
open B6430Wall1Hasse2
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
namespace Point39

/-- At a simple pole, the order loss is at most one. A positive
denominator gives the alternative nonnegative fee. -/
structure PoleRules72 (m:Mode53) (P:ℤ) (d:Line53):Prop where
 zero:∀ {k r e w a H c b v i p T u z L xT yT:ℤ},
  Frame53 k r e w a H 0 c b v i p T u z L xT → Level53 P H → H∣4*(k-r+w) →
  Zero53 k r e w v i → m.zero H (k-r+w) z L xT yT →
  (4*(k-r+w)= -H → -H≤xT ∨ 0≤yT) →
  0≤d.price k r e w a 0 c b v i p T u z L xT yT 0
 far:∀ {k r e w a H G c b v i p T u z L xT yT:ℤ},
  Frame53 k r e w a H G c b v i p T u z L xT → Level53 P H → H∣4*(k-r+w) →
  H≤G → i+v≤e → w≤r → (2*G-i≤r∨2*G+a≤w+r) →
  (4*(k-r+w)≤H∨(4*(k-r+w)=2*H∧0≤L)∨3*H≤4*(k-r+w)) →
  m.far H (k-r+w) G a k r w i xT yT →
  0≤d.price k r e w a G c b v i p T u z L xT yT e
 near:∀ {k r e w a H G c b v i p T u z L xT yT:ℤ},
  Frame53 k r e w a H G c b v i p T u z L xT → Level53 P H →
  H≤G → i+v≤e → k=r-w → 3*w≤2*r+3*i-4*v → (v=1 → 2≤r) → 0≤L → -H≤xT →
  Near m.spec G H a r w i L xT yT → 0≤d.price k r e w a G c b v i p T u z L xT yT e
 main:∀ {k r e w a H G c b v i p T u z L xT yT:ℤ},
  Frame53 k r e w a H G c b v i p T u z L xT → Level53 P H → H∣4*(k-r+w) →
  High53 k r e w a H G b v i → m.main H (k-r+w) G L xT yT →
  0≤d.price k r e w a G c b v i p T u z L xT yT e

def EligibleF72 (P:ℤ) (d:Line53):Prop:=
  0≤d.n ∧ 0≤d.p ∧ 0≤d.l ∧ PoleRules72 .f P d

theorem Eligible53.toF72 {P:ℤ} {d:Line53} (h:Eligible53 .f P d):EligibleF72 P d:=by
 obtain ⟨hn,hp,hl,v⟩:=h
 rw[ite_eq_right (by decide)] at v
 exact ⟨hn,hp,hl,(fun a b c e f _ => v.zero a b c e f),@v.far,@v.near,@v.main⟩

def WitnessF72 (P:ℤ) (db dt back δ R z K U y low b v a:ℚ):Prop:=
 ∃j c x S:ℚ,Band53 P z y j c x∧Fee53 .f z y (8*z+2*K-4*U-4*R) S ∧
  (P=128 → y=512 → z=0 → 4*S≤8*max 0 (8*z+2*K-4*U-4*R)) ∧
  ∀ d:Line53,EligibleF72 P d → 0≤d.total P db dt back δ R z K U y low b v a j c x S

theorem WitnessF72.old {P:ℤ} {db dt back δ R z K U y low b v a:ℚ}
 (w:WitnessF72 P db dt back δ R z K U y low b v a):
 Witness53 .f P db dt back δ R z K U y low b v a:=by
 obtain ⟨j,c,x,S,band,fee,_,pr⟩:=w
 exact ⟨j,c,x,S,band,fee,fun d h=>pr d h.toF72⟩
theorem lineSumF72 {P H db dt back δ R z K U y low b v a j c x S k i p L:ℤ}
  (hk:2*k=K) (hi:i≤low) (hp:p≤back) (hl:L≤ -P)
  (lev:Level53 P H)
  (d:Line53) (eligible:EligibleF72 P d)
  (sum:0≤d.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-d.offset*dt) (524288+z)
   c b v i p (2*δ) z L x S j):
  0≤d.total P db dt back δ R z K U y low b v a j c x S:=by
 obtain ⟨hn,hb,hd,ok⟩:=eligible
 have ll:d.l*L≤d.l*(-P):=mul_le_mul_of_nonneg_left hl hd
 have up:0≤d.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-d.offset*dt) (524288+z)
   c b v low back (2*δ) z (-P) x S j:=by
  unfold Line53.val at sum ⊢
  linarith only[sum,ll,mul_le_mul_of_nonneg_left hi hn,mul_le_mul_of_nonneg_left hp hb]
 have rat:=Int.cast_le (R:=ℚ) |>.mpr up
 unfold Line53.val at rat
 unfold Line53.total
 push_cast at rat
 rw[← hk,Int.cast_mul,Int.cast_ofNat,mul_div_cancel_left₀ _ (by norm_num:(2:ℚ)≠0)]
 exact rat
theorem aggregateF72 {H db dt back δ R z K U y low b v a j c x S k i p L:ℤ}
  (caps:B6444Jet.Joint53 H z y j) (extra:H=32→y=2048→z=0→j≤1800∨c≤0) (zn:0≤z) (mn:4*z+2*H≤y)
  (cc:4*c≤4*z+y) (xx:4*x≤8*z+y) (dz:H∣z) (dy:2*H∣y) (dc:2*H∣c) (dx:H∣x)
  (hk:2*k=K) (hi:i≤low) (hp:p≤back) (hl:L≤ -H)
  (fee:Fee53 .f z y (8*(z:ℚ)+2*K-4*U-4*R) S)
  (sh:min H 2048=128 → (y:ℚ)=512 → (z:ℚ)=0 → 4*(S:ℚ)≤8*max 0 (8*(z:ℚ)+2*K-4*U-4*R))
  (sum:∀(P:ℤ) (d:Line53),Level53 P H → EligibleF72 P d →
   0≤d.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-d.offset*dt) (524288+z)
    c b v i p (2*δ) z L x S j):
  WitnessF72 (min H 2048) db dt back δ R z K U y low b v a:=by
 refine ⟨j,c,x,S,band53 caps extra zn mn cc xx dz dy dc dx,fee,sh,?_⟩
 have lev:Level53 (min H 2048) H:=by unfold Level53;split<;>omega
 intro d eligible
 refine lineSumF72 hk hi hp ?_ lev d eligible (sum _ d lev eligible)
 exact le_trans hl (neg_le_neg (min_le_left _ _))
def ExtraF72 (db dt back δ degR zDen degK degU degY nLow nOne nThree a:ℚ):Prop:=
 (Early53 db dt back δ degR zDen degK degU degY nLow nOne nThree ∧
  MixWitness62 16 db dt back δ degR zDen degK degU degY nLow nOne nThree a) ∨
  (∃ (m:Mode53) (P:ℤ),m≠.even∧Levels53 P ∧
  (m=.g → Guard53 P db dt back δ degR zDen degK degU degY nLow nOne nThree ∧
   MixWitness62 P db dt back δ degR zDen degK degU degY nLow nOne nThree a) ∧
  Witness53 m P db dt back δ degR zDen degK degU degY nLow nOne nThree a ∧
  (m=.f → WitnessF72 P db dt back δ degR zDen degK degU degY nLow nOne nThree a))

theorem ExtraF72.old {db dt back δ R z K U y low b v a:ℚ}
 (pr:ExtraF72 db dt back δ R z K U y low b v a):
 Extra53 db dt back δ R z K U y low b v a:=by
 rcases pr with small|⟨m,P,ne,h,mix,w,_⟩
 ·exact .inl small
 exact .inr ⟨m,P,ne,h,mix,w⟩
end Point39
open Point39
theorem TMove51.localF72 {db dt δ bc cash:ℤ} {kind:TerminalSiteKind} {n:TerminalPointNumbers}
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
  (mf:m=.f) (pole: n.secondNumerator=0 → b= -1 → -1≤h)
  (hn:m=.f → 0<n.secondNumerator →
   n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+(n.secondNumerator-n.firstDirection)<0 →
   n.leading+2*n.secondNumerator≤n.determinantRoot+2*(n.secondNumerator-n.firstDirection) ∨
   n.secondNumerator+n.firstDenominator-n.crossPolynomial≤
    n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+(n.secondNumerator-n.firstDirection))
  (hnear:0<n.secondNumerator →
   0<n.leading+2*n.secondNumerator-(n.secondNumerator-n.firstDirection)-(2*n.terminalDenominator+n.finalSource) →
   0<n.secondNumerator+n.firstDenominator-n.crossPolynomial →
   b=0∧∃ν:ℤ,0<ν ∧
    4*min (n.leading+2*n.secondNumerator-(n.secondNumerator-n.firstDirection)-(2*n.terminalDenominator+n.finalSource))
     (n.secondNumerator+n.firstDenominator-n.crossPolynomial)≤H*ν ∧
    H*(ν-ν%2)≤L∧ν-2≤h∧(4≤ν→3≤h)∧m.book H n.secondNumerator n.secondDenominator b ν S)
  {P:ℤ} {d:Line53} (lev:Level53 P H) (valid:PoleRules72 m P d):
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
  change m.book H G _ _ _ _ at book
  rw[gz] at fr book ⊢
  rw[ite_eq_right (lt_irrefl _)]
  refine valid.zero fr lev hd st (book.zero hH zn hzdiv (by linarith only[bet])
   hL0 (hh0 gz) (fun _=>pole gz)) ?_
  intro hneg
  rcases eq_or_lt_of_le zn with zz|zz
  ·have be:b= -1:=by
    apply mul_left_cancel₀ (show H≠0 by omega)
    rw[bet,←zz]
    omega
   left
   nlinarith only[hH,pole gz be]
  ·subst m
   right
   change FifthJet.Trial.TableC47 (0/H) (n.secondDenominator/H) b (min 0 b) S at book
   obtain ⟨d,hdz⟩:=hzdiv
   have pd:0<d:=by by_contra! h;nlinarith only[hdz,hH,zz,h]
   have pd':0<n.secondDenominator/H:=by rw[hdz,Int.mul_ediv_cancel_left _ (by omega:H≠0)];exact pd
   have v:=book.2.1 (by simp) pd'
   have nb:0≤b:=by
    have hh:n.secondDenominator≥H:=by nlinarith only[hdz,pd,hH]
    by_contra! hb0
    have aux:0<H*b:=by omega
    nlinarith only[aux,hH,hb0]
   exact mul_nonneg (by omega) (by omega)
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
   (book.far hH ht mg hh1 ?_)
  intro mf neg
  rcases hn mf gp (kt ▸ neg) with h1|h1
  ·left
   change n.leading-(n.determinantRoot+2*(G-n.firstDirection))=a-(k+2*w) at eq2
   change n.leading+2*G≤n.determinantRoot+2*(G-n.firstDirection) at h1
   linarith only[h1,eq2]
  right
  change G+n.firstDenominator-n.crossPolynomial≤n.determinantRoot-
   (2*n.terminalDenominator+n.finalSource)+(G-n.firstDirection) at h1
  linarith only[h1,kt,cp,pr.first_denominator_nonneg]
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
  obtain ⟨_,info⟩:=extra.info mg zero.ge np.le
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
 exact valid.main fr lev hd ⟨hg,ie,lt_of_not_ge wr,wq,w2,w5⟩ (book.main hH ht mg ht0 hL0 hh4 hh1)
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1Hasse2
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
set_option maxHeartbeats 1200000
set_option maxRecDepth 5500
local notation (priority := high) "X" => Polynomial.X
section CharTwoHasse
variable {F:Type*} [Field F] [CharP F 2]

theorem constantHasse72 (M J E source:F[X]) (j i:ℕ)
  (hlin: ∀ n:ℕ,M.coeff n≠0 → ∃ r:ℕ,n=2^r)
  (hloc:J^(2^(j+2))=M*E^(2^(j+2))+source)
  (he:E.natDegree=0) (hy:source.natDegree≤2^(j+2)) :
  (hasseD i J E).natDegree=0:=by
 by_cases ip:i=0
 ·subst i
  simp [hasseD,mul_comm J E,CharTwo.add_self_eq_zero]
 let ℓ:=2^(j+2)
 have pos:0<ℓ:=by unfold ℓ;positivity
 have hid:=hasseD_pow_locator_identity M J E source (j+2) i hloc
 change (hasseD i J E)^ℓ=_ at hid
 have ei:hasseDeriv i E=0:=hasseDeriv_eq_zero_of_lt_natDegree _ _ (by omega)
 rw[ei,zero_pow pos.ne',zero_mul,add_zero] at hid
 have hd:(hasseDeriv (i*ℓ) source).natDegree≤0:=by
  refine (natDegree_hasseDeriv_le_sub _ _).trans (Nat.sub_eq_zero_of_le ?_).le
  exact hy.trans (Nat.le_mul_of_pos_left _ (by omega))
 have part:(∑ k∈Finset.Icc 1 i,hasseDeriv (k*ℓ) M*(hasseDeriv (i-k) E)^ℓ).natDegree≤0:=by
  apply natDegree_sum_le_of_forall_le
  intro k hk
  have posk:0<k*ℓ:=Nat.mul_pos (Finset.mem_Icc.mp hk).1 pos
  have hm:=hasseDeriv_linearized_natDegree_le_zero M hlin (k*ℓ) posk
  apply natDegree_mul_le.trans
  rw[natDegree_pow,show (hasseDeriv (i-k) E).natDegree=0 by have:=natDegree_hasseDeriv_le (i-k) E;omega]
  omega
 have de:(E^ℓ).natDegree=0:=by rw[natDegree_pow,he,mul_zero]
 have zero:((hasseD i J E)^ℓ).natDegree≤0:=by
  rw[hid]
  refine (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans ?_) (natDegree_mul_le.trans ?_))
  ·exact (Nat.add_le_add de.le hd).trans (by decide)
  ·exact (Nat.add_le_add de.le part).trans (by decide)
 rw[natDegree_pow] at zero
 by_contra! h
 exact (not_lt_of_ge zero) (Nat.mul_pos pos (Nat.pos_of_ne_zero h))

end CharTwoHasse
section NativeSpecializations
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend jK
attribute [local irreducible] Ndom
variable {D:KerD45Data} {s:KerD45Syzygy D} {p q:K[X]} {R T:E}
theorem second_ratio_constant72 (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (j:ℕ) (J e:K[X]) (gd:A.secondG B=J^(2^j)) (ed:B.den=e^(2^j))
  (i:ℕ)
  (h128:2^j=128) (ey:(alphaY (C A.eta) B.num B.den).natDegree=512)
  (de:B.den.natDegree=0):
  (hasseD i J e).natDegree=0:=by
 let Y₁:=alphaY (C A.eta) B.num B.den
 let source:=(C A.gamma)^4*Y₁
 have Y_ne:Y₁≠0:=(alphaY_separable (c:=C A.eta) B.coprime).ne_zero
 have sd:source.natDegree=Y₁.natDegree:=by
  unfold source
  rw[natDegree_mul (pow_ne_zero 4 (C_ne_zero.mpr A.gamma_ne)) Y_ne,natDegree_pow,natDegree_C]
  omega
 have hpowEq:(2:ℕ)^(j+2)=2^j*4:=by rw[pow_add];rfl
 have hloc:J^(2^(j+2))=Ndom*e^(2^(j+2))+source:=by
  have loc:Ndom*B.den^4=source+(A.secondG B)^4:=B.locator
  rw[gd,ed,← pow_mul,← pow_mul,← hpowEq] at loc
  linear_combination -loc-source*CharTwo.two_eq_zero (R:=K[X])
 have hlin: ∀ n:ℕ,Ndom.coeff n≠0 → ∃ r:ℕ,n=2^r:=by
  have ⟨h,_⟩:=subDomPoly_linearized_and_coeff1 21 le_rfl
  rw[subDomPoly_21] at h
  exact h
 have hden:B.den.natDegree=2^j*e.natDegree:=by rw[ed,natDegree_pow]
 apply constantHasse72 Ndom J e source j i hlin hloc
 ·rw[h128] at hden
  omega
 rw[sd,hpowEq,h128]
 exact ey.le
end NativeSpecializations
end ProximityPrize.SubmissionBinaryLower.B6430Wall1Hasse2
