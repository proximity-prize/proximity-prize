import ProximityPrize.SubmissionBinaryLower.GroupOfThirdGlobal6438
import ProximityPrize.SubmissionBinaryLower.FarkasCore
namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def fr0:FQ.R:=.lt (.add (.v 0) (.add (.sub (.v 2) (.v 3)) (.v 4))) (.v 1)
private noncomputable def fr1:FQ.R:=.eq (.v 1) (.add (.sub (.add (.v 0) (.v 2)) (.v 3)) (.v 4))
private noncomputable def fr2:FQ.R:=.lt (.v 1) (.add (.v 0) (.add (.sub (.v 2) (.v 3)) (.v 4)))
private noncomputable def fr3:FQ.R:=.le (.sub (.sub (.add (.v 0) (.mul 2 (.v 1))) (.v 3)) (.v 2)) (.k 0)
private noncomputable def fr4:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def fr5:FQ.R:=.lt (.add (.v 3) (.v 2)) (.mul 2 (.v 1))
@[reducible] private noncomputable def frc0:List FQ.C:=[⟨[fr0,fr1],[1,1]⟩,⟨[fr2,fr1],[1,(-1)]⟩]
private theorem frk0:FQ.allOk 5 frc0=true:=by decide +kernel
@[reducible] private noncomputable def frc1:List FQ.C:=[⟨[fr3,fr4,fr5],[1,1,1]⟩]
private theorem frk1:FQ.allOk 4 frc1=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
set_option linter.all false

set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AlphaTerminalLog6430
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
structure EFrame (strong:Bool) (j l:ℕ) (i b v k r e w g a z u n D:ℤ):Prop where
 st:AstraLog6430.Site i b v k r e w
 an:0≤a
 zn:0≤z
 gd:(2:ℤ)^j∣g
 zd:(2:ℤ)^j∣z
 ord:(2:ℤ)^l*u=z+k-r+w
 lo : -(u%2)≤D
 cases :
  let h:=(2:ℤ)^l
  let d:=h*D
  (g=0∧w≤r+i∧(w<0 → -w≤k)∧(v=1 → 2≤r∧w≤0∧(w<0 → 1-w≤k)) ∧
    (-(k-r+w)≤d∨k-r+w≤d)) ∨
  (4≤g∧z=0∧(v=1 → e=1) ∧
   ((g≤r∧(2*g≤w+r∨2*g-i≤r)∧(5*g≤4*r∨2*g≤w+r) ∧
      (w≤r+i∨w=2*g+a-r)∧w≤2*r+i) ∨
    (k=r-w∧cond strong (g-d≤r+i) (n-n%2≤D)∧(v=1 → 2≤r)∧u=0∧0<n ∧
      (a+2*g-w-r≤h*n∨2*g-r-i≤2*(h*n))) ∨
    (w=2*g+a-r∧w≤2*r+i-4*v∧5*w≤4*g+4*r-2*e+5*i+2∧(v=1 → a=1))))
abbrev Frame:=EFrame true
section
open B6430Wall1R
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 1000000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:KerD45Data} {s:KerD45Syzygy D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
private theorem log_near_even {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
  (x:F) {B:FractionRing F[X]} (Bn:B≠0) (dB:rationalDerivative B≠0)
  (ne:B+1≠0) (unit:ord x B=0) :
  ord x (B+1)-ord x (B+1) % 2≤ord x (rationalDerivative B/B):=by
 have d:rationalDerivative (B+1)=rationalDerivative B:=by
  rw[rationalDerivative_add,← map_one (algebraMap F[X] (FractionRing F[X])),
   rationalDerivative_algebraMap,derivative_one,map_zero,add_zero]
 rw[ord_div x dB Bn,unit,sub_zero,← d]
 have lo:=rational_derivative_lower_order x ne (d.symm ▸ dB)
 omega
private theorem rho_near (data:A.TerminalData B r) (x:L) {f:EL}
  (df:rationalDerivative f≠0) {l:ℕ} (hf:rho data=f^(2^l))
  {kind:TerminalSiteKind} {m:ℤ} (pr:TerminalPointRows kind (data.pointNumbers x m))
  (hz:(data.pointNumbers x m).secondDenominator=0)
  (hF:0<(data.pointNumbers x m).leading+2*(data.pointNumbers x m).secondNumerator -
   ((data.pointNumbers x m).secondNumerator-(data.pointNumbers x m).firstDirection) -
   (2*(data.pointNumbers x m).terminalDenominator+(data.pointNumbers x m).finalSource))
  (hS:0<(data.pointNumbers x m).logSecond) :
  let n:=data.pointNumbers x m
  ord x f=0∧f+1≠0 ∧
   min (n.leading+2*n.secondNumerator-(n.secondNumerator-n.firstDirection)-
     (2*n.terminalDenominator+n.finalSource)) n.logSecond ≤
    ((2^l:ℕ):ℤ)*ord x (f+1):=by
 let n:=data.pointNumbers x m
 have h1:f+1≠0:=by
  intro h
  have e:f=1:=(eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq _)
  apply df
  rw[e,← map_one (algebraMap L[X] EL),rationalDerivative_algebraMap,derivative_one,map_zero]
 have hp:rho data+1=(f+1)^(2^l):=by rw[hf,add_pow_char_pow _ _ 2 l,one_pow]
 have ea:ext (rhoErrorA data)≠0:=extend_ne
  (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (plane_ne B.den_ne)
   (mul_ne_zero (pow_ne_zero _ (plane_ne (C_ne_zero.mpr A.gamma_ne))) (plane_ne D.g2_ne_zero)))
   (pow_ne_zero _ data.terminalZ_ne)) data.S_ne)
   (mul_ne_zero (pow_ne_zero _ data.terminalV_ne) (A.terminalY_ne B)))
 have eb:ext (rhoErrorB A B)≠0:=extend_ne
  (div_ne_zero (mul_ne_zero (plane_ne data.secondG_ne) (plane_ne A.layer.den_ne)) data.terminalCross_ne)
 have es:ext (rhoErrorA data)+ext (rhoErrorB A B)≠0:=by
  rw[← rho_add_one data,hp]
  exact pow_ne_zero _ h1
 have hm:=min_le_ord_add x ea eb es
 rw[← rho_add_one data,hp,ord_pow x h1] at hm
 have ⟨oa,ob⟩:=rho_error_orders data x
 change ord x (ext (rhoErrorA data))=n.secondDenominator+n.leading+
  2*(n.secondNumerator-3*n.terminalDenominator)+n.resultantDirection-2*n.terminalVOrder-n.finalSource at oa
 change ord x (ext (rhoErrorB A B))=n.logSecond at ob
 have oa':ord x (ext (rhoErrorA data))=n.leading+2*n.secondNumerator-
   (n.secondNumerator-n.firstDirection)-(2*n.terminalDenominator+n.finalSource):=by
  linarith only[oa,hz,pr.V_eq,pr.S_eq,pr.det_eq]
 rw[oa',ob] at hm
 have hn:0<ord x (f+1):=by
  have hmin:=lt_min hF hS
  have hpos:(0:ℤ)<((2^l:ℕ):ℤ):=by positivity
  by_contra! he
  exact (not_le_of_gt hmin) (hm.trans (mul_nonpos_of_nonneg_of_nonpos hpos.le he))
 have eq:(1:EL)+(f+1)=f:=by
  rw[add_comm 1,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have hunit:=ord_add_of_lt x (one_ne_zero:(1:EL)≠0) h1 (by simpa only [ord_one] using hn)
 rw[eq,ord_one] at hunit
 exact ⟨hunit.2,h1,hm⟩
theorem flex_frame (strong:Bool) (data:A.TerminalData B r) (input:NativeInputs A r)
  (j l:ℕ) (j1:l+1≤j) (jj:2≤j) (val:strong=true → l+2≤j∧(l+3≤j∨l≤1))
  (J e:K[X]) (Jn:J≠0) (en:e≠0)
  (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j))
  (f:EL) (df:rationalDerivative f≠0) (hf:rho data=f^(2^l)) (x:L) :
  EFrame strong j l (squarePolarAllowance D x) (orderOneCredit D x) (alphaThreeCredit D x)
   (ord x (ext A.terminalK)) (2*ord x (ext (A.terminalD B))+ord x (ext (A.terminalY B)))
   (ord x (ext (A.terminalY B))) (ord x (ext (planeMap (A.secondG B)))-ord x (ext R))
   (ord x (ext (planeMap (A.secondG B)))) (ord x (ext (planeMap (D.gj 2))))
   (ord x (ext (planeMap B.den))) (ord x f) (ord x (f+1)) (ord x (rationalDerivative f/f)):=by
 obtain ⟨kind,atSite⟩:=exists_terminalSiteAt D input.cap x
 obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
  input.Tn input.norm input.width input.cap input.primitive x atSite
 obtain ⟨_,ai,av⟩:=atSite.site_values
 let n:=data.pointNumbers x m
 change TerminalPointRows kind n at pr
 let Kx:=n.determinantRoot
 let rX:=2*n.terminalDenominator+n.finalSource
 let w:=n.secondNumerator-n.firstDirection
 let h:ℤ:=((2^l:ℕ):ℤ)
 let H:ℤ:=((2^j:ℕ):ℤ)
 let d:=ord x (rationalDerivative f/f)
 have he:h=(2:ℤ)^l:=by simp[h]
 have hH:H=(2:ℤ)^j:=by simp[H]
 have hh:0<h:=by dsimp[h]; positivity
 have fn:f≠0:=by
  intro z
  exact rho_ne data (by rw[hf,z,zero_pow (by positivity)])
 have hord:=rho_order data x m pr
 rw[hf,ord_pow x fn] at hord
 change h*ord x f=n.secondDenominator+Kx-rX+w at hord
 have lo : -(ord x f % 2)≤d:=terminal_log_lower x fn df
 have hoG:=terminal_power_order j J Jn x
 have hoD:=terminal_power_order j e en x
 dsimp only at hoG hoD
 rw[← gPow] at hoG
 rw[← dPow] at hoD
 have gdiv:H∣n.secondNumerator:=Int.dvd_iff_emod_eq_zero.mpr hoG.2.1
 have zdiv:H∣n.secondDenominator:=Int.dvd_iff_emod_eq_zero.mpr hoD.2.1
 have gdivInt:(2:ℤ)^j∣n.secondNumerator:=by rw[← hH]; exact gdiv
 have h2:2*h∣H:=by
  rw[he,hH,show (2:ℤ)*2^l=2^(l+1) by rw[pow_succ];ring]
  exact pow_dvd_pow _ j1
 have sI:=arithmetic_site data input atSite pr
 have hS:=sI.so
 rw[ai,av]
 change EFrame strong j l kind.lowAllowance (orderOneCredit D x) kind.threeCredit Kx rX
   n.finalSource w n.secondNumerator n.leading n.secondDenominator (ord x f) (ord x (f+1)) d
 refine ⟨sI,pr.leading_nonneg,pr.second_denominator_nonneg,gdivInt,by rw[←hH];exact zdiv,
  by rw[←he];exact hord,lo,?_⟩
 dsimp only
 rw[←he]
 by_cases g0:n.secondNumerator=0
 ·obtain ⟨_,_,_,hw,hneg,hthree⟩:=wall1_caseA_bounds pr g0
  exact Or.inl ⟨g0,hw,hneg,hthree,AstraLog6430.away_log_bound hh (h2.trans zdiv)
    (by exact Int.le_antisymm (Int.not_lt.mp fun ζ=>FQ.f5 frk0 0 ⟨ζ,hord,trivial⟩) (Int.not_lt.mp fun ζ=>FQ.f5 frk0 1 ⟨ζ,hord,trivial⟩)) lo⟩
 have gpos:0<n.secondNumerator:=lt_of_le_of_ne pr.second_numerator_nonneg (Ne.symm g0)
 have ve (hv:kind.threeCredit=1):n.finalSource=1:=by
  have nd:∀ k:TerminalSiteKind,k.threeCredit=1 → k.isNode=1:=by
   intro k; cases k<;>decide
  rw[pr.originY1 (nd kind hv),ite_eq_left gpos]
 have hz:n.secondDenominator=0:=by
  rcases pr.coprime_second with a | a
  ·exact (g0 a).elim
  ·exact a
 have hG4 (st:strong=true):4*h≤n.secondNumerator:=by
  have h4:4*h∣H:=by
   rw[he,hH,show (4:ℤ)=2^2 by decide,←pow_add,add_comm]
   exact pow_dvd_pow _ (val st).1
  exact Int.le_of_dvd gpos (h4.trans gdiv)
 have G8:4≤n.secondNumerator:=by
  have:=Int.le_of_dvd gpos ((pow_dvd_pow (2:ℤ) jj).trans gdivInt)
  exact this
 refine Or.inr ⟨G8,hz,ve,?_⟩
 by_cases far:n.secondNumerator ≤ rX ∧
   (2*n.secondNumerator≤w+rX∨2*n.secondNumerator-kind.lowAllowance≤rX)
 ·have wu:w≤2*rX+kind.lowAllowance:=by
   by_cases wr:w ≤ rX
   ·have:=sI.ii
    omega
   obtain ⟨_,_,_,_,main | corner⟩:=wall1_caseC_dichotomy4 pr G8 (lt_of_not_ge wr)
   ·obtain ⟨_,_,cap,_⟩:=main
    have:=sI.vn
    unfold w rX at *
    omega
   ·obtain ⟨one,_,eq,_⟩:=corner
    unfold w rX at *
    omega
  have wide:5*n.secondNumerator≤4*rX∨2*n.secondNumerator≤ w+rX:=by
   rcases far.2 with h1|h2
   ·exact Or.inr h1
   ·have:=sI.iv
    have:=sI.vn
    exact Or.inl (by omega)
  have shape:w≤rX+kind.lowAllowance∨w=2*n.secondNumerator+n.leading-rX:=by
   by_cases lt:w≤rX+kind.lowAllowance
   ·exact Or.inl lt
   have wr:rX<w:=by have:=sI.ii; omega
   obtain ⟨_,_,_,_,main | corner⟩:=wall1_caseC_dichotomy4 pr G8 wr
   ·exact Or.inr main.1
   ·obtain ⟨one,_,eq,_⟩:=corner
    unfold w rX at *
    omega
  exact Or.inl ⟨far.1,far.2,wide,shape,wu⟩
 right
 have far0:rX<2*n.secondNumerator-kind.lowAllowance:=by
  by_contra! h
  have:=sI.iv
  have:=sI.vn
  exact far ⟨by omega,Or.inr h⟩
 have far1 (hwr:w≤ rX):w+rX<2*n.secondNumerator:=by
  by_contra! h
  exact far ⟨by omega,Or.inl h⟩
 have near (hC:n.crossPolynomial<n.secondNumerator)
   (hF:0<n.leading+2*n.secondNumerator-w-rX)
   (wBound:strong=true → Kx=rX-w → w-n.secondNumerator+h≤kind.lowAllowance) :
   Kx=rX-w∧cond strong (n.secondNumerator-h*d≤rX+kind.lowAllowance) (ord x (f+1)-ord x (f+1)%2≤d) ∧
    (kind.threeCredit=1 → 2≤rX)∧ord x f=0∧0<ord x (f+1) ∧
    (n.leading+2*n.secondNumerator-w-rX≤h*ord x (f+1) ∨
     2*n.secondNumerator-rX-kind.lowAllowance≤2*(h*ord x (f+1))):=by
  obtain ⟨_,_,_,hLS,hthree⟩:=wall1_caseB_lt pr gpos hC
  obtain ⟨unit,h1,hn⟩:=rho_near data x df hf pr hz hF hLS
  have hK:Kx=rX-w:=by rw[unit,hz,mul_zero,zero_add] at hord; omega
  have hlog:=log_near_even x fn df h1 unit
  have hc:2*n.crossPolynomial ≤ rX+kind.lowAllowance:=by
   have hp:=(wall1_basic pr).1
   have hl:=pr.source_lower
   linarith only[hp,hl]
  have hlog':=mul_le_mul_of_nonneg_left hlog hh.le
  refine ⟨hK,?_,hthree,unit,?_,?_⟩
  ·cases st:strong
   ·exact hlog
   exact AstraLog6430.near_log_bound hh (h2.trans gdiv) hc pr.cross_polynomial_nonneg
     pr.first_denominator_nonneg pr.leading_nonneg (wBound st hK) hlog' hn
  ·by_contra! hp
   exact (not_le_of_gt (lt_min hF hLS)) (hn.trans (mul_nonpos_of_nonneg_of_nonpos hh.le hp))
  rcases min_le_iff.mp hn with ha|hb
  ·exact Or.inl ha
  ·right
   have fd:=pr.first_denominator_nonneg
   unfold TerminalPointNumbers.logSecond at hb
   linarith only[fd,hb,hc]
 by_cases hwr:w ≤ rX
 ·have hC:n.crossPolynomial<n.secondNumerator:=by
   by_contra! hc
   have hb:=(wall1_caseB_ge pr gpos hc).2.1
   linarith only[hb,far0,sI.iv,sI.vn,G8]
  left
  apply near hC
  ·exact Int.not_le.mp fun ζ=>FQ.f4 frk1 0 ⟨ζ,pr.leading_nonneg,(far1 hwr),trivial⟩
  ·intro st hK
   have hl:=(val st).2
   have hG4:=hG4 st
   have h5:5*h≤n.secondNumerator+2:=by
    rcases hl with low|one
    ·have hd:8*h∣n.secondNumerator:=by
      rw[he,show (8:ℤ)*2^l=2^(l+3) by rw[pow_add]; ring]
      exact dvd_trans (pow_dvd_pow _ low) gdivInt
     have h8:8*h≤n.secondNumerator:=Int.le_of_dvd gpos hd
     omega
    ·have hle:h≤2:=by rw[he];exact pow_le_pow_right₀ (by decide:(1:ℤ)≤2) one
     omega
   linarith only[hS,hK,sI.vn,sI.bn,sI.ii,h5,far1 hwr]
 ·obtain ⟨hC,_,_,_,main | corner⟩:=wall1_caseC_dichotomy4 pr G8 (lt_of_not_ge hwr)
  ·obtain ⟨we,_,wu,_,pay,_⟩:=main
   exact Or.inr ⟨we,wu,pay,fun v => ((wall1_basic pr).2.2.2.2.2.2.2.2.1 v).2.1⟩
  ·obtain ⟨i1,_,ww,_,rr,hF,_⟩:=corner
   left
   exact near hC hF (by intro st _; linarith only[ww,rr,hG4 st,G8,i1])
theorem at_frame (data:A.TerminalData B r) (input:NativeInputs A r)
  (j l:ℕ) (j2:l+2≤j) (hl:l+3≤j∨l≤1)
  (J e:K[X]) (Jn:J≠0) (en:e≠0)
  (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j))
  (f:EL) (df:rationalDerivative f≠0) (hf:rho data=f^(2^l)) (x:L) :
  Frame j l (squarePolarAllowance D x) (orderOneCredit D x) (alphaThreeCredit D x)
   (ord x (ext A.terminalK)) (2*ord x (ext (A.terminalD B))+ord x (ext (A.terminalY B)))
   (ord x (ext (A.terminalY B))) (ord x (ext (planeMap (A.secondG B)))-ord x (ext R))
   (ord x (ext (planeMap (A.secondG B)))) (ord x (ext (planeMap (D.gj 2))))
   (ord x (ext (planeMap B.den))) (ord x f) (ord x (f+1)) (ord x (rationalDerivative f/f)):=by
 exact flex_frame true data input j l (by omega) (by omega) (fun _ => ⟨j2,hl⟩)
  J e Jn en gPow dPow f df hf x
