import ProximityPrize.SubmissionBinaryLower.TEdgePart0x70
import ProximityPrize.SubmissionBinaryLower.WallMass12869
import ProximityPrize.SubmissionBinaryLower.JPaint65
import ProximityPrize.SubmissionBinaryLower.PackOfFourthMoveCharge47
import ProximityPrize.SubmissionBinaryLower.WallMass12868
import ProximityPrize.SubmissionBinaryLower.TEdgePoint70
import ProximityPrize.SubmissionBinaryLower.AuxCaps70
import ProximityPrize.SubmissionBinaryLower.CapsBilling65
import ProximityPrize.SubmissionBinaryLower.TJoin60
set_option Elab.async false
set_option linter.all false
noncomputable section
section
section ProofsTEdgePaid70
set_option maxHeartbeats 3700000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
theorem uB9I {x:ℕ->ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (rg:uAn2 H y m):up6 x db dp fund:=by
 rcases rg with row|row|row|row|row|row|row|row|row|row|row|row|row|row|row|row
 ·exact uB8j ac row
 ·exact uB8q ac row
 ·exact uB8r ac row
 ·exact uB8s ac row
 ·exact uB8t ac row
 ·exact uB8u ac row
 ·exact uB8v ac row
 ·exact uB8w ac row
 ·exact uB8x ac row
 ·exact uB8y ac row
 ·exact uB8k ac row
 ·exact uB8l ac row
 ·exact uB8m ac row
 ·exact uB8n ac row
 ·exact uB8o ac row
 ·exact uB8p ac row
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTEdgePaid70
section ProofsTEdgeBonus70
namespace ProximityPrize.SubmissionBinaryLower.T60
open ube
open Polynomial ubl ubY ucB ubQ
open ufC
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
section
set_option maxHeartbeats 3500000
private theorem uDMC {F:Type*} [Field F] (x:F) {J E P Q:F[X]}
  (Jn:J≠0) (Pn:P≠0) (Qn:Q≠0) (cop:IsCoprime P Q) (Rz:hasseR J E P Q=0)
  (hJ:J.rootMultiplicity x=0)
  (hg:(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)=1)
  (nz:(J*E).derivative≠0):1<=(J*E).derivative.rootMultiplicity x:=by
 have hn:hasseRNum J E P Q=0:=by
  by_contra hne
  exact (uw1 J E P Q Jn Pn).mpr hne Rz
 have hQ:Q.rootMultiplicity x=0:=by
  by_contra hnq
  have hP:Polynomial.X-C x∣P:=by
   rw[<- pow_one (Polynomial.X-C x),<- le_rootMultiplicity_iff Pn];omega
  have hQ:Polynomial.X-C x∣Q:=by
   rw[<- pow_one (Polynomial.X-C x),<- le_rootMultiplicity_iff Qn];omega
  exact (irreducible_X_sub_C x).not_isUnit (cop.isUnit_of_dvd' hP hQ)
 have hP:P.rootMultiplicity x=1:=by omega
 have je:J.eval x≠0:=fun h=>by
  have:1<=J.rootMultiplicity x:=(le_rootMultiplicity_iff Jn).mpr
   (by simpa only [pow_one] using dvd_iff_isRoot.mpr h)
  omega
 have qe:Q.eval x≠0:=fun h=>by
  have:1<=Q.rootMultiplicity x:=(le_rootMultiplicity_iff Qn).mpr
   (by simpa only [pow_one] using dvd_iff_isRoot.mpr h)
  omega
 obtain ⟨P₀,hp,hd⟩:=exists_eq_pow_rootMultiplicity_mul_and_not_dvd P Pn x
 rw[hP,pow_one] at hp
 have p0:P₀.eval x≠0:=fun h=>hd (dvd_iff_isRoot.mpr h)
 have pe:P.eval x=0:=by rw[hp];simp
 have pd:P.derivative.eval x≠0:=by
  rw[hp,derivative_mul,derivative_X_sub_C]
  simpa using p0
 have d:hasseD 1 J E=(J*E).derivative:=by
  unfold hasseD;rw[hasseDeriv_one,derivative_mul];ring
 have h:=congrArg (Polynomial.eval x) hn
 simp only[hasseRNum,hasseW,derivative_mul,eval_add,eval_mul,eval_zero,pe,mul_zero,zero_mul,
   add_zero,zero_add,d] at h
 apply (le_rootMultiplicity_iff nz).mpr
 rw[pow_one]
 apply dvd_iff_isRoot.mpr
 change (J*E).derivative.eval x=0
 rw[derivative_mul,eval_add,eval_mul,eval_mul]
 exact (mul_eq_zero.mp h).resolve_right
  (mul_ne_zero (mul_ne_zero pd qe) (mul_ne_zero je pd))
section GlobalBridge
local notation "K" =>BinaryIRSProfile.Field
local notation "L" =>AlgebraicClosure K
local notation "I" =>BinaryIRSProfile.Index
local notation "E" =>FractionRing K[X]
local notation "EL" =>FractionRing L[X]
local notation "jK" =>(algebraMap K L)
local notation "ext" =>extend jK
private lemma nzK (f:K[X]) (h:f≠0):planeMap f≠0:=
 (_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr h
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
attribute [local irreducible] Ndom
private theorem uBk7 (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (j:ℕ) (J e:K[X]) (Jn:J≠0) (en:e≠0) (df:(J*e).derivative≠0)
  (gd:A.secondG B=J ^ (2 ^ j)) (ed:B.den=e ^ (2 ^ j))
  (sites:Finset L):
  4*(∑ x∈sites,((2^j:ℕ):ℤ)*((J.map jK*e.map jK).derivative.rootMultiplicity x:ℤ)) <=
   4*(B.den.natDegree:ℤ)+((alphaY (C A.eta) B.num B.den).natDegree:ℤ):=by
 let H:=(2:ℕ) ^ j
 let Y₁:=alphaY (C A.eta) B.num B.den
 let source:=(C A.gamma) ^ 4*Y₁
 have Y_ne:Y₁≠0:=(uic (c:=C A.eta) B.coprime).ne_zero
 have sd:source.natDegree=Y₁.natDegree:=by
  unfold source
  rw[natDegree_mul (pow_ne_zero 4 (C_ne_zero.mpr A.gamma_ne)) Y_ne,natDegree_pow,natDegree_C]
  omega
 have powEq:(2:ℕ) ^ (j+2)=H*4:=by unfold H;rw[pow_add];rfl
 have eq:source=Ndom*e ^ (2 ^ (j+2))+J ^ (2 ^ (j+2)):=by
  have loc:Ndom*B.den ^ 4=source+(A.secondG B) ^ 4:=B.locator
  rw[gd,ed,<- pow_mul,<- pow_mul,<- powEq] at loc
  linear_combination -loc-(J ^ (2 ^ (j+2)))*CharTwo.two_eq_zero (R:=K[X])
 obtain ⟨low,high,lo,hi,lin,split⟩:=usP (j+2) (by omega)
 have cap:=uASE (j+2) Ndom low high J e source ⟨lo,hi⟩ en lin split eq
 have hden:B.den.natDegree=H*e.natDegree:=by rw[ed,natDegree_pow]
 have h4cap:4*(H*(J*e).derivative.natDegree)<=4*B.den.natDegree+Y₁.natDegree:=by
  have hmul:4*H*(source.natDegree/(2 ^ (j+2))) <= source.natDegree:=by
   have hsc:4*H=2 ^ (j+2):=by rw[powEq,mul_comm]
   rw[hsc]
   exact Nat.mul_div_le _ _
  have hmul2:=Nat.mul_le_mul_left (4*H) cap
  rw[Nat.mul_add] at hmul2
  have h1:4*H*(J*e).derivative.natDegree=4*(H*(J*e).derivative.natDegree):=by ring
  have h2:4*H*e.natDegree=4*B.den.natDegree:=by rw[hden];ring
  rw[h1,h2] at hmul2
  omega
 have hjK:Function.Injective jK:=(algebraMap K L).injective
 have diff:(J.map jK*e.map jK).derivative=((J*e).derivative).map jK:=by
  rw[<- Polynomial.map_mul,derivative_map]
 have mass:=uj9 (J.map jK*e.map jK).derivative sites
 have deg:=mass.trans (show (J.map jK*e.map jK).derivative.natDegree=(J*e).derivative.natDegree by
  rw[diff,natDegree_map_eq_of_injective hjK]).le
 have all:=(Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left H deg)).trans h4cap
 rw[<- Finset.mul_sum]
 exact_mod_cast all
theorem uCAK (data:A.TerminalData B r) (input:ucl.NativeInputs A r)
  (j l:ℕ) (level:4<=j) (lj:l+2=j) (J e:K[X]) (Jn:J≠0) (en:e≠0) (df:(J*e).derivative≠0)
  (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j)) (root:EL)
  (hdr:rationalDerivative root≠0)
  (hRz:hasseR (J.map jK) (e.map jK) (ratModel root).num (ratModel root).denom=0)
  (sites:Finset L) (hsub_z:terminalSupport (ext (planeMap B.den)) ⊆ sites):
  ∃ bonus:L->ℤ,
  (8*(∑ x∈sites,bonus x)<=12*(B.den.natDegree:ℤ)+((alphaY (C A.eta) B.num B.den).natDegree:ℤ))/\
  ∀ x:L,wq9 ((2:ℤ)^l) (ord x (ext (planeMap (A.secondG B)))) (ord x (ext (planeMap B.den)))
    (ord x root) (ord x (root+1)) (ord x (rationalDerivative root/root))
    (uf0 j J x) (bonus x):=by
 obtain ⟨p0,bn,qn,p2,q2,r2,Tn,norm,width,cap,primitive⟩:=input
 let H:ℤ:=((2^j:ℕ):ℤ)
 let JL:=J.map jK
 let eL:=e.map jK
 let P:=(ratModel root).num
 let Q:=(ratModel root).denom
 let log:=rationalDerivative root/root
 have hjK:Function.Injective jK:=(algebraMap K L).injective
 have hJnL:JL≠0:=(Polynomial.map_ne_zero_iff hjK).mpr Jn
 have hEnL:eL≠0:=(Polynomial.map_ne_zero_iff hjK).mpr en
 have lift (w:E) (wn:w≠0):ext w≠0:=(_root_.map_ne_zero ext).mpr wn
 have rn:root≠0:=fun hz=>hdr (by
  rw[hz,<- map_zero (algebraMap L[X] EL),ufU,derivative_zero,map_zero])
 have hr1:root+1≠0:=fun hz=>hdr (by
  have h1:root=1:=(eq_neg_of_add_eq_zero_left hz).trans (CharTwo.neg_eq _)
  rw[h1,<- map_one (algebraMap L[X] EL),ufU,derivative_one,map_zero])
 obtain ⟨hPn,hQn,hcopPQ,hord_root,hlog_rel,_,hplus⟩:=utr root rn
 obtain ⟨hWn,hord_log⟩:=hlog_rel hdr
 let gV:=ext (planeMap (A.secondG B))
 let rV:=ext R
 let kV:=ext A.terminalK
 let dV:=ext (A.terminalD B)
 let yV:=ext (A.terminalY B)
 let zV:=ext (planeMap B.den)
 let bonus (x:L):ℤ:=H*(((JL*eL).derivative.rootMultiplicity x / 2:ℕ):ℤ)+ord x zV
 have hHpos:(0:ℤ)<H:=by dsimp only[H];positivity
 have hnz:(JL*eL).derivative≠0:=by
  dsimp only[JL,eL]
  rw[<- Polynomial.map_mul,derivative_map];exact (Polynomial.map_ne_zero_iff hjK).mpr df
 have hbonus:8*(∑ x∈sites,bonus x)<=12*(B.den.natDegree:ℤ)+((alphaY (C A.eta) B.num B.den).natDegree:ℤ):=by
  unfold bonus
  rw[Finset.sum_add_distrib,ucW zV sites hsub_z]
  have hdZ:spatialDegree zV=(B.den.natDegree:ℤ):=by
   unfold zV
   rw[uec _ _ (nzK _ B.den_ne),spatialDegree_algebraMap]
  rw[hdZ]
  have hev_sum:2*(∑ x∈sites,H*(((JL*eL).derivative.rootMultiplicity x / 2:ℕ):ℤ)) =
    ∑ x∈sites,H*((JL*eL).derivative.rootMultiplicity x:ℤ):=by
   rw[Finset.mul_sum]
   refine Finset.sum_congr rfl fun x _ => ?_
   have hder:(JL*eL).derivative=hasseW JL eL:=by unfold hasseW;rw[derivative_mul]
   have hev:=uAFo x JL eL (hder ▸ hnz)
   rw[hder]
   have hmul:2*((hasseW JL eL).rootMultiplicity x / 2)=(hasseW JL eL).rootMultiplicity x:=by omega
   have hmulZ:(2:ℤ)*(((hasseW JL eL).rootMultiplicity x / 2:ℕ):ℤ)=((hasseW JL eL).rootMultiplicity x:ℤ):=by
    exact_mod_cast hmul
   linarith only[congrArg (H*·) hmulZ]
  dsimp only[H,JL,eL] at hev_sum ⊢
  linarith only[hev_sum,uBk7 A B j J e Jn en df gPow dPow sites]
 refine ⟨bonus,hbonus,?_⟩
 intro x
 have hh:H=4*(2:ℤ)^l:=by dsimp only[H];rw[<-lj,Nat.cast_pow,Nat.cast_ofNat,pow_add];ring
 obtain ⟨kind,atSite⟩:=ujT D cap x
 obtain ⟨m,pr⟩:=data.point_rows p0 bn qn p2 q2 r2 Tn norm width cap primitive x atSite
 have hpowG:=uk9 j J Jn x
 have hpowE:=uk9 j e en x
 dsimp only at hpowG hpowE
 rw[<- gPow] at hpowG
 rw[<- dPow] at hpowE
 have hGdiv:H∣(data.pointNumbers x m).secondNumerator:=
  Int.dvd_iff_emod_eq_zero.mpr hpowG.2.1
 have hzdiv:H∣(data.pointNumbers x m).secondDenominator:=
  Int.dvd_iff_emod_eq_zero.mpr hpowE.2.1
 have hc_eq:uf0 j J x =
   (data.pointNumbers x m).secondNumerator-H*((data.pointNumbers x m).secondNumerator/H % 2):=by
  change uf0 j J x =
   ord x (ext (planeMap (A.secondG B)))-H*(ord x (ext (planeMap (A.secondG B)))/H % 2)
  have hGdiv':((2^j:ℕ):ℤ)∣ord x (ext (planeMap (A.secondG B))):=hGdiv
  dsimp only[H]
  rw[hpowG.2.2.1,mul_sub,Int.mul_ediv_cancel' hGdiv']
 have hJmult:(data.pointNumbers x m).secondNumerator=H*(JL.rootMultiplicity x:ℤ):=by
  change ord x (ext (planeMap (A.secondG B)))=_
  rw[gPow,map_pow,map_pow,ord_pow x (lift _ (nzK _ Jn)),ucj]
 have hEmult:(data.pointNumbers x m).secondDenominator=H*(eL.rootMultiplicity x:ℤ):=by
  change ord x (ext (planeMap B.den))=_
  rw[dPow,map_pow,map_pow,ord_pow x (lift _ (nzK _ en)),ucj]
 have hJE_of_GH:(data.pointNumbers x m).secondNumerator=H->
   JL.rootMultiplicity x=1/\eL.rootMultiplicity x=0:=by
  intro hGH
  have hJ1:JL.rootMultiplicity x=1:=by
   rw[hGH] at hJmult;have:(JL.rootMultiplicity x:ℤ)=1:=by nlinarith only[hJmult,hHpos]
   omega
  have hz0:(data.pointNumbers x m).secondDenominator=0:=by
   rcases pr.coprime_second with h' | h'<;>omega
  have hE0:eL.rootMultiplicity x=0:=by
   rw[hz0] at hEmult;have:(eL.rootMultiplicity x:ℤ)=0:=by nlinarith only[hEmult,hHpos]
   omega
  exact ⟨hJ1,hE0⟩
 have hno23:(data.pointNumbers x m).secondNumerator=H->0<ord x root->
   ord x root % 4≠2/\ord x root % 4≠3:=by
  intro hGH hbpos
  obtain ⟨hJ1,hE0⟩:=hJE_of_GH hGH
  rw[hord_root x] at hbpos ⊢
  constructor
  ·intro h2;exact uAzl x hJnL hEnL hPn hQn hcopPQ hJ1 hE0 hbpos (Or.inl h2) hRz
  ·intro h3;exact uAzl x hJnL hEnL hPn hQn hcopPQ hJ1 hE0 hbpos (Or.inr h3) hRz
 have cov:(data.pointNumbers x m).secondDenominator<=bonus x:=by
  unfold bonus
  exact le_add_of_nonneg_left (mul_nonneg hHpos.le (Int.natCast_nonneg _))
 have ep:0<=(data.pointNumbers x m).secondDenominator:=pr.second_denominator_nonneg
 have simple:(data.pointNumbers x m).secondNumerator=0-> ord x root=1->H<=bonus x:=by
  intro hg hb
  have hj:JL.rootMultiplicity x=0:=by
   rw[hg] at hJmult
   have:=(mul_eq_zero.mp hJmult.symm).resolve_left hHpos.ne'
   omega
  rw[hord_root x] at hb
  have nz:(JL*eL).derivative≠0:=by
   dsimp only[JL,eL]
   rw[<- Polynomial.map_mul,derivative_map];exact (Polynomial.map_ne_zero_iff hjK).mpr df
  have m1:1<=(JL*eL).derivative.rootMultiplicity x:=
   uDMC x hJnL hPn hQn hcopPQ hRz hj hb nz
  have mev:(JL*eL).derivative.rootMultiplicity x % 2 = 0:=
   uAFo x JL eL nz
  have m2:(1:ℤ)<=(((JL*eL).derivative.rootMultiplicity x / 2:ℕ):ℤ):=by omega
  have ez:0<=ord x zV:=ep
  unfold bonus
  nlinarith only[m2,hHpos,ez]
 have nc:=pr.second_numerator_nonneg
 have hc:0<=uf0 j J x:=(unj H _ _ (by
   have:=Nat.pow_le_pow_right (by decide:0<2) level
   dsimp only[H]
   omega) nc hGdiv hc_eq).1
 change wq9 ((2:ℤ)^l) (data.pointNumbers x m).secondNumerator (data.pointNumbers x m).secondDenominator
   (ord x root) (ord x (root+1)) (ord x log) (uf0 j J x) (bonus x)
 refine ⟨hc,?_,?_,cov,?_,?_,?_⟩
 ·rw[<-hh,hc_eq]
  have cap:=mul_le_mul_of_nonneg_left (show (data.pointNumbers x m).secondNumerator/H%2<=1 by omega) hHpos.le
  omega
 ·intro dbl
  have eq:(data.pointNumbers x m).secondNumerator=2*H:=by rw[hh];omega
  rw[hc_eq,eq,Int.mul_ediv_cancel _ hHpos.ne']
  norm_num
 ·rw[<-hh];exact simple
 ·rw[<-hh];exact hno23
 ·rw[<-hh]
  intro hg hu hp
  obtain ⟨hJ1,hE0⟩:=hJE_of_GH hg
  have hb:(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)=0:=by rw[<-hord_root x];exact hu
  have near:=uAzn x hJnL hEnL hPn hQn hcopPQ hWn hRz hJ1 hE0 hb
  have plus:=hplus hr1 x hu
  rw[plus] at hp ⊢
  unfold log
  rw[hord_log x,hu,abs_zero,sub_zero]
  constructor
  ·exact near.1 (by exact_mod_cast hp)
  ·intro big;exact near.2 (by exact_mod_cast big)
end GlobalBridge
end
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTEdgeBonus70
end
section
section ProofsExpenseGoal69
section UnitExpenseGoal69
section
namespace ProximityPrize.SubmissionBinaryLower.ucl
open BetaKernel.Table ube
set_option maxHeartbeats 3600000
set_option maxRecDepth 8000
open T60
class ExpenseProof69:Prop where
 settle {x:ℕ-> ℚ} {z:ℚ} (row:DegreeRows x)
  (hz:z<=x 8)
  (short39:1000*x 1+1300*(2*x 4+x 5)<=317720000+1197*x 6)
  (tight42:1000*x 1+1317*(x 4+x 5)<=321267000+1145*x 6)
  (extra65:StableGuard63 x z)
  (e8gate:uqt x z)
  (log:Bill x z):terminalPrices x z
end ProximityPrize.SubmissionBinaryLower.ucl
end
end UnitExpenseGoal69
end ProofsExpenseGoal69
section ProofsTEdgeEnd70
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl ube ufC
open Polynomial ubl ubY ucB ubQ
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
section
set_option maxHeartbeats 2800000
set_option maxRecDepth 7500
local notation "K" =>BinaryIRSProfile.Field
local notation "L" =>AlgebraicClosure K
local notation "I" =>BinaryIRSProfile.Index
local notation "E" =>FractionRing K[X]
local notation "EL" =>FractionRing L[X]
local notation "jK" =>(algebraMap K L)
local notation "ext" =>extend jK
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
attribute [local irreducible] Ndom
theorem uCAL (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
 (input:NativeInputs A r) (j:ℕ) (level:4<=j) (J e:K[X]) (Jn:J≠0) (en:e≠0)
 (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j)) (sites:Finset L):
 let H:ℤ:=((2^j:ℕ):ℤ)
 let ySrc:=alphaY (C A.eta) B.num B.den
 uAn2 H ySrc.natDegree (ucG.Mass (A.secondG B) ySrc sites):=by
 intro H ySrc
 have bn:=input.bn
 have width:=input.width
 have num:2^j*J.natDegree=524288+B.den.natDegree:=by
  have d:=(A.uln B bn width).2
  rw[gPow,natDegree_pow] at d
  exact d
 have caps:=ucG.usJ A B j J e Jn en gPow dPow num sites
 have levels:H=16\/H=32\/H=64\/H=128\/H=256\/H=512\/1024<=H:=by
  by_cases up:10<=j
  ·have b:(2:ℕ)^10<=2^j:=Nat.pow_le_pow_right (by decide) up
   unfold H;omega
  unfold H
  clear*-level up
  interval_cases j<;>norm_num
 let y:ℤ:=ySrc.natDegree
 let m:=ucG.Mass (A.secondG B) ySrc sites
 have rows:(H=16)\/
   (H=32/\y<=18560/\3*m<=17408+1*y)\/
   (H=32/\18624<=y)\/
   (H=64/\y<=2560)\/
   (H=64/\2560<=y/\y<=9344/\20*m<=0+11*y)\/
   (H=64/\9472<=y/\y<=11904/\25*m<=0+13*y)\/
   (H=64/\12032<=y/\y<=14208/\255*m<=13056+128*y)\/
   (H=64/\14336<=y)\/
   (H=128/\256<=y/\y<=8192/\5*m<=400+2*y)\/
   (H=128/\8448<=y)\/
   (H=256/\512<=y/\y<=3584/\3*m<=0+1*y)\/
   (H=256/\4096<=y)\/
   (H=512/\1024<=y/\y<=3072/\8*m<=y-1016)\/
   (H=512/\4096<=y)\/
   (H=1024/\2048<=y/\y<=2048/\1*m<=1+0*y)\/
   (1024<=H/\4096<=y):=by
  rcases levels with h|h|h|h|h|h|h
  ·exact Or.inl h
  ·have b:=(ucG.caps46 A B j J e Jn en gPow dPow num sites).level32_50 h
   have c:=caps.p32 h
   rw[h]
   clear*-b c y m
   unfold y m ySrc at *
   norm_num<;>omega
  ·have b:=ucG.uCWy A B j J e Jn en gPow dPow num sites h
   rw[h]
   clear*-b y m
   unfold y m ySrc at *
   norm_num<;>omega
  ·have b:=ucG.uCWw A B j J e Jn en gPow dPow num sites h
   rw[h]
   clear*-b y m
   unfold y m ySrc at *
   norm_num<;>omega
  ·have b:=caps.p256 h
   rw[h]
   clear*-b y m
   unfold y m ySrc at *
   norm_num<;>omega
  ·have b:=caps.p512 h
   rw[h]
   clear*-b y m
   unfold y m ySrc at *
   norm_num<;>omega
  have highY:2*H<=y:=by
   have hj:=A.uAA8 B bn width j J e gPow dPow
   obtain ⟨low,high,ld,_,split⟩:=uABM j hj
   have deg:=A.u0d B j J e gPow dPow low high ld split
   have val:y=max (2*H+4*(B.den.natDegree:ℤ)) (4*H*((J+high*e).natDegree:ℤ)):=by
    unfold y ySrc H
    rw[deg,pow_add]
    push_cast
    ring_nf
   omega
  have last:(H=1024/\2048<=y/\y<=2048/\1*m<=1+0*y)\/(1024<=H/\4096<=y):=by
   by_cases equal:H=1024
   ·have b:=caps.p1024 equal
    unfold y m ySrc at *
    omega
   have high:=caps.pow (show 1024<H by omega)
   omega
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (last))))))))))))))
 exact rows
private theorem uAuH {v:K[X]} (vn:v≠0) (S:Finset L)
  (hv:terminalSupport (ext (planeMap v))⊆S):
   (∑ x∈S,ord x (ext (planeMap v)))=(v.natDegree:ℤ):=by
 have nz:planeMap v≠0:=fun he =>
  vn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using he))
 rw[ucW _ S hv,uec _ _ nz,spatialDegree_algebraMap]
theorem uAuG (data:A.TerminalData B r) (input:NativeInputs A r)
 (j:ℕ) (level:4<=j) (J e:K[X]) (Jn:J≠0) (en:e≠0) (df:(J*e).derivative≠0)
 (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j)) (root:EL)
 (hf:rho data=root^(2^(j-2))) (hdr:rationalDerivative root≠0)
 (hRz:hasseR (J.map jK) (e.map jK) (ratModel root).num (ratModel root).denom=0):
 uoJ A B r:=by
 intro cut pole T₀ tn cn pn moved
 right
 right
 let l:=j-2
 let h:ℤ:=2^l
 let H:ℤ:=((2^j:ℕ):ℤ)
 let ySrc:=alphaY (C A.eta) B.num B.den
 let y:ℤ:=ySrc.natDegree
 let log:=rationalDerivative root/root
 let sites:=(((why A B ∪ terminalSupport (ext (planeMap cut))) ∪
       terminalSupport (ext (planeMap pole))) ∪ terminalSupport (ext (planeMap B.den))) ∪
       terminalSupport log
 let m:=ucG.Mass (A.secondG B) ySrc sites
 have lj:l+2=j:=by dsimp only[l];omega
 have hl:2<=l:=by omega
 have hh:H=4*h:=by dsimp only[H,h];rw[<-lj,Nat.cast_pow,Nat.cast_ofNat,pow_add];ring
 have rn:root≠0:=by intro z;exact rho_ne data (by rw[hf,z,zero_pow (by positivity)])
 have dn:h*(∑ x∈sites,ord x log)<= -h:=by
  rw[ucW _ sites Finset.subset_union_right]
  have ld:spatialDegree log<= -1:=utG rn hdr
  have:=mul_le_mul_of_nonneg_left ld (show 0<=h by dsimp only[h];positivity)
  rwa[mul_neg_one] at this
 have ac:=account data input j J e Jn en gPow dPow df sites (by
  exact Finset.subset_union_left.trans (Finset.subset_union_left.trans
     (Finset.subset_union_left.trans Finset.subset_union_left)))
 have cs:=uAuH cn sites (Finset.subset_union_right.trans
    (Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left)))
 have ps:=uAuH pn sites (Finset.subset_union_right.trans
    (Finset.subset_union_left.trans Finset.subset_union_left))
 obtain ⟨bonus,bcap,bp⟩:=uCAK data input j l level lj J e Jn en df gPow dPow root hdr hRz
       sites (Finset.subset_union_right.trans Finset.subset_union_left)
 have ye:(y:ℚ)=yDegree (terminalCoordinates A B r):=by
  dsimp only[y,ySrc];rw[Int.cast_natCast,umx (A:=A) (B:=B) (r:=r)]
 have ht:2*H<=y:=by
  have ly:=VIR (B:=B) input j J e gPow dPow (r:=r)
  rw[<-ye] at ly
  dsimp only[H];exact_mod_cast ly
 have bc:8*((∑ x∈sites,bonus x:ℤ):ℚ)<=
     6*(terminalCoordinates A B r 18-terminalCoordinates A B r 19)+yDegree (terminalCoordinates A B r):=by
  have pp:=Int.cast_le (R:=ℚ).mpr bcap
  push_cast at pp
  rw[uqq (A:=A) (B:=B) (r:=r),
     umx (A:=A) (B:=B) (r:=r)] at pp
  push_cast
  linarith only[pp]
 have ledger:EdgeLedger70 (terminalCoordinates A B r) h H y m cut.natDegree pole.natDegree (ujD D cut pole):=by
  have num:2^j*J.natDegree=524288+B.den.natDegree:=by
   have d:=(A.uln B input.bn input.width).2
   rw[gPow,natDegree_pow] at d
   exact d
  have cap75:=ucG.usJ A B j J e Jn en gPow dPow num sites
  refine ⟨?_,?_,ye,hh,ht,ucG.uA2h _ _ _,?_,?_,?_,?_,?_⟩
  case refine_3 =>
   intro h64
   refine ⟨?_,cap75.triple64x73 h64⟩
   intro yl
   have c:=cap75.low6471 h64
   have b:=cap75.ujm h64
   change 2304<y\/2*m<=y+8\/(768<=y/\256*m<=8768+129*y) at c
   change y<=2304\/32768<=y\/_ at b
   clear*-b c y m yl ht h64
   unfold y m ySrc at *
   omega
  case refine_4 =>
   intro h128 hy
   have low:=cap75.uBOe h128
   have tail:=cap75.wedge73 h128
   by_cases short:y<=768
   ·exact Or.inl short
   by_cases band:y<=2048
   ·exact Or.inr (Or.inl ⟨by omega,band,by
      clear*-low short band y m
      unfold y m ySrc at *
      omega⟩)
   right;right
   by_cases medium:y<=3840
   ·exact Or.inl ⟨by omega,medium,by
      clear*-low medium band y m
      unfold y m ySrc at *
      omega⟩
   right
   by_cases large:y<=6144
   ·exact Or.inl ⟨by omega,large,by
      clear*-low large medium y m
      unfold y m ySrc at *
      omega⟩
   exact Or.inr ⟨by omega,by
    clear*-tail large hy y m
    unfold y m ySrc at *
    omega⟩
  case refine_5 =>
   intro h128 hy yu
   have c:=cap75.shape73 h128
   have fit:1000*m<=899376+246*y-276*(B.den.natDegree:ℤ):=by
    clear*-c hy yu y m B
    unfold y m ySrc at *
    omega
   have cast:=Int.cast_le (R:=ℚ).mpr fit
   push_cast at cast
   rw[uqq (A:=A) (B:=B) (r:=r)] at cast
   exact cast
  case refine_6 =>
   intro h256 hy yu
   have c:=cap75.p256 h256
   clear*-c hy yu y m
   unfold y m ySrc at *
   omega
  case refine_7 =>
   intro h64 hy yu
   have c:=(cap75.narrow64x74 h64).1
   clear*-c hy yu y m
   unfold y m ySrc at *
   omega
  ·intro q proof
   refine ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,ac,dn,bc,?_⟩
   have pp:=Finset.sum_le_sum (s:=sites) (fun x _ =>
     uCAI data input cut pole T₀ (moved data) j l q proof hl lj J e Jn en gPow dPow root hdr hf x (bp x))
   simp only[EdgeRate70.due,EdgeRate70.value,Finset.sum_sub_distrib,Finset.sum_add_distrib,
     <- Finset.mul_sum,cs,ps] at pp
   exact pp
  intro q price proof
  refine ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,(∑x∈sites,(uhB D cut pole x:ℤ)),_,ac,dn,bc,?_,?_⟩
  ·exact_mod_cast usT D cut pole sites
  have pp:=Finset.sum_le_sum (s:=sites) (fun x _ =>
    uCAJ data input cut pole T₀ (moved data) j l q price proof hl lj J e Jn en gPow dPow root hdr hf x (bp x))
  simp only[EdgeRate70.due,EdgeRate70.value,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    <- Finset.mul_sum,cs,ps] at pp
  exact pp
 exact uB9I ledger (uCAL B input j level J e Jn en gPow dPow sites)
end
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTEdgeEnd70
end
