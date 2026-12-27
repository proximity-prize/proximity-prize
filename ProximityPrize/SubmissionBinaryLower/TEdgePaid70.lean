import ProximityPrize.SubmissionBinaryLower.TEdgePart0x70



import ProximityPrize.SubmissionBinaryLower.WallMass12869

import ProximityPrize.SubmissionBinaryLower.TLongCaps68

import ProximityPrize.SubmissionBinaryLower.WallLaw67
import ProximityPrize.SubmissionBinaryLower.WallMass12868
import ProximityPrize.SubmissionBinaryLower.TEdgePoint70
set_option linter.all false
set_option Elab.async false
section ProofsTEdgePaid70
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 3700000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.T60
open AlphaTerminalLog6430

theorem edgePaid70 {x:ℕ→ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (rg:EdgeRange70 H y m):EdgeBill70 x db dp fund:=by
 rcases rg with row|row|row|row|row|row|row|row|row|row|row|row|row|row|row|row
 ·exact edgeAccount0x70 ac row
 ·exact edgeAccount1x70 ac row
 ·exact edgeAccount2x70 ac row
 ·exact edgeAccount3x70 ac row
 ·exact edgeAccount4x70 ac row
 ·exact edgeAccount5x70 ac row
 ·exact edgeAccount6x70 ac row
 ·exact edgeAccount7x70 ac row
 ·exact edgeAccount8x70 ac row
 ·exact edgeAccount9x70 ac row
 ·exact edgeAccount10x70 ac row
 ·exact edgeAccount11x70 ac row
 ·exact edgeAccount12x70 ac row
 ·exact edgeAccount13x70 ac row
 ·exact edgeAccount14x70 ac row
 ·exact edgeAccount15x70 ac row
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTEdgePaid70

section ProofsTEdgeBonus70
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.T60
open B6430Wall1R
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1Hasse2
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
section
set_option maxHeartbeats 3500000
private theorem simple54 {F:Type*} [Field F] (x:F) {J E P Q:F[X]}
  (Jn:J≠0) (Pn:P≠0) (Qn:Q≠0) (cop:IsCoprime P Q) (Rz:hasseR J E P Q=0)
  (hJ:J.rootMultiplicity x=0)
  (hg:(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)=1)
  (nz:(J*E).derivative≠0):1≤(J*E).derivative.rootMultiplicity x:=by
 have hn:hasseRNum J E P Q=0:=by
  by_contra hne
  exact (hasseR_ne_zero_iff J E P Q Jn Pn).mpr hne Rz
 have hQ:Q.rootMultiplicity x=0:=by
  by_contra hnq
  have hP:Polynomial.X-C x∣P:=by
   rw[← pow_one (Polynomial.X-C x),← le_rootMultiplicity_iff Pn];omega
  have hQ:Polynomial.X-C x∣Q:=by
   rw[← pow_one (Polynomial.X-C x),← le_rootMultiplicity_iff Qn];omega
  exact (irreducible_X_sub_C x).not_isUnit (cop.isUnit_of_dvd' hP hQ)
 have hP:P.rootMultiplicity x=1:=by omega
 have je:J.eval x≠0:=fun h=>by
  have:1≤J.rootMultiplicity x:=(le_rootMultiplicity_iff Jn).mpr
   (by simpa only [pow_one] using dvd_iff_isRoot.mpr h)
  omega
 have qe:Q.eval x≠0:=fun h=>by
  have:1≤Q.rootMultiplicity x:=(le_rootMultiplicity_iff Qn).mpr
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
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend jK
private lemma nzK (f:K[X]) (h:f≠0):planeMap f≠0:=
 (_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr h
variable {D:KerD45Data} {s:KerD45Syzygy D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
attribute [local irreducible] Ndom
private theorem deriv54 (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (j:ℕ) (J e:K[X]) (Jn:J≠0) (en:e≠0) (df:(J*e).derivative≠0)
  (gd:A.secondG B=J ^ (2 ^ j)) (ed:B.den=e ^ (2 ^ j))
  (sites:Finset L) :
  4*(∑ x∈sites,((2^j:ℕ):ℤ)*((J.map jK*e.map jK).derivative.rootMultiplicity x:ℤ)) ≤
   4*(B.den.natDegree:ℤ)+((alphaY (C A.eta) B.num B.den).natDegree:ℤ):=by
 let H:=(2:ℕ) ^ j
 let Y₁:=alphaY (C A.eta) B.num B.den
 let source:=(C A.gamma) ^ 4*Y₁
 have Y_ne:Y₁≠0:=(alphaY_separable (c:=C A.eta) B.coprime).ne_zero
 have sd:source.natDegree=Y₁.natDegree:=by
  unfold source
  rw[natDegree_mul (pow_ne_zero 4 (C_ne_zero.mpr A.gamma_ne)) Y_ne,natDegree_pow,natDegree_C]
  omega
 have powEq:(2:ℕ) ^ (j+2)=H*4:=by unfold H; rw[pow_add]; rfl
 have eq:source=Ndom*e ^ (2 ^ (j+2))+J ^ (2 ^ (j+2)):=by
  have loc:Ndom*B.den ^ 4=source+(A.secondG B) ^ 4:=B.locator
  rw[gd,ed,← pow_mul,← pow_mul,← powEq] at loc
  linear_combination -loc-(J ^ (2 ^ (j+2)))*CharTwo.two_eq_zero (R:=K[X])
 obtain ⟨low,high,lo,hi,lin,split⟩:=native_locator_power_split (j+2) (by omega)
 have cap:=beta_level_derivative_cap (j+2) Ndom low high J e source ⟨lo,hi⟩ en lin split eq
 have hden:B.den.natDegree=H*e.natDegree:=by rw[ed,natDegree_pow]
 have h4cap:4*(H*(J*e).derivative.natDegree)≤4*B.den.natDegree+Y₁.natDegree:=by
  have hmul:4*H*(source.natDegree/(2 ^ (j+2))) ≤ source.natDegree:=by
   have hsc:4*H=2 ^ (j+2):=by rw[powEq,mul_comm]
   rw[hsc]
   exact Nat.mul_div_le _ _
  have hmul2:=Nat.mul_le_mul_left (4*H) cap
  rw[Nat.mul_add] at hmul2
  have h1:4*H*(J*e).derivative.natDegree=4*(H*(J*e).derivative.natDegree):=by ring
  have h2:4*H*e.natDegree=4*B.den.natDegree:=by rw[hden]; ring
  rw[h1,h2] at hmul2
  omega
 have hjK:Function.Injective jK:=(algebraMap K L).injective
 have diff:(J.map jK*e.map jK).derivative=((J*e).derivative).map jK:=by
  rw[← Polynomial.map_mul,derivative_map]
 have mass:=sum_multiplicities_le_degree (J.map jK*e.map jK).derivative sites
 have deg:=mass.trans (show (J.map jK*e.map jK).derivative.natDegree=(J*e).derivative.natDegree by
  rw[diff,natDegree_map_eq_of_injective hjK]).le
 have all:=(Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left H deg)).trans h4cap
 rw[← Finset.mul_sum]
 exact_mod_cast all
theorem edge_bonus70 (data:A.TerminalData B r) (input:AlphaTerminalLog6430.NativeInputs A r)
  (j l:ℕ) (level:4≤j) (lj:l+2=j) (J e:K[X]) (Jn:J≠0) (en:e≠0) (df:(J*e).derivative≠0)
  (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j)) (root:EL)
  (hdr:rationalDerivative root≠0)
  (hRz:hasseR (J.map jK) (e.map jK) (ratModel root).num (ratModel root).denom=0)
  (sites:Finset L) (hsub_z:terminalSupport (ext (planeMap B.den)) ⊆ sites) :
  ∃ bonus:L→ℤ,
  (8*(∑ x∈sites,bonus x)≤12*(B.den.natDegree:ℤ)+((alphaY (C A.eta) B.num B.den).natDegree:ℤ)) ∧
  ∀ x:L, EdgeBonus70 ((2:ℤ)^l) (ord x (ext (planeMap (A.secondG B)))) (ord x (ext (planeMap B.den)))
    (ord x root) (ord x (root+1)) (ord x (rationalDerivative root/root))
    (terminalDerivativeCharge j J x) (bonus x):=by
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
 have rn:root≠0:=fun hz=> hdr (by
  rw[hz,← map_zero (algebraMap L[X] EL),rationalDerivative_algebraMap,derivative_zero,map_zero])
 have hr1:root+1≠0:=fun hz=> hdr (by
  have h1:root=1:=(eq_neg_of_add_eq_zero_left hz).trans (CharTwo.neg_eq _)
  rw[h1,← map_one (algebraMap L[X] EL),rationalDerivative_algebraMap,derivative_one,map_zero])
 obtain ⟨hPn,hQn,hcopPQ,hord_root,hlog_rel,_,hplus⟩:=ratModel_root_relations root rn
 obtain ⟨hWn,hord_log⟩:=hlog_rel hdr
 let gV:=ext (planeMap (A.secondG B))
 let rV:=ext R
 let kV:=ext A.terminalK
 let dV:=ext (A.terminalD B)
 let yV:=ext (A.terminalY B)
 let zV:=ext (planeMap B.den)
 let bonus (x:L):ℤ:=H*(((JL*eL).derivative.rootMultiplicity x / 2 : ℕ):ℤ)+ord x zV
 have hHpos:(0:ℤ)<H:=by dsimp only[H];positivity
 have hnz:(JL*eL).derivative≠0:=by
  dsimp only[JL,eL]
  rw[← Polynomial.map_mul,derivative_map];exact (Polynomial.map_ne_zero_iff hjK).mpr df
 have hbonus:8*(∑ x∈sites,bonus x)≤12*(B.den.natDegree:ℤ)+((alphaY (C A.eta) B.num B.den).natDegree:ℤ):=by
  unfold bonus
  rw[Finset.sum_add_distrib,terminal_sum_degree zV sites hsub_z]
  have hdZ:spatialDegree zV=(B.den.natDegree:ℤ):=by
   unfold zV
   rw[spatialDegree_extend _ _ (nzK _ B.den_ne),spatialDegree_algebraMap]
  rw[hdZ]
  have hev_sum:2*(∑ x∈sites,H*(((JL*eL).derivative.rootMultiplicity x / 2 : ℕ):ℤ)) =
    ∑ x∈sites,H*((JL*eL).derivative.rootMultiplicity x:ℤ):=by
   rw[Finset.mul_sum]
   refine Finset.sum_congr rfl fun x _ => ?_
   have hder:(JL*eL).derivative=hasseW JL eL:=by unfold hasseW; rw[derivative_mul]
   have hev:=hasseW_even_mult x JL eL (hder ▸ hnz)
   rw[hder]
   have hmul:2*((hasseW JL eL).rootMultiplicity x / 2)=(hasseW JL eL).rootMultiplicity x:=by omega
   have hmulZ:(2:ℤ)*(((hasseW JL eL).rootMultiplicity x / 2 : ℕ):ℤ)=((hasseW JL eL).rootMultiplicity x:ℤ):=by
    exact_mod_cast hmul
   linarith only[congrArg (H*·) hmulZ]
  dsimp only[H,JL,eL] at hev_sum ⊢
  linarith only[hev_sum,deriv54 A B j J e Jn en df gPow dPow sites]
 refine ⟨bonus,hbonus,?_⟩
 intro x
 have hh:H=4*(2:ℤ)^l:=by dsimp only[H];rw[←lj,Nat.cast_pow,Nat.cast_ofNat,pow_add];ring
 obtain ⟨kind,atSite⟩:=exists_terminalSiteAt D cap x
 obtain ⟨m,pr⟩:=data.point_rows p0 bn qn p2 q2 r2 Tn norm width cap primitive x atSite
 have hpowG:=terminal_power_order j J Jn x
 have hpowE:=terminal_power_order j e en x
 dsimp only at hpowG hpowE
 rw[← gPow] at hpowG
 rw[← dPow] at hpowE
 have hGdiv:H∣(data.pointNumbers x m).secondNumerator:=
  Int.dvd_iff_emod_eq_zero.mpr hpowG.2.1
 have hzdiv:H∣(data.pointNumbers x m).secondDenominator:=
  Int.dvd_iff_emod_eq_zero.mpr hpowE.2.1
 have hc_eq:terminalDerivativeCharge j J x =
   (data.pointNumbers x m).secondNumerator-H*((data.pointNumbers x m).secondNumerator/H % 2):=by
  change terminalDerivativeCharge j J x =
   ord x (ext (planeMap (A.secondG B)))-H*(ord x (ext (planeMap (A.secondG B)))/H % 2)
  have hGdiv':((2^j:ℕ):ℤ)∣ord x (ext (planeMap (A.secondG B))):=hGdiv
  dsimp only[H]
  rw[hpowG.2.2.1,mul_sub,Int.mul_ediv_cancel' hGdiv']
 have hJmult:(data.pointNumbers x m).secondNumerator=H*(JL.rootMultiplicity x:ℤ):=by
  change ord x (ext (planeMap (A.secondG B)))=_
  rw[gPow,map_pow,map_pow,ord_pow x (lift _ (nzK _ Jn)),extended_polynomial_order]
 have hEmult:(data.pointNumbers x m).secondDenominator=H*(eL.rootMultiplicity x:ℤ):=by
  change ord x (ext (planeMap B.den))=_
  rw[dPow,map_pow,map_pow,ord_pow x (lift _ (nzK _ en)),extended_polynomial_order]
 have hJE_of_GH:(data.pointNumbers x m).secondNumerator=H →
   JL.rootMultiplicity x=1∧eL.rootMultiplicity x=0:=by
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
 have hno23:(data.pointNumbers x m).secondNumerator=H→0<ord x root →
   ord x root % 4≠2∧ord x root % 4≠3:=by
  intro hGH hbpos
  obtain ⟨hJ1,hE0⟩:=hJE_of_GH hGH
  rw[hord_root x] at hbpos ⊢
  constructor
  ·intro h2;exact hasse_R_ne_zero_simple_J_mod23 x hJnL hEnL hPn hQn hcopPQ hJ1 hE0 hbpos (Or.inl h2) hRz
  ·intro h3;exact hasse_R_ne_zero_simple_J_mod23 x hJnL hEnL hPn hQn hcopPQ hJ1 hE0 hbpos (Or.inr h3) hRz
 have cov:(data.pointNumbers x m).secondDenominator≤bonus x:=by
  unfold bonus
  exact le_add_of_nonneg_left (mul_nonneg hHpos.le (Int.natCast_nonneg _))
 have ep:0≤(data.pointNumbers x m).secondDenominator:=pr.second_denominator_nonneg
 have simple:(data.pointNumbers x m).secondNumerator=0 → ord x root=1→H≤bonus x:=by
  intro hg hb
  have hj:JL.rootMultiplicity x=0:=by
   rw[hg] at hJmult
   have:= (mul_eq_zero.mp hJmult.symm).resolve_left hHpos.ne'
   omega
  rw[hord_root x] at hb
  have nz:(JL*eL).derivative≠0:=by
   dsimp only[JL,eL]
   rw[← Polynomial.map_mul,derivative_map];exact (Polynomial.map_ne_zero_iff hjK).mpr df
  have m1:1≤(JL*eL).derivative.rootMultiplicity x:=
   simple54 x hJnL hPn hQn hcopPQ hRz hj hb nz
  have mev:(JL*eL).derivative.rootMultiplicity x % 2 = 0:=
   hasseW_even_mult x JL eL nz
  have m2:(1:ℤ)≤(((JL*eL).derivative.rootMultiplicity x / 2 : ℕ):ℤ):=by omega
  have ez:0≤ord x zV:=ep
  unfold bonus
  nlinarith only[m2,hHpos,ez]
 have nc:=pr.second_numerator_nonneg
 have hc:0≤terminalDerivativeCharge j J x:=(charge_properties H _ _ (by
   have :=Nat.pow_le_pow_right (by decide:0<2) level
   dsimp only[H]
   omega) nc hGdiv hc_eq).1
 change EdgeBonus70 ((2:ℤ)^l) (data.pointNumbers x m).secondNumerator (data.pointNumbers x m).secondDenominator
   (ord x root) (ord x (root+1)) (ord x log) (terminalDerivativeCharge j J x) (bonus x)
 refine ⟨hc,?_,?_,cov,?_,?_,?_⟩
 ·rw[←hh,hc_eq]
  have cap:=mul_le_mul_of_nonneg_left (show (data.pointNumbers x m).secondNumerator/H%2≤1 by omega) hHpos.le
  omega
 ·intro dbl
  have eq:(data.pointNumbers x m).secondNumerator=2*H:=by rw[hh];omega
  rw[hc_eq,eq,Int.mul_ediv_cancel _ hHpos.ne']
  norm_num
 ·rw[←hh];exact simple
 ·rw[←hh];exact hno23
 ·rw[←hh]
  intro hg hu hp
  obtain ⟨hJ1,hE0⟩:=hJE_of_GH hg
  have hb:(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)=0:=by rw[←hord_root x];exact hu
  have near:=hasse_zero_R_simple_J_near x hJnL hEnL hPn hQn hcopPQ hWn hRz hJ1 hE0 hb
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
