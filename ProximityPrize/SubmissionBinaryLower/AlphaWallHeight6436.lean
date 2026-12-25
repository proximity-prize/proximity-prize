import ProximityPrize.SubmissionBinaryLower.HeightBill65
import ProximityPrize.SubmissionBinaryLower.SpecE53
import ProximityPrize.SubmissionBinaryLower.PEMoveE48
import ProximityPrize.SubmissionBinaryLower.PEMoveD48
import ProximityPrize.SubmissionBinaryLower.SKApply60
import ProximityPrize.SubmissionBinaryLower.GroupOfEAccount45




set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1Hasse2
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
section
set_option maxHeartbeats 2200000
set_option maxRecDepth 6000
section GlobalBridge
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend jK
local notation "SL48" => Finset.subset_union_left
local notation "SR48" => Finset.subset_union_right
private lemma nzK (f:K[X]) (h:f≠0):planeMap f≠0 :=
 (_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr h
variable {D:KerD45Data} {s:KerD45Syzygy D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
attribute [local irreducible] refund49 rebate49 Ndom
theorem native_terminal_wall1_window_global_E45
  (book:Point39.PriceBookE45) (data:A.TerminalData B r) (cut pole T₀:K[X]) (tn:T₀≠0) (cn:cut≠0) (pn:pole≠0) (moved:TSupport51 data cut pole T₀) (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0)
  (p2:p ^ 2=(D.gj 2*D.gj 0).derivative)
  (q2:q ^ 2=(D.gj 2*D.gj 1).derivative) (r2:r ^ 2=(D.gj 1*D.gj 0).derivative)
  (Tn:T≠0) (norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2) =
   (planeMap Ndom) ^ 3*R ^ 4+(planeMap Ndom) ^ 4*T ^ 4)
  (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<508141)
  (cap:∀ i,D.k i≤3)
  (primitive:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
  (j:ℕ) (level:4≤j) (J e:K[X]) (Jn:J≠0) (en:e≠0) (df:(J*e).derivative≠0)
  (gPow:A.secondG B=J ^ (2 ^ j)) (dPow:B.den=e ^ (2 ^ j))
  (C₄ root:EL) (cPow:C₄ ^ 4=ext (A.terminalV B)*ext data.S*ext (A.terminalY B))
  (ratioPow:wall1NormalizedV A B j e C₄=root ^ (2 ^ (j-4)))
  (hdr:rationalDerivative root≠0)
  (hRn:hasseR (J.map jK) (e.map jK) (ratModel root).num (ratModel root).denom≠0)
  (t:Point39.Window) (range:t.bound ((2^j:ℕ):ℤ))
  (tnsp:t≠.sp)
  (hrange:t=.h512 → ((2^j:ℕ):ℤ)=512∨1024≤((2^j:ℕ):ℤ))
  (zeros45:FifthJet.Trial.ZeroE45 (J.map jK) (e.map jK) root) :
  let degR:ℚ:=spatialDegree R
  let zDen:ℚ:=(B.den.natDegree:ℤ)
  let degK:ℚ:=spatialDegree (nativeDeterminantValue p q r)
  let degY:ℚ:=((alphaY (C A.eta) B.num B.den).natDegree:ℤ)
  let degU:ℚ:=(spatialDegree A.P:ℚ)+(spatialDegree B.next:ℚ)+degY
  let nLow:ℚ:=((D.n0+D.n1:ℕ):ℤ)
  let nOne:ℚ:=(D.n1:ℤ)
  let nThree:ℚ:=(D.n3:ℤ)
  Erows45 degR zDen degK degU degY nLow nOne nThree (((D.gj 2).natDegree:ℚ)-((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ)) ∧
  (DirectCaps67 degR zDen degK degU degY nLow nOne nThree (((D.gj 2).natDegree:ℚ)-((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ)) ∨
   Point39.Witness53 .p 16 (cut.natDegree:ℚ) (pole.natDegree:ℚ) (rebate49 D cut pole:ℚ) (T₀.natDegree:ℚ) degR zDen degK degU degY nLow nOne nThree (((D.gj 2).natDegree:ℚ)-((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ))) ∨
  PERows49 (cut.natDegree:ℚ) (pole.natDegree:ℚ) (rebate49 D cut pole:ℚ) degR zDen degK degU degY nLow nOne nThree ∧
  Point39.Extra53 (cut.natDegree:ℚ) (pole.natDegree:ℚ) (rebate49 D cut pole:ℚ) (T₀.natDegree:ℚ) degR zDen degK degU degY nLow nOne nThree (((D.gj 2).natDegree:ℚ)-((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ)):=by
 let H:ℤ:=((2 ^ j:ℕ):ℤ)
 let JL:=J.map jK
 let eL:=e.map jK
 let P:=(ratModel root).num
 let Q:=(ratModel root).denom
 let Rexpr:=hasseR JL eL P Q
 let log:=rationalDerivative root/root
 have hjK:Function.Injective jK:=(algebraMap K L).injective
 have hJnL:JL≠0:=(Polynomial.map_ne_zero_iff hjK).mpr Jn
 have lift (w:E) (wn:w≠0):ext w≠0:=(_root_.map_ne_zero ext).mpr wn
 have rn:root≠0:=fun hz => hdr (by
  rw[hz,← map_zero (algebraMap L[X] EL),rationalDerivative_algebraMap,derivative_zero,map_zero])
 have hr1:root+1≠0:=fun hz => hdr (by
  have h1:root=1:=(eq_neg_of_add_eq_zero_left hz).trans (CharTwo.neg_eq _)
  rw[h1,← map_one (algebraMap L[X] EL),rationalDerivative_algebraMap,derivative_one,map_zero])
 obtain ⟨hPn,hQn,hcopPQ,hord_root,hlog_rel,_,rootPlus⟩:=ratModel_root_relations root rn
 obtain ⟨hWn,hord_log⟩:=hlog_rel hdr
 let gV:=ext (planeMap (A.secondG B))
 let rV:=ext R
 let kV:=ext A.terminalK
 let dV:=ext (A.terminalD B)
 let yV:=ext (A.terminalY B)
 let zV:=ext (planeMap B.den)
 have hHpos:0<H:=by unfold H; positivity
 have henL:eL≠0:=(Polynomial.map_ne_zero_iff hjK).mpr en
 have dfL:(JL*eL).derivative≠0:=by
  unfold JL eL
  rw[← Polynomial.map_mul,derivative_map]
  exact (Polynomial.map_ne_zero_iff hjK).mpr df
 have copL (x:L) (hx:(JL.rootMultiplicity x:ℤ)=1):(eL.rootMultiplicity x:ℤ)=0:=by
  obtain ⟨kind,atSite⟩:=exists_terminalSiteAt D cap x
  obtain ⟨m,pr⟩:=data.point_rows p0 bn qn p2 q2 r2 Tn norm width cap primitive x atSite
  have hg:(data.pointNumbers x m).secondNumerator=H*(JL.rootMultiplicity x:ℤ):=by
   change ord x (ext (planeMap (A.secondG B)))=_
   rw[gPow,map_pow,map_pow,ord_pow x (lift _ (nzK _ Jn)),extended_polynomial_order]
  have he:(data.pointNumbers x m).secondDenominator=H*(eL.rootMultiplicity x:ℤ):=by
   change ord x (ext (planeMap B.den))=_
   rw[dPow,map_pow,map_pow,ord_pow x (lift _ (nzK _ en)),extended_polynomial_order]
  rw[hx,mul_one] at hg
  have nz:(data.pointNumbers x m).secondNumerator≠0:=by rw[hg]; exact hHpos.ne'
  have h0:(data.pointNumbers x m).secondDenominator=0:=by
   exact pr.coprime_second.resolve_left nz
  rw[h0] at he
  exact (mul_eq_zero.mp he.symm).resolve_left hHpos.ne'
 have denL:(B.den.natDegree:ℤ)=H*(eL.natDegree:ℤ):=by
  unfold eL H
  rw[dPow,natDegree_pow,natDegree_map_eq_of_injective hjK,Nat.cast_mul]
 have minY43:2*2^j+4*B.den.natDegree≤(alphaY (C A.eta) B.num B.den).natDegree:=by
  have hj:=A.locator_height_le_6422 B bn width j J e gPow dPow
  obtain ⟨low,high,ld,_,split⟩:=native_locator_exact_split j hj
  have deg:=A.locator_degree_exact_6422 B j J e gPow dPow low high ld split
  rw[deg]
  exact le_max_left _ _
 have minY:4*B.den.natDegree≤(alphaY (C A.eta) B.num B.den).natDegree :=
  (Nat.le_add_left _ _).trans minY43
 let Y41:=((alphaY (C A.eta) B.num B.den).natDegree:ℤ)-4*(B.den.natDegree:ℤ)
 have Y41n:0≤Y41:=by clear * - minY Y41;unfold Y41;omega
 have capsL (i:ℕ) :
   4*H*((eL*hasseDeriv i JL+JL*hasseDeriv i eL).natDegree:ℤ) ≤
   8*(B.den.natDegree:ℤ)+Y41:=by
  change 4*H*((hasseD i (J.map jK) (e.map jK)).natDegree:ℤ)≤_
  rw[hasseD_map,natDegree_map_eq_of_injective hjK]
  have h:=Int.ofNat_le.mpr (second_ratio_hasseD_cap41 A B j J e gPow dPow i minY)
  simp only[Nat.cast_add,Nat.cast_mul] at h
  unfold H Y41
  norm_num only [Nat.cast_ofNat] at h
  linarith only[h]
 have hdeg39:eL.natDegree≤JL.natDegree:=by
  unfold eL JL
  rw[natDegree_map_eq_of_injective hjK,natDegree_map_eq_of_injective hjK]
  have dg:=(A.second_G_degree B bn width).2
  rw[gPow,dPow,natDegree_pow,natDegree_pow] at dg
  apply Nat.le_of_mul_le_mul_left _ (by positivity:0<2 ^ j)
  clear * - dg
  omega
 let YE:=if H=256∧Y41=512∧(B.den.natDegree:ℤ)=0 then 0 else Y41
 have ye:0≤ YE∧YE≤ Y41:=by
  clear * - YE Y41n
  unfold YE
  split<;>omega
 have capE (i:ℕ) :
   4*H*((eL*hasseDeriv i JL+JL*hasseDeriv i eL).natDegree:ℤ) ≤
   8*(B.den.natDegree:ℤ)+YE:=by
  have d:=capsL i
  unfold YE
  split
  ·next eq =>
   rw[eq.1,eq.2.1,eq.2.2] at d
   rw[eq.1,eq.2.2]
   clear * - d
   omega
  exact d
 obtain ⟨mode,jet,jetNZ,jetCap0,jetLocal,sel,W,Wn,capW0,atW,seven,R2,R2nz,cap20,at2⟩ :=
  FifthJet.Trial.native_certificateED47 JL eL hJnL henL dfL copL root rn hr1 hdr H (B.den.natDegree:ℤ)
   YE hHpos denL ye.1 capE hdeg39 zeros45
 let Wd:=if rationalDerivative W=0 then W else rationalDerivative W
 let a0:ℤ:=if rationalDerivative W=0 then 0 else if H=64 then 2 else 3
 have rate:Point39.Rate47 a0:=by
  unfold a0 Point39.Rate47
  split_ifs<;>decide
 have pair:a0=0∨(a0=(if H=64 then 2 else 3)∧H*spatialDegree Wd≤ H*spatialDegree W-H):=by
  unfold a0 Wd
  by_cases hz:rationalDerivative W=0
  ·exact .inl (if_pos hz)
  rw[if_neg hz,if_neg hz]
  exact .inr ⟨rfl,by nlinarith only[hHpos,rational_derivative_spatial_degree_le W hz]⟩
 have jetCap:H*spatialDegree jet≤FifthJet.Price mode (B.den.natDegree:ℤ)
   ((alphaY (C A.eta) B.num B.den).natDegree:ℤ):=by
  refine jetCap0.trans ?_
  clear * - mode Y41 ye
  unfold Y41 at ye
  cases mode<;>simp only[FifthJet.Price]<;>omega
 have cap2:4*H*spatialDegree R2≤3*(8*(B.den.natDegree:ℤ)+
   ((alphaY (C A.eta) B.num B.den).natDegree:ℤ)):=by
  refine cap20.trans ?_
  clear * - Y41 ye
  unfold Y41 at ye
  omega
 let dp:=ext (planeMap pole)
 let dc:=ext (planeMap cut)
 let ds:=ext (planeMap T₀)
 let lead:=planeMap (D.gj 2)
 let sites:Finset L:=((((((terminalSupport dp ∪ (terminalSupport (ext lead) ∪ ((D.gj 2).map jK).roots.toFinset)) ∪ terminalSupport dc) ∪ terminalSupport ds) ∪ (terminalSupport Wd ∪ terminalSupport R2)) ∪ ((terminalSupport W ∪ terminalSupport zV) ∪ (terminalSupport gV ∪ terminalSupport rV))) ∪ (((terminalSupport kV ∪ terminalSupport dV) ∪ (terminalSupport yV ∪ terminalSupport log)) ∪ ((terminalSupport Rexpr ∪ terminalSupport root) ∪ (alphaThreeSites D ∪ (terminalSupport jet ∪ orderOneSites D)))))
 have hsub_ds:terminalSupport ds ⊆ sites:=((((SR48).trans SL48).trans SL48).trans SL48)
 have hdS:spatialDegree ds=(T₀.natDegree:ℤ):=by
  unfold ds
  rw[spatialDegree_extend _ _ (nzK _ tn),spatialDegree_algebraMap]
 have hsub_dp:terminalSupport dp ⊆ sites:=(((((SL48).trans SL48).trans SL48).trans SL48).trans SL48).trans SL48
 have hdP:spatialDegree dp=(pole.natDegree:ℤ):=by
  unfold dp
  rw[spatialDegree_extend _ _ (nzK _ pn),spatialDegree_algebraMap]
 have hsub_dc:terminalSupport dc ⊆ sites:=(((((((SR48).trans SL48)).trans SL48)).trans SL48)).trans SL48
 have hdC:spatialDegree dc=(cut.natDegree:ℤ):=by
  unfold dc
  rw[spatialDegree_extend _ _ (nzK _ cn),spatialDegree_algebraMap]
 have hsub_Wd:terminalSupport Wd ⊆ sites:=((((((SL48).trans SR48)).trans SL48)).trans SL48)
 have hsub_2:terminalSupport R2 ⊆ sites:=((((((SR48).trans SR48)).trans SL48)).trans SL48)
 have hsub_W:terminalSupport W ⊆ sites:=((((((SL48).trans SL48)).trans SR48)).trans SL48)
 have hsub_z:terminalSupport zV ⊆ sites:=((((((SR48).trans SL48)).trans SR48)).trans SL48)
 have hsub_g:terminalSupport gV ⊆ sites:=((((((SL48).trans SR48)).trans SR48)).trans SL48)
 have hsub_r:terminalSupport rV ⊆ sites:=((((((SR48).trans SR48)).trans SR48)).trans SL48)
 have hsub_k:terminalSupport kV ⊆ sites:=((((((SL48).trans SL48)).trans SL48)).trans SR48)
 have hsub_d:terminalSupport dV ⊆ sites:=((((((SR48).trans SL48)).trans SL48)).trans SR48)
 have hsub_y:terminalSupport yV ⊆ sites:=((((((SL48).trans SR48)).trans SL48)).trans SR48)
 have hsub_log:terminalSupport log ⊆ sites:=((((((SR48).trans SR48)).trans SL48)).trans SR48)
 have hsub_R:terminalSupport Rexpr ⊆ sites:=((((((SL48).trans SL48)).trans SR48)).trans SR48)
 have hsub_root:terminalSupport root ⊆ sites:=((((((SR48).trans SL48)).trans SR48)).trans SR48)
 have hsub_th:alphaThreeSites D ⊆ sites:=((((((SL48).trans SR48)).trans SR48)).trans SR48)
 have hsub_jet:terminalSupport jet ⊆ sites:=((((((((SL48).trans SR48)).trans SR48)).trans SR48)).trans SR48)
 have hsub_one:orderOneSites D ⊆ sites:=((((((((SR48).trans SR48)).trans SR48)).trans SR48)).trans SR48)
 have sa:terminalSupport (ext lead) ⊆ sites:=by intro x hx; simp[sites,hx]
 let odd (x:L):=ord x (ext lead)%2
 have osum:(∑ x∈sites,odd x)=((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ):=by
  have h:=reduced_leading_degree_eq_odd_sum jK (D.gj 2) D.g2_ne_zero sites (by intro x hx;simp[sites,hx])
  rw[h,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x _
  dsimp only[odd,lead]
  rw[extended_polynomial_order]; omega
 have asum:(∑ x∈sites,ord x (ext lead))=((D.gj 2).natDegree:ℤ):=by
  rw[terminal_sum_degree (ext lead) sites sa,spatialDegree_extend jK lead (nzK _ D.g2_ne_zero)]
  exact spatialDegree_algebraMap _
 have hpoint:∀ x∈sites,
   (sel≠.skip → ∀(p':ℤ) (d':Point39.Line53),Point39.Level53 p' H → Point39.Eligible53 (Point39.picked53 sel) p' d' →
    0≤d'.val (ord x kV-2*ord x dc-ord x dp) (2*ord x dV+ord x yV-ord x dc-ord x dp-ord x ds)
     (ord x yV) (ord x gV-ord x rV+ord x dc-ord x ds) (ord x (ext lead)-odd x-d'.offset*ord x dp) (ord x gV) (terminalDerivativeCharge j J x)
     (orderOneCredit D x) (alphaThreeCredit D x) (squarePolarAllowance D x) (refund49 D cut pole x:ℤ)
     (2*ord x ds) (ord x zV) (H*ord x log) (H*(ord x Rexpr-|ord x root|)) (H*ord x W)
     (if 0<ord x gV then ord x yV else 0)) ∧
   (Point39.Retained43 t mode sel → 0≤(Point39.table t mode (Point39.selected43 t)).score (ord x kV) (2*ord x dV+ord x yV) (ord x gV-ord x rV)
    (ord x gV) (ord x yV) (terminalDerivativeCharge j J x) (H*ord x log)
    (H*(ord x Rexpr - |ord x root|)) (H*ord x jet) (ord x zV) (alphaThreeCredit D x)
    (squarePolarAllowance D x) (orderOneCredit D x) (if 0< ord x gV then ord x yV else 0) (H*ord x W)) ∧
   (∀ (t':ℤ) (P':Point39.Weight) (Q':ℤ),0≤ Q' → Point39.Range43 t' H → (t'= -512 → (B.den.natDegree:ℤ)=0) →
    P'.V=0 → Point39.ValidE50 t' (Point39.specE45 sel) P' Q' → 0≤ P'.A∧0≤ P'.B∧P'.C+4*Q'≤ P'.B →
   0≤P'.score (ord x kV-2*ord x dc-ord x dp) (2*ord x dV+ord x yV-ord x dc-ord x dp) (ord x gV-ord x rV+ord x dc)
    (ord x gV) (ord x yV) (terminalDerivativeCharge j J x) (H*ord x log)
    (H*(ord x Rexpr - |ord x root|)) (H*ord x jet) (ord x zV) (alphaThreeCredit D x)
    (squarePolarAllowance D x) (orderOneCredit D x) (if 0< ord x gV then ord x yV else 0) (H*ord x W)+Q'*(refund49 D cut pole x:ℤ)) ∧
   (sel=.psi → ∀ (t':ℤ) (P':Point39.Weight) (Q':ℤ),0≤ Q' → Point39.Range43 t' H → (t'= -512 → (B.den.natDegree:ℤ)=0) →
    P'.V=0 → Point39.ValidD50 t' a0 (Point39.dSpec47 a0) P' Q' → 0≤ P'.A∧0≤ P'.B∧P'.C+4*Q'≤ P'.B →
   0≤P'.score (ord x kV-2*ord x dc-ord x dp) (2*ord x dV+ord x yV-ord x dc-ord x dp) (ord x gV-ord x rV+ord x dc)
    (ord x gV) (ord x yV) (terminalDerivativeCharge j J x) (H*ord x log)
    (H*(ord x Rexpr - |ord x root|)) (H*ord x jet) (ord x zV) (alphaThreeCredit D x)
    (squarePolarAllowance D x) (orderOneCredit D x) (if 0< ord x gV then ord x yV else 0)
     (H*((14-a0)*ord x W+a0*ord x Wd))+Q'*(refund49 D cut pole x:ℤ)) ∧
   (sel=.skip → 0≤pay60 (ord x kV) (2*ord x dV+ord x yV) (ord x gV-ord x rV)
    (ord x gV) (ord x yV) (terminalDerivativeCharge j J x) (H*ord x log)
    (H*(ord x Rexpr-|ord x root|)) (alphaThreeCredit D x) (squarePolarAllowance D x)):=by
  intro x _
  obtain ⟨kind,atSite⟩:=exists_terminalSiteAt D cap x
  obtain ⟨m,pr⟩:=data.point_rows p0 bn qn p2 q2 r2 Tn norm width cap primitive x atSite
  obtain ⟨_,hδ_eq,hv_eq⟩:=atSite.site_values
  rw[hδ_eq,hv_eq]
  have hpowG:=terminal_power_order j J Jn x
  have hpowE:=terminal_power_order j e en x
  dsimp only at hpowG hpowE
  rw[← gPow] at hpowG
  rw[← dPow] at hpowE
  have hGdiv:H∣(data.pointNumbers x m).secondNumerator :=
   Int.dvd_iff_emod_eq_zero.mpr hpowG.2.1
  have hzdiv:H∣(data.pointNumbers x m).secondDenominator :=
   Int.dvd_iff_emod_eq_zero.mpr hpowE.2.1
  have hc_eq:terminalDerivativeCharge j J x =
    (data.pointNumbers x m).secondNumerator-H*((data.pointNumbers x m).secondNumerator/H % 2):=by
   change terminalDerivativeCharge j J x =
    ord x (ext (planeMap (A.secondG B)))-H*(ord x (ext (planeMap (A.secondG B)))/H % 2)
   have hGdiv':((2 ^ j:ℕ):ℤ)∣ord x (ext (planeMap (A.secondG B))):=hGdiv
   dsimp only[H]
   rw[hpowG.2.2.1,mul_sub,Int.mul_ediv_cancel' hGdiv']
  have hb_eq:=wall1_local_b_eq data j level e en dPow C₄ root cPow ratioPow rn x m pr
  have hlog_bounds:=hasse_log_local_bounds x hPn hQn hcopPQ hWn
  have hΛ_lo : -H≤H*ord x log:=by
   rw[hord_log x,hord_root x]
   have h1:=hlog_bounds.1; nlinarith only[h1,hHpos]
  have hΛ_ev:ord x root % 2=0 → 0≤H*ord x log:=by
   intro hev
   rw[hord_log x,hord_root x]
   have h2:=hlog_bounds.2 (by rwa [← hord_root x]); nlinarith only[h2,hHpos]
  have hh_lo : -2≤ord x Rexpr - |ord x root|:=by
   rw[hord_root x]; exact hasse_h_always x hJnL hPn hQn hcopPQ hRn
  have hJmult:(data.pointNumbers x m).secondNumerator=H*(JL.rootMultiplicity x:ℤ):=by
   change ord x (ext (planeMap (A.secondG B)))=_
   rw[gPow,map_pow,map_pow,ord_pow x (lift _ (nzK _ Jn)),extended_polynomial_order]
  have hh_unit:(data.pointNumbers x m).secondNumerator=0 → 4∣ord x root →
    0≤ord x Rexpr - |ord x root|:=by
   intro hG0 h4b
   have hJ0:JL.rootMultiplicity x=0:=by
    rw[hG0] at hJmult
    have:(JL.rootMultiplicity x:ℤ)=0:=by nlinarith only[hJmult,hHpos]
    clear * - this
    omega
   rw[hord_root x] at h4b ⊢
   exact (hasse_h_four_dvd x hJnL hPn hQn hcopPQ hRn h4b).2 hJ0
  have hh_pole:(data.pointNumbers x m).secondNumerator=0 → ord x root = -1 →
    -1≤ord x Rexpr - |ord x root|:=by
   intro hG0 hb
   have hJ0:JL.rootMultiplicity x=0:=by
    rw[hG0] at hJmult
    have:(JL.rootMultiplicity x:ℤ)=0:=by nlinarith only[hJmult,hHpos]
    clear * - this
    omega
   rw[hord_root x] at hb ⊢
   exact hasse_h_simple_pole x hJnL hPn hQn hcopPQ hRn hJ0 hb
  have hh_4:4∣ord x root → -1≤ord x Rexpr - |ord x root|:=by
   intro h4b
   rw[hord_root x] at h4b ⊢
   exact (hasse_h_four_dvd x hJnL hPn hQn hcopPQ hRn h4b).1
  have hh_mod1:(data.pointNumbers x m).secondNumerator=H → 0<ord x root →
    ord x root % 4=1 → 0≤ord x Rexpr - |ord x root|:=by
   intro hGH hbpos hbmod1
   have hJ1:JL.rootMultiplicity x=1:=by
    rw[hGH] at hJmult
    have:(JL.rootMultiplicity x:ℤ)=1:=by nlinarith only[hJmult,hHpos]
    clear * - this
    omega
   rw[hord_root x] at hbpos hbmod1 ⊢
   exact hasse_h_simple_J_mod1 x hJnL hPn hQn hcopPQ hRn hJ1 hbpos hbmod1
  have jloc:FifthJet.Local mode ((data.pointNumbers x m).secondNumerator/H)
    (ord x root) (ord x (root+1)) ((H*ord x log)/H) (ord x jet):=by
   rw[hJmult,Int.mul_ediv_cancel_left _ hHpos.ne',Int.mul_ediv_cancel_left _ hHpos.ne']
   exact (jetLocal x).1
  have poleJ:0<(data.pointNumbers x m).secondDenominator → 0≤ord x jet:=by
   intro hx
   apply (jetLocal x).2
   have he:(data.pointNumbers x m).secondDenominator=H*(eL.rootMultiplicity x:ℤ):=by
    change ord x (ext (planeMap B.den))=_
    rw[dPow,map_pow,map_pow,ord_pow x (lift _ (nzK _ en)),extended_polynomial_order]
   by_contra ht
   have ht':(eL.rootMultiplicity x:ℤ)=0:=by clear * - ht; omega
   rw[ht',mul_zero] at he
   exact hx.ne' he
  have wloc:FifthJet.Trial.HigherE45 sel ((data.pointNumbers x m).secondNumerator/H)
    (ord x root) (ord x (root+1)) (ord x W):=by
   rw[hJmult,Int.mul_ediv_cancel_left _ hHpos.ne']
   exact (atW x).1
  have strongPole:sel=.psi → (data.pointNumbers x m).secondNumerator/H=0 →
    0<(data.pointNumbers x m).secondDenominator → min 0 (ord x root)≤ord x W:=by
   rw[hJmult,Int.mul_ediv_cancel_left _ hHpos.ne']
   intro hsel hz0 hpole
   refine (atW x).2 hsel hz0 ?_
   have he:(data.pointNumbers x m).secondDenominator=H*(eL.rootMultiplicity x:ℤ):=by
    change ord x (ext (planeMap B.den))=_
    rw[dPow,map_pow,map_pow,ord_pow x (lift _ (nzK _ en)),extended_polynomial_order]
   by_contra ht
   have ht':(eL.rootMultiplicity x:ℤ)=0:=by clear * - ht; omega
   rw[ht',mul_zero] at he
   exact hpole.ne' he
  have hnear:0<(data.pointNumbers x m).secondNumerator →
    0<(data.pointNumbers x m).leading+2*(data.pointNumbers x m).secondNumerator -
     ((data.pointNumbers x m).secondNumerator-(data.pointNumbers x m).firstDirection) -
     (2*(data.pointNumbers x m).terminalDenominator+(data.pointNumbers x m).finalSource) →
    0<(data.pointNumbers x m).secondNumerator+(data.pointNumbers x m).firstDenominator -
     (data.pointNumbers x m).crossPolynomial →
    ord x root=0∧∃ ν:ℤ,0<ν ∧
     4*min ((data.pointNumbers x m).leading+2*(data.pointNumbers x m).secondNumerator -
       ((data.pointNumbers x m).secondNumerator-(data.pointNumbers x m).firstDirection) -
       (2*(data.pointNumbers x m).terminalDenominator+(data.pointNumbers x m).finalSource))
      ((data.pointNumbers x m).secondNumerator+(data.pointNumbers x m).firstDenominator -
       (data.pointNumbers x m).crossPolynomial)≤H*ν ∧
     H*(ν-ν % 2)≤H*ord x log∧ν-2≤ord x Rexpr - |ord x root| ∧
     (4≤ν → 3≤ord x Rexpr - |ord x root|) ∧
     FifthJet.Local mode ((data.pointNumbers x m).secondNumerator/H) (ord x root)
      ν ((H*ord x log)/H) (ord x jet) ∧
     FifthJet.Trial.HigherE45 sel ((data.pointNumbers x m).secondNumerator/H) (ord x root) ν (ord x W):=by
   intro hGpos hLF hLS
   have hz0:(data.pointNumbers x m).secondDenominator=0:=by
    exact pr.coprime_second.resolve_left hGpos.ne'
   obtain ⟨hb0,hνpos,hHν⟩ :=
    wall1_fourth_error_near data j level e en dPow C₄ root cPow ratioPow rn hr1 x m hz0 hLF hLS
   have hνpos':0<(P+Q).rootMultiplicity x:=hνpos
   refine ⟨hb0,((P+Q).rootMultiplicity x:ℤ),by exact_mod_cast hνpos',hHν, ?_, ?_, ?_, ?_⟩
   ·rw[hord_log x,hb0,abs_zero,sub_zero]
    have hne:=hasse_log_near_even x hWn
    nlinarith only[hne,hHpos]
   ·rw[hb0,abs_zero,sub_zero]
    have hb0':(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)=0:=by
     rw[← hord_root x]; exact hb0
    exact (hasse_h_near_nu x hJnL hPn hQn hcopPQ hRn hb0').1 (Nat.succ_le_of_lt hνpos')
   ·intro hν4
    rw[hb0,abs_zero,sub_zero]
    have hb0':(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)=0:=by
     rw[← hord_root x]; exact hb0
    exact (hasse_h_near_nu x hJnL hPn hQn hcopPQ hRn hb0').2 (by exact_mod_cast hν4)
   ·rw[rootPlus hr1 x hb0] at jloc wloc
    exact ⟨jloc,wloc⟩
  have one:=one_le_allowance_6436 (D:=D) x
  have one0:0≤orderOneCredit D x:=by unfold orderOneCredit; split<;>decide
  have hs:=data.S_order_lower A B p0 bn qn p2 q2 r2 Tn norm cap primitive x
  rw[hδ_eq] at one
  rw[hδ_eq,hv_eq] at hs
  have zd:t=.sp → (data.pointNumbers x m).secondDenominator=0 :=
   fun h => (tnsp h).elim
  constructor
  ·intro ks p' d' lev eligible
   have valid:=eligible.2.2.2
   have ne:((Point39.picked53 sel):Point39.Mode53)≠.even:=Point39.picked53.ne sel
   rw[ite_eq_right ne] at valid
   have direct:=data.direct53 p0 bn qn p2 q2 r2 Tn norm width cap primitive x atSite cut pole pr
   have ticket:=data.ticket53 p2 q2 r2 cut pole x atSite pr bn qn direct
   obtain ⟨hH,h16,_,_⟩:=H_properties j level
   have value:= (moved x m kind atSite pr).local53 (m:=(Point39.picked53 sel)) (S:=ord x W) pr
    one0 one (fun eq => zero_site47 (eq ▸ atSite)) hs (Int.natCast_nonneg _) ticket
    hH h16 hGdiv hzdiv hc_eq hb_eq hΛ_lo hΛ_ev hh_lo hh_unit hh_4 hh_mod1
    (by rw[Point39.picked53.bare];exact Point39.picked53.read ks wloc.forget strongPole) (fun _ => hh_pole) (fun h=>False.elim (Point39.picked53.nf sel h))
    (by
     intro h1 h2 h3
     obtain ⟨w,z,wt,jt,yt,xt,uv,_,fresh⟩:=hnear h1 h2 h3
     exact ⟨w,z,wt,jt,yt,xt,uv,Point39.picked53.read ks fresh strongPole⟩)
    lev valid
   unfold Point39.Line53.atSite at value
   exact value
  constructor
  ·intro retained
   refine Point39.apply39 pr j level (ord x root) (H*ord x log)
    (ord x Rexpr - |ord x root|) (terminalDerivativeCharge j J x) t (orderOneCredit D x) mode (ord x jet)
    (Point39.selected43 t) sel (ord x W) (Point39.ready43 t mode sel retained)
    range one0 one hs zd hGdiv hzdiv hc_eq hb_eq hΛ_lo hΛ_ev hh_lo hh_unit hh_4 hh_mod1 hh_pole
    jloc.forget poleJ wloc.forget.1 strongPole ?_
   intro a b c
   obtain ⟨w,z,wt,jt,yt,xt,uv,ww,jj⟩:=hnear a b c
   exact ⟨w,z,wt,jt,yt,xt,uv,ww,jj.1⟩
  constructor
  ·intro t' P' Q' qp rg sp vz val plus
   have zv:t'= -512 → (data.pointNumbers x m).secondDenominator=0:=by
    intro h
    exact extended_constant_zero_6436 x B.den (by exact_mod_cast sp h)
   exact (moved x m kind atSite pr).old.applyE48 pr j level (ord x root) (H*ord x log)
    (ord x Rexpr - |ord x root|) (terminalDerivativeCharge j J x) t' (orderOneCredit D x)
    mode (ord x jet) sel (ord x W) P' vz Q' qp val plus (fun eq => zero_site47 (eq ▸ atSite)) rg one0 one hs zv hGdiv hzdiv hc_eq hb_eq hΛ_lo hΛ_ev
    hh_lo hh_unit hh_4 hh_mod1 hh_pole jloc.forget poleJ wloc.forget strongPole hnear (refund49 D cut pole x:ℤ) (Int.natCast_nonneg _) (data.paypoint49 p2 q2 r2 cut pole x atSite pr)
    (data.paypointBoost51 p2 q2 r2 cut pole x atSite pr bn (moved x m kind atSite pr).old)
  constructor
  ·intro psi t' P' Q' qp rg sp vz val plus
   have zv:t'= -512 → (data.pointNumbers x m).secondDenominator=0:=by
    intro h
    exact extended_constant_zero_6436 x B.den (by exact_mod_cast sp h)
   have blend (ν:ℤ) (wn:FifthJet.Trial.HigherE45 sel ((data.pointNumbers x m).secondNumerator/H)
     (ord x root) ν (ord x W)) :
     Point39.Blend47 a0 ((data.pointNumbers x m).secondNumerator/H)
      (data.pointNumbers x m).secondDenominator (ord x root) ν
      ((14-a0)*ord x W+a0*ord x Wd):=by
    rw[psi] at wn
    refine ⟨ord x W,ord x Wd,rfl,wn,strongPole psi,?_,?_,?_⟩
    ·unfold Wd
     split
     ·clear * - W x; omega
     next nz => exact rational_derivative_lower_order x Wn nz
    ·intro z
     have dz:rationalDerivative W=0:=by
      by_contra nu
      unfold a0 at z
      rw[if_neg nu] at z
      split at z<;>clear * - z<;>omega
     by_contra no
     exact (rational_derivative_odd_order x Wn (by clear * - no; omega)).1 dz
    ·intro nz hj hb
     have dd:rationalDerivative W≠0:=by
      intro eq
      exact nz (by unfold a0;rw[if_pos eq])
     unfold Wd
     rw[if_neg dd]
     rw[hJmult,Int.mul_ediv_cancel_left _ hHpos.ne'] at hj
     exact seven psi x hj hb dd
   refine (moved x m kind atSite pr).old.applyD48 pr j level (ord x root) (H*ord x log)
    (ord x Rexpr - |ord x root|) (terminalDerivativeCharge j J x) t' (orderOneCredit D x)
    (ord x jet) a0 rate ((14-a0)*ord x W+a0*ord x Wd) P' vz Q' qp val plus (fun eq => zero_site47 (eq ▸ atSite)) rg one0 one hs zv
    (AlphaTerminalLog6430.negative_pole48 data x m pr) hGdiv hzdiv hc_eq hb_eq hΛ_lo hΛ_ev
    hh_lo hh_unit hh_4 hh_mod1 hh_pole (blend 0 wloc.forget) ?_ (refund49 D cut pole x:ℤ) (Int.natCast_nonneg _) (data.paypoint49 p2 q2 r2 cut pole x atSite pr)
    (data.paypointBoost51 p2 q2 r2 cut pole x atSite pr bn (moved x m kind atSite pr).old)
   intro a b c
   obtain ⟨w,z,wt,jt,yt,xt,uv,_,jj⟩:=hnear a b c
   exact ⟨w,z,wt,jt,yt,xt,uv,blend z jj⟩
  intro ks
  refine applySk60 pr j level (ord x root) (H*ord x log)
   (ord x Rexpr - |ord x root|) (terminalDerivativeCharge j J x) (orderOneCredit D x)
   one0 hs hGdiv hzdiv hc_eq hb_eq hΛ_lo hΛ_ev hh_lo hh_unit hh_4 ?_ ?_ ?_
  ·rw[ks] at wloc
   exact wloc.1.2
  ·intro eq beq
   have hj:(JL.rootMultiplicity x:ℤ)=1:=by
    rw[hJmult] at eq
    exact mul_left_cancel₀ hHpos.ne' (eq.trans (mul_one H).symm)
   exact FifthJet.Trial.earn60 hJnL henL rn hr1 (at2 ks) hRn x hj (copL x hj) beq
  ·intro a b c
   obtain ⟨w,z,wt,jt,yt,xt,uv,_⟩:=hnear a b c
   exact ⟨w,z,wt,jt,yt,xt,uv⟩
 have hone_sum:=sum_one_credit D sites hsub_one
 have hth_sum:=sum_three_credit D cap sites hsub_th
 have hlow_sum:=sum_allowance_le D sites
 have hc_cap:=second_ratio_even_root_cap_tight A B j J e Jn en df gPow dPow sites
 have hR_cap:=native_hasseR_global_divisor_cap A B j J e Jn gPow dPow root rn hRn sites hsub_R hsub_root
 have hlog_deg:spatialDegree log ≤ -1:=terminal_log_degree rn hdr
 have hlog_le0:H*spatialDegree log ≤ -H:=by nlinarith only[hlog_deg,hHpos]
 obtain ⟨hdG,hdK,hdY,hdR,hdD⟩:=wall1_global_degrees data bn qn q2 width
 have hsum_R_mul :
   4*(H*(∑ x∈sites,ord x Rexpr - ∑ x∈sites, |ord x root|)) ≤
    8*(B.den.natDegree:ℤ)+((alphaY (C A.eta) B.num B.den).natDegree:ℤ):=by
  rw[← Finset.sum_sub_distrib]
  simpa only [mul_assoc] using hR_cap
 have hdZ:spatialDegree zV=(B.den.natDegree:ℤ):=by
  unfold zV
  rw[spatialDegree_extend _ _ (nzK _ B.den_ne),spatialDegree_algebraMap]
 have hroot_sum :
   H*spatialDegree root=4*((B.den.natDegree:ℤ)+spatialDegree kV -
    (2*spatialDegree dV+spatialDegree yV)+(spatialDegree gV-spatialDegree rV)):=by
  have hx:∀ x∈sites,H*ord x root=4*(ord x zV+ord x kV -
    (2*ord x dV+ord x yV)+(ord x gV-ord x rV)):=by
   intro x _
   obtain ⟨kind,site⟩:=exists_terminalSiteAt D cap x
   obtain ⟨m,pr⟩:=data.point_rows p0 bn qn p2 q2 r2 Tn norm width cap primitive x site
   exact wall1_local_b_eq data j level e en dPow C₄ root cPow ratioPow rn x m pr
  have eq:=Finset.sum_congr (rfl:sites=sites) hx
  simpa only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
   terminal_sum_degree root sites hsub_root,terminal_sum_degree zV sites hsub_z,hdZ,
   terminal_sum_degree kV sites hsub_k,terminal_sum_degree dV sites hsub_d,
   terminal_sum_degree gV sites hsub_g,terminal_sum_degree yV sites hsub_y,
   terminal_sum_degree rV sites hsub_r] using eq
 have numL:H*(JL.natDegree:ℤ)=524288+(B.den.natDegree:ℤ):=by
  have dg:=(A.second_G_degree B bn width).2
  rw[gPow,natDegree_pow] at dg
  unfold H JL
  rw[natDegree_map_eq_of_injective hjK]
  exact_mod_cast dg
 let U:ℤ:=spatialDegree A.P+spatialDegree B.next+((alphaY (C A.eta) B.num B.den).natDegree:ℤ)
 have heq:H*(spatialDegree root-4*((JL.natDegree:ℤ)-(eL.natDegree:ℤ))) =
   8*(B.den.natDegree:ℤ)+2*spatialDegree (nativeDeterminantValue p q r)-4*U-4*spatialDegree R:=by
  unfold U
  unfold kV dV yV gV rV at hroot_sum
  linarith only[hroot_sum,numL,denL,hdK,hdD,hdR,hdY,hdG]
 rw[heq] at capW0
 rw[mul_assoc] at capW0
 let delta:=8*(B.den.natDegree:ℤ)+2*spatialDegree (nativeDeterminantValue p q r)-4*U-4*spatialDegree R
 have capW:2*(H*spatialDegree W)≤ sel.price42 (B.den.natDegree:ℤ) Y41 delta:=by
  refine capW0.trans ?_
  unfold delta
  cases sel<;>simp only[FifthJet.Trial.price42]<;>omega
 have hcDiv:H ∣ ∑ x∈sites,terminalDerivativeCharge j J x:=by
  apply Finset.dvd_sum
  intro x _
  exact dvd_mul_right _ _
 have num43:2^j*J.natDegree=524288+B.den.natDegree:=by
  have d:=(A.second_G_degree B bn width).2
  rw[gPow,natDegree_pow] at d
  exact d
 have caps44:=B6444Jet.caps47 A B j J e Jn en gPow dPow num43 sites
 have min43:4*(B.den.natDegree:ℤ)+2*H≤((alphaY (C A.eta) B.num B.den).natDegree:ℤ):=by
  unfold H
  rw[add_comm]
  exact_mod_cast minY43
 obtain ⟨mn,dz,dy,dc'⟩:=sourceParts53 A B bn width j J e gPow dPow sites
 have caps:=B6444Jet.joint53 A B j J e Jn en gPow dPow num43 sites
 have rec49:(∑x∈sites,(refund49 D cut pole x:ℤ))≤(rebate49 D cut pole:ℤ):=by
  exact_mod_cast refund49_sum D cut pole sites
 let claim65:=fun (ks:sel≠.skip)=>Point39.aggregate53 (m:=(Point39.picked53 sel)) (db:=(cut.natDegree:ℤ)) (dt:=(pole.natDegree:ℤ))
  (δ:=(T₀.natDegree:ℤ)) (R:=spatialDegree R) (U:=U) (b:=(D.n1:ℤ)) (v:=(D.n3:ℤ))
  (a:=(((D.gj 2).natDegree:ℤ)-((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ))) (S:=H*spatialDegree W) caps (by positivity) mn hc_cap hsum_R_mul dz dy dc'
  (dvd_mul_right _ _) hdK hlow_sum rec49 (Or.inl hlog_le0) (by
  have cast:=Point39.picked53.fee (y:=((alphaY (C A.eta) B.num B.den).natDegree:ℤ)) ks capW
  unfold delta at cast
  push_cast at cast ⊢
  exact cast) (by
   intro p' d' lev eligible
   have total:=Finset.sum_nonneg (s:=sites) (fun x hx=>(hpoint x hx).1 ks p' d' lev eligible)
   simp only[Point39.Line53.val,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    terminal_sum_degree zV sites hsub_z,terminal_sum_degree gV sites hsub_g,terminal_sum_degree rV sites hsub_r,
    terminal_sum_degree kV sites hsub_k,terminal_sum_degree dV sites hsub_d,terminal_sum_degree yV sites hsub_y,
    terminal_sum_degree log sites hsub_log,terminal_sum_degree W sites hsub_W,terminal_sum_degree dc sites hsub_dc,
    hdC,terminal_sum_degree dp sites hsub_dp,hdP,terminal_sum_degree ds sites hsub_ds,hdS,hone_sum,hth_sum,hdZ,
    osum,asum] at total
   rw[hdG,hdY,hdR,hdD] at total
   exact total)
 have paid:=Point39.beginE53 book t mode sel H (spatialDegree R) (B.den.natDegree:ℤ)
   (spatialDegree (nativeDeterminantValue p q r)) U ((alphaY (C A.eta) B.num B.den).natDegree:ℤ)
   ((D.n0+D.n1:ℕ):ℤ) (D.n1:ℤ) (D.n3:ℤ) _ _ _ _ _ _ _ _ (cut.natDegree:ℤ) (pole.natDegree:ℤ) (rebate49 D cut pole:ℤ) (by positivity) (by positivity) hdK hc_cap hlog_le0 hsum_R_mul jetCap hlow_sum
   (by positivity) capW (fun ret => by
    have hsum:=Finset.sum_le_sum (fun x hx => (hpoint x hx).2.1 ret)
    simp only[Point39.Weight.score,Finset.sum_const_zero,Finset.sum_sub_distrib,
     Finset.sum_add_distrib,← Finset.mul_sum,
     terminal_sum_degree zV sites hsub_z,terminal_sum_degree gV sites hsub_g,terminal_sum_degree rV sites hsub_r,
     terminal_sum_degree kV sites hsub_k,terminal_sum_degree dV sites hsub_d,terminal_sum_degree yV sites hsub_y,
     terminal_sum_degree jet sites hsub_jet,terminal_sum_degree log sites hsub_log,terminal_sum_degree W sites hsub_W,
     hone_sum,hth_sum,hdZ] at hsum
    rw[hdG,hdY,hdR,hdD] at hsum
    exact hsum) (fun ks => by
    have bill:=Finset.sum_le_sum (fun x hx => (hpoint x hx).2.2.2.2 ks)
    simp only[pay60,Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
     terminal_sum_degree gV sites hsub_g,terminal_sum_degree rV sites hsub_r,terminal_sum_degree kV sites hsub_k,
     terminal_sum_degree dV sites hsub_d,terminal_sum_degree yV sites hsub_y,terminal_sum_degree log sites hsub_log,
     hth_sum] at bill
    rw[hdG,hdY,hdR,hdD] at bill
    unfold U
    linarith only[bill,hdK,hc_cap,hlow_sum,hlog_le0,hsum_R_mul,hHpos])
   range hrange min43 caps44 a0 (H*spatialDegree Wd) pair hcDiv (fun hh yy zz => by
    have hYe:YE=Y41-512:=by
     unfold YE Y41
     rw[hh,yy,zz]
     norm_num
    rw[hYe] at capW0
    exact capW0)
   (fun psi a t' P' Q' qp ha rg sp vz val plus => by
    subst a
    have sum43:=Finset.sum_le_sum (fun x hx => (hpoint x hx).2.2.2.1 psi t' P' Q' qp rg sp vz val plus)
    simp only[Point39.Weight.score,Finset.sum_const_zero,Finset.sum_sub_distrib,
     Finset.sum_add_distrib,← Finset.mul_sum,
     terminal_sum_degree zV sites hsub_z,terminal_sum_degree gV sites hsub_g,terminal_sum_degree rV sites hsub_r,
     terminal_sum_degree kV sites hsub_k,terminal_sum_degree dV sites hsub_d,terminal_sum_degree yV sites hsub_y,
     terminal_sum_degree jet sites hsub_jet,terminal_sum_degree log sites hsub_log,terminal_sum_degree W sites hsub_W,
     terminal_sum_degree Wd sites hsub_Wd,terminal_sum_degree dc sites hsub_dc,hdC,terminal_sum_degree dp sites hsub_dp,hdP,hone_sum,hth_sum,hdZ] at sum43
    rw[hdG,hdY,hdR,hdD] at sum43
    have hx:H*((14-a0)*spatialDegree W+a0*spatialDegree Wd) =
      (14-a0)*(H*spatialDegree W)+a0*(H*spatialDegree Wd):=by ring
    rw[hx] at sum43
    have rec49:(∑x∈sites,(refund49 D cut pole x:ℤ))≤(rebate49 D cut pole:ℤ):=by
     exact_mod_cast refund49_sum D cut pole sites
    exact sum43.trans (add_le_add_right (mul_le_mul_of_nonneg_left rec49 qp) _))
   (fun t' P' Q' qp rg sp vz val plus => by
    have sum43:=Finset.sum_le_sum (fun x hx => (hpoint x hx).2.2.1 t' P' Q' qp rg sp vz val plus)
    simp only[Point39.Weight.score,Finset.sum_const_zero,Finset.sum_sub_distrib,
     Finset.sum_add_distrib,← Finset.mul_sum,
     terminal_sum_degree zV sites hsub_z,terminal_sum_degree gV sites hsub_g,terminal_sum_degree rV sites hsub_r,
     terminal_sum_degree kV sites hsub_k,terminal_sum_degree dV sites hsub_d,terminal_sum_degree yV sites hsub_y,
     terminal_sum_degree jet sites hsub_jet,terminal_sum_degree log sites hsub_log,terminal_sum_degree W sites hsub_W,
     terminal_sum_degree dc sites hsub_dc,hdC,terminal_sum_degree dp sites hsub_dp,hdP,hone_sum,hth_sum,hdZ] at sum43
    rw[hdG,hdY,hdR,hdD] at sum43
    have rec49:(∑x∈sites,(refund49 D cut pole x:ℤ))≤(rebate49 D cut pole:ℤ):=by
     exact_mod_cast refund49_sum D cut pole sites
    exact sum43.trans (add_le_add_right (mul_le_mul_of_nonneg_left rec49 qp) _))
   ((((D.gj 2).natDegree:ℤ)-((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ)):ℚ) (fun hh ks=>by
    have w:=claim65 ks
    have heq:min H 2048=16:=by omega
    rw[heq] at w
    constructor
    ·intro hsel
     rw[hsel] at w
     have charge65:=Point39.ledgerA65_of w (by positivity) (by positivity) (by positivity)
     push_cast at charge65 ⊢
     exact charge65
    ·intro hsel
     rw[hsel] at w
     have charge65:=Point39.ledgerP65_of w (by positivity) (by positivity) (by positivity)
     push_cast at charge65 ⊢
     exact charge65)
 dsimp only
 rcases paid with early|⟨old,lo,ks⟩
 ·left
  obtain ⟨row,src⟩:=early
  unfold U at row
  push_cast at row ⊢
  refine ⟨row,?_⟩
  rcases src with easy|⟨hh,psi⟩
  ·left;unfold U at easy;push_cast at easy;exact easy
  right
  have w:=claim65 (by rw[psi];intro h;cases h)
  rw[psi] at w
  have heq:min H 2048=16:=by omega
  rw[heq] at w
  unfold U at w
  push_cast at w
  exact w
 refine Or.inr ⟨by unfold U at old;push_cast at old ⊢;exact old,?_⟩
 have levels:=(Point39.choose53 j H rfl lo).1
 right
 refine ⟨(Point39.picked53 sel),min H 2048,Point39.picked53.ne sel,levels,(fun h=>False.elim (Point39.picked53.ng sel h)),?_⟩
 have claim:=claim65 ks
 unfold U at claim
 push_cast at claim ⊢
 exact claim
end GlobalBridge
end
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000
section GlobalBridge
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend jK
attribute [local irreducible] Ndom
variable {D:KerD45Data} {s:KerD45Syzygy D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
theorem freeSupport53 (data:A.TerminalData B r):TSupport51 data 1 1 1:=by
 intro x m kind _ _
 left
 simp[planeMap]
theorem native_terminal_wall1_rows_global_6436
  (data:A.TerminalData B r) (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (Tn:T≠0) (norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2) =
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<508141)
  (cap: ∀ i,D.k i≤3)
  (primitive: ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
  (j:ℕ) (level:4≤j) (J e:K[X]) (Jn:J≠0) (en:e≠0) (df:(J*e).derivative≠0)
  (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j))
  (C₄ root:EL) (cPow:C₄^4=ext (A.terminalV B)*ext data.S*ext (A.terminalY B))
  (ratioPow:wall1NormalizedV A B j e C₄=root^(2^(j-4)))
  (hdr:rationalDerivative root≠0)
  (hRn:hasseR (J.map jK) (e.map jK) (ratModel root).num (ratModel root).denom≠0):
  let degR:ℚ:=spatialDegree R
  let zDen:ℚ:=(B.den.natDegree:ℤ)
  let degK:ℚ:=spatialDegree (nativeDeterminantValue p q r)
  let degY:ℚ:=((alphaY (C A.eta) B.num B.den).natDegree:ℤ)
  let degU:ℚ:=(spatialDegree A.P:ℚ)+(spatialDegree B.next:ℚ)+degY
  let nLow:ℚ:=((D.n0+D.n1:ℕ):ℤ)
  let nOne:ℚ:=(D.n1:ℤ)
  let nThree:ℚ:=(D.n3:ℤ)
  WallRows45 (B6407LowTangent.nativeDegreeOne D) (((D.gj 2).natDegree:ℚ)-((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ)) degR zDen degK degU degY nLow nOne nThree:=by
 have all (t:Point39.Window) (range:t.bound ((2^j:ℕ):ℤ))
   (tnsp:t≠.sp)
   (hrange:t=.h512→((2^j:ℕ):ℤ)=512∨1024≤((2^j:ℕ):ℤ)):
   let degR:ℚ:=spatialDegree R
   let zDen:ℚ:=(B.den.natDegree:ℤ)
   let degK:ℚ:=spatialDegree (nativeDeterminantValue p q r)
   let degY:ℚ:=((alphaY (C A.eta) B.num B.den).natDegree:ℤ)
   let degU:ℚ:=(spatialDegree A.P:ℚ)+(spatialDegree B.next:ℚ)+degY
   let nLow:ℚ:=((D.n0+D.n1:ℕ):ℤ)
   let nOne:ℚ:=(D.n1:ℤ)
   let nThree:ℚ:=(D.n3:ℤ)
   WallRows45 (B6407LowTangent.nativeDegreeOne D) (((D.gj 2).natDegree:ℚ)-((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ)) degR zDen degK degU degY nLow nOne nThree:=by
  unfold WallRows45
  by_cases g45:FifthJet.Trial.Zero45 (J.map jK) (e.map jK) root
  ·by_cases s45:FifthJet.Trial.ZeroE45 (J.map jK) (e.map jK) root
   ·rcases native_terminal_wall1_window_global_E45 Point39.checkedBookE45
     data 1 1 1 one_ne_zero one_ne_zero one_ne_zero (freeSupport53 data) p0 bn qn p2 q2 r2 Tn norm width cap primitive j level J e Jn en df gPow dPow
     C₄ root cPow ratioPow hdr hRn t range tnsp hrange s45 with hp48|hg48
    ·exact Or.inr (Or.inr hp48.1)
    ·left;simpa only [Polynomial.natDegree_one,Nat.cast_zero] using (GrowsMove48.pe hg48.1)
   rcases native_terminal_wall1_window_global_P45 data 1 1 1 one_ne_zero one_ne_zero one_ne_zero (freeSupport53 data) p0 bn qn p2 q2 r2 Tn norm
    width cap primitive j level J e Jn en df gPow dPow C₄ root cPow ratioPow hdr hRn
    t range tnsp hrange g45 s45 with hp48|hg48
   ·exact Or.inr (Or.inl hp48.1)
   ·left;simpa only [Polynomial.natDegree_one,Nat.cast_zero] using (GrowsMove48.pe hg48.1)
  exact Or.inl (native_terminal_wall1_window_global_G45 data p0 bn qn p2 q2 r2 Tn norm
   width cap primitive j level J e Jn en df gPow dPow C₄ root cPow ratioPow hdr hRn
   t range tnsp hrange g45)
 by_cases hj4:j=4
 ·subst j
  exact all .h16 (by simp[Point39.Window.bound]) (fun h=> by cases h) (fun h=> by cases h)
 by_cases hj5:j=5
 ·subst j
  exact all .h32 (by simp[Point39.Window.bound]) (fun h=> by cases h) (fun h=> by cases h)
 by_cases hj6:j=6
 ·subst j
  exact all .h64 (by simp[Point39.Window.bound]) (fun h=> by cases h) (fun h=> by cases h)
 by_cases mid:j≤8
 ·have range:Point39.Window.h128.bound ((2^j:ℕ):ℤ):=by
   have h:j=7∨j=8:=by omega
   rcases h with rfl|rfl<;>simp[Point39.Window.bound]
  exact all _ range (fun h=> by cases h) (fun h=> by cases h)
 have h9:9≤j:=by omega
 have h512:(512:ℕ)≤2^j:=Nat.pow_le_pow_right (by decide:0<2) h9
 have range:Point39.Window.h512.bound ((2^j:ℕ):ℤ):=by
  unfold Point39.Window.bound
  exact_mod_cast h512
 refine all _ range (fun h=> by cases h) ?_
 intro _
 by_cases hj9:j=9
 ·left;subst j;norm_num
 right
 have h1024:(1024:ℕ)≤2^j:=Nat.pow_le_pow_right (by decide:0<2) (by omega:10≤ j)
 exact_mod_cast h1024
