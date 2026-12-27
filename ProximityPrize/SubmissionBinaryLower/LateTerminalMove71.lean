import ProximityPrize.SubmissionBinaryLower.AlphaWallHeight6436
import ProximityPrize.SubmissionBinaryLower.FirstCharge69
import ProximityPrize.SubmissionBinaryLower.PoleBonus72
import ProximityPrize.SubmissionBinaryLower.DropHasse72
import ProximityPrize.SubmissionBinaryLower.Charge32Extra71
import ProximityPrize.SubmissionBinaryLower.FlatJoint71
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthCloseCost47
import ProximityPrize.SubmissionBinaryLower.ExpenseGoal69
import ProximityPrize.SubmissionBinaryLower.GCapsZ47
import ProximityPrize.SubmissionBinaryLower.CollectNative68


import ProximityPrize.SubmissionBinaryLower.FourthJetTCharge49
import ProximityPrize.SubmissionBinaryLower.PackOfFourthTVal47
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
section
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
section
open AlphaTerminalLog6430
open B6407ScaledShearPullback (denominator)
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
section
private theorem lastCase73 {D:KerD45Data} (miss:¬CrossObjective6430 D):
  ((B6407H16Total.nativeExceptional D:ℤ)+3*(D.n3:ℤ)≤272093∧1789442784<((D.W_F:ℤ)-5242874)+3288*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ)+2770*((D.n0:ℤ)+(D.n1:ℤ))+66*(D.n3:ℤ)+2770*(B6407H16Total.nativeExceptional D:ℤ))∨1000000*((D.W_F:ℤ)-5242874)+2438450*(D.n0:ℤ)+1219161*(D.n1:ℤ)-1153087*(D.n3:ℤ)-81240*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ)<291502000000:=by
 by_cases small:1000000*((D.W_F:ℤ)-5242874)+2438450*(D.n0:ℤ)+1219161*(D.n1:ℤ)-1153087*(D.n3:ℤ)-81240*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ)<291502000000
 ·exact Or.inr small
 left
 by_contra unpaid
 apply miss
 unfold CrossObjective6430
 repeat right
 constructor
 ·intro low
  clear * - low unpaid
  omega
 ·clear * - small
  omega

theorem eighth_or_paid64 {D:KerD45Data} {s:KerD45Syzygy D}
  {p q:K[X]} {R T:E} (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (r:K[X]) (h:¬eighthGuard64 (terminalCoordinates A B r) ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ)):
  CrossObjective6430 D:=by
 unfold CrossObjective6430
 iterate 12 right
 unfold eighthGuard64 at h
 simp only[terminalCoordinates] at h
 by_contra hx
 apply h
 refine ⟨?_,?_,?_⟩
 ·by_contra! bad
  apply hx
  left
  apply (Int.cast_le (R:=ℚ)).mp
  push_cast at bad ⊢
  linarith only[bad]
 ·by_contra! bad
  apply hx
  right;left
  apply (Int.cast_le (R:=ℚ)).mp
  push_cast at bad ⊢
  linarith only[bad]
 constructor
 ·intro small line73 w
  by_contra! bad
  apply hx
  right;right;left
  refine ⟨?_,?_,?_,?_⟩
  ·apply (Int.cast_le (R:=ℚ)).mp;push_cast at small ⊢;exact small
  ·apply (Int.cast_le (R:=ℚ)).mp;push_cast at line73 ⊢;linarith only[line73]
  ·apply (Int.cast_le (R:=ℚ)).mp;push_cast at w ⊢;linarith only[w]
  ·apply (Int.cast_le (R:=ℚ)).mp;push_cast at bad ⊢;linarith only[bad]
 ·intro small w
  by_contra! bad
  apply hx
  right;right;right;left
  refine ⟨?_,?_,?_⟩
  ·apply (Int.cast_le (R:=ℚ)).mp;push_cast at small ⊢;exact small
  ·apply (Int.cast_le (R:=ℚ)).mp;push_cast at w ⊢;linarith only[w]
  ·apply (Int.cast_le (R:=ℚ)).mp;push_cast at bad ⊢;linarith only[bad]
theorem second_objective_or_cap_6430 [ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430.ExpenseProof69] {D:KerD45Data} {s:KerD45Syzygy D}
  {p q:K[X]} {R T:E} (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (r:K[X]) (input:NativeInputs A r)
  (On:rationalOdd (nativeBetaCoefficient D)≠0)
  (gate:1000*((D.W_F:ℤ)-5242874)+1360*((D.n0+D.n1:ℕ):ℤ)<330350001+1053*(D.n3:ℤ))
  (short39:1000*((D.W_F:ℤ)-5242874)+1300*(2*(D.n0:ℤ)+(D.n1:ℤ))≤315865000+1197*(D.n3:ℤ))
  (extra65:StableGuard63 (terminalCoordinates A B r) ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ))
  (eft:1000000*((D.W_F:ℤ)-5242874)+1970753*(D.n0:ℤ)+985132*(D.n1:ℤ)-984249*(D.n3:ℤ)-163073*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ)<272034000000)
  (qat:1000000*((D.W_F:ℤ)-5242874)+2231880*(D.n0:ℤ)+1115773*(D.n1:ℤ)-1113741*(D.n3:ℤ)-115585*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ)<280647000000)
  (tight42:1000*((D.W_F:ℤ)-5242874)+1317*((D.n0:ℤ)+(D.n1:ℤ))≤319150000+1145*(D.n3:ℤ)):
  CrossObjective6430 D∨(A.secondPhi B=0∧((Core48 (terminalCoordinates A B r) ((denominator (D.gj 2)).natDegree:ℚ) ∧ ¬T60.Bypass69 A B r) ∨ (BareCore69 (terminalCoordinates A B r) ((denominator (D.gj 2)).natDegree:ℚ) ∧ T60.Bypass69 A B r))):=by
 by_cases h:A.secondPhi B=0
 ·by_cases e8gate:eighthGuard64 (terminalCoordinates A B r) ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ)
  swap
  ·exact Or.inl (eighth_or_paid64 A B r e8gate)
  by_cases obj:terminalPrices (terminalCoordinates A B r) ((denominator (D.gj 2)).natDegree:ℚ)
  swap
  ·by_cases hp:T60.Bypass69 A B r
   ·exact Or.inr ⟨h,.inr ⟨bare_leading69 input h short39 tight42 obj,hp⟩⟩
   exact Or.inr ⟨h,.inl ⟨core_leading48 input h hp short39 tight42 extra65 e8gate obj,hp⟩⟩
  left
  unfold terminalPrices directObjective leadingObjective evenObjective47 at obj
  simp only[terminalCoordinates] at obj
  unfold CrossObjective6430
  rcases obj with h₁ | h₂ | h₃
  ·left
   apply (Int.cast_le (R:=ℚ)).mp
   push_cast at h₁ ⊢
   linarith only[h₁]
  ·right;left
   apply (Int.cast_le (R:=ℚ)).mp
   push_cast at h₂ ⊢
   linarith only[h₂]
  ·iterate 10 right
   left
   apply (Int.cast_le (R:=ℚ)).mp
   push_cast at h₃ ⊢
   linarith only[h₃]
 ·left
  have a4:1000000*((D.W_F:ℤ)-5242874)+2294668*(D.n0:ℤ)+1147192*(D.n1:ℤ)-1103801*(D.n3:ℤ)-96674*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ)<284728000000:=by
   have ht:=extra65.crossFour68
   simp only[terminalCoordinates] at ht
   apply (Int.cast_lt (R:=ℚ)).mp
   push_cast at ht ⊢
   exact ht
  by_cases paid73:CrossObjective6430 D
  ·exact paid73
  have hComp:=native_companion_bound6430 s input.p0 p q r input.qn input.p2 input.q2 input.r2
   On R T input.Tn input.norm A B h input.width gate short39 a4 eft qat (lastCase73 paid73) input.cap input.primitive
  unfold CrossObjective6430
  exact Or.imp_right (Or.imp_right (Or.imp_right (Or.imp_right
   (Or.imp_right (Or.imp_right (Or.imp_right (Or.imp_right (Or.imp_right Or.inl)))))))) hComp
end
end
end
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace

section UnitGroupOfFourthMoveGlobal47
section
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
section
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1Hasse2
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
set_option maxHeartbeats 3200000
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
theorem native_terminal_window_move47
  (data:A.TerminalData B r) (cut pole T₀:K[X]) (tn:T₀≠0) (cn:cut≠0) (pn:pole≠0) (moved:TSupport51 data cut pole T₀) (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0)
  (p2:p ^ 2=(D.gj 2*D.gj 0).derivative)
  (q2:q ^ 2=(D.gj 2*D.gj 1).derivative) (r2:r ^ 2=(D.gj 1*D.gj 0).derivative)
  (Tn:T≠0) (norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2) =
   (planeMap Ndom) ^ 3*R ^ 4+(planeMap Ndom) ^ 4*T ^ 4)
  (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<520856)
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
  (nonzero45:¬ FifthJet.Trial.Zero45 (J.map jK) (e.map jK) root) :
  let degR:ℚ:=spatialDegree R
  let zDen:ℚ:=(B.den.natDegree:ℤ)
  let degK:ℚ:=spatialDegree (nativeDeterminantValue p q r)
  let degY:ℚ:=((alphaY (C A.eta) B.num B.den).natDegree:ℤ)
  let degU:ℚ:=(spatialDegree A.P:ℚ)+(spatialDegree B.next:ℚ)+degY
  let nLow:ℚ:=((D.n0+D.n1:ℕ):ℤ)
  let nOne:ℚ:=(D.n1:ℤ)
  let nThree:ℚ:=(D.n3:ℤ)
  Point39.ExtraSp73 (cut.natDegree:ℚ) (pole.natDegree:ℚ) (rebate49 D cut pole:ℚ) (T₀.natDegree:ℚ) degR zDen degK degU degY nLow nOne nThree (((D.gj 2).natDegree:ℚ)-((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ)) (poleBoost72 T₀):=by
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
   8*(B.den.natDegree:ℤ)+Y41-2*H:=by
  change 4*H*((hasseD i (J.map jK) (e.map jK)).natDegree:ℤ)≤_
  rw[hasseD_map,natDegree_map_eq_of_injective hjK]
  have h:=Int.ofNat_le.mpr (second_ratio_hasseD_drop72 A B j J e gPow dPow i minY43)
  simp only[Nat.cast_add,Nat.cast_mul] at h
  unfold H Y41
  norm_num only [Nat.cast_ofNat] at h
  linarith only[h]
 obtain ⟨ded72,dn72,yn72,cost72,top72,extra72,top73⟩:=Point39.plusShift73 _
    ((alphaY (C A.eta) B.num B.den).natDegree:ℤ) (B.den.natDegree:ℤ) (2*H)
    (by clear * - hHpos;omega) (by unfold H;clear * - minY43;omega)
    (fun i=>by simpa only[add_sub_assoc, Y41] using capsL i)
 have hdeg39:eL.natDegree≤JL.natDegree:=by
  unfold eL JL
  rw[natDegree_map_eq_of_injective hjK,natDegree_map_eq_of_injective hjK]
  have dg:=(A.second_G_degree B bn width).2
  rw[gPow,dPow,natDegree_pow,natDegree_pow] at dg
  apply Nat.le_of_mul_le_mul_left _ (by positivity:0<2 ^ j)
  clear * - dg
  omega
 obtain ⟨mode,jet,jetNZ,jetCap0,jetLocal,jetDiv72,sel,W,Wn,psiEx73,capW,atW,R2,R2nz,cap20,at2⟩ :=
  FifthJet.Trial.nativeCompletePsi73 JL eL hJnL henL dfL copL root rn hr1 hdr H (B.den.natDegree:ℤ)
   (Y41-ded72) hHpos denL yn72 cost72 hdeg39
 obtain ⟨Wg,Wgn,capG,atG⟩ :=
  (FifthJet.Trial.native_certificate45 JL eL hJnL henL dfL copL root rn hr1 H (B.den.natDegree:ℤ)
   (Y41-ded72) hHpos denL yn72 cost72 hdeg39).resolve_left nonzero45
 have jetCap:H*spatialDegree jet≤FifthJet.Price mode (B.den.natDegree:ℤ)
   ((alphaY (C A.eta) B.num B.den).natDegree:ℤ):=by
  refine jetCap0.trans ?_
  clear * - mode Y41 dn72
  unfold Y41
  cases mode<;>simp only[FifthJet.Price]<;>omega
 have cap2:4*H*spatialDegree R2≤3*(8*(B.den.natDegree:ℤ)+
   ((alphaY (C A.eta) B.num B.den).natDegree:ℤ)):=by
  refine cap20.trans ?_
  clear * - Y41 dn72
  unfold Y41
  omega
 let dp:=ext (planeMap pole)
 let dc:=ext (planeMap cut)
 let ds:=ext (planeMap T₀)
 let lead:=planeMap (D.gj 2)
 let sites:Finset L:=((((((terminalSupport dp ∪ (terminalSupport (ext lead) ∪ ((D.gj 2).map jK).roots.toFinset)) ∪ terminalSupport dc) ∪ terminalSupport ds) ∪ (terminalSupport Wg ∪ terminalSupport R2)) ∪ ((terminalSupport W ∪ terminalSupport zV) ∪ (terminalSupport gV ∪ terminalSupport rV))) ∪ (((terminalSupport kV ∪ terminalSupport dV) ∪ (terminalSupport yV ∪ terminalSupport log)) ∪ ((terminalSupport Rexpr ∪ terminalSupport root) ∪ (alphaThreeSites D ∪ (terminalSupport jet ∪ orderOneSites D)))))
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
 have hsub_Wg:terminalSupport Wg ⊆ sites:=((((((SL48).trans SR48)).trans SL48)).trans SL48)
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
   ((∀(p':ℤ) (d':Point39.Line53),Point39.Level53 p' H → Point39.Eligible53 .g p' d' →
    0≤d'.val (ord x kV-2*ord x dc-ord x dp) (2*ord x dV+ord x yV-ord x dc-ord x dp-ord x ds)
     (ord x yV) (ord x gV-ord x rV+ord x dc-ord x ds) (ord x (ext lead)-odd x-d'.offset*ord x dp) (ord x gV) (terminalDerivativeCharge j J x)
     (orderOneCredit D x) (alphaThreeCredit D x) (squarePolarAllowance D x) (refund49 D cut pole x:ℤ)
     (2*ord x ds) (ord x zV) (H*ord x log) (H*(ord x Rexpr-|ord x root|)) (H*ord x Wg)
     (if 0<ord x gV then ord x yV else 0)) ∧
   ((∀(p':ℤ) (d':Point39.Line53) (C':ℤ),Point39.Level53 p' H → Point39.MixEligible62 sel p' d' C' →
    0≤d'.val (ord x kV-2*ord x dc-ord x dp) (2*ord x dV+ord x yV-ord x dc-ord x dp-ord x ds)
     (ord x yV) (ord x gV-ord x rV+ord x dc-ord x ds) (ord x (ext lead)-odd x-d'.offset*ord x dp) (ord x gV) (terminalDerivativeCharge j J x)
     (orderOneCredit D x) (alphaThreeCredit D x) (squarePolarAllowance D x) (refund49 D cut pole x:ℤ)
     (2*ord x ds) (ord x zV) (H*ord x log) (H*(ord x Rexpr-|ord x root|)) (H*ord x Wg)
     (if 0<ord x gV then ord x yV else 0)+C'*(H*ord x W)) ∧
   ((∀(p':ℤ) (d':Point39.Line53) (C' E':ℤ),Point39.Level53 p' H → Point39.JEligible72 mode sel p' d' C' E' →
    0≤d'.val (ord x kV-2*ord x dc-ord x dp) (2*ord x dV+ord x yV-ord x dc-ord x dp-ord x ds)
     (ord x yV) (ord x gV-ord x rV+ord x dc-ord x ds) (ord x (ext lead)-odd x-d'.offset*ord x dp) (ord x gV) (terminalDerivativeCharge j J x)
     (orderOneCredit D x) (alphaThreeCredit D x) (squarePolarAllowance D x) (refund49 D cut pole x:ℤ)
     (2*ord x ds) (ord x zV) (H*ord x log) (H*(ord x Rexpr-|ord x root|)) (H*ord x Wg)
     (if 0<ord x gV then ord x yV else 0)+C'*(H*ord x W)+E'*(H*ord x jet)) ∧
   (mode=.e → sel=.skip → ∀(p':ℤ) (d':Point39.Line53) (C' E':ℤ),Point39.Level53 p' H → Point39.TrialEligible73 sel p' d' C' E' →
    0≤d'.val (ord x kV-2*ord x dc-ord x dp) (2*ord x dV+ord x yV-ord x dc-ord x dp-ord x ds)
     (ord x yV) (ord x gV-ord x rV+ord x dc-ord x ds) (ord x (ext lead)-odd x-d'.offset*ord x dp) (ord x gV) (terminalDerivativeCharge j J x)
     (orderOneCredit D x) (alphaThreeCredit D x) (squarePolarAllowance D x) (refund49 D cut pole x:ℤ)
     (2*ord x ds) (ord x zV) (H*ord x log) (H*(ord x Rexpr-|ord x root|)) (H*ord x Wg)
     (if 0<ord x gV then ord x yV else 0)+C'*(H*ord x W)+E'*(H*ord x R2))) ∧
   (∀(p':ℤ) (d':Point39.Line53) (C' E':ℤ),Point39.Level53 p' H → Point39.JEligibleB72 mode sel p' d' C' E' →
    0≤d'.val (ord x kV-2*ord x dc-ord x dp) (2*ord x dV+ord x yV-ord x dc-ord x dp-ord x ds)
     (ord x yV) (ord x gV-ord x rV+ord x dc-ord x ds) (ord x (ext lead)-odd x-d'.offset*ord x dp) (ord x gV) (terminalDerivativeCharge j J x)
     (orderOneCredit D x) (alphaThreeCredit D x) (squarePolarAllowance D x) ((refund49 D cut pole x:ℤ)+25*max (2*ord x ds-2) 0)
     (2*ord x ds) (ord x zV) (H*ord x log) (H*(ord x Rexpr-|ord x root|)) (H*ord x Wg)
     (if 0<ord x gV then ord x yV else 0)+C'*(H*ord x W)+E'*(H*ord x jet)))) ∧
   (∀ (t':ℤ) (P':Point39.Weight) (Q':ℤ),0≤ Q' → Point39.Range43 t' H → (t'= -512 → (B.den.natDegree:ℤ)=0) →
    P'.V=0 → 0≤ P'.A∧0≤ P'.B∧P'.C+4*Q'≤ P'.B → Point39.Valid49 t' Point39.gSpec45 P' Q' →
   0≤P'.score (ord x kV-2*ord x dc-ord x dp) (2*ord x dV+ord x yV-ord x dc-ord x dp) (ord x gV-ord x rV+ord x dc)
    (ord x gV) (ord x yV) (terminalDerivativeCharge j J x) (H*ord x log)
    (H*(ord x Rexpr - |ord x root|)) (H*ord x jet) (ord x zV) (alphaThreeCredit D x)
    (squarePolarAllowance D x) (orderOneCredit D x) (if 0< ord x gV then ord x yV else 0) (H*ord x Wg)+Q'*(refund49 D cut pole x:ℤ)) ∧
   (∀ (t':ℤ) (P':Point39.Weight) (Q':ℤ),0≤ Q' → Point39.Range43 t' H → (t'= -512 → (B.den.natDegree:ℤ)=0) →
    P'.V=0 → 0≤ P'.A∧0≤ P'.B∧P'.C+4*Q'≤ P'.B → Point39.Valid51 t' Point39.gSpec45 P' Q' →
   0≤P'.score (ord x kV-2*ord x dc-ord x dp) (2*ord x dV+ord x yV-ord x dc-ord x dp-ord x ds) (ord x gV-ord x rV+ord x dc-ord x ds)
    (ord x gV) (ord x yV) (terminalDerivativeCharge j J x) (H*ord x log)
    (H*(ord x Rexpr - |ord x root|)) (H*ord x jet) (ord x zV) (alphaThreeCredit D x)
    (squarePolarAllowance D x) (orderOneCredit D x) (if 0< ord x gV then ord x yV else 0) (H*ord x Wg)+Q'*((refund49 D cut pole x:ℤ)+4*ord x ds+8*ord x dp)):=by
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
  have gloc:FifthJet.Trial.Table45 ((data.pointNumbers x m).secondNumerator/H)
    ((data.pointNumbers x m).secondDenominator/H) (ord x root) (ord x (root+1)) (ord x Wg):=by
   have he:(data.pointNumbers x m).secondDenominator=H*(eL.rootMultiplicity x:ℤ):=by
    change ord x (ext (planeMap B.den))=_
    rw[dPow,map_pow,map_pow,ord_pow x (lift _ (nzK _ en)),extended_polynomial_order]
   rw[hJmult,he,Int.mul_ediv_cancel_left _ hHpos.ne',Int.mul_ediv_cancel_left _ hHpos.ne']
   exact atG x
  have lowg:min 0 (ord x root)≤ord x (root+1):=by
   rw[min_comm]
   have hv:=(FifthJet.finite x).add rn one_ne_zero hr1
   rw[FifthJet.Trial.one_zero] at hv
   exact hv
  have wloc:FifthJet.Trial.Higher42 sel ((data.pointNumbers x m).secondNumerator/H)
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
  have tloc (hm:mode≠.z) (hk:sel=.skip) :
    FifthJet.Trial.Skip41 ((data.pointNumbers x m).secondNumerator/H)
     (ord x root) (ord x (root+1)) (ord x R2):=by
   rw[hJmult,Int.mul_ediv_cancel_left _ hHpos.ne']
   exact at2 hm hk x
  have hnearAll:0<(data.pointNumbers x m).secondNumerator →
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
     FifthJet.Trial.Higher42 sel ((data.pointNumbers x m).secondNumerator/H) (ord x root) ν (ord x W) ∧
     FifthJet.Trial.Table45 ((data.pointNumbers x m).secondNumerator/H)
       ((data.pointNumbers x m).secondDenominator/H) (ord x root) ν (ord x Wg) ∧
     (mode≠.z → sel=.skip → FifthJet.Trial.Skip41 ((data.pointNumbers x m).secondNumerator/H)
       (ord x root) ν (ord x R2)):=by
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
   ·rw[rootPlus hr1 x hb0] at jloc wloc gloc
    refine ⟨jloc,wloc,gloc,?_⟩
    intro hm hk
    have h:=tloc hm hk
    rw[rootPlus hr1 x hb0] at h
    exact h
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
     FifthJet.Trial.Higher42 sel ((data.pointNumbers x m).secondNumerator/H) (ord x root) ν (ord x W):=by
   intro a b c
   obtain ⟨w,z,wt,jt,yt,xt,uv,ww,jj,_⟩:=hnearAll a b c
   exact ⟨w,z,wt,jt,yt,xt,uv,ww,jj⟩
  have one:=one_le_allowance_6436 (D:=D) x
  have one0:0≤orderOneCredit D x:=by unfold orderOneCredit; split<;>decide
  have hs:=data.S_order_lower A B p0 bn qn p2 q2 r2 Tn norm cap primitive x
  rw[hδ_eq] at one
  rw[hδ_eq,hv_eq] at hs
  have zd:t=.sp → (data.pointNumbers x m).secondDenominator=0 :=
   fun h => (tnsp h).elim
  constructor
  ·constructor
   ·intro p' d' lev eligible
    have valid:=eligible.2.2.2
    have ne:(.g:Point39.Mode53)≠.even:=by decide
    rw[ite_eq_right ne] at valid
    have direct:=data.direct53 p0 bn qn p2 q2 r2 Tn norm width cap primitive x atSite cut pole pr
    have ticket:=data.ticket53 p2 q2 r2 cut pole x atSite pr bn qn direct
    obtain ⟨hH,h16,_,_⟩:=H_properties j level
    have value:= (moved x m kind atSite pr).local53 (m:=.g) (S:=ord x Wg) pr
     one0 one (fun eq => zero_site47 (eq ▸ atSite)) hs (Int.natCast_nonneg _) ticket
     hH h16 hGdiv hzdiv hc_eq hb_eq hΛ_lo hΛ_ev hh_lo hh_unit hh_4 hh_mod1
     (Point39.condense45 gloc lowg) (fun _ => hh_pole) (fun _ => AlphaTerminalLog6430.negative_pole48 data x m pr)
     (by
      intro h1 h2 h3
      obtain ⟨w,z,wt,jt,yt,xt,uv,_,_,fresh,_⟩:=hnearAll h1 h2 h3
      exact ⟨w,z,wt,jt,yt,xt,uv,fresh⟩)
     lev valid
    unfold Point39.Line53.atSite at value
    exact value
   ·constructor
    ·intro p' d' C' lev eligible
     have valid:=eligible.2.2.2
     have direct:=data.direct53 p0 bn qn p2 q2 r2 Tn norm width cap primitive x atSite cut pole pr
     have ticket:=data.ticket53 p2 q2 r2 cut pole x atSite pr bn qn direct
     obtain ⟨hH,h16,_,_⟩:=H_properties j level
     have value:= (moved x m kind atSite pr).localMix62 (sel:=sel) (S:=ord x Wg) pr (AlphaTerminalLog6430.negative_pole48 data x m pr)
      one0 one (fun eq => zero_site47 (eq ▸ atSite)) hs (Int.natCast_nonneg _) ticket
      hH h16 hGdiv hzdiv hc_eq hb_eq hΛ_lo hΛ_ev hh_lo hh_unit hh_4 hh_mod1
      (Point39.condense45 gloc lowg) hh_pole (Point39.infoMix62 wloc.forget strongPole)
      (by
       intro h1 h2 h3
       obtain ⟨w,z,wt,jt,yt,xt,uv,_,aux1,fresh,_⟩:=hnearAll h1 h2 h3
       exact ⟨w,z,wt,jt,yt,xt,uv,fresh,Point39.infoMix62 aux1 strongPole⟩)
      lev valid
     unfold Point39.Line53.atSite at value
     exact value
    ·constructor
     ·constructor
      ·intro p' d' C' E' lev eligible
       have valid:=eligible.2.2.2
       have direct:=data.direct53 p0 bn qn p2 q2 r2 Tn norm width cap primitive x atSite cut pole pr
       have ticket:=data.ticket53 p2 q2 r2 cut pole x atSite pr bn qn direct
       obtain ⟨hH,h16,_,_⟩:=H_properties j level
       have value:= (moved x m kind atSite pr).localJ72 (mode:=mode) (profile73:=Point39.JSpec72 mode) (J:=ord x jet) (sel:=sel) (S:=ord x Wg) pr (AlphaTerminalLog6430.negative_pole48 data x m pr)
        one0 one (fun eq => zero_site47 (eq ▸ atSite)) hs (Int.natCast_nonneg _) ticket
        hH h16 hGdiv hzdiv hc_eq hb_eq hΛ_lo hΛ_ev hh_lo hh_unit hh_4 hh_mod1
        (Point39.condense45 gloc lowg) hh_pole (Point39.infoMix62 wloc.forget strongPole)
        (fun _=>rfl) (by cases mode <;> rfl)
        (Point39.jDrop72 (Point39.jInfo72 jloc poleJ))
        (by
         intro hd h0 h1
         have he:(data.pointNumbers x m).secondDenominator=H*(eL.rootMultiplicity x:ℤ):=by
          change ord x (ext (planeMap B.den))=_
          rw[dPow,map_pow,map_pow,ord_pow x (lift _ (nzK _ en)),extended_polynomial_order]
         have hj:(JL.rootMultiplicity x:ℤ)=0:=by rw[h0] at hJmult;exact (mul_eq_zero.mp hJmult.symm).resolve_left hHpos.ne'
         have hz:(eL.rootMultiplicity x:ℤ)=0:=by rw[h1] at he;exact (mul_eq_zero.mp he.symm).resolve_left hHpos.ne'
         have dv:=jetDiv72 x hd
         rw[hj,hz,sub_zero,add_zero] at dv
         exact dv)
        (Point39.jLog72 hH jloc)
        (by
         intro h1 h2 h3
         obtain ⟨w,z,wt,jt,yt,xt,uv,fine,aux1,fresh,_⟩:=hnearAll h1 h2 h3
         exact ⟨w,z,wt,jt,yt,xt,uv,fresh,Point39.infoMix62 aux1 strongPole,Point39.jInfo72 fine poleJ⟩)
        lev valid
       unfold Point39.Line53.atSite at value
       exact value
      ·intro em73 sk73 p' d' C' E' lev eligible
       have valid:=eligible.2.2.2
       have direct:=data.direct53 p0 bn qn p2 q2 r2 Tn norm width cap primitive x atSite cut pole pr
       have ticket:=data.ticket53 p2 q2 r2 cut pole x atSite pr bn qn direct
       obtain ⟨hH,h16,_,_⟩:=H_properties j level
       have value:= (moved x m kind atSite pr).localJ72 (mode:=.e) (profile73:=Point39.trialSpec73) (J:=ord x R2) (sel:=sel) (S:=ord x Wg) pr (AlphaTerminalLog6430.negative_pole48 data x m pr)
        one0 one (fun eq => zero_site47 (eq ▸ atSite)) hs (Int.natCast_nonneg _) ticket
        hH h16 hGdiv hzdiv hc_eq hb_eq hΛ_lo hΛ_ev hh_lo hh_unit hh_4 hh_mod1
        (Point39.condense45 gloc lowg) hh_pole (Point39.infoMix62 wloc.forget strongPole)
        (fun h=>by cases h) rfl
        (Point39.trialBase73 (tloc (by rw[em73];intro h;cases h) sk73))
        (fun h=>by cases h) (fun h=>by cases h)
        (by
         intro h1 h2 h3
         obtain ⟨w,z,wt,jt,yt,xt,uv,fine,aux1,fresh,sk⟩:=hnearAll h1 h2 h3
         exact ⟨w,z,wt,jt,yt,xt,uv,fresh,Point39.infoMix62 aux1 strongPole,
           Point39.trialInfo73 (sk (by rw[em73];intro h;cases h) sk73)⟩)
        lev valid
       unfold Point39.Line53.atSite at value
       exact value
     ·intro p' d' C' E' lev eligible
      have valid:=eligible.2.2.2
      have direct:=data.direct53 p0 bn qn p2 q2 r2 Tn norm width cap primitive x atSite cut pole pr
      have ticket:=data.ticket53 p2 q2 r2 cut pole x atSite pr bn qn direct
      obtain ⟨hH,h16,_,_⟩:=H_properties j level
      have value:= (moved x m kind atSite pr).localJB72 (mode:=mode) (J:=ord x jet) (sel:=sel) (S:=ord x Wg) pr (AlphaTerminalLog6430.negative_pole48 data x m pr)
       one0 one (fun eq => zero_site47 (eq ▸ atSite)) hs (Int.natCast_nonneg _) ticket
       hH h16 hGdiv hzdiv hc_eq hb_eq hΛ_lo hΛ_ev hh_lo hh_unit hh_4 hh_mod1
       (Point39.condense45 gloc lowg) hh_pole (Point39.infoMix62 wloc.forget strongPole)
       (Point39.jDrop72 (Point39.jInfo72 jloc poleJ))
       (by
        intro hd h0 h1
        have he:(data.pointNumbers x m).secondDenominator=H*(eL.rootMultiplicity x:ℤ):=by
         change ord x (ext (planeMap B.den))=_
         rw[dPow,map_pow,map_pow,ord_pow x (lift _ (nzK _ en)),extended_polynomial_order]
        have hj:(JL.rootMultiplicity x:ℤ)=0:=by rw[h0] at hJmult;exact (mul_eq_zero.mp hJmult.symm).resolve_left hHpos.ne'
        have hz:(eL.rootMultiplicity x:ℤ)=0:=by rw[h1] at he;exact (mul_eq_zero.mp he.symm).resolve_left hHpos.ne'
        have dv:=jetDiv72 x hd
        rw[hj,hz,sub_zero,add_zero] at dv
        exact dv)
       (by
        intro hsel h0 h1 h2
        have he:(data.pointNumbers x m).secondDenominator=H*(eL.rootMultiplicity x:ℤ):=by
         change ord x (ext (planeMap B.den))=_
         rw[dPow,map_pow,map_pow,ord_pow x (lift _ (nzK _ en)),extended_polynomial_order]
        have hj:(JL.rootMultiplicity x:ℤ)=0:=by rw[h0] at hJmult;exact (mul_eq_zero.mp hJmult.symm).resolve_left hHpos.ne'
        have hz:(eL.rootMultiplicity x:ℤ)=0:=by rw[h1] at he;exact (mul_eq_zero.mp he.symm).resolve_left hHpos.ne'
        exact (psiEx73 hsel x).1 hj hz h2)
       (by
        intro hsel md h0 h3
        have hj:(JL.rootMultiplicity x:ℤ)=1:=by
         apply mul_left_cancel₀ hHpos.ne'
         rw[mul_one,←hJmult,h0]
        exact (psiEx73 hsel x).2 md hj h3)
       (Point39.jLog72 hH jloc)
       (by
        intro h1 h2 h3
        obtain ⟨w,z,wt,jt,yt,xt,uv,fine,aux1,fresh,_⟩:=hnearAll h1 h2 h3
        exact ⟨w,z,wt,jt,yt,xt,uv,fresh,Point39.infoMix62 aux1 strongPole,Point39.jInfo72 fine poleJ⟩)
       lev valid
      unfold Point39.Line53.atSite at value
      exact value
  constructor
  ·intro t' P' Q' qp rg sp vz plus val
   have zv:t'= -512 → (data.pointNumbers x m).secondDenominator=0:=by
    intro h
    exact extended_constant_zero_6436 x B.den (by exact_mod_cast sp h)
   refine (moved x m kind atSite pr).old.charge49 pr j level (ord x root) (H*ord x log)
    (ord x Rexpr - |ord x root|) (terminalDerivativeCharge j J x) t' (orderOneCredit D x)
    (ord x jet) (ord x Wg) P' vz Q' qp val plus rg one0 one (fun eq => zero_site47 (eq ▸ atSite)) hs zv hGdiv hzdiv hc_eq hb_eq hΛ_lo hΛ_ev
    hh_lo hh_unit hh_4 hh_mod1 (Point39.condense45 gloc lowg) ?_ (refund49 D cut pole x:ℤ) (Int.natCast_nonneg _) (data.paypoint49 p2 q2 r2 cut pole x atSite pr)
   intro h1 h2 h3
   obtain ⟨w,z,wt,jt,yt,xt,uv,_,_,fresh,_⟩:=hnearAll h1 h2 h3
   exact ⟨w,z,wt,jt,yt,xt,uv,fresh⟩
  intro t' P' Q' qp rg sp vz plus val
  have zv:t'= -512 → (data.pointNumbers x m).secondDenominator=0:=by
   intro h
   exact extended_constant_zero_6436 x B.den (by exact_mod_cast sp h)
  refine (moved x m kind atSite pr).charge pr j level (ord x root) (H*ord x log)
   (ord x Rexpr - |ord x root|) (terminalDerivativeCharge j J x) t' (orderOneCredit D x)
   (ord x jet) (ord x Wg) P' vz Q' qp val plus rg one0 one (fun eq => zero_site47 (eq ▸ atSite)) hs zv hGdiv hzdiv hc_eq hb_eq hΛ_lo hΛ_ev
   hh_lo hh_unit hh_4 hh_mod1 (Point39.condense45 gloc lowg) ?_ (refund49 D cut pole x:ℤ) (Int.natCast_nonneg _) (data.paypoint49 p2 q2 r2 cut pole x atSite pr)
   (data.paypointBoost51 p2 q2 r2 cut pole x atSite pr bn (moved x m kind atSite pr).old)
  intro h1 h2 h3
  obtain ⟨w,z,wt,jt,yt,xt,uv,_,_,fresh,_⟩:=hnearAll h1 h2 h3
  exact ⟨w,z,wt,jt,yt,xt,uv,fresh⟩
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
 rw[heq] at capG
 rw[mul_assoc] at capG
 rw[heq,mul_assoc] at capW
 have capG72:=capG
 have capW72:=capW
 obtain ⟨capG,capW⟩:=Point39.weaken72 (sel:=sel) dn72 capG72 capW72
 have num43:2^j*J.natDegree=524288+B.den.natDegree:=by
  have d:=(A.second_G_degree B bn width).2
  rw[gPow,natDegree_pow] at d
  exact d
 have caps44:=B6444Jet.caps52 A B j J e Jn en gPow dPow num43 sites
 have min43:4*(B.den.natDegree:ℤ)+2*H≤((alphaY (C A.eta) B.num B.den).natDegree:ℤ):=by
  unfold H
  rw[add_comm]
  exact_mod_cast minY43
 have additional:=Point39.beginG53 t (cut.natDegree:ℤ) (pole.natDegree:ℤ) (rebate49 D cut pole:ℤ) (T₀.natDegree:ℤ) H (spatialDegree R) (B.den.natDegree:ℤ)
   (spatialDegree (nativeDeterminantValue p q r)) U ((alphaY (C A.eta) B.num B.den).natDegree:ℤ)
   ((D.n0+D.n1:ℕ):ℤ) (D.n1:ℤ) (D.n3:ℤ) _ _ _ _ _ _ _ _ hdK hc_cap hlog_le0 hsum_R_mul hlow_sum
   capG range min43
   (fun t' P' Q' qp rg sp vz plus val => by
    have sum43:=Finset.sum_le_sum (fun x hx => (hpoint x hx).2.1 t' P' Q' qp rg sp vz plus val)
    simp only[Point39.Weight.score,Finset.sum_const_zero,Finset.sum_sub_distrib,
     Finset.sum_add_distrib,← Finset.mul_sum,
     terminal_sum_degree zV sites hsub_z,terminal_sum_degree gV sites hsub_g,terminal_sum_degree rV sites hsub_r,
     terminal_sum_degree kV sites hsub_k,terminal_sum_degree dV sites hsub_d,terminal_sum_degree yV sites hsub_y,
     terminal_sum_degree jet sites hsub_jet,terminal_sum_degree log sites hsub_log,terminal_sum_degree Wg sites hsub_Wg,terminal_sum_degree dc sites hsub_dc,hdC,terminal_sum_degree dp sites hsub_dp,hdP,
     hone_sum,hth_sum,hdZ] at sum43
    rw[hdG,hdY,hdR,hdD] at sum43
    have rec49:(∑x∈sites,(refund49 D cut pole x:ℤ))≤(rebate49 D cut pole:ℤ):=by
     exact_mod_cast refund49_sum D cut pole sites
    exact sum43.trans (add_le_add_right (mul_le_mul_of_nonneg_left rec49 qp) _))
   (fun t' P' Q' qp rg sp vz plus val => by
    have sum43:=Finset.sum_le_sum (fun x hx => (hpoint x hx).2.2 t' P' Q' qp rg sp vz plus val)
    simp only[Point39.Weight.score,Finset.sum_const_zero,Finset.sum_sub_distrib,
     Finset.sum_add_distrib,← Finset.mul_sum,
     terminal_sum_degree zV sites hsub_z,terminal_sum_degree gV sites hsub_g,terminal_sum_degree rV sites hsub_r,
     terminal_sum_degree kV sites hsub_k,terminal_sum_degree dV sites hsub_d,terminal_sum_degree yV sites hsub_y,
     terminal_sum_degree jet sites hsub_jet,terminal_sum_degree log sites hsub_log,terminal_sum_degree Wg sites hsub_Wg,terminal_sum_degree dc sites hsub_dc,hdC,terminal_sum_degree dp sites hsub_dp,hdP,terminal_sum_degree ds sites hsub_ds,hdS,
     hone_sum,hth_sum,hdZ] at sum43
    rw[hdG,hdY,hdR,hdD] at sum43
    have rec49:(∑x∈sites,(refund49 D cut pole x:ℤ))≤(rebate49 D cut pole:ℤ):=by
     exact_mod_cast refund49_sum D cut pole sites
    have grow:=add_le_add_left (add_le_add_left rec49 (4*(T₀.natDegree:ℤ))) (8*(pole.natDegree:ℤ))
    exact sum43.trans (add_le_add_right (mul_le_mul_of_nonneg_left grow qp) _))
 dsimp only
 obtain ⟨mn,dz,dy,dc'⟩:=sourceParts53 A B bn width j J e gPow dPow sites
 have caps:=B6444Jet.joint53 A B j J e Jn en gPow dPow num43 sites
 have extraFlat71:=B6444Jet.charge32x71
   (fun f h y=>B6444Jet.Flat71.flatJoint71 (algebraMap BF64 _) f h y)
   A B j J e Jn en df gPow dPow num43 sites
 have rec49:(∑x∈sites,(refund49 D cut pole x:ℤ))≤(rebate49 D cut pole:ℤ):=by
  exact_mod_cast refund49_sum D cut pole sites
 have bsum:(∑x∈sites,(refund49 D cut pole x:ℤ))+25*(∑x∈sites,max (2*ord x ds-2) 0)≤
    (rebate49 D cut pole:ℤ)+(poleBoost72 T₀:ℤ):=by
  exact add_le_add rec49 (by rw[Finset.mul_sum];exact poleBoost_sum72 T₀ tn sites)
 have claim:=Point39.aggregateMix62 bsum (T73:=H*spatialDegree R2) (mode:=mode) (J:=H*spatialDegree jet) (sel:=sel) (W:=H*spatialDegree W) (db:=(cut.natDegree:ℤ)) (dt:=(pole.natDegree:ℤ))
  (δ:=(T₀.natDegree:ℤ)) (R:=spatialDegree R) (U:=U) (b:=(D.n1:ℤ)) (v:=(D.n3:ℤ))
  (a:=(((D.gj 2).natDegree:ℤ)-((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ))) (S:=H*spatialDegree Wg) caps extraFlat71 (by positivity) mn hc_cap hsum_R_mul dz dy dc'
  (dvd_mul_right _ _) hdK hlow_sum rec49 hlog_le0 (by
  simp only[Point39.Fee53]
  have cast:=(Int.cast_le (R:=ℚ)).mpr capG
  unfold Y41 at cast
  push_cast at cast ⊢
  exact cast) (by
   intro p' d' lev eligible
   have total:=Finset.sum_nonneg (s:=sites) (fun x hx=>(hpoint x hx).1.1 p' d' lev eligible)
   simp only[Point39.Line53.val,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    terminal_sum_degree zV sites hsub_z,terminal_sum_degree gV sites hsub_g,terminal_sum_degree rV sites hsub_r,
    terminal_sum_degree kV sites hsub_k,terminal_sum_degree dV sites hsub_d,terminal_sum_degree yV sites hsub_y,
    terminal_sum_degree log sites hsub_log,terminal_sum_degree Wg sites hsub_Wg,terminal_sum_degree dc sites hsub_dc,
    hdC,terminal_sum_degree dp sites hsub_dp,hdP,terminal_sum_degree ds sites hsub_ds,hdS,hone_sum,hth_sum,hdZ,
    osum,asum] at total
   rw[hdG,hdY,hdR,hdD] at total
   exact total) (by
   have cast:=(Int.cast_le (R:=ℚ)).mpr capW
   unfold Y41 at cast
   cases sel <;> simp only[FifthJet.Trial.price42,Point39.MixFee62] at cast ⊢ <;>
    push_cast at cast ⊢ <;> exact cast) (by
   have cases72:=B6444Jet.Probe72.native72 A B j J e Jn en gPow dPow num43 sites ded72 top72
   have bill72:=Point39.rebate72 (sel:=sel) (z:=(B.den.natDegree:ℤ))
     (y:=((alphaY (C A.eta) B.num B.den).natDegree:ℤ)) (d:=ded72) capG72 capW72 ((mul_le_mul_of_nonneg_left (min_le_left H 2048) (by decide : (0:ℤ)≤2)).trans extra72) cases72
   push_cast at bill72 ⊢
   exact bill72) (by
   have cast:=(Int.cast_le (R:=ℚ)).mpr jetCap0
   have dn:=(Int.cast_le (R:=ℚ)).mpr dn72
   unfold Y41 at cast
   cases mode <;>simp only[Point39.JFee72,FifthJet.Price] at cast ⊢ <;>push_cast at cast dn ⊢ <;>linarith only[cast,dn]) (by
   have low73:4*(B.den.natDegree:ℤ)+ded72≤((alphaY (C A.eta) B.num B.den).natDegree:ℤ):=by
    clear * - yn72
    omega
   have val73:=B6444Jet.Probe72.nativeShift73 A B j J e Jn en gPow dPow num43 sites ded72 extra72 low73 cost72 top73
   have h73:=Point39.jetShape73 (mode:=mode) extra72 low73 capG72 jetCap0 (sel:=sel) capW72 val73
   push_cast at h73 ⊢
   exact h73) (by
   have htrial:=cap20
   unfold Y41 at htrial
   rw [← mul_assoc]
   clear * - htrial dn72
   omega) (by
   intro em73 sk73 p' d' C' E' lev eligible
   have total:=Finset.sum_nonneg (s:=sites) (fun x hx=>(hpoint x hx).1.2.2.1.2 em73 sk73 p' d' C' E' lev eligible)
   simp only[Point39.Line53.val,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    terminal_sum_degree zV sites hsub_z,terminal_sum_degree gV sites hsub_g,terminal_sum_degree rV sites hsub_r,
    terminal_sum_degree kV sites hsub_k,terminal_sum_degree dV sites hsub_d,terminal_sum_degree yV sites hsub_y,
    terminal_sum_degree log sites hsub_log,terminal_sum_degree Wg sites hsub_Wg,terminal_sum_degree W sites hsub_W,terminal_sum_degree R2 sites hsub_2,terminal_sum_degree dc sites hsub_dc,
    hdC,terminal_sum_degree dp sites hsub_dp,hdP,terminal_sum_degree ds sites hsub_ds,hdS,hone_sum,hth_sum,hdZ,
    osum,asum] at total
   rw[hdG,hdY,hdR,hdD] at total
   exact total) (by
   intro p' d' C' E' lev eligible
   have total:=Finset.sum_nonneg (s:=sites) (fun x hx=>(hpoint x hx).1.2.2.1.1 p' d' C' E' lev eligible)
   simp only[Point39.Line53.val,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    terminal_sum_degree zV sites hsub_z,terminal_sum_degree gV sites hsub_g,terminal_sum_degree rV sites hsub_r,
    terminal_sum_degree kV sites hsub_k,terminal_sum_degree dV sites hsub_d,terminal_sum_degree yV sites hsub_y,
    terminal_sum_degree log sites hsub_log,terminal_sum_degree Wg sites hsub_Wg,terminal_sum_degree W sites hsub_W,terminal_sum_degree jet sites hsub_jet,terminal_sum_degree dc sites hsub_dc,
    hdC,terminal_sum_degree dp sites hsub_dp,hdP,terminal_sum_degree ds sites hsub_ds,hdS,hone_sum,hth_sum,hdZ,
    osum,asum] at total
   rw[hdG,hdY,hdR,hdD] at total
   exact total) (by
   intro p' d' C' E' lev eligible
   have total:=Finset.sum_nonneg (s:=sites) (fun x hx=>(hpoint x hx).1.2.2.2 p' d' C' E' lev eligible)
   simp only[Point39.Line53.val,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    terminal_sum_degree zV sites hsub_z,terminal_sum_degree gV sites hsub_g,terminal_sum_degree rV sites hsub_r,
    terminal_sum_degree kV sites hsub_k,terminal_sum_degree dV sites hsub_d,terminal_sum_degree yV sites hsub_y,
    terminal_sum_degree log sites hsub_log,terminal_sum_degree Wg sites hsub_Wg,terminal_sum_degree W sites hsub_W,terminal_sum_degree jet sites hsub_jet,terminal_sum_degree dc sites hsub_dc,
    hdC,terminal_sum_degree dp sites hsub_dp,hdP,terminal_sum_degree ds sites hsub_ds,hdS,hone_sum,hth_sum,hdZ,
    osum,asum] at total
   rw[hdG,hdY,hdR,hdD] at total
   exact total) (by
   intro p' d' C' lev eligible
   have total:=Finset.sum_nonneg (s:=sites) (fun x hx=>(hpoint x hx).1.2.1 p' d' C' lev eligible)
   simp only[Point39.Line53.val,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    terminal_sum_degree zV sites hsub_z,terminal_sum_degree gV sites hsub_g,terminal_sum_degree rV sites hsub_r,
    terminal_sum_degree kV sites hsub_k,terminal_sum_degree dV sites hsub_d,terminal_sum_degree yV sites hsub_y,
    terminal_sum_degree log sites hsub_log,terminal_sum_degree Wg sites hsub_Wg,terminal_sum_degree W sites hsub_W,terminal_sum_degree dc sites hsub_dc,
    hdC,terminal_sum_degree dp sites hsub_dp,hdP,terminal_sum_degree ds sites hsub_ds,hdS,hone_sum,hth_sum,hdZ,
    osum,asum] at total
   rw[hdG,hdY,hdR,hdD] at total
   exact total)
 rcases additional with ⟨h16,early⟩|⟨lo,guard⟩
 ·left
  rw[show min H 2048=16 by omega] at claim
  unfold U at early claim
  push_cast at early claim ⊢
  exact ⟨early,claim⟩
 have levels:=(Point39.choose53 j H rfl lo).1
 right
 unfold U at claim guard
 push_cast at claim guard ⊢
 refine ⟨.g,min H 2048,by decide,levels,(fun h=>by cases h),(fun _=>⟨guard,claim⟩),?_,fun h => (h rfl).elim⟩
 obtain ⟨_,j',c',x',S',_,band,fee,total,_⟩:=claim
 exact ⟨j',c',x',S',band,fee,total⟩
end GlobalBridge
end
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end
end UnitGroupOfFourthMoveGlobal47
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
def MoveRows47 (route73:Prop) (db dt back δ boost:ℚ) (_count:ℕ) (a degR zDen degK degU degY nLow nOne nThree:ℚ):Prop :=
  (Point39.ExtraSp73 db dt back δ degR zDen degK degU degY nLow nOne nThree a boost ∨ route73) ∨
  Point39.Witness53 .f 16 db dt back δ degR zDen degK degU degY nLow nOne nThree a ∨
  DirectCaps70 degR zDen degK degU degY nLow nOne nThree a ∨
  Point39.Witness53 .p 16 db dt back δ degR zDen degK degU degY nLow nOne nThree a
def MoveRowsX47 (route73:Prop) (db dt back δ boost:ℚ) (count:ℕ) (a:ℚ) (x:ℕ → ℚ):Prop :=
 MoveRows47 route73 db dt back δ boost count a (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19)
  (x 4+x 5) (x 5) (x 6)
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1Hasse2
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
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
theorem native_terminal_rows_move47
  (data:A.TerminalData B r) (cut pole T₀:K[X]) (tn:T₀≠0) (cn:cut≠0) (pn:pole≠0) (moved:TSupport51 data cut pole T₀) (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0)
  (p2:p ^ 2=(D.gj 2*D.gj 0).derivative)
  (q2:q ^ 2=(D.gj 2*D.gj 1).derivative) (r2:r ^ 2=(D.gj 1*D.gj 0).derivative)
  (Tn:T≠0) (norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2) =
   (planeMap Ndom) ^ 3*R ^ 4+(planeMap Ndom) ^ 4*T ^ 4)
  (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<520856)
  (cap:∀ i,D.k i≤3)
  (primitive:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
  (j:ℕ) (level:4≤j) (J e:K[X]) (Jn:J≠0) (en:e≠0) (df:(J*e).derivative≠0)
  (gPow:A.secondG B=J ^ (2 ^ j)) (dPow:B.den=e ^ (2 ^ j))
  (C₄ root:EL) (cPow:C₄ ^ 4=ext (A.terminalV B)*ext data.S*ext (A.terminalY B))
  (ratioPow:wall1NormalizedV A B j e C₄=root ^ (2 ^ (j-4)))
  (hdr:rationalDerivative root≠0)
  (hRn:hasseR (J.map jK) (e.map jK) (ratModel root).num (ratModel root).denom≠0) :
  let degR:ℚ:=spatialDegree R
  let zDen:ℚ:=(B.den.natDegree:ℤ)
  let degK:ℚ:=spatialDegree (nativeDeterminantValue p q r)
  let degY:ℚ:=((alphaY (C A.eta) B.num B.den).natDegree:ℤ)
  let degU:ℚ:=(spatialDegree A.P:ℚ)+(spatialDegree B.next:ℚ)+degY
  let nLow:ℚ:=((D.n0+D.n1:ℕ):ℤ)
  let nOne:ℚ:=(D.n1:ℤ)
  let nThree:ℚ:=(D.n3:ℤ)
  MoveRows47 (T60.FastF73 A B r) (cut.natDegree:ℚ) (pole.natDegree:ℚ) (rebate49 D cut pole:ℚ) (T₀.natDegree:ℚ) (poleBoost72 T₀) (B6407LowTangent.nativeDegreeOne D) (((D.gj 2).natDegree:ℚ)-((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ)) degR zDen degK degU degY nLow nOne nThree:=by
 have all (t:Point39.Window) (range:t.bound ((2^j:ℕ):ℤ))
   (tnsp:t≠.sp)
   (hrange:t=.h512 → ((2^j:ℕ):ℤ)=512∨1024≤((2^j:ℕ):ℤ)) :
   let degR:ℚ:=spatialDegree R
   let zDen:ℚ:=(B.den.natDegree:ℤ)
   let degK:ℚ:=spatialDegree (nativeDeterminantValue p q r)
   let degY:ℚ:=((alphaY (C A.eta) B.num B.den).natDegree:ℤ)
   let degU:ℚ:=(spatialDegree A.P:ℚ)+(spatialDegree B.next:ℚ)+degY
   let nLow:ℚ:=((D.n0+D.n1:ℕ):ℤ)
   let nOne:ℚ:=(D.n1:ℤ)
   let nThree:ℚ:=(D.n3:ℤ)
   MoveRows47 (T60.FastF73 A B r) (cut.natDegree:ℚ) (pole.natDegree:ℚ) (rebate49 D cut pole:ℚ) (T₀.natDegree:ℚ) (poleBoost72 T₀) (B6407LowTangent.nativeDegreeOne D) (((D.gj 2).natDegree:ℚ)-((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ)) degR zDen degK degU degY nLow nOne nThree:=by
  unfold MoveRows47
  by_cases g45:FifthJet.Trial.Zero45 (J.map jK) (e.map jK) root
  ·by_cases s45:FifthJet.Trial.ZeroE45 (J.map jK) (e.map jK) root
   ·rcases native_terminal_wall1_window_global_E45
     data cut pole T₀ tn cn pn moved p0 bn qn p2 q2 r2 Tn norm width cap primitive j level J e Jn en df gPow dPow
     C₄ root cPow ratioPow hdr hRn t range tnsp hrange s45 with hp48|hg48
    ·exact Or.inr (Or.inr hp48)
    ·exact Or.inl (Or.inl hg48)
   by_cases p73:((2^j:ℕ):ℤ)=128
   ·left;right
    intro cut73 pole73 T73 tn73 cn73 pn73 moved73
    have offer:=(native_terminal_wall1_window_global_P45 data cut73 pole73 T73 tn73 cn73 pn73 (moved73 data) p0 bn qn p2 q2 r2 Tn norm
     width cap primitive j level J e Jn en df gPow dPow C₄ root cPow ratioPow hdr hRn t range tnsp hrange g45 s45).1 p73
    try dsimp only at offer
    push_cast at offer
    rw[AlphaTerminalLog6430.denominator_coordinate (A:=A) (B:=B) (r:=r),AlphaTerminalLog6430.source_coordinate (A:=A) (B:=B) (r:=r),AlphaTerminalLog6430.u_coordinate (A:=A) (B:=B) (r:=r)] at offer
    exact offer
   rcases (native_terminal_wall1_window_global_P45 data cut pole T₀ tn cn pn moved p0 bn qn p2 q2 r2 Tn norm
    width cap primitive j level J e Jn en df gPow dPow C₄ root cPow ratioPow hdr hRn
    t range tnsp hrange g45 s45).2 p73 with hp48|hg48
   ·exact Or.inr (Or.inl hp48)
   ·exact Or.inl (Or.inl hg48)
  exact Or.inl (Or.inl (native_terminal_window_move47 data cut pole T₀ tn cn pn moved p0 bn qn p2 q2 r2 Tn norm
   width cap primitive j level J e Jn en df gPow dPow C₄ root cPow ratioPow hdr hRn
   t range tnsp hrange g45))
 by_cases hj4:j=4
 ·subst j
  exact all .h16 (by simp[Point39.Window.bound]) (fun h => by cases h) (fun h => by cases h)
 by_cases hj5:j=5
 ·subst j
  exact all .h32 (by simp[Point39.Window.bound]) (fun h => by cases h) (fun h => by cases h)
 by_cases hj6:j=6
 ·subst j
  exact all .h64 (by simp[Point39.Window.bound]) (fun h => by cases h) (fun h => by cases h)
 by_cases mid:j≤8
 ·have range:Point39.Window.h128.bound ((2^j:ℕ):ℤ):=by
   have h:j=7∨j=8:=by omega
   rcases h with rfl|rfl<;>simp[Point39.Window.bound]
  exact all _ range (fun h => by cases h) (fun h => by cases h)
 have h9:9≤j:=by omega
 have h512:(512:ℕ)≤2^j:=Nat.pow_le_pow_right (by decide:0<2) h9
 have range:Point39.Window.h512.bound ((2^j:ℕ):ℤ):=by
  unfold Point39.Window.bound
  exact_mod_cast h512
 refine all _ range (fun h => by cases h) ?_
 intro _
 by_cases hj9:j=9
 ·left; subst j; norm_num
 right
 have h1024:(1024:ℕ)≤2^j:=Nat.pow_le_pow_right (by decide:0<2) (by omega:10≤ j)
 exact_mod_cast h1024
end GlobalBridge
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1Cuts
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1Hasse2 B6430Wall1R
open ProximityPrize.SubmissionBinaryLower.BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
set_option maxHeartbeats 1950000
set_option maxRecDepth 4000
section GlobalBridgeCuts
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend jK
variable {D:KerD45Data} {s:KerD45Syzygy D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
theorem native_terminal_complete_move47
  (data:A.TerminalData B r) (cut pole T₀:K[X]) (tn:T₀≠0) (cn:cut≠0) (pn:pole≠0) (moved:TSupport51 data cut pole T₀) (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0)
  (p2:p ^ 2=(D.gj 2*D.gj 0).derivative)
  (q2:q ^ 2=(D.gj 2*D.gj 1).derivative) (r2:r ^ 2=(D.gj 1*D.gj 0).derivative)
  (Tn:T≠0) (norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2) =
   (planeMap Ndom) ^ 3*R ^ 4+(planeMap Ndom) ^ 4*T ^ 4)
  (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<520856)
  (cap:∀ i,D.k i≤3)
  (primitive:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
  (j:ℕ) (level:4≤j) (J e:K[X]) (Jn:J≠0) (en:e≠0) (df:(J*e).derivative≠0)
  (gPow:A.secondG B=J ^ (2 ^ j)) (dPow:B.den=e ^ (2 ^ j))
  (C₄ root:EL) (cPow:C₄ ^ 4=ext (A.terminalV B)*ext data.S*ext (A.terminalY B))
  (ratioPow:wall1NormalizedV A B j e C₄=root ^ (2 ^ (j-4))) :
  let degR:ℚ:=spatialDegree R
  let zDen:ℚ:=(B.den.natDegree:ℤ)
  let degK:ℚ:=spatialDegree (nativeDeterminantValue p q r)
  let degY:ℚ:=((alphaY (C A.eta) B.num B.den).natDegree:ℤ)
  let degU:ℚ:=(spatialDegree A.P:ℚ)+(spatialDegree B.next:ℚ)+degY
  let nLow:ℚ:=((D.n0+D.n1:ℕ):ℤ)
  let nThree:ℚ:=(D.n3:ℤ)
  (Wall1RowI6434 degR zDen degK degU degY nLow nThree ∧
   MoveRows47 (T60.FastF73 A B r) (cut.natDegree:ℚ) (pole.natDegree:ℚ) (rebate49 D cut pole:ℚ) (T₀.natDegree:ℚ) (poleBoost72 T₀) (B6407LowTangent.nativeDegreeOne D) (((D.gj 2).natDegree:ℚ)-((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ)) degR zDen degK degU degY nLow ((D.n1:ℤ):ℚ) nThree) ∨
  (rationalDerivative root≠0 ∧ hasseR (J.map jK) (e.map jK)
   (ratModel root).num (ratModel root).denom=0) ∨
  (Wall1RowIII6438 degR zDen degK degU degY nLow nThree ((D.n1:ℤ):ℚ) ∧
   Wall1RowLossEven72_6430 degR zDen degK degU degY nLow nThree ∧
   Wall1RowMass6435 degR zDen degK degU degY nLow nThree∧rationalDerivative root=0):=by
 by_cases hdr:rationalDerivative root=0
 ·exact Or.inr (Or.inr ⟨
   native_terminal_wall1_III_global_6438 data p0 bn qn p2 q2 r2 Tn norm
    width cap primitive j level J e Jn en df gPow dPow C₄ root cPow ratioPow hdr,
   native_terminal_wall1_lossEven72_global_6430 data p0 bn qn p2 q2 r2 Tn norm
    width cap primitive j level J e Jn en df gPow dPow C₄ root cPow ratioPow hdr,
   native_terminal_wall1_mass_global_6435 data p0 bn qn p2 q2 r2 Tn norm
    width cap primitive j level J e Jn en df gPow dPow C₄ root cPow ratioPow,hdr⟩)
 ·by_cases hR:hasseR (J.map jK) (e.map jK) (ratModel root).num (ratModel root).denom=0
  ·exact Or.inr (Or.inl ⟨hdr,hR⟩)
  ·exact Or.inl ⟨native_terminal_wall1_I_global_6434 data p0 bn qn p2 q2 r2 Tn norm
    width cap primitive j level J e Jn en df gPow dPow C₄ root cPow ratioPow hdr hR,
    native_terminal_rows_move47 data cut pole T₀ tn cn pn moved p0 bn qn p2 q2 r2 Tn norm
     width cap primitive j level J e Jn en df gPow dPow C₄ root cPow ratioPow hdr hR⟩
end GlobalBridgeCuts
end ProximityPrize.SubmissionBinaryLower.B6430Wall1Cuts
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1R B6430Wall1Cuts BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 1400000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:KerD45Data} {s:KerD45Syzygy D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
open B6430Wall1Hasse2
private theorem move_complement47 (data:A.TerminalData B r) (cut pole T₀:K[X]) (tn:T₀≠0) (cn:cut≠0) (pn:pole≠0) (moved:TSupport51 data cut pole T₀) (input:NativeInputs A r)
  (j:ℕ) (j4:4≤j) (J e:K[X]) (Jn:J≠0) (en:e≠0) (df:(J*e).derivative≠0)
  (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j))
  (f:EL) (hf:rho data=f^(2^(j-2))) :
  let x:=terminalCoordinates A B r
  (wall1RowI x∧wall1Correction x∧lossE x∧MoveRowsX47 (T60.FastF73 A B r) (cut.natDegree:ℚ) (pole.natDegree:ℚ) (rebate49 D cut pole:ℚ) (T₀.natDegree:ℚ) (poleBoost72 T₀) (B6407LowTangent.nativeDegreeOne D) (((D.gj 2).natDegree:ℚ)-((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ)) x)∨T60.Bypass69 A B r∨(wall1RowIII x∧lossEven72 x∧wall1Correction x∧(EvenSmall51 x ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ)∨EvenProof53 x ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ) (cut.natDegree:ℚ) (pole.natDegree:ℚ) (rebate49 D cut pole) (T₀.natDegree:ℚ))):=by
 have native:=input
 obtain ⟨C₄,cp,rp⟩:=rho_power_normalized data j j4 e dPow f hf
 obtain ⟨p0,bn,qn,p2,q2,r2,Tn,norm,width,cap,primitive⟩:=input
 have hw:=native_terminal_complete_move47 data cut pole T₀ tn cn pn moved p0 bn qn p2 q2 r2 Tn norm width
  cap primitive j j4 J e Jn en df gPow dPow C₄ f cp rp
 let x:=terminalCoordinates A B r
 dsimp only at hw
 push_cast at hw
 rw[denominator_coordinate (A:=A) (B:=B) (r:=r),
  source_coordinate (A:=A) (B:=B) (r:=r),
  u_coordinate (A:=A) (B:=B) (r:=r)] at hw
 change (Wall1RowI_x34 x∧MoveRowsX47 (T60.FastF73 A B r) (cut.natDegree:ℚ) (pole.natDegree:ℚ) (rebate49 D cut pole:ℚ) (T₀.natDegree:ℚ) (poleBoost72 T₀) (B6407LowTangent.nativeDegreeOne D) (((D.gj 2).natDegree:ℚ)-((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ)) x)∨(rationalDerivative f≠0 ∧ hasseR (J.map (algebraMap K L)) (e.map (algebraMap K L)) (ratModel f).num (ratModel f).denom=0)∨(Wall1RowIII_x38 x∧Wall1RowLossEven72_x x∧Wall1RowMass_x35 x∧rationalDerivative f=0) at hw
 have qeq:qDegree x-524288=(x 18-x 19)/2:=by unfold qDegree; ring
 change (wall1RowI x∧wall1Correction x∧lossE x∧MoveRowsX47 (T60.FastF73 A B r) (cut.natDegree:ℚ) (pole.natDegree:ℚ) (rebate49 D cut pole:ℚ) (T₀.natDegree:ℚ) (poleBoost72 T₀) (B6407LowTangent.nativeDegreeOne D) (((D.gj 2).natDegree:ℚ)-((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ)) x)∨T60.Bypass69 A B r∨(wall1RowIII x∧lossEven72 x∧wall1Correction x∧(EvenSmall51 x ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ)∨EvenProof53 x ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ) (cut.natDegree:ℚ) (pole.natDegree:ℚ) (rebate49 D cut pole) (T₀.natDegree:ℚ)))
 rcases hw with ⟨hI,ar⟩ | hII | ⟨hIII,h72,mass,hdr⟩
 ·left
  unfold Wall1RowI_x34 Wall1RowI6434 at hI
  obtain ⟨hI,cor⟩:=hI
  refine ⟨?_, ?_, ?_,ar⟩
  ·unfold Wall1PoleRow6435 at hI
   unfold wall1RowI uDegree yDegree
   rw[qeq]
   linarith only[hI]
  ·unfold wall1Correction qDegree uDegree yDegree
   linarith only[cor]
  ·exact native_terminal_lossE_global_6430 data p0 bn qn p2 q2 r2 Tn norm width cap primitive
    j j4 J e Jn en df gPow dPow C₄ f cp rp
 ·right
  left
  exact T60.edge_bypass70 data native j j4 J e Jn en df gPow dPow f hf hII.1 hII.2
 ·right
  right
  unfold Wall1RowIII_x38 Wall1RowIII6438 at hIII
  unfold Wall1RowLossEven72_x Wall1RowLossEven72_6430 at h72
  unfold wall1RowIII lossEven72 uDegree yDegree
  rw[qeq]
  have n1:0≤x 5:=by change 0≤(D.n1:ℚ);positivity
  have n3:0≤x 6:=by change 0≤(D.n3:ℚ);positivity
  exact ⟨by linarith only[hIII,n1,n3],by linarith only[h72],mass,
   third53 data ⟨p0,bn,qn,p2,q2,r2,Tn,norm,width,cap,primitive⟩ cut pole T₀ cn pn tn moved
    j j4 J e Jn en df gPow dPow f hf hdr⟩
/-  The native terminal case yields one of the 64.47 leading objectives or the nonflat Hasse case at the exact maximal level. -/
theorem terminal_move_reduction47 [ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430.ExpenseProof69] (cut pole T₀:K[X]) (tn:T₀≠0) (cn:cut≠0) (pn:pole≠0) (moved:∀data:A.TerminalData B r,TSupport51 data cut pole T₀) (input:NativeInputs A r) (zero:A.secondPhi B=0) (nb:¬T60.Bypass69 A B r)
  (short39:1000*((D.W_F:ℤ)-5242874)+1300*(2*(D.n0:ℤ)+(D.n1:ℤ))≤315865000+1197*(D.n3:ℤ))
  (tight42:1000*((D.W_F:ℤ)-5242874)+1317*((D.n0:ℤ)+(D.n1:ℤ))≤319150000+1145*(D.n3:ℤ))
  (extra65:StableGuard63 (terminalCoordinates A B r) ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ))
  (e8gate:eighthGuard64 (terminalCoordinates A B r) ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ)) :
  terminalPrices (terminalCoordinates A B r)
   ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ) ∨
   (let x:=terminalCoordinates A B r
    wall1Correction x∧(StrongSp73 x ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ) (cut.natDegree:ℚ) (pole.natDegree:ℚ) (rebate49 D cut pole) (T₀.natDegree:ℚ) (poleBoost72 T₀) ∨ T60.FastRoute73 A B r)):=by
 obtain ⟨data⟩:=A.native_terminal_data B input.p0 input.bn r input.p2 input.q2 input.r2
  input.Tn zero input.norm input.width
 have rows:=native_degree_rows data input
 have hz:=reduced_leading_coordinate (A:=A) (B:=B) (r:=r)
 have hshort:let x:=terminalCoordinates A B r
        1000*x 1+1300*(2*x 4+x 5)≤315865000+1197*x 6:=by
  have c:=Int.cast_le (R:=ℚ).mpr short39
  simp only[terminalCoordinates]
  push_cast at c ⊢
  exact c
 have htight:let x:=terminalCoordinates A B r
        1000*x 1+1317*(x 4+x 5)≤319150000+1145*x 6:=by
  have c:=Int.cast_le (R:=ℚ).mpr tight42
  simp only[terminalCoordinates]
  push_cast at c ⊢
  exact c
 have finish:=ExpenseProof69.settle rows hz hshort htight extra65 e8gate
 have even:=even_cut47 rows hz hshort htight extra65 e8gate (by simp only[terminalCoordinates];positivity)
 obtain ⟨j,J,e,_,Jn,en,_,gPow,dPow,df⟩:=A.second_exact_level B input.bn input.width
 rcases T60.alternatives data input j J e Jn en gPow dPow df with bill | ⟨j4,f,hf⟩
 ·exact Or.inl (finish (bill.resolve_right nb))
 ·rcases move_complement47 data cut pole T₀ tn cn pn (moved data) input j j4 J e Jn en df gPow dPow f hf with h | h | h
  ·obtain ⟨ri,cor,le,ar⟩:=h
   unfold MoveRowsX47 MoveRows47 at ar
   rcases ar with (g|fast)|p|e|f
   ·have ag:=g
    rw[show ((D.gj 2).natDegree:ℚ)=(terminalCoordinates A B r) 8 by simp[terminalCoordinates]] at ag
    exact Or.inr ⟨cor,.inl (.inl (.inl ⟨ri,le,ag⟩))⟩
   ·exact Or.inr ⟨cor,.inr ⟨ri,le,fast⟩⟩
   ·rw[show ((D.gj 2).natDegree:ℚ)=(terminalCoordinates A B r) 8 by simp[terminalCoordinates]] at p
    exact Or.inr ⟨cor,.inl (.inr ⟨ri,le,.inl p⟩)⟩
   ·rw[show ((D.gj 2).natDegree:ℚ)=(terminalCoordinates A B r) 8 by simp[terminalCoordinates]] at e
    exact Or.inl (ec_enough47 rows hz hshort htight extra65 ri cor le e)
   ·rw[show ((D.gj 2).natDegree:ℚ)=(terminalCoordinates A B r) 8 by simp[terminalCoordinates]] at f
    exact Or.inr ⟨cor,.inl (.inr ⟨ri,le,.inr f⟩)⟩
  ·exact (nb h).elim
  ·rcases h with ⟨ri,le,cor,h|h⟩
   ·exact Or.inl (even ⟨ri,le,cor,h⟩)
   exact Or.inr ⟨cor,.inl (.inl (.inr ⟨ri,le,h⟩))⟩
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
