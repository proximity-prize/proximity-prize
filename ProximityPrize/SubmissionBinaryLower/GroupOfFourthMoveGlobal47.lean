import ProximityPrize.SubmissionBinaryLower.FourthJetTCharge49
import ProximityPrize.SubmissionBinaryLower.PackOfFourthTVal47
set_option Elab.async false
section
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
abbrev GrowsMove47 := GrowsMove49
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1Hasse2
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
set_option maxHeartbeats 11000000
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
private lemma nzK (f : K[X]) (h : f ≠ 0) : planeMap f ≠ 0 :=
 (_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr h
variable {D : KerD45Data} {s : KerD45Syzygy D} {p q r : K[X]} {R T : E}
variable {A : NativeAlphaData s p q R T}
variable {B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
attribute [local irreducible] refund49 rebate49 Ndom
theorem native_terminal_window_move47
  (data : A.TerminalData B r) (cut pole T₀:K[X]) (tn:T₀≠0) (cn:cut≠0) (pn:pole≠0) (moved:TSupport51 data cut pole T₀) (p0 : s.P0 ≠ 0) (bn : D.gj 1 ≠ 0) (qn : q ≠ 0)
  (p2 : p ^ 2 = (D.gj 2 * D.gj 0).derivative)
  (q2 : q ^ 2 = (D.gj 2 * D.gj 1).derivative) (r2 : r ^ 2 = (D.gj 1 * D.gj 0).derivative)
  (Tn : T ≠ 0) (norm : (D.f1.map planeMap).eval (planeValue s) / planeMap (D.gj 2) =
   (planeMap Ndom) ^ 3 * R ^ 4 + (planeMap Ndom) ^ 4 * T ^ 4)
  (width : D.W_F + 1 - 5 * wY + 2 * (D.n0 + D.n1) < 480221)
  (cap : ∀ i, D.k i ≤ 3)
  (primitive : ∀ i, D.f0.map (evalRingHom (BinaryIRSProfile.domain i)) ≠ 0 ∨
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i)) ≠ 0)
  (j : ℕ) (level : 4 ≤ j) (J e : K[X]) (Jn : J ≠ 0) (en : e ≠ 0) (df : (J * e).derivative ≠ 0)
  (gPow : A.secondG B = J ^ (2 ^ j)) (dPow : B.den = e ^ (2 ^ j))
  (C₄ root : EL) (cPow : C₄ ^ 4 = ext (A.terminalV B) * ext data.S * ext (A.terminalY B))
  (ratioPow : wall1NormalizedV A B j e C₄ = root ^ (2 ^ (j - 4)))
  (hdr : rationalDerivative root ≠ 0)
  (hRn : hasseR (J.map jK) (e.map jK) (ratModel root).num (ratModel root).denom ≠ 0)
  (t : Point39.Window) (range : t.bound ((2^j:ℕ):ℤ))
  (tnsp : t≠.sp)
  (hrange : t=.h512 → ((2^j:ℕ):ℤ)=512 ∨ 1024≤((2^j:ℕ):ℤ))
  (nonzero45 : ¬ FifthJet.Trial.Zero45 (J.map jK) (e.map jK) root) :
  let degR : ℚ := spatialDegree R
  let zDen : ℚ := (B.den.natDegree : ℤ)
  let degK : ℚ := spatialDegree (nativeDeterminantValue p q r)
  let degY : ℚ := ((alphaY (C A.eta) B.num B.den).natDegree : ℤ)
  let degU : ℚ := (spatialDegree A.P : ℚ) + (spatialDegree B.next : ℚ) + degY
  let nLow : ℚ := ((D.n0 + D.n1 : ℕ) : ℤ)
  let nOne : ℚ := (D.n1 : ℤ)
  let nThree : ℚ := (D.n3 : ℤ)
  GrowsMove47 (cut.natDegree:ℚ) (pole.natDegree:ℚ) (rebate49 D cut pole:ℚ) (T₀.natDegree:ℚ) degR zDen degK degU degY nLow nOne nThree ∧
  Point39.Extra53 (cut.natDegree:ℚ) (pole.natDegree:ℚ) (rebate49 D cut pole:ℚ) (T₀.natDegree:ℚ) degR zDen degK degU degY nLow nOne nThree := by
 let H : ℤ := ((2 ^ j : ℕ) : ℤ)
 let JL := J.map jK
 let eL := e.map jK
 let P := (ratModel root).num
 let Q := (ratModel root).denom
 let Rexpr := hasseR JL eL P Q
 let log := rationalDerivative root / root
 have hjK : Function.Injective jK := (algebraMap K L).injective
 have hJnL : JL ≠ 0 := (Polynomial.map_ne_zero_iff hjK).mpr Jn
 have lift (w : E) (wn : w ≠ 0) : ext w ≠ 0 := (_root_.map_ne_zero ext).mpr wn
 have rn : root ≠ 0 := fun hz => hdr (by
  rw [hz, ← map_zero (algebraMap L[X] EL), rationalDerivative_algebraMap, derivative_zero, map_zero])
 have hr1 : root + 1 ≠ 0 := fun hz => hdr (by
  have h1 : root = 1 := (eq_neg_of_add_eq_zero_left hz).trans (CharTwo.neg_eq _)
  rw [h1, ← map_one (algebraMap L[X] EL), rationalDerivative_algebraMap, derivative_one, map_zero])
 obtain ⟨hPn, hQn, hcopPQ, hord_root, hlog_rel, _, rootPlus⟩ := ratModel_root_relations root rn
 obtain ⟨hWn, hord_log⟩ := hlog_rel hdr
 let gV := ext (planeMap (A.secondG B))
 let rV := ext R
 let kV := ext A.terminalK
 let dV := ext (A.terminalD B)
 let yV := ext (A.terminalY B)
 let zV := ext (planeMap B.den)
 have hHpos : 0 < H := by unfold H; positivity
 have henL : eL ≠ 0 := (Polynomial.map_ne_zero_iff hjK).mpr en
 have dfL : (JL * eL).derivative ≠ 0 := by
  unfold JL eL
  rw [← Polynomial.map_mul, derivative_map]
  exact (Polynomial.map_ne_zero_iff hjK).mpr df
 have copL (x : L) (hx : (JL.rootMultiplicity x : ℤ)=1) : (eL.rootMultiplicity x : ℤ)=0 := by
  obtain ⟨kind, atSite⟩ := exists_terminalSiteAt D cap x
  obtain ⟨m, pr⟩ := data.point_rows p0 bn qn p2 q2 r2 Tn norm width cap primitive x atSite
  have hg : (data.pointNumbers x m).secondNumerator = H * (JL.rootMultiplicity x : ℤ) := by
   change ord x (ext (planeMap (A.secondG B))) = _
   rw [gPow, map_pow, map_pow, ord_pow x (lift _ (nzK _ Jn)), extended_polynomial_order]
  have he : (data.pointNumbers x m).secondDenominator = H * (eL.rootMultiplicity x : ℤ) := by
   change ord x (ext (planeMap B.den)) = _
   rw [dPow, map_pow, map_pow, ord_pow x (lift _ (nzK _ en)), extended_polynomial_order]
  rw [hx,mul_one] at hg
  have nz : (data.pointNumbers x m).secondNumerator ≠ 0 := by rw [hg]; exact hHpos.ne'
  have h0 : (data.pointNumbers x m).secondDenominator = 0 := by
   exact pr.coprime_second.resolve_left nz
  rw [h0] at he
  exact (mul_eq_zero.mp he.symm).resolve_left hHpos.ne'
 have denL : (B.den.natDegree : ℤ) = H*(eL.natDegree:ℤ) := by
  unfold eL H
  rw [dPow, natDegree_pow, natDegree_map_eq_of_injective hjK, Nat.cast_mul]
 have minY43 : 2*2^j + 4 * B.den.natDegree ≤ (alphaY (C A.eta) B.num B.den).natDegree := by
  have hj := A.locator_height_le_6422 B bn width j J e gPow dPow
  obtain ⟨low, high, ld, _, split⟩ := native_locator_exact_split j hj
  have deg := A.locator_degree_exact_6422 B j J e gPow dPow low high ld split
  rw [deg]
  exact le_max_left _ _
 have minY : 4 * B.den.natDegree ≤ (alphaY (C A.eta) B.num B.den).natDegree :=
  (Nat.le_add_left _ _).trans minY43
 let Y41 := ((alphaY (C A.eta) B.num B.den).natDegree:ℤ)-4*(B.den.natDegree:ℤ)
 have Y41n : 0 ≤ Y41 := by clear * - minY Y41;unfold Y41;omega
 have capsL (i : ℕ) :
   4*H*((eL*hasseDeriv i JL + JL*hasseDeriv i eL).natDegree:ℤ) ≤
   8*(B.den.natDegree:ℤ)+Y41 := by
  change 4*H*((hasseD i (J.map jK) (e.map jK)).natDegree:ℤ) ≤ _
  rw [hasseD_map,natDegree_map_eq_of_injective hjK]
  have h := Int.ofNat_le.mpr (second_ratio_hasseD_cap41 A B j J e gPow dPow i minY)
  simp only [Nat.cast_add,Nat.cast_mul] at h
  unfold H Y41
  norm_num only [Nat.cast_ofNat] at h
  linarith only [h]
 have hdeg39 : eL.natDegree ≤ JL.natDegree := by
  unfold eL JL
  rw [natDegree_map_eq_of_injective hjK, natDegree_map_eq_of_injective hjK]
  have dg := (A.second_G_degree B bn width).2
  rw [gPow, dPow, natDegree_pow, natDegree_pow] at dg
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2 ^ j)
  clear * - dg
  omega
 obtain ⟨mode,jet,jetNZ,jetCap0,jetLocal,sel,W,Wn,capW,atW,R2,R2nz,cap20,at2⟩ :=
  FifthJet.Trial.native_certificate41 JL eL hJnL henL dfL copL root rn hr1 hdr H (B.den.natDegree:ℤ)
   Y41 hHpos denL Y41n capsL hdeg39
 obtain ⟨Wg,Wgn,capG,atG⟩ :=
  (FifthJet.Trial.native_certificate45 JL eL hJnL henL dfL copL root rn hr1 H (B.den.natDegree:ℤ)
   Y41 hHpos denL Y41n capsL hdeg39).resolve_left nonzero45
 have jetCap : H*spatialDegree jet ≤ FifthJet.Price mode (B.den.natDegree:ℤ)
   ((alphaY (C A.eta) B.num B.den).natDegree:ℤ) := by
  refine jetCap0.trans ?_
  clear * - mode Y41
  unfold Y41
  cases mode <;> simp only [FifthJet.Price] <;> omega
 have cap2 : 4*H*spatialDegree R2 ≤ 3*(8*(B.den.natDegree:ℤ)+
   ((alphaY (C A.eta) B.num B.den).natDegree:ℤ)) := by
  refine cap20.trans ?_
  clear * - Y41
  unfold Y41
  omega
 let dp := ext (planeMap pole)
 let dc := ext (planeMap cut)
 let ds := ext (planeMap T₀)
 let sites : Finset L := (((((terminalSupport dp ∪ terminalSupport dc) ∪ terminalSupport ds) ∪ (terminalSupport Wg ∪ terminalSupport R2)) ∪ ((terminalSupport W ∪ terminalSupport zV) ∪ (terminalSupport gV ∪ terminalSupport rV))) ∪ (((terminalSupport kV ∪ terminalSupport dV) ∪ (terminalSupport yV ∪ terminalSupport log)) ∪ ((terminalSupport Rexpr ∪ terminalSupport root) ∪ (alphaThreeSites D ∪ (terminalSupport jet ∪ orderOneSites D)))))
 have hsub_ds : terminalSupport ds ⊆ sites := ((((SR48).trans SL48).trans SL48).trans SL48)
 have hdS : spatialDegree ds = (T₀.natDegree:ℤ) := by
  unfold ds
  rw [spatialDegree_extend _ _ (nzK _ tn),spatialDegree_algebraMap]
 have hsub_dp : terminalSupport dp ⊆ sites := (((((((SL48).trans SL48)).trans SL48)).trans SL48)).trans SL48
 have hdP : spatialDegree dp = (pole.natDegree:ℤ) := by
  unfold dp
  rw [spatialDegree_extend _ _ (nzK _ pn),spatialDegree_algebraMap]
 have hsub_dc : terminalSupport dc ⊆ sites := (((((((SR48).trans SL48)).trans SL48)).trans SL48)).trans SL48
 have hdC : spatialDegree dc = (cut.natDegree:ℤ) := by
  unfold dc
  rw [spatialDegree_extend _ _ (nzK _ cn),spatialDegree_algebraMap]
 have hsub_Wg : terminalSupport Wg ⊆ sites := ((((((SL48).trans SR48)).trans SL48)).trans SL48)
 have hsub_2 : terminalSupport R2 ⊆ sites := ((((((SR48).trans SR48)).trans SL48)).trans SL48)
 have hsub_W : terminalSupport W ⊆ sites := ((((((SL48).trans SL48)).trans SR48)).trans SL48)
 have hsub_z : terminalSupport zV ⊆ sites := ((((((SR48).trans SL48)).trans SR48)).trans SL48)
 have hsub_g : terminalSupport gV ⊆ sites := ((((((SL48).trans SR48)).trans SR48)).trans SL48)
 have hsub_r : terminalSupport rV ⊆ sites := ((((((SR48).trans SR48)).trans SR48)).trans SL48)
 have hsub_k : terminalSupport kV ⊆ sites := ((((((SL48).trans SL48)).trans SL48)).trans SR48)
 have hsub_d : terminalSupport dV ⊆ sites := ((((((SR48).trans SL48)).trans SL48)).trans SR48)
 have hsub_y : terminalSupport yV ⊆ sites := ((((((SL48).trans SR48)).trans SL48)).trans SR48)
 have hsub_log : terminalSupport log ⊆ sites := ((((((SR48).trans SR48)).trans SL48)).trans SR48)
 have hsub_R : terminalSupport Rexpr ⊆ sites := ((((((SL48).trans SL48)).trans SR48)).trans SR48)
 have hsub_root : terminalSupport root ⊆ sites := ((((((SR48).trans SL48)).trans SR48)).trans SR48)
 have hsub_th : alphaThreeSites D ⊆ sites := ((((((SL48).trans SR48)).trans SR48)).trans SR48)
 have hsub_jet : terminalSupport jet ⊆ sites := ((((((((SL48).trans SR48)).trans SR48)).trans SR48)).trans SR48)
 have hsub_one : orderOneSites D ⊆ sites := ((((((((SR48).trans SR48)).trans SR48)).trans SR48)).trans SR48)
 have hpoint : ∀ x ∈ sites,
   (∀(p' : ℤ) (d' : Point39.Line53),Point39.Level53 p' H → Point39.Eligible53 .g p' d' →
    0≤d'.val (ord x kV-2*ord x dc-ord x dp) (2*ord x dV+ord x yV-ord x dc-ord x dp-ord x ds)
     (ord x yV) (ord x gV-ord x rV+ord x dc-ord x ds) 0 (ord x gV) (terminalDerivativeCharge j J x)
     (orderOneCredit D x) (alphaThreeCredit D x) (squarePolarAllowance D x) (refund49 D cut pole x:ℤ)
     (2*ord x ds) (ord x zV) (H*ord x log) (H*(ord x Rexpr-|ord x root|)) (H*ord x Wg)
     (if 0<ord x gV then ord x yV else 0)) ∧
   (Point39.Retained43 t mode sel → 0 ≤ (Point39.table t mode (Point39.selected43 t)).score (ord x kV) (2 * ord x dV + ord x yV) (ord x gV - ord x rV)
    (ord x gV) (ord x yV) (terminalDerivativeCharge j J x) (H * ord x log)
    (H * (ord x Rexpr - |ord x root|)) (H * ord x jet) (ord x zV) (alphaThreeCredit D x)
    (squarePolarAllowance D x) (orderOneCredit D x) (if 0< ord x gV then ord x yV else 0) (H*ord x W)) ∧
   (mode=.z →
    0 ≤ 411*(ord x kV)+578*(2 * ord x dV + ord x yV)-145*(ord x gV - ord x rV)-
     422*(ord x gV)-299*(ord x yV)+169*(terminalDerivativeCharge j J x)+60*(H * ord x log)+
     21*(H * (ord x Rexpr - |ord x root|))-1171*(alphaThreeCredit D x)+
     2597*(squarePolarAllowance D x)-1298*(orderOneCredit D x)) ∧
   (∀ (t' : ℤ) (P' : Point39.Weight) (Q':ℤ), 0≤ Q' → Point39.Range43 t' H → (t'= -512 → (B.den.natDegree:ℤ)=0) →
    P'.V=0 → 0≤ P'.A ∧ 0≤ P'.B ∧ P'.C+4*Q'≤ P'.B → Point39.Valid49 t' Point39.gSpec45 P' Q' →
   0 ≤ P'.score (ord x kV-2*ord x dc-ord x dp) (2 * ord x dV + ord x yV-ord x dc-ord x dp) (ord x gV - ord x rV+ord x dc)
    (ord x gV) (ord x yV) (terminalDerivativeCharge j J x) (H * ord x log)
    (H * (ord x Rexpr - |ord x root|)) (H * ord x jet) (ord x zV) (alphaThreeCredit D x)
    (squarePolarAllowance D x) (orderOneCredit D x) (if 0< ord x gV then ord x yV else 0) (H*ord x Wg)+Q'*(refund49 D cut pole x:ℤ)) ∧
   (∀ (t' : ℤ) (P' : Point39.Weight) (Q':ℤ), 0≤ Q' → Point39.Range43 t' H → (t'= -512 → (B.den.natDegree:ℤ)=0) →
    P'.V=0 → 0≤ P'.A ∧ 0≤ P'.B ∧ P'.C+4*Q'≤ P'.B → Point39.Valid51 t' Point39.gSpec45 P' Q' →
   0 ≤ P'.score (ord x kV-2*ord x dc-ord x dp) (2 * ord x dV + ord x yV-ord x dc-ord x dp-ord x ds) (ord x gV - ord x rV+ord x dc-ord x ds)
    (ord x gV) (ord x yV) (terminalDerivativeCharge j J x) (H * ord x log)
    (H * (ord x Rexpr - |ord x root|)) (H * ord x jet) (ord x zV) (alphaThreeCredit D x)
    (squarePolarAllowance D x) (orderOneCredit D x) (if 0< ord x gV then ord x yV else 0) (H*ord x Wg)+Q'*((refund49 D cut pole x:ℤ)+4*ord x ds+8*ord x dp)) ∧
   (t≠.h16 → mode≠.z → sel=.skip →
   0 ≤ Point39.twoWeight.score (ord x kV) (2 * ord x dV + ord x yV) (ord x gV - ord x rV)
    (ord x gV) (ord x yV) (terminalDerivativeCharge j J x) (H * ord x log)
    (H * (ord x Rexpr - |ord x root|)) (H * ord x jet) (ord x zV) (alphaThreeCredit D x)
    (squarePolarAllowance D x) (orderOneCredit D x) (if 0< ord x gV then ord x yV else 0) (H*ord x R2)) := by
  intro x _
  obtain ⟨kind, atSite⟩ := exists_terminalSiteAt D cap x
  obtain ⟨m, pr⟩ := data.point_rows p0 bn qn p2 q2 r2 Tn norm width cap primitive x atSite
  obtain ⟨_, hδ_eq, hv_eq⟩ := atSite.site_values
  rw [hδ_eq, hv_eq]
  have hpowG := terminal_power_order j J Jn x
  have hpowE := terminal_power_order j e en x
  dsimp only at hpowG hpowE
  rw [← gPow] at hpowG
  rw [← dPow] at hpowE
  have hGdiv : H ∣ (data.pointNumbers x m).secondNumerator :=
   Int.dvd_iff_emod_eq_zero.mpr hpowG.2.1
  have hzdiv : H ∣ (data.pointNumbers x m).secondDenominator :=
   Int.dvd_iff_emod_eq_zero.mpr hpowE.2.1
  have hc_eq : terminalDerivativeCharge j J x =
    (data.pointNumbers x m).secondNumerator - H * ((data.pointNumbers x m).secondNumerator / H % 2) := by
   change terminalDerivativeCharge j J x =
    ord x (ext (planeMap (A.secondG B))) - H * (ord x (ext (planeMap (A.secondG B))) / H % 2)
   have hGdiv' : ((2 ^ j : ℕ) : ℤ) ∣ ord x (ext (planeMap (A.secondG B))) := hGdiv
   dsimp only [H]
   rw [hpowG.2.2.1, mul_sub, Int.mul_ediv_cancel' hGdiv']
  have hb_eq := wall1_local_b_eq data j level e en dPow C₄ root cPow ratioPow rn x m pr
  have hlog_bounds := hasse_log_local_bounds x hPn hQn hcopPQ hWn
  have hΛ_lo : -H ≤ H * ord x log := by
   rw [hord_log x, hord_root x]
   have h1 := hlog_bounds.1; nlinarith only [h1, hHpos]
  have hΛ_ev : ord x root % 2 = 0 → 0 ≤ H * ord x log := by
   intro hev
   rw [hord_log x, hord_root x]
   have h2 := hlog_bounds.2 (by rwa [← hord_root x]); nlinarith only [h2, hHpos]
  have hh_lo : -2 ≤ ord x Rexpr - |ord x root| := by
   rw [hord_root x]; exact hasse_h_always x hJnL hPn hQn hcopPQ hRn
  have hJmult : (data.pointNumbers x m).secondNumerator = H * (JL.rootMultiplicity x : ℤ) := by
   change ord x (ext (planeMap (A.secondG B))) = _
   rw [gPow, map_pow, map_pow, ord_pow x (lift _ (nzK _ Jn)), extended_polynomial_order]
  have hh_unit : (data.pointNumbers x m).secondNumerator = 0 → 4 ∣ ord x root →
    0 ≤ ord x Rexpr - |ord x root| := by
   intro hG0 h4b
   have hJ0 : JL.rootMultiplicity x = 0 := by
    rw [hG0] at hJmult
    have : (JL.rootMultiplicity x : ℤ) = 0 := by nlinarith only [hJmult, hHpos]
    clear * - this
    omega
   rw [hord_root x] at h4b ⊢
   exact (hasse_h_four_dvd x hJnL hPn hQn hcopPQ hRn h4b).2 hJ0
  have hh_pole : (data.pointNumbers x m).secondNumerator = 0 → ord x root = -1 →
    -1 ≤ ord x Rexpr - |ord x root| := by
   intro hG0 hb
   have hJ0 : JL.rootMultiplicity x = 0 := by
    rw [hG0] at hJmult
    have : (JL.rootMultiplicity x : ℤ) = 0 := by nlinarith only [hJmult, hHpos]
    clear * - this
    omega
   rw [hord_root x] at hb ⊢
   exact hasse_h_simple_pole x hJnL hPn hQn hcopPQ hRn hJ0 hb
  have hh_4 : 4 ∣ ord x root → -1 ≤ ord x Rexpr - |ord x root| := by
   intro h4b
   rw [hord_root x] at h4b ⊢
   exact (hasse_h_four_dvd x hJnL hPn hQn hcopPQ hRn h4b).1
  have hh_mod1 : (data.pointNumbers x m).secondNumerator = H → 0 < ord x root →
    ord x root % 4 = 1 → 0 ≤ ord x Rexpr - |ord x root| := by
   intro hGH hbpos hbmod1
   have hJ1 : JL.rootMultiplicity x = 1 := by
    rw [hGH] at hJmult
    have : (JL.rootMultiplicity x : ℤ) = 1 := by nlinarith only [hJmult, hHpos]
    clear * - this
    omega
   rw [hord_root x] at hbpos hbmod1 ⊢
   exact hasse_h_simple_J_mod1 x hJnL hPn hQn hcopPQ hRn hJ1 hbpos hbmod1
  have jloc : FifthJet.Local mode ((data.pointNumbers x m).secondNumerator/H)
    (ord x root) (ord x (root+1)) ((H*ord x log)/H) (ord x jet) := by
   rw [hJmult,Int.mul_ediv_cancel_left _ hHpos.ne',Int.mul_ediv_cancel_left _ hHpos.ne']
   exact (jetLocal x).1
  have poleJ : 0 < (data.pointNumbers x m).secondDenominator → 0 ≤ ord x jet := by
   intro hx
   apply (jetLocal x).2
   have he : (data.pointNumbers x m).secondDenominator = H * (eL.rootMultiplicity x : ℤ) := by
    change ord x (ext (planeMap B.den)) = _
    rw [dPow, map_pow, map_pow, ord_pow x (lift _ (nzK _ en)), extended_polynomial_order]
   by_contra ht
   have ht' : (eL.rootMultiplicity x : ℤ) = 0 := by clear * - ht; omega
   rw [ht',mul_zero] at he
   exact hx.ne' he
  have gloc : FifthJet.Trial.Table45 ((data.pointNumbers x m).secondNumerator/H)
    ((data.pointNumbers x m).secondDenominator/H) (ord x root) (ord x (root+1)) (ord x Wg) := by
   have he : (data.pointNumbers x m).secondDenominator = H * (eL.rootMultiplicity x : ℤ) := by
    change ord x (ext (planeMap B.den)) = _
    rw [dPow, map_pow, map_pow, ord_pow x (lift _ (nzK _ en)), extended_polynomial_order]
   rw [hJmult,he,Int.mul_ediv_cancel_left _ hHpos.ne',Int.mul_ediv_cancel_left _ hHpos.ne']
   exact atG x
  have lowg : min 0 (ord x root) ≤ ord x (root+1) := by
   rw [min_comm]
   have hv := (FifthJet.finite x).add rn one_ne_zero hr1
   rw [FifthJet.Trial.one_zero] at hv
   exact hv
  have wloc : FifthJet.Trial.Higher42 sel ((data.pointNumbers x m).secondNumerator/H)
    (ord x root) (ord x (root+1)) (ord x W) := by
   rw [hJmult,Int.mul_ediv_cancel_left _ hHpos.ne']
   exact (atW x).1
  have strongPole : sel=.psi → (data.pointNumbers x m).secondNumerator/H=0 →
    0 < (data.pointNumbers x m).secondDenominator → min 0 (ord x root) ≤ ord x W := by
   rw [hJmult,Int.mul_ediv_cancel_left _ hHpos.ne']
   intro hsel hz0 hpole
   refine (atW x).2 hsel hz0 ?_
   have he : (data.pointNumbers x m).secondDenominator = H * (eL.rootMultiplicity x : ℤ) := by
    change ord x (ext (planeMap B.den)) = _
    rw [dPow, map_pow, map_pow, ord_pow x (lift _ (nzK _ en)), extended_polynomial_order]
   by_contra ht
   have ht' : (eL.rootMultiplicity x : ℤ) = 0 := by clear * - ht; omega
   rw [ht',mul_zero] at he
   exact hpole.ne' he
  have tloc (hm : mode≠.z) (hk : sel=.skip) :
    FifthJet.Trial.Skip41 ((data.pointNumbers x m).secondNumerator/H)
     (ord x root) (ord x (root+1)) (ord x R2) := by
   rw [hJmult,Int.mul_ediv_cancel_left _ hHpos.ne']
   exact at2 hm hk x
  have hnearAll : 0 < (data.pointNumbers x m).secondNumerator →
    0 < (data.pointNumbers x m).leading + 2 * (data.pointNumbers x m).secondNumerator -
     ((data.pointNumbers x m).secondNumerator - (data.pointNumbers x m).firstDirection) -
     (2 * (data.pointNumbers x m).terminalDenominator + (data.pointNumbers x m).finalSource) →
    0 < (data.pointNumbers x m).secondNumerator + (data.pointNumbers x m).firstDenominator -
     (data.pointNumbers x m).crossPolynomial →
    ord x root = 0 ∧ ∃ ν : ℤ, 0 < ν ∧
     4 * min ((data.pointNumbers x m).leading + 2 * (data.pointNumbers x m).secondNumerator -
       ((data.pointNumbers x m).secondNumerator - (data.pointNumbers x m).firstDirection) -
       (2 * (data.pointNumbers x m).terminalDenominator + (data.pointNumbers x m).finalSource))
      ((data.pointNumbers x m).secondNumerator + (data.pointNumbers x m).firstDenominator -
       (data.pointNumbers x m).crossPolynomial) ≤ H * ν ∧
     H * (ν - ν % 2) ≤ H * ord x log ∧ ν - 2 ≤ ord x Rexpr - |ord x root| ∧
     (4 ≤ ν → 3 ≤ ord x Rexpr - |ord x root|) ∧
     FifthJet.Local mode ((data.pointNumbers x m).secondNumerator/H) (ord x root)
      ν ((H*ord x log)/H) (ord x jet) ∧
     FifthJet.Trial.Higher42 sel ((data.pointNumbers x m).secondNumerator/H) (ord x root) ν (ord x W) ∧
     FifthJet.Trial.Table45 ((data.pointNumbers x m).secondNumerator/H)
       ((data.pointNumbers x m).secondDenominator/H) (ord x root) ν (ord x Wg) ∧
     (mode≠.z → sel=.skip → FifthJet.Trial.Skip41 ((data.pointNumbers x m).secondNumerator/H)
       (ord x root) ν (ord x R2)) := by
   intro hGpos hLF hLS
   have hz0 : (data.pointNumbers x m).secondDenominator = 0 := by
    exact pr.coprime_second.resolve_left hGpos.ne'
   obtain ⟨hb0, hνpos, hHν⟩ :=
    wall1_fourth_error_near data j level e en dPow C₄ root cPow ratioPow rn hr1 x m hz0 hLF hLS
   have hνpos' : 0 < (P + Q).rootMultiplicity x := hνpos
   refine ⟨hb0, ((P + Q).rootMultiplicity x : ℤ), by exact_mod_cast hνpos', hHν, ?_, ?_, ?_, ?_⟩
   ·rw [hord_log x, hb0, abs_zero, sub_zero]
    have hne := hasse_log_near_even x hWn
    nlinarith only [hne, hHpos]
   ·rw [hb0, abs_zero, sub_zero]
    have hb0' : (P.rootMultiplicity x : ℤ) - (Q.rootMultiplicity x : ℤ) = 0 := by
     rw [← hord_root x]; exact hb0
    exact (hasse_h_near_nu x hJnL hPn hQn hcopPQ hRn hb0').1 (Nat.succ_le_of_lt hνpos')
   ·intro hν4
    rw [hb0, abs_zero, sub_zero]
    have hb0' : (P.rootMultiplicity x : ℤ) - (Q.rootMultiplicity x : ℤ) = 0 := by
     rw [← hord_root x]; exact hb0
    exact (hasse_h_near_nu x hJnL hPn hQn hcopPQ hRn hb0').2 (by exact_mod_cast hν4)
   ·rw [rootPlus hr1 x hb0] at jloc wloc gloc
    refine ⟨jloc,wloc,gloc,?_⟩
    intro hm hk
    have h := tloc hm hk
    rw [rootPlus hr1 x hb0] at h
    exact h
  have hnear : 0 < (data.pointNumbers x m).secondNumerator →
    0 < (data.pointNumbers x m).leading + 2 * (data.pointNumbers x m).secondNumerator -
     ((data.pointNumbers x m).secondNumerator - (data.pointNumbers x m).firstDirection) -
     (2 * (data.pointNumbers x m).terminalDenominator + (data.pointNumbers x m).finalSource) →
    0 < (data.pointNumbers x m).secondNumerator + (data.pointNumbers x m).firstDenominator -
     (data.pointNumbers x m).crossPolynomial →
    ord x root = 0 ∧ ∃ ν : ℤ, 0 < ν ∧
     4 * min ((data.pointNumbers x m).leading + 2 * (data.pointNumbers x m).secondNumerator -
       ((data.pointNumbers x m).secondNumerator - (data.pointNumbers x m).firstDirection) -
       (2 * (data.pointNumbers x m).terminalDenominator + (data.pointNumbers x m).finalSource))
      ((data.pointNumbers x m).secondNumerator + (data.pointNumbers x m).firstDenominator -
       (data.pointNumbers x m).crossPolynomial) ≤ H * ν ∧
     H * (ν - ν % 2) ≤ H * ord x log ∧ ν - 2 ≤ ord x Rexpr - |ord x root| ∧
     (4 ≤ ν → 3 ≤ ord x Rexpr - |ord x root|) ∧
     FifthJet.Local mode ((data.pointNumbers x m).secondNumerator/H) (ord x root)
      ν ((H*ord x log)/H) (ord x jet) ∧
     FifthJet.Trial.Higher42 sel ((data.pointNumbers x m).secondNumerator/H) (ord x root) ν (ord x W) := by
   intro a b c
   obtain ⟨w,z,wt,jt,yt,xt,uv,ww,jj,_⟩ := hnearAll a b c
   exact ⟨w,z,wt,jt,yt,xt,uv,ww,jj⟩
  have one := one_le_allowance_6436 (D:=D) x
  have one0 : 0 ≤ orderOneCredit D x := by unfold orderOneCredit; split <;> decide
  have hs := data.S_order_lower A B p0 bn qn p2 q2 r2 Tn norm cap primitive x
  rw [hδ_eq] at one
  rw [hδ_eq,hv_eq] at hs
  have zd : t=.sp → (data.pointNumbers x m).secondDenominator = 0 :=
   fun h => (tnsp h).elim
  constructor
  ·intro p' d' lev eligible
   have valid:=eligible.2.2.2
   have ne : (.g:Point39.Mode53)≠.even:=by decide
   rw [ite_eq_right ne] at valid
   have direct:=data.direct53 p0 bn qn p2 q2 r2 Tn norm width cap primitive x atSite cut pole pr
   have ticket:=data.ticket53 p2 q2 r2 cut pole x atSite pr bn direct
   obtain ⟨hH,h16,_,_⟩:=H_properties j level
   have value:= (moved x m kind atSite pr).local53 (m:=.g) (S:=ord x Wg) pr
    one0 one (fun eq => zero_site47 (eq ▸ atSite)) hs (Int.natCast_nonneg _) ticket
    hH h16 hGdiv hzdiv hc_eq hb_eq hΛ_lo hΛ_ev hh_lo hh_unit hh_4 hh_mod1
    (Point39.condense45 gloc lowg) (fun _ => hh_pole) (fun h=>by cases h)
    (by
     intro h1 h2 h3
     obtain ⟨w,z,wt,jt,yt,xt,uv,_,_,fresh,_⟩ := hnearAll h1 h2 h3
     exact ⟨w,z,wt,jt,yt,xt,uv,fresh⟩)
    (by rw [valid.1]) lev valid.2
   simp only [Point39.Line53.atSite,Point39.Line53.val,valid.1,zero_mul] at value ⊢
   exact value
  constructor
  ·intro retained
   exact Point39.apply39 pr j level (ord x root) (H * ord x log)
    (ord x Rexpr - |ord x root|) (terminalDerivativeCharge j J x) t (orderOneCredit D x) mode (ord x jet)
    (Point39.selected43 t) sel (ord x W) (Point39.ready43 t mode sel retained)
    range one0 one hs zd hGdiv hzdiv hc_eq hb_eq hΛ_lo hΛ_ev hh_lo hh_unit hh_4 hh_mod1 hh_pole
    jloc.forget poleJ wloc.forget strongPole hnear
  constructor
  ·intro isZ
   subst mode
   refine local_z43 pr j level (ord x root) (H * ord x log)
    (ord x Rexpr - |ord x root|) (terminalDerivativeCharge j J x) (orderOneCredit D x)
    (ord x jet) one0 one hs hGdiv hzdiv hc_eq hb_eq hΛ_lo hΛ_ev hh_lo hh_unit hh_4 hh_mod1 hh_pole
    jloc.forget ?_
   intro h1 h2 h3
   obtain ⟨hb0,ν,hν,boundν,hlν,hhν,hnν,vν,_⟩ := hnear h1 h2 h3
   exact ⟨hb0,ν,hν,boundν,hlν,hhν,hnν,vν⟩
  constructor
  ·intro t' P' Q' qp rg sp vz plus val
   have zv : t'= -512 → (data.pointNumbers x m).secondDenominator = 0 := by
    intro h
    exact extended_constant_zero_6436 x B.den (by exact_mod_cast sp h)
   refine (moved x m kind atSite pr).old.charge49 pr j level (ord x root) (H * ord x log)
    (ord x Rexpr - |ord x root|) (terminalDerivativeCharge j J x) t' (orderOneCredit D x)
    (ord x jet) (ord x Wg) P' vz Q' qp val plus rg one0 one (fun eq => zero_site47 (eq ▸ atSite)) hs zv hGdiv hzdiv hc_eq hb_eq hΛ_lo hΛ_ev
    hh_lo hh_unit hh_4 hh_mod1 (Point39.condense45 gloc lowg) ?_ (refund49 D cut pole x:ℤ) (Int.natCast_nonneg _) (data.paypoint49 p2 q2 r2 cut pole x atSite pr)
   intro h1 h2 h3
   obtain ⟨w,z,wt,jt,yt,xt,uv,_,_,fresh,_⟩ := hnearAll h1 h2 h3
   exact ⟨w,z,wt,jt,yt,xt,uv,fresh⟩
  constructor
  ·intro t' P' Q' qp rg sp vz plus val
   have zv : t'= -512 → (data.pointNumbers x m).secondDenominator = 0 := by
    intro h
    exact extended_constant_zero_6436 x B.den (by exact_mod_cast sp h)
   refine (moved x m kind atSite pr).charge pr j level (ord x root) (H * ord x log)
    (ord x Rexpr - |ord x root|) (terminalDerivativeCharge j J x) t' (orderOneCredit D x)
    (ord x jet) (ord x Wg) P' vz Q' qp val plus rg one0 one (fun eq => zero_site47 (eq ▸ atSite)) hs zv hGdiv hzdiv hc_eq hb_eq hΛ_lo hΛ_ev
    hh_lo hh_unit hh_4 hh_mod1 (Point39.condense45 gloc lowg) ?_ (refund49 D cut pole x:ℤ) (Int.natCast_nonneg _) (data.paypoint49 p2 q2 r2 cut pole x atSite pr)
    (data.paypointBoost51 p2 q2 r2 cut pole x atSite pr bn (moved x m kind atSite pr).old)
   intro h1 h2 h3
   obtain ⟨w,z,wt,jt,yt,xt,uv,_,_,fresh,_⟩ := hnearAll h1 h2 h3
   exact ⟨w,z,wt,jt,yt,xt,uv,fresh⟩
  intro n16 md ks
  have high : ∀ Hh, t.bound Hh → 32≤ Hh := by
   intro Hh bound
   clear * - n16 bound
   cases t <;> simp only [Point39.Window.bound] at bound <;> first | omega | contradiction
  refine Point39.apply41 pr j level (ord x root) (H * ord x log)
   (ord x Rexpr - |ord x root|) (terminalDerivativeCharge j J x) t (orderOneCredit D x)
   (ord x jet) (ord x R2) high range one0 one hs zd hGdiv hzdiv hc_eq hb_eq hΛ_lo hΛ_ev hh_lo hh_unit
   hh_4 hh_mod1 hh_pole ?_ ?_ ?_
  ·rw [ks] at wloc
   exact wloc.2
  ·obtain ⟨a,b,c⟩ := tloc md ks
   exact ⟨a,b,fun p => ⟨(c p).1,(c p).2.1,fun _ => ⟨fun h => False.elim ((by decide : ¬(2:ℤ) ≤ 0) h),fun h => False.elim ((by decide : ¬(4:ℤ) ≤ 0) h)⟩⟩⟩
  ·intro a b c
   obtain ⟨w,z,wt,jt,yt,xt,uv,_,_,_,extra⟩ := hnearAll a b c
   exact ⟨w,z,wt,jt,yt,xt,uv,extra md ks⟩
 have hone_sum := sum_one_credit D sites hsub_one
 have hth_sum := sum_three_credit D cap sites hsub_th
 have hlow_sum := sum_allowance_le D sites
 have hc_cap := second_ratio_even_root_cap_tight A B j J e Jn en df gPow dPow sites
 have hR_cap := native_hasseR_global_divisor_cap A B j J e Jn gPow dPow root rn hRn sites hsub_R hsub_root
 have hlog_deg : spatialDegree log ≤ -1 := terminal_log_degree rn hdr
 have hlog_le0 : H * spatialDegree log ≤ -H := by nlinarith only [hlog_deg, hHpos]
 obtain ⟨hdG, hdK, hdY, hdR, hdD⟩ := wall1_global_degrees data bn qn q2 width
 have hsum_R_mul :
   4 * (H * (∑ x ∈ sites, ord x Rexpr - ∑ x ∈ sites, |ord x root|)) ≤
    8 * (B.den.natDegree : ℤ) + ((alphaY (C A.eta) B.num B.den).natDegree : ℤ) := by
  rw [← Finset.sum_sub_distrib]
  simpa only [mul_assoc] using hR_cap
 have hdZ : spatialDegree zV = (B.den.natDegree : ℤ) := by
  unfold zV
  rw [spatialDegree_extend _ _ (nzK _ B.den_ne), spatialDegree_algebraMap]
 have hroot_sum :
   H*spatialDegree root = 4*((B.den.natDegree:ℤ)+spatialDegree kV -
    (2*spatialDegree dV+spatialDegree yV)+(spatialDegree gV-spatialDegree rV)) := by
  have hx : ∀ x ∈ sites, H * ord x root = 4 * (ord x zV + ord x kV -
    (2 * ord x dV + ord x yV) + (ord x gV - ord x rV)) := by
   intro x _
   obtain ⟨kind, site⟩ := exists_terminalSiteAt D cap x
   obtain ⟨m, pr⟩ := data.point_rows p0 bn qn p2 q2 r2 Tn norm width cap primitive x site
   exact wall1_local_b_eq data j level e en dPow C₄ root cPow ratioPow rn x m pr
  have eq := Finset.sum_congr (rfl : sites=sites) hx
  simpa only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
   terminal_sum_degree root sites hsub_root,terminal_sum_degree zV sites hsub_z,hdZ,
   terminal_sum_degree kV sites hsub_k,terminal_sum_degree dV sites hsub_d,
   terminal_sum_degree gV sites hsub_g,terminal_sum_degree yV sites hsub_y,
   terminal_sum_degree rV sites hsub_r] using eq
 have numL : H*(JL.natDegree:ℤ) = 524288+(B.den.natDegree:ℤ) := by
  have dg := (A.second_G_degree B bn width).2
  rw [gPow, natDegree_pow] at dg
  unfold H JL
  rw [natDegree_map_eq_of_injective hjK]
  exact_mod_cast dg
 let U : ℤ := spatialDegree A.P + spatialDegree B.next + ((alphaY (C A.eta) B.num B.den).natDegree : ℤ)
 have heq : H*(spatialDegree root - 4*((JL.natDegree:ℤ)-(eL.natDegree:ℤ))) =
   8*(B.den.natDegree:ℤ)+2*spatialDegree (nativeDeterminantValue p q r)-4*U-4*spatialDegree R := by
  unfold U
  unfold kV dV yV gV rV at hroot_sum
  linarith only [hroot_sum,numL,denL,hdK,hdD,hdR,hdY,hdG]
 rw [heq] at capG
 rw [mul_assoc] at capG
 have num43 : 2^j * J.natDegree = 524288+B.den.natDegree := by
  have d := (A.second_G_degree B bn width).2
  rw [gPow,natDegree_pow] at d
  exact d
 have caps44 := B6444Jet.caps52 A B j J e Jn en gPow dPow num43 sites
 have min43 : 4*(B.den.natDegree:ℤ)+2*H≤((alphaY (C A.eta) B.num B.den).natDegree:ℤ) := by
  unfold H
  rw [add_comm]
  exact_mod_cast minY43
 have paid := Point39.beginG53 t mode sel (cut.natDegree:ℤ) (pole.natDegree:ℤ) (rebate49 D cut pole:ℤ) (T₀.natDegree:ℤ) H (spatialDegree R) (B.den.natDegree:ℤ)
   (spatialDegree (nativeDeterminantValue p q r)) U ((alphaY (C A.eta) B.num B.den).natDegree:ℤ)
   ((D.n0+D.n1:ℕ):ℤ) (D.n1:ℤ) (D.n3:ℤ) _ _ _ _ _ _ _ _ _ hdK hc_cap hlog_le0 hsum_R_mul jetCap hlow_sum
   (by positivity) capG (fun ret => by
    have hsum := Finset.sum_le_sum (fun x hx => (hpoint x hx).2.1 ret)
    simp only [Point39.Weight.score,Finset.sum_const_zero,Finset.sum_sub_distrib,
     Finset.sum_add_distrib,← Finset.mul_sum,
     terminal_sum_degree zV sites hsub_z,terminal_sum_degree gV sites hsub_g,terminal_sum_degree rV sites hsub_r,
     terminal_sum_degree kV sites hsub_k,terminal_sum_degree dV sites hsub_d,terminal_sum_degree yV sites hsub_y,
     terminal_sum_degree jet sites hsub_jet,terminal_sum_degree log sites hsub_log,terminal_sum_degree W sites hsub_W,
     hone_sum,hth_sum,hdZ] at hsum
    rw [hdG,hdY,hdR,hdD] at hsum
    exact hsum) (fun n16 md ks => by
    have sum41 := Finset.sum_le_sum (fun x hx => (hpoint x hx).2.2.2.2.2 n16 md ks)
    simp only [Point39.Weight.score,Finset.sum_const_zero,Finset.sum_sub_distrib,
     Finset.sum_add_distrib,← Finset.mul_sum,
     terminal_sum_degree zV sites hsub_z,terminal_sum_degree gV sites hsub_g,terminal_sum_degree rV sites hsub_r,
     terminal_sum_degree kV sites hsub_k,terminal_sum_degree dV sites hsub_d,terminal_sum_degree yV sites hsub_y,
     terminal_sum_degree jet sites hsub_jet,terminal_sum_degree log sites hsub_log,terminal_sum_degree R2 sites hsub_2,
     hone_sum,hth_sum,hdZ] at sum41
    rw [hdG,hdY,hdR,hdD] at sum41
    simp only [Point39.twoWeight] at sum41
    unfold U
    linarith only [sum41,hdK,hc_cap,hlow_sum,cap2])
   range hrange min43 caps44 (fun isZ => by
    have sum43 := Finset.sum_le_sum (fun x hx => (hpoint x hx).2.2.1 isZ)
    simp only [Finset.sum_const_zero,Finset.sum_sub_distrib,
     Finset.sum_add_distrib,← Finset.mul_sum,
     terminal_sum_degree gV sites hsub_g,terminal_sum_degree rV sites hsub_r,
     terminal_sum_degree kV sites hsub_k,terminal_sum_degree dV sites hsub_d,terminal_sum_degree yV sites hsub_y,
     terminal_sum_degree log sites hsub_log,
     hone_sum,hth_sum] at sum43
    rw [hdG,hdY,hdR,hdD] at sum43
    exact sum43)
   (fun t' P' Q' qp rg sp vz plus val => by
    have sum43 := Finset.sum_le_sum (fun x hx => (hpoint x hx).2.2.2.1 t' P' Q' qp rg sp vz plus val)
    simp only [Point39.Weight.score,Finset.sum_const_zero,Finset.sum_sub_distrib,
     Finset.sum_add_distrib,← Finset.mul_sum,
     terminal_sum_degree zV sites hsub_z,terminal_sum_degree gV sites hsub_g,terminal_sum_degree rV sites hsub_r,
     terminal_sum_degree kV sites hsub_k,terminal_sum_degree dV sites hsub_d,terminal_sum_degree yV sites hsub_y,
     terminal_sum_degree jet sites hsub_jet,terminal_sum_degree log sites hsub_log,terminal_sum_degree Wg sites hsub_Wg,terminal_sum_degree dc sites hsub_dc,hdC,terminal_sum_degree dp sites hsub_dp,hdP,
     hone_sum,hth_sum,hdZ] at sum43
    rw [hdG,hdY,hdR,hdD] at sum43
    have rec49:(∑x∈sites,(refund49 D cut pole x:ℤ)) ≤ (rebate49 D cut pole:ℤ) := by
     exact_mod_cast refund49_sum D cut pole sites
    exact sum43.trans (add_le_add_right (mul_le_mul_of_nonneg_left rec49 qp) _))
   (fun t' P' Q' qp rg sp vz plus val => by
    have sum43 := Finset.sum_le_sum (fun x hx => (hpoint x hx).2.2.2.2.1 t' P' Q' qp rg sp vz plus val)
    simp only [Point39.Weight.score,Finset.sum_const_zero,Finset.sum_sub_distrib,
     Finset.sum_add_distrib,← Finset.mul_sum,
     terminal_sum_degree zV sites hsub_z,terminal_sum_degree gV sites hsub_g,terminal_sum_degree rV sites hsub_r,
     terminal_sum_degree kV sites hsub_k,terminal_sum_degree dV sites hsub_d,terminal_sum_degree yV sites hsub_y,
     terminal_sum_degree jet sites hsub_jet,terminal_sum_degree log sites hsub_log,terminal_sum_degree Wg sites hsub_Wg,terminal_sum_degree dc sites hsub_dc,hdC,terminal_sum_degree dp sites hsub_dp,hdP,terminal_sum_degree ds sites hsub_ds,hdS,
     hone_sum,hth_sum,hdZ] at sum43
    rw [hdG,hdY,hdR,hdD] at sum43
    have rec49:(∑x∈sites,(refund49 D cut pole x:ℤ)) ≤ (rebate49 D cut pole:ℤ) := by
     exact_mod_cast refund49_sum D cut pole sites
    have grow:=add_le_add_left (add_le_add_left rec49 (4*(T₀.natDegree:ℤ))) (8*(pole.natDegree:ℤ))
    exact sum43.trans (add_le_add_right (mul_le_mul_of_nonneg_left grow qp) _))
 dsimp only
 obtain ⟨old,additional⟩:=paid
 refine ⟨by unfold U at old;push_cast at old ⊢;exact old,?_⟩
 rcases additional with early|⟨lo,guard⟩
 ·left;unfold U at early;push_cast at early ⊢;exact early
 have levels:=(Point39.choose53 j H rfl lo).1
 right
 refine ⟨.g,min H 2048,by decide,levels,(fun h=>by unfold U at guard;push_cast at guard ⊢;exact guard),?_⟩
 obtain ⟨mn,dz,dy,dc'⟩:=sourceParts53 A B bn width j J e gPow dPow sites
 have caps:=B6444Jet.joint53 A B j J e Jn en gPow dPow num43 sites
 have rec49:(∑x∈sites,(refund49 D cut pole x:ℤ)) ≤ (rebate49 D cut pole:ℤ) := by
  exact_mod_cast refund49_sum D cut pole sites
 have claim:=Point39.aggregate53 (m:=.g) (db:=(cut.natDegree:ℤ)) (dt:=(pole.natDegree:ℤ))
  (δ:=(T₀.natDegree:ℤ)) (R:=spatialDegree R) (U:=U) (b:=(D.n1:ℤ)) (v:=(D.n3:ℤ))
  (a:=0) (S:=H*spatialDegree Wg) caps (by positivity) mn hc_cap hsum_R_mul dz dy dc'
  (dvd_mul_right _ _) hdK hlow_sum rec49 (Or.inl hlog_le0) (by
  simp only [Point39.Fee53]
  have cast:=(Int.cast_le (R:=ℚ)).mpr capG
  unfold Y41 at cast
  push_cast at cast ⊢
  exact cast) (by
   intro p' d' lev eligible
   have total:=Finset.sum_nonneg (s:=sites) (fun x hx=>(hpoint x hx).1 p' d' lev eligible)
   simp only [Point39.Line53.val,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    terminal_sum_degree zV sites hsub_z,terminal_sum_degree gV sites hsub_g,terminal_sum_degree rV sites hsub_r,
    terminal_sum_degree kV sites hsub_k,terminal_sum_degree dV sites hsub_d,terminal_sum_degree yV sites hsub_y,
    terminal_sum_degree log sites hsub_log,terminal_sum_degree Wg sites hsub_Wg,terminal_sum_degree dc sites hsub_dc,
    hdC,terminal_sum_degree dp sites hsub_dp,hdP,terminal_sum_degree ds sites hsub_ds,hdS,hone_sum,hth_sum,hdZ,
    Finset.sum_const_zero] at total
   rw [hdG,hdY,hdR,hdD] at total
   exact total)
 unfold U at claim
 push_cast at claim ⊢
 exact claim
end GlobalBridge
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option maxHeartbeats 3500000
set_option maxRecDepth 5000
open Point39
open B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1Hasse2
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 210000
open Polynomial
variable {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
def TOrd47 (x:F) (a:E) (d:ℤ) : Prop := a≠0 → d≤ ord x a
namespace TOrd47
variable {x : F} {a b v : FractionRing F[X]} {m n:ℤ}
theorem mk {d : ℤ} (h:a=0 ∨ d≤ ord x a) : TOrd47 x a d :=
 fun hn=>h.resolve_left hn
theorem ws (h:TOrd47 x a m) : a=0 ∨ m≤ ord x a := or_iff_not_imp_left.mpr h
theorem here (x:F) (a:E) : TOrd47 x a (ord x a) := fun _=>le_rfl
theorem we (h:TOrd47 x a m) (l:n≤ m) : TOrd47 x a n := fun hn=>l.trans (h hn)
theorem mul (ha:TOrd47 x a m) (hb:TOrd47 x b n) : TOrd47 x (a*b) (m+n) := by
 intro hn
 obtain ⟨an,bn⟩:=mul_ne_zero_iff.mp hn
 rw [ord_mul x an bn]
 exact add_le_add (ha an) (hb bn)
theorem add (ha:TOrd47 x a m) (hb:TOrd47 x b n) : TOrd47 x (a+b) (min m n) :=
 fun hn=>general_ord_add_lower x hn ha.ws hb.ws
theorem pow (h:TOrd47 x a m) (i:ℕ) (z:i≠0 := by decide) : TOrd47 x (a^i) (i*m) := by
 intro hn
 have an : a≠0 := by intro az;rw [az,zero_pow z] at hn;exact hn rfl
 rw [ord_pow x an]
 exact mul_le_mul_of_nonneg_left (h an) (by positivity)
theorem root (h:TOrd47 x a m) (e:rationalDerivative a=b^2) : TOrd47 x b (m/2) :=
 mk (terminal_wronskian_order_bound x e _ h.ws)
theorem quotient (h:TOrd47 x a m) (bn:b≠0) : TOrd47 x (a/b) (m-ord x b) := by
 intro hn
 have an : a≠0 := by intro z; rw [z,zero_div] at hn;exact hn rfl
 rw [ord_div x an bn]
 have :=h an; omega
theorem numerator (h:TOrd47 x (a^2*v) n) (ha:TOrd47 x a m)
  {r:ℤ} (d:0≤ r) (pr:0< r → v≠0 ∧ ord x v= -r) (ar:n≤2*m) :
  TOrd47 x a ((r+n+1)/2) := by
 intro an
 rcases eq_or_lt_of_le d with z|p
 ·have :=ha an
  omega
 obtain ⟨vn,ov⟩:=pr p
 have e:=h (mul_ne_zero (pow_ne_zero _ an) vn)
 rw [ord_mul x (pow_ne_zero _ an) vn,ord_pow x an,ov] at e
 omega
end TOrd47
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option maxHeartbeats 3500000
set_option maxRecDepth 5000
open Point39
open B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1Hasse2
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open Polynomial
variable {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
section
structure TWr47 (x:F) (a b c p q r: E) (d B m:ℤ) : Prop where
 p0:TOrd47 x p (max (2*d+d%2) ((m+3*d+d%2+max (d%2) B+1)/2))
 q0:3*d+d%2≤ ord x q
 r0:TOrd47 x r (max (d+d%2) ((m+d+d%2+max (d%2) B+1)/2))
 p1:TOrd47 x p ((ord x a+max (d%2) B)/2)
 q1:m+5*d+2*(d%2)≤2*ord x q
 r1:TOrd47 x r ((ord x b+max (d%2) B)/2)
theorem twr47 (x:F) {a b c p q r v m₂ m₁ m₀: E} (qn:q≠0)
  {d B m:ℤ} (dp:1≤ d) (b0:0≤ B) (b1:B≤1)
  (fa:4*d+d%2≤ ord x a) (fb:2*d+d%2≤ ord x b) (fc:TOrd47 x c (max (d%2) B))
  (f₂:TOrd47 x m₂ (3*d+d%2)) (f₁:TOrd47 x m₁ (d+d%2)) (f₀:TOrd47 x m₀ 0)
  (m0:0≤ m) (mv:0< m → v≠0 ∧ ord x v= -m)
  (pd:rationalDerivative (a*c)=p^2) (qd:rationalDerivative (a*b)=q^2)
  (rd:rationalDerivative (b*c)=r^2)
  (pv:p^2*v=a*m₀+c*m₂) (qv:q^2*v=a*m₁+b*m₂) (rv:r^2*v=b*m₀+c*m₁) :
  TWr47 x a b c p q r d B m := by
 have oa:=TOrd47.here x a
 have ob:=TOrd47.here x b
 have ap:=(oa.mul fc).root pd
 have aq:=((oa.mul ob).root qd) qn
 have ar:=(ob.mul fc).root rd
 have ha:=oa.we fa
 have hb:=ob.we fb
 have ep : TOrd47 x (p^2*v) (3*d+d%2+max (d%2) B) := by
  rw [pv]
  exact ((ha.mul f₀).add (fc.mul f₂)).we (by omega)
 have eq : TOrd47 x (q^2*v) (5*d+2*(d%2)) := by
  rw [qv]
  exact ((ha.mul f₁).add (hb.mul f₂)).we (by omega)
 have er : TOrd47 x (r^2*v) (d+d%2+max (d%2) B) := by
  rw [rv]
  exact ((hb.mul f₀).add (fc.mul f₁)).we (by omega)
 have a0 : TOrd47 x p (2*d+d%2) := ap.we (by omega)
 have q0 : 3*d+d%2≤ ord x q := by omega
 have b2 : TOrd47 x r (d+d%2) := ar.we (by omega)
 have cp:=ep.numerator a0 m0 mv (by omega)
 have cq:=eq.numerator ((TOrd47.here x q).we q0) m0 mv (by omega) qn
 have cr:=er.numerator b2 m0 mv (by omega)
 refine ⟨?_,q0,?_,ap,by omega,ar⟩
 ·intro hn
  have :=cp hn
  exact max_le (a0 hn) (by omega)
 ·intro hn
  have :=cr hn
  exact max_le (b2 hn) (by omega)
theorem TWr47.det {x:F} {a b c p q r M k: E} {d B m:ℤ} (h:TWr47 x a b c p q r d B m)
  (qn:q≠0) (Mn:M≠0) (kn:k≠0) (eq:M^2*k=p^2+q*r) (b1:B≤1) :
  4*d+2*(d%2)≤ ord x k+2*ord x M ∧ m+3*d+d%2+B≤ ord x k+2*ord x M ∧
  min (ord x a-1+max (d%2) B) (ord x q+(ord x b+max (d%2) B)/2)≤ ord x k+2*ord x M := by
 have f (u:ℤ) (pc:p≠0 → u≤2*ord x p) (rc:r≠0 → u≤ ord x q+ord x r) :
   u≤ ord x k+2*ord x M := by
  have :=terminal_determinant_order_lower x qn Mn kn eq u
   (or_iff_not_imp_left.mpr pc) (or_iff_not_imp_left.mpr rc)
  omega
 have q0:=h.q0
 have q1:=h.q1
 refine ⟨f _ ?_ ?_,f _ ?_ ?_,f _ ?_ ?_⟩
 ·intro hn;have :=h.p0 hn;omega
 ·intro hn;have :=h.r0 hn;omega
 ·intro hn;have :=h.p0 hn;omega
 ·intro hn;have :=h.r0 hn;omega
 ·intro hn;have :=h.p1 hn;omega
 ·intro hn;have :=h.r1 hn;omega
end
section
theorem TWr47.shift {x:F} {a b c p q r M v U: E} {d B m:ℤ} (h:TWr47 x a b c p q r d B m)
  (Mn:M≠0) (Un:U≠0) (eq:U=(r+q*v^2)/M^2)
  (vo:TOrd47 x v (-m)) :
  -ord x U≤ max (-d-d%2) (2*m-ord x q)+2*ord x M := by
 have z:=((h.r0.add ((TOrd47.here x q).mul (vo.pow 2))).quotient (pow_ne_zero 2 Mn))
 rw [←eq,ord_pow x Mn] at z
 have :=z Un
 omega
private theorem odd_scaled_quotient (x : F) {a p q : E}
  (an : a≠0) (qn : q≠0) {v : ℤ}
  (pad : p=0 ∨ v≤ ord x p) :
  rationalOdd (a*p/q)=0 ∨ (ord x a+v-ord x q)/2≤ ord x (rationalOdd (a*p/q)) := by
 apply alpha_odd_order_regular
 by_cases pz : p=0
 ·exact Or.inl (by rw [pz,mul_zero,zero_div])
 rw [ord_div x (mul_ne_zero an pz) qn,ord_mul x an pz]
 exact Or.inr (by have h := pad.resolve_left pz; omega)
private theorem odd_contact (x : F) (u : E) (h : ℤ)
  (reg : rationalDerivative u=0 ∨ 2*h≤ ord x (rationalDerivative u)) :
  rationalOdd u=0 ∨ h≤ ord x (rationalOdd u) := by
 by_cases z : rationalOdd u=0
 ·exact Or.inl z
 have dn : rationalDerivative u≠0 := pow_ne_zero _ z
 have e := reg.resolve_left dn
 change 2*h≤ ord x ((rationalOdd u)^2) at e
 rw [ord_pow x z] at e
 change 2*h≤2*ord x (rationalOdd u) at e
 exact Or.inr (by omega)
theorem TWr47.middle {x:F} {a b c p q r g R M gamma P v: E} {d B m:ℤ}
  (h:TWr47 x a b c p q r d B m)
  (bn : b≠0) (qn : q≠0) (Mn : M≠0) (gn : g≠0) (γn : gamma≠0)
  (Rn : R≠0) (pn : P≠0) (γ0 : ord x gamma=0)
  (bEq : rationalOdd (b*v)=rationalOdd (b*p/q)+gamma*M*R/g*P)
  (bD:TOrd47 x (rationalDerivative (b*v)) (d+d%2)) :
  ord x g-ord x M-ord x R+min ((d+1)/2)
   ((ord x b+max (2*d) ((m+3*d+2*(d%2)+1)/2)-ord x q)/2)≤ ord x P := by
 let term := gamma*M*R/g*P
 have termN : term≠0 := mul_ne_zero
  (div_ne_zero (mul_ne_zero (mul_ne_zero γn Mn) Rn) gn) pn
 have left := odd_contact x (b*v) ((d+1)/2) (bD.we (by omega)).ws
 have right := odd_scaled_quotient x bn qn (h.p0.we
  (show max (2*d) ((m+3*d+2*(d%2)+1)/2)≤_ from by omega)).ws
 have sum : term=rationalOdd (b*v)+rationalOdd (b*p/q) := by
  have bb : rationalOdd (b*v)=rationalOdd (b*p/q)+term := bEq
  rw [bb,add_comm (rationalOdd (b*p/q)) term,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have z := general_ord_add_lower x (sum ▸ termN) left right
 rw [←sum] at z
 unfold term at z
 rw [ord_mul x (div_ne_zero (mul_ne_zero (mul_ne_zero γn Mn) Rn) gn) pn,
  ord_div x (mul_ne_zero (mul_ne_zero γn Mn) Rn) gn,
  ord_mul x (mul_ne_zero γn Mn) Rn,ord_mul x γn Mn,γ0,zero_add] at z
 omega
end
section
theorem t_slope47 (x:F) {a b c v M gamma Y₁ U H g R: E}
  (an:a≠0) (Mn:M≠0) (γn:gamma≠0) (γ0:ord x gamma=0) (yn:Y₁≠0)
  (Un:U≠0) (gn:g≠0)
  (slope:H=gamma^4*a*M^3*Y₁*U^4)
  (form:H=a*v^4+b*v^2+c) (re:R=g*U)
  {m k:ℤ} (vo:TOrd47 x v (-m)) (co:TOrd47 x c k) :
  4*(ord x g-ord x R) ≤ ord x Y₁ +
   max (ord x a+3*ord x M-k)
    (max (4*m+3*ord x M) (2*m+ord x a+3*ord x M-ord x b)) := by
 have hn : H≠0 := slope.symm ▸ mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
  (pow_ne_zero 4 γn) an) (pow_ne_zero 3 Mn)) yn) (pow_ne_zero 4 Un)
 have f:=(((TOrd47.here x a).mul (vo.pow 4)).add
  ((TOrd47.here x b).mul (vo.pow 2))).add co
 rw [←form] at f
 have l:=f hn
 rw [slope,ord_mul x (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 4 γn) an)
  (pow_ne_zero 3 Mn)) yn) (pow_ne_zero 4 Un),
  ord_mul x (mul_ne_zero (mul_ne_zero (pow_ne_zero 4 γn) an) (pow_ne_zero 3 Mn)) yn,
  ord_mul x (mul_ne_zero (pow_ne_zero 4 γn) an) (pow_ne_zero 3 Mn),
  ord_mul x (pow_ne_zero 4 γn) an,ord_pow x γn,ord_pow x Mn,ord_pow x Un,γ0] at l
 rw [re,ord_mul x gn Un]
 omega
end
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option maxHeartbeats 3500000
set_option maxRecDepth 5000
open Point39
open B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1Hasse2
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1Hasse2
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
set_option maxHeartbeats 6500000
set_option maxRecDepth 4000
section GlobalBridge
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend jK
open B6407NativePlace.Fourth47 B6407NativePlace.Fourth47.Family47 B6407ExteriorNative
open B6407ExteriorHasse
attribute [local irreducible] Ndom
local notation (priority := high) "X" => Polynomial.X
variable {D : KerD45Data} {s : KerD45Syzygy D} {p q r : K[X]} {R T : E}
variable {A : NativeAlphaData s p q R T}
variable {B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
structure TInput47 (D:KerD45Data) (t:K[X]) : Prop where
 tn:t≠0
 charges:t^3∣Mi D 2 ∧ t∣Mi D 1 ∧ ∃A B:K[X], D.gj 2=t^4*A ∧ D.gj 1=t^2*B ∧ t∣t.derivative*A ∧
  t∣t.derivative*B ∧ t∣t.derivative*D.gj 0
 clear:∀i,2≤ D.k i→ t.eval (BinaryIRSProfile.domain i)≠0
namespace TInput47
variable {t:K[X]} (f:TInput47 D t)
theorem at_node {i:I} (hi:D.k i=1) {x:L} (xi:x=jK (BinaryIRSProfile.domain i))
  (d:0< ord x (ext (planeMap t))) (f:TInput47 D t) :
  TOrd47 x (ext (planeMap (D.gj 0))) 1 := by
 rw [xi,extended_polynomial_order,←eq_rootMultiplicity_map (jK).injective] at d
 have tx: t.eval (BinaryIRSProfile.domain i)=0:=
  (rootMultiplicity_pos f.tn).mp (by omega)
 obtain ⟨_,_,a,b,ea,eb,_⟩:=f.charges
 have h:=native_shifted_slope_contact (D:=D) i
 rw [hi,show 2*1-1=1 by decide,pow_one,native_quartic_at_scalar,ea,eb] at h
 have e:=(dvd_iff_isRoot.mp h)
 simp only [IsRoot,eval_add,eval_mul,eval_pow,tx,zero_pow (by decide : (4:ℕ)≠0),
  zero_pow (by decide : (2:ℕ)≠0),zero_mul,zero_add] at e
 intro ne
 have nn:D.gj 0≠0 := by intro z; rw [z,map_zero,map_zero] at ne; exact ne rfl
 have one:=(rootMultiplicity_pos nn).mpr e
 rw [xi,extended_polynomial_order,←eq_rootMultiplicity_map (jK).injective]
 omega
theorem at_site {x:L} {kind:TerminalSiteKind} (site:TerminalSiteAt D x kind)
  (d:0< ord x (ext (planeMap t))) (f:TInput47 D t) :
  kind.isNode=kind.lowAllowance ∧ kind.threeCredit=0 ∧
  ∃ B:ℤ,0≤ B ∧ B≤ kind.lowAllowance ∧ (kind=.one → B=1) ∧
   TOrd47 x (ext (planeMap (D.gj 0))) B := by
 have nh (i:I) (xi:x=jK (BinaryIRSProfile.domain i)) (hk:2≤ D.k i) : False := by
  rw [xi,extended_polynomial_order,←eq_rootMultiplicity_map (jK).injective] at d
  exact f.clear i hk ((rootMultiplicity_pos f.tn).mp (by omega))
 have c0:TOrd47 x (ext (planeMap (D.gj 0))) 0 :=
  fun _=>by rw [extended_polynomial_order]; positivity
 cases site with
 | high i xi hi _ => exact (nh i xi hi.ge).elim
 | exception i xi ex => exact (nh i xi ex.1.ge).elim
 | three i xi hi => exact (nh i xi (by omega)).elim
 | one i xi hi => exact ⟨rfl,rfl,1,by decide,by decide,fun _=>rfl,f.at_node hi xi d⟩
 | zero i xi hi => exact ⟨rfl,rfl,0,by decide,by decide,by simp,c0⟩
 | exterior h => exact ⟨rfl,rfl,0,by decide,by decide,by simp,c0⟩
end TInput47
end GlobalBridge
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option maxHeartbeats 3500000
set_option maxRecDepth 5000
open Point39
open B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1Hasse2
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1Hasse2
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
set_option maxHeartbeats 6500000
set_option maxRecDepth 4000
section GlobalBridge
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend jK
open B6407NativePlace.Fourth47 B6407NativePlace.Fourth47.Family47 B6407ExteriorNative
open B6407ExteriorHasse
attribute [local irreducible] Ndom
local notation (priority := high) "X" => Polynomial.X
variable {D : KerD45Data} {s : KerD45Syzygy D} {p q r : K[X]} {R T : E}
variable {A : NativeAlphaData s p q R T}
variable {B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
namespace TInput47
section
theorem nz {u:K[X]} (pn:u≠0) : planeMap u≠0 :=
 (_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr pn
theorem nzL {u:K[X]} (pn:u≠0) : ext (planeMap u)≠0 :=
 (_root_.map_ne_zero ext).mpr (nz pn)
theorem nL : ext (planeMap Ndom)≠0 := nzL (fun z=>by
 have h:=locator_degree
 rw [z,natDegree_zero] at h
 omega)
theorem wrD (D:KerD45Data) (i j:Fin 3) (z:K[X]) (e:z^2=(D.gj i*D.gj j).derivative) :
  rationalDerivative (ext (planeMap (D.gj i))*ext (planeMap (D.gj j)))=ext (planeMap z)^2 := by
 rw [←map_mul,←map_mul,rationalDerivative_extend,rationalDerivative_algebraMap,
  ←e,map_pow,map_pow]
theorem wrV (s:KerD45Syzygy D) (i j:Fin 3) (z:K[X]) (e:z^2=(D.gj i*D.gj j).derivative) :
  ext (planeMap z)^2*ext (planeValue s)=
   ext (planeMap (D.gj i))*ext (planeMap (Mi D j))+
   ext (planeMap (D.gj j))*ext (planeMap (Mi D i)) := by
 have h:=congrArg ext (native_plane_wronskian_product s i j)
 rw [←e] at h
 simpa only [Mi,map_add,map_mul,map_pow] using h
noncomputable def mpole (x:L) (v:EL) : ℤ := max 0 (-ord x v)
theorem mreg (x:L) (v:EL) : TOrd47 x v (-mpole x v) := by
 intro vn
 unfold mpole
 omega
theorem mp (x:L) (v:EL) (pos:0< mpole x v) : v≠0 ∧ ord x v= -mpole x v := by
 unfold mpole at pos ⊢
 refine ⟨?_,by omega⟩
 intro z
 rw [z,general_ord_zero] at pos
 omega
theorem wr47 {t:K[X]} (f:TInput47 D t) (s:KerD45Syzygy D) (bn:D.gj 1≠0) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative) (q2:q^2=(D.gj 2*D.gj 1).derivative)
  (r2:r^2=(D.gj 1*D.gj 0).derivative) (x:L) (B:ℤ)
  (dp:0< ord x (ext (planeMap t))) (b0:0≤ B) (b1:B≤1)
  (fb:TOrd47 x (ext (planeMap (D.gj 0))) B) :
  let d:=ord x (ext (planeMap t))
  4*d+d%2≤ ord x (ext (planeMap (D.gj 2))) ∧
  2*d+d%2≤ ord x (ext (planeMap (D.gj 1))) ∧
  TOrd47 x (ext (planeMap (D.gj 0))) (max (d%2) B) ∧
  TOrd47 x (rationalDerivative (ext (planeMap (D.gj 1))*ext (planeValue s))) (d+d%2) ∧
  TWr47 x (ext (planeMap (D.gj 2))) (ext (planeMap (D.gj 1))) (ext (planeMap (D.gj 0)))
   (ext (planeMap p)) (ext (planeMap q)) (ext (planeMap r)) d B (mpole x (ext (planeValue s))) := by
 intro d
 obtain ⟨fa,fb',fc,fd,fe⟩:=tval47 x f.tn D.g2_ne_zero bn
  (miEven47 D x 2) (miEven47 D x 1) f.charges
 have mul {u:K[X]} {n:ℤ} (h:u=0 ∨ n≤ ord x (ext (planeMap u))) : TOrd47 x (ext (planeMap u)) n := by
  intro hn
  exact h.resolve_left (by intro z;rw [z,map_zero,map_zero] at hn;exact hn rfl)
 have f0:TOrd47 x (ext (planeMap (D.gj 0))) (max (d%2) B):=fun hn=>max_le (mul fc hn) (fb hn)
 refine ⟨fa,fb',f0,?_,?_⟩
 ·rw [←map_mul,rationalDerivative_extend,native_plane_coefficient_derivative]
  exact mul fe
 ·exact twr47 x (nzL qn) dp b0 b1 fa fb' f0 (mul fd) (mul fe)
   (fun _=>by rw [extended_polynomial_order]; positivity) (le_max_left _ _) (mp x _)
   (wrD D 2 0 p p2) (wrD D 2 1 q q2) (wrD D 1 0 r r2)
   (wrV s 2 0 p p2) (wrV s 2 1 q q2) (wrV s 1 0 r r2)
end
section
theorem price {t:K[X]} (f:TInput47 D t) (data:A.TerminalData B r) (p0:s.P0≠0)
  (bn:D.gj 1≠0) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative) (q2:q^2=(D.gj 2*D.gj 1).derivative)
  (r2:r^2=(D.gj 1*D.gj 0).derivative) (x:L) (m:ℤ) (kind:TerminalSiteKind)
  (site:TerminalSiteAt D x kind) (pr:TerminalPointRows kind (data.pointNumbers x m)) :
  TMove51 0 (2*ord x (ext (planeMap t))) (ord x (ext (planeMap t))) kind (data.pointNumbers x m) := by
 let d:=ord x (ext (planeMap t))
 have dn:0≤ d := by unfold d; rw [extended_polynomial_order]; positivity
 rcases eq_or_lt_of_le dn with dz|dp
 ·unfold d at dz
  rw [←dz]
  exact .inl ⟨rfl,mul_zero 2,rfl⟩
 obtain ⟨low,three,l,l0,li,one,cl⟩:=f.at_site site dp
 have l1:l≤1 := li.trans (by cases kind <;> decide)
 obtain ⟨aa,bb,cc,bd,h⟩:=f.wr47 s bn qn p2 q2 r2 x l dp l0 l1 cl
 let a:=ext (planeMap (D.gj 2))
 let b:=ext (planeMap (D.gj 1))
 let c:=ext (planeMap (D.gj 0))
 let q₀:=ext (planeMap q)
 let p₀:=ext (planeMap p)
 let r₀:=ext (planeMap r)
 let v:=ext (planeValue s)
 let k:=ext (nativeDeterminantValue p q r)
 let M:=ext (planeMap Ndom)
 let γ:=ext (planeMap (C A.gamma))
 let Y₁:=ext (planeMap (alphaY (C A.eta) B.num B.den))
 let U:=ext data.direction
 let H:=ext ((D.f1.map planeMap).eval (planeValue s))
 let n:=data.pointNumbers x m
 have Mn:M≠0:=nL
 have qn':q₀≠0:=nzL qn
 have kn:k≠0:=(_root_.map_ne_zero ext).mpr data.det_ne
 have kn' : M^2*k=p₀^2+q₀*r₀ := by
  unfold k nativeDeterminantValue
  rw [map_div₀,map_add,map_pow,map_mul,map_pow]
  exact mul_div_cancel₀ _ (pow_ne_zero _ Mn)
 have me:ord x M=kind.lowAllowance := site.site_values.1.trans low
 obtain ⟨k0,km,ka⟩:=h.det qn' Mn kn kn' l1
 have ke:ord x k=2*n.determinantRoot := pr.det_eq
 have γn:γ≠0 := nzL (C_ne_zero.mpr A.gamma_ne)
 have γz : ord x γ=0 := extended_constant_order x _
 have un:U≠0:=(_root_.map_ne_zero ext).mpr data.direction_ne
 have gn:ext (planeMap (A.secondG B))≠0:=nzL data.secondG_ne
 have yn:Y₁≠0:=nzL (alphaY_separable B.coprime).ne_zero
 have sl:H=γ^4*a*M^3*Y₁*U^4 := by
  simpa only [H,γ,a,M,Y₁,U,map_mul,map_pow] using congrArg ext data.slope_eq
 have form:H=a*v^4+b*v^2+c := by
  unfold H
  rw [(mapped_native_contact_forms s).1]
  simp only [quartic,eval_add,eval_mul,eval_pow,eval_X,eval_C,map_add,map_mul,map_pow]
  rfl
 have re : ext R=ext (planeMap (A.secondG B))*U := by simpa only [U,map_mul] using congrArg ext data.R_eq
 have sp:=t_slope47 x (nzL D.g2_ne_zero) Mn γn γz yn un gn sl form re (mreg x v) cc
 have sh:=(native_shifted_quotient_nonzero s p0 q r q2 r2)
 have us:=h.shift Mn ((_root_.map_ne_zero ext).mpr sh) (by
  simp only [nativeShiftedQuotient,M,v,map_div₀,map_add,map_mul,map_pow]) (mreg x v)
 have pn:A.P≠0:=by
  intro z
  have eq:=A.cross_eq B
  rw [z] at eq
  exact mul_ne_zero B.next_ne (pow_ne_zero 2 (nz data.cross_ne)) eq.symm
 have gne:ext (planeMap A.G)≠0:=by
  have e:planeMap q=A.layer.next*(planeMap A.G)^2:=A.layer.wronskian
  intro z
  apply qn'
  unfold q₀
  rw [e,map_mul,map_pow,z,zero_pow (by decide : (2:ℕ)≠0),mul_zero]
 have bd' : rationalOdd (b*v)=rationalOdd (b*p₀/q₀)+γ*M*ext R/ext (planeMap A.G)*ext A.P := by
  have bo:=congrArg ext (A.shifted_odd_plane_equations qn 0).2.1
  rw [mul_div_assoc b p₀ q₀]
  simpa only [b,v,p₀,q₀,γ,M,map_add,map_zero,mul_zero,add_zero,map_mul,map_div₀,←rationalOdd_extend] using bo
 have md:=h.middle (nzL bn) qn' Mn gne γn ((_root_.map_ne_zero ext).mpr data.R_ne)
  ((_root_.map_ne_zero ext).mpr pn) γz bd' bd
 have br:n.middle+kind.lowAllowance=ord x b := by
  change ord x b-ord x M+kind.lowAllowance=_
  rw [me,sub_add_cancel]
 have ad:ord x a=n.leading:=rfl
 have qd:ord x q₀=n.wronskianOrder:=rfl
 change 4*d+d%2≤ ord x a at aa
 change 2*d+d%2≤ ord x b at bb
 change 4*d+2*(d%2)≤ ord x k+2*ord x M at k0
 change _≤ ord x k+2*ord x M at km ka
 have pt:TPoint47 d kind n l (mpole x v):=by
  refine ⟨low,three,l0,li,one,dp,aa,?_,le_max_left _ _,h.q0,h.q1,?_,?_,?_,?_,?_,?_⟩
  ·rw [br]; exact bb
  ·rw [ke,me] at k0;omega
  ·rw [ke,me] at km;exact km
  ·rw [ke,me] at ka;rw [br];exact ka
  ·change 4*(n.secondNumerator-n.firstDirection)≤ n.finalSource+
    max (n.leading+3*ord x M-max (d%2) l) (max (4*mpole x v+3*ord x M)
     (2*mpole x v+n.leading+3*ord x M-ord x b)) at sp
   rw [me,←br,show ∀z:ℤ, z+3*kind.lowAllowance-(n.middle+kind.lowAllowance)=
    z+2*kind.lowAllowance-n.middle from fun z=>by ring] at sp
   exact sp
  ·rw [me] at us;exact us
  ·rw [br]
   rw [me] at md;exact md
 exact .inr (.inr ⟨rfl,rfl,l,mpole x v,pt⟩)
end
end TInput47
end GlobalBridge
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end
