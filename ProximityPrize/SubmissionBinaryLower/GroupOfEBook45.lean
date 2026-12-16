import ProximityPrize.SubmissionBinaryLower.PEMoveP48
import ProximityPrize.SubmissionBinaryLower.PackOfFourthMoveCharge47
import ProximityPrize.SubmissionBinaryLower.PDCPole48
import ProximityPrize.SubmissionBinaryLower.GroupOfPBook45
import ProximityPrize.SubmissionBinaryLower.PDCNative47
import ProximityPrize.SubmissionBinaryLower.PDCFar47
import ProximityPrize.SubmissionBinaryLower.AlphaApplyZ48
import ProximityPrize.SubmissionBinaryLower.GroupOfJMass46
import ProximityPrize.SubmissionBinaryLower.GroupOfHasseCap41
import ProximityPrize.SubmissionBinaryLower.GroupOfTerminalJetNative44
import ProximityPrize.SubmissionBinaryLower.GroupOfGGlobal45
import ProximityPrize.SubmissionBinaryLower.GroupOfAlphaWallRows6436
import ProximityPrize.SubmissionBinaryLower.AlphaApply43
import ProximityPrize.SubmissionBinaryLower.GroupOfJPNative45
import ProximityPrize.SubmissionBinaryLower.G48Envelope
import ProximityPrize.SubmissionBinaryLower.EDApplyFast47
import ProximityPrize.SubmissionBinaryLower.JMass47
import ProximityPrize.SubmissionBinaryLower.GroupOfG45128Mid
import ProximityPrize.SubmissionBinaryLower.GroupOfAlphaTerminalLogArithmetic6430

-- Source unit PGlobal45.lean
section UnitOfPGlobal45
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1Hasse2
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical

set_option Elab.async false
set_option autoImplicit false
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

local notation "SL48" => Finset.subset_union_left
local notation "SR48" => Finset.subset_union_right

private lemma nzK (f : K[X]) (h : f ≠ 0) : planeMap f ≠ 0 :=
  (_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr h

variable {D : KerD45Data} {s : KerD45Syzygy D} {p q r : K[X]} {R T : E}
variable {A : NativeAlphaData s p q R T}
variable {B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}

theorem native_terminal_wall1_window_global_P45
    (data : A.TerminalData B r) (cut pole:K[X]) (cn:cut≠0) (pn:pole≠0) (moved:ChargeSupport47 data cut pole) (p0 : s.P0 ≠ 0) (bn : D.gj 1 ≠ 0) (qn : q ≠ 0)
    (p2 : p ^ 2 = (D.gj 2 * D.gj 0).derivative)
    (q2 : q ^ 2 = (D.gj 2 * D.gj 1).derivative) (r2 : r ^ 2 = (D.gj 1 * D.gj 0).derivative)
    (Tn : T ≠ 0) (norm : (D.f1.map planeMap).eval (planeValue s) / planeMap (D.gj 2) =
      (planeMap Ndom) ^ 3 * R ^ 4 + (planeMap Ndom) ^ 4 * T ^ 4)
    (width : D.W_F + 1 - 5 * wY + 2 * (D.n0 + D.n1) < 469000)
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
    (first45 : FifthJet.Trial.Zero45 (J.map jK) (e.map jK) root)
    (second45 : ¬ FifthJet.Trial.ZeroE45 (J.map jK) (e.map jK) root) :
    let degR : ℚ := spatialDegree R
    let zDen : ℚ := (B.den.natDegree : ℤ)
    let degK : ℚ := spatialDegree (nativeDeterminantValue p q r)
    let degY : ℚ := ((alphaY (C A.eta) B.num B.den).natDegree : ℤ)
    let degU : ℚ := (spatialDegree A.P : ℚ) + (spatialDegree B.next : ℚ) + degY
    let nLow : ℚ := ((D.n0 + D.n1 : ℕ) : ℤ)
    let nOne : ℚ := (D.n1 : ℤ)
    let nThree : ℚ := (D.n3 : ℤ)
    Prows45 degR zDen degK degU degY nLow nOne nThree ∨
    GrowsMove48 (cut.natDegree:ℚ) (pole.natDegree:ℚ) degR zDen degK degU degY nLow nOne nThree := by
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
    (FifthJet.Trial.native_certificateC47 JL eL hJnL henL dfL copL root rn hr1 H (B.den.natDegree:ℤ)
      Y41 hHpos denL Y41n capsL hdeg39 first45 second45)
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
  let sites : Finset L := ((((terminalSupport dp ∪ terminalSupport dc) ∪ (terminalSupport Wg ∪ terminalSupport R2)) ∪ ((terminalSupport W ∪ terminalSupport zV) ∪ (terminalSupport gV ∪ terminalSupport rV))) ∪ (((terminalSupport kV ∪ terminalSupport dV) ∪ (terminalSupport yV ∪ terminalSupport log)) ∪ ((terminalSupport Rexpr ∪ terminalSupport root) ∪ (alphaThreeSites D ∪ (terminalSupport jet ∪ orderOneSites D)))))
  have hsub_dp : terminalSupport dp ⊆ sites := ((((((SL48).trans SL48)).trans SL48)).trans SL48)
  have hdP : spatialDegree dp = (pole.natDegree:ℤ) := by
    unfold dp
    rw [spatialDegree_extend _ _ (nzK _ pn),spatialDegree_algebraMap]
  have hsub_dc : terminalSupport dc ⊆ sites := ((((((SR48).trans SL48)).trans SL48)).trans SL48)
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
      (Point39.Retained43 t mode sel → 0 ≤ (Point39.table t mode (Point39.selected43 t)).score (ord x kV) (2 * ord x dV + ord x yV) (ord x gV - ord x rV)
        (ord x gV) (ord x yV) (terminalDerivativeCharge j J x) (H * ord x log)
        (H * (ord x Rexpr - |ord x root|)) (H * ord x jet) (ord x zV) (alphaThreeCredit D x)
        (squarePolarAllowance D x) (orderOneCredit D x) (if 0< ord x gV then ord x yV else 0) (H*ord x W)) ∧
      (mode=.z →
        0 ≤ 411*(ord x kV)+578*(2 * ord x dV + ord x yV)-145*(ord x gV - ord x rV)-
          422*(ord x gV)-299*(ord x yV)+169*(terminalDerivativeCharge j J x)+60*(H * ord x log)+
          21*(H * (ord x Rexpr - |ord x root|))-1184*(alphaThreeCredit D x)+
          2591*(squarePolarAllowance D x)-1296*(orderOneCredit D x)) ∧
      (∀ (t' : ℤ) (P' : Point39.Weight), Point39.Range43 t' H → (t'= -512 → (B.den.natDegree:ℤ)=0) →
        P'.V=0 → Point39.ValidP45 t' Point39.pSpec45 P' → 0≤ P'.A ∧ 0≤ P'.B ∧ P'.C≤ P'.B →
      0 ≤ P'.score (ord x kV-2*ord x dc-ord x dp) (2 * ord x dV + ord x yV-ord x dc-ord x dp) (ord x gV - ord x rV+ord x dc)
        (ord x gV) (ord x yV) (terminalDerivativeCharge j J x) (H * ord x log)
        (H * (ord x Rexpr - |ord x root|)) (H * ord x jet) (ord x zV) (alphaThreeCredit D x)
        (squarePolarAllowance D x) (orderOneCredit D x) (if 0< ord x gV then ord x yV else 0) (H*ord x Wg)) ∧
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
    have pole : 0 < (data.pointNumbers x m).secondDenominator → 0 ≤ ord x jet := by
      intro hx
      apply (jetLocal x).2
      have he : (data.pointNumbers x m).secondDenominator = H * (eL.rootMultiplicity x : ℤ) := by
        change ord x (ext (planeMap B.den)) = _
        rw [dPow, map_pow, map_pow, ord_pow x (lift _ (nzK _ en)), extended_polynomial_order]
      by_contra ht
      have ht' : (eL.rootMultiplicity x : ℤ) = 0 := by clear * - ht; omega
      rw [ht',mul_zero] at he
      exact hx.ne' he
    have gloc : FifthJet.Trial.TableC47 ((data.pointNumbers x m).secondNumerator/H)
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
          FifthJet.Trial.TableC47 ((data.pointNumbers x m).secondNumerator/H)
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
      · rw [hord_log x, hb0, abs_zero, sub_zero]
        have hne := hasse_log_near_even x hWn
        nlinarith only [hne, hHpos]
      · rw [hb0, abs_zero, sub_zero]
        have hb0' : (P.rootMultiplicity x : ℤ) - (Q.rootMultiplicity x : ℤ) = 0 := by
          rw [← hord_root x]; exact hb0
        exact (hasse_h_near_nu x hJnL hPn hQn hcopPQ hRn hb0').1 (Nat.succ_le_of_lt hνpos')
      · intro hν4
        rw [hb0, abs_zero, sub_zero]
        have hb0' : (P.rootMultiplicity x : ℤ) - (Q.rootMultiplicity x : ℤ) = 0 := by
          rw [← hord_root x]; exact hb0
        exact (hasse_h_near_nu x hJnL hPn hQn hcopPQ hRn hb0').2 (by exact_mod_cast hν4)
      · rw [rootPlus hr1 x hb0] at jloc wloc gloc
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
    · intro retained
      exact Point39.apply39 pr j level (ord x root) (H * ord x log)
        (ord x Rexpr - |ord x root|) (terminalDerivativeCharge j J x) t (orderOneCredit D x) mode (ord x jet)
        (Point39.selected43 t) sel (ord x W) (Point39.ready43 t mode sel retained)
        range one0 one hs zd hGdiv hzdiv hc_eq hb_eq hΛ_lo hΛ_ev hh_lo hh_unit hh_4 hh_mod1 hh_pole
        jloc.forget pole wloc.forget strongPole hnear
    constructor
    · intro isZ
      subst mode
      refine local_z48 pr j level (ord x root) (H * ord x log)
        (ord x Rexpr - |ord x root|) (terminalDerivativeCharge j J x) (orderOneCredit D x)
        (ord x jet) one0 one hs hGdiv hzdiv hc_eq hb_eq hΛ_lo hΛ_ev hh_lo hh_unit hh_4 hh_mod1 hh_pole
        jloc.forget ?_
      intro h1 h2 h3
      obtain ⟨hb0,ν,hν,boundν,hlν,hhν,hnν,vν,_⟩ := hnear h1 h2 h3
      exact ⟨hb0,ν,hν,boundν,hlν,hhν,hnν,vν⟩
    constructor
    · intro t' P' rg sp vz val plus
      have zv : t'= -512 → (data.pointNumbers x m).secondDenominator = 0 := by
        intro h
        exact extended_constant_zero_6436 x B.den (by exact_mod_cast sp h)
      refine (moved x m kind atSite pr).applyP48 pr j level (ord x root) (H * ord x log)
        (ord x Rexpr - |ord x root|) (terminalDerivativeCharge j J x) t' (orderOneCredit D x)
        (ord x jet) (ord x Wg) P' vz val plus (fun eq => zero_site47 (eq ▸ atSite)) rg one0 one hs zv (AlphaTerminalLog6430.negative_pole48 data x m pr) hGdiv hzdiv hc_eq hb_eq hΛ_lo hΛ_ev
        hh_lo hh_unit hh_4 hh_mod1 (Point39.condenseP45 gloc lowg) ?_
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
    · rw [ks] at wloc
      exact wloc.2
    · obtain ⟨a,b,c⟩ := tloc md ks
      exact ⟨a,b,fun p => ⟨(c p).1,(c p).2.1,fun _ => ⟨fun h => False.elim ((by decide : ¬(2:ℤ) ≤ 0) h),fun h => False.elim ((by decide : ¬(4:ℤ) ≤ 0) h)⟩⟩⟩
    · intro a b c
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
  have caps44 := B6444Jet.caps46 A B j J e Jn en gPow dPow num43 sites
  have min43 : 4*(B.den.natDegree:ℤ)+2*H≤((alphaY (C A.eta) B.num B.den).natDegree:ℤ) := by
    unfold H
    rw [add_comm]
    exact_mod_cast minY43
  have paid := Point39.rowP45_of_scores t mode sel H (spatialDegree R) (B.den.natDegree:ℤ)
      (spatialDegree (nativeDeterminantValue p q r)) U ((alphaY (C A.eta) B.num B.den).natDegree:ℤ)
      ((D.n0+D.n1:ℕ):ℤ) (D.n1:ℤ) (D.n3:ℤ) _ _ _ _ _ _ _ _ _ (cut.natDegree:ℤ) (pole.natDegree:ℤ) (by positivity) (by positivity) hdK hc_cap hlog_le0 hsum_R_mul jetCap hlow_sum
      (by positivity) capG (fun ret => by
        have hsum := Finset.sum_le_sum (fun x hx => (hpoint x hx).1 ret)
        simp only [Point39.Weight.score,Finset.sum_const_zero,Finset.sum_sub_distrib,
          Finset.sum_add_distrib,← Finset.mul_sum,
          terminal_sum_degree zV sites hsub_z,terminal_sum_degree gV sites hsub_g,terminal_sum_degree rV sites hsub_r,
          terminal_sum_degree kV sites hsub_k,terminal_sum_degree dV sites hsub_d,terminal_sum_degree yV sites hsub_y,
          terminal_sum_degree jet sites hsub_jet,terminal_sum_degree log sites hsub_log,terminal_sum_degree W sites hsub_W,
          hone_sum,hth_sum,hdZ] at hsum
        rw [hdG,hdY,hdR,hdD] at hsum
        exact hsum) (fun n16 md ks => by
        have sum41 := Finset.sum_le_sum (fun x hx => (hpoint x hx).2.2.2 n16 md ks)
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
        have sum43 := Finset.sum_le_sum (fun x hx => (hpoint x hx).2.1 isZ)
        simp only [Finset.sum_const_zero,Finset.sum_sub_distrib,
          Finset.sum_add_distrib,← Finset.mul_sum,
          terminal_sum_degree gV sites hsub_g,terminal_sum_degree rV sites hsub_r,
          terminal_sum_degree kV sites hsub_k,terminal_sum_degree dV sites hsub_d,terminal_sum_degree yV sites hsub_y,
          terminal_sum_degree log sites hsub_log,
          hone_sum,hth_sum] at sum43
        rw [hdG,hdY,hdR,hdD] at sum43
        exact sum43)
      (fun t' P' rg sp vz val plus => by
        have sum43 := Finset.sum_le_sum (fun x hx => (hpoint x hx).2.2.1 t' P' rg sp vz val plus)
        simp only [Point39.Weight.score,Finset.sum_const_zero,Finset.sum_sub_distrib,
          Finset.sum_add_distrib,← Finset.mul_sum,
          terminal_sum_degree zV sites hsub_z,terminal_sum_degree gV sites hsub_g,terminal_sum_degree rV sites hsub_r,
          terminal_sum_degree kV sites hsub_k,terminal_sum_degree dV sites hsub_d,terminal_sum_degree yV sites hsub_y,
          terminal_sum_degree jet sites hsub_jet,terminal_sum_degree log sites hsub_log,terminal_sum_degree Wg sites hsub_Wg,
          terminal_sum_degree dc sites hsub_dc,hdC,terminal_sum_degree dp sites hsub_dp,hdP,hone_sum,hth_sum,hdZ] at sum43
        rw [hdG,hdY,hdR,hdD] at sum43
        exact sum43)
  dsimp only
  unfold U at paid
  push_cast at paid ⊢
  exact paid

end GlobalBridge

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end UnitOfPGlobal45

-- Source unit JEApply45.lean
section UnitOfJEApply45
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000
open Point39
open B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1Hasse2
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary


private theorem threeSource {kind : TerminalSiteKind} {n : TerminalPointNumbers}
    (pr : TerminalPointRows kind n) (hx : kind.threeCredit=1) :
    n.finalSource=(if 0< n.secondNumerator then 1 else 0) := by
  apply pr.originY1
  cases kind <;> simp [TerminalSiteKind.threeCredit,TerminalSiteKind.isNode] at hx ⊢

private theorem charge4 {H G c : ℤ} (hH : 16 ≤ H) (hd : H ∣ G)
    (hc : c = G - H*((G/H)%2)) (hg : 4*H ≤ G) : 4*H ≤ c := by
  obtain ⟨m,rfl⟩ := hd
  rw [Int.mul_ediv_cancel_left m (by omega : H≠0)] at hc
  have hp : 4 ≤ m := by by_contra! h; nlinarith only [h,hg,hH]
  have mm : 4 ≤ m - m%2 := by omega
  nlinarith only [mm,hH,hc]

private theorem bucket15 {H b t : ℤ} (hH : 16 ≤ H) (ht : H*b = 4*t)
    (le : 4*t ≤ 15*H) : 4*t ≤ 14*H ∨ 4*t = 15*H := by
  by_cases hb : b ≤ 14
  · left; nlinarith only [hb,hH,ht]
  right
  nlinarith only [le,ht,hH,hb]

private theorem zero_gap43 {kind : TerminalSiteKind} {n : TerminalPointNumbers}
    (pr : TerminalPointRows kind n) (hg : n.secondNumerator=0) (he : n.finalSource=1) :
    n.secondNumerator-n.firstDirection < 2*n.terminalDenominator+n.finalSource := by
  obtain ⟨wf,hr,src,hw,_,_⟩ := wall1_caseA_bounds pr hg
  have ha := pr.first_numerator_nonneg
  have hc := pr.cross_polynomial_nonneg
  have hv := pr.wronskian
  have hD := pr.D_eq
  have hF := pr.second_factor
  have hE := pr.cross_formula
  have hi : kind.lowAllowance = 0 := by
    have hh : kind.lowAllowance = 0 ∨ kind.lowAllowance=1 := by cases kind <;> decide
    rcases hh with h|h
    · exact h
    exact (by have := src h; omega)
  have hc1 := pr.phi_eq
  have hl := pr.loss
  have shift := pr.shift_cap
  have hm := pr.middle_plane
  have low := pr.middle_lower
  have en := pr.effective_pole_nonneg
  unfold TerminalPointNumbers.middlePayment TerminalPointNumbers.halfPole at hm
  omega

namespace Point39


def psiSpecE45 : Spec := ⟨-6,1,0,-2,-3,-4,1,6,-6,-6,-6,-3,-2,0,0,-6,-2,false,6,2⟩
def auxSpecE45 : Spec := ⟨-6,0,-6,-4,-4,-2,0,15,-6,-6,-6,0,3,-2,-6,-6,-4,false,7,2⟩

def specE45 (k : FifthJet.Trial) : Spec :=
  match k with
  | .psi => psiSpecE45
  | .aux => auxSpecE45
  | .skip => skipSpec

variable {m b ν y z : ℤ}

private theorem psiInfoE45 (h : FifthJet.Trial.HigherE45 .psi m b ν y)
    (pole : m=0 → 0< z → min 0 b≤ y) : Info psiSpecE45 m b ν y z := by
  have x := psiInfo h.1 pole
  exact ⟨x.floor,x.mult,x.plain,x.pole,x.left,x.right,x.n1,
    fun a b => (h.2.2.1 rfl a b).1,x.n4,x.m0,x.m1,x.m2,fun a => (h.2.1 rfl a).2,x.m4,x.m5,
    fun a b => ⟨(h.2.1 rfl a).1 b,rfl⟩,x.m7,x.pos,x.mn,fun a b => (h.2.2.1 rfl a b).2⟩

private theorem auxInfoE45 (h : FifthJet.Trial.HigherE45 .aux m b ν y) :
    Info auxSpecE45 m b ν y z := by
  have x := auxInfo (z:=z) h.1
  exact ⟨x.floor,x.mult,x.plain,x.pole,x.left,x.right,x.n1,x.n2,x.n4,
    x.m0,x.m1,x.m2,x.m3,x.m4,x.m5,x.m6,x.m7,x.pos,x.mn,h.2.2.2 rfl⟩

end Point39

theorem Point39.applyE45 {kind : TerminalSiteKind} {n : TerminalPointNumbers}
    (pr : TerminalPointRows kind n)
    (j : ℕ) (hj : 4 ≤ j)
    (b Λ h c : ℤ) (t : ℤ) (bc : ℤ) (branch : FifthJet.Branch) (V : ℤ)
    (k : FifthJet.Trial) (S : ℤ) (P : Weight) (pzero : P.V=0) (val : Valid43 t (specE45 k) P)
    (range : Range43 t ((2^j : ℕ) : ℤ)) (bc0 : 0 ≤ bc) (bci : bc ≤ kind.lowAllowance)
    (so : 4*kind.threeCredit-3*kind.lowAllowance+bc ≤ n.resultantDirection)
    (hsp : t= -512 → n.secondDenominator=0) :
    let H : ℤ := ((2 ^ j : ℕ) : ℤ)
    let r := 2 * n.terminalDenominator + n.finalSource
    let w := n.secondNumerator - n.firstDirection
    let δ := kind.lowAllowance
    let v := kind.threeCredit
    let G := n.secondNumerator
    let K := n.determinantRoot
    let e := n.finalSource
    H ∣ G → H ∣ n.secondDenominator →
    c = G - H * ((G / H) % 2) →
    H * b = 4 * (n.secondDenominator + K - r + w) →
    -H ≤ Λ → (b % 2 = 0 → 0 ≤ Λ) →
    -2 ≤ h → (G = 0 → 4 ∣ b → 0 ≤ h) → (4 ∣ b → -1 ≤ h) →
    (G = H → 0 < b → b % 4 = 1 → 0 ≤ h) →
    (G = 0 → b = -1 → -1 ≤ h) →
    FifthJet.Local branch (G/H) b 0 (Λ/H) V →
    (0 < n.secondDenominator → 0 ≤ V) →
    FifthJet.Trial.HigherE45 k (G/H) b 0 S →
    (k=.psi → G/H=0 → 0< n.secondDenominator → min 0 b≤ S) →
    (0 < G → 0 < n.leading + 2 * G - w - r → 0 < G + n.firstDenominator - n.crossPolynomial →
      b = 0 ∧ ∃ ν : ℤ, 0 < ν ∧
        4 * min (n.leading + 2 * G - w - r) (G + n.firstDenominator - n.crossPolynomial) ≤ H * ν ∧
        H * (ν - ν % 2) ≤ Λ ∧ ν - 2 ≤ h ∧ (4 ≤ ν → 3 ≤ h) ∧
        FifthJet.Local branch (G/H) b ν (Λ/H) V ∧ FifthJet.Trial.HigherE45 k (G/H) b ν S) →
    0 ≤ P.score K r w G e c Λ (H*h) (H*V) n.secondDenominator v δ bc (if 0< G then e else 0) (H*S) := by
  intro H r w δ v G K e hGdiv hzdiv hc hb hL hL0 hh hh0 hh4 hh1 hp old pole fresh strong hnear
  let spec := specE45 k
  let τ := S
  have eq : P.score K r w G e c Λ (H*h) (H*V) n.secondDenominator v δ bc
      (if 0< G then e else 0) (H*S) = P.localPrice K r w G e c Λ (H*h) (H*τ)
      n.secondDenominator v δ bc (if 0< G then e else 0) := by
    unfold Weight.score Weight.localPrice τ
    rw [pzero]
    ring
  rw [eq]
  have step (ν : ℤ) (_ : FifthJet.Local branch (G/H) b ν (Λ/H) V)
      (w0 : FifthJet.Trial.HigherE45 k (G/H) b ν S) : Info spec (G/H) b ν τ n.secondDenominator := by
    unfold spec τ
    cases k with
    | psi => exact psiInfoE45 w0 (strong rfl)
    | aux => exact auxInfoE45 w0
    | skip => exact skipInfo w0.1
  have lp := step 0 old fresh
  obtain ⟨hH,h16,_,_⟩ := H_properties j hj
  obtain ⟨hc0,hGcase,hG2⟩ := charge_properties H G c hH pr.second_numerator_nonneg hGdiv hc
  obtain ⟨hr,_,hK,hs,hshift,he1,hi,hv,hv1,src⟩ := wall1_basic pr
  have he : e=0 ∨ e=1 := pr.second_source_simple
  have hi' : 0 ≤ δ := by clear * - hi; omega
  have hz : 0 ≤ n.secondDenominator := pr.second_denominator_nonneg
  have hX : -2*H ≤ H*h := by nlinarith only [hH,hh]
  have hr0 : 0 ≤ r := by
    by_cases h : n.secondNumerator = 0
    · exact (wall1_caseA_bounds pr h).2.1
    have hgp : 0 < n.secondNumerator := by have := pr.second_numerator_nonneg; clear * - this h; omega
    by_cases hd : n.secondNumerator ≤ n.crossPolynomial
    · have := (wall1_caseB_ge pr hgp hd).2.1
      clear * - this hgp hi; omega
    exact (wall1_caseB_lt pr hgp (lt_of_not_ge hd)).2.2.1
  have hv' : v + δ ≤ 1 := by
    by_cases h : v=1
    · have := (hv1 h).1; clear * - this h; omega
    clear * - h hv hi; omega
  have q : Point6435 K r w e v δ n.leading H G c Λ (H*h) :=
    ⟨hH,hc0,hL,hX,by clear * - he; omega,hi',by clear * - hv hv'; omega,hr0,pr.leading_nonneg,hK,hs,
      fun h => ⟨(hv1 h).2.1,(hv1 h).2.2.1,(hv1 h).2.2.2.1⟩,
      fun h => by
        rcases he with h'|h'
        · rw [h']; exact hr0
        rw [h']; exact he1 h h',
      by unfold r e; clear * - hj; omega⟩
  have so' : 4*v-3*δ+bc ≤ 2*K-w := by
    unfold v δ K w
    linarith only [so,pr.S_eq,pr.det_eq]
  rcases hGcase with h0|hg
  · obtain ⟨_,_,src0,hw,hn,hv3⟩ := wall1_caseA_bounds pr h0
    rw [h0] at q lp ⊢
    rw [ite_eq_right (lt_irrefl (0:ℤ))]
    have zz := zeroCost (K-r+w) hH hz hzdiv
      (by linarith only [hb]) hL0 (hh0 h0) (hp h0) lp
    have mod16 : H%16=0 := Int.emod_eq_zero_of_dvd h16
    have src3 : v=1 → e=0 := by
      intro hx
      have hY := threeSource pr hx
      change n.secondNumerator = 0 at h0
      rw [h0] at hY
      simpa [e] using hY
    exact val.zero q range bc0 bci so' src0 hz hsp mod16 hw (zero_gap43 pr h0) hn (fun h => ⟨src3 h,hv3 h⟩) zz
  have gp : 0 < G := by clear * - hH hg; omega
  have zz : n.secondDenominator=0 := by rcases pr.coprime_second with h|h <;> clear * - h gp <;> omega
  have hgh : H ≤ G := by clear * - hH hg; omega
  have hm := charge37 hH hGdiv hc hgh
  rw [ite_eq_left gp]
  have he' := src gp
  have ve44 : v=1 → e=1 := by
    intro hx
    have hY := threeSource pr hx
    change 0< n.secondNumerator at gp
    rw [ite_eq_left gp] at hY
    exact hY
  have far : w≤ r → (2*G-δ≤ r ∨ 2*G+n.leading≤ w+r) →
      0 ≤ P.localPrice K r w G e c Λ (H*h) (H*τ) n.secondDenominator v δ bc e := by
    intro hw ca
    have py := far_parity6438 (K:=K) (r:=r) (w:=w) hH (by linarith only [hb,zz]) hL0
    exact val.far q range bc0 bci so' he' ve44 hz h16 hgh hw ca py
      (farCost hH (by linarith only [hb,zz]) lp)
  by_cases hcG : n.secondNumerator ≤ n.crossPolynomial
  · obtain ⟨_,h2g,hw⟩ := wall1_caseB_ge pr gp hcG
    exact far hw (Or.inl h2g)
  obtain ⟨_,hθ,_,hLs,hv3⟩ := wall1_caseB_lt pr gp (lt_of_not_ge hcG)
  by_cases hLf : 0 < n.leading+2*G-w-r
  · obtain ⟨hb0,ν,hν,hMin,hΛ,hx,hx4,one,two⟩ := hnear gp hLf hLs
    have hkw : K = r-w := by rw [hb0,zz] at hb; linarith only [hb]
    have h3w : 3*w ≤ 2*r+3*δ-4*v := by
      rcases hv with h|h
      · by_cases hgt : 2*w > r+2*δ
        · linarith only [hshift hgt,hθ,hkw,h]
        linarith only [hgt,hkw,hK,hi',h]
      have := (hv1 h).2.2.1
      linarith only [this,h,hkw,hi']
    have hwit : 4*(n.leading+2*G-w-r) ≤ H*ν ∨ 4*G-2*(r+δ) ≤ H*ν := by
      have := pr.first_denominator_nonneg
      have := pr.source_lower
      rcases min_cases (n.leading+2*G-w-r) (G+n.firstDenominator-n.crossPolynomial) with h|h
      · rw [h.1] at hMin
        exact Or.inl hMin
      rw [h.1] at hMin
      right
      linarith only [pr.source_lower,pr.first_denominator_nonneg,hr,hMin]
    have hhL : 0 ≤ Λ := hL0 (by rw [hb0]; decide)
    have hhX : -H ≤ H*h := by nlinarith only [hH,hh4 (by rw [hb0]; exact dvd_zero 4)]
    have haG : G=H ∨ (G=2*H ∧ c=G) ∨ (3*H≤ G ∧ 2*G≤3*c) := by
      rcases hm with hs'|hs'|hs'|hs'
      · exact .inl hs'
      · exact .inr (.inl hs')
      · exact .inr (.inr ⟨le_of_eq hs'.1.symm,hs'.2⟩)
      · exact .inr (.inr ⟨by clear * - hs' hH; omega, by clear * - hs' hH; omega⟩)
    have nw := nearCost hH hGdiv hg (step ν one two) hb0 hν hwit hΛ hx hx4
    have src3 : v=1 → e=1 := by
      intro hx
      have hY := threeSource pr hx
      change 0< n.secondNumerator at gp
      rw [ite_eq_left gp] at hY
      exact hY
    exact val.near q range bc0 bci so' he' hz haG hkw h3w ⟨h16,fun h => ⟨hv3 h,src3 h⟩⟩ hhL hhX nw
  by_cases hw : w ≤ r
  · exact far hw (Or.inr (by clear * - hLf; omega))
  obtain ⟨_,_,_,_,hcase⟩ := wall1_caseC_dichotomy pr (by clear * - hH hgh; omega) (lt_of_not_ge hw)
  rcases hcase with ⟨hwr,_,h2r,_,h5,_⟩|bad
  · have ht : H*b = 4*(K-r+w) := by linarith only [zz,hb]
    have hw' : r < w := lt_of_not_ge hw
    have ht0 : 0 ≤ K-r+w := by clear * - hw' hK hi; omega
    have tm := costMainMult37 hH ht hL0 hh4
    have m2 : 2*H≤ G → spec.rest*H ≤ H*τ := by
      intro mg
      have mt : 2 ≤ G/H := (Int.le_ediv_iff_mul_le (by clear * - hH; omega : 0< H)).mpr mg
      have bt : 0 ≤ b := by by_contra! h'; nlinarith only [ht,ht0,h',hH]
      nlinarith only [lp.mult mt bt,hH]
    have ch : G-H ≤ c := by
      have m0 : (G/H)%2≤1 := by clear * - hH; omega
      nlinarith only [hc,hH,m0]
    have hm' : G=H ∨ (G=2*H ∧ c=G) ∨ (G=3*H ∧ 2*G≤3*c) ∨ (4*H≤ G ∧ 4*H≤ c ∧ G-H≤ c) := by
      rcases hm with hs'|hs'|hs'|hs'
      · exact .inl hs'
      · exact .inr (.inl hs')
      · exact .inr (.inr (.inl hs'))
      · exact .inr (.inr (.inr ⟨hs'.1,charge4 hH hGdiv hc hs'.1,ch⟩))
    exact val.main q range bc0 bci so' he' ve44 hz hm' hw' hwr h2r h5 m2 (fun _ => tm.1)
      (fun _ => tm.2.imp (fun le => ⟨le,bucket15 hH ht le⟩) id)
      (fun hq => mainCost hH ht ht0 hL0 hh4 (hh1 hq) lp hq)
  exact False.elim (hLf bad.2.2.2.2.2.1)

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end UnitOfJEApply45

-- Source unit EBook45.lean
section UnitOfEBook45
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 28000000
set_option maxRecDepth 8000

structure PriceBookE45 : Prop where
  PE48High32MidR0 : ValidED47 32 3 (dSpec47 3) ⟨341045,400256,270999,170353,672412,79669,8254,8439,0,0,885495,1941720,970710,1413413,1336⟩
  PE48High32BigR0 : ValidED47 32 3 (dSpec47 3) ⟨334387,406814,256829,151356,741000,25086,0,6196,0,0,1038635,1495732,754531,0,1582⟩
  PE48High64MidR0 : ValidED47 64 2 (dSpec47 2) ⟨338821,402480,272116,154124,709664,60357,0,9000,0,0,1109867,1336132,699134,839878,1516⟩
  PE48High64BigR0 : ValidED47 64 2 (dSpec47 2) ⟨1166622,1303679,861164,526473,2470000,130036,0,36791,0,0,2951650,5832150,2596149,0,4956⟩
  PE48High128MidR0 : ValidED47 128 3 (dSpec47 3) ⟨33108,40995,27039,15398,74100,5623,33,162,0,0,95907,133353,52999,89249,176⟩
  PE48High128MidR1 : ValidED47 128 3 (dSpec47 3) ⟨33092,41109,27057,15275,74100,5557,0,129,0,0,148200,193758,96833,130580,178⟩
  PE48High128MidR2 : ValidED47 128 3 (dSpec47 3) ⟨1104368,1366233,898158,517212,2433763,187071,2653,4607,0,0,2951650,5664524,3193923,2915414,5871⟩
  PE48High128BigR0 : ValidED47 128 3 (dSpec47 3) ⟨3311518,4098783,2648968,1533736,7410000,444415,0,15571,0,0,10965549,13311590,6971917,0,17705⟩
  PE48High256OneR0 : ValidED47 256 3 (dSpec47 3) ⟨329470,411731,269700,153369,741000,54182,0,323,0,0,1111004,1352880,717783,882931,1816⟩
  PE48High256TwoR0 : ValidED47 256 3 (dSpec47 3) ⟨32986,41147,26967,15333,74100,5416,0,50,0,0,111098,134287,69165,83111,181⟩
  PE48High256ThreeR0 : ValidED47 256 3 (dSpec47 3) ⟨32980,41137,26961,15346,74100,5413,2,49,0,0,111098,134269,68742,82690,181⟩
  PE48High256FourR0 : ValidED47 256 3 (dSpec47 3) ⟨32980,41137,26961,15346,74100,5413,2,49,0,0,111098,134269,68742,82690,181⟩
  PE48High256FiveR0 : ValidED47 256 3 (dSpec47 3) ⟨1098206,1371995,887558,515222,2470000,163010,1466,347,0,0,3512413,4981639,2511438,0,6053⟩
  PE48High256BigR0 : ValidED47 256 3 (dSpec47 3) ⟨329482,411619,266267,154546,741000,48903,440,104,0,0,1053724,1495632,754531,0,1816⟩
  PE48High512OneR0 : ValidED47 (-512) 3 (dSpec47 3) ⟨110691,136610,89149,51720,247000,17600,225,264,0,0,398754,451288,235539,494000,598⟩
  PE48High512TwoR0 : ValidED47 (-512) 3 (dSpec47 3) ⟨110691,136610,89149,51720,247000,17600,225,264,0,0,388611,454829,236257,494000,598⟩
  PE48High1024OneR0 : ValidED47 1024 3 (dSpec47 3) ⟨33114,41087,26814,15348,74100,5193,0,43,0,0,111115,136467,72899,88322,182⟩
  PE48High512BigR0 : ValidED47 0 3 (dSpec47 3) ⟨330519,410782,267018,153827,741000,50167,35,364,0,0,1070709,1484318,743017,0,1819⟩
  ED47Aux32Mid : Valid43 32 auxSpecE45 ⟨6183,6183,1459,5903,12350,3299,489,0,0,1584,14758,32373,16178,23619,264⟩
  ED47Aux32Big : Valid43 32 auxSpecE45 ⟨12352,12352,2071,11699,24700,8113,492,0,0,3894,29516,64718,32357,0,649⟩
  PE48Aux64MidR0 : Valid43 64 auxSpecE45 ⟨123516,123516,25865,117313,201125,77131,6194,0,0,37026,295165,647172,323570,298761,6171⟩
  PE48Aux64BigR0 : Valid43 64 auxSpecE45 ⟨12358,12358,2175,11723,24700,7734,613,0,0,3714,37221,44517,23573,0,619⟩
  PE48Aux128MidR0 : Valid43 128 auxSpecE45 ⟨123516,123516,24038,117363,247000,76503,6395,0,0,36726,367032,442913,227111,278231,6121⟩
  PE48Aux128BigR0 : Valid43 128 auxSpecE45 ⟨123516,123516,22380,117355,247000,76604,6362,0,0,36774,367032,442913,227111,0,6129⟩
  PE48Aux256OneR0 : Valid43 256 auxSpecE45 ⟨123439,123594,24160,117306,247000,76256,6454,0,0,36606,295165,647172,323570,346268,6101⟩
  PE48Aux256TwoR0 : Valid43 256 auxSpecE45 ⟨37066,37066,7227,35202,74100,22891,1938,0,0,10992,88549,194174,97071,103272,1832⟩
  PE48Aux256ThreeR0 : Valid43 256 auxSpecE45 ⟨123516,123516,23897,117463,247000,75252,6795,0,0,36126,295165,647172,323570,170430,6021⟩
  PE48Aux256FourR0 : Valid43 256 auxSpecE45 ⟨123516,123516,23897,117463,247000,75252,6795,0,0,36126,295165,647172,323570,170430,6021⟩
  PE48Aux256FiveR0 : Valid43 256 auxSpecE45 ⟨123516,123516,23390,117461,247000,75277,6787,0,0,36138,295165,647172,323570,0,6023⟩
  PE48Aux256BigR0 : Valid43 256 auxSpecE45 ⟨37058,37058,7017,35235,74100,22583,2036,0,0,10842,88549,194158,97071,0,1807⟩
  PE48Aux512OneR0 : Valid43 (-512) auxSpecE45 ⟨37066,37066,7170,35227,74100,22581,2037,0,0,0,88549,194174,97071,148200,1807⟩
  PE48Aux512TwoR0 : Valid43 (-512) auxSpecE45 ⟨37066,37066,7170,35227,74100,22581,2037,0,0,0,88549,194174,97071,148200,1807⟩
  PE48Aux1024OneR0 : Valid43 1024 auxSpecE45 ⟨37058,37058,7101,35217,74100,22811,1964,0,0,10950,88549,194158,97071,104049,1825⟩
  ED47Aux512Big : Valid43 0 auxSpecE45 ⟨12352,12352,2331,11739,24700,7613,652,0,0,3654,29516,64718,32357,0,609⟩
  PE48Flat32MidR0 : ValidED47 32 0 (dSpec47 0) ⟨11537,13224,5206,9519,22766,843,1424,168,0,0,29516,64774,32357,47467,40⟩
  ED47Flat32Big : ValidED47 32 0 (dSpec47 0) ⟨11349,13412,6348,7345,24700,483,566,559,0,0,29516,64774,32357,0,41⟩
  ED47Flat64Mid : ValidED47 64 0 (dSpec47 0) ⟨58197,65336,32217,39267,116804,4348,3560,2637,0,0,147582,323602,161785,149907,204⟩
  ED47Flat64Big : ValidED47 64 0 (dSpec47 0) ⟨23090,26371,15323,12485,49400,2079,493,1757,0,0,59033,129488,64714,0,63⟩
  ED47Flat128Mid : ValidED47 128 0 (dSpec47 0) ⟨5825189,6525212,2903838,4194253,10079210,281468,450178,208155,0,0,14758250,32357400,16178500,12487461,21063⟩
  ED47Flat128Big : ValidED47 128 0 (dSpec47 0) ⟨5834678,6515723,2987746,4031326,12350000,288736,388545,244292,0,0,14758250,32357400,16178500,0,20768⟩
  PE48Flat256OneR0 : ValidED47 256 0 (dSpec47 0) ⟨350968,390633,178692,245799,741000,18959,24669,13857,0,0,885495,1853692,882381,1482000,1261⟩
  PE48Flat256TwoR0 : ValidED47 256 0 (dSpec47 0) ⟨350968,390633,178692,245799,741000,18959,24669,13857,0,0,885495,1869489,898178,1482000,1261⟩
  ED47Flat256Three : ValidED47 256 0 (dSpec47 0) ⟨81228,91773,40581,58431,172900,3943,6179,2860,0,0,206615,453098,226499,224042,300⟩
  PE48Flat256FourR0 : ValidED47 256 0 (dSpec47 0) ⟨346574,394459,167238,256876,741000,14127,28985,10670,0,0,885495,1815668,844925,513797,1297⟩
  PE48Flat256FiveR0 : ValidED47 256 0 (dSpec47 0) ⟨346239,394962,165151,257409,741000,12861,29232,10442,0,0,885495,1941620,970710,32338,1301⟩
  ED47Flat256Big : ValidED47 256 0 (dSpec47 0) ⟨57736,65865,27502,42874,123500,2130,4875,1738,0,0,147582,323670,161785,0,217⟩
  PE48Flat512OneR0 : ValidED47 (-512) 0 (dSpec47 0) ⟨1159647,1310554,558616,855364,2470000,48152,95734,36643,0,0,2951650,6055791,2819890,4940001,4317⟩
  ED47Flat512Two : ValidED47 (-512) 0 (dSpec47 0) ⟨58028,65573,27930,42723,123500,2408,4787,1832,0,0,147582,323670,161785,247001,216⟩
  ED47Flat1024One : ValidED47 1024 0 (dSpec47 0) ⟨81273,91728,39601,59139,172900,3458,6406,2711,0,0,206615,453098,226499,224976,303⟩
  PE48Flat512BigR0 : ValidED47 0 0 (dSpec47 0) ⟨347908,393693,169141,252834,741000,13939,27318,11630,0,0,885495,1820007,848696,0,1298⟩

theorem rowE45_of_scores (book : PriceBookE45) (t : Window) (d : FifthJet.Branch) (k : FifthJet.Trial)
    (H degR zDen degK degU degY nLow nOne nThree K c Λ xT V low joint S : ℤ)
    (db dt:ℤ) (dbn:0≤ db) (dtn:0≤ dt)
    (hk : 2*K=degK)
    (hc : 4*c ≤ 4*zDen+degY)
    (hl : Λ ≤ -H)
    (hx : 4*xT ≤ 8*zDen+degY)
    (hv : V ≤ FifthJet.Price d zDen degY)
    (hi : low ≤ nLow)
    (hzz : 0 ≤ zDen)
    (hs41 : 2*S ≤ k.price42 zDen (degY-4*zDen) (8*zDen+2*degK-4*degU-4*degR))
    (h : Retained43 t d k → 0 ≤ (table t d (selected43 t)).score K degU (524288+zDen-degR) (524288+zDen) degY c Λ xT V zDen
      nThree low nOne joint S)
    (skip41 : t≠.h16 → d≠.z → k=.skip → 572*524288-32*zDen+300*degY+1164*nThree+0*nOne ≤ 194*degK+600*degU+444*degR+1312*nLow+0*256)
    (range : t.bound H) (hrange : t=.h512 → H=512 ∨ 1024≤ H)
    (minY : 4*zDen+2*H≤ degY)
    (caps : B6444Jet.Caps47 H zDen degY joint)
    (a0 S2 : ℤ)
    (pair : a0=0 ∨ (a0=(if H=64 then 2 else 3) ∧ S2≤ S-H))
    (cdv : H∣c)
    (hs256 : H=256 → degY=512 → zDen=0 →
      2*S ≤ k.price42 zDen (degY-4*zDen-512) (8*zDen+2*degK-4*degU-4*degR))
    (allD : k=.psi → ∀ (a t' : ℤ) (P : Weight), a=a0 →
      Range43 t' H → (t'= -512 → zDen=0) → P.V=0 →
      ValidED47 t' a (dSpec47 a) P → 0≤ P.A ∧ 0≤ P.B ∧ P.C≤ P.B → 0≤ P.score (K-2*db-dt) (degU-db-dt) (524288+zDen-degR+db)
        (524288+zDen) degY c Λ xT V zDen nThree low nOne joint ((14-a)*S+a*S2))
    (zscore : d=.z → 0≤411*K+578*degU-145*(524288+zDen-degR)-422*(524288+zDen)-299*degY+169*c+60*Λ+21*xT-1184*nThree+2591*low-1296*nOne)
    (all : ∀ (t' : ℤ) (P : Weight), Range43 t' H → (t'= -512 → zDen=0) → P.V=0 →
      Valid43 t' (specE45 k) P → 0≤ P.A ∧ 0≤ P.B ∧ P.C≤ P.B → 0≤ P.score (K-2*db-dt) (degU-db-dt) (524288+zDen-degR+db) (524288+zDen) degY c Λ xT V zDen nThree low nOne joint S) :
    Erows45 degR zDen degK degU degY nLow nOne nThree ∨
    GrowsMove48 db dt degR zDen degK degU degY nLow nOne nThree := by
  have hH : 16≤ H := by
    clear * - range
    cases t <;> simp only [Window.bound] at range <;> omega
  have hzeta : 4*zDen+32 ≤ degY := by linarith only [hH,minY]
  by_cases z : d=.z
  · have amount : 1189089024+1424*zDen+1006*degY+4736*nThree+5184*nOne ≤ 822*degK+2312*degU+580*degR+10364*nLow := by
      linarith only [hk,hc,hl,hx,hi,hH,zscore z]
    exact .inl (.P4316ZOpenm0 (by exact_mod_cast hzeta) (by exact_mod_cast amount))
  by_cases t16 : t=.h16
  · specialize h ⟨z,t16⟩
    subst t
    cases d
    · simp only [selected43,table,Weight.score] at h
      simp only [FifthJet.Price] at hv
      have amount : 580*524288+332*zDen+154*degY+1164*nThree+1324*nOne ≤ 240*degK+516*degU+292*degR+2608*nLow := by
        linarith only [hk,hc,hl,hx,hi,hH,hzz,hv,h]
      exact .inl (.low0 (by exact_mod_cast hzeta) (by exact_mod_cast amount))
    · simp only [selected43,table,Weight.score] at h
      simp only [FifthJet.Price] at hv
      have amount : 568*524288+432*zDen+176*degY+1164*nThree+1324*nOne ≤ 240*degK+508*degU+304*degR+2608*nLow := by
        linarith only [hk,hc,hl,hx,hi,hH,hzz,hv,h]
      exact .inl (.low1 (by exact_mod_cast hzeta) (by exact_mod_cast amount))
    · exact (z rfl).elim
  have h32 : 32≤ H := by
    clear * - range t16
    cases t <;> simp [Window.bound] at range t16 <;> omega
  by_cases ks : k=.skip
  · have amount : 572*524288-32*zDen+300*degY+1164*nThree ≤ 194*degK+600*degU+444*degR+1312*nLow := by linarith only [skip41 t16 z ks]
    have b : 4*zDen+64 ≤ degY := by linarith only [minY,h32]
    exact .inl (.skip (by exact_mod_cast b) (by exact_mod_cast amount))
  have sizes : H=32 ∨ H=64 ∨ H=128 ∨ H=256 ∨ H=512 ∨ 1024≤ H := by
    clear * - range h32 hrange
    cases t <;> simp [Window.bound] at range hrange <;> omega
  have high44 : (H=512 ∨ 1024≤ H) →
      (H=512 ∧ degY=1024 ∧ zDen=0 ∧ joint≤1) ∨
      (H=512 ∧ degY=2048 ∧ zDen=0 ∧ joint≤256) ∨
      (H=1024 ∧ degY=2048 ∧ zDen=0 ∧ joint≤1) ∨ 3072≤ degY := by
    clear * - caps minY hzz
    rintro (hh|hh)
    · have := caps.level512 hh
      omega
    by_cases h : H=1024
    · have := caps.level1024 h
      omega
    have := caps.pow (by omega)
    omega
  cases k
  · rcases pair with hα | ⟨hα,hs2⟩
    · rcases sizes with hh|hh|hh|hh|hg
      · by_cases dy : degY≤15104
        · have cm := caps.level32 hh dy
          have paid0 := allD rfl 0 32 ⟨11537,13224,5206,9519,22766,843,1424,168,0,0,29516,64774,32357,47467,40⟩ hα.symm (by simpa [Range43] using hh) (fun h => by omega) rfl book.PE48Flat32MidR0 (by decide)
          simp only [Weight.score] at paid0
          simp only [FifthJet.Trial.price42] at hs41
          have b0 : 4*zDen+64 ≤ degY := by linarith only [minY,hh]
          have b1 : degY ≤ 15104 := by exact dy
          rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
          · rw [max_eq_left cut] at hs41
            have amount0 : 89337014272+135672*zDen+63491*degY+354192*nThree+388284*nOne ≤ 69222*degK+158688*degU+62472*degR+777288*nLow := by
              linarith only [hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh,cm]
            exact .inl (.e32m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast cut) (by exact_mod_cast amount0))
          · rw [max_eq_right cut] at hs41
            have amount0 : 89337014272+81912*zDen+63491*degY+354192*nThree+388284*nOne ≤ 82662*degK+131808*degU+35592*degR+777288*nLow := by
              linarith only [hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh,cm]
            exact .inl (.e32m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast cut) (by exact_mod_cast amount0))
        have dy : 15104≤ degY := le_of_not_ge dy
        have paid0 := allD rfl 0 32 ⟨11349,13412,6348,7345,24700,483,566,559,0,0,29516,64774,32357,0,41⟩ hα.symm (by simpa [Range43] using hh) (fun h => by omega) rfl book.ED47Flat32Big (by decide)
        simp only [Weight.score] at paid0
        simp only [FifthJet.Trial.price42] at hs41
        have b0 : 4*zDen+64 ≤ degY := by linarith only [minY,hh]
        have b1 : 15104 ≤ degY := by exact dy
        rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
        · rw [max_eq_left cut] at hs41
          have amount0 : 28716374784+39184*zDen+92018*degY+118064*nThree+129428*nOne ≤ 22698*degK+53648*degU+25392*degR+259096*nLow := by
            linarith only [hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh]
          exact .inl (.e33m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast cut) (by exact_mod_cast amount0))
        · rw [max_eq_right cut] at hs41
          have amount0 : 28716374784+20816*zDen+92018*degY+118064*nThree+129428*nOne ≤ 27290*degK+44464*degU+16208*degR+259096*nLow := by
            linarith only [hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh]
          exact .inl (.e33m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast cut) (by exact_mod_cast amount0))
      · by_cases dy : degY≤8320 ∧ 5*joint≤8192+3*degY
        · obtain ⟨dy,cm⟩ := dy
          have paid0 := allD rfl 0 64 ⟨58197,65336,32217,39267,116804,4348,3560,2637,0,0,147582,323602,161785,149907,204⟩ hα.symm (by simpa [Range43] using hh) (fun h => by omega) rfl book.ED47Flat64Mid (by decide)
          simp only [Weight.score] at paid0
          simp only [FifthJet.Trial.price42] at hs41
          have b0 : 4*zDen+128 ≤ degY := by linarith only [minY,hh]
          have b1 : degY ≤ 8320 := by exact dy
          rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
          · rw [max_eq_left cut] at hs41
            have amount0 : 744656472064+1008760*zDen+359471*degY+2951640*nThree+3235700*nOne ≤ 581970*degK+1306720*degU+644340*degR+6472040*nLow := by
              linarith only [hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh,cm]
            exact .inl (.e34m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast cut) (by exact_mod_cast amount0))
          · rw [max_eq_right cut] at hs41
            have amount0 : 744656472064+551800*zDen+359471*degY+2951640*nThree+3235700*nOne ≤ 696210*degK+1078240*degU+415860*degR+6472040*nLow := by
              linarith only [hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh,cm]
            exact .inl (.e34m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast cut) (by exact_mod_cast amount0))
        have dy : 65536+zDen≤8*degY := (caps.level64_47 hh).resolve_left dy
        have paid0 := allD rfl 0 64 ⟨23090,26371,15323,12485,49400,2079,493,1757,0,0,59033,129488,64714,0,63⟩ hα.symm (by simpa [Range43] using hh) (fun h => by omega) rfl book.ED47Flat64Big (by decide)
        simp only [Weight.score] at paid0
        simp only [FifthJet.Trial.price42] at hs41
        have b0 : 4*zDen+128 ≤ degY := by linarith only [minY,hh]
        have b1 : 65536+zDen ≤ 8*degY := by exact dy
        rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
        · rw [max_eq_left cut] at hs41
          have amount0 : 58317729024+74748*zDen+184944*degY+236132*nThree+258856*nOne ≤ 46180*degK+105484*degU+61292*degR+517952*nLow := by
            linarith only [hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh]
          exact .inl (.e35m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast cut) (by exact_mod_cast amount0))
        · rw [max_eq_right cut] at hs41
          have amount0 : 58317729024+46524*zDen+184944*degY+236132*nThree+258856*nOne ≤ 53236*degK+91372*degU+47180*degR+517952*nLow := by
            linarith only [hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh]
          exact .inl (.e35m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast cut) (by exact_mod_cast amount0))
      · rcases caps.level128_46 hh with ⟨dy,cm⟩|dy
        · have paid0 := allD rfl 0 128 ⟨5825189,6525212,2903838,4194253,10079210,281468,450178,208155,0,0,14758250,32357400,16178500,12487461,21063⟩ hα.symm (by simpa [Range43] using hh) (fun h => by omega) rfl book.ED47Flat128Mid (by decide)
          simp only [Weight.score] at paid0
          simp only [FifthJet.Trial.price42] at hs41
          have b0 : 4*zDen+256 ≤ degY := by linarith only [minY,hh]
          have b1 : degY ≤ 4352 := by exact dy
          rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
          · rw [max_eq_left cut] at hs41
            have amount0 : 1486452779504800+2088314000*zDen+740798904*degY+5903300000*nThree+6471400000*nOne ≤ 1165037800*degK+2610084800*degU+1161535200*degR+12942960000*nLow := by
              linarith only [hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh,cm]
            exact .inl (.e36m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast cut) (by exact_mod_cast amount0))
          · rw [max_eq_right cut] at hs41
            have amount0 : 1486452779504800+1144691600*zDen+740798904*degY+5903300000*nThree+6471400000*nOne ≤ 1400943400*degK+2138273600*degU+689724000*degR+12942960000*nLow := by
              linarith only [hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh,cm]
            exact .inl (.e36m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast cut) (by exact_mod_cast amount0))
        · have paid0 := allD rfl 0 128 ⟨5834678,6515723,2987746,4031326,12350000,288736,388545,244292,0,0,14758250,32357400,16178500,0,20768⟩ hα.symm (by simpa [Range43] using hh) (fun h => by omega) rfl book.ED47Flat128Big (by decide)
          simp only [Weight.score] at paid0
          simp only [FifthJet.Trial.price42] at hs41
          have b0 : 4*zDen+256 ≤ degY := by linarith only [minY,hh]
          have b1 : 4608 ≤ degY := by exact dy
          rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
          · rw [max_eq_left cut] at hs41
            have amount0 : 14720259817984+20314976*zDen+45959452*degY+59033000*nThree+64714000*nOne ≤ 11669356*degK+26062892*degU+11950984*degR+129429600*nLow := by
              linarith only [hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh]
            exact .inl (.e37m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast cut) (by exact_mod_cast amount0))
          · rw [max_eq_right cut] at hs41
            have amount0 : 14720259817984+11010912*zDen+45959452*degY+59033000*nThree+64714000*nOne ≤ 13995372*degK+21410860*degU+7298952*degR+129429600*nLow := by
              linarith only [hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh]
            exact .inl (.e37m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast cut) (by exact_mod_cast amount0))
      · rcases caps.level256 hh with ⟨dy,zz,cm⟩|⟨dy,zz,cm⟩|⟨dy,zz,cm⟩|⟨dy,cm⟩|⟨dy,zz,cm⟩|dy
        · have paid0 := allD rfl 0 256 ⟨350968,390633,178692,245799,741000,18959,24669,13857,0,0,885495,1853692,882381,1482000,1261⟩ hα.symm (by simpa [Range43] using hh) (fun h => by omega) rfl book.PE48Flat256OneR0 (by decide)
          have hs41 := hs256 hh dy zz
          have hc : 4*c≤4*zDen+degY-512 := by
            clear * - cdv hh dy zz hc
            rw [hh] at cdv
            omega
          simp only [Weight.score] at paid0
          simp only [FifthJet.Trial.price42] at hs41
          have b0 : 4*zDen+512 ≤ degY := by linarith only [minY,hh]
          have b1 : degY=512 := by exact dy
          have b2 : zDen=0 := by exact zz
          rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
          · rw [max_eq_left cut] at hs41
            have amount0 : 890341578176+1228808*zDen+2754644*degY+3541980*nThree+3529524*nOne ≤ 701936*degK+1562532*degU+714768*degR+7414768*nLow := by
              linarith only [hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh,cm]
            exact .inl (.e38m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast cut) (by exact_mod_cast amount0))
          · rw [max_eq_right cut] at hs41
            have amount0 : 890341578176+663880*zDen+2754644*degY+3541980*nThree+3529524*nOne ≤ 843168*degK+1280068*degU+432304*degR+7414768*nLow := by
              linarith only [hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh,cm]
            exact .inl (.e38m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast cut) (by exact_mod_cast amount0))
        · have paid0 := allD rfl 0 256 ⟨350968,390633,178692,245799,741000,18959,24669,13857,0,0,885495,1869489,898178,1482000,1261⟩ hα.symm (by simpa [Range43] using hh) (fun h => by omega) rfl book.PE48Flat256TwoR0 (by decide)
          simp only [Weight.score] at paid0
          simp only [FifthJet.Trial.price42] at hs41
          have b0 : 4*zDen+512 ≤ degY := by linarith only [minY,hh]
          have b1 : degY=1024 := by exact dy
          have b2 : zDen=0 := by exact zz
          rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
          · rw [max_eq_left cut] at hs41
            have amount0 : 889488626688+1228808*zDen+2754644*degY+3541980*nThree+3592712*nOne ≤ 701936*degK+1562532*degU+714768*degR+7477956*nLow := by
              linarith only [hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh,cm]
            exact .inl (.e39m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast cut) (by exact_mod_cast amount0))
          · rw [max_eq_right cut] at hs41
            have amount0 : 889488626688+663880*zDen+2754644*degY+3541980*nThree+3592712*nOne ≤ 843168*degK+1280068*degU+432304*degR+7477956*nLow := by
              linarith only [hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh,cm]
            exact .inl (.e39m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast cut) (by exact_mod_cast amount0))
        · have paid0 := allD rfl 0 256 ⟨81228,91773,40581,58431,172900,3943,6179,2860,0,0,206615,453098,226499,224042,300⟩ hα.symm (by simpa [Range43] using hh) (fun h => by omega) rfl book.ED47Flat256Three (by decide)
          simp only [Weight.score] at paid0
          simp only [FifthJet.Trial.price42] at hs41
          have b0 : 4*zDen+512 ≤ degY := by linarith only [minY,hh]
          have b1 : degY=1536 := by exact dy
          have b2 : zDen=256 := by exact zz
          rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
          · rw [max_eq_left cut] at hs41
            have amount0 : 207219380480+290196*zDen+642797*degY+826460*nThree+905996*nOne ≤ 162456*degK+367092*degU+162324*degR+1812392*nLow := by
              linarith only [hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh,cm]
            exact .inl (.e40m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast cut) (by exact_mod_cast amount0))
          · rw [max_eq_right cut] at hs41
            have amount0 : 207219380480+155796*zDen+642797*degY+826460*nThree+905996*nOne ≤ 196056*degK+299892*degU+95124*degR+1812392*nLow := by
              linarith only [hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh,cm]
            exact .inl (.e40m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast cut) (by exact_mod_cast amount0))
        · have paid0 := allD rfl 0 256 ⟨346574,394459,167238,256876,741000,14127,28985,10670,0,0,885495,1815668,844925,513797,1297⟩ hα.symm (by simpa [Range43] using hh) (fun h => by omega) rfl book.PE48Flat256FourR0 (by decide)
          simp only [Weight.score] at paid0
          simp only [FifthJet.Trial.price42] at hs41
          have b0 : 4*zDen+512 ≤ degY := by linarith only [minY,hh]
          have b1 : degY=2048 := by exact dy
          rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
          · rw [max_eq_left cut] at hs41
            have amount0 : 887652638528+1264060*zDen+2757623*degY+3541980*nThree+3379700*nOne ≤ 693148*degK+1577836*degU+668952*degR+7262672*nLow := by
              linarith only [hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh,cm]
            exact .inl (.e41m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast cut) (by exact_mod_cast amount0))
          · rw [max_eq_right cut] at hs41
            have amount0 : 887652638528+683004*zDen+2757623*degY+3541980*nThree+3379700*nOne ≤ 838412*degK+1287308*degU+378424*degR+7262672*nLow := by
              linarith only [hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh,cm]
            exact .inl (.e41m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast cut) (by exact_mod_cast amount0))
        · have paid0 := allD rfl 0 256 ⟨346239,394962,165151,257409,741000,12861,29232,10442,0,0,885495,1941620,970710,32338,1301⟩ hα.symm (by simpa [Range43] using hh) (fun h => by omega) rfl book.PE48Flat256FiveR0 (by decide)
          simp only [Weight.score] at paid0
          simp only [FifthJet.Trial.price42] at hs41
          have b0 : 4*zDen+512 ≤ degY := by linarith only [minY,hh]
          have b1 : degY=2560 := by exact dy
          have b2 : zDen=512 := by exact zz
          rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
          · rw [max_eq_left cut] at hs41
            have amount0 : 885995519488+1263836*zDen+2758557*degY+3541980*nThree+3882840*nOne ≤ 692478*degK+1579848*degU+660604*degR+7766480*nLow := by
              linarith only [hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh,cm]
            exact .inl (.e42m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast cut) (by exact_mod_cast amount0))
          · rw [max_eq_right cut] at hs41
            have amount0 : 885995519488+680988*zDen+2758557*degY+3541980*nThree+3882840*nOne ≤ 838190*degK+1288424*degU+369180*degR+7766480*nLow := by
              linarith only [hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh,cm]
            exact .inl (.e42m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast cut) (by exact_mod_cast amount0))
        · have paid0 := allD rfl 0 256 ⟨57736,65865,27502,42874,123500,2130,4875,1738,0,0,147582,323670,161785,0,217⟩ hα.symm (by simpa [Range43] using hh) (fun h => by omega) rfl book.ED47Flat256Big (by decide)
          simp only [Weight.score] at paid0
          simp only [FifthJet.Trial.price42] at hs41
          have b0 : 4*zDen+512 ≤ degY := by linarith only [minY,hh]
          have b1 : 3072 ≤ degY := by exact dy
          rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
          · rw [max_eq_left cut] at hs41
            have amount0 : 147594161152+210472*zDen+459752*degY+590328*nThree+647140*nOne ≤ 115472*degK+263460*degU+110008*degR+1294680*nLow := by
              linarith only [hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh]
            exact .inl (.e43m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast cut) (by exact_mod_cast amount0))
          · rw [max_eq_right cut] at hs41
            have amount0 : 147594161152+113256*zDen+459752*degY+590328*nThree+647140*nOne ≤ 139776*degK+214852*degU+61400*degR+1294680*nLow := by
              linarith only [hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh]
            exact .inl (.e43m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast cut) (by exact_mod_cast amount0))
      · rcases high44 hg with ⟨hh,dy,zz,cm⟩|⟨hh,dy,zz,cm⟩|⟨hh,dy,zz,cm⟩|dy
        · have paid0 := allD rfl 0 (-512) ⟨1159647,1310554,558616,855364,2470000,48152,95734,36643,0,0,2951650,6055791,2819890,4940001,4317⟩ hα.symm (by simpa [Range43] using hh) (fun _ => zz) rfl book.PE48Flat512OneR0 (by decide)
          simp only [Weight.score] at paid0
          simp only [FifthJet.Trial.price42] at hs41
          have b0 : 4*zDen+1024 ≤ degY := by linarith only [minY,hh]
          have b1 : degY=1024 := by exact dy
          have b2 : zDen=0 := by exact zz
          rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
          · rw [max_eq_left cut] at hs41
            have amount0 : 2965507288188+4203160*zDen+9190825*degY+11806600*nThree+11279560*nOne ≤ 2319294*degK+5242216*degU+2234464*degR+24223164*nLow := by
              linarith only [hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh,cm]
            exact .inl (.e44m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast cut) (by exact_mod_cast amount0))
          · rw [max_eq_right cut] at hs41
            have amount0 : 2965507288188+2269144*zDen+9190825*degY+11806600*nThree+11279560*nOne ≤ 2802798*degK+4275208*degU+1267456*degR+24223164*nLow := by
              linarith only [hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh,cm]
            exact .inl (.e44m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast cut) (by exact_mod_cast amount0))
        · have paid0 := allD rfl 0 (-512) ⟨58028,65573,27930,42723,123500,2408,4787,1832,0,0,147582,323670,161785,247001,216⟩ hα.symm (by simpa [Range43] using hh) (fun _ => zz) rfl book.ED47Flat512Two (by decide)
          simp only [Weight.score] at paid0
          simp only [FifthJet.Trial.price42] at hs41
          have b0 : 4*zDen+1024 ≤ degY := by linarith only [minY,hh]
          have b1 : degY=2048 := by exact dy
          have b2 : zDen=0 := by exact zz
          rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
          · rw [max_eq_left cut] at hs41
            have amount0 : 147926955008+209940*zDen+459520*degY+590328*nThree+647140*nOne ≤ 116056*degK+262292*degU+111720*degR+1294680*nLow := by
              linarith only [hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh,cm]
            exact .inl (.e45m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast cut) (by exact_mod_cast amount0))
          · rw [max_eq_right cut] at hs41
            have amount0 : 147926955008+113172*zDen+459520*degY+590328*nThree+647140*nOne ≤ 140248*degK+213908*degU+63336*degR+1294680*nLow := by
              linarith only [hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh,cm]
            exact .inl (.e45m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast cut) (by exact_mod_cast amount0))
        · have paid0 := allD rfl 0 1024 ⟨81273,91728,39601,59139,172900,3458,6406,2711,0,0,206615,453098,226499,224976,303⟩ hα.symm (by simpa [Range43] using hh) (fun h => by omega) rfl book.ED47Flat1024One (by decide)
          simp only [Weight.score] at paid0
          simp only [FifthJet.Trial.price42] at hs41
          have b0 : 4*zDen+2048 ≤ degY := by linarith only [minY,hh]
          have b1 : degY=2048 := by exact dy
          have b2 : zDen=0 := by exact zz
          rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
          · rw [max_eq_left cut] at hs41
            have amount0 : 207098127552+291568*zDen+643011*degY+826460*nThree+905996*nOne ≤ 162546*degK+366912*degU+158404*degR+1812392*nLow := by
              linarith only [hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh,cm]
            exact .inl (.e46m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast cut) (by exact_mod_cast amount0))
          · rw [max_eq_right cut] at hs41
            have amount0 : 207098127552+155824*zDen+643011*degY+826460*nThree+905996*nOne ≤ 196482*degK+299040*degU+90532*degR+1812392*nLow := by
              linarith only [hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh,cm]
            exact .inl (.e46m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast cut) (by exact_mod_cast amount0))
        · have hh : 512≤ H := by clear * - hg;omega
          have paid0 := allD rfl 0 0 ⟨347908,393693,169141,252834,741000,13939,27318,11630,0,0,885495,1820007,848696,0,1298⟩ hα.symm (by simpa [Range43] using hg) (fun h => by omega) rfl book.PE48Flat512BigR0 (by decide)
          simp only [Weight.score] at paid0
          simp only [FifthJet.Trial.price42] at hs41
          have b0 : 4*zDen+1024 ≤ degY := by linarith only [minY,hh]
          have b1 : 3072 ≤ degY := by exact dy
          rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
          · rw [max_eq_left cut] at hs41
            have amount0 : 885001662464+1248352*zDen+2756711*degY+3541980*nThree+3394784*nOne ≤ 695816*degK+1574772*degU+676564*degR+7280028*nLow := by
              linarith only [hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh]
            exact .inl (.e47m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast cut) (by exact_mod_cast amount0))
          · rw [max_eq_right cut] at hs41
            have amount0 : 885001662464+666848*zDen+2756711*degY+3541980*nThree+3394784*nOne ≤ 841192*degK+1284020*degU+385812*degR+7280028*nLow := by
              linarith only [hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh]
            exact .inl (.e47m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast cut) (by exact_mod_cast amount0))
    · rcases sizes with hh|hh|hh|hh|hg
      · by_cases dy : degY≤15104
        · have cm := caps.level32 hh dy
          have paid0 := allD rfl 3 32 ⟨341045,400256,270999,170353,672412,79669,8254,8439,0,0,885495,1941720,970710,1413413,1336⟩ (by clear * - hh hα; split at hα <;> omega) (by simpa [Range43] using hh) (fun h => by omega) rfl book.PE48High32MidR0 (by decide)
          simp only [Weight.score] at paid0
          simp only [FifthJet.Trial.price42] at hs41
          have b0 : 4*zDen+64 ≤ degY := by linarith only [minY,hh]
          have b1 : degY ≤ 15104 := by exact dy
          rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
          · rw [max_eq_left cut] at hs41
            have amount0 : 2678332623104+3239868*zDen+1589848*degY+10625940*nThree+11648520*nOne ≤ 2046270*degK+4803072*degU+3251988*degR+23300640*nLow := by
              linarith only [hs2,hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh,cm]
            exact .inl (.e0m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast cut) (by exact_mod_cast amount0))
          · rw [max_eq_right cut] at hs41
            have amount0 : 2678332623104+1444284*zDen+1589848*degY+10625940*nThree+11648520*nOne ≤ 2495166*degK+3905280*degU+2354196*degR+23300640*nLow := by
              linarith only [hs2,hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh,cm]
            exact .inl (.e0m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast cut) (by exact_mod_cast amount0))
        have dy : 15104≤ degY := le_of_not_ge dy
        have paid0 := allD rfl 3 32 ⟨334387,406814,256829,151356,741000,25086,0,6196,0,0,1038635,1495732,754531,0,1582⟩ (by clear * - hh hα; split at hα <;> omega) (by simpa [Range43] using hh) (fun h => by omega) rfl book.PE48High32BigR0 (by decide)
        simp only [Weight.score] at paid0
        simp only [FifthJet.Trial.price42] at hs41
        have b0 : 4*zDen+64 ≤ degY := by linarith only [minY,hh]
        have b1 : 15104 ≤ degY := by exact dy
        rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
        · rw [max_eq_left cut] at hs41
          have amount0 : 856026596608+1128460*zDen+2711238*degY+4154540*nThree+3018124*nOne ≤ 668774*(degK-4*db-2*dt)+1627256*(degU-db-dt)+1027316*(degR-db)+5982928*nLow := by
            linarith only [hs2,hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh]
          exact .inr (.pee1m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast cut) (by exact_mod_cast amount0))
        · rw [max_eq_right cut] at hs41
          have amount0 : 856026596608+419724*zDen+2711238*degY+4154540*nThree+3018124*nOne ≤ 845958*(degK-4*db-2*dt)+1272888*(degU-db-dt)+672948*(degR-db)+5982928*nLow := by
            linarith only [hs2,hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh]
          exact .inr (.pee1m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast cut) (by exact_mod_cast amount0))
      · by_cases dy : degY≤8320 ∧ 5*joint≤8192+3*degY
        · obtain ⟨dy,cm⟩ := dy
          have paid0 := allD rfl 2 64 ⟨338821,402480,272116,154124,709664,60357,0,9000,0,0,1109867,1336132,699134,839878,1516⟩ (by clear * - hh hα; split at hα <;> omega) (by simpa [Range43] using hh) (fun h => by omega) rfl book.PE48High64MidR0 (by decide)
          simp only [Weight.score] at paid0
          simp only [FifthJet.Trial.price42] at hs41
          have b0 : 4*zDen+128 ≤ degY := by linarith only [minY,hh]
          have b1 : degY ≤ 8320 := by exact dy
          rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
          · rw [max_eq_left cut] at hs41
            have amount0 : 4441933101056+5259740*zDen+2706759*degY+22197340*nThree+13982680*nOne ≤ 3388210*(degK-4*db-2*dt)+8049600*(degU-db-dt)+5442320*(degR-db)+26722640*nLow := by
              linarith only [hs2,hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh,cm]
            exact .inr (.pee2m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast cut) (by exact_mod_cast amount0))
          · rw [max_eq_right cut] at hs41
            have amount0 : 4441933101056+1863900*zDen+2706759*degY+22197340*nThree+13982680*nOne ≤ 4237170*(degK-4*db-2*dt)+6351680*(degU-db-dt)+3744400*(degR-db)+26722640*nLow := by
              linarith only [hs2,hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh,cm]
            exact .inr (.pee2m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast cut) (by exact_mod_cast amount0))
        have dy : 65536+zDen≤8*degY := (caps.level64_47 hh).resolve_left dy
        have paid0 := allD rfl 2 64 ⟨1166622,1303679,861164,526473,2470000,130036,0,36791,0,0,2951650,5832150,2596149,0,4956⟩ (by clear * - hh hα; split at hα <;> omega) (by simpa [Range43] using hh) (fun h => by omega) rfl book.PE48High64BigR0 (by decide)
        simp only [Weight.score] at paid0
        simp only [FifthJet.Trial.price42] at hs41
        have b0 : 4*zDen+128 ≤ degY := by linarith only [minY,hh]
        have b1 : 65536+zDen ≤ 8*degY := by exact dy
        rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
        · rw [max_eq_left cut] at hs41
          have amount0 : 2910088247296+3625932*zDen+9019333*degY+11806600*nThree+10384596*nOne ≤ 2333244*degK+5214716*degU+3444656*degR+23328600*nLow := by
            linarith only [hs2,hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh]
          exact .inl (.e3m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast cut) (by exact_mod_cast amount0))
        · rw [max_eq_right cut] at hs41
          have amount0 : 2910088247296+1405644*zDen+9019333*degY+11806600*nThree+10384596*nOne ≤ 2888316*degK+4104572*degU+2334512*degR+23328600*nLow := by
            linarith only [hs2,hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh]
          exact .inl (.e3m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast cut) (by exact_mod_cast amount0))
      · rcases caps.level128_46 hh with ⟨dy,cm⟩|dy
        · have paid0 := allD rfl 3 128 ⟨33108,40995,27039,15398,74100,5623,33,162,0,0,95907,133353,52999,89249,176⟩ (by clear * - hh hα; split at hα <;> omega) (by simpa [Range43] using hh) (fun h => by omega) rfl book.PE48High128MidR0 (by decide)
          have paid1 := allD rfl 3 128 ⟨33092,41109,27057,15275,74100,5557,0,129,0,0,148200,193758,96833,130580,178⟩ (by clear * - hh hα; split at hα <;> omega) (by simpa [Range43] using hh) (fun h => by omega) rfl book.PE48High128MidR1 (by decide)
          have paid2 := allD rfl 3 128 ⟨1104368,1366233,898158,517212,2433763,187071,2653,4607,0,0,2951650,5664524,3193923,2915414,5871⟩ (by clear * - hh hα; split at hα <;> omega) (by simpa [Range43] using hh) (fun h => by omega) rfl book.PE48High128MidR2 (by decide)
          simp only [Weight.score] at paid0 paid1 paid2
          simp only [FifthJet.Trial.price42] at hs41
          have b0 : 4*zDen+256 ≤ degY := by linarith only [minY,hh]
          have b1 : degY ≤ 4352 := by exact dy
          rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
          · rw [max_eq_left cut] at hs41
            have amount0 : 8884361837600+10653600*zDen+5534736*degY+38362800*nThree+21199600*nOne ≤ 6621600*(degK-4*db-2*dt)+16398000*(degU-db-dt)+10815600*(degR-db)+53341200*nLow := by
              linarith only [hs2,hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh,cm]
            have amount1 : 8855231427200+10619600*zDen-4237480*degY+59280000*nThree+38733200*nOne ≤ 6618400*(degK-4*db-2*dt)+16443600*(degU-db-dt)+10822800*(degR-db)+77503200*nLow := by
              linarith only [hs2,hk,hc,hl,hx,hi,paid1,dbn,dtn,hs41,hh,cm]
            have amount2 : 296324189035200+356123600*zDen+184105696*degY+1180660000*nThree+1277569200*nOne ≤ 220873600*(degK-4*db-2*dt)+546493200*(degU-db-dt)+359263200*(degR-db)+2265809600*nLow := by
              linarith only [hs2,hk,hc,hl,hx,hi,paid2,dbn,dtn,hs41,hh,cm]
            exact .inr (.pee4m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast cut) (by exact_mod_cast amount0) (by exact_mod_cast amount1) (by exact_mod_cast amount2))
          · rw [max_eq_right cut] at hs41
            have amount0 : 8884361837600+2768800*zDen+5534736*degY+38362800*nThree+21199600*nOne ≤ 8592800*(degK-4*db-2*dt)+12455600*(degU-db-dt)+6873200*(degR-db)+53341200*nLow := by
              linarith only [hs2,hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh,cm]
            have amount1 : 8855231427200+2645200*zDen-4237480*degY+59280000*nThree+38733200*nOne ≤ 8612000*(degK-4*db-2*dt)+12456400*(degU-db-dt)+6835600*(degR-db)+77503200*nLow := by
              linarith only [hs2,hk,hc,hl,hx,hi,paid1,dbn,dtn,hs41,hh,cm]
            have amount2 : 296324189035200+93102800*zDen+184105696*degY+1180660000*nThree+1277569200*nOne ≤ 286628800*(degK-4*db-2*dt)+414982800*(degU-db-dt)+227752800*(degR-db)+2265809600*nLow := by
              linarith only [hs2,hk,hc,hl,hx,hi,paid2,dbn,dtn,hs41,hh,cm]
            exact .inr (.pee4m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast cut) (by exact_mod_cast amount0) (by exact_mod_cast amount1) (by exact_mod_cast amount2))
        · have paid0 := allD rfl 3 128 ⟨3311518,4098783,2648968,1533736,7410000,444415,0,15571,0,0,10965549,13311590,6971917,0,17705⟩ (by clear * - hh hα; split at hα <;> omega) (by simpa [Range43] using hh) (fun h => by omega) rfl book.PE48High128BigR0 (by decide)
          simp only [Weight.score] at paid0
          simp only [FifthJet.Trial.price42] at hs41
          have b0 : 4*zDen+256 ≤ degY := by linarith only [minY,hh]
          have b1 : 4608 ≤ degY := by exact dy
          rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
          · rw [max_eq_left cut] at hs41
            have amount0 : 8771793253888+10862668*zDen+26701314*degY+43862196*nThree+27887668*nOne ≤ 6623036*(degK-4*db-2*dt)+16395132*(degU-db-dt)+10595872*(degR-db)+53246360*nLow := by
              linarith only [hs2,hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh]
            exact .inr (.pee5m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast cut) (by exact_mod_cast amount0))
          · rw [max_eq_right cut] at hs41
            have amount0 : 8771793253888+2930828*zDen+26701314*degY+43862196*nThree+27887668*nOne ≤ 8605996*(degK-4*db-2*dt)+12429212*(degU-db-dt)+6629952*(degR-db)+53246360*nLow := by
              linarith only [hs2,hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh]
            exact .inr (.pee5m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast cut) (by exact_mod_cast amount0))
      · rcases caps.level256 hh with ⟨dy,zz,cm⟩|⟨dy,zz,cm⟩|⟨dy,zz,cm⟩|⟨dy,cm⟩|⟨dy,zz,cm⟩|dy
        · have paid0 := allD rfl 3 256 ⟨329470,411731,269700,153369,741000,54182,0,323,0,0,1111004,1352880,717783,882931,1816⟩ (by clear * - hh hα; split at hα <;> omega) (by simpa [Range43] using hh) (fun h => by omega) rfl book.PE48High256OneR0 (by decide)
          have hs41 := hs256 hh dy zz
          have hc : 4*c≤4*zDen+degY-512 := by
            clear * - cdv hh dy zz hc
            rw [hh] at cdv
            omega
          simp only [Weight.score] at paid0
          simp only [FifthJet.Trial.price42] at hs41
          have b0 : 4*zDen+512 ≤ degY := by linarith only [minY,hh]
          have b1 : degY=512 := by exact dy
          have b2 : zDen=0 := by exact zz
          rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
          · rw [max_eq_left cut] at hs41
            have amount0 : 887399958580+1066180*zDen+2655255*degY+4444016*nThree+2871132*nOne ≤ 658940*(degK-4*db-2*dt)+1646924*(degU-db-dt)+1078800*(degR-db)+5411520*nLow := by
              linarith only [hs2,hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh,cm]
            exact .inr (.pee6m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast cut) (by exact_mod_cast amount0))
          · rw [max_eq_right cut] at hs41
            have amount0 : 887399958580+252612*zDen+2655255*degY+4444016*nThree+2871132*nOne ≤ 862332*(degK-4*db-2*dt)+1240140*(degU-db-dt)+672016*(degR-db)+5411520*nLow := by
              linarith only [hs2,hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh,cm]
            exact .inr (.pee6m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast cut) (by exact_mod_cast amount0))
        · have paid0 := allD rfl 3 256 ⟨32986,41147,26967,15333,74100,5416,0,50,0,0,111098,134287,69165,83111,181⟩ (by clear * - hh hα; split at hα <;> omega) (by simpa [Range43] using hh) (fun h => by omega) rfl book.PE48High256TwoR0 (by decide)
          simp only [Weight.score] at paid0
          simp only [FifthJet.Trial.price42] at hs41
          have b0 : 4*zDen+512 ≤ degY := by linarith only [minY,hh]
          have b1 : degY=1024 := by exact dy
          have b2 : zDen=0 := by exact zz
          rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
          · rw [max_eq_left cut] at hs41
            have amount0 : 88667532800+106592*zDen+265594*degY+444392*nThree+276660*nOne ≤ 65972*(degK-4*db-2*dt)+164588*(degU-db-dt)+107868*(degR-db)+537148*nLow := by
              linarith only [hs2,hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh,cm]
            exact .inr (.pee7m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast cut) (by exact_mod_cast amount0))
          · rw [max_eq_right cut] at hs41
            have amount0 : 88667532800+25504*zDen+265594*degY+444392*nThree+276660*nOne ≤ 86244*(degK-4*db-2*dt)+124044*(degU-db-dt)+67324*(degR-db)+537148*nLow := by
              linarith only [hs2,hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh,cm]
            exact .inr (.pee7m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast cut) (by exact_mod_cast amount0))
        · have paid0 := allD rfl 3 256 ⟨32980,41137,26961,15346,74100,5413,2,49,0,0,111098,134269,68742,82690,181⟩ (by clear * - hh hα; split at hα <;> omega) (by simpa [Range43] using hh) (fun h => by omega) rfl book.PE48High256ThreeR0 (by decide)
          simp only [Weight.score] at paid0
          simp only [FifthJet.Trial.price42] at hs41
          have b0 : 4*zDen+512 ≤ degY := by linarith only [minY,hh]
          have b1 : degY=1536 := by exact dy
          have b2 : zDen=256 := by exact zz
          rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
          · rw [max_eq_left cut] at hs41
            have amount0 : 88566002944+106640*zDen+265598*degY+444392*nThree+274968*nOne ≤ 65960*(degK-4*db-2*dt)+164548*(degU-db-dt)+107844*(degR-db)+537076*nLow := by
              linarith only [hs2,hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh,cm]
            exact .inr (.pee8m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast cut) (by exact_mod_cast amount0))
          · rw [max_eq_right cut] at hs41
            have amount0 : 88566002944+25552*zDen+265598*degY+444392*nThree+274968*nOne ≤ 86232*(degK-4*db-2*dt)+124004*(degU-db-dt)+67300*(degR-db)+537076*nLow := by
              linarith only [hs2,hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh,cm]
            exact .inr (.pee8m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast cut) (by exact_mod_cast amount0))
        · have paid0 := allD rfl 3 256 ⟨32980,41137,26961,15346,74100,5413,2,49,0,0,111098,134269,68742,82690,181⟩ (by clear * - hh hα; split at hα <;> omega) (by simpa [Range43] using hh) (fun h => by omega) rfl book.PE48High256FourR0 (by decide)
          simp only [Weight.score] at paid0
          simp only [FifthJet.Trial.price42] at hs41
          have b0 : 4*zDen+512 ≤ degY := by linarith only [minY,hh]
          have b1 : degY=2048 := by exact dy
          rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
          · rw [max_eq_left cut] at hs41
            have amount0 : 88433698944+106640*zDen+265598*degY+444392*nThree+274968*nOne ≤ 65960*(degK-4*db-2*dt)+164548*(degU-db-dt)+107844*(degR-db)+537076*nLow := by
              linarith only [hs2,hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh,cm]
            exact .inr (.pee9m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast cut) (by exact_mod_cast amount0))
          · rw [max_eq_right cut] at hs41
            have amount0 : 88433698944+25552*zDen+265598*degY+444392*nThree+274968*nOne ≤ 86232*(degK-4*db-2*dt)+124004*(degU-db-dt)+67300*(degR-db)+537076*nLow := by
              linarith only [hs2,hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh,cm]
            exact .inr (.pee9m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast cut) (by exact_mod_cast amount0))
        · have paid0 := allD rfl 3 256 ⟨1098206,1371995,887558,515222,2470000,163010,1466,347,0,0,3512413,4981639,2511438,0,6053⟩ (by clear * - hh hα; split at hα <;> omega) (by simpa [Range43] using hh) (fun h => by omega) rfl book.PE48High256FiveR0 (by decide)
          simp only [Weight.score] at paid0
          simp only [FifthJet.Trial.price42] at hs41
          have b0 : 4*zDen+512 ≤ degY := by linarith only [minY,hh]
          have b1 : degY=2560 := by exact dy
          have b2 : zDen=512 := by exact zz
          rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
          · rw [max_eq_left cut] at hs41
            have amount0 : 2941862978560+3600432*zDen+8869223*degY+14049652*nThree+10045752*nOne ≤ 2196412*(degK-4*db-2*dt)+5487980*(degU-db-dt)+3550232*(degR-db)+19926556*nLow := by
              linarith only [hs2,hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh,cm]
            exact .inr (.pee10m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast cut) (by exact_mod_cast amount0))
          · rw [max_eq_right cut] at hs41
            have amount0 : 2941862978560+888688*zDen+8869223*degY+14049652*nThree+10045752*nOne ≤ 2874348*(degK-4*db-2*dt)+4132108*(degU-db-dt)+2194360*(degR-db)+19926556*nLow := by
              linarith only [hs2,hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh,cm]
            exact .inr (.pee10m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast cut) (by exact_mod_cast amount0))
        · have paid0 := allD rfl 3 256 ⟨329482,411619,266267,154546,741000,48903,440,104,0,0,1053724,1495632,754531,0,1816⟩ (by clear * - hh hα; split at hα <;> omega) (by simpa [Range43] using hh) (fun h => by omega) rfl book.PE48High256BigR0 (by decide)
          simp only [Weight.score] at paid0
          simp only [FifthJet.Trial.price42] at hs41
          have b0 : 4*zDen+512 ≤ degY := by linarith only [minY,hh]
          have b1 : 3072 ≤ degY := by exact dy
          rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
          · rw [max_eq_left cut] at hs41
            have amount0 : 882514853888+1080024*zDen+2660753*degY+4214896*nThree+3018124*nOne ≤ 658964*(degK-4*db-2*dt)+1646476*(degU-db-dt)+1065068*(degR-db)+5982528*nLow := by
              linarith only [hs2,hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh]
            exact .inr (.pee11m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast cut) (by exact_mod_cast amount0))
          · rw [max_eq_right cut] at hs41
            have amount0 : 882514853888+266456*zDen+2660753*degY+4214896*nThree+3018124*nOne ≤ 862356*(degK-4*db-2*dt)+1239692*(degU-db-dt)+658284*(degR-db)+5982528*nLow := by
              linarith only [hs2,hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh]
            exact .inr (.pee11m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast cut) (by exact_mod_cast amount0))
      · rcases high44 hg with ⟨hh,dy,zz,cm⟩|⟨hh,dy,zz,cm⟩|⟨hh,dy,zz,cm⟩|dy
        · have paid0 := allD rfl 3 (-512) ⟨110691,136610,89149,51720,247000,17600,225,264,0,0,398754,451288,235539,494000,598⟩ (by clear * - hh hα; split at hα <;> omega) (by simpa [Range43] using hh) (fun _ => zz) rfl book.PE48High512OneR0 (by decide)
          simp only [Weight.score] at paid0
          simp only [FifthJet.Trial.price42] at hs41
          have b0 : 4*zDen+1024 ≤ degY := by linarith only [minY,hh]
          have b1 : degY=1024 := by exact dy
          have b2 : zDen=0 := by exact zz
          rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
          · rw [max_eq_left cut] at hs41
            have amount0 : 295425864000+357012*zDen+886416*degY+1595016*nThree+942156*nOne ≤ 221382*(degK-4*db-2*dt)+546440*(degU-db-dt)+356596*(degR-db)+1805152*nLow := by
              linarith only [hs2,hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh,cm]
            exact .inr (.pee12m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast cut) (by exact_mod_cast amount0))
          · rw [max_eq_right cut] at hs41
            have amount0 : 295425864000+89108*zDen+886416*degY+1595016*nThree+942156*nOne ≤ 288358*(degK-4*db-2*dt)+412488*(degU-db-dt)+222644*(degR-db)+1805152*nLow := by
              linarith only [hs2,hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh,cm]
            exact .inr (.pee12m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast cut) (by exact_mod_cast amount0))
        · have paid0 := allD rfl 3 (-512) ⟨110691,136610,89149,51720,247000,17600,225,264,0,0,388611,454829,236257,494000,598⟩ (by clear * - hh hα; split at hα <;> omega) (by simpa [Range43] using hh) (fun _ => zz) rfl book.PE48High512TwoR0 (by decide)
          simp only [Weight.score] at paid0
          simp only [FifthJet.Trial.price42] at hs41
          have b0 : 4*zDen+1024 ≤ degY := by linarith only [minY,hh]
          have b1 : degY=2048 := by exact dy
          have b2 : zDen=0 := by exact zz
          rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
          · rw [max_eq_left cut] at hs41
            have amount0 : 294921984000+357012*zDen+886416*degY+1554444*nThree+945028*nOne ≤ 221382*(degK-4*db-2*dt)+546440*(degU-db-dt)+356596*(degR-db)+1819316*nLow := by
              linarith only [hs2,hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh,cm]
            exact .inr (.pee13m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast cut) (by exact_mod_cast amount0))
          · rw [max_eq_right cut] at hs41
            have amount0 : 294921984000+89108*zDen+886416*degY+1554444*nThree+945028*nOne ≤ 288358*(degK-4*db-2*dt)+412488*(degU-db-dt)+222644*(degR-db)+1819316*nLow := by
              linarith only [hs2,hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh,cm]
            exact .inr (.pee13m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast cut) (by exact_mod_cast amount0))
        · have paid0 := allD rfl 3 1024 ⟨33114,41087,26814,15348,74100,5193,0,43,0,0,111115,136467,72899,88322,182⟩ (by clear * - hh hα; split at hα <;> omega) (by simpa [Range43] using hh) (fun h => by omega) rfl book.PE48High1024OneR0 (by decide)
          simp only [Weight.score] at paid0
          simp only [FifthJet.Trial.price42] at hs41
          have b0 : 4*zDen+2048 ≤ degY := by linarith only [minY,hh]
          have b1 : degY=2048 := by exact dy
          have b2 : zDen=0 := by exact zz
          rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
          · rw [max_eq_left cut] at hs41
            have amount0 : 88422005752+106764*zDen+265684*degY+444460*nThree+291596*nOne ≤ 66228*(degK-4*db-2*dt)+164348*(degU-db-dt)+107256*(degR-db)+545868*nLow := by
              linarith only [hs2,hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh,cm]
            exact .inr (.pee14m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast cut) (by exact_mod_cast amount0))
          · rw [max_eq_right cut] at hs41
            have amount0 : 88422005752+25228*zDen+265684*degY+444460*nThree+291596*nOne ≤ 86612*(degK-4*db-2*dt)+123580*(degU-db-dt)+66488*(degR-db)+545868*nLow := by
              linarith only [hs2,hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh,cm]
            exact .inr (.pee14m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast cut) (by exact_mod_cast amount0))
        · have hh : 512≤ H := by clear * - hg;omega
          have paid0 := allD rfl 3 0 ⟨330519,410782,267018,153827,741000,50167,35,364,0,0,1070709,1484318,743017,0,1819⟩ (by clear * - hh hα; split at hα <;> omega) (by simpa [Range43] using hg) (fun h => by omega) rfl book.PE48High512BigR0 (by decide)
          simp only [Weight.score] at paid0
          simp only [FifthJet.Trial.price42] at hs41
          have b0 : 4*zDen+1024 ≤ degY := by linarith only [minY,hh]
          have b1 : 3072 ≤ degY := by exact dy
          rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
          · rw [max_eq_left cut] at hs41
            have amount0 : 882587181056+1072344*zDen+2658809*degY+4282836*nThree+2972068*nOne ≤ 661038*(degK-4*db-2*dt)+1643128*(degU-db-dt)+1068072*(degR-db)+5937272*nLow := by
              linarith only [hs2,hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh]
            exact .inr (.pee15m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast cut) (by exact_mod_cast amount0))
          · rw [max_eq_right cut] at hs41
            have amount0 : 882587181056+257432*zDen+2658809*degY+4282836*nThree+2972068*nOne ≤ 864766*(degK-4*db-2*dt)+1235672*(degU-db-dt)+660616*(degR-db)+5937272*nLow := by
              linarith only [hs2,hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh]
            exact .inr (.pee15m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast cut) (by exact_mod_cast amount0))
  · rcases sizes with hh|hh|hh|hh|hg
    · by_cases dy : degY≤15104
      · have cm := caps.level32 hh dy
        have paid0 := all 32 ⟨6183,6183,1459,5903,12350,3299,489,0,0,1584,14758,32373,16178,23619,264⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl book.ED47Aux32Mid (by decide)
        simp only [Weight.score] at paid0
        simp only [FifthJet.Trial.price42] at hs41
        have b0 : 4*zDen+64 ≤ degY := by linarith only [minY,hh]
        have b1 : degY ≤ 15104 := by exact dy
        have amount0 : 44673248640+4404*zDen+35907*degY+177096*nThree+194136*nOne ≤ 37098*degK+74196*degU+17508*degR+388476*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh,cm]
        exact .inl (.e16m0 (by exact_mod_cast b0) (by exact_mod_cast b1)  (by exact_mod_cast amount0))
      have dy : 15104≤ degY := le_of_not_ge dy
      have paid0 := all 32 ⟨12352,12352,2071,11699,24700,8113,492,0,0,3894,29516,64718,32357,0,649⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl book.ED47Aux32Big (by decide)
      simp only [Weight.score] at paid0
      simp only [FifthJet.Trial.price42] at hs41
      have b0 : 4*zDen+64 ≤ degY := by linarith only [minY,hh]
      have b1 : 15104 ≤ degY := by exact dy
      have amount0 : 28877846016-13716*zDen+84197*degY+118064*nThree+129428*nOne ≤ 24704*degK+49408*degU+8284*degR+258872*nLow := by
        linarith only [hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh]
      exact .inl (.e17m0 (by exact_mod_cast b0) (by exact_mod_cast b1)  (by exact_mod_cast amount0))
    · by_cases dy : degY≤8320 ∧ 3*joint≤8448+degY
      · obtain ⟨dy,cm⟩ := dy
        have paid0 := all 64 ⟨123516,123516,25865,117313,201125,77131,6194,0,0,37026,295165,647172,323570,298761,6171⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl book.PE48Aux64MidR0 (by decide)
        simp only [Weight.score] at paid0
        simp only [FifthJet.Trial.price42] at hs41
        have b0 : 4*zDen+128 ≤ degY := by linarith only [minY,hh]
        have b1 : degY ≤ 8320 := by exact dy
        have amount0 : 890707112448-244164*zDen+801933*degY+3541980*nThree+3882840*nOne ≤ 741096*degK+1482192*degU+310380*degR+7766064*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh,cm]
        exact .inl (.e18m0 (by exact_mod_cast b0) (by exact_mod_cast b1)  (by exact_mod_cast amount0))
      have dy : 65536+zDen≤8*degY := (caps.level64_46 hh).resolve_left dy
      have paid0 := all 64 ⟨12358,12358,2175,11723,24700,7734,613,0,0,3714,37221,44517,23573,0,619⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl book.PE48Aux64BigR0 (by decide)
      simp only [Weight.score] at paid0
      simp only [FifthJet.Trial.price42] at hs41
      have b0 : 4*zDen+128 ≤ degY := by linarith only [minY,hh]
      have b1 : 65536+zDen ≤ 8*degY := by exact dy
      have amount0 : 29146375424-10008*zDen+84876*degY+148884*nThree+94292*nOne ≤ 24716*(degK-4*db-2*dt)+49432*(degU-db-dt)+8700*(degR-db)+178068*nLow := by
        linarith only [hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh]
      exact .inr (.pee19m0 (by exact_mod_cast b0) (by exact_mod_cast b1)  (by exact_mod_cast amount0))
    · rcases caps.level128_46 hh with ⟨dy,cm⟩|dy
      · have paid0 := all 128 ⟨123516,123516,24038,117363,247000,76503,6395,0,0,36726,367032,442913,227111,278231,6121⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl book.PE48Aux128MidR0 (by decide)
        simp only [Weight.score] at paid0
        simp only [FifthJet.Trial.price42] at hs41
        have b0 : 4*zDen+256 ≤ degY := by linarith only [minY,hh]
        have b1 : degY ≤ 4352 := by exact dy
        have amount0 : 29606410687200-8318400*zDen+19366184*degY+146812800*nThree+90844400*nOne ≤ 24703200*(degK-4*db-2*dt)+49406400*(degU-db-dt)+9615200*(degR-db)+177165200*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh,cm]
        exact .inr (.pee20m0 (by exact_mod_cast b0) (by exact_mod_cast b1)  (by exact_mod_cast amount0))
      · have paid0 := all 128 ⟨123516,123516,22380,117355,247000,76604,6362,0,0,36774,367032,442913,227111,0,6129⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl book.PE48Aux128BigR0 (by decide)
        simp only [Weight.score] at paid0
        simp only [FifthJet.Trial.price42] at hs41
        have b0 : 4*zDen+256 ≤ degY := by linarith only [minY,hh]
        have b1 : 4608 ≤ degY := by exact dy
        have amount0 : 293048792064-90700*zDen+850106*degY+1468128*nThree+908444*nOne ≤ 247032*(degK-4*db-2*dt)+494064*(degU-db-dt)+89520*(degR-db)+1771652*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh]
        exact .inr (.pee21m0 (by exact_mod_cast b0) (by exact_mod_cast b1)  (by exact_mod_cast amount0))
    · rcases caps.level256 hh with ⟨dy,zz,cm⟩|⟨dy,zz,cm⟩|⟨dy,zz,cm⟩|⟨dy,cm⟩|⟨dy,zz,cm⟩|dy
      · have paid0 := all 256 ⟨123439,123594,24160,117306,247000,76256,6454,0,0,36606,295165,647172,323570,346268,6101⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl book.PE48Aux256OneR0 (by decide)
        simp only [Weight.score] at paid0
        simp only [FifthJet.Trial.price42] at hs41
        have b0 : 4*zDen+512 ≤ degY := by linarith only [minY,hh]
        have b1 : degY=512 := by exact dy
        have b2 : zDen=0 := by exact zz
        have amount0 : 296680928656-80816*zDen+850734*degY+1180660*nThree+1294280*nOne ≤ 246878*degK+494376*degU+96640*degR+2588688*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh,cm]
        exact .inl (.e22m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2)  (by exact_mod_cast amount0))
      · have paid0 := all 256 ⟨37066,37066,7227,35202,74100,22891,1938,0,0,10992,88549,194174,97071,103272,1832⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl book.PE48Aux256TwoR0 (by decide)
        simp only [Weight.score] at paid0
        simp only [FifthJet.Trial.price42] at hs41
        have b0 : 4*zDen+512 ≤ degY := by linarith only [minY,hh]
        have b1 : degY=1024 := by exact dy
        have b2 : zDen=0 := by exact zz
        have amount0 : 88929171456-24440*zDen+255189*degY+354196*nThree+388284*nOne ≤ 74132*degK+148264*degU+28908*degR+776696*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh,cm]
        exact .inl (.e23m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2)  (by exact_mod_cast amount0))
      · have paid0 := all 256 ⟨123516,123516,23897,117463,247000,75252,6795,0,0,36126,295165,647172,323570,170430,6021⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl book.PE48Aux256ThreeR0 (by decide)
        simp only [Weight.score] at paid0
        simp only [FifthJet.Trial.price42] at hs41
        have b0 : 4*zDen+512 ≤ degY := by linarith only [minY,hh]
        have b1 : degY=1536 := by exact dy
        have b2 : zDen=256 := by exact zz
        have amount0 : 296133139200-72744*zDen+852538*degY+1180660*nThree+1294280*nOne ≤ 247032*degK+494064*degU+95588*degR+2588688*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh,cm]
        exact .inl (.e24m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2)  (by exact_mod_cast amount0))
      · have paid0 := all 256 ⟨123516,123516,23897,117463,247000,75252,6795,0,0,36126,295165,647172,323570,170430,6021⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl book.PE48Aux256FourR0 (by decide)
        simp only [Weight.score] at paid0
        simp only [FifthJet.Trial.price42] at hs41
        have b0 : 4*zDen+512 ≤ degY := by linarith only [minY,hh]
        have b1 : degY=2048 := by exact dy
        have amount0 : 295860451200-72744*zDen+852538*degY+1180660*nThree+1294280*nOne ≤ 247032*degK+494064*degU+95588*degR+2588688*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh,cm]
        exact .inl (.e25m0 (by exact_mod_cast b0) (by exact_mod_cast b1)  (by exact_mod_cast amount0))
      · have paid0 := all 256 ⟨123516,123516,23390,117461,247000,75277,6787,0,0,36138,295165,647172,323570,0,6023⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl book.PE48Aux256FiveR0 (by decide)
        simp only [Weight.score] at paid0
        simp only [FifthJet.Trial.price42] at hs41
        have b0 : 4*zDen+512 ≤ degY := by linarith only [minY,hh]
        have b1 : degY=2560 := by exact dy
        have b2 : zDen=512 := by exact zz
        have amount0 : 295392906240-74992*zDen+852493*degY+1180660*nThree+1294280*nOne ≤ 247032*degK+494064*degU+93560*degR+2588688*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh,cm]
        exact .inl (.e26m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2)  (by exact_mod_cast amount0))
      · have paid0 := all 256 ⟨37058,37058,7017,35235,74100,22583,2036,0,0,10842,88549,194158,97071,0,1807⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl book.PE48Aux256BigR0 (by decide)
        simp only [Weight.score] at paid0
        simp only [FifthJet.Trial.price42] at hs41
        have b0 : 4*zDen+512 ≤ degY := by linarith only [minY,hh]
        have b1 : 3072 ≤ degY := by exact dy
        have amount0 : 88610951168-22516*zDen+255747*degY+354196*nThree+388284*nOne ≤ 74116*degK+148232*degU+28068*degR+776632*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh]
        exact .inl (.e27m0 (by exact_mod_cast b0) (by exact_mod_cast b1)  (by exact_mod_cast amount0))
    · rcases high44 hg with ⟨hh,dy,zz,cm⟩|⟨hh,dy,zz,cm⟩|⟨hh,dy,zz,cm⟩|dy
      · have paid0 := all (-512) ⟨37066,37066,7170,35227,74100,22581,2037,0,0,0,88549,194174,97071,148200,1807⟩ (by simpa [Range43] using hh) (fun _ => zz) rfl book.PE48Aux512OneR0 (by decide)
        simp only [Weight.score] at paid0
        simp only [FifthJet.Trial.price42] at hs41
        have b0 : 4*zDen+1024 ≤ degY := by linarith only [minY,hh]
        have b1 : degY=1024 := by exact dy
        have b2 : zDen=0 := by exact zz
        have amount0 : 88916532320+21440*zDen+255749*degY+354196*nThree+388284*nOne ≤ 74132*degK+148264*degU+28680*degR+776696*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh,cm]
        exact .inl (.e28m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2)  (by exact_mod_cast amount0))
      · have paid0 := all (-512) ⟨37066,37066,7170,35227,74100,22581,2037,0,0,0,88549,194174,97071,148200,1807⟩ (by simpa [Range43] using hh) (fun _ => zz) rfl book.PE48Aux512TwoR0 (by decide)
        simp only [Weight.score] at paid0
        simp only [FifthJet.Trial.price42] at hs41
        have b0 : 4*zDen+1024 ≤ degY := by linarith only [minY,hh]
        have b1 : degY=2048 := by exact dy
        have b2 : zDen=0 := by exact zz
        have amount0 : 88765368320+21440*zDen+255749*degY+354196*nThree+388284*nOne ≤ 74132*degK+148264*degU+28680*degR+776696*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh,cm]
        exact .inl (.e29m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2)  (by exact_mod_cast amount0))
      · have paid0 := all 1024 ⟨37058,37058,7101,35217,74100,22811,1964,0,0,10950,88549,194158,97071,104049,1825⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl book.PE48Aux1024OneR0 (by decide)
        simp only [Weight.score] at paid0
        simp only [FifthJet.Trial.price42] at hs41
        have b0 : 4*zDen+2048 ≤ degY := by linarith only [minY,hh]
        have b1 : degY=2048 := by exact dy
        have b2 : zDen=0 := by exact zz
        have amount0 : 88754906684-24172*zDen+255339*degY+354196*nThree+388284*nOne ≤ 74116*degK+148232*degU+28404*degR+776632*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh,cm]
        exact .inl (.e30m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2)  (by exact_mod_cast amount0))
      · have hh : 512≤ H := by clear * - hg;omega
        have paid0 := all 0 ⟨12352,12352,2331,11739,24700,7613,652,0,0,3654,29516,64718,32357,0,609⟩ (by simpa [Range43] using hg) (fun h => by omega) rfl book.ED47Aux512Big (by decide)
        simp only [Weight.score] at paid0
        simp only [FifthJet.Trial.price42] at hs41
        have b0 : 4*zDen+1024 ≤ degY := by linarith only [minY,hh]
        have b1 : 3072 ≤ degY := by exact dy
        have amount0 : 29508263936-8276*zDen+85097*degY+118064*nThree+129428*nOne ≤ 24704*degK+49408*degU+9324*degR+258872*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid0,dbn,dtn,hs41,hh]
        exact .inl (.e31m0 (by exact_mod_cast b0) (by exact_mod_cast b1)  (by exact_mod_cast amount0))
  · exact (ks rfl).elim

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end UnitOfEBook45
