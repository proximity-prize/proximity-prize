import ProximityPrize.SubmissionBinaryLower.GroupOfPBook45
import ProximityPrize.SubmissionBinaryLower.PDCNative47
import ProximityPrize.SubmissionBinaryLower.PDCFar47
import ProximityPrize.SubmissionBinaryLower.GroupOfHasseCap41
import ProximityPrize.SubmissionBinaryLower.GroupOfJMass46
import ProximityPrize.SubmissionBinaryLower.GroupOfTerminalJetNative44
import ProximityPrize.SubmissionBinaryLower.GroupOfGGlobal45
import ProximityPrize.SubmissionBinaryLower.GroupOfAlphaWallRows6436
import ProximityPrize.SubmissionBinaryLower.AlphaApply43
import ProximityPrize.SubmissionBinaryLower.GroupOfJPNative45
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

private lemma nzK (f : K[X]) (h : f ≠ 0) : planeMap f ≠ 0 :=
  (_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr h

variable {D : KerD45Data} {s : KerD45Syzygy D} {p q r : K[X]} {R T : E}
variable {A : NativeAlphaData s p q R T}
variable {B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}

theorem native_terminal_wall1_window_global_P45
    (data : A.TerminalData B r) (p0 : s.P0 ≠ 0) (bn : D.gj 1 ≠ 0) (qn : q ≠ 0)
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
    Prows45 degR zDen degK degU degY nLow nOne nThree := by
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
    have nz : (data.pointNumbers x m).secondNumerator ≠ 0 := by omega
    have h0 : (data.pointNumbers x m).secondDenominator = 0 := by
      rcases pr.coprime_second with h|h <;> omega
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
  let sites : Finset L :=
    terminalSupport zV ∪
    ((terminalSupport gV ∪ terminalSupport rV) ∪ (terminalSupport kV ∪ terminalSupport dV)) ∪
    ((terminalSupport yV ∪ terminalSupport log) ∪ ((terminalSupport Rexpr ∪ terminalSupport root) ∪ alphaThreeSites D)) ∪
    orderOneSites D ∪ terminalSupport jet ∪ terminalSupport W ∪ terminalSupport R2 ∪ terminalSupport Wg
  have hsub_Wg : terminalSupport Wg ⊆ sites := by intro x hx; simp [sites,hx]
  have hsub_2 : terminalSupport R2 ⊆ sites := by intro x hx; simp [sites,hx]
  have hsub_W : terminalSupport W ⊆ sites := by intro x hx; simp [sites,hx]
  have hsub_z : terminalSupport zV ⊆ sites := by intro x hx; simp [sites, hx]
  have hsub_g : terminalSupport gV ⊆ sites := by intro x hx; simp [sites, hx]
  have hsub_r : terminalSupport rV ⊆ sites := by intro x hx; simp [sites, hx]
  have hsub_k : terminalSupport kV ⊆ sites := by intro x hx; simp [sites, hx]
  have hsub_d : terminalSupport dV ⊆ sites := by intro x hx; simp [sites, hx]
  have hsub_y : terminalSupport yV ⊆ sites := by intro x hx; simp [sites, hx]
  have hsub_log : terminalSupport log ⊆ sites := by intro x hx; simp [sites, hx]
  have hsub_R : terminalSupport Rexpr ⊆ sites := by intro x hx; simp [sites, hx]
  have hsub_root : terminalSupport root ⊆ sites := by intro x hx; simp [sites, hx]
  have hsub_th : alphaThreeSites D ⊆ sites := by intro x hx; simp [sites, hx]
  have hsub_jet : terminalSupport jet ⊆ sites := by intro x hx; simp [sites, hx]
  have hsub_one : orderOneSites D ⊆ sites := by intro x hx; simp [sites, hx]
  have hpoint : ∀ x ∈ sites,
      (Point39.Retained43 t mode sel → 0 ≤ (Point39.table t mode (Point39.selected43 t)).score (ord x kV) (2 * ord x dV + ord x yV) (ord x gV - ord x rV)
        (ord x gV) (ord x yV) (terminalDerivativeCharge j J x) (H * ord x log)
        (H * (ord x Rexpr - |ord x root|)) (H * ord x jet) (ord x zV) (alphaThreeCredit D x)
        (squarePolarAllowance D x) (orderOneCredit D x) (if 0<ord x gV then ord x yV else 0) (H*ord x W)) ∧
      (mode=.z →
        0 ≤ 411*(ord x kV)+578*(2 * ord x dV + ord x yV)-145*(ord x gV - ord x rV)-
          422*(ord x gV)-299*(ord x yV)+169*(terminalDerivativeCharge j J x)+60*(H * ord x log)+
          21*(H * (ord x Rexpr - |ord x root|))-1171*(alphaThreeCredit D x)+
          2597*(squarePolarAllowance D x)-1298*(orderOneCredit D x)) ∧
      (∀ (t' : ℤ) (P' : Point39.Weight), Point39.Range43 t' H → (t'= -512 → (B.den.natDegree:ℤ)=0) →
        P'.V=0 → Point39.ValidP45 t' Point39.pSpec45 P' →
      0 ≤ P'.score (ord x kV) (2 * ord x dV + ord x yV) (ord x gV - ord x rV)
        (ord x gV) (ord x yV) (terminalDerivativeCharge j J x) (H * ord x log)
        (H * (ord x Rexpr - |ord x root|)) (H * ord x jet) (ord x zV) (alphaThreeCredit D x)
        (squarePolarAllowance D x) (orderOneCredit D x) (if 0<ord x gV then ord x yV else 0) (H*ord x Wg)) ∧
      (t≠.h16 → mode≠.z → sel=.skip →
      0 ≤ Point39.twoWeight.score (ord x kV) (2 * ord x dV + ord x yV) (ord x gV - ord x rV)
        (ord x gV) (ord x yV) (terminalDerivativeCharge j J x) (H * ord x log)
        (H * (ord x Rexpr - |ord x root|)) (H * ord x jet) (ord x zV) (alphaThreeCredit D x)
        (squarePolarAllowance D x) (orderOneCredit D x) (if 0<ord x gV then ord x yV else 0) (H*ord x R2)) := by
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
        omega
      rw [hord_root x] at h4b ⊢
      exact (hasse_h_four_dvd x hJnL hPn hQn hcopPQ hRn h4b).2 hJ0
    have hh_pole : (data.pointNumbers x m).secondNumerator = 0 → ord x root = -1 →
        -1 ≤ ord x Rexpr - |ord x root| := by
      intro hG0 hb
      have hJ0 : JL.rootMultiplicity x = 0 := by
        rw [hG0] at hJmult
        have : (JL.rootMultiplicity x : ℤ) = 0 := by nlinarith only [hJmult, hHpos]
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
      have ht' : (eL.rootMultiplicity x : ℤ) = 0 := by omega
      rw [ht',mul_zero] at he
      omega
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
      have ht' : (eL.rootMultiplicity x : ℤ) = 0 := by omega
      rw [ht',mul_zero] at he
      omega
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
        rcases pr.coprime_second with h' | h' <;> omega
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
      refine local_z43 pr j level (ord x root) (H * ord x log)
        (ord x Rexpr - |ord x root|) (terminalDerivativeCharge j J x) (orderOneCredit D x)
        (ord x jet) one0 one hs hGdiv hzdiv hc_eq hb_eq hΛ_lo hΛ_ev hh_lo hh_unit hh_4 hh_mod1 hh_pole
        jloc.forget ?_
      intro h1 h2 h3
      obtain ⟨hb0,ν,hν,boundν,hlν,hhν,hnν,vν,_⟩ := hnear h1 h2 h3
      exact ⟨hb0,ν,hν,boundν,hlν,hhν,hnν,vν⟩
    constructor
    · intro t' P' rg sp vz val
      have zv : t'= -512 → (data.pointNumbers x m).secondDenominator = 0 := by
        intro h
        exact extended_constant_zero_6436 x B.den (by exact_mod_cast sp h)
      refine Point39.applyP45 pr j level (ord x root) (H * ord x log)
        (ord x Rexpr - |ord x root|) (terminalDerivativeCharge j J x) t' (orderOneCredit D x)
        (ord x jet) (ord x Wg) P' vz val rg one0 one hs zv (AlphaTerminalLog6430.negative_far47 data x m pr) hGdiv hzdiv hc_eq hb_eq hΛ_lo hΛ_ev
        hh_lo hh_unit hh_4 hh_mod1 (Point39.condenseP45 gloc lowg) ?_
      intro h1 h2 h3
      obtain ⟨w,z,wt,jt,yt,xt,uv,_,_,fresh,_⟩ := hnearAll h1 h2 h3
      exact ⟨w,z,wt,jt,yt,xt,uv,fresh⟩
    intro n16 md ks
    have high : ∀ Hh, t.bound Hh → 32≤Hh := by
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
      exact ⟨a,b,fun p => ⟨(c p).1,(c p).2.1,fun _ => by omega⟩⟩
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
      ((D.n0+D.n1:ℕ):ℤ) (D.n1:ℤ) (D.n3:ℤ) _ _ _ _ _ _ _ _ _ hdK hc_cap hlog_le0 hsum_R_mul jetCap hlow_sum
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
      (fun t' P' rg sp vz val => by
        have sum43 := Finset.sum_le_sum (fun x hx => (hpoint x hx).2.2.1 t' P' rg sp vz val)
        simp only [Point39.Weight.score,Finset.sum_const_zero,Finset.sum_sub_distrib,
          Finset.sum_add_distrib,← Finset.mul_sum,
          terminal_sum_degree zV sites hsub_z,terminal_sum_degree gV sites hsub_g,terminal_sum_degree rV sites hsub_r,
          terminal_sum_degree kV sites hsub_k,terminal_sum_degree dV sites hsub_d,terminal_sum_degree yV sites hsub_y,
          terminal_sum_degree jet sites hsub_jet,terminal_sum_degree log sites hsub_log,terminal_sum_degree Wg sites hsub_Wg,
          hone_sum,hth_sum,hdZ] at sum43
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
    n.finalSource=(if 0<n.secondNumerator then 1 else 0) := by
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
    (pole : m=0 → 0<z → min 0 b≤y) : Info psiSpecE45 m b ν y z := by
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
    (k=.psi → G/H=0 → 0<n.secondDenominator → min 0 b≤S) →
    (0 < G → 0 < n.leading + 2 * G - w - r → 0 < G + n.firstDenominator - n.crossPolynomial →
      b = 0 ∧ ∃ ν : ℤ, 0 < ν ∧
        4 * min (n.leading + 2 * G - w - r) (G + n.firstDenominator - n.crossPolynomial) ≤ H * ν ∧
        H * (ν - ν % 2) ≤ Λ ∧ ν - 2 ≤ h ∧ (4 ≤ ν → 3 ≤ h) ∧
        FifthJet.Local branch (G/H) b ν (Λ/H) V ∧ FifthJet.Trial.HigherE45 k (G/H) b ν S) →
    0 ≤ P.score K r w G e c Λ (H*h) (H*V) n.secondDenominator v δ bc (if 0<G then e else 0) (H*S) := by
  intro H r w δ v G K e hGdiv hzdiv hc hb hL hL0 hh hh0 hh4 hh1 hp old pole fresh strong hnear
  let spec := specE45 k
  let τ := S
  have eq : P.score K r w G e c Λ (H*h) (H*V) n.secondDenominator v δ bc
      (if 0<G then e else 0) (H*S) = P.localPrice K r w G e c Λ (H*h) (H*τ)
      n.secondDenominator v δ bc (if 0<G then e else 0) := by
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
    change 0<n.secondNumerator at gp
    rw [ite_eq_left gp] at hY
    exact hY
  have far : w≤r → (2*G-δ≤r ∨ 2*G+n.leading≤w+r) →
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
    have haG : G=H ∨ (G=2*H ∧ c=G) ∨ (3*H≤G ∧ 2*G≤3*c) := by
      rcases hm with hs'|hs'|hs'|hs'
      · exact .inl hs'
      · exact .inr (.inl hs')
      · exact .inr (.inr ⟨le_of_eq hs'.1.symm,hs'.2⟩)
      · exact .inr (.inr ⟨by clear * - hs' hH; omega, by clear * - hs' hH; omega⟩)
    have nw := nearCost hH hGdiv hg (step ν one two) hb0 hν hwit hΛ hx hx4
    have src3 : v=1 → e=1 := by
      intro hx
      have hY := threeSource pr hx
      change 0<n.secondNumerator at gp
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
    have m2 : 2*H≤G → spec.rest*H ≤ H*τ := by
      intro mg
      have mt : 2 ≤ G/H := (Int.le_ediv_iff_mul_le (by clear * - hH; omega : 0<H)).mpr mg
      have bt : 0 ≤ b := by by_contra! h'; nlinarith only [ht,ht0,h',hH]
      nlinarith only [lp.mult mt bt,hH]
    have ch : G-H ≤ c := by
      have m0 : (G/H)%2≤1 := by clear * - hH; omega
      nlinarith only [hc,hH,m0]
    have hm' : G=H ∨ (G=2*H ∧ c=G) ∨ (G=3*H ∧ 2*G≤3*c) ∨ (4*H≤G ∧ 4*H≤c ∧ G-H≤c) := by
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
  ED47D32Mid : ValidED47 32 3 (dSpec47 3) ⟨56916,66785,45166,28317,112068,13279,1376,1406,0,0,147582,323770,161785,235569,223⟩
  ED47D32Big : ValidED47 32 3 (dSpec47 3) ⟨597577,637624,421337,258614,1235000,40911,0,27420,0,0,1475825,3235900,1617850,0,2101⟩
  ED47D64Mid : ValidED47 64 2 (dSpec47 2) ⟨16933577,20116484,13605805,7713691,35483224,3017813,0,450021,0,0,44274750,97071060,48535500,41993873,75758⟩
  ED47D64Big : ValidED47 64 2 (dSpec47 2) ⟨81684,91277,60281,36833,172900,9103,0,2575,0,0,206615,453058,226499,0,347⟩
  ED47D128Mid : ValidED47 128 3 (dSpec47 3) ⟨1656402,2049199,1347238,775969,3650644,280606,3980,6910,0,0,4427475,9707700,4853550,4373120,8806⟩
  ED47D128Big : ValidED47 128 3 (dSpec47 3) ⟨2178786,2761515,1786104,1008689,4940000,313610,0,10714,0,0,5903300,12943100,6471400,0,11628⟩
  ED47D256One : ValidED47 256 3 (dSpec47 3) ⟨109789998,137210303,89900029,51156186,247000000,18060620,0,107626,0,0,295165000,647140300,323570000,294310124,605161⟩
  ED47D256Two : ValidED47 256 3 (dSpec47 3) ⟨549600,685601,449450,255718,1235000,90265,0,838,0,0,1475825,3235900,1617850,1385172,3016⟩
  ED47D256Three : ValidED47 256 3 (dSpec47 3) ⟨1641226,2063807,1353573,760724,3705000,269852,293,7884,0,0,4427475,9707132,4853550,2994783,8761⟩
  ED47D256Four : ValidED47 256 3 (dSpec47 3) ⟨1094240,1375961,902382,507060,2470000,179902,196,5256,0,0,2951650,6471600,3235700,1996522,5841⟩
  ED47D256Five : ValidED47 256 3 (dSpec47 3) ⟨7695959,9594342,6189972,3638076,17290000,1139016,21961,0,0,0,20661550,45300100,22649900,0,42267⟩
  ED47D256Big : ValidED47 256 3 (dSpec47 3) ⟨164007,206594,134367,76107,370500,25115,76,705,0,0,442747,970810,485355,0,878⟩
  ED47D512One : ValidED47 (-512) 3 (dSpec47 3) ⟨221132,272969,178298,103691,494000,35200,449,528,0,0,590330,1294380,647140,988001,1195⟩
  ED47D512Two : ValidED47 (-512) 3 (dSpec47 3) ⟨221132,272969,178298,103691,494000,35200,449,528,0,0,590330,1294380,647140,988001,1195⟩
  ED47D1024One : ValidED47 1024 3 (dSpec47 3) ⟨1110041,1360160,895420,510683,2470000,172148,0,9802,0,0,2951650,6471600,3235700,2934640,5731⟩
  ED47D512Big : ValidED47 0 3 (dSpec47 3) ⟨330341,410692,267118,153868,741000,49711,0,364,0,0,885495,1941452,970710,0,1819⟩
  ED47Aux32Mid : Valid43 32 auxSpecE45 ⟨6183,6183,1459,5903,12350,3299,489,0,0,1584,14758,32373,16178,23619,264⟩
  ED47Aux32Big : Valid43 32 auxSpecE45 ⟨12352,12352,2071,11699,24700,8113,492,0,0,3894,29516,64718,32357,0,649⟩
  ED47Aux64Mid : Valid43 64 auxSpecE45 ⟨24716,24716,5173,23449,40225,15427,1239,0,0,7410,59033,129460,64714,59753,1235⟩
  ED47Aux64Big : Valid43 64 auxSpecE45 ⟨37052,37052,6525,35192,74100,23200,1839,0,0,11136,88549,194146,97071,0,1856⟩
  ED47Aux128Mid : Valid43 128 auxSpecE45 ⟨6176,6176,1209,5870,12350,3800,328,0,0,1824,14758,32359,16178,12389,304⟩
  ED47Aux128Big : Valid43 128 auxSpecE45 ⟨24716,24716,4577,23451,49400,15403,1247,0,0,7398,59033,129460,64714,0,1233⟩
  ED47Aux256One : Valid43 256 auxSpecE45 ⟨24716,24716,4818,23462,49400,15264,1291,0,0,7332,59033,129460,64714,69282,1222⟩
  ED47Aux256Two : Valid43 256 auxSpecE45 ⟨12366,12366,2409,11723,24700,7632,646,0,0,3666,29516,64746,32357,34641,611⟩
  ED47Aux256Three : Valid43 256 auxSpecE45 ⟨24716,24716,4779,23479,49400,15051,1359,0,0,7230,59033,129460,64714,34086,1205⟩
  ED47Aux256Four : Valid43 256 auxSpecE45 ⟨24716,24716,4779,23479,49400,15051,1359,0,0,7230,59033,129460,64714,34086,1205⟩
  ED47Aux256Five : Valid43 256 auxSpecE45 ⟨24716,24716,4678,23479,49400,15056,1358,0,0,7230,59033,129460,64714,0,1205⟩
  ED47Aux256Big : Valid43 256 auxSpecE45 ⟨12366,12366,2339,11731,24700,7528,679,0,0,3618,29516,64746,32357,0,603⟩
  ED47Aux512One : Valid43 (-512) auxSpecE45 ⟨12366,12366,2390,11731,24700,7527,679,0,0,0,29516,64746,32357,49400,603⟩
  ED47Aux512Two : Valid43 (-512) auxSpecE45 ⟨12366,12366,2390,11731,24700,7527,679,0,0,0,29516,64746,32357,49400,603⟩
  ED47Aux1024One : Valid43 1024 auxSpecE45 ⟨12366,12366,2367,11725,24700,7604,655,0,0,3654,29516,64746,32357,34683,609⟩
  ED47Aux512Big : Valid43 0 auxSpecE45 ⟨12352,12352,2331,11739,24700,7613,652,0,0,3654,29516,64718,32357,0,609⟩
  ED47Flat32Mid : ValidED47 32 0 (dSpec47 0) ⟨34635,39666,15284,28885,62405,2124,4370,428,0,0,88549,194342,97071,136506,122⟩
  ED47Flat32Big : ValidED47 32 0 (dSpec47 0) ⟨11349,13412,6348,7345,24700,483,566,559,0,0,29516,64774,32357,0,41⟩
  ED47Flat64Mid : ValidED47 64 0 (dSpec47 0) ⟨58197,65336,32217,39267,116804,4348,3560,2637,0,0,147582,323602,161785,149907,204⟩
  ED47Flat64Big : ValidED47 64 0 (dSpec47 0) ⟨23090,26371,15323,12485,49400,2079,493,1757,0,0,59033,129488,64714,0,63⟩
  ED47Flat128Mid : ValidED47 128 0 (dSpec47 0) ⟨5825189,6525212,2903838,4194253,10079210,281468,450178,208155,0,0,14758250,32357400,16178500,12487461,21063⟩
  ED47Flat128Big : ValidED47 128 0 (dSpec47 0) ⟨5834678,6515723,2987746,4031326,12350000,288736,388545,244292,0,0,14758250,32357400,16178500,0,20768⟩
  ED47Flat256One : ValidED47 256 0 (dSpec47 0) ⟨175634,195467,89346,122749,370500,9480,12335,6928,0,0,442747,971310,485355,741000,631⟩
  ED47Flat256Two : ValidED47 256 0 (dSpec47 0) ⟨175634,195467,89346,122749,370500,9480,12335,6928,0,0,442747,971310,485355,741000,631⟩
  ED47Flat256Three : ValidED47 256 0 (dSpec47 0) ⟨81228,91773,40581,58431,172900,3943,6179,2860,0,0,206615,453098,226499,224042,300⟩
  ED47Flat256Four : ValidED47 256 0 (dSpec47 0) ⟨80964,92137,39022,59841,172900,3297,6764,2490,0,0,206615,453198,226499,119886,303⟩
  ED47Flat256Five : ValidED47 256 0 (dSpec47 0) ⟨57740,65861,27525,42868,123500,2144,4872,1740,0,0,147582,323670,161785,5390,217⟩
  ED47Flat256Big : ValidED47 256 0 (dSpec47 0) ⟨57736,65865,27502,42874,123500,2130,4875,1738,0,0,147582,323670,161785,0,217⟩
  ED47Flat512One : ValidED47 (-512) 0 (dSpec47 0) ⟨58028,65573,27930,42723,123500,2408,4787,1832,0,0,147582,323670,161785,247000,216⟩
  ED47Flat512Two : ValidED47 (-512) 0 (dSpec47 0) ⟨58028,65573,27930,42723,123500,2408,4787,1832,0,0,147582,323670,161785,247001,216⟩
  ED47Flat1024One : ValidED47 1024 0 (dSpec47 0) ⟨81273,91728,39601,59139,172900,3458,6406,2711,0,0,206615,453098,226499,224976,303⟩
  ED47Flat512Big : ValidED47 0 0 (dSpec47 0) ⟨81212,91889,39493,58939,172900,3264,6364,2720,0,0,206615,453198,226499,0,303⟩

theorem rowE45_of_scores (book : PriceBookE45) (t : Window) (d : FifthJet.Branch) (k : FifthJet.Trial)
    (H degR zDen degK degU degY nLow nOne nThree K c Λ xT V low joint S : ℤ)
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
    (range : t.bound H) (hrange : t=.h512 → H=512 ∨ 1024≤H)
    (minY : 4*zDen+2*H≤degY)
    (caps : B6444Jet.Caps47 H zDen degY joint)
    (a0 S2 : ℤ)
    (pair : a0=0 ∨ (a0=(if H=64 then 2 else 3) ∧ S2≤S-H))
    (cdv : H∣c)
    (hs256 : H=256 → degY=512 → zDen=0 →
      2*S ≤ k.price42 zDen (degY-4*zDen-512) (8*zDen+2*degK-4*degU-4*degR))
    (allD : k=.psi → ∀ (a t' : ℤ) (P : Weight), a=a0 →
      Range43 t' H → (t'= -512 → zDen=0) → P.V=0 →
      ValidED47 t' a (dSpec47 a) P → 0≤P.score K degU (524288+zDen-degR)
        (524288+zDen) degY c Λ xT V zDen nThree low nOne joint ((14-a)*S+a*S2))
    (zscore : d=.z → 0≤411*K+578*degU-145*(524288+zDen-degR)-422*(524288+zDen)-299*degY+169*c+60*Λ+21*xT-1171*nThree+2597*low-1298*nOne)
    (all : ∀ (t' : ℤ) (P : Weight), Range43 t' H → (t'= -512 → zDen=0) → P.V=0 →
      Valid43 t' (specE45 k) P → 0≤P.score K degU (524288+zDen-degR) (524288+zDen) degY c Λ xT V zDen nThree low nOne joint S) :
    Erows45 degR zDen degK degU degY nLow nOne nThree := by
  have hH : 16≤H := by
    clear * - range
    cases t <;> simp only [Window.bound] at range <;> omega
  have hzeta : 4*zDen+32 ≤ degY := by linarith only [hH,minY]
  by_cases z : d=.z
  · have amount : 1189089024+1424*zDen+1006*degY+4684*nThree+5192*nOne ≤ 822*degK+2312*degU+580*degR+10388*nLow := by
      linarith only [hk,hc,hl,hx,hi,hH,zscore z]
    exact .P4316ZOpenm0 (by exact_mod_cast hzeta) (by exact_mod_cast amount)
  by_cases t16 : t=.h16
  · specialize h ⟨z,t16⟩
    subst t
    cases d
    · simp only [selected43,table,Weight.score] at h
      simp only [FifthJet.Price] at hv
      have amount : 580*524288+332*zDen+154*degY+1164*nThree+1324*nOne ≤ 240*degK+516*degU+292*degR+2608*nLow := by
        linarith only [hk,hc,hl,hx,hi,hH,hzz,hv,h]
      exact .low0 (by exact_mod_cast hzeta) (by exact_mod_cast amount)
    · simp only [selected43,table,Weight.score] at h
      simp only [FifthJet.Price] at hv
      have amount : 568*524288+432*zDen+176*degY+1164*nThree+1324*nOne ≤ 240*degK+508*degU+304*degR+2608*nLow := by
        linarith only [hk,hc,hl,hx,hi,hH,hzz,hv,h]
      exact .low1 (by exact_mod_cast hzeta) (by exact_mod_cast amount)
    · exact (z rfl).elim
  have h32 : 32≤H := by
    clear * - range t16
    cases t <;> simp [Window.bound] at range t16 <;> omega
  by_cases ks : k=.skip
  · have amount : 572*524288-32*zDen+300*degY+1164*nThree ≤ 194*degK+600*degU+444*degR+1312*nLow := by linarith only [skip41 t16 z ks]
    have b : 4*zDen+64 ≤ degY := by linarith only [minY,h32]
    exact .skip (by exact_mod_cast b) (by exact_mod_cast amount)
  have sizes : H=32 ∨ H=64 ∨ H=128 ∨ H=256 ∨ H=512 ∨ 1024≤H := by
    clear * - range h32 hrange
    cases t <;> simp [Window.bound] at range hrange <;> omega
  have high44 : (H=512 ∨ 1024≤H) →
      (H=512 ∧ degY=1024 ∧ zDen=0 ∧ joint≤1) ∨
      (H=512 ∧ degY=2048 ∧ zDen=0 ∧ joint≤256) ∨
      (H=1024 ∧ degY=2048 ∧ zDen=0 ∧ joint≤1) ∨ 3072≤degY := by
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
          have paid := allD rfl 0 32 ⟨34635,39666,15284,28885,62405,2124,4370,428,0,0,88549,194342,97071,136506,122⟩ hα.symm (by simpa [Range43] using hh) (fun h => by omega) rfl book.ED47Flat32Mid
          simp only [Weight.score] at paid
          simp only [FifthJet.Trial.price42] at hs41
          have b0 : 4*zDen+64 ≤ degY := by linarith only [minY,hh]
          have b1 : degY ≤ 15104 := by exact dy
          rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
          · rw [max_eq_left cut] at hs41
            have amount : 268383812352+412284*zDen+143940*degY+1062588*nThree+1164852*nOne ≤ 207810*degK+475992*degU+183408*degR+2332104*nLow := by
              linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
            exact .e32m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount)
          · rw [max_eq_right cut] at hs41
            have amount : 268383812352+248316*zDen+143940*degY+1062588*nThree+1164852*nOne ≤ 248802*degK+394008*degU+101424*degR+2332104*nLow := by
              linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
            exact .e32m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount)
        have dy : 15104≤degY := le_of_not_ge dy
        have paid := allD rfl 0 32 ⟨11349,13412,6348,7345,24700,483,566,559,0,0,29516,64774,32357,0,41⟩ hα.symm (by simpa [Range43] using hh) (fun h => by omega) rfl book.ED47Flat32Big
        simp only [Weight.score] at paid
        simp only [FifthJet.Trial.price42] at hs41
        have b0 : 4*zDen+64 ≤ degY := by linarith only [minY,hh]
        have b1 : 15104 ≤ degY := by exact dy
        rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
        · rw [max_eq_left cut] at hs41
          have amount : 28716374784+39184*zDen+92018*degY+118064*nThree+129428*nOne ≤ 22698*degK+53648*degU+25392*degR+259096*nLow := by
            linarith only [hk,hc,hl,hx,hi,paid,hs41,hh]
          exact .e33m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount)
        · rw [max_eq_right cut] at hs41
          have amount : 28716374784+20816*zDen+92018*degY+118064*nThree+129428*nOne ≤ 27290*degK+44464*degU+16208*degR+259096*nLow := by
            linarith only [hk,hc,hl,hx,hi,paid,hs41,hh]
          exact .e33m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount)
      · by_cases dy : degY≤8320 ∧ 5*joint≤8192+3*degY
        · obtain ⟨dy,cm⟩ := dy
          have paid := allD rfl 0 64 ⟨58197,65336,32217,39267,116804,4348,3560,2637,0,0,147582,323602,161785,149907,204⟩ hα.symm (by simpa [Range43] using hh) (fun h => by omega) rfl book.ED47Flat64Mid
          simp only [Weight.score] at paid
          simp only [FifthJet.Trial.price42] at hs41
          have b0 : 4*zDen+128 ≤ degY := by linarith only [minY,hh]
          have b1 : degY ≤ 8320 := by exact dy
          rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
          · rw [max_eq_left cut] at hs41
            have amount : 744656472064+1008760*zDen+359471*degY+2951640*nThree+3235700*nOne ≤ 581970*degK+1306720*degU+644340*degR+6472040*nLow := by
              linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
            exact .e34m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount)
          · rw [max_eq_right cut] at hs41
            have amount : 744656472064+551800*zDen+359471*degY+2951640*nThree+3235700*nOne ≤ 696210*degK+1078240*degU+415860*degR+6472040*nLow := by
              linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
            exact .e34m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount)
        have dy : 65536+zDen≤8*degY := (caps.level64_47 hh).resolve_left dy
        have paid := allD rfl 0 64 ⟨23090,26371,15323,12485,49400,2079,493,1757,0,0,59033,129488,64714,0,63⟩ hα.symm (by simpa [Range43] using hh) (fun h => by omega) rfl book.ED47Flat64Big
        simp only [Weight.score] at paid
        simp only [FifthJet.Trial.price42] at hs41
        have b0 : 4*zDen+128 ≤ degY := by linarith only [minY,hh]
        have b1 : 65536+zDen ≤ 8*degY := by exact dy
        rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
        · rw [max_eq_left cut] at hs41
          have amount : 58317729024+74748*zDen+184944*degY+236132*nThree+258856*nOne ≤ 46180*degK+105484*degU+61292*degR+517952*nLow := by
            linarith only [hk,hc,hl,hx,hi,paid,hs41,hh]
          exact .e35m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount)
        · rw [max_eq_right cut] at hs41
          have amount : 58317729024+46524*zDen+184944*degY+236132*nThree+258856*nOne ≤ 53236*degK+91372*degU+47180*degR+517952*nLow := by
            linarith only [hk,hc,hl,hx,hi,paid,hs41,hh]
          exact .e35m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount)
      · rcases caps.level128_46 hh with ⟨dy,cm⟩|dy
        · have paid := allD rfl 0 128 ⟨5825189,6525212,2903838,4194253,10079210,281468,450178,208155,0,0,14758250,32357400,16178500,12487461,21063⟩ hα.symm (by simpa [Range43] using hh) (fun h => by omega) rfl book.ED47Flat128Mid
          simp only [Weight.score] at paid
          simp only [FifthJet.Trial.price42] at hs41
          have b0 : 4*zDen+256 ≤ degY := by linarith only [minY,hh]
          have b1 : degY ≤ 4352 := by exact dy
          rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
          · rw [max_eq_left cut] at hs41
            have amount : 1486452779504800+2088314000*zDen+740798904*degY+5903300000*nThree+6471400000*nOne ≤ 1165037800*degK+2610084800*degU+1161535200*degR+12942960000*nLow := by
              linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
            exact .e36m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount)
          · rw [max_eq_right cut] at hs41
            have amount : 1486452779504800+1144691600*zDen+740798904*degY+5903300000*nThree+6471400000*nOne ≤ 1400943400*degK+2138273600*degU+689724000*degR+12942960000*nLow := by
              linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
            exact .e36m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount)
        · have paid := allD rfl 0 128 ⟨5834678,6515723,2987746,4031326,12350000,288736,388545,244292,0,0,14758250,32357400,16178500,0,20768⟩ hα.symm (by simpa [Range43] using hh) (fun h => by omega) rfl book.ED47Flat128Big
          simp only [Weight.score] at paid
          simp only [FifthJet.Trial.price42] at hs41
          have b0 : 4*zDen+256 ≤ degY := by linarith only [minY,hh]
          have b1 : 4608 ≤ degY := by exact dy
          rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
          · rw [max_eq_left cut] at hs41
            have amount : 14720259817984+20314976*zDen+45959452*degY+59033000*nThree+64714000*nOne ≤ 11669356*degK+26062892*degU+11950984*degR+129429600*nLow := by
              linarith only [hk,hc,hl,hx,hi,paid,hs41,hh]
            exact .e37m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount)
          · rw [max_eq_right cut] at hs41
            have amount : 14720259817984+11010912*zDen+45959452*degY+59033000*nThree+64714000*nOne ≤ 13995372*degK+21410860*degU+7298952*degR+129429600*nLow := by
              linarith only [hk,hc,hl,hx,hi,paid,hs41,hh]
            exact .e37m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount)
      · rcases caps.level256 hh with ⟨dy,zz,cm⟩|⟨dy,zz,cm⟩|⟨dy,zz,cm⟩|⟨dy,cm⟩|⟨dy,zz,cm⟩|dy
        · have paid := allD rfl 0 256 ⟨175634,195467,89346,122749,370500,9480,12335,6928,0,0,442747,971310,485355,741000,631⟩ hα.symm (by simpa [Range43] using hh) (fun h => by omega) rfl book.ED47Flat256One
          have hs41 := hs256 hh dy zz
          have hc : 4*c≤4*zDen+degY-512 := by
            clear * - cdv hh dy zz hc
            rw [hh] at cdv
            omega
          simp only [Weight.score] at paid
          simp only [FifthJet.Trial.price42] at hs41
          have b0 : 4*zDen+512 ≤ degY := by linarith only [minY,hh]
          have b1 : degY=512 := by exact dy
          have b2 : zDen=0 := by exact zz
          rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
          · rw [max_eq_left cut] at hs41
            have amount : 444855204320+613692*zDen+1377252*degY+1770988*nThree+1941420*nOne ≤ 351268*degK+781868*degU+357384*degR+3885240*nLow := by
              linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
            exact .e38m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast amount)
          · rw [max_eq_right cut] at hs41
            have amount : 444855204320+331004*zDen+1377252*degY+1770988*nThree+1941420*nOne ≤ 421940*degK+640524*degU+216040*degR+3885240*nLow := by
              linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
            exact .e38m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast amount)
        · have paid := allD rfl 0 256 ⟨175634,195467,89346,122749,370500,9480,12335,6928,0,0,442747,971310,485355,741000,631⟩ hα.symm (by simpa [Range43] using hh) (fun h => by omega) rfl book.ED47Flat256Two
          simp only [Weight.score] at paid
          simp only [FifthJet.Trial.price42] at hs41
          have b0 : 4*zDen+512 ≤ degY := by linarith only [minY,hh]
          have b1 : degY=1024 := by exact dy
          have b2 : zDen=0 := by exact zz
          rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
          · rw [max_eq_left cut] at hs41
            have amount : 444428692480+613692*zDen+1377252*degY+1770988*nThree+1941420*nOne ≤ 351268*degK+781868*degU+357384*degR+3885240*nLow := by
              linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
            exact .e39m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast amount)
          · rw [max_eq_right cut] at hs41
            have amount : 444428692480+331004*zDen+1377252*degY+1770988*nThree+1941420*nOne ≤ 421940*degK+640524*degU+216040*degR+3885240*nLow := by
              linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
            exact .e39m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast amount)
        · have paid := allD rfl 0 256 ⟨81228,91773,40581,58431,172900,3943,6179,2860,0,0,206615,453098,226499,224042,300⟩ hα.symm (by simpa [Range43] using hh) (fun h => by omega) rfl book.ED47Flat256Three
          simp only [Weight.score] at paid
          simp only [FifthJet.Trial.price42] at hs41
          have b0 : 4*zDen+512 ≤ degY := by linarith only [minY,hh]
          have b1 : degY=1536 := by exact dy
          have b2 : zDen=256 := by exact zz
          rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
          · rw [max_eq_left cut] at hs41
            have amount : 207219380480+290196*zDen+642797*degY+826460*nThree+905996*nOne ≤ 162456*degK+367092*degU+162324*degR+1812392*nLow := by
              linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
            exact .e40m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast amount)
          · rw [max_eq_right cut] at hs41
            have amount : 207219380480+155796*zDen+642797*degY+826460*nThree+905996*nOne ≤ 196056*degK+299892*degU+95124*degR+1812392*nLow := by
              linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
            exact .e40m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast amount)
        · have paid := allD rfl 0 256 ⟨80964,92137,39022,59841,172900,3297,6764,2490,0,0,206615,453198,226499,119886,303⟩ hα.symm (by simpa [Range43] using hh) (fun h => by omega) rfl book.ED47Flat256Four
          simp only [Weight.score] at paid
          simp only [FifthJet.Trial.price42] at hs41
          have b0 : 4*zDen+512 ≤ degY := by linarith only [minY,hh]
          have b1 : degY=2048 := by exact dy
          rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
          · rw [max_eq_left cut] at hs41
            have amount : 206915665792+294472*zDen+643393*degY+826460*nThree+905996*nOne ≤ 161928*degK+368548*degU+156088*degR+1812792*nLow := by
              linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
            exact .e41m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount)
          · rw [max_eq_right cut] at hs41
            have amount : 206915665792+158728*zDen+643393*degY+826460*nThree+905996*nOne ≤ 195864*degK+300676*degU+88216*degR+1812792*nLow := by
              linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
            exact .e41m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount)
        · have paid := allD rfl 0 256 ⟨57740,65861,27525,42868,123500,2144,4872,1740,0,0,147582,323670,161785,5390,217⟩ hα.symm (by simpa [Range43] using hh) (fun h => by omega) rfl book.ED47Flat256Five
          simp only [Weight.score] at paid
          simp only [FifthJet.Trial.price42] at hs41
          have b0 : 4*zDen+512 ≤ degY := by linarith only [minY,hh]
          have b1 : degY=2560 := by exact dy
          have b2 : zDen=512 := by exact zz
          rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
          · rw [max_eq_left cut] at hs41
            have amount : 147595313664+210468*zDen+459736*degY+590328*nThree+647140*nOne ≤ 115480*degK+263444*degU+110100*degR+1294680*nLow := by
              linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
            exact .e42m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast amount)
          · rw [max_eq_right cut] at hs41
            have amount : 147595313664+113252*zDen+459736*degY+590328*nThree+647140*nOne ≤ 139784*degK+214836*degU+61492*degR+1294680*nLow := by
              linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
            exact .e42m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast amount)
        · have paid := allD rfl 0 256 ⟨57736,65865,27502,42874,123500,2130,4875,1738,0,0,147582,323670,161785,0,217⟩ hα.symm (by simpa [Range43] using hh) (fun h => by omega) rfl book.ED47Flat256Big
          simp only [Weight.score] at paid
          simp only [FifthJet.Trial.price42] at hs41
          have b0 : 4*zDen+512 ≤ degY := by linarith only [minY,hh]
          have b1 : 3072 ≤ degY := by exact dy
          rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
          · rw [max_eq_left cut] at hs41
            have amount : 147594161152+210472*zDen+459752*degY+590328*nThree+647140*nOne ≤ 115472*degK+263460*degU+110008*degR+1294680*nLow := by
              linarith only [hk,hc,hl,hx,hi,paid,hs41,hh]
            exact .e43m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount)
          · rw [max_eq_right cut] at hs41
            have amount : 147594161152+113256*zDen+459752*degY+590328*nThree+647140*nOne ≤ 139776*degK+214852*degU+61400*degR+1294680*nLow := by
              linarith only [hk,hc,hl,hx,hi,paid,hs41,hh]
            exact .e43m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount)
      · rcases high44 hg with ⟨hh,dy,zz,cm⟩|⟨hh,dy,zz,cm⟩|⟨hh,dy,zz,cm⟩|dy
        · have paid := allD rfl 0 (-512) ⟨58028,65573,27930,42723,123500,2408,4787,1832,0,0,147582,323670,161785,247000,216⟩ hα.symm (by simpa [Range43] using hh) (fun _ => zz) rfl book.ED47Flat512One
          simp only [Weight.score] at paid
          simp only [FifthJet.Trial.price42] at hs41
          have b0 : 4*zDen+1024 ≤ degY := by linarith only [minY,hh]
          have b1 : degY=1024 := by exact dy
          have b2 : zDen=0 := by exact zz
          rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
          · rw [max_eq_left cut] at hs41
            have amount : 148178896032+209940*zDen+459520*degY+590328*nThree+647140*nOne ≤ 116056*degK+262292*degU+111720*degR+1294680*nLow := by
              linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
            exact .e44m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast amount)
          · rw [max_eq_right cut] at hs41
            have amount : 148178896032+113172*zDen+459520*degY+590328*nThree+647140*nOne ≤ 140248*degK+213908*degU+63336*degR+1294680*nLow := by
              linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
            exact .e44m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast amount)
        · have paid := allD rfl 0 (-512) ⟨58028,65573,27930,42723,123500,2408,4787,1832,0,0,147582,323670,161785,247001,216⟩ hα.symm (by simpa [Range43] using hh) (fun _ => zz) rfl book.ED47Flat512Two
          simp only [Weight.score] at paid
          simp only [FifthJet.Trial.price42] at hs41
          have b0 : 4*zDen+1024 ≤ degY := by linarith only [minY,hh]
          have b1 : degY=2048 := by exact dy
          have b2 : zDen=0 := by exact zz
          rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
          · rw [max_eq_left cut] at hs41
            have amount : 147926955008+209940*zDen+459520*degY+590328*nThree+647140*nOne ≤ 116056*degK+262292*degU+111720*degR+1294680*nLow := by
              linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
            exact .e45m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast amount)
          · rw [max_eq_right cut] at hs41
            have amount : 147926955008+113172*zDen+459520*degY+590328*nThree+647140*nOne ≤ 140248*degK+213908*degU+63336*degR+1294680*nLow := by
              linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
            exact .e45m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast amount)
        · have paid := allD rfl 0 1024 ⟨81273,91728,39601,59139,172900,3458,6406,2711,0,0,206615,453098,226499,224976,303⟩ hα.symm (by simpa [Range43] using hh) (fun h => by omega) rfl book.ED47Flat1024One
          simp only [Weight.score] at paid
          simp only [FifthJet.Trial.price42] at hs41
          have b0 : 4*zDen+2048 ≤ degY := by linarith only [minY,hh]
          have b1 : degY=2048 := by exact dy
          have b2 : zDen=0 := by exact zz
          rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
          · rw [max_eq_left cut] at hs41
            have amount : 207098127552+291568*zDen+643011*degY+826460*nThree+905996*nOne ≤ 162546*degK+366912*degU+158404*degR+1812392*nLow := by
              linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
            exact .e46m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast amount)
          · rw [max_eq_right cut] at hs41
            have amount : 207098127552+155824*zDen+643011*degY+826460*nThree+905996*nOne ≤ 196482*degK+299040*degU+90532*degR+1812392*nLow := by
              linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
            exact .e46m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast amount)
        · have hh : 512≤H := by clear * - hg;omega
          have paid := allD rfl 0 0 ⟨81212,91889,39493,58939,172900,3264,6364,2720,0,0,206615,453198,226499,0,303⟩ hα.symm (by simpa [Range43] using hg) (fun h => by omega) rfl book.ED47Flat512Big
          simp only [Weight.score] at paid
          simp only [FifthJet.Trial.price42] at hs41
          have b0 : 4*zDen+1024 ≤ degY := by linarith only [minY,hh]
          have b1 : 3072 ≤ degY := by exact dy
          rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
          · rw [max_eq_left cut] at hs41
            have amount : 206439899136+291040*zDen+643196*degY+826460*nThree+905996*nOne ≤ 162424*degK+367556*degU+157972*degR+1812792*nLow := by
              linarith only [hk,hc,hl,hx,hi,paid,hs41,hh]
            exact .e47m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount)
          · rw [max_eq_right cut] at hs41
            have amount : 206439899136+155296*zDen+643196*degY+826460*nThree+905996*nOne ≤ 196360*degK+299684*degU+90100*degR+1812792*nLow := by
              linarith only [hk,hc,hl,hx,hi,paid,hs41,hh]
            exact .e47m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount)
    · rcases sizes with hh|hh|hh|hh|hg
      · by_cases dy : degY≤15104
        · have cm := caps.level32 hh dy
          have paid := allD rfl 3 32 ⟨56916,66785,45166,28317,112068,13279,1376,1406,0,0,147582,323770,161785,235569,223⟩ (by clear * - hh hα; split at hα <;> omega) (by simpa [Range43] using hh) (fun h => by omega) rfl book.ED47D32Mid
          simp only [Weight.score] at paid
          simp only [FifthJet.Trial.price42] at hs41
          have b0 : 4*zDen+64 ≤ degY := by linarith only [minY,hh]
          have b1 : degY ≤ 15104 := by exact dy
          rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
          · rw [max_eq_left cut] at hs41
            have amount : 445912705920+538848*zDen+264825*degY+1770984*nThree+1941420*nOne ≤ 341496*degK+801420*degU+541992*degR+3885240*nLow := by
              linarith only [hs2,hk,hc,hl,hx,hi,paid,hs41,hh,cm]
            exact .e0m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount)
          · rw [max_eq_right cut] at hs41
            have amount : 445912705920+239136*zDen+264825*degY+1770984*nThree+1941420*nOne ≤ 416424*degK+651564*degU+392136*degR+3885240*nLow := by
              linarith only [hs2,hk,hc,hl,hx,hi,paid,hs41,hh,cm]
            exact .e0m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount)
        have dy : 15104≤degY := le_of_not_ge dy
        have paid := allD rfl 3 32 ⟨597577,637624,421337,258614,1235000,40911,0,27420,0,0,1475825,3235900,1617850,0,2101⟩ (by clear * - hh hα; split at hα <;> omega) (by simpa [Range43] using hh) (fun h => by omega) rfl book.ED47D32Big
        simp only [Weight.score] at paid
        simp only [FifthJet.Trial.price42] at hs41
        have b0 : 4*zDen+64 ≤ degY := by linarith only [minY,hh]
        have b1 : 15104 ≤ degY := by exact dy
        rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
        · rw [max_eq_left cut] at hs41
          have amount : 1425961406336+1866176*zDen+4577529*degY+5903300*nThree+6471400*nOne ≤ 1195154*degK+2550496*degU+1685348*degR+12943600*nLow := by
            linarith only [hs2,hk,hc,hl,hx,hi,paid,hs41,hh]
          exact .e1m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount)
        · rw [max_eq_right cut] at hs41
          have amount : 1425961406336+924928*zDen+4577529*degY+5903300*nThree+6471400*nOne ≤ 1430466*degK+2079872*degU+1214724*degR+12943600*nLow := by
            linarith only [hs2,hk,hc,hl,hx,hi,paid,hs41,hh]
          exact .e1m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount)
      · by_cases dy : degY≤8320 ∧ 5*joint≤8192+3*degY
        · obtain ⟨dy,cm⟩ := dy
          have paid := allD rfl 2 64 ⟨16933577,20116484,13605805,7713691,35483224,3017813,0,450021,0,0,44274750,97071060,48535500,41993873,75758⟩ (by clear * - hh hα; split at hα <;> omega) (by simpa [Range43] using hh) (fun h => by omega) rfl book.ED47D64Mid
          simp only [Weight.score] at paid
          simp only [FifthJet.Trial.price42] at hs41
          have b0 : 4*zDen+128 ≤ degY := by linarith only [minY,hh]
          have b1 : degY ≤ 8320 := by exact dy
          rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
          · rw [max_eq_left cut] at hs41
            have amount : 222175257086976+263183860*zDen+135368234*degY+885495000*nThree+970710000*nOne ≤ 169335770*degK+402329680*degU+272116100*degR+1941421200*nLow := by
              linarith only [hs2,hk,hc,hl,hx,hi,paid,hs41,hh,cm]
            exact .e2m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount)
          · rw [max_eq_right cut] at hs41
            have amount : 222175257086976+93485940*zDen+135368234*degY+885495000*nThree+970710000*nOne ≤ 211760250*degK+317480720*degU+187267140*degR+1941421200*nLow := by
              linarith only [hs2,hk,hc,hl,hx,hi,paid,hs41,hh,cm]
            exact .e2m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount)
        have dy : 65536+zDen≤8*degY := (caps.level64_47 hh).resolve_left dy
        have paid := allD rfl 2 64 ⟨81684,91277,60281,36833,172900,9103,0,2575,0,0,206615,453058,226499,0,347⟩ (by clear * - hh hα; split at hα <;> omega) (by simpa [Range43] using hh) (fun h => by omega) rfl book.ED47D64Big
        simp only [Weight.score] at paid
        simp only [FifthJet.Trial.price42] at hs41
        have b0 : 4*zDen+128 ≤ degY := by linarith only [minY,hh]
        have b1 : 65536+zDen ≤ 8*degY := by exact dy
        rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
        · rw [max_eq_left cut] at hs41
          have amount : 203662996992+253716*zDen+631342*degY+826460*nThree+905996*nOne ≤ 163368*degK+365108*degU+241124*degR+1812232*nLow := by
            linarith only [hs2,hk,hc,hl,hx,hi,paid,hs41,hh]
          exact .e3m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount)
        · rw [max_eq_right cut] at hs41
          have amount : 203662996992+98260*zDen+631342*degY+826460*nThree+905996*nOne ≤ 202232*degK+287380*degU+163396*degR+1812232*nLow := by
            linarith only [hs2,hk,hc,hl,hx,hi,paid,hs41,hh]
          exact .e3m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount)
      · rcases caps.level128_46 hh with ⟨dy,cm⟩|dy
        · have paid := allD rfl 3 128 ⟨1656402,2049199,1347238,775969,3650644,280606,3980,6910,0,0,4427475,9707700,4853550,4373120,8806⟩ (by clear * - hh hα; split at hα <;> omega) (by simpa [Range43] using hh) (fun h => by omega) rfl book.ED47D128Mid
          simp only [Weight.score] at paid
          simp only [FifthJet.Trial.price42] at hs41
          have b0 : 4*zDen+256 ≤ degY := by linarith only [minY,hh]
          have b1 : degY ≤ 4352 := by exact dy
          rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
          · rw [max_eq_left cut] at hs41
            have amount : 444518160384000+534258000*zDen+276165680*degY+1770990000*nThree+1941420000*nOne ≤ 331280400*degK+819679600*degU+538895200*degR+3883080000*nLow := by
              linarith only [hs2,hk,hc,hl,hx,hi,paid,hs41,hh,cm]
            exact .e4m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount)
          · rw [max_eq_right cut] at hs41
            have amount : 444518160384000+139749200*zDen+276165680*degY+1770990000*nThree+1941420000*nOne ≤ 429907600*degK+622425200*degU+341640800*degR+3883080000*nLow := by
              linarith only [hs2,hk,hc,hl,hx,hi,paid,hs41,hh,cm]
            exact .e4m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount)
        · have paid := allD rfl 3 128 ⟨2178786,2761515,1786104,1008689,4940000,313610,0,10714,0,0,5903300,12943100,6471400,0,11628⟩ (by clear * - hh hα; split at hα <;> omega) (by simpa [Range43] using hh) (fun h => by omega) rfl book.ED47D128Big
          simp only [Weight.score] at paid
          simp only [FifthJet.Trial.price42] at hs41
          have b0 : 4*zDen+256 ≤ degY := by linarith only [minY,hh]
          have b1 : 4608 ≤ degY := by exact dy
          rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
          · rw [max_eq_left cut] at hs41
            have amount : 5861123590144+7234348*zDen+17807756*degY+23613200*nThree+25885600*nOne ≤ 4357572*degK+11046060*degU+7144416*degR+51772400*nLow := by
              linarith only [hs2,hk,hc,hl,hx,hi,paid,hs41,hh]
            exact .e5m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount)
          · rw [max_eq_right cut] at hs41
            have amount : 5861123590144+2025004*zDen+17807756*degY+23613200*nThree+25885600*nOne ≤ 5659908*degK+8441388*degU+4539744*degR+51772400*nLow := by
              linarith only [hs2,hk,hc,hl,hx,hi,paid,hs41,hh]
            exact .e5m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount)
      · rcases caps.level256 hh with ⟨dy,zz,cm⟩|⟨dy,zz,cm⟩|⟨dy,zz,cm⟩|⟨dy,cm⟩|⟨dy,zz,cm⟩|dy
        · have paid := allD rfl 3 256 ⟨109789998,137210303,89900029,51156186,247000000,18060620,0,107626,0,0,295165000,647140300,323570000,294310124,605161⟩ (by clear * - hh hα; split at hα <;> omega) (by simpa [Range43] using hh) (fun h => by omega) rfl book.ED47D256One
          have hs41 := hs256 hh dy zz
          have hc : 4*c≤4*zDen+degY-512 := by
            clear * - cdv hh dy zz hc
            rw [hh] at cdv
            omega
          simp only [Weight.score] at paid
          simp only [FifthJet.Trial.price42] at hs41
          have b0 : 4*zDen+512 ≤ degY := by linarith only [minY,hh]
          have b1 : degY=512 := by exact dy
          have b2 : zDen=0 := by exact zz
          rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
          · rw [max_eq_left cut] at hs41
            have amount : 295869630191696+355565308*zDen+885109214*degY+1180660000*nThree+1294280000*nOne ≤ 219579996*degK+548841212*degU+359600116*degR+2588561200*nLow := by
              linarith only [hs2,hk,hc,hl,hx,hi,paid,hs41,hh,cm]
            exact .e6m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast amount)
          · rw [max_eq_right cut] at hs41
            have amount : 295869630191696+84453180*zDen+885109214*degY+1180660000*nThree+1294280000*nOne ≤ 287358028*degK+413285148*degU+224044052*degR+2588561200*nLow := by
              linarith only [hs2,hk,hc,hl,hx,hi,paid,hs41,hh,cm]
            exact .e6m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast amount)
        · have paid := allD rfl 3 256 ⟨549600,685601,449450,255718,1235000,90265,0,838,0,0,1475825,3235900,1617850,1385172,3016⟩ (by clear * - hh hα; split at hα <;> omega) (by simpa [Range43] using hh) (fun h => by omega) rfl book.ED47D256Two
          simp only [Weight.score] at paid
          simp only [FifthJet.Trial.price42] at hs41
          have b0 : 4*zDen+512 ≤ degY := by linarith only [minY,hh]
          have b1 : degY=1024 := by exact dy
          have b2 : zDen=0 := by exact zz
          rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
          · rw [max_eq_left cut] at hs41
            have amount : 1478144538624+1777324*zDen+4426657*degY+5903300*nThree+6471400*nOne ≤ 1099200*degK+2742404*degU+1797800*degR+12943600*nLow := by
              linarith only [hs2,hk,hc,hl,hx,hi,paid,hs41,hh,cm]
            exact .e7m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast amount)
          · rw [max_eq_right cut] at hs41
            have amount : 1478144538624+426156*zDen+4426657*degY+5903300*nThree+6471400*nOne ≤ 1436992*degK+2066820*degU+1122216*degR+12943600*nLow := by
              linarith only [hs2,hk,hc,hl,hx,hi,paid,hs41,hh,cm]
            exact .e7m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast amount)
        · have paid := allD rfl 3 256 ⟨1641226,2063807,1353573,760724,3705000,269852,293,7884,0,0,4427475,9707132,4853550,2994783,8761⟩ (by clear * - hh hα; split at hα <;> omega) (by simpa [Range43] using hh) (fun h => by omega) rfl book.ED47D256Three
          simp only [Weight.score] at paid
          simp only [FifthJet.Trial.price42] at hs41
          have b0 : 4*zDen+512 ≤ degY := by linarith only [minY,hh]
          have b1 : degY=1536 := by exact dy
          have b2 : zDen=256 := by exact zz
          rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
          · rw [max_eq_left cut] at hs41
            have amount : 4428279412608+5352244*zDen+13315724*degY+17709900*nThree+19414200*nOne ≤ 3282452*degK+8255228*degU+5414292*degR+38828528*nLow := by
              linarith only [hs2,hk,hc,hl,hx,hi,paid,hs41,hh,cm]
            exact .e8m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast amount)
          · rw [max_eq_right cut] at hs41
            have amount : 4428279412608+1427316*zDen+13315724*degY+17709900*nThree+19414200*nOne ≤ 4263684*degK+6292764*degU+3451828*degR+38828528*nLow := by
              linarith only [hs2,hk,hc,hl,hx,hi,paid,hs41,hh,cm]
            exact .e8m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast amount)
        · have paid := allD rfl 3 256 ⟨1094240,1375961,902382,507060,2470000,179902,196,5256,0,0,2951650,6471600,3235700,1996522,5841⟩ (by clear * - hh hα; split at hα <;> omega) (by simpa [Range43] using hh) (fun h => by omega) rfl book.ED47D256Four
          simp only [Weight.score] at paid
          simp only [FifthJet.Trial.price42] at hs41
          have b0 : 4*zDen+512 ≤ degY := by linarith only [minY,hh]
          have b1 : degY=2048 := by exact dy
          rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
          · rw [max_eq_left cut] at hs41
            have amount : 2948804496000+3567728*zDen+8877102*degY+11806600*nThree+12942800*nOne ≤ 2188480*degK+5503844*degU+3609528*degR+25886400*nLow := by
              linarith only [hs2,hk,hc,hl,hx,hi,paid,hs41,hh,cm]
            exact .e9m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount)
          · rw [max_eq_right cut] at hs41
            have amount : 2948804496000+950960*zDen+8877102*degY+11806600*nThree+12942800*nOne ≤ 2842672*degK+4195460*degU+2301144*degR+25886400*nLow := by
              linarith only [hs2,hk,hc,hl,hx,hi,paid,hs41,hh,cm]
            exact .e9m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount)
        · have paid := allD rfl 3 256 ⟨7695959,9594342,6189972,3638076,17290000,1139016,21961,0,0,0,20661550,45300100,22649900,0,42267⟩ (by clear * - hh hα; split at hα <;> omega) (by simpa [Range43] using hh) (fun h => by omega) rfl book.ED47D256Five
          simp only [Weight.score] at paid
          simp only [FifthJet.Trial.price42] at hs41
          have b0 : 4*zDen+512 ≤ degY := by linarith only [minY,hh]
          have b1 : degY=2560 := by exact dy
          have b2 : zDen=512 := by exact zz
          rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
          · rw [max_eq_left cut] at hs41
            have amount : 20611062851584+25288320*zDen+62103604*degY+82646200*nThree+90599600*nOne ≤ 15391918*degK+38377368*degU+24759888*degR+181200400*nLow := by
              linarith only [hs2,hk,hc,hl,hx,hi,paid,hs41,hh,cm]
            exact .e10m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast amount)
          · rw [max_eq_right cut] at hs41
            have amount : 20611062851584+6352704*zDen+62103604*degY+82646200*nThree+90599600*nOne ≤ 20125822*degK+28909560*degU+15292080*degR+181200400*nLow := by
              linarith only [hs2,hk,hc,hl,hx,hi,paid,hs41,hh,cm]
            exact .e10m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast amount)
        · have paid := allD rfl 3 256 ⟨164007,206594,134367,76107,370500,25115,76,705,0,0,442747,970810,485355,0,878⟩ (by clear * - hh hα; split at hα <;> omega) (by simpa [Range43] using hh) (fun h => by omega) rfl book.ED47D256Big
          simp only [Weight.score] at paid
          simp only [FifthJet.Trial.price42] at hs41
          have b0 : 4*zDen+512 ≤ degY := by linarith only [minY,hh]
          have b1 : 3072 ≤ degY := by exact dy
          rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
          · rw [max_eq_left cut] at hs41
            have amount : 441398745088+539124*zDen+1333260*degY+1770988*nThree+1941420*nOne ≤ 328014*degK+826376*degU+537468*degR+3883240*nLow := by
              linarith only [hs2,hk,hc,hl,hx,hi,paid,hs41,hh]
            exact .e11m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount)
          · rw [max_eq_right cut] at hs41
            have amount : 441398745088+145780*zDen+1333260*degY+1770988*nThree+1941420*nOne ≤ 426350*degK+629704*degU+340796*degR+3883240*nLow := by
              linarith only [hs2,hk,hc,hl,hx,hi,paid,hs41,hh]
            exact .e11m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount)
      · rcases high44 hg with ⟨hh,dy,zz,cm⟩|⟨hh,dy,zz,cm⟩|⟨hh,dy,zz,cm⟩|dy
        · have paid := allD rfl 3 (-512) ⟨221132,272969,178298,103691,494000,35200,449,528,0,0,590330,1294380,647140,988001,1195⟩ (by clear * - hh hα; split at hα <;> omega) (by simpa [Range43] using hh) (fun _ => zz) rfl book.ED47D512One
          simp only [Weight.score] at paid
          simp only [FifthJet.Trial.price42] at hs41
          have b0 : 4*zDen+1024 ≤ degY := by linarith only [minY,hh]
          have b1 : degY=1024 := by exact dy
          have b2 : zDen=0 := by exact zz
          rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
          · rw [max_eq_left cut] at hs41
            have amount : 591378104956+715252*zDen+1772972*degY+2361320*nThree+2588560*nOne ≤ 442264*degK+1091876*degU+713192*degR+5177520*nLow := by
              linarith only [hs2,hk,hc,hl,hx,hi,paid,hs41,hh,cm]
            exact .e12m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast amount)
          · rw [max_eq_right cut] at hs41
            have amount : 591378104956+179892*zDen+1772972*degY+2361320*nThree+2588560*nOne ≤ 576104*degK+824196*degU+445512*degR+5177520*nLow := by
              linarith only [hs2,hk,hc,hl,hx,hi,paid,hs41,hh,cm]
            exact .e12m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast amount)
        · have paid := allD rfl 3 (-512) ⟨221132,272969,178298,103691,494000,35200,449,528,0,0,590330,1294380,647140,988001,1195⟩ (by clear * - hh hα; split at hα <;> omega) (by simpa [Range43] using hh) (fun _ => zz) rfl book.ED47D512Two
          simp only [Weight.score] at paid
          simp only [FifthJet.Trial.price42] at hs41
          have b0 : 4*zDen+1024 ≤ degY := by linarith only [minY,hh]
          have b1 : degY=2048 := by exact dy
          have b2 : zDen=0 := by exact zz
          rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
          · rw [max_eq_left cut] at hs41
            have amount : 590370343936+715252*zDen+1772972*degY+2361320*nThree+2588560*nOne ≤ 442264*degK+1091876*degU+713192*degR+5177520*nLow := by
              linarith only [hs2,hk,hc,hl,hx,hi,paid,hs41,hh,cm]
            exact .e13m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast amount)
          · rw [max_eq_right cut] at hs41
            have amount : 590370343936+179892*zDen+1772972*degY+2361320*nThree+2588560*nOne ≤ 576104*degK+824196*degU+445512*degR+5177520*nLow := by
              linarith only [hs2,hk,hc,hl,hx,hi,paid,hs41,hh,cm]
            exact .e13m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast amount)
        · have paid := allD rfl 3 1024 ⟨1110041,1360160,895420,510683,2470000,172148,0,9802,0,0,2951650,6471600,3235700,2934640,5731⟩ (by clear * - hh hα; split at hα <;> omega) (by simpa [Range43] using hh) (fun h => by omega) rfl book.ED47D1024One
          simp only [Weight.score] at paid
          simp only [FifthJet.Trial.price42] at hs41
          have b0 : 4*zDen+2048 ≤ degY := by linarith only [minY,hh]
          have b1 : degY=2048 := by exact dy
          have b2 : zDen=0 := by exact zz
          rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
          · rw [max_eq_left cut] at hs41
            have amount : 2948870402624+3573660*zDen+8895710*degY+11806600*nThree+12942800*nOne ≤ 2220082*degK+5440640*degU+3581680*degR+25886400*nLow := by
              linarith only [hs2,hk,hc,hl,hx,hi,paid,hs41,hh,cm]
            exact .e14m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast amount)
          · rw [max_eq_right cut] at hs41
            have amount : 2948870402624+1006172*zDen+8895710*degY+11806600*nThree+12942800*nOne ≤ 2861954*degK+4156896*degU+2297936*degR+25886400*nLow := by
              linarith only [hs2,hk,hc,hl,hx,hi,paid,hs41,hh,cm]
            exact .e14m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast amount)
        · have hh : 512≤H := by clear * - hg;omega
          have paid := allD rfl 3 0 ⟨330341,410692,267118,153868,741000,49711,0,364,0,0,885495,1941452,970710,0,1819⟩ (by clear * - hh hα; split at hα <;> omega) (by simpa [Range43] using hg) (fun h => by omega) rfl book.ED47D512Big
          simp only [Weight.score] at paid
          simp only [FifthJet.Trial.price42] at hs41
          have b0 : 4*zDen+1024 ≤ degY := by linarith only [minY,hh]
          have b1 : 3072 ≤ degY := by exact dy
          rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
          · rw [max_eq_left cut] at hs41
            have amount : 882882807808+1074732*zDen+2659265*degY+3541980*nThree+3882840*nOne ≤ 660682*degK+1642768*degU+1068472*degR+7765808*nLow := by
              linarith only [hs2,hk,hc,hl,hx,hi,paid,hs41,hh]
            exact .e15m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount)
          · rw [max_eq_right cut] at hs41
            have amount : 882882807808+259820*zDen+2659265*degY+3541980*nThree+3882840*nOne ≤ 864410*degK+1235312*degU+661016*degR+7765808*nLow := by
              linarith only [hs2,hk,hc,hl,hx,hi,paid,hs41,hh]
            exact .e15m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount)
  · rcases sizes with hh|hh|hh|hh|hg
    · by_cases dy : degY≤15104
      · have cm := caps.level32 hh dy
        have paid := all 32 ⟨6183,6183,1459,5903,12350,3299,489,0,0,1584,14758,32373,16178,23619,264⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl book.ED47Aux32Mid
        simp only [Weight.score] at paid
        simp only [FifthJet.Trial.price42] at hs41
        have b0 : 4*zDen+64 ≤ degY := by linarith only [minY,hh]
        have b1 : degY ≤ 15104 := by exact dy
        have amount : 44673248640+4404*zDen+35907*degY+177096*nThree+194136*nOne ≤ 37098*degK+74196*degU+17508*degR+388476*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
        exact .e16m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount)
      have dy : 15104≤degY := le_of_not_ge dy
      have paid := all 32 ⟨12352,12352,2071,11699,24700,8113,492,0,0,3894,29516,64718,32357,0,649⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl book.ED47Aux32Big
      simp only [Weight.score] at paid
      simp only [FifthJet.Trial.price42] at hs41
      have b0 : 4*zDen+64 ≤ degY := by linarith only [minY,hh]
      have b1 : 15104 ≤ degY := by exact dy
      have amount : 28877846016-13716*zDen+84197*degY+118064*nThree+129428*nOne ≤ 24704*degK+49408*degU+8284*degR+258872*nLow := by
        linarith only [hk,hc,hl,hx,hi,paid,hs41,hh]
      exact .e17m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount)
    · by_cases dy : degY≤8320 ∧ 3*joint≤8448+degY
      · obtain ⟨dy,cm⟩ := dy
        have paid := all 64 ⟨24716,24716,5173,23449,40225,15427,1239,0,0,7410,59033,129460,64714,59753,1235⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl book.ED47Aux64Mid
        simp only [Weight.score] at paid
        simp only [FifthJet.Trial.price42] at hs41
        have b0 : 4*zDen+128 ≤ degY := by linarith only [minY,hh]
        have b1 : degY ≤ 8320 := by exact dy
        have amount : 178055831808-49140*zDen+160357*degY+708396*nThree+776568*nOne ≤ 148296*degK+296592*degU+62076*degR+1553520*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
        exact .e18m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount)
      have dy : 65536+zDen≤8*degY := (caps.level64_46 hh).resolve_left dy
      have paid := all 64 ⟨37052,37052,6525,35192,74100,23200,1839,0,0,11136,88549,194146,97071,0,1856⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl book.ED47Aux64Big
      simp only [Weight.score] at paid
      simp only [FifthJet.Trial.price42] at hs41
      have b0 : 4*zDen+128 ≤ degY := by linarith only [minY,hh]
      have b1 : 65536+zDen ≤ 8*degY := by exact dy
      have amount : 87487360768-29868*zDen+254640*degY+354196*nThree+388284*nOne ≤ 74104*degK+148208*degU+26100*degR+776584*nLow := by
        linarith only [hk,hc,hl,hx,hi,paid,hs41,hh]
      exact .e19m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount)
    · rcases caps.level128_46 hh with ⟨dy,cm⟩|dy
      · have paid := all 128 ⟨6176,6176,1209,5870,12350,3800,328,0,0,1824,14758,32359,16178,12389,304⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl book.ED47Aux128Mid
        simp only [Weight.score] at paid
        simp only [FifthJet.Trial.price42] at hs41
        have b0 : 4*zDen+256 ≤ degY := by linarith only [minY,hh]
        have b1 : degY ≤ 4352 := by exact dy
        have amount : 1482459786400-390800*zDen+1332196*degY+5903200*nThree+6471200*nOne ≤ 1235200*degK+2470400*degU+483600*degR+12943600*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
        exact .e20m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount)
      · have paid := all 128 ⟨24716,24716,4577,23451,49400,15403,1247,0,0,7398,59033,129460,64714,0,1233⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl book.ED47Aux128Big
        simp only [Weight.score] at paid
        simp only [FifthJet.Trial.price42] at hs41
        have b0 : 4*zDen+256 ≤ degY := by linarith only [minY,hh]
        have b1 : 4608 ≤ degY := by exact dy
        have amount : 58779614720-18548*zDen+169867*degY+236132*nThree+258856*nOne ≤ 49432*degK+98864*degU+18308*degR+517840*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid,hs41,hh]
        exact .e21m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount)
    · rcases caps.level256 hh with ⟨dy,zz,cm⟩|⟨dy,zz,cm⟩|⟨dy,zz,cm⟩|⟨dy,cm⟩|⟨dy,zz,cm⟩|dy
      · have paid := all 256 ⟨24716,24716,4818,23462,49400,15264,1291,0,0,7332,59033,129460,64714,69282,1222⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl book.ED47Aux256One
        simp only [Weight.score] at paid
        simp only [FifthJet.Trial.price42] at hs41
        have b0 : 4*zDen+512 ≤ degY := by linarith only [minY,hh]
        have b1 : degY=512 := by exact dy
        have b2 : zDen=0 := by exact zz
        have amount : 59308503416-16368*zDen+170116*degY+236132*nThree+258856*nOne ≤ 49432*degK+98864*degU+19272*degR+517840*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
        exact .e22m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast amount)
      · have paid := all 256 ⟨12366,12366,2409,11723,24700,7632,646,0,0,3666,29516,64746,32357,34641,611⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl book.ED47Aux256Two
        simp only [Weight.score] at paid
        simp only [FifthJet.Trial.price42] at hs41
        have b0 : 4*zDen+512 ≤ degY := by linarith only [minY,hh]
        have b1 : degY=1024 := by exact dy
        have b2 : zDen=0 := by exact zz
        have amount : 29619877376-8216*zDen+85058*degY+118064*nThree+129428*nOne ≤ 24732*degK+49464*degU+9636*degR+258984*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
        exact .e23m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast amount)
      · have paid := all 256 ⟨24716,24716,4779,23479,49400,15051,1359,0,0,7230,59033,129460,64714,34086,1205⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl book.ED47Aux256Three
        simp only [Weight.score] at paid
        simp only [FifthJet.Trial.price42] at hs41
        have b0 : 4*zDen+512 ≤ degY := by linarith only [minY,hh]
        have b1 : degY=1536 := by exact dy
        have b2 : zDen=256 := by exact zz
        have amount : 59197267712-14652*zDen+170499*degY+236132*nThree+258856*nOne ≤ 49432*degK+98864*degU+19116*degR+517840*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
        exact .e24m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast amount)
      · have paid := all 256 ⟨24716,24716,4779,23479,49400,15051,1359,0,0,7230,59033,129460,64714,34086,1205⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl book.ED47Aux256Four
        simp only [Weight.score] at paid
        simp only [FifthJet.Trial.price42] at hs41
        have b0 : 4*zDen+512 ≤ degY := by linarith only [minY,hh]
        have b1 : degY=2048 := by exact dy
        have amount : 59142730112-14652*zDen+170499*degY+236132*nThree+258856*nOne ≤ 49432*degK+98864*degU+19116*degR+517840*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
        exact .e25m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount)
      · have paid := all 256 ⟨24716,24716,4678,23479,49400,15056,1358,0,0,7230,59033,129460,64714,0,1205⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl book.ED47Aux256Five
        simp only [Weight.score] at paid
        simp only [FifthJet.Trial.price42] at hs41
        have b0 : 4*zDen+512 ≤ degY := by linarith only [minY,hh]
        have b1 : degY=2560 := by exact dy
        have b2 : zDen=512 := by exact zz
        have amount : 59050899456-15076*zDen+170494*degY+236132*nThree+258856*nOne ≤ 49432*degK+98864*degU+18712*degR+517840*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
        exact .e26m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast amount)
      · have paid := all 256 ⟨12366,12366,2339,11731,24700,7528,679,0,0,3618,29516,64746,32357,0,603⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl book.ED47Aux256Big
        simp only [Weight.score] at paid
        simp only [FifthJet.Trial.price42] at hs41
        have b0 : 4*zDen+512 ≤ degY := by linarith only [minY,hh]
        have b1 : 3072 ≤ degY := by exact dy
        have amount : 29507623936-7600*zDen+85242*degY+118064*nThree+129428*nOne ≤ 24732*degK+49464*degU+9356*degR+258984*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid,hs41,hh]
        exact .e27m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount)
    · rcases high44 hg with ⟨hh,dy,zz,cm⟩|⟨hh,dy,zz,cm⟩|⟨hh,dy,zz,cm⟩|dy
      · have paid := all (-512) ⟨12366,12366,2390,11731,24700,7527,679,0,0,0,29516,64746,32357,49400,603⟩ (by simpa [Range43] using hh) (fun _ => zz) rfl book.ED47Aux512One
        simp only [Weight.score] at paid
        simp only [FifthJet.Trial.price42] at hs41
        have b0 : 4*zDen+1024 ≤ degY := by linarith only [minY,hh]
        have b1 : degY=1024 := by exact dy
        have b2 : zDen=0 := by exact zz
        have amount : 29615076384+7080*zDen+85243*degY+118064*nThree+129428*nOne ≤ 24732*degK+49464*degU+9560*degR+258984*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
        exact .e28m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast amount)
      · have paid := all (-512) ⟨12366,12366,2390,11731,24700,7527,679,0,0,0,29516,64746,32357,49400,603⟩ (by simpa [Range43] using hh) (fun _ => zz) rfl book.ED47Aux512Two
        simp only [Weight.score] at paid
        simp only [FifthJet.Trial.price42] at hs41
        have b0 : 4*zDen+1024 ≤ degY := by linarith only [minY,hh]
        have b1 : degY=2048 := by exact dy
        have b2 : zDen=0 := by exact zz
        have amount : 29564688384+7080*zDen+85243*degY+118064*nThree+129428*nOne ≤ 24732*degK+49464*degU+9560*degR+258984*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
        exact .e29m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast amount)
      · have paid := all 1024 ⟨12366,12366,2367,11725,24700,7604,655,0,0,3654,29516,64746,32357,34683,609⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl book.ED47Aux1024One
        simp only [Weight.score] at paid
        simp only [FifthJet.Trial.price42] at hs41
        have b0 : 4*zDen+2048 ≤ degY := by linarith only [minY,hh]
        have b1 : degY=2048 := by exact dy
        have b2 : zDen=0 := by exact zz
        have amount : 29555610132-8152*zDen+85106*degY+118064*nThree+129428*nOne ≤ 24732*degK+49464*degU+9468*degR+258984*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
        exact .e30m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast amount)
      · have hh : 512≤H := by clear * - hg;omega
        have paid := all 0 ⟨12352,12352,2331,11739,24700,7613,652,0,0,3654,29516,64718,32357,0,609⟩ (by simpa [Range43] using hg) (fun h => by omega) rfl book.ED47Aux512Big
        simp only [Weight.score] at paid
        simp only [FifthJet.Trial.price42] at hs41
        have b0 : 4*zDen+1024 ≤ degY := by linarith only [minY,hh]
        have b1 : 3072 ≤ degY := by exact dy
        have amount : 29508263936-8276*zDen+85097*degY+118064*nThree+129428*nOne ≤ 24704*degK+49408*degU+9324*degR+258872*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid,hs41,hh]
        exact .e31m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount)
  · exact (ks rfl).elim

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end UnitOfEBook45
