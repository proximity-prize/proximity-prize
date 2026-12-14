import ProximityPrize.SubmissionBinaryLower.HasseCap41
import ProximityPrize.SubmissionBinaryLower.TerminalLocator6422
import ProximityPrize.SubmissionBinaryLower.AlphaSkipApply41
import ProximityPrize.SubmissionBinaryLower.AlphaPriceH32D40
import ProximityPrize.SubmissionBinaryLower.AlphaAccount40
import ProximityPrize.SubmissionBinaryLower.AlphaPriceH32E40
import ProximityPrize.SubmissionBinaryLower.AlphaPoint39
import ProximityPrize.SubmissionBinaryLower.AlphaAccount39
import ProximityPrize.SubmissionBinaryLower.AlphaWallJoint6438
import ProximityPrize.SubmissionBinaryLower.AlphaWallRows6436
import ProximityPrize.SubmissionBinaryLower.AlphaWallPoint6438
import ProximityPrize.SubmissionBinaryLower.JetNative
import ProximityPrize.SubmissionBinaryLower.AlphaWallPole6435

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

theorem native_terminal_wall1_window_global_6436
    (data : A.TerminalData B r) (p0 : s.P0 ≠ 0) (bn : D.gj 1 ≠ 0) (qn : q ≠ 0)
    (p2 : p ^ 2 = (D.gj 2 * D.gj 0).derivative)
    (q2 : q ^ 2 = (D.gj 2 * D.gj 1).derivative) (r2 : r ^ 2 = (D.gj 1 * D.gj 0).derivative)
    (Tn : T ≠ 0) (norm : (D.f1.map planeMap).eval (planeValue s) / planeMap (D.gj 2) =
      (planeMap Ndom) ^ 3 * R ^ 4 + (planeMap Ndom) ^ 4 * T ^ 4)
    (width : D.W_F + 1 - 5 * wY + 2 * (D.n0 + D.n1) < 457000)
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
    (special : t=.sp → B.den.natDegree=0 ∧ ∃ Q : K[X], Q≠0 ∧ Q.natDegree ≤ 256 ∧
       ∀ x : L, (J.map jK).eval x=0 → ((alphaY (C A.eta) B.num B.den).map jK).eval x=0 →
        (Q.map jK).eval x=0) :
    let degR : ℚ := spatialDegree R
    let zDen : ℚ := (B.den.natDegree : ℤ)
    let degK : ℚ := spatialDegree (nativeDeterminantValue p q r)
    let degY : ℚ := ((alphaY (C A.eta) B.num B.den).natDegree : ℤ)
    let degU : ℚ := (spatialDegree A.P : ℚ) + (spatialDegree B.next : ℚ) + degY
    let nLow : ℚ := ((D.n0 + D.n1 : ℕ) : ℤ)
    let nOne : ℚ := (D.n1 : ℤ)
    let nThree : ℚ := (D.n3 : ℤ)
    t.row40 (B6407LowTangent.nativeDegreeOne D) degR zDen degK degU degY nLow nOne nThree := by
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
  have minY : 4 * B.den.natDegree ≤ (alphaY (C A.eta) B.num B.den).natDegree := by
    have hj := A.locator_height_le_6422 B bn width j J e gPow dPow
    obtain ⟨low, high, ld, _, split⟩ := native_locator_exact_split j hj
    have deg := A.locator_degree_exact_6422 B j J e gPow dPow low high ld split
    rw [deg]
    exact (Nat.le_add_left _ _).trans (le_max_left _ _)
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
    orderOneSites D ∪ terminalSupport jet ∪ terminalSupport W ∪ terminalSupport R2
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
      0 ≤ (Point39.tariff39 t mode sel).score (ord x kV) (2 * ord x dV + ord x yV) (ord x gV - ord x rV)
        (ord x gV) (ord x yV) (terminalDerivativeCharge j J x) (H * ord x log)
        (H * (ord x Rexpr - |ord x root|)) (H * ord x jet) (ord x zV) (alphaThreeCredit D x)
        (squarePolarAllowance D x) (orderOneCredit D x) (if 0<ord x gV then ord x yV else 0) (H*ord x W) ∧
      (t=.h32 → mode=.e →
      0 ≤ Point39.degreeOneWeight.score (ord x kV) (2 * ord x dV + ord x yV) (ord x gV - ord x rV)
        (ord x gV) (ord x yV) (terminalDerivativeCharge j J x) (H * ord x log)
        (H * (ord x Rexpr - |ord x root|)) (H * ord x jet) (ord x zV) (alphaThreeCredit D x)
        (squarePolarAllowance D x) (orderOneCredit D x) (if 0<ord x gV then ord x yV else 0) (H*ord x W) + 777*degreeOneCredit D x) ∧
      (t=.h32 → mode=.d →
      0 ≤ Point39.degreeDWeight.score (ord x kV) (2 * ord x dV + ord x yV) (ord x gV - ord x rV)
        (ord x gV) (ord x yV) (terminalDerivativeCharge j J x) (H * ord x log)
        (H * (ord x Rexpr - |ord x root|)) (H * ord x jet) (ord x zV) (alphaThreeCredit D x)
        (squarePolarAllowance D x) (orderOneCredit D x) (if 0<ord x gV then ord x yV else 0) (H*ord x W) + 849*degreeOneCredit D x) ∧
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
      · rw [rootPlus hr1 x hb0] at jloc wloc
        refine ⟨jloc,wloc,?_⟩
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
      fun h => extended_constant_zero_6436 x B.den (special h).1
    have pay := local_wall1_I_6439 pr j level (ord x root) (H * ord x log)
      (ord x Rexpr - |ord x root|) (terminalDerivativeCharge j J x) t (orderOneCredit D x) mode (ord x jet)
      (Point39.select39 t sel) sel (ord x W) (Point39.uses39 t sel)
      range one0 one hs zd hGdiv hzdiv hc_eq hb_eq hΛ_lo hΛ_ev hh_lo hh_unit hh_4 hh_mod1 hh_pole
      jloc.forget pole wloc.forget strongPole hnear
    constructor
    · cases mode with
      | e => exact pay
      | d => exact pay
      | z =>
        rw [Point39.zScore39 t H]
        have zd' : Point39.oldWindow t H=.special → (data.pointNumbers x m).secondDenominator=0 := by
          have win : ∀ t' : Point39.Window, ∀ hh : ℤ, Point39.oldWindow t' hh=.special → t'=.sp := by
            intro t' hh
            by_cases h : hh=128 <;> cases t' <;> simp [Point39.oldWindow,h]
          exact fun h => zd (win t H h)
        refine local_wall1_I_6438 pr j level (ord x root) (H * ord x log)
          (ord x Rexpr - |ord x root|) (terminalDerivativeCharge j J x) (Point39.oldWindow t H) (orderOneCredit D x)
          .z (ord x jet) (Point39.oldBound39 t H range) one0 one hs zd' hGdiv hzdiv hc_eq hb_eq hΛ_lo hΛ_ev
          hh_lo hh_unit hh_4 hh_mod1 hh_pole jloc.forget ?_
        intro h1 h2 h3
        obtain ⟨hb0,ν,hν,boundν,hlν,hhν,hnν,vν,_⟩ := hnear h1 h2 h3
        exact ⟨hb0,ν,hν,boundν,hlν,hhν,hnν,vν⟩
    constructor
    · intro height32 isE
      subst t mode
      exact Point39.apply40 atSite rfl pr j level (ord x root) (H * ord x log)
        (ord x Rexpr - |ord x root|) (terminalDerivativeCharge j J x) (orderOneCredit D x) (ord x jet)
        sel (ord x W) Point39.degreeOneWeight 777 (by decide) rfl Point39.validH32E40
        range one0 one hs hGdiv hzdiv hc_eq hb_eq hΛ_lo hΛ_ev hh_lo hh_unit hh_4 hh_mod1 hh_pole
        jloc.forget pole wloc.forget hnear
    constructor
    · intro height32 isD
      subst t mode
      exact Point39.applyD40 atSite rfl pr j level (ord x root) (H * ord x log)
        (ord x Rexpr - |ord x root|) (terminalDerivativeCharge j J x) (orderOneCredit D x) (ord x jet)
        sel (ord x W) Point39.degreeDWeight 849 (by decide) rfl Point39.validH32D40
        range one0 one hs hGdiv hzdiv hc_eq hb_eq hΛ_lo hΛ_ev hh_lo hh_unit hh_4 hh_mod1 hh_pole
        jloc.forget pole wloc.forget hnear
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
      obtain ⟨w,z,wt,jt,yt,xt,uv,_,_,extra⟩ := hnearAll a b c
      exact ⟨w,z,wt,jt,yt,xt,uv,extra md ks⟩
  have hsum := Finset.sum_le_sum (fun x hx => (hpoint x hx).1)
  have hone_sum := sum_one_credit D sites hsub_one
  have hth_sum := sum_three_credit D cap sites hsub_th
  have hlow_sum := sum_allowance_le D sites
  have hc_cap := second_ratio_even_root_cap_tight A B j J e Jn en df gPow dPow sites
  have hR_cap := native_hasseR_global_divisor_cap A B j J e Jn gPow dPow root rn hRn sites hsub_R hsub_root
  have hlog_deg : spatialDegree log ≤ -1 := terminal_log_degree rn hdr
  have hlog_le0 : H * spatialDegree log ≤ 0 := by nlinarith only [hlog_deg, hHpos]
  obtain ⟨hdG, hdK, hdY, hdR, hdD⟩ := wall1_global_degrees data bn qn q2 width
  have hsum_R_mul :
      4 * (H * (∑ x ∈ sites, ord x Rexpr - ∑ x ∈ sites, |ord x root|)) ≤
        8 * (B.den.natDegree : ℤ) + ((alphaY (C A.eta) B.num B.den).natDegree : ℤ) := by
    rw [← Finset.sum_sub_distrib]
    simpa only [mul_assoc] using hR_cap
  have hdZ : spatialDegree zV = (B.den.natDegree : ℤ) := by
    unfold zV
    rw [spatialDegree_extend _ _ (nzK _ B.den_ne), spatialDegree_algebraMap]
  have joint : t=.sp →
      (∑ x ∈ sites, if 0<ord x gV then ord x yV else 0) ≤ (256:ℤ) := by
    intro h
    unfold gV yV NativeAlphaData.terminalY
    rw [gPow]
    exact joint_sites_6438 J _ j Jn (alphaY_separable (c:=C A.eta) B.coprime) (special h).2 sites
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
  rw [heq] at capW
  rw [mul_assoc] at capW
  simp only [Point39.Weight.score,Finset.sum_const_zero,Finset.sum_sub_distrib,
    Finset.sum_add_distrib,← Finset.mul_sum,
    terminal_sum_degree zV sites hsub_z,terminal_sum_degree gV sites hsub_g,terminal_sum_degree rV sites hsub_r,
    terminal_sum_degree kV sites hsub_k,terminal_sum_degree dV sites hsub_d,terminal_sum_degree yV sites hsub_y,
    terminal_sum_degree jet sites hsub_jet,terminal_sum_degree log sites hsub_log,terminal_sum_degree W sites hsub_W,
    hone_sum,hth_sum,hdZ] at hsum
  rw [hdG,hdY,hdR,hdD] at hsum
  have paid := Point39.row40_of_scores (B6407LowTangent.nativeDegreeOne D) t mode sel (spatialDegree R) (B.den.natDegree:ℤ)
      (spatialDegree (nativeDeterminantValue p q r)) U ((alphaY (C A.eta) B.num B.den).natDegree:ℤ)
      ((D.n0+D.n1:ℕ):ℤ) (D.n1:ℤ) (D.n3:ℤ) _ _ _ _ _ _ _ _ hdK hc_cap hlog_le0 hsum_R_mul jetCap hlow_sum
      joint (by positivity) capW hsum (fun n16 md ks => by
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
      (fun height32 isE => by
        subst mode
        have sum40 := Finset.sum_le_sum (fun x hx => (hpoint x hx).2.1 height32 rfl)
        simp only [Point39.Weight.score,Finset.sum_const_zero,Finset.sum_sub_distrib,
          Finset.sum_add_distrib,← Finset.mul_sum,
          terminal_sum_degree zV sites hsub_z,terminal_sum_degree gV sites hsub_g,terminal_sum_degree rV sites hsub_r,
          terminal_sum_degree kV sites hsub_k,terminal_sum_degree dV sites hsub_d,terminal_sum_degree yV sites hsub_y,
          terminal_sum_degree jet sites hsub_jet,terminal_sum_degree log sites hsub_log,terminal_sum_degree W sites hsub_W,
          hone_sum,hth_sum,hdZ] at sum40
        rw [hdG,hdY,hdR,hdD] at sum40
        exact Point39.degreeOne_row (B6407LowTangent.nativeDegreeOne D)
          (spatialDegree R) (B.den.natDegree:ℤ) (spatialDegree (nativeDeterminantValue p q r)) U
          ((alphaY (C A.eta) B.num B.den).natDegree:ℤ) ((D.n0+D.n1:ℕ):ℤ) (D.n1:ℤ) (D.n3:ℤ)
          _ _ _ _ _ _ _ _ _ hdK hc_cap hlog_le0 hsum_R_mul jetCap hlow_sum
          (sum_degreeOneCredit_le D sites) sum40) (fun height32 isD => by
        subst mode
        have sum40 := Finset.sum_le_sum (fun x hx => (hpoint x hx).2.2.1 height32 rfl)
        simp only [Point39.Weight.score,Finset.sum_const_zero,Finset.sum_sub_distrib,
          Finset.sum_add_distrib,← Finset.mul_sum,
          terminal_sum_degree zV sites hsub_z,terminal_sum_degree gV sites hsub_g,terminal_sum_degree rV sites hsub_r,
          terminal_sum_degree kV sites hsub_k,terminal_sum_degree dV sites hsub_d,terminal_sum_degree yV sites hsub_y,
          terminal_sum_degree jet sites hsub_jet,terminal_sum_degree log sites hsub_log,terminal_sum_degree W sites hsub_W,
          hone_sum,hth_sum,hdZ] at sum40
        rw [hdG,hdY,hdR,hdD] at sum40
        exact Point39.degreeD_row (B6407LowTangent.nativeDegreeOne D)
          (spatialDegree R) (B.den.natDegree:ℤ) (spatialDegree (nativeDeterminantValue p q r)) U
          ((alphaY (C A.eta) B.num B.den).natDegree:ℤ) ((D.n0+D.n1:ℕ):ℤ) (D.n1:ℤ) (D.n3:ℤ)
          _ _ _ _ _ _ _ _ _ hdK hc_cap hlog_le0 hsum_R_mul jetCap hlow_sum
          (sum_degreeOneCredit_le D sites) sum40)
  dsimp only
  unfold U at paid
  push_cast at paid ⊢
  exact paid

end GlobalBridge

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
