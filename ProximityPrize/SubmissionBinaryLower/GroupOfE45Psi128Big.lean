import ProximityPrize.SubmissionBinaryLower.GroupOfEBook45
import ProximityPrize.SubmissionBinaryLower.GroupOfHasseCap41
import ProximityPrize.SubmissionBinaryLower.GroupOfJMass46
import ProximityPrize.SubmissionBinaryLower.GroupOfTerminalJetNative44
import ProximityPrize.SubmissionBinaryLower.GroupOfGGlobal45
import ProximityPrize.SubmissionBinaryLower.GroupOfAlphaWallRows6436

-- Source unit EGlobal45.lean
section UnitOfEGlobal45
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

theorem native_terminal_wall1_window_global_E45
    (book : Point39.PriceBookE45) (data : A.TerminalData B r) (p0 : s.P0 ≠ 0) (bn : D.gj 1 ≠ 0) (qn : q ≠ 0)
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
    (zeros45 : FifthJet.Trial.ZeroE45 (J.map jK) (e.map jK) root) :
    let degR : ℚ := spatialDegree R
    let zDen : ℚ := (B.den.natDegree : ℤ)
    let degK : ℚ := spatialDegree (nativeDeterminantValue p q r)
    let degY : ℚ := ((alphaY (C A.eta) B.num B.den).natDegree : ℤ)
    let degU : ℚ := (spatialDegree A.P : ℚ) + (spatialDegree B.next : ℚ) + degY
    let nLow : ℚ := ((D.n0 + D.n1 : ℕ) : ℤ)
    let nOne : ℚ := (D.n1 : ℤ)
    let nThree : ℚ := (D.n3 : ℤ)
    Erows45 degR zDen degK degU degY nLow nOne nThree := by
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
    FifthJet.Trial.native_certificateE45 JL eL hJnL henL dfL copL root rn hr1 hdr H (B.den.natDegree:ℤ)
      Y41 hHpos denL Y41n capsL hdeg39 zeros45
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
        P'.V=0 → Point39.Valid43 t' (Point39.specE45 sel) P' →
      0 ≤ P'.score (ord x kV) (2 * ord x dV + ord x yV) (ord x gV - ord x rV)
        (ord x gV) (ord x yV) (terminalDerivativeCharge j J x) (H * ord x log)
        (H * (ord x Rexpr - |ord x root|)) (H * ord x jet) (ord x zV) (alphaThreeCredit D x)
        (squarePolarAllowance D x) (orderOneCredit D x) (if 0<ord x gV then ord x yV else 0) (H*ord x W)) ∧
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
    have wloc : FifthJet.Trial.HigherE45 sel ((data.pointNumbers x m).secondNumerator/H)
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
          FifthJet.Trial.HigherE45 sel ((data.pointNumbers x m).secondNumerator/H) (ord x root) ν (ord x W) ∧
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
          FifthJet.Trial.HigherE45 sel ((data.pointNumbers x m).secondNumerator/H) (ord x root) ν (ord x W) := by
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
      refine Point39.apply39 pr j level (ord x root) (H * ord x log)
        (ord x Rexpr - |ord x root|) (terminalDerivativeCharge j J x) t (orderOneCredit D x) mode (ord x jet)
        (Point39.selected43 t) sel (ord x W) (Point39.ready43 t mode sel retained)
        range one0 one hs zd hGdiv hzdiv hc_eq hb_eq hΛ_lo hΛ_ev hh_lo hh_unit hh_4 hh_mod1 hh_pole
        jloc.forget pole wloc.forget.1 strongPole ?_
      intro a b c
      obtain ⟨w,z,wt,jt,yt,xt,uv,ww,jj⟩ := hnear a b c
      exact ⟨w,z,wt,jt,yt,xt,uv,ww,jj.1⟩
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
      exact Point39.applyE45 pr j level (ord x root) (H * ord x log)
        (ord x Rexpr - |ord x root|) (terminalDerivativeCharge j J x) t' (orderOneCredit D x)
        mode (ord x jet) sel (ord x W) P' vz val rg one0 one hs zv hGdiv hzdiv hc_eq hb_eq hΛ_lo hΛ_ev
        hh_lo hh_unit hh_4 hh_mod1 hh_pole jloc.forget pole wloc.forget strongPole hnear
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
      exact wloc.1.2
    · obtain ⟨a,b,c⟩ := tloc md ks
      exact ⟨a,b,fun p => ⟨(c p).1,(c p).2.1,fun _ => by omega⟩⟩
    · intro a b c
      obtain ⟨w,z,wt,jt,yt,xt,uv,_,_,extra⟩ := hnearAll a b c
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
  rw [heq] at capW
  rw [mul_assoc] at capW
  have num43 : 2^j * J.natDegree = 524288+B.den.natDegree := by
    have d := (A.second_G_degree B bn width).2
    rw [gPow,natDegree_pow] at d
    exact d
  have caps44 := B6444Jet.caps46 A B j J e Jn en gPow dPow num43 sites
  have min43 : 4*(B.den.natDegree:ℤ)+2*H≤((alphaY (C A.eta) B.num B.den).natDegree:ℤ) := by
    unfold H
    rw [add_comm]
    exact_mod_cast minY43
  have paid := Point39.rowE45_of_scores book t mode sel H (spatialDegree R) (B.den.natDegree:ℤ)
      (spatialDegree (nativeDeterminantValue p q r)) U ((alphaY (C A.eta) B.num B.den).natDegree:ℤ)
      ((D.n0+D.n1:ℕ):ℤ) (D.n1:ℤ) (D.n3:ℤ) _ _ _ _ _ _ _ _ hdK hc_cap hlog_le0 hsum_R_mul jetCap hlow_sum
      (by positivity) capW (fun ret => by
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
          terminal_sum_degree jet sites hsub_jet,terminal_sum_degree log sites hsub_log,terminal_sum_degree W sites hsub_W,
          hone_sum,hth_sum,hdZ] at sum43
        rw [hdG,hdY,hdR,hdD] at sum43
        exact sum43)
  dsimp only
  unfold U at paid
  push_cast at paid ⊢
  exact paid

end GlobalBridge

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end UnitOfEGlobal45

-- Source unit E45Psi32Mid.lean
section UnitOfE45Psi32Mid
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 11500000
set_option maxRecDepth 5000
open Point39

theorem Point39.validE45Psi32Mid : Valid43 32 psiSpecE45 ⟨11294,13407,8569,6070,21692,2221,502,580,0,0,29516,64714,32357,46393,387⟩ := by
  constructor
  · intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Point39.Zero,psiSpecE45,zero_mul] at cost
    clear hsp

    have zlo : 32 ≤ H := by clear * - range; omega
    have vre : e+2*v ≤ r := by clear * - hr hp he hv hv3 hi; by_cases h : v=1 <;> omega
    have vrw : e+2*v-i ≤ r-w := by clear * - hi hv hw hv3 gap he; by_cases h : v=1 <;> omega
    have vk : 2*v-i ≤ K := by clear * - hi hK hv hv1 hv3; omega
    have vw : -i ≤ K+w := by clear * - hi hK hn; omega
    have pos : 11294*(K-r+w) ≤ 11294*K+13407*r-8569*w-21692*e-29516*v+64714*i-32357*b := by
      linarith only [vre,vrw,he.1,he.2,hi,bi,hv.1]
    have neg : -13407*(K-r+w)-21692 ≤ 11294*K+13407*r-8569*w-21692*e-29516*v+64714*i-32357*b := by
      linarith only [vk,vw,he.2,hi,bi,hv.1]
    have negE : (K-r+w)%2=0 → -13407*(K-r+w) ≤ 11294*K+13407*r-8569*w-21692*e-29516*v+64714*i-32357*b := by
      intro tm
      have hk : e+2*v-i ≤ K := by
        clear * - vk tm hi hv hp he so b0 hn hv3 src
        by_cases h : v=1
        · have := hv3 h; omega
        by_cases h : i=1
        · have := src h; omega
        omega
      have hu : e-i ≤ K+w := by clear * - tm hp he vw src hi hv; omega
      linarith only [hk,hu,he.1,hi,bi,hv.1]
    rcases cost with h|h|h|h|h|h|h|h
    · have bg := negE (by clear * - h mod16; omega)
      linarith only [bg,h,zlo,hc,hL,hX,hz]
    · have bg := negE (by clear * - h mod16; omega)
      linarith only [bg,h,zlo,hc,hL,hX,hz]
    · linarith only [pos,h,zlo,hc,hL,hX,hz]
    · linarith only [pos,h,zlo,hc,hL,hX,hz]
    · linarith only [pos,h,zlo,hc,hL,hX,hz]
    · have bg := negE (by clear * - h mod16; omega)
      linarith only [bg,h,zlo,hc,hL,hX,hz]
    · have bg := negE (by clear * - h mod16; omega)
      linarith only [bg,h,zlo,hc,hL,hX,hz]
    · by_cases eq : 4*(K-r+w)= -2*H
      · have bg := negE (by clear * - eq mod16; omega)
        linarith only [bg,h,zlo,hc,hL,hX,hz]
      have more : 4*(K-r+w)≤ -2*H-4 := by clear * - h eq mod16;omega
      linarith only [neg,h,zlo,more,hc,hL,hX,hz]
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hw hcase parity hY
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [psiSpecE45,one_mul] at hY
    have va : v≤a := by
      clear * - hv hi ha hv1
      by_cases v1 : v=1
      · have := (hv1 v1).1
        omega
      omega
    have residual : e≤2*K-w+4*i-4*v-b+r-w := by
      clear * - hw he so hp hi b0 bi
      by_cases iv : i=0 <;> omega
    have rG : G≤r := by clear * - hw hcase ha hG hH hi hv; omega
    have re : H+e≤r := by
      clear * - evenH hp he hG rG
      obtain ⟨l,hl⟩ := evenH
      omega
    have lo : 32 ≤ H := by clear * - range; omega
    have hiH : H ≤ 32 := by clear * - range; omega
    have bound : -6*H≤yT ∨ -6*H+4*(K-r+w)≤yT := by clear * - hY; omega
    clear hY
    rcases bound with hY|hY <;> rcases hcase with h|h
    · linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH]
    · rcases parity with pa|pa|pa <;> linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,pa,lo,hiH]
    · linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH]
    · rcases parity with pa|pa|pa <;> linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,pa,lo,hiH]
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG hkw hs3 hv3 hL0 hX0 hN
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Near,psiSpecE45] at hN
    obtain ⟨M,hM,hML,hMX,hhi,hY0,hY1⟩ := hN
    have hre : e ≤ r := by clear * - he hr hp; omega
    have hir : i ≤ r := by clear * - hv hi hr hre src; omega
    have hrv : 2*v ≤ r := by clear * - hv hi hr hv3; omega
    have hw1 : r=1 → w ≤ i := by clear * - hs3 hv; omega
    have lo : 32 ≤ H := by clear * - range; omega
    have hiH : H ≤ 32 := by clear * - range; omega
    have hf : 0 ≤ 11294*K+13407*r-8569*w+24701*e-29516*v+64714*i-32357*b := by
      clear * - hkw he hi hv hr hs3 b0 bi hp hre hrv hw1 src hv3
      by_cases sm : r ≤ 1
      · by_cases rr : r=1
        · have := hw1 rr
          omega
        omega
      by_cases odd : e=1
      · have ge : 3≤r := by omega
        linarith only [ge,odd,hkw,hs3,b0,bi,hi,hv.1,hv.2]
      have even : e=0 := by omega
      linarith only [sm,even,hkw,hs3,b0,bi,hi,hv.1,hv.2]
    rcases hG with h|h|h
    · have hd := hY1 h
      clear hY0 hY1 hhi
      rcases hd with u|u|u|u
      · rcases hM with hm|hm <;> linarith only [hm,u,h,ha,hkw,hs3,hc,hH,hz,bi,b0,hi,hv.1,hv.2,he.1,he.2,hL0,hX0,hf,hr,hre,hrv,hir,lo,hiH]
      · rcases hM with hm|hm <;> linarith only [hm,u,h,ha,hkw,hs3,hc,hH,hz,bi,b0,hi,hv.1,hv.2,he.1,he.2,hL0,hX0,hf,hr,hre,hrv,hir,lo,hiH]
      · have wr : 3*w≤2*r+3*i-4*v-b := by linarith only [so,hkw]
        have ve : i+v≤e := by
          have vp := hv3.2
          clear * - hi hv he vp src
          by_cases h : v=1
          · have := vp h; omega
          by_cases h : i=1
          · have := src h; omega
          omega
        have rh : H≤2*(r+i) := by
          rcases hM with hm|hm
          · linarith only [hm,ha,h,u.1,wr,hi,hv.1,b0,hH]
          · linarith only [hm,h,u.1]
        have ev : H+2*e≤2*r+4*i := by
          obtain ⟨l,hl⟩ := hv3.1
          clear * - hl hp rh he hi
          omega
        linarith only [h,u,hkw,hc,hz,bi,b0,hi,hv.1,hv.2,he.1,he.2,ve,lo,hiH,wr,ev]
      · linarith only [hf,h,hc,hz,u,hH]
    · have hY := hY0 (by clear * - h hH; omega)
      clear hY0 hY1
      rcases hM with hm|hm <;> by_cases big : 4*G-H < M
      · have hh := hhi big
        linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big]
      · linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big]
      · have hh := hhi big
        linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big]
      · linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big]
    · have hY := hY0 (by clear * - h hH; omega)
      clear hY0 hY1
      rcases hM with hm|hm <;> by_cases big : 4*G-H < M
      · have hh := hhi big
        linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big]
      · linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big]
      · have hh := hhi big
        linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big]
      · linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big]
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw hwr h2r h5 hmt hmt2 hmt3 ht
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Main,psiSpecE45] at hmt ht
    have rlo : 32≤H := by clear * - range; omega
    have rhi : H≤32 := by clear * - range; omega
    let s := 2*K-w+3*i-4*v-b
    let y := 3*r-2*G
    have hs0 : 0 ≤ s := by unfold s; linarith only [so]
    have hy : a-i+4*v ≤ y := by unfold y; linarith only [h2r,hwr]
    have hy' : 5*a+2*e-5*i-2 ≤ 3*y := by unfold y; linarith only [h5,hwr]
    have py : (y-e)%2=0 := by unfold y; clear * - hp; omega
    have hy3 : 3*(a-i)+e ≤ 2*y := by
      clear * - py hy hy' ha hi hv he src
      clear_value y
      by_cases h : i=1
      · have := src h
        have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := by omega
        rcases av with av|av|av|av|av <;> omega
      have iz : i=0 := by omega
      omega
    have ext : e+b ≤ s+a+i := by
      have par : (s-e-a-i-b)%2=0 := by unfold s; clear * - hwr hp; omega
      clear * - par hs0 ha hi hv he b0 bi
      clear_value s
      omega
    have va : v=1 → a=1 := fun h => (hv1 h).1
    have sy : (s-e-a-i-b)%2=0 := by unfold s; clear * - hwr hp; omega
    have yi : (y+2*G)%3=0 := by unfold y; omega
    have ie : i+v≤e := by
      clear * - he hi hv src sv
      by_cases vv : v=1
      · have := sv vv; omega
      by_cases ii : i=1
      · have := src ii; omega
      omega
    have cutU : 0≤534768*s+412524*a+240*H+1482060*e+368112*v+2278536*i-1406652*b := by
      clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
      clear_value s
      by_cases vv : v=1
      · have := va vv
        omega
      by_cases ii : i=1
      · by_cases bb : b=1 <;> omega
      by_cases ee : e=1 <;> omega
    unfold s at cutU
    have cutW : 0≤-715068*a+534768*y+32082*H+889236*e-1062576*v+2329704*i-1164852*b := by
      clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
      clear_value y
      by_cases vv : v=1
      · have := va vv
        omega
      by_cases ii : i=1
      · by_cases bb : b=1 <;> omega
      by_cases ee : e=1 <;> omega
    unfold y at cutW
    have cutY : 0≤-17532*a+32658*y+7848*H+148206*e-41568*v+286638*i-160260*b := by
      clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
      clear_value y
      by_cases vv : v=1
      · have := va vv
        omega
      by_cases ii : i=1
      · by_cases bb : b=1 <;> omega
      by_cases ee : e=1 <;> omega
    unfold y at cutY
    rcases hmc with h|h|h|h
    · obtain u|u|u|u|u|u|u|u := ht h
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h,u]
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h,u]
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h,u]
      · have modL : (s+3*a-3*i+4*v+b+4-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cutUM3 : 0≤534768*s+412524*a-2454*H+1482060*e+368112*v+2278536*i-1406652*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ 7≤a := by omega
          rcases av with av|av|av|av|av|av|av|av <;> by_cases ee : e=1 <;> omega
        unfold s at cutUM3
        linarith only [cutUM3,hwr,hL,hX,hc,hH,hz,so,h,u]
      · have modL : (s+3*a-3*i+4*v+b+8-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cutUM4 : 0≤534768*s+412524*a-12288*H+1482060*e+368112*v+2278536*i-1406652*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ 7≤a := by omega
          rcases av with av|av|av|av|av|av|av|av <;> by_cases ee : e=1 <;> omega
        unfold s at cutUM4
        linarith only [cutUM4,hwr,hL,hX,hc,hH,hz,so,h,u]
      · have modL : (s+3*a-3*i+4*v+b+2-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cutUM5 : 0≤534768*s+412524*a-59142*H+1482060*e+368112*v+2278536*i-1406652*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ 7≤a := by omega
          rcases av with av|av|av|av|av|av|av|av <;> by_cases ee : e=1 <;> omega
        unfold s at cutUM5
        linarith only [cutUM5,hwr,hL,hX,hc,hH,hz,so,h,u]
      · have modH : (y+64)%3=0 := by clear * - yi h range; omega
        have cutWM1 : 0≤-715068*a+534768*y-11022*H+889236*e-1062576*v+2329704*i-1164852*b := by
          clear * - he hi hv b0 bi ie ha va hy hy3 hy' py modH rlo rhi
          clear_value y
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ 7≤a := by omega
          rcases av with av|av|av|av|av|av|av|av <;> by_cases ee : e=1 <;> omega
        unfold y at cutWM1
        linarith only [cutWM1,hwr,hL,hX,hc,hH,hz,so,h,u]
      · have modH : (y+64)%3=0 := by clear * - yi h range; omega
        have cutWM1 : 0≤-715068*a+534768*y-11022*H+889236*e-1062576*v+2329704*i-1164852*b := by
          clear * - he hi hv b0 bi ie ha va hy hy3 hy' py modH rlo rhi
          clear_value y
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ 7≤a := by omega
          rcases av with av|av|av|av|av|av|av|av <;> by_cases ee : e=1 <;> omega
        unfold y at cutWM1
        linarith only [cutWM1,hwr,hL,hX,hc,hH,hz,so,h,u]
    · have vm := hmt (by linarith only [h.1,hH])
      rcases hmt2 h.1 with u|u|u
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u]
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u]
      · linarith only [cutW,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u]
    · have vm := hmt (by linarith only [h.1,hH])
      rcases hmt3 h.1 with u|u|u
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u.1]
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u]
      · linarith only [cutW,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u]
    · have vm := hmt (by linarith only [h.1,hH])
      by_cases lg : G≤5*H
      · linarith only [cutY,hwr,hL,hX,hc,hH,hz,so,h.1,h.2.1,h.2.2,lg,vm]
      · linarith only [cutY,hwr,hL,hX,hc,hH,hz,so,h.1,h.2.1,h.2.2,lg,vm]

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end UnitOfE45Psi32Mid

-- Source unit E45Psi32Big.lean
section UnitOfE45Psi32Big
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 11500000
set_option maxRecDepth 5000
open Point39

theorem Point39.validE45Psi32Big : Valid43 32 psiSpecE45 ⟨5636,6723,4291,2501,12350,418,0,310,0,0,14758,32365,16178,0,263⟩ := by
  constructor
  · intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Point39.Zero,psiSpecE45,zero_mul] at cost
    clear hsp

    have zlo : 32 ≤ H := by clear * - range; omega
    have vre : e+2*v ≤ r := by clear * - hr hp he hv hv3 hi; by_cases h : v=1 <;> omega
    have vrw : e+2*v-i ≤ r-w := by clear * - hi hv hw hv3 gap he; by_cases h : v=1 <;> omega
    have vk : 2*v-i ≤ K := by clear * - hi hK hv hv1 hv3; omega
    have vw : -i ≤ K+w := by clear * - hi hK hn; omega
    have pos : 5636*(K-r+w) ≤ 5636*K+6723*r-4291*w-12350*e-14758*v+32365*i-16178*b := by
      linarith only [vre,vrw,he.1,he.2,hi,bi,hv.1]
    have neg : -6723*(K-r+w)-12350 ≤ 5636*K+6723*r-4291*w-12350*e-14758*v+32365*i-16178*b := by
      linarith only [vk,vw,he.2,hi,bi,hv.1]
    have negE : (K-r+w)%2=0 → -6723*(K-r+w) ≤ 5636*K+6723*r-4291*w-12350*e-14758*v+32365*i-16178*b := by
      intro tm
      have hk : e+2*v-i ≤ K := by
        clear * - vk tm hi hv hp he so b0 hn hv3 src
        by_cases h : v=1
        · have := hv3 h; omega
        by_cases h : i=1
        · have := src h; omega
        omega
      have hu : e-i ≤ K+w := by clear * - tm hp he vw src hi hv; omega
      linarith only [hk,hu,he.1,hi,bi,hv.1]
    rcases cost with h|h|h|h|h|h|h|h
    · have bg := negE (by clear * - h mod16; omega)
      linarith only [bg,h,zlo,hc,hL,hX,hz]
    · have bg := negE (by clear * - h mod16; omega)
      linarith only [bg,h,zlo,hc,hL,hX,hz]
    · linarith only [pos,h,zlo,hc,hL,hX,hz]
    · linarith only [pos,h,zlo,hc,hL,hX,hz]
    · linarith only [pos,h,zlo,hc,hL,hX,hz]
    · have bg := negE (by clear * - h mod16; omega)
      linarith only [bg,h,zlo,hc,hL,hX,hz]
    · have bg := negE (by clear * - h mod16; omega)
      linarith only [bg,h,zlo,hc,hL,hX,hz]
    · by_cases eq : 4*(K-r+w)= -2*H
      · have bg := negE (by clear * - eq mod16; omega)
        linarith only [bg,h,zlo,hc,hL,hX,hz]
      have more : 4*(K-r+w)≤ -2*H-4 := by clear * - h eq mod16;omega
      linarith only [neg,h,zlo,more,hc,hL,hX,hz]
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hw hcase parity hY
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [psiSpecE45,one_mul] at hY
    have va : v≤a := by
      clear * - hv hi ha hv1
      by_cases v1 : v=1
      · have := (hv1 v1).1
        omega
      omega
    have residual : e≤2*K-w+4*i-4*v-b+r-w := by
      clear * - hw he so hp hi b0 bi
      by_cases iv : i=0 <;> omega
    have rG : G≤r := by clear * - hw hcase ha hG hH hi hv; omega
    have re : H+e≤r := by
      clear * - evenH hp he hG rG
      obtain ⟨l,hl⟩ := evenH
      omega
    have lo : 32 ≤ H := by clear * - range; omega
    have hiH : H ≤ 32 := by clear * - range; omega
    have bound : -6*H≤yT ∨ -6*H+4*(K-r+w)≤yT := by clear * - hY; omega
    clear hY
    rcases bound with hY|hY <;> rcases hcase with h|h
    · linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH]
    · rcases parity with pa|pa|pa <;> linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,pa,lo,hiH]
    · linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH]
    · rcases parity with pa|pa|pa <;> linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,pa,lo,hiH]
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG hkw hs3 hv3 hL0 hX0 hN
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Near,psiSpecE45] at hN
    obtain ⟨M,hM,hML,hMX,hhi,hY0,hY1⟩ := hN
    have hre : e ≤ r := by clear * - he hr hp; omega
    have hir : i ≤ r := by clear * - hv hi hr hre src; omega
    have hrv : 2*v ≤ r := by clear * - hv hi hr hv3; omega
    have hw1 : r=1 → w ≤ i := by clear * - hs3 hv; omega
    have lo : 32 ≤ H := by clear * - range; omega
    have hiH : H ≤ 32 := by clear * - range; omega
    have hf : 0 ≤ 5636*K+6723*r-4291*w-12350*e-14758*v+32365*i-16178*b := by
      clear * - hkw he hi hv hr hs3 b0 bi hp hre hrv hw1 src hv3
      by_cases sm : r ≤ 1
      · by_cases rr : r=1
        · have := hw1 rr
          omega
        omega
      by_cases odd : e=1
      · have ge : 3≤r := by omega
        linarith only [ge,odd,hkw,hs3,b0,bi,hi,hv.1,hv.2]
      have even : e=0 := by omega
      linarith only [sm,even,hkw,hs3,b0,bi,hi,hv.1,hv.2]
    rcases hG with h|h|h
    · have hd := hY1 h
      clear hY0 hY1 hhi
      rcases hd with u|u|u|u
      · rcases hM with hm|hm <;> linarith only [hm,u,h,ha,hkw,hs3,hc,hH,hz,bi,b0,hi,hv.1,hv.2,he.1,he.2,hL0,hX0,hf,hr,hre,hrv,hir,lo,hiH]
      · rcases hM with hm|hm <;> linarith only [hm,u,h,ha,hkw,hs3,hc,hH,hz,bi,b0,hi,hv.1,hv.2,he.1,he.2,hL0,hX0,hf,hr,hre,hrv,hir,lo,hiH]
      · have wr : 3*w≤2*r+3*i-4*v-b := by linarith only [so,hkw]
        have ve : i+v≤e := by
          have vp := hv3.2
          clear * - hi hv he vp src
          by_cases h : v=1
          · have := vp h; omega
          by_cases h : i=1
          · have := src h; omega
          omega
        have rh : H≤2*(r+i) := by
          rcases hM with hm|hm
          · linarith only [hm,ha,h,u.1,wr,hi,hv.1,b0,hH]
          · linarith only [hm,h,u.1]
        have ev : H+2*e≤2*r+4*i := by
          obtain ⟨l,hl⟩ := hv3.1
          clear * - hl hp rh he hi
          omega
        linarith only [h,u,hkw,hc,hz,bi,b0,hi,hv.1,hv.2,he.1,he.2,ve,lo,hiH,wr,ev]
      · linarith only [hf,h,hc,hz,u,hH]
    · have hY := hY0 (by clear * - h hH; omega)
      clear hY0 hY1
      rcases hM with hm|hm <;> by_cases big : 4*G-H < M
      · have hh := hhi big
        linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big]
      · linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big]
      · have hh := hhi big
        linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big]
      · linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big]
    · have hY := hY0 (by clear * - h hH; omega)
      clear hY0 hY1
      rcases hM with hm|hm <;> by_cases big : 4*G-H < M
      · have hh := hhi big
        linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big]
      · linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big]
      · have hh := hhi big
        linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big]
      · linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big]
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw hwr h2r h5 hmt hmt2 hmt3 ht
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Main,psiSpecE45] at hmt ht
    have rlo : 32≤H := by clear * - range; omega
    have rhi : H≤32 := by clear * - range; omega
    let s := 2*K-w+3*i-4*v-b
    let y := 3*r-2*G
    have hs0 : 0 ≤ s := by unfold s; linarith only [so]
    have hy : a-i+4*v ≤ y := by unfold y; linarith only [h2r,hwr]
    have hy' : 5*a+2*e-5*i-2 ≤ 3*y := by unfold y; linarith only [h5,hwr]
    have py : (y-e)%2=0 := by unfold y; clear * - hp; omega
    have hy3 : 3*(a-i)+e ≤ 2*y := by
      clear * - py hy hy' ha hi hv he src
      clear_value y
      by_cases h : i=1
      · have := src h
        have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := by omega
        rcases av with av|av|av|av|av <;> omega
      have iz : i=0 := by omega
      omega
    have ext : e+b ≤ s+a+i := by
      have par : (s-e-a-i-b)%2=0 := by unfold s; clear * - hwr hp; omega
      clear * - par hs0 ha hi hv he b0 bi
      clear_value s
      omega
    have va : v=1 → a=1 := fun h => (hv1 h).1
    have sy : (s-e-a-i-b)%2=0 := by unfold s; clear * - hwr hp; omega
    have yi : (y+2*G)%3=0 := by unfold y; omega
    have ie : i+v≤e := by
      clear * - he hi hv src sv
      by_cases vv : v=1
      · have := sv vv; omega
      by_cases ii : i=1
      · have := src ii; omega
      omega
    have cutU : 0≤267432*s+206676*a+17412*H-741000*e+184248*v+1139604*i-703248*b := by
      clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
      clear_value s
      by_cases vv : v=1
      · have := va vv
        omega
      by_cases ii : i=1
      · by_cases bb : b=1 <;> omega
      by_cases ee : e=1 <;> omega
    unfold s at cutU
    have cutW : 0≤-357372*a+267432*y+6024*H-444600*e-531288*v+1165140*i-582408*b := by
      clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
      clear_value y
      by_cases vv : v=1
      · have := va vv
        omega
      by_cases ii : i=1
      · by_cases bb : b=1 <;> omega
      have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ 7≤a := by omega
      rcases av with av|av|av|av|av|av|av|av <;> by_cases ee : e=1 <;> omega
    unfold y at cutW
    have cutY : 0≤-8838*a+16392*y+3564*H-74100*e-20916*v+143466*i-80160*b := by
      clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
      clear_value y
      by_cases vv : v=1
      · have := va vv
        omega
      by_cases ii : i=1
      · by_cases bb : b=1 <;> omega
      by_cases ee : e=1 <;> omega
    unfold y at cutY
    rcases hmc with h|h|h|h
    · obtain u|u|u|u|u|u|u|u := ht h
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h,u]
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h,u]
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h,u]
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h,u]
      · have modL : (s+3*a-3*i+4*v+b+8-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cutUM4 : 0≤267432*s+206676*a+16428*H-741000*e+184248*v+1139604*i-703248*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ 7≤a := by omega
          rcases av with av|av|av|av|av|av|av|av <;> by_cases ee : e=1 <;> omega
        unfold s at cutUM4
        linarith only [cutUM4,hwr,hL,hX,hc,hH,hz,so,h,u]
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h,u]
      · linarith only [cutW,hwr,hL,hX,hc,hH,hz,so,h,u]
      · linarith only [cutW,hwr,hL,hX,hc,hH,hz,so,h,u]
    · have vm := hmt (by linarith only [h.1,hH])
      rcases hmt2 h.1 with u|u|u
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u]
      · have modL : (s+3*a-3*i+4*v+b+4-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cutUM10 : 0≤267432*s+206676*a+16224*H-741000*e+184248*v+1139604*i-703248*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ 7≤a := by omega
          rcases av with av|av|av|av|av|av|av|av <;> by_cases ee : e=1 <;> omega
        unfold s at cutUM10
        linarith only [cutUM10,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u]
      · linarith only [cutW,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u]
    · have vm := hmt (by linarith only [h.1,hH])
      rcases hmt3 h.1 with u|u|u
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u.1]
      · have modL : (s+3*a-3*i+4*v+b+0-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cutUM16 : 0≤267432*s+206676*a+3060*H-741000*e+184248*v+1139604*i-703248*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          have opt : (v=1 ∧ a=1 ∧ e=1 ∧ i=0 ∧ b=0) ∨ (v=0 ∧ e=1 ∧ i=1 ∧ b=1) ∨
              (v=0 ∧ e=1 ∧ i=1 ∧ b=0) ∨ (v=0 ∧ e=1 ∧ i=0 ∧ b=0) ∨ (v=0 ∧ e=0 ∧ i=0 ∧ b=0) := by
            clear * - he hi hv b0 bi ie va
            by_cases vv : v=1
            · have := va vv
              omega
            omega
          rcases opt with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
          · omega
          all_goals
            have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := by omega
            rcases av with av|av|av|av|av <;> omega
        unfold s at cutUM16
        linarith only [cutUM16,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u]
      · linarith only [cutW,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u]
    · have vm := hmt (by linarith only [h.1,hH])
      by_cases lg : G≤5*H
      · linarith only [cutY,hwr,hL,hX,hc,hH,hz,so,h.1,h.2.1,h.2.2,lg,vm]
      · linarith only [cutY,hwr,hL,hX,hc,hH,hz,so,h.1,h.2.1,h.2.2,lg,vm]

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end UnitOfE45Psi32Big

-- Source unit E45Psi64Mid.lean
section UnitOfE45Psi64Mid
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 11500000
set_option maxRecDepth 5000
open Point39

theorem Point39.validE45Psi64Mid : Valid43 64 psiSpecE45 ⟨57661,65840,45618,25286,57122,9883,0,3543,0,0,147582,323570,161785,77344,2443⟩ := by
  constructor
  · intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Point39.Zero,psiSpecE45,zero_mul] at cost
    clear hsp

    have zlo : 64 ≤ H := by clear * - range; omega
    have vre : e+2*v ≤ r := by clear * - hr hp he hv hv3 hi; by_cases h : v=1 <;> omega
    have vrw : e+2*v-i ≤ r-w := by clear * - hi hv hw hv3 gap he; by_cases h : v=1 <;> omega
    have vk : 2*v-i ≤ K := by clear * - hi hK hv hv1 hv3; omega
    have vw : -i ≤ K+w := by clear * - hi hK hn; omega
    have pos : 57661*(K-r+w) ≤ 57661*K+65840*r-45618*w-57122*e-147582*v+323570*i-161785*b := by
      linarith only [vre,vrw,he.1,he.2,hi,bi,hv.1]
    have neg : -65840*(K-r+w)-57122 ≤ 57661*K+65840*r-45618*w-57122*e-147582*v+323570*i-161785*b := by
      linarith only [vk,vw,he.2,hi,bi,hv.1]
    have negE : (K-r+w)%2=0 → -65840*(K-r+w) ≤ 57661*K+65840*r-45618*w-57122*e-147582*v+323570*i-161785*b := by
      intro tm
      have hk : e+2*v-i ≤ K := by
        clear * - vk tm hi hv hp he so b0 hn hv3 src
        by_cases h : v=1
        · have := hv3 h; omega
        by_cases h : i=1
        · have := src h; omega
        omega
      have hu : e-i ≤ K+w := by clear * - tm hp he vw src hi hv; omega
      linarith only [hk,hu,he.1,hi,bi,hv.1]
    rcases cost with h|h|h|h|h|h|h|h
    · have bg := negE (by clear * - h mod16; omega)
      linarith only [bg,h,zlo,hc,hL,hX,hz]
    · have bg := negE (by clear * - h mod16; omega)
      linarith only [bg,h,zlo,hc,hL,hX,hz]
    · linarith only [pos,h,zlo,hc,hL,hX,hz]
    · linarith only [pos,h,zlo,hc,hL,hX,hz]
    · linarith only [pos,h,zlo,hc,hL,hX,hz]
    · have bg := negE (by clear * - h mod16; omega)
      linarith only [bg,h,zlo,hc,hL,hX,hz]
    · have bg := negE (by clear * - h mod16; omega)
      linarith only [bg,h,zlo,hc,hL,hX,hz]
    · by_cases eq : 4*(K-r+w)= -2*H
      · have bg := negE (by clear * - eq mod16; omega)
        linarith only [bg,h,zlo,hc,hL,hX,hz]
      have more : 4*(K-r+w)≤ -2*H-4 := by clear * - h eq mod16;omega
      linarith only [neg,h,zlo,more,hc,hL,hX,hz]
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hw hcase parity hY
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [psiSpecE45,one_mul] at hY
    have va : v≤a := by
      clear * - hv hi ha hv1
      by_cases v1 : v=1
      · have := (hv1 v1).1
        omega
      omega
    have residual : e≤2*K-w+4*i-4*v-b+r-w := by
      clear * - hw he so hp hi b0 bi
      by_cases iv : i=0 <;> omega
    have rG : G≤r := by clear * - hw hcase ha hG hH hi hv; omega
    have re : H+e≤r := by
      clear * - evenH hp he hG rG
      obtain ⟨l,hl⟩ := evenH
      omega
    have lo : 64 ≤ H := by clear * - range; omega
    have hiH : H ≤ 64 := by clear * - range; omega
    have bound : -6*H≤yT ∨ -6*H+4*(K-r+w)≤yT := by clear * - hY; omega
    clear hY
    rcases bound with hY|hY <;> rcases hcase with h|h
    · linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH]
    · rcases parity with pa|pa|pa <;> linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,pa,lo,hiH]
    · linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH]
    · rcases parity with pa|pa|pa <;> linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,pa,lo,hiH]
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG hkw hs3 hv3 hL0 hX0 hN
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Near,psiSpecE45] at hN
    obtain ⟨M,hM,hML,hMX,hhi,hY0,hY1⟩ := hN
    have hre : e ≤ r := by clear * - he hr hp; omega
    have hir : i ≤ r := by clear * - hv hi hr hre src; omega
    have hrv : 2*v ≤ r := by clear * - hv hi hr hv3; omega
    have hw1 : r=1 → w ≤ i := by clear * - hs3 hv; omega
    have lo : 64 ≤ H := by clear * - range; omega
    have hiH : H ≤ 64 := by clear * - range; omega
    have hf : 0 ≤ 57661*K+65840*r-45618*w+20222*e-147582*v+323570*i-161785*b := by
      clear * - hkw he hi hv hr hs3 b0 bi hp hre hrv hw1 src hv3
      by_cases sm : r ≤ 1
      · by_cases rr : r=1
        · have := hw1 rr
          omega
        omega
      by_cases odd : e=1
      · have ge : 3≤r := by omega
        linarith only [ge,odd,hkw,hs3,b0,bi,hi,hv.1,hv.2]
      have even : e=0 := by omega
      linarith only [sm,even,hkw,hs3,b0,bi,hi,hv.1,hv.2]
    rcases hG with h|h|h
    · have hd := hY1 h
      clear hY0 hY1 hhi
      rcases hd with u|u|u|u
      · rcases hM with hm|hm <;> linarith only [hm,u,h,ha,hkw,hs3,hc,hH,hz,bi,b0,hi,hv.1,hv.2,he.1,he.2,hL0,hX0,hf,hr,hre,hrv,hir,lo,hiH]
      · rcases hM with hm|hm <;> linarith only [hm,u,h,ha,hkw,hs3,hc,hH,hz,bi,b0,hi,hv.1,hv.2,he.1,he.2,hL0,hX0,hf,hr,hre,hrv,hir,lo,hiH]
      · have wr : 3*w≤2*r+3*i-4*v-b := by linarith only [so,hkw]
        have ve : i+v≤e := by
          have vp := hv3.2
          clear * - hi hv he vp src
          by_cases h : v=1
          · have := vp h; omega
          by_cases h : i=1
          · have := src h; omega
          omega
        have rh : H≤2*(r+i) := by
          rcases hM with hm|hm
          · linarith only [hm,ha,h,u.1,wr,hi,hv.1,b0,hH]
          · linarith only [hm,h,u.1]
        have ev : H+2*e≤2*r+4*i := by
          obtain ⟨l,hl⟩ := hv3.1
          clear * - hl hp rh he hi
          omega
        linarith only [h,u,hkw,hc,hz,bi,b0,hi,hv.1,hv.2,he.1,he.2,ve,lo,hiH,wr,ev]
      · linarith only [hf,h,hc,hz,u,hH]
    · have hY := hY0 (by clear * - h hH; omega)
      clear hY0 hY1
      rcases hM with hm|hm <;> by_cases big : 4*G-H < M
      · have hh := hhi big
        linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big]
      · linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big]
      · have hh := hhi big
        linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big]
      · linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big]
    · have hY := hY0 (by clear * - h hH; omega)
      clear hY0 hY1
      rcases hM with hm|hm <;> by_cases big : 4*G-H < M
      · have hh := hhi big
        linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big]
      · linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big]
      · have hh := hhi big
        linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big]
      · linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big]
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw hwr h2r h5 hmt hmt2 hmt3 ht
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Main,psiSpecE45] at hmt ht
    have rlo : 64≤H := by clear * - range; omega
    have rhi : H≤64 := by clear * - range; omega
    let s := 2*K-w+3*i-4*v-b
    let y := 3*r-2*G
    have hs0 : 0 ≤ s := by unfold s; linarith only [so]
    have hy : a-i+4*v ≤ y := by unfold y; linarith only [h2r,hwr]
    have hy' : 5*a+2*e-5*i-2 ≤ 3*y := by unfold y; linarith only [h5,hwr]
    have py : (y-e)%2=0 := by unfold y; clear * - hp; omega
    have hy3 : 3*(a-i)+e ≤ 2*y := by
      clear * - py hy hy' ha hi hv he src
      clear_value y
      by_cases h : i=1
      · have := src h
        have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := by omega
        rcases av with av|av|av|av|av <;> omega
      have iz : i=0 := by omega
      omega
    have ext : e+b ≤ s+a+i := by
      have par : (s-e-a-i-b)%2=0 := by unfold s; clear * - hwr hp; omega
      clear * - par hs0 ha hi hv he b0 bi
      clear_value s
      omega
    have va : v=1 → a=1 := fun h => (hv1 h).1
    have sy : (s-e-a-i-b)%2=0 := by unfold s; clear * - hwr hp; omega
    have yi : (y+2*G)%3=0 := by unfold y; omega
    have ie : i+v≤e := by
      clear * - he hi hv src sv
      by_cases vv : v=1
      · have := sv vv; omega
      by_cases ii : i=1
      · have := src ii; omega
      omega
    have cutU : 0≤2721360*s+1967340*a+540*H+1213320*e+2030520*v+11250120*i-6985740*b := by
      clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
      clear_value s
      by_cases vv : v=1
      · have := va vv
        omega
      by_cases ii : i=1
      · by_cases bb : b=1 <;> omega
      by_cases ee : e=1 <;> omega
    unfold s at cutU
    have cutW : 0≤-3718044*a+2721360*y+181695*H+727992*e-5312952*v+11648520*i-5824260*b := by
      clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
      clear_value y
      by_cases vv : v=1
      · have := va vv
        omega
      by_cases ii : i=1
      · by_cases bb : b=1 <;> omega
      by_cases ee : e=1 <;> omega
    unfold y at cutW
    have cutY : 0≤-100725*a+165255*y+52080*H+121332*e-193560*v+1422471*i-797727*b := by
      clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
      clear_value y
      by_cases vv : v=1
      · have := va vv
        omega
      by_cases ii : i=1
      · by_cases bb : b=1 <;> omega
      by_cases ee : e=1 <;> omega
    unfold y at cutY
    rcases hmc with h|h|h|h
    · obtain u|u|u|u|u|u|u|u := ht h
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h,u]
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h,u]
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h,u]
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h,u]
      · have modL : (s+3*a-3*i+4*v+b+6-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cutUM4 : 0≤2721360*s+1967340*a-71280*H+1213320*e+2030520*v+11250120*i-6985740*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ 7≤a := by omega
          rcases av with av|av|av|av|av|av|av|av <;> by_cases ee : e=1 <;> omega
        unfold s at cutUM4
        linarith only [cutUM4,hwr,hL,hX,hc,hH,hz,so,h,u]
      · have modL : (s+3*a-3*i+4*v+b+4-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cutUM5 : 0≤2721360*s+1967340*a-61305*H+1213320*e+2030520*v+11250120*i-6985740*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ 7≤a := by omega
          rcases av with av|av|av|av|av|av|av|av <;> by_cases ee : e=1 <;> omega
        unfold s at cutUM5
        linarith only [cutUM5,hwr,hL,hX,hc,hH,hz,so,h,u]
      · have modH : (y+128)%3=0 := by clear * - yi h range; omega
        have cutWM1 : 0≤-3718044*a+2721360*y-53805*H+727992*e-5312952*v+11648520*i-5824260*b := by
          clear * - he hi hv b0 bi ie ha va hy hy3 hy' py modH rlo rhi
          clear_value y
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ 7≤a := by omega
          rcases av with av|av|av|av|av|av|av|av <;> by_cases ee : e=1 <;> omega
        unfold y at cutWM1
        linarith only [cutWM1,hwr,hL,hX,hc,hH,hz,so,h,u]
      · have modH : (y+128)%3=0 := by clear * - yi h range; omega
        have cutWM1 : 0≤-3718044*a+2721360*y-53805*H+727992*e-5312952*v+11648520*i-5824260*b := by
          clear * - he hi hv b0 bi ie ha va hy hy3 hy' py modH rlo rhi
          clear_value y
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ 7≤a := by omega
          rcases av with av|av|av|av|av|av|av|av <;> by_cases ee : e=1 <;> omega
        unfold y at cutWM1
        linarith only [cutWM1,hwr,hL,hX,hc,hH,hz,so,h,u]
    · have vm := hmt (by linarith only [h.1,hH])
      rcases hmt2 h.1 with u|u|u
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u]
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u]
      · linarith only [cutW,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u]
    · have vm := hmt (by linarith only [h.1,hH])
      rcases hmt3 h.1 with u|u|u
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u.1]
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u]
      · linarith only [cutW,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u]
    · have vm := hmt (by linarith only [h.1,hH])
      by_cases lg : G≤5*H
      · linarith only [cutY,hwr,hL,hX,hc,hH,hz,so,h.1,h.2.1,h.2.2,lg,vm]
      · linarith only [cutY,hwr,hL,hX,hc,hH,hz,so,h.1,h.2.1,h.2.2,lg,vm]

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end UnitOfE45Psi64Mid

-- Source unit E45Psi64Big.lean
section UnitOfE45Psi64Big
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 11500000
set_option maxRecDepth 5000
open Point39

theorem Point39.validE45Psi64Big : Valid43 64 psiSpecE45 ⟨2286,2655,1763,1002,4940,258,0,140,0,0,5903,12943,6471,0,97⟩ := by
  constructor
  · intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Point39.Zero,psiSpecE45,zero_mul] at cost
    clear hsp

    have zlo : 64 ≤ H := by clear * - range; omega
    have vre : e+2*v ≤ r := by clear * - hr hp he hv hv3 hi; by_cases h : v=1 <;> omega
    have vrw : e+2*v-i ≤ r-w := by clear * - hi hv hw hv3 gap he; by_cases h : v=1 <;> omega
    have vk : 2*v-i ≤ K := by clear * - hi hK hv hv1 hv3; omega
    have vw : -i ≤ K+w := by clear * - hi hK hn; omega
    have pos : 2286*(K-r+w) ≤ 2286*K+2655*r-1763*w-4940*e-5903*v+12943*i-6471*b := by
      linarith only [vre,vrw,he.1,he.2,hi,bi,hv.1]
    have neg : -2655*(K-r+w)-4940 ≤ 2286*K+2655*r-1763*w-4940*e-5903*v+12943*i-6471*b := by
      linarith only [vk,vw,he.2,hi,bi,hv.1]
    have negE : (K-r+w)%2=0 → -2655*(K-r+w) ≤ 2286*K+2655*r-1763*w-4940*e-5903*v+12943*i-6471*b := by
      intro tm
      have hk : e+2*v-i ≤ K := by
        clear * - vk tm hi hv hp he so b0 hn hv3 src
        by_cases h : v=1
        · have := hv3 h; omega
        by_cases h : i=1
        · have := src h; omega
        omega
      have hu : e-i ≤ K+w := by clear * - tm hp he vw src hi hv; omega
      linarith only [hk,hu,he.1,hi,bi,hv.1]
    rcases cost with h|h|h|h|h|h|h|h
    · have bg := negE (by clear * - h mod16; omega)
      linarith only [bg,h,zlo,hc,hL,hX,hz]
    · have bg := negE (by clear * - h mod16; omega)
      linarith only [bg,h,zlo,hc,hL,hX,hz]
    · linarith only [pos,h,zlo,hc,hL,hX,hz]
    · linarith only [pos,h,zlo,hc,hL,hX,hz]
    · linarith only [pos,h,zlo,hc,hL,hX,hz]
    · have bg := negE (by clear * - h mod16; omega)
      linarith only [bg,h,zlo,hc,hL,hX,hz]
    · have bg := negE (by clear * - h mod16; omega)
      linarith only [bg,h,zlo,hc,hL,hX,hz]
    · by_cases eq : 4*(K-r+w)= -2*H
      · have bg := negE (by clear * - eq mod16; omega)
        linarith only [bg,h,zlo,hc,hL,hX,hz]
      have more : 4*(K-r+w)≤ -2*H-4 := by clear * - h eq mod16;omega
      linarith only [neg,h,zlo,more,hc,hL,hX,hz]
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hw hcase parity hY
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [psiSpecE45,one_mul] at hY
    have va : v≤a := by
      clear * - hv hi ha hv1
      by_cases v1 : v=1
      · have := (hv1 v1).1
        omega
      omega
    have residual : e≤2*K-w+4*i-4*v-b+r-w := by
      clear * - hw he so hp hi b0 bi
      by_cases iv : i=0 <;> omega
    have rG : G≤r := by clear * - hw hcase ha hG hH hi hv; omega
    have re : H+e≤r := by
      clear * - evenH hp he hG rG
      obtain ⟨l,hl⟩ := evenH
      omega
    have lo : 64 ≤ H := by clear * - range; omega
    have hiH : H ≤ 64 := by clear * - range; omega
    have bound : -6*H≤yT ∨ -6*H+4*(K-r+w)≤yT := by clear * - hY; omega
    clear hY
    rcases bound with hY|hY <;> rcases hcase with h|h
    · linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH]
    · rcases parity with pa|pa|pa <;> linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,pa,lo,hiH]
    · linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH]
    · rcases parity with pa|pa|pa <;> linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,pa,lo,hiH]
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG hkw hs3 hv3 hL0 hX0 hN
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Near,psiSpecE45] at hN
    obtain ⟨M,hM,hML,hMX,hhi,hY0,hY1⟩ := hN
    have hre : e ≤ r := by clear * - he hr hp; omega
    have hir : i ≤ r := by clear * - hv hi hr hre src; omega
    have hrv : 2*v ≤ r := by clear * - hv hi hr hv3; omega
    have hw1 : r=1 → w ≤ i := by clear * - hs3 hv; omega
    have lo : 64 ≤ H := by clear * - range; omega
    have hiH : H ≤ 64 := by clear * - range; omega
    have hf : 0 ≤ 2286*K+2655*r-1763*w-4940*e-5903*v+12943*i-6471*b := by
      clear * - hkw he hi hv hr hs3 b0 bi hp hre hrv hw1 src hv3
      by_cases sm : r ≤ 1
      · by_cases rr : r=1
        · have := hw1 rr
          omega
        omega
      by_cases odd : e=1
      · have ge : 3≤r := by omega
        linarith only [ge,odd,hkw,hs3,b0,bi,hi,hv.1,hv.2]
      have even : e=0 := by omega
      linarith only [sm,even,hkw,hs3,b0,bi,hi,hv.1,hv.2]
    rcases hG with h|h|h
    · have hd := hY1 h
      clear hY0 hY1 hhi
      rcases hd with u|u|u|u
      · rcases hM with hm|hm <;> linarith only [hm,u,h,ha,hkw,hs3,hc,hH,hz,bi,b0,hi,hv.1,hv.2,he.1,he.2,hL0,hX0,hf,hr,hre,hrv,hir,lo,hiH]
      · rcases hM with hm|hm <;> linarith only [hm,u,h,ha,hkw,hs3,hc,hH,hz,bi,b0,hi,hv.1,hv.2,he.1,he.2,hL0,hX0,hf,hr,hre,hrv,hir,lo,hiH]
      · have wr : 3*w≤2*r+3*i-4*v-b := by linarith only [so,hkw]
        have ve : i+v≤e := by
          have vp := hv3.2
          clear * - hi hv he vp src
          by_cases h : v=1
          · have := vp h; omega
          by_cases h : i=1
          · have := src h; omega
          omega
        have rh : H≤2*(r+i) := by
          rcases hM with hm|hm
          · linarith only [hm,ha,h,u.1,wr,hi,hv.1,b0,hH]
          · linarith only [hm,h,u.1]
        have ev : H+2*e≤2*r+4*i := by
          obtain ⟨l,hl⟩ := hv3.1
          clear * - hl hp rh he hi
          omega
        linarith only [h,u,hkw,hc,hz,bi,b0,hi,hv.1,hv.2,he.1,he.2,ve,lo,hiH,wr,ev]
      · linarith only [hf,h,hc,hz,u,hH]
    · have hY := hY0 (by clear * - h hH; omega)
      clear hY0 hY1
      rcases hM with hm|hm <;> by_cases big : 4*G-H < M
      · have hh := hhi big
        linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big]
      · linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big]
      · have hh := hhi big
        linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big]
      · linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big]
    · have hY := hY0 (by clear * - h hH; omega)
      clear hY0 hY1
      rcases hM with hm|hm <;> by_cases big : 4*G-H < M
      · have hh := hhi big
        linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big]
      · linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big]
      · have hh := hhi big
        linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big]
      · linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big]
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw hwr h2r h5 hmt hmt2 hmt3 ht
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Main,psiSpecE45] at hmt ht
    have rlo : 64≤H := by clear * - range; omega
    have rhi : H≤64 := by clear * - range; omega
    let s := 2*K-w+3*i-4*v-b
    let y := 3*r-2*G
    have hs0 : 0 ≤ s := by unfold s; linarith only [so]
    have hy : a-i+4*v ≤ y := by unfold y; linarith only [h2r,hwr]
    have hy' : 5*a+2*e-5*i-2 ≤ 3*y := by unfold y; linarith only [h5,hwr]
    have py : (y-e)%2=0 := by unfold y; clear * - hp; omega
    have hy3 : 3*(a-i)+e ≤ 2*y := by
      clear * - py hy hy' ha hi hv he src
      clear_value y
      by_cases h : i=1
      · have := src h
        have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := by omega
        rcases av with av|av|av|av|av <;> omega
      have iz : i=0 := by omega
      omega
    have ext : e+b ≤ s+a+i := by
      have par : (s-e-a-i-b)%2=0 := by unfold s; clear * - hwr hp; omega
      clear * - par hs0 ha hi hv he b0 bi
      clear_value s
      omega
    have va : v=1 → a=1 := fun h => (hv1 h).1
    have sy : (s-e-a-i-b)%2=0 := by unfold s; clear * - hwr hp; omega
    have yi : (y+2*G)%3=0 := by unfold y; omega
    have ie : i+v≤e := by
      clear * - he hi hv src sv
      by_cases vv : v=1
      · have := sv vv; omega
      by_cases ii : i=1
      · have := src ii; omega
      omega
    have cutU : 0≤107880*s+80700*a+8070*H-296400*e+77340*v+452940*i-280380*b := by
      clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
      clear_value s
      by_cases vv : v=1
      · have := va vv
        omega
      by_cases ii : i=1
      · by_cases bb : b=1 <;> omega
      by_cases ee : e=1 <;> omega
    unfold s at cutU
    have cutW : 0≤-145764*a+107880*y+1524*H-177840*e-212508*v+465948*i-232956*b := by
      clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
      clear_value y
      by_cases vv : v=1
      · have := va vv
        omega
      by_cases ii : i=1
      · by_cases bb : b=1 <;> omega
      have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ 7≤a := by omega
      rcases av with av|av|av|av|av|av|av|av <;> by_cases ee : e=1 <;> omega
    unfold y at cutW
    have cutY : 0≤-3720*a+6550*y+1588*H-29640*e-7986*v+57084*i-31968*b := by
      clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
      clear_value y
      by_cases vv : v=1
      · have := va vv
        omega
      by_cases ii : i=1
      · by_cases bb : b=1 <;> omega
      by_cases ee : e=1 <;> omega
    unfold y at cutY
    rcases hmc with h|h|h|h
    · obtain u|u|u|u|u|u|u|u := ht h
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h,u]
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h,u]
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h,u]
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h,u]
      · have modL : (s+3*a-3*i+4*v+b+6-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cutUM4 : 0≤107880*s+80700*a+2640*H-296400*e+77340*v+452940*i-280380*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ 7≤a := by omega
          rcases av with av|av|av|av|av|av|av|av <;> by_cases ee : e=1 <;> omega
        unfold s at cutUM4
        linarith only [cutUM4,hwr,hL,hX,hc,hH,hz,so,h,u]
      · have modL : (s+3*a-3*i+4*v+b+4-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cutUM5 : 0≤107880*s+80700*a+3030*H-296400*e+77340*v+452940*i-280380*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ 7≤a := by omega
          rcases av with av|av|av|av|av|av|av|av <;> by_cases ee : e=1 <;> omega
        unfold s at cutUM5
        linarith only [cutUM5,hwr,hL,hX,hc,hH,hz,so,h,u]
      · linarith only [cutW,hwr,hL,hX,hc,hH,hz,so,h,u]
      · have modH : (y+128)%3=0 := by clear * - yi h range; omega
        have cutWM1 : 0≤-145764*a+107880*y+1146*H-177840*e-212508*v+465948*i-232956*b := by
          clear * - he hi hv b0 bi ie ha va hy hy3 hy' py modH rlo rhi
          clear_value y
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ 7≤a := by omega
          rcases av with av|av|av|av|av|av|av|av <;> by_cases ee : e=1 <;> omega
        unfold y at cutWM1
        linarith only [cutWM1,hwr,hL,hX,hc,hH,hz,so,h,u]
    · have vm := hmt (by linarith only [h.1,hH])
      rcases hmt2 h.1 with u|u|u
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u]
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u]
      · linarith only [cutW,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u]
    · have vm := hmt (by linarith only [h.1,hH])
      rcases hmt3 h.1 with u|u|u
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u.1]
      · have modL : (s+3*a-3*i+4*v+b+0-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cutUM16 : 0≤107880*s+80700*a+360*H-296400*e+77340*v+452940*i-280380*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          have opt : (v=1 ∧ a=1 ∧ e=1 ∧ i=0 ∧ b=0) ∨ (v=0 ∧ e=1 ∧ i=1 ∧ b=1) ∨
              (v=0 ∧ e=1 ∧ i=1 ∧ b=0) ∨ (v=0 ∧ e=1 ∧ i=0 ∧ b=0) ∨ (v=0 ∧ e=0 ∧ i=0 ∧ b=0) := by
            clear * - he hi hv b0 bi ie va
            by_cases vv : v=1
            · have := va vv
              omega
            omega
          rcases opt with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
          · omega
          all_goals
            have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := by omega
            rcases av with av|av|av|av|av <;> omega
        unfold s at cutUM16
        linarith only [cutUM16,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u]
      · linarith only [cutW,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u]
    · have vm := hmt (by linarith only [h.1,hH])
      by_cases lg : G≤5*H
      · linarith only [cutY,hwr,hL,hX,hc,hH,hz,so,h.1,h.2.1,h.2.2,lg,vm]
      · linarith only [cutY,hwr,hL,hX,hc,hH,hz,so,h.1,h.2.1,h.2.2,lg,vm]

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end UnitOfE45Psi64Big

-- Source unit E45Psi128Mid.lean
section UnitOfE45Psi128Mid
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 11500000
set_option maxRecDepth 5000
open Point39

theorem Point39.validE45Psi128Mid : Valid43 128 psiSpecE45 ⟨6061,6290,4035,3034,11015,691,132,258,0,0,14758,32357,16178,13424,289⟩ := by
  constructor
  · intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Point39.Zero,psiSpecE45,zero_mul] at cost
    clear hsp

    have zlo : 128 ≤ H := by clear * - range; omega
    have vre : e+2*v ≤ r := by clear * - hr hp he hv hv3 hi; by_cases h : v=1 <;> omega
    have vrw : e+2*v-i ≤ r-w := by clear * - hi hv hw hv3 gap he; by_cases h : v=1 <;> omega
    have vk : 2*v-i ≤ K := by clear * - hi hK hv hv1 hv3; omega
    have vw : -i ≤ K+w := by clear * - hi hK hn; omega
    have pos : 6061*(K-r+w) ≤ 6061*K+6290*r-4035*w-11015*e-14758*v+32357*i-16178*b := by
      linarith only [vre,vrw,he.1,he.2,hi,bi,hv.1]
    have neg : -6290*(K-r+w)-11015 ≤ 6061*K+6290*r-4035*w-11015*e-14758*v+32357*i-16178*b := by
      linarith only [vk,vw,he.2,hi,bi,hv.1]
    have negE : (K-r+w)%2=0 → -6290*(K-r+w) ≤ 6061*K+6290*r-4035*w-11015*e-14758*v+32357*i-16178*b := by
      intro tm
      have hk : e+2*v-i ≤ K := by
        clear * - vk tm hi hv hp he so b0 hn hv3 src
        by_cases h : v=1
        · have := hv3 h; omega
        by_cases h : i=1
        · have := src h; omega
        omega
      have hu : e-i ≤ K+w := by clear * - tm hp he vw src hi hv; omega
      linarith only [hk,hu,he.1,hi,bi,hv.1]
    rcases cost with h|h|h|h|h|h|h|h
    · have bg := negE (by clear * - h mod16; omega)
      linarith only [bg,h,zlo,hc,hL,hX,hz]
    · have bg := negE (by clear * - h mod16; omega)
      linarith only [bg,h,zlo,hc,hL,hX,hz]
    · linarith only [pos,h,zlo,hc,hL,hX,hz]
    · linarith only [pos,h,zlo,hc,hL,hX,hz]
    · linarith only [pos,h,zlo,hc,hL,hX,hz]
    · have bg := negE (by clear * - h mod16; omega)
      linarith only [bg,h,zlo,hc,hL,hX,hz]
    · have bg := negE (by clear * - h mod16; omega)
      linarith only [bg,h,zlo,hc,hL,hX,hz]
    · by_cases eq : 4*(K-r+w)= -2*H
      · have bg := negE (by clear * - eq mod16; omega)
        linarith only [bg,h,zlo,hc,hL,hX,hz]
      have more : 4*(K-r+w)≤ -2*H-4 := by clear * - h eq mod16;omega
      linarith only [neg,h,zlo,more,hc,hL,hX,hz]
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hw hcase parity hY
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [psiSpecE45,one_mul] at hY
    have va : v≤a := by
      clear * - hv hi ha hv1
      by_cases v1 : v=1
      · have := (hv1 v1).1
        omega
      omega
    have residual : e≤2*K-w+4*i-4*v-b+r-w := by
      clear * - hw he so hp hi b0 bi
      by_cases iv : i=0 <;> omega
    have rG : G≤r := by clear * - hw hcase ha hG hH hi hv; omega
    have re : H+e≤r := by
      clear * - evenH hp he hG rG
      obtain ⟨l,hl⟩ := evenH
      omega
    have lo : 128 ≤ H := by clear * - range; omega
    have hiH : H ≤ 128 := by clear * - range; omega
    have bound : -6*H≤yT ∨ -6*H+4*(K-r+w)≤yT := by clear * - hY; omega
    clear hY
    rcases bound with hY|hY <;> rcases hcase with h|h
    · linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH]
    · rcases parity with pa|pa|pa <;> linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,pa,lo,hiH]
    · linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH]
    · rcases parity with pa|pa|pa <;> linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,pa,lo,hiH]
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG hkw hs3 hv3 hL0 hX0 hN
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Near,psiSpecE45] at hN
    obtain ⟨M,hM,hML,hMX,hhi,hY0,hY1⟩ := hN
    have hre : e ≤ r := by clear * - he hr hp; omega
    have hir : i ≤ r := by clear * - hv hi hr hre src; omega
    have hrv : 2*v ≤ r := by clear * - hv hi hr hv3; omega
    have hw1 : r=1 → w ≤ i := by clear * - hs3 hv; omega
    have lo : 128 ≤ H := by clear * - range; omega
    have hiH : H ≤ 128 := by clear * - range; omega
    have hf : 0 ≤ 6061*K+6290*r-4035*w+2409*e-14758*v+32357*i-16178*b := by
      clear * - hkw he hi hv hr hs3 b0 bi hp hre hrv hw1 src hv3
      by_cases sm : r ≤ 1
      · by_cases rr : r=1
        · have := hw1 rr
          omega
        omega
      by_cases odd : e=1
      · have ge : 3≤r := by omega
        linarith only [ge,odd,hkw,hs3,b0,bi,hi,hv.1,hv.2]
      have even : e=0 := by omega
      linarith only [sm,even,hkw,hs3,b0,bi,hi,hv.1,hv.2]
    rcases hG with h|h|h
    · have hd := hY1 h
      clear hY0 hY1 hhi
      rcases hd with u|u|u|u
      · rcases hM with hm|hm <;> linarith only [hm,u,h,ha,hkw,hs3,hc,hH,hz,bi,b0,hi,hv.1,hv.2,he.1,he.2,hL0,hX0,hf,hr,hre,hrv,hir,lo,hiH]
      · rcases hM with hm|hm <;> linarith only [hm,u,h,ha,hkw,hs3,hc,hH,hz,bi,b0,hi,hv.1,hv.2,he.1,he.2,hL0,hX0,hf,hr,hre,hrv,hir,lo,hiH]
      · have wr : 3*w≤2*r+3*i-4*v-b := by linarith only [so,hkw]
        have ve : i+v≤e := by
          have vp := hv3.2
          clear * - hi hv he vp src
          by_cases h : v=1
          · have := vp h; omega
          by_cases h : i=1
          · have := src h; omega
          omega
        have rh : H≤2*(r+i) := by
          rcases hM with hm|hm
          · linarith only [hm,ha,h,u.1,wr,hi,hv.1,b0,hH]
          · linarith only [hm,h,u.1]
        have ev : H+2*e≤2*r+4*i := by
          obtain ⟨l,hl⟩ := hv3.1
          clear * - hl hp rh he hi
          omega
        linarith only [h,u,hkw,hc,hz,bi,b0,hi,hv.1,hv.2,he.1,he.2,ve,lo,hiH,wr,ev]
      · linarith only [hf,h,hc,hz,u,hH]
    · have hY := hY0 (by clear * - h hH; omega)
      clear hY0 hY1
      rcases hM with hm|hm <;> by_cases big : 4*G-H < M
      · have hh := hhi big
        linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big]
      · linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big]
      · have hh := hhi big
        linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big]
      · linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big]
    · have hY := hY0 (by clear * - h hH; omega)
      clear hY0 hY1
      rcases hM with hm|hm <;> by_cases big : 4*G-H < M
      · have hh := hhi big
        linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big]
      · linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big]
      · have hh := hhi big
        linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big]
      · linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big]
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw hwr h2r h5 hmt hmt2 hmt3 ht
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Main,psiSpecE45] at hmt ht
    have rlo : 128≤H := by clear * - range; omega
    have rhi : H≤128 := by clear * - range; omega
    let s := 2*K-w+3*i-4*v-b
    let y := 3*r-2*G
    have hs0 : 0 ≤ s := by unfold s; linarith only [so]
    have hy : a-i+4*v ≤ y := by unfold y; linarith only [h2r,hwr]
    have hy' : 5*a+2*e-5*i-2 ≤ 3*y := by unfold y; linarith only [h5,hwr]
    have py : (y-e)%2=0 := by unfold y; clear * - hp; omega
    have hy3 : 3*(a-i)+e ≤ 2*y := by
      clear * - py hy hy' ha hi hv he src
      clear_value y
      by_cases h : i=1
      · have := src h
        have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := by omega
        rcases av with av|av|av|av|av <;> omega
      have iz : i=0 := by omega
      omega
    have ext : e+b ≤ s+a+i := by
      have par : (s-e-a-i-b)%2=0 := by unfold s; clear * - hwr hp; omega
      clear * - par hs0 ha hi hv he b0 bi
      clear_value s
      omega
    have va : v=1 → a=1 := fun h => (hv1 h).1
    have sy : (s-e-a-i-b)%2=0 := by unfold s; clear * - hwr hp; omega
    have yi : (y+2*G)%3=0 := by unfold y; omega
    have ie : i+v≤e := by
      clear * - he hi hv src sv
      by_cases vv : v=1
      · have := sv vv; omega
      by_cases ii : i=1
      · have := src ii; omega
      omega
    have cutU : 0≤269364*s+202332*a+90*H+144540*e+191976*v+1133328*i-701316*b := by
      clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
      clear_value s
      by_cases vv : v=1
      · have := va vv
        omega
      by_cases ii : i=1
      · by_cases bb : b=1 <;> omega
      by_cases ee : e=1 <;> omega
    unfold s at cutU
    have cutW : 0≤-363456*a+269364*y+10839*H+86724*e-531288*v+1164852*i-582408*b := by
      clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
      clear_value y
      by_cases vv : v=1
      · have := va vv
        omega
      by_cases ii : i=1
      · by_cases bb : b=1 <;> omega
      by_cases ee : e=1 <;> omega
    unfold y at cutW
    have cutY : 0≤-6027*a+14589*y+3828*H+14454*e-15816*v+139593*i-78885*b := by
      clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
      clear_value y
      by_cases vv : v=1
      · have := va vv
        omega
      by_cases ii : i=1
      · by_cases bb : b=1 <;> omega
      by_cases ee : e=1 <;> omega
    unfold y at cutY
    rcases hmc with h|h|h|h
    · obtain u|u|u|u|u|u|u|u := ht h
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h,u]
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h,u]
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h,u]
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h,u]
      · have modL : (s+3*a-3*i+4*v+b+2-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cutUM4 : 0≤269364*s+202332*a-2604*H+144540*e+191976*v+1133328*i-701316*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ 7≤a := by omega
          rcases av with av|av|av|av|av|av|av|av <;> by_cases ee : e=1 <;> omega
        unfold s at cutUM4
        linarith only [cutUM4,hwr,hL,hX,hc,hH,hz,so,h,u]
      · have modL : (s+3*a-3*i+4*v+b+8-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cutUM5 : 0≤269364*s+202332*a-4131*H+144540*e+191976*v+1133328*i-701316*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ 7≤a := by omega
          rcases av with av|av|av|av|av|av|av|av <;> by_cases ee : e=1 <;> omega
        unfold s at cutUM5
        linarith only [cutUM5,hwr,hL,hX,hc,hH,hz,so,h,u]
      · linarith only [cutW,hwr,hL,hX,hc,hH,hz,so,h,u]
      · have modH : (y+256)%3=0 := by clear * - yi h range; omega
        have cutWM1 : 0≤-363456*a+269364*y-1317*H+86724*e-531288*v+1164852*i-582408*b := by
          clear * - he hi hv b0 bi ie ha va hy hy3 hy' py modH rlo rhi
          clear_value y
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ 7≤a := by omega
          rcases av with av|av|av|av|av|av|av|av <;> by_cases ee : e=1 <;> omega
        unfold y at cutWM1
        linarith only [cutWM1,hwr,hL,hX,hc,hH,hz,so,h,u]
    · have vm := hmt (by linarith only [h.1,hH])
      rcases hmt2 h.1 with u|u|u
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u]
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u]
      · linarith only [cutW,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u]
    · have vm := hmt (by linarith only [h.1,hH])
      rcases hmt3 h.1 with u|u|u
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u.1]
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u]
      · linarith only [cutW,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u]
    · have vm := hmt (by linarith only [h.1,hH])
      by_cases lg : G≤5*H
      · linarith only [cutY,hwr,hL,hX,hc,hH,hz,so,h.1,h.2.1,h.2.2,lg,vm]
      · linarith only [cutY,hwr,hL,hX,hc,hH,hz,so,h.1,h.2.1,h.2.2,lg,vm]

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end UnitOfE45Psi128Mid

-- Source unit E45Psi128Big.lean
section UnitOfE45Psi128Big
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 11500000
set_option maxRecDepth 5000
open Point39

theorem Point39.validE45Psi128Big : Valid43 128 psiSpecE45 ⟨57505,66012,43494,26185,123500,6885,389,3332,0,0,147582,323586,161785,0,2441⟩ := by
  constructor
  · intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Point39.Zero,psiSpecE45,zero_mul] at cost
    clear hsp

    have zlo : 128 ≤ H := by clear * - range; omega
    have vre : e+2*v ≤ r := by clear * - hr hp he hv hv3 hi; by_cases h : v=1 <;> omega
    have vrw : e+2*v-i ≤ r-w := by clear * - hi hv hw hv3 gap he; by_cases h : v=1 <;> omega
    have vk : 2*v-i ≤ K := by clear * - hi hK hv hv1 hv3; omega
    have vw : -i ≤ K+w := by clear * - hi hK hn; omega
    have pos : 57505*(K-r+w) ≤ 57505*K+66012*r-43494*w-123500*e-147582*v+323586*i-161785*b := by
      linarith only [vre,vrw,he.1,he.2,hi,bi,hv.1]
    have neg : -66012*(K-r+w)-123500 ≤ 57505*K+66012*r-43494*w-123500*e-147582*v+323586*i-161785*b := by
      linarith only [vk,vw,he.2,hi,bi,hv.1]
    have negE : (K-r+w)%2=0 → -66012*(K-r+w) ≤ 57505*K+66012*r-43494*w-123500*e-147582*v+323586*i-161785*b := by
      intro tm
      have hk : e+2*v-i ≤ K := by
        clear * - vk tm hi hv hp he so b0 hn hv3 src
        by_cases h : v=1
        · have := hv3 h; omega
        by_cases h : i=1
        · have := src h; omega
        omega
      have hu : e-i ≤ K+w := by clear * - tm hp he vw src hi hv; omega
      linarith only [hk,hu,he.1,hi,bi,hv.1]
    rcases cost with h|h|h|h|h|h|h|h
    · have bg := negE (by clear * - h mod16; omega)
      linarith only [bg,h,zlo,hc,hL,hX,hz]
    · have bg := negE (by clear * - h mod16; omega)
      linarith only [bg,h,zlo,hc,hL,hX,hz]
    · linarith only [pos,h,zlo,hc,hL,hX,hz]
    · linarith only [pos,h,zlo,hc,hL,hX,hz]
    · linarith only [pos,h,zlo,hc,hL,hX,hz]
    · have bg := negE (by clear * - h mod16; omega)
      linarith only [bg,h,zlo,hc,hL,hX,hz]
    · have bg := negE (by clear * - h mod16; omega)
      linarith only [bg,h,zlo,hc,hL,hX,hz]
    · by_cases eq : 4*(K-r+w)= -2*H
      · have bg := negE (by clear * - eq mod16; omega)
        linarith only [bg,h,zlo,hc,hL,hX,hz]
      have more : 4*(K-r+w)≤ -2*H-4 := by clear * - h eq mod16;omega
      linarith only [neg,h,zlo,more,hc,hL,hX,hz]
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hw hcase parity hY
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [psiSpecE45,one_mul] at hY
    have va : v≤a := by
      clear * - hv hi ha hv1
      by_cases v1 : v=1
      · have := (hv1 v1).1
        omega
      omega
    have residual : e≤2*K-w+4*i-4*v-b+r-w := by
      clear * - hw he so hp hi b0 bi
      by_cases iv : i=0 <;> omega
    have rG : G≤r := by clear * - hw hcase ha hG hH hi hv; omega
    have re : H+e≤r := by
      clear * - evenH hp he hG rG
      obtain ⟨l,hl⟩ := evenH
      omega
    have lo : 128 ≤ H := by clear * - range; omega
    have hiH : H ≤ 128 := by clear * - range; omega
    have bound : -6*H≤yT ∨ -6*H+4*(K-r+w)≤yT := by clear * - hY; omega
    clear hY
    rcases bound with hY|hY <;> rcases hcase with h|h
    · linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH]
    · rcases parity with pa|pa|pa <;> linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,pa,lo,hiH]
    · linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH]
    · rcases parity with pa|pa|pa <;> linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,pa,lo,hiH]
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG hkw hs3 hv3 hL0 hX0 hN
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Near,psiSpecE45] at hN
    obtain ⟨M,hM,hML,hMX,hhi,hY0,hY1⟩ := hN
    have hre : e ≤ r := by clear * - he hr hp; omega
    have hir : i ≤ r := by clear * - hv hi hr hre src; omega
    have hrv : 2*v ≤ r := by clear * - hv hi hr hv3; omega
    have hw1 : r=1 → w ≤ i := by clear * - hs3 hv; omega
    have lo : 128 ≤ H := by clear * - range; omega
    have hiH : H ≤ 128 := by clear * - range; omega
    have hf : 0 ≤ 57505*K+66012*r-43494*w-123500*e-147582*v+323586*i-161785*b := by
      clear * - hkw he hi hv hr hs3 b0 bi hp hre hrv hw1 src hv3
      by_cases sm : r ≤ 1
      · by_cases rr : r=1
        · have := hw1 rr
          omega
        omega
      by_cases odd : e=1
      · have ge : 3≤r := by omega
        linarith only [ge,odd,hkw,hs3,b0,bi,hi,hv.1,hv.2]
      have even : e=0 := by omega
      linarith only [sm,even,hkw,hs3,b0,bi,hi,hv.1,hv.2]
    rcases hG with h|h|h
    · have hd := hY1 h
      clear hY0 hY1 hhi
      rcases hd with u|u|u|u
      · rcases hM with hm|hm <;> linarith only [hm,u,h,ha,hkw,hs3,hc,hH,hz,bi,b0,hi,hv.1,hv.2,he.1,he.2,hL0,hX0,hf,hr,hre,hrv,hir,lo,hiH]
      · rcases hM with hm|hm <;> linarith only [hm,u,h,ha,hkw,hs3,hc,hH,hz,bi,b0,hi,hv.1,hv.2,he.1,he.2,hL0,hX0,hf,hr,hre,hrv,hir,lo,hiH]
      · have wr : 3*w≤2*r+3*i-4*v-b := by linarith only [so,hkw]
        have ve : i+v≤e := by
          have vp := hv3.2
          clear * - hi hv he vp src
          by_cases h : v=1
          · have := vp h; omega
          by_cases h : i=1
          · have := src h; omega
          omega
        have rh : H≤2*(r+i) := by
          rcases hM with hm|hm
          · linarith only [hm,ha,h,u.1,wr,hi,hv.1,b0,hH]
          · linarith only [hm,h,u.1]
        have ev : H+2*e≤2*r+4*i := by
          obtain ⟨l,hl⟩ := hv3.1
          clear * - hl hp rh he hi
          omega
        linarith only [h,u,hkw,hc,hz,bi,b0,hi,hv.1,hv.2,he.1,he.2,ve,lo,hiH,wr,ev]
      · linarith only [hf,h,hc,hz,u,hH]
    · have hY := hY0 (by clear * - h hH; omega)
      clear hY0 hY1
      rcases hM with hm|hm <;> by_cases big : 4*G-H < M
      · have hh := hhi big
        linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big]
      · linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big]
      · have hh := hhi big
        linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big]
      · linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big]
    · have hY := hY0 (by clear * - h hH; omega)
      clear hY0 hY1
      rcases hM with hm|hm <;> by_cases big : 4*G-H < M
      · have hh := hhi big
        linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big]
      · linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big]
      · have hh := hhi big
        linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big]
      · linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big]
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw hwr h2r h5 hmt hmt2 hmt3 ht
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Main,psiSpecE45] at hmt ht
    have rlo : 128≤H := by clear * - range; omega
    have rhi : H≤128 := by clear * - range; omega
    let s := 2*K-w+3*i-4*v-b
    let y := 3*r-2*G
    have hs0 : 0 ≤ s := by unfold s; linarith only [so]
    have hy : a-i+4*v ≤ y := by unfold y; linarith only [h2r,hwr]
    have hy' : 5*a+2*e-5*i-2 ≤ 3*y := by unfold y; linarith only [h5,hwr]
    have py : (y-e)%2=0 := by unfold y; clear * - hp; omega
    have hy3 : 3*(a-i)+e ≤ 2*y := by
      clear * - py hy hy' ha hi hv he src
      clear_value y
      by_cases h : i=1
      · have := src h
        have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := by omega
        rcases av with av|av|av|av|av <;> omega
      have iz : i=0 := by omega
      omega
    have ext : e+b ≤ s+a+i := by
      have par : (s-e-a-i-b)%2=0 := by unfold s; clear * - hwr hp; omega
      clear * - par hs0 ha hi hv he b0 bi
      clear_value s
      omega
    have va : v=1 → a=1 := fun h => (hv1 h).1
    have sy : (s-e-a-i-b)%2=0 := by unfold s; clear * - hwr hp; omega
    have yi : (y+2*G)%3=0 := by unfold y; omega
    have ie : i+v≤e := by
      clear * - he hi hv src sv
      by_cases vv : v=1
      · have := sv vv; omega
      by_cases ii : i=1
      · have := src ii; omega
      omega
    have cutU : 0≤2694192*s+2022636*a+43248*H-7410000*e+1921848*v+11332584*i-7012908*b := by
      clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
      clear_value s
      by_cases vv : v=1
      · have := va vv
        omega
      by_cases ii : i=1
      · by_cases bb : b=1 <;> omega
      by_cases ee : e=1 <;> omega
    unfold s at cutU
    have cutW : 0≤-3635964*a+2694192*y+15447*H-4446000*e-5312952*v+11649096*i-5824260*b := by
      clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
      clear_value y
      by_cases vv : v=1
      · have := va vv
        omega
      by_cases ii : i=1
      · by_cases bb : b=1 <;> omega
      have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ 7≤a := by omega
      rcases av with av|av|av|av|av|av|av|av <;> by_cases ee : e=1 <;> omega
    unfold y at cutW
    have cutY : 0≤-88449*a+161507*y+38660*H-741000*e-195432*v+1423971*i-798195*b := by
      clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
      clear_value y
      by_cases vv : v=1
      · have := va vv
        omega
      by_cases ii : i=1
      · by_cases bb : b=1 <;> omega
      by_cases ee : e=1 <;> omega
    unfold y at cutY
    rcases hmc with h|h|h|h
    · obtain u|u|u|u|u|u|u|u := ht h
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h,u]
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h,u]
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h,u]
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h,u]
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h,u]
      · have modL : (s+3*a-3*i+4*v+b+8-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cutUM5 : 0≤2694192*s+2022636*a+28227*H-7410000*e+1921848*v+11332584*i-7012908*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ 7≤a := by omega
          rcases av with av|av|av|av|av|av|av|av <;> by_cases ee : e=1 <;> omega
        unfold s at cutUM5
        linarith only [cutUM5,hwr,hL,hX,hc,hH,hz,so,h,u]
      · linarith only [cutW,hwr,hL,hX,hc,hH,hz,so,h,u]
      · linarith only [cutW,hwr,hL,hX,hc,hH,hz,so,h,u]
    · have vm := hmt (by linarith only [h.1,hH])
      rcases hmt2 h.1 with u|u|u
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u]
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u]
      · linarith only [cutW,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u]
    · have vm := hmt (by linarith only [h.1,hH])
      rcases hmt3 h.1 with u|u|u
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u.1]
      · have modL : (s+3*a-3*i+4*v+b+0-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cutUM16 : 0≤2694192*s+2022636*a+3540*H-7410000*e+1921848*v+11332584*i-7012908*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          have opt : (v=1 ∧ a=1 ∧ e=1 ∧ i=0 ∧ b=0) ∨ (v=0 ∧ e=1 ∧ i=1 ∧ b=1) ∨
              (v=0 ∧ e=1 ∧ i=1 ∧ b=0) ∨ (v=0 ∧ e=1 ∧ i=0 ∧ b=0) ∨ (v=0 ∧ e=0 ∧ i=0 ∧ b=0) := by
            clear * - he hi hv b0 bi ie va
            by_cases vv : v=1
            · have := va vv
              omega
            omega
          rcases opt with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
          · omega
          all_goals
            have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := by omega
            rcases av with av|av|av|av|av <;> omega
        unfold s at cutUM16
        linarith only [cutUM16,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u]
      · linarith only [cutW,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u]
    · have vm := hmt (by linarith only [h.1,hH])
      by_cases lg : G≤5*H
      · linarith only [cutY,hwr,hL,hX,hc,hH,hz,so,h.1,h.2.1,h.2.2,lg,vm]
      · linarith only [cutY,hwr,hL,hX,hc,hH,hz,so,h.1,h.2.1,h.2.2,lg,vm]

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end UnitOfE45Psi128Big
