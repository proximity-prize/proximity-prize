import ProximityPrize.SubmissionBinaryLower.GroupOfPBook45
import ProximityPrize.SubmissionBinaryLower.GroupOfJPNative45
import ProximityPrize.SubmissionBinaryLower.GroupOfHasseCap41
import ProximityPrize.SubmissionBinaryLower.GroupOfJMass46
import ProximityPrize.SubmissionBinaryLower.GroupOfTerminalJetNative44
import ProximityPrize.SubmissionBinaryLower.GroupOfGGlobal45
import ProximityPrize.SubmissionBinaryLower.GroupOfAlphaWallRows6436
import ProximityPrize.SubmissionBinaryLower.AlphaApply43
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
    (FifthJet.Trial.native_certificateP45 JL eL hJnL henL dfL copL root rn hr1 H (B.den.natDegree:ℤ)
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
    have gloc : FifthJet.Trial.TableP45 ((data.pointNumbers x m).secondNumerator/H)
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
          FifthJet.Trial.TableP45 ((data.pointNumbers x m).secondNumerator/H)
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
        (ord x jet) (ord x Wg) P' vz val rg one0 one hs zv hGdiv hzdiv hc_eq hb_eq hΛ_lo hΛ_ev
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
set_option maxHeartbeats 14000000
set_option maxRecDepth 8000

structure PriceBookE45 : Prop where
  E45Psi32Mid : Valid43 32 psiSpecE45 ⟨11294,13407,8569,6070,21692,2221,502,580,0,0,29516,64714,32357,46393,387⟩
  E45Psi32Big : Valid43 32 psiSpecE45 ⟨5636,6723,4291,2501,12350,418,0,310,0,0,14758,32365,16178,0,263⟩
  E45Psi64Mid : Valid43 64 psiSpecE45 ⟨57661,65840,45618,25286,57122,9883,0,3543,0,0,147582,323570,161785,77344,2443⟩
  E45Psi64Big : Valid43 64 psiSpecE45 ⟨2286,2655,1763,1002,4940,258,0,140,0,0,5903,12943,6471,0,97⟩
  E45Psi128Mid : Valid43 128 psiSpecE45 ⟨6061,6290,4035,3034,11015,691,132,258,0,0,14758,32357,16178,13424,289⟩
  E45Psi128Big : Valid43 128 psiSpecE45 ⟨57505,66012,43494,26185,123500,6885,389,3332,0,0,147582,323586,161785,0,2441⟩
  E45Psi256One : Valid43 256 psiSpecE45 ⟨24193,25224,16155,12013,49400,2634,471,1011,0,0,59033,129444,64714,58460,1185⟩
  E45Psi256Two : Valid43 256 psiSpecE45 ⟨12101,12616,8077,6002,24700,1317,236,505,0,0,29516,64730,32357,29230,593⟩
  E45Psi256Three : Valid43 256 psiSpecE45 ⟨24267,25150,15894,12265,49400,2478,553,961,0,0,59033,129444,64714,40154,1197⟩
  E45Psi256Four : Valid43 256 psiSpecE45 ⟨24267,25150,15894,12265,49400,2478,553,961,0,0,59033,129444,64714,40154,1197⟩
  E45Psi256Five : Valid43 256 psiSpecE45 ⟨24362,25071,15599,12437,49400,2157,598,914,0,0,59033,129460,64714,0,1221⟩
  E45Psi256Big : Valid43 256 psiSpecE45 ⟨24362,25071,15599,12437,49400,2157,598,914,0,0,59033,129460,64714,0,1221⟩
  E45Psi512One : Valid43 (-512) psiSpecE45 ⟨6081,6278,3995,3043,12350,632,132,253,0,0,14758,32365,16178,24700,294⟩
  E45Psi512Two : Valid43 (-512) psiSpecE45 ⟨6081,6278,3995,3043,12350,632,132,253,0,0,14758,32365,16178,24700,294⟩
  E45Psi512Big : Valid43 0 psiSpecE45 ⟨24316,25101,15829,12197,49400,2264,510,968,0,0,59033,129444,64714,0,1211⟩
  E45Psi1024One : Valid43 1024 psiSpecE45 ⟨6068,6283,4002,3024,12350,615,121,251,0,0,14758,32357,16178,14630,298⟩
  E45Aux32Mid : Valid43 32 auxSpecE45 ⟨6183,6183,1459,5903,12350,3299,489,0,0,1584,14758,32373,16178,23619,264⟩
  E45Aux32Big : Valid43 32 auxSpecE45 ⟨6191,6191,1035,5834,12350,4057,246,0,0,1950,14758,32389,16178,0,325⟩
  E45Aux64Mid : Valid43 64 auxSpecE45 ⟨24716,24716,5173,23449,40225,15427,1239,0,0,7410,59033,129460,64714,59753,1235⟩
  E45Aux64Big : Valid43 64 auxSpecE45 ⟨12358,12358,2175,11723,24700,7734,613,0,0,3714,29516,64730,32357,0,619⟩
  E45Aux128Mid : Valid43 128 auxSpecE45 ⟨6176,6176,1209,5870,12350,3800,328,0,0,1824,14758,32359,16178,12389,304⟩
  E45Aux128Big : Valid43 128 auxSpecE45 ⟨24716,24716,4577,23451,49400,15403,1247,0,0,7398,59033,129460,64714,0,1233⟩
  E45Aux256One : Valid43 256 auxSpecE45 ⟨12366,12366,2409,11723,24700,7632,646,0,0,3666,29516,64746,32357,34641,611⟩
  E45Aux256Two : Valid43 256 auxSpecE45 ⟨12366,12366,2409,11723,24700,7632,646,0,0,3666,29516,64746,32357,34641,611⟩
  E45Aux256Three : Valid43 256 auxSpecE45 ⟨24716,24716,4779,23479,49400,15051,1359,0,0,7230,59033,129460,64714,34086,1205⟩
  E45Aux256Four : Valid43 256 auxSpecE45 ⟨12380,12380,2389,11717,24700,7526,680,0,0,3618,29516,64774,32357,17043,603⟩
  E45Aux256Five : Valid43 256 auxSpecE45 ⟨12366,12366,2339,11731,24700,7528,679,0,0,3618,29516,64746,32357,0,603⟩
  E45Aux256Big : Valid43 256 auxSpecE45 ⟨12366,12366,2339,11731,24700,7528,679,0,0,3618,29516,64746,32357,0,603⟩
  E45Aux512One : Valid43 (-512) auxSpecE45 ⟨12366,12366,2390,11731,24700,7527,679,0,0,0,29516,64746,32357,49400,603⟩
  E45Aux512Two : Valid43 (-512) auxSpecE45 ⟨12366,12366,2390,11731,24700,7527,679,0,0,0,29516,64746,32357,49400,603⟩
  E45Aux512Big : Valid43 0 auxSpecE45 ⟨12352,12352,2331,11739,24700,7613,652,0,0,3654,29516,64718,32357,0,609⟩
  E45Aux1024One : Valid43 1024 auxSpecE45 ⟨12366,12366,2367,11725,24700,7604,655,0,0,3654,29516,64746,32357,34683,609⟩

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
    (caps : B6444Jet.Caps46 H zDen degY joint)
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
  · rcases sizes with hh|hh|hh|hh|hg
    · by_cases dy : degY≤15104
      · have cm := caps.level32 hh dy
        have paid := all 32 ⟨11294,13407,8569,6070,21692,2221,502,580,0,0,29516,64714,32357,46393,387⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl book.E45Psi32Mid
        simp only [Weight.score] at paid
        simp only [FifthJet.Trial.price42] at hs41
        have b0 : 4*zDen+64 ≤ degY := by linarith only [minY,hh]
        have b1 : degY ≤ 15104 := by exact dy
        rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
        · rw [max_eq_left cut] at hs41
          have amount : 88870379776+116520*zDen+54719*degY+354192*nThree+388284*nOne ≤ 67764*degK+160884*degU+102828*degR+776568*nLow := by
            linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
          exact .e0m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount)
        · rw [max_eq_right cut] at hs41
          have amount : 88870379776+79368*zDen+54719*degY+354192*nThree+388284*nOne ≤ 77052*degK+142308*degU+84252*degR+776568*nLow := by
            linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
          exact .e0m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount)
      have dy : 15104≤degY := le_of_not_ge dy
      have paid := all 32 ⟨5636,6723,4291,2501,12350,418,0,310,0,0,14758,32365,16178,0,263⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl book.E45Psi32Big
      simp only [Weight.score] at paid
      simp only [FifthJet.Trial.price42] at hs41
      have b0 : 4*zDen+64 ≤ degY := by linarith only [minY,hh]
      have b1 : 15104 ≤ degY := by exact dy
      rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
      · rw [max_eq_left cut] at hs41
        have amount : 14243856384+18808*zDen+46042*degY+59032*nThree+64712*nOne ≤ 11272*degK+26892*degU+17164*degR+129460*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid,hs41,hh]
        exact .e1m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount)
      · rw [max_eq_right cut] at hs41
        have amount : 14243856384+10392*zDen+46042*degY+59032*nThree+64712*nOne ≤ 13376*degK+22684*degU+12956*degR+129460*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid,hs41,hh]
        exact .e1m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount)
    · by_cases dy : degY≤8320 ∧ 3*joint≤8448+degY
      · obtain ⟨dy,cm⟩ := dy
        have paid := all 64 ⟨57661,65840,45618,25286,57122,9883,0,3543,0,0,147582,323570,161785,77344,2443⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl book.E45Psi64Mid
        simp only [Weight.score] at paid
        simp only [FifthJet.Trial.price42] at hs41
        have b0 : 4*zDen+128 ≤ degY := by linarith only [minY,hh]
        have b1 : degY ≤ 8320 := by exact dy
        rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
        · rw [max_eq_left cut] at hs41
          have amount : 443475787776+529956*zDen+262520*degY+1770984*nThree+1941420*nOne ≤ 345966*degK+790080*degU+547416*degR+3882840*nLow := by
            linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
          exact .e2m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount)
        · rw [max_eq_right cut] at hs41
          have amount : 443475787776+295428*zDen+262520*degY+1770984*nThree+1941420*nOne ≤ 404598*degK+672816*degU+430152*degR+3882840*nLow := by
            linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
          exact .e2m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount)
      have dy : 65536+zDen≤8*degY := (caps.level64_46 hh).resolve_left dy
      have paid := all 64 ⟨2286,2655,1763,1002,4940,258,0,140,0,0,5903,12943,6471,0,97⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl book.E45Psi64Big
      simp only [Weight.score] at paid
      simp only [FifthJet.Trial.price42] at hs41
      have b0 : 4*zDen+128 ≤ degY := by linarith only [minY,hh]
      have b1 : 65536+zDen ≤ 8*degY := by exact dy
      rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
      · rw [max_eq_left cut] at hs41
        have amount : 5798625280+7356*zDen+18392*degY+23612*nThree+25884*nOne ≤ 4572*degK+10620*degU+7052*degR+51772*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid,hs41,hh]
        exact .e3m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount)
      · rw [max_eq_right cut] at hs41
        have amount : 5798625280+4252*zDen+18392*degY+23612*nThree+25884*nOne ≤ 5348*degK+9068*degU+5500*degR+51772*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid,hs41,hh]
        exact .e3m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount)
    · rcases caps.level128_46 hh with ⟨dy,cm⟩|dy
      · have paid := all 128 ⟨6061,6290,4035,3034,11015,691,132,258,0,0,14758,32357,16178,13424,289⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl book.E45Psi128Mid
        simp only [Weight.score] at paid
        simp only [FifthJet.Trial.price42] at hs41
        have b0 : 4*zDen+256 ≤ degY := by linarith only [minY,hh]
        have b1 : degY ≤ 4352 := by exact dy
        rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
        · rw [max_eq_left cut] at hs41
          have amount : 1480174579200+1882400*zDen+854036*degY+5903200*nThree+6471200*nOne ≤ 1212200*degK+2516000*degU+1614000*degR+12942800*nLow := by
            linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
          exact .e4m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount)
        · rw [max_eq_right cut] at hs41
          have amount : 1480174579200+957600*zDen+854036*degY+5903200*nThree+6471200*nOne ≤ 1443400*degK+2053600*degU+1151600*degR+12942800*nLow := by
            linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
          exact .e4m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount)
      · have paid := all 128 ⟨57505,66012,43494,26185,123500,6885,389,3332,0,0,147582,323586,161785,0,2441⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl book.E45Psi128Big
        simp only [Weight.score] at paid
        simp only [FifthJet.Trial.price42] at hs41
        have b0 : 4*zDen+256 ≤ degY := by linarith only [minY,hh]
        have b1 : 4608 ≤ degY := by exact dy
        rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
        · rw [max_eq_left cut] at hs41
          have amount : 146127653376+185464*zDen+459373*degY+590328*nThree+647140*nOne ≤ 115010*degK+264048*degU+173976*degR+1294344*nLow := by
            linarith only [hk,hc,hl,hx,hi,paid,hs41,hh]
          exact .e5m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount)
        · rw [max_eq_right cut] at hs41
          have amount : 146127653376+107352*zDen+459373*degY+590328*nThree+647140*nOne ≤ 134538*degK+224992*degU+134920*degR+1294344*nLow := by
            linarith only [hk,hc,hl,hx,hi,paid,hs41,hh]
          exact .e5m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount)
    · rcases caps.level256 hh with ⟨dy,zz,cm⟩|⟨dy,zz,cm⟩|⟨dy,zz,cm⟩|⟨dy,cm⟩|⟨dy,zz,cm⟩|dy
      · have paid := all 256 ⟨24193,25224,16155,12013,49400,2634,471,1011,0,0,59033,129444,64714,58460,1185⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl book.E45Psi256One
        simp only [Weight.score] at paid
        simp only [FifthJet.Trial.price42] at hs41
        have b0 : 4*zDen+512 ≤ degY := by linarith only [minY,hh]
        have b1 : degY=512 := by exact dy
        have b2 : zDen=0 := by exact zz
        rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
        · rw [max_eq_left cut] at hs41
          have amount : 59072826000+75088*zDen+182105*degY+236132*nThree+258856*nOne ≤ 48386*degK+100896*degU+64620*degR+517776*nLow := by
            linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
          exact .e6m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast amount)
        · rw [max_eq_right cut] at hs41
          have amount : 59072826000+37168*zDen+182105*degY+236132*nThree+258856*nOne ≤ 57866*degK+81936*degU+45660*degR+517776*nLow := by
            linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
          exact .e6m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast amount)
      · have paid := all 256 ⟨12101,12616,8077,6002,24700,1317,236,505,0,0,29516,64730,32357,29230,593⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl book.E45Psi256Two
        simp only [Weight.score] at paid
        simp only [FifthJet.Trial.price42] at hs41
        have b0 : 4*zDen+512 ≤ degY := by linarith only [minY,hh]
        have b1 : degY=1024 := by exact dy
        have b2 : zDen=0 := by exact zz
        rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
        · rw [max_eq_left cut] at hs41
          have amount : 29511078912+37520*zDen+91048*degY+118064*nThree+129428*nOne ≤ 24202*degK+50464*degU+32308*degR+258920*nLow := by
            linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
          exact .e7m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast amount)
        · rw [max_eq_right cut] at hs41
          have amount : 29511078912+18544*zDen+91048*degY+118064*nThree+129428*nOne ≤ 28946*degK+40976*degU+22820*degR+258920*nLow := by
            linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
          exact .e7m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast amount)
      · have paid := all 256 ⟨24267,25150,15894,12265,49400,2478,553,961,0,0,59033,129444,64714,40154,1197⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl book.E45Psi256Three
        simp only [Weight.score] at paid
        simp only [FifthJet.Trial.price42] at hs41
        have b0 : 4*zDen+512 ≤ degY := by linarith only [minY,hh]
        have b1 : degY=1536 := by exact dy
        have b2 : zDen=256 := by exact zz
        rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
        · rw [max_eq_left cut] at hs41
          have amount : 58977173760+75884*zDen+182191*degY+236132*nThree+258856*nOne ≤ 48534*degK+100600*degU+63576*degR+517776*nLow := by
            linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
          exact .e8m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast amount)
        · rw [max_eq_right cut] at hs41
          have amount : 58977173760+37580*zDen+182191*degY+236132*nThree+258856*nOne ≤ 58110*degK+81448*degU+44424*degR+517776*nLow := by
            linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
          exact .e8m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast amount)
      · have paid := all 256 ⟨24267,25150,15894,12265,49400,2478,553,961,0,0,59033,129444,64714,40154,1197⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl book.E45Psi256Four
        simp only [Weight.score] at paid
        simp only [FifthJet.Trial.price42] at hs41
        have b0 : 4*zDen+512 ≤ degY := by linarith only [minY,hh]
        have b1 : degY=2048 := by exact dy
        rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
        · rw [max_eq_left cut] at hs41
          have amount : 58912927360+75884*zDen+182191*degY+236132*nThree+258856*nOne ≤ 48534*degK+100600*degU+63576*degR+517776*nLow := by
            linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
          exact .e9m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount)
        · rw [max_eq_right cut] at hs41
          have amount : 58912927360+37580*zDen+182191*degY+236132*nThree+258856*nOne ≤ 58110*degK+81448*degU+44424*degR+517776*nLow := by
            linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
          exact .e9m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount)
      · have paid := all 256 ⟨24362,25071,15599,12437,49400,2157,598,914,0,0,59033,129460,64714,0,1221⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl book.E45Psi256Five
        simp only [Weight.score] at paid
        simp only [FifthJet.Trial.price42] at hs41
        have b0 : 4*zDen+512 ≤ degY := by linarith only [minY,hh]
        have b1 : degY=2560 := by exact dy
        have b2 : zDen=512 := by exact zz
        rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
        · rw [max_eq_left cut] at hs41
          have amount : 58796365824+76668*zDen+182319*degY+236132*nThree+258856*nOne ≤ 48724*degK+100284*degU+62396*degR+517840*nLow := by
            linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
          exact .e10m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast amount)
        · rw [max_eq_right cut] at hs41
          have amount : 58796365824+37596*zDen+182319*degY+236132*nThree+258856*nOne ≤ 58492*degK+80748*degU+42860*degR+517840*nLow := by
            linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
          exact .e10m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast amount)
      · have paid := all 256 ⟨24362,25071,15599,12437,49400,2157,598,914,0,0,59033,129460,64714,0,1221⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl book.E45Psi256Big
        simp only [Weight.score] at paid
        simp only [FifthJet.Trial.price42] at hs41
        have b0 : 4*zDen+512 ≤ degY := by linarith only [minY,hh]
        have b1 : 3072 ≤ degY := by exact dy
        rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
        · rw [max_eq_left cut] at hs41
          have amount : 58796365824+76668*zDen+182319*degY+236132*nThree+258856*nOne ≤ 48724*degK+100284*degU+62396*degR+517840*nLow := by
            linarith only [hk,hc,hl,hx,hi,paid,hs41,hh]
          exact .e11m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount)
        · rw [max_eq_right cut] at hs41
          have amount : 58796365824+37596*zDen+182319*degY+236132*nThree+258856*nOne ≤ 58492*degK+80748*degU+42860*degR+517840*nLow := by
            linarith only [hk,hc,hl,hx,hi,paid,hs41,hh]
          exact .e11m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount)
    · rcases high44 hg with ⟨hh,dy,zz,cm⟩|⟨hh,dy,zz,cm⟩|⟨hh,dy,zz,cm⟩|dy
      · have paid := all (-512) ⟨6081,6278,3995,3043,12350,632,132,253,0,0,14758,32365,16178,24700,294⟩ (by simpa [Range43] using hh) (fun _ => zz) rfl book.E45Psi512One
        simp only [Weight.score] at paid
        simp only [FifthJet.Trial.price42] at hs41
        have b0 : 4*zDen+1024 ≤ degY := by linarith only [minY,hh]
        have b1 : degY=1024 := by exact dy
        have b2 : zDen=0 := by exact zz
        rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
        · rw [max_eq_left cut] at hs41
          have amount : 14759927312+18896*zDen+45575*degY+59032*nThree+64712*nOne ≤ 12162*degK+25112*degU+15980*degR+129460*nLow := by
            linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
          exact .e12m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast amount)
        · rw [max_eq_right cut] at hs41
          have amount : 14759927312+9488*zDen+45575*degY+59032*nThree+64712*nOne ≤ 14514*degK+20408*degU+11276*degR+129460*nLow := by
            linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
          exact .e12m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast amount)
      · have paid := all (-512) ⟨6081,6278,3995,3043,12350,632,132,253,0,0,14758,32365,16178,24700,294⟩ (by simpa [Range43] using hh) (fun _ => zz) rfl book.E45Psi512Two
        simp only [Weight.score] at paid
        simp only [FifthJet.Trial.price42] at hs41
        have b0 : 4*zDen+1024 ≤ degY := by linarith only [minY,hh]
        have b1 : degY=2048 := by exact dy
        have b2 : zDen=0 := by exact zz
        rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
        · rw [max_eq_left cut] at hs41
          have amount : 14734733312+18896*zDen+45575*degY+59032*nThree+64712*nOne ≤ 12162*degK+25112*degU+15980*degR+129460*nLow := by
            linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
          exact .e13m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast amount)
        · rw [max_eq_right cut] at hs41
          have amount : 14734733312+9488*zDen+45575*degY+59032*nThree+64712*nOne ≤ 14514*degK+20408*degU+11276*degR+129460*nLow := by
            linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
          exact .e13m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast amount)
      · have paid := all 1024 ⟨6068,6283,4002,3024,12350,615,121,251,0,0,14758,32357,16178,14630,298⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl book.E45Psi1024One
        simp only [Weight.score] at paid
        simp only [FifthJet.Trial.price42] at hs41
        have b0 : 4*zDen+2048 ≤ degY := by linarith only [minY,hh]
        have b1 : degY=2048 := by exact dy
        have b2 : zDen=0 := by exact zz
        rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
        · rw [max_eq_left cut] at hs41
          have amount : 14735027048+18868*zDen+45554*degY+59032*nThree+64712*nOne ≤ 12136*degK+25132*degU+16008*degR+129428*nLow := by
            linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
          exact .e14m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast amount)
        · rw [max_eq_right cut] at hs41
          have amount : 14735027048+9332*zDen+45554*degY+59032*nThree+64712*nOne ≤ 14520*degK+20364*degU+11240*degR+129428*nLow := by
            linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
          exact .e14m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast amount)
      · have hh : 512≤H := by clear * - hg;omega
        have paid := all 0 ⟨24316,25101,15829,12197,49400,2264,510,968,0,0,59033,129444,64714,0,1211⟩ (by simpa [Range43] using hg) (fun h => by omega) rfl book.E45Psi512Big
        simp only [Weight.score] at paid
        simp only [FifthJet.Trial.price42] at hs41
        have b0 : 4*zDen+1024 ≤ degY := by linarith only [minY,hh]
        have b1 : 3072 ≤ degY := by exact dy
        rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
        · rw [max_eq_left cut] at hs41
          have amount : 58775826432+75928*zDen+182258*degY+236132*nThree+258856*nOne ≤ 48632*degK+100404*degU+63316*degR+517776*nLow := by
            linarith only [hk,hc,hl,hx,hi,paid,hs41,hh]
          exact .e15m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount)
        · rw [max_eq_right cut] at hs41
          have amount : 58775826432+37176*zDen+182258*degY+236132*nThree+258856*nOne ≤ 58320*degK+81028*degU+43940*degR+517776*nLow := by
            linarith only [hk,hc,hl,hx,hi,paid,hs41,hh]
          exact .e15m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount)
  · rcases sizes with hh|hh|hh|hh|hg
    · by_cases dy : degY≤15104
      · have cm := caps.level32 hh dy
        have paid := all 32 ⟨6183,6183,1459,5903,12350,3299,489,0,0,1584,14758,32373,16178,23619,264⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl book.E45Aux32Mid
        simp only [Weight.score] at paid
        simp only [FifthJet.Trial.price42] at hs41
        have b0 : 4*zDen+64 ≤ degY := by linarith only [minY,hh]
        have b1 : degY ≤ 15104 := by exact dy
        have amount : 44673248640+4404*zDen+35907*degY+177096*nThree+194136*nOne ≤ 37098*degK+74196*degU+17508*degR+388476*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
        exact .e16m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount)
      have dy : 15104≤degY := le_of_not_ge dy
      have paid := all 32 ⟨6191,6191,1035,5834,12350,4057,246,0,0,1950,14758,32389,16178,0,325⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl book.E45Aux32Big
      simp only [Weight.score] at paid
      simp only [FifthJet.Trial.price42] at hs41
      have b0 : 4*zDen+64 ≤ degY := by linarith only [minY,hh]
      have b1 : 15104 ≤ degY := by exact dy
      have amount : 14405368576-6952*zDen+42093*degY+59032*nThree+64712*nOne ≤ 12382*degK+24764*degU+4140*degR+129556*nLow := by
        linarith only [hk,hc,hl,hx,hi,paid,hs41,hh]
      exact .e17m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount)
    · by_cases dy : degY≤8320 ∧ 3*joint≤8448+degY
      · obtain ⟨dy,cm⟩ := dy
        have paid := all 64 ⟨24716,24716,5173,23449,40225,15427,1239,0,0,7410,59033,129460,64714,59753,1235⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl book.E45Aux64Mid
        simp only [Weight.score] at paid
        simp only [FifthJet.Trial.price42] at hs41
        have b0 : 4*zDen+128 ≤ degY := by linarith only [minY,hh]
        have b1 : degY ≤ 8320 := by exact dy
        have amount : 178055831808-49140*zDen+160357*degY+708396*nThree+776568*nOne ≤ 148296*degK+296592*degU+62076*degR+1553520*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
        exact .e18m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount)
      have dy : 65536+zDen≤8*degY := (caps.level64_46 hh).resolve_left dy
      have paid := all 64 ⟨12358,12358,2175,11723,24700,7734,613,0,0,3714,29516,64730,32357,0,619⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl book.E45Aux64Big
      simp only [Weight.score] at paid
      simp only [FifthJet.Trial.price42] at hs41
      have b0 : 4*zDen+128 ≤ degY := by linarith only [minY,hh]
      have b1 : 65536+zDen ≤ 8*degY := by exact dy
      have amount : 29146375424-10008*zDen+84876*degY+118064*nThree+129428*nOne ≤ 24716*degK+49432*degU+8700*degR+258920*nLow := by
        linarith only [hk,hc,hl,hx,hi,paid,hs41,hh]
      exact .e19m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount)
    · rcases caps.level128_46 hh with ⟨dy,cm⟩|dy
      · have paid := all 128 ⟨6176,6176,1209,5870,12350,3800,328,0,0,1824,14758,32359,16178,12389,304⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl book.E45Aux128Mid
        simp only [Weight.score] at paid
        simp only [FifthJet.Trial.price42] at hs41
        have b0 : 4*zDen+256 ≤ degY := by linarith only [minY,hh]
        have b1 : degY ≤ 4352 := by exact dy
        have amount : 1482459786400-390800*zDen+1332196*degY+5903200*nThree+6471200*nOne ≤ 1235200*degK+2470400*degU+483600*degR+12943600*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
        exact .e20m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount)
      · have paid := all 128 ⟨24716,24716,4577,23451,49400,15403,1247,0,0,7398,59033,129460,64714,0,1233⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl book.E45Aux128Big
        simp only [Weight.score] at paid
        simp only [FifthJet.Trial.price42] at hs41
        have b0 : 4*zDen+256 ≤ degY := by linarith only [minY,hh]
        have b1 : 4608 ≤ degY := by exact dy
        have amount : 58779614720-18548*zDen+169867*degY+236132*nThree+258856*nOne ≤ 49432*degK+98864*degU+18308*degR+517840*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid,hs41,hh]
        exact .e21m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount)
    · rcases caps.level256 hh with ⟨dy,zz,cm⟩|⟨dy,zz,cm⟩|⟨dy,zz,cm⟩|⟨dy,cm⟩|⟨dy,zz,cm⟩|dy
      · have paid := all 256 ⟨12366,12366,2409,11723,24700,7632,646,0,0,3666,29516,64746,32357,34641,611⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl book.E45Aux256One
        simp only [Weight.score] at paid
        simp only [FifthJet.Trial.price42] at hs41
        have b0 : 4*zDen+512 ≤ degY := by linarith only [minY,hh]
        have b1 : degY=512 := by exact dy
        have b2 : zDen=0 := by exact zz
        have amount : 29637475004-8216*zDen+85058*degY+118064*nThree+129428*nOne ≤ 24732*degK+49464*degU+9636*degR+258984*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
        exact .e22m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast amount)
      · have paid := all 256 ⟨12366,12366,2409,11723,24700,7632,646,0,0,3666,29516,64746,32357,34641,611⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl book.E45Aux256Two
        simp only [Weight.score] at paid
        simp only [FifthJet.Trial.price42] at hs41
        have b0 : 4*zDen+512 ≤ degY := by linarith only [minY,hh]
        have b1 : degY=1024 := by exact dy
        have b2 : zDen=0 := by exact zz
        have amount : 29619877376-8216*zDen+85058*degY+118064*nThree+129428*nOne ≤ 24732*degK+49464*degU+9636*degR+258984*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
        exact .e23m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast amount)
      · have paid := all 256 ⟨24716,24716,4779,23479,49400,15051,1359,0,0,7230,59033,129460,64714,34086,1205⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl book.E45Aux256Three
        simp only [Weight.score] at paid
        simp only [FifthJet.Trial.price42] at hs41
        have b0 : 4*zDen+512 ≤ degY := by linarith only [minY,hh]
        have b1 : degY=1536 := by exact dy
        have b2 : zDen=256 := by exact zz
        have amount : 59197267712-14652*zDen+170499*degY+236132*nThree+258856*nOne ≤ 49432*degK+98864*degU+19116*degR+517840*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
        exact .e24m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast amount)
      · have paid := all 256 ⟨12380,12380,2389,11717,24700,7526,680,0,0,3618,29516,64774,32357,17043,603⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl book.E45Aux256Four
        simp only [Weight.score] at paid
        simp only [FifthJet.Trial.price42] at hs41
        have b0 : 4*zDen+512 ≤ degY := by linarith only [minY,hh]
        have b1 : degY=2048 := by exact dy
        have amount : 29523131072-7448*zDen+85244*degY+118064*nThree+129428*nOne ≤ 24760*degK+49520*degU+9556*degR+259096*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
        exact .e25m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount)
      · have paid := all 256 ⟨12366,12366,2339,11731,24700,7528,679,0,0,3618,29516,64746,32357,0,603⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl book.E45Aux256Five
        simp only [Weight.score] at paid
        simp only [FifthJet.Trial.price42] at hs41
        have b0 : 4*zDen+512 ≤ degY := by linarith only [minY,hh]
        have b1 : degY=2560 := by exact dy
        have b2 : zDen=512 := by exact zz
        have amount : 29507623936-7600*zDen+85242*degY+118064*nThree+129428*nOne ≤ 24732*degK+49464*degU+9356*degR+258984*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
        exact .e26m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast amount)
      · have paid := all 256 ⟨12366,12366,2339,11731,24700,7528,679,0,0,3618,29516,64746,32357,0,603⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl book.E45Aux256Big
        simp only [Weight.score] at paid
        simp only [FifthJet.Trial.price42] at hs41
        have b0 : 4*zDen+512 ≤ degY := by linarith only [minY,hh]
        have b1 : 3072 ≤ degY := by exact dy
        have amount : 29507623936-7600*zDen+85242*degY+118064*nThree+129428*nOne ≤ 24732*degK+49464*degU+9356*degR+258984*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid,hs41,hh]
        exact .e27m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount)
    · rcases high44 hg with ⟨hh,dy,zz,cm⟩|⟨hh,dy,zz,cm⟩|⟨hh,dy,zz,cm⟩|dy
      · have paid := all (-512) ⟨12366,12366,2390,11731,24700,7527,679,0,0,0,29516,64746,32357,49400,603⟩ (by simpa [Range43] using hh) (fun _ => zz) rfl book.E45Aux512One
        simp only [Weight.score] at paid
        simp only [FifthJet.Trial.price42] at hs41
        have b0 : 4*zDen+1024 ≤ degY := by linarith only [minY,hh]
        have b1 : degY=1024 := by exact dy
        have b2 : zDen=0 := by exact zz
        have amount : 29615076384+7080*zDen+85243*degY+118064*nThree+129428*nOne ≤ 24732*degK+49464*degU+9560*degR+258984*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
        exact .e28m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast amount)
      · have paid := all (-512) ⟨12366,12366,2390,11731,24700,7527,679,0,0,0,29516,64746,32357,49400,603⟩ (by simpa [Range43] using hh) (fun _ => zz) rfl book.E45Aux512Two
        simp only [Weight.score] at paid
        simp only [FifthJet.Trial.price42] at hs41
        have b0 : 4*zDen+1024 ≤ degY := by linarith only [minY,hh]
        have b1 : degY=2048 := by exact dy
        have b2 : zDen=0 := by exact zz
        have amount : 29564688384+7080*zDen+85243*degY+118064*nThree+129428*nOne ≤ 24732*degK+49464*degU+9560*degR+258984*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
        exact .e29m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast amount)
      · have paid := all 1024 ⟨12366,12366,2367,11725,24700,7604,655,0,0,3654,29516,64746,32357,34683,609⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl book.E45Aux1024One
        simp only [Weight.score] at paid
        simp only [FifthJet.Trial.price42] at hs41
        have b0 : 4*zDen+2048 ≤ degY := by linarith only [minY,hh]
        have b1 : degY=2048 := by exact dy
        have b2 : zDen=0 := by exact zz
        have amount : 29555610132-8152*zDen+85106*degY+118064*nThree+129428*nOne ≤ 24732*degK+49464*degU+9468*degR+258984*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
        exact .e30m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast amount)
      · have hh : 512≤H := by clear * - hg;omega
        have paid := all 0 ⟨12352,12352,2331,11739,24700,7613,652,0,0,3654,29516,64718,32357,0,609⟩ (by simpa [Range43] using hg) (fun h => by omega) rfl book.E45Aux512Big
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
