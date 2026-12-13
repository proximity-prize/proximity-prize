import ProximityPrize.SubmissionBinaryLower.NativePlaceOddDegree6407
import ProximityPrize.SubmissionBinaryLower.NativePlaceNonzeroSquareMass6407
import ProximityPrize.SubmissionBinaryLower.AlphaWallJoint6436
import ProximityPrize.SubmissionBinaryLower.AlphaWallRows6436
import ProximityPrize.SubmissionBinaryLower.AlphaWallPoint6436
import ProximityPrize.SubmissionBinaryLower.AlphaWallPole6435

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1Hasse2
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2600000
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
    (width : D.W_F + 1 - 5 * wY + 2 * (D.n0 + D.n1) < 445000)
    (cap : ∀ i, D.k i ≤ 3)
    (primitive : ∀ i, D.f0.map (evalRingHom (BinaryIRSProfile.domain i)) ≠ 0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i)) ≠ 0)
    (j : ℕ) (level : 4 ≤ j) (J e : K[X]) (Jn : J ≠ 0) (en : e ≠ 0) (df : (J * e).derivative ≠ 0)
    (gPow : A.secondG B = J ^ (2 ^ j)) (dPow : B.den = e ^ (2 ^ j))
    (C₄ root : EL) (cPow : C₄ ^ 4 = ext (A.terminalV B) * ext data.S * ext (A.terminalY B))
    (ratioPow : wall1NormalizedV A B j e C₄ = root ^ (2 ^ (j - 4)))
    (hdr : rationalDerivative root ≠ 0)
    (hRn : hasseR (J.map jK) (e.map jK) (ratModel root).num (ratModel root).denom ≠ 0)
    (t : Window6436) (range : t.bound ((2^j:ℕ):ℤ))
    (special : t=.special → B.den.natDegree=0 ∧ ∃ P : K[X],
       P ≠ 0 ∧ P.natDegree ≤ 256 ∧ ∀ x : L, (J.map jK).eval x = 0 →
       ((alphaY (C A.eta) B.num B.den).map jK).eval x = 0 → (P.map jK).eval x = 0) :
    let degR : ℚ := spatialDegree R
    let zDen : ℚ := (B.den.natDegree : ℤ)
    let degK : ℚ := spatialDegree (nativeDeterminantValue p q r)
    let degY : ℚ := ((alphaY (C A.eta) B.num B.den).natDegree : ℤ)
    let degU : ℚ := (spatialDegree A.P : ℚ) + (spatialDegree B.next : ℚ) + degY
    let nLow : ℚ := ((D.n0 + D.n1 : ℕ) : ℤ)
    let nOne : ℚ := (D.n1 : ℤ)
    let nThree : ℚ := (D.n3 : ℤ)
    t.row degR zDen degK degU degY nLow nOne nThree (((D.gj 2).natDegree : ℚ) - ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree : ℚ)) := by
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
  obtain ⟨hPn, hQn, hcopPQ, hord_root, hlog_rel, _, _⟩ := ratModel_root_relations root rn
  obtain ⟨hWn, hord_log⟩ := hlog_rel hdr
  let gV := ext (planeMap (A.secondG B))
  let rV := ext R
  let kV := ext A.terminalK
  let dV := ext (A.terminalD B)
  let yV := ext (A.terminalY B)
  let zV := ext (planeMap B.den)
  let aV := ext (planeMap (D.gj 2))
  let sites : Finset L :=
    terminalSupport zV ∪
    ((terminalSupport gV ∪ terminalSupport rV) ∪ (terminalSupport kV ∪ terminalSupport dV)) ∪
    ((terminalSupport yV ∪ terminalSupport log) ∪ ((terminalSupport Rexpr ∪ terminalSupport root) ∪ alphaThreeSites D)) ∪
    orderOneSites D ∪ (terminalSupport aV ∪ ((D.gj 2).map jK).roots.toFinset)
  have hsub_a : terminalSupport aV ⊆ sites := by intro x hx; simp [sites, hx]
  have hsub_a_roots : ((D.gj 2).map jK).roots.toFinset ⊆ sites := by
    exact Finset.subset_union_right.trans Finset.subset_union_right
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
  have hHpos : (0 : ℤ) < H := by dsimp only [H]; positivity
  have hsub_one : orderOneSites D ⊆ sites := by intro x hx; simp [sites, hx]
  have hpoint : ∀ x ∈ sites,
      0 ≤ t.score (ord x kV) (2 * ord x dV + ord x yV) (ord x gV - ord x rV)
        (ord x gV) (ord x yV) (terminalDerivativeCharge j J x) (H * ord x log)
        (H * (ord x Rexpr - |ord x root|)) (ord x zV) (alphaThreeCredit D x)
        (squarePolarAllowance D x) (orderOneCredit D x) (if 0<ord x gV then ord x yV else 0) (ord x aV) := by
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
          (4 ≤ ν → 3 ≤ ord x Rexpr - |ord x root|) := by
      intro hGpos hLF hLS
      have hz0 : (data.pointNumbers x m).secondDenominator = 0 := by
        rcases pr.coprime_second with h' | h' <;> omega
      obtain ⟨hb0, hνpos, hHν⟩ :=
        wall1_fourth_error_near data j level e en dPow C₄ root cPow ratioPow rn hr1 x m hz0 hLF hLS
      have hνpos' : 0 < (P + Q).rootMultiplicity x := hνpos
      refine ⟨hb0, ((P + Q).rootMultiplicity x : ℤ), by exact_mod_cast hνpos', hHν, ?_, ?_, ?_⟩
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
    have one := one_le_allowance_6436 (D:=D) x
    have one0 : 0 ≤ orderOneCredit D x := by unfold orderOneCredit; split <;> decide
    have hs := data.S_order_lower A B p0 bn qn p2 q2 r2 Tn norm cap primitive x
    rw [hδ_eq] at one
    rw [hδ_eq,hv_eq] at hs
    have zd : t=.special → (data.pointNumbers x m).secondDenominator = 0 :=
      fun h => extended_constant_zero_6436 x B.den (special h).1
    exact local_wall1_I_6436 pr j level (ord x root) (H * ord x log)
      (ord x Rexpr - |ord x root|) (terminalDerivativeCharge j J x) t (orderOneCredit D x)
      range one0 one hs zd hGdiv hzdiv hc_eq hb_eq hΛ_lo hΛ_ev hh_lo hh_unit hh_4 hh_mod1 hh_pole hnear
  have hsum := Finset.sum_le_sum hpoint
  have hone_sum := sum_one_credit D sites hsub_one
  have hth_sum := sum_three_credit D cap sites hsub_th
  have hlow_sum := sum_allowance_le D sites
  have hc_cap := second_ratio_even_root_cap_tight A B j J e Jn en df gPow dPow sites
  have hR_cap := native_hasseR_global_divisor_cap6437 A B j J e Jn gPow dPow root rn hRn sites hsub_R hsub_root
  have hlog_deg : spatialDegree log ≤ -1 := terminal_log_degree rn hdr
  have hlog_neg : H * spatialDegree log ≤ -H := by nlinarith only [hlog_deg, hHpos]
  obtain ⟨hdG, hdK, hdY, hdR, hdD⟩ := wall1_global_degrees data bn qn q2 width
  have hsum_R_mul :
      4 * (H * (∑ x ∈ sites, ord x Rexpr - ∑ x ∈ sites, |ord x root|)) ≤
        8 * (B.den.natDegree : ℤ) + ((alphaY (C A.eta) B.num B.den).natDegree : ℤ) - 4 * H := by
    rw [← Finset.sum_sub_distrib]
    simpa only [mul_assoc] using hR_cap
  have hdZ : spatialDegree zV = (B.den.natDegree : ℤ) := by
    unfold zV
    rw [spatialDegree_extend _ _ (nzK _ B.den_ne), spatialDegree_algebraMap]
  have joint : t=.special →
      (∑ x ∈ sites, if 0<ord x gV then ord x yV else 0) ≤ (256:ℤ) := by
    intro h
    unfold gV yV NativeAlphaData.terminalY
    rw [gPow]
    exact joint_sites_6436 J _ j Jn (alphaY_separable (c:=C A.eta) B.coprime) (special h).2 sites
  have hdA : spatialDegree aV = ((D.gj 2).natDegree : ℤ) := by
    unfold aV
    rw [spatialDegree_extend _ _ (nzK _ D.g2_ne_zero), spatialDegree_algebraMap]
  have osum : (∑ x ∈ sites, ord x aV%2) =
      ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree : ℤ) := by
    have h := reduced_leading_degree_eq_odd_sum jK (D.gj 2) D.g2_ne_zero sites hsub_a_roots
    rw [h, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro x _
    dsimp only [aV]
    rw [extended_polynomial_order]
    omega
  have hc_dvd : H ∣ ∑ x ∈ sites, terminalDerivativeCharge j J x := by
    apply Finset.dvd_sum
    intro x _
    exact dvd_mul_right _ _
  cases t <;> simp only [Window6436.score, Finset.sum_const_zero,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    terminal_sum_degree zV sites hsub_z, terminal_sum_degree gV sites hsub_g, terminal_sum_degree rV sites hsub_r,
    terminal_sum_degree kV sites hsub_k, terminal_sum_degree dV sites hsub_d, terminal_sum_degree yV sites hsub_y,
    terminal_sum_degree log sites hsub_log, hone_sum, hth_sum, hdZ, terminal_sum_degree aV sites hsub_a, hdA, osum] at hsum <;>
    rw [hdG, hdY, hdR] at hsum
  · have hmin : 16 ≤ H := by
      change H = 16 ∨ H = 32 ∨ H = 64 ∨ H = 128 at range
      clear * - range
      omega
    have hInt :
        928*(B.den.natDegree : ℤ)+390*((alphaY (C A.eta) B.num B.den).natDegree : ℤ)+680*(D.n1 : ℤ)+2800*(D.n3 : ℤ)+696257536 ≤ 680*(spatialDegree R)+626*(spatialDegree (nativeDeterminantValue p q r))+1120*(spatialDegree A.P + spatialDegree B.next + ((alphaY (C A.eta) B.num B.den).natDegree : ℤ))+3828*((D.n0 + D.n1 : ℕ) : ℤ) := by
        linarith only [hsum, hlow_sum, hc_cap, hsum_R_mul, hlog_neg, hdK, hdD, hmin]
    have hQ := Int.cast_le (R := ℚ).mpr hInt
    push_cast at hQ
    simp only [Window6436.row]
    push_cast
    linarith only [hQ]
  · have hmin : 512 ≤ H := by unfold Window6436.bound at range; omega
    have hInt :
        1472*(B.den.natDegree : ℤ)+3649*((alphaY (C A.eta) B.num B.den).natDegree : ℤ)+4412*(D.n3 : ℤ)+1092769792 ≤ 1072*(spatialDegree R)+978*(spatialDegree (nativeDeterminantValue p q r))+1788*(spatialDegree A.P + spatialDegree B.next + ((alphaY (C A.eta) B.num B.den).natDegree : ℤ))+4956*((D.n0 + D.n1 : ℕ) : ℤ) := by
        linarith only [hsum, hlow_sum, hc_cap, hsum_R_mul, hlog_neg, hdK, hdD, hmin]
    have hQ := Int.cast_le (R := ℚ).mpr hInt
    push_cast at hQ
    simp only [Window6436.row]
    push_cast
    linarith only [hQ]
  · have hmin : 512 ≤ H := by unfold Window6436.bound at range; omega
    simp only [Window6436.row]
    intro hz hy
    have az : (B.den.natDegree : ℤ) = 0 := by exact_mod_cast hz
    have ay : ((alphaY (C A.eta) B.num B.den).natDegree : ℤ) = 1024 := by exact_mod_cast hy
    have eh : H = 512 := range
    have hc_narrow : (∑ x ∈ sites, terminalDerivativeCharge j J x) ≤ 0 := by
      rw [eh] at hc_dvd
      clear * - hc_dvd hc_cap az ay
      omega
    have hx_narrow : H * (∑ x ∈ sites, ord x Rexpr - ∑ x ∈ sites, |ord x root|) ≤ -512 := by
      rw [eh] at hsum_R_mul ⊢
      clear * - hsum_R_mul az ay
      omega
    have hInt :
        1612*(B.den.natDegree : ℤ)+2884*((alphaY (C A.eta) B.num B.den).natDegree : ℤ)+3400*(D.n3 : ℤ)+844081152 ≤ 828*(spatialDegree R)+754*(spatialDegree (nativeDeterminantValue p q r))+1376*(spatialDegree A.P + spatialDegree B.next + ((alphaY (C A.eta) B.num B.den).natDegree : ℤ))+2336*((D.n0 + D.n1 : ℕ) : ℤ) := by
        linarith only [hsum, hlow_sum, hc_narrow, hx_narrow, hlog_neg, hdK, hdD, hmin, joint rfl]
    have hQ := Int.cast_le (R := ℚ).mpr hInt
    push_cast at hQ
    push_cast
    linarith only [hQ]
  · have hmin : 256 ≤ H := by unfold Window6436.bound at range; omega
    simp only [Window6436.row]
    constructor
    · have hInt :
          4308*(B.den.natDegree : ℤ)+3003*((alphaY (C A.eta) B.num B.den).natDegree : ℤ)+12920*(D.n3 : ℤ)+3198381056 ≤ 3136*(spatialDegree R)+2832*(spatialDegree (nativeDeterminantValue p q r))+5240*(spatialDegree A.P + spatialDegree B.next + ((alphaY (C A.eta) B.num B.den).natDegree : ℤ))+14188*((D.n0 + D.n1 : ℕ) : ℤ)+592*(((D.gj 2).natDegree : ℤ) - ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree : ℤ)) := by
          linarith only [hsum, hlow_sum, hc_cap, hsum_R_mul, hlog_neg, hdK, hdD, hmin]
      have hQ := Int.cast_le (R := ℚ).mpr hInt
      push_cast at hQ
      push_cast
      linarith only [hQ]
    intro hz hy
    have az : (B.den.natDegree : ℤ) = 0 := by exact_mod_cast hz
    have ay : ((alphaY (C A.eta) B.num B.den).natDegree : ℤ) = 512 := by exact_mod_cast hy
    have eh : H = 256 := range
    have hc_narrow : (∑ x ∈ sites, terminalDerivativeCharge j J x) ≤ 0 := by
      rw [eh] at hc_dvd
      clear * - hc_dvd hc_cap az ay
      omega
    have hx_narrow : H * (∑ x ∈ sites, ord x Rexpr - ∑ x ∈ sites, |ord x root|) ≤ -256 := by
      rw [eh] at hsum_R_mul ⊢
      clear * - hsum_R_mul az ay
      omega
    have hInt :
        5972*(B.den.natDegree : ℤ)+3284*((alphaY (C A.eta) B.num B.den).natDegree : ℤ)+12920*(D.n3 : ℤ)+3198381056 ≤ 3136*(spatialDegree R)+2832*(spatialDegree (nativeDeterminantValue p q r))+5240*(spatialDegree A.P + spatialDegree B.next + ((alphaY (C A.eta) B.num B.den).natDegree : ℤ))+14188*((D.n0 + D.n1 : ℕ) : ℤ)+592*(((D.gj 2).natDegree : ℤ) - ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree : ℤ)) := by
        linarith only [hsum, hlow_sum, hc_narrow, hx_narrow, hlog_neg, hdK, hdD, hmin]
    have hQ := Int.cast_le (R := ℚ).mpr hInt
    push_cast at hQ
    push_cast
    linarith only [hQ]
  · have hmin : 256 ≤ H := by unfold Window6436.bound at range; omega
    have hInt :
        1040*(B.den.natDegree : ℤ)+443*((alphaY (C A.eta) B.num B.den).natDegree : ℤ)+4620*(D.n3 : ℤ)+776000512 ≤ 764*(spatialDegree R)+690*(spatialDegree (nativeDeterminantValue p q r))+1268*(spatialDegree A.P + spatialDegree B.next + ((alphaY (C A.eta) B.num B.den).natDegree : ℤ))+2648*((D.n0 + D.n1 : ℕ) : ℤ) := by
        linarith only [hsum, hlow_sum, hc_cap, hsum_R_mul, hlog_neg, hdK, hdD, hmin]
    have hQ := Int.cast_le (R := ℚ).mpr hInt
    push_cast at hQ
    simp only [Window6436.row]
    push_cast
    linarith only [hQ]

end GlobalBridge

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
