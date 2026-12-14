import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalSFinite6407
import ProximityPrize.SubmissionBinaryLower.AlphaWallGlobal6435
import ProximityPrize.SubmissionBinaryLower.AlphaWallPoint6434

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1Hasse2
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4000


def Wall1RowMass6435 (degR zDen degK degU degY nLow nThree : ℚ) : Prop :=
  524288 + zDen + 2 * degY ≤ degK / 2 + degU + degR + 2 * nThree + 2 * nLow

def Wall1RowI6434 (degR zDen degK degU degY nLow nThree : ℚ) : Prop :=
  Wall1PoleRow6435 degR zDen degK degU degY nLow nThree ∧
  524288 + zDen + 2 * degY ≤ degK / 2 + degU + degR + 2 * nThree + 2 * nLow

def Wall1RowII6434 (degR zDen degK degU degY nLow nThree : ℚ) : Prop :=
  20 * 524288 - 2 * degR + 8 * zDen ≤
    6 * degK + 23 * degU - 11 * degY + 42 * nLow - 44 * nThree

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

theorem native_terminal_wall1_mass_global_6435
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
    (ratioPow : wall1NormalizedV A B j e C₄ = root ^ (2 ^ (j - 4))) :
    let degR : ℚ := spatialDegree R
    let zDen : ℚ := (B.den.natDegree : ℤ)
    let degK : ℚ := spatialDegree (nativeDeterminantValue p q r)
    let degY : ℚ := ((alphaY (C A.eta) B.num B.den).natDegree : ℤ)
    let degU : ℚ := (spatialDegree A.P : ℚ) + (spatialDegree B.next : ℚ) + degY
    let nLow : ℚ := ((D.n0 + D.n1 : ℕ) : ℤ)
    let nThree : ℚ := (D.n3 : ℤ)
    Wall1RowMass6435 degR zDen degK degU degY nLow nThree := by
  let H : ℤ := ((2 ^ j : ℕ) : ℤ)
  have lift (w : E) (wn : w ≠ 0) : ext w ≠ 0 := (_root_.map_ne_zero ext).mpr wn
  have Dn := lift _ data.den_ne
  have Vn := lift _ data.terminalV_ne
  have Sn := lift _ data.S_ne
  have Yn := lift _ (A.terminalY_ne B)
  have zn : (ext (planeMap e)) ^ (2 ^ (j - 2)) ≠ 0 := pow_ne_zero _ (lift _ (nzK _ en))
  have cn : C₄ ≠ 0 := fun z => mul_ne_zero (mul_ne_zero Vn Sn) Yn
    (by rw [← cPow, z, zero_pow (by decide)])
  have ratioN : wall1NormalizedV A B j e C₄ ≠ 0 := div_ne_zero (mul_ne_zero zn (mul_ne_zero Dn Vn)) cn
  have rn : root ≠ 0 := fun hz => ratioN (by rw [ratioPow, hz, zero_pow (by positivity)])
  let gV := ext (planeMap (A.secondG B))
  let rV := ext R
  let kV := ext A.terminalK
  let dV := ext (A.terminalD B)
  let yV := ext (A.terminalY B)
  let sites : Finset L :=
    ((terminalSupport gV ∪ terminalSupport rV) ∪ (terminalSupport kV ∪ terminalSupport dV)) ∪
    (terminalSupport yV ∪ alphaThreeSites D)
  have hsub_g : terminalSupport gV ⊆ sites := by intro x hx; simp [sites, hx]
  have hsub_r : terminalSupport rV ⊆ sites := by intro x hx; simp [sites, hx]
  have hsub_k : terminalSupport kV ⊆ sites := by intro x hx; simp [sites, hx]
  have hsub_d : terminalSupport dV ⊆ sites := by intro x hx; simp [sites, hx]
  have hsub_y : terminalSupport yV ⊆ sites := by intro x hx; simp [sites, hx]
  have hsub_th : alphaThreeSites D ⊆ sites := by intro x hx; simp [sites, hx]
  have hpoint : ∀ x ∈ sites,
      0 ≤ ord x kV + (2 * ord x dV + ord x yV) - 2 * ord x yV -
        (ord x gV - ord x rV) + 2 * alphaThreeCredit D x + 2 * squarePolarAllowance D x := by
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
    have hb_eq := wall1_local_b_eq data j level e en dPow C₄ root cPow ratioPow rn x m pr
    apply local_wall1_I_mass pr j level (ord x root) hGdiv hzdiv hb_eq
  have hsum := Finset.sum_le_sum hpoint
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    terminal_sum_degree gV sites hsub_g, terminal_sum_degree rV sites hsub_r,
    terminal_sum_degree kV sites hsub_k, terminal_sum_degree dV sites hsub_d,
    terminal_sum_degree yV sites hsub_y, Finset.sum_const_zero] at hsum
  have hth_sum := sum_three_credit D cap sites hsub_th
  have hlow_sum := sum_allowance_le D sites
  obtain ⟨hdG, hdK, hdY, hdR, hdD⟩ := wall1_global_degrees data bn qn q2 width
  have hInt :
      2 * (524288 + (B.den.natDegree : ℤ) + 2 * ((alphaY (C A.eta) B.num B.den).natDegree : ℤ)) ≤
        spatialDegree (nativeDeterminantValue p q r) +
        2 * (spatialDegree A.P + spatialDegree B.next + ((alphaY (C A.eta) B.num B.den).natDegree : ℤ)) +
        2 * spatialDegree R + 4 * (D.n3 : ℤ) + 4 * ((D.n0 + D.n1 : ℕ) : ℤ) := by
    rw [hth_sum, hdG, hdY, hdR] at hsum
    linarith only [hsum, hlow_sum, hdK, hdD]
  have hQ := Int.cast_le (R := ℚ).mpr hInt
  push_cast at hQ
  dsimp only [Wall1RowMass6435]
  push_cast
  linarith only [hQ]

theorem native_terminal_wall1_I_global_6434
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
    (hRn : hasseR (J.map jK) (e.map jK) (ratModel root).num (ratModel root).denom ≠ 0) :
    let degR : ℚ := spatialDegree R
    let zDen : ℚ := (B.den.natDegree : ℤ)
    let degK : ℚ := spatialDegree (nativeDeterminantValue p q r)
    let degY : ℚ := ((alphaY (C A.eta) B.num B.den).natDegree : ℤ)
    let degU : ℚ := (spatialDegree A.P : ℚ) + (spatialDegree B.next : ℚ) + degY
    let nLow : ℚ := ((D.n0 + D.n1 : ℕ) : ℤ)
    let nThree : ℚ := (D.n3 : ℤ)
    Wall1RowI6434 degR zDen degK degU degY nLow nThree := by
  let H : ℤ := ((2 ^ j : ℕ) : ℤ)
  refine ⟨native_terminal_wall1_pole_global_6435 data p0 bn qn p2 q2 r2 Tn norm
    width cap primitive j level J e Jn en df gPow dPow C₄ root cPow ratioPow hdr hRn, ?_⟩
  exact native_terminal_wall1_mass_global_6435 data p0 bn qn p2 q2 r2 Tn norm
    width cap primitive j level J e Jn en df gPow dPow C₄ root cPow ratioPow

theorem native_terminal_wall1_II_global_6434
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
    (hRz : hasseR (J.map jK) (e.map jK) (ratModel root).num (ratModel root).denom = 0) :
    let degR : ℚ := spatialDegree R
    let zDen : ℚ := (B.den.natDegree : ℤ)
    let degK : ℚ := spatialDegree (nativeDeterminantValue p q r)
    let degY : ℚ := ((alphaY (C A.eta) B.num B.den).natDegree : ℤ)
    let degU : ℚ := (spatialDegree A.P : ℚ) + (spatialDegree B.next : ℚ) + degY
    let nLow : ℚ := ((D.n0 + D.n1 : ℕ) : ℤ)
    let nThree : ℚ := (D.n3 : ℤ)
    Wall1RowII6434 degR zDen degK degU degY nLow nThree := by
  let H : ℤ := ((2 ^ j : ℕ) : ℤ)
  let JL := J.map jK
  let eL := e.map jK
  let P := (ratModel root).num
  let Q := (ratModel root).denom
  let log := rationalDerivative root / root
  have hjK : Function.Injective jK := (algebraMap K L).injective
  have hJnL : JL ≠ 0 := (Polynomial.map_ne_zero_iff hjK).mpr Jn
  have hEnL : eL ≠ 0 := (Polynomial.map_ne_zero_iff hjK).mpr en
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
  let sites : Finset L :=
    ((terminalSupport gV ∪ terminalSupport rV) ∪ (terminalSupport kV ∪ terminalSupport dV)) ∪
    ((terminalSupport yV ∪ terminalSupport log) ∪ alphaThreeSites D)
  have hsub_g : terminalSupport gV ⊆ sites := by intro x hx; simp [sites, hx]
  have hsub_r : terminalSupport rV ⊆ sites := by intro x hx; simp [sites, hx]
  have hsub_k : terminalSupport kV ⊆ sites := by intro x hx; simp [sites, hx]
  have hsub_d : terminalSupport dV ⊆ sites := by intro x hx; simp [sites, hx]
  have hsub_y : terminalSupport yV ⊆ sites := by intro x hx; simp [sites, hx]
  have hsub_log : terminalSupport log ⊆ sites := by intro x hx; simp [sites, hx]
  have hsub_th : alphaThreeSites D ⊆ sites := by intro x hx; simp [sites, hx]
  have hHpos : (0 : ℤ) < H := by dsimp only [H]; positivity
  have hpoint : ∀ x ∈ sites,
      44 * alphaThreeCredit D x - 42 * squarePolarAllowance D x ≤
        12 * ord x kV + 23 * (2 * ord x dV + ord x yV) -
        2 * (ord x gV - ord x rV) - 18 * ord x gV - 14 * ord x yV +
        12 * terminalDerivativeCharge j J x + 3 * (H * ord x log) := by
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
      rw [hord_log x, hord_root x]; have h1 := hlog_bounds.1; nlinarith only [h1, hHpos]
    have hΛ_ev : ord x root % 2 = 0 → 0 ≤ H * ord x log := by
      intro hev; rw [hord_log x, hord_root x]
      have h2 := hlog_bounds.2 (by rwa [← hord_root x]); nlinarith only [h2, hHpos]
    have hJmult : (data.pointNumbers x m).secondNumerator = H * (JL.rootMultiplicity x : ℤ) := by
      change ord x (ext (planeMap (A.secondG B))) = _
      rw [gPow, map_pow, map_pow, ord_pow x (lift _ (nzK _ Jn)), extended_polynomial_order]
    have hEmult : (data.pointNumbers x m).secondDenominator = H * (eL.rootMultiplicity x : ℤ) := by
      change ord x (ext (planeMap B.den)) = _
      rw [dPow, map_pow, map_pow, ord_pow x (lift _ (nzK _ en)), extended_polynomial_order]
    have hJE_of_GH : (data.pointNumbers x m).secondNumerator = H →
        JL.rootMultiplicity x = 1 ∧ eL.rootMultiplicity x = 0 := by
      intro hGH
      have hJ1 : JL.rootMultiplicity x = 1 := by
        rw [hGH] at hJmult; have : (JL.rootMultiplicity x : ℤ) = 1 := by nlinarith only [hJmult, hHpos]
        omega
      have hz0 : (data.pointNumbers x m).secondDenominator = 0 := by
        rcases pr.coprime_second with h' | h' <;> omega
      have hE0 : eL.rootMultiplicity x = 0 := by
        rw [hz0] at hEmult; have : (eL.rootMultiplicity x : ℤ) = 0 := by nlinarith only [hEmult, hHpos]
        omega
      exact ⟨hJ1, hE0⟩
    have hno23 : (data.pointNumbers x m).secondNumerator = H → 0 < ord x root →
        ord x root % 4 ≠ 2 ∧ ord x root % 4 ≠ 3 := by
      intro hGH hbpos
      obtain ⟨hJ1, hE0⟩ := hJE_of_GH hGH
      rw [hord_root x] at hbpos ⊢
      constructor
      · intro h2; exact hasse_R_ne_zero_simple_J_mod23 x hJnL hEnL hPn hQn hcopPQ hJ1 hE0 hbpos (Or.inl h2) hRz
      · intro h3; exact hasse_R_ne_zero_simple_J_mod23 x hJnL hEnL hPn hQn hcopPQ hJ1 hE0 hbpos (Or.inr h3) hRz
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
          H * (ν - ν % 2) ≤ H * ord x log ∧
          ((data.pointNumbers x m).secondNumerator = H → 2 * H ≤ H * ord x log) ∧
          ((data.pointNumbers x m).secondNumerator = H → 4 ≤ ν → 6 * H ≤ H * ord x log) := by
      intro hGpos hLF hLS
      have hz0 : (data.pointNumbers x m).secondDenominator = 0 := by
        rcases pr.coprime_second with h' | h' <;> omega
      obtain ⟨hb0, hνpos, hHν⟩ :=
        wall1_fourth_error_near data j level e en dPow C₄ root cPow ratioPow rn hr1 x m hz0 hLF hLS
      have hνpos' : 0 < (P + Q).rootMultiplicity x := hνpos
      refine ⟨hb0, ((P + Q).rootMultiplicity x : ℤ), by exact_mod_cast hνpos', hHν, ?_, ?_, ?_⟩
      · rw [hord_log x, hb0, abs_zero, sub_zero]
        have hne := hasse_log_near_even x hWn; nlinarith only [hne, hHpos]
      · intro hGH
        obtain ⟨hJ1, hE0⟩ := hJE_of_GH hGH
        have hb0' : (P.rootMultiplicity x : ℤ) - (Q.rootMultiplicity x : ℤ) = 0 := by
          rw [← hord_root x]; exact hb0
        have h2 := (hasse_zero_R_simple_J_near x hJnL hEnL hPn hQn hcopPQ hWn hRz hJ1 hE0 hb0').1 (Nat.succ_le_of_lt hνpos')
        rw [hord_log x, hb0, abs_zero, sub_zero]; nlinarith only [h2, hHpos]
      · intro hGH hν4
        obtain ⟨hJ1, hE0⟩ := hJE_of_GH hGH
        have hb0' : (P.rootMultiplicity x : ℤ) - (Q.rootMultiplicity x : ℤ) = 0 := by
          rw [← hord_root x]; exact hb0
        have h6 := (hasse_zero_R_simple_J_near x hJnL hEnL hPn hQn hcopPQ hWn hRz hJ1 hE0 hb0').2 (by exact_mod_cast hν4)
        rw [hord_log x, hb0, abs_zero, sub_zero]; nlinarith only [h6, hHpos]
    have hs := data.S_order_lower_basic A B p0 bn qn p2 q2 r2 Tn norm cap primitive x
    rw [hδ_eq,hv_eq] at hs
    exact local_wall1_II_6434 pr j level (ord x root) (H * ord x log)
      (terminalDerivativeCharge j J x) hs hGdiv hzdiv hc_eq hb_eq hΛ_lo hΛ_ev hno23 hnear
  have hsum := Finset.sum_le_sum hpoint
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    terminal_sum_degree gV sites hsub_g, terminal_sum_degree rV sites hsub_r,
    terminal_sum_degree kV sites hsub_k, terminal_sum_degree dV sites hsub_d,
    terminal_sum_degree yV sites hsub_y, terminal_sum_degree log sites hsub_log] at hsum
  have hth_sum := sum_three_credit D cap sites hsub_th
  have hlow_sum := sum_allowance_le D sites
  have hc_cap := second_ratio_even_root_cap_tight A B j J e Jn en df gPow dPow sites
  have hlog_deg : spatialDegree log ≤ -1 := terminal_log_degree rn hdr
  have hlog_le0 : H * spatialDegree log ≤ 0 := by nlinarith only [hlog_deg, hHpos]
  obtain ⟨hdG, hdK, hdY, hdR, hdD⟩ := wall1_global_degrees data bn qn q2 width
  have hInt :
      20 * 524288 - 2 * spatialDegree R + 8 * (B.den.natDegree : ℤ) ≤
        6 * spatialDegree (nativeDeterminantValue p q r) +
        23 * (spatialDegree A.P + spatialDegree B.next + ((alphaY (C A.eta) B.num B.den).natDegree : ℤ)) -
        11 * ((alphaY (C A.eta) B.num B.den).natDegree : ℤ) +
        42 * ((D.n0 + D.n1 : ℕ) : ℤ) - 44 * (D.n3 : ℤ) := by
    rw [hth_sum, hdG, hdY, hdR] at hsum
    linarith only [hsum, hlow_sum, hc_cap, hlog_le0, hdK, hdD]
  have hQ := Int.cast_le (R := ℚ).mpr hInt
  push_cast at hQ
  unfold Wall1RowII6434
  push_cast
  linarith only [hQ]

end GlobalBridge
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
