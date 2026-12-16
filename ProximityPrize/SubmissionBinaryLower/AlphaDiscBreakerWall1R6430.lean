import ProximityPrize.SubmissionBinaryLower.GroupOfNativeAlphaTerminalTransportBonuses6407
import ProximityPrize.SubmissionBinaryLower.GroupOfNativeAlphaTerminalSLowerLocal6407
import ProximityPrize.SubmissionBinaryLower.GroupOfNativeAlphaTerminalTransportBonuses6407

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1Hasse2
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4000

/-! ## Section 1: Power-of-two and even-root charge helpers -/

private lemma two_pow_mod_three_ne_zero (j : ℕ) : ((2 ^ j : ℕ) : ℤ) % 3 ≠ 0 := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [pow_succ, Nat.cast_mul, Nat.cast_ofNat]
    omega



lemma sub_mul_three_mod_three_ne_zero (r H : ℤ) (hH3 : H % 3 ≠ 0) :
    (3 * r - 2 * H) % 3 ≠ 0 := by omega

lemma H_properties (j : ℕ) (hj : 4 ≤ j) :
    let H : ℤ := ((2 ^ j : ℕ) : ℤ)
    16 ≤ H ∧ 16 ∣ H ∧ H % 3 ≠ 0 ∧ (H = 16 ∨ H = 32 ∨ 64 ≤ H) := by
  intro H
  have h16 : (16 : ℕ) ≤ 2 ^ j := Nat.pow_le_pow_right (by decide : 0 < 2) hj
  have hdvd : (16 : ℕ) ∣ 2 ^ j := by
    have : 2 ^ j = 16 * 2 ^ (j - 4) := by
      rw [show (16 : ℕ) = 2 ^ 4 by decide, ← pow_add, Nat.add_sub_of_le hj]
    exact ⟨2 ^ (j - 4), this⟩
  have hcases : j = 4 ∨ j = 5 ∨ 6 ≤ j := by omega
  refine ⟨by dsimp only [H]; exact_mod_cast h16, by dsimp only [H]; exact_mod_cast hdvd,
    two_pow_mod_three_ne_zero j, ?_⟩
  rcases hcases with rfl | rfl | h6
  · left; decide
  · right; left; decide
  · right; right
    have h64 : (64 : ℕ) ≤ 2 ^ j := Nat.pow_le_pow_right (by decide : 0 < 2) h6
    dsimp only [H]; exact_mod_cast h64

lemma charge_properties (H G c : ℤ) (hH : 16 ≤ H) (hG0 : 0 ≤ G)
    (hGdiv : H ∣ G) (hc : c = G - H * ((G / H) % 2)) :
    0 ≤ c ∧ (G = 0 ∨ G = H ∨ 2 * H ≤ G) ∧
    (2 * H ≤ G → 2 * G ≤ 3 * c ∧ 15 * G + 12 * H ≤ 30 * c) := by
  obtain ⟨q, rfl⟩ := hGdiv
  have hHpos : 0 < H := by linarith only [hH]
  have hq0 : 0 ≤ q := by nlinarith only [hHpos, hG0]
  have hdiv : H * q / H = q := Int.mul_ediv_cancel_left q (ne_of_gt hHpos)
  rw [hdiv] at hc
  have hqmod : q % 2 = 0 ∨ q % 2 = 1 := by omega
  refine ⟨?_, ?_, ?_⟩
  · rcases hqmod with h | h
    · rw [hc, h]; nlinarith only [hHpos, hq0]
    · have hq1 : 1 ≤ q := by omega
      rw [hc, h]; nlinarith only [hHpos, hq1]
  · have hq3 : q = 0 ∨ q = 1 ∨ 2 ≤ q := by omega
    rcases hq3 with rfl | rfl | h2
    · left; ring
    · right; left; ring
    · right; right; nlinarith only [hHpos, h2]
  · intro h2H
    have hq2 : 2 ≤ q := by nlinarith only [hHpos, h2H]
    have hcases : q = 2 ∨ q = 3 ∨ 4 ≤ q := by omega
    rcases hcases with rfl | rfl | h4
    · rw [hc]; norm_num; constructor <;> linarith only [hHpos]
    · rw [hc]; norm_num; constructor <;> linarith only [hHpos]
    · rcases hqmod with h | h <;> rw [hc, h] <;> constructor <;> nlinarith only [hHpos, h4]

/-! ## Section 2: `TerminalPointRows` structural lemmas (Cases A, B, C) -/

lemma wall1_basic {kind : TerminalSiteKind} {n : TerminalPointNumbers}
    (pr : TerminalPointRows kind n) :
    let r := 2 * n.terminalDenominator + n.finalSource
    let w := n.secondNumerator - n.firstDirection
    let δ := kind.lowAllowance
    let v := kind.threeCredit
    r = n.firstCoefficient + 2 * n.crossPolynomial ∧
    0 ≤ n.wronskianOrder ∧
    -δ ≤ n.determinantRoot ∧
    2 * w - r - 6 * δ ≤ 4 * n.determinantRoot ∧
    (2 * w > r + 2 * δ → 2 * w - r + n.wronskianOrder - 6 * δ ≤ 4 * n.determinantRoot) ∧
    (δ = 0 → n.finalSource = 1 → 1 ≤ r) ∧
    (δ = 0 ∨ δ = 1) ∧
    (v = 0 ∨ v = 1) ∧
    (v = 1 → δ = 0 ∧ n.leading = 1 ∧ w + 4 ≤ 2 * n.determinantRoot ∧
      1 ≤ r ∧ n.effectivePole + 4 ≤ 2 * n.wronskianOrder) ∧
    (0 < n.secondNumerator → δ = 1 → n.finalSource = 1) := by
  intro r w δ v
  have hr : r = n.firstCoefficient + 2 * n.crossPolynomial := by
    have hD := pr.D_eq; have hf := pr.second_factor; dsimp only [r]; omega
  have hθ0 : 0 ≤ n.wronskianOrder := by
    have h1 := pr.effective_pole_nonneg; have h2 := pr.effective_pole_cap; omega
  have hhp : n.effectivePole ≤ 2 * n.halfPole := by
    unfold TerminalPointNumbers.halfPole; omega
  have hK_m : n.effectivePole - 2 * δ ≤ 2 * n.determinantRoot := by
    have h1 := pr.determinant_lower; have h2 := pr.det_eq; dsimp only [δ]; omega
  have hK_lo : -δ ≤ n.determinantRoot := by
    have := pr.effective_pole_nonneg; omega
  have hloss : n.shiftedLoss = 2 * w - r := by
    have h1 := pr.loss; have h2 := pr.phi_eq; dsimp only [w, r]; omega
  have hshift_gt : 2 * w > r + 2 * δ →
      2 * w - r + n.wronskianOrder - 6 * δ ≤ 4 * n.determinantRoot := by
    intro hgt
    have hsc := pr.shift_cap
    rw [hloss] at hsc
    dsimp only [δ] at hgt ⊢
    have : 2 * w - r - 2 * kind.lowAllowance ≤ 2 * n.effectivePole - n.wronskianOrder := by
      omega
    omega
  have hshift : 2 * w - r - 6 * δ ≤ 4 * n.determinantRoot := by
    by_cases hgt : 2 * w > r + 2 * δ
    · have := hshift_gt hgt; omega
    · omega
  have hδ01 : δ = 0 ∨ δ = 1 := by cases kind <;> simp [δ, TerminalSiteKind.lowAllowance]
  have hv01 : v = 0 ∨ v = 1 := by cases kind <;> simp [v, TerminalSiteKind.threeCredit]
  have he1 : δ = 0 → n.finalSource = 1 → 1 ≤ r := by
    intro hδ0 he1
    have ho := pr.source_lower
    have hf := pr.second_factor
    have hC := pr.cross_polynomial_nonneg
    dsimp only [δ] at hδ0
    omega
  have hv1 : v = 1 → δ = 0 ∧ n.leading = 1 ∧ w + 4 ≤ 2 * n.determinantRoot ∧
      1 ≤ r ∧ n.effectivePole + 4 ≤ 2 * n.wronskianOrder := by
    intro hv1
    have hkind : kind = .three := by cases kind <;> simp_all [v, TerminalSiteKind.threeCredit]
    have hδ0 : δ = 0 := by subst hkind; rfl
    have ha1 := pr.three_leading hkind
    have hm2 := pr.three_middle hkind
    have hres := pr.three_resultant hkind
    have hS := pr.S_eq
    have hdet := pr.det_eq
    have he := pr.second_source_simple
    have hff := pr.first_factor
    have hy := pr.first_source_simple
    have hC := pr.cross_polynomial_nonneg
    have hcap := pr.three_effective_pole_cap hkind
    dsimp only [w]
    refine ⟨hδ0, ha1, ?_, ?_, hcap⟩
    · omega
    · omega
  have hGpos_δ1 : 0 < n.secondNumerator → δ = 1 → n.finalSource = 1 := by
    intro hGpos hδ1
    have hnode : kind.isNode = 1 := by
      cases kind <;> simp_all [δ, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode]
    have hy1 := pr.originY1 hnode
    rw [ite_eq_left hGpos] at hy1
    exact hy1
  exact ⟨hr, hθ0, hK_lo, hshift, hshift_gt, he1, hδ01, hv01, hv1, hGpos_δ1⟩

lemma wall1_caseA_bounds {kind : TerminalSiteKind} {n : TerminalPointNumbers}
    (pr : TerminalPointRows kind n) (hG : n.secondNumerator = 0) :
    let r := 2 * n.terminalDenominator + n.finalSource
    let w := n.secondNumerator - n.firstDirection
    let δ := kind.lowAllowance
    let v := kind.threeCredit
    0 ≤ n.firstCoefficient ∧
    0 ≤ r ∧
    (δ = 1 → n.finalSource = 0) ∧
    w ≤ r + δ ∧
    (w < 0 → -w ≤ n.determinantRoot) ∧
    (v = 1 → 2 ≤ r ∧ w ≤ 0 ∧ (w < 0 → 1 - w ≤ n.determinantRoot)) := by
  intro r w δ v
  obtain ⟨hr, _, hK_lo, _, _, _, hδ01, _, hv1, _⟩ := wall1_basic pr
  have hδ1_node : δ = 1 → kind.isNode = 1 := by
    cases kind <;> simp [δ, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode]
  have hδ1_e0 : δ = 1 → n.finalSource = 0 := by
    intro hδ1
    have hy1 := pr.originY1 (hδ1_node hδ1)
    rw [hG] at hy1
    simpa using hy1
  have ho0 : 0 ≤ n.firstCoefficient := by
    have hso := pr.source_lower
    have hsf := pr.second_factor
    rcases hδ01 with hδ0 | hδ1
    · omega
    · have he0 := hδ1_e0 hδ1
      omega
  have hC0 := pr.cross_polynomial_nonneg
  have hu0 := pr.first_numerator_nonneg
  have ha0 := pr.leading_nonneg
  have hm0 := pr.middle_lower
  have hff := pr.first_factor
  have hy := pr.first_source_simple
  have he := pr.second_source_simple
  have htri_p := pr.polar_triangle
  have htri_r := pr.root_triangle
  have hpol := pr.polar_eq
  have hw_eq := pr.w_eq
  have hphi := pr.phi_eq
  have hsh : n.shiftedRoot = n.firstCoefficient + n.firstNumerator + n.crossPolynomial - w := by
    dsimp only [w]; omega
  have hpol' : n.polarOrder = n.leading - 2 * w := by
    rw [hpol]; dsimp only [w]; omega
  have hr0 : 0 ≤ r := by omega
  have hw_le : w ≤ r + δ := by
    by_contra hgt
    push Not at hgt
    rcases hδ01 with hδ0 | hδ1
    · have hK0 : 0 ≤ n.determinantRoot := by omega
      have hpol_lt_K : n.polarOrder < n.determinantRoot := by omega
      have hsh_le_pol : n.shiftedRoot ≤ n.polarOrder := by
        have : min n.determinantRoot n.shiftedRoot ≤ n.polarOrder := htri_p
        omega
      have hforce : n.firstNumerator = 0 ∧ n.crossPolynomial = 0 ∧ n.middle = 0 ∧
          n.initialSource = 1 ∧ w = r + 1 := by omega
      have hmp := pr.middle_plane
      have hcf := pr.cross_formula
      have hsf := pr.second_factor
      have hD := pr.D_eq
      have hwr := pr.wronskian
      have hm_nn := pr.effective_pole_nonneg
      have hhp0 : 0 ≤ n.halfPole := by unfold TerminalPointNumbers.halfPole; omega
      have hpb_le : 2 * n.middlePayment δ ≤ r + 1 := by
        unfold TerminalPointNumbers.middlePayment
        dsimp only [δ] at hδ0 ⊢
        rw [hδ0, hforce.2.2.1, hwr, hforce.1]
        have : n.firstCoefficient = r := by omega
        omega
      dsimp only [w, δ] at hforce hδ0 hpb_le ⊢
      rw [hδ0] at hmp hpb_le
      omega
    · have hK1 : -1 ≤ n.determinantRoot := by omega
      have ha_cap : n.leading ≤ 2 * n.firstCoefficient + 1 + (if 0 < n.firstNumerator then 1 else 0) := by
        have hy0 := pr.originY (hδ1_node hδ1)
        split_ifs at hy0 ⊢ <;> omega
      have hpol_lt_K : n.polarOrder < n.determinantRoot := by
        split_ifs at ha_cap <;> omega
      have hpol_lt_sh : n.polarOrder < n.shiftedRoot := by
        split_ifs at ha_cap <;> omega
      have : min n.determinantRoot n.shiftedRoot ≤ n.polarOrder := htri_p
      omega
  have hw_neg : w < 0 → -w ≤ n.determinantRoot := by
    intro hneg
    have : min n.polarOrder n.shiftedRoot ≤ n.determinantRoot := htri_r
    omega
  have hv1_A : v = 1 → 2 ≤ r ∧ w ≤ 0 ∧ (w < 0 → 1 - w ≤ n.determinantRoot) := by
    intro hv
    have hkind : kind = .three := by cases kind <;> simp_all [v, TerminalSiteKind.threeCredit]
    have hnode : kind.isNode = 1 := by subst hkind; rfl
    have hδ0 : δ = 0 := by subst hkind; rfl
    have he0 : n.finalSource = 0 := by
      have hy1 := pr.originY1 hnode; rw [hG] at hy1; simpa using hy1
    have ha1 := pr.three_leading hkind
    have hm2 := pr.three_middle hkind
    have hsf := pr.second_factor
    have ho2 : 2 ≤ n.firstCoefficient := by omega
    have hr2 : 2 ≤ r := by omega
    have hm_zero : n.effectivePole = 0 := by
      by_contra hne
      have hmpos : 0 < n.effectivePole := by have := pr.effective_pole_nonneg; omega
      have hqf := pr.quartic_first hmpos
      have hql := pr.quartic_limit
      rw [hnode, hG] at hqf hql
      dsimp only [δ] at hδ0
      rw [hδ0] at hqf hql
      omega
    have hw0 : w ≤ 0 := by
      have hpl := pr.polar_lower
      have hhp0 : n.halfPole = 0 := by unfold TerminalPointNumbers.halfPole; rw [hm_zero]; decide
      have hwr := pr.wronskian
      dsimp only [δ] at hδ0
      rw [hhp0, hm_zero, hδ0, ha1] at hpl
      dsimp only [w]
      omega
    have hw_neg3 : w < 0 → 1 - w ≤ n.determinantRoot := by
      intro hneg
      have : min n.polarOrder n.shiftedRoot ≤ n.determinantRoot := htri_r
      omega
    exact ⟨hr2, hw0, hw_neg3⟩
  exact ⟨ho0, hr0, hδ1_e0, hw_le, hw_neg, hv1_A⟩

lemma wall1_caseB_ge {kind : TerminalSiteKind} {n : TerminalPointNumbers}
    (pr : TerminalPointRows kind n) (hG : 0 < n.secondNumerator)
    (hC : n.secondNumerator ≤ n.crossPolynomial) :
    let r := 2 * n.terminalDenominator + n.finalSource
    let w := n.secondNumerator - n.firstDirection
    let δ := kind.lowAllowance
    n.secondNumerator ≤ n.firstNumerator ∧
    2 * n.secondNumerator - δ ≤ r ∧
    w ≤ r := by
  intro r w δ
  obtain ⟨hr, _, hK_lo, _, _, _, hδ01, _, _, _⟩ := wall1_basic pr
  have hz0 : n.secondDenominator = 0 := by
    rcases pr.coprime_second with h | h <;> omega
  have huf := pr.cross_upper_first
  have hyd := pr.first_denominator_nonneg
  have huG : n.secondNumerator ≤ n.firstNumerator := by omega
  have ho := pr.source_lower
  have hr2G : 2 * n.secondNumerator - δ ≤ r := by dsimp only [δ]; omega
  have hw_le : w ≤ r := by
    by_contra hgt
    push Not at hgt
    have hpol := pr.polar_eq
    have hw_eq := pr.w_eq
    have hphi := pr.phi_eq
    have hff := pr.first_factor
    have hy := pr.first_source_simple
    have hm := pr.middle_lower
    have htri_p := pr.polar_triangle
    have hpol' : n.polarOrder = n.leading + 2 * n.secondNumerator - 2 * w := by
      rw [hpol]; dsimp only [w]; omega
    have hsh : n.shiftedRoot = n.firstCoefficient + n.firstNumerator + n.crossPolynomial - w := by
      dsimp only [w]; omega
    have : min n.determinantRoot n.shiftedRoot ≤ n.polarOrder := htri_p
    dsimp only [δ] at hδ01 hK_lo hr2G ⊢
    omega
  exact ⟨huG, hr2G, hw_le⟩

lemma wall1_caseB_lt {kind : TerminalSiteKind} {n : TerminalPointNumbers}
    (pr : TerminalPointRows kind n) (hG : 0 < n.secondNumerator)
    (hC : n.crossPolynomial < n.secondNumerator) :
    let r := 2 * n.terminalDenominator + n.finalSource
    let v := kind.threeCredit
    n.firstNumerator = n.crossPolynomial ∧
    n.wronskianOrder = r ∧
    0 ≤ r ∧
    0 < n.secondNumerator + n.firstDenominator - n.crossPolynomial ∧
    (v = 1 → 2 ≤ r) := by
  intro r v
  obtain ⟨hr, hθ0, _, _, _, _, _, _, hv1, _⟩ := wall1_basic pr
  have hz0 : n.secondDenominator = 0 := by
    rcases pr.coprime_second with h | h <;> omega
  have hcl := pr.cross_low
  have huf := pr.cross_upper_first
  have hyd := pr.first_denominator_nonneg
  have huC : n.firstNumerator = n.crossPolynomial := by omega
  have hθr : n.wronskianOrder = r := by have := pr.wronskian; omega
  have hv2 : v = 1 → 2 ≤ r := by
    intro hv
    have hcap := (hv1 hv).2.2.2.2
    have hm0 := pr.effective_pole_nonneg
    omega
  exact ⟨huC, hθr, by omega, by omega, hv2⟩

lemma wall1_caseC_dichotomy {kind : TerminalSiteKind} {n : TerminalPointNumbers}
    (pr : TerminalPointRows kind n) (hG8 : 8 ≤ n.secondNumerator)
    (hwr : 2 * n.terminalDenominator + n.finalSource < n.secondNumerator - n.firstDirection) :
    let r := 2 * n.terminalDenominator + n.finalSource
    let w := n.secondNumerator - n.firstDirection
    let δ := kind.lowAllowance
    let v := kind.threeCredit
    n.crossPolynomial < n.secondNumerator ∧
    n.firstNumerator = n.crossPolynomial ∧
    n.wronskianOrder = r ∧
    0 ≤ r ∧
    ((w = 2 * n.secondNumerator + n.leading - r ∧
      n.effectivePole = w - δ ∧
      w ≤ 2 * r + δ - 4 * v ∧
      w - 3 * δ ≤ 2 * n.determinantRoot ∧
      5 * w ≤ 4 * n.secondNumerator + 4 * r - 2 * n.finalSource + 5 * δ + 2 ∧
      (δ = 0 → w % 2 = 1 → w + 1 ≤ 2 * n.determinantRoot)) ∨
     (δ = 1 ∧ v = 0 ∧ w = r + 1 ∧ n.determinantRoot = -1 ∧ r ≤ 1 ∧
      0 < n.leading + 2 * n.secondNumerator - w - r ∧
      0 < n.secondNumerator + n.firstDenominator - n.crossPolynomial)) := by
  intro r w δ v
  have hG : 0 < n.secondNumerator := by omega
  have hC : n.crossPolynomial < n.secondNumerator := by
    by_contra hge
    push Not at hge
    have hwle := (wall1_caseB_ge pr hG hge).2.2
    omega
  obtain ⟨huC, hθr, hr0, hLS, _⟩ := wall1_caseB_lt pr hG hC
  obtain ⟨hr, _, hK_lo, _, _, _, hδ01, hv01, hv1, _⟩ := wall1_basic pr
  have hpol := pr.polar_eq
  have hw_eq := pr.w_eq
  have hphi := pr.phi_eq
  have hpol' : n.polarOrder = n.leading + 2 * n.secondNumerator - 2 * w := by
    rw [hpol]; dsimp only [w]; omega
  have hsh : n.shiftedRoot = r - w := by dsimp only [w]; omega
  have htri_p := pr.polar_triangle
  have htri_s := pr.shift_triangle
  refine ⟨hC, huC, hθr, hr0, ?_⟩
  by_cases hmain : w = 2 * n.secondNumerator + n.leading - r
  · left
    have ha0 := pr.leading_nonneg
    have hw9 : 9 ≤ w := by omega
    have hloss : n.shiftedLoss = 2 * w - r := by
      have h1 := pr.loss; dsimp only [w]; omega
    have hm_ge : w - δ ≤ n.effectivePole := by
      have hsc := pr.shift_cap
      rw [hloss, hθr] at hsc
      dsimp only [δ] at hδ01 ⊢
      omega
    have hhp_gt : n.halfPole > n.wronskianOrder - n.effectivePole := by
      unfold TerminalPointNumbers.halfPole
      dsimp only [δ] at hδ01 hm_ge ⊢
      omega
    have hpe := pr.polar_exact hhp_gt
    have hm_eq : n.effectivePole = w - δ := by
      dsimp only [w, δ] at hmain hm_ge hδ01 ⊢
      omega
    have hw_2r : w ≤ 2 * r + δ - 4 * v := by
      have hcap := pr.effective_pole_cap
      rcases hv01 with hv0 | hv1'
      · omega
      · have ⟨hδ0, _, _, _, h3cap⟩ := hv1 hv1'
        omega
    have h2K : w - 3 * δ ≤ 2 * n.determinantRoot := by
      have hdl := pr.determinant_lower
      have hdet := pr.det_eq
      unfold TerminalPointNumbers.halfPole at hdl
      dsimp only [δ] at hm_eq ⊢
      omega
    have h2K_odd : δ = 0 → w % 2 = 1 → w + 1 ≤ 2 * n.determinantRoot := by
      intro hδ0 hodd
      have hdl := pr.determinant_lower
      have hdet := pr.det_eq
      unfold TerminalPointNumbers.halfPole at hdl
      dsimp only [δ] at hδ0 hm_eq
      rw [hδ0, hm_eq] at hdl
      omega
    have h5w : 5 * w ≤ 4 * n.secondNumerator + 4 * r - 2 * n.finalSource + 5 * δ + 2 := by
      have hmp := pr.middle_plane
      have hcf := pr.cross_formula
      have hD := pr.D_eq
      have hsf := pr.second_factor
      have hml := pr.middle_lower
      have hcap := pr.effective_pole_cap
      have h4pb : 4 * n.middlePayment δ ≤ 2 * r - n.effectivePole + 2 := by
        unfold TerminalPointNumbers.middlePayment TerminalPointNumbers.halfPole
        dsimp only [δ] at hml ⊢
        omega
      dsimp only [w, r, δ] at hmp h4pb hm_eq ⊢
      omega
    exact ⟨hmain, hm_eq, hw_2r, h2K, h5w, h2K_odd⟩
  · right
    have hK_eq_sh : n.determinantRoot = r - w := by
      have : min n.determinantRoot n.shiftedRoot ≤ n.polarOrder := htri_p
      have : min n.determinantRoot n.polarOrder ≤ n.shiftedRoot := htri_s
      omega
    have hδ1 : δ = 1 := by omega
    have hw_r1 : w = r + 1 := by omega
    have hK_m1 : n.determinantRoot = -1 := by omega
    have hv0 : v = 0 := by
      rcases hv01 with h | h
      · exact h
      · have := (hv1 h).1; omega
    have hLF_pos : 0 < n.leading + 2 * n.secondNumerator - w - r := by
      have : min n.determinantRoot n.shiftedRoot ≤ n.polarOrder := htri_p
      omega
    have hr_le1 : r ≤ 1 := by
      have hkind_oz : kind = .one ∨ kind = .zero := by
        cases kind <;> simp_all [δ, TerminalSiteKind.lowAllowance]
      have hres : 0 ≤ 11 + n.leading + n.finalSource + 4 * n.resultantDirection := by
        rcases hkind_oz with hk | hk
        · have := pr.one_resultant hk; omega
        · exact pr.zero_resultant hk
      have hS := pr.S_eq
      have hdet := pr.det_eq
      have hff := pr.first_factor
      have hy := pr.first_source_simple
      have hml := pr.middle_lower
      have he := pr.second_source_simple
      have hC0 := pr.cross_polynomial_nonneg
      dsimp only [δ] at hδ1
      omega
    exact ⟨hδ1, hv0, hw_r1, hK_m1, hr_le1, hLF_pos, hLS⟩

/-! ## Section 3: Local integer inequalities I, II, III (Cases A, B, C) -/




/-! ## Section 4: Global Wall 1 rows I, II, III and unified `j ≥ 4` theorem -/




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

/-- Normalized fourth-root ratio (same formula as `terminalNormalizedV`, without `H16FlatPrice6412`). -/
noncomputable def wall1NormalizedV (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (j : ℕ) (e : K[X]) (C₄ : EL) : EL :=
  (ext (planeMap e)) ^ (2 ^ (j - 2)) * (ext (A.terminalD B) * ext (A.terminalV B)) / C₄

/-- Helper: connect the fourth-error identity to `b = 0` and `H * ν ≥ 4 * min(L_F, L_S)`. -/
lemma wall1_fourth_error_near
    (data : A.TerminalData B r)
    (j : ℕ) (level : 4 ≤ j) (e : K[X]) (en : e ≠ 0)
    (dPow : B.den = e ^ (2 ^ j))
    (C₄ root : EL) (cPow : C₄ ^ 4 = ext (A.terminalV B) * ext data.S * ext (A.terminalY B))
    (ratioPow : wall1NormalizedV A B j e C₄ = root ^ (2 ^ (j - 4)))
    (rn : root ≠ 0) (hr1 : root + 1 ≠ 0) (x : L)
    (m : ℤ)
    (hz0 : (data.pointNumbers x m).secondDenominator = 0)
    (hLF : 0 < (data.pointNumbers x m).leading + 2 * (data.pointNumbers x m).secondNumerator -
      ((data.pointNumbers x m).secondNumerator - (data.pointNumbers x m).firstDirection) -
      (2 * (data.pointNumbers x m).terminalDenominator + (data.pointNumbers x m).finalSource))
    (hLS : 0 < (data.pointNumbers x m).secondNumerator + (data.pointNumbers x m).firstDenominator -
      (data.pointNumbers x m).crossPolynomial) :
    ord x root = 0 ∧
    0 < ((ratModel root).num + (ratModel root).denom).rootMultiplicity x ∧
    4 * min ((data.pointNumbers x m).leading + 2 * (data.pointNumbers x m).secondNumerator -
        ((data.pointNumbers x m).secondNumerator - (data.pointNumbers x m).firstDirection) -
        (2 * (data.pointNumbers x m).terminalDenominator + (data.pointNumbers x m).finalSource))
      ((data.pointNumbers x m).secondNumerator + (data.pointNumbers x m).firstDenominator -
        (data.pointNumbers x m).crossPolynomial) ≤
      ((2 ^ j : ℕ) : ℤ) * (((ratModel root).num + (ratModel root).denom).rootMultiplicity x : ℤ) := by
  let u := wall1NormalizedV A B j e C₄
  have lift (w : E) (wn : w ≠ 0) : ext w ≠ 0 := (_root_.map_ne_zero ext).mpr wn
  have Dn := lift _ data.den_ne
  have Vn := lift _ data.terminalV_ne
  have Sn := lift _ data.S_ne
  have Yn := lift _ (A.terminalY_ne B)
  have zn : (ext (planeMap e)) ^ (2 ^ (j - 2)) ≠ 0 := pow_ne_zero _ (lift _ (nzK _ en))
  have cn : C₄ ≠ 0 := fun z => mul_ne_zero (mul_ne_zero Vn Sn) Yn
    (by rw [← cPow, z, zero_pow (by decide)])
  have pw : (2 : ℕ) ^ (j - 2) * 4 = 2 ^ j := by
    rw [← show (2 : ℕ) ^ 2 = 4 by decide, ← pow_add, Nat.sub_add_cancel (by omega)]
  have zEq : ((ext (planeMap e)) ^ (2 ^ (j - 2))) ^ 4 = ext (planeMap B.den) := by
    rw [← pow_mul, pw, dPow, map_pow, map_pow]
  have clearance : ext (A.terminalD B) = ext B.next * ext (A.terminalCross B) := by
    unfold NativeAlphaData.terminalD; rw [map_mul]
  let errA : E := planeMap B.den * ((planeMap (C A.gamma)) ^ 2 * planeMap (D.gj 2)) *
    (A.terminalZ B) ^ 2 * data.S / ((A.terminalV B) ^ 2 * A.terminalY B)
  let errB : E := planeMap (A.secondG B) * planeMap A.layer.den / (A.terminalCross B)
  have hid : (u + 1) ^ 4 = ext errA + ext errB := by
    have core := congrArg ext data.fourth_error_identity
    simp only [map_mul, map_add, map_pow] at core
    have val := terminal_normalized_fourth (ext (A.terminalD B)) (ext (A.terminalV B))
      (ext data.S) (ext (A.terminalY B)) (ext (planeMap B.den))
      ((ext (planeMap e)) ^ (2 ^ (j - 2)))
      (ext ((planeMap (C A.gamma)) ^ 2 * planeMap (D.gj 2))) (ext (A.terminalZ B))
      (ext (planeMap (A.secondG B))) (ext (planeMap A.layer.den))
      (ext B.next) (ext (A.terminalCross B)) C₄
      Vn Sn Yn (lift _ B.next_ne) (lift _ data.terminalCross_ne) zEq cPow clearance
      (by simpa only [NativeAlphaData.TerminalData.fourthErrA,
          NativeAlphaData.TerminalData.fourthErrB, map_mul, map_pow, map_div₀] using core)
    simpa only [u, wall1NormalizedV, errA, errB, map_mul, map_pow, map_div₀] using val
  have hu1 : u + 1 = (root + 1) ^ (2 ^ (j - 4)) := by
    dsimp only [u]; rw [ratioPow, add_pow_char_pow _ _ 2 (j - 4), one_pow]
  have hu1_ne : u + 1 ≠ 0 := by rw [hu1]; exact pow_ne_zero _ hr1
  have herrA_ne : errA ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (nzK _ B.den_ne)
      (mul_ne_zero (pow_ne_zero _ (nzK _ (C_ne_zero.mpr A.gamma_ne))) (nzK _ D.g2_ne_zero)))
      (pow_ne_zero _ data.terminalZ_ne)) data.S_ne)
      (mul_ne_zero (pow_ne_zero _ data.terminalV_ne) (A.terminalY_ne B))
  have herrB_ne : errB ≠ 0 :=
    div_ne_zero (mul_ne_zero (nzK _ data.secondG_ne) (nzK _ A.layer.den_ne)) data.terminalCross_ne
  have hsum_ne : ext errA + ext errB ≠ 0 := by rw [← hid]; exact pow_ne_zero 4 hu1_ne
  have hordA : ord x (ext errA) =
      (data.pointNumbers x m).leading + 2 * (data.pointNumbers x m).secondNumerator -
      ((data.pointNumbers x m).secondNumerator - (data.pointNumbers x m).firstDirection) -
      (2 * (data.pointNumbers x m).terminalDenominator + (data.pointNumbers x m).finalSource) := by
    have heq : errA = data.fourthErrA / (A.terminalV B * data.S * A.terminalY B) := by
      dsimp only [errA]; unfold NativeAlphaData.TerminalData.fourthErrA; field_simp
    have h4 := (data.fourth_error_orders x).1
    have hV : ord x (ext (A.terminalV B)) =
        ord x (ext A.terminalK) - 2 * ord x (ext (A.terminalD B)) := by
      unfold NativeAlphaData.terminalV
      rw [map_div₀, map_pow, ord_div x (lift _ data.root_ne) (pow_ne_zero 2 Dn), ord_pow x Dn]
      push_cast; ring
    have hS : ord x (ext data.S) =
        2 * ord x (ext A.terminalK) + ord x (ext R) - ord x (ext (planeMap (A.secondG B))) := by
      have h1 := congrArg (ord x) (congrArg ext data.R_eq)
      have h2 := congrArg (ord x) (congrArg ext data.det)
      have hSdef : ext data.S = ext (nativeDeterminantValue p q r) * ext data.direction := by
        unfold NativeAlphaData.TerminalData.S; rw [map_mul]
      have h3 := congrArg (ord x) hSdef
      rw [map_mul, ord_mul x (lift _ (nzK _ data.secondG_ne)) (lift _ data.direction_ne)] at h1
      rw [map_pow, ord_pow x (lift _ data.root_ne)] at h2
      rw [ord_mul x (lift _ data.det_ne) (lift _ data.direction_ne)] at h3
      push_cast at h2
      linarith only [h1, h2, h3]
    rw [heq, map_div₀, map_mul, map_mul,
      ord_div x (lift _ data.fourthErrA_ne) (mul_ne_zero (mul_ne_zero Vn Sn) Yn),
      ord_mul x (mul_ne_zero Vn Sn) Yn, ord_mul x Vn Sn]
    dsimp only [NativeAlphaData.TerminalData.pointNumbers, NativeAlphaData.terminalY] at hz0 ⊢
    linarith only [h4, hV, hS, hz0]
  have hordB : ord x (ext errB) =
      (data.pointNumbers x m).secondNumerator + (data.pointNumbers x m).firstDenominator -
      (data.pointNumbers x m).crossPolynomial := by
    dsimp only [errB]
    rw [map_div₀, map_mul,
      ord_div x (mul_ne_zero (lift _ (nzK _ data.secondG_ne)) (lift _ (nzK _ A.layer.den_ne)))
        (lift _ data.terminalCross_ne),
      ord_mul x (lift _ (nzK _ data.secondG_ne)) (lift _ (nzK _ A.layer.den_ne))]
    rfl
  have hmin_le : min (ord x (ext errA)) (ord x (ext errB)) ≤ ord x ((u + 1) ^ 4) := by
    rw [hid]; exact min_le_ord_add x (lift _ herrA_ne) (lift _ herrB_ne) hsum_ne
  have hord_u4 : 4 * ord x ((u + 1) ^ 4) = ((2 ^ j : ℕ) : ℤ) * ord x (root + 1) := by
    rw [ord_pow x hu1_ne, hu1, ord_pow x hr1]
    have hpow : (2 : ℕ) ^ j = 16 * 2 ^ (j - 4) := by
      rw [show (16 : ℕ) = 2 ^ 4 by decide, ← pow_add, Nat.add_sub_of_le level]
    have hpowZ : ((2 ^ j : ℕ) : ℤ) = 16 * ((2 ^ (j - 4) : ℕ) : ℤ) := by exact_mod_cast hpow
    rw [hpowZ]; ring
  have hpos_r1 : 0 < ord x (root + 1) := by
    have hpos_min : 0 < min (ord x (ext errA)) (ord x (ext errB)) := by
      rw [lt_min_iff, hordA, hordB]; exact ⟨hLF, hLS⟩
    have hHpos : (0 : ℤ) < ((2 ^ j : ℕ) : ℤ) := by positivity
    nlinarith only [hpos_min, hmin_le, hord_u4, hHpos]
  have hb0 : ord x root = 0 := by
    have heq : (1 : EL) + (root + 1) = root := by
      rw [add_comm 1, add_assoc, CharTwo.add_self_eq_zero, add_zero]
    have ha := ord_add_of_lt x (one_ne_zero : (1 : EL) ≠ 0) hr1 (by simpa only [ord_one] using hpos_r1)
    rw [heq, ord_one] at ha
    exact ha.2
  have hν_eq : ord x (root + 1) = (((ratModel root).num + (ratModel root).denom).rootMultiplicity x : ℤ) :=
    (ratModel_root_relations root rn).2.2.2.2.2.2 hr1 x hb0
  rw [hν_eq] at hord_u4 hpos_r1
  rw [hordA, hordB] at hmin_le
  exact ⟨hb0, by omega, by linarith only [hmin_le, hord_u4]⟩

/-- Shared global summation bridge: extracts all spatial degrees cleanly. -/
lemma wall1_global_degrees (data : A.TerminalData B r)
    (bn : D.gj 1 ≠ 0) (qn : q ≠ 0)
    (q2 : q ^ 2 = (D.gj 2 * D.gj 1).derivative)
    (width : D.W_F + 1 - 5 * wY + 2 * (D.n0 + D.n1) < 471100) :
    spatialDegree (ext (planeMap (A.secondG B))) = 524288 + (B.den.natDegree : ℤ) ∧
    2 * spatialDegree (ext A.terminalK) = spatialDegree (nativeDeterminantValue p q r) ∧
    spatialDegree (ext (A.terminalY B)) = ((alphaY (C A.eta) B.num B.den).natDegree : ℤ) ∧
    spatialDegree (ext R) = spatialDegree R ∧
    2 * spatialDegree (ext (A.terminalD B)) = spatialDegree A.P + spatialDegree B.next := by
  have hG : spatialDegree (ext (planeMap (A.secondG B))) = 524288 + (B.den.natDegree : ℤ) := by
    rw [spatialDegree_extend _ _ (nzK _ data.secondG_ne), spatialDegree_algebraMap,
      (A.second_G_degree B bn width).2]
    push_cast; ring
  obtain ⟨_, hD, hK⟩ := data.signed_degree_rows bn qn q2 width
  have hK' : 2 * spatialDegree (ext A.terminalK) = spatialDegree (nativeDeterminantValue p q r) := by
    rw [spatialDegree_extend _ _ data.root_ne]; omega
  have hY : spatialDegree (ext (A.terminalY B)) = ((alphaY (C A.eta) B.num B.den).natDegree : ℤ) := by
    rw [spatialDegree_extend _ _ (A.terminalY_ne B)]
    unfold NativeAlphaData.terminalY
    exact spatialDegree_algebraMap _
  have hR : spatialDegree (ext R) = spatialDegree R :=
    spatialDegree_extend _ _ data.R_ne
  have hD' : 2 * spatialDegree (ext (A.terminalD B)) = spatialDegree A.P + spatialDegree B.next := by
    rw [spatialDegree_extend _ _ data.den_ne]; exact hD
  exact ⟨hG, hK', hY, hR, hD'⟩

/-- Shared local order relation `H * ord x root = 4 * (z + K - r + w)`. -/
lemma wall1_local_b_eq
    (data : A.TerminalData B r)
    (j : ℕ) (level : 4 ≤ j) (e : K[X]) (en : e ≠ 0)
    (dPow : B.den = e ^ (2 ^ j))
    (C₄ root : EL) (cPow : C₄ ^ 4 = ext (A.terminalV B) * ext data.S * ext (A.terminalY B))
    (ratioPow : wall1NormalizedV A B j e C₄ = root ^ (2 ^ (j - 4)))
    (rn : root ≠ 0) {kind : TerminalSiteKind} (x : L) (m : ℤ)
    (pr : TerminalPointRows kind (data.pointNumbers x m)) :
    ((2 ^ j : ℕ) : ℤ) * ord x root =
      4 * ((data.pointNumbers x m).secondDenominator + (data.pointNumbers x m).determinantRoot -
        (2 * (data.pointNumbers x m).terminalDenominator + (data.pointNumbers x m).finalSource) +
        ((data.pointNumbers x m).secondNumerator - (data.pointNumbers x m).firstDirection)) := by
  have lift (w : E) (wn : w ≠ 0) : ext w ≠ 0 := (_root_.map_ne_zero ext).mpr wn
  have Dn := lift _ data.den_ne
  have Vn := lift _ data.terminalV_ne
  have Sn := lift _ data.S_ne
  have Yn := lift _ (A.terminalY_ne B)
  have zn : (ext (planeMap e)) ^ (2 ^ (j - 2)) ≠ 0 := pow_ne_zero _ (lift _ (nzK _ en))
  have cn : C₄ ≠ 0 := fun z => mul_ne_zero (mul_ne_zero Vn Sn) Yn
    (by rw [← cPow, z, zero_pow (by decide)])
  have pw : (2 : ℕ) ^ (j - 2) * 4 = 2 ^ j := by
    rw [← show (2 : ℕ) ^ 2 = 4 by decide, ← pow_add, Nat.sub_add_cancel (by omega)]
  have zEq : ((ext (planeMap e)) ^ (2 ^ (j - 2))) ^ 4 = ext (planeMap B.den) := by
    rw [← pow_mul, pw, dPow, map_pow, map_pow]
  have hno := terminal_normalized_order x (ext (A.terminalD B)) (ext (A.terminalV B)) (ext data.S)
    (ext (A.terminalY B)) (ext (planeMap B.den)) ((ext (planeMap e)) ^ (2 ^ (j - 2))) C₄
    Dn Vn Sn Yn zn cn zEq cPow
  have hord_rat : ord x (wall1NormalizedV A B j e C₄) = ((2 ^ (j - 4) : ℕ) : ℤ) * ord x root := by
    rw [ratioPow, ord_pow x rn]
  have hpow16 : ((2 ^ j : ℕ) : ℤ) * ord x root = 4 * (4 * (((2 ^ (j - 4) : ℕ) : ℤ) * ord x root)) := by
    have : (2 : ℕ) ^ j = 16 * 2 ^ (j - 4) := by
      rw [show (16 : ℕ) = 2 ^ 4 by decide, ← pow_add, Nat.add_sub_of_le level]
    have hZ : ((2 ^ j : ℕ) : ℤ) = 16 * ((2 ^ (j - 4) : ℕ) : ℤ) := by exact_mod_cast this
    rw [hZ]; ring
  have hV := pr.V_eq; have hS := pr.S_eq; have hdet := pr.det_eq
  change 4 * ord x (wall1NormalizedV A B j e C₄) = _ at hno
  rw [hord_rat] at hno
  dsimp only [NativeAlphaData.TerminalData.pointNumbers, NativeAlphaData.terminalY] at hno hV hS hdet ⊢
  linarith only [hpow16, hno, hV, hS, hdet]





end GlobalBridge

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
