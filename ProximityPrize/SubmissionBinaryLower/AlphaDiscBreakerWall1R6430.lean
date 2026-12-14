import ProximityPrize.SubmissionBinaryLower.GroupOfNativeAlphaTerminalTransportBonuses6407
import ProximityPrize.SubmissionBinaryLower.GroupOfNativeAlphaTerminalSLowerLocal6407
import ProximityPrize.SubmissionBinaryLower.GroupOfNativeAlphaTerminalTransportBonuses6407
import ProximityPrize.SubmissionBinaryLower.NativeCompanionSite6432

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

private lemma lt_four_mul_min {a b c : ℤ} (h1 : a < 4 * b) (h2 : a < 4 * c) :
    a < 4 * min b c := by rcases min_cases b c with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> assumption

private lemma le_four_mul_min {a b c : ℤ} (h1 : a ≤ 4 * b) (h2 : a ≤ 4 * c) :
    a ≤ 4 * min b c := by rcases min_cases b c with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> assumption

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

/-- Local inequality I (×100 exact integers):
`5000*K + 5000*r - 2944*w - 2622*G - 2050*e + 1000*c + 300*Λ + 475*(H*h) ≥ 12000*v - 13000*δ`. -/
theorem local_wall1_I_6430 {kind : TerminalSiteKind} {n : TerminalPointNumbers}
    (pr : TerminalPointRows kind n)
    (j : ℕ) (hj : 4 ≤ j)
    (b Λ h c : ℤ) :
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
    (0 < G → 0 < n.leading + 2 * G - w - r → 0 < G + n.firstDenominator - n.crossPolynomial →
      b = 0 ∧ ∃ ν : ℤ, 0 < ν ∧
        4 * min (n.leading + 2 * G - w - r) (G + n.firstDenominator - n.crossPolynomial) ≤ H * ν ∧
        H * (ν - ν % 2) ≤ Λ ∧ ν - 2 ≤ h ∧ (4 ≤ ν → 3 ≤ h)) →
    12000 * v - 13000 * δ ≤
      5000 * K + 5000 * r - 2944 * w - 2622 * G - 2050 * e + 1000 * c + 300 * Λ + 475 * (H * h) := by
  intro H r w δ v G K e hGdiv hzdiv hc hb_eq hΛ_lo hΛ_ev hh_lo hh_unit hh_4 hh_mod1 hnear
  obtain ⟨hH16, hH16d, hH3, _⟩ := H_properties j hj
  obtain ⟨hc0, hG_cases, hG_2H⟩ := charge_properties H G c hH16 pr.second_numerator_nonneg hGdiv hc
  obtain ⟨hr_eq, hθ0, hK_lo, hshift, hshift_gt, he1, hδ01, hv01, hv1, _⟩ := wall1_basic pr
  have he01 : e = 0 ∨ e = 1 := pr.second_source_simple
  have he_ge0 : 0 ≤ e := by rcases he01 with h' | h' <;> linarith only [h']
  have he_le1 : e ≤ 1 := by rcases he01 with h' | h' <;> linarith only [h']
  have ha0 : 0 ≤ n.leading := pr.leading_nonneg
  have hδ_ge0 : 0 ≤ δ := by rcases hδ01 with h' | h' <;> linarith only [h']
  have hδ_le1 : δ ≤ 1 := by rcases hδ01 with h' | h' <;> linarith only [h']
  have hHh_lo : -2 * H ≤ H * h := by nlinarith only [hh_lo, hH16]
  rcases hG_cases with hG0 | hG_pos_cases
  · -- CASE A: G = 0
    obtain ⟨ho0, hr0, hδ1_e0, hw_le, hw_neg, hv1_A⟩ := wall1_caseA_bounds pr hG0
    have hc_eq0 : c = 0 := by rw [hc, hG0]; simp
    have hcost : -5000 * |K - r + w| ≤ 300 * Λ + 475 * (H * h) := by
      by_cases h4b : 4 ∣ b
      · have hΛ0 : 0 ≤ Λ := hΛ_ev (by omega)
        have hh0 : 0 ≤ h := hh_unit hG0 h4b
        have hHh0 : 0 ≤ H * h := by nlinarith only [hh0, hH16]
        have habs : 0 ≤ |K - r + w| := abs_nonneg _
        linarith only [hΛ0, hHh0, habs]
      · obtain ⟨qz, hqz⟩ := hzdiv
        have hdiff_ne : b - 4 * qz ≠ 0 := by
          intro h0; apply h4b; exact ⟨qz, by omega⟩
        have hgap : H ≤ 4 * |K - r + w| := by
          have heq4 : 4 * (K - r + w) = H * (b - 4 * qz) := by
            linarith only [hb_eq, hqz]
          have h1 : 1 ≤ |b - 4 * qz| := by
            rcases le_or_gt 0 (b - 4 * qz) with h' | h'
            · rw [abs_of_nonneg h']; omega
            · rw [abs_of_neg h']; omega
          have h2 : |4 * (K - r + w)| = 4 * |K - r + w| := by rw [abs_mul]; norm_num
          have h3 : |H * (b - 4 * qz)| = H * |b - 4 * qz| := by
            rw [abs_mul, abs_of_nonneg (by linarith only [hH16] : 0 ≤ H)]
          have habs_eq := congrArg abs heq4
          rw [h2, h3] at habs_eq
          nlinarith only [habs_eq, h1, hH16]
        linarith only [hΛ_lo, hHh_lo, hgap]
    have hKrw_mod4 : 4 ∣ (K - r + w) := by
      obtain ⟨qH, hqH⟩ := hH16d
      obtain ⟨qz, hqz⟩ := hzdiv
      have : 4 * (K - r + w) = 16 * (qH * (b - 4 * qz)) := by
        have h1 : H * b = 4 * (H * qz + K - r + w) := by linarith only [hb_eq, hqz]
        have h2 : 16 * qH * b = 4 * (16 * qH * qz + K - r + w) := by
          rw [show H = 16 * qH from hqH] at h1; exact h1
        linarith only [h2]
      exact ⟨qH * (b - 4 * qz), by omega⟩
    rcases hv01 with hv0 | hv1'
    · rcases hδ01 with hδ0 | hδ1
      · have hK0 : 0 ≤ K := by linarith only [hK_lo, hδ0]
        by_cases hw0 : w < 0
        · have hKw := hw_neg hw0
          rcases le_or_gt 0 (K - r + w) with h' | h'
          · rw [abs_of_nonneg h'] at hcost
            linarith only [hG0, hc_eq0, hv0, hδ0, hr0, hK0, hw0, hKw, he_le1, hcost]
          · rw [abs_of_neg h'] at hcost
            linarith only [hG0, hc_eq0, hv0, hδ0, hr0, hK0, hw0, hKw, he_le1, hcost]
        · by_cases hwz : w = 0
          · rcases he01 with he0 | he1'
            · rcases le_or_gt 0 (K - r + w) with h' | h'
              · rw [abs_of_nonneg h'] at hcost
                linarith only [hG0, hc_eq0, hv0, hδ0, hr0, hK0, hwz, he0, hcost]
              · rw [abs_of_neg h'] at hcost
                linarith only [hG0, hc_eq0, hv0, hδ0, hr0, hK0, hwz, he0, hcost]
            · have hr1 := he1 hδ0 he1'
              have hK1 : 1 ≤ K := by
                by_contra hK0'
                have hKz : K = 0 := by omega
                have hrodd : r % 2 = 1 := by dsimp only [r]; omega
                obtain ⟨q4, hq4⟩ := hKrw_mod4
                omega
              rcases le_or_gt 0 (K - r + w) with h' | h'
              · rw [abs_of_nonneg h'] at hcost
                linarith only [hG0, hc_eq0, hv0, hδ0, hr1, hK1, hwz, he1', hcost]
              · rw [abs_of_neg h'] at hcost
                linarith only [hG0, hc_eq0, hv0, hδ0, hr1, hK1, hwz, he1', hcost]
          · have hw1 : 1 ≤ w := by omega
            have hr1 : 1 ≤ r := by linarith only [hw_le, hδ0, hw1]
            rcases le_or_gt 0 (K - r + w) with h' | h'
            · rw [abs_of_nonneg h'] at hcost
              linarith only [hG0, hc_eq0, hv0, hδ0, hr1, hK0, hw1, hw_le, he_le1, hcost]
            · rw [abs_of_neg h'] at hcost
              linarith only [hG0, hc_eq0, hv0, hδ0, hr1, hK0, hw1, hw_le, he_le1, hshift, hcost]
      · have he0 := hδ1_e0 hδ1
        rcases le_or_gt 0 (K - r + w) with h' | h'
        · rw [abs_of_nonneg h'] at hcost
          linarith only [hG0, hc_eq0, hv0, hδ1, he0, hr0, hK_lo, hw_le, hcost]
        · rw [abs_of_neg h'] at hcost
          by_cases hw0 : w < 0
          · have hKw := hw_neg hw0
            linarith only [hG0, hc_eq0, hv0, hδ1, he0, hr0, hK_lo, hw_le, hKw, hcost]
          · linarith only [hG0, hc_eq0, hv0, hδ1, he0, hr0, hK_lo, hw_le, hw0, hshift, hcost]
    · obtain ⟨hδ0, _, h2Kw, _, _⟩ := hv1 hv1'
      obtain ⟨hr2, hwle0, hwneg1⟩ := hv1_A hv1'
      rcases le_or_gt 0 (K - r + w) with h' | h'
      · rw [abs_of_nonneg h'] at hcost
        linarith only [hG0, hc_eq0, hv1', hδ0, h2Kw, hr2, hwle0, he_le1, hcost]
      · rw [abs_of_neg h'] at hcost
        by_cases hw0 : w < 0
        · have hKw1 := hwneg1 hw0
          linarith only [hG0, hc_eq0, hv1', hδ0, h2Kw, hr2, hwle0, hKw1, he_le1, hcost]
        · linarith only [hG0, hc_eq0, hv1', hδ0, h2Kw, hr2, hwle0, hw0, he_le1, hcost]
  · -- G > 0
    have hGpos : 0 < G := by rcases hG_pos_cases with h' | h' <;> linarith only [h', hH16]
    have hz0 : n.secondDenominator = 0 := by rcases pr.coprime_second with h' | h' <;> omega
    have hcrude : -1250 * H ≤ 300 * Λ + 475 * (H * h) := by linarith only [hΛ_lo, hHh_lo]
    by_cases hwr : w ≤ r
    · -- CASE B: G > 0, w ≤ r
      by_cases hr54 : 5 * G ≤ 4 * r
      · rcases hv01 with hv0 | hv1'
        · rcases hG_pos_cases with hGH | hG2H
          · linarith only [hGH, hH16, hc0, hshift, hwr, hr54, hcrude, hv0, hδ_ge0, he_le1]
          · have ⟨hc23, _⟩ := hG_2H hG2H
            linarith only [hG2H, hH16, hc23, hshift, hwr, hr54, hcrude, hv0, hδ_ge0, he_le1]
        · have ⟨hδ0, _, h2Kw, _, _⟩ := hv1 hv1'
          rcases hG_pos_cases with hGH | hG2H
          · linarith only [hGH, hH16, hc0, h2Kw, hwr, hr54, hcrude, hv1', hδ0, he_le1]
          · have ⟨hc23, _⟩ := hG_2H hG2H
            linarith only [hG2H, hH16, hc23, h2Kw, hwr, hr54, hcrude, hv1', hδ0, he_le1]
      · have hC : n.crossPolynomial < G := by
          by_contra hge; push Not at hge
          have hr2G := (wall1_caseB_ge pr hGpos hge).2.1
          rcases hG_pos_cases with h' | h' <;> linarith only [hr2G, hr54, hδ_le1, h', hH16]
        obtain ⟨huC, hθr, hr0, hLS, hv_r2⟩ := wall1_caseB_lt pr hGpos hC
        by_cases hLF : n.leading + 2 * G - w - r ≤ 0
        · have h2w : 2 * w > r + 2 * δ := by
            rcases hG_pos_cases with h' | h' <;> linarith only [hLF, ha0, hr54, hδ_le1, h', hH16]
          have hshift2 : 2 * w - 6 * δ ≤ 4 * K := by
            have := hshift_gt h2w; linarith only [this, hθr]
          rcases hv01 with hv0 | hv1'
          · rcases hG_pos_cases with hGH | hG2H
            · linarith only [hGH, hH16, hc0, hshift2, hLF, ha0, hwr, hcrude, hv0, hδ_ge0, he_le1]
            · have ⟨hc23, _⟩ := hG_2H hG2H
              linarith only [hG2H, hH16, hc23, hshift2, hLF, ha0, hwr, hcrude, hv0, hδ_ge0, he_le1]
          · have ⟨hδ0, _, h2Kw, _, _⟩ := hv1 hv1'
            rcases hG_pos_cases with hGH | hG2H
            · linarith only [hGH, hH16, hc0, h2Kw, hLF, ha0, hwr, hcrude, hv1', hδ0, he_le1]
            · have ⟨hc23, _⟩ := hG_2H hG2H
              linarith only [hG2H, hH16, hc23, h2Kw, hLF, ha0, hwr, hcrude, hv1', hδ0, he_le1]
        · push Not at hLF
          obtain ⟨hb0, ν, hνpos, hHν, hΛν, hhν, hhν4⟩ := hnear hGpos hLF hLS
          have hK_rw : K = r - w := by rw [hb0, hz0] at hb_eq; linarith only [hb_eq]
          have h3w : 3 * w ≤ 2 * r + 3 * δ := by
            by_cases h2w : 2 * w > r + 2 * δ
            · have := hshift_gt h2w; linarith only [this, hθr, hK_rw]
            · linarith only [h2w, hK_lo, hK_rw, hδ_ge0]
          have h3w_v : v = 1 → 3 * w ≤ 2 * r - 4 := by
            intro hv; have ⟨_, _, h2Kw, _, _⟩ := hv1 hv; linarith only [h2Kw, hK_rw]
          have hbase : 4704 * r - 7944 * δ + 10592 * v ≤ 5000 * K + 5000 * r - 2944 * w := by
            rcases hv01 with hv0 | hv1'
            · linarith only [hK_rw, h3w, hv0]
            · have hδ0 := (hv1 hv1').1; have h3 := h3w_v hv1'; linarith only [hK_rw, h3, hv1', hδ0]
          have hLF_lo : 6 * G - 5 * r - 3 * δ ≤ 3 * (n.leading + 2 * G - w - r) := by
            linarith only [ha0, h3w]
          have hLS_lo : 2 * G - r - δ ≤ 2 * (G + n.firstDenominator - n.crossPolynomial) := by
            have ho := pr.source_lower; have hyd := pr.first_denominator_nonneg
            linarith only [ho, hyd, hr_eq]
          by_cases hr34 : 3 * G < 4 * r
          · have hΛ0 : 0 ≤ Λ := hΛ_ev (by rw [hb0]; decide)
            have hh_m1 : -1 ≤ h := hh_4 (by rw [hb0]; exact dvd_zero 4)
            have hHh_m1 : -H ≤ H * h := by nlinarith only [hh_m1, hH16]
            rcases hG_pos_cases with hGH | hG2H
            · rcases hv01 with hv0 | hv1'
              · linarith only [hGH, hH16, hc0, hbase, hr34, hΛ0, hHh_m1, hδ_ge0, he_le1, hv0]
              · have hδ0 := (hv1 hv1').1
                linarith only [hGH, hH16, hc0, hbase, hr34, hΛ0, hHh_m1, hδ0, he_le1, hv1']
            · have ⟨hc23, _⟩ := hG_2H hG2H
              rcases hv01 with hv0 | hv1'
              · linarith only [hG2H, hH16, hc23, hbase, hr34, hΛ0, hHh_m1, hδ_ge0, he_le1, hv0]
              · have hδ0 := (hv1 hv1').1
                linarith only [hG2H, hH16, hc23, hbase, hr34, hΛ0, hHh_m1, hδ0, he_le1, hv1']
          · rcases hG_pos_cases with hGH | hG2H
            · by_cases hr_half : H ≤ 2 * (r + δ)
              · have hmin : 2 * H < 4 * min (n.leading + 2 * G - w - r)
                    (G + n.firstDenominator - n.crossPolynomial) :=
                  lt_four_mul_min
                    (by linarith only [hLF_lo, hr34, hGH, hH16, hδ_le1])
                    (by linarith only [hLS_lo, hr34, hGH, hH16, hδ_le1])
                have hν2 : 2 ≤ ν := by nlinarith only [hmin, hHν, hH16]
                have hΛ2 : 2 * H ≤ Λ := by
                  have h2ev : 2 ≤ ν - ν % 2 := by omega
                  nlinarith only [h2ev, hΛν, hH16]
                have hh0 : 0 ≤ h := by linarith only [hhν, hν2]
                have hHh0 : 0 ≤ H * h := by nlinarith only [hh0, hH16]
                rcases hv01 with hv0 | hv1'
                · linarith only [hGH, hH16, hc0, hbase, hr_half, hΛ2, hHh0, hδ_ge0, hδ_le1, he_le1, hv0]
                · have hδ0 := (hv1 hv1').1
                  linarith only [hGH, hH16, hc0, hbase, hr_half, hΛ2, hHh0, hδ0, he_le1, hv1']
              · have hmin : 3 * H < 4 * min (n.leading + 2 * G - w - r)
                    (G + n.firstDenominator - n.crossPolynomial) :=
                  lt_four_mul_min
                    (by linarith only [hLF_lo, hr_half, hGH, hH16, hδ_ge0, hδ_le1])
                    (by linarith only [hLS_lo, hr_half, hGH, hH16, hδ_ge0, hδ_le1])
                have hν4 : 4 ≤ ν := by nlinarith only [hmin, hHν, hH16]
                have hΛ4 : 4 * H ≤ Λ := by
                  have h4ev : 4 ≤ ν - ν % 2 := by omega
                  nlinarith only [h4ev, hΛν, hH16]
                have hh3 : 3 ≤ h := hhν4 hν4
                have hHh3 : 3 * H ≤ H * h := by nlinarith only [hh3, hH16]
                rcases hv01 with hv0 | hv1'
                · rcases hδ01 with hδ0 | hδ1
                  · rcases he01 with he0 | he1'
                    · linarith only [hGH, hH16, hc0, hbase, hr0, hΛ4, hHh3, hv0, hδ0, he0]
                    · have hr1 := he1 hδ0 he1'
                      linarith only [hGH, hH16, hc0, hbase, hr1, hΛ4, hHh3, hv0, hδ0, he1']
                  · linarith only [hGH, hH16, hc0, hbase, hr0, hΛ4, hHh3, hv0, hδ1, he_le1]
                · have hδ0 := (hv1 hv1').1; have hr2 := hv_r2 hv1'
                  linarith only [hGH, hH16, hc0, hbase, hr2, hΛ4, hHh3, hv1', hδ0, he_le1]
            · have ⟨hc23, _⟩ := hG_2H hG2H
              by_cases hr_half : G ≤ 2 * r
              · have hΛ0 : 0 ≤ Λ := hΛ_ev (by rw [hb0]; decide)
                have hh_m1 : -1 ≤ h := hh_4 (by rw [hb0]; exact dvd_zero 4)
                have hHh_m1 : -H ≤ H * h := by nlinarith only [hh_m1, hH16]
                rcases hv01 with hv0 | hv1'
                · linarith only [hG2H, hH16, hc23, hbase, hr_half, hΛ0, hHh_m1, hδ_ge0, he_le1, hv0]
                · have hδ0 := (hv1 hv1').1
                  linarith only [hG2H, hH16, hc23, hbase, hr_half, hΛ0, hHh_m1, hδ0, he_le1, hv1']
              · have hHν_lo : 4 * G - 2 * r - 2 * δ ≤ H * ν := by
                  have h1 : 4 * G - 2 * r - 2 * δ ≤
                      4 * min (n.leading + 2 * G - w - r)
                        (G + n.firstDenominator - n.crossPolynomial) :=
                    le_four_mul_min
                      (by linarith only [hLF_lo, hr_half, hr0, hG2H, hH16, hδ_ge0, hδ_le1])
                      (by linarith only [hLS_lo, hr_half, hr0, hG2H, hH16, hδ_ge0, hδ_le1])
                  linarith only [h1, hHν]
                have hΛ_lo2 : H * ν - H ≤ Λ := by
                  have hmod : ν - 1 ≤ ν - ν % 2 := by omega
                  nlinarith only [hmod, hΛν, hH16]
                have hh_lo2 : H * ν - 2 * H ≤ H * h := by nlinarith only [hhν, hH16]
                rcases hv01 with hv0 | hv1'
                · linarith only [hG2H, hH16, hc23, hbase, hr0, hHν_lo, hΛ_lo2, hh_lo2, hδ_ge0, he_le1, hv0]
                · have hδ0 := (hv1 hv1').1
                  linarith only [hG2H, hH16, hc23, hbase, hr0, hHν_lo, hΛ_lo2, hh_lo2, hδ0, he_le1, hv1']
    · -- CASE C: G > 0, r < w
      push Not at hwr
      have hG16 : 16 ≤ G := by rcases hG_pos_cases with h' | h' <;> linarith only [h', hH16]
      obtain ⟨hC, huC, hθr, hr0, hmain_or_corner⟩ := wall1_caseC_dichotomy pr (by omega) hwr
      rcases hmain_or_corner with ⟨hw_eq, hm_eq, hw_2r, h2K, h5w, h2K_odd⟩ |
          ⟨hδ1, hv0, hw_r1, hK_m1, hr_le1, hLF, hLS⟩
      · rcases hG_pos_cases with hGH | hG2H
        · have h4K_b : 4 * K = H * b + 8 * r - 8 * H - 4 * n.leading := by
            linarith only [hb_eq, hz0, hw_eq, hGH]
          have h10r : 12 * H - H * b + 6 * n.leading - 6 * δ ≤ 10 * r := by
            linarith only [h4K_b, h2K, hw_eq, hGH]
          have hb_split : b ≤ 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ 7 ≤ b := by omega
          rcases hb_split with hb3 | hb4 | hb5 | hb6 | hb7
          · have hHb3 : H * b ≤ 3 * H := by nlinarith only [hb3, hH16]
            have h10r9 : 9 * H + 6 * n.leading - 6 * δ ≤ 10 * r := by linarith only [h10r, hHb3]
            rcases hv01 with hv0 | hv1'
            · linarith only [hGH, hH16, hc0, hw_eq, h2K, h10r9, ha0, hcrude, hv0, hδ_ge0, he_le1]
            · have ⟨hδ0, ha1, h2Kw, _, _⟩ := hv1 hv1'
              linarith only [hGH, hH16, hc0, hw_eq, h2Kw, h10r9, ha1, hcrude, hv1', hδ0, he_le1]
          · have hΛ0 : 0 ≤ Λ := hΛ_ev (by rw [hb4]; decide)
            have hh_m1 : -1 ≤ h := hh_4 (by rw [hb4])
            have hHh_m1 : -H ≤ H * h := by nlinarith only [hh_m1, hH16]
            have h10r8 : 8 * H + 6 * n.leading - 6 * δ ≤ 10 * r := by
              rw [hb4] at h10r; linarith only [h10r]
            rcases hv01 with hv0 | hv1'
            · linarith only [hGH, hH16, hc0, hw_eq, h2K, h10r8, ha0, hΛ0, hHh_m1, hv0, hδ_ge0, he_le1]
            · have ⟨hδ0, ha1, h2Kw, _, _⟩ := hv1 hv1'
              linarith only [hGH, hH16, hc0, hw_eq, h2Kw, h10r8, ha1, hΛ0, hHh_m1, hv1', hδ0, he_le1]
          · -- b = 5 (crown-jewel char-2 cancellation: h ≥ 0!)
            have hh0 : 0 ≤ h := hh_mod1 hGH (by omega) (by omega)
            have hHh0 : 0 ≤ H * h := by nlinarith only [hh0, hH16]
            have h10r7 : 7 * H + 6 * n.leading - 6 * δ ≤ 10 * r := by
              rw [hb5] at h10r; linarith only [h10r]
            rw [hb5] at h4K_b
            rcases hv01 with hv0 | hv1'
            · rcases hδ01 with hδ0 | hδ1
              · by_cases ha_pos : 1 ≤ n.leading
                · linarith only [hGH, hH16, hc0, hw_eq, h4K_b, h10r7, ha_pos, hΛ_lo, hHh0, hv0, hδ0, he_le1]
                · have ha_z : n.leading = 0 := by omega
                  rcases he01 with he0 | he1'
                  · linarith only [hGH, hH16, hc0, hw_eq, h4K_b, h10r7, ha_z, hΛ_lo, hHh0, hv0, hδ0, he0]
                  · have hw_odd : w % 2 = 1 := by
                      have hrodd : r % 2 = 1 := by dsimp only [r]; omega
                      have hHev : H % 2 = 0 := by obtain ⟨q, hq⟩ := hH16d; omega
                      have : w = 2 * H - r := by linarith only [hw_eq, hGH, ha_z]
                      omega
                    have h2Ko := h2K_odd hδ0 hw_odd
                    linarith only [hGH, hH16, hc0, hw_eq, h4K_b, h2Ko, ha_z, hΛ_lo, hHh0, hv0, hδ0, he1']
              · linarith only [hGH, hH16, hc0, hw_eq, h4K_b, h10r7, ha0, hΛ_lo, hHh0, hv0, hδ1, he_le1]
            · have ⟨hδ0, ha1, h2Kw, _, _⟩ := hv1 hv1'
              linarith only [hGH, hH16, hc0, hw_eq, h4K_b, h2Kw, ha1, hΛ_lo, hHh0, hv1', hδ0, he_le1]
          · -- b = 6
            have hΛ0 : 0 ≤ Λ := hΛ_ev (by rw [hb6]; decide)
            rw [hb6] at h4K_b
            let t := 3 * r - 2 * H
            have ht_lo : n.leading - δ + 4 * v ≤ t := by
              dsimp only [t]; linarith only [hw_2r, hw_eq, hGH]
            have h5a : 5 * n.leading ≤ 3 * t - 2 * e + 5 * δ + 2 := by
              dsimp only [t]; linarith only [h5w, hw_eq, hGH]
            have ht_ne0 : t % 3 ≠ 0 := sub_mul_three_mod_three_ne_zero r H hH3
            rcases hv01 with hv0 | hv1'
            · rcases hδ01 with hδ0 | hδ1
              · by_cases ht3 : 3 ≤ t
                · linarith only [hGH, hH16, hc0, hw_eq, h4K_b, ht3, h5a, hΛ0, hHh_lo, hv0, hδ0, he_ge0, he_le1]
                · have ht12 : t = 1 ∨ t = 2 := by omega
                  rcases ht12 with ht1 | ht2
                  · rcases he01 with he0 | he1'
                    · have hrev : r % 2 = 0 := by dsimp only [r]; omega
                      have hHev : H % 2 = 0 := by obtain ⟨q, hq⟩ := hH16d; omega
                      have : (3 * r - 2 * H) % 2 = 0 := by omega
                      have : t % 2 = 0 := this
                      omega
                    · have ha_z : n.leading = 0 := by omega
                      linarith only [hGH, hH16, hc0, hw_eq, h4K_b, ht1, ha_z, hΛ0, hHh_lo, hv0, hδ0, he1']
                  · have ha_le1 : n.leading ≤ 1 := by omega
                    linarith only [hGH, hH16, hc0, hw_eq, h4K_b, ht2, ha_le1, hΛ0, hHh_lo, hv0, hδ0, he_le1]
              · linarith only [hGH, hH16, hc0, hw_eq, h4K_b, ht_lo, h5a, ha0, hΛ0, hHh_lo, hv0, hδ1, he_le1]
            · have ⟨hδ0, ha1, _, _, _⟩ := hv1 hv1'
              linarith only [hGH, hH16, hc0, hw_eq, h4K_b, ht_lo, ha1, hΛ0, hHh_lo, hv1', hδ0, he_le1]
          · -- b ≥ 7
            have h4K7 : 7 * H + 4 * r - 4 * w ≤ 4 * K := by
              have hHb7 : 7 * H ≤ H * b := by nlinarith only [hb7, hH16]
              linarith only [hHb7, hb_eq, hz0]
            rcases hv01 with hv0 | hv1'
            · linarith only [hGH, hH16, hc0, hw_eq, ha0, h4K7, hw_2r, h5w, hcrude, hv0, hδ_ge0, he_le1]
            · have hδ0 := (hv1 hv1').1
              linarith only [hGH, hH16, hc0, hw_eq, ha0, h4K7, hw_2r, h5w, hcrude, hv1', hδ0, he_le1]
        · -- G ≥ 2H in Case C
          have ⟨hc23, _⟩ := hG_2H hG2H
          rcases hv01 with hv0 | hv1'
          · linarith only [hG2H, hH16, hc23, hw_eq, ha0, h2K, hw_2r, h5w, hcrude, hv0, hδ_ge0, he_le1]
          · have ⟨hδ0, _, h2Kw, _, _⟩ := hv1 hv1'
            linarith only [hG2H, hH16, hc23, hw_eq, ha0, h2Kw, hw_2r, h5w, hcrude, hv1', hδ0, he_le1]
      · -- Corner Case C: δ = 1, v = 0, w = r + 1, K = -1, r ≤ 1, L_F > 0, L_S > 0
        obtain ⟨hb0, ν, hνpos, hHν, hΛν, hhν, hhν4⟩ := hnear hGpos hLF hLS
        have hho := pr.source_lower; have hhyd := pr.first_denominator_nonneg
        rcases hG_pos_cases with hGH | hG2H
        · have hmin : 3 * H < 4 * min (n.leading + 2 * G - w - r)
              (G + n.firstDenominator - n.crossPolynomial) :=
            lt_four_mul_min
              (by linarith only [hGH, hH16, ha0, hw_r1, hr_le1])
              (by linarith only [hGH, hH16, hr_le1, hho, hhyd, hr_eq, hδ1])
          have hν4 : 4 ≤ ν := by nlinarith only [hmin, hHν, hH16]
          have hΛ4 : 4 * H ≤ Λ := by
            have h4ev : 4 ≤ ν - ν % 2 := by omega
            nlinarith only [h4ev, hΛν, hH16]
          have hh3 : 3 ≤ h := hhν4 hν4
          have hHh3 : 3 * H ≤ H * h := by nlinarith only [hh3, hH16]
          linarith only [hGH, hH16, hc0, hδ1, hv0, hw_r1, hK_m1, hr0, hΛ4, hHh3, he_le1]
        · have ⟨hc23, _⟩ := hG_2H hG2H
          have hHν_lo : 4 * G - 4 ≤ H * ν := by
            have h1 : 4 * G - 4 ≤ 4 * min (n.leading + 2 * G - w - r)
                (G + n.firstDenominator - n.crossPolynomial) :=
              le_four_mul_min
                (by linarith only [hG2H, hH16, ha0, hw_r1, hr_le1])
                (by linarith only [hG2H, hH16, hr_le1, hho, hhyd, hr_eq, hδ1])
            linarith only [h1, hHν]
          have hΛ_lo2 : H * ν - H ≤ Λ := by
            have hmod : ν - 1 ≤ ν - ν % 2 := by omega
            nlinarith only [hmod, hΛν, hH16]
          have hh_lo2 : H * ν - 2 * H ≤ H * h := by nlinarith only [hhν, hH16]
          linarith only [hG2H, hH16, hc23, hδ1, hv0, hw_r1, hK_m1, hr0, hHν_lo, hΛ_lo2, hh_lo2, he_le1]

/-- Local inequality II (×2 exact integers):
`48*K + 152*r - 48*w - 63*G - 72*e + 30*c + 12*Λ ≥ 240*v - 250*δ`. -/
theorem local_wall1_II_6430 {kind : TerminalSiteKind} {n : TerminalPointNumbers}
    (pr : TerminalPointRows kind n)
    (j : ℕ) (hj : 4 ≤ j)
    (b Λ c : ℤ) :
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
    (G = H → 0 < b → b % 4 ≠ 2 ∧ b % 4 ≠ 3) →
    (0 < G → 0 < n.leading + 2 * G - w - r → 0 < G + n.firstDenominator - n.crossPolynomial →
      b = 0 ∧ ∃ ν : ℤ, 0 < ν ∧
        4 * min (n.leading + 2 * G - w - r) (G + n.firstDenominator - n.crossPolynomial) ≤ H * ν ∧
        H * (ν - ν % 2) ≤ Λ ∧ (G = H → 2 * H ≤ Λ) ∧ (G = H → 4 ≤ ν → 6 * H ≤ Λ)) →
    240 * v - 250 * δ ≤
      48 * K + 152 * r - 48 * w - 63 * G - 72 * e + 30 * c + 12 * Λ := by
  intro H r w δ v G K e hGdiv hzdiv hc hb_eq hΛ_lo hΛ_ev hno23 hnear
  obtain ⟨hH16, hH16d, _, hH_cases⟩ := H_properties j hj
  obtain ⟨hc0, hG_cases, hG_2H⟩ := charge_properties H G c hH16 pr.second_numerator_nonneg hGdiv hc
  obtain ⟨hr_eq, hθ0, hK_lo, hshift, hshift_gt, he1, hδ01, hv01, hv1, _⟩ := wall1_basic pr
  have he01 : e = 0 ∨ e = 1 := pr.second_source_simple
  have he_ge0 : 0 ≤ e := by rcases he01 with h' | h' <;> linarith only [h']
  have he_le1 : e ≤ 1 := by rcases he01 with h' | h' <;> linarith only [h']
  have ha0 : 0 ≤ n.leading := pr.leading_nonneg
  have hδ_ge0 : 0 ≤ δ := by rcases hδ01 with h' | h' <;> linarith only [h']
  have hδ_le1 : δ ≤ 1 := by rcases hδ01 with h' | h' <;> linarith only [h']
  rcases hG_cases with hG0 | hG_pos_cases
  · -- CASE A: G = 0
    obtain ⟨ho0, hr0, hδ1_e0, hw_le, hw_neg, hv1_A⟩ := wall1_caseA_bounds pr hG0
    have hc_eq0 : c = 0 := by rw [hc, hG0]; simp
    have hcost : -48 * |K - r + w| ≤ 12 * Λ := by
      by_cases h4b : 4 ∣ b
      · have hΛ0 : 0 ≤ Λ := hΛ_ev (by omega)
        have habs : 0 ≤ |K - r + w| := abs_nonneg _
        linarith only [hΛ0, habs]
      · obtain ⟨qz, hqz⟩ := hzdiv
        have hdiff_ne : b - 4 * qz ≠ 0 := by intro h0; apply h4b; exact ⟨qz, by omega⟩
        have hgap : H ≤ 4 * |K - r + w| := by
          have heq4 : 4 * (K - r + w) = H * (b - 4 * qz) := by linarith only [hb_eq, hqz]
          have h1 : 1 ≤ |b - 4 * qz| := by
            rcases le_or_gt 0 (b - 4 * qz) with h' | h'
            · rw [abs_of_nonneg h']; omega
            · rw [abs_of_neg h']; omega
          have h2 : |4 * (K - r + w)| = 4 * |K - r + w| := by rw [abs_mul]; norm_num
          have h3 : |H * (b - 4 * qz)| = H * |b - 4 * qz| := by
            rw [abs_mul, abs_of_nonneg (by linarith only [hH16] : 0 ≤ H)]
          have habs_eq := congrArg abs heq4
          rw [h2, h3] at habs_eq
          nlinarith only [habs_eq, h1, hH16]
        linarith only [hΛ_lo, hgap]
    rcases hv01 with hv0 | hv1'
    · rcases hδ01 with hδ0 | hδ1
      · rcases le_or_gt 0 (K - r + w) with h' | h'
        · rw [abs_of_nonneg h'] at hcost
          rcases he01 with he0 | he1'
          · linarith only [hG0, hc_eq0, hv0, hδ0, hr0, hK_lo, hw_le, he0, hcost]
          · have hr1 := he1 hδ0 he1'
            linarith only [hG0, hc_eq0, hv0, hδ0, hr1, hK_lo, hw_le, he1', hcost]
        · rw [abs_of_neg h'] at hcost
          rcases he01 with he0 | he1'
          · linarith only [hG0, hc_eq0, hv0, hδ0, hr0, hK_lo, hw_le, he0, hcost]
          · have hr1 := he1 hδ0 he1'
            linarith only [hG0, hc_eq0, hv0, hδ0, hr1, hK_lo, hw_le, he1', hcost]
      · have he0 := hδ1_e0 hδ1
        rcases le_or_gt 0 (K - r + w) with h' | h'
        · rw [abs_of_nonneg h'] at hcost
          linarith only [hG0, hc_eq0, hv0, hδ1, he0, hr0, hK_lo, hw_le, hcost]
        · rw [abs_of_neg h'] at hcost
          linarith only [hG0, hc_eq0, hv0, hδ1, he0, hr0, hK_lo, hw_le, hcost]
    · obtain ⟨hδ0, _, h2Kw, _, _⟩ := hv1 hv1'
      obtain ⟨hr2, hwle0, hwneg1⟩ := hv1_A hv1'
      rcases le_or_gt 0 (K - r + w) with h' | h'
      · rw [abs_of_nonneg h'] at hcost
        linarith only [hG0, hc_eq0, hv1', hδ0, h2Kw, hr2, hwle0, he_le1, hcost]
      · rw [abs_of_neg h'] at hcost
        by_cases hw0 : w < 0
        · have hKw1 := hwneg1 hw0
          linarith only [hG0, hc_eq0, hv1', hδ0, h2Kw, hr2, hwle0, hKw1, he_le1, hcost]
        · linarith only [hG0, hc_eq0, hv1', hδ0, h2Kw, hr2, hwle0, hw0, he_le1, hcost]
  · -- G > 0
    have hGpos : 0 < G := by rcases hG_pos_cases with h' | h' <;> linarith only [h', hH16]
    have hz0 : n.secondDenominator = 0 := by rcases pr.coprime_second with h' | h' <;> omega
    by_cases hwr : w ≤ r
    · -- CASE B: G > 0, w ≤ r
      by_cases hr54 : 5 * G ≤ 4 * r
      · rcases hv01 with hv0 | hv1'
        · rcases hG_pos_cases with hGH | hG2H
          · linarith only [hGH, hH16, hc0, hshift, hwr, hr54, hΛ_lo, hv0, hδ_ge0, he_le1]
          · have ⟨hc23, _⟩ := hG_2H hG2H
            linarith only [hG2H, hH16, hc23, hshift, hwr, hr54, hΛ_lo, hv0, hδ_ge0, he_le1]
        · have hδ0 := (hv1 hv1').1
          rcases hG_pos_cases with hGH | hG2H
          · linarith only [hGH, hH16, hc0, hshift, hwr, hr54, hΛ_lo, hv1', hδ0, he_le1]
          · have ⟨hc23, _⟩ := hG_2H hG2H
            linarith only [hG2H, hH16, hc23, hshift, hwr, hr54, hΛ_lo, hv1', hδ0, he_le1]
      · have hC : n.crossPolynomial < G := by
          by_contra hge; push Not at hge
          have hr2G := (wall1_caseB_ge pr hGpos hge).2.1
          rcases hG_pos_cases with h' | h' <;> linarith only [hr2G, hr54, hδ_le1, h', hH16]
        obtain ⟨huC, hθr, hr0, hLS, hv_r2⟩ := wall1_caseB_lt pr hGpos hC
        by_cases hLF : n.leading + 2 * G - w - r ≤ 0
        · have h2w : 2 * w > r + 2 * δ := by
            rcases hG_pos_cases with h' | h' <;> linarith only [hLF, ha0, hr54, hδ_le1, h', hH16]
          have hshift2 : 2 * w - 6 * δ ≤ 4 * K := by
            have := hshift_gt h2w; linarith only [this, hθr]
          rcases hv01 with hv0 | hv1'
          · rcases hG_pos_cases with hGH | hG2H
            · linarith only [hGH, hH16, hc0, hshift2, hLF, ha0, hwr, hΛ_lo, hv0, hδ_ge0, he_le1]
            · have ⟨hc23, _⟩ := hG_2H hG2H
              linarith only [hG2H, hH16, hc23, hshift2, hLF, ha0, hwr, hΛ_lo, hv0, hδ_ge0, he_le1]
          · have hδ0 := (hv1 hv1').1
            rcases hG_pos_cases with hGH | hG2H
            · linarith only [hGH, hH16, hc0, hshift2, hLF, ha0, hwr, hΛ_lo, hv1', hδ0, he_le1]
            · have ⟨hc23, _⟩ := hG_2H hG2H
              linarith only [hG2H, hH16, hc23, hshift2, hLF, ha0, hwr, hΛ_lo, hv1', hδ0, he_le1]
        · push Not at hLF
          obtain ⟨hb0, ν, hνpos, hHν, hΛν, hΛ2H, hΛ6H⟩ := hnear hGpos hLF hLS
          have hK_rw : K = r - w := by rw [hb0, hz0] at hb_eq; linarith only [hb_eq]
          have h3w : 3 * w ≤ 2 * r + 3 * δ := by
            by_cases h2w : 2 * w > r + 2 * δ
            · have := hshift_gt h2w; linarith only [this, hθr, hK_rw]
            · linarith only [h2w, hK_lo, hK_rw, hδ_ge0]
          have h3w_v : v = 1 → 3 * w ≤ 2 * r - 4 := by
            intro hv; have ⟨_, _, h2Kw, _, _⟩ := hv1 hv; linarith only [h2Kw, hK_rw]
          have hbase : 136 * r - 96 * δ + 128 * v ≤ 48 * K + 152 * r - 48 * w := by
            rcases hv01 with hv0 | hv1'
            · linarith only [hK_rw, h3w, hv0]
            · have hδ0 := (hv1 hv1').1; have h3 := h3w_v hv1'; linarith only [hK_rw, h3, hv1', hδ0]
          have hLF_lo : 6 * G - 5 * r - 3 * δ ≤ 3 * (n.leading + 2 * G - w - r) := by
            linarith only [ha0, h3w]
          have hLS_lo : 2 * G - r - δ ≤ 2 * (G + n.firstDenominator - n.crossPolynomial) := by
            have ho := pr.source_lower; have hyd := pr.first_denominator_nonneg
            linarith only [ho, hyd, hr_eq]
          by_cases hr34 : 3 * G < 4 * r
          · have hΛ0 : 0 ≤ Λ := hΛ_ev (by rw [hb0]; decide)
            rcases hv01 with hv0 | hv1'
            · rcases hG_pos_cases with hGH | hG2H
              · linarith only [hGH, hH16, hc0, hbase, hr34, hΛ0, hv0, hδ_ge0, he_le1]
              · have ⟨hc23, _⟩ := hG_2H hG2H
                linarith only [hG2H, hH16, hc23, hbase, hr34, hΛ0, hv0, hδ_ge0, he_le1]
            · have hδ0 := (hv1 hv1').1
              rcases hG_pos_cases with hGH | hG2H
              · linarith only [hGH, hH16, hc0, hbase, hr34, hΛ0, hv1', hδ0, he_le1]
              · have ⟨hc23, _⟩ := hG_2H hG2H
                linarith only [hG2H, hH16, hc23, hbase, hr34, hΛ0, hv1', hδ0, he_le1]
          · rcases hG_pos_cases with hGH | hG2H
            · by_cases hr_half : H ≤ 2 * (r + δ)
              · have hΛ2 := hΛ2H hGH
                rcases hv01 with hv0 | hv1'
                · linarith only [hGH, hH16, hc0, hbase, hr_half, hΛ2, hv0, hδ_ge0, he_le1]
                · have hδ0 := (hv1 hv1').1
                  linarith only [hGH, hH16, hc0, hbase, hr_half, hΛ2, hv1', hδ0, he_le1]
              · have hmin : 3 * H < 4 * min (n.leading + 2 * G - w - r)
                    (G + n.firstDenominator - n.crossPolynomial) :=
                  lt_four_mul_min
                    (by linarith only [hLF_lo, hr_half, hGH, hH16, hδ_ge0, hδ_le1])
                    (by linarith only [hLS_lo, hr_half, hGH, hH16, hδ_ge0, hδ_le1])
                have hν4 : 4 ≤ ν := by nlinarith only [hmin, hHν, hH16]
                have hΛ6 := hΛ6H hGH hν4
                rcases hv01 with hv0 | hv1'
                · linarith only [hGH, hH16, hc0, hbase, hr0, hΛ6, hv0, hδ_ge0, he_le1]
                · have hδ0 := (hv1 hv1').1; have hr2 := hv_r2 hv1'
                  linarith only [hGH, hH16, hc0, hbase, hr2, hΛ6, hv1', hδ0, he_le1]
            · have ⟨hc23, hc30⟩ := hG_2H hG2H
              by_cases hr_half : G ≤ 2 * r
              · have hΛ0 : 0 ≤ Λ := hΛ_ev (by rw [hb0]; decide)
                rcases hv01 with hv0 | hv1'
                · linarith only [hG2H, hH16, hc23, hbase, hr_half, hΛ0, hv0, hδ_ge0, he_le1]
                · have hδ0 := (hv1 hv1').1
                  linarith only [hG2H, hH16, hc23, hbase, hr_half, hΛ0, hv1', hδ0, he_le1]
              · have hHν_lo : 4 * G - 2 * r - 2 * δ ≤ H * ν := by
                  have h1 : 4 * G - 2 * r - 2 * δ ≤
                      4 * min (n.leading + 2 * G - w - r)
                        (G + n.firstDenominator - n.crossPolynomial) :=
                    le_four_mul_min
                      (by linarith only [hLF_lo, hr_half, hr0, hG2H, hH16, hδ_ge0, hδ_le1])
                      (by linarith only [hLS_lo, hr_half, hr0, hG2H, hH16, hδ_ge0, hδ_le1])
                  linarith only [h1, hHν]
                have hΛ_lo2 : H * ν - H ≤ Λ := by
                  have hmod : ν - 1 ≤ ν - ν % 2 := by omega
                  nlinarith only [hmod, hΛν, hH16]
                rcases hv01 with hv0 | hv1'
                · rcases hδ01 with hδ0 | hδ1
                  · rcases he01 with he0 | he1'
                    · linarith only [hG2H, hH16, hc30, hbase, hr0, hHν_lo, hΛ_lo2, hv0, hδ0, he0]
                    · have hr1 := he1 hδ0 he1'
                      linarith only [hG2H, hH16, hc30, hbase, hr1, hHν_lo, hΛ_lo2, hv0, hδ0, he1']
                  · linarith only [hG2H, hH16, hc30, hbase, hr0, hHν_lo, hΛ_lo2, hv0, hδ1, he_le1]
                · have hδ0 := (hv1 hv1').1; have hr2 := hv_r2 hv1'
                  linarith only [hG2H, hH16, hc30, hbase, hr2, hHν_lo, hΛ_lo2, hv1', hδ0, he_le1]
    · -- CASE C: G > 0, r < w
      push Not at hwr
      have hG16 : 16 ≤ G := by rcases hG_pos_cases with h' | h' <;> linarith only [h', hH16]
      obtain ⟨hC, huC, hθr, hr0, hmain_or_corner⟩ := wall1_caseC_dichotomy pr (by omega) hwr
      rcases hmain_or_corner with ⟨hw_eq, hm_eq, hw_2r, h2K, h5w, h2K_odd⟩ |
          ⟨hδ1, hv0, hw_r1, hK_m1, hr_le1, hLF, hLS⟩
      · rcases hG_pos_cases with hGH | hG2H
        · have h4K_b : 4 * K = H * b + 8 * r - 8 * H - 4 * n.leading := by
            linarith only [hb_eq, hz0, hw_eq, hGH]
          have h10r : 12 * H - H * b + 6 * n.leading - 6 * δ ≤ 10 * r := by
            linarith only [h4K_b, h2K, hw_eq, hGH]
          have hb_split : b ≤ 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 ∨ 8 ≤ b := by omega
          rcases hb_split with hb4 | hb5 | hb6 | hb7 | hb8
          · have hHb4 : H * b ≤ 4 * H := by nlinarith only [hb4, hH16]
            have h10r8 : 8 * H + 6 * n.leading - 6 * δ ≤ 10 * r := by linarith only [h10r, hHb4]
            rcases hv01 with hv0 | hv1'
            · linarith only [hGH, hH16, hc0, hw_eq, h2K, h10r8, ha0, hΛ_lo, hv0, hδ_ge0, he_le1]
            · have ⟨hδ0, ha1, h2Kw, _, _⟩ := hv1 hv1'
              linarith only [hGH, hH16, hc0, hw_eq, h2Kw, h10r8, ha1, hΛ_lo, hv1', hδ0, he_le1]
          · -- b = 5 (tight at H=64, r=45, w=83, K=42, a=δ=v=0, e=1!)
            have h10r7 : 7 * H + 6 * n.leading - 6 * δ ≤ 10 * r := by
              rw [hb5] at h10r; linarith only [h10r]
            rw [hb5] at h4K_b
            rcases hv01 with hv0 | hv1'
            · rcases hδ01 with hδ0 | hδ1
              · by_cases ha_pos : 1 ≤ n.leading
                · linarith only [hGH, hH16, hc0, hw_eq, h4K_b, h10r7, ha_pos, hΛ_lo, hv0, hδ0, he_le1]
                · have ha_z : n.leading = 0 := by omega
                  rcases he01 with he0 | he1'
                  · linarith only [hGH, hH16, hc0, hw_eq, h4K_b, h10r7, ha_z, hΛ_lo, hv0, hδ0, he0]
                  · have hw_odd : w % 2 = 1 := by
                      have hrodd : r % 2 = 1 := by dsimp only [r]; omega
                      have hHev : H % 2 = 0 := by obtain ⟨q, hq⟩ := hH16d; omega
                      have : w = 2 * H - r := by linarith only [hw_eq, hGH, ha_z]
                      omega
                    have h2Ko := h2K_odd hδ0 hw_odd
                    have h10r7' : 7 * H + 2 ≤ 10 * r := by
                      linarith only [h4K_b, h2Ko, hw_eq, hGH, ha_z]
                    rcases hH_cases with h16 | h32 | h64
                    · have hr12 : 12 ≤ r := by omega
                      linarith only [hGH, h16, hc0, hw_eq, h4K_b, hr12, ha_z, hΛ_lo, hv0, hδ0, he1']
                    · have hr23 : 23 ≤ r := by omega
                      linarith only [hGH, h32, hc0, hw_eq, h4K_b, hr23, ha_z, hΛ_lo, hv0, hδ0, he1']
                    · linarith only [hGH, h64, hc0, hw_eq, h4K_b, h10r7', ha_z, hΛ_lo, hv0, hδ0, he1']
              · linarith only [hGH, hH16, hc0, hw_eq, h4K_b, h10r7, ha0, hΛ_lo, hv0, hδ1, he_le1]
            · have ⟨hδ0, ha1, h2Kw, _, _⟩ := hv1 hv1'
              linarith only [hGH, hH16, hc0, hw_eq, h4K_b, h2Kw, ha1, hΛ_lo, hv1', hδ0, he_le1]
          · exact ((hno23 hGH (by omega)).1 (by omega)).elim
          · exact ((hno23 hGH (by omega)).2 (by omega)).elim
          · have h4K8 : 8 * H + 4 * r - 4 * w ≤ 4 * K := by
              have hHb8 : 8 * H ≤ H * b := by nlinarith only [hb8, hH16]
              linarith only [hHb8, hb_eq, hz0]
            rcases hv01 with hv0 | hv1'
            · linarith only [hGH, hH16, hc0, hw_eq, ha0, h4K8, hw_2r, h5w, hΛ_lo, hv0, hδ_ge0, he_le1]
            · have hδ0 := (hv1 hv1').1
              linarith only [hGH, hH16, hc0, hw_eq, ha0, h4K8, hw_2r, h5w, hΛ_lo, hv1', hδ0, he_le1]
        · have ⟨hc23, _⟩ := hG_2H hG2H
          rcases hv01 with hv0 | hv1'
          · linarith only [hG2H, hH16, hc23, hw_eq, ha0, h2K, hw_2r, h5w, hΛ_lo, hv0, hδ_ge0, he_le1]
          · have ⟨hδ0, _, h2Kw, _, _⟩ := hv1 hv1'
            linarith only [hG2H, hH16, hc23, hw_eq, ha0, h2Kw, hw_2r, h5w, hΛ_lo, hv1', hδ0, he_le1]
      · -- Corner Case C
        obtain ⟨hb0, ν, hνpos, hHν, hΛν, _, hΛ6H⟩ := hnear hGpos hLF hLS
        have hho := pr.source_lower; have hhyd := pr.first_denominator_nonneg
        rcases hG_pos_cases with hGH | hG2H
        · have hmin : 3 * H < 4 * min (n.leading + 2 * G - w - r)
              (G + n.firstDenominator - n.crossPolynomial) :=
            lt_four_mul_min
              (by linarith only [hGH, hH16, ha0, hw_r1, hr_le1])
              (by linarith only [hGH, hH16, hr_le1, hho, hhyd, hr_eq, hδ1])
          have hν4 : 4 ≤ ν := by nlinarith only [hmin, hHν, hH16]
          have hΛ6 := hΛ6H hGH hν4
          linarith only [hGH, hH16, hc0, hδ1, hv0, hw_r1, hK_m1, hr0, hΛ6, he_le1]
        · have ⟨_, hc30⟩ := hG_2H hG2H
          have hHν_lo : 4 * G - 4 ≤ H * ν := by
            have h1 : 4 * G - 4 ≤ 4 * min (n.leading + 2 * G - w - r)
                (G + n.firstDenominator - n.crossPolynomial) :=
              le_four_mul_min
                (by linarith only [hG2H, hH16, ha0, hw_r1, hr_le1])
                (by linarith only [hG2H, hH16, hr_le1, hho, hhyd, hr_eq, hδ1])
            linarith only [h1, hHν]
          have hΛ_lo2 : H * ν - H ≤ Λ := by
            have hmod : ν - 1 ≤ ν - ν % 2 := by omega
            nlinarith only [hmod, hΛν, hH16]
          linarith only [hG2H, hH16, hc30, hδ1, hv0, hw_r1, hK_m1, hr0, hHν_lo, hΛ_lo2, he_le1]

/-- Local inequality III (×2 exact integers):
`20*K + 15*r - 20*w - 5*e + 6*c ≥ 44*v - 52*δ`. -/
theorem local_wall1_III_6430 {kind : TerminalSiteKind} {n : TerminalPointNumbers}
    (pr : TerminalPointRows kind n)
    (j : ℕ) (hj : 4 ≤ j)
    (b c : ℤ) :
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
    b % 2 = 0 →
    44 * v - 52 * δ ≤ 20 * K + 15 * r - 20 * w - 5 * e + 6 * c := by
  intro H r w δ v G K e hGdiv hzdiv hc hb_eq hb_ev
  obtain ⟨hH16, hH16d, hH3, _⟩ := H_properties j hj
  obtain ⟨hc0, hG_cases, hG_2H⟩ := charge_properties H G c hH16 pr.second_numerator_nonneg hGdiv hc
  obtain ⟨hr_eq, hθ0, hK_lo, hshift, hshift_gt, he1, hδ01, hv01, hv1, hGpos_δ1⟩ := wall1_basic pr
  have he01 : e = 0 ∨ e = 1 := pr.second_source_simple
  have he_ge0 : 0 ≤ e := by rcases he01 with h' | h' <;> linarith only [h']
  have he_le1 : e ≤ 1 := by rcases he01 with h' | h' <;> linarith only [h']
  have ha0 : 0 ≤ n.leading := pr.leading_nonneg
  have hδ_ge0 : 0 ≤ δ := by rcases hδ01 with h' | h' <;> linarith only [h']
  rcases hG_cases with hG0 | hG_pos_cases
  · -- CASE A: G = 0
    obtain ⟨ho0, hr0, hδ1_e0, hw_le, _, hv1_A⟩ := wall1_caseA_bounds pr hG0
    rcases hv01 with hv0 | hv1'
    · rcases hδ01 with hδ0 | hδ1
      · rcases he01 with he0 | he1'
        · linarith only [hc0, hshift, hw_le, hr0, hv0, hδ0, he0]
        · have hr1 := he1 hδ0 he1'
          have hθ1 : 1 ≤ n.wronskianOrder := by
            have := pr.wronskian; have := pr.first_numerator_nonneg
            have := pr.second_factor; omega
          by_cases h2w : 2 * w > r
          · have hsg := hshift_gt (by linarith only [h2w, hδ0])
            linarith only [hc0, hsg, hw_le, hr1, hθ1, hv0, hδ0, he1']
          · linarith only [hc0, hshift, h2w, hr1, hv0, hδ0, he1']
      · have he0 := hδ1_e0 hδ1
        linarith only [hc0, hshift, hw_le, hr0, hv0, hδ1, he0]
    · obtain ⟨hδ0, _, h2Kw, _, _⟩ := hv1 hv1'
      obtain ⟨hr2, hwle0, _⟩ := hv1_A hv1'
      linarith only [hc0, h2Kw, hr2, hwle0, hv1', hδ0, he_le1]
  · -- G > 0
    have hGpos : 0 < G := by rcases hG_pos_cases with h' | h' <;> linarith only [h', hH16]
    have hz0 : n.secondDenominator = 0 := by rcases pr.coprime_second with h' | h' <;> omega
    by_cases hwr : w ≤ r
    · -- CASE B: G > 0, w ≤ r
      rcases hv01 with hv0 | hv1'
      · rcases hδ01 with hδ0 | hδ1
        · rcases he01 with he0 | he1'
          · linarith only [hc0, hshift, hwr, hv0, hδ0, he0]
          · have hr1 := he1 hδ0 he1'
            have hθ1 : 1 ≤ n.wronskianOrder := by
              have := pr.wronskian; have := pr.first_numerator_nonneg
              have := pr.source_lower; have := pr.second_factor; omega
            by_cases h2w : 2 * w > r
            · have hsg := hshift_gt (by linarith only [h2w, hδ0])
              linarith only [hc0, hsg, hwr, hr1, hθ1, hv0, hδ0, he1']
            · linarith only [hc0, hshift, h2w, hr1, hv0, hδ0, he1']
        · linarith only [hc0, hshift, hwr, hv0, hδ1, he_le1]
      · obtain ⟨hδ0, _, h2Kw, _, _⟩ := hv1 hv1'
        have hr2 : 2 ≤ r := by
          by_cases hC : n.crossPolynomial < G
          · exact (wall1_caseB_lt pr hGpos hC).2.2.2.2 hv1'
          · push Not at hC
            have hr2G := (wall1_caseB_ge pr hGpos hC).2.1
            rcases hG_pos_cases with h' | h' <;> linarith only [hr2G, h', hH16, hδ0]
        linarith only [hc0, h2Kw, hwr, hr2, hv1', hδ0, he_le1]
    · -- CASE C: G > 0, r < w
      push Not at hwr
      have hG16 : 16 ≤ G := by rcases hG_pos_cases with h' | h' <;> linarith only [h', hH16]
      obtain ⟨hC, huC, hθr, hr0, hmain_or_corner⟩ := wall1_caseC_dichotomy pr (by omega) hwr
      rcases hmain_or_corner with ⟨hw_eq, hm_eq, hw_2r, h2K, h5w, h2K_odd⟩ |
          ⟨hδ1, hv0, hw_r1, hK_m1, hr_le1, _, _⟩
      · rcases hG_pos_cases with hGH | hG2H
        · -- G = H, b is EVEN => b ≤ 4 or b ≥ 6
          have hb_split : b ≤ 4 ∨ 6 ≤ b := by omega
          rcases hb_split with hb4 | hb6
          · have h4K_b : 4 * K = H * b + 8 * r - 8 * H - 4 * n.leading := by
              linarith only [hb_eq, hz0, hw_eq, hGH]
            have hHb4 : H * b ≤ 4 * H := by nlinarith only [hb4, hH16]
            have h10r8 : 8 * H + 6 * n.leading - 6 * δ ≤ 10 * r := by
              linarith only [h4K_b, h2K, hw_eq, hGH, hHb4]
            rcases hv01 with hv0 | hv1'
            · rcases hδ01 with hδ0 | hδ1
              · by_cases ha_pos : 1 ≤ n.leading
                · linarith only [hGH, hH16, hc0, hw_eq, h2K, h10r8, ha_pos, hv0, hδ0, he_le1]
                · have ha_z : n.leading = 0 := by omega
                  rcases he01 with he0 | he1'
                  · linarith only [hGH, hH16, hc0, hw_eq, h2K, h10r8, ha_z, hv0, hδ0, he0]
                  · have hw_odd : w % 2 = 1 := by
                      have hrodd : r % 2 = 1 := by dsimp only [r]; omega
                      have hHev : H % 2 = 0 := by obtain ⟨q, hq⟩ := hH16d; omega
                      have : w = 2 * H - r := by linarith only [hw_eq, hGH, ha_z]
                      omega
                    have h2Ko := h2K_odd hδ0 hw_odd
                    have h10r8' : 8 * H + 2 ≤ 10 * r := by
                      linarith only [h4K_b, h2Ko, hw_eq, hGH, ha_z, hHb4]
                    linarith only [hGH, hH16, hc0, hw_eq, h2Ko, h10r8', ha_z, hv0, hδ0, he1']
              · linarith only [hGH, hH16, hc0, hw_eq, h2K, h10r8, ha0, hv0, hδ1, he_le1]
            · have ⟨hδ0, ha1, h2Kw, _, _⟩ := hv1 hv1'
              have h10r8' : 8 * H + 14 ≤ 10 * r := by
                linarith only [h4K_b, h2Kw, hw_eq, hGH, ha1, hHb4]
              linarith only [hGH, hH16, hc0, hw_eq, h2Kw, h10r8', ha1, hv1', hδ0, he_le1]
          · have h4K6 : 6 * H + 4 * r - 4 * w ≤ 4 * K := by
              have hHb6 : 6 * H ≤ H * b := by nlinarith only [hb6, hH16]
              linarith only [hHb6, hb_eq, hz0]
            let t := 3 * r - 2 * H
            have ht_lo : n.leading - δ + 4 * v ≤ t := by
              dsimp only [t]; linarith only [hw_2r, hw_eq, hGH]
            have h5a : 5 * n.leading ≤ 3 * t - 2 * e + 5 * δ + 2 := by
              dsimp only [t]; linarith only [h5w, hw_eq, hGH]
            have ht_ne0 : t % 3 ≠ 0 := sub_mul_three_mod_three_ne_zero r H hH3
            have hIII_t : 25 * t - 40 * n.leading - 5 * e ≤ 20 * K + 15 * r - 20 * w - 5 * e := by
              dsimp only [t]; linarith only [h4K6, hw_eq, hGH]
            rcases hv01 with hv0 | hv1'
            · rcases hδ01 with hδ0 | hδ1
              · by_cases ht16 : 16 ≤ t
                · linarith only [hc0, hIII_t, h5a, ht16, hv0, hδ0, he_ge0, he_le1]
                · rcases he01 with he0 | he1'
                  · have htev : t % 2 = 0 := by
                      have hrev : r % 2 = 0 := by dsimp only [r]; omega
                      have hHev : H % 2 = 0 := by obtain ⟨q, hq⟩ := hH16d; omega
                      have : (3 * r - 2 * H) % 2 = 0 := by omega
                      exact this
                    have ht_cases : t = 2 ∨ t = 4 ∨ t = 8 ∨ t = 10 ∨ t = 14 := by omega
                    rcases ht_cases with h' | h' | h' | h' | h'
                    · have ha_cap : n.leading ≤ 1 := by omega
                      linarith only [hc0, hIII_t, h', ha_cap, hv0, hδ0, he0]
                    · have ha_cap : n.leading ≤ 2 := by omega
                      linarith only [hc0, hIII_t, h', ha_cap, hv0, hδ0, he0]
                    · have ha_cap : n.leading ≤ 5 := by omega
                      linarith only [hc0, hIII_t, h', ha_cap, hv0, hδ0, he0]
                    · have ha_cap : n.leading ≤ 6 := by omega
                      linarith only [hc0, hIII_t, h', ha_cap, hv0, hδ0, he0]
                    · have ha_cap : n.leading ≤ 8 := by omega
                      linarith only [hc0, hIII_t, h', ha_cap, hv0, hδ0, he0]
                  · by_cases ht5 : 5 ≤ t
                    · linarith only [hc0, hIII_t, h5a, ht5, hv0, hδ0, he1']
                    · have ht_cases : t = 1 ∨ t = 2 ∨ t = 4 := by omega
                      rcases ht_cases with h' | h' | h'
                      · have ha_cap : n.leading ≤ 0 := by omega
                        linarith only [hc0, hIII_t, h', ha_cap, hv0, hδ0, he1']
                      · have ha_cap : n.leading ≤ 1 := by omega
                        linarith only [hc0, hIII_t, h', ha_cap, hv0, hδ0, he1']
                      · have ha_cap : n.leading ≤ 2 := by omega
                        linarith only [hc0, hIII_t, h', ha_cap, hv0, hδ0, he1']
              · have he1' := hGpos_δ1 hGpos hδ1
                linarith only [hc0, hIII_t, ht_lo, h5a, ha0, hv0, hδ1, he1']
            · have ⟨hδ0, ha1, _, _, _⟩ := hv1 hv1'
              linarith only [hc0, hIII_t, ht_lo, h5a, ha1, hv1', hδ0, he_le1]
        · have ⟨hc23, _⟩ := hG_2H hG2H
          rcases hv01 with hv0 | hv1'
          · linarith only [hG2H, hH16, hc23, hw_eq, ha0, h2K, hw_2r, h5w, hv0, hδ_ge0, he_le1]
          · have ⟨hδ0, _, h2Kw, _, _⟩ := hv1 hv1'
            linarith only [hG2H, hH16, hc23, hw_eq, ha0, h2Kw, hw_2r, h5w, hv1', hδ0, he_le1]
      · linarith only [hc0, hδ1, hv0, hw_r1, hK_m1, hr_le1, he_le1]

/-! ## Section 4: Global Wall 1 rows I, II, III and unified `j ≥ 4` theorem -/

def Wall1RowI6430 (degR zDen degK degU degY nLow nThree : ℚ) : Prop :=
  (5566 / 100 : ℚ) * 524288 - (2944 / 100 : ℚ) * degR + (3616 / 100 : ℚ) * zDen ≤
    25 * degK + 50 * degU - (168125 / 10000 : ℚ) * degY + 130 * nLow - 120 * nThree

def Wall1RowII6430 (degR zDen degK degU degY nLow nThree : ℚ) : Prop :=
  (555 / 10 : ℚ) * 524288 - 24 * degR + (405 / 10 : ℚ) * zDen ≤
    12 * degK + 76 * degU - (3225 / 100 : ℚ) * degY + 125 * nLow - 120 * nThree

def Wall1RowIII6430 (degR zDen degK degU degY nLow nThree : ℚ) : Prop :=
  10 * 524288 - 10 * degR + 7 * zDen ≤
    5 * degK + (15 / 2 : ℚ) * degU - (7 / 4 : ℚ) * degY + 26 * nLow - 22 * nThree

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
    (width : D.W_F + 1 - 5 * wY + 2 * (D.n0 + D.n1) < 469000) :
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

/-- **Global Theorem I** (`rationalDerivative root ≠ 0`, `hasseR ≠ 0`):
`55.66 L - 29.44 x₁₄ + 36.16 Z ≤ 25 x₁₀ + 50 U - 16.8125 Y + 130 l - 120 v`. -/
theorem native_terminal_wall1_I_global_6430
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
    (hRn : hasseR (J.map jK) (e.map jK) (ratModel root).num (ratModel root).denom ≠ 0) :
    let degR : ℚ := spatialDegree R
    let zDen : ℚ := (B.den.natDegree : ℤ)
    let degK : ℚ := spatialDegree (nativeDeterminantValue p q r)
    let degY : ℚ := ((alphaY (C A.eta) B.num B.den).natDegree : ℤ)
    let degU : ℚ := (spatialDegree A.P : ℚ) + (spatialDegree B.next : ℚ) + degY
    let nLow : ℚ := ((D.n0 + D.n1 : ℕ) : ℤ)
    let nThree : ℚ := (D.n3 : ℤ)
    Wall1RowI6430 degR zDen degK degU degY nLow nThree := by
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
  let sites : Finset L :=
    ((terminalSupport gV ∪ terminalSupport rV) ∪ (terminalSupport kV ∪ terminalSupport dV)) ∪
    ((terminalSupport yV ∪ terminalSupport log) ∪ ((terminalSupport Rexpr ∪ terminalSupport root) ∪ alphaThreeSites D))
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
  have hpoint : ∀ x ∈ sites,
      12000 * alphaThreeCredit D x - 13000 * squarePolarAllowance D x ≤
        5000 * ord x kV + 5000 * (2 * ord x dV + ord x yV) -
        2944 * (ord x gV - ord x rV) - 2622 * ord x gV - 2050 * ord x yV +
        1000 * terminalDerivativeCharge j J x + 300 * (H * ord x log) +
        475 * (H * (ord x Rexpr - |ord x root|)) := by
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
    exact local_wall1_I_6430 pr j level (ord x root) (H * ord x log)
      (ord x Rexpr - |ord x root|) (terminalDerivativeCharge j J x)
      hGdiv hzdiv hc_eq hb_eq hΛ_lo hΛ_ev hh_lo hh_unit hh_4 hh_mod1 hnear
  have hsum := Finset.sum_le_sum hpoint
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    terminal_sum_degree gV sites hsub_g, terminal_sum_degree rV sites hsub_r,
    terminal_sum_degree kV sites hsub_k, terminal_sum_degree dV sites hsub_d,
    terminal_sum_degree yV sites hsub_y, terminal_sum_degree log sites hsub_log] at hsum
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
  have hInt :
      22264 * 524288 - 11776 * spatialDegree R + 14464 * (B.den.natDegree : ℤ) ≤
        10000 * spatialDegree (nativeDeterminantValue p q r) +
        20000 * (spatialDegree A.P + spatialDegree B.next + ((alphaY (C A.eta) B.num B.den).natDegree : ℤ)) -
        6725 * ((alphaY (C A.eta) B.num B.den).natDegree : ℤ) +
        52000 * ((D.n0 + D.n1 : ℕ) : ℤ) - 48000 * (D.n3 : ℤ) := by
    rw [hth_sum, hdG, hdY, hdR] at hsum
    linarith only [hsum, hlow_sum, hc_cap, hsum_R_mul, hlog_le0, hdK, hdD]
  have hQ := Int.cast_le (R := ℚ).mpr hInt
  push_cast at hQ
  unfold Wall1RowI6430
  push_cast
  linarith only [hQ]

/-- **Global Theorem II** (`rationalDerivative root ≠ 0`, `hasseR = 0`):
`55.5 L - 24 x₁₄ + 40.5 Z ≤ 12 x₁₀ + 76 U - 32.25 Y + 125 l - 120 v`. -/
theorem native_terminal_wall1_II_global_6430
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
    (hRz : hasseR (J.map jK) (e.map jK) (ratModel root).num (ratModel root).denom = 0) :
    let degR : ℚ := spatialDegree R
    let zDen : ℚ := (B.den.natDegree : ℤ)
    let degK : ℚ := spatialDegree (nativeDeterminantValue p q r)
    let degY : ℚ := ((alphaY (C A.eta) B.num B.den).natDegree : ℤ)
    let degU : ℚ := (spatialDegree A.P : ℚ) + (spatialDegree B.next : ℚ) + degY
    let nLow : ℚ := ((D.n0 + D.n1 : ℕ) : ℤ)
    let nThree : ℚ := (D.n3 : ℤ)
    Wall1RowII6430 degR zDen degK degU degY nLow nThree := by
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
      240 * alphaThreeCredit D x - 250 * squarePolarAllowance D x ≤
        48 * ord x kV + 152 * (2 * ord x dV + ord x yV) -
        48 * (ord x gV - ord x rV) - 63 * ord x gV - 72 * ord x yV +
        30 * terminalDerivativeCharge j J x + 12 * (H * ord x log) := by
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
    exact local_wall1_II_6430 pr j level (ord x root) (H * ord x log)
      (terminalDerivativeCharge j J x) hGdiv hzdiv hc_eq hb_eq hΛ_lo hΛ_ev hno23 hnear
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
      222 * 524288 - 96 * spatialDegree R + 162 * (B.den.natDegree : ℤ) ≤
        48 * spatialDegree (nativeDeterminantValue p q r) +
        304 * (spatialDegree A.P + spatialDegree B.next + ((alphaY (C A.eta) B.num B.den).natDegree : ℤ)) -
        129 * ((alphaY (C A.eta) B.num B.den).natDegree : ℤ) +
        500 * ((D.n0 + D.n1 : ℕ) : ℤ) - 480 * (D.n3 : ℤ) := by
    rw [hth_sum, hdG, hdY, hdR] at hsum
    linarith only [hsum, hlow_sum, hc_cap, hlog_le0, hdK, hdD]
  have hQ := Int.cast_le (R := ℚ).mpr hInt
  push_cast at hQ
  unfold Wall1RowII6430
  push_cast
  linarith only [hQ]

/-- **Global Theorem III** (`rationalDerivative root = 0`):
`10 L - 10 x₁₄ + 7 Z ≤ 5 x₁₀ + 7.5 U - 1.75 Y + 26 l - 22 v`. -/
theorem native_terminal_wall1_III_global_6430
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
    (hdr0 : rationalDerivative root = 0) :
    let degR : ℚ := spatialDegree R
    let zDen : ℚ := (B.den.natDegree : ℤ)
    let degK : ℚ := spatialDegree (nativeDeterminantValue p q r)
    let degY : ℚ := ((alphaY (C A.eta) B.num B.den).natDegree : ℤ)
    let degU : ℚ := (spatialDegree A.P : ℚ) + (spatialDegree B.next : ℚ) + degY
    let nLow : ℚ := ((D.n0 + D.n1 : ℕ) : ℤ)
    let nThree : ℚ := (D.n3 : ℤ)
    Wall1RowIII6430 degR zDen degK degU degY nLow nThree := by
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
  have hb_even_all : ∀ x : L, ord x root % 2 = 0 :=
    (ratModel_root_relations root rn).2.2.2.2.2.1 hdr0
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
      44 * alphaThreeCredit D x - 52 * squarePolarAllowance D x ≤
        20 * ord x kV + 15 * (2 * ord x dV + ord x yV) -
        20 * (ord x gV - ord x rV) - 5 * ord x yV +
        6 * terminalDerivativeCharge j J x := by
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
    exact local_wall1_III_6430 pr j level (ord x root) (terminalDerivativeCharge j J x)
      hGdiv hzdiv hc_eq hb_eq (hb_even_all x)
  have hsum := Finset.sum_le_sum hpoint
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    terminal_sum_degree gV sites hsub_g, terminal_sum_degree rV sites hsub_r,
    terminal_sum_degree kV sites hsub_k, terminal_sum_degree dV sites hsub_d,
    terminal_sum_degree yV sites hsub_y] at hsum
  have hth_sum := sum_three_credit D cap sites hsub_th
  have hlow_sum := sum_allowance_le D sites
  have hc_cap := second_ratio_even_root_cap_tight A B j J e Jn en df gPow dPow sites
  obtain ⟨hdG, hdK, hdY, hdR, hdD⟩ := wall1_global_degrees data bn qn q2 width
  have hInt :
      40 * 524288 - 40 * spatialDegree R + 28 * (B.den.natDegree : ℤ) ≤
        20 * spatialDegree (nativeDeterminantValue p q r) +
        30 * (spatialDegree A.P + spatialDegree B.next + ((alphaY (C A.eta) B.num B.den).natDegree : ℤ)) -
        7 * ((alphaY (C A.eta) B.num B.den).natDegree : ℤ) +
        104 * ((D.n0 + D.n1 : ℕ) : ℤ) - 88 * (D.n3 : ℤ) := by
    rw [hth_sum, hdG, hdY, hdR] at hsum
    linarith only [hsum, hlow_sum, hc_cap, hdK, hdD]
  have hQ := Int.cast_le (R := ℚ).mpr hInt
  push_cast at hQ
  unfold Wall1RowIII6430
  push_cast
  linarith only [hQ]

/-- **Unified `j ≥ 4` Wall 1 Global Theorem (64.30)**:
Splits unconditionally on `rationalDerivative root = 0` (Branch III) vs `hasseR = 0` (Branch II) vs `hasseR ≠ 0` (Branch I). -/
theorem native_terminal_wall1_global_6430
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
    (ratioPow : wall1NormalizedV A B j e C₄ = root ^ (2 ^ (j - 4))) :
    let degR : ℚ := spatialDegree R
    let zDen : ℚ := (B.den.natDegree : ℤ)
    let degK : ℚ := spatialDegree (nativeDeterminantValue p q r)
    let degY : ℚ := ((alphaY (C A.eta) B.num B.den).natDegree : ℤ)
    let degU : ℚ := (spatialDegree A.P : ℚ) + (spatialDegree B.next : ℚ) + degY
    let nLow : ℚ := ((D.n0 + D.n1 : ℕ) : ℤ)
    let nThree : ℚ := (D.n3 : ℤ)
    Wall1RowI6430 degR zDen degK degU degY nLow nThree ∨
    Wall1RowII6430 degR zDen degK degU degY nLow nThree ∨
    Wall1RowIII6430 degR zDen degK degU degY nLow nThree := by
  by_cases hdr : rationalDerivative root = 0
  · exact Or.inr (Or.inr (native_terminal_wall1_III_global_6430 data p0 bn qn p2 q2 r2 Tn norm
      width cap primitive j level J e Jn en df gPow dPow C₄ root cPow ratioPow hdr))
  · by_cases hR : hasseR (J.map jK) (e.map jK) (ratModel root).num (ratModel root).denom = 0
    · exact Or.inr (Or.inl (native_terminal_wall1_II_global_6430 data p0 bn qn p2 q2 r2 Tn norm
        width cap primitive j level J e Jn en df gPow dPow C₄ root cPow ratioPow hdr hR))
    · exact Or.inl (native_terminal_wall1_I_global_6430 data p0 bn qn p2 q2 r2 Tn norm
        width cap primitive j level J e Jn en df gPow dPow C₄ root cPow ratioPow hdr hR)

end GlobalBridge

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
