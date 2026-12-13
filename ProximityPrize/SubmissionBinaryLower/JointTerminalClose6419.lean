import ProximityPrize.SubmissionBinaryLower.AlphaDiscBreakerTerminal6419
import ProximityPrize.SubmissionBinaryLower.EF6421Local6419
import ProximityPrize.SubmissionBinaryLower.EasyFourthSites6412

set_option Elab.async false

/-! # `64.19` Joint Terminal Closures via `3/11` Pure-Algebra Cuts (`TSmall` + `EasyFourth`)

Unconditionally closes ALL terminal levels `j ≥ 3` (`TSmall`, `EasyFourth`, `TransportLog`,
and Wall 1 `DetTriangle+Hasse`) across `20972 ≤ G ≤ 34999` directly from `TerminalComparisonRows`
(`H16Joint` / `H16Extended` + `H16Total`), with ZERO new payers:
- `TSmall` (`j = 3`, `H = 8`): `6*(g1 - R) ≤ 22*x + 6*zz + 2*chg + 16*low - 12*three`
  (`x19` cancels identically; pure-`k=2` floor `3/11`, `WF ≈ 5,528,849`, `+5,804 WF` above `H16Joint`).
- `EasyFourth` (`j ≥ 4`): `4*g1 + 4*poleV ≤ 15*x + 3*zz + 2*zd + 3*R + bb + k + 10*low - 2*one - 14*three`
  (pure-`linarith` + 1-step `omega` local proof; closes all `8/8` Joint & Native branches). -/

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 6500
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)

private theorem nz_jt (p : K[X]) (h : p ≠ 0) : planeMap p ≠ 0 :=
  (_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr h

/-! ### Part 1: Shared Local Unpacking Helpers -/

private theorem hep_jt (n : TerminalPointNumbers) :
    2 * n.halfPole - n.effectivePole = 0 ∨ 2 * n.halfPole - n.effectivePole = 1 := by
  dsimp only [TerminalPointNumbers.halfPole]; omega

private theorem hcr_jt {k : TerminalSiteKind} {n : TerminalPointNumbers}
    (data : TerminalPointRows k n) :
    (n.crossPolynomial = n.firstNumerator + n.secondDenominator ∧
      n.firstNumerator + n.secondDenominator ≤ n.secondNumerator + n.firstDenominator) ∨
    (n.crossPolynomial = n.secondNumerator + n.firstDenominator ∧
      n.secondNumerator + n.firstDenominator ≤ n.firstNumerator + n.secondDenominator) ∨
    (n.firstNumerator + n.secondDenominator = n.secondNumerator + n.firstDenominator ∧
      n.firstNumerator + n.secondDenominator ≤ n.crossPolynomial) := by
  have h1 := data.cross_low
  have h2 := data.cross_upper_first
  have h3 := data.cross_upper_second
  omega

private theorem hsc_jt {k : TerminalSiteKind} {n : TerminalPointNumbers}
    (data : TerminalPointRows k n) :
    (2 * n.effectivePole ≤ n.wronskianOrder ∧ n.shiftedLoss ≤ 2 * k.lowAllowance) ∨
    (n.wronskianOrder ≤ 2 * n.effectivePole ∧
      n.shiftedLoss ≤ 2 * n.effectivePole - n.wronskianOrder + 2 * k.lowAllowance) := by
  have h := data.shift_cap
  rcases le_total (2 * n.effectivePole) n.wronskianOrder with hle | hle
  · left; exact ⟨hle, by rw [max_eq_left (by omega)] at h; omega⟩
  · right; exact ⟨hle, by rw [max_eq_right (by omega)] at h; omega⟩

private theorem hpe_jt {k : TerminalSiteKind} {n : TerminalPointNumbers}
    (data : TerminalPointRows k n) :
    (n.halfPole ≤ n.wronskianOrder - n.effectivePole ∧
      n.halfPole - k.lowAllowance ≤ n.leading + 2 * n.firstDirection) ∨
    n.wronskianOrder - n.effectivePole - k.lowAllowance - n.leading = 2 * n.firstDirection := by
  by_cases h : n.halfPole > n.wronskianOrder - n.effectivePole
  · exact Or.inr (data.polar_exact h)
  · left
    have hle : n.halfPole ≤ n.wronskianOrder - n.effectivePole := le_of_not_gt h
    have hp := data.polar_lower
    rw [min_eq_left hle] at hp
    exact ⟨hle, hp⟩

private theorem hpb_jt {k : TerminalSiteKind} {n : TerminalPointNumbers} :
    let rem := n.wronskianOrder - n.halfPole - n.middle - k.lowAllowance
    (rem ≤ 0 ∧ n.middlePayment k.lowAllowance = 0) ∨
    (0 ≤ rem ∧ 2 * n.middlePayment k.lowAllowance - rem = 0) ∨
    (0 ≤ rem ∧ 2 * n.middlePayment k.lowAllowance - rem = 1) := by
  dsimp only [TerminalPointNumbers.middlePayment]
  set rem := n.wronskianOrder - n.halfPole - n.middle - k.lowAllowance
  rcases le_total rem 0 with hle | hle
  · left; exact ⟨hle, by rw [max_eq_left hle]; decide⟩
  · right; rw [max_eq_right hle]; omega

/-! ### Part 2: `TSmall` (`j = 3`) `3/11` Local & Global Closure -/

private theorem ts311_ext
    (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x ep pb chg : ℤ)
    (ha : 0 ≤ a) (hh : 0 ≤ h) (ho : 0 ≤ o) (hg : 0 ≤ g)
    (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) (hP : 0 ≤ P) (hwp : 0 ≤ wp) (hm : 0 ≤ m) (hmcap : m ≤ 2 * th)
    (hyy : yy = 0 ∨ yy = 1) (hff : a + h = 2 * o + yy) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g)
    (hep : 2 * ep - m = 0 ∨ 2 * ep - m = 1) (hdl : 2 * ep ≤ k)
    (hsc : (2 * m ≤ th ∧ loss ≤ 0) ∨ (th ≤ 2 * m ∧ loss ≤ 2 * m - th))
    (hpe : (ep ≤ th - m ∧ ep ≤ a + 2 * R) ∨ th - m - a = 2 * R)
    (hmp : g - R - pb ≤ P)
    (hpb : (th - ep - h ≤ 0 ∧ pb = 0) ∨ (0 ≤ th - ep - h ∧ 2 * pb - (th - ep - h) = 0) ∨ (0 ≤ th - ep - h ∧ 2 * pb - (th - ep - h) = 1))
    (hcf : P = e2 + 2 * wp)
    (hcr : (wp = g + zd ∧ g + zd ≤ g1 + yd) ∨ (wp = g1 + yd ∧ g1 + yd ≤ g + zd) ∨ (g + zd = g1 + yd ∧ g + zd ≤ wp))
    (hpeq : fw = wp + (R - g1)) (hdeq : k = 2 * kr)
    (hloss : loss = -(o + 2 * fw)) (hDeq : x = e2 + wp)
    (hchg : 0 ≤ chg) (hchgLo : g1 - 8 ≤ chg)
    (hg1c : (g1 = 0 ∧ zz = 0) ∨ (g1 = 0 ∧ zz = 1) ∨ (g1 = 8 ∧ zd = 0 ∧ zz = 0) ∨ (16 ≤ g1 ∧ zd = 0 ∧ zz = 0)) :
    6 * (g1 - R) ≤ 22 * x + 6 * zz + 2 * chg := by
  subst hwr hdeq hDeq hpeq hloss hcf
  rcases hsc with ⟨_, _⟩ | ⟨_, _⟩ <;>
    rcases hg1c with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;>
    rcases hpe with ⟨_, _⟩ | _ <;>
    rcases hpb with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
    rcases hcr with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
    omega

private theorem ts311_highexc
    (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x sc ep pb chg : ℤ)
    (ha : 0 ≤ a) (hh : 0 ≤ h) (ho : 0 ≤ o) (hg : 0 ≤ g)
    (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) (hP : 0 ≤ P) (hwp : 0 ≤ wp) (hm : 0 ≤ m) (hmcap : m ≤ 2 * th)
    (hyy : yy = 0 ∨ yy = 1) (hff : a + h = 2 * o + yy) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g)
    (hep : 2 * ep - m = 0 ∨ 2 * ep - m = 1) (hdl : 2 * ep ≤ k)
    (hsc : (2 * m ≤ th ∧ loss ≤ 0) ∨ (th ≤ 2 * m ∧ loss ≤ 2 * m - th))
    (hpe : (ep ≤ th - m ∧ ep ≤ a + 2 * R) ∨ th - m - a = 2 * R)
    (hmp : g - R - pb ≤ P)
    (hpb : (th - ep - h ≤ 0 ∧ pb = 0) ∨ (0 ≤ th - ep - h ∧ 2 * pb - (th - ep - h) = 0) ∨ (0 ≤ th - ep - h ∧ 2 * pb - (th - ep - h) = 1))
    (hcf : P = e2 + 2 * wp)
    (hcr : (wp = g + zd ∧ g + zd ≤ g1 + yd) ∨ (wp = g1 + yd ∧ g1 + yd ≤ g + zd) ∨ (g + zd = g1 + yd ∧ g + zd ≤ wp))
    (hpeq : fw = wp + (R - g1)) (hdeq : k = 2 * kr)
    (hloss : loss = -(o + 2 * fw)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1)
    (hres : 0 ≤ a + zz + 4 * sc)
    (hchg : 0 ≤ chg) (hchgLo : g1 - 8 ≤ chg)
    (hg1c : (g1 = 0 ∧ zz = 0) ∨ (g1 = 8 ∧ zd = 0 ∧ zz = 1) ∨ (16 ≤ g1 ∧ zd = 0 ∧ zz = 1)) :
    6 * (g1 - R) ≤ 22 * x + 6 * zz + 2 * chg := by
  subst hwr hdeq hDeq hpeq hloss hcf hSeq
  rcases hsc with ⟨_, _⟩ | ⟨_, _⟩ <;>
    rcases hg1c with ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;>
    rcases hpe with ⟨_, _⟩ | _ <;>
    rcases hpb with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
    rcases hcr with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
    omega

private theorem ts311_three
    (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x sc ep pb chg : ℤ)
    (ha : a = 1) (hh : 2 ≤ h) (ho : 0 ≤ o) (hg : 0 ≤ g)
    (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) (hP : 0 ≤ P) (hwp : 0 ≤ wp) (hm : 0 ≤ m) (hmcap : m ≤ 2 * th - 4)
    (hyy : yy = 0 ∨ yy = 1) (hff : a + h = 2 * o + yy) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g)
    (hep : 2 * ep - m = 0 ∨ 2 * ep - m = 1) (hdl : 2 * ep + 4 ≤ k)
    (hsc : (2 * m ≤ th ∧ loss ≤ 0) ∨ (th ≤ 2 * m ∧ loss ≤ 2 * m - th))
    (hpe : (ep ≤ th - m ∧ ep ≤ a + 2 * R) ∨ th - m - a = 2 * R)
    (hmp : g - R - pb ≤ P)
    (hpb : (th - ep - h ≤ 0 ∧ pb = 0) ∨ (0 ≤ th - ep - h ∧ 2 * pb - (th - ep - h) = 0) ∨ (0 ≤ th - ep - h ∧ 2 * pb - (th - ep - h) = 1))
    (hcf : P = e2 + 2 * wp)
    (hcr : (wp = g + zd ∧ g + zd ≤ g1 + yd) ∨ (wp = g1 + yd ∧ g1 + yd ≤ g + zd) ∨ (g + zd = g1 + yd ∧ g + zd ≤ wp))
    (hpeq : fw = wp + (R - g1)) (hdeq : k = 2 * kr)
    (hloss : loss = -(o + 2 * fw)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1)
    (hres : 18 ≤ a + zz + 4 * sc)
    (hchg : 0 ≤ chg) (hchgLo : g1 - 8 ≤ chg)
    (hg1c : (g1 = 0 ∧ zz = 0) ∨ (g1 = 8 ∧ zd = 0 ∧ zz = 1) ∨ (16 ≤ g1 ∧ zd = 0 ∧ zz = 1)) :
    6 * (g1 - R) ≤ 22 * x + 6 * zz + 2 * chg - 12 := by
  subst ha hwr hdeq hDeq hpeq hloss hcf hSeq
  rcases hsc with ⟨_, _⟩ | ⟨_, _⟩ <;>
    rcases hg1c with ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;>
    rcases hpe with ⟨_, _⟩ | _ <;>
    rcases hpb with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
    rcases hcr with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
    omega

private theorem ts311_low
    (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x sc ep pb chg : ℤ)
    (ha : 0 ≤ a) (hh : -1 ≤ h) (ho : -1 ≤ o) (hg : 0 ≤ g)
    (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) (hP : 0 ≤ P) (hwp : 0 ≤ wp) (hm : 0 ≤ m) (hmcap : m ≤ 2 * th)
    (hyy : yy = 0 ∨ yy = 1) (hff : a + h = 2 * o + yy) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g)
    (hep : 2 * ep - m = 0 ∨ 2 * ep - m = 1) (hdl : 2 * ep - 2 ≤ k)
    (hsc : (2 * m ≤ th ∧ loss ≤ 2) ∨ (th ≤ 2 * m ∧ loss ≤ 2 * m - th + 2))
    (hpe : (ep ≤ th - m ∧ ep - 1 ≤ a + 2 * R) ∨ th - m - 1 - a = 2 * R)
    (hmp : g - 1 - R - pb ≤ P)
    (hpb : (th - ep - h - 1 ≤ 0 ∧ pb = 0) ∨ (0 ≤ th - ep - h - 1 ∧ 2 * pb - (th - ep - h - 1) = 0) ∨ (0 ≤ th - ep - h - 1 ∧ 2 * pb - (th - ep - h - 1) = 1))
    (hcf : P = e2 + 2 * wp)
    (hcr : (wp = g + zd ∧ g + zd ≤ g1 + yd) ∨ (wp = g1 + yd ∧ g1 + yd ≤ g + zd) ∨ (g + zd = g1 + yd ∧ g + zd ≤ wp))
    (hpeq : fw = wp + (R - g1)) (hdeq : k = 2 * kr)
    (hloss : loss = -(o + 2 * fw)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1)
    (hres : -11 ≤ a + zz + 4 * sc)
    (hchg : 0 ≤ chg) (hchgLo : g1 - 8 ≤ chg)
    (hg1c : (g1 = 0 ∧ zz = 0) ∨ (g1 = 8 ∧ zd = 0 ∧ zz = 1) ∨ (16 ≤ g1 ∧ zd = 0 ∧ zz = 1)) :
    6 * (g1 - R) ≤ 22 * x + 6 * zz + 2 * chg + 16 := by
  subst hwr hdeq hDeq hpeq hloss hcf hSeq
  rcases hsc with ⟨_, _⟩ | ⟨_, _⟩ <;>
    rcases hg1c with ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;>
    rcases hpe with ⟨_, _⟩ | _ <;>
    rcases hpb with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
    rcases hcr with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
    omega

private theorem terminalPointRows_ts311 {k : TerminalSiteKind} {n : TerminalPointNumbers}
    (pr : TerminalPointRows k n) (h3 : k = .three → 2 * n.halfPole + 4 ≤ n.determinant)
    (chg : ℤ) (hchg : 0 ≤ chg) (hchgLo : n.secondNumerator - 8 ≤ chg)
    (hmult : n.secondNumerator % 8 = 0) :
    6 * (n.secondNumerator - n.firstDirection) ≤
      22 * n.terminalDenominator + 6 * n.finalSource + 2 * chg +
      16 * k.lowAllowance - 12 * k.threeCredit := by
  have hg1_pos := pr.second_numerator_nonneg
  have hg1_split : n.secondNumerator = 0 ∨ n.secondNumerator = 8 ∨ 16 ≤ n.secondNumerator := by omega
  have hcop := pr.coprime_second
  cases k with
  | exterior =>
    have hg1c : (n.secondNumerator = 0 ∧ n.finalSource = 0) ∨ (n.secondNumerator = 0 ∧ n.finalSource = 1) ∨
        (n.secondNumerator = 8 ∧ n.secondDenominator = 0 ∧ n.finalSource = 0) ∨
        (16 ≤ n.secondNumerator ∧ n.secondDenominator = 0 ∧ n.finalSource = 0) := by
      rcases hg1_split with h0 | h8 | h16
      · rcases pr.second_source_simple with hz | hz
        · exact Or.inl ⟨h0, hz⟩
        · exact Or.inr (Or.inl ⟨h0, hz⟩)
      · have hzd : n.secondDenominator = 0 := hcop.resolve_left (by omega)
        have hzz : n.finalSource = 0 := pr.exteriorY1 rfl (by omega)
        exact Or.inr (Or.inr (Or.inl ⟨h8, hzd, hzz⟩))
      · have hzd : n.secondDenominator = 0 := hcop.resolve_left (by omega)
        have hzz : n.finalSource = 0 := pr.exteriorY1 rfl (by omega)
        exact Or.inr (Or.inr (Or.inr ⟨h16, hzd, hzz⟩))
    have h := ts311_ext n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
      n.firstDenominator n.secondDenominator n.crossOrder n.crossPolynomial n.effectivePole
      n.initialSource n.finalSource n.secondCoefficient n.wronskianOrder n.determinant
      n.determinantRoot n.shiftedLoss n.firstDirection n.firstCompanion n.terminalDenominator
      n.halfPole (n.middlePayment 0) chg
      pr.leading_nonneg (by simpa [TerminalSiteKind.lowAllowance] using pr.middle_lower)
      (by simpa [TerminalSiteKind.lowAllowance] using pr.source_lower)
      pr.first_numerator_nonneg pr.first_denominator_nonneg pr.second_denominator_nonneg
      pr.cross_nonneg pr.cross_polynomial_nonneg pr.effective_pole_nonneg pr.effective_pole_cap
      pr.first_source_simple pr.first_factor pr.second_factor pr.wronskian (hep_jt n)
      (by simpa [TerminalSiteKind.lowAllowance] using pr.determinant_lower)
      (by simpa [TerminalSiteKind.lowAllowance] using hsc_jt pr)
      (by simpa [TerminalSiteKind.lowAllowance] using hpe_jt pr)
      (by simpa [TerminalSiteKind.lowAllowance] using pr.middle_plane)
      (by simpa [TerminalSiteKind.lowAllowance] using hpb_jt (k := .exterior) (n := n))
      pr.cross_formula (hcr_jt pr) pr.phi_eq pr.det_eq pr.loss pr.D_eq hchg hchgLo hg1c
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.threeCredit]
    linarith only [h]
  | high =>
    have hnode : (TerminalSiteKind.high).isNode = 1 := rfl
    have hg1c : (n.secondNumerator = 0 ∧ n.finalSource = 0) ∨
        (n.secondNumerator = 8 ∧ n.secondDenominator = 0 ∧ n.finalSource = 1) ∨
        (16 ≤ n.secondNumerator ∧ n.secondDenominator = 0 ∧ n.finalSource = 1) := by
      have ho1 := pr.originY1 rfl
      rcases hg1_split with h0 | h8 | h16
      · exact Or.inl ⟨h0, by rw [ho1, if_neg (by omega)]⟩
      · exact Or.inr (Or.inl ⟨h8, hcop.resolve_left (by omega), by rw [ho1, if_pos (by omega)]⟩)
      · exact Or.inr (Or.inr ⟨h16, hcop.resolve_left (by omega), by rw [ho1, if_pos (by omega)]⟩)
    have hres : 0 ≤ n.leading + n.finalSource + 4 * n.resultantDirection := by
      have hr := pr.high_resultant rfl (by simp)
      omega
    have h := ts311_highexc n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
      n.firstDenominator n.secondDenominator n.crossOrder n.crossPolynomial n.effectivePole
      n.initialSource n.finalSource n.secondCoefficient n.wronskianOrder n.determinant
      n.determinantRoot n.shiftedLoss n.firstDirection n.firstCompanion n.terminalDenominator
      n.resultantDirection n.halfPole (n.middlePayment 0) chg
      pr.leading_nonneg (by simpa [TerminalSiteKind.lowAllowance] using pr.middle_lower)
      (by simpa [TerminalSiteKind.lowAllowance] using pr.source_lower)
      pr.first_numerator_nonneg pr.first_denominator_nonneg pr.second_denominator_nonneg
      pr.cross_nonneg pr.cross_polynomial_nonneg pr.effective_pole_nonneg pr.effective_pole_cap
      pr.first_source_simple pr.first_factor pr.second_factor pr.wronskian (hep_jt n)
      (by simpa [TerminalSiteKind.lowAllowance] using pr.determinant_lower)
      (by simpa [TerminalSiteKind.lowAllowance] using hsc_jt pr)
      (by simpa [TerminalSiteKind.lowAllowance] using hpe_jt pr)
      (by simpa [TerminalSiteKind.lowAllowance] using pr.middle_plane)
      (by simpa [TerminalSiteKind.lowAllowance] using hpb_jt (k := .high) (n := n))
      pr.cross_formula (hcr_jt pr) pr.phi_eq pr.det_eq pr.loss pr.D_eq pr.S_eq hres hchg hchgLo hg1c
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.threeCredit]
    linarith only [h]
  | exception =>
    have hnode : (TerminalSiteKind.high).isNode = 1 := rfl
    have hg1c : (n.secondNumerator = 0 ∧ n.finalSource = 0) ∨
        (n.secondNumerator = 8 ∧ n.secondDenominator = 0 ∧ n.finalSource = 1) ∨
        (16 ≤ n.secondNumerator ∧ n.secondDenominator = 0 ∧ n.finalSource = 1) := by
      have ho1 := pr.originY1 rfl
      rcases hg1_split with h0 | h8 | h16
      · exact Or.inl ⟨h0, by rw [ho1, if_neg (by omega)]⟩
      · exact Or.inr (Or.inl ⟨h8, hcop.resolve_left (by omega), by rw [ho1, if_pos (by omega)]⟩)
      · exact Or.inr (Or.inr ⟨h16, hcop.resolve_left (by omega), by rw [ho1, if_pos (by omega)]⟩)
    have hres : 0 ≤ n.leading + n.finalSource + 4 * n.resultantDirection := by
      have hr := pr.high_resultant rfl (by simp)
      omega
    have h := ts311_highexc n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
      n.firstDenominator n.secondDenominator n.crossOrder n.crossPolynomial n.effectivePole
      n.initialSource n.finalSource n.secondCoefficient n.wronskianOrder n.determinant
      n.determinantRoot n.shiftedLoss n.firstDirection n.firstCompanion n.terminalDenominator
      n.resultantDirection n.halfPole (n.middlePayment 0) chg
      pr.leading_nonneg (by simpa [TerminalSiteKind.lowAllowance] using pr.middle_lower)
      (by simpa [TerminalSiteKind.lowAllowance] using pr.source_lower)
      pr.first_numerator_nonneg pr.first_denominator_nonneg pr.second_denominator_nonneg
      pr.cross_nonneg pr.cross_polynomial_nonneg pr.effective_pole_nonneg pr.effective_pole_cap
      pr.first_source_simple pr.first_factor pr.second_factor pr.wronskian (hep_jt n)
      (by simpa [TerminalSiteKind.lowAllowance] using pr.determinant_lower)
      (by simpa [TerminalSiteKind.lowAllowance] using hsc_jt pr)
      (by simpa [TerminalSiteKind.lowAllowance] using hpe_jt pr)
      (by simpa [TerminalSiteKind.lowAllowance] using pr.middle_plane)
      (by simpa [TerminalSiteKind.lowAllowance] using hpb_jt (k := .exception) (n := n))
      pr.cross_formula (hcr_jt pr) pr.phi_eq pr.det_eq pr.loss pr.D_eq pr.S_eq hres hchg hchgLo hg1c
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.threeCredit]
    linarith only [h]
  | three =>
    have hg1c : (n.secondNumerator = 0 ∧ n.finalSource = 0) ∨
        (n.secondNumerator = 8 ∧ n.secondDenominator = 0 ∧ n.finalSource = 1) ∨
        (16 ≤ n.secondNumerator ∧ n.secondDenominator = 0 ∧ n.finalSource = 1) := by
      have ho1 := pr.originY1 rfl
      rcases hg1_split with h0 | h8 | h16
      · exact Or.inl ⟨h0, by rw [ho1, if_neg (by omega)]⟩
      · exact Or.inr (Or.inl ⟨h8, hcop.resolve_left (by omega), by rw [ho1, if_pos (by omega)]⟩)
      · exact Or.inr (Or.inr ⟨h16, hcop.resolve_left (by omega), by rw [ho1, if_pos (by omega)]⟩)
    have hres : 18 ≤ n.leading + n.finalSource + 4 * n.resultantDirection := by
      have hr := pr.three_resultant rfl; omega
    have h := ts311_three n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
      n.firstDenominator n.secondDenominator n.crossOrder n.crossPolynomial n.effectivePole
      n.initialSource n.finalSource n.secondCoefficient n.wronskianOrder n.determinant
      n.determinantRoot n.shiftedLoss n.firstDirection n.firstCompanion n.terminalDenominator
      n.resultantDirection n.halfPole (n.middlePayment 0) chg
      (pr.three_leading rfl) (pr.three_middle rfl)
      (by simpa [TerminalSiteKind.lowAllowance] using pr.source_lower)
      pr.first_numerator_nonneg pr.first_denominator_nonneg pr.second_denominator_nonneg
      pr.cross_nonneg pr.cross_polynomial_nonneg pr.effective_pole_nonneg
      (by have := pr.three_effective_pole_cap rfl; omega)
      pr.first_source_simple pr.first_factor pr.second_factor pr.wronskian (hep_jt n)
      (h3 rfl)
      (by simpa [TerminalSiteKind.lowAllowance] using hsc_jt pr)
      (by simpa [TerminalSiteKind.lowAllowance] using hpe_jt pr)
      (by simpa [TerminalSiteKind.lowAllowance] using pr.middle_plane)
      (by simpa [TerminalSiteKind.lowAllowance] using hpb_jt (k := .three) (n := n))
      pr.cross_formula (hcr_jt pr) pr.phi_eq pr.det_eq pr.loss pr.D_eq pr.S_eq hres hchg hchgLo hg1c
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.threeCredit]
    linarith only [h]
  | one =>
    have hg1c : (n.secondNumerator = 0 ∧ n.finalSource = 0) ∨
        (n.secondNumerator = 8 ∧ n.secondDenominator = 0 ∧ n.finalSource = 1) ∨
        (16 ≤ n.secondNumerator ∧ n.secondDenominator = 0 ∧ n.finalSource = 1) := by
      have ho1 := pr.originY1 rfl
      rcases hg1_split with h0 | h8 | h16
      · exact Or.inl ⟨h0, by rw [ho1, if_neg (by omega)]⟩
      · exact Or.inr (Or.inl ⟨h8, hcop.resolve_left (by omega), by rw [ho1, if_pos (by omega)]⟩)
      · exact Or.inr (Or.inr ⟨h16, hcop.resolve_left (by omega), by rw [ho1, if_pos (by omega)]⟩)
    have hres : -11 ≤ n.leading + n.finalSource + 4 * n.resultantDirection := by
      first
      | (have hr := pr.one_resultant rfl; omega)
      | (have hr := pr.zero_resultant rfl; omega)
    have h := ts311_low n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
      n.firstDenominator n.secondDenominator n.crossOrder n.crossPolynomial n.effectivePole
      n.initialSource n.finalSource n.secondCoefficient n.wronskianOrder n.determinant
      n.determinantRoot n.shiftedLoss n.firstDirection n.firstCompanion n.terminalDenominator
      n.resultantDirection n.halfPole (n.middlePayment 1) chg
      pr.leading_nonneg (by simpa [TerminalSiteKind.lowAllowance] using pr.middle_lower)
      (by simpa [TerminalSiteKind.lowAllowance] using pr.source_lower)
      pr.first_numerator_nonneg pr.first_denominator_nonneg pr.second_denominator_nonneg
      pr.cross_nonneg pr.cross_polynomial_nonneg pr.effective_pole_nonneg pr.effective_pole_cap
      pr.first_source_simple pr.first_factor pr.second_factor pr.wronskian (hep_jt n)
      (by simpa [TerminalSiteKind.lowAllowance] using pr.determinant_lower)
      (by simpa [TerminalSiteKind.lowAllowance] using hsc_jt pr)
      (by simpa [TerminalSiteKind.lowAllowance] using hpe_jt pr)
      (by simpa [TerminalSiteKind.lowAllowance] using pr.middle_plane)
      (by simpa [TerminalSiteKind.lowAllowance] using hpb_jt (k := .one) (n := n))
      pr.cross_formula (hcr_jt pr) pr.phi_eq pr.det_eq pr.loss pr.D_eq pr.S_eq hres hchg hchgLo hg1c
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.threeCredit]
    linarith only [h]

  | zero =>
    have hg1c : (n.secondNumerator = 0 ∧ n.finalSource = 0) ∨
        (n.secondNumerator = 8 ∧ n.secondDenominator = 0 ∧ n.finalSource = 1) ∨
        (16 ≤ n.secondNumerator ∧ n.secondDenominator = 0 ∧ n.finalSource = 1) := by
      have ho1 := pr.originY1 rfl
      rcases hg1_split with h0 | h8 | h16
      · exact Or.inl ⟨h0, by rw [ho1, if_neg (by omega)]⟩
      · exact Or.inr (Or.inl ⟨h8, hcop.resolve_left (by omega), by rw [ho1, if_pos (by omega)]⟩)
      · exact Or.inr (Or.inr ⟨h16, hcop.resolve_left (by omega), by rw [ho1, if_pos (by omega)]⟩)
    have hres : -11 ≤ n.leading + n.finalSource + 4 * n.resultantDirection := by
      first
      | (have hr := pr.one_resultant rfl; omega)
      | (have hr := pr.zero_resultant rfl; omega)
    have h := ts311_low n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
      n.firstDenominator n.secondDenominator n.crossOrder n.crossPolynomial n.effectivePole
      n.initialSource n.finalSource n.secondCoefficient n.wronskianOrder n.determinant
      n.determinantRoot n.shiftedLoss n.firstDirection n.firstCompanion n.terminalDenominator
      n.resultantDirection n.halfPole (n.middlePayment 1) chg
      pr.leading_nonneg (by simpa [TerminalSiteKind.lowAllowance] using pr.middle_lower)
      (by simpa [TerminalSiteKind.lowAllowance] using pr.source_lower)
      pr.first_numerator_nonneg pr.first_denominator_nonneg pr.second_denominator_nonneg
      pr.cross_nonneg pr.cross_polynomial_nonneg pr.effective_pole_nonneg pr.effective_pole_cap
      pr.first_source_simple pr.first_factor pr.second_factor pr.wronskian (hep_jt n)
      (by simpa [TerminalSiteKind.lowAllowance] using pr.determinant_lower)
      (by simpa [TerminalSiteKind.lowAllowance] using hsc_jt pr)
      (by simpa [TerminalSiteKind.lowAllowance] using hpe_jt pr)
      (by simpa [TerminalSiteKind.lowAllowance] using pr.middle_plane)
      (by simpa [TerminalSiteKind.lowAllowance] using hpb_jt (k := .zero) (n := n))
      pr.cross_formula (hcr_jt pr) pr.phi_eq pr.det_eq pr.loss pr.D_eq pr.S_eq hres hchg hchgLo hg1c
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.threeCredit]
    linarith only [h]


/-! ### Part 3: `EasyFourth` (`j ≥ 4`) `EF(6,4,21,1,3,2,0)` Local Proof -/

private theorem terminalPointRows_ef6421 {k : TerminalSiteKind} {n : TerminalPointNumbers} {bb : ℤ}
    (pr : TerminalPointRows k n) (h3 : k = .three → 2 * n.halfPole + 4 ≤ n.determinant)
    (g16 : n.secondNumerator % 16 = 0) (d16 : n.secondDenominator % 16 = 0)
    (den : n.bandDenominator k) (comb : n.bandCombined k)
    (old : n.bandBlock k ≤ bb) (pos : 0 ≤ bb) (b4 : bb % 4 = 0)
    (wz : adaptiveW6412 k n ≤ bb + 3) (qt : n.bandContact k ≤ bb + 3) :
    6 * n.secondNumerator + 16 * n.poleV ≤
      21 * n.terminalDenominator + n.finalSource + 3 * n.secondDenominator +
      2 * n.firstDirection + 4 * bb +
      17 * k.lowAllowance - 20 * k.threeCredit := by
  have hg1_pos := pr.second_numerator_nonneg
  have hg1_split : n.secondNumerator = 0 ∨ 16 ≤ n.secondNumerator := by omega
  have hg1m : n.secondNumerator = 16 * (n.secondNumerator / 16) := by omega
  have hzdm : n.secondDenominator = 16 * (n.secondDenominator / 16) := by omega
  have hbbm : bb = 4 * (bb / 4) := by omega
  have hcop := pr.coprime_second
  have hyy0 : 0 ≤ n.initialSource := by rcases pr.first_source_simple with h | h <;> omega
  have hyy1 : n.initialSource ≤ 1 := by rcases pr.first_source_simple with h | h <;> omega
  have hep0 : n.effectivePole ≤ 2 * n.halfPole := by rcases hep_jt n with h | h <;> omega
  have hep1 : 2 * n.halfPole ≤ n.effectivePole + 1 := by rcases hep_jt n with h | h <;> omega
  have hpv : (2 * n.terminalDenominator ≤ n.determinantRoot ∧ n.poleV = 0) ∨
      (n.determinantRoot ≤ 2 * n.terminalDenominator ∧ n.poleV = 2 * n.terminalDenominator - n.determinantRoot) := by
    unfold TerminalPointNumbers.poleV
    rw [pr.V_eq]
    rcases le_total (2 * n.terminalDenominator) n.determinantRoot with hle | hle
    · left; exact ⟨hle, max_eq_left (by omega)⟩
    · right; exact ⟨hle, by rw [max_eq_right (by omega)]; ring⟩
  have hcomb_split :
      (n.secondNumerator ≤ 3 * n.terminalDenominator ∧
        4 * n.poleV ≤ 7 * n.terminalDenominator - n.secondNumerator - 2 * (n.shiftedLoss - n.determinant) +
          12 * k.lowAllowance - 2 * k.bandOne - 10 * k.threeCredit) ∨
      (3 * n.terminalDenominator + 1 ≤ n.secondNumerator ∧
        4 * n.poleV - bb ≤ 7 * n.terminalDenominator - n.secondNumerator - 2 * (n.shiftedLoss - n.determinant) +
          12 * k.lowAllowance - 2 * k.bandOne - 10 * k.threeCredit) := by
    unfold TerminalPointNumbers.bandCombined at comb
    by_cases hgt : n.secondNumerator > 3 * n.terminalDenominator
    · right; exact ⟨by omega, by linarith only [comb, old]⟩
    · left
      have hblk0 : n.bandBlock k = 0 := by unfold TerminalPointNumbers.bandBlock; rw [if_neg hgt]
      rw [hblk0, sub_zero] at comb
      exact ⟨by omega, comb⟩
  have hwz' : 4 * n.poleV + 4 * k.lowAllowance + (n.determinantRoot - 2 * n.terminalDenominator) +
      (n.determinant + n.firstDirection - n.secondNumerator) + n.finalSource ≤ bb + 3 := by
    unfold adaptiveW6412 at wz
    rw [pr.V_eq, pr.S_eq] at wz
    exact wz
  have hqt' :
      (4 * n.poleV + 4 * k.lowAllowance +
        (n.secondDenominator + n.leading + 2 * (n.secondNumerator - 3 * n.terminalDenominator) +
          2 * (n.determinant + n.firstDirection - n.secondNumerator) - (n.determinantRoot - 2 * n.terminalDenominator)) ≤ bb + 3) ∨
      (4 * n.poleV + 4 * k.lowAllowance +
        (n.secondNumerator - n.terminalDenominator + (n.determinant + n.firstDirection - n.secondNumerator) +
          n.finalSource + n.firstDenominator + n.secondCoefficient + (n.determinantRoot - 2 * n.terminalDenominator)) ≤ bb + 3) := by
    unfold TerminalPointNumbers.bandContact at qt
    rw [pr.V_eq, pr.S_eq] at qt
    rcases le_total
      (n.secondDenominator + n.leading + 2 * (n.secondNumerator - 3 * n.terminalDenominator) +
        2 * (n.determinant + n.firstDirection - n.secondNumerator) - (n.determinantRoot - 2 * n.terminalDenominator))
      (n.secondNumerator - n.terminalDenominator + (n.determinant + n.firstDirection - n.secondNumerator) +
        n.finalSource + n.firstDenominator + n.secondCoefficient + (n.determinantRoot - 2 * n.terminalDenominator)) with hle | hle
    · left; rw [min_eq_left hle] at qt; exact qt
    · right; rw [min_eq_right hle] at qt; exact qt
  have hpb_soft :
      let rem := n.wronskianOrder - n.halfPole - n.middle - k.lowAllowance
      (rem ≤ 0 ∧ n.middlePayment k.lowAllowance = 0) ∨
      (0 ≤ rem ∧ rem ≤ 2 * n.middlePayment k.lowAllowance ∧ 2 * n.middlePayment k.lowAllowance ≤ rem + 1) := by
    rcases hpb_jt (k := k) (n := n) with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, by omega, by omega⟩
    · exact Or.inr ⟨h1, by omega, by omega⟩
  unfold TerminalPointNumbers.bandDenominator at den
  cases k with
  | exterior =>
    have hg1c : (n.secondNumerator = 0 ∧ n.finalSource = 0) ∨ (n.secondNumerator = 0 ∧ n.finalSource = 1) ∨
        (16 ≤ n.secondNumerator ∧ n.secondDenominator = 0 ∧ n.finalSource = 0) := by
      rcases hg1_split with h0 | h16
      · rcases pr.second_source_simple with hz | hz
        · exact Or.inl ⟨h0, hz⟩
        · exact Or.inr (Or.inl ⟨h0, hz⟩)
      · exact Or.inr (Or.inr ⟨h16, hcop.resolve_left (by omega), pr.exteriorY1 rfl (by omega)⟩)
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit] at den hcomb_split hwz' hqt' hpb_soft ⊢
    have h := EF6421Local6419.ef6421_ext n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
      n.firstDenominator n.secondDenominator n.crossOrder n.crossPolynomial n.effectivePole
      n.initialSource n.finalSource n.secondCoefficient n.wronskianOrder n.determinant
      n.determinantRoot n.shiftedLoss n.firstDirection n.firstCompanion n.terminalDenominator
      n.halfPole (n.middlePayment 0) bb n.poleV (n.secondNumerator / 16) (n.secondDenominator / 16) (bb / 4)
      pr.leading_nonneg (by simpa [TerminalSiteKind.lowAllowance] using pr.middle_lower)
      (by simpa [TerminalSiteKind.lowAllowance] using pr.source_lower)
      pr.first_numerator_nonneg pr.first_denominator_nonneg pr.second_denominator_nonneg
      pr.cross_nonneg pr.cross_polynomial_nonneg pr.effective_pole_nonneg pr.effective_pole_cap
      hyy0 hyy1 pr.first_factor pr.second_factor pr.wronskian hep0 hep1
      (by simpa [TerminalSiteKind.lowAllowance] using pr.determinant_lower)
      (by simpa [TerminalSiteKind.lowAllowance] using hsc_jt pr)
      (by simpa [TerminalSiteKind.lowAllowance] using hpe_jt pr)
      (by simpa [TerminalSiteKind.lowAllowance] using pr.middle_plane)
      (by simpa using hpb_soft)
      pr.cross_formula (hcr_jt pr) pr.phi_eq pr.det_eq pr.loss pr.D_eq hpv pos hg1m hzdm hbbm
      (by linarith only [den]) (by rcases hcomb_split with ⟨a, b⟩ | ⟨a, b⟩ <;> [exact Or.inl ⟨a, by linarith only [b]⟩; exact Or.inr ⟨a, by linarith only [b]⟩])
      (by linarith only [hwz']) (by rcases hqt' with a | a <;> [exact Or.inl (by linarith only [a]); exact Or.inr (by linarith only [a])])
      hg1c
    linarith only [h]
  | high | exception =>
    have hg1c : (n.secondNumerator = 0 ∧ n.finalSource = 0) ∨
        (16 ≤ n.secondNumerator ∧ n.secondDenominator = 0 ∧ n.finalSource = 1) := by
      have ho1 := pr.originY1 rfl
      rcases hg1_split with h0 | h16
      · exact Or.inl ⟨h0, by rw [ho1, if_neg (by omega)]⟩
      · exact Or.inr ⟨h16, hcop.resolve_left (by omega), by rw [ho1, if_pos (by omega)]⟩
    have hres : 0 ≤ n.leading + n.finalSource + 4 * (n.determinant + n.firstDirection - n.secondNumerator) := by
      have hr := pr.high_resultant rfl (by simp); rw [pr.S_eq] at hr; omega
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit] at den hcomb_split hwz' hqt' hpb_soft ⊢
    have h := EF6421Local6419.ef6421_highexc n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
      n.firstDenominator n.secondDenominator n.crossOrder n.crossPolynomial n.effectivePole
      n.initialSource n.finalSource n.secondCoefficient n.wronskianOrder n.determinant
      n.determinantRoot n.shiftedLoss n.firstDirection n.firstCompanion n.terminalDenominator
      n.halfPole (n.middlePayment 0) bb n.poleV (n.secondNumerator / 16) (n.secondDenominator / 16) (bb / 4)
      pr.leading_nonneg (by simpa [TerminalSiteKind.lowAllowance] using pr.middle_lower)
      (by simpa [TerminalSiteKind.lowAllowance] using pr.source_lower)
      pr.first_numerator_nonneg pr.first_denominator_nonneg pr.second_denominator_nonneg
      pr.cross_nonneg pr.cross_polynomial_nonneg pr.effective_pole_nonneg pr.effective_pole_cap
      hyy0 hyy1 pr.first_factor pr.second_factor pr.wronskian hep0 hep1
      (by simpa [TerminalSiteKind.lowAllowance] using pr.determinant_lower)
      (by simpa [TerminalSiteKind.lowAllowance] using hsc_jt pr)
      (by simpa [TerminalSiteKind.lowAllowance] using hpe_jt pr)
      (by simpa [TerminalSiteKind.lowAllowance] using pr.middle_plane)
      (by simpa using hpb_soft)
      pr.cross_formula (hcr_jt pr) pr.phi_eq pr.det_eq pr.loss pr.D_eq hres hpv pos hg1m hzdm hbbm
      (by linarith only [den]) (by rcases hcomb_split with ⟨a, b⟩ | ⟨a, b⟩ <;> [exact Or.inl ⟨a, by linarith only [b]⟩; exact Or.inr ⟨a, by linarith only [b]⟩])
      (by linarith only [hwz']) (by rcases hqt' with a | a <;> [exact Or.inl (by linarith only [a]); exact Or.inr (by linarith only [a])])
      hg1c
    linarith only [h]
  | three =>
    have hg1c : (n.secondNumerator = 0 ∧ n.finalSource = 0) ∨
        (16 ≤ n.secondNumerator ∧ n.secondDenominator = 0 ∧ n.finalSource = 1) := by
      have ho1 := pr.originY1 rfl
      rcases hg1_split with h0 | h16
      · exact Or.inl ⟨h0, by rw [ho1, if_neg (by omega)]⟩
      · exact Or.inr ⟨h16, hcop.resolve_left (by omega), by rw [ho1, if_pos (by omega)]⟩
    have hres : 18 ≤ n.leading + n.finalSource + 4 * (n.determinant + n.firstDirection - n.secondNumerator) := by
      have hr := pr.three_resultant rfl; rw [pr.S_eq] at hr; omega
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit] at den hcomb_split hwz' hqt' hpb_soft ⊢
    have h := EF6421Local6419.ef6421_three n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
      n.firstDenominator n.secondDenominator n.crossOrder n.crossPolynomial n.effectivePole
      n.initialSource n.finalSource n.secondCoefficient n.wronskianOrder n.determinant
      n.determinantRoot n.shiftedLoss n.firstDirection n.firstCompanion n.terminalDenominator
      n.halfPole (n.middlePayment 0) bb n.poleV
      (pr.three_leading rfl) (pr.three_middle rfl)
      (by simpa [TerminalSiteKind.lowAllowance] using pr.source_lower)
      pr.first_numerator_nonneg pr.first_denominator_nonneg pr.second_denominator_nonneg
      pr.cross_nonneg pr.cross_polynomial_nonneg pr.effective_pole_nonneg
      (by have := pr.three_effective_pole_cap rfl; omega)
      hyy0 hyy1 pr.first_factor pr.second_factor pr.wronskian hep0 hep1
      (h3 rfl)
      (by simpa [TerminalSiteKind.lowAllowance] using hsc_jt pr)
      (by simpa [TerminalSiteKind.lowAllowance] using hpe_jt pr)
      (by simpa [TerminalSiteKind.lowAllowance] using pr.middle_plane)
      (by simpa using hpb_soft)
      pr.cross_formula (hcr_jt pr) pr.phi_eq pr.det_eq pr.loss pr.D_eq hres hpv pos
      (by linarith only [den]) (by rcases hcomb_split with ⟨a, b⟩ | ⟨a, b⟩ <;> [exact Or.inl ⟨a, by linarith only [b]⟩; exact Or.inr ⟨a, by linarith only [b]⟩])
      (by linarith only [hwz']) (by rcases hqt' with a | a <;> [exact Or.inl (by linarith only [a]); exact Or.inr (by linarith only [a])])
      hg1c
    linarith only [h]
  | one | zero =>
    have hg1c : (n.secondNumerator = 0 ∧ n.finalSource = 0) ∨
        (16 ≤ n.secondNumerator ∧ n.secondDenominator = 0 ∧ n.finalSource = 1) := by
      have ho1 := pr.originY1 rfl
      rcases hg1_split with h0 | h16
      · exact Or.inl ⟨h0, by rw [ho1, if_neg (by omega)]⟩
      · exact Or.inr ⟨h16, hcop.resolve_left (by omega), by rw [ho1, if_pos (by omega)]⟩
    have hres : -11 ≤ n.leading + n.finalSource + 4 * (n.determinant + n.firstDirection - n.secondNumerator) := by
      first
      | (have hr := pr.one_resultant rfl; rw [pr.S_eq] at hr; omega)
      | (have hr := pr.zero_resultant rfl; rw [pr.S_eq] at hr; omega)
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.bandOne, TerminalSiteKind.threeCredit] at den hcomb_split hwz' hqt' hpb_soft ⊢
    have h := EF6421Local6419.ef6421_low n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
      n.firstDenominator n.secondDenominator n.crossOrder n.crossPolynomial n.effectivePole
      n.initialSource n.finalSource n.secondCoefficient n.wronskianOrder n.determinant
      n.determinantRoot n.shiftedLoss n.firstDirection n.firstCompanion n.terminalDenominator
      n.halfPole (n.middlePayment 1) bb n.poleV
      pr.leading_nonneg (by simpa [TerminalSiteKind.lowAllowance] using pr.middle_lower)
      (by simpa [TerminalSiteKind.lowAllowance] using pr.source_lower)
      pr.first_numerator_nonneg pr.first_denominator_nonneg pr.second_denominator_nonneg
      pr.cross_nonneg pr.cross_polynomial_nonneg pr.effective_pole_nonneg pr.effective_pole_cap
      hyy0 hyy1 pr.first_factor pr.second_factor pr.wronskian hep0 hep1
      (by simpa [TerminalSiteKind.lowAllowance] using pr.determinant_lower)
      (by simpa [TerminalSiteKind.lowAllowance] using hsc_jt pr)
      (by simpa [TerminalSiteKind.lowAllowance] using hpe_jt pr)
      (by simpa [TerminalSiteKind.lowAllowance] using pr.middle_plane)
      (by rcases hpb_soft with ⟨a, b⟩ | ⟨a, b, c⟩ <;> [exact Or.inl ⟨by omega, b⟩; exact Or.inr ⟨by omega, by omega, by omega⟩])
      pr.cross_formula (hcr_jt pr) pr.phi_eq pr.det_eq pr.loss pr.D_eq hres hpv pos
      (by linarith only [den]) (by rcases hcomb_split with ⟨a, b⟩ | ⟨a, b⟩ <;> [exact Or.inl ⟨a, by linarith only [b]⟩; exact Or.inr ⟨a, by linarith only [b]⟩])
      (by linarith only [hwz']) (by rcases hqt' with a | a <;> [exact Or.inl (by linarith only [a]); exact Or.inr (by linarith only [a])])
      hg1c
    linarith only [h]

/-! ### Part 4: Global Sums & Unconditional `TerminalComparisonRows` Exclusions (`Native` + `Joint`) -/

section GlobalClosure

variable {D : KerD45Data} {s : KerD45Syzygy D} {p q r : K[X]} {R T : E}
variable {A : NativeAlphaData s p q R T}
variable {B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}

private theorem line100_mass_eq_jt (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (r : K[X]) (bn : D.gj 1 ≠ 0) (qn : q ≠ 0) (p0 : s.P0 ≠ 0)
    (q2 : q ^ 2 = (D.gj 2 * D.gj 1).derivative) (r2 : r ^ 2 = (D.gj 1 * D.gj 0).derivative)
    (width : D.W_F + 1 - 5 * wY + 2 * (D.n0 + D.n1) < 433774)
    (data : A.TerminalData B r) :
    4 * (B.den.natDegree : ℚ) + (spatialDegree (A.terminalY B) : ℚ) =
      terminalCoordinates A B r 15 + 2 * terminalCoordinates A B r 18 - 4 * terminalCoordinates A B r 19 := by
  have coords := native_terminal_high_degrees data bn qn p0 q2 r2 width
  have YD := coords.degree_Y
  have eq := congrArg spatialDegree B.odd_eq
  have dn := nz_jt _ B.den_ne
  rw [spatialDegree_mul B.next_ne (pow_ne_zero _ dn), spatialDegree_pow dn, spatialDegree_algebraMap] at eq
  have eqQ : (terminalCoordinates A B r 18 : ℚ) = terminalCoordinates A B r 19 + 2 * (B.den.natDegree : ℚ) := by
    change (spatialDegree (rationalOdd A.layer.next) : ℚ) = (spatialDegree B.next : ℚ) + 2 * (B.den.natDegree : ℚ)
    exact_mod_cast eq
  change (spatialDegree (A.terminalY B) : ℚ) =
    terminalCoordinates A B r 15 - 2 * terminalCoordinates A B r 19 at YD
  linarith only [YD, eqQ]

private theorem rootMass_tight_jt (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (j : ℕ) (J e : K[X]) (Jn : J ≠ 0) (en : e ≠ 0) (df : (J * e).derivative ≠ 0)
    (gPow : A.secondG B = J ^ (2 ^ j)) (dPow : B.den = e ^ (2 ^ j)) (places : Finset L) :
    4 * (∑ x ∈ places, terminalDerivativeCharge j J x) ≤
      4 * (B.den.natDegree : ℤ) + spatialDegree (A.terminalY B) := by
  have yn : spatialDegree (A.terminalY B) = (alphaY (C A.eta) B.num B.den).natDegree :=
    spatialDegree_algebraMap _
  have charge := A.second_ratio_even_root_cap_tight B j J e Jn en df gPow dPow places
  rw [yn]
  unfold terminalDerivativeCharge
  rw [← Finset.mul_sum, ← mul_assoc]
  exact charge

theorem native_terminal_ts311_global_6419
    (data : A.TerminalData B r) (p0 : s.P0 ≠ 0) (bn : D.gj 1 ≠ 0) (qn : q ≠ 0)
    (p2 : p ^ 2 = (D.gj 2 * D.gj 0).derivative)
    (q2 : q ^ 2 = (D.gj 2 * D.gj 1).derivative) (r2 : r ^ 2 = (D.gj 1 * D.gj 0).derivative)
    (Tn : T ≠ 0) (norm : (D.f1.map planeMap).eval (planeValue s) / planeMap (D.gj 2) =
      (planeMap Ndom) ^ 3 * R ^ 4 + (planeMap Ndom) ^ 4 * T ^ 4)
    (width : D.W_F + 1 - 5 * wY + 2 * (D.n0 + D.n1) < 433774)
    (cap : ∀ i, D.k i ≤ 3)
    (primitive : ∀ i, D.f0.map (evalRingHom (BinaryIRSProfile.domain i)) ≠ 0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i)) ≠ 0)
    (J e : K[X]) (Jn : J ≠ 0) (en : e ≠ 0) (df : (J * e).derivative ≠ 0)
    (gPow : A.secondG B = J ^ (2 ^ 3)) (dPow : B.den = e ^ (2 ^ 3)) :
    let x := terminalCoordinates A B r
    24 * (524288 - x 14) + 8 * x 18 ≤
      44 * x 17 + 26 * x 15 + 4 * (-12 * x 6 + 16 * x 5 + 16 * x 4) := by
  let g := planeMap (A.secondG B)
  let v := A.terminalD B
  let y := A.terminalY B
  let places := terminalSupport (ext g) ∪ (terminalSupport (ext R) ∪
    (terminalSupport (ext v) ∪ (terminalSupport (ext y) ∪ alphaThreeSites D)))
  have hg : terminalSupport (ext g) ⊆ places := Finset.subset_union_left
  have hr : terminalSupport (ext R) ⊆ places := Finset.subset_union_left.trans Finset.subset_union_right
  have hv : terminalSupport (ext v) ⊆ places :=
    Finset.subset_union_left.trans (Finset.subset_union_right.trans Finset.subset_union_right)
  have hy : terminalSupport (ext y) ⊆ places :=
    Finset.subset_union_left.trans (Finset.subset_union_right.trans (Finset.subset_union_right.trans Finset.subset_union_right))
  have ht : alphaThreeSites D ⊆ places :=
    Finset.subset_union_right.trans (Finset.subset_union_right.trans (Finset.subset_union_right.trans Finset.subset_union_right))
  have rootMass := rootMass_tight_jt A B 3 J e Jn en df gPow dPow places
  have hlow := sum_allowance_le D places
  have htri := sum_three_credit D cap places ht
  have hpt (x : L) (_ : x ∈ places) :
      6 * (ord x (ext g) - ord x (ext R)) ≤
        22 * ord x (ext v) + 6 * ord x (ext y) + 2 * terminalDerivativeCharge 3 J x +
        16 * squarePolarAllowance D x - 12 * alphaThreeCredit D x := by
    obtain ⟨kind, atSite⟩ := exists_terminalSiteAt D cap x
    obtain ⟨m, pr, h3⟩ := data.point_rows_with_credit p0 bn qn p2 q2 r2 Tn norm width cap primitive x atSite
    have hv' := atSite.site_values
    have nc := terminal_power_order 3 J Jn x
    dsimp only at nc
    rw [← gPow] at nc
    have hmult : (data.pointNumbers x m).secondNumerator % 8 = 0 := by
      have t := terminal_power_multiple 3 3 le_rfl J Jn x
      change ord x (ext (planeMap (A.secondG B))) % 8 = 0
      rwa [← gPow] at t
    have hloc := terminalPointRows_ts311 pr h3 (terminalDerivativeCharge 3 J x) nc.2.2.2.1 nc.2.2.2.2.1 hmult
    rw [← hv'.2.1, ← hv'.2.2] at hloc
    exact hloc
  have hsum := Finset.sum_le_sum hpt
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    terminal_sum_degree (ext g) places hg, terminal_sum_degree (ext R) places hr,
    terminal_sum_degree (ext v) places hv, terminal_sum_degree (ext y) places hy, htri] at hsum
  have gn : g ≠ 0 := nz_jt _ data.secondG_ne
  have Rn : R ≠ 0 := data.R_eq.symm ▸ mul_ne_zero (nz_jt _ data.secondG_ne) data.direction_ne
  rw [spatialDegree_extend _ _ gn, spatialDegree_extend _ _ Rn,
    spatialDegree_extend _ _ data.den_ne, spatialDegree_extend _ _ (A.terminalY_ne B)] at hsum
  have bnd : 24 * (spatialDegree g - spatialDegree R) ≤
      88 * spatialDegree v + 24 * spatialDegree y +
      2 * (4 * (B.den.natDegree : ℤ) + spatialDegree y) +
      4 * (-12 * (D.n3 : ℤ) + 16 * (D.n1 : ℤ) + 16 * (D.n0 : ℤ)) := by
    push_cast at hlow
    linarith only [hsum, rootMass, hlow]
  have hb := Int.cast_le (R := ℚ).mpr bnd
  push_cast at hb
  have coords := native_terminal_high_degrees data bn qn p0 q2 r2 width
  have hG := coords.degree_G
  have V := coords.degree_D
  have YD := coords.degree_Y
  have M := line100_mass_eq_jt A B r bn qn p0 q2 r2 width data
  dsimp only
  change (spatialDegree g : ℚ) = _ at hG
  change (spatialDegree v : ℚ) = _ at V
  change (spatialDegree y : ℚ) = _ at YD
  have hR : terminalCoordinates A B r 14 = (spatialDegree R : ℚ) := rfl
  have hn0 : terminalCoordinates A B r 4 = (D.n0 : ℚ) := rfl
  have hn1 : terminalCoordinates A B r 5 = (D.n1 : ℚ) := rfl
  have hn3 : terminalCoordinates A B r 6 = (D.n3 : ℚ) := rfl
  linarith only [hb, hG, V, YD, M, hR, hn0, hn1, hn3]


theorem TerminalComparisonRows.exclude_tsmall_311_6419 {x : ℕ → ℚ}
    (z : TerminalComparisonRows x)
    (hTsA : 24 * (1048576 + x 13 - x 11 - x 10) ≤
      18 * x 17 + 14 * x 15 + 4 * x 18 - 14 * x 19 + 4 * (-36 * x 6 + 24 * x 5 + 33 * x 4))
    (hG8 : 32 * (524288 - x 14) + 10 * x 18 ≤
      8 * x 10 + 44 * x 17 + 27 * x 15 + 4 * (-20 * x 6 + 18 * x 5 + 22 * x 4))
    (h311 : 24 * (524288 - x 14) + 8 * x 18 ≤
      44 * x 17 + 26 * x 15 + 4 * (-12 * x 6 + 16 * x 5 + 16 * x 4)) : False := by
  have b0 := z.base0; have b1 := z.base1; have b2 := z.base2; have b3 := z.base3
  have b4 := z.base4; have b5 := z.base5; have b6 := z.base6; have b7 := z.base7
  have b8 := z.base8; have b9 := z.base9; have b10 := z.base10; have b11 := z.base11
  have b12 := z.base12; have b13 := z.base13; have b14 := z.base14; have b15 := z.base15
  have b16 := z.base16; have b17 := z.base17; have bdy := z.dyNonneg; have hrlo := z.rlo3
  unfold terminalSmall.Predicate0 at b0; unfold terminalSmall.Predicate1 at b1
  unfold terminalSmall.Predicate2 at b2; unfold terminalSmall.Predicate3 at b3
  unfold terminalSmall.Predicate4 at b4; unfold terminalSmall.Predicate5 at b5
  unfold terminalSmall.Predicate6 at b6; unfold terminalSmall.Predicate7 at b7
  unfold terminalSmall.Predicate8 at b8; unfold terminalSmall.Predicate9 at b9
  unfold terminalSmall.Predicate10 at b10; unfold terminalSmall.Predicate11 at b11
  unfold terminalSmall.Predicate12 at b12; unfold terminalSmall.Predicate13 at b13
  unfold terminalSmall.Predicate14 at b14; unfold terminalSmall.Predicate15 at b15
  unfold terminalSmall.Predicate16 at b16; unfold terminalSmall.Predicate17 at b17
  unfold terminalSmall.Predicate31 at bdy
  have hh16 := easyFourthCuts6412.h16_total_envelope_6419 z
  have hfp := z.first; have hsh := z.shifted; have hpo := z.polar
  unfold terminalSmall.FirstPlaneUpper terminalSmall.Predicate20 terminalSmall.Predicate24 at hfp
  unfold terminalSmall.ShiftedUpper terminalSmall.Predicate32 terminalSmall.Predicate33 at hsh
  unfold terminalSmall.PolarUpper terminalSmall.Predicate34 terminalSmall.Predicate35 at hpo
  rcases z.scope with ⟨w0, hi, hc, np, _⟩ | ⟨gate, fit, hi, lo, jp⟩
  · rcases np with p | p | p | p | p | p
    · unfold flatWronskianNative6412.Predicate13 at p
      linarith only [b0, b1, b2, b3, b4, b5, b6, b7, w0, hi, hc, p]
    · unfold flatWronskianNative6412.Predicate18 at p
      linarith only [b0, b1, b2, b3, b4, b5, b6, b7, w0, hi, hc, p]
    · unfold flatWronskianNative6412.Predicate19 at p
      rcases hfp with fp | fp <;> rcases hsh with sh | sh <;> rcases hpo with po | po <;>
        linarith only [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, bdy, hrlo, w0, hi, hc, hTsA, hG8, h311, hh16, fp, sh, po, p]
    · unfold flatWronskianNative6412.Predicate20 at p
      rcases hfp with fp | fp <;> rcases hsh with sh | sh <;> rcases hpo with po | po <;>
        linarith only [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, bdy, hrlo, w0, hi, hc, hTsA, hG8, h311, hh16, fp, sh, po, p]
    · unfold flatWronskianNative6412.Predicate21 at p
      rcases hfp with fp | fp <;> rcases hsh with sh | sh <;> rcases hpo with po | po <;>
        linarith only [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, bdy, hrlo, w0, hi, hc, hTsA, hG8, h311, hh16, fp, sh, po, p]
    · unfold flatWronskianNative6412.Predicate22 at p
      rcases hfp with fp | fp <;> rcases hsh with sh | sh <;> rcases hpo with po | po <;>
        linarith only [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, bdy, hrlo, w0, hi, hc, hTsA, hG8, h311, hh16, fp, sh, po, p]
  · rcases jp with p | p | p | p | p | p
    · unfold flatWronskianJoint6412.Predicate13 at p
      linarith only [b0, b1, b2, b3, b4, b5, b6, b7, gate, fit, hi, lo, p]
    · unfold flatWronskianJoint6412.Predicate18 at p
      linarith only [b0, b1, b2, b3, b4, b5, b6, b7, gate, fit, hi, lo, p]
    · unfold flatWronskianJoint6412.Predicate19 at p
      rcases hfp with fp | fp <;> rcases hsh with sh | sh <;> rcases hpo with po | po <;>
        linarith only [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, bdy, hrlo, gate, fit, hi, lo, hTsA, hG8, h311, hh16, fp, sh, po, p]
    · unfold flatWronskianJoint6412.Predicate20 at p
      rcases hfp with fp | fp <;> rcases hsh with sh | sh <;> rcases hpo with po | po <;>
        linarith only [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, bdy, hrlo, gate, fit, hi, lo, hTsA, hG8, h311, hh16, fp, sh, po, p]
    · unfold flatWronskianJoint6412.Predicate21 at p
      rcases hfp with fp | fp <;> rcases hsh with sh | sh <;> rcases hpo with po | po <;>
        linarith only [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, bdy, hrlo, gate, fit, hi, lo, hTsA, hG8, h311, hh16, fp, sh, po, p]
    · unfold flatWronskianJoint6412.Predicate22 at p
      rcases hfp with fp | fp <;> rcases hsh with sh | sh <;> rcases hpo with po | po <;>
        linarith only [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, bdy, hrlo, gate, fit, hi, lo, hTsA, hG8, h311, hh16, fp, sh, po, p]

private theorem cover_orders_jt (w t : ℤ) :
    w ≤ (4 * adaptiveFourthNumber w t : ℕ) + 3 ∧ t ≤ (4 * adaptiveFourthNumber w t : ℕ) + 3 := by
  unfold adaptiveFourthNumber
  split_ifs <;> omega

private theorem degree_of_terminal_clearing_jt {F : Type*} [Field F]
    (v f y : FractionRing F[X]) (c : F[X])
    (vn : v ≠ 0) (fn : f ≠ 0) (yn : y ≠ 0) (cn : c ≠ 0) :
    spatialDegree (v * f * y * (algebraMap F[X] (FractionRing F[X]) c) ^ 4) =
      spatialDegree v + spatialDegree f + spatialDegree y + 4 * (c.natDegree : ℤ) := by
  have n : algebraMap F[X] (FractionRing F[X]) c ≠ 0 :=
    (_root_.map_ne_zero_iff _ (IsFractionRing.injective F[X] (FractionRing F[X]))).mpr cn
  rw [spatialDegree_mul (mul_ne_zero (mul_ne_zero vn fn) yn) (pow_ne_zero 4 n),
    spatialDegree_mul (mul_ne_zero vn fn) yn, spatialDegree_mul vn fn,
    spatialDegree_pow n, spatialDegree_algebraMap] <;> rfl

theorem TerminalComparisonRows.exclude_ef6421_joint_6419 {x : ℕ → ℚ}
    (z : TerminalComparisonRows x)
    (hJoint : 3 * x 1 + 4 * x 3 ≤ 1048575 ∧ 5513704 - x 2 ≤ 4 * x 4 + 2 * x 5 - 2 * x 6 ∧
      x 2 ≤ 5535838 ∧ 5397001 ≤ x 2 ∧ flatWronskianJoint6412.PriceFailure x)
    (oddCap : 2 * x 18 + 1 ≤ x 15)
    (sLower : 4 * x 6 - 2 * x 5 - 3 * x 4 ≤ x 10 + x 14 - (524288 + (x 18 - x 19) / 2))
    (hEF : 20 * 524288 + 7 * x 18 + 8 ≤
      13 * x 17 + 10 * x 15 + 12 * x 14 + 12 * x 10 - 40 * x 6 + 66 * x 5 + 66 * x 4)
    (cut81 : easyFourthCuts6412.AdaptiveCut81 x) : False := by
  have b0 := z.base0; have b1 := z.base1; have b2 := z.base2; have b3 := z.base3
  have b4 := z.base4; have b5 := z.base5; have b6 := z.base6; have b7 := z.base7
  have b8 := z.base8; have b9 := z.base9; have b10 := z.base10; have b11 := z.base11
  have b12 := z.base12; have b13 := z.base13; have b14 := z.base14; have b15 := z.base15
  have b16 := z.base16; have b17 := z.base17; have bdy := z.dyNonneg; have hrlo := z.rlo3
  unfold terminalSmall.Predicate0 at b0; unfold terminalSmall.Predicate1 at b1
  unfold terminalSmall.Predicate2 at b2; unfold terminalSmall.Predicate3 at b3
  unfold terminalSmall.Predicate4 at b4; unfold terminalSmall.Predicate5 at b5
  unfold terminalSmall.Predicate6 at b6; unfold terminalSmall.Predicate7 at b7
  unfold terminalSmall.Predicate8 at b8; unfold terminalSmall.Predicate9 at b9
  unfold terminalSmall.Predicate10 at b10; unfold terminalSmall.Predicate11 at b11
  unfold terminalSmall.Predicate12 at b12; unfold terminalSmall.Predicate13 at b13
  unfold terminalSmall.Predicate14 at b14; unfold terminalSmall.Predicate15 at b15
  unfold terminalSmall.Predicate16 at b16; unfold terminalSmall.Predicate17 at b17
  unfold terminalSmall.Predicate31 at bdy
  unfold easyFourthCuts6412.AdaptiveCut81 at cut81
  have hh16 := easyFourthCuts6412.h16_total_envelope_6419 z
  have hfp := z.first; have hsh := z.shifted; have hpo := z.polar
  unfold terminalSmall.FirstPlaneUpper terminalSmall.Predicate20 terminalSmall.Predicate24 at hfp
  unfold terminalSmall.ShiftedUpper terminalSmall.Predicate32 terminalSmall.Predicate33 at hsh
  unfold terminalSmall.PolarUpper terminalSmall.Predicate34 terminalSmall.Predicate35 at hpo
  obtain ⟨gate, fit, hi, lo, jp⟩ := hJoint
  rcases jp with p | p | p | p | p | p
  · unfold flatWronskianJoint6412.Predicate13 at p
    linarith only [b0, b1, b2, b3, b4, b5, b6, b7, gate, fit, hi, lo, p]
  · unfold flatWronskianJoint6412.Predicate18 at p
    linarith only [b0, b1, b2, b3, b4, b5, b6, b7, gate, fit, hi, lo, p]
  · unfold flatWronskianJoint6412.Predicate19 at p
    rcases hfp with fp | fp <;> rcases hsh with sh | sh <;> rcases hpo with po | po <;>
      linarith only [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, bdy, hrlo, gate, fit, hi, lo, oddCap, sLower, hEF, cut81, hh16, fp, sh, po, p]
  · unfold flatWronskianJoint6412.Predicate20 at p
    rcases hfp with fp | fp <;> rcases hsh with sh | sh <;> rcases hpo with po | po <;>
      linarith only [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, bdy, hrlo, gate, fit, hi, lo, oddCap, sLower, hEF, cut81, hh16, fp, sh, po, p]
  · unfold flatWronskianJoint6412.Predicate21 at p
    rcases hfp with fp | fp <;> rcases hsh with sh | sh <;> rcases hpo with po | po <;>
      linarith only [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, bdy, hrlo, gate, fit, hi, lo, oddCap, sLower, hEF, cut81, hh16, fp, sh, po, p]
  · unfold flatWronskianJoint6412.Predicate22 at p
    rcases hfp with fp | fp <;> rcases hsh with sh | sh <;> rcases hpo with po | po <;>
      linarith only [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, bdy, hrlo, gate, fit, hi, lo, oddCap, sLower, hEF, cut81, hh16, fp, sh, po, p]

theorem native_terminal_easy_fourth_6421_joint_6419
    (data : A.TerminalData B r)
    (rows : TerminalComparisonRows (terminalCoordinates A B r))
    (hJoint : 3 * terminalCoordinates A B r 1 + 4 * terminalCoordinates A B r 3 ≤ 1048575 ∧
      5513704 - terminalCoordinates A B r 2 ≤ 4 * terminalCoordinates A B r 4 +
        2 * terminalCoordinates A B r 5 - 2 * terminalCoordinates A B r 6 ∧
      terminalCoordinates A B r 2 ≤ 5535838 ∧ 5397001 ≤ terminalCoordinates A B r 2 ∧
      flatWronskianJoint6412.PriceFailure (terminalCoordinates A B r))
    (p0 : s.P0 ≠ 0) (bn : D.gj 1 ≠ 0) (qn : q ≠ 0)
    (p2 : p ^ 2 = (D.gj 2 * D.gj 0).derivative)
    (q2 : q ^ 2 = (D.gj 2 * D.gj 1).derivative) (r2 : r ^ 2 = (D.gj 1 * D.gj 0).derivative)
    (Tn : T ≠ 0)
    (norm : (D.f1.map planeMap).eval (planeValue s) / planeMap (D.gj 2) =
      (planeMap Ndom) ^ 3 * R ^ 4 + (planeMap Ndom) ^ 4 * T ^ 4)
    (width : D.W_F + 1 - 5 * wY + 2 * (D.n0 + D.n1) < 433774)
    (cap : ∀ i, D.k i ≤ 3)
    (primitive : ∀ i, D.f0.map (evalRingHom (BinaryIRSProfile.domain i)) ≠ 0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i)) ≠ 0)
    (j : ℕ) (level : 4 ≤ j) (J e : K[X]) (Jn : J ≠ 0)
    (gn : A.secondG B = J ^ (2 ^ j)) (en : B.den = e ^ (2 ^ j))
    (localRows : TerminalFourthPlaceRows data) :
    ∃ C₄ : EL, C₄ ^ 4 = ext (A.terminalV B) * ext data.S * ext (A.terminalY B) := by
  let v := ext (A.terminalV B)
  let u := ext (A.terminalD B)
  let y := ext (A.terminalY B)
  let g := ext (planeMap (A.secondG B))
  let rV := ext R
  let xden := ext (planeMap B.den)
  let ddet := ext (nativeDeterminantValue p q r)
  let w := terminalFourthCleared data
  let sites := terminalSupport v ∪ terminalSupport u ∪ terminalSupport y ∪
    terminalSupport g ∪ terminalSupport rV ∪ terminalSupport xden ∪ terminalSupport ddet ∪
    terminalSupport w ∪ alphaThreeSites D ∪ orderOneSites D
  have sv : terminalSupport v ⊆ sites := by
    intro z hz; simp only [sites, Finset.mem_union]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hz))))))))
  have su : terminalSupport u ⊆ sites := by
    intro z hz; simp only [sites, Finset.mem_union]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hz))))))))
  have sy : terminalSupport y ⊆ sites := by
    intro z hz; simp only [sites, Finset.mem_union]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hz)))))))
  have sg : terminalSupport g ⊆ sites := by
    intro z hz; simp only [sites, Finset.mem_union]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hz))))))
  have sr : terminalSupport rV ⊆ sites := by
    intro z hz; simp only [sites, Finset.mem_union]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hz)))))
  have sx : terminalSupport xden ⊆ sites := by
    intro z hz; simp only [sites, Finset.mem_union]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hz))))
  have sk : terminalSupport ddet ⊆ sites := by
    intro z hz; simp only [sites, Finset.mem_union]; exact Or.inl (Or.inl (Or.inl (Or.inr hz)))
  have st : alphaThreeSites D ⊆ sites := by
    intro z hz; simp only [sites, Finset.mem_union]; exact Or.inl (Or.inr hz)
  have so : orderOneSites D ⊆ sites := by
    intro z hz; simp only [sites, Finset.mem_union]; exact Or.inr hz
  have hpt (z : L) (_ : z ∈ sites) :
      6 * ord z g + 16 * max 0 (-ord z v) ≤
        21 * ord z u + ord z y + 3 * ord z xden + 2 * ord z rV +
        4 * ((4 * adaptiveFourthNumber (ord z w) (terminalContactOrder data z) : ℕ) : ℤ) +
        17 * squarePolarAllowance D z - 20 * alphaThreeCredit D z := by
    obtain ⟨kind, atSite⟩ := exists_terminalSiteAt D cap z
    obtain ⟨m, pr, hcredit⟩ := data.point_rows_with_credit p0 bn qn p2 q2 r2 Tn norm width cap primitive z atSite
    let n := data.pointNumbers z m
    have g16 : n.secondNumerator % 16 = 0 := by
      have t := terminal_power_multiple j 4 level J Jn z
      change ord z (ext (planeMap (A.secondG B))) % 16 = 0
      rwa [← gn] at t
    have d16 : n.secondDenominator % 16 = 0 := by
      have t := terminal_power_multiple j 4 level e (fun h => B.den_ne (by rw [en, h, zero_pow (by positivity)])) z
      change ord z (ext (planeMap B.den)) % 16 = 0
      rwa [← en] at t
    have hv := atSite.site_values
    have one : orderOneCredit D z = kind.bandOne := by
      cases atSite with
      | exterior away =>
        have h1 : orderOneCredit D z = 0 := by
          unfold orderOneCredit; rw [if_neg]; intro h
          obtain ⟨j, _, hx⟩ := Finset.mem_map.mp h; exact away ⟨j, hx.symm⟩
        exact h1
      | high j jj eq _ =>
        have h1 : orderOneCredit D z = 0 := by
          unfold orderOneCredit; rw [if_neg]; intro h
          obtain ⟨i, hi, hx⟩ := Finset.mem_map.mp h
          have ij := BinaryIRSProfile.domain.injective ((algebraMap K L).injective (hx.trans jj))
          have hki := (Finset.mem_filter.mp hi).2; rw [ij, eq] at hki; omega
        exact h1
      | exception j jj ex =>
        have h1 : orderOneCredit D z = 0 := by
          unfold orderOneCredit; rw [if_neg]; intro h
          obtain ⟨i, hi, hx⟩ := Finset.mem_map.mp h
          have ij := BinaryIRSProfile.domain.injective ((algebraMap K L).injective (hx.trans jj))
          have hki := (Finset.mem_filter.mp hi).2; have hkj := ex.1; rw [ij] at hki; omega
        exact h1
      | three j jj eq =>
        have h1 : orderOneCredit D z = 0 := by
          unfold orderOneCredit; rw [if_neg]; intro h
          obtain ⟨i, hi, hx⟩ := Finset.mem_map.mp h
          have ij := BinaryIRSProfile.domain.injective ((algebraMap K L).injective (hx.trans jj))
          have hki := (Finset.mem_filter.mp hi).2; rw [ij, eq] at hki; omega
        exact h1
      | one j jj eq =>
        have h1 : orderOneCredit D z = 1 := by
          unfold orderOneCredit; rw [if_pos]
          exact Finset.mem_map.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, eq⟩, jj.symm⟩
        exact h1
      | zero j jj eq =>
        have h1 : orderOneCredit D z = 0 := by
          unfold orderOneCredit; rw [if_neg]; intro h
          obtain ⟨i, hi, hx⟩ := Finset.mem_map.mp h
          have ij := BinaryIRSProfile.domain.injective ((algebraMap K L).injective (hx.trans jj))
          have hki := (Finset.mem_filter.mp hi).2; rw [ij, eq] at hki; omega
        exact h1
    have un := native_shifted_quotient_nonzero s p0 q r q2 r2
    have cost := terminalCost_order s p q r un data.det_ne z
    have er := data.fourth_error_orders z
    have contact : terminalContactOrder data z = n.bandContact kind := by
      unfold terminalContactOrder TerminalPointNumbers.bandContact
      rw [er.1, er.2, hv.2.1]; rfl
    have block :
        ((4 * (if 0 < terminalExcess A B z then (terminalContactOrder data z).toNat / 4 else 0) : ℕ) : ℤ) = n.bandBlock kind := by
      unfold TerminalPointNumbers.bandBlock
      change ((4 * (if 0 < n.secondNumerator - 3 * n.terminalDenominator then
        (terminalContactOrder data z).toNat / 4 else 0) : ℕ) : ℤ) = _
      rw [contact]; split_ifs <;> omega
    have hd := localRows.denominator z
    have hc := localRows.combined z
    rw [cost, hv.2.1, one, hv.2.2] at hd
    rw [block, cost, hv.2.1, one, hv.2.2] at hc
    have den : n.bandDenominator kind := by
      unfold TerminalPointNumbers.bandDenominator TerminalPointNumbers.poleV
      dsimp only [n, NativeAlphaData.TerminalData.pointNumbers]
      linarith only [hd]
    have comb : n.bandCombined kind := by
      unfold TerminalPointNumbers.bandCombined TerminalPointNumbers.poleV
      dsimp only [n, NativeAlphaData.TerminalData.pointNumbers] at hc ⊢
      linarith only [hc]
    have wOrd : ord z w = adaptiveW6412 kind n := by
      have lift (q' : E) (qn' : q' ≠ 0) : ext q' ≠ 0 := (_root_.map_ne_zero ext).mpr qn'
      have vn := lift _ data.terminalV_ne
      have sn := lift _ data.S_ne
      have yn := lift _ (A.terminalY_ne B)
      have cn : algebraMap L[X] (FractionRing L[X]) (terminalFourthDenominator A B) ≠ 0 :=
        (_root_.map_ne_zero_iff _ (IsFractionRing.injective L[X] (FractionRing L[X]))).mpr terminalFourthDenominator_ne
      unfold w terminalFourthCleared
      rw [ord_mul z (mul_ne_zero (mul_ne_zero vn sn) yn) (pow_ne_zero 4 cn),
        ord_mul z (mul_ne_zero vn sn) yn, ord_mul z vn sn, ord_pow z cn, terminalFourthDenominator_ord, hv.2.1]
      unfold adaptiveW6412 TerminalPointNumbers.poleV
      change _ = 4 * max 0 (-ord z (ext (A.terminalV B))) + 4 * kind.lowAllowance +
        ord z (ext (A.terminalV B)) + ord z (ext data.S) + ord z (ext (A.terminalY B))
      ring
    have cov := cover_orders_jt (ord z w) (terminalContactOrder data z)
    have old : n.bandBlock kind ≤ ((4 * adaptiveFourthNumber (ord z w) (terminalContactOrder data z) : ℕ) : ℤ) := by
      rw [← block]
      unfold adaptiveFourthNumber
      split_ifs <;> omega
    have hloc := terminalPointRows_ef6421 pr hcredit g16 d16 den comb old (by positivity)
      (by push_cast; omega) (wOrd ▸ cov.1) (contact ▸ cov.2)
    rw [← hv.2.1, ← hv.2.2] at hloc
    exact hloc
  have hsum := Finset.sum_le_sum hpt
  have hlow := sum_allowance_le D sites
  have htri := sum_three_credit D cap sites st
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Nat.cast_sum,
    terminal_pole_mass v sites sv, terminal_sum_degree u sites su, terminal_sum_degree y sites sy,
    terminal_sum_degree g sites sg, terminal_sum_degree rV sites sr,
    terminal_sum_degree xden sites sx, htri] at hsum
  rw [show u = ext (A.terminalD B) by rfl, spatialDegree_extend _ _ data.den_ne,
    show g = ext (planeMap (A.secondG B)) by rfl, spatialDegree_extend _ _ (nz_jt _ data.secondG_ne),
    show y = ext (A.terminalY B) by rfl, spatialDegree_extend _ _ (A.terminalY_ne B),
    show xden = ext (planeMap B.den) by rfl, spatialDegree_extend _ _ (nz_jt _ B.den_ne), spatialDegree_algebraMap,
    show rV = ext R by rfl, spatialDegree_extend _ _ data.R_ne] at hsum
  let mass : ℤ := ((∑ z ∈ sites, 4 * adaptiveFourthNumber (ord z w) (terminalContactOrder data z) : ℕ) : ℤ)
  have hmass : 4 * ((∑ z ∈ sites, 4 * adaptiveFourthNumber (ord z w) (terminalContactOrder data z) : ℕ) : ℤ) = 4 * mass := rfl
  have hmass2 : ((4 * ∑ z ∈ sites, adaptiveFourthNumber (ord z w) (terminalContactOrder data z) : ℕ) : ℤ) = mass := by
    dsimp only [mass]; rw [← Finset.mul_sum]
  have hglobal : 6 * spatialDegree (planeMap (A.secondG B)) + 16 * ((ratModel v).denom.natDegree : ℤ) ≤
      21 * spatialDegree (A.terminalD B) + spatialDegree (A.terminalY B) + 3 * (B.den.natDegree : ℤ) +
      2 * spatialDegree R + 4 * mass +
      17 * (D.n0 : ℤ) + 17 * (D.n1 : ℤ) - 20 * (D.n3 : ℤ) := by
    push_cast at hlow
    simp only [spatialDegree_algebraMap] at hsum ⊢
    rw [hmass2] at hsum
    linarith only [hsum, hlow]
  have hpt81 (z : L) (_ : z ∈ sites) :
      22 * ord z g + 40 * max 0 (-ord z v) ≤
        64 * ord z u + 6 * ord z y + 5 * ord z xden + 4 * ord z ddet + 12 * ord z rV +
        10 * ((4 * adaptiveFourthNumber (ord z w) (terminalContactOrder data z) : ℕ) : ℤ) +
        (33 * squarePolarAllowance D z - 6 * orderOneCredit D z - 81 * alphaThreeCredit D z) := by
    have h := native_adaptive_point_rows6412 adaptive_point_arithmetic6412 data p0 bn qn p2 q2 r2 Tn norm
      width cap primitive j level J e Jn gn en localRows z
    dsimp only at h
    linarith only [h]
  have hsum81 := Finset.sum_le_sum hpt81
  have hone := sum_one_credit D sites so
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Nat.cast_sum,
    terminal_pole_mass v sites sv, terminal_sum_degree u sites su, terminal_sum_degree y sites sy,
    terminal_sum_degree g sites sg, terminal_sum_degree rV sites sr,
    terminal_sum_degree xden sites sx, terminal_sum_degree ddet sites sk, htri, hone] at hsum81
  rw [show u = ext (A.terminalD B) by rfl, spatialDegree_extend _ _ data.den_ne,
    show g = ext (planeMap (A.secondG B)) by rfl, spatialDegree_extend _ _ (nz_jt _ data.secondG_ne),
    show y = ext (A.terminalY B) by rfl, spatialDegree_extend _ _ (A.terminalY_ne B),
    show xden = ext (planeMap B.den) by rfl, spatialDegree_extend _ _ (nz_jt _ B.den_ne), spatialDegree_algebraMap,
    show ddet = ext (nativeDeterminantValue p q r) by rfl, spatialDegree_extend _ _ data.det_ne,
    show rV = ext R by rfl, spatialDegree_extend _ _ data.R_ne] at hsum81
  have hglobal81 : 22 * spatialDegree (planeMap (A.secondG B)) + 40 * ((ratModel v).denom.natDegree : ℤ) ≤
      64 * spatialDegree (A.terminalD B) + 6 * spatialDegree (A.terminalY B) + 5 * (B.den.natDegree : ℤ) +
      4 * spatialDegree (nativeDeterminantValue p q r) + 12 * spatialDegree R + 10 * mass -
      81 * (D.n3 : ℤ) + 27 * (D.n1 : ℤ) + 33 * (D.n0 : ℤ) := by
    push_cast at hlow
    simp only [spatialDegree_algebraMap] at hsum81 ⊢
    rw [hmass2] at hsum81
    linarith only [hsum81, hlow]
  have budget : spatialDegree w ≤ mass := by
    by_contra! bad
    have hgap : mass + 1 ≤ spatialDegree w := by omega
    have vn : v ≠ 0 := (_root_.map_ne_zero ext).mpr data.terminalV_ne
    have fn : ext data.S ≠ 0 := (_root_.map_ne_zero ext).mpr data.S_ne
    have yn : y ≠ 0 := (_root_.map_ne_zero ext).mpr (A.terminalY_ne B)
    have dw : spatialDegree w = spatialDegree v + spatialDegree (ext data.S) + spatialDegree y +
        4 * ((terminalFourthDenominator A B).natDegree : ℤ) :=
      degree_of_terminal_clearing_jt (F := L) v (ext data.S) y _ vn fn yn terminalFourthDenominator_ne
    rw [terminalFourthDenominator_degree,
      show v = ext (A.terminalV B) by rfl, spatialDegree_extend _ _ data.terminalV_ne,
      spatialDegree_extend _ _ data.S_ne,
      show y = ext (A.terminalY B) by rfl, spatialDegree_extend _ _ (A.terminalY_ne B)] at dw
    have hclr : spatialDegree w ≤ spatialDegree (A.terminalV B) +
        4 * ((ratModel v).denom.natDegree : ℤ) + spatialDegree data.S +
        spatialDegree (A.terminalY B) + 4 * ((D.n0 : ℤ) + (D.n1 : ℤ)) := by
      push_cast at dw; linarith only [dw]
    have hclrQ : (spatialDegree w : ℚ) ≤ (spatialDegree (A.terminalV B) : ℚ) +
        4 * (((ratModel v).denom.natDegree : ℤ) : ℚ) + (spatialDegree data.S : ℚ) +
        (spatialDegree (A.terminalY B) : ℚ) + 4 * ((D.n0 : ℚ) + (D.n1 : ℚ)) := by
      exact_mod_cast hclr
    have hgapQ : (mass : ℚ) + 1 ≤ (spatialDegree w : ℚ) := by exact_mod_cast hgap
    have hglobQ : 6 * (spatialDegree (planeMap (A.secondG B)) : ℚ) + 16 * (((ratModel v).denom.natDegree : ℤ) : ℚ) ≤
        21 * (spatialDegree (A.terminalD B) : ℚ) + (spatialDegree (A.terminalY B) : ℚ) +
        3 * (B.den.natDegree : ℚ) + 2 * (spatialDegree R : ℚ) + 4 * (mass : ℚ) +
        17 * (D.n0 : ℚ) + 17 * (D.n1 : ℚ) - 20 * (D.n3 : ℚ) := by
      have hq := Int.cast_le (R := ℚ).mpr hglobal
      push_cast at hq ⊢; linarith only [hq]
    have odd := congrArg spatialDegree B.odd_eq
    have ed := nz_jt _ B.den_ne
    rw [spatialDegree_mul B.next_ne (pow_ne_zero 2 ed), spatialDegree_pow ed, spatialDegree_algebraMap] at odd
    have denEq : (B.den.natDegree : ℚ) =
        (terminalCoordinates A B r 18 - terminalCoordinates A B r 19) / 2 := by
      change (B.den.natDegree : ℚ) = ((spatialDegree (rationalOdd A.layer.next) : ℚ) - (spatialDegree B.next : ℚ)) / 2
      have e := congrArg (fun n : ℤ => (n : ℚ)) odd
      push_cast at e; linarith only [e]
    have box := native_terminal_high_degrees data bn qn p0 q2 r2 width
    have oddCap : 2 * terminalCoordinates A B r 18 + 1 ≤ terminalCoordinates A B r 15 := by
      change 2 * (spatialDegree (rationalOdd A.layer.next) : ℚ) + 1 ≤ (spatialDegree A.layer.next : ℚ)
      exact_mod_cast rationalOdd_spatial_cap _ A.nextOdd_ne
    have raw := NativeAlphaData.TerminalData.S_degree_lower A B data p0 bn qn p2 q2 r2 Tn norm cap primitive
    have sLower : 4 * terminalCoordinates A B r 6 - 2 * terminalCoordinates A B r 5 -
        3 * terminalCoordinates A B r 4 ≤
        terminalCoordinates A B r 10 + terminalCoordinates A B r 14 -
          (524288 + (terminalCoordinates A B r 18 - terminalCoordinates A B r 19) / 2) := by
      have rQ : 4 * (D.n3 : ℚ) - 2 * (D.n1 : ℚ) - 3 * (D.n0 : ℚ) ≤ (spatialDegree data.S : ℚ) := by
        exact_mod_cast raw
      have hS := box.degree_S
      change 4 * (D.n3 : ℚ) - 2 * (D.n1 : ℚ) - 3 * (D.n0 : ℚ) ≤ _
      linarith only [rQ, hS]
    have hR : terminalCoordinates A B r 14 = (spatialDegree R : ℚ) := rfl
    have hK : terminalCoordinates A B r 10 = (spatialDegree (nativeDeterminantValue p q r) : ℚ) := rfl
    have hn0 : terminalCoordinates A B r 4 = (D.n0 : ℚ) := rfl
    have hn1 : terminalCoordinates A B r 5 = (D.n1 : ℚ) := rfl
    have hn3 : terminalCoordinates A B r 6 = (D.n3 : ℚ) := rfl
    have hG := box.degree_G; have hD := box.degree_D; have hV := box.degree_V
    have hS := box.degree_S; have hY := box.degree_Y
    change (spatialDegree (A.terminalY B) : ℚ) = _ at hY
    have hEF : 20 * 524288 + 7 * terminalCoordinates A B r 18 + 8 ≤
        13 * terminalCoordinates A B r 17 + 10 * terminalCoordinates A B r 15 +
        12 * terminalCoordinates A B r 14 + 12 * terminalCoordinates A B r 10 -
        40 * terminalCoordinates A B r 6 + 66 * terminalCoordinates A B r 5 +
        66 * terminalCoordinates A B r 4 := by
      linarith only [hglobQ, hgapQ, hclrQ, denEq, hG, hD, hV, hS, hY, hR, hK, hn0, hn1, hn3]
    have hglob81Q : 22 * (spatialDegree (planeMap (A.secondG B)) : ℚ) + 40 * (((ratModel v).denom.natDegree : ℤ) : ℚ) ≤
        64 * (spatialDegree (A.terminalD B) : ℚ) + 6 * (spatialDegree (A.terminalY B) : ℚ) +
        5 * (B.den.natDegree : ℚ) + 4 * (spatialDegree (nativeDeterminantValue p q r) : ℚ) +
        12 * (spatialDegree R : ℚ) + 10 * (mass : ℚ) -
        81 * (D.n3 : ℚ) + 27 * (D.n1 : ℚ) + 33 * (D.n0 : ℚ) := by
      have hq := Int.cast_le (R := ℚ).mpr hglobal81
      push_cast at hq ⊢; linarith only [hq]
    have cut81 : easyFourthCuts6412.AdaptiveCut81 (terminalCoordinates A B r) := by
      unfold easyFourthCuts6412.AdaptiveCut81
      linarith only [hglob81Q, hgapQ, hclrQ, denEq, hG, hD, hV, hS, hY, hR, hK, hn0, hn1, hn3]
    exact rows.exclude_ef6421_joint_6419 hJoint oddCap sLower hEF cut81
  exact native_adaptive_fourth6412 data p0 bn qn p2 q2 r2 Tn norm cap primitive j level e en sites budget

/-! ### Part 5: Unconditional `64.19` Joint Terminal Closure for ALL `j ≥ 3` -/

/-- Closes ALL terminal levels `j ≥ 3` (`TSmall`, `EasyFourth`, `TransportLog`, and Wall 1
`DetTriangle+Hasse`) in the Joint Band (`20972 ≤ G ≤ 34999`) directly from `TerminalComparisonRows`
+ Joint scope, with ZERO reverse-tilt payers required. -/
theorem native_terminal_higher_joint_6419
    (data : A.TerminalData B r) (p0 : s.P0 ≠ 0) (bn : D.gj 1 ≠ 0) (qn : q ≠ 0)
    (p2 : p ^ 2 = (D.gj 2 * D.gj 0).derivative)
    (q2 : q ^ 2 = (D.gj 2 * D.gj 1).derivative) (r2 : r ^ 2 = (D.gj 1 * D.gj 0).derivative)
    (Tn : T ≠ 0) (norm : (D.f1.map planeMap).eval (planeValue s) / planeMap (D.gj 2) =
      (planeMap Ndom) ^ 3 * R ^ 4 + (planeMap Ndom) ^ 4 * T ^ 4)
    (width : D.W_F + 1 - 5 * wY + 2 * (D.n0 + D.n1) < 433774)
    (cap : ∀ i, D.k i ≤ 3)
    (primitive : ∀ i, D.f0.map (evalRingHom (BinaryIRSProfile.domain i)) ≠ 0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i)) ≠ 0)
    (degreeRows : TerminalComparisonRows (terminalCoordinates A B r))
    (hJoint : 3 * terminalCoordinates A B r 1 + 4 * terminalCoordinates A B r 3 ≤ 1048575 ∧
      5513704 - terminalCoordinates A B r 2 ≤ 4 * terminalCoordinates A B r 4 +
        2 * terminalCoordinates A B r 5 - 2 * terminalCoordinates A B r 6 ∧
      terminalCoordinates A B r 2 ≤ 5535838 ∧ 5397001 ≤ terminalCoordinates A B r 2 ∧
      flatWronskianJoint6412.PriceFailure (terminalCoordinates A B r))
    (j : ℕ) (level : 3 ≤ j) (J e : K[X]) (Jn : J ≠ 0) (en : e ≠ 0)
    (gPow : A.secondG B = J ^ (2 ^ j)) (dPow : B.den = e ^ (2 ^ j)) (df : (J * e).derivative ≠ 0) :
    False := by
  by_cases h : j = 3
  · subst h
    exact degreeRows.exclude_tsmall_311_6419
      (native_terminal_tsA_global_6419 data p0 bn qn p2 q2 r2 Tn norm width cap primitive J e Jn en df gPow dPow)
      (native_terminal_tsG8_global_6419 data p0 bn qn p2 q2 r2 Tn norm width cap primitive J e Jn en df gPow dPow)
      (native_terminal_ts311_global_6419 data p0 bn qn p2 q2 r2 Tn norm width cap primitive J e Jn en df gPow dPow)
  have large : 4 ≤ j := by omega
  have fourth := native_terminal_fourth_place_rows data p0 bn qn p2 q2 r2 Tn norm width cap primitive
    j large J Jn gPow
  obtain ⟨C₄, cPow⟩ := native_terminal_easy_fourth_6421_joint_6419 data degreeRows hJoint p0 bn qn p2 q2 r2 Tn norm width
    cap primitive j large J e Jn gPow dPow fourth
  have hRoot : ∃ root : EL, terminalNormalizedV A B j e C₄ = root ^ (2 ^ (j - 4)) := by
    by_cases h4 : j = 4
    · subst h4
      exact ⟨terminalNormalizedV A B 4 e C₄, by simp⟩
    · have large5 : 5 ≤ j := by omega
      exact native_terminal_transport_log_6419 data degreeRows p0 bn qn p2 q2 r2
        Tn norm width cap primitive j large5 J e Jn gPow dPow C₄ cPow
  obtain ⟨root, ratioPow⟩ := hRoot
  exact native_terminal_transport_loss_j4_ge_excluded_6419 data p0 bn qn p2 q2 r2 Tn norm width cap primitive
    degreeRows j large J e Jn en df gPow dPow C₄ root cPow ratioPow

end GlobalClosure

end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table
