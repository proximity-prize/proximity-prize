import ProximityPrize.SubmissionBinaryLower.AlphaDiscBreakerTerminalLocal6416
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalLogNative6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalLogErrorOrders6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalPointTransport6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalTransportBonuses6407
import ProximityPrize.SubmissionBinaryLower.BetaKernelAlphaTerminalPhysical

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
set_option linter.unusedVariables false

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)

def TerminalSiteKind.lossEvenBonus6416 : TerminalSiteKind → ℤ
  | .three => -21
  | .one => 16
  | .zero => 16
  | _ => 0

def TerminalSiteKind.lossHasseBonus6416 : TerminalSiteKind → ℤ
  | .three => -178
  | .one => 224
  | .zero => 239
  | _ => 0

private theorem hep_of_h6416 (n : TerminalPointNumbers) :
    2 * n.halfPole - n.effectivePole = 0 ∨ 2 * n.halfPole - n.effectivePole = 1 := by
  dsimp only [TerminalPointNumbers.halfPole]; omega

private theorem hcr_of_h6416 {k : TerminalSiteKind} {n : TerminalPointNumbers}
    (data : TerminalPointRows k n) :
    (n.crossPolynomial = n.firstNumerator + n.secondDenominator ∧
      n.firstNumerator + n.secondDenominator ≤ n.secondNumerator + n.firstDenominator) ∨
    (n.crossPolynomial = n.secondNumerator + n.firstDenominator ∧
      n.secondNumerator + n.firstDenominator ≤ n.firstNumerator + n.secondDenominator) ∨
    (n.firstNumerator + n.secondDenominator = n.secondNumerator + n.firstDenominator ∧
      n.firstNumerator + n.secondDenominator ≤ n.crossPolynomial) := by
  have h1 := data.cross_low; have h2 := data.cross_upper_first; have h3 := data.cross_upper_second; omega

private theorem hsc_of_h6416 {k : TerminalSiteKind} {n : TerminalPointNumbers}
    (data : TerminalPointRows k n) :
    (2 * n.effectivePole ≤ n.wronskianOrder ∧ n.shiftedLoss ≤ 2 * k.lowAllowance) ∨
    (n.wronskianOrder ≤ 2 * n.effectivePole ∧
      n.shiftedLoss ≤ 2 * n.effectivePole - n.wronskianOrder + 2 * k.lowAllowance) := by
  have h := data.shift_cap
  rcases le_total (2 * n.effectivePole) n.wronskianOrder with hle | hle
  · left; exact ⟨hle, by rw [max_eq_left (by omega)] at h; omega⟩
  · right; exact ⟨hle, by rw [max_eq_right (by omega)] at h; omega⟩

private theorem hpe_of_h6416 {k : TerminalSiteKind} {n : TerminalPointNumbers}
    (data : TerminalPointRows k n) :
    (n.halfPole ≤ n.wronskianOrder - n.effectivePole ∧
      n.halfPole - k.lowAllowance ≤ n.leading + 2 * n.firstDirection) ∨
    n.wronskianOrder - n.effectivePole - k.lowAllowance - n.leading = 2 * n.firstDirection := by
  by_cases h : n.halfPole > n.wronskianOrder - n.effectivePole
  · exact Or.inr (data.polar_exact h)
  · left
    have hle : n.halfPole ≤ n.wronskianOrder - n.effectivePole := le_of_not_gt h
    have hp := data.polar_lower; rw [min_eq_left hle] at hp; exact ⟨hle, hp⟩

private theorem hpb_of_h6416 {k : TerminalSiteKind} {n : TerminalPointNumbers} :
    let rem := n.wronskianOrder - n.halfPole - n.middle - k.lowAllowance
    (rem ≤ 0 ∧ n.middlePayment k.lowAllowance = 0) ∨
    (0 ≤ rem ∧ 2 * n.middlePayment k.lowAllowance - rem = 0) ∨
    (0 ≤ rem ∧ 2 * n.middlePayment k.lowAllowance - rem = 1) := by
  dsimp only [TerminalPointNumbers.middlePayment]
  set rem := n.wronskianOrder - n.halfPole - n.middle - k.lowAllowance
  rcases le_total rem 0 with hle | hle
  · left; exact ⟨hle, by rw [max_eq_left hle]; decide⟩
  · right; rw [max_eq_right hle]; omega

private theorem horigY_of_h6416 {k : TerminalSiteKind} {n : TerminalPointNumbers}
    (data : TerminalPointRows k n) (hk : k.isNode = 1) :
    (n.firstNumerator = 0 ∧ n.initialSource = 0) ∨ (1 ≤ n.firstNumerator ∧ n.initialSource = 1) := by
  have hy := data.originY hk; have hg := data.first_numerator_nonneg
  by_cases h : 0 < n.firstNumerator
  · right; rw [if_pos h] at hy; exact ⟨by omega, hy⟩
  · left; rw [if_neg h] at hy; exact ⟨by omega, hy⟩

private theorem lossEven6416_exterior_int
    (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb : ℤ)
    (ha : 0 ≤ a) (hh : 0 ≤ h) (ho : 0 ≤ o) (hg : 0 ≤ g) (hg1_0 : 0 ≤ g1)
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
    (hloss : loss = -(o + 2 * fw)) (hDeq : x = e2 + wp) (hVeq : Vv = kr - 2 * x)
    (hSeq : sc = k + R - g1)
    (chg H az : ℤ) (hH : 16 ≤ H) (hchg : 0 ≤ chg) (hchgLo : g1 - H ≤ chg)
    (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz)
    (hg1c : (g1 = 0 ∧ zz = 0) ∨ (g1 = 0 ∧ zz = 1) ∨ (g1 = H ∧ zd = 0 ∧ zz = 0) ∨ (2 * H ≤ g1 ∧ zd = 0 ∧ zz = 0))
    (hrg : 8 * az ≤ 2 * H ∨ 3 * H ≤ 8 * az) :
    10 * (g1 - R) ≤ 3 * k + 25 * x + 10 * zz + 3 * chg + (0) := by
  suffices hgoal : 10 * (g1 - R) - (3 * k + 25 * x + 10 * zz + 3 * chg) ≤ (0) by linarith only [hgoal]
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
  · have he2_lo : (0 : ℤ) ≤ e2 := by clear * - ho hsf hzz; omega
    rcases hrg with hrg | hrg
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hchg, hdl, hep0, hloss, hm, ho, hpeq, hsc2, hsf, hwp, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hchg, hdl, hep0, hloss, hmcap, ho, hp, hpeq, hsc2, hsf, hwp, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hcf, hchg, hdl, hep0, hg, hg1, hm, hmp, ho, hpb2, hsf, hwp, hzz]
          · linarith only [hDeq, hcf, hchg, hdl, hep0, hg, hg1, hh, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwp, hwr, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hchg, hdl, hep0, hff, hg1, hh, hloss, ho, hp, hpb2, hpb_pos, hpeq, hsc2, hsf, hwp, hyy1, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hchg, hdl, hep0, hloss, hm, ho, hpeq, hsc2, hsf, hwp, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hchg, hdl, hep0, hloss, hmcap, ho, hp, hpeq, hsc2, hsf, hwp, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hcf, hchg, hdl, hep0, hg, hg1, hm, hmp, ho, hpb2, hsf, hwp, hzz]
          · linarith only [hDeq, hcf, hchg, hdl, hep0, hg, hg1, hh, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwp, hwr, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hchg, hdl, hep0, hff, hg1, hh, hloss, ho, hp, hpb2, hpb_pos, hpeq, hsc2, hsf, hwp, hyy1, hzz]
  · have he2_lo : (0 : ℤ) ≤ e2 := by clear * - ho hsf hzz; omega
    rcases hrg with hrg | hrg
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hchg, hdl, he2_lo, hep0, hloss, hm, hpeq, hsc2, hsf, hwp, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hchg, hdl, he2_lo, hep0, hg, hloss, hp, hpeq, hsc2, hsf, hwp, hwr, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hcf, hchg, hdl, he2_lo, hep0, hg, hg1, hmp, hpb2, hsc1, hsf, hwp, hwr, hzz]
          · linarith only [hDeq, hcf, hchg, hdl, he2_lo, hep0, hff, hg, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hyy0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hcf, hchg, hdl, he2_lo, hep0, hg1, hh, hloss, hmp, hpb2, hpb_pos, hpeq, hsc2, hsf, hwp, hwr, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hchg, hdl, he2_lo, hep0, hloss, hm, hpeq, hsc2, hsf, hwp, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hchg, hdl, he2_lo, hep0, hg, hloss, hp, hpeq, hsc2, hsf, hwp, hwr, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hcf, hchg, hdl, he2_lo, hep0, hg, hg1, hmp, hpb2, hsc1, hsf, hwp, hwr, hzz]
          · linarith only [hDeq, hcf, hchg, hdl, he2_lo, hep0, hff, hg, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hyy0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hcf, hchg, hdl, he2_lo, hep0, hg1, hh, hloss, hmp, hpb2, hpb_pos, hpeq, hsc2, hsf, hwp, hwr, hzz]
  · have he2_lo : (0 : ℤ) ≤ e2 := by clear * - ho hsf hzz; omega
    rcases hrg with hrg | hrg
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hchg, hdl, hep0, hloss, hm, ho, hpeq, hsc2, hsf, hwp, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hchg, hdl, hep0, hloss, hmcap, ho, hp, hpeq, hsc2, hsf, hwp, hzz]
        · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hdeq, hdl, hep0, hg1, hloss, hmcap, hp, hpeq, hratio, hrg, hsc2, hsf, hzd, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hSeq, hVeq, hchg, hdeq, hloss, ho, hpeq, hratio, hrg, hsc2, hsf, hwp, hzd0, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hH, hSeq, hVeq, hchg, hdeq, hdl, hep0, hloss, ho, hp, hpeq, hratio, hrg, hsc2, hsf, hwp, hzd0, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hSeq, hVeq, ha, hcf, hchg, hdeq, hg1, hloss, hmcap, hmp, hp, hpb2, hpeq, hratio, hrg, hsc2, hsf, hwr, hzd0, hzz]
          · linarith only [hDeq, hSeq, hVeq, ha, hcf, hchg, hdeq, hep0, hg1, hh, hloss, hmcap, hmp, hp, hpb2, hpeq, hratio, hrg, hsc2, hsf, hwr, hzd0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hSeq, hVeq, hcf, hchg, hcr1, hdeq, hep0, hg1, hh, hloss, hmp, hpb2, hpb_pos, hpeq, hratio, hrg, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, ho, hp, hpb2, hpb_pos, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, ho, hp, hpb2, hpb_pos, hsf, hwr, hyd, hyy1, hzd0, hzz]
  · have he2_lo : (0 : ℤ) ≤ e2 := by clear * - ho hsf hzz; omega
    rcases hrg with hrg | hrg
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hchgLo, hdl, hep0, hg1, hloss, hm, ho, hpeq, hsc2, hsf, hwp, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hH, hchgLo, hdl, hep0, hg1, hloss, hmcap, ho, hp, hpeq, hsc2, hsf, hwp, hzz]
        · linarith only [hDeq, hH, hSeq, hVeq, ha, hchgLo, hdeq, hdl, hep0, hg1, hloss, hmcap, hp, hpeq, hratio, hrg, hsc2, hsf, hzd, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hdeq, hg1, hloss, ho, hpeq, hratio, hrg, hsc2, hsf, hwp, hzd0, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hdeq, hdl, hep0, hg1, hloss, ho, hp, hpeq, hratio, hrg, hsc2, hsf, hwp, hzd0, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, ha, hcf, hchgLo, hdl, hep0, hg1, hloss, hmcap, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
          · linarith only [hDeq, hH, ha, hcf, hchgLo, hdl, hep0, hg1, hh, hloss, hmcap, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hH, ha, hcf, hchgLo, hdl, hep0, hg1, hh, hloss, hmp, hp, hpb2, hpb_pos, hpeq, hsc2, hsf, hwr, hzz]
private theorem lossEven6416_high_int
    (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb : ℤ)
    (ha : a = 0) (hh : 0 ≤ h) (ho : 0 ≤ o) (hg : 0 ≤ g) (hg1_0 : 0 ≤ g1)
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
    (hloss : loss = -(o + 2 * fw)) (hDeq : x = e2 + wp) (hVeq : Vv = kr - 2 * x)
    (hSeq : sc = k + R - g1)
    (hres : 0 ≤ a + zz + 4 * sc)
    (horigY : (g = 0 ∧ yy = 0) ∨ (1 ≤ g ∧ yy = 1))
    (chg H az : ℤ) (hH : 16 ≤ H) (hchg : 0 ≤ chg) (hchgLo : g1 - H ≤ chg)
    (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz)
    (hg1c : (g1 = 0 ∧ zz = 0) ∨ (g1 = H ∧ zd = 0 ∧ zz = 1) ∨ (2 * H ≤ g1 ∧ zd = 0 ∧ zz = 1))
    (hrg : 8 * az ≤ 2 * H ∨ 3 * H ≤ 8 * az) :
    10 * (g1 - R) ≤ 3 * k + 25 * x + 10 * zz + 3 * chg + (0) := by
  suffices hgoal : 10 * (g1 - R) - (3 * k + 25 * x + 10 * zz + 3 * chg) ≤ (0) by linarith only [hgoal]
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
  · have he2_lo : (0 : ℤ) ≤ e2 := by clear * - ho hsf hzz; omega
    rcases hrg with hrg | hrg
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hSeq, ha, hchg, hloss, ho, hpeq, hres, hsc2, hsf, hwp, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hSeq, ha, hchg, hep0, hg1, hm, ho, hpl, hres, hsf, hwp, hzz]
        · linarith only [hDeq, hSeq, ha, hchg, hdl, hep0, hg1, hmcap, ho, hp, hres, hsf, hwp, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hSeq, ha, hchg, hloss, ho, hpeq, hres, hsc2, hsf, hwp, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hSeq, ha, hchg, hep0, hg1, hm, ho, hpl, hres, hsf, hwp, hzz]
        · linarith only [hDeq, hSeq, ha, hchg, hdl, hep0, hg1, hmcap, ho, hp, hres, hsf, hwp, hzz]
  · have he2_lo : (0 : ℤ) ≤ e2 := by clear * - ho hsf hzz; omega
    rcases hrg with hrg | hrg
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hSeq, ha, hchg, he2_lo, hloss, hpeq, hres, hsc2, hsf, hwp, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hchg, hdl, he2_lo, hep0, hg, hloss, hp, hpeq, hsc2, hsf, hwp, hwr, hzz]
        · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hdeq, hdl, hep0, hg1, hloss, hp, hpeq, hratio, hres, hrg, hsc2, hsf, hzd, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hSeq, hVeq, hchg, hdeq, he2_lo, hloss, hpeq, hratio, hrg, hsc2, hsf, hwp, hzd0, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hdeq, he2_lo, hep0, hg1, hloss, hp, hpeq, hpl, hratio, hrg, hsc2, hsf, hwp, hzd0, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hSeq, hVeq, ha, hcf, hchg, hdeq, hg1, hloss, hmcap, hmp, hp, hpb2, hpeq, hratio, hrg, hsc2, hsf, hwr, hzd0, hzz]
          · linarith only [hDeq, hSeq, hVeq, ha, hcf, hchg, hdeq, he2_lo, hep0, hff, hg1, hloss, hmp, hp, hpb1, hpb2, hpeq, hratio, hrg, hsc2, hsf, hwr, hyy0, hzd0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hSeq, hVeq, ha, hcf, hchg, hdeq, he2_lo, hep0, hff, hg1, hloss, hmp, hp, hpb2, hpb_pos, hpeq, hratio, hrg, hsc2, hsf, hwr, hyy0, hzd0, hzz]
  · have he2_lo : (0 : ℤ) ≤ e2 := by clear * - ho hsf hzz; omega
    rcases hrg with hrg | hrg
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hSeq, ha, hchgLo, he2_lo, hg1, hloss, hpeq, hres, hsc2, hsf, hwp, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hH, hchgLo, hdl, he2_lo, hep0, hg, hg1, hloss, hp, hpeq, hsc2, hsf, hwp, hwr, hzz]
        · linarith only [hDeq, hH, hSeq, hVeq, ha, hchgLo, hdeq, hdl, hep0, hg1, hloss, hp, hpeq, hratio, hres, hrg, hsc2, hsf, hzd, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hdeq, he2_lo, hg1, hloss, hpeq, hratio, hrg, hsc2, hsf, hwp, hzd0, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hdeq, hdl, he2_lo, hep0, hg1, hloss, hp, hpeq, hratio, hrg, hsc2, hsf, hwp, hzd0, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, ha, hcf, hchgLo, hdl, hep0, hg1, hloss, hmcap, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
          · linarith only [hDeq, hH, ha, hcf, hchgLo, hdl, he2_lo, hep0, hff, hg1, hloss, hmp, hp, hpb1, hpb2, hpeq, hsc2, hsf, hwr, hyy0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hH, ha, hcf, hchgLo, hdl, he2_lo, hep0, hff, hg1, hloss, hmp, hp, hpb2, hpb_pos, hpeq, hsc2, hsf, hwr, hyy0, hzz]
private theorem lossEven6416_exception_int
    (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb : ℤ)
    (ha : 1 ≤ a) (hh : 0 ≤ h) (ho : 0 ≤ o) (hg : 0 ≤ g) (hg1_0 : 0 ≤ g1)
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
    (hloss : loss = -(o + 2 * fw)) (hDeq : x = e2 + wp) (hVeq : Vv = kr - 2 * x)
    (hSeq : sc = k + R - g1)
    (hres : 0 ≤ a + zz + 4 * sc)
    (horigY : (g = 0 ∧ yy = 0) ∨ (1 ≤ g ∧ yy = 1))
    (chg H az : ℤ) (hH : 16 ≤ H) (hchg : 0 ≤ chg) (hchgLo : g1 - H ≤ chg)
    (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz)
    (hg1c : (g1 = 0 ∧ zz = 0) ∨ (g1 = H ∧ zd = 0 ∧ zz = 1) ∨ (2 * H ≤ g1 ∧ zd = 0 ∧ zz = 1))
    (hrg : 8 * az ≤ 2 * H ∨ 3 * H ≤ 8 * az) :
    10 * (g1 - R) ≤ 3 * k + 25 * x + 10 * zz + 3 * chg + (0) := by
  suffices hgoal : 10 * (g1 - R) - (3 * k + 25 * x + 10 * zz + 3 * chg) ≤ (0) by linarith only [hgoal]
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
  · have he2_lo : (0 : ℤ) ≤ e2 := by clear * - ho hsf hzz; omega
    rcases hrg with hrg | hrg
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hchg, hdl, hep0, hloss, hm, ho, hpeq, hsc2, hsf, hwp, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hchg, hdl, hep0, hloss, hmcap, ho, hp, hpeq, hsc2, hsf, hwp, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hSeq, ha, hcf, hchg, hg1, hloss, hmcap, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzz]
          · linarith only [hDeq, ha, hcf, hchg, hdl, hep0, hg1, hh, hloss, hmcap, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, ha, hcf, hchg, hdl, hep0, hg1, hh, hloss, hmp, hp, hpb2, hpb_pos, hpeq, hsc2, hsf, hwr, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hchg, hdl, hep0, hloss, hm, ho, hpeq, hsc2, hsf, hwp, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hchg, hdl, hep0, hloss, hmcap, ho, hp, hpeq, hsc2, hsf, hwp, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hSeq, ha, hcf, hchg, hg1, hloss, hmcap, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzz]
          · linarith only [hDeq, ha, hcf, hchg, hdl, hep0, hg1, hh, hloss, hmcap, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, ha, hcf, hchg, hdl, hep0, hg1, hh, hloss, hmp, hp, hpb2, hpb_pos, hpeq, hsc2, hsf, hwr, hzz]
  · have he2_lo : (0 : ℤ) ≤ e2 := by clear * - ho hsf hzz; omega
    rcases hrg with hrg | hrg
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hchg, hdl, he2_lo, hep0, hloss, hm, hpeq, hsc2, hsf, hwp, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hchg, hdl, he2_lo, hep0, hg, hloss, hp, hpeq, hsc2, hsf, hwp, hwr, hzz]
        · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hdeq, hdl, hep0, hg1, hloss, hp, hpeq, hratio, hres, hrg, hsc2, hsf, hzd, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hSeq, hVeq, hchg, hdeq, he2_lo, hloss, hpeq, hratio, hrg, hsc2, hsf, hwp, hzd0, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hH, hSeq, hVeq, hchg, hdeq, hdl, he2_lo, hep0, hloss, hp, hpeq, hratio, hrg, hsc2, hsf, hwp, hzd0, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hSeq, hVeq, ha, hcf, hchg, hdeq, hg1, hloss, hmcap, hmp, hp, hpb2, hpeq, hratio, hrg, hsc2, hsf, hwr, hzd0, hzz]
          · linarith only [hDeq, hSeq, hVeq, hcf, hchg, hdeq, he2_lo, hep0, hff, hg1, hh, hloss, hmcap, hmp, hp, hpb2, hpeq, hratio, hrg, hsc2, hsf, hwr, hyy0, hzd0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hSeq, hVeq, hcf, hchg, hdeq, he2_lo, hep0, hff, hg1, hh, hloss, hmp, hp, hpb2, hpb_pos, hpeq, hratio, hrg, hsc2, hsf, hwr, hyy0, hzd0, hzz]
  · have he2_lo : (0 : ℤ) ≤ e2 := by clear * - ho hsf hzz; omega
    rcases hrg with hrg | hrg
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hchgLo, hdl, he2_lo, hep0, hg1, hloss, hm, hpeq, hsc2, hsf, hwp, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hH, hchgLo, hdl, he2_lo, hep0, hg, hg1, hloss, hp, hpeq, hsc2, hsf, hwp, hwr, hzz]
        · linarith only [hDeq, hH, hSeq, hVeq, ha, hchgLo, hdeq, hdl, hep0, hg1, hloss, hp, hpeq, hratio, hres, hrg, hsc2, hsf, hzd, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hdeq, he2_lo, hg1, hloss, hpeq, hratio, hrg, hsc2, hsf, hwp, hzd0, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hdeq, hdl, he2_lo, hep0, hg1, hloss, hp, hpeq, hratio, hrg, hsc2, hsf, hwp, hzd0, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hSeq, ha, hcf, hchgLo, hg1, hloss, hmcap, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzz]
          · linarith only [hDeq, hH, hSeq, hcf, hchgLo, hdl, he2_lo, hep0, hff, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hyy0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hH, hcf, hchgLo, hdl, he2_lo, hep0, hff, hg1, hh, hloss, hmp, hp, hpb2, hpb_pos, hpeq, hsc2, hsf, hwr, hyy0, hzz]
private theorem lossEven6416_three_int
    (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb : ℤ)
    (ha : a = 1) (hh : 2 ≤ h) (ho : 0 ≤ o) (hg : 0 ≤ g) (hg1_0 : 0 ≤ g1)
    (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) (hP : 0 ≤ P) (hwp : 0 ≤ wp) (hm : 0 ≤ m) (hmcap : m + 4 ≤ 2 * th)
    (hyy : yy = 0 ∨ yy = 1) (hff : a + h = 2 * o + yy) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g)
    (hep : 2 * ep - m = 0 ∨ 2 * ep - m = 1) (hdl : 2 * ep ≤ k)
    (hsc : (2 * m ≤ th ∧ loss ≤ 0) ∨ (th ≤ 2 * m ∧ loss ≤ 2 * m - th))
    (hpe : (ep ≤ th - m ∧ ep ≤ a + 2 * R) ∨ th - m - a = 2 * R)
    (hmp : g - R - pb ≤ P)
    (hpb : (th - ep - h ≤ 0 ∧ pb = 0) ∨ (0 ≤ th - ep - h ∧ 2 * pb - (th - ep - h) = 0) ∨ (0 ≤ th - ep - h ∧ 2 * pb - (th - ep - h) = 1))
    (hcf : P = e2 + 2 * wp)
    (hcr : (wp = g + zd ∧ g + zd ≤ g1 + yd) ∨ (wp = g1 + yd ∧ g1 + yd ≤ g + zd) ∨ (g + zd = g1 + yd ∧ g + zd ≤ wp))
    (hpeq : fw = wp + (R - g1)) (hdeq : k = 2 * kr)
    (hloss : loss = -(o + 2 * fw)) (hDeq : x = e2 + wp) (hVeq : Vv = kr - 2 * x)
    (hSeq : sc = k + R - g1)
    (hres : 18 ≤ a + zz + 4 * sc)
    (horigY : (g = 0 ∧ yy = 0) ∨ (1 ≤ g ∧ yy = 1))
    (chg H az : ℤ) (hH : 16 ≤ H) (hchg : 0 ≤ chg) (hchgLo : g1 - H ≤ chg)
    (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz)
    (hg1c : (g1 = 0 ∧ zz = 0) ∨ (g1 = H ∧ zd = 0 ∧ zz = 1) ∨ (2 * H ≤ g1 ∧ zd = 0 ∧ zz = 1))
    (hrg : 8 * az ≤ 2 * H ∨ 3 * H ≤ 8 * az) :
    10 * (g1 - R) ≤ 3 * k + 25 * x + 10 * zz + 3 * chg + (-21) := by
  suffices hgoal : 10 * (g1 - R) - (3 * k + 25 * x + 10 * zz + 3 * chg) ≤ (-21) by linarith only [hgoal]
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
  · have he2_lo : (0 : ℤ) ≤ e2 := by clear * - ho hsf hzz; omega
    rcases hrg with hrg | hrg
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hSeq, ha, hchg, hff, hh, hloss, hpeq, hres, hsc2, hsf, hwp, hyy1, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hSeq, ha, hchg, hep0, hff, hg1, hh, hmcap, hpl, hres, hsc1, hsf, hwp, hyy1, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hSeq, ha, hcf, hchg, hg1, hmcap, hmp, hp, hpb2, hres, hsc1, hsf, hwr, hzz]
          · linarith only [hDeq, hSeq, ha, hcf, hchg, hep0, hg1, hh, hmcap, hmp, hp, hpb2, hres, hsc1, hsf, hwr, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hSeq, ha, hcf, hchg, hep0, hff, hg1, hh, hmp, hp, hpb2, hpb_pos, hres, hsf, hwp, hwr, hyy1, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hSeq, ha, hchg, hff, hh, hloss, hpeq, hres, hsc2, hsf, hwp, hyy1, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hSeq, ha, hchg, hep0, hff, hg1, hh, hmcap, hpl, hres, hsc1, hsf, hwp, hyy1, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hSeq, ha, hcf, hchg, hg1, hmcap, hmp, hp, hpb2, hres, hsc1, hsf, hwr, hzz]
          · linarith only [hDeq, hSeq, ha, hcf, hchg, hep0, hg1, hh, hmcap, hmp, hp, hpb2, hres, hsc1, hsf, hwr, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hSeq, ha, hcf, hchg, hep0, hff, hg1, hh, hmp, hp, hpb2, hpb_pos, hres, hsf, hwp, hwr, hyy1, hzz]
  · have he2_lo : (0 : ℤ) ≤ e2 := by clear * - ho hsf hzz; omega
    rcases hrg with hrg | hrg
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hSeq, ha, hchg, hcr1, hloss, hm, hmcap, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, hep1, hff, hg1, hpb1, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, hep1, hff, hg1, hpb1, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hSeq, ha, hchg, hcr1, hloss, hm, hmcap, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, ha, hchg, hcr1, hff, hg1, hh, hloss, hpeq, hres, hsc2, hsf, hyd, hyy1, hzz]
            · linarith only [hDeq, hH, hSeq, ha, hchg, hcr1, hcr2, hff, hg1, hh, hloss, hpeq, hres, hsc2, hsf, hyd, hyy1, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hSeq, ha, hchg, hcr1, hep0, hh, hloss, hm, hpb2, hpb_pos, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, ha, hchg, hcr1, hep0, hff, hg1, hh, hm, hpl, hres, hsf, hyd, hyy1, hzz]
            · linarith only [hDeq, hH, hSeq, ha, hchg, hcr1, hcr2, hff, hg1, hh, hloss, hpeq, hres, hsc2, hsf, hyd, hyy1, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hSeq, ha, hchg, hep1, hff, hg1, hloss, hm, hp, hpb1, hpeq, hres, hsc2, hsf, hwp, hyy1, hzz]
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, ha, hchg, hcr1, hg1, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hp, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hp, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, ha, hchg, hcr1, hg1, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hp, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hp, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hSeq, ha, hchg, hcr1, hep0, hloss, hmcap, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, hep1, hff, hg1, hp, hpb1, hpl, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, hep1, hff, hg1, hp, hpb1, hpl, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hSeq, ha, hchg, hcr1, hep0, hloss, hmcap, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hSeq, ha, hchg, hcr1, hep0, hh, hloss, hp, hpb2, hpb_pos, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hdeq, hdl, hep0, hg1, hloss, hp, hpeq, hratio, hres, hrg, hsc2, hsf, hzd, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hdeq, hff, hh, hloss, hpeq, hratio, hrg, hsc2, hsf, hwp, hyy1, hzd0, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hdeq, hep0, hff, hg1, hh, hloss, hp, hpeq, hpl, hratio, hrg, hsc2, hsf, hwp, hyy1, hzd0, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hSeq, hVeq, ha, hcf, hchg, hdeq, hg1, hloss, hmcap, hmp, hp, hpb2, hpeq, hratio, hrg, hsc2, hsf, hwr, hzd0, hzz]
          · linarith only [hDeq, hSeq, hVeq, ha, hcf, hchg, hdeq, hep0, hg1, hh, hloss, hmcap, hmp, hp, hpb2, hpeq, hratio, hrg, hsc2, hsf, hwr, hzd0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hSeq, hVeq, ha, hchg, hcr1, hdeq, hep0, hg1, hh, hloss, hp, hpb2, hpb_pos, hpeq, hratio, hrg, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hp, hpb2, hpb_pos, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hp, hpb2, hpb_pos, hsf, hwr, hyd, hyy1, hzd0, hzz]
  · have he2_lo : (0 : ℤ) ≤ e2 := by clear * - ho hsf hzz; omega
    rcases hrg with hrg | hrg
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hSeq, ha, hchgLo, hff, hg1, hh, hloss, hpeq, hres, hsc2, hsf, hwp, hyy1, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hH, hSeq, ha, hchgLo, hdl, hep0, hff, hg1, hh, hloss, hp, hpeq, hres, hsc2, hsf, hwp, hyy1, hzz]
        · linarith only [hDeq, hH, hSeq, hVeq, ha, hchgLo, hdeq, hdl, hep0, hg1, hloss, hp, hpeq, hratio, hres, hrg, hsc2, hsf, hzd, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hSeq, hVeq, ha, hchgLo, hdeq, hff, hg1, hh, hloss, hpeq, hratio, hrg, hsc2, hsf, hwp, hyy1, hzd0, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hH, hSeq, hVeq, ha, hchgLo, hdeq, hdl, hep0, hff, hg1, hh, hloss, hp, hpeq, hratio, hrg, hsc2, hsf, hwp, hyy1, hzd0, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hSeq, ha, hcf, hchgLo, hg1, hloss, hmcap, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hcf, hchgLo, hdl, hep0, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hH, hSeq, ha, hcf, hchgLo, hdl, hep0, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzz]
private theorem lossEven6416_one_int
    (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb : ℤ)
    (ha : 0 ≤ a) (hh : -1 ≤ h) (ho : -1 ≤ o) (hg : 0 ≤ g) (hg1_0 : 0 ≤ g1)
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
    (hloss : loss = -(o + 2 * fw)) (hDeq : x = e2 + wp) (hVeq : Vv = kr - 2 * x)
    (hSeq : sc = k + R - g1)
    (hres : -10 ≤ a + zz + 4 * sc)
    (horigY : (g = 0 ∧ yy = 0) ∨ (1 ≤ g ∧ yy = 1))
    (chg H az : ℤ) (hH : 16 ≤ H) (hchg : 0 ≤ chg) (hchgLo : g1 - H ≤ chg)
    (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz)
    (hg1c : (g1 = 0 ∧ zz = 0) ∨ (g1 = H ∧ zd = 0 ∧ zz = 1) ∨ (2 * H ≤ g1 ∧ zd = 0 ∧ zz = 1))
    (hrg : 8 * az ≤ 2 * H ∨ 3 * H ≤ 8 * az) :
    10 * (g1 - R) ≤ 3 * k + 25 * x + 10 * zz + 3 * chg + (16) := by
  suffices hgoal : 10 * (g1 - R) - (3 * k + 25 * x + 10 * zz + 3 * chg) ≤ (16) by linarith only [hgoal]
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
  · have he2_lo : (0 : ℤ) ≤ e2 := by clear * - ho hsf hzz; omega
    rcases hrg with hrg | hrg
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hSeq, hchg, he2_lo, hff, hh, hloss, hpeq, hres, hsc2, hsf, hwp, hyy1, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hchg, hdl, he2_lo, hep0, hloss, hmcap, hp, hpeq, hsc2, hsf, hwp, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hSeq, hcf, hchg, he2_lo, hg1, hloss, hmcap, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwp, hwr, hzz]
          · linarith only [hDeq, hSeq, hcf, hchg, he2_lo, hep0, hg1, hh, hloss, hmcap, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwp, hwr, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hchg, hdl, he2_lo, hep0, hff, hg1, hh, hloss, hp, hpb2, hpb_pos, hpeq, hsc2, hsf, hwp, hyy1, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hSeq, hchg, he2_lo, hff, hh, hloss, hpeq, hres, hsc2, hsf, hwp, hyy1, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hchg, hdl, he2_lo, hep0, hloss, hmcap, hp, hpeq, hsc2, hsf, hwp, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hSeq, hcf, hchg, he2_lo, hg1, hloss, hmcap, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwp, hwr, hzz]
          · linarith only [hDeq, hSeq, hcf, hchg, he2_lo, hep0, hg1, hh, hloss, hmcap, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwp, hwr, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hchg, hdl, he2_lo, hep0, hff, hg1, hh, hloss, hp, hpb2, hpb_pos, hpeq, hsc2, hsf, hwp, hyy1, hzz]
  · have he2_lo : (-1 : ℤ) ≤ e2 := by clear * - ho hsf hzz; omega
    rcases hrg with hrg | hrg
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · rcases horigY with ⟨hy0, hy1⟩ | ⟨hy0, hy1⟩
              · linarith only [hDeq, hP, hSeq, hcf, hchg, hcr1, hdl, hff, hloss, hpb1, hpeq, hres, hsc2, hsf, hwr, hy0, hy1, hzd0, hzz]
              · linarith only [hDeq, ha, hchg, hcr1, hdl, hep1, hff, hloss, hp, hpb1, hpeq, hsc2, hsf, hwr, hy0, hyy1, hzd, hzz]
            · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, hep1, hff, hg1, hpb1, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, hep1, hff, hg1, hpb1, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · rcases horigY with ⟨hy0, hy1⟩ | ⟨hy0, hy1⟩
              · linarith only [hDeq, hP, hSeq, hcf, hchg, hcr1, hff, hh, hloss, hpeq, hres, hsc2, hsf, hy0, hy1, hzd0, hzz]
              · linarith only [hDeq, hSeq, hchg, hcr1, hff, hh, hloss, ho, hpeq, hres, hsc2, hsf, hy0, hyy1, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hchg, hcr1, hff, hg1, hh, hloss, ho, hpeq, hres, hsc2, hsf, hyd, hyy1, hzz]
            · linarith only [hDeq, hH, hSeq, hchg, hcr1, hcr2, hff, hg1, hh, hloss, ho, hpeq, hres, hsc2, hsf, hyd, hyy1, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hchg, hcr1, hdl, hep0, hh, hloss, hm, hpb2, hpb_pos, hpeq, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hchg, hcr1, hep0, hff, hg1, hh, hm, ho, hpl, hres, hsf, hyd, hyy1, hzz]
            · linarith only [hDeq, hH, hSeq, hchg, hcr1, hcr2, hff, hg1, hh, hloss, ho, hpeq, hres, hsc2, hsf, hyd, hyy1, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hSeq, ha, hchg, hep1, hff, hg1, hloss, hm, hp, hpb1, hpeq, hres, hsc2, hsf, hwp, hyy1, hzz]
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, ha, hchg, hcr1, hg1, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hp, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hp, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, ha, hchg, hcr1, hg1, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hp, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hp, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · rcases horigY with ⟨hy0, hy1⟩ | ⟨hy0, hy1⟩
              · linarith only [hDeq, hP, hcf, hchg, hcr1, hdl, hep0, hloss, hp, hpeq, hsc2, hsf, hwr, hy0, hzd0, hzz]
              · linarith only [hDeq, hSeq, ha, hchg, hcr1, hep0, hff, hloss, hp, hpb1, hpeq, hres, hsc2, hsf, hwr, hy0, hyy1, hzd, hzz]
            · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, hep1, hff, hg1, hp, hpb1, hpl, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, hep1, hff, hg1, hp, hpb1, hpl, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · rcases horigY with ⟨hy0, hy1⟩ | ⟨hy0, hy1⟩
              · linarith only [hDeq, hP, hcf, hchg, hcr1, hdl, hep0, hloss, hp, hpeq, hsc2, hsf, hwr, hy0, hzd0, hzz]
              · linarith only [hDeq, hSeq, hchg, hcr1, hep0, hff, hh, hloss, ho, hp, hpeq, hres, hsc2, hsf, hwr, hy0, hyy1, hzd, hzz]
            · linarith only [hDeq, hH, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, ho, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, ho, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hchg, hcr1, hdl, hep0, hh, hloss, hp, hpb2, hpb_pos, hpeq, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, ho, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, ho, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hdeq, hdl, hep0, hg1, hloss, hp, hpeq, hratio, hres, hrg, hsc2, hsf, hzd, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchg, hdeq, hloss, ho, hpeq, hratio, hrg, hsc2, hsf, hzd0, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchg, hdeq, hdl, hep0, hff, hg1, hh, hloss, hp, hpeq, hpl, hratio, hrg, hsc2, hsf, hyy1, hzd0, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hSeq, hVeq, ha, hcf, hchg, hdeq, hg1, hloss, hmcap, hmp, hp, hpb2, hpeq, hratio, hrg, hsc2, hsf, hwr, hzd0, hzz]
          · linarith only [hDeq, hSeq, hVeq, ha, hcf, hchg, hdeq, hep0, hg1, hh, hloss, hmcap, hmp, hp, hpb2, hpeq, hratio, hrg, hsc2, hsf, hwr, hzd0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hSeq, hVeq, hcf, hchg, hcr1, hdeq, hep0, hg1, hh, hloss, hmp, hpb2, hpb_pos, hpeq, hratio, hrg, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hp, hpb2, hpb_pos, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hp, hpb2, hpb_pos, hsf, hwr, hyd, hyy1, hzd0, hzz]
  · have he2_lo : (-1 : ℤ) ≤ e2 := by clear * - ho hsf hzz; omega
    rcases hrg with hrg | hrg
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hP, hSeq, hcf, hchgLo, hff, hg1, hh, hloss, ho, hpeq, hres, hsc2, hsf, hyy1, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hH, hP, hSeq, hcf, hchgLo, hdl, hep0, hff, hg1, hh, hloss, ho, hp, hpeq, hres, hsc2, hsf, hyy1, hzz]
        · linarith only [hDeq, hH, hSeq, hVeq, ha, hchgLo, hdeq, hdl, hep0, hg1, hloss, hp, hpeq, hratio, hres, hrg, hsc2, hsf, hzd, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchgLo, hdeq, hg1, hloss, ho, hpeq, hratio, hrg, hsc2, hsf, hzd0, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchgLo, hdeq, hdl, hep0, hg1, hloss, ho, hp, hpeq, hratio, hrg, hsc2, hsf, hzd0, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hSeq, ha, hcf, hchgLo, hg1, hloss, hmcap, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hcf, hchgLo, hdl, hep0, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hH, ha, hcf, hchgLo, hdl, hep0, hg1, hh, hloss, hmp, hp, hpb2, hpb_pos, hpeq, hsc2, hsf, hwr, hzz]
private theorem lossEven6416_zero_int
    (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb : ℤ)
    (ha : 0 ≤ a) (hh : -1 ≤ h) (ho : -1 ≤ o) (hg : 0 ≤ g) (hg1_0 : 0 ≤ g1)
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
    (hloss : loss = -(o + 2 * fw)) (hDeq : x = e2 + wp) (hVeq : Vv = kr - 2 * x)
    (hSeq : sc = k + R - g1)
    (hres : -11 ≤ a + zz + 4 * sc)
    (horigY : (g = 0 ∧ yy = 0) ∨ (1 ≤ g ∧ yy = 1))
    (chg H az : ℤ) (hH : 16 ≤ H) (hchg : 0 ≤ chg) (hchgLo : g1 - H ≤ chg)
    (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz)
    (hg1c : (g1 = 0 ∧ zz = 0) ∨ (g1 = H ∧ zd = 0 ∧ zz = 1) ∨ (2 * H ≤ g1 ∧ zd = 0 ∧ zz = 1))
    (hrg : 8 * az ≤ 2 * H ∨ 3 * H ≤ 8 * az) :
    10 * (g1 - R) ≤ 3 * k + 25 * x + 10 * zz + 3 * chg + (16) := by
  suffices hgoal : 10 * (g1 - R) - (3 * k + 25 * x + 10 * zz + 3 * chg) ≤ (16) by linarith only [hgoal]
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
  · have he2_lo : (0 : ℤ) ≤ e2 := by clear * - ho hsf hzz; omega
    rcases hrg with hrg | hrg
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hchg, hdl, he2_lo, hep0, hloss, hm, hpeq, hsc2, hsf, hwp, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hchg, hdl, he2_lo, hep0, hloss, hmcap, hp, hpeq, hsc2, hsf, hwp, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hSeq, hcf, hchg, he2_lo, hg1, hloss, hmcap, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwp, hwr, hzz]
          · linarith only [hDeq, hSeq, hcf, hchg, he2_lo, hep0, hg1, hh, hloss, hmcap, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwp, hwr, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hchg, hdl, he2_lo, hep0, hff, hg1, hh, hloss, hp, hpb2, hpb_pos, hpeq, hsc2, hsf, hwp, hyy1, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hchg, hdl, he2_lo, hep0, hloss, hm, hpeq, hsc2, hsf, hwp, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hchg, hdl, he2_lo, hep0, hloss, hmcap, hp, hpeq, hsc2, hsf, hwp, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hSeq, hcf, hchg, he2_lo, hg1, hloss, hmcap, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwp, hwr, hzz]
          · linarith only [hDeq, hSeq, hcf, hchg, he2_lo, hep0, hg1, hh, hloss, hmcap, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwp, hwr, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hchg, hdl, he2_lo, hep0, hff, hg1, hh, hloss, hp, hpb2, hpb_pos, hpeq, hsc2, hsf, hwp, hyy1, hzz]
  · have he2_lo : (-1 : ℤ) ≤ e2 := by clear * - ho hsf hzz; omega
    rcases hrg with hrg | hrg
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · rcases horigY with ⟨hy0, hy1⟩ | ⟨hy0, hy1⟩
              · linarith only [hDeq, hP, hSeq, hcf, hchg, hcr1, hdl, hff, hloss, hpb1, hpeq, hres, hsc2, hsf, hwr, hy0, hy1, hzd0, hzz]
              · linarith only [hDeq, ha, hchg, hcr1, hdl, hep1, hff, hloss, hp, hpb1, hpeq, hsc2, hsf, hwr, hy0, hyy1, hzd, hzz]
            · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, hep1, hff, hg1, hpb1, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, hep1, hff, hg1, hpb1, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · rcases horigY with ⟨hy0, hy1⟩ | ⟨hy0, hy1⟩
              · linarith only [hDeq, hP, hcf, hchg, hcr1, hdl, hep0, hloss, hm, hpeq, hsc2, hsf, hy0, hzd0, hzz]
              · linarith only [hDeq, hSeq, hchg, hcr1, hff, hh, hloss, ho, hpeq, hres, hsc2, hsf, hy0, hyy1, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hchg, hcr1, hff, hg1, hh, hloss, ho, hpeq, hres, hsc2, hsf, hyd, hyy1, hzz]
            · linarith only [hDeq, hH, hSeq, hchg, hcr1, hcr2, hff, hg1, hh, hloss, ho, hpeq, hres, hsc2, hsf, hyd, hyy1, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hchg, hcr1, hdl, hep0, hh, hloss, hm, hpb2, hpb_pos, hpeq, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hchg, hcr1, hep0, hff, hg1, hh, hm, ho, hpl, hres, hsf, hyd, hyy1, hzz]
            · linarith only [hDeq, hH, hSeq, hchg, hcr1, hcr2, hff, hg1, hh, hloss, ho, hpeq, hres, hsc2, hsf, hyd, hyy1, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hSeq, ha, hchg, hep1, hff, hg1, hloss, hm, hp, hpb1, hpeq, hres, hsc2, hsf, hwp, hyy1, hzz]
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, ha, hchg, hcr1, hg1, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hp, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hp, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, ha, hchg, hcr1, hg1, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hp, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hp, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · rcases horigY with ⟨hy0, hy1⟩ | ⟨hy0, hy1⟩
              · linarith only [hDeq, hP, hcf, hchg, hcr1, hdl, hep0, hloss, hp, hpeq, hsc2, hsf, hwr, hy0, hzd0, hzz]
              · linarith only [hDeq, hSeq, ha, hchg, hcr1, hep0, hff, hloss, hp, hpb1, hpeq, hres, hsc2, hsf, hwr, hy0, hyy1, hzd, hzz]
            · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, hep1, hff, hg1, hp, hpb1, hpl, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, hep1, hff, hg1, hp, hpb1, hpl, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · rcases horigY with ⟨hy0, hy1⟩ | ⟨hy0, hy1⟩
              · linarith only [hDeq, hP, hcf, hchg, hcr1, hdl, hep0, hloss, hp, hpeq, hsc2, hsf, hwr, hy0, hzd0, hzz]
              · linarith only [hDeq, hSeq, hchg, hcr1, hep0, hff, hh, hloss, ho, hp, hpeq, hres, hsc2, hsf, hwr, hy0, hyy1, hzd, hzz]
            · linarith only [hDeq, hH, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, ho, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, ho, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hchg, hcr1, hdl, hep0, hh, hloss, hp, hpb2, hpb_pos, hpeq, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, ho, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, ho, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hdeq, hdl, hep0, hg1, hloss, hp, hpeq, hratio, hres, hrg, hsc2, hsf, hzd, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchg, hdeq, hloss, ho, hpeq, hratio, hrg, hsc2, hsf, hzd0, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchg, hdeq, hdl, hep0, hff, hg1, hh, hloss, hp, hpeq, hpl, hratio, hrg, hsc2, hsf, hyy1, hzd0, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hSeq, hVeq, ha, hcf, hchg, hdeq, hg1, hloss, hmcap, hmp, hp, hpb2, hpeq, hratio, hrg, hsc2, hsf, hwr, hzd0, hzz]
          · linarith only [hDeq, hSeq, hVeq, ha, hcf, hchg, hdeq, hep0, hg1, hh, hloss, hmcap, hmp, hp, hpb2, hpeq, hratio, hrg, hsc2, hsf, hwr, hzd0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hSeq, hVeq, hcf, hchg, hcr1, hdeq, hep0, hg1, hh, hloss, hmp, hpb2, hpb_pos, hpeq, hratio, hrg, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hp, hpb2, hpb_pos, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hp, hpb2, hpb_pos, hsf, hwr, hyd, hyy1, hzd0, hzz]
  · have he2_lo : (-1 : ℤ) ≤ e2 := by clear * - ho hsf hzz; omega
    rcases hrg with hrg | hrg
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hP, hcf, hchgLo, hdl, hep0, hg1, hloss, hm, ho, hpeq, hsc2, hsf, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hH, hP, hSeq, hcf, hchgLo, hdl, hep0, hff, hg1, hh, hloss, ho, hp, hpeq, hres, hsc2, hsf, hyy1, hzz]
        · linarith only [hDeq, hH, hSeq, hVeq, ha, hchgLo, hdeq, hdl, hep0, hg1, hloss, hp, hpeq, hratio, hres, hrg, hsc2, hsf, hzd, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchgLo, hdeq, hg1, hloss, ho, hpeq, hratio, hrg, hsc2, hsf, hzd0, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchgLo, hdeq, hdl, hep0, hg1, hloss, ho, hp, hpeq, hratio, hrg, hsc2, hsf, hzd0, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hSeq, ha, hcf, hchgLo, hg1, hloss, hmcap, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hcf, hchgLo, hdl, hep0, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hH, ha, hcf, hchgLo, hdl, hep0, hg1, hh, hloss, hmp, hp, hpb2, hpb_pos, hpeq, hsc2, hsf, hwr, hzz]
private theorem lossHasse6416_exterior_int
    (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb : ℤ)
    (ha : 0 ≤ a) (hh : 0 ≤ h) (ho : 0 ≤ o) (hg : 0 ≤ g) (hg1_0 : 0 ≤ g1)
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
    (hloss : loss = -(o + 2 * fw)) (hDeq : x = e2 + wp) (hVeq : Vv = kr - 2 * x)
    (hSeq : sc = k + R - g1)
    (chg H az Hell : ℤ) (hH : 16 ≤ H) (hchg : 0 ≤ chg) (hchgLo : g1 - H ≤ chg)
    (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz)
    (hg1c : (g1 = 0 ∧ zz = 0) ∨ (g1 = 0 ∧ zz = 1) ∨ (g1 = H ∧ zd = 0 ∧ zz = 0) ∨ (2 * H ≤ g1 ∧ zd = 0 ∧ zz = 0))
    (hhell :
      (az = 0 ∧ 0 ≤ Hell ∧ (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ≤ (g1 + yd - wp) ∧
        4 * (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) - H ≤ Hell) ∨
      (az = 0 ∧ 0 ≤ Hell ∧ (g1 + yd - wp) ≤ (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ∧
        4 * (g1 + yd - wp) - H ≤ Hell) ∨
      (16 * az ≤ -2 * H ∧ 0 ≤ Hell) ∨
      (2 * H ≤ 16 * az ∧ 16 * az ≤ 4 * H ∧ 0 ≤ Hell) ∨
      (6 * H ≤ 16 * az ∧ 0 ≤ Hell) ∨
      (16 * az ≤ 5 * H ∧ -H ≤ Hell ∧ H ≤ 16 * az - 4 * zd) ∨
      (16 * az ≤ 5 * H ∧ -H ≤ Hell ∧ H ≤ 4 * zd - 16 * az) ∨
      (7 * H ≤ 16 * az ∧ -H ≤ Hell ∧ H ≤ 16 * az - 4 * zd) ∨
      (7 * H ≤ 16 * az ∧ -H ≤ Hell ∧ H ≤ 4 * zd - 16 * az)) :
    95 * g1 - 89 * R ≤ 16 * k + 294 * x + 88 * zz + 13 * chg + 2 * Hell + (0) := by
  suffices hgoal : 95 * g1 - 89 * R - (16 * k + 294 * x + 88 * zz + 13 * chg + 2 * Hell) ≤ (0) by linarith only [hgoal]
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
  · have he2_lo : (0 : ℤ) ≤ e2 := by clear * - ho hsf hzz; omega
    rcases hhell with ⟨hr1, hr2, hr3, hr4⟩ | ⟨hr1, hr2, hr3, hr4⟩ | ⟨hr1, hr2⟩ | ⟨hr1, hr2, hr3⟩ | ⟨hr1, hr2⟩ | ⟨hr1, hr2, hr3⟩ | ⟨hr1, hr2, hr3⟩ | ⟨hr1, hr2, hr3⟩ | ⟨hr1, hr2, hr3⟩
    · linarith only [hDeq, hSeq, hVeq, hchg, hdeq, hdl, hep0, hg1, hm, ho, hr1, hr2, hratio, hsf, hwp, hzd, hzz]
    · linarith only [hDeq, hSeq, hVeq, hchg, hdeq, hdl, hep0, hg1, hm, ho, hr1, hr2, hratio, hsf, hwp, hzd, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, hchg, hdeq, hdl, hep0, hg1, hm, ho, hr1, hr2, hratio, hsf, hwp, hzd, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hchg, hdl, hep0, hg1, hloss, hm, ho, hpeq, hr3, hsc2, hsf, hwp, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hcf, hchg, hdl, hep0, hg, hg1, hm, hmp, ho, hpb2, hr3, hsf, hwp, hzz]
          · linarith only [hDeq, hcf, hchg, hdl, hep0, hg, hg1, hh, hloss, hmp, ho, hpb2, hpeq, hr3, hsc2, hsf, hwp, hwr, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr1, hdeq, hep0, hg1, hh, hloss, hp, hpb2, hpb_pos, hpeq, hr1, hr3, hratio, hsc2, hsf, hwr, hzd, hzz]
            · clear * - hDeq hH hP hSeq hVeq ha hcf hchg hchgLo hcr1 hcr2 hdeq hdl he2_lo hff hg hg1 hg1_0 hh hloss hm hmcap hmp ho hp hpb1 hpb2 hpb_pos hpeq hpl hr1 hr2 hr3 hratio hsc1 hsc2 hsf hwp hwr hyd hzd hzz hyy hep
              rcases hyy with rfl | rfl <;> rcases hep with hep | hep <;> omega
            · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr2, hdeq, hep0, hg1, hh, hloss, hp, hpb2, hpb_pos, hpeq, hr1, hr3, hratio, hsc2, hsf, hwr, hzd, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hcf, hchg, hdl, hep0, hg1, hloss, hmcap, hmp, ho, hpb2, hpeq, hr3, hsc2, hsf, hwp, hwr, hzz]
          · linarith only [hDeq, hcf, hchg, hdl, hep0, hg1, hh, hloss, hmcap, hmp, ho, hpb2, hpeq, hr3, hsc2, hsf, hwp, hwr, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, hcf, hchg, hcr1, hdeq, hep0, hg1, hh, hloss, hmp, hpb2, hpb_pos, hpeq, hr1, hr3, hratio, hsc2, hsf, hwr, hzd, hzz]
            · clear * - hDeq hH hP hSeq hVeq ha hcf hchg hchgLo hcr1 hcr2 hdeq hdl he2_lo hff hg hg1 hg1_0 hh hloss hm hmcap hmp ho hp hpb1 hpb2 hpb_pos hpeq hr1 hr2 hr3 hratio hsc1 hsc2 hsf hwp hwr hyd hzd hzz hyy hep
              rcases hyy with rfl | rfl <;> rcases hep with hep | hep <;> omega
            · linarith only [hDeq, hH, hSeq, hVeq, hcf, hchg, hcr2, hdeq, hep0, hg1, hh, hloss, hmp, hpb2, hpb_pos, hpeq, hr1, hr3, hratio, hsc2, hsf, hwr, hzd, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hchg, hdl, hep0, hg1, hloss, hm, ho, hpeq, hr2, hsc2, hsf, hwp, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hcf, hchg, hdl, hep0, hg, hg1, hm, hmp, ho, hpb2, hr2, hsf, hwp, hzz]
          · linarith only [hDeq, hcf, hchg, hdl, hep0, hg, hg1, hh, hloss, hmp, ho, hpb2, hpeq, hr2, hsc2, hsf, hwp, hwr, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr1, hdeq, hep0, hg1, hh, hloss, hp, hpb2, hpb_pos, hpeq, hr1, hr2, hratio, hsc2, hsf, hwr, hzd, hzz]
            · clear * - hDeq hH hP hSeq hVeq ha hcf hchg hchgLo hcr1 hcr2 hdeq hdl he2_lo hff hg hg1 hg1_0 hh hloss hm hmcap hmp ho hp hpb1 hpb2 hpb_pos hpeq hpl hr1 hr2 hratio hsc1 hsc2 hsf hwp hwr hyd hzd hzz hyy hep
              rcases hyy with rfl | rfl <;> rcases hep with hep | hep <;> omega
            · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr2, hdeq, hep0, hg1, hh, hloss, hp, hpb2, hpb_pos, hpeq, hr1, hr2, hratio, hsc2, hsf, hwr, hzd, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hcf, hchg, hdl, hep0, hg1, hloss, hmcap, hmp, ho, hpb2, hpeq, hr2, hsc2, hsf, hwp, hwr, hzz]
          · linarith only [hDeq, hcf, hchg, hdl, hep0, hg1, hh, hloss, hmcap, hmp, ho, hpb2, hpeq, hr2, hsc2, hsf, hwp, hwr, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, hcf, hchg, hcr1, hdeq, hep0, hg1, hh, hloss, hmp, hpb2, hpb_pos, hpeq, hr1, hr2, hratio, hsc2, hsf, hwr, hzd, hzz]
            · clear * - hDeq hH hP hSeq hVeq ha hcf hchg hchgLo hcr1 hcr2 hdeq hdl he2_lo hff hg hg1 hg1_0 hh hloss hm hmcap hmp ho hp hpb1 hpb2 hpb_pos hpeq hr1 hr2 hratio hsc1 hsc2 hsf hwp hwr hyd hzd hzz hyy hep
              rcases hyy with rfl | rfl <;> rcases hep with hep | hep <;> omega
            · linarith only [hDeq, hH, hSeq, hVeq, hcf, hchg, hcr2, hdeq, hep0, hg1, hh, hloss, hmp, hpb2, hpb_pos, hpeq, hr1, hr2, hratio, hsc2, hsf, hwr, hzd, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hSeq, hVeq, hchg, hdeq, hg1, hloss, ho, hpeq, hr2, hr3, hratio, hsc2, hsf, hwp, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hH, hSeq, hVeq, hchg, hdeq, hep0, hff, hg1, hh, hloss, ho, hp, hpeq, hpl, hr2, hr3, hratio, hsc2, hsf, hwp, hyy1, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hSeq, hVeq, hcf, hchg, hdeq, hg1, hloss, hmcap, hmp, ho, hpb2, hpeq, hr2, hr3, hratio, hsc2, hsf, hwp, hwr, hzz]
          · linarith only [hDeq, hH, hSeq, hVeq, hcf, hchg, hdeq, hep0, hg1, hh, hloss, hmcap, hmp, ho, hpb2, hpeq, hr2, hr3, hratio, hsc2, hsf, hwp, hwr, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hH, hSeq, hVeq, hcf, hchg, hdeq, hep0, hff, hg1, hh, hmp, ho, hp, hpb2, hpb_pos, hr2, hr3, hratio, hsf, hwp, hwr, hyy1, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, hchg, hdeq, hdl, hep0, hg1, hm, ho, hr2, hr3, hratio, hsf, hwp, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hSeq, hVeq, hchg, hdeq, hg1, hloss, ho, hpeq, hr2, hr3, hratio, hsc2, hsf, hwp, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hH, hSeq, hVeq, hchg, hdeq, hep0, hff, hg1, hh, hloss, ho, hp, hpeq, hpl, hr2, hr3, hratio, hsc2, hsf, hwp, hyy1, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hSeq, hVeq, hcf, hchg, hdeq, hg, hg1, hmp, ho, hpb2, hr2, hr3, hratio, hsf, hwp, hzz]
          · linarith only [hDeq, hH, hSeq, hVeq, hcf, hchg, hdeq, hep0, hg, hg1, hh, hloss, hmp, ho, hpb2, hpeq, hr2, hr3, hratio, hsc2, hsf, hwp, hwr, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hH, hSeq, hVeq, hcf, hchg, hdeq, hep0, hff, hg1, hh, hmp, ho, hp, hpb2, hpb_pos, hr2, hr3, hratio, hsf, hwp, hwr, hyy1, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, hchg, hdeq, hdl, he2_lo, hep0, hg1, hm, hr2, hr3, hratio, hwp, hzz]
  · have he2_lo : (0 : ℤ) ≤ e2 := by clear * - ho hsf hzz; omega
    rcases hhell with ⟨hr1, hr2, hr3, hr4⟩ | ⟨hr1, hr2, hr3, hr4⟩ | ⟨hr1, hr2⟩ | ⟨hr1, hr2, hr3⟩ | ⟨hr1, hr2⟩ | ⟨hr1, hr2, hr3⟩ | ⟨hr1, hr2, hr3⟩ | ⟨hr1, hr2, hr3⟩ | ⟨hr1, hr2, hr3⟩
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hchg, hdl, he2_lo, hep0, hg1, hloss, hm, hpeq, hr2, hsc2, hsf, hwp, hzz]
      · linarith only [hDeq, hSeq, hVeq, hchg, hdeq, hdl, he2_lo, hep0, hg, hg1, hloss, hpeq, hr1, hr2, hratio, hsc2, hwp, hwr, hzd, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hchg, hdl, he2_lo, hep0, hg1, hloss, hm, hpeq, hr2, hsc2, hsf, hwp, hzz]
      · linarith only [hDeq, hSeq, hVeq, hchg, hdeq, hdl, he2_lo, hep0, hg, hg1, hloss, hpeq, hr1, hr2, hratio, hsc2, hwp, hwr, hzd, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, hchg, hdeq, hdl, he2_lo, hep0, hg1, hm, hr1, hr2, hratio, hwp, hzd, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hchg, hdl, he2_lo, hep0, hg1, hloss, hm, hpeq, hr3, hsc2, hsf, hwp, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hchg, hdl, he2_lo, hep0, hff, hg1, hh, hloss, hp, hpeq, hpl, hr3, hsc2, hsf, hwp, hyy1, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hcf, hchg, hdl, he2_lo, hep0, hg, hg1, hmp, hpb2, hr3, hsc1, hsf, hwp, hwr, hzz]
          · linarith only [hDeq, hcf, hchg, hdl, he2_lo, hep0, hff, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hr3, hsc1, hsc2, hsf, hwr, hyy0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hcf, hchg, hdl, he2_lo, hep0, hff, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hr3, hsc2, hsf, hwp, hwr, hyy0, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hchg, hdl, he2_lo, hep0, hg1, hloss, hm, hpeq, hr2, hsc2, hsf, hwp, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hchg, hdl, he2_lo, hep0, hff, hg1, hh, hloss, hp, hpeq, hpl, hr2, hsc2, hsf, hwp, hyy1, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hcf, hchg, hdl, he2_lo, hep0, hg, hg1, hmp, hpb2, hr2, hsc1, hsf, hwp, hwr, hzz]
          · linarith only [hDeq, hcf, hchg, hdl, he2_lo, hep0, hff, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hr2, hsc1, hsc2, hsf, hwr, hyy0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hcf, hchg, hdl, he2_lo, hep0, hff, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hr2, hsc2, hsf, hwp, hwr, hyy0, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hSeq, hVeq, hchg, hdeq, he2_lo, hg1, hloss, hpeq, hr2, hr3, hratio, hsc2, hsf, hwp, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hH, hSeq, hVeq, hchg, hdeq, he2_lo, hep0, hff, hg1, hh, hloss, hp, hpeq, hpl, hr2, hr3, hratio, hsc2, hsf, hwp, hyy1, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hSeq, hVeq, hcf, hchg, hdeq, he2_lo, hg, hg1, hmp, hpb2, hr2, hr3, hratio, hwp, hzz]
          · linarith only [hDeq, hH, hSeq, hVeq, hcf, hchg, hdeq, he2_lo, hep0, hff, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hr2, hr3, hratio, hsc1, hsc2, hsf, hwr, hyy0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hH, hSeq, hVeq, hcf, hchg, hdeq, he2_lo, hep0, hff, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hr2, hr3, hratio, hsc2, hsf, hwp, hwr, hyy0, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, hchg, hdeq, hdl, he2_lo, hep0, hg1, hm, hr2, hr3, hratio, hwp, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hSeq, hVeq, hchg, hdeq, he2_lo, hg1, hloss, hpeq, hr2, hr3, hratio, hsc2, hsf, hwp, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hH, hSeq, hVeq, hchg, hdeq, he2_lo, hep0, hff, hg1, hh, hloss, hp, hpeq, hpl, hr2, hr3, hratio, hsc2, hsf, hwp, hyy1, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hSeq, hVeq, hcf, hchg, hdeq, he2_lo, hg, hg1, hmp, hpb2, hr2, hr3, hratio, hwp, hzz]
          · linarith only [hDeq, hH, hSeq, hVeq, hcf, hchg, hdeq, he2_lo, hep0, hff, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hr2, hr3, hratio, hsc1, hsc2, hsf, hwr, hyy0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hH, hSeq, hVeq, hcf, hchg, hdeq, he2_lo, hep0, hg1, hh, hloss, hmp, hpb2, hpb_pos, hpeq, hr2, hr3, hratio, hsc2, hsf, hwp, hwr, hzz]
    · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchg, hdeq, hdl, he2_lo, hep0, hg1, hm, hr2, hr3, hratio, hzz]
  · have he2_lo : (0 : ℤ) ≤ e2 := by clear * - ho hsf hzz; omega
    rcases hhell with ⟨hr1, hr2, hr3, hr4⟩ | ⟨hr1, hr2, hr3, hr4⟩ | ⟨hr1, hr2⟩ | ⟨hr1, hr2, hr3⟩ | ⟨hr1, hr2⟩ | ⟨hr1, hr2, hr3⟩ | ⟨hr1, hr2, hr3⟩ | ⟨hr1, hr2, hr3⟩ | ⟨hr1, hr2, hr3⟩
    · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hdeq, hdl, hep0, hg1, hm, ho, hr1, hr4, hratio, hsf, hwp, hzd, hzz]
    · linarith only [hDeq, hP, hSeq, hVeq, hcf, hchgLo, hdeq, hdl, he2_lo, hep0, hg1, hm, hr1, hr4, hratio, hyd, hzd, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, hchg, hdeq, hdl, hep0, hg1, hm, ho, hr1, hr2, hratio, hsf, hwp, hzd, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hSeq, hVeq, hchg, hdeq, hg1, hloss, ho, hpeq, hr1, hr3, hratio, hsc2, hsf, hwp, hzd0, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hdeq, hep0, hff, hg1, hloss, ho, hp, hpb1, hpeq, hr1, hr3, hratio, hsc2, hsf, hwp, hyy1, hzd0, hzz]
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr1, hdeq, hep0, hg, hg1, hloss, ho, hp, hpeq, hr1, hr3, hratio, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr1, hcr2, hdeq, hep0, hff, hg1, hh, ho, hpl, hr1, hr3, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr1, hcr2, hdeq, hep0, hff, hg1, hh, ho, hpl, hr1, hr3, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr1, hdeq, hep0, hg1, hh, hloss, hp, hpb2, hpb_pos, hpeq, hr1, hr3, hratio, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr1, hcr2, hdeq, hep0, hff, hg1, hh, ho, hpl, hr1, hr3, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr1, hcr2, hdeq, hep0, hff, hg1, hh, ho, hpl, hr1, hr3, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hdeq, hdl, hep0, hg1, hloss, hmcap, hp, hpeq, hr2, hr3, hratio, hsc2, hsf, hzd, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hSeq, hVeq, hchg, hdeq, hg1, hloss, ho, hpeq, hr1, hr2, hratio, hsc2, hsf, hwp, hzd0, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hdeq, hep0, hff, hg1, hloss, ho, hp, hpb1, hpeq, hr1, hr2, hratio, hsc2, hsf, hwp, hyy1, hzd0, hzz]
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr1, hdeq, hep0, hg1, hloss, hmcap, hp, hpeq, hr1, hr2, hratio, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr1, hcr2, hdeq, hep0, hff, hg1, hh, ho, hpl, hr1, hr2, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr1, hcr2, hdeq, hep0, hff, hg1, hh, ho, hpl, hr1, hr2, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr1, hdeq, hep0, hg1, hh, hloss, hp, hpb2, hpb_pos, hpeq, hr1, hr2, hratio, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr1, hcr2, hdeq, hep0, hff, hg1, hh, ho, hpl, hr1, hr2, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr1, hcr2, hdeq, hep0, hff, hg1, hh, ho, hpl, hr1, hr2, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hSeq, hVeq, ha, hcf, hchg, hdeq, hg1, hloss, hmcap, hmp, hp, hpb2, hpeq, hr1, hr2, hratio, hsc2, hsf, hwr, hzd0, hzz]
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hSeq, hVeq, hcf, hchg, hcr1, hdeq, hep0, hg1, hh, hloss, hmcap, hmp, hpb2, hpeq, hr1, hr2, hratio, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hcf, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hmp, ho, hp, hpb2, hr2, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hcf, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hmp, ho, hp, hpb2, hr2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hSeq, hVeq, hcf, hchg, hcr1, hdeq, hep0, hg1, hh, hloss, hmp, hpb2, hpb_pos, hpeq, hr1, hr2, hratio, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hcf, hchg, hcr1, hdl, hep0, hff, hg1, hh, hmp, ho, hp, hpb2, hpb_pos, hr2, hsf, hwr, hyd, hyy1, hzz]
            · linarith only [hDeq, hH, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, ho, hp, hpb2, hpb_pos, hr2, hsf, hwr, hyd, hyy1, hzd, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hSeq, hVeq, hchg, hdeq, hg1, hloss, ho, hpeq, hr2, hr3, hratio, hsc2, hsf, hwp, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hSeq, hVeq, hchg, hcr1, hdeq, hep0, hg, hg1, hloss, ho, hp, hpeq, hr2, hr3, hratio, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hcr1, hcr2, hdeq, hep1, hff, hg1, hp, hpb1, hpl, hr2, hr3, hratio, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hcr1, hcr2, hdeq, hep1, hff, hg1, hp, hpb1, hpl, hr2, hr3, hratio, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hSeq, hVeq, hchg, hcr1, hdeq, hep0, hg, hg1, hloss, ho, hp, hpeq, hr2, hr3, hratio, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr1, hcr2, hdeq, hep0, hff, hg1, hh, ho, hpl, hr2, hr3, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr1, hcr2, hdeq, hep0, hff, hg1, hh, ho, hpl, hr2, hr3, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hSeq, hVeq, hchg, hcr1, hdeq, hep0, hg1, hh, hloss, hp, hpb2, hpb_pos, hpeq, hr2, hr3, hratio, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr1, hcr2, hdeq, hep0, hff, hg1, hh, ho, hpl, hr2, hr3, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr1, hcr2, hdeq, hep0, hff, hg1, hh, ho, hpl, hr2, hr3, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hSeq, hVeq, ha, hchg, hcr1, hdeq, hdl, hep0, hg1, hloss, hp, hpeq, hr1, hr2, hratio, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hcr1, hcr2, hdeq, hdl, hep0, hff, hg1, hp, hpb1, hr1, hr2, hratio, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hcr1, hcr2, hdeq, hdl, hep0, hff, hg1, hp, hpb1, hr1, hr2, hratio, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hSeq, hVeq, ha, hchg, hcr1, hdeq, hdl, hep0, hg1, hloss, hp, hpeq, hr1, hr2, hratio, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr1, hcr2, hdeq, hdl, hep0, hff, hg1, hh, ho, hp, hr1, hr2, hratio, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr1, hcr2, hdeq, hdl, hep0, hff, hg1, hh, ho, hp, hr1, hr2, hratio, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hSeq, hVeq, ha, hchg, hcr1, hdeq, hdl, hep0, hg1, hloss, hp, hpeq, hr1, hr2, hratio, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr1, hcr2, hdeq, hdl, hep0, hff, hg1, hh, ho, hp, hr1, hr2, hratio, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr1, hcr2, hdeq, hdl, hep0, hff, hg1, hh, ho, hp, hr1, hr2, hratio, hsf, hwr, hyd, hyy1, hzd0, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, hchg, hdeq, hdl, hep0, hg1, hm, ho, hr2, hr3, hratio, hsf, hwp, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hSeq, hVeq, hchg, hdeq, hg1, hloss, ho, hpeq, hr1, hr2, hratio, hsc2, hsf, hwp, hzd0, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hdeq, hep0, hff, hg1, hloss, ho, hp, hpb1, hpeq, hr1, hr2, hratio, hsc2, hsf, hwp, hyy1, hzd0, hzz]
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr1, hdeq, hep0, hg, hg1, hloss, ho, hp, hpeq, hr1, hr2, hratio, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr1, hcr2, hdeq, hep0, hff, hg1, hh, ho, hpl, hr1, hr2, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr1, hcr2, hdeq, hep0, hff, hg1, hh, ho, hpl, hr1, hr2, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr1, hdeq, hep0, hg1, hh, hloss, hp, hpb2, hpb_pos, hpeq, hr1, hr2, hratio, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr1, hcr2, hdeq, hep0, hff, hg1, hh, ho, hpl, hr1, hr2, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr1, hcr2, hdeq, hep0, hff, hg1, hh, ho, hpl, hr1, hr2, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hSeq, hVeq, ha, hcf, hchg, hdeq, hg1, hloss, hmcap, hmp, hp, hpb2, hpeq, hr1, hr2, hratio, hsc2, hsf, hwr, hzd0, hzz]
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, hcf, hchg, hcr1, hdeq, hep0, hg1, hh, hloss, hmcap, hmp, hpb2, hpeq, hr1, hr2, hratio, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hcf, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hmp, ho, hp, hpb2, hr2, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hcf, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hmp, ho, hp, hpb2, hr2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, hcf, hchg, hcr1, hdeq, hep0, hg1, hh, hloss, hmp, hpb2, hpb_pos, hpeq, hr1, hr2, hratio, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hcf, hchg, hcr1, hdl, hep0, hff, hg1, hh, hmp, ho, hp, hpb2, hpb_pos, hr2, hsf, hwr, hyd, hyy1, hzz]
            · linarith only [hDeq, hH, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, ho, hp, hpb2, hpb_pos, hr2, hsf, hwr, hyd, hyy1, hzd, hzz]
    · linarith only [hH, hr1, hr3, hzd0]
  · have he2_lo : (0 : ℤ) ≤ e2 := by clear * - ho hsf hzz; omega
    rcases hhell with ⟨hr1, hr2, hr3, hr4⟩ | ⟨hr1, hr2, hr3, hr4⟩ | ⟨hr1, hr2⟩ | ⟨hr1, hr2, hr3⟩ | ⟨hr1, hr2⟩ | ⟨hr1, hr2, hr3⟩ | ⟨hr1, hr2, hr3⟩ | ⟨hr1, hr2, hr3⟩ | ⟨hr1, hr2, hr3⟩
    · linarith only [hDeq, hH, hSeq, hVeq, ha, hchgLo, hdeq, hdl, hep0, hg1, hm, ho, hr1, hr4, hratio, hsf, hwp, hzd, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hdeq, hdl, hep0, hg1, hm, ho, hr1, hr4, hratio, hsf, hwp, hyd, hzd, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hdeq, hdl, hep0, hg1, hm, ho, hr1, hr2, hratio, hsf, hwp, hzd, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hdeq, hg1, hloss, ho, hpeq, hr1, hr3, hratio, hsc2, hsf, hwp, hzd0, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hSeq, hVeq, ha, hchgLo, hdeq, hep0, hff, hg1, hloss, ho, hp, hpb1, hpeq, hr1, hr3, hratio, hsc2, hsf, hwp, hyy1, hzd0, hzz]
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hcr1, hdeq, hep0, hg, hg1, hloss, ho, hp, hpeq, hr1, hr3, hratio, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hcr1, hcr2, hdeq, hep0, hff, hg1, hh, ho, hpl, hr1, hr3, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hcr1, hcr2, hdeq, hep0, hff, hg1, hh, ho, hpl, hr1, hr3, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hcr1, hdeq, hep0, hg1, hh, hloss, hp, hpb2, hpb_pos, hpeq, hr1, hr3, hratio, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hcr1, hcr2, hdeq, hep0, hff, hg1, hh, ho, hpl, hr1, hr3, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hcr1, hcr2, hdeq, hep0, hff, hg1, hh, ho, hpl, hr1, hr3, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · linarith only [hDeq, hH, hSeq, hVeq, ha, hchgLo, hdeq, hdl, hep0, hg1, hloss, hmcap, hp, hpeq, hr2, hr3, hratio, hsc2, hsf, hzd, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hdeq, hg1, hloss, ho, hpeq, hr1, hr2, hratio, hsc2, hsf, hwp, hzd0, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hSeq, hVeq, ha, hchgLo, hdeq, hep0, hff, hg1, hloss, ho, hp, hpb1, hpeq, hr1, hr2, hratio, hsc2, hsf, hwp, hyy1, hzd0, hzz]
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hcr1, hdeq, hep0, hg, hg1, hloss, ho, hp, hpeq, hr1, hr2, hratio, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hcr1, hcr2, hdeq, hep0, hff, hg1, hh, ho, hpl, hr1, hr2, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hcr1, hcr2, hdeq, hep0, hff, hg1, hh, ho, hpl, hr1, hr2, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hcr1, hdeq, hep0, hg1, hh, hloss, hp, hpb2, hpb_pos, hpeq, hr1, hr2, hratio, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hcr1, hcr2, hdeq, hep0, hff, hg1, hh, ho, hpl, hr1, hr2, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hcr1, hcr2, hdeq, hep0, hff, hg1, hh, ho, hpl, hr1, hr2, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, ha, hcf, hchgLo, hdl, hep0, hg1, hloss, hmcap, hmp, hp, hpb2, hpeq, hr2, hsc2, hsf, hwr, hzz]
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, ha, hchgLo, hcr1, hdl, hep0, hg1, hloss, hmcap, hp, hpeq, hr2, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hcf, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hmp, ho, hp, hpb2, hr2, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hcf, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hmp, ho, hp, hpb2, hr2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, ha, hchgLo, hcr1, hdl, hep0, hg1, hh, hloss, hp, hpb2, hpb_pos, hpeq, hr2, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hcf, hchgLo, hcr1, hdl, hep0, hff, hg1, hh, hmp, ho, hp, hpb2, hpb_pos, hr2, hsf, hwr, hyd, hyy1, hzz]
            · linarith only [hDeq, hH, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, ho, hp, hpb2, hpb_pos, hr2, hsf, hwr, hyd, hyy1, hzd, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hdeq, hg1, hloss, ho, hpeq, hr2, hr3, hratio, hsc2, hsf, hwp, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hSeq, hVeq, ha, hchgLo, hdeq, hep0, hff, hg1, hloss, ho, hp, hpb1, hpeq, hr2, hr3, hratio, hsc2, hsf, hwp, hyy1, hzz]
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hcr1, hdeq, hep0, hg, hg1, hloss, ho, hp, hpeq, hr2, hr3, hratio, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hcr1, hcr2, hdeq, hep0, hff, hg1, hh, ho, hpl, hr2, hr3, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hcr1, hcr2, hdeq, hep0, hff, hg1, hh, ho, hpl, hr2, hr3, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hcr1, hdeq, hep0, hg1, hh, hloss, hp, hpb2, hpb_pos, hpeq, hr2, hr3, hratio, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hcr1, hcr2, hdeq, hep0, hff, hg1, hh, ho, hpl, hr2, hr3, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hcr1, hcr2, hdeq, hep0, hff, hg1, hh, ho, hpl, hr2, hr3, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · linarith only [hDeq, hH, hSeq, hVeq, ha, hchgLo, hdeq, hdl, hep0, hg1, hloss, hmcap, hp, hpeq, hr1, hr2, hratio, hsc2, hsf, hzd, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hdeq, hdl, hep0, hg1, hm, ho, hr2, hr3, hratio, hsf, hwp, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hdeq, hg1, hloss, ho, hpeq, hr1, hr2, hratio, hsc2, hsf, hwp, hzd0, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hSeq, hVeq, ha, hchgLo, hdeq, hep0, hff, hg1, hloss, ho, hp, hpb1, hpeq, hr1, hr2, hratio, hsc2, hsf, hwp, hyy1, hzd0, hzz]
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hcr1, hdeq, hep0, hg, hg1, hloss, ho, hp, hpeq, hr1, hr2, hratio, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hcr1, hcr2, hdeq, hep0, hff, hg1, hh, ho, hpl, hr1, hr2, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hcr1, hcr2, hdeq, hep0, hff, hg1, hh, ho, hpl, hr1, hr2, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hcr1, hdeq, hep0, hg1, hh, hloss, hp, hpb2, hpb_pos, hpeq, hr1, hr2, hratio, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hcr1, hcr2, hdeq, hep0, hff, hg1, hh, ho, hpl, hr1, hr2, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hcr1, hcr2, hdeq, hep0, hff, hg1, hh, ho, hpl, hr1, hr2, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, ha, hcf, hchgLo, hdl, hep0, hg1, hloss, hmcap, hmp, hp, hpb2, hpeq, hr2, hsc2, hsf, hwr, hzz]
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, ha, hchgLo, hcr1, hdl, hep0, hg1, hloss, hmcap, hp, hpeq, hr2, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hcf, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hmp, ho, hp, hpb2, hr2, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hcf, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hmp, ho, hp, hpb2, hr2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, ha, hchgLo, hcr1, hdl, hep0, hg1, hh, hloss, hp, hpb2, hpb_pos, hpeq, hr2, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hcf, hchgLo, hcr1, hdl, hep0, hff, hg1, hh, hmp, ho, hp, hpb2, hpb_pos, hr2, hsf, hwr, hyd, hyy1, hzz]
            · linarith only [hDeq, hH, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, ho, hp, hpb2, hpb_pos, hr2, hsf, hwr, hyd, hyy1, hzd, hzz]
    · linarith only [hH, hr1, hr3, hzd0]
private theorem lossHasse6416_high_int
    (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb : ℤ)
    (ha : a = 0) (hh : 0 ≤ h) (ho : 0 ≤ o) (hg : 0 ≤ g) (hg1_0 : 0 ≤ g1)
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
    (hloss : loss = -(o + 2 * fw)) (hDeq : x = e2 + wp) (hVeq : Vv = kr - 2 * x)
    (hSeq : sc = k + R - g1)
    (hres : 0 ≤ a + zz + 4 * sc)
    (horigY : (g = 0 ∧ yy = 0) ∨ (1 ≤ g ∧ yy = 1))
    (chg H az Hell : ℤ) (hH : 16 ≤ H) (hchg : 0 ≤ chg) (hchgLo : g1 - H ≤ chg)
    (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz)
    (hg1c : (g1 = 0 ∧ zz = 0) ∨ (g1 = H ∧ zd = 0 ∧ zz = 1) ∨ (2 * H ≤ g1 ∧ zd = 0 ∧ zz = 1))
    (hhell :
      (az = 0 ∧ 0 ≤ Hell ∧ (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ≤ (g1 + yd - wp) ∧
        4 * (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) - H ≤ Hell) ∨
      (az = 0 ∧ 0 ≤ Hell ∧ (g1 + yd - wp) ≤ (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ∧
        4 * (g1 + yd - wp) - H ≤ Hell) ∨
      (16 * az ≤ -2 * H ∧ 0 ≤ Hell) ∨
      (2 * H ≤ 16 * az ∧ 16 * az ≤ 4 * H ∧ 0 ≤ Hell) ∨
      (6 * H ≤ 16 * az ∧ 0 ≤ Hell) ∨
      (16 * az ≤ 5 * H ∧ -H ≤ Hell ∧ H ≤ 16 * az - 4 * zd) ∨
      (16 * az ≤ 5 * H ∧ -H ≤ Hell ∧ H ≤ 4 * zd - 16 * az) ∨
      (7 * H ≤ 16 * az ∧ -H ≤ Hell ∧ H ≤ 16 * az - 4 * zd) ∨
      (7 * H ≤ 16 * az ∧ -H ≤ Hell ∧ H ≤ 4 * zd - 16 * az)) :
    95 * g1 - 89 * R ≤ 16 * k + 294 * x + 88 * zz + 13 * chg + 2 * Hell + (0) := by
  suffices hgoal : 95 * g1 - 89 * R - (16 * k + 294 * x + 88 * zz + 13 * chg + 2 * Hell) ≤ (0) by linarith only [hgoal]
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
  · have he2_lo : (0 : ℤ) ≤ e2 := by clear * - ho hsf hzz; omega
    rcases hhell with ⟨hr1, hr2, hr3, hr4⟩ | ⟨hr1, hr2, hr3, hr4⟩ | ⟨hr1, hr2⟩ | ⟨hr1, hr2, hr3⟩ | ⟨hr1, hr2⟩ | ⟨hr1, hr2, hr3⟩ | ⟨hr1, hr2, hr3⟩ | ⟨hr1, hr2, hr3⟩ | ⟨hr1, hr2, hr3⟩
    · linarith only [hDeq, hSeq, hVeq, ha, hchg, hdeq, he2_lo, hg1, hr1, hr2, hratio, hres, hwp, hzd, hzz]
    · linarith only [hDeq, hSeq, hVeq, ha, hchg, hdeq, he2_lo, hg1, hr1, hr2, hratio, hres, hwp, hzd, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, hchg, hdeq, hdl, he2_lo, hep0, hg1, hm, hr1, hr2, hratio, hwp, hzd, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hSeq, ha, hchg, hg1, hloss, ho, hpeq, hr3, hres, hsc2, hsf, hwp, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hSeq, ha, hchg, hep0, hg1, hm, ho, hpl, hr3, hres, hsf, hwp, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, ha, hcf, hchg, hdl, hep0, hg1, hmcap, hmp, ho, hp, hpb2, hr3, hsf, hwp, hwr, hzz]
          · linarith only [hDeq, ha, hcf, hchg, hdl, hep0, hff, hg1, hmcap, hmp, ho, hp, hpb2, hr3, hsf, hwp, hwr, hyy0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, ha, hcf, hchg, hdl, hep0, hff, hg1, hmp, ho, hp, hpb2, hpb_pos, hr3, hsf, hwp, hwr, hyy0, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hSeq, ha, hchg, hg1, hloss, ho, hpeq, hr2, hres, hsc2, hsf, hwp, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hSeq, ha, hchg, hep0, hg1, hm, ho, hpl, hr2, hres, hsf, hwp, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, ha, hcf, hchg, hdl, hep0, hg1, hmcap, hmp, ho, hp, hpb2, hr2, hsf, hwp, hwr, hzz]
          · linarith only [hDeq, ha, hcf, hchg, hdl, hep0, hff, hg1, hmcap, hmp, ho, hp, hpb2, hr2, hsf, hwp, hwr, hyy0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, ha, hcf, hchg, hdl, hep0, hff, hg1, hmp, ho, hp, hpb2, hpb_pos, hr2, hsf, hwp, hwr, hyy0, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hSeq, hVeq, hchg, hdeq, hg1, hloss, ho, hpeq, hr2, hr3, hratio, hsc2, hsf, hwp, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hdeq, hep0, hg1, hm, ho, hpl, hr2, hr3, hratio, hsf, hwp, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hSeq, hVeq, ha, hcf, hchg, hdeq, hg1, hmcap, hmp, ho, hp, hpb2, hr2, hr3, hratio, hsf, hwp, hwr, hzz]
          · linarith only [hDeq, hH, hSeq, hVeq, ha, hcf, hchg, hdeq, hep0, hff, hg1, hmcap, hmp, ho, hp, hpb2, hr2, hr3, hratio, hsf, hwp, hwr, hyy0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hH, hSeq, hVeq, ha, hcf, hchg, hdeq, hep0, hff, hg1, hmp, ho, hp, hpb2, hpb_pos, hr2, hr3, hratio, hsf, hwp, hwr, hyy0, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, hchg, hdeq, hdl, he2_lo, hep0, hg1, hm, hr2, hr3, hratio, hwp, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hSeq, hVeq, hchg, hdeq, hg1, hloss, ho, hpeq, hr2, hr3, hratio, hsc2, hsf, hwp, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hdeq, hep0, hg1, hm, ho, hpl, hr2, hr3, hratio, hsf, hwp, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hSeq, hVeq, hcf, hchg, hdeq, hg, hg1, hmp, ho, hpb2, hr2, hr3, hratio, hsf, hwp, hzz]
          · linarith only [hDeq, hH, hSeq, hVeq, ha, hcf, hchg, hdeq, hep0, hff, hg1, hmcap, hmp, ho, hp, hpb2, hr2, hr3, hratio, hsf, hwp, hwr, hyy0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hH, hSeq, hVeq, ha, hcf, hchg, hdeq, hep0, hff, hg1, hmp, ho, hp, hpb2, hpb_pos, hr2, hr3, hratio, hsf, hwp, hwr, hyy0, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, hchg, hdeq, hdl, he2_lo, hep0, hg1, hm, hr2, hr3, hratio, hwp, hzz]
  · have he2_lo : (0 : ℤ) ≤ e2 := by clear * - ho hsf hzz; omega
    rcases hhell with ⟨hr1, hr2, hr3, hr4⟩ | ⟨hr1, hr2, hr3, hr4⟩ | ⟨hr1, hr2⟩ | ⟨hr1, hr2, hr3⟩ | ⟨hr1, hr2⟩ | ⟨hr1, hr2, hr3⟩ | ⟨hr1, hr2, hr3⟩ | ⟨hr1, hr2, hr3⟩ | ⟨hr1, hr2, hr3⟩
    · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hdeq, he2_lo, hg1, hr1, hr4, hratio, hres, hwp, hzd, hzz]
    · linarith only [hDeq, hP, hSeq, hVeq, ha, hcf, hchgLo, hdeq, he2_lo, hg1, hr1, hr4, hratio, hres, hyd, hzd0, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, hchg, hdeq, hdl, he2_lo, hep0, hg1, hm, hr1, hr2, hratio, hwp, hzd, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hSeq, hVeq, hchg, hdeq, he2_lo, hg1, hloss, hpeq, hr1, hr3, hratio, hsc2, hsf, hwp, hzd0, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hdeq, he2_lo, hep0, hff, hg1, hloss, hp, hpb1, hpeq, hr1, hr3, hratio, hsc2, hsf, hwp, hyy1, hzd0, hzz]
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hcr1, hdeq, he2_lo, hep0, hff, hg1, hloss, hp, hpb1, hpeq, hr1, hr3, hratio, hsc2, hsf, hwr, hyy0, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hcr1, hcr2, hdeq, he2_lo, hep0, hg1, hpl, hr1, hr3, hratio, hsc1, hsf, hwr, hyd, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hcr1, hcr2, hdeq, he2_lo, hep0, hg1, hpl, hr1, hr3, hratio, hsc1, hsf, hwr, hyd, hzd0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hcr1, hdeq, he2_lo, hep0, hff, hg1, hloss, hp, hpb2, hpb_pos, hpeq, hr1, hr3, hratio, hsc2, hsf, hwr, hyy0, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hcr1, hcr2, hdeq, he2_lo, hep0, hg1, hpl, hr1, hr3, hratio, hsc1, hsf, hwr, hyd, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hcr1, hcr2, hdeq, he2_lo, hep0, hg1, hpl, hr1, hr3, hratio, hsc1, hsf, hwr, hyd, hzd0, hzz]
        · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hdeq, hdl, hep0, hg1, hloss, hp, hpeq, hr2, hr3, hratio, hres, hsc2, hsf, hzd, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hSeq, hVeq, hchg, hdeq, he2_lo, hg1, hloss, hpeq, hr1, hr2, hratio, hsc2, hsf, hwp, hzd0, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hdeq, he2_lo, hep0, hff, hg1, hloss, hp, hpb1, hpeq, hr1, hr2, hratio, hsc2, hsf, hwp, hyy1, hzd0, hzz]
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hcr1, hdeq, he2_lo, hep0, hff, hg1, hloss, hp, hpb1, hpeq, hr1, hr2, hratio, hsc2, hsf, hwr, hyy0, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hcr1, hcr2, hdeq, he2_lo, hep0, hg1, hpl, hr1, hr2, hratio, hsc1, hsf, hwr, hyd, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hcr1, hcr2, hdeq, he2_lo, hep0, hg1, hpl, hr1, hr2, hratio, hsc1, hsf, hwr, hyd, hzd0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hcr1, hdeq, he2_lo, hep0, hff, hg1, hloss, hp, hpb2, hpb_pos, hpeq, hr1, hr2, hratio, hsc2, hsf, hwr, hyy0, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hcr1, hcr2, hdeq, he2_lo, hep0, hg1, hpl, hr1, hr2, hratio, hsc1, hsf, hwr, hyd, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hcr1, hcr2, hdeq, he2_lo, hep0, hg1, hpl, hr1, hr2, hratio, hsc1, hsf, hwr, hyd, hzd0, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hSeq, hVeq, ha, hcf, hchg, hdeq, hg1, hloss, hmcap, hmp, hp, hpb2, hpeq, hr1, hr2, hratio, hsc2, hsf, hwr, hzd0, hzz]
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hSeq, hVeq, ha, hchg, hcr1, hdeq, he2_lo, hep0, hff, hg1, hloss, hp, hpb1, hpeq, hr1, hr2, hratio, hsc2, hsf, hwr, hyy0, hzd, hzz]
            · linarith only [hDeq, hH, ha, hcf, hchg, hcr1, hdl, he2_lo, hep0, hff, hg1, hmp, hp, hpb1, hpb2, hr2, hsf, hwr, hyd, hyy0, hzz]
            · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, he2_lo, hep0, hff, hg1, hp, hpb1, hr2, hsf, hwr, hyd, hyy0, hzd, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hSeq, hVeq, ha, hchg, hcr1, hdeq, he2_lo, hep0, hff, hg1, hloss, hp, hpb2, hpb_pos, hpeq, hr1, hr2, hratio, hsc2, hsf, hwr, hyy0, hzd, hzz]
            · linarith only [hDeq, hH, ha, hcf, hchg, hcr1, hdl, he2_lo, hep0, hff, hg1, hmp, hp, hpb2, hpb_pos, hr2, hsf, hwr, hyd, hyy0, hzz]
            · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, he2_lo, hep0, hff, hg1, hp, hpb2, hpb_pos, hr2, hsf, hwr, hyd, hyy0, hzd, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hSeq, hVeq, hchg, hdeq, he2_lo, hg1, hloss, hpeq, hr2, hr3, hratio, hsc2, hsf, hwp, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hSeq, hVeq, hchg, hcr1, hdeq, he2_lo, hep0, hg, hg1, hloss, hp, hpeq, hr2, hr3, hratio, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hcr1, hcr2, hdeq, hep1, hff, hg1, hp, hpb1, hpl, hr2, hr3, hratio, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hcr1, hcr2, hdeq, hep1, hff, hg1, hp, hpb1, hpl, hr2, hr3, hratio, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hSeq, hVeq, ha, hchg, hcr1, hdeq, he2_lo, hep0, hff, hg1, hloss, hp, hpb1, hpeq, hr2, hr3, hratio, hsc2, hsf, hwr, hyy0, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hcr1, hcr2, hdeq, he2_lo, hep0, hg1, hpl, hr2, hr3, hratio, hsc1, hsf, hwr, hyd, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hcr1, hcr2, hdeq, he2_lo, hep0, hg1, hpl, hr2, hr3, hratio, hsc1, hsf, hwr, hyd, hzd0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hSeq, hVeq, ha, hchg, hcr1, hdeq, he2_lo, hep0, hff, hg1, hloss, hp, hpb2, hpb_pos, hpeq, hr2, hr3, hratio, hsc2, hsf, hwr, hyy0, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hcr1, hcr2, hdeq, he2_lo, hep0, hg1, hpl, hr2, hr3, hratio, hsc1, hsf, hwr, hyd, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hcr1, hcr2, hdeq, he2_lo, hep0, hg1, hpl, hr2, hr3, hratio, hsc1, hsf, hwr, hyd, hzd0, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · rcases horigY with ⟨hy0, hy1⟩ | ⟨hy0, hy1⟩
              · clear * - hDeq hH hP hSeq hVeq ha hcf hchg hchgLo hcr1 hcr2 hdeq hdl he2_lo hff hg hg1 hg1_0 hh hloss hm hmcap hmp ho hp hpb1 hpb2 hpeq hr1 hr2 hr3 hratio hres hsc1 hsc2 hsf hwp hwr hy0 hy1 hyd hzd hzd0 hzz hyy hep
                rcases hyy with rfl | rfl <;> rcases hep with hep | hep <;> omega
              · clear * - hDeq hH hP hSeq hVeq ha hcf hchg hchgLo hcr1 hcr2 hdeq hdl he2_lo hff hg hg1 hg1_0 hh hloss hm hmcap hmp ho hp hpb1 hpb2 hpeq hr1 hr2 hr3 hratio hres hsc1 hsc2 hsf hwp hwr hy0 hy1 hyd hzd hzd0 hzz hyy hep
                rcases hyy with rfl | rfl <;> rcases hep with hep | hep <;> omega
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hcr1, hcr2, hdeq, hdl, hep0, hff, hg1, hp, hpb1, hr1, hr2, hratio, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hcr1, hcr2, hdeq, hdl, hep0, hff, hg1, hp, hpb1, hr1, hr2, hratio, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · rcases horigY with ⟨hy0, hy1⟩ | ⟨hy0, hy1⟩
              · linarith only [hDeq, hH, hSeq, hVeq, ha, hcr1, hdeq, hep0, hff, hg1, hloss, hp, hpb1, hpeq, hr1, hratio, hres, hsc2, hsf, hwr, hy0, hy1, hzd0, hzz]
              · clear * - hDeq hH hP hSeq hVeq ha hcf hchg hchgLo hcr1 hcr2 hdeq hdl he2_lo hff hg hg1 hg1_0 hh hloss hm hmcap hmp ho hp hpb1 hpb2 hpeq hr1 hr2 hr3 hratio hres hsc1 hsc2 hsf hwp hwr hy0 hy1 hyd hzd hzd0 hzz hyy hep
                rcases hyy with rfl | rfl <;> rcases hep with hep | hep <;> omega
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hcr1, hcr2, hdeq, hdl, he2_lo, hep0, hg1, hp, hr1, hr2, hratio, hsf, hwr, hyd, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hcr1, hcr2, hdeq, hdl, he2_lo, hep0, hg1, hp, hr1, hr2, hratio, hsf, hwr, hyd, hzd0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · rcases horigY with ⟨hy0, hy1⟩ | ⟨hy0, hy1⟩
              · linarith only [hDeq, hH, hSeq, hVeq, ha, hcr1, hdeq, hep0, hff, hg1, hloss, hp, hpb1, hpeq, hr1, hratio, hres, hsc2, hsf, hwr, hy0, hy1, hzd0, hzz]
              · clear * - hDeq hH hP hSeq hVeq ha hcf hchg hchgLo hcr1 hcr2 hdeq hdl he2_lo hff hg hg1 hg1_0 hh hloss hm hmcap hmp ho hp hpb1 hpb2 hpb_pos hpeq hr1 hr2 hr3 hratio hres hsc1 hsc2 hsf hwp hwr hy0 hy1 hyd hzd hzd0 hzz hyy hep
                rcases hyy with rfl | rfl <;> rcases hep with hep | hep <;> omega
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hcr1, hcr2, hdeq, hdl, he2_lo, hep0, hg1, hp, hr1, hr2, hratio, hsf, hwr, hyd, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hcr1, hcr2, hdeq, hdl, he2_lo, hep0, hg1, hp, hr1, hr2, hratio, hsf, hwr, hyd, hzd0, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, hchg, hdeq, hdl, he2_lo, hep0, hg1, hm, hr2, hr3, hratio, hwp, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hSeq, hVeq, hchg, hdeq, he2_lo, hg1, hloss, hpeq, hr1, hr2, hratio, hsc2, hsf, hwp, hzd0, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hdeq, he2_lo, hep0, hff, hg1, hloss, hp, hpb1, hpeq, hr1, hr2, hratio, hsc2, hsf, hwp, hyy1, hzd0, hzz]
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hcr1, hdeq, he2_lo, hep0, hff, hg1, hloss, hp, hpb1, hpeq, hr1, hr2, hratio, hsc2, hsf, hwr, hyy0, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hcr1, hcr2, hdeq, he2_lo, hep0, hg1, hpl, hr1, hr2, hratio, hsc1, hsf, hwr, hyd, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hcr1, hcr2, hdeq, he2_lo, hep0, hg1, hpl, hr1, hr2, hratio, hsc1, hsf, hwr, hyd, hzd0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hcr1, hdeq, he2_lo, hep0, hff, hg1, hloss, hp, hpb2, hpb_pos, hpeq, hr1, hr2, hratio, hsc2, hsf, hwr, hyy0, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hcr1, hcr2, hdeq, he2_lo, hep0, hg1, hpl, hr1, hr2, hratio, hsc1, hsf, hwr, hyd, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hcr1, hcr2, hdeq, he2_lo, hep0, hg1, hpl, hr1, hr2, hratio, hsc1, hsf, hwr, hyd, hzd0, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hSeq, hVeq, ha, hcf, hchg, hdeq, hg1, hloss, hmcap, hmp, hp, hpb2, hpeq, hr1, hr2, hratio, hsc2, hsf, hwr, hzd0, hzz]
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hcr1, hdeq, he2_lo, hep0, hff, hg1, hloss, hp, hpb1, hpeq, hr1, hr2, hratio, hsc2, hsf, hwr, hyy0, hzd, hzz]
            · linarith only [hDeq, hH, ha, hcf, hchg, hcr1, hdl, he2_lo, hep0, hff, hg1, hmp, hp, hpb1, hpb2, hr2, hsf, hwr, hyd, hyy0, hzz]
            · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, he2_lo, hep0, hff, hg1, hp, hpb1, hr2, hsf, hwr, hyd, hyy0, hzd, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hcr1, hdeq, he2_lo, hep0, hff, hg1, hloss, hp, hpb2, hpb_pos, hpeq, hr1, hr2, hratio, hsc2, hsf, hwr, hyy0, hzd, hzz]
            · linarith only [hDeq, hH, ha, hcf, hchg, hcr1, hdl, he2_lo, hep0, hff, hg1, hmp, hp, hpb2, hpb_pos, hr2, hsf, hwr, hyd, hyy0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hcr1, hcr2, hdeq, he2_lo, hep0, hff, hg1, hp, hpb2, hpb_pos, hr1, hr2, hratio, hsf, hwr, hyd, hyy0, hzd, hzz]
    · linarith only [hH, hr1, hr3, hzd0]
  · have he2_lo : (0 : ℤ) ≤ e2 := by clear * - ho hsf hzz; omega
    rcases hhell with ⟨hr1, hr2, hr3, hr4⟩ | ⟨hr1, hr2, hr3, hr4⟩ | ⟨hr1, hr2⟩ | ⟨hr1, hr2, hr3⟩ | ⟨hr1, hr2⟩ | ⟨hr1, hr2, hr3⟩ | ⟨hr1, hr2, hr3⟩ | ⟨hr1, hr2, hr3⟩ | ⟨hr1, hr2, hr3⟩
    · linarith only [hDeq, hH, hSeq, hVeq, ha, hchgLo, hdeq, he2_lo, hg1, hr1, hr4, hratio, hres, hwp, hzd, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, ha, hchgLo, hdeq, he2_lo, hg1, hr1, hr4, hratio, hres, hwp, hyd, hzd, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hdeq, hdl, he2_lo, hep0, hg1, hm, hr1, hr2, hratio, hwp, hzd, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hdeq, he2_lo, hg1, hloss, hpeq, hr1, hr3, hratio, hsc2, hsf, hwp, hzd0, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hSeq, hVeq, ha, hchgLo, hdeq, he2_lo, hep0, hff, hg1, hloss, hp, hpb1, hpeq, hr1, hr3, hratio, hsc2, hsf, hwp, hyy1, hzd0, hzz]
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchgLo, hcr1, hdeq, he2_lo, hep0, hff, hg1, hloss, hp, hpb1, hpeq, hr1, hr3, hratio, hsc2, hsf, hwr, hyy0, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchgLo, hcr1, hcr2, hdeq, he2_lo, hep0, hg1, hpl, hr1, hr3, hratio, hsc1, hsf, hwr, hyd, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchgLo, hcr1, hcr2, hdeq, he2_lo, hep0, hg1, hpl, hr1, hr3, hratio, hsc1, hsf, hwr, hyd, hzd0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchgLo, hcr1, hdeq, he2_lo, hep0, hff, hg1, hloss, hp, hpb2, hpb_pos, hpeq, hr1, hr3, hratio, hsc2, hsf, hwr, hyy0, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchgLo, hcr1, hcr2, hdeq, he2_lo, hep0, hg1, hpl, hr1, hr3, hratio, hsc1, hsf, hwr, hyd, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchgLo, hcr1, hcr2, hdeq, he2_lo, hep0, hg1, hpl, hr1, hr3, hratio, hsc1, hsf, hwr, hyd, hzd0, hzz]
        · linarith only [hDeq, hH, hSeq, hVeq, ha, hchgLo, hdeq, hdl, hep0, hg1, hloss, hp, hpeq, hr2, hr3, hratio, hres, hsc2, hsf, hzd, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hdeq, he2_lo, hg1, hloss, hpeq, hr1, hr2, hratio, hsc2, hsf, hwp, hzd0, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hSeq, hVeq, ha, hchgLo, hdeq, he2_lo, hep0, hff, hg1, hloss, hp, hpb1, hpeq, hr1, hr2, hratio, hsc2, hsf, hwp, hyy1, hzd0, hzz]
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchgLo, hcr1, hdeq, he2_lo, hep0, hff, hg1, hloss, hp, hpb1, hpeq, hr1, hr2, hratio, hsc2, hsf, hwr, hyy0, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchgLo, hcr1, hcr2, hdeq, he2_lo, hep0, hg1, hpl, hr1, hr2, hratio, hsc1, hsf, hwr, hyd, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchgLo, hcr1, hcr2, hdeq, he2_lo, hep0, hg1, hpl, hr1, hr2, hratio, hsc1, hsf, hwr, hyd, hzd0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchgLo, hcr1, hdeq, he2_lo, hep0, hff, hg1, hloss, hp, hpb2, hpb_pos, hpeq, hr1, hr2, hratio, hsc2, hsf, hwr, hyy0, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchgLo, hcr1, hcr2, hdeq, he2_lo, hep0, hg1, hpl, hr1, hr2, hratio, hsc1, hsf, hwr, hyd, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchgLo, hcr1, hcr2, hdeq, he2_lo, hep0, hg1, hpl, hr1, hr2, hratio, hsc1, hsf, hwr, hyd, hzd0, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hSeq, ha, hcf, hchgLo, hg1, hloss, hmcap, hmp, hp, hpb2, hpeq, hr2, hres, hsc2, hsf, hwr, hzz]
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, ha, hchgLo, hcr1, hdl, he2_lo, hep0, hff, hg1, hloss, hp, hpb1, hpeq, hr2, hsc2, hsf, hwr, hyy0, hzd, hzz]
            · linarith only [hDeq, hH, ha, hcf, hchgLo, hcr1, hdl, he2_lo, hep0, hff, hg1, hmp, hp, hpb1, hpb2, hr2, hsf, hwr, hyd, hyy0, hzz]
            · linarith only [hDeq, hH, ha, hchgLo, hcr1, hcr2, hdl, he2_lo, hep0, hff, hg1, hp, hpb1, hr2, hsf, hwr, hyd, hyy0, hzd, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, ha, hchgLo, hcr1, hdl, he2_lo, hep0, hff, hg1, hloss, hp, hpb2, hpb_pos, hpeq, hr2, hsc2, hsf, hwr, hyy0, hzd, hzz]
            · linarith only [hDeq, hH, ha, hcf, hchgLo, hcr1, hdl, he2_lo, hep0, hff, hg1, hmp, hp, hpb2, hpb_pos, hr2, hsf, hwr, hyd, hyy0, hzz]
            · linarith only [hDeq, hH, ha, hchgLo, hcr1, hcr2, hdl, he2_lo, hep0, hff, hg1, hp, hpb2, hpb_pos, hr2, hsf, hwr, hyd, hyy0, hzd, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hdeq, he2_lo, hg1, hloss, hpeq, hr2, hr3, hratio, hsc2, hsf, hwp, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hSeq, hVeq, ha, hchgLo, hdeq, he2_lo, hep0, hff, hg1, hloss, hp, hpb1, hpeq, hr2, hr3, hratio, hsc2, hsf, hwp, hyy1, hzz]
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchgLo, hcr1, hdeq, he2_lo, hep0, hff, hg1, hloss, hp, hpb1, hpeq, hr2, hr3, hratio, hsc2, hsf, hwr, hyy0, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchgLo, hcr1, hcr2, hdeq, he2_lo, hep0, hg1, hpl, hr2, hr3, hratio, hsc1, hsf, hwr, hyd, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchgLo, hcr1, hcr2, hdeq, he2_lo, hep0, hg1, hpl, hr2, hr3, hratio, hsc1, hsf, hwr, hyd, hzd0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchgLo, hcr1, hdeq, he2_lo, hep0, hff, hg1, hloss, hp, hpb2, hpb_pos, hpeq, hr2, hr3, hratio, hsc2, hsf, hwr, hyy0, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchgLo, hcr1, hcr2, hdeq, he2_lo, hep0, hg1, hpl, hr2, hr3, hratio, hsc1, hsf, hwr, hyd, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchgLo, hcr1, hcr2, hdeq, he2_lo, hep0, hg1, hpl, hr2, hr3, hratio, hsc1, hsf, hwr, hyd, hzd0, hzz]
        · linarith only [hDeq, hH, hSeq, hVeq, ha, hchgLo, hdeq, hdl, hep0, hg1, hloss, hp, hpeq, hr1, hr2, hratio, hres, hsc2, hsf, hzd, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hdeq, hdl, he2_lo, hep0, hg1, hm, hr2, hr3, hratio, hwp, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hdeq, he2_lo, hg1, hloss, hpeq, hr1, hr2, hratio, hsc2, hsf, hwp, hzd0, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hSeq, hVeq, ha, hchgLo, hdeq, he2_lo, hep0, hff, hg1, hloss, hp, hpb1, hpeq, hr1, hr2, hratio, hsc2, hsf, hwp, hyy1, hzd0, hzz]
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchgLo, hcr1, hdeq, he2_lo, hep0, hff, hg1, hloss, hp, hpb1, hpeq, hr1, hr2, hratio, hsc2, hsf, hwr, hyy0, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchgLo, hcr1, hcr2, hdeq, he2_lo, hep0, hg1, hpl, hr1, hr2, hratio, hsc1, hsf, hwr, hyd, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchgLo, hcr1, hcr2, hdeq, he2_lo, hep0, hg1, hpl, hr1, hr2, hratio, hsc1, hsf, hwr, hyd, hzd0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchgLo, hcr1, hdeq, he2_lo, hep0, hff, hg1, hloss, hp, hpb2, hpb_pos, hpeq, hr1, hr2, hratio, hsc2, hsf, hwr, hyy0, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchgLo, hcr1, hcr2, hdeq, he2_lo, hep0, hg1, hpl, hr1, hr2, hratio, hsc1, hsf, hwr, hyd, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchgLo, hcr1, hcr2, hdeq, he2_lo, hep0, hg1, hpl, hr1, hr2, hratio, hsc1, hsf, hwr, hyd, hzd0, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, ha, hcf, hchgLo, hcr1, hdl, hep0, hg1, hloss, hmp, hp, hpb2, hpeq, hr2, hsc2, hsf, hwr, hzd0, hzz]
            · linarith only [hDeq, hH, ha, hcf, hchgLo, hcr1, hcr2, hdl, he2_lo, hep0, hg1, hmp, hp, hpb2, hr2, hsf, hwr, hyd, hzd0, hzz]
            · linarith only [hDeq, hH, ha, hcf, hchgLo, hcr1, hcr2, hdl, he2_lo, hep0, hg1, hmp, hp, hpb2, hr2, hsf, hwr, hyd, hzd0, hzz]
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, ha, hchgLo, hcr1, hdl, he2_lo, hep0, hff, hg1, hloss, hp, hpb1, hpeq, hr2, hsc2, hsf, hwr, hyy0, hzd, hzz]
            · linarith only [hDeq, hH, ha, hcf, hchgLo, hcr1, hdl, he2_lo, hep0, hff, hg1, hmp, hp, hpb1, hpb2, hr2, hsf, hwr, hyd, hyy0, hzz]
            · linarith only [hDeq, hH, ha, hchgLo, hcr1, hcr2, hdl, he2_lo, hep0, hff, hg1, hp, hpb1, hr2, hsf, hwr, hyd, hyy0, hzd, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, ha, hchgLo, hcr1, hdl, he2_lo, hep0, hff, hg1, hloss, hp, hpb2, hpb_pos, hpeq, hr2, hsc2, hsf, hwr, hyy0, hzd, hzz]
            · linarith only [hDeq, hH, ha, hcf, hchgLo, hcr1, hdl, he2_lo, hep0, hff, hg1, hmp, hp, hpb2, hpb_pos, hr2, hsf, hwr, hyd, hyy0, hzz]
            · linarith only [hDeq, hH, ha, hchgLo, hcr1, hcr2, hdl, he2_lo, hep0, hff, hg1, hp, hpb2, hpb_pos, hr2, hsf, hwr, hyd, hyy0, hzd, hzz]
    · linarith only [hH, hr1, hr3, hzd0]
private theorem lossHasse6416_exception_int
    (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb : ℤ)
    (ha : 1 ≤ a) (hh : 0 ≤ h) (ho : 0 ≤ o) (hg : 0 ≤ g) (hg1_0 : 0 ≤ g1)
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
    (hloss : loss = -(o + 2 * fw)) (hDeq : x = e2 + wp) (hVeq : Vv = kr - 2 * x)
    (hSeq : sc = k + R - g1)
    (hres : 0 ≤ a + zz + 4 * sc)
    (horigY : (g = 0 ∧ yy = 0) ∨ (1 ≤ g ∧ yy = 1))
    (chg H az Hell : ℤ) (hH : 16 ≤ H) (hchg : 0 ≤ chg) (hchgLo : g1 - H ≤ chg)
    (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz)
    (hg1c : (g1 = 0 ∧ zz = 0) ∨ (g1 = H ∧ zd = 0 ∧ zz = 1) ∨ (2 * H ≤ g1 ∧ zd = 0 ∧ zz = 1))
    (hhell :
      (az = 0 ∧ 0 ≤ Hell ∧ (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ≤ (g1 + yd - wp) ∧
        4 * (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) - H ≤ Hell) ∨
      (az = 0 ∧ 0 ≤ Hell ∧ (g1 + yd - wp) ≤ (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ∧
        4 * (g1 + yd - wp) - H ≤ Hell) ∨
      (16 * az ≤ -2 * H ∧ 0 ≤ Hell) ∨
      (2 * H ≤ 16 * az ∧ 16 * az ≤ 4 * H ∧ 0 ≤ Hell) ∨
      (6 * H ≤ 16 * az ∧ 0 ≤ Hell) ∨
      (16 * az ≤ 5 * H ∧ -H ≤ Hell ∧ H ≤ 16 * az - 4 * zd) ∨
      (16 * az ≤ 5 * H ∧ -H ≤ Hell ∧ H ≤ 4 * zd - 16 * az) ∨
      (7 * H ≤ 16 * az ∧ -H ≤ Hell ∧ H ≤ 16 * az - 4 * zd) ∨
      (7 * H ≤ 16 * az ∧ -H ≤ Hell ∧ H ≤ 4 * zd - 16 * az)) :
    95 * g1 - 89 * R ≤ 16 * k + 294 * x + 88 * zz + 13 * chg + 2 * Hell + (0) := by
  suffices hgoal : 95 * g1 - 89 * R - (16 * k + 294 * x + 88 * zz + 13 * chg + 2 * Hell) ≤ (0) by linarith only [hgoal]
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
  · have he2_lo : (0 : ℤ) ≤ e2 := by clear * - ho hsf hzz; omega
    rcases hhell with ⟨hr1, hr2, hr3, hr4⟩ | ⟨hr1, hr2, hr3, hr4⟩ | ⟨hr1, hr2⟩ | ⟨hr1, hr2, hr3⟩ | ⟨hr1, hr2⟩ | ⟨hr1, hr2, hr3⟩ | ⟨hr1, hr2, hr3⟩ | ⟨hr1, hr2, hr3⟩ | ⟨hr1, hr2, hr3⟩
    · linarith only [hDeq, hSeq, hVeq, ha, hchg, hdeq, hdl, hep0, hff, hg1, hh, hm, hr1, hr2, hratio, hsf, hwp, hyy1, hzd, hzz]
    · linarith only [hDeq, hSeq, hVeq, hchg, hdeq, hdl, hep0, hg1, hm, ho, hr1, hr2, hratio, hsf, hwp, hzd, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, hchg, hdeq, hdl, hep0, hg1, hm, ho, hr1, hr2, hratio, hsf, hwp, hzd, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hchg, hdl, hep0, hg1, hloss, hm, ho, hpeq, hr3, hsc2, hsf, hwp, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, ha, hcf, hchg, hdl, hep0, hff, hg, hg1, hh, hm, hmp, hpb2, hr3, hsf, hwp, hyy1, hzz]
          · linarith only [hDeq, hcf, hchg, hdl, hep0, hg, hg1, hh, hloss, hmp, ho, hpb2, hpeq, hr3, hsc2, hsf, hwp, hwr, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr1, hdeq, hep0, hg1, hh, hloss, hp, hpb2, hpb_pos, hpeq, hr1, hr3, hratio, hsc2, hsf, hwr, hzd, hzz]
            · rcases horigY with ⟨hy0, hy1⟩ | ⟨hy0, hy1⟩
              · linarith only [hDeq, hchg, hdl, hep0, hg1, hh, hloss, hpb2, hpb_pos, hpeq, hr3, hsc1, hsc2, hsf, hwp, hwr, hy0, hzz]
              · linarith only [hDeq, hchg, hdl, hep0, hff, hg1, hh, hloss, ho, hpeq, hpl, hr3, hsc2, hsf, hwp, hwr, hy0, hyy1, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr2, hdeq, hep0, hg1, hh, hloss, hp, hpb2, hpb_pos, hpeq, hr1, hr3, hratio, hsc2, hsf, hwr, hzd, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hSeq, ha, hcf, hchg, hg1, hloss, hmcap, hmp, hp, hpb2, hpeq, hr3, hres, hsc2, hsf, hwr, hzz]
          · linarith only [hDeq, ha, hcf, hchg, hdl, hep0, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hr3, hsc1, hsc2, hsf, hwr, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, hcf, hchg, hcr1, hdeq, hep0, hg1, hh, hloss, hmp, hpb2, hpb_pos, hpeq, hr1, hr3, hratio, hsc2, hsf, hwr, hzd, hzz]
            · rcases horigY with ⟨hy0, hy1⟩ | ⟨hy0, hy1⟩
              · linarith only [hDeq, hchg, hdl, hep0, hff, hg1, hh, hloss, hp, hpb2, hpb_pos, hpeq, hr3, hsc2, hsf, hwp, hwr, hy0, hyy0, hzz]
              · linarith only [hDeq, ha, hcf, hchg, hdl, hep0, hff, hg1, hh, hmp, hp, hpb2, hr3, hsf, hwp, hwr, hy0, hyy1, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hcf, hchg, hcr2, hdeq, hep0, hg1, hh, hloss, hmp, hpb2, hpb_pos, hpeq, hr1, hr3, hratio, hsc2, hsf, hwr, hzd, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hchg, hdl, hep0, hg1, hloss, hm, ho, hpeq, hr2, hsc2, hsf, hwp, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, ha, hcf, hchg, hdl, hep0, hff, hg, hg1, hh, hm, hmp, hpb2, hr2, hsf, hwp, hyy1, hzz]
          · linarith only [hDeq, hcf, hchg, hdl, hep0, hg, hg1, hh, hloss, hmp, ho, hpb2, hpeq, hr2, hsc2, hsf, hwp, hwr, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr1, hdeq, hep0, hg1, hh, hloss, hp, hpb2, hpb_pos, hpeq, hr1, hr2, hratio, hsc2, hsf, hwr, hzd, hzz]
            · rcases horigY with ⟨hy0, hy1⟩ | ⟨hy0, hy1⟩
              · linarith only [hDeq, hchg, hdl, hep0, hg1, hh, hloss, hpb2, hpb_pos, hpeq, hr2, hsc1, hsc2, hsf, hwp, hwr, hy0, hzz]
              · linarith only [hDeq, hchg, hdl, hep0, hff, hg1, hh, hloss, ho, hpeq, hpl, hr2, hsc2, hsf, hwp, hwr, hy0, hyy1, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr2, hdeq, hep0, hg1, hh, hloss, hp, hpb2, hpb_pos, hpeq, hr1, hr2, hratio, hsc2, hsf, hwr, hzd, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hSeq, ha, hcf, hchg, hg1, hloss, hmcap, hmp, hp, hpb2, hpeq, hr2, hres, hsc2, hsf, hwr, hzz]
          · linarith only [hDeq, ha, hcf, hchg, hdl, hep0, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hr2, hsc1, hsc2, hsf, hwr, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, hcf, hchg, hcr1, hdeq, hep0, hg1, hh, hloss, hmp, hpb2, hpb_pos, hpeq, hr1, hr2, hratio, hsc2, hsf, hwr, hzd, hzz]
            · rcases horigY with ⟨hy0, hy1⟩ | ⟨hy0, hy1⟩
              · linarith only [hDeq, hchg, hdl, hep0, hff, hg1, hh, hloss, hp, hpb2, hpb_pos, hpeq, hr2, hsc2, hsf, hwp, hwr, hy0, hyy0, hzz]
              · linarith only [hDeq, ha, hcf, hchg, hdl, hep0, hff, hg1, hh, hmp, hp, hpb2, hr2, hsf, hwp, hwr, hy0, hyy1, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hcf, hchg, hcr2, hdeq, hep0, hg1, hh, hloss, hmp, hpb2, hpb_pos, hpeq, hr1, hr2, hratio, hsc2, hsf, hwr, hzd, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hSeq, hVeq, hchg, hdeq, hg1, hloss, ho, hpeq, hr2, hr3, hratio, hsc2, hsf, hwp, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hH, hSeq, hVeq, hchg, hdeq, hep0, hff, hg1, hh, hloss, ho, hp, hpeq, hpl, hr2, hr3, hratio, hsc2, hsf, hwp, hyy1, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hSeq, hVeq, ha, hcf, hchg, hdeq, hg1, hloss, hmcap, hmp, hp, hpb2, hpeq, hr2, hr3, hratio, hsc2, hsf, hwr, hzz]
          · linarith only [hDeq, hH, hSeq, hVeq, ha, hcf, hchg, hdeq, hep0, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hr2, hr3, hratio, hsc1, hsc2, hsf, hwr, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hH, hSeq, hVeq, ha, hcf, hchg, hdeq, hep0, hff, hg1, hh, hmp, hp, hpb2, hpb_pos, hr2, hr3, hratio, hsf, hwp, hwr, hyy1, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, hchg, hdeq, hdl, hep0, hg1, hm, ho, hr2, hr3, hratio, hsf, hwp, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hSeq, hVeq, hchg, hdeq, hg1, hloss, ho, hpeq, hr2, hr3, hratio, hsc2, hsf, hwp, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hH, hSeq, hVeq, hchg, hdeq, hep0, hff, hg1, hh, hloss, ho, hp, hpeq, hpl, hr2, hr3, hratio, hsc2, hsf, hwp, hyy1, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hSeq, hVeq, ha, hcf, hchg, hdeq, hg1, hloss, hmcap, hmp, hp, hpb2, hpeq, hr2, hr3, hratio, hsc2, hsf, hwr, hzz]
          · linarith only [hDeq, hH, hSeq, hVeq, ha, hcf, hchg, hdeq, hep0, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hr2, hr3, hratio, hsc1, hsc2, hsf, hwr, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hH, hSeq, hVeq, ha, hcf, hchg, hdeq, hep0, hff, hg1, hh, hloss, hmp, hpb2, hpb_pos, hpeq, hr2, hr3, hratio, hsc2, hsf, hwp, hwr, hyy1, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, hchg, hdeq, hdl, hep0, hg1, hm, ho, hr2, hr3, hratio, hsf, hwp, hzz]
  · have he2_lo : (0 : ℤ) ≤ e2 := by clear * - ho hsf hzz; omega
    rcases hhell with ⟨hr1, hr2, hr3, hr4⟩ | ⟨hr1, hr2, hr3, hr4⟩ | ⟨hr1, hr2⟩ | ⟨hr1, hr2, hr3⟩ | ⟨hr1, hr2⟩ | ⟨hr1, hr2, hr3⟩ | ⟨hr1, hr2, hr3⟩ | ⟨hr1, hr2, hr3⟩ | ⟨hr1, hr2, hr3⟩
    · linarith only [hDeq, hH, hSeq, hVeq, hchg, hdeq, hdl, he2_lo, hep0, hg1, hm, hr1, hr4, hratio, hres, hwp, hzd, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hSeq, hVeq, hchg, hdeq, he2_lo, hg1, hloss, hpeq, hr1, hr4, hratio, hsc2, hsf, hwp, hyd, hzd0, hzz]
      · linarith only [hDeq, hSeq, hVeq, hchg, hdeq, hdl, he2_lo, hep0, hg, hg1, hloss, hpeq, hr1, hr4, hratio, hsc2, hwp, hwr, hyd, hzd, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, hchg, hdeq, hdl, he2_lo, hep0, hg1, hm, hr1, hr2, hratio, hwp, hzd, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hSeq, hVeq, hchg, hdeq, he2_lo, hg1, hloss, hpeq, hr1, hr3, hratio, hsc2, hsf, hwp, hzd0, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hdeq, he2_lo, hep0, hff, hg1, hloss, hp, hpb1, hpeq, hr1, hr3, hratio, hsc2, hsf, hwp, hyy1, hzd0, hzz]
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr1, hdeq, he2_lo, hep0, hg, hg1, hloss, hp, hpeq, hr1, hr3, hratio, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr1, hcr2, hdeq, he2_lo, hep0, hff, hg1, hh, hpl, hr1, hr3, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr1, hcr2, hdeq, he2_lo, hep0, hff, hg1, hh, hpl, hr1, hr3, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr1, hdeq, hep0, hg1, hh, hloss, hp, hpb2, hpb_pos, hpeq, hr1, hr3, hratio, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr1, hcr2, hdeq, he2_lo, hep0, hff, hg1, hh, hpl, hr1, hr3, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr1, hcr2, hdeq, he2_lo, hep0, hff, hg1, hh, hpl, hr1, hr3, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hdeq, hdl, hep0, hg1, hloss, hp, hpeq, hr2, hr3, hratio, hres, hsc2, hsf, hzd, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hSeq, hVeq, hchg, hdeq, he2_lo, hg1, hloss, hpeq, hr1, hr2, hratio, hsc2, hsf, hwp, hzd0, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hdeq, he2_lo, hep0, hff, hg1, hloss, hp, hpb1, hpeq, hr1, hr2, hratio, hsc2, hsf, hwp, hyy1, hzd0, hzz]
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr1, hdeq, he2_lo, hep0, hg, hg1, hloss, hp, hpeq, hr1, hr2, hratio, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr1, hcr2, hdeq, he2_lo, hep0, hff, hg1, hh, hpl, hr1, hr2, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr1, hcr2, hdeq, he2_lo, hep0, hff, hg1, hh, hpl, hr1, hr2, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr1, hdeq, hep0, hg1, hh, hloss, hp, hpb2, hpb_pos, hpeq, hr1, hr2, hratio, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr1, hcr2, hdeq, he2_lo, hep0, hff, hg1, hh, hpl, hr1, hr2, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr1, hcr2, hdeq, he2_lo, hep0, hff, hg1, hh, hpl, hr1, hr2, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hSeq, hVeq, ha, hcf, hchg, hdeq, hg1, hloss, hmcap, hmp, hp, hpb2, hpeq, hr1, hr2, hratio, hsc2, hsf, hwr, hzd0, hzz]
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hSeq, hVeq, hcf, hchg, hcr1, hdeq, he2_lo, hep0, hff, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hr1, hr2, hratio, hsc2, hsf, hwr, hyy0, hzd0, hzz]
            · linarith only [hDeq, hH, hcf, hchg, hcr1, hcr2, hdl, he2_lo, hep0, hff, hg1, hh, hmp, hp, hpb2, hr2, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hcf, hchg, hcr1, hcr2, hdl, he2_lo, hep0, hff, hg1, hh, hmp, hp, hpb2, hr2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hSeq, hVeq, hcf, hchg, hcr1, hdeq, hep0, hg1, hh, hloss, hmp, hpb2, hpb_pos, hpeq, hr1, hr2, hratio, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hcf, hchg, hcr1, hcr2, hdl, he2_lo, hep0, hff, hg1, hh, hmp, hp, hpb2, hr2, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hcf, hchg, hcr1, hcr2, hdl, he2_lo, hep0, hff, hg1, hh, hmp, hp, hpb2, hr2, hsf, hwr, hyd, hyy1, hzd0, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hSeq, hVeq, hchg, hdeq, he2_lo, hg1, hloss, hpeq, hr2, hr3, hratio, hsc2, hsf, hwp, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hSeq, hVeq, hchg, hcr1, hdeq, he2_lo, hep0, hg, hg1, hloss, hp, hpeq, hr2, hr3, hratio, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hcr1, hcr2, hdeq, hep1, hff, hg1, hp, hpb1, hpl, hr2, hr3, hratio, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hcr1, hcr2, hdeq, hep1, hff, hg1, hp, hpb1, hpl, hr2, hr3, hratio, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hSeq, hVeq, hchg, hcr1, hdeq, he2_lo, hep0, hg, hg1, hloss, hp, hpeq, hr2, hr3, hratio, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr1, hcr2, hdeq, he2_lo, hep0, hff, hg1, hh, hpl, hr2, hr3, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr1, hcr2, hdeq, he2_lo, hep0, hff, hg1, hh, hpl, hr2, hr3, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hSeq, hVeq, hchg, hcr1, hdeq, hep0, hg1, hh, hloss, hp, hpb2, hpb_pos, hpeq, hr2, hr3, hratio, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr1, hcr2, hdeq, he2_lo, hep0, hff, hg1, hh, hpl, hr2, hr3, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr1, hcr2, hdeq, he2_lo, hep0, hff, hg1, hh, hpl, hr2, hr3, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hSeq, hVeq, ha, hchg, hcr1, hdeq, hdl, hep0, hg1, hloss, hp, hpeq, hr1, hr2, hratio, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hcr1, hcr2, hdeq, hdl, hep0, hff, hg1, hp, hpb1, hr1, hr2, hratio, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hcr1, hcr2, hdeq, hdl, hep0, hff, hg1, hp, hpb1, hr1, hr2, hratio, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hSeq, hVeq, ha, hchg, hcr1, hdeq, hdl, hep0, hg1, hloss, hp, hpeq, hr1, hr2, hratio, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr1, hcr2, hdeq, hdl, he2_lo, hep0, hff, hg1, hh, hp, hr1, hr2, hratio, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr1, hcr2, hdeq, hdl, he2_lo, hep0, hff, hg1, hh, hp, hr1, hr2, hratio, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hSeq, hVeq, ha, hchg, hcr1, hdeq, hdl, hep0, hg1, hloss, hp, hpeq, hr1, hr2, hratio, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr1, hcr2, hdeq, hdl, he2_lo, hep0, hff, hg1, hh, hp, hr1, hr2, hratio, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr1, hcr2, hdeq, hdl, he2_lo, hep0, hff, hg1, hh, hp, hr1, hr2, hratio, hsf, hwr, hyd, hyy1, hzd0, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, hchg, hdeq, hdl, he2_lo, hep0, hg1, hm, hr2, hr3, hratio, hwp, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hSeq, hVeq, hchg, hdeq, he2_lo, hg1, hloss, hpeq, hr1, hr2, hratio, hsc2, hsf, hwp, hzd0, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hdeq, he2_lo, hep0, hff, hg1, hloss, hp, hpb1, hpeq, hr1, hr2, hratio, hsc2, hsf, hwp, hyy1, hzd0, hzz]
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr1, hdeq, he2_lo, hep0, hg, hg1, hloss, hp, hpeq, hr1, hr2, hratio, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr1, hcr2, hdeq, he2_lo, hep0, hff, hg1, hh, hpl, hr1, hr2, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr1, hcr2, hdeq, he2_lo, hep0, hff, hg1, hh, hpl, hr1, hr2, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr1, hdeq, hep0, hg1, hh, hloss, hp, hpb2, hpb_pos, hpeq, hr1, hr2, hratio, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr1, hcr2, hdeq, he2_lo, hep0, hff, hg1, hh, hpl, hr1, hr2, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr1, hcr2, hdeq, he2_lo, hep0, hff, hg1, hh, hpl, hr1, hr2, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hSeq, hVeq, ha, hcf, hchg, hdeq, hg1, hloss, hmcap, hmp, hp, hpb2, hpeq, hr1, hr2, hratio, hsc2, hsf, hwr, hzd0, hzz]
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, hcf, hchg, hcr1, hdeq, he2_lo, hep0, hff, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hr1, hr2, hratio, hsc2, hsf, hwr, hyy0, hzd0, hzz]
            · linarith only [hDeq, hH, hcf, hchg, hcr1, hcr2, hdl, he2_lo, hep0, hff, hg1, hh, hmp, hp, hpb2, hr2, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hcf, hchg, hcr1, hcr2, hdl, he2_lo, hep0, hff, hg1, hh, hmp, hp, hpb2, hr2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, hcf, hchg, hcr1, hdeq, hep0, hg1, hh, hloss, hmp, hpb2, hpb_pos, hpeq, hr1, hr2, hratio, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hcf, hchg, hcr1, hcr2, hdl, he2_lo, hep0, hff, hg1, hh, hmp, hp, hpb2, hr2, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hcf, hchg, hcr1, hcr2, hdl, he2_lo, hep0, hff, hg1, hh, hmp, hp, hpb2, hr2, hsf, hwr, hyd, hyy1, hzd0, hzz]
    · linarith only [hH, hr1, hr3, hzd0]
  · have he2_lo : (0 : ℤ) ≤ e2 := by clear * - ho hsf hzz; omega
    rcases hhell with ⟨hr1, hr2, hr3, hr4⟩ | ⟨hr1, hr2, hr3, hr4⟩ | ⟨hr1, hr2⟩ | ⟨hr1, hr2, hr3⟩ | ⟨hr1, hr2⟩ | ⟨hr1, hr2, hr3⟩ | ⟨hr1, hr2, hr3⟩ | ⟨hr1, hr2, hr3⟩ | ⟨hr1, hr2, hr3⟩
    · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hdeq, he2_lo, hff, hg1, hh, hr1, hr4, hratio, hres, hsf, hwp, hyy1, hzd, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hdeq, he2_lo, hff, hg1, hh, hr1, hr4, hratio, hres, hsf, hwp, hyd, hyy1, hzd, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hdeq, hdl, he2_lo, hep0, hg1, hm, hr1, hr2, hratio, hwp, hzd, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hdeq, he2_lo, hg1, hloss, hpeq, hr1, hr3, hratio, hsc2, hsf, hwp, hzd0, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hSeq, hVeq, ha, hchgLo, hdeq, he2_lo, hep0, hff, hg1, hloss, hp, hpb1, hpeq, hr1, hr3, hratio, hsc2, hsf, hwp, hyy1, hzd0, hzz]
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hcr1, hdeq, he2_lo, hep0, hg, hg1, hloss, hp, hpeq, hr1, hr3, hratio, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hcr1, hcr2, hdeq, he2_lo, hep0, hff, hg1, hh, hpl, hr1, hr3, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hcr1, hcr2, hdeq, he2_lo, hep0, hff, hg1, hh, hpl, hr1, hr3, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hcr1, hdeq, hep0, hg1, hh, hloss, hp, hpb2, hpb_pos, hpeq, hr1, hr3, hratio, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hcr1, hcr2, hdeq, he2_lo, hep0, hff, hg1, hh, hpl, hr1, hr3, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hcr1, hcr2, hdeq, he2_lo, hep0, hff, hg1, hh, hpl, hr1, hr3, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · linarith only [hDeq, hH, hSeq, hVeq, ha, hchgLo, hdeq, hdl, hep0, hg1, hloss, hp, hpeq, hr2, hr3, hratio, hres, hsc2, hsf, hzd, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hdeq, he2_lo, hg1, hloss, hpeq, hr1, hr2, hratio, hsc2, hsf, hwp, hzd0, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hSeq, hVeq, ha, hchgLo, hdeq, he2_lo, hep0, hff, hg1, hloss, hp, hpb1, hpeq, hr1, hr2, hratio, hsc2, hsf, hwp, hyy1, hzd0, hzz]
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hcr1, hdeq, he2_lo, hep0, hg, hg1, hloss, hp, hpeq, hr1, hr2, hratio, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hcr1, hcr2, hdeq, he2_lo, hep0, hff, hg1, hh, hpl, hr1, hr2, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hcr1, hcr2, hdeq, he2_lo, hep0, hff, hg1, hh, hpl, hr1, hr2, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hcr1, hdeq, hep0, hg1, hh, hloss, hp, hpb2, hpb_pos, hpeq, hr1, hr2, hratio, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hcr1, hcr2, hdeq, he2_lo, hep0, hff, hg1, hh, hpl, hr1, hr2, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hcr1, hcr2, hdeq, he2_lo, hep0, hff, hg1, hh, hpl, hr1, hr2, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hSeq, ha, hcf, hchgLo, hg1, hloss, hmcap, hmp, hp, hpb2, hpeq, hr2, hres, hsc2, hsf, hwr, hzz]
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, ha, hcf, hchgLo, hcr1, hdl, he2_lo, hep0, hff, hg1, hloss, hmp, hp, hpb2, hpeq, hr2, hsc2, hsf, hwr, hyy0, hzd, hzz]
            · linarith only [hDeq, hH, hcf, hchgLo, hcr1, hcr2, hdl, he2_lo, hep0, hff, hg1, hh, hmp, hp, hpb2, hr2, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hcf, hchgLo, hcr1, hcr2, hdl, he2_lo, hep0, hff, hg1, hh, hmp, hp, hpb2, hr2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hchgLo, hcr1, hdl, he2_lo, hep0, hff, hg1, hh, hloss, hp, hpb2, hpb_pos, hpeq, hr2, hsc2, hsf, hwr, hyy0, hzd, hzz]
            · linarith only [hDeq, hH, hcf, hchgLo, hcr1, hcr2, hdl, he2_lo, hep0, hff, hg1, hh, hmp, hp, hpb2, hr2, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hcf, hchgLo, hcr1, hcr2, hdl, he2_lo, hep0, hff, hg1, hh, hmp, hp, hpb2, hr2, hsf, hwr, hyd, hyy1, hzd0, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hdeq, he2_lo, hg1, hloss, hpeq, hr2, hr3, hratio, hsc2, hsf, hwp, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hSeq, hVeq, ha, hchgLo, hdeq, he2_lo, hep0, hff, hg1, hloss, hp, hpb1, hpeq, hr2, hr3, hratio, hsc2, hsf, hwp, hyy1, hzz]
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hcr1, hdeq, he2_lo, hep0, hg, hg1, hloss, hp, hpeq, hr2, hr3, hratio, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hcr1, hcr2, hdeq, he2_lo, hep0, hff, hg1, hh, hpl, hr2, hr3, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hcr1, hcr2, hdeq, he2_lo, hep0, hff, hg1, hh, hpl, hr2, hr3, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hcr1, hdeq, hep0, hg1, hh, hloss, hp, hpb2, hpb_pos, hpeq, hr2, hr3, hratio, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hcr1, hcr2, hdeq, he2_lo, hep0, hff, hg1, hh, hpl, hr2, hr3, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hcr1, hcr2, hdeq, he2_lo, hep0, hff, hg1, hh, hpl, hr2, hr3, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · linarith only [hDeq, hH, hSeq, hVeq, ha, hchgLo, hdeq, hdl, hep0, hg1, hloss, hp, hpeq, hr1, hr2, hratio, hres, hsc2, hsf, hzd, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hdeq, hdl, he2_lo, hep0, hg1, hm, hr2, hr3, hratio, hwp, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hdeq, he2_lo, hg1, hloss, hpeq, hr1, hr2, hratio, hsc2, hsf, hwp, hzd0, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hSeq, hVeq, ha, hchgLo, hdeq, he2_lo, hep0, hff, hg1, hloss, hp, hpb1, hpeq, hr1, hr2, hratio, hsc2, hsf, hwp, hyy1, hzd0, hzz]
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hcr1, hdeq, he2_lo, hep0, hg, hg1, hloss, hp, hpeq, hr1, hr2, hratio, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hcr1, hcr2, hdeq, he2_lo, hep0, hff, hg1, hh, hpl, hr1, hr2, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hcr1, hcr2, hdeq, he2_lo, hep0, hff, hg1, hh, hpl, hr1, hr2, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hcr1, hdeq, hep0, hg1, hh, hloss, hp, hpb2, hpb_pos, hpeq, hr1, hr2, hratio, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hcr1, hcr2, hdeq, he2_lo, hep0, hff, hg1, hh, hpl, hr1, hr2, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hcr1, hcr2, hdeq, he2_lo, hep0, hff, hg1, hh, hpl, hr1, hr2, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hSeq, ha, hcf, hchgLo, hg1, hloss, hmcap, hmp, hp, hpb2, hpeq, hr2, hres, hsc2, hsf, hwr, hzz]
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, ha, hcf, hchgLo, hcr1, hdl, he2_lo, hep0, hff, hg1, hloss, hmp, hp, hpb2, hpeq, hr2, hsc2, hsf, hwr, hyy0, hzd, hzz]
            · linarith only [hDeq, hH, hcf, hchgLo, hcr1, hcr2, hdl, he2_lo, hep0, hff, hg1, hh, hmp, hp, hpb2, hr2, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hcf, hchgLo, hcr1, hcr2, hdl, he2_lo, hep0, hff, hg1, hh, hmp, hp, hpb2, hr2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hchgLo, hcr1, hdl, he2_lo, hep0, hff, hg1, hh, hloss, hp, hpb2, hpb_pos, hpeq, hr2, hsc2, hsf, hwr, hyy0, hzd, hzz]
            · linarith only [hDeq, hH, hcf, hchgLo, hcr1, hcr2, hdl, he2_lo, hep0, hff, hg1, hh, hmp, hp, hpb2, hr2, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hcf, hchgLo, hcr1, hcr2, hdl, he2_lo, hep0, hff, hg1, hh, hmp, hp, hpb2, hr2, hsf, hwr, hyd, hyy1, hzd0, hzz]
    · linarith only [hH, hr1, hr3, hzd0]
private theorem lossHasse6416_three_int
    (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb : ℤ)
    (ha : a = 1) (hh : 2 ≤ h) (ho : 0 ≤ o) (hg : 0 ≤ g) (hg1_0 : 0 ≤ g1)
    (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) (hP : 0 ≤ P) (hwp : 0 ≤ wp) (hm : 0 ≤ m) (hmcap : m + 4 ≤ 2 * th)
    (hyy : yy = 0 ∨ yy = 1) (hff : a + h = 2 * o + yy) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g)
    (hep : 2 * ep - m = 0 ∨ 2 * ep - m = 1) (hdl : 2 * ep ≤ k)
    (hsc : (2 * m ≤ th ∧ loss ≤ 0) ∨ (th ≤ 2 * m ∧ loss ≤ 2 * m - th))
    (hpe : (ep ≤ th - m ∧ ep ≤ a + 2 * R) ∨ th - m - a = 2 * R)
    (hmp : g - R - pb ≤ P)
    (hpb : (th - ep - h ≤ 0 ∧ pb = 0) ∨ (0 ≤ th - ep - h ∧ 2 * pb - (th - ep - h) = 0) ∨ (0 ≤ th - ep - h ∧ 2 * pb - (th - ep - h) = 1))
    (hcf : P = e2 + 2 * wp)
    (hcr : (wp = g + zd ∧ g + zd ≤ g1 + yd) ∨ (wp = g1 + yd ∧ g1 + yd ≤ g + zd) ∨ (g + zd = g1 + yd ∧ g + zd ≤ wp))
    (hpeq : fw = wp + (R - g1)) (hdeq : k = 2 * kr)
    (hloss : loss = -(o + 2 * fw)) (hDeq : x = e2 + wp) (hVeq : Vv = kr - 2 * x)
    (hSeq : sc = k + R - g1)
    (hres : 18 ≤ a + zz + 4 * sc)
    (horigY : (g = 0 ∧ yy = 0) ∨ (1 ≤ g ∧ yy = 1))
    (chg H az Hell : ℤ) (hH : 16 ≤ H) (hchg : 0 ≤ chg) (hchgLo : g1 - H ≤ chg)
    (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz)
    (hg1c : (g1 = 0 ∧ zz = 0) ∨ (g1 = H ∧ zd = 0 ∧ zz = 1) ∨ (2 * H ≤ g1 ∧ zd = 0 ∧ zz = 1))
    (hhell :
      (az = 0 ∧ 0 ≤ Hell ∧ (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ≤ (g1 + yd - wp) ∧
        4 * (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) - H ≤ Hell) ∨
      (az = 0 ∧ 0 ≤ Hell ∧ (g1 + yd - wp) ≤ (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ∧
        4 * (g1 + yd - wp) - H ≤ Hell) ∨
      (16 * az ≤ -2 * H ∧ 0 ≤ Hell) ∨
      (2 * H ≤ 16 * az ∧ 16 * az ≤ 4 * H ∧ 0 ≤ Hell) ∨
      (6 * H ≤ 16 * az ∧ 0 ≤ Hell) ∨
      (16 * az ≤ 5 * H ∧ -H ≤ Hell ∧ H ≤ 16 * az - 4 * zd) ∨
      (16 * az ≤ 5 * H ∧ -H ≤ Hell ∧ H ≤ 4 * zd - 16 * az) ∨
      (7 * H ≤ 16 * az ∧ -H ≤ Hell ∧ H ≤ 16 * az - 4 * zd) ∨
      (7 * H ≤ 16 * az ∧ -H ≤ Hell ∧ H ≤ 4 * zd - 16 * az)) :
    95 * g1 - 89 * R ≤ 16 * k + 294 * x + 88 * zz + 13 * chg + 2 * Hell + (-178) := by
  suffices hgoal : 95 * g1 - 89 * R - (16 * k + 294 * x + 88 * zz + 13 * chg + 2 * Hell) ≤ (-178) by linarith only [hgoal]
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
  · have he2_lo : (0 : ℤ) ≤ e2 := by clear * - ho hsf hzz; omega
    rcases hhell with ⟨hr1, hr2, hr3, hr4⟩ | ⟨hr1, hr2, hr3, hr4⟩ | ⟨hr1, hr2⟩ | ⟨hr1, hr2, hr3⟩ | ⟨hr1, hr2⟩ | ⟨hr1, hr2, hr3⟩ | ⟨hr1, hr2, hr3⟩ | ⟨hr1, hr2, hr3⟩ | ⟨hr1, hr2, hr3⟩
    · linarith only [hDeq, hSeq, hVeq, ha, hchg, hdeq, hff, hg1, hh, hr1, hr2, hratio, hres, hsf, hwp, hyy1, hzd, hzz]
    · linarith only [hDeq, hSeq, hVeq, ha, hchg, hdeq, hff, hg1, hh, hr1, hr2, hratio, hres, hsf, hwp, hyy1, hzd, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hdeq, hdl, hep0, hff, hg1, hh, hm, hr1, hr2, hratio, hsf, hwp, hyy1, hzd, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hSeq, ha, hchg, hff, hg1, hh, hloss, hpeq, hr3, hres, hsc2, hsf, hwp, hyy1, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hSeq, ha, hchg, hep0, hff, hg1, hh, hmcap, hpl, hr3, hres, hsc1, hsf, hwp, hyy1, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hSeq, ha, hcf, hchg, hg1, hmcap, hmp, hp, hpb2, hr3, hres, hsc1, hsf, hwr, hzz]
          · linarith only [hDeq, hSeq, ha, hcf, hchg, hep0, hff, hg1, hh, hmp, hp, hpb2, hr3, hres, hsc1, hsf, hwp, hwr, hyy1, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hSeq, ha, hcf, hchg, hep0, hff, hg1, hh, hmp, hp, hpb2, hpb_pos, hr3, hres, hsf, hwp, hwr, hyy1, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hSeq, ha, hchg, hff, hg1, hh, hloss, hpeq, hr2, hres, hsc2, hsf, hwp, hyy1, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hSeq, ha, hchg, hep0, hff, hg1, hh, hmcap, hpl, hr2, hres, hsc1, hsf, hwp, hyy1, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hSeq, ha, hcf, hchg, hg1, hmcap, hmp, hp, hpb2, hr2, hres, hsc1, hsf, hwr, hzz]
          · linarith only [hDeq, hSeq, ha, hcf, hchg, hep0, hff, hg1, hh, hmp, hp, hpb2, hr2, hres, hsc1, hsf, hwp, hwr, hyy1, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hSeq, ha, hcf, hchg, hep0, hff, hg1, hh, hmp, hp, hpb2, hpb_pos, hr2, hres, hsf, hwp, hwr, hyy1, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hdeq, hff, hg1, hh, hloss, hpeq, hr2, hr3, hratio, hsc2, hsf, hwp, hyy1, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hdeq, hep0, hff, hg1, hh, hmcap, hpl, hr2, hr3, hratio, hsc1, hsf, hwp, hyy1, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hSeq, hVeq, ha, hcf, hchg, hdeq, hg1, hmcap, hmp, hp, hpb2, hr2, hr3, hratio, hsc1, hsf, hwr, hzz]
          · linarith only [hDeq, hH, hSeq, hVeq, ha, hcf, hchg, hdeq, hep0, hg1, hh, hmcap, hmp, hp, hpb2, hr2, hr3, hratio, hsc1, hsf, hwr, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hH, hSeq, hVeq, ha, hcf, hchg, hdeq, hep0, hff, hg1, hh, hmp, hp, hpb2, hpb_pos, hr2, hr3, hratio, hsf, hwp, hwr, hyy1, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hdeq, hff, hg1, hh, hr2, hr3, hratio, hres, hsf, hwp, hyy1, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hdeq, hff, hg1, hh, hloss, hpeq, hr2, hr3, hratio, hsc2, hsf, hwp, hyy1, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hdeq, hep0, hff, hg1, hh, hmcap, hpl, hr2, hr3, hratio, hsc1, hsf, hwp, hyy1, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hSeq, hVeq, ha, hcf, hchg, hdeq, hg1, hmcap, hmp, hp, hpb2, hr2, hr3, hratio, hsc1, hsf, hwr, hzz]
          · linarith only [hDeq, hH, hSeq, hVeq, ha, hcf, hchg, hdeq, hep0, hg1, hh, hmcap, hmp, hp, hpb2, hr2, hr3, hratio, hsc1, hsf, hwr, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hH, hSeq, hVeq, ha, hcf, hchg, hdeq, hep0, hff, hg1, hh, hmp, hp, hpb2, hpb_pos, hr2, hr3, hratio, hsf, hwp, hwr, hyy1, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hdeq, hff, hg1, hh, hr2, hr3, hratio, hres, hsf, hwp, hyy1, hzz]
  · have he2_lo : (0 : ℤ) ≤ e2 := by clear * - ho hsf hzz; omega
    rcases hhell with ⟨hr1, hr2, hr3, hr4⟩ | ⟨hr1, hr2, hr3, hr4⟩ | ⟨hr1, hr2⟩ | ⟨hr1, hr2, hr3⟩ | ⟨hr1, hr2⟩ | ⟨hr1, hr2, hr3⟩ | ⟨hr1, hr2, hr3⟩ | ⟨hr1, hr2, hr3⟩ | ⟨hr1, hr2, hr3⟩
    · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hdeq, he2_lo, hg1, hr1, hr4, hratio, hres, hwp, hzd, hzz]
    · linarith only [hDeq, hSeq, hVeq, ha, hchg, hdeq, he2_lo, hg1, hr1, hr4, hratio, hres, hwp, hyd, hzd0, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, hchg, hdeq, hdl, he2_lo, hep0, hg1, hm, hr1, hr2, hratio, hwp, hzd, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hdeq, hff, hg1, hh, hloss, hpeq, hr1, hr3, hratio, hsc2, hsf, hwp, hyy1, hzd0, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr1, hdeq, hep0, hg1, hloss, hmcap, hp, hpeq, hr1, hr3, hratio, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hcr1, hcr2, hdeq, hep1, hff, hg1, hp, hpb1, hpl, hr1, hr3, hratio, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hcr1, hcr2, hdeq, hep1, hff, hg1, hp, hpb1, hpl, hr1, hr3, hratio, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr1, hdeq, hep0, hg1, hloss, hmcap, hp, hpeq, hr1, hr3, hratio, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hcr1, hcr2, hdeq, hep0, hff, hg1, hh, hpl, hr1, hr3, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hcr1, hcr2, hdeq, hep0, hff, hg1, hh, hpl, hr1, hr3, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr1, hdeq, hep0, hg1, hh, hloss, hp, hpb2, hpb_pos, hpeq, hr1, hr3, hratio, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hcr1, hcr2, hdeq, hep0, hff, hg1, hh, hpl, hr1, hr3, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hcr1, hcr2, hdeq, hep0, hff, hg1, hh, hpl, hr1, hr3, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hdeq, hdl, hep0, hg1, hloss, hp, hpeq, hr2, hr3, hratio, hres, hsc2, hsf, hzd, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hdeq, hff, hg1, hh, hloss, hpeq, hr1, hr2, hratio, hsc2, hsf, hwp, hyy1, hzd0, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hdeq, hep0, hff, hg1, hh, hloss, hp, hpb1, hpeq, hr1, hr2, hratio, hsc2, hsf, hwp, hyy1, hzd0, hzz]
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr1, hdeq, hep0, hg1, hloss, hmcap, hp, hpeq, hr1, hr2, hratio, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hcr1, hcr2, hdeq, hep0, hff, hg1, hh, hpl, hr1, hr2, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hcr1, hcr2, hdeq, hep0, hff, hg1, hh, hpl, hr1, hr2, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr1, hdeq, hep0, hg1, hh, hloss, hp, hpb2, hpb_pos, hpeq, hr1, hr2, hratio, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hcr1, hcr2, hdeq, hep0, hff, hg1, hh, hpl, hr1, hr2, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hcr1, hcr2, hdeq, hep0, hff, hg1, hh, hpl, hr1, hr2, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hSeq, hVeq, ha, hcf, hchg, hdeq, hg1, hloss, hmcap, hmp, hp, hpb2, hpeq, hr1, hr2, hratio, hsc2, hsf, hwr, hzd0, hzz]
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hSeq, hVeq, ha, hchg, hcr1, hdeq, hg1, hloss, hmcap, hp, hpeq, hr1, hr2, hratio, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, ha, hcf, hchg, hcr1, hdl, hep0, hff, hg1, hh, hmcap, hmp, hp, hpb2, hr2, hsf, hwr, hyd, hyy1, hzz]
            · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hmcap, hp, hr2, hsf, hwr, hyd, hyy1, hzd, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hSeq, hVeq, ha, hchg, hcr1, hdeq, hep0, hg1, hh, hloss, hp, hpb2, hpb_pos, hpeq, hr1, hr2, hratio, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, ha, hcf, hchg, hcr1, hdl, hep0, hff, hg1, hh, hmp, hp, hpb2, hpb_pos, hr2, hsf, hwr, hyd, hyy1, hzz]
            · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hp, hpb2, hpb_pos, hr2, hsf, hwr, hyd, hyy1, hzd, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hSeq, hVeq, hchg, hcr1, hdeq, hg1, hloss, hm, hmcap, hpeq, hr2, hr3, hratio, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hcr1, hcr2, hdeq, hep1, hff, hg1, hpb1, hpl, hr2, hr3, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hcr1, hcr2, hdeq, hep1, hff, hg1, hpb1, hpl, hr2, hr3, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hSeq, hVeq, hchg, hcr1, hdeq, hg1, hloss, hm, hmcap, hpeq, hr2, hr3, hratio, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hcr1, hdeq, hep0, hff, hg1, hh, hm, hpl, hr2, hr3, hratio, hsf, hyd, hyy1, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hcr1, hcr2, hdeq, hff, hg1, hh, hloss, hpeq, hr2, hr3, hratio, hsc2, hsf, hyd, hyy1, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hSeq, hVeq, hchg, hcr1, hdeq, hep0, hg1, hh, hloss, hm, hpb2, hpb_pos, hpeq, hr2, hr3, hratio, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hcr1, hdeq, hff, hg1, hh, hloss, hpeq, hr2, hr3, hratio, hsc2, hsf, hyd, hyy1, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hcr1, hcr2, hdeq, hep0, hff, hg1, hh, hm, hpl, hr2, hr3, hratio, hsf, hyd, hyy1, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hdeq, hep1, hff, hg1, hloss, hm, hp, hpb1, hpeq, hr2, hr3, hratio, hsc2, hsf, hwp, hyy1, hzz]
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hcr1, hdeq, hg1, hloss, hm, hp, hpeq, hr2, hr3, hratio, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hcr1, hcr2, hdeq, hff, hg1, hh, hp, hr2, hr3, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hcr1, hcr2, hdeq, hff, hg1, hh, hp, hr2, hr3, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hcr1, hdeq, hg1, hloss, hm, hp, hpeq, hr2, hr3, hratio, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hcr1, hcr2, hdeq, hff, hg1, hh, hp, hr2, hr3, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hcr1, hcr2, hdeq, hff, hg1, hh, hp, hr2, hr3, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hSeq, hVeq, hchg, hcr1, hdeq, hep0, hg1, hloss, hmcap, hp, hpeq, hr2, hr3, hratio, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hcr1, hcr2, hdeq, hep1, hff, hg1, hp, hpb1, hpl, hr2, hr3, hratio, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hcr1, hcr2, hdeq, hep1, hff, hg1, hp, hpb1, hpl, hr2, hr3, hratio, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hSeq, hVeq, hchg, hcr1, hdeq, hep0, hg1, hloss, hmcap, hp, hpeq, hr2, hr3, hratio, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hcr1, hcr2, hdeq, hep0, hff, hg1, hh, hpl, hr2, hr3, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hcr1, hcr2, hdeq, hep0, hff, hg1, hh, hpl, hr2, hr3, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hSeq, hVeq, hchg, hcr1, hdeq, hep0, hg1, hh, hloss, hp, hpb2, hpb_pos, hpeq, hr2, hr3, hratio, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hcr1, hcr2, hdeq, hep0, hff, hg1, hh, hpl, hr2, hr3, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hcr1, hcr2, hdeq, hep0, hff, hg1, hh, hpl, hr2, hr3, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hSeq, hVeq, ha, hchg, hcr1, hdeq, hg1, hloss, hp, hpeq, hr1, hr2, hratio, hres, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hcr1, hcr2, hdeq, hdl, hep0, hff, hg1, hp, hpb1, hr1, hr2, hratio, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hcr1, hcr2, hdeq, hdl, hep0, hff, hg1, hp, hpb1, hr1, hr2, hratio, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hSeq, hVeq, ha, hchg, hcr1, hdeq, hg1, hloss, hp, hpeq, hr1, hr2, hratio, hres, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hcr1, hcr2, hdeq, hdl, hep0, hff, hg1, hh, hp, hr1, hr2, hratio, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hcr1, hcr2, hdeq, hdl, hep0, hff, hg1, hh, hp, hr1, hr2, hratio, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hSeq, hVeq, ha, hchg, hcr1, hdeq, hg1, hloss, hp, hpeq, hr1, hr2, hratio, hres, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hcr1, hcr2, hdeq, hdl, hep0, hff, hg1, hh, hp, hr1, hr2, hratio, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hcr1, hcr2, hdeq, hdl, hep0, hff, hg1, hh, hp, hr1, hr2, hratio, hsf, hwr, hyd, hyy1, hzd0, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hdeq, he2_lo, hg1, hr2, hr3, hratio, hres, hwp, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hdeq, hff, hg1, hh, hloss, hpeq, hr1, hr2, hratio, hsc2, hsf, hwp, hyy1, hzd0, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hdeq, hep0, hff, hg1, hh, hloss, hp, hpb1, hpeq, hr1, hr2, hratio, hsc2, hsf, hwp, hyy1, hzd0, hzz]
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr1, hdeq, hep0, hg1, hloss, hmcap, hp, hpeq, hr1, hr2, hratio, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hcr1, hcr2, hdeq, hep0, hff, hg1, hh, hpl, hr1, hr2, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hcr1, hcr2, hdeq, hep0, hff, hg1, hh, hpl, hr1, hr2, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr1, hdeq, hep0, hg1, hh, hloss, hp, hpb2, hpb_pos, hpeq, hr1, hr2, hratio, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hcr1, hcr2, hdeq, hep0, hff, hg1, hh, hpl, hr1, hr2, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hcr1, hcr2, hdeq, hep0, hff, hg1, hh, hpl, hr1, hr2, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hSeq, hVeq, ha, hcf, hchg, hdeq, hg1, hloss, hmcap, hmp, hp, hpb2, hpeq, hr1, hr2, hratio, hsc2, hsf, hwr, hzd0, hzz]
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hcr1, hdeq, hg1, hloss, hmcap, hp, hpeq, hr1, hr2, hratio, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, ha, hcf, hchg, hcr1, hdl, hep0, hff, hg1, hh, hmcap, hmp, hp, hpb2, hr2, hsf, hwr, hyd, hyy1, hzz]
            · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hmcap, hp, hr2, hsf, hwr, hyd, hyy1, hzd, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hcr1, hdeq, hep0, hg1, hh, hloss, hp, hpb2, hpb_pos, hpeq, hr1, hr2, hratio, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, ha, hcf, hchg, hcr1, hdl, hep0, hff, hg1, hh, hmp, hp, hpb2, hpb_pos, hr2, hsf, hwr, hyd, hyy1, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hcr1, hcr2, hdeq, hep0, hff, hg1, hh, hp, hpb2, hpb_pos, hr1, hr2, hratio, hsf, hwr, hyd, hyy1, hzd, hzz]
    · linarith only [hH, hr1, hr3, hzd0]
  · have he2_lo : (0 : ℤ) ≤ e2 := by clear * - ho hsf hzz; omega
    rcases hhell with ⟨hr1, hr2, hr3, hr4⟩ | ⟨hr1, hr2, hr3, hr4⟩ | ⟨hr1, hr2⟩ | ⟨hr1, hr2, hr3⟩ | ⟨hr1, hr2⟩ | ⟨hr1, hr2, hr3⟩ | ⟨hr1, hr2, hr3⟩ | ⟨hr1, hr2, hr3⟩ | ⟨hr1, hr2, hr3⟩
    · linarith only [hDeq, hH, hSeq, hVeq, ha, hchgLo, hdeq, he2_lo, hg1, hr1, hr4, hratio, hres, hwp, hzd, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, ha, hchgLo, hdeq, he2_lo, hg1, hr1, hr4, hratio, hres, hwp, hyd, hzd, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hdeq, hdl, he2_lo, hep0, hg1, hm, hr1, hr2, hratio, hwp, hzd, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hSeq, hVeq, ha, hchgLo, hdeq, hff, hg1, hh, hloss, hpeq, hr1, hr3, hratio, hsc2, hsf, hwp, hyy1, hzd0, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hSeq, hVeq, ha, hchgLo, hdeq, hep0, hff, hg1, hh, hloss, hp, hpb1, hpeq, hr1, hr3, hratio, hsc2, hsf, hwp, hyy1, hzd0, hzz]
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hcr1, hdeq, hep0, hg1, hloss, hmcap, hp, hpeq, hr1, hr3, hratio, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchgLo, hcr1, hcr2, hdeq, hep0, hff, hg1, hh, hpl, hr1, hr3, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchgLo, hcr1, hcr2, hdeq, hep0, hff, hg1, hh, hpl, hr1, hr3, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hcr1, hdeq, hep0, hg1, hh, hloss, hp, hpb2, hpb_pos, hpeq, hr1, hr3, hratio, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchgLo, hcr1, hcr2, hdeq, hep0, hff, hg1, hh, hpl, hr1, hr3, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchgLo, hcr1, hcr2, hdeq, hep0, hff, hg1, hh, hpl, hr1, hr3, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · linarith only [hDeq, hH, hSeq, hVeq, ha, hchgLo, hdeq, hdl, hep0, hg1, hloss, hp, hpeq, hr2, hr3, hratio, hres, hsc2, hsf, hzd, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hSeq, hVeq, ha, hchgLo, hdeq, hff, hg1, hh, hloss, hpeq, hr1, hr2, hratio, hsc2, hsf, hwp, hyy1, hzd0, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hSeq, hVeq, ha, hchgLo, hdeq, hep0, hff, hg1, hh, hloss, hp, hpb1, hpeq, hr1, hr2, hratio, hsc2, hsf, hwp, hyy1, hzd0, hzz]
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hcr1, hdeq, hep0, hg1, hloss, hmcap, hp, hpeq, hr1, hr2, hratio, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchgLo, hcr1, hcr2, hdeq, hep0, hff, hg1, hh, hpl, hr1, hr2, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchgLo, hcr1, hcr2, hdeq, hep0, hff, hg1, hh, hpl, hr1, hr2, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hcr1, hdeq, hep0, hg1, hh, hloss, hp, hpb2, hpb_pos, hpeq, hr1, hr2, hratio, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchgLo, hcr1, hcr2, hdeq, hep0, hff, hg1, hh, hpl, hr1, hr2, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchgLo, hcr1, hcr2, hdeq, hep0, hff, hg1, hh, hpl, hr1, hr2, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hSeq, ha, hcf, hchgLo, hg1, hloss, hmcap, hmp, hp, hpb2, hpeq, hr2, hres, hsc2, hsf, hwr, hzz]
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, ha, hchgLo, hcr1, hg1, hloss, hmcap, hp, hpeq, hr2, hres, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, ha, hcf, hchgLo, hcr1, hdl, hep0, hff, hg1, hh, hmcap, hmp, hp, hpb2, hr2, hsf, hwr, hyd, hyy1, hzz]
            · linarith only [hDeq, hH, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hmcap, hp, hr2, hsf, hwr, hyd, hyy1, hzd, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, ha, hchgLo, hcr1, hep0, hg1, hh, hloss, hp, hpb2, hpb_pos, hpeq, hr2, hres, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, ha, hcf, hchgLo, hcr1, hdl, hep0, hff, hg1, hh, hmp, hp, hpb2, hpb_pos, hr2, hsf, hwr, hyd, hyy1, hzz]
            · linarith only [hDeq, hH, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hp, hpb2, hpb_pos, hr2, hsf, hwr, hyd, hyy1, hzd, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hcr1, hdeq, hg1, hloss, hm, hmcap, hpeq, hr2, hr3, hratio, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchgLo, hcr1, hcr2, hdeq, hep1, hff, hg1, hpb1, hpl, hr2, hr3, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchgLo, hcr1, hcr2, hdeq, hep1, hff, hg1, hpb1, hpl, hr2, hr3, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hcr1, hdeq, hg1, hloss, hm, hmcap, hpeq, hr2, hr3, hratio, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchgLo, hcr1, hdeq, hff, hg1, hh, hloss, hpeq, hr2, hr3, hratio, hsc2, hsf, hyd, hyy1, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchgLo, hcr1, hcr2, hdeq, hff, hg1, hh, hloss, hpeq, hr2, hr3, hratio, hsc2, hsf, hyd, hyy1, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hcr1, hdeq, hep0, hg1, hh, hloss, hm, hpb2, hpb_pos, hpeq, hr2, hr3, hratio, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchgLo, hcr1, hdeq, hff, hg1, hh, hloss, hpeq, hr2, hr3, hratio, hsc2, hsf, hyd, hyy1, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchgLo, hcr1, hcr2, hdeq, hep0, hff, hg1, hh, hm, hpl, hr2, hr3, hratio, hsf, hyd, hyy1, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hSeq, hVeq, ha, hchgLo, hdeq, hep1, hff, hg1, hloss, hm, hp, hpb1, hpeq, hr2, hr3, hratio, hsc2, hsf, hwp, hyy1, hzz]
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchgLo, hcr1, hdeq, hg1, hloss, hm, hp, hpeq, hr2, hr3, hratio, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchgLo, hcr1, hcr2, hdeq, hff, hg1, hh, hp, hr2, hr3, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchgLo, hcr1, hcr2, hdeq, hff, hg1, hh, hp, hr2, hr3, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchgLo, hcr1, hdeq, hg1, hloss, hm, hp, hpeq, hr2, hr3, hratio, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchgLo, hcr1, hcr2, hdeq, hff, hg1, hh, hp, hr2, hr3, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchgLo, hcr1, hcr2, hdeq, hff, hg1, hh, hp, hr2, hr3, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hcr1, hdeq, hep0, hg1, hloss, hmcap, hp, hpeq, hr2, hr3, hratio, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchgLo, hcr1, hcr2, hdeq, hep1, hff, hg1, hp, hpb1, hpl, hr2, hr3, hratio, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchgLo, hcr1, hcr2, hdeq, hep1, hff, hg1, hp, hpb1, hpl, hr2, hr3, hratio, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hcr1, hdeq, hep0, hg1, hloss, hmcap, hp, hpeq, hr2, hr3, hratio, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchgLo, hcr1, hcr2, hdeq, hep0, hff, hg1, hh, hpl, hr2, hr3, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchgLo, hcr1, hcr2, hdeq, hep0, hff, hg1, hh, hpl, hr2, hr3, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hcr1, hdeq, hep0, hg1, hh, hloss, hp, hpb2, hpb_pos, hpeq, hr2, hr3, hratio, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchgLo, hcr1, hcr2, hdeq, hep0, hff, hg1, hh, hpl, hr2, hr3, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchgLo, hcr1, hcr2, hdeq, hep0, hff, hg1, hh, hpl, hr2, hr3, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · linarith only [hDeq, hH, hSeq, hVeq, ha, hchgLo, hdeq, hdl, hep0, hg1, hloss, hp, hpeq, hr1, hr2, hratio, hres, hsc2, hsf, hzd, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, ha, hchgLo, hdeq, he2_lo, hg1, hr2, hr3, hratio, hres, hwp, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hSeq, hVeq, ha, hchgLo, hdeq, hff, hg1, hh, hloss, hpeq, hr1, hr2, hratio, hsc2, hsf, hwp, hyy1, hzd0, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hSeq, hVeq, ha, hchgLo, hdeq, hep0, hff, hg1, hh, hloss, hp, hpb1, hpeq, hr1, hr2, hratio, hsc2, hsf, hwp, hyy1, hzd0, hzz]
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hcr1, hdeq, hep0, hg1, hloss, hmcap, hp, hpeq, hr1, hr2, hratio, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchgLo, hcr1, hcr2, hdeq, hep0, hff, hg1, hh, hpl, hr1, hr2, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchgLo, hcr1, hcr2, hdeq, hep0, hff, hg1, hh, hpl, hr1, hr2, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hcr1, hdeq, hep0, hg1, hh, hloss, hp, hpb2, hpb_pos, hpeq, hr1, hr2, hratio, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchgLo, hcr1, hcr2, hdeq, hep0, hff, hg1, hh, hpl, hr1, hr2, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchgLo, hcr1, hcr2, hdeq, hep0, hff, hg1, hh, hpl, hr1, hr2, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hSeq, ha, hcf, hchgLo, hg1, hloss, hmcap, hmp, hp, hpb2, hpeq, hr2, hres, hsc2, hsf, hwr, hzz]
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, ha, hchgLo, hcr1, hg1, hloss, hmcap, hp, hpeq, hr2, hres, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, ha, hcf, hchgLo, hcr1, hdl, hep0, hff, hg1, hh, hmcap, hmp, hp, hpb2, hr2, hsf, hwr, hyd, hyy1, hzz]
            · linarith only [hDeq, hH, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hmcap, hp, hr2, hsf, hwr, hyd, hyy1, hzd, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, ha, hchgLo, hcr1, hep0, hg1, hh, hloss, hp, hpb2, hpb_pos, hpeq, hr2, hres, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, ha, hcf, hchgLo, hcr1, hdl, hep0, hff, hg1, hh, hmp, hp, hpb2, hpb_pos, hr2, hsf, hwr, hyd, hyy1, hzz]
            · linarith only [hDeq, hH, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hp, hpb2, hpb_pos, hr2, hsf, hwr, hyd, hyy1, hzd, hzz]
    · linarith only [hH, hr1, hr3, hzd0]
private theorem lossHasse6416_one_int
    (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb : ℤ)
    (ha : 0 ≤ a) (hh : -1 ≤ h) (ho : -1 ≤ o) (hg : 0 ≤ g) (hg1_0 : 0 ≤ g1)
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
    (hloss : loss = -(o + 2 * fw)) (hDeq : x = e2 + wp) (hVeq : Vv = kr - 2 * x)
    (hSeq : sc = k + R - g1)
    (hres : -10 ≤ a + zz + 4 * sc)
    (horigY : (g = 0 ∧ yy = 0) ∨ (1 ≤ g ∧ yy = 1))
    (chg H az Hell : ℤ) (hH : 16 ≤ H) (hchg : 0 ≤ chg) (hchgLo : g1 - H ≤ chg)
    (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz)
    (hg1c : (g1 = 0 ∧ zz = 0) ∨ (g1 = H ∧ zd = 0 ∧ zz = 1) ∨ (2 * H ≤ g1 ∧ zd = 0 ∧ zz = 1))
    (hhell :
      (az = 0 ∧ 0 ≤ Hell ∧ (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ≤ (g1 + yd - wp) ∧
        4 * (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) - H ≤ Hell) ∨
      (az = 0 ∧ 0 ≤ Hell ∧ (g1 + yd - wp) ≤ (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ∧
        4 * (g1 + yd - wp) - H ≤ Hell) ∨
      (16 * az ≤ -2 * H ∧ 0 ≤ Hell) ∨
      (2 * H ≤ 16 * az ∧ 16 * az ≤ 4 * H ∧ 0 ≤ Hell) ∨
      (6 * H ≤ 16 * az ∧ 0 ≤ Hell) ∨
      (16 * az ≤ 5 * H ∧ -H ≤ Hell ∧ H ≤ 16 * az - 4 * zd) ∨
      (16 * az ≤ 5 * H ∧ -H ≤ Hell ∧ H ≤ 4 * zd - 16 * az) ∨
      (7 * H ≤ 16 * az ∧ -H ≤ Hell ∧ H ≤ 16 * az - 4 * zd) ∨
      (7 * H ≤ 16 * az ∧ -H ≤ Hell ∧ H ≤ 4 * zd - 16 * az)) :
    95 * g1 - 89 * R ≤ 16 * k + 294 * x + 88 * zz + 13 * chg + 2 * Hell + (224) := by
  suffices hgoal : 95 * g1 - 89 * R - (16 * k + 294 * x + 88 * zz + 13 * chg + 2 * Hell) ≤ (224) by linarith only [hgoal]
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
  · have he2_lo : (0 : ℤ) ≤ e2 := by clear * - ho hsf hzz; omega
    rcases hhell with ⟨hr1, hr2, hr3, hr4⟩ | ⟨hr1, hr2, hr3, hr4⟩ | ⟨hr1, hr2⟩ | ⟨hr1, hr2, hr3⟩ | ⟨hr1, hr2⟩ | ⟨hr1, hr2, hr3⟩ | ⟨hr1, hr2, hr3⟩ | ⟨hr1, hr2, hr3⟩ | ⟨hr1, hr2, hr3⟩
    · linarith only [hDeq, hSeq, hVeq, hchg, hdeq, he2_lo, hff, hg1, hh, hr1, hr2, hratio, hres, hsf, hwp, hyy1, hzd, hzz]
    · linarith only [hDeq, hSeq, hVeq, hchg, hdeq, he2_lo, hff, hg1, hh, hr1, hr2, hratio, hres, hsf, hwp, hyy1, hzd, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, hchg, hdeq, hdl, he2_lo, hep0, hg1, hm, hr1, hr2, hratio, hwp, hzd, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hSeq, hchg, he2_lo, hff, hg1, hh, hloss, hpeq, hr3, hres, hsc2, hsf, hwp, hyy1, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hchg, hdl, he2_lo, hep0, hff, hg1, hh, hloss, hp, hpeq, hpl, hr3, hsc2, hsf, hwp, hyy1, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hSeq, hcf, hchg, he2_lo, hg1, hloss, hmcap, hmp, hp, hpb2, hpeq, hr3, hres, hsc2, hsf, hwp, hwr, hzz]
          · linarith only [hDeq, hSeq, hcf, hchg, he2_lo, hep0, hg1, hh, hloss, hmcap, hmp, hp, hpb2, hpeq, hr3, hres, hsc2, hsf, hwp, hwr, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hcf, hchg, hdl, he2_lo, hep0, hff, hg1, hh, hmp, hp, hpb2, hpb_pos, hr3, hsf, hwp, hwr, hyy1, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hSeq, hchg, he2_lo, hff, hg1, hh, hloss, hpeq, hr2, hres, hsc2, hsf, hwp, hyy1, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hchg, hdl, he2_lo, hep0, hff, hg1, hh, hloss, hp, hpeq, hpl, hr2, hsc2, hsf, hwp, hyy1, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hSeq, hcf, hchg, he2_lo, hg1, hloss, hmcap, hmp, hp, hpb2, hpeq, hr2, hres, hsc2, hsf, hwp, hwr, hzz]
          · linarith only [hDeq, hSeq, hcf, hchg, he2_lo, hep0, hg1, hh, hloss, hmcap, hmp, hp, hpb2, hpeq, hr2, hres, hsc2, hsf, hwp, hwr, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hcf, hchg, hdl, he2_lo, hep0, hff, hg1, hh, hmp, hp, hpb2, hpb_pos, hr2, hsf, hwp, hwr, hyy1, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hSeq, hVeq, hchg, hdeq, he2_lo, hg1, hloss, hpeq, hr2, hr3, hratio, hsc2, hsf, hwp, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hH, hSeq, hVeq, hchg, hdeq, he2_lo, hep0, hff, hg1, hh, hloss, hp, hpeq, hpl, hr2, hr3, hratio, hsc2, hsf, hwp, hyy1, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hSeq, hVeq, hcf, hchg, hdeq, he2_lo, hg1, hloss, hmcap, hmp, hpb2, hpeq, hr2, hr3, hratio, hsc2, hsf, hwp, hwr, hzz]
          · linarith only [hDeq, hH, hSeq, hVeq, hcf, hchg, hdeq, he2_lo, hep0, hg1, hh, hloss, hmcap, hmp, hpb2, hpeq, hr2, hr3, hratio, hsc2, hsf, hwp, hwr, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hH, hSeq, hVeq, hcf, hchg, hdeq, he2_lo, hep0, hff, hg1, hh, hmp, hp, hpb2, hpb_pos, hr2, hr3, hratio, hsf, hwp, hwr, hyy1, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, hchg, hdeq, hdl, he2_lo, hep0, hg1, hm, hr2, hr3, hratio, hwp, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hSeq, hVeq, hchg, hdeq, he2_lo, hg1, hloss, hpeq, hr2, hr3, hratio, hsc2, hsf, hwp, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hH, hSeq, hVeq, hchg, hdeq, he2_lo, hep0, hff, hg1, hh, hloss, hp, hpeq, hpl, hr2, hr3, hratio, hsc2, hsf, hwp, hyy1, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hSeq, hVeq, hcf, hchg, hdeq, he2_lo, hg, hg1, hmp, hpb2, hr2, hr3, hratio, hwp, hzz]
          · linarith only [hDeq, hH, hSeq, hVeq, hcf, hchg, hdeq, he2_lo, hep0, hg, hg1, hh, hloss, hmp, hpb2, hpeq, hr2, hr3, hratio, hsc2, hsf, hwp, hwr, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hH, hSeq, hVeq, hcf, hchg, hdeq, he2_lo, hep0, hg1, hh, hloss, hmp, hpb2, hpb_pos, hpeq, hr2, hr3, hratio, hsc2, hsf, hwp, hwr, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, hchg, hdeq, hdl, he2_lo, hep0, hg1, hm, hr2, hr3, hratio, hwp, hzz]
  · have he2_lo : (-1 : ℤ) ≤ e2 := by clear * - ho hsf hzz; omega
    rcases hhell with ⟨hr1, hr2, hr3, hr4⟩ | ⟨hr1, hr2, hr3, hr4⟩ | ⟨hr1, hr2⟩ | ⟨hr1, hr2, hr3⟩ | ⟨hr1, hr2⟩ | ⟨hr1, hr2, hr3⟩ | ⟨hr1, hr2, hr3⟩ | ⟨hr1, hr2, hr3⟩ | ⟨hr1, hr2, hr3⟩
    · linarith only [hDeq, hH, hP, hSeq, hVeq, ha, hcf, hchg, hdeq, hff, hg1, hh, hr1, hr4, hratio, hres, hsf, hyy1, hzd, hzz]
    · linarith only [hDeq, hP, hSeq, hVeq, hcf, hchg, hdeq, hff, hg1, hh, ho, hr1, hr4, hratio, hres, hsf, hyd, hyy1, hzd0, hzz]
    · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchg, hdeq, hdl, hep0, hg1, hm, ho, hr1, hr2, hratio, hsf, hzd, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchg, hdeq, hg1, hloss, ho, hpeq, hr1, hr3, hratio, hsc2, hsf, hzd0, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hP, hSeq, hVeq, ha, hcf, hchg, hdeq, hep0, hff, hg1, hloss, hp, hpb1, hpeq, hr1, hr3, hratio, hsc2, hsf, hwp, hyy1, hzd0, hzz]
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchg, hcr1, hdeq, hep0, hg1, hloss, ho, hp, hpeq, hr1, hr3, hratio, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr1, hcr2, hdeq, hep0, hff, hg1, hh, ho, hpl, hr1, hr3, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr1, hcr2, hdeq, hep0, hff, hg1, hh, ho, hpl, hr1, hr3, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr1, hdeq, hep0, hg1, hh, hloss, hp, hpb2, hpb_pos, hpeq, hr1, hr3, hratio, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr1, hcr2, hdeq, hep0, hff, hg1, hh, ho, hpl, hr1, hr3, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr1, hcr2, hdeq, hep0, hff, hg1, hh, ho, hpl, hr1, hr3, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hdeq, hdl, hep0, hg1, hloss, hp, hpeq, hr2, hr3, hratio, hres, hsc2, hsf, hzd, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchg, hdeq, hg1, hloss, ho, hpeq, hr1, hr2, hratio, hsc2, hsf, hzd0, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hP, hSeq, hVeq, ha, hcf, hchg, hdeq, hep0, hff, hg1, hloss, hp, hpb1, hpeq, hr1, hr2, hratio, hsc2, hsf, hwp, hyy1, hzd0, hzz]
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr1, hdeq, hep0, hg1, hloss, hmcap, hp, hpeq, hr1, hr2, hratio, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr1, hcr2, hdeq, hep0, hff, hg1, hh, ho, hpl, hr1, hr2, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr1, hcr2, hdeq, hep0, hff, hg1, hh, ho, hpl, hr1, hr2, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr1, hdeq, hep0, hg1, hh, hloss, hp, hpb2, hpb_pos, hpeq, hr1, hr2, hratio, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr1, hcr2, hdeq, hep0, hff, hg1, hh, ho, hpl, hr1, hr2, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr1, hcr2, hdeq, hep0, hff, hg1, hh, ho, hpl, hr1, hr2, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hSeq, hVeq, ha, hcf, hchg, hdeq, hg1, hloss, hmcap, hmp, hp, hpb2, hpeq, hr1, hr2, hratio, hsc2, hsf, hwr, hzd0, hzz]
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hSeq, hVeq, hcf, hchg, hcr1, hdeq, hep0, hg1, hh, hloss, hmcap, hmp, hpb2, hpeq, hr1, hr2, hratio, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, ha, hcf, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hmp, hp, hpb2, hr2, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, ha, hcf, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hmp, hp, hpb2, hr2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hSeq, hVeq, hcf, hchg, hcr1, hdeq, hep0, hg1, hh, hloss, hmp, hpb2, hpb_pos, hpeq, hr1, hr2, hratio, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, ha, hcf, hchg, hcr1, hdl, hep0, hff, hg1, hh, hmp, hp, hpb2, hpb_pos, hr2, hsf, hwr, hyd, hyy1, hzz]
            · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hp, hpb2, hpb_pos, hr2, hsf, hwr, hyd, hyy1, hzd, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hP, hSeq, hVeq, hcf, hchg, hdeq, hg1, hloss, ho, hpeq, hr2, hr3, hratio, hsc2, hsf, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hP, hSeq, hVeq, ha, hcf, hchg, hdeq, hep0, hff, hg1, hloss, hp, hpb1, hpeq, hr2, hr3, hratio, hsc2, hsf, hwp, hyy1, hzz]
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hP, hSeq, hVeq, hcf, hchg, hcr1, hdeq, hep0, hg1, hloss, ho, hp, hpeq, hr2, hr3, hratio, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr1, hcr2, hdeq, hep0, hff, hg1, hh, ho, hpl, hr2, hr3, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr1, hcr2, hdeq, hep0, hff, hg1, hh, ho, hpl, hr2, hr3, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hSeq, hVeq, hchg, hcr1, hdeq, hep0, hg1, hh, hloss, hp, hpb2, hpb_pos, hpeq, hr2, hr3, hratio, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr1, hcr2, hdeq, hep0, hff, hg1, hh, ho, hpl, hr2, hr3, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr1, hcr2, hdeq, hep0, hff, hg1, hh, ho, hpl, hr2, hr3, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hSeq, hVeq, ha, hchg, hcr1, hdeq, hg1, hloss, hp, hpeq, hr1, hr2, hratio, hres, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hcr1, hcr2, hdeq, hdl, hep0, hff, hg1, hp, hpb1, hr1, hr2, hratio, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hcr1, hcr2, hdeq, hdl, hep0, hff, hg1, hp, hpb1, hr1, hr2, hratio, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hSeq, hVeq, ha, hchg, hcr1, hdeq, hg1, hloss, hp, hpeq, hr1, hr2, hratio, hres, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hcr1, hcr2, hdeq, hdl, hep0, hff, hg1, hh, hp, hr1, hr2, hratio, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hcr1, hcr2, hdeq, hdl, hep0, hff, hg1, hh, hp, hr1, hr2, hratio, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hSeq, hVeq, ha, hchg, hcr1, hdeq, hg1, hloss, hp, hpeq, hr1, hr2, hratio, hres, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hcr1, hcr2, hdeq, hdl, hep0, hff, hg1, hh, hp, hr1, hr2, hratio, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hcr1, hcr2, hdeq, hdl, hep0, hff, hg1, hh, hp, hr1, hr2, hratio, hsf, hwr, hyd, hyy1, hzd0, hzz]
    · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchg, hdeq, hdl, hep0, hg1, hm, ho, hr2, hr3, hratio, hsf, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchg, hdeq, hg1, hloss, ho, hpeq, hr1, hr2, hratio, hsc2, hsf, hzd0, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hP, hSeq, hVeq, ha, hcf, hchg, hdeq, hep0, hff, hg1, hloss, hp, hpb1, hpeq, hr1, hr2, hratio, hsc2, hsf, hwp, hyy1, hzd0, hzz]
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr1, hdeq, hep0, hg1, hloss, hmcap, hp, hpeq, hr1, hr2, hratio, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr1, hcr2, hdeq, hep0, hff, hg1, hh, ho, hpl, hr1, hr2, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr1, hcr2, hdeq, hep0, hff, hg1, hh, ho, hpl, hr1, hr2, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr1, hdeq, hep0, hg1, hh, hloss, hp, hpb2, hpb_pos, hpeq, hr1, hr2, hratio, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr1, hcr2, hdeq, hep0, hff, hg1, hh, ho, hpl, hr1, hr2, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr1, hcr2, hdeq, hep0, hff, hg1, hh, ho, hpl, hr1, hr2, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hSeq, hVeq, ha, hcf, hchg, hdeq, hg1, hloss, hmcap, hmp, hp, hpb2, hpeq, hr1, hr2, hratio, hsc2, hsf, hwr, hzd0, hzz]
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, hcf, hchg, hcr1, hdeq, hep0, hg1, hh, hloss, hmcap, hmp, hpb2, hpeq, hr1, hr2, hratio, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, ha, hcf, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hmp, hp, hpb2, hr2, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, ha, hcf, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hmp, hp, hpb2, hr2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, hcf, hchg, hcr1, hdeq, hep0, hg1, hh, hloss, hmp, hpb2, hpb_pos, hpeq, hr1, hr2, hratio, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, ha, hcf, hchg, hcr1, hdl, hep0, hff, hg1, hh, hmp, hp, hpb2, hpb_pos, hr2, hsf, hwr, hyd, hyy1, hzz]
            · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hp, hpb2, hpb_pos, hr2, hsf, hwr, hyd, hyy1, hzd, hzz]
    · linarith only [hH, hr1, hr3, hzd0]
  · have he2_lo : (-1 : ℤ) ≤ e2 := by clear * - ho hsf hzz; omega
    rcases hhell with ⟨hr1, hr2, hr3, hr4⟩ | ⟨hr1, hr2, hr3, hr4⟩ | ⟨hr1, hr2⟩ | ⟨hr1, hr2, hr3⟩ | ⟨hr1, hr2⟩ | ⟨hr1, hr2, hr3⟩ | ⟨hr1, hr2, hr3⟩ | ⟨hr1, hr2, hr3⟩ | ⟨hr1, hr2, hr3⟩
    · linarith only [hDeq, hH, hP, hSeq, hVeq, ha, hcf, hchgLo, hdeq, hff, hg1, hh, hr1, hr4, hratio, hres, hsf, hyy1, hzd, hzz]
    · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchgLo, hdeq, hff, hg1, hh, ho, hr1, hr4, hratio, hres, hsf, hyd, hyy1, hzd, hzz]
    · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchgLo, hdeq, hdl, hep0, hg1, hm, ho, hr1, hr2, hratio, hsf, hzd, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchgLo, hdeq, hg1, hloss, ho, hpeq, hr1, hr3, hratio, hsc2, hsf, hzd0, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hP, hSeq, hVeq, ha, hcf, hchgLo, hdeq, hep0, hff, hg1, hloss, hp, hpb1, hpeq, hr1, hr3, hratio, hsc2, hsf, hwp, hyy1, hzd0, hzz]
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchgLo, hcr1, hdeq, hep0, hg1, hloss, ho, hp, hpeq, hr1, hr3, hratio, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hcr1, hcr2, hdeq, hep0, hff, hg1, hh, ho, hpl, hr1, hr3, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hcr1, hcr2, hdeq, hep0, hff, hg1, hh, ho, hpl, hr1, hr3, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hcr1, hdeq, hep0, hg1, hh, hloss, hp, hpb2, hpb_pos, hpeq, hr1, hr3, hratio, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hcr1, hcr2, hdeq, hep0, hff, hg1, hh, ho, hpl, hr1, hr3, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hcr1, hcr2, hdeq, hep0, hff, hg1, hh, ho, hpl, hr1, hr3, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · linarith only [hDeq, hH, hSeq, hVeq, ha, hchgLo, hdeq, hdl, hep0, hg1, hloss, hp, hpeq, hr2, hr3, hratio, hres, hsc2, hsf, hzd, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchgLo, hdeq, hg1, hloss, ho, hpeq, hr1, hr2, hratio, hsc2, hsf, hzd0, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hP, hSeq, hVeq, ha, hcf, hchgLo, hdeq, hep0, hff, hg1, hloss, hp, hpb1, hpeq, hr1, hr2, hratio, hsc2, hsf, hwp, hyy1, hzd0, hzz]
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchgLo, hcr1, hdeq, hep0, hg1, hloss, ho, hp, hpeq, hr1, hr2, hratio, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hcr1, hcr2, hdeq, hep0, hff, hg1, hh, ho, hpl, hr1, hr2, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hcr1, hcr2, hdeq, hep0, hff, hg1, hh, ho, hpl, hr1, hr2, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hcr1, hdeq, hep0, hg1, hh, hloss, hp, hpb2, hpb_pos, hpeq, hr1, hr2, hratio, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hcr1, hcr2, hdeq, hep0, hff, hg1, hh, ho, hpl, hr1, hr2, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hcr1, hcr2, hdeq, hep0, hff, hg1, hh, ho, hpl, hr1, hr2, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hSeq, ha, hcf, hchgLo, hg1, hloss, hmcap, hmp, hp, hpb2, hpeq, hr2, hres, hsc2, hsf, hwr, hzz]
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hcf, hchgLo, hcr1, hep0, hg1, hh, hloss, hmcap, hmp, hp, hpb2, hpeq, hr2, hres, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, ha, hcf, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hmp, hp, hpb2, hr2, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hmcap, hp, hr2, hsf, hwr, hyd, hyy1, hzd, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hchgLo, hcr1, hdl, hep0, hg1, hh, hloss, hp, hpb2, hpb_pos, hpeq, hr2, hres, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, ha, hcf, hchgLo, hcr1, hdl, hep0, hff, hg1, hh, hmp, hp, hpb2, hpb_pos, hr2, hsf, hwr, hyd, hyy1, hzz]
            · linarith only [hDeq, hH, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hp, hpb2, hpb_pos, hr2, hsf, hwr, hyd, hyy1, hzd, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchgLo, hdeq, hg1, hloss, ho, hpeq, hr2, hr3, hratio, hsc2, hsf, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hP, hSeq, hVeq, ha, hcf, hchgLo, hdeq, hep0, hff, hg1, hloss, hp, hpb1, hpeq, hr2, hr3, hratio, hsc2, hsf, hwp, hyy1, hzz]
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchgLo, hcr1, hdeq, hep0, hg1, hloss, ho, hp, hpeq, hr2, hr3, hratio, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hcr1, hcr2, hdeq, hep0, hff, hg1, hh, ho, hpl, hr2, hr3, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hcr1, hcr2, hdeq, hep0, hff, hg1, hh, ho, hpl, hr2, hr3, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hcr1, hdeq, hep0, hg1, hh, hloss, hp, hpb2, hpb_pos, hpeq, hr2, hr3, hratio, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hcr1, hcr2, hdeq, hep0, hff, hg1, hh, ho, hpl, hr2, hr3, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hcr1, hcr2, hdeq, hep0, hff, hg1, hh, ho, hpl, hr2, hr3, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · linarith only [hDeq, hH, hSeq, hVeq, ha, hchgLo, hdeq, hdl, hep0, hg1, hloss, hp, hpeq, hr1, hr2, hratio, hres, hsc2, hsf, hzd, hzz]
    · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchgLo, hdeq, hdl, hep0, hg1, hm, ho, hr2, hr3, hratio, hsf, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchgLo, hdeq, hg1, hloss, ho, hpeq, hr1, hr2, hratio, hsc2, hsf, hzd0, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hP, hSeq, hVeq, ha, hcf, hchgLo, hdeq, hep0, hff, hg1, hloss, hp, hpb1, hpeq, hr1, hr2, hratio, hsc2, hsf, hwp, hyy1, hzd0, hzz]
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchgLo, hcr1, hdeq, hep0, hg1, hloss, ho, hp, hpeq, hr1, hr2, hratio, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hcr1, hcr2, hdeq, hep0, hff, hg1, hh, ho, hpl, hr1, hr2, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hcr1, hcr2, hdeq, hep0, hff, hg1, hh, ho, hpl, hr1, hr2, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hcr1, hdeq, hep0, hg1, hh, hloss, hp, hpb2, hpb_pos, hpeq, hr1, hr2, hratio, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hcr1, hcr2, hdeq, hep0, hff, hg1, hh, ho, hpl, hr1, hr2, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hcr1, hcr2, hdeq, hep0, hff, hg1, hh, ho, hpl, hr1, hr2, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hSeq, ha, hcf, hchgLo, hg1, hloss, hmcap, hmp, hp, hpb2, hpeq, hr2, hres, hsc2, hsf, hwr, hzz]
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hcf, hchgLo, hcr1, hep0, hg1, hh, hloss, hmcap, hmp, hp, hpb2, hpeq, hr2, hres, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, ha, hcf, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hmp, hp, hpb2, hr2, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, ha, hcf, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hmp, hp, hpb2, hr2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hchgLo, hcr1, hdl, hep0, hg1, hh, hloss, hp, hpb2, hpb_pos, hpeq, hr2, hres, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, ha, hcf, hchgLo, hcr1, hdl, hep0, hff, hg1, hh, hmp, hp, hpb2, hpb_pos, hr2, hsf, hwr, hyd, hyy1, hzz]
            · linarith only [hDeq, hH, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hp, hpb2, hpb_pos, hr2, hsf, hwr, hyd, hyy1, hzd, hzz]
    · linarith only [hH, hr1, hr3, hzd0]
private theorem lossHasse6416_zero_int
    (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb : ℤ)
    (ha : 0 ≤ a) (hh : -1 ≤ h) (ho : -1 ≤ o) (hg : 0 ≤ g) (hg1_0 : 0 ≤ g1)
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
    (hloss : loss = -(o + 2 * fw)) (hDeq : x = e2 + wp) (hVeq : Vv = kr - 2 * x)
    (hSeq : sc = k + R - g1)
    (hres : -11 ≤ a + zz + 4 * sc)
    (horigY : (g = 0 ∧ yy = 0) ∨ (1 ≤ g ∧ yy = 1))
    (chg H az Hell : ℤ) (hH : 16 ≤ H) (hchg : 0 ≤ chg) (hchgLo : g1 - H ≤ chg)
    (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz)
    (hg1c : (g1 = 0 ∧ zz = 0) ∨ (g1 = H ∧ zd = 0 ∧ zz = 1) ∨ (2 * H ≤ g1 ∧ zd = 0 ∧ zz = 1))
    (hhell :
      (az = 0 ∧ 0 ≤ Hell ∧ (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ≤ (g1 + yd - wp) ∧
        4 * (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) - H ≤ Hell) ∨
      (az = 0 ∧ 0 ≤ Hell ∧ (g1 + yd - wp) ≤ (zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz) ∧
        4 * (g1 + yd - wp) - H ≤ Hell) ∨
      (16 * az ≤ -2 * H ∧ 0 ≤ Hell) ∨
      (2 * H ≤ 16 * az ∧ 16 * az ≤ 4 * H ∧ 0 ≤ Hell) ∨
      (6 * H ≤ 16 * az ∧ 0 ≤ Hell) ∨
      (16 * az ≤ 5 * H ∧ -H ≤ Hell ∧ H ≤ 16 * az - 4 * zd) ∨
      (16 * az ≤ 5 * H ∧ -H ≤ Hell ∧ H ≤ 4 * zd - 16 * az) ∨
      (7 * H ≤ 16 * az ∧ -H ≤ Hell ∧ H ≤ 16 * az - 4 * zd) ∨
      (7 * H ≤ 16 * az ∧ -H ≤ Hell ∧ H ≤ 4 * zd - 16 * az)) :
    95 * g1 - 89 * R ≤ 16 * k + 294 * x + 88 * zz + 13 * chg + 2 * Hell + (239) := by
  suffices hgoal : 95 * g1 - 89 * R - (16 * k + 294 * x + 88 * zz + 13 * chg + 2 * Hell) ≤ (239) by linarith only [hgoal]
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
  · have he2_lo : (0 : ℤ) ≤ e2 := by clear * - ho hsf hzz; omega
    rcases hhell with ⟨hr1, hr2, hr3, hr4⟩ | ⟨hr1, hr2, hr3, hr4⟩ | ⟨hr1, hr2⟩ | ⟨hr1, hr2, hr3⟩ | ⟨hr1, hr2⟩ | ⟨hr1, hr2, hr3⟩ | ⟨hr1, hr2, hr3⟩ | ⟨hr1, hr2, hr3⟩ | ⟨hr1, hr2, hr3⟩
    · linarith only [hDeq, hSeq, hVeq, hchg, hdeq, hdl, he2_lo, hep0, hg1, hm, hr1, hr2, hratio, hwp, hzd, hzz]
    · linarith only [hDeq, hSeq, hVeq, hchg, hdeq, hdl, he2_lo, hep0, hg1, hm, hr1, hr2, hratio, hwp, hzd, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, hchg, hdeq, hdl, he2_lo, hep0, hg1, hm, hr1, hr2, hratio, hwp, hzd, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hchg, hdl, he2_lo, hep0, hg1, hloss, hm, hpeq, hr3, hsc2, hsf, hwp, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hchg, hdl, he2_lo, hep0, hff, hg1, hh, hloss, hp, hpeq, hpl, hr3, hsc2, hsf, hwp, hyy1, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hcf, hchg, hdl, he2_lo, hep0, hg1, hloss, hmcap, hmp, hpb2, hpeq, hr3, hsc2, hsf, hwp, hwr, hzz]
          · linarith only [hDeq, hcf, hchg, hdl, he2_lo, hep0, hg1, hh, hloss, hmcap, hmp, hpb2, hpeq, hr3, hsc2, hsf, hwp, hwr, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hcf, hchg, hdl, he2_lo, hep0, hff, hg1, hh, hmp, hp, hpb2, hpb_pos, hr3, hsf, hwp, hwr, hyy1, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hchg, hdl, he2_lo, hep0, hg1, hloss, hm, hpeq, hr2, hsc2, hsf, hwp, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hchg, hdl, he2_lo, hep0, hff, hg1, hh, hloss, hp, hpeq, hpl, hr2, hsc2, hsf, hwp, hyy1, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hcf, hchg, hdl, he2_lo, hep0, hg1, hloss, hmcap, hmp, hpb2, hpeq, hr2, hsc2, hsf, hwp, hwr, hzz]
          · linarith only [hDeq, hcf, hchg, hdl, he2_lo, hep0, hg1, hh, hloss, hmcap, hmp, hpb2, hpeq, hr2, hsc2, hsf, hwp, hwr, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hcf, hchg, hdl, he2_lo, hep0, hff, hg1, hh, hmp, hp, hpb2, hpb_pos, hr2, hsf, hwp, hwr, hyy1, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hSeq, hVeq, hchg, hdeq, he2_lo, hg1, hloss, hpeq, hr2, hr3, hratio, hsc2, hsf, hwp, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hH, hSeq, hVeq, hchg, hdeq, he2_lo, hep0, hff, hg1, hh, hloss, hp, hpeq, hpl, hr2, hr3, hratio, hsc2, hsf, hwp, hyy1, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hSeq, hVeq, hcf, hchg, hdeq, he2_lo, hg1, hloss, hmcap, hmp, hpb2, hpeq, hr2, hr3, hratio, hsc2, hsf, hwp, hwr, hzz]
          · linarith only [hDeq, hH, hSeq, hVeq, hcf, hchg, hdeq, he2_lo, hep0, hg1, hh, hloss, hmcap, hmp, hpb2, hpeq, hr2, hr3, hratio, hsc2, hsf, hwp, hwr, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hH, hSeq, hVeq, hcf, hchg, hdeq, he2_lo, hep0, hff, hg1, hh, hmp, hp, hpb2, hpb_pos, hr2, hr3, hratio, hsf, hwp, hwr, hyy1, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, hchg, hdeq, hdl, he2_lo, hep0, hg1, hm, hr2, hr3, hratio, hwp, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hSeq, hVeq, hchg, hdeq, he2_lo, hg1, hloss, hpeq, hr2, hr3, hratio, hsc2, hsf, hwp, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hH, hSeq, hVeq, hchg, hdeq, he2_lo, hep0, hff, hg1, hh, hloss, hp, hpeq, hpl, hr2, hr3, hratio, hsc2, hsf, hwp, hyy1, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hSeq, hVeq, hcf, hchg, hdeq, he2_lo, hg, hg1, hmp, hpb2, hr2, hr3, hratio, hwp, hzz]
          · linarith only [hDeq, hH, hSeq, hVeq, hcf, hchg, hdeq, he2_lo, hep0, hg, hg1, hh, hloss, hmp, hpb2, hpeq, hr2, hr3, hratio, hsc2, hsf, hwp, hwr, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hH, hSeq, hVeq, hcf, hchg, hdeq, he2_lo, hep0, hg1, hh, hloss, hmp, hpb2, hpb_pos, hpeq, hr2, hr3, hratio, hsc2, hsf, hwp, hwr, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, hchg, hdeq, hdl, he2_lo, hep0, hg1, hm, hr2, hr3, hratio, hwp, hzz]
  · have he2_lo : (-1 : ℤ) ≤ e2 := by clear * - ho hsf hzz; omega
    rcases hhell with ⟨hr1, hr2, hr3, hr4⟩ | ⟨hr1, hr2, hr3, hr4⟩ | ⟨hr1, hr2⟩ | ⟨hr1, hr2, hr3⟩ | ⟨hr1, hr2⟩ | ⟨hr1, hr2, hr3⟩ | ⟨hr1, hr2, hr3⟩ | ⟨hr1, hr2, hr3⟩ | ⟨hr1, hr2, hr3⟩
    · linarith only [hDeq, hH, hP, hSeq, hVeq, ha, hcf, hchg, hdeq, hdl, hep0, hff, hg1, hh, hm, hr1, hr4, hratio, hsf, hyy1, hzd, hzz]
    · linarith only [hDeq, hP, hSeq, hVeq, hcf, hchg, hdeq, hff, hg1, hh, ho, hr1, hr4, hratio, hres, hsf, hyd, hyy1, hzd0, hzz]
    · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchg, hdeq, hdl, hep0, hg1, hm, ho, hr1, hr2, hratio, hsf, hzd, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchg, hdeq, hg1, hloss, ho, hpeq, hr1, hr3, hratio, hsc2, hsf, hzd0, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hP, hSeq, hVeq, ha, hcf, hchg, hdeq, hep0, hff, hg1, hloss, hp, hpb1, hpeq, hr1, hr3, hratio, hsc2, hsf, hwp, hyy1, hzd0, hzz]
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchg, hcr1, hdeq, hep0, hg1, hloss, ho, hp, hpeq, hr1, hr3, hratio, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr1, hcr2, hdeq, hep0, hff, hg1, hh, ho, hpl, hr1, hr3, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr1, hcr2, hdeq, hep0, hff, hg1, hh, ho, hpl, hr1, hr3, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr1, hdeq, hep0, hg1, hh, hloss, hp, hpb2, hpb_pos, hpeq, hr1, hr3, hratio, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr1, hcr2, hdeq, hep0, hff, hg1, hh, ho, hpl, hr1, hr3, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr1, hcr2, hdeq, hep0, hff, hg1, hh, ho, hpl, hr1, hr3, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hdeq, hdl, hep0, hg1, hloss, hp, hpeq, hr2, hr3, hratio, hres, hsc2, hsf, hzd, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchg, hdeq, hg1, hloss, ho, hpeq, hr1, hr2, hratio, hsc2, hsf, hzd0, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hP, hSeq, hVeq, ha, hcf, hchg, hdeq, hep0, hff, hg1, hloss, hp, hpb1, hpeq, hr1, hr2, hratio, hsc2, hsf, hwp, hyy1, hzd0, hzz]
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr1, hdeq, hep0, hg1, hloss, hmcap, hp, hpeq, hr1, hr2, hratio, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr1, hcr2, hdeq, hep0, hff, hg1, hh, ho, hpl, hr1, hr2, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr1, hcr2, hdeq, hep0, hff, hg1, hh, ho, hpl, hr1, hr2, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr1, hdeq, hep0, hg1, hh, hloss, hp, hpb2, hpb_pos, hpeq, hr1, hr2, hratio, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr1, hcr2, hdeq, hep0, hff, hg1, hh, ho, hpl, hr1, hr2, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr1, hcr2, hdeq, hep0, hff, hg1, hh, ho, hpl, hr1, hr2, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hSeq, hVeq, ha, hcf, hchg, hdeq, hg1, hloss, hmcap, hmp, hp, hpb2, hpeq, hr1, hr2, hratio, hsc2, hsf, hwr, hzd0, hzz]
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hSeq, hVeq, hcf, hchg, hcr1, hdeq, hep0, hg1, hh, hloss, hmcap, hmp, hpb2, hpeq, hr1, hr2, hratio, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, ha, hcf, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hmp, hp, hpb2, hr2, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, ha, hcf, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hmp, hp, hpb2, hr2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hSeq, hVeq, hcf, hchg, hcr1, hdeq, hep0, hg1, hh, hloss, hmp, hpb2, hpb_pos, hpeq, hr1, hr2, hratio, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, ha, hcf, hchg, hcr1, hdl, hep0, hff, hg1, hh, hmp, hp, hpb2, hpb_pos, hr2, hsf, hwr, hyd, hyy1, hzz]
            · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hp, hpb2, hpb_pos, hr2, hsf, hwr, hyd, hyy1, hzd, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hP, hSeq, hVeq, hcf, hchg, hdeq, hg1, hloss, ho, hpeq, hr2, hr3, hratio, hsc2, hsf, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hP, hSeq, hVeq, ha, hcf, hchg, hdeq, hep0, hff, hg1, hloss, hp, hpb1, hpeq, hr2, hr3, hratio, hsc2, hsf, hwp, hyy1, hzz]
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hP, hSeq, hVeq, hcf, hchg, hcr1, hdeq, hep0, hg1, hloss, ho, hp, hpeq, hr2, hr3, hratio, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr1, hcr2, hdeq, hep0, hff, hg1, hh, ho, hpl, hr2, hr3, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr1, hcr2, hdeq, hep0, hff, hg1, hh, ho, hpl, hr2, hr3, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hSeq, hVeq, hchg, hcr1, hdeq, hep0, hg1, hh, hloss, hp, hpb2, hpb_pos, hpeq, hr2, hr3, hratio, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr1, hcr2, hdeq, hep0, hff, hg1, hh, ho, hpl, hr2, hr3, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr1, hcr2, hdeq, hep0, hff, hg1, hh, ho, hpl, hr2, hr3, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · linarith only [hDeq, hSeq, hVeq, ha, hchg, hdeq, hdl, hep0, hg1, hloss, hp, hpeq, hr1, hr2, hratio, hres, hsc2, hsf, hzd, hzz]
    · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchg, hdeq, hdl, hep0, hg1, hm, ho, hr2, hr3, hratio, hsf, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchg, hdeq, hg1, hloss, ho, hpeq, hr1, hr2, hratio, hsc2, hsf, hzd0, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hP, hSeq, hVeq, ha, hcf, hchg, hdeq, hep0, hff, hg1, hloss, hp, hpb1, hpeq, hr1, hr2, hratio, hsc2, hsf, hwp, hyy1, hzd0, hzz]
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr1, hdeq, hep0, hg1, hloss, hmcap, hp, hpeq, hr1, hr2, hratio, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr1, hcr2, hdeq, hep0, hff, hg1, hh, ho, hpl, hr1, hr2, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr1, hcr2, hdeq, hep0, hff, hg1, hh, ho, hpl, hr1, hr2, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr1, hdeq, hep0, hg1, hh, hloss, hp, hpb2, hpb_pos, hpeq, hr1, hr2, hratio, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr1, hcr2, hdeq, hep0, hff, hg1, hh, ho, hpl, hr1, hr2, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr1, hcr2, hdeq, hep0, hff, hg1, hh, ho, hpl, hr1, hr2, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hSeq, hVeq, ha, hcf, hchg, hdeq, hg1, hloss, hmcap, hmp, hp, hpb2, hpeq, hr1, hr2, hratio, hsc2, hsf, hwr, hzd0, hzz]
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, hcf, hchg, hcr1, hdeq, hep0, hg1, hh, hloss, hmcap, hmp, hpb2, hpeq, hr1, hr2, hratio, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, ha, hcf, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hmp, hp, hpb2, hr2, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, ha, hcf, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hmp, hp, hpb2, hr2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, hcf, hchg, hcr1, hdeq, hep0, hg1, hh, hloss, hmp, hpb2, hpb_pos, hpeq, hr1, hr2, hratio, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, ha, hcf, hchg, hcr1, hdl, hep0, hff, hg1, hh, hmp, hp, hpb2, hpb_pos, hr2, hsf, hwr, hyd, hyy1, hzz]
            · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hp, hpb2, hpb_pos, hr2, hsf, hwr, hyd, hyy1, hzd, hzz]
    · linarith only [hH, hr1, hr3, hzd0]
  · have he2_lo : (-1 : ℤ) ≤ e2 := by clear * - ho hsf hzz; omega
    rcases hhell with ⟨hr1, hr2, hr3, hr4⟩ | ⟨hr1, hr2, hr3, hr4⟩ | ⟨hr1, hr2⟩ | ⟨hr1, hr2, hr3⟩ | ⟨hr1, hr2⟩ | ⟨hr1, hr2, hr3⟩ | ⟨hr1, hr2, hr3⟩ | ⟨hr1, hr2, hr3⟩ | ⟨hr1, hr2, hr3⟩
    · linarith only [hDeq, hH, hP, hSeq, hVeq, ha, hcf, hchgLo, hdeq, hff, hg1, hh, hr1, hr4, hratio, hres, hsf, hyy1, hzd, hzz]
    · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchgLo, hdeq, hff, hg1, hh, ho, hr1, hr4, hratio, hres, hsf, hyd, hyy1, hzd, hzz]
    · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchgLo, hdeq, hdl, hep0, hg1, hm, ho, hr1, hr2, hratio, hsf, hzd, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchgLo, hdeq, hg1, hloss, ho, hpeq, hr1, hr3, hratio, hsc2, hsf, hzd0, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hP, hSeq, hVeq, ha, hcf, hchgLo, hdeq, hep0, hff, hg1, hloss, hp, hpb1, hpeq, hr1, hr3, hratio, hsc2, hsf, hwp, hyy1, hzd0, hzz]
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchgLo, hcr1, hdeq, hep0, hg1, hloss, ho, hp, hpeq, hr1, hr3, hratio, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hcr1, hcr2, hdeq, hep0, hff, hg1, hh, ho, hpl, hr1, hr3, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hcr1, hcr2, hdeq, hep0, hff, hg1, hh, ho, hpl, hr1, hr3, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hcr1, hdeq, hep0, hg1, hh, hloss, hp, hpb2, hpb_pos, hpeq, hr1, hr3, hratio, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hcr1, hcr2, hdeq, hep0, hff, hg1, hh, ho, hpl, hr1, hr3, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hcr1, hcr2, hdeq, hep0, hff, hg1, hh, ho, hpl, hr1, hr3, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · linarith only [hDeq, hH, hSeq, hVeq, ha, hchgLo, hdeq, hdl, hep0, hg1, hloss, hp, hpeq, hr2, hr3, hratio, hres, hsc2, hsf, hzd, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchgLo, hdeq, hg1, hloss, ho, hpeq, hr1, hr2, hratio, hsc2, hsf, hzd0, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hP, hSeq, hVeq, ha, hcf, hchgLo, hdeq, hep0, hff, hg1, hloss, hp, hpb1, hpeq, hr1, hr2, hratio, hsc2, hsf, hwp, hyy1, hzd0, hzz]
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchgLo, hcr1, hdeq, hep0, hg1, hloss, ho, hp, hpeq, hr1, hr2, hratio, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hcr1, hcr2, hdeq, hep0, hff, hg1, hh, ho, hpl, hr1, hr2, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hcr1, hcr2, hdeq, hep0, hff, hg1, hh, ho, hpl, hr1, hr2, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hcr1, hdeq, hep0, hg1, hh, hloss, hp, hpb2, hpb_pos, hpeq, hr1, hr2, hratio, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hcr1, hcr2, hdeq, hep0, hff, hg1, hh, ho, hpl, hr1, hr2, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hcr1, hcr2, hdeq, hep0, hff, hg1, hh, ho, hpl, hr1, hr2, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hSeq, ha, hcf, hchgLo, hg1, hloss, hmcap, hmp, hp, hpb2, hpeq, hr2, hres, hsc2, hsf, hwr, hzz]
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hcf, hchgLo, hcr1, hep0, hg1, hh, hloss, hmcap, hmp, hp, hpb2, hpeq, hr2, hres, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, ha, hcf, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hmp, hp, hpb2, hr2, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hmcap, hp, hr2, hsf, hwr, hyd, hyy1, hzd, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hchgLo, hcr1, hdl, hep0, hg1, hh, hloss, hp, hpb2, hpb_pos, hpeq, hr2, hres, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, ha, hcf, hchgLo, hcr1, hdl, hep0, hff, hg1, hh, hmp, hp, hpb2, hpb_pos, hr2, hsf, hwr, hyd, hyy1, hzz]
            · linarith only [hDeq, hH, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hp, hpb2, hpb_pos, hr2, hsf, hwr, hyd, hyy1, hzd, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchgLo, hdeq, hg1, hloss, ho, hpeq, hr2, hr3, hratio, hsc2, hsf, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hP, hSeq, hVeq, ha, hcf, hchgLo, hdeq, hep0, hff, hg1, hloss, hp, hpb1, hpeq, hr2, hr3, hratio, hsc2, hsf, hwp, hyy1, hzz]
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchgLo, hcr1, hdeq, hep0, hg1, hloss, ho, hp, hpeq, hr2, hr3, hratio, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hcr1, hcr2, hdeq, hep0, hff, hg1, hh, ho, hpl, hr2, hr3, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hcr1, hcr2, hdeq, hep0, hff, hg1, hh, ho, hpl, hr2, hr3, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hcr1, hdeq, hep0, hg1, hh, hloss, hp, hpb2, hpb_pos, hpeq, hr2, hr3, hratio, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hcr1, hcr2, hdeq, hep0, hff, hg1, hh, ho, hpl, hr2, hr3, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hcr1, hcr2, hdeq, hep0, hff, hg1, hh, ho, hpl, hr2, hr3, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · linarith only [hDeq, hH, hSeq, hVeq, ha, hchgLo, hdeq, hdl, hep0, hg1, hloss, hp, hpeq, hr1, hr2, hratio, hres, hsc2, hsf, hzd, hzz]
    · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchgLo, hdeq, hdl, hep0, hg1, hm, ho, hr2, hr3, hratio, hsf, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchgLo, hdeq, hg1, hloss, ho, hpeq, hr1, hr2, hratio, hsc2, hsf, hzd0, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hP, hSeq, hVeq, ha, hcf, hchgLo, hdeq, hep0, hff, hg1, hloss, hp, hpb1, hpeq, hr1, hr2, hratio, hsc2, hsf, hwp, hyy1, hzd0, hzz]
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchgLo, hcr1, hdeq, hep0, hg1, hloss, ho, hp, hpeq, hr1, hr2, hratio, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hcr1, hcr2, hdeq, hep0, hff, hg1, hh, ho, hpl, hr1, hr2, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hcr1, hcr2, hdeq, hep0, hff, hg1, hh, ho, hpl, hr1, hr2, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hcr1, hdeq, hep0, hg1, hh, hloss, hp, hpb2, hpb_pos, hpeq, hr1, hr2, hratio, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hcr1, hcr2, hdeq, hep0, hff, hg1, hh, ho, hpl, hr1, hr2, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hcr1, hcr2, hdeq, hep0, hff, hg1, hh, ho, hpl, hr1, hr2, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hSeq, ha, hcf, hchgLo, hg1, hloss, hmcap, hmp, hp, hpb2, hpeq, hr2, hres, hsc2, hsf, hwr, hzz]
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hcf, hchgLo, hcr1, hep0, hg1, hh, hloss, hmcap, hmp, hp, hpb2, hpeq, hr2, hres, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, ha, hcf, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hmp, hp, hpb2, hr2, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, ha, hcf, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hmp, hp, hpb2, hr2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hchgLo, hcr1, hdl, hep0, hg1, hh, hloss, hp, hpb2, hpb_pos, hpeq, hr2, hres, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, ha, hcf, hchgLo, hcr1, hdl, hep0, hff, hg1, hh, hmp, hp, hpb2, hpb_pos, hr2, hsf, hwr, hyd, hyy1, hzz]
            · linarith only [hDeq, hH, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hp, hpb2, hpb_pos, hr2, hsf, hwr, hyd, hyy1, hzd, hzz]
    · linarith only [hH, hr1, hr3, hzd0]

/-! ### `TerminalPointRows` Wrappers (`lossEven6416` & `lossHasse6416`) -/

theorem TerminalPointRows.lossEven6416 {k : TerminalSiteKind} {n : TerminalPointNumbers}
    (data : TerminalPointRows k n) (az H chg : ℤ) (hH : 16 ≤ H)
    (hratio : 4 * az = n.secondDenominator + 4 * n.terminalDenominator + 3 * n.terminalVOrder -
      n.resultantDirection - n.finalSource)
    (hchg : 0 ≤ chg) (hchgLo : n.secondNumerator - H ≤ chg)
    (hg1_0 : n.secondNumerator ≤ 0 ∨ H ≤ n.secondNumerator)
    (hg1_2 : n.secondNumerator ≤ H ∨ 2 * H ≤ n.secondNumerator)
    (hrg : 8 * az ≤ 2 * H ∨ 3 * H ≤ 8 * az) :
    10 * (n.secondNumerator - n.firstDirection) ≤
      3 * n.determinant + 25 * n.terminalDenominator + 10 * n.finalSource + 3 * chg +
      k.lossEvenBonus6416 := by
  have hep := hep_of_h6416 n
  have hcr := hcr_of_h6416 data
  have hsc := hsc_of_h6416 data
  have hpe := hpe_of_h6416 data
  have hpb := hpb_of_h6416 (k := k) (n := n)
  cases k with
  | exterior =>
    have hg1c : (n.secondNumerator = 0 ∧ n.finalSource = 0) ∨ (n.secondNumerator = 0 ∧ n.finalSource = 1) ∨
        (n.secondNumerator = H ∧ n.secondDenominator = 0 ∧ n.finalSource = 0) ∨
        (2 * H ≤ n.secondNumerator ∧ n.secondDenominator = 0 ∧ n.finalSource = 0) := by
      have h0 := data.second_numerator_nonneg; have hzz := data.second_source_simple; have hcop := data.coprime_second
      rcases hg1_0 with hle | hge
      · have hz : n.secondNumerator = 0 := by omega
        rcases hzz with hzz | hzz
        · exact Or.inl ⟨hz, hzz⟩
        · exact Or.inr (Or.inl ⟨hz, hzz⟩)
      · have hpos : 0 < n.secondNumerator := by omega
        have hzz0 : n.finalSource = 0 := data.exteriorY1 rfl hpos
        have hzd0 : n.secondDenominator = 0 := by rcases hcop with h | h <;> omega
        rcases hg1_2 with hle2 | hge2
        · exact Or.inr (Or.inr (Or.inl ⟨by omega, hzd0, hzz0⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨hge2, hzd0, hzz0⟩))
    exact lossEven6416_exterior_int n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
      n.firstDenominator n.secondDenominator n.crossOrder n.crossPolynomial n.effectivePole
      n.initialSource n.finalSource n.secondCoefficient n.wronskianOrder n.determinant
      n.determinantRoot n.shiftedLoss n.firstDirection n.firstCompanion n.terminalDenominator
      n.terminalVOrder n.resultantDirection n.halfPole (n.middlePayment 0)
      data.leading_nonneg data.middle_lower data.source_lower data.first_numerator_nonneg
      data.second_numerator_nonneg data.first_denominator_nonneg data.second_denominator_nonneg
      data.cross_nonneg data.cross_polynomial_nonneg data.effective_pole_nonneg data.effective_pole_cap
      data.first_source_simple data.first_factor data.second_factor data.wronskian hep
      (by have h := data.determinant_lower; dsimp [TerminalSiteKind.lowAllowance] at h; omega)
      (by simpa [TerminalSiteKind.lowAllowance] using hsc)
      (by simpa [TerminalSiteKind.lowAllowance] using hpe)
      (by simpa [TerminalSiteKind.lowAllowance] using data.middle_plane)
      (by simpa [TerminalSiteKind.lowAllowance] using hpb)
      data.cross_formula hcr data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
      chg H az hH hchg hchgLo hratio hg1c hrg
  | high =>
    have hg1c : (n.secondNumerator = 0 ∧ n.finalSource = 0) ∨
        (n.secondNumerator = H ∧ n.secondDenominator = 0 ∧ n.finalSource = 1) ∨
        (2 * H ≤ n.secondNumerator ∧ n.secondDenominator = 0 ∧ n.finalSource = 1) := by
      have h0 := data.second_numerator_nonneg; have hcop := data.coprime_second; have ho1 := data.originY1 rfl
      rcases hg1_0 with hle | hge
      · have hz : n.secondNumerator = 0 := by omega
        rw [hz] at ho1; exact Or.inl ⟨hz, by simpa using ho1⟩
      · have hpos : 0 < n.secondNumerator := by omega
        have hzz1 : n.finalSource = 1 := by rw [if_pos hpos] at ho1; exact ho1
        have hzd0 : n.secondDenominator = 0 := by rcases hcop with h | h <;> omega
        rcases hg1_2 with hle2 | hge2
        · exact Or.inr (Or.inl ⟨by omega, hzd0, hzz1⟩)
        · exact Or.inr (Or.inr ⟨hge2, hzd0, hzz1⟩)
    exact lossEven6416_high_int n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
      n.firstDenominator n.secondDenominator n.crossOrder n.crossPolynomial n.effectivePole
      n.initialSource n.finalSource n.secondCoefficient n.wronskianOrder n.determinant
      n.determinantRoot n.shiftedLoss n.firstDirection n.firstCompanion n.terminalDenominator
      n.terminalVOrder n.resultantDirection n.halfPole (n.middlePayment 0)
      (data.high_leading rfl) data.middle_lower data.source_lower data.first_numerator_nonneg
      data.second_numerator_nonneg data.first_denominator_nonneg data.second_denominator_nonneg
      data.cross_nonneg data.cross_polynomial_nonneg data.effective_pole_nonneg data.effective_pole_cap
      data.first_source_simple data.first_factor data.second_factor data.wronskian hep
      (by have h := data.determinant_lower; dsimp [TerminalSiteKind.lowAllowance] at h; omega)
      (by simpa [TerminalSiteKind.lowAllowance] using hsc)
      (by simpa [TerminalSiteKind.lowAllowance] using hpe)
      (by simpa [TerminalSiteKind.lowAllowance] using data.middle_plane)
      (by simpa [TerminalSiteKind.lowAllowance] using hpb)
      data.cross_formula hcr data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
      (by have h := data.high_resultant rfl (Or.inl rfl); omega) (horigY_of_h6416 data rfl)
      chg H az hH hchg hchgLo hratio hg1c hrg
  | exception =>
    have hg1c : (n.secondNumerator = 0 ∧ n.finalSource = 0) ∨
        (n.secondNumerator = H ∧ n.secondDenominator = 0 ∧ n.finalSource = 1) ∨
        (2 * H ≤ n.secondNumerator ∧ n.secondDenominator = 0 ∧ n.finalSource = 1) := by
      have h0 := data.second_numerator_nonneg; have hcop := data.coprime_second; have ho1 := data.originY1 rfl
      rcases hg1_0 with hle | hge
      · have hz : n.secondNumerator = 0 := by omega
        rw [hz] at ho1; exact Or.inl ⟨hz, by simpa using ho1⟩
      · have hpos : 0 < n.secondNumerator := by omega
        have hzz1 : n.finalSource = 1 := by rw [if_pos hpos] at ho1; exact ho1
        have hzd0 : n.secondDenominator = 0 := by rcases hcop with h | h <;> omega
        rcases hg1_2 with hle2 | hge2
        · exact Or.inr (Or.inl ⟨by omega, hzd0, hzz1⟩)
        · exact Or.inr (Or.inr ⟨hge2, hzd0, hzz1⟩)
    exact lossEven6416_exception_int n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
      n.firstDenominator n.secondDenominator n.crossOrder n.crossPolynomial n.effectivePole
      n.initialSource n.finalSource n.secondCoefficient n.wronskianOrder n.determinant
      n.determinantRoot n.shiftedLoss n.firstDirection n.firstCompanion n.terminalDenominator
      n.terminalVOrder n.resultantDirection n.halfPole (n.middlePayment 0)
      (data.exception_leading rfl) data.middle_lower data.source_lower data.first_numerator_nonneg
      data.second_numerator_nonneg data.first_denominator_nonneg data.second_denominator_nonneg
      data.cross_nonneg data.cross_polynomial_nonneg data.effective_pole_nonneg data.effective_pole_cap
      data.first_source_simple data.first_factor data.second_factor data.wronskian hep
      (by have h := data.determinant_lower; dsimp [TerminalSiteKind.lowAllowance] at h; omega)
      (by simpa [TerminalSiteKind.lowAllowance] using hsc)
      (by simpa [TerminalSiteKind.lowAllowance] using hpe)
      (by simpa [TerminalSiteKind.lowAllowance] using data.middle_plane)
      (by simpa [TerminalSiteKind.lowAllowance] using hpb)
      data.cross_formula hcr data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
      (by have h := data.high_resultant rfl (Or.inr (Or.inl rfl)); omega) (horigY_of_h6416 data rfl)
      chg H az hH hchg hchgLo hratio hg1c hrg
  | three =>
    have hg1c : (n.secondNumerator = 0 ∧ n.finalSource = 0) ∨
        (n.secondNumerator = H ∧ n.secondDenominator = 0 ∧ n.finalSource = 1) ∨
        (2 * H ≤ n.secondNumerator ∧ n.secondDenominator = 0 ∧ n.finalSource = 1) := by
      have h0 := data.second_numerator_nonneg; have hcop := data.coprime_second; have ho1 := data.originY1 rfl
      rcases hg1_0 with hle | hge
      · have hz : n.secondNumerator = 0 := by omega
        rw [hz] at ho1; exact Or.inl ⟨hz, by simpa using ho1⟩
      · have hpos : 0 < n.secondNumerator := by omega
        have hzz1 : n.finalSource = 1 := by rw [if_pos hpos] at ho1; exact ho1
        have hzd0 : n.secondDenominator = 0 := by rcases hcop with h | h <;> omega
        rcases hg1_2 with hle2 | hge2
        · exact Or.inr (Or.inl ⟨by omega, hzd0, hzz1⟩)
        · exact Or.inr (Or.inr ⟨hge2, hzd0, hzz1⟩)
    exact lossEven6416_three_int n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
      n.firstDenominator n.secondDenominator n.crossOrder n.crossPolynomial n.effectivePole
      n.initialSource n.finalSource n.secondCoefficient n.wronskianOrder n.determinant
      n.determinantRoot n.shiftedLoss n.firstDirection n.firstCompanion n.terminalDenominator
      n.terminalVOrder n.resultantDirection n.halfPole (n.middlePayment 0)
      (data.three_leading rfl) (data.three_middle rfl) data.source_lower data.first_numerator_nonneg
      data.second_numerator_nonneg data.first_denominator_nonneg data.second_denominator_nonneg
      data.cross_nonneg data.cross_polynomial_nonneg data.effective_pole_nonneg (data.three_effective_pole_cap rfl)
      data.first_source_simple data.first_factor data.second_factor data.wronskian hep
      (by have h := data.determinant_lower; dsimp [TerminalSiteKind.lowAllowance] at h; omega)
      (by simpa [TerminalSiteKind.lowAllowance] using hsc)
      (by simpa [TerminalSiteKind.lowAllowance] using hpe)
      (by simpa [TerminalSiteKind.lowAllowance] using data.middle_plane)
      (by simpa [TerminalSiteKind.lowAllowance] using hpb)
      data.cross_formula hcr data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
      (by have h := data.three_resultant rfl; omega) (horigY_of_h6416 data rfl)
      chg H az hH hchg hchgLo hratio hg1c hrg
  | one =>
    have hg1c : (n.secondNumerator = 0 ∧ n.finalSource = 0) ∨
        (n.secondNumerator = H ∧ n.secondDenominator = 0 ∧ n.finalSource = 1) ∨
        (2 * H ≤ n.secondNumerator ∧ n.secondDenominator = 0 ∧ n.finalSource = 1) := by
      have h0 := data.second_numerator_nonneg; have hcop := data.coprime_second; have ho1 := data.originY1 rfl
      rcases hg1_0 with hle | hge
      · have hz : n.secondNumerator = 0 := by omega
        rw [hz] at ho1; exact Or.inl ⟨hz, by simpa using ho1⟩
      · have hpos : 0 < n.secondNumerator := by omega
        have hzz1 : n.finalSource = 1 := by rw [if_pos hpos] at ho1; exact ho1
        have hzd0 : n.secondDenominator = 0 := by rcases hcop with h | h <;> omega
        rcases hg1_2 with hle2 | hge2
        · exact Or.inr (Or.inl ⟨by omega, hzd0, hzz1⟩)
        · exact Or.inr (Or.inr ⟨hge2, hzd0, hzz1⟩)
    exact lossEven6416_one_int n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
      n.firstDenominator n.secondDenominator n.crossOrder n.crossPolynomial n.effectivePole
      n.initialSource n.finalSource n.secondCoefficient n.wronskianOrder n.determinant
      n.determinantRoot n.shiftedLoss n.firstDirection n.firstCompanion n.terminalDenominator
      n.terminalVOrder n.resultantDirection n.halfPole (n.middlePayment 1)
      data.leading_nonneg data.middle_lower data.source_lower data.first_numerator_nonneg
      data.second_numerator_nonneg data.first_denominator_nonneg data.second_denominator_nonneg
      data.cross_nonneg data.cross_polynomial_nonneg data.effective_pole_nonneg data.effective_pole_cap
      data.first_source_simple data.first_factor data.second_factor data.wronskian hep
      (by have h := data.determinant_lower; dsimp [TerminalSiteKind.lowAllowance] at h; omega)
      (by simpa [TerminalSiteKind.lowAllowance] using hsc)
      (by simpa [TerminalSiteKind.lowAllowance] using hpe)
      (by simpa [TerminalSiteKind.lowAllowance] using data.middle_plane)
      (by simpa [TerminalSiteKind.lowAllowance] using hpb)
      data.cross_formula hcr data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
      (by have h := data.one_resultant rfl; omega) (horigY_of_h6416 data rfl)
      chg H az hH hchg hchgLo hratio hg1c hrg
  | zero =>
    have hg1c : (n.secondNumerator = 0 ∧ n.finalSource = 0) ∨
        (n.secondNumerator = H ∧ n.secondDenominator = 0 ∧ n.finalSource = 1) ∨
        (2 * H ≤ n.secondNumerator ∧ n.secondDenominator = 0 ∧ n.finalSource = 1) := by
      have h0 := data.second_numerator_nonneg; have hcop := data.coprime_second; have ho1 := data.originY1 rfl
      rcases hg1_0 with hle | hge
      · have hz : n.secondNumerator = 0 := by omega
        rw [hz] at ho1; exact Or.inl ⟨hz, by simpa using ho1⟩
      · have hpos : 0 < n.secondNumerator := by omega
        have hzz1 : n.finalSource = 1 := by rw [if_pos hpos] at ho1; exact ho1
        have hzd0 : n.secondDenominator = 0 := by rcases hcop with h | h <;> omega
        rcases hg1_2 with hle2 | hge2
        · exact Or.inr (Or.inl ⟨by omega, hzd0, hzz1⟩)
        · exact Or.inr (Or.inr ⟨hge2, hzd0, hzz1⟩)
    exact lossEven6416_zero_int n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
      n.firstDenominator n.secondDenominator n.crossOrder n.crossPolynomial n.effectivePole
      n.initialSource n.finalSource n.secondCoefficient n.wronskianOrder n.determinant
      n.determinantRoot n.shiftedLoss n.firstDirection n.firstCompanion n.terminalDenominator
      n.terminalVOrder n.resultantDirection n.halfPole (n.middlePayment 1)
      data.leading_nonneg data.middle_lower data.source_lower data.first_numerator_nonneg
      data.second_numerator_nonneg data.first_denominator_nonneg data.second_denominator_nonneg
      data.cross_nonneg data.cross_polynomial_nonneg data.effective_pole_nonneg data.effective_pole_cap
      data.first_source_simple data.first_factor data.second_factor data.wronskian hep
      (by have h := data.determinant_lower; dsimp [TerminalSiteKind.lowAllowance] at h; omega)
      (by simpa [TerminalSiteKind.lowAllowance] using hsc)
      (by simpa [TerminalSiteKind.lowAllowance] using hpe)
      (by simpa [TerminalSiteKind.lowAllowance] using data.middle_plane)
      (by simpa [TerminalSiteKind.lowAllowance] using hpb)
      data.cross_formula hcr data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
      (by have h := data.zero_resultant rfl; omega) (horigY_of_h6416 data rfl)
      chg H az hH hchg hchgLo hratio hg1c hrg

theorem TerminalPointRows.lossHasse6416 {k : TerminalSiteKind} {n : TerminalPointNumbers}
    (data : TerminalPointRows k n) (az H chg Hell : ℤ) (hH : 16 ≤ H)
    (hratio : 4 * az = n.secondDenominator + 4 * n.terminalDenominator + 3 * n.terminalVOrder -
      n.resultantDirection - n.finalSource)
    (hchg : 0 ≤ chg) (hchgLo : n.secondNumerator - H ≤ chg)
    (hg1_0 : n.secondNumerator ≤ 0 ∨ H ≤ n.secondNumerator)
    (hg1_2 : n.secondNumerator ≤ H ∨ 2 * H ≤ n.secondNumerator)
    (hhell :
      (az = 0 ∧ 0 ≤ Hell ∧ n.logFirst ≤ n.logSecond ∧ 4 * n.logFirst - H ≤ Hell) ∨
      (az = 0 ∧ 0 ≤ Hell ∧ n.logSecond ≤ n.logFirst ∧ 4 * n.logSecond - H ≤ Hell) ∨
      (16 * az ≤ -2 * H ∧ 0 ≤ Hell) ∨
      (2 * H ≤ 16 * az ∧ 16 * az ≤ 4 * H ∧ 0 ≤ Hell) ∨
      (6 * H ≤ 16 * az ∧ 0 ≤ Hell) ∨
      (16 * az ≤ 5 * H ∧ -H ≤ Hell ∧ H ≤ 16 * az - 4 * n.secondDenominator) ∨
      (16 * az ≤ 5 * H ∧ -H ≤ Hell ∧ H ≤ 4 * n.secondDenominator - 16 * az) ∨
      (7 * H ≤ 16 * az ∧ -H ≤ Hell ∧ H ≤ 16 * az - 4 * n.secondDenominator) ∨
      (7 * H ≤ 16 * az ∧ -H ≤ Hell ∧ H ≤ 4 * n.secondDenominator - 16 * az)) :
    95 * n.secondNumerator - 89 * n.firstDirection ≤
      16 * n.determinant + 294 * n.terminalDenominator + 88 * n.finalSource +
      13 * chg + 2 * Hell + k.lossHasseBonus6416 := by
  have hep := hep_of_h6416 n
  have hcr := hcr_of_h6416 data
  have hsc := hsc_of_h6416 data
  have hpe := hpe_of_h6416 data
  have hpb := hpb_of_h6416 (k := k) (n := n)
  have hhell' :
      (az = 0 ∧ 0 ≤ Hell ∧
        (n.secondDenominator + n.leading + n.resultantDirection + 2 * (n.secondNumerator - 3 * n.terminalDenominator) - 2 * n.terminalVOrder - n.finalSource) ≤
          (n.secondNumerator + n.firstDenominator - n.crossPolynomial) ∧
        4 * (n.secondDenominator + n.leading + n.resultantDirection + 2 * (n.secondNumerator - 3 * n.terminalDenominator) - 2 * n.terminalVOrder - n.finalSource) - H ≤ Hell) ∨
      (az = 0 ∧ 0 ≤ Hell ∧
        (n.secondNumerator + n.firstDenominator - n.crossPolynomial) ≤
          (n.secondDenominator + n.leading + n.resultantDirection + 2 * (n.secondNumerator - 3 * n.terminalDenominator) - 2 * n.terminalVOrder - n.finalSource) ∧
        4 * (n.secondNumerator + n.firstDenominator - n.crossPolynomial) - H ≤ Hell) ∨
      (16 * az ≤ -2 * H ∧ 0 ≤ Hell) ∨
      (2 * H ≤ 16 * az ∧ 16 * az ≤ 4 * H ∧ 0 ≤ Hell) ∨
      (6 * H ≤ 16 * az ∧ 0 ≤ Hell) ∨
      (16 * az ≤ 5 * H ∧ -H ≤ Hell ∧ H ≤ 16 * az - 4 * n.secondDenominator) ∨
      (16 * az ≤ 5 * H ∧ -H ≤ Hell ∧ H ≤ 4 * n.secondDenominator - 16 * az) ∨
      (7 * H ≤ 16 * az ∧ -H ≤ Hell ∧ H ≤ 16 * az - 4 * n.secondDenominator) ∨
      (7 * H ≤ 16 * az ∧ -H ≤ Hell ∧ H ≤ 4 * n.secondDenominator - 16 * az) := by
    simpa only [TerminalPointNumbers.logFirst, TerminalPointNumbers.logSecond] using hhell
  cases k with
  | exterior =>
    have hg1c : (n.secondNumerator = 0 ∧ n.finalSource = 0) ∨ (n.secondNumerator = 0 ∧ n.finalSource = 1) ∨
        (n.secondNumerator = H ∧ n.secondDenominator = 0 ∧ n.finalSource = 0) ∨
        (2 * H ≤ n.secondNumerator ∧ n.secondDenominator = 0 ∧ n.finalSource = 0) := by
      have h0 := data.second_numerator_nonneg; have hzz := data.second_source_simple; have hcop := data.coprime_second
      rcases hg1_0 with hle | hge
      · have hz : n.secondNumerator = 0 := by omega
        rcases hzz with hzz | hzz
        · exact Or.inl ⟨hz, hzz⟩
        · exact Or.inr (Or.inl ⟨hz, hzz⟩)
      · have hpos : 0 < n.secondNumerator := by omega
        have hzz0 : n.finalSource = 0 := data.exteriorY1 rfl hpos
        have hzd0 : n.secondDenominator = 0 := by rcases hcop with h | h <;> omega
        rcases hg1_2 with hle2 | hge2
        · exact Or.inr (Or.inr (Or.inl ⟨by omega, hzd0, hzz0⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨hge2, hzd0, hzz0⟩))
    exact lossHasse6416_exterior_int n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
      n.firstDenominator n.secondDenominator n.crossOrder n.crossPolynomial n.effectivePole
      n.initialSource n.finalSource n.secondCoefficient n.wronskianOrder n.determinant
      n.determinantRoot n.shiftedLoss n.firstDirection n.firstCompanion n.terminalDenominator
      n.terminalVOrder n.resultantDirection n.halfPole (n.middlePayment 0)
      data.leading_nonneg data.middle_lower data.source_lower data.first_numerator_nonneg
      data.second_numerator_nonneg data.first_denominator_nonneg data.second_denominator_nonneg
      data.cross_nonneg data.cross_polynomial_nonneg data.effective_pole_nonneg data.effective_pole_cap
      data.first_source_simple data.first_factor data.second_factor data.wronskian hep
      (by have h := data.determinant_lower; dsimp [TerminalSiteKind.lowAllowance] at h; omega)
      (by simpa [TerminalSiteKind.lowAllowance] using hsc)
      (by simpa [TerminalSiteKind.lowAllowance] using hpe)
      (by simpa [TerminalSiteKind.lowAllowance] using data.middle_plane)
      (by simpa [TerminalSiteKind.lowAllowance] using hpb)
      data.cross_formula hcr data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
      chg H az Hell hH hchg hchgLo hratio hg1c hhell'
  | high =>
    have hg1c : (n.secondNumerator = 0 ∧ n.finalSource = 0) ∨
        (n.secondNumerator = H ∧ n.secondDenominator = 0 ∧ n.finalSource = 1) ∨
        (2 * H ≤ n.secondNumerator ∧ n.secondDenominator = 0 ∧ n.finalSource = 1) := by
      have h0 := data.second_numerator_nonneg; have hcop := data.coprime_second; have ho1 := data.originY1 rfl
      rcases hg1_0 with hle | hge
      · have hz : n.secondNumerator = 0 := by omega
        rw [hz] at ho1; exact Or.inl ⟨hz, by simpa using ho1⟩
      · have hpos : 0 < n.secondNumerator := by omega
        have hzz1 : n.finalSource = 1 := by rw [if_pos hpos] at ho1; exact ho1
        have hzd0 : n.secondDenominator = 0 := by rcases hcop with h | h <;> omega
        rcases hg1_2 with hle2 | hge2
        · exact Or.inr (Or.inl ⟨by omega, hzd0, hzz1⟩)
        · exact Or.inr (Or.inr ⟨hge2, hzd0, hzz1⟩)
    exact lossHasse6416_high_int n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
      n.firstDenominator n.secondDenominator n.crossOrder n.crossPolynomial n.effectivePole
      n.initialSource n.finalSource n.secondCoefficient n.wronskianOrder n.determinant
      n.determinantRoot n.shiftedLoss n.firstDirection n.firstCompanion n.terminalDenominator
      n.terminalVOrder n.resultantDirection n.halfPole (n.middlePayment 0)
      (data.high_leading rfl) data.middle_lower data.source_lower data.first_numerator_nonneg
      data.second_numerator_nonneg data.first_denominator_nonneg data.second_denominator_nonneg
      data.cross_nonneg data.cross_polynomial_nonneg data.effective_pole_nonneg data.effective_pole_cap
      data.first_source_simple data.first_factor data.second_factor data.wronskian hep
      (by have h := data.determinant_lower; dsimp [TerminalSiteKind.lowAllowance] at h; omega)
      (by simpa [TerminalSiteKind.lowAllowance] using hsc)
      (by simpa [TerminalSiteKind.lowAllowance] using hpe)
      (by simpa [TerminalSiteKind.lowAllowance] using data.middle_plane)
      (by simpa [TerminalSiteKind.lowAllowance] using hpb)
      data.cross_formula hcr data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
      (by have h := data.high_resultant rfl (Or.inl rfl); omega) (horigY_of_h6416 data rfl)
      chg H az Hell hH hchg hchgLo hratio hg1c hhell'
  | exception =>
    have hg1c : (n.secondNumerator = 0 ∧ n.finalSource = 0) ∨
        (n.secondNumerator = H ∧ n.secondDenominator = 0 ∧ n.finalSource = 1) ∨
        (2 * H ≤ n.secondNumerator ∧ n.secondDenominator = 0 ∧ n.finalSource = 1) := by
      have h0 := data.second_numerator_nonneg; have hcop := data.coprime_second; have ho1 := data.originY1 rfl
      rcases hg1_0 with hle | hge
      · have hz : n.secondNumerator = 0 := by omega
        rw [hz] at ho1; exact Or.inl ⟨hz, by simpa using ho1⟩
      · have hpos : 0 < n.secondNumerator := by omega
        have hzz1 : n.finalSource = 1 := by rw [if_pos hpos] at ho1; exact ho1
        have hzd0 : n.secondDenominator = 0 := by rcases hcop with h | h <;> omega
        rcases hg1_2 with hle2 | hge2
        · exact Or.inr (Or.inl ⟨by omega, hzd0, hzz1⟩)
        · exact Or.inr (Or.inr ⟨hge2, hzd0, hzz1⟩)
    exact lossHasse6416_exception_int n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
      n.firstDenominator n.secondDenominator n.crossOrder n.crossPolynomial n.effectivePole
      n.initialSource n.finalSource n.secondCoefficient n.wronskianOrder n.determinant
      n.determinantRoot n.shiftedLoss n.firstDirection n.firstCompanion n.terminalDenominator
      n.terminalVOrder n.resultantDirection n.halfPole (n.middlePayment 0)
      (data.exception_leading rfl) data.middle_lower data.source_lower data.first_numerator_nonneg
      data.second_numerator_nonneg data.first_denominator_nonneg data.second_denominator_nonneg
      data.cross_nonneg data.cross_polynomial_nonneg data.effective_pole_nonneg data.effective_pole_cap
      data.first_source_simple data.first_factor data.second_factor data.wronskian hep
      (by have h := data.determinant_lower; dsimp [TerminalSiteKind.lowAllowance] at h; omega)
      (by simpa [TerminalSiteKind.lowAllowance] using hsc)
      (by simpa [TerminalSiteKind.lowAllowance] using hpe)
      (by simpa [TerminalSiteKind.lowAllowance] using data.middle_plane)
      (by simpa [TerminalSiteKind.lowAllowance] using hpb)
      data.cross_formula hcr data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
      (by have h := data.high_resultant rfl (Or.inr (Or.inl rfl)); omega) (horigY_of_h6416 data rfl)
      chg H az Hell hH hchg hchgLo hratio hg1c hhell'
  | three =>
    have hg1c : (n.secondNumerator = 0 ∧ n.finalSource = 0) ∨
        (n.secondNumerator = H ∧ n.secondDenominator = 0 ∧ n.finalSource = 1) ∨
        (2 * H ≤ n.secondNumerator ∧ n.secondDenominator = 0 ∧ n.finalSource = 1) := by
      have h0 := data.second_numerator_nonneg; have hcop := data.coprime_second; have ho1 := data.originY1 rfl
      rcases hg1_0 with hle | hge
      · have hz : n.secondNumerator = 0 := by omega
        rw [hz] at ho1; exact Or.inl ⟨hz, by simpa using ho1⟩
      · have hpos : 0 < n.secondNumerator := by omega
        have hzz1 : n.finalSource = 1 := by rw [if_pos hpos] at ho1; exact ho1
        have hzd0 : n.secondDenominator = 0 := by rcases hcop with h | h <;> omega
        rcases hg1_2 with hle2 | hge2
        · exact Or.inr (Or.inl ⟨by omega, hzd0, hzz1⟩)
        · exact Or.inr (Or.inr ⟨hge2, hzd0, hzz1⟩)
    exact lossHasse6416_three_int n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
      n.firstDenominator n.secondDenominator n.crossOrder n.crossPolynomial n.effectivePole
      n.initialSource n.finalSource n.secondCoefficient n.wronskianOrder n.determinant
      n.determinantRoot n.shiftedLoss n.firstDirection n.firstCompanion n.terminalDenominator
      n.terminalVOrder n.resultantDirection n.halfPole (n.middlePayment 0)
      (data.three_leading rfl) (data.three_middle rfl) data.source_lower data.first_numerator_nonneg
      data.second_numerator_nonneg data.first_denominator_nonneg data.second_denominator_nonneg
      data.cross_nonneg data.cross_polynomial_nonneg data.effective_pole_nonneg (data.three_effective_pole_cap rfl)
      data.first_source_simple data.first_factor data.second_factor data.wronskian hep
      (by have h := data.determinant_lower; dsimp [TerminalSiteKind.lowAllowance] at h; omega)
      (by simpa [TerminalSiteKind.lowAllowance] using hsc)
      (by simpa [TerminalSiteKind.lowAllowance] using hpe)
      (by simpa [TerminalSiteKind.lowAllowance] using data.middle_plane)
      (by simpa [TerminalSiteKind.lowAllowance] using hpb)
      data.cross_formula hcr data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
      (by have h := data.three_resultant rfl; omega) (horigY_of_h6416 data rfl)
      chg H az Hell hH hchg hchgLo hratio hg1c hhell'
  | one =>
    have hg1c : (n.secondNumerator = 0 ∧ n.finalSource = 0) ∨
        (n.secondNumerator = H ∧ n.secondDenominator = 0 ∧ n.finalSource = 1) ∨
        (2 * H ≤ n.secondNumerator ∧ n.secondDenominator = 0 ∧ n.finalSource = 1) := by
      have h0 := data.second_numerator_nonneg; have hcop := data.coprime_second; have ho1 := data.originY1 rfl
      rcases hg1_0 with hle | hge
      · have hz : n.secondNumerator = 0 := by omega
        rw [hz] at ho1; exact Or.inl ⟨hz, by simpa using ho1⟩
      · have hpos : 0 < n.secondNumerator := by omega
        have hzz1 : n.finalSource = 1 := by rw [if_pos hpos] at ho1; exact ho1
        have hzd0 : n.secondDenominator = 0 := by rcases hcop with h | h <;> omega
        rcases hg1_2 with hle2 | hge2
        · exact Or.inr (Or.inl ⟨by omega, hzd0, hzz1⟩)
        · exact Or.inr (Or.inr ⟨hge2, hzd0, hzz1⟩)
    exact lossHasse6416_one_int n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
      n.firstDenominator n.secondDenominator n.crossOrder n.crossPolynomial n.effectivePole
      n.initialSource n.finalSource n.secondCoefficient n.wronskianOrder n.determinant
      n.determinantRoot n.shiftedLoss n.firstDirection n.firstCompanion n.terminalDenominator
      n.terminalVOrder n.resultantDirection n.halfPole (n.middlePayment 1)
      data.leading_nonneg data.middle_lower data.source_lower data.first_numerator_nonneg
      data.second_numerator_nonneg data.first_denominator_nonneg data.second_denominator_nonneg
      data.cross_nonneg data.cross_polynomial_nonneg data.effective_pole_nonneg data.effective_pole_cap
      data.first_source_simple data.first_factor data.second_factor data.wronskian hep
      (by have h := data.determinant_lower; dsimp [TerminalSiteKind.lowAllowance] at h; omega)
      (by simpa [TerminalSiteKind.lowAllowance] using hsc)
      (by simpa [TerminalSiteKind.lowAllowance] using hpe)
      (by simpa [TerminalSiteKind.lowAllowance] using data.middle_plane)
      (by simpa [TerminalSiteKind.lowAllowance] using hpb)
      data.cross_formula hcr data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
      (by have h := data.one_resultant rfl; omega) (horigY_of_h6416 data rfl)
      chg H az Hell hH hchg hchgLo hratio hg1c hhell'
  | zero =>
    have hg1c : (n.secondNumerator = 0 ∧ n.finalSource = 0) ∨
        (n.secondNumerator = H ∧ n.secondDenominator = 0 ∧ n.finalSource = 1) ∨
        (2 * H ≤ n.secondNumerator ∧ n.secondDenominator = 0 ∧ n.finalSource = 1) := by
      have h0 := data.second_numerator_nonneg; have hcop := data.coprime_second; have ho1 := data.originY1 rfl
      rcases hg1_0 with hle | hge
      · have hz : n.secondNumerator = 0 := by omega
        rw [hz] at ho1; exact Or.inl ⟨hz, by simpa using ho1⟩
      · have hpos : 0 < n.secondNumerator := by omega
        have hzz1 : n.finalSource = 1 := by rw [if_pos hpos] at ho1; exact ho1
        have hzd0 : n.secondDenominator = 0 := by rcases hcop with h | h <;> omega
        rcases hg1_2 with hle2 | hge2
        · exact Or.inr (Or.inl ⟨by omega, hzd0, hzz1⟩)
        · exact Or.inr (Or.inr ⟨hge2, hzd0, hzz1⟩)
    exact lossHasse6416_zero_int n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
      n.firstDenominator n.secondDenominator n.crossOrder n.crossPolynomial n.effectivePole
      n.initialSource n.finalSource n.secondCoefficient n.wronskianOrder n.determinant
      n.determinantRoot n.shiftedLoss n.firstDirection n.firstCompanion n.terminalDenominator
      n.terminalVOrder n.resultantDirection n.halfPole (n.middlePayment 1)
      data.leading_nonneg data.middle_lower data.source_lower data.first_numerator_nonneg
      data.second_numerator_nonneg data.first_denominator_nonneg data.second_denominator_nonneg
      data.cross_nonneg data.cross_polynomial_nonneg data.effective_pole_nonneg data.effective_pole_cap
      data.first_source_simple data.first_factor data.second_factor data.wronskian hep
      (by have h := data.determinant_lower; dsimp [TerminalSiteKind.lowAllowance] at h; omega)
      (by simpa [TerminalSiteKind.lowAllowance] using hsc)
      (by simpa [TerminalSiteKind.lowAllowance] using hpe)
      (by simpa [TerminalSiteKind.lowAllowance] using data.middle_plane)
      (by simpa [TerminalSiteKind.lowAllowance] using hpb)
      data.cross_formula hcr data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
      (by have h := data.zero_resultant rfl; omega) (horigY_of_h6416 data rfl)
      chg H az Hell hH hchg hchgLo hratio hg1c hhell'

/-! ### Site Bonuses & Algebraic Ratio / Log-Derivative Case Splits -/

noncomputable def terminalLossEvenBonus6416 (D : KerD45Data) (x : L) : ℤ :=
  -21 * alphaThreeCredit D x + 16 * terminalSiteCredit (fun i => D.k i = 1) x +
    16 * terminalSiteCredit (fun i => D.k i = 0) x

noncomputable def terminalLossHasseBonus6416 (D : KerD45Data) (x : L) : ℤ :=
  -178 * alphaThreeCredit D x + 224 * terminalSiteCredit (fun i => D.k i = 1) x +
    239 * terminalSiteCredit (fun i => D.k i = 0) x

private theorem one_card_h6416 (D : KerD45Data) :
    (@Finset.filter I (fun i : I => D.k i = 1) (fun _ => Classical.propDecidable _) Finset.univ).card = D.n1 := by
  unfold KerD45Data.n1; apply congrArg Finset.card; ext i; simp only [Finset.mem_filter]

private theorem zero_card_h6416 (D : KerD45Data) :
    (@Finset.filter I (fun i : I => D.k i = 0) (fun _ => Classical.propDecidable _) Finset.univ).card = D.n0 := by
  unfold KerD45Data.n0; apply congrArg Finset.card; ext i; simp only [Finset.mem_filter]

theorem terminalLossEvenBonus6416_sum (D : KerD45Data) (cap : ∀ i, D.k i ≤ 3) (s : Finset L)
    (ht : alphaThreeSites D ⊆ s)
    (ho : terminalMarkedSites (fun i => D.k i = 1) ⊆ s)
    (hz : terminalMarkedSites (fun i => D.k i = 0) ⊆ s) :
    (∑ x ∈ s, terminalLossEvenBonus6416 D x) = -21 * (D.n3 : ℤ) + 16 * (D.n1 : ℤ) + 16 * (D.n0 : ℤ) := by
  unfold terminalLossEvenBonus6416
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [sum_three_credit D cap s ht, sum_terminalSiteCredit _ s ho, sum_terminalSiteCredit _ s hz,
    one_card_h6416 D, zero_card_h6416 D]

theorem terminalLossHasseBonus6416_sum (D : KerD45Data) (cap : ∀ i, D.k i ≤ 3) (s : Finset L)
    (ht : alphaThreeSites D ⊆ s)
    (ho : terminalMarkedSites (fun i => D.k i = 1) ⊆ s)
    (hz : terminalMarkedSites (fun i => D.k i = 0) ⊆ s) :
    (∑ x ∈ s, terminalLossHasseBonus6416 D x) = -178 * (D.n3 : ℤ) + 224 * (D.n1 : ℤ) + 239 * (D.n0 : ℤ) := by
  unfold terminalLossHasseBonus6416
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [sum_three_credit D cap s ht, sum_terminalSiteCredit _ s ho, sum_terminalSiteCredit _ s hz,
    one_card_h6416 D, zero_card_h6416 D]

theorem site_lossEvenBonus6416 {D : KerD45Data} {z : L} {k : TerminalSiteKind}
    (atSite : TerminalSiteAt D z k) : k.lossEvenBonus6416 = terminalLossEvenBonus6416 D z := by
  have t := atSite.site_values.2.2
  unfold terminalLossEvenBonus6416; rw [t]
  cases atSite with
  | exterior n => simp only [terminalSiteCredit_exterior _ _ n]; decide
  | high j jj eq _ => simp only [terminalSiteCredit_at _ _ _ jj, eq, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ite_false]; decide
  | exception j jj ex => simp only [terminalSiteCredit_at _ _ _ jj, ex.1, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ite_false]; decide
  | three j jj eq => simp only [terminalSiteCredit_at _ _ _ jj, eq, show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide, ite_false]; decide
  | one j jj eq => simp only [terminalSiteCredit_at _ _ _ jj, eq, show (1 : ℕ) ≠ 0 by decide, ite_true, ite_false]; decide
  | zero j jj eq => simp only [terminalSiteCredit_at _ _ _ jj, eq, show (0 : ℕ) ≠ 1 by decide, ite_true, ite_false]; decide

theorem site_lossHasseBonus6416 {D : KerD45Data} {z : L} {k : TerminalSiteKind}
    (atSite : TerminalSiteAt D z k) : k.lossHasseBonus6416 = terminalLossHasseBonus6416 D z := by
  have t := atSite.site_values.2.2
  unfold terminalLossHasseBonus6416; rw [t]
  cases atSite with
  | exterior n => simp only [terminalSiteCredit_exterior _ _ n]; decide
  | high j jj eq _ => simp only [terminalSiteCredit_at _ _ _ jj, eq, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ite_false]; decide
  | exception j jj ex => simp only [terminalSiteCredit_at _ _ _ jj, ex.1, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ite_false]; decide
  | three j jj eq => simp only [terminalSiteCredit_at _ _ _ jj, eq, show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide, ite_false]; decide
  | one j jj eq => simp only [terminalSiteCredit_at _ _ _ jj, eq, show (1 : ℕ) ≠ 0 by decide, ite_true, ite_false]; decide
  | zero j jj eq => simp only [terminalSiteCredit_at _ _ _ jj, eq, show (0 : ℕ) ≠ 1 by decide, ite_true, ite_false]; decide

theorem terminal_power_ratio_gap_even (j : ℕ) (level : 4 ≤ j) (az z : ℤ)
    (p : az = ((2 ^ (j - 3) : ℕ) : ℤ) * z) :
    8 * az ≤ 2 * ((2 ^ j : ℕ) : ℤ) ∨ 3 * ((2 ^ j : ℕ) : ℤ) ≤ 8 * az := by
  have e : (2 : ℕ) ^ j = 8 * 2 ^ (j - 3) := by
    rw [← show (2 : ℕ) ^ 3 = 8 by decide, ← pow_add, Nat.add_sub_of_le (by omega)]
  have w : ((2 ^ j : ℕ) : ℤ) = 8 * ((2 ^ (j - 3) : ℕ) : ℤ) := by exact_mod_cast e
  have pos : 0 ≤ 8 * ((2 ^ (j - 3) : ℕ) : ℤ) := by positivity
  by_cases h : z ≤ 2
  · left; rw [p, w]; nlinarith only [h, pos]
  · right; rw [p, w]; nlinarith only [h, pos]

theorem terminal_root_log_cases {F : Type*} [Field F] [CharP F 2] [PerfectRing F 2]
    (x : F) (j : ℕ) (level : 4 ≤ j) (u root errA errB : FractionRing F[X])
    (rn : root ≠ 0) (dr : rationalDerivative root ≠ 0)
    (uPow : u = root ^ (2 ^ (j - 4)))
    (id : (u + 1) ^ 4 = errA + errB) (an : errA ≠ 0) (bn : errB ≠ 0)
    (zd : ℤ) (zdDiv : ((2 ^ j : ℕ) : ℤ) ∣ zd) :
    let H : ℤ := ((2 ^ j : ℕ) : ℤ)
    let az := ord x u
    let Hell := H * ord x (rationalDerivative root / root)
    let LF := ord x errA
    let LS := ord x errB
    (az = 0 ∧ 0 ≤ Hell ∧ LF ≤ LS ∧ 4 * LF - H ≤ Hell) ∨
    (az = 0 ∧ 0 ≤ Hell ∧ LS ≤ LF ∧ 4 * LS - H ≤ Hell) ∨
    (16 * az ≤ -2 * H ∧ 0 ≤ Hell) ∨
    (2 * H ≤ 16 * az ∧ 16 * az ≤ 4 * H ∧ 0 ≤ Hell) ∨
    (6 * H ≤ 16 * az ∧ 0 ≤ Hell) ∨
    (16 * az ≤ 5 * H ∧ -H ≤ Hell ∧ H ≤ 16 * az - 4 * zd) ∨
    (16 * az ≤ 5 * H ∧ -H ≤ Hell ∧ H ≤ 4 * zd - 16 * az) ∨
    (7 * H ≤ 16 * az ∧ -H ≤ Hell ∧ H ≤ 16 * az - 4 * zd) ∨
    (7 * H ≤ 16 * az ∧ -H ≤ Hell ∧ H ≤ 4 * zd - 16 * az) := by
  dsimp only
  set H : ℤ := ((2 ^ j : ℕ) : ℤ)
  set Ival : ℤ := ((2 ^ (j - 4) : ℕ) : ℤ)
  set r : ℤ := ord x root
  set az : ℤ := ord x u
  set ell : ℤ := ord x (rationalDerivative root / root)
  set Hell : ℤ := H * ell
  set LF : ℤ := ord x errA
  set LS : ℤ := ord x errB
  have hH_pos : 0 < H := by unfold H; positivity
  have hI_pos : 0 < Ival := by unfold Ival; positivity
  have hHI : H = 16 * Ival := by
    have e : (2 : ℕ) ^ j = 16 * 2 ^ (j - 4) := by
      rw [← show (2 : ℕ) ^ 4 = 16 by decide, ← pow_add, Nat.add_sub_of_le level]
    unfold H Ival
    exact_mod_cast e
  have haz : az = Ival * r := by
    change ord x u = Ival * ord x root
    rw [uPow, ord_pow x rn]
  have haz16 : 16 * az = H * r := by rw [haz, hHI]; ring
  have hlow : -(r % 2) ≤ ell := terminal_log_lower x rn dr
  rcases Int.emod_two_eq_zero_or_one r with hev | hodd
  · have hell0 : 0 ≤ ell := by omega
    have hHell0 : 0 ≤ Hell := mul_nonneg hH_pos.le hell0
    by_cases hr0 : r = 0
    · have haz0 : az = 0 := by rw [haz, hr0, mul_zero]
      have hmin : 4 * min LF LS - H ≤ Hell := by
        by_cases hpos : 0 < min LF LS
        · have r1n : root + 1 ≠ 0 := by
            intro z
            apply dr
            have t := (eq_neg_of_add_eq_zero_left z).trans (CharTwo.neg_eq _)
            rw [t, ← map_one (algebraMap F[X] (FractionRing F[X])), rationalDerivative_algebraMap,
              derivative_one, map_zero]
          have u1eq : u + 1 = (root + 1) ^ (2 ^ (j - 4)) := by
            rw [uPow, add_pow_char_pow _ _ 2 (j - 4), one_pow]
          have u1n : u + 1 ≠ 0 := by rw [u1eq]; exact pow_ne_zero _ r1n
          have sum_ne : errA + errB ≠ 0 := by rw [← id]; exact pow_ne_zero 4 u1n
          have htri := min_le_ord_add x an bn sum_ne
          rw [← id, ord_pow x u1n, u1eq, ord_pow x r1n] at htri
          change min LF LS ≤ 4 * (Ival * ord x (root + 1)) at htri
          have h4m : 4 * min LF LS ≤ H * ord x (root + 1) := by rw [hHI]; linarith only [htri]
          have hord_pos : 0 < ord x (root + 1) := by nlinarith only [hpos, h4m, hH_pos]
          have hnear := terminal_log_near x rn dr r1n hord_pos
          have hmul := mul_le_mul_of_nonneg_left hnear hH_pos.le
          change H * (ord x (root + 1) - 1) ≤ Hell at hmul
          linarith only [h4m, hmul]
        · linarith only [hpos, hH_pos, hHell0]
      rcases le_total LF LS with hle | hle
      · rw [min_eq_left hle] at hmin
        exact Or.inl ⟨haz0, hHell0, hle, hmin⟩
      · rw [min_eq_right hle] at hmin
        exact Or.inr (Or.inl ⟨haz0, hHell0, hle, hmin⟩)
    · have hcases : r ≤ -2 ∨ (2 ≤ r ∧ r ≤ 4) ∨ 6 ≤ r := by omega
      rcases hcases with hneg | ⟨h2, h4⟩ | h6
      · exact Or.inr (Or.inr (Or.inl ⟨by rw [haz16]; nlinarith only [hneg, hH_pos], hHell0⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [haz16]; nlinarith only [h2, hH_pos],
          by rw [haz16]; nlinarith only [h4, hH_pos], hHell0⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [haz16]; nlinarith only [h6, hH_pos], hHell0⟩))))
  · have hell1 : -1 ≤ ell := by omega
    have hHell1 : -H ≤ Hell := by
      have hm := mul_le_mul_of_nonneg_left hell1 hH_pos.le
      change H * (-1) ≤ Hell at hm; linarith only [hm]
    obtain ⟨me, hzd⟩ := zdDiv
    have hdiff : 16 * az - 4 * zd = H * (r - 4 * me) := by rw [haz16, hzd]; ring
    have hsign : 1 ≤ r - 4 * me ∨ r - 4 * me ≤ -1 := by omega
    have hsig : H ≤ 16 * az - 4 * zd ∨ H ≤ 4 * zd - 16 * az := by
      rcases hsign with hp | hn
      · left; rw [hdiff]; nlinarith only [hp, hH_pos]
      · right; nlinarith only [hdiff, hn, hH_pos]
    have hle5_ge7 : r ≤ 5 ∨ 7 ≤ r := by omega
    rcases hle5_ge7 with h5 | h7
    · have ha5 : 16 * az ≤ 5 * H := by rw [haz16]; nlinarith only [h5, hH_pos]
      rcases hsig with hs | hs
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ha5, hHell1, hs⟩)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ha5, hHell1, hs⟩))))))
    · have ha7 : 7 * H ≤ 16 * az := by rw [haz16]; nlinarith only [h7, hH_pos]
      rcases hsig with hs | hs
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ha7, hHell1, hs⟩)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨ha7, hHell1, hs⟩)))))))

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 6000

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)

private theorem nz_h (u : K[X]) (h : u ≠ 0) : planeMap u ≠ 0 :=
  (_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr h

variable {D : KerD45Data} {s : KerD45Syzygy D} {p q r : K[X]} {R T : E}
variable {A : NativeAlphaData s p q R T}
variable {B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}

private theorem line100_mass_eq_h (A : NativeAlphaData s p q R T)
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
  have dn := nz_h _ B.den_ne
  rw [spatialDegree_mul B.next_ne (pow_ne_zero _ dn), spatialDegree_pow dn, spatialDegree_algebraMap] at eq
  have eqQ : (terminalCoordinates A B r 18 : ℚ) = terminalCoordinates A B r 19 + 2 * (B.den.natDegree : ℚ) := by
    change (spatialDegree (rationalOdd A.layer.next) : ℚ) = (spatialDegree B.next : ℚ) + 2 * (B.den.natDegree : ℚ)
    exact_mod_cast eq
  change (spatialDegree (A.terminalY B) : ℚ) =
    terminalCoordinates A B r 15 - 2 * terminalCoordinates A B r 19 at YD
  linarith only [YD, eqQ]

private theorem rootMass_tight_of_h (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (j : ℕ) (J e : K[X]) (Jn : J ≠ 0) (en : e ≠ 0) (df : (J * e).derivative ≠ 0)
    (gPow : A.secondG B = J ^ (2 ^ j)) (dPow : B.den = e ^ (2 ^ j)) (places : Finset L) :
    4 * (∑ x ∈ places, terminalDerivativeCharge j J x) ≤
      4 * (B.den.natDegree : ℤ) + spatialDegree (A.terminalY B) := by
  have yn : spatialDegree (A.terminalY B) = (alphaY (C A.eta) B.num B.den).natDegree :=
    spatialDegree_algebraMap _
  have charge := A.second_ratio_even_root_cap_tight B j J e Jn en df gPow dPow places
  rw [yn]; unfold terminalDerivativeCharge; rw [← Finset.mul_sum, ← mul_assoc]; exact charge

/-! ### Global Bridges (`Even` Case 1 & `Hasse` Case 2) for ALL `j ≥ 4` -/

theorem native_terminal_loss_even_global_6416
    (data : A.TerminalData B r) (p0 : s.P0 ≠ 0) (bn : D.gj 1 ≠ 0) (qn : q ≠ 0)
    (p2 : p ^ 2 = (D.gj 2 * D.gj 0).derivative)
    (q2 : q ^ 2 = (D.gj 2 * D.gj 1).derivative) (r2 : r ^ 2 = (D.gj 1 * D.gj 0).derivative)
    (Tn : T ≠ 0) (norm : (D.f1.map planeMap).eval (planeValue s) / planeMap (D.gj 2) =
      (planeMap Ndom) ^ 3 * R ^ 4 + (planeMap Ndom) ^ 4 * T ^ 4)
    (width : D.W_F + 1 - 5 * wY + 2 * (D.n0 + D.n1) < 433774)
    (cap : ∀ i, D.k i ≤ 3)
    (primitive : ∀ i, D.f0.map (evalRingHom (BinaryIRSProfile.domain i)) ≠ 0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i)) ≠ 0)
    (j : ℕ) (level : 4 ≤ j) (J e : K[X]) (Jn : J ≠ 0) (en : e ≠ 0) (df : (J * e).derivative ≠ 0)
    (gPow : A.secondG B = J ^ (2 ^ j)) (dPow : B.den = e ^ (2 ^ j))
    (C₄ w : EL) (cPow : C₄ ^ 4 = ext (A.terminalV B) * ext data.S * ext (A.terminalY B))
    (ratioPow : terminalNormalizedV A B j e C₄ = w ^ (2 ^ (j - 3))) :
    let x := terminalCoordinates A B r
    40 * (524288 - x 14) + 14 * x 18 + 22 * x 19 ≤
      12 * x 10 + 50 * x 17 + 43 * x 15 + 4 * (-21 * x 6 + 16 * x 5 + 16 * x 4) := by
  let g := planeMap (A.secondG B)
  let kd := nativeDeterminantValue p q r
  let v := A.terminalD B
  let y := A.terminalY B
  let places := terminalSupport (ext g) ∪ (terminalSupport (ext R) ∪ (terminalSupport (ext kd) ∪
    (terminalSupport (ext v) ∪ (terminalSupport (ext y) ∪
    (alphaThreeSites D ∪ (terminalMarkedSites (fun i => D.k i = 1) ∪ terminalMarkedSites (fun i => D.k i = 0)))))))
  have hg : terminalSupport (ext g) ⊆ places := Finset.subset_union_left
  have hr : terminalSupport (ext R) ⊆ places := Finset.subset_union_left.trans Finset.subset_union_right
  have hk : terminalSupport (ext kd) ⊆ places := Finset.subset_union_left.trans
    (Finset.subset_union_right.trans Finset.subset_union_right)
  have hv : terminalSupport (ext v) ⊆ places := Finset.subset_union_left.trans
    (Finset.subset_union_right.trans (Finset.subset_union_right.trans Finset.subset_union_right))
  have hy : terminalSupport (ext y) ⊆ places := Finset.subset_union_left.trans
    (Finset.subset_union_right.trans (Finset.subset_union_right.trans (Finset.subset_union_right.trans Finset.subset_union_right)))
  have markSub : alphaThreeSites D ∪ (terminalMarkedSites (fun i => D.k i = 1) ∪
      terminalMarkedSites (fun i => D.k i = 0)) ⊆ places :=
    Finset.subset_union_right.trans (Finset.subset_union_right.trans (Finset.subset_union_right.trans
      (Finset.subset_union_right.trans Finset.subset_union_right)))
  have ht := Finset.subset_union_left.trans markSub
  have ho := Finset.subset_union_left.trans (Finset.subset_union_right.trans markSub)
  have hz := Finset.subset_union_right.trans (Finset.subset_union_right.trans markSub)
  have rootMass := rootMass_tight_of_h A B j J e Jn en df gPow dPow places
  have marker := terminalLossEvenBonus6416_sum D cap places ht ho hz
  have hpt (x : L) (_ : x ∈ places) :
      10 * (ord x (ext g) - ord x (ext R)) ≤
        3 * ord x (ext kd) + 25 * ord x (ext v) + 10 * ord x (ext y) +
        3 * terminalDerivativeCharge j J x + terminalLossEvenBonus6416 D x := by
    let ratio := terminalNormalizedV A B j e C₄
    let d := ext (A.terminalD B)
    let vv := ext (A.terminalV B)
    let S := ext data.S
    let yy := ext (A.terminalY B)
    let zd := ext (planeMap B.den)
    let z := (ext (planeMap e)) ^ (2 ^ (j - 2))
    have nz₀ (f : E) (h : f ≠ 0) : ext f ≠ 0 := (_root_.map_ne_zero ext).mpr h
    have dn := nz₀ _ data.den_ne
    have vn := nz₀ _ data.terminalV_ne
    have sn := nz₀ _ data.S_ne
    have yn := nz₀ _ (A.terminalY_ne B)
    have zn : z ≠ 0 := pow_ne_zero _ (nz₀ _ (nz_h _ en))
    have cn : C₄ ≠ 0 := fun z => mul_ne_zero (mul_ne_zero vn sn) yn (by rw [← cPow, z, zero_pow (by decide)])
    have ratioN : ratio ≠ 0 := div_ne_zero (mul_ne_zero zn (mul_ne_zero dn vn)) cn
    have wn : w ≠ 0 := fun z => ratioN (by unfold ratio; rw [ratioPow, z, zero_pow (by positivity)])
    have pw : (2 : ℕ) ^ (j - 2) * 4 = 2 ^ j := by
      rw [← show (2 : ℕ) ^ 2 = 4 by decide, ← pow_add, Nat.sub_add_cancel (by omega)]
    have zEq : z ^ 4 = zd := by unfold z zd; rw [← pow_mul, pw, dPow, map_pow, map_pow]
    have ordR := terminal_normalized_order x d vv S yy zd z C₄ dn vn sn yn zn cn zEq cPow
    have ordBase : ord x ratio = ((2 ^ (j - 3) : ℕ) : ℤ) * ord x w := by
      unfold ratio; rw [ratioPow, ord_pow x wn]
    have gap := terminal_power_ratio_gap_even j level (ord x ratio) (ord x w) ordBase
    obtain ⟨kind, atSite⟩ := exists_terminalSiteAt D cap x
    obtain ⟨m, pr⟩ := data.point_rows p0 bn qn p2 q2 r2 Tn norm width cap primitive x atSite
    have nativeCharge := terminal_power_order j J Jn x
    dsimp only at nativeCharge
    rw [← gPow] at nativeCharge
    have hH16 : (16 : ℤ) ≤ ((2 ^ j : ℕ) : ℤ) := by
      exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) level)
    have h := pr.lossEven6416 (ord x ratio) ((2 ^ j : ℕ) : ℤ) (terminalDerivativeCharge j J x) hH16
      ordR nativeCharge.2.2.2.1 nativeCharge.2.2.2.2.1 nativeCharge.2.2.2.2.2.1
      nativeCharge.2.2.2.2.2.2 gap
    rw [site_lossEvenBonus6416 atSite] at h
    exact h
  have hsum := Finset.sum_le_sum hpt
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    terminal_sum_degree (ext g) places hg, terminal_sum_degree (ext R) places hr,
    terminal_sum_degree (ext kd) places hk, terminal_sum_degree (ext v) places hv,
    terminal_sum_degree (ext y) places hy, marker] at hsum
  have gn : g ≠ 0 := nz_h _ data.secondG_ne
  have Rn : R ≠ 0 := data.R_eq.symm ▸ mul_ne_zero (nz_h _ data.secondG_ne) data.direction_ne
  rw [spatialDegree_extend _ _ gn, spatialDegree_extend _ _ Rn, spatialDegree_extend _ _ data.det_ne,
    spatialDegree_extend _ _ data.den_ne, spatialDegree_extend _ _ (A.terminalY_ne B)] at hsum
  have bnd : 40 * (spatialDegree g - spatialDegree R) ≤
      12 * spatialDegree kd + 100 * spatialDegree v + 40 * spatialDegree y +
      3 * (4 * (B.den.natDegree : ℤ) + spatialDegree y) +
      4 * (-21 * (D.n3 : ℤ) + 16 * (D.n1 : ℤ) + 16 * (D.n0 : ℤ)) := by
    linarith only [hsum, rootMass]
  have hb := Int.cast_le (R := ℚ).mpr bnd
  push_cast at hb
  have coords := native_terminal_high_degrees data bn qn p0 q2 r2 width
  have hG := coords.degree_G; have V := coords.degree_D; have YD := coords.degree_Y
  have M := line100_mass_eq_h A B r bn qn p0 q2 r2 width data
  dsimp only
  change (spatialDegree g : ℚ) = _ at hG
  change (spatialDegree v : ℚ) = _ at V
  change (spatialDegree y : ℚ) = _ at YD
  have hR : terminalCoordinates A B r 14 = (spatialDegree R : ℚ) := rfl
  have hK : terminalCoordinates A B r 10 = (spatialDegree kd : ℚ) := rfl
  have hn0 : terminalCoordinates A B r 4 = (D.n0 : ℚ) := rfl
  have hn1 : terminalCoordinates A B r 5 = (D.n1 : ℚ) := rfl
  have hn3 : terminalCoordinates A B r 6 = (D.n3 : ℚ) := rfl
  linarith only [hb, hG, V, YD, M, hR, hK, hn0, hn1, hn3]

theorem native_terminal_loss_hasse_global_6416
    (data : A.TerminalData B r) (p0 : s.P0 ≠ 0) (bn : D.gj 1 ≠ 0) (qn : q ≠ 0)
    (p2 : p ^ 2 = (D.gj 2 * D.gj 0).derivative)
    (q2 : q ^ 2 = (D.gj 2 * D.gj 1).derivative) (r2 : r ^ 2 = (D.gj 1 * D.gj 0).derivative)
    (Tn : T ≠ 0) (norm : (D.f1.map planeMap).eval (planeValue s) / planeMap (D.gj 2) =
      (planeMap Ndom) ^ 3 * R ^ 4 + (planeMap Ndom) ^ 4 * T ^ 4)
    (width : D.W_F + 1 - 5 * wY + 2 * (D.n0 + D.n1) < 433774)
    (cap : ∀ i, D.k i ≤ 3)
    (primitive : ∀ i, D.f0.map (evalRingHom (BinaryIRSProfile.domain i)) ≠ 0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i)) ≠ 0)
    (j : ℕ) (level : 4 ≤ j) (J e : K[X]) (Jn : J ≠ 0) (en : e ≠ 0) (df : (J * e).derivative ≠ 0)
    (gPow : A.secondG B = J ^ (2 ^ j)) (dPow : B.den = e ^ (2 ^ j))
    (C₄ root : EL) (cPow : C₄ ^ 4 = ext (A.terminalV B) * ext data.S * ext (A.terminalY B))
    (ratioPow : terminalNormalizedV A B j e C₄ = root ^ (2 ^ (j - 4)))
    (droot : rationalDerivative root ≠ 0) :
    let x := terminalCoordinates A B r
    380 * 524288 - 356 * x 14 + 164 * x 18 - 22 * x 19 ≤
      64 * x 10 + 588 * x 17 + 365 * x 15 + 4 * (-178 * x 6 + 224 * x 5 + 239 * x 4) := by
  let g := planeMap (A.secondG B)
  let kd := nativeDeterminantValue p q r
  let v := A.terminalD B
  let y := A.terminalY B
  let logR := rationalDerivative root / root
  let places := terminalSupport (ext g) ∪ (terminalSupport (ext R) ∪ (terminalSupport (ext kd) ∪
    (terminalSupport (ext v) ∪ (terminalSupport (ext y) ∪ (terminalSupport logR ∪
    (alphaThreeSites D ∪ (terminalMarkedSites (fun i => D.k i = 1) ∪ terminalMarkedSites (fun i => D.k i = 0))))))))
  have hg : terminalSupport (ext g) ⊆ places := Finset.subset_union_left
  have hr : terminalSupport (ext R) ⊆ places := Finset.subset_union_left.trans Finset.subset_union_right
  have hk : terminalSupport (ext kd) ⊆ places := Finset.subset_union_left.trans
    (Finset.subset_union_right.trans Finset.subset_union_right)
  have hv : terminalSupport (ext v) ⊆ places := Finset.subset_union_left.trans
    (Finset.subset_union_right.trans (Finset.subset_union_right.trans Finset.subset_union_right))
  have hy : terminalSupport (ext y) ⊆ places := Finset.subset_union_left.trans
    (Finset.subset_union_right.trans (Finset.subset_union_right.trans (Finset.subset_union_right.trans Finset.subset_union_right)))
  have hl : terminalSupport logR ⊆ places := Finset.subset_union_left.trans
    (Finset.subset_union_right.trans (Finset.subset_union_right.trans (Finset.subset_union_right.trans
      (Finset.subset_union_right.trans Finset.subset_union_right))))
  have markSub : alphaThreeSites D ∪ (terminalMarkedSites (fun i => D.k i = 1) ∪
      terminalMarkedSites (fun i => D.k i = 0)) ⊆ places :=
    Finset.subset_union_right.trans (Finset.subset_union_right.trans (Finset.subset_union_right.trans
      (Finset.subset_union_right.trans (Finset.subset_union_right.trans Finset.subset_union_right))))
  have ht := Finset.subset_union_left.trans markSub
  have ho := Finset.subset_union_left.trans (Finset.subset_union_right.trans markSub)
  have hz := Finset.subset_union_right.trans (Finset.subset_union_right.trans markSub)
  have rootMass := rootMass_tight_of_h A B j J e Jn en df gPow dPow places
  have marker := terminalLossHasseBonus6416_sum D cap places ht ho hz
  have nz₀ (f : E) (h : f ≠ 0) : ext f ≠ 0 := (_root_.map_ne_zero ext).mpr h
  let ratio := terminalNormalizedV A B j e C₄
  let d := ext (A.terminalD B)
  let vv := ext (A.terminalV B)
  let S := ext data.S
  let yy := ext (A.terminalY B)
  let zd := ext (planeMap B.den)
  let z := (ext (planeMap e)) ^ (2 ^ (j - 2))
  have dn := nz₀ _ data.den_ne
  have vn := nz₀ _ data.terminalV_ne
  have sn := nz₀ _ data.S_ne
  have yn := nz₀ _ (A.terminalY_ne B)
  have zn : z ≠ 0 := pow_ne_zero _ (nz₀ _ (nz_h _ en))
  have cn : C₄ ≠ 0 := fun z => mul_ne_zero (mul_ne_zero vn sn) yn (by rw [← cPow, z, zero_pow (by decide)])
  have ratioN : ratio ≠ 0 := div_ne_zero (mul_ne_zero zn (mul_ne_zero dn vn)) cn
  have rn : root ≠ 0 := fun z => ratioN (by unfold ratio; rw [ratioPow, z, zero_pow (by positivity)])
  have pw : (2 : ℕ) ^ (j - 2) * 4 = 2 ^ j := by
    rw [← show (2 : ℕ) ^ 2 = 4 by decide, ← pow_add, Nat.sub_add_cancel (by omega)]
  have zEq : z ^ 4 = zd := by unfold z zd; rw [← pow_mul, pw, dPow, map_pow, map_pow]
  have id4 : (ratio + 1) ^ 4 = ext (terminalLogErrA data) + ext (terminalLogErrB A B) := by
    have clearance : d = ext B.next * ext (A.terminalCross B) := by
      unfold d NativeAlphaData.terminalD; rw [map_mul]
    have core := congrArg ext data.fourth_error_identity
    simp only [map_mul, map_add, map_pow] at core
    have val := terminal_normalized_fourth d vv S yy zd z
      (ext ((planeMap (C A.gamma)) ^ 2 * planeMap (D.gj 2))) (ext (A.terminalZ B))
      (ext g) (ext (planeMap A.layer.den)) (ext B.next) (ext (A.terminalCross B)) C₄
      vn sn yn (nz₀ _ B.next_ne) (nz₀ _ data.terminalCross_ne) zEq cPow clearance
      (by simpa only [vv, S, yy, zd, d, g, NativeAlphaData.TerminalData.fourthErrA,
          NativeAlphaData.TerminalData.fourthErrB, map_mul, map_pow, map_div₀] using core)
    simpa only [ratio, terminalNormalizedV, z, d, vv, S, yy, zd, g, terminalLogErrA, terminalLogErrB,
      map_mul, map_pow, map_div₀] using val
  have aN : ext (terminalLogErrA data) ≠ 0 := nz₀ _ (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (nz_h _ B.den_ne)
    (mul_ne_zero (pow_ne_zero _ (nz_h _ (C_ne_zero.mpr A.gamma_ne))) (nz_h _ D.g2_ne_zero)))
    (pow_ne_zero _ data.terminalZ_ne)) data.S_ne)
    (mul_ne_zero (pow_ne_zero _ data.terminalV_ne) (A.terminalY_ne B)))
  have bN : ext (terminalLogErrB A B) ≠ 0 := nz₀ _ (div_ne_zero (mul_ne_zero (nz_h _ data.secondG_ne)
    (nz_h _ A.layer.den_ne)) data.terminalCross_ne)
  have hpt (x : L) (_ : x ∈ places) :
      95 * ord x (ext g) - 89 * ord x (ext R) ≤
        16 * ord x (ext kd) + 294 * ord x (ext v) + 88 * ord x (ext y) +
        13 * terminalDerivativeCharge j J x + 2 * (((2 ^ j : ℕ) : ℤ) * ord x logR) +
        terminalLossHasseBonus6416 D x := by
    have ordR := terminal_normalized_order x d vv S yy zd z C₄ dn vn sn yn zn cn zEq cPow
    have zdDiv : ((2 ^ j : ℕ) : ℤ) ∣ ord x zd := by
      change ((2 ^ j : ℕ) : ℤ) ∣ ord x (ext (planeMap B.den))
      rw [dPow, map_pow, map_pow, ord_pow x (nz₀ _ (nz_h _ en))]; exact dvd_mul_right _ _
    have hcases := terminal_root_log_cases x j level ratio root (ext (terminalLogErrA data))
      (ext (terminalLogErrB A B)) rn droot ratioPow id4 aN bN (ord x zd) zdDiv
    obtain ⟨kind, atSite⟩ := exists_terminalSiteAt D cap x
    obtain ⟨m, pr⟩ := data.point_rows p0 bn qn p2 q2 r2 Tn norm width cap primitive x atSite
    obtain ⟨e1, e2⟩ := terminalLogError_orders data x
    have e1' : ord x (ext (terminalLogErrA data)) = (data.pointNumbers x m).logFirst := by
      rw [e1]; unfold TerminalPointNumbers.logFirst NativeAlphaData.TerminalData.pointNumbers
      change _ = ord x (ext (planeMap B.den)) + ord x (ext (planeMap (D.gj 2))) +
        ord x (ext data.S) + 2 * (ord x (ext (planeMap (A.secondG B))) -
        3 * ord x (ext (A.terminalD B))) - 2 * ord x (ext (A.terminalV B)) - ord x (ext (A.terminalY B))
      ring
    have e2' : ord x (ext (terminalLogErrB A B)) = (data.pointNumbers x m).logSecond := e2
    rw [e1', e2'] at hcases
    have nativeCharge := terminal_power_order j J Jn x
    dsimp only at nativeCharge
    rw [← gPow] at nativeCharge
    have hH16 : (16 : ℤ) ≤ ((2 ^ j : ℕ) : ℤ) := by
      exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) level)
    have h := pr.lossHasse6416 (ord x ratio) ((2 ^ j : ℕ) : ℤ) (terminalDerivativeCharge j J x)
      (((2 ^ j : ℕ) : ℤ) * ord x logR) hH16 ordR nativeCharge.2.2.2.1 nativeCharge.2.2.2.2.1
      nativeCharge.2.2.2.2.2.1 nativeCharge.2.2.2.2.2.2 hcases
    rw [site_lossHasseBonus6416 atSite] at h
    exact h
  have hsum := Finset.sum_le_sum hpt
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    terminal_sum_degree (ext g) places hg, terminal_sum_degree (ext R) places hr,
    terminal_sum_degree (ext kd) places hk, terminal_sum_degree (ext v) places hv,
    terminal_sum_degree (ext y) places hy, terminal_sum_degree logR places hl, marker] at hsum
  have hdegLog : spatialDegree logR ≤ -1 := terminal_log_degree rn droot
  have hH_nonneg : (0 : ℤ) ≤ ((2 ^ j : ℕ) : ℤ) := by positivity
  have hLogNeg : 2 * (((2 ^ j : ℕ) : ℤ) * spatialDegree logR) ≤ 0 := by nlinarith only [hdegLog, hH_nonneg]
  have gn : g ≠ 0 := nz_h _ data.secondG_ne
  have Rn : R ≠ 0 := data.R_eq.symm ▸ mul_ne_zero (nz_h _ data.secondG_ne) data.direction_ne
  rw [spatialDegree_extend _ _ gn, spatialDegree_extend _ _ Rn, spatialDegree_extend _ _ data.det_ne,
    spatialDegree_extend _ _ data.den_ne, spatialDegree_extend _ _ (A.terminalY_ne B)] at hsum
  have bnd : 380 * spatialDegree g - 356 * spatialDegree R ≤
      64 * spatialDegree kd + 1176 * spatialDegree v + 352 * spatialDegree y +
      13 * (4 * (B.den.natDegree : ℤ) + spatialDegree y) +
      4 * (-178 * (D.n3 : ℤ) + 224 * (D.n1 : ℤ) + 239 * (D.n0 : ℤ)) := by
    linarith only [hsum, rootMass, hLogNeg]
  have hb := Int.cast_le (R := ℚ).mpr bnd
  push_cast at hb
  have coords := native_terminal_high_degrees data bn qn p0 q2 r2 width
  have hG := coords.degree_G; have V := coords.degree_D; have YD := coords.degree_Y
  have M := line100_mass_eq_h A B r bn qn p0 q2 r2 width data
  dsimp only
  change (spatialDegree g : ℚ) = _ at hG
  change (spatialDegree v : ℚ) = _ at V
  change (spatialDegree y : ℚ) = _ at YD
  have hR : terminalCoordinates A B r 14 = (spatialDegree R : ℚ) := rfl
  have hK : terminalCoordinates A B r 10 = (spatialDegree kd : ℚ) := rfl
  have hn0 : terminalCoordinates A B r 4 = (D.n0 : ℚ) := rfl
  have hn1 : terminalCoordinates A B r 5 = (D.n1 : ℚ) := rfl
  have hn3 : terminalCoordinates A B r 6 = (D.n3 : ℚ) := rfl
  linarith only [hb, hG, V, YD, M, hR, hK, hn0, hn1, hn3]

/-! ### Global 32+32 Branch Exclusions (`Even` & `Hasse`) and Unified `j ≥ 4` Closure -/

theorem TerminalComparisonRows.exclude_transport_loss_even_6416 {x : ℕ → ℚ}
    (z : TerminalComparisonRows x)
    (hLossE : 44 * (524288 - x 14) + 16 * x 18 - 22 * x 19 ≤
      12 * x 10 + 60 * x 17 + 27 * x 15 + 4 * (-13 * x 6 + 28 * x 5 + 30 * x 4))
    (hLossM6 : 36 * (524288 - x 14) + 14 * x 18 + 2 * x 19 ≤
      8 * x 10 + 52 * x 17 + 34 * x 15 + 4 * (-24 * x 6 + 15 * x 5 + 23 * x 4))
    (hEven : 40 * (524288 - x 14) + 14 * x 18 + 22 * x 19 ≤
      12 * x 10 + 50 * x 17 + 43 * x 15 + 4 * (-21 * x 6 + 16 * x 5 + 16 * x 4)) : False := by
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
  have hfp := z.first; have hsh := z.shifted; have hpo := z.polar
  unfold terminalSmall.FirstPlaneUpper terminalSmall.Predicate20 terminalSmall.Predicate24 at hfp
  unfold terminalSmall.ShiftedUpper terminalSmall.Predicate32 terminalSmall.Predicate33 at hsh
  unfold terminalSmall.PolarUpper terminalSmall.Predicate34 terminalSmall.Predicate35 at hpo
  rcases z.scope with ⟨w0, hi, hc, np, _⟩ | ⟨gate, fit, hi, lo, jp⟩
  · rcases np with p | p | p | p | p | p
    · unfold flatWronskianNative6412.Predicate13 at p
      linarith only [b0, b1, b2, b3, b4, b6, b7, w0, p]
    · unfold flatWronskianNative6412.Predicate18 at p
      linarith only [b0, b1, b2, b3, b4, b5, b6, b7, w0, hi, p]
    · unfold flatWronskianNative6412.Predicate19 at p
      rcases hfp with fp | fp <;> rcases hsh with sh | sh <;> rcases hpo with po | po <;>
        linarith only [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, bdy, hrlo, w0, hi, hc, hLossE, hLossM6, fp, sh, po, p]
    · unfold flatWronskianNative6412.Predicate20 at p
      rcases hfp with fp | fp <;> rcases hsh with sh | sh <;> rcases hpo with po | po <;>
        linarith only [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, bdy, hrlo, w0, hi, hc, hLossE, hLossM6, fp, sh, po, p]
    · unfold flatWronskianNative6412.Predicate21 at p
      rcases hfp with fp | fp <;> rcases hsh with sh | sh <;> rcases hpo with po | po <;>
        linarith only [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, bdy, hrlo, w0, hi, hc, hLossE, hLossM6, fp, sh, po, p]
    · unfold flatWronskianNative6412.Predicate22 at p
      rcases hfp with fp | fp <;> rcases hsh with sh | sh <;> rcases hpo with po | po <;>
        linarith only [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, bdy, hrlo, w0, hi, hc, hLossE, hLossM6, fp, sh, po, p]
  · rcases jp with p | p | p | p | p | p
    · unfold flatWronskianJoint6412.Predicate13 at p
      linarith only [b0, b1, b2, b3, b4, b5, b6, gate, lo, p]
    · unfold flatWronskianJoint6412.Predicate18 at p
      linarith only [b0, b1, b2, b3, b4, b5, b6, gate, lo, hi, p]
    · unfold flatWronskianJoint6412.Predicate19 at p
      rcases hfp with fp | fp <;> rcases hsh with sh | sh <;> rcases hpo with po | po <;>
        linarith only [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, bdy, hrlo, gate, fit, hi, lo, hLossE, hLossM6, hEven, fp, sh, po, p]
    · unfold flatWronskianJoint6412.Predicate20 at p
      rcases hfp with fp | fp <;> rcases hsh with sh | sh <;> rcases hpo with po | po <;>
        linarith only [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, bdy, hrlo, gate, fit, hi, lo, hLossE, hLossM6, hEven, fp, sh, po, p]
    · unfold flatWronskianJoint6412.Predicate21 at p
      rcases hfp with fp | fp <;> rcases hsh with sh | sh <;> rcases hpo with po | po <;>
        linarith only [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, bdy, hrlo, gate, fit, hi, lo, hLossE, hLossM6, hEven, fp, sh, po, p]
    · unfold flatWronskianJoint6412.Predicate22 at p
      rcases hfp with fp | fp <;> rcases hsh with sh | sh <;> rcases hpo with po | po <;>
        linarith only [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, bdy, hrlo, gate, fit, hi, lo, hLossE, hLossM6, hEven, fp, sh, po, p]

theorem TerminalComparisonRows.exclude_transport_loss_hasse_6416 {x : ℕ → ℚ}
    (z : TerminalComparisonRows x)
    (hLossE : 44 * (524288 - x 14) + 16 * x 18 - 22 * x 19 ≤
      12 * x 10 + 60 * x 17 + 27 * x 15 + 4 * (-13 * x 6 + 28 * x 5 + 30 * x 4))
    (hLossM6 : 36 * (524288 - x 14) + 14 * x 18 + 2 * x 19 ≤
      8 * x 10 + 52 * x 17 + 34 * x 15 + 4 * (-24 * x 6 + 15 * x 5 + 23 * x 4))
    (hHasse : 380 * 524288 - 356 * x 14 + 164 * x 18 - 22 * x 19 ≤
      64 * x 10 + 588 * x 17 + 365 * x 15 + 4 * (-178 * x 6 + 224 * x 5 + 239 * x 4)) : False := by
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
  have hfp := z.first; have hsh := z.shifted; have hpo := z.polar
  unfold terminalSmall.FirstPlaneUpper terminalSmall.Predicate20 terminalSmall.Predicate24 at hfp
  unfold terminalSmall.ShiftedUpper terminalSmall.Predicate32 terminalSmall.Predicate33 at hsh
  unfold terminalSmall.PolarUpper terminalSmall.Predicate34 terminalSmall.Predicate35 at hpo
  rcases z.scope with ⟨w0, hi, hc, np, _⟩ | ⟨gate, fit, hi, lo, jp⟩
  · rcases np with p | p | p | p | p | p
    · unfold flatWronskianNative6412.Predicate13 at p
      linarith only [b0, b1, b2, b3, b4, b6, b7, w0, p]
    · unfold flatWronskianNative6412.Predicate18 at p
      linarith only [b0, b1, b2, b3, b4, b5, b6, b7, w0, hi, p]
    · unfold flatWronskianNative6412.Predicate19 at p
      rcases hfp with fp | fp <;> rcases hsh with sh | sh <;> rcases hpo with po | po <;>
        linarith only [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, bdy, hrlo, w0, hi, hc, hLossE, hLossM6, fp, sh, po, p]
    · unfold flatWronskianNative6412.Predicate20 at p
      rcases hfp with fp | fp <;> rcases hsh with sh | sh <;> rcases hpo with po | po <;>
        linarith only [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, bdy, hrlo, w0, hi, hc, hLossE, hLossM6, fp, sh, po, p]
    · unfold flatWronskianNative6412.Predicate21 at p
      rcases hfp with fp | fp <;> rcases hsh with sh | sh <;> rcases hpo with po | po <;>
        linarith only [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, bdy, hrlo, w0, hi, hc, hLossE, hLossM6, fp, sh, po, p]
    · unfold flatWronskianNative6412.Predicate22 at p
      rcases hfp with fp | fp <;> rcases hsh with sh | sh <;> rcases hpo with po | po <;>
        linarith only [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, bdy, hrlo, w0, hi, hc, hLossE, hLossM6, fp, sh, po, p]
  · rcases jp with p | p | p | p | p | p
    · unfold flatWronskianJoint6412.Predicate13 at p
      linarith only [b0, b1, b2, b3, b4, b5, b6, gate, lo, p]
    · unfold flatWronskianJoint6412.Predicate18 at p
      linarith only [b0, b1, b2, b3, b4, b5, b6, gate, lo, hi, p]
    · unfold flatWronskianJoint6412.Predicate19 at p
      rcases hfp with fp | fp <;> rcases hsh with sh | sh <;> rcases hpo with po | po <;>
        linarith only [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, bdy, hrlo, gate, fit, hi, lo, hLossE, hLossM6, hHasse, fp, sh, po, p]
    · unfold flatWronskianJoint6412.Predicate20 at p
      rcases hfp with fp | fp <;> rcases hsh with sh | sh <;> rcases hpo with po | po <;>
        linarith only [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, bdy, hrlo, gate, fit, hi, lo, hLossE, hLossM6, hHasse, fp, sh, po, p]
    · unfold flatWronskianJoint6412.Predicate21 at p
      rcases hfp with fp | fp <;> rcases hsh with sh | sh <;> rcases hpo with po | po <;>
        linarith only [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, bdy, hrlo, gate, fit, hi, lo, hLossE, hLossM6, hHasse, fp, sh, po, p]
    · unfold flatWronskianJoint6412.Predicate22 at p
      rcases hfp with fp | fp <;> rcases hsh with sh | sh <;> rcases hpo with po | po <;>
        linarith only [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, bdy, hrlo, gate, fit, hi, lo, hLossE, hLossM6, hHasse, fp, sh, po, p]

/-- Unified closure of BOTH `TransportLossNative` AND `TransportLossJoint` for ALL `j ≥ 4` at `64.16`
by splitting on `rationalDerivative root = 0` (`u = w^(2^(j-3))` vs coupled `H * ord(root'/root)`). -/
theorem native_terminal_transport_loss_j4_ge_excluded_6416
    (data : A.TerminalData B r) (p0 : s.P0 ≠ 0) (bn : D.gj 1 ≠ 0) (qn : q ≠ 0)
    (p2 : p ^ 2 = (D.gj 2 * D.gj 0).derivative)
    (q2 : q ^ 2 = (D.gj 2 * D.gj 1).derivative) (r2 : r ^ 2 = (D.gj 1 * D.gj 0).derivative)
    (Tn : T ≠ 0) (norm : (D.f1.map planeMap).eval (planeValue s) / planeMap (D.gj 2) =
      (planeMap Ndom) ^ 3 * R ^ 4 + (planeMap Ndom) ^ 4 * T ^ 4)
    (width : D.W_F + 1 - 5 * wY + 2 * (D.n0 + D.n1) < 433774)
    (cap : ∀ i, D.k i ≤ 3)
    (primitive : ∀ i, D.f0.map (evalRingHom (BinaryIRSProfile.domain i)) ≠ 0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i)) ≠ 0)
    (rows : TerminalComparisonRows (terminalCoordinates A B r))
    (j : ℕ) (level : 4 ≤ j) (J e : K[X]) (Jn : J ≠ 0) (en : e ≠ 0) (df : (J * e).derivative ≠ 0)
    (gPow : A.secondG B = J ^ (2 ^ j)) (dPow : B.den = e ^ (2 ^ j))
    (C₄ root : EL) (cPow : C₄ ^ 4 = ext (A.terminalV B) * ext data.S * ext (A.terminalY B))
    (ratioPow : terminalNormalizedV A B j e C₄ = root ^ (2 ^ (j - 4))) :
    False := by
  have hLossE := native_terminal_lossE_global_6416 data p0 bn qn p2 q2 r2 Tn norm width cap primitive
    j level J e Jn en df gPow dPow C₄ root cPow ratioPow
  have hLossM6 := native_terminal_lossM6_global_6416 data p0 bn qn p2 q2 r2 Tn norm width cap primitive
    j level J e Jn en df gPow dPow C₄ root cPow ratioPow
  by_cases hder : rationalDerivative root = 0
  · obtain ⟨w, hw⟩ := (rational_derivative_eq_zero_iff_square root).mp hder
    have hPow2 : terminalNormalizedV A B j e C₄ = w ^ (2 ^ (j - 3)) := by
      have hexp : 2 * 2 ^ (j - 4) = 2 ^ (j - 3) := by
        have hsub : j - 3 = (j - 4) + 1 := by omega
        rw [hsub, pow_succ, mul_comm]
      rw [ratioPow, hw, ← pow_mul, hexp]
    have hEven := native_terminal_loss_even_global_6416 data p0 bn qn p2 q2 r2 Tn norm width cap primitive
      j level J e Jn en df gPow dPow C₄ w cPow hPow2
    exact rows.exclude_transport_loss_even_6416 hLossE hLossM6 hEven
  · have hHasse := native_terminal_loss_hasse_global_6416 data p0 bn qn p2 q2 r2 Tn norm width cap primitive
      j level J e Jn en df gPow dPow C₄ root cPow ratioPow hder
    exact rows.exclude_transport_loss_hasse_6416 hLossE hLossM6 hHasse

end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table
