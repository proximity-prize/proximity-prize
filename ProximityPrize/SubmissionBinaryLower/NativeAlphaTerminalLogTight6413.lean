import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalPointNative6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalGlobalSums6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalLogNative6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalLogErrorOrders6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalPowerOrders6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalTransportBonuses6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
set_option linter.unusedVariables false

/-- Tighter logarithmic-derivative site bonuses for `2*g1 - 8*D + (loss - k) - 3*Y`. -/
def TerminalSiteKind.logTightBonus : TerminalSiteKind → ℤ
  | .three => 6
  | .one => -4
  | .zero => -6
  | _ => 0

private theorem hep_of (n : TerminalPointNumbers) :
    2 * n.halfPole - n.effectivePole = 0 ∨ 2 * n.halfPole - n.effectivePole = 1 := by
  dsimp only [TerminalPointNumbers.halfPole]; omega

private theorem hcr_of {k : TerminalSiteKind} {n : TerminalPointNumbers}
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

private theorem hsc_of {k : TerminalSiteKind} {n : TerminalPointNumbers}
    (data : TerminalPointRows k n) :
    (2 * n.effectivePole ≤ n.wronskianOrder ∧ n.shiftedLoss ≤ 2 * k.lowAllowance) ∨
    (n.wronskianOrder ≤ 2 * n.effectivePole ∧
      n.shiftedLoss ≤ 2 * n.effectivePole - n.wronskianOrder + 2 * k.lowAllowance) := by
  have h := data.shift_cap
  rcases le_total (2 * n.effectivePole) n.wronskianOrder with hle | hle
  · left; exact ⟨hle, by rw [max_eq_left (by omega)] at h; omega⟩
  · right; exact ⟨hle, by rw [max_eq_right (by omega)] at h; omega⟩

private theorem hpe_of {k : TerminalSiteKind} {n : TerminalPointNumbers}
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

private theorem hpb_of {k : TerminalSiteKind} {n : TerminalPointNumbers} :
    let rem := n.wronskianOrder - n.halfPole - n.middle - k.lowAllowance
    (rem ≤ 0 ∧ n.middlePayment k.lowAllowance = 0) ∨
    (0 ≤ rem ∧ 2 * n.middlePayment k.lowAllowance - rem = 0) ∨
    (0 ≤ rem ∧ 2 * n.middlePayment k.lowAllowance - rem = 1) := by
  dsimp only [TerminalPointNumbers.middlePayment]
  set rem := n.wronskianOrder - n.halfPole - n.middle - k.lowAllowance
  rcases le_total rem 0 with hle | hle
  · left; exact ⟨hle, by rw [max_eq_left hle]; decide⟩
  · right
    rw [max_eq_right hle]
    omega

private theorem logTight6413_exterior_away_plus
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
    (hg1 : g1 = 0) (hzz_sp : zz = 0 ∨ zz = 1) :
    2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc ≤ 0 := by
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  have hzz0 : 0 ≤ zz := by rcases hzz_sp with h | h <;> omega
  have hzz1 : zz ≤ 1 := by rcases hzz_sp with h | h <;> omega
  rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
  · linarith only [hDeq, hP, hSeq, hcf, hdeq, hg1, hloss, ho, hpeq, hsc2, hsf, hwp]
  · rcases hpe with ⟨hp, hpl⟩ | hp
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · have h_rd : (4 : ℤ) * (2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc) ≤ (4 : ℤ) * (0) + (3) := by linarith only [hDeq, hP, hSeq, hcf, hdeq, hg1, hloss, hmcap, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hzz0]
        clear * - h_rd; omega
      · have h_rd : (4 : ℤ) * (2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc) ≤ (4 : ℤ) * (0) + (3) := by linarith only [hDeq, hP, hSeq, hcf, hdeq, hep0, hg1, hh, hloss, hmcap, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hzz0]
        clear * - h_rd; omega
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · have h_rd : (4 : ℤ) * (2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc) ≤ (4 : ℤ) * (0) + (3) := by linarith only [hDeq, hP, hSeq, hcf, hcr1, hdeq, hep0, hg1, hloss, hmcap, ho, hp, hpeq, hsc2, hsf, hwr, hzd]
          clear * - h_rd; omega
        · rcases hzz_sp with hzz | hzz
          · rcases hyy with hyy | hyy
            · have h_rd : (2 : ℤ) * (2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc) ≤ (2 : ℤ) * (0) + (1) := by linarith only [hDeq, hP, hSeq, ha, hcf, hdeq, hep0, hff, hg1, hh, hp, hpl, hsc2, hsf, hyy, hzz]
              clear * - h_rd; omega
            · rcases hep with hep | hep
              · clear * - hDeq hP hSeq hcf hdeq hep hff hg1 hh hloss hpb1 hpeq hpl hsc1 hsc2 hsf hyy hzz; omega
              · linarith only [hDeq, hP, hSeq, hcf, hdeq, hep, hg1, hh, hmp, ho, hp, hpb2, hsc2, hsf, hwr, hzz]
          · linarith only [hDeq, hP, hSeq, hcf, hdeq, hep0, hg1, hh, hmp, ho, hp, hpb2, hsc2, hsf, hwr, hzz]
        · have h_rd : (6 : ℤ) * (2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc) ≤ (6 : ℤ) * (0) + (5) := by linarith only [hDeq, hP, hSeq, hcf, hcr2, hdeq, hep0, hg1, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hzd, hzz0]
          clear * - h_rd; omega
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · have h_rd : (2 : ℤ) * (2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc) ≤ (2 : ℤ) * (0) + (1) := by linarith only [hDeq, hSeq, hcf, hdeq, hg1, hloss, hmcap, hmp, ho, hpb2, hpeq, hsc2, hsf, hwp, hwr, hzz0]
        clear * - h_rd; omega
      · have h_rd : (4 : ℤ) * (2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc) ≤ (4 : ℤ) * (0) + (3) := by linarith only [hDeq, hSeq, hcf, hdeq, hep0, hg1, hh, hloss, hmcap, hmp, ho, hpb2, hpeq, hsc2, hsf, hwp, hwr, hzz0]
        clear * - h_rd; omega
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · have h_rd : (10 : ℤ) * (2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc) ≤ (10 : ℤ) * (0) + (9) := by linarith only [hDeq, hP, hSeq, hcf, hcr1, hdeq, hep0, hg1, hh, hloss, hmcap, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hzd]
          clear * - h_rd; omega
        · rcases hzz_sp with hzz | hzz
          · rcases hyy with hyy | hyy
            · rcases hep with hep | hep
              · clear * - hDeq hSeq hcf hdeq hep hg1 hh hloss hmp ho hpb1 hpb2 hpeq hsc2 hsf hwp hwr hzz; omega
              · linarith only [hDeq, hSeq, hcf, hcr1, hdeq, hep, hff, hg1, hh, hloss, hmp, ho, hp, hpb1, hpb2, hpeq, hsf, hwr, hyd, hyy]
            · rcases hep with hep | hep
              · clear * - hDeq hSeq hcf hdeq hep hff hg1 hh hloss hmp ho hp hpb1 hpb2 hpeq hsc1 hsf hwr hyy hzz; omega
              · linarith only [hDeq, hP, hSeq, hcf, hdeq, hep, hff, hg1, hh, hmp, ho, hp, hpb2, hsc2, hsf, hwr, hyy, hzz]
          · linarith only [hDeq, hP, hSeq, hcf, hdeq, hep0, hg1, hh, hloss, hmcap, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hzz]
        · have h_rd : (10 : ℤ) * (2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc) ≤ (10 : ℤ) * (0) + (9) := by linarith only [hDeq, hP, hSeq, hcf, hcr2, hdeq, hep0, hg1, hh, hloss, hmcap, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hzd]
          clear * - h_rd; omega
private theorem logTight6413_exterior_away_minus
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
    (hg1 : g1 = 0) (hzz_sp : zz = 0 ∨ zz = 1) :
    2 * g1 - 4 * x + loss - k - zz - 6 * kr + 2 * sc ≤ 0 := by
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  have hzz0 : 0 ≤ zz := by rcases hzz_sp with h | h <;> omega
  have hzz1 : zz ≤ 1 := by rcases hzz_sp with h | h <;> omega
  linarith only [hDeq, hP, hSeq, hcf, hdeq, hdl, hep0, hg1, hloss, hm, ho, hpeq, hsf, hwp]
private theorem logTight6413_exterior_near_first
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
    (hg1 : 32 ≤ g1) (hzd0 : zd = 0) (hzz : zz = 0) :
    -2 * g1 + 4 * x + loss - k - zz - 2 * zd - 2 * a - 2 * sc + 4 * Vv ≤ 0 := by
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
  · linarith only [hDeq, hP, hSeq, hVeq, ha, hcf, hdeq, hdl, hep0, hg1, hloss, hm, ho, hpeq, hsc2, hsf, hzd0, hzz]
  · rcases hpe with ⟨hp, hpl⟩ | hp
    · linarith only [hDeq, hP, hSeq, hVeq, ha, hcf, hdeq, hdl, hep0, hg1, hloss, ho, hp, hpeq, hsc2, hsf, hzd0, hzz]
    · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
      · linarith only [hDeq, hSeq, hVeq, ha, hcr1, hdeq, hdl, hep0, hmcap, hp, hsc2, hsf, hwr, hzd0, hzz]
      · linarith only [hDeq, hSeq, hVeq, hcr1, hdeq, hdl, hep0, hg1, hloss, hmcap, ho, hp, hpeq, hsf, hyd, hzd0, hzz]
      · linarith only [hDeq, hSeq, hVeq, hcr1, hcr2, hdeq, hdl, hep0, hg1, hloss, hmcap, ho, hp, hpeq, hsf, hyd, hzd0, hzz]
private theorem logTight6413_exterior_near_second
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
    (hg1 : 32 ≤ g1) (hzd0 : zd = 0) (hzz : zz = 0) :
    -8 * x + loss - k - 3 * zz - 2 * yd + 2 * wp ≤ 0 := by
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
  · have h_rd : (2 : ℤ) * (-8 * x + loss - k - 3 * zz - 2 * yd + 2 * wp) ≤ (2 : ℤ) * (0) + (1) := by linarith only [hDeq, hP, hcf, hdl, hep0, hm, ho, hsc2, hsf, hyd, hzz]
    clear * - h_rd; omega
  · rcases hpe with ⟨hp, hpl⟩ | hp
    · have h_rd : (4 : ℤ) * (-8 * x + loss - k - 3 * zz - 2 * yd + 2 * wp) ≤ (4 : ℤ) * (0) + (3) := by linarith only [hDeq, hP, hcf, hdl, hep0, hmcap, ho, hp, hsc2, hsf, hyd, hzz]
      clear * - h_rd; omega
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · linarith only [hDeq, ha, hcf, hdl, hep0, hg1, hloss, hmcap, hmp, ho, hp, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzz]
      · linarith only [hDeq, hP, ha, hcf, hdl, hep0, hg1, hh, hloss, hmp, ho, hp, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzz]
      · linarith only [hDeq, hP, ha, hcf, hdl, hep0, hg1, hh, hloss, hmp, ho, hp, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzz]
private theorem logTight6413_high_away_plus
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
    (hres : 0 ≤ a + zz + 4 * sc) (hg1 : g1 = 0) (hzz : zz = 0) :
    2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc ≤ 0 := by
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
  · have h_rd : (2 : ℤ) * (2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc) ≤ (2 : ℤ) * (0) + (1) := by linarith only [hDeq, hP, hSeq, hcf, hdeq, hg1, hloss, ho, hpeq, hsc2, hsf, hzz]
    clear * - h_rd; omega
  · rcases hpe with ⟨hp, hpl⟩ | hp
    · linarith only [hDeq, hP, hSeq, ha, hcf, hdeq, hep0, hg1, ho, hp, hpl, hsc2, hsf, hzz]
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · have h_rd : (2 : ℤ) * (2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc) ≤ (2 : ℤ) * (0) + (1) := by linarith only [hDeq, hP, hSeq, ha, hcf, hdeq, hg1, hloss, hmcap, hmp, ho, hp, hpb2, hpeq, hsf, hwr, hzz]
        clear * - h_rd; omega
      · linarith only [hDeq, hP, hSeq, ha, hcf, hdeq, hep0, hg1, hh, hmp, ho, hp, hpb2, hsc2, hsf, hwr, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · have h_rd : (2 : ℤ) * (2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc) ≤ (2 : ℤ) * (0) + (1) := by linarith only [hDeq, hP, hSeq, ha, hcf, hcr1, hdeq, hg1, hloss, hmcap, ho, hp, hpeq, hsf, hwr, hzd, hzz]
          clear * - h_rd; omega
        · rcases hyy with hyy | hyy
          · rcases hep with hep | hep
            · clear * - hDeq hSeq hcf hdeq hep hg1 hh hloss hmp ho hpb1 hpb2 hpeq hsc2 hsf hwp hwr hzz; omega
            · have h_rd : (4 : ℤ) * (2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc) ≤ (4 : ℤ) * (0) + (3) := by linarith only [hDeq, hP, hSeq, ha, hcf, hdeq, hep, hff, hg1, hh, hloss, hmp, hp, hpb1, hpb2, hpeq, hsf, hwr, hyy, hzz]
              clear * - h_rd; omega
          · linarith only [hDeq, hP, hSeq, ha, hcf, hdeq, hep0, hff, hg1, hloss, hmp, ho, hp, hpb1, hpb2, hpeq, hsf, hwr, hyy, hzz]
        · linarith only [hDeq, hSeq, ha, hcr2, hdeq, hg1, hloss, hmcap, ho, hp, hpeq, hsf, hwp, hwr, hzd, hzz]
private theorem logTight6413_high_away_minus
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
    (hres : 0 ≤ a + zz + 4 * sc) (hg1 : g1 = 0) (hzz : zz = 0) :
    2 * g1 - 4 * x + loss - k - zz - 6 * kr + 2 * sc ≤ 0 := by
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  linarith only [hDeq, hSeq, hdeq, hdl, hep0, hg1, hloss, hm, ho, hpeq, hsf, hwp, hzz]
private theorem logTight6413_high_near_first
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
    (hres : 0 ≤ a + zz + 4 * sc) (hg1 : 32 ≤ g1) (hzd0 : zd = 0) (hzz : zz = 1) :
    -2 * g1 + 4 * x + loss - k - zz - 2 * zd - 2 * a - 2 * sc + 4 * Vv ≤ 0 := by
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
  · linarith only [hDeq, hP, hSeq, hVeq, ha, hcf, hdeq, hg1, hloss, ho, hpeq, hres, hsc2, hsf, hzd0, hzz]
  · rcases hpe with ⟨hp, hpl⟩ | hp
    · linarith only [hDeq, hP, hSeq, hVeq, ha, hcf, hdeq, hdl, hep0, hg1, hloss, ho, hp, hpeq, hsc2, hsf, hzd0, hzz]
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · have h_rd : (4 : ℤ) * (-2 * g1 + 4 * x + loss - k - zz - 2 * zd - 2 * a - 2 * sc + 4 * Vv) ≤ (4 : ℤ) * (0) + (3) := by linarith only [hDeq, hSeq, hVeq, ha, hcf, hdeq, hloss, hmcap, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzd0]
        clear * - h_rd; omega
      · have h_rd : (8 : ℤ) * (-2 * g1 + 4 * x + loss - k - zz - 2 * zd - 2 * a - 2 * sc + 4 * Vv) ≤ (8 : ℤ) * (0) + (7) := by linarith only [hDeq, hSeq, hVeq, ha, hcf, hdeq, hep0, hh, hloss, hmcap, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzd0]
        clear * - h_rd; omega
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases hyy with hyy | hyy
          · rcases hep with hep | hep
            · clear * - hDeq hSeq hVeq hcf hcr1 hdeq hep hff hloss hmp ho hp hpb1 hpb2 hpeq hres hsc2 hsf hwr hyy hzd0 hzz; omega
            · linarith only [hDeq, hSeq, hVeq, ha, hcr1, hdeq, hdl, hep, hh, hp, hpb1, hsc2, hsf, hwr, hzd0, hzz]
          · linarith only [hDeq, hSeq, hVeq, ha, hcr1, hdeq, hep0, hff, hloss, ho, hp, hpb1, hpeq, hres, hsc2, hsf, hwr, hyy, hzd0, hzz]
        · linarith only [hDeq, hSeq, hVeq, hcr1, hdeq, hdl, hep0, hg1, hloss, hmcap, ho, hp, hpeq, hsf, hyd, hzd0, hzz]
        · linarith only [hDeq, hSeq, hVeq, ha, hcf, hcr1, hcr2, hdeq, hdl, hep0, hg1, hh, hloss, hmp, ho, hp, hpb2, hpeq, hsf, hwr, hyd, hzd0, hzz]
private theorem logTight6413_high_near_second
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
    (hres : 0 ≤ a + zz + 4 * sc) (hg1 : 32 ≤ g1) (hzd0 : zd = 0) (hzz : zz = 1) :
    -8 * x + loss - k - 3 * zz - 2 * yd + 2 * wp ≤ 0 := by
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
  · linarith only [hDeq, hP, hcf, hdl, hep0, hm, ho, hsc2, hsf, hyd, hzz]
  · rcases hpe with ⟨hp, hpl⟩ | hp
    · linarith only [hDeq, hP, hcf, hdl, hep0, hmcap, ho, hp, hsc2, hsf, hyd, hzz]
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · linarith only [hDeq, hSeq, ha, hcf, hg1, hloss, hmcap, hmp, ho, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hyd, hzz]
      · linarith only [hDeq, hP, ha, hcf, hdl, hep0, hg1, hh, hloss, hmp, ho, hp, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzz]
      · linarith only [hDeq, hP, ha, hcf, hdl, hep0, hg1, hh, hloss, hmp, ho, hp, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzz]
private theorem logTight6413_exception_away_plus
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
    (hres : 0 ≤ a + zz + 4 * sc) (hg1 : g1 = 0) (hzz : zz = 0) :
    2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc ≤ 0 := by
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
  · have h_rd : (4 : ℤ) * (2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc) ≤ (4 : ℤ) * (0) + (3) := by linarith only [hDeq, hP, hSeq, ha, hcf, hdeq, hff, hg1, hh, hloss, hpeq, hsc2, hsf, hyy1, hzz]
    clear * - h_rd; omega
  · rcases hpe with ⟨hp, hpl⟩ | hp
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · have h_rd : (8 : ℤ) * (2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc) ≤ (8 : ℤ) * (0) + (7) := by linarith only [hDeq, hP, hSeq, ha, hcf, hdeq, hff, hg1, hh, hloss, hmcap, hmp, hpb2, hpeq, hsc2, hsf, hwr, hyy1, hzz]
        clear * - h_rd; omega
      · have h_rd : (4 : ℤ) * (2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc) ≤ (4 : ℤ) * (0) + (3) := by linarith only [hDeq, hP, hSeq, hcf, hdeq, hep0, hg1, hh, hloss, hmcap, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hzz]
        clear * - h_rd; omega
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · have h_rd : (4 : ℤ) * (2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc) ≤ (4 : ℤ) * (0) + (3) := by linarith only [hDeq, hSeq, hcr1, hdeq, hep0, hg1, hloss, hmcap, hp, hpeq, hsc2, hsf, hwr, hzd, hzz]
          clear * - h_rd; omega
        · rcases hyy with hyy | hyy
          · linarith only [hDeq, hSeq, ha, hcr1, hdeq, hep0, hff, hg1, hh, hp, hpl, hsc2, hsf, hyd, hyy, hzz]
          · rcases hep with hep | hep
            · clear * - hDeq hP hSeq hcf hdeq hep hff hg1 hh hloss hpb1 hpeq hpl hsc1 hsc2 hsf hyy hzz; omega
            · linarith only [hDeq, hP, hSeq, ha, hcf, hdeq, hep, hff, hg1, hh, hmp, hp, hpb2, hsc2, hsf, hwr, hyy, hzz]
        · have h_rd : (6 : ℤ) * (2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc) ≤ (6 : ℤ) * (0) + (5) := by linarith only [hDeq, hP, hSeq, hcf, hcr2, hdeq, hep0, hg1, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hzd, hzz]
          clear * - h_rd; omega
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · linarith only [hDeq, hSeq, ha, hcf, hdeq, hg1, hloss, hmcap, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
      · linarith only [hDeq, hSeq, ha, hcf, hdeq, hep0, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hsc1, hsc2, hsf, hwr, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · have h_rd : (9 : ℤ) * (2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc) ≤ (9 : ℤ) * (0) + (8) := by linarith only [hDeq, hSeq, ha, hcf, hcr1, hdeq, hep0, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzd, hzz]
          clear * - h_rd; omega
        · rcases hyy with hyy | hyy
          · linarith only [hDeq, hSeq, ha, hcf, hcr1, hdeq, hep0, hff, hg1, hh, hloss, hmcap, hmp, hp, hpb2, hpeq, hsf, hwr, hyd, hyy]
          · rcases hep with hep | hep
            · clear * - hDeq hSeq hcf hdeq hep hff hg1 hh hloss hmp ho hp hpb1 hpb2 hpeq hsc1 hsf hwr hyy hzz; omega
            · have h_rd : (2 : ℤ) * (2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc) ≤ (2 : ℤ) * (0) + (1) := by linarith only [hDeq, hP, hSeq, ha, hcf, hdeq, hep, hff, hg1, hh, hmp, hp, hpb2, hsc2, hsf, hwr, hyy, hzz]
              clear * - h_rd; omega
        · have h_rd : (9 : ℤ) * (2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc) ≤ (9 : ℤ) * (0) + (8) := by linarith only [hDeq, hSeq, ha, hcf, hcr2, hdeq, hep0, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzd, hzz]
          clear * - h_rd; omega
private theorem logTight6413_exception_away_minus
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
    (hres : 0 ≤ a + zz + 4 * sc) (hg1 : g1 = 0) (hzz : zz = 0) :
    2 * g1 - 4 * x + loss - k - zz - 6 * kr + 2 * sc ≤ 0 := by
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  have h_rd : (2 : ℤ) * (2 * g1 - 4 * x + loss - k - zz - 6 * kr + 2 * sc) ≤ (2 : ℤ) * (0) + (1) := by linarith only [hDeq, hP, hSeq, hcf, hdeq, hdl, hep0, hg1, hloss, hm, ho, hpeq, hsf, hzz]
  clear * - h_rd; omega
private theorem logTight6413_exception_near_first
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
    (hres : 0 ≤ a + zz + 4 * sc) (hg1 : 32 ≤ g1) (hzd0 : zd = 0) (hzz : zz = 1) :
    -2 * g1 + 4 * x + loss - k - zz - 2 * zd - 2 * a - 2 * sc + 4 * Vv ≤ 0 := by
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
  · linarith only [hDeq, hP, hSeq, hVeq, ha, hcf, hdeq, hg1, hloss, ho, hpeq, hres, hsc2, hsf, hzd0, hzz]
  · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
    · linarith only [hDeq, hSeq, hVeq, ha, hcf, hdeq, hdl, hep0, hmcap, hmp, hpb2, hsc2, hsf, hwr, hzd0]
    · linarith only [hDeq, hSeq, hVeq, ha, hcf, hdeq, hdl, hep0, hh, hmcap, hmp, hpb2, hsc2, hsf, hwr, hzd0]
    · linarith only [hDeq, hSeq, hVeq, ha, hcf, hdeq, hdl, hep0, hh, hmcap, hmp, hpb2, hsc2, hsf, hwr, hzd0]
private theorem logTight6413_exception_near_second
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
    (hres : 0 ≤ a + zz + 4 * sc) (hg1 : 32 ≤ g1) (hzd0 : zd = 0) (hzz : zz = 1) :
    -8 * x + loss - k - 3 * zz - 2 * yd + 2 * wp ≤ 0 := by
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
  · linarith only [hDeq, hP, hcf, hdl, hep0, hm, ho, hsc2, hsf, hyd, hzz]
  · rcases hpe with ⟨hp, hpl⟩ | hp
    · linarith only [hDeq, hP, ha, hcf, hdl, hep0, hff, hh, hmcap, hp, hsc2, hsf, hyd, hyy1, hzz]
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · linarith only [hDeq, hSeq, ha, hcf, hg1, hloss, hmcap, hmp, ho, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hyd, hzz]
      · linarith only [hDeq, hP, ha, hcf, hdl, hep0, hg1, hh, hloss, hmp, ho, hp, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzz]
      · linarith only [hDeq, hP, ha, hcf, hdl, hep0, hg1, hh, hloss, hmp, ho, hp, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzz]
private theorem logTight6413_three_away_plus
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
    (hres : 18 ≤ a + zz + 4 * sc) (hg1 : g1 = 0) (hzz : zz = 0) :
    2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc ≤ -6 := by
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
  · rcases hpe with ⟨hp, hpl⟩ | hp
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · linarith only [hDeq, hSeq, ha, hcf, hdeq, hff, hg1, hh, hloss, hm, hmcap, hmp, hpb2, hpeq, hsf, hwp, hwr, hyy1, hzz]
      · linarith only [hDeq, hSeq, ha, hcf, hdeq, hep0, hff, hg1, hh, hloss, hm, hmp, hpb2, hpeq, hsf, hwp, hwr, hyy1, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · linarith only [hDeq, hSeq, ha, hcr1, hdeq, hep0, hg1, hloss, hm, hmcap, hpeq, hpl, hsf, hwr, hzd, hzz]
        · rcases hyy with hyy | hyy
          · linarith only [hDeq, hSeq, ha, hcr1, hdeq, hep0, hff, hg1, hh, hloss, hm, hpeq, hpl, hsf, hyd, hyy, hzz]
          · rcases hep with hep | hep
            · clear * - hDeq hSeq ha hdeq hff hg1 hh hloss hpeq hsc2 hsf hwp hyy hzz; omega
            · have h_rd : (2 : ℤ) * (2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc) ≤ (2 : ℤ) * (-6) + (1) := by linarith only [hDeq, hSeq, ha, hcf, hcr1, hdeq, hep, hff, hh, hloss, hm, hmp, hpb2, hpeq, hsf, hwr, hyd, hyy, hzz]
              clear * - h_rd; omega
        · linarith only [hDeq, hSeq, ha, hcr2, hdeq, hep0, hg1, hloss, hm, hmcap, hpeq, hpl, hsf, hwr, hzd, hzz]
    · linarith only [hDeq, hSeq, ha, hdeq, hff, hg1, hh, hloss, hmcap, hp, hpeq, hsc1, hsf, hwp, hyy1, hzz]
  · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
    · linarith only [hDeq, hSeq, ha, hcf, hdeq, hff, hg1, hh, hloss, hmcap, hmp, hpb2, hpeq, hsc1, hsf, hwp, hwr, hyy1, hzz]
    · linarith only [hDeq, hSeq, ha, hcf, hdeq, hep0, hff, hg1, hh, hloss, hmcap, hmp, hpb2, hpeq, hsc1, hsf, hwp, hwr, hyy1, hzz]
    · linarith only [hDeq, hSeq, ha, hcf, hdeq, hep0, hff, hg1, hh, hloss, hmcap, hmp, hpb2, hpeq, hsc1, hsf, hwp, hwr, hyy1, hzz]
private theorem logTight6413_three_away_minus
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
    (hres : 18 ≤ a + zz + 4 * sc) (hg1 : g1 = 0) (hzz : zz = 0) :
    2 * g1 - 4 * x + loss - k - zz - 6 * kr + 2 * sc ≤ -6 := by
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
  · rcases hpe with ⟨hp, hpl⟩ | hp
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · have h_rd : (2 : ℤ) * (2 * g1 - 4 * x + loss - k - zz - 6 * kr + 2 * sc) ≤ (2 : ℤ) * (-6) + (1) := by linarith only [hDeq, hSeq, hcr1, hdeq, hdl, hep0, hg1, hloss, hm, hmcap, hpeq, hsf, hwr, hzd, hzz]
          clear * - h_rd; omega
        · rcases hyy with hyy | hyy
          · rcases hep with hep | hep
            · clear * - hDeq hSeq ha hdeq hdl hep hff hg1 hloss hm hp hpb1 hpeq hsf hwp hyy hzz; omega
            · linarith only [hDeq, hSeq, ha, hcr1, hdeq, hdl, hep, hff, hg1, hh, hloss, hm, hpeq, hsf, hyd, hyy, hzz]
          · rcases hep with hep | hep
            · clear * - hDeq hSeq ha hdeq hdl hep hff hg1 hloss hm hmcap hpb1 hpeq hsf hwp hyy hzz; omega
            · clear * - hDeq hSeq ha hdeq hdl hep hff hg1 hloss hm hp hpb1 hpeq hsf hwp hyy hzz; omega
        · have h_rd : (2 : ℤ) * (2 * g1 - 4 * x + loss - k - zz - 6 * kr + 2 * sc) ≤ (2 : ℤ) * (-6) + (1) := by linarith only [hDeq, hSeq, hcr2, hdeq, hdl, hep0, hg1, hloss, hm, hmcap, hpeq, hsf, hwr, hzd, hzz]
          clear * - h_rd; omega
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · have h_rd : (2 : ℤ) * (2 * g1 - 4 * x + loss - k - zz - 6 * kr + 2 * sc) ≤ (2 : ℤ) * (-6) + (1) := by linarith only [hDeq, hSeq, hcr1, hdeq, hdl, hep0, hg1, hloss, hm, hmcap, hpeq, hsf, hwr, hzd, hzz]
          clear * - h_rd; omega
        · rcases hyy with hyy | hyy
          · rcases hep with hep | hep
            · clear * - hDeq hSeq ha hdeq hdl hep hff hg1 hh hloss hm hpeq hsf hwp hyy hzz; omega
            · linarith only [hDeq, hSeq, ha, hcr1, hdeq, hdl, hep, hff, hg1, hh, hloss, hm, hpeq, hsf, hyd, hyy, hzz]
          · rcases hep with hep | hep
            · clear * - hDeq hSeq ha hdeq hdl hep hff hg1 hh hloss hm hpeq hsf hwp hyy hzz; omega
            · clear * - hDeq hSeq ha hdeq hdl hep hff hg1 hloss hm ho hpb2 hpeq hsf hwp hwr hyy hzz; omega
        · have h_rd : (2 : ℤ) * (2 * g1 - 4 * x + loss - k - zz - 6 * kr + 2 * sc) ≤ (2 : ℤ) * (-6) + (1) := by linarith only [hDeq, hSeq, hcr2, hdeq, hdl, hep0, hg1, hloss, hm, hmcap, hpeq, hsf, hwr, hzd, hzz]
          clear * - h_rd; omega
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · have h_rd : (2 : ℤ) * (2 * g1 - 4 * x + loss - k - zz - 6 * kr + 2 * sc) ≤ (2 : ℤ) * (-6) + (1) := by linarith only [hDeq, hSeq, hcr1, hdeq, hdl, hep0, hg1, hloss, hm, hmcap, hpeq, hsf, hwr, hzd, hzz]
          clear * - h_rd; omega
        · rcases hyy with hyy | hyy
          · rcases hep with hep | hep
            · clear * - hDeq hSeq ha hdeq hdl hep hff hg1 hh hloss hm hpeq hsf hwp hyy hzz; omega
            · linarith only [hDeq, hSeq, ha, hcr1, hdeq, hdl, hep, hff, hg1, hh, hloss, hm, hpeq, hsf, hyd, hyy, hzz]
          · rcases hep with hep | hep
            · clear * - hDeq hSeq ha hdeq hdl hep hff hg1 hh hloss hm hpeq hsf hwp hyy hzz; omega
            · clear * - hDeq hSeq ha hdeq hdl hep hff hg1 hh hloss hm hpeq hsf hwp hyy hzz; omega
        · have h_rd : (2 : ℤ) * (2 * g1 - 4 * x + loss - k - zz - 6 * kr + 2 * sc) ≤ (2 : ℤ) * (-6) + (1) := by linarith only [hDeq, hSeq, hcr2, hdeq, hdl, hep0, hg1, hloss, hm, hmcap, hpeq, hsf, hwr, hzd, hzz]
          clear * - h_rd; omega
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · linarith only [hDeq, hSeq, ha, hdeq, hep1, hff, hh, hloss, hm, hp, hpb1, hpeq, hres, hsf, hwp, hyy1, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · linarith only [hDeq, hSeq, ha, hcr1, hdeq, hloss, hm, hmcap, hp, hpeq, hres, hsf, hwr, hzd, hzz]
        · rcases hyy with hyy | hyy
          · rcases hep with hep | hep
            · clear * - hDeq hSeq ha hdeq hdl hep hg1 hloss hm ho hp hpeq hsf hwp hwr hzz; omega
            · linarith only [hDeq, hSeq, ha, hcr1, hdeq, hdl, hep, hff, hg1, hh, hloss, hm, hpeq, hsf, hyd, hyy, hzz]
          · rcases hep with hep | hep
            · clear * - hDeq hSeq ha hdeq hdl hep hg1 hloss hm ho hp hpeq hsf hwp hwr hzz; omega
            · clear * - hDeq hSeq hdeq hdl hep hff hg1 hloss hm ho hp hpb2 hpeq hsf hwp hyy hzz; omega
        · linarith only [hDeq, hSeq, ha, hcr2, hdeq, hloss, hm, hmcap, hp, hpeq, hres, hsf, hwr, hzd, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · linarith only [hDeq, hSeq, ha, hcr1, hdeq, hloss, hm, hmcap, hp, hpeq, hres, hsf, hwr, hzd, hzz]
        · rcases hyy with hyy | hyy
          · rcases hep with hep | hep
            · clear * - hDeq hSeq ha hdeq hdl hep hg1 hloss hm ho hp hpeq hsf hwp hwr hzz; omega
            · linarith only [hDeq, hSeq, ha, hcr1, hdeq, hdl, hep, hff, hg1, hh, hloss, hm, hpeq, hsf, hyd, hyy, hzz]
          · rcases hep with hep | hep
            · clear * - hDeq hSeq ha hdeq hdl hep hg1 hloss hm ho hp hpeq hsf hwp hwr hzz; omega
            · clear * - hDeq hSeq ha hdeq hdl hep hff hg1 hh hloss hm hpeq hsf hwp hyy hzz; omega
        · linarith only [hDeq, hSeq, ha, hcr2, hdeq, hloss, hm, hmcap, hp, hpeq, hres, hsf, hwr, hzd, hzz]
  · have h_rd : (6 : ℤ) * (2 * g1 - 4 * x + loss - k - zz - 6 * kr + 2 * sc) ≤ (6 : ℤ) * (-6) + (5) := by linarith only [hDeq, hSeq, ha, hdeq, hdl, hep0, hff, hg1, hh, hloss, hmcap, hpeq, hsc1, hsf, hwp, hyy1, hzz]
    clear * - h_rd; omega
private theorem logTight6413_three_near_first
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
    (hres : 18 ≤ a + zz + 4 * sc) (hg1 : 32 ≤ g1) (hzd0 : zd = 0) (hzz : zz = 1) :
    -2 * g1 + 4 * x + loss - k - zz - 2 * zd - 2 * a - 2 * sc + 4 * Vv ≤ -6 := by
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
  · linarith only [hDeq, hP, hSeq, hVeq, ha, hcf, hdeq, hff, hg1, hh, hloss, hpeq, hres, hsc2, hsf, hyy1, hzd0, hzz]
  · rcases hpe with ⟨hp, hpl⟩ | hp
    · linarith only [hDeq, hP, hSeq, hVeq, ha, hcf, hdeq, hdl, hep0, hff, hg1, hh, hloss, hp, hpeq, hsc2, hsf, hyy1, hzd0, hzz]
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · linarith only [hDeq, hSeq, hVeq, ha, hcf, hdeq, hloss, hmcap, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzd0]
      · linarith only [hDeq, hSeq, hVeq, ha, hcf, hdeq, hep0, hh, hloss, hmcap, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzd0]
      · linarith only [hDeq, hSeq, hVeq, ha, hcf, hdeq, hep0, hh, hloss, hmcap, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzd0]
private theorem logTight6413_three_near_second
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
    (hres : 18 ≤ a + zz + 4 * sc) (hg1 : 32 ≤ g1) (hzd0 : zd = 0) (hzz : zz = 1) :
    -8 * x + loss - k - 3 * zz - 2 * yd + 2 * wp ≤ -6 := by
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
  · linarith only [hDeq, hP, hSeq, ha, hcf, hff, hh, hloss, hpeq, hres, hsc2, hsf, hyd, hyy1, hzz]
  · rcases hpe with ⟨hp, hpl⟩ | hp
    · have h_rd : (6 : ℤ) * (-8 * x + loss - k - 3 * zz - 2 * yd + 2 * wp) ≤ (6 : ℤ) * (-6) + (5) := by linarith only [hDeq, hP, hSeq, ha, hcf, hdl, hep0, hff, hh, hloss, hp, hpeq, hres, hsc2, hsf, hyd, hyy1, hzz]
      clear * - h_rd; omega
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · linarith only [hDeq, hSeq, ha, hcf, hff, hg1, hh, hloss, hmcap, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hyd, hyy1, hzz]
      · linarith only [hDeq, hP, ha, hcf, hdl, hep0, hff, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hyd, hyy1, hzz]
      · linarith only [hDeq, hP, ha, hcf, hdl, hep0, hff, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hyd, hyy1, hzz]
private theorem logTight6413_one_away_plus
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
    (hres : -10 ≤ a + zz + 4 * sc) (hg1 : g1 = 0) (hzz : zz = 0) :
    2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc ≤ 4 := by
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
  · rcases hpe with ⟨hp, hpl⟩ | hp
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · have h_rd : (2 : ℤ) * (2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc) ≤ (2 : ℤ) * (4) + (1) := by linarith only [hDeq, hSeq, hcf, hcr1, hdeq, hg1, hloss, hm, hmcap, hmp, hpb2, hpeq, hsf, hwr, hzd, hzz]
          clear * - h_rd; omega
        · rcases hyy with hyy | hyy
          · have h_rd : (4 : ℤ) * (2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc) ≤ (4 : ℤ) * (4) + (3) := by linarith only [hDeq, hP, hSeq, hcf, hdeq, hep0, hff, hg1, hh, hloss, hm, hmcap, hmp, hpb2, hpeq, hpl, hsf, hwr, hyy, hzz]
            clear * - h_rd; omega
          · rcases hep with hep | hep
            · clear * - hDeq hP hSeq hcf hdeq hep hff hg1 hloss hm hp hpb1 hpeq hpl hsc2 hsf hyy hzz; omega
            · have h_rd : (2 : ℤ) * (2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc) ≤ (2 : ℤ) * (4) + (1) := by linarith only [hDeq, hP, hSeq, hcf, hdeq, hep, hff, hg1, hh, hloss, hm, hmp, hp, hpb2, hpeq, hpl, hsf, hwr, hyy, hzz]
              clear * - h_rd; omega
        · have h_rd : (2 : ℤ) * (2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc) ≤ (2 : ℤ) * (4) + (1) := by linarith only [hDeq, hSeq, hcf, hcr2, hdeq, hg1, hloss, hm, hmcap, hmp, hpb2, hpeq, hsf, hwr, hzd, hzz]
          clear * - h_rd; omega
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · have h_rd : (2 : ℤ) * (2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc) ≤ (2 : ℤ) * (4) + (1) := by linarith only [hDeq, hSeq, hcf, hcr1, hdeq, hep0, hg1, hh, hloss, hm, hmcap, hmp, hpb2, hpeq, hsf, hwr, hzd, hzz]
          clear * - h_rd; omega
        · rcases hyy with hyy | hyy
          · have h_rd : (6 : ℤ) * (2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc) ≤ (6 : ℤ) * (4) + (5) := by linarith only [hDeq, hP, hSeq, hcf, hdeq, hep0, hff, hg1, hh, hloss, hm, hpeq, hpl, hsc2, hsf, hyy, hzz]
            clear * - h_rd; omega
          · rcases hep with hep | hep
            · clear * - hDeq hSeq hdeq hg1 hloss ho hpeq hsc2 hsf hwp hzz; omega
            · have h_rd : (4 : ℤ) * (2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc) ≤ (4 : ℤ) * (4) + (3) := by linarith only [hDeq, hP, hSeq, ha, hcf, hdeq, hep, hff, hg1, hh, hloss, hm, hmp, hpb2, hpeq, hsf, hwr, hyy, hzz]
              clear * - h_rd; omega
        · have h_rd : (2 : ℤ) * (2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc) ≤ (2 : ℤ) * (4) + (1) := by linarith only [hDeq, hSeq, hcf, hcr2, hdeq, hep0, hg1, hh, hloss, hm, hmcap, hmp, hpb2, hpeq, hsf, hwr, hzd, hzz]
          clear * - h_rd; omega
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · have h_rd : (2 : ℤ) * (2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc) ≤ (2 : ℤ) * (4) + (1) := by linarith only [hDeq, hSeq, hcr1, hdeq, hg1, hloss, hm, hmcap, hpeq, hsc2, hsf, hwr, hzd, hzz]
          clear * - h_rd; omega
        · rcases hyy with hyy | hyy
          · have h_rd : (6 : ℤ) * (2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc) ≤ (6 : ℤ) * (4) + (5) := by linarith only [hDeq, hP, hSeq, hcf, hdeq, hep0, hff, hg1, hh, hloss, hm, hpeq, hpl, hsc2, hsf, hyy, hzz]
            clear * - h_rd; omega
          · rcases hep with hep | hep
            · clear * - hDeq hSeq hdeq hg1 hloss ho hpeq hsc2 hsf hwp hzz; omega
            · have h_rd : (6 : ℤ) * (2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc) ≤ (6 : ℤ) * (4) + (5) := by linarith only [hDeq, hP, hSeq, hcf, hdeq, hep, hff, hg1, hh, hloss, hm, hpeq, hpl, hsc2, hsf, hyy, hzz]
              clear * - h_rd; omega
        · have h_rd : (2 : ℤ) * (2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc) ≤ (2 : ℤ) * (4) + (1) := by linarith only [hDeq, hSeq, hcr2, hdeq, hg1, hloss, hm, hmcap, hpeq, hsc2, hsf, hwr, hzd, hzz]
          clear * - h_rd; omega
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · have h_rd : (2 : ℤ) * (2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc) ≤ (2 : ℤ) * (4) + (1) := by linarith only [hDeq, hSeq, hcf, hcr1, hdeq, hg1, hloss, hm, hmcap, hmp, hpb2, hpeq, hsf, hwr, hzd, hzz]
          clear * - h_rd; omega
        · rcases hyy with hyy | hyy
          · have h_rd : (6 : ℤ) * (2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc) ≤ (6 : ℤ) * (4) + (5) := by linarith only [hDeq, hP, hSeq, hcf, hdeq, hff, hg1, hh, hloss, hmcap, hmp, hp, hpb2, hpeq, hsc1, hsf, hwr, hyy, hzz]
            clear * - h_rd; omega
          · rcases hep with hep | hep
            · clear * - hDeq hP hSeq hcf hdeq hep hff hg1 hloss hmcap hp hpb1 hpeq hsc1 hsc2 hsf hyy hzz; omega
            · clear * - hDeq hP hSeq hcf hdeq hep hff hg1 hloss hmcap hp hpb1 hpeq hsc1 hsc2 hsf hyy hzz; omega
        · have h_rd : (2 : ℤ) * (2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc) ≤ (2 : ℤ) * (4) + (1) := by linarith only [hDeq, hSeq, hcf, hcr2, hdeq, hg1, hloss, hm, hmcap, hmp, hpb2, hpeq, hsf, hwr, hzd, hzz]
          clear * - h_rd; omega
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · have h_rd : (2 : ℤ) * (2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc) ≤ (2 : ℤ) * (4) + (1) := by linarith only [hDeq, hSeq, hcf, hcr1, hdeq, hep0, hg1, hh, hloss, hm, hmcap, hmp, hpb2, hpeq, hsf, hwr, hzd, hzz]
          clear * - h_rd; omega
        · rcases hyy with hyy | hyy
          · have h_rd : (6 : ℤ) * (2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc) ≤ (6 : ℤ) * (4) + (5) := by linarith only [hDeq, hP, hSeq, hcf, hdeq, hep0, hff, hg, hg1, hh, hloss, hp, hpb1, hpeq, hsc1, hsf, hwr, hyy, hzz]
            clear * - h_rd; omega
          · rcases hep with hep | hep
            · clear * - hDeq hSeq hdeq hg1 hloss ho hpeq hsc2 hsf hwp hzz; omega
            · have h_rd : (4 : ℤ) * (2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc) ≤ (4 : ℤ) * (4) + (3) := by linarith only [hDeq, hP, hSeq, ha, hcf, hdeq, hep, hff, hg1, hh, hloss, hmp, hp, hpb1, hpb2, hpeq, hsf, hwr, hyy, hzz]
              clear * - h_rd; omega
        · have h_rd : (2 : ℤ) * (2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc) ≤ (2 : ℤ) * (4) + (1) := by linarith only [hDeq, hSeq, hcf, hcr2, hdeq, hep0, hg1, hh, hloss, hm, hmcap, hmp, hpb2, hpeq, hsf, hwr, hzd, hzz]
          clear * - h_rd; omega
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · have h_rd : (2 : ℤ) * (2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc) ≤ (2 : ℤ) * (4) + (1) := by linarith only [hDeq, hSeq, hcr1, hdeq, hg1, hloss, hm, hmcap, hpeq, hsc2, hsf, hwr, hzd, hzz]
          clear * - h_rd; omega
        · rcases hyy with hyy | hyy
          · have h_rd : (6 : ℤ) * (2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc) ≤ (6 : ℤ) * (4) + (5) := by linarith only [hDeq, hP, hSeq, hcf, hdeq, hep0, hff, hg, hg1, hh, hloss, hp, hpb1, hpeq, hsc1, hsf, hwr, hyy, hzz]
            clear * - h_rd; omega
          · rcases hep with hep | hep
            · clear * - hDeq hSeq hdeq hg1 hloss ho hpeq hsc2 hsf hwp hzz; omega
            · clear * - hDeq hSeq hdeq hg1 hloss ho hpeq hsc2 hsf hwp hzz; omega
        · have h_rd : (2 : ℤ) * (2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc) ≤ (2 : ℤ) * (4) + (1) := by linarith only [hDeq, hSeq, hcr2, hdeq, hg1, hloss, hm, hmcap, hpeq, hsc2, hsf, hwr, hzd, hzz]
          clear * - h_rd; omega
  · rcases hpe with ⟨hp, hpl⟩ | hp
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · have h_rd : (2 : ℤ) * (2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc) ≤ (2 : ℤ) * (4) + (1) := by linarith only [hDeq, hSeq, hcf, hcr1, hdeq, hg1, hloss, hm, hmcap, hmp, hpb2, hpeq, hsf, hwr, hzd, hzz]
          clear * - h_rd; omega
        · rcases hyy with hyy | hyy
          · have h_rd : (4 : ℤ) * (2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc) ≤ (4 : ℤ) * (4) + (3) := by linarith only [hDeq, hP, hSeq, hcf, hdeq, hep0, hff, hg1, hh, hloss, hm, hmcap, hmp, hpb2, hpeq, hpl, hsf, hwr, hyy, hzz]
            clear * - h_rd; omega
          · rcases hep with hep | hep
            · clear * - hDeq hP hSeq hcf hdeq hep hff hg1 hloss hp hpb1 hpeq hpl hsc1 hsc2 hsf hyy hzz; omega
            · linarith only [hDeq, hP, hSeq, ha, hcf, hdeq, hep, hff, hg1, hloss, hmp, hp, hpb1, hpb2, hpeq, hsc1, hsf, hwr, hyy, hzz]
        · have h_rd : (2 : ℤ) * (2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc) ≤ (2 : ℤ) * (4) + (1) := by linarith only [hDeq, hSeq, hcf, hcr2, hdeq, hg1, hloss, hm, hmcap, hmp, hpb2, hpeq, hsf, hwr, hzd, hzz]
          clear * - h_rd; omega
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · have h_rd : (6 : ℤ) * (2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc) ≤ (6 : ℤ) * (4) + (5) := by linarith only [hDeq, hSeq, hcf, hcr1, hdeq, hep0, hg1, hh, hloss, hmcap, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzd, hzz]
          clear * - h_rd; omega
        · rcases hyy with hyy | hyy
          · have h_rd : (2 : ℤ) * (2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc) ≤ (2 : ℤ) * (4) + (1) := by linarith only [hDeq, hP, hSeq, hcf, hdeq, hep0, hff, hg1, hh, hloss, hm, hmp, hpb2, hpeq, hpl, hsf, hwr, hyy, hzz]
            clear * - h_rd; omega
          · rcases hep with hep | hep
            · clear * - hDeq hP hSeq hcf hdeq hep hff hg1 hh hloss hpb1 hpeq hpl hsc1 hsc2 hsf hyy hzz; omega
            · linarith only [hDeq, hP, hSeq, ha, hcf, hdeq, hep, hff, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hsc1, hsf, hwr, hyy, hzz]
        · have h_rd : (6 : ℤ) * (2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc) ≤ (6 : ℤ) * (4) + (5) := by linarith only [hDeq, hSeq, hcf, hcr2, hdeq, hep0, hg1, hh, hloss, hmcap, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzd, hzz]
          clear * - h_rd; omega
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · have h_rd : (4 : ℤ) * (2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc) ≤ (4 : ℤ) * (4) + (3) := by linarith only [hDeq, hSeq, hcr1, hdeq, hep0, hg1, hloss, hmcap, hp, hpeq, hsc2, hsf, hwr, hzd, hzz]
          clear * - h_rd; omega
        · rcases hyy with hyy | hyy
          · have h_rd : (3 : ℤ) * (2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc) ≤ (3 : ℤ) * (4) + (2) := by linarith only [hDeq, hP, hSeq, hcf, hdeq, hep0, hff, hg1, hh, hloss, hm, hp, hpeq, hpl, hsc2, hsf, hyy, hzz]
            clear * - h_rd; omega
          · rcases hep with hep | hep
            · clear * - hDeq hP hSeq hcf hdeq hep hff hg1 hh hloss hpb1 hpeq hpl hsc1 hsc2 hsf hyy hzz; omega
            · have h_rd : (3 : ℤ) * (2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc) ≤ (3 : ℤ) * (4) + (2) := by linarith only [hDeq, hP, hSeq, hcf, hdeq, hep, hff, hg1, hh, hloss, hp, hpeq, hpl, hsc1, hsc2, hsf, hyy, hzz]
              clear * - h_rd; omega
        · have h_rd : (4 : ℤ) * (2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc) ≤ (4 : ℤ) * (4) + (3) := by linarith only [hDeq, hSeq, hcr2, hdeq, hep0, hg1, hloss, hmcap, hp, hpeq, hsc2, hsf, hwr, hzd, hzz]
          clear * - h_rd; omega
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · have h_rd : (2 : ℤ) * (2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc) ≤ (2 : ℤ) * (4) + (1) := by linarith only [hDeq, hSeq, hcf, hcr1, hdeq, hg1, hloss, hm, hmcap, hmp, hpb2, hpeq, hsf, hwr, hzd, hzz]
          clear * - h_rd; omega
        · rcases hyy with hyy | hyy
          · have h_rd : (4 : ℤ) * (2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc) ≤ (4 : ℤ) * (4) + (3) := by linarith only [hDeq, hP, hSeq, ha, hcf, hdeq, hff, hg1, hh, hloss, hmcap, hmp, hp, hpb2, hpeq, hsf, hwr, hyy, hzz]
            clear * - h_rd; omega
          · rcases hep with hep | hep
            · clear * - hDeq hSeq hcf hdeq hg1 hloss hmcap hmp ho hpb2 hpeq hsc2 hsf hwp hwr hzz; omega
            · clear * - hDeq hSeq hcf hdeq hg1 hloss hmcap hmp ho hpb2 hpeq hsc2 hsf hwp hwr hzz; omega
        · have h_rd : (2 : ℤ) * (2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc) ≤ (2 : ℤ) * (4) + (1) := by linarith only [hDeq, hSeq, hcf, hcr2, hdeq, hg1, hloss, hm, hmcap, hmp, hpb2, hpeq, hsf, hwr, hzd, hzz]
          clear * - h_rd; omega
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · have h_rd : (3 : ℤ) * (2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc) ≤ (3 : ℤ) * (4) + (2) := by linarith only [hDeq, hSeq, hcf, hcr1, hdeq, hep0, hg1, hh, hloss, hmcap, hmp, hpb2, hpeq, hsc1, hsf, hwr, hzd, hzz]
          clear * - h_rd; omega
        · rcases hyy with hyy | hyy
          · have h_rd : (4 : ℤ) * (2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc) ≤ (4 : ℤ) * (4) + (3) := by linarith only [hDeq, hP, hSeq, ha, hcf, hdeq, hep0, hff, hg1, hh, hloss, hmcap, hmp, hp, hpb2, hpeq, hsf, hwr, hyy, hzz]
            clear * - h_rd; omega
          · rcases hep with hep | hep
            · clear * - hDeq hSeq hcf hdeq hep hff hg1 hh hloss hmp ho hp hpb1 hpb2 hpeq hsc1 hsf hwr hyy hzz; omega
            · linarith only [hDeq, hSeq, ha, hcf, hdeq, hep, hg1, hh, hloss, hmp, hp, hpb1, hpb2, hpeq, hsc1, hsf, hwr, hzz]
        · have h_rd : (2 : ℤ) * (2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc) ≤ (2 : ℤ) * (4) + (1) := by linarith only [hDeq, hSeq, hcf, hcr2, hdeq, hep0, hg1, hh, hloss, hm, hmcap, hmp, hpb2, hpeq, hsf, hwr, hzd, hzz]
          clear * - h_rd; omega
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · have h_rd : (6 : ℤ) * (2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc) ≤ (6 : ℤ) * (4) + (5) := by linarith only [hDeq, hSeq, hcf, hcr1, hdeq, hep0, hg1, hh, hloss, hmcap, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzd, hzz]
          clear * - h_rd; omega
        · rcases hyy with hyy | hyy
          · rcases hep with hep | hep
            · clear * - hDeq hSeq hcf hdeq hep hg1 hh hloss hmp ho hpb1 hpb2 hpeq hsc2 hsf hwp hwr hzz; omega
            · have h_rd : (4 : ℤ) * (2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc) ≤ (4 : ℤ) * (4) + (3) := by linarith only [hDeq, hP, hSeq, ha, hcf, hdeq, hep, hff, hg1, hh, hloss, hmp, hp, hpb1, hpb2, hpeq, hsf, hwr, hyy, hzz]
              clear * - h_rd; omega
          · rcases hep with hep | hep
            · clear * - hDeq hSeq hcf hdeq hep hff hg1 hh hloss hmp ho hp hpb1 hpb2 hpeq hsc1 hsf hwr hyy hzz; omega
            · clear * - hDeq hSeq hcf hdeq hep hff hg1 hh hloss hmp ho hp hpb1 hpb2 hpeq hsc1 hsf hwr hyy hzz; omega
        · have h_rd : (6 : ℤ) * (2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc) ≤ (6 : ℤ) * (4) + (5) := by linarith only [hDeq, hSeq, hcf, hcr2, hdeq, hep0, hg1, hh, hloss, hmcap, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzd, hzz]
          clear * - h_rd; omega
private theorem logTight6413_one_away_minus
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
    (hres : -10 ≤ a + zz + 4 * sc) (hg1 : g1 = 0) (hzz : zz = 0) :
    2 * g1 - 4 * x + loss - k - zz - 6 * kr + 2 * sc ≤ 4 := by
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
  · rcases hpe with ⟨hp, hpl⟩ | hp
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · have h_rd : (2 : ℤ) * (2 * g1 - 4 * x + loss - k - zz - 6 * kr + 2 * sc) ≤ (2 : ℤ) * (4) + (1) := by linarith only [hDeq, hSeq, hcr1, hdeq, hdl, hep0, hg1, hloss, hm, hmcap, hpeq, hsf, hwr, hzd, hzz]
          clear * - h_rd; omega
        · rcases hyy with hyy | hyy
          · have h_rd : (8 : ℤ) * (2 * g1 - 4 * x + loss - k - zz - 6 * kr + 2 * sc) ≤ (8 : ℤ) * (4) + (7) := by linarith only [hDeq, hP, hSeq, ha, hcf, hdeq, hdl, hep0, hff, hg1, hloss, hm, hmcap, hpb1, hpeq, hsf, hyy, hzz]
            clear * - h_rd; omega
          · rcases hep with hep | hep
            · clear * - hDeq hSeq hdeq hdl hep hg1 hloss hm ho hpeq hsf hwp hzz; omega
            · linarith only [hDeq, hP, hSeq, ha, hcf, hdeq, hdl, hep, hff, hg1, hh, hloss, hm, hpeq, hsf, hyy, hzz]
        · have h_rd : (2 : ℤ) * (2 * g1 - 4 * x + loss - k - zz - 6 * kr + 2 * sc) ≤ (2 : ℤ) * (4) + (1) := by linarith only [hDeq, hSeq, hcr2, hdeq, hdl, hep0, hg1, hloss, hm, hmcap, hpeq, hsf, hwr, hzd, hzz]
          clear * - h_rd; omega
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · have h_rd : (2 : ℤ) * (2 * g1 - 4 * x + loss - k - zz - 6 * kr + 2 * sc) ≤ (2 : ℤ) * (4) + (1) := by linarith only [hDeq, hSeq, hcr1, hdeq, hdl, hep0, hg1, hh, hloss, hm, hpb1, hpeq, hsf, hwr, hzd, hzz]
          clear * - h_rd; omega
        · rcases hyy with hyy | hyy
          · have h_rd : (4 : ℤ) * (2 * g1 - 4 * x + loss - k - zz - 6 * kr + 2 * sc) ≤ (4 : ℤ) * (4) + (3) := by linarith only [hDeq, hP, hSeq, ha, hcf, hdeq, hdl, hep0, hff, hg1, hh, hloss, hm, hpeq, hsf, hyy, hzz]
            clear * - h_rd; omega
          · rcases hep with hep | hep
            · clear * - hDeq hSeq hdeq hdl hep hg1 hloss hm ho hpeq hsf hwp hzz; omega
            · linarith only [hDeq, hP, hSeq, ha, hcf, hdeq, hdl, hep, hff, hg1, hh, hloss, hm, hpeq, hsf, hyy, hzz]
        · have h_rd : (2 : ℤ) * (2 * g1 - 4 * x + loss - k - zz - 6 * kr + 2 * sc) ≤ (2 : ℤ) * (4) + (1) := by linarith only [hDeq, hSeq, hcr2, hdeq, hdl, hep0, hg1, hh, hloss, hm, hpb1, hpeq, hsf, hwr, hzd, hzz]
          clear * - h_rd; omega
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · have h_rd : (2 : ℤ) * (2 * g1 - 4 * x + loss - k - zz - 6 * kr + 2 * sc) ≤ (2 : ℤ) * (4) + (1) := by linarith only [hDeq, hSeq, hcr1, hdeq, hdl, hep0, hg1, hh, hloss, hm, hpb1, hpeq, hsf, hwr, hzd, hzz]
          clear * - h_rd; omega
        · rcases hyy with hyy | hyy
          · have h_rd : (4 : ℤ) * (2 * g1 - 4 * x + loss - k - zz - 6 * kr + 2 * sc) ≤ (4 : ℤ) * (4) + (3) := by linarith only [hDeq, hP, hSeq, ha, hcf, hdeq, hdl, hep0, hff, hg1, hh, hloss, hm, hpeq, hsf, hyy, hzz]
            clear * - h_rd; omega
          · rcases hep with hep | hep
            · clear * - hDeq hSeq hdeq hdl hep hg1 hloss hm ho hpeq hsf hwp hzz; omega
            · linarith only [hDeq, hP, hSeq, ha, hcf, hdeq, hdl, hep, hff, hg1, hh, hloss, hm, hpeq, hsf, hyy, hzz]
        · have h_rd : (2 : ℤ) * (2 * g1 - 4 * x + loss - k - zz - 6 * kr + 2 * sc) ≤ (2 : ℤ) * (4) + (1) := by linarith only [hDeq, hSeq, hcr2, hdeq, hdl, hep0, hg1, hh, hloss, hm, hpb1, hpeq, hsf, hwr, hzd, hzz]
          clear * - h_rd; omega
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · have h_rd : (2 : ℤ) * (2 * g1 - 4 * x + loss - k - zz - 6 * kr + 2 * sc) ≤ (2 : ℤ) * (4) + (1) := by linarith only [hDeq, hSeq, ha, hcr1, hdeq, hloss, hm, hmcap, hp, hpeq, hres, hsf, hwr, hzd, hzz]
          clear * - h_rd; omega
        · rcases hyy with hyy | hyy
          · have h_rd : (8 : ℤ) * (2 * g1 - 4 * x + loss - k - zz - 6 * kr + 2 * sc) ≤ (8 : ℤ) * (4) + (7) := by linarith only [hDeq, hP, hSeq, ha, hcf, hdeq, hdl, hep0, hff, hg1, hloss, hm, hp, hpb1, hpeq, hres, hsf, hyy, hzz]
            clear * - h_rd; omega
          · rcases hep with hep | hep
            · clear * - hDeq hSeq hdeq hdl hep hg1 hloss hm ho hpeq hsf hwp hzz; omega
            · linarith only [hDeq, hP, hSeq, hcf, hdeq, hdl, hep, hg1, hloss, hm, ho, hpeq, hsf, hzz]
        · have h_rd : (2 : ℤ) * (2 * g1 - 4 * x + loss - k - zz - 6 * kr + 2 * sc) ≤ (2 : ℤ) * (4) + (1) := by linarith only [hDeq, hSeq, ha, hcr2, hdeq, hloss, hm, hmcap, hp, hpeq, hres, hsf, hwr, hzd, hzz]
          clear * - h_rd; omega
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · have h_rd : (2 : ℤ) * (2 * g1 - 4 * x + loss - k - zz - 6 * kr + 2 * sc) ≤ (2 : ℤ) * (4) + (1) := by linarith only [hDeq, hSeq, ha, hcr1, hdeq, hloss, hm, hmcap, hp, hpeq, hres, hsf, hwr, hzd, hzz]
          clear * - h_rd; omega
        · rcases hyy with hyy | hyy
          · have h_rd : (4 : ℤ) * (2 * g1 - 4 * x + loss - k - zz - 6 * kr + 2 * sc) ≤ (4 : ℤ) * (4) + (3) := by linarith only [hDeq, hP, hSeq, ha, hcf, hdeq, hdl, hep0, hff, hg1, hh, hloss, hm, hpeq, hsf, hyy, hzz]
            clear * - h_rd; omega
          · rcases hep with hep | hep
            · clear * - hDeq hSeq hdeq hdl hep hg1 hloss hm ho hpeq hsf hwp hzz; omega
            · linarith only [hDeq, hP, hSeq, ha, hcf, hdeq, hdl, hep, hff, hg1, hh, hloss, hm, hpeq, hsf, hyy, hzz]
        · have h_rd : (2 : ℤ) * (2 * g1 - 4 * x + loss - k - zz - 6 * kr + 2 * sc) ≤ (2 : ℤ) * (4) + (1) := by linarith only [hDeq, hSeq, ha, hcr2, hdeq, hloss, hm, hmcap, hp, hpeq, hres, hsf, hwr, hzd, hzz]
          clear * - h_rd; omega
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · have h_rd : (2 : ℤ) * (2 * g1 - 4 * x + loss - k - zz - 6 * kr + 2 * sc) ≤ (2 : ℤ) * (4) + (1) := by linarith only [hDeq, hSeq, ha, hcr1, hdeq, hloss, hm, hmcap, hp, hpeq, hres, hsf, hwr, hzd, hzz]
          clear * - h_rd; omega
        · rcases hyy with hyy | hyy
          · have h_rd : (4 : ℤ) * (2 * g1 - 4 * x + loss - k - zz - 6 * kr + 2 * sc) ≤ (4 : ℤ) * (4) + (3) := by linarith only [hDeq, hP, hSeq, ha, hcf, hdeq, hdl, hep0, hff, hg1, hh, hloss, hm, hpeq, hsf, hyy, hzz]
            clear * - h_rd; omega
          · rcases hep with hep | hep
            · clear * - hDeq hSeq hdeq hdl hep hg1 hloss hm ho hpeq hsf hwp hzz; omega
            · linarith only [hDeq, hP, hSeq, ha, hcf, hdeq, hdl, hep, hff, hg1, hh, hloss, hm, hpeq, hsf, hyy, hzz]
        · have h_rd : (2 : ℤ) * (2 * g1 - 4 * x + loss - k - zz - 6 * kr + 2 * sc) ≤ (2 : ℤ) * (4) + (1) := by linarith only [hDeq, hSeq, ha, hcr2, hdeq, hloss, hm, hmcap, hp, hpeq, hres, hsf, hwr, hzd, hzz]
          clear * - h_rd; omega
  · rcases hpe with ⟨hp, hpl⟩ | hp
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · have h_rd : (2 : ℤ) * (2 * g1 - 4 * x + loss - k - zz - 6 * kr + 2 * sc) ≤ (2 : ℤ) * (4) + (1) := by linarith only [hDeq, hSeq, hcr1, hdeq, hdl, hep0, hg1, hloss, hm, hmcap, hpeq, hsf, hwr, hzd, hzz]
          clear * - h_rd; omega
        · rcases hyy with hyy | hyy
          · have h_rd : (8 : ℤ) * (2 * g1 - 4 * x + loss - k - zz - 6 * kr + 2 * sc) ≤ (8 : ℤ) * (4) + (7) := by linarith only [hDeq, hP, hSeq, ha, hcf, hdeq, hdl, hep0, hff, hg1, hloss, hm, hmcap, hpb1, hpeq, hsf, hyy, hzz]
            clear * - h_rd; omega
          · rcases hep with hep | hep
            · clear * - hDeq hSeq hdeq hdl hep hg1 hloss ho hp hpeq hsc1 hsf hwp hzz; omega
            · linarith only [hDeq, hP, hSeq, ha, hcf, hdeq, hdl, hep, hff, hg1, hloss, hp, hpb1, hpeq, hsc1, hsf, hyy, hzz]
        · have h_rd : (2 : ℤ) * (2 * g1 - 4 * x + loss - k - zz - 6 * kr + 2 * sc) ≤ (2 : ℤ) * (4) + (1) := by linarith only [hDeq, hSeq, hcr2, hdeq, hdl, hep0, hg1, hloss, hm, hmcap, hpeq, hsf, hwr, hzd, hzz]
          clear * - h_rd; omega
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · have h_rd : (2 : ℤ) * (2 * g1 - 4 * x + loss - k - zz - 6 * kr + 2 * sc) ≤ (2 : ℤ) * (4) + (1) := by linarith only [hDeq, hSeq, hcr1, hdeq, hdl, hep0, hg1, hloss, hm, hmcap, hpeq, hsf, hwr, hzd, hzz]
          clear * - h_rd; omega
        · rcases hyy with hyy | hyy
          · have h_rd : (4 : ℤ) * (2 * g1 - 4 * x + loss - k - zz - 6 * kr + 2 * sc) ≤ (4 : ℤ) * (4) + (3) := by linarith only [hDeq, hP, hSeq, ha, hcf, hdeq, hdl, hep0, hff, hg1, hh, hloss, hm, hpeq, hsf, hyy, hzz]
            clear * - h_rd; omega
          · rcases hep with hep | hep
            · clear * - hDeq hSeq hdeq hdl hep hg1 hloss ho hp hpeq hsc1 hsf hwp hzz; omega
            · linarith only [hDeq, hP, hSeq, ha, hcf, hdeq, hdl, hep, hff, hg1, hh, hloss, hp, hpeq, hsc1, hsf, hyy, hzz]
        · have h_rd : (3 : ℤ) * (2 * g1 - 4 * x + loss - k - zz - 6 * kr + 2 * sc) ≤ (3 : ℤ) * (4) + (2) := by linarith only [hDeq, hSeq, hcr2, hdeq, hdl, hep0, hg1, hloss, hmcap, hpeq, hsc1, hsf, hwr, hzd, hzz]
          clear * - h_rd; omega
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · have h_rd : (2 : ℤ) * (2 * g1 - 4 * x + loss - k - zz - 6 * kr + 2 * sc) ≤ (2 : ℤ) * (4) + (1) := by linarith only [hDeq, hSeq, hcr1, hdeq, hdl, hep0, hg1, hloss, hm, hmcap, hpeq, hsf, hwr, hzd, hzz]
          clear * - h_rd; omega
        · rcases hyy with hyy | hyy
          · have h_rd : (4 : ℤ) * (2 * g1 - 4 * x + loss - k - zz - 6 * kr + 2 * sc) ≤ (4 : ℤ) * (4) + (3) := by linarith only [hDeq, hP, hSeq, ha, hcf, hdeq, hdl, hep0, hff, hg1, hh, hloss, hm, hpeq, hsf, hyy, hzz]
            clear * - h_rd; omega
          · rcases hep with hep | hep
            · clear * - hDeq hSeq hdeq hdl hep hg1 hloss ho hp hpeq hsc1 hsf hwp hzz; omega
            · linarith only [hDeq, hP, hSeq, ha, hcf, hdeq, hdl, hep, hff, hg1, hh, hloss, hp, hpeq, hsc1, hsf, hyy, hzz]
        · have h_rd : (3 : ℤ) * (2 * g1 - 4 * x + loss - k - zz - 6 * kr + 2 * sc) ≤ (3 : ℤ) * (4) + (2) := by linarith only [hDeq, hSeq, hcr2, hdeq, hdl, hep0, hg1, hloss, hmcap, hpeq, hsc1, hsf, hwr, hzd, hzz]
          clear * - h_rd; omega
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · have h_rd : (2 : ℤ) * (2 * g1 - 4 * x + loss - k - zz - 6 * kr + 2 * sc) ≤ (2 : ℤ) * (4) + (1) := by linarith only [hDeq, hSeq, ha, hcr1, hdeq, hloss, hm, hmcap, hp, hpeq, hres, hsf, hwr, hzd, hzz]
          clear * - h_rd; omega
        · rcases hyy with hyy | hyy
          · have h_rd : (32 : ℤ) * (2 * g1 - 4 * x + loss - k - zz - 6 * kr + 2 * sc) ≤ (32 : ℤ) * (4) + (31) := by linarith only [hDeq, hP, hSeq, ha, hcf, hdeq, hdl, hff, hg1, hloss, hm, hp, hpb1, hpeq, hres, hsc1, hsf, hyy, hzz]
            clear * - h_rd; omega
          · rcases hep with hep | hep
            · clear * - hDeq hSeq hdeq hdl hep hg1 hloss hmcap ho hpeq hsc1 hsf hwp hzz; omega
            · linarith only [hDeq, hP, hSeq, hcf, hdeq, hdl, hep, hg1, hloss, hm, ho, hpeq, hsf, hzz]
        · have h_rd : (2 : ℤ) * (2 * g1 - 4 * x + loss - k - zz - 6 * kr + 2 * sc) ≤ (2 : ℤ) * (4) + (1) := by linarith only [hDeq, hSeq, ha, hcr2, hdeq, hloss, hm, hmcap, hp, hpeq, hres, hsf, hwr, hzd, hzz]
          clear * - h_rd; omega
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · have h_rd : (6 : ℤ) * (2 * g1 - 4 * x + loss - k - zz - 6 * kr + 2 * sc) ≤ (6 : ℤ) * (4) + (5) := by linarith only [hDeq, hSeq, ha, hcr1, hdeq, hloss, hmcap, hp, hpeq, hres, hsc1, hsf, hwr, hzd, hzz]
          clear * - h_rd; omega
        · rcases hyy with hyy | hyy
          · have h_rd : (12 : ℤ) * (2 * g1 - 4 * x + loss - k - zz - 6 * kr + 2 * sc) ≤ (12 : ℤ) * (4) + (11) := by linarith only [hDeq, hP, hSeq, ha, hcf, hdeq, hdl, hep0, hff, hg1, hh, hloss, hmcap, hpeq, hsc1, hsf, hyy, hzz]
            clear * - h_rd; omega
          · rcases hep with hep | hep
            · clear * - hDeq hSeq hcf hdeq hdl hep hff hg1 hloss hmp ho hp hpb1 hpb2 hpeq hsc1 hsc2 hsf hwr hyy hzz; omega
            · linarith only [hDeq, hSeq, hcf, hdeq, hdl, hep, hff, hg1, hh, hloss, hmp, ho, hp, hpb1, hpb2, hpeq, hsc1, hsf, hwr, hyy, hzz]
        · have h_rd : (6 : ℤ) * (2 * g1 - 4 * x + loss - k - zz - 6 * kr + 2 * sc) ≤ (6 : ℤ) * (4) + (5) := by linarith only [hDeq, hSeq, ha, hcr2, hdeq, hloss, hmcap, hp, hpeq, hres, hsc1, hsf, hwr, hzd, hzz]
          clear * - h_rd; omega
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · have h_rd : (6 : ℤ) * (2 * g1 - 4 * x + loss - k - zz - 6 * kr + 2 * sc) ≤ (6 : ℤ) * (4) + (5) := by linarith only [hDeq, hSeq, ha, hcr1, hdeq, hloss, hmcap, hp, hpeq, hres, hsc1, hsf, hwr, hzd, hzz]
          clear * - h_rd; omega
        · rcases hyy with hyy | hyy
          · have h_rd : (12 : ℤ) * (2 * g1 - 4 * x + loss - k - zz - 6 * kr + 2 * sc) ≤ (12 : ℤ) * (4) + (11) := by linarith only [hDeq, hP, hSeq, ha, hcf, hdeq, hdl, hep0, hff, hg1, hh, hloss, hmcap, hpeq, hsc1, hsf, hyy, hzz]
            clear * - h_rd; omega
          · rcases hep with hep | hep
            · clear * - hDeq hSeq hcf hdeq hdl hep hff hg1 hloss hmp ho hp hpb1 hpb2 hpeq hsc1 hsc2 hsf hwr hyy hzz; omega
            · linarith only [hDeq, hP, hSeq, hcf, hdeq, hdl, hep, hg1, hh, hloss, ho, hpb1, hpeq, hsc1, hsf, hzz]
        · have h_rd : (6 : ℤ) * (2 * g1 - 4 * x + loss - k - zz - 6 * kr + 2 * sc) ≤ (6 : ℤ) * (4) + (5) := by linarith only [hDeq, hSeq, ha, hcr2, hdeq, hloss, hmcap, hp, hpeq, hres, hsc1, hsf, hwr, hzd, hzz]
          clear * - h_rd; omega
private theorem logTight6413_one_near_first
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
    (hres : -10 ≤ a + zz + 4 * sc) (hg1 : 32 ≤ g1) (hzd0 : zd = 0) (hzz : zz = 1) :
    -2 * g1 + 4 * x + loss - k - zz - 2 * zd - 2 * a - 2 * sc + 4 * Vv ≤ 4 := by
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
  · linarith only [hDeq, hP, hSeq, hVeq, ha, hcf, hdeq, hg1, hloss, ho, hpeq, hres, hsc2, hsf, hzd0, hzz]
  · rcases hpe with ⟨hp, hpl⟩ | hp
    · linarith only [hDeq, hP, hSeq, hVeq, ha, hcf, hdeq, hdl, hep0, hg1, hloss, ho, hp, hpeq, hsc2, hsf, hzd0, hzz]
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases hyy with hyy | hyy
          · rcases hep with hep | hep
            · clear * - hDeq hSeq hVeq ha hcf hcr1 hdeq hep hloss hmp hp hpb2 hpeq hres hsc2 hwr hzd0 hzz; omega
            · clear * - hDeq hSeq hVeq ha hcf hcr1 hdeq hdl hep hloss hmp hp hpb2 hsc2 hsf hzd0 hzz; omega
          · rcases hep with hep | hep
            · clear * - hDeq hSeq hVeq ha hcf hcr1 hdeq hep hloss hmp hp hpb2 hpeq hres hsc2 hwr hzd0 hzz; omega
            · clear * - hDeq hSeq hVeq ha hcf hcr1 hdeq hdl hep hloss hmp hp hpb2 hsc2 hsf hzd0 hzz; omega
        · linarith only [hDeq, hSeq, hVeq, hcr1, hdeq, hdl, hep0, hg1, hloss, hmcap, ho, hp, hpeq, hsf, hyd, hzd0, hzz]
        · linarith only [hDeq, hSeq, hVeq, ha, hcf, hcr1, hdeq, hdl, hep0, hff, hg1, hloss, hmp, ho, hp, hpb1, hpb2, hpeq, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases hyy with hyy | hyy
          · rcases hep with hep | hep
            · clear * - hDeq hSeq hVeq hcf hcr1 hdeq hep hff hloss hmp ho hp hpb1 hpb2 hpeq hres hsc2 hsf hwr hyy hzd0 hzz; omega
            · linarith only [hDeq, hSeq, hVeq, ha, hcr1, hdeq, hdl, hep, hh, hp, hpb1, hsc2, hsf, hwr, hzd0, hzz]
          · rcases hep with hep | hep
            · clear * - hDeq hSeq hVeq hcf hcr1 hdeq hep hff hloss hmp ho hp hpb1 hpb2 hpeq hres hsc2 hsf hwr hyy hzd0 hzz; omega
            · linarith only [hDeq, hSeq, hVeq, ha, hcr1, hdeq, hdl, hep, hh, hp, hpb1, hsc2, hsf, hwr, hzd0, hzz]
        · linarith only [hDeq, hSeq, hVeq, hcr1, hdeq, hdl, hep0, hg1, hloss, hmcap, ho, hp, hpeq, hsf, hyd, hzd0, hzz]
        · linarith only [hDeq, hSeq, hVeq, ha, hcf, hcr1, hcr2, hdeq, hdl, hep0, hg1, hh, hloss, hmp, ho, hp, hpb2, hpeq, hsf, hwr, hyd, hzd0, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases hyy with hyy | hyy
          · rcases hep with hep | hep
            · clear * - hDeq hSeq hVeq hcf hcr1 hdeq hep hff hloss hmp ho hp hpb1 hpb2 hpeq hres hsc2 hsf hwr hyy hzd0 hzz; omega
            · linarith only [hDeq, hSeq, hVeq, ha, hcr1, hdeq, hdl, hep, hh, hp, hpb1, hsc2, hsf, hwr, hzd0, hzz]
          · rcases hep with hep | hep
            · clear * - hDeq hSeq hVeq hcf hcr1 hdeq hep hff hloss hmp ho hp hpb1 hpb2 hpeq hres hsc2 hsf hwr hyy hzd0 hzz; omega
            · linarith only [hDeq, hSeq, hVeq, ha, hcr1, hdeq, hdl, hep, hh, hp, hpb1, hsc2, hsf, hwr, hzd0, hzz]
        · linarith only [hDeq, hSeq, hVeq, hcr1, hdeq, hdl, hep0, hg1, hloss, hmcap, ho, hp, hpeq, hsf, hyd, hzd0, hzz]
        · linarith only [hDeq, hSeq, hVeq, ha, hcf, hcr1, hcr2, hdeq, hdl, hep0, hg1, hh, hloss, hmp, ho, hp, hpb2, hpeq, hsf, hwr, hyd, hzd0, hzz]
private theorem logTight6413_one_near_second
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
    (hres : -10 ≤ a + zz + 4 * sc) (hg1 : 32 ≤ g1) (hzd0 : zd = 0) (hzz : zz = 1) :
    -8 * x + loss - k - 3 * zz - 2 * yd + 2 * wp ≤ 4 := by
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
  · rcases hpe with ⟨hp, hpl⟩ | hp
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases hyy with hyy | hyy
          · have h_rd : (8 : ℤ) * (-8 * x + loss - k - 3 * zz - 2 * yd + 2 * wp) ≤ (8 : ℤ) * (4) + (7) := by linarith only [hDeq, hP, hSeq, ha, hcf, hff, hh, hloss, hpeq, hres, hsc2, hsf, hyd, hyy, hzz]
            clear * - h_rd; omega
          · rcases hep with hep | hep
            · clear * - hDeq hcr1 hdl hep hm ho hp hsc2 hsf hwr hyd hzd0 hzz; omega
            · linarith only [hDeq, hcr1, hdl, hep, hm, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
        · linarith only [hDeq, hSeq, hcr1, hcr2, hep1, hff, hg1, hloss, ho, hp, hpb1, hpeq, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · linarith only [hDeq, ha, hcr1, hcr2, hdl, hep1, hff, hg1, hp, hpb1, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases hyy with hyy | hyy
          · have h_rd : (8 : ℤ) * (-8 * x + loss - k - 3 * zz - 2 * yd + 2 * wp) ≤ (8 : ℤ) * (4) + (7) := by linarith only [hDeq, hP, hSeq, ha, hcf, hff, hh, hloss, hpeq, hres, hsc2, hsf, hyd, hyy, hzz]
            clear * - h_rd; omega
          · rcases hep with hep | hep
            · clear * - hDeq hcr1 hdl hep hm ho hp hsc2 hsf hwr hyd hzd0 hzz; omega
            · linarith only [hDeq, ha, hcr1, hdl, hep, hff, hh, hm, hp, hsc2, hsf, hwr, hyd, hyy, hzd0, hzz]
        · linarith only [hDeq, hSeq, hcr1, hff, hg1, hh, hloss, ho, hpeq, hres, hsc2, hsf, hyd, hyy1, hzz]
        · linarith only [hDeq, hSeq, hcr1, hcr2, hff, hg1, hh, hloss, ho, hpeq, hres, hsc2, hsf, hyd, hyy1, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases hyy with hyy | hyy
          · have h_rd : (8 : ℤ) * (-8 * x + loss - k - 3 * zz - 2 * yd + 2 * wp) ≤ (8 : ℤ) * (4) + (7) := by linarith only [hDeq, hP, hSeq, ha, hcf, hff, hh, hloss, hpeq, hres, hsc2, hsf, hyd, hyy, hzz]
            clear * - h_rd; omega
          · rcases hep with hep | hep
            · clear * - hDeq hcr1 hdl hep hm ho hp hsc2 hsf hwr hyd hzd0 hzz; omega
            · linarith only [hDeq, ha, hcr1, hdl, hep, hff, hh, hm, hp, hsc2, hsf, hwr, hyd, hyy, hzd0, hzz]
        · linarith only [hDeq, hSeq, hcr1, hff, hg1, hh, hloss, ho, hpeq, hres, hsc2, hsf, hyd, hyy1, hzz]
        · linarith only [hDeq, hSeq, hcr1, hcr2, hff, hg1, hh, hloss, ho, hpeq, hres, hsc2, hsf, hyd, hyy1, hzz]
    · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
      · linarith only [hDeq, hSeq, ha, hcr1, hg1, hloss, hm, ho, hp, hpeq, hres, hsc2, hsf, hwr, hyd, hzd0, hzz]
      · linarith only [hDeq, hSeq, hcr1, hff, hg1, hh, hloss, ho, hpeq, hres, hsc2, hsf, hyd, hyy1, hzz]
      · linarith only [hDeq, hSeq, hcr1, hcr2, hff, hg1, hh, hloss, ho, hpeq, hres, hsc2, hsf, hyd, hyy1, hzz]
  · rcases hpe with ⟨hp, hpl⟩ | hp
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases hyy with hyy | hyy
          · have h_rd : (4 : ℤ) * (-8 * x + loss - k - 3 * zz - 2 * yd + 2 * wp) ≤ (4 : ℤ) * (4) + (3) := by linarith only [hDeq, hP, hSeq, ha, hcf, hcr1, hff, hh, hloss, hp, hpb1, hpeq, hres, hsc2, hsf, hwr, hyd, hyy, hzd0, hzz]
            clear * - h_rd; omega
          · rcases hep with hep | hep
            · clear * - hDeq hcr1 hdl hep ho hp hsc1 hsc2 hsf hwr hyd hzd0 hzz; omega
            · linarith only [hDeq, ha, hcr1, hdl, hep, hff, hp, hpb1, hsc1, hsc2, hsf, hwr, hyd, hyy, hzd0, hzz]
        · linarith only [hDeq, hSeq, hcr1, hcr2, hff, hg1, hloss, ho, hp, hpb1, hpeq, hpl, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · linarith only [hDeq, ha, hcr1, hcr2, hdl, hep1, hff, hg1, hloss, hp, hpb1, hpeq, hpl, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases hyy with hyy | hyy
          · have h_rd : (12 : ℤ) * (-8 * x + loss - k - 3 * zz - 2 * yd + 2 * wp) ≤ (12 : ℤ) * (4) + (11) := by linarith only [hDeq, hP, hSeq, ha, hcf, hcr1, hep0, hff, hh, hloss, hp, hpeq, hres, hsc2, hsf, hwr, hyd, hyy, hzd0, hzz]
            clear * - h_rd; omega
          · rcases hep with hep | hep
            · clear * - hDeq hcr1 hdl hep ho hp hsc1 hsc2 hsf hwr hyd hzd0 hzz; omega
            · linarith only [hDeq, ha, hcr1, hdl, hep, hff, hh, hp, hsc1, hsc2, hsf, hwr, hyd, hyy, hzd0, hzz]
        · linarith only [hDeq, hSeq, hcr1, hcr2, hep0, hff, hg1, hh, hloss, ho, hpeq, hpl, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · linarith only [hDeq, hSeq, hcr1, hcr2, hep0, hff, hg1, hh, hloss, ho, hpeq, hpl, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases hyy with hyy | hyy
          · have h_rd : (12 : ℤ) * (-8 * x + loss - k - 3 * zz - 2 * yd + 2 * wp) ≤ (12 : ℤ) * (4) + (11) := by linarith only [hDeq, hP, hSeq, ha, hcf, hcr1, hep0, hff, hh, hloss, hp, hpeq, hres, hsc2, hsf, hwr, hyd, hyy, hzd0, hzz]
            clear * - h_rd; omega
          · rcases hep with hep | hep
            · clear * - hDeq hcr1 hdl hep ho hp hsc1 hsc2 hsf hwr hyd hzd0 hzz; omega
            · linarith only [hDeq, ha, hcr1, hdl, hep, hff, hh, hp, hsc1, hsc2, hsf, hwr, hyd, hyy, hzd0, hzz]
        · linarith only [hDeq, hSeq, hcr1, hcr2, hep0, hff, hg1, hh, hloss, ho, hpeq, hpl, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · linarith only [hDeq, hSeq, hcr1, hcr2, hep0, hff, hg1, hh, hloss, ho, hpeq, hpl, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · linarith only [hDeq, hSeq, ha, hcf, hg1, hloss, hmcap, hmp, ho, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hyd, hzz]
      · linarith only [hDeq, hP, ha, hcf, hdl, hep0, hg1, hh, hloss, hmp, ho, hp, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzz]
      · linarith only [hDeq, hP, ha, hcf, hdl, hep0, hg1, hh, hloss, hmp, ho, hp, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzz]
private theorem logTight6413_zero_away_plus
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
    (hres : -11 ≤ a + zz + 4 * sc) (hg1 : g1 = 0) (hzz : zz = 0) :
    2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc ≤ 6 := by
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
  · have h_rd : (4 : ℤ) * (2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc) ≤ (4 : ℤ) * (6) + (3) := by linarith only [hDeq, hP, hSeq, ha, hcf, hdeq, hff, hg1, hh, hloss, hpeq, hsc2, hsf, hyy1, hzz]
    clear * - h_rd; omega
  · rcases hpe with ⟨hp, hpl⟩ | hp
    · linarith only [hDeq, hP, hSeq, hcf, hdeq, hep0, hff, hg1, hh, hloss, hm, hmcap, hpeq, hpl, hsc2, hsf, hyy1, hzz]
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · linarith only [hDeq, hP, hSeq, ha, hcf, hdeq, hff, hg1, hh, hloss, hmcap, hmp, hp, hpb2, hpeq, hsf, hwr, hyy1, hzz]
      · linarith only [hDeq, hP, hSeq, ha, hcf, hdeq, hep0, hff, hg1, hh, hloss, hmcap, hmp, hp, hpb2, hpeq, hsf, hwr, hyy1, hzz]
      · have h_rd : (2 : ℤ) * (2 * g1 - 12 * x + loss - k - 5 * zz + 6 * kr - 2 * sc) ≤ (2 : ℤ) * (6) + (1) := by linarith only [hDeq, hP, hSeq, hcf, hdeq, hep0, hff, hg1, hh, hloss, hmcap, hmp, ho, hp, hpb2, hpeq, hsf, hwr, hyy1, hzz]
        clear * - h_rd; omega
private theorem logTight6413_zero_away_minus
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
    (hres : -11 ≤ a + zz + 4 * sc) (hg1 : g1 = 0) (hzz : zz = 0) :
    2 * g1 - 4 * x + loss - k - zz - 6 * kr + 2 * sc ≤ 6 := by
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  linarith only [hDeq, hP, hSeq, hcf, hdeq, hdl, hep0, hg1, hloss, hm, ho, hpeq, hsf, hzz]
private theorem logTight6413_zero_near_first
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
    (hres : -11 ≤ a + zz + 4 * sc) (hg1 : 32 ≤ g1) (hzd0 : zd = 0) (hzz : zz = 1) :
    -2 * g1 + 4 * x + loss - k - zz - 2 * zd - 2 * a - 2 * sc + 4 * Vv ≤ 6 := by
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
  · linarith only [hDeq, hP, hSeq, hVeq, ha, hcf, hdeq, hg1, hloss, ho, hpeq, hres, hsc2, hsf, hzd0, hzz]
  · rcases hpe with ⟨hp, hpl⟩ | hp
    · linarith only [hDeq, hP, hSeq, hVeq, ha, hcf, hdeq, hdl, hep0, hg1, hloss, ho, hp, hpeq, hsc2, hsf, hzd0, hzz]
    · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
      · have h_rd : (4 : ℤ) * (-2 * g1 + 4 * x + loss - k - zz - 2 * zd - 2 * a - 2 * sc + 4 * Vv) ≤ (4 : ℤ) * (6) + (3) := by linarith only [hDeq, hSeq, hVeq, ha, hcr1, hdeq, hloss, hmcap, hp, hpeq, hres, hsc2, hsf, hwr, hzd0, hzz]
        clear * - h_rd; omega
      · linarith only [hDeq, hSeq, hVeq, hcr1, hdeq, hdl, hep0, hg1, hloss, hmcap, ho, hp, hpeq, hsf, hyd, hzd0, hzz]
      · linarith only [hDeq, hSeq, hVeq, hcr1, hcr2, hdeq, hdl, hep0, hg1, hloss, hmcap, ho, hp, hpeq, hsf, hyd, hzd0, hzz]
private theorem logTight6413_zero_near_second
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
    (hres : -11 ≤ a + zz + 4 * sc) (hg1 : 32 ≤ g1) (hzd0 : zd = 0) (hzz : zz = 1) :
    -8 * x + loss - k - 3 * zz - 2 * yd + 2 * wp ≤ 6 := by
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
  · have h_rd : (4 : ℤ) * (-8 * x + loss - k - 3 * zz - 2 * yd + 2 * wp) ≤ (4 : ℤ) * (6) + (3) := by linarith only [hDeq, hP, hSeq, hcf, hff, hh, hloss, ho, hpeq, hres, hsc2, hsf, hyd, hyy1, hzz]
    clear * - h_rd; omega
  · rcases hpe with ⟨hp, hpl⟩ | hp
    · have h_rd : (6 : ℤ) * (-8 * x + loss - k - 3 * zz - 2 * yd + 2 * wp) ≤ (6 : ℤ) * (6) + (5) := by linarith only [hDeq, hP, hSeq, ha, hcf, hdl, hep0, hff, hh, hloss, hp, hpeq, hres, hsc2, hsf, hyd, hyy1, hzz]
      clear * - h_rd; omega
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · linarith only [hDeq, hSeq, ha, hcf, hg1, hloss, hmcap, hmp, ho, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hyd, hzz]
      · linarith only [hDeq, hP, ha, hcf, hdl, hep0, hg1, hh, hloss, hmp, ho, hp, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzz]
      · linarith only [hDeq, hP, ha, hcf, hdl, hep0, hg1, hh, hloss, hmp, ho, hp, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzz]


theorem TerminalPointRows.log_tight_near {k : TerminalSiteKind} {n : TerminalPointNumbers}
    (data : TerminalPointRows k n) (root32 : n.secondNumerator % 32 = 0)
    (rootPos : 0 < n.secondNumerator) :
    2 * n.secondNumerator + k.logTightBonus - 8 * n.terminalDenominator + n.signedCost - 3 * n.finalSource ≤
      2 * min n.logFirst n.logSecond := by
  have hsc := hsc_of data
  have hpe := hpe_of data
  have hpb := hpb_of (k := k) (n := n)
  have hg32 : 32 ≤ n.secondNumerator := by omega
  have hzd0 : n.secondDenominator = 0 := by rcases data.coprime_second with h | h <;> omega
  rw [mul_min_of_nonneg _ _ (by decide : (0 : ℤ) ≤ 2)]
  cases k with
  | exterior =>
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.logTightBonus, mul_zero, add_zero, sub_zero] at hsc hpe hpb ⊢
    have h1 := logTight6413_exterior_near_first
      n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
      n.firstDenominator n.secondDenominator n.crossOrder n.crossPolynomial n.effectivePole
      n.initialSource n.finalSource n.secondCoefficient n.wronskianOrder n.determinant
      n.determinantRoot n.shiftedLoss n.firstDirection n.firstCompanion n.terminalDenominator
      n.terminalVOrder n.resultantDirection n.halfPole (n.middlePayment 0)
      data.leading_nonneg (by simpa [TerminalSiteKind.lowAllowance] using data.middle_lower)
      (by simpa [TerminalSiteKind.lowAllowance] using data.source_lower)
      data.first_numerator_nonneg data.second_numerator_nonneg
      data.first_denominator_nonneg data.second_denominator_nonneg
      data.cross_nonneg data.cross_polynomial_nonneg data.effective_pole_nonneg data.effective_pole_cap
      data.first_source_simple data.first_factor data.second_factor data.wronskian
      (hep_of n) (by simpa [TerminalSiteKind.lowAllowance] using data.determinant_lower)
      hsc hpe (by simpa [TerminalSiteKind.lowAllowance] using data.middle_plane) hpb
      data.cross_formula (hcr_of data)
      data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
       hg32 hzd0 (data.exteriorY1 rfl rootPos)
    have h2 := logTight6413_exterior_near_second
      n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
      n.firstDenominator n.secondDenominator n.crossOrder n.crossPolynomial n.effectivePole
      n.initialSource n.finalSource n.secondCoefficient n.wronskianOrder n.determinant
      n.determinantRoot n.shiftedLoss n.firstDirection n.firstCompanion n.terminalDenominator
      n.terminalVOrder n.resultantDirection n.halfPole (n.middlePayment 0)
      data.leading_nonneg (by simpa [TerminalSiteKind.lowAllowance] using data.middle_lower)
      (by simpa [TerminalSiteKind.lowAllowance] using data.source_lower)
      data.first_numerator_nonneg data.second_numerator_nonneg
      data.first_denominator_nonneg data.second_denominator_nonneg
      data.cross_nonneg data.cross_polynomial_nonneg data.effective_pole_nonneg data.effective_pole_cap
      data.first_source_simple data.first_factor data.second_factor data.wronskian
      (hep_of n) (by simpa [TerminalSiteKind.lowAllowance] using data.determinant_lower)
      hsc hpe (by simpa [TerminalSiteKind.lowAllowance] using data.middle_plane) hpb
      data.cross_formula (hcr_of data)
      data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
       hg32 hzd0 (data.exteriorY1 rfl rootPos)
    apply le_min
    · unfold TerminalPointNumbers.logFirst TerminalPointNumbers.signedCost; linarith only [h1]
    · unfold TerminalPointNumbers.logSecond TerminalPointNumbers.signedCost; linarith only [h2]
  | high =>
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.logTightBonus, mul_zero, add_zero, sub_zero] at hsc hpe hpb ⊢
    have h1 := logTight6413_high_near_first
      n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
      n.firstDenominator n.secondDenominator n.crossOrder n.crossPolynomial n.effectivePole
      n.initialSource n.finalSource n.secondCoefficient n.wronskianOrder n.determinant
      n.determinantRoot n.shiftedLoss n.firstDirection n.firstCompanion n.terminalDenominator
      n.terminalVOrder n.resultantDirection n.halfPole (n.middlePayment 0)
      (data.high_leading rfl) (by simpa [TerminalSiteKind.lowAllowance] using data.middle_lower)
      (by simpa [TerminalSiteKind.lowAllowance] using data.source_lower)
      data.first_numerator_nonneg data.second_numerator_nonneg
      data.first_denominator_nonneg data.second_denominator_nonneg
      data.cross_nonneg data.cross_polynomial_nonneg data.effective_pole_nonneg data.effective_pole_cap
      data.first_source_simple data.first_factor data.second_factor data.wronskian
      (hep_of n) (by simpa [TerminalSiteKind.lowAllowance] using data.determinant_lower)
      hsc hpe (by simpa [TerminalSiteKind.lowAllowance] using data.middle_plane) hpb
      data.cross_formula (hcr_of data)
      data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
      (by have := data.high_resultant rfl (Or.inl rfl); omega) hg32 hzd0 (by have hz := data.originY1 rfl; rw [if_pos rootPos] at hz; exact hz)
    have h2 := logTight6413_high_near_second
      n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
      n.firstDenominator n.secondDenominator n.crossOrder n.crossPolynomial n.effectivePole
      n.initialSource n.finalSource n.secondCoefficient n.wronskianOrder n.determinant
      n.determinantRoot n.shiftedLoss n.firstDirection n.firstCompanion n.terminalDenominator
      n.terminalVOrder n.resultantDirection n.halfPole (n.middlePayment 0)
      (data.high_leading rfl) (by simpa [TerminalSiteKind.lowAllowance] using data.middle_lower)
      (by simpa [TerminalSiteKind.lowAllowance] using data.source_lower)
      data.first_numerator_nonneg data.second_numerator_nonneg
      data.first_denominator_nonneg data.second_denominator_nonneg
      data.cross_nonneg data.cross_polynomial_nonneg data.effective_pole_nonneg data.effective_pole_cap
      data.first_source_simple data.first_factor data.second_factor data.wronskian
      (hep_of n) (by simpa [TerminalSiteKind.lowAllowance] using data.determinant_lower)
      hsc hpe (by simpa [TerminalSiteKind.lowAllowance] using data.middle_plane) hpb
      data.cross_formula (hcr_of data)
      data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
      (by have := data.high_resultant rfl (Or.inl rfl); omega) hg32 hzd0 (by have hz := data.originY1 rfl; rw [if_pos rootPos] at hz; exact hz)
    apply le_min
    · unfold TerminalPointNumbers.logFirst TerminalPointNumbers.signedCost; linarith only [h1]
    · unfold TerminalPointNumbers.logSecond TerminalPointNumbers.signedCost; linarith only [h2]
  | exception =>
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.logTightBonus, mul_zero, add_zero, sub_zero] at hsc hpe hpb ⊢
    have h1 := logTight6413_exception_near_first
      n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
      n.firstDenominator n.secondDenominator n.crossOrder n.crossPolynomial n.effectivePole
      n.initialSource n.finalSource n.secondCoefficient n.wronskianOrder n.determinant
      n.determinantRoot n.shiftedLoss n.firstDirection n.firstCompanion n.terminalDenominator
      n.terminalVOrder n.resultantDirection n.halfPole (n.middlePayment 0)
      (data.exception_leading rfl) (by simpa [TerminalSiteKind.lowAllowance] using data.middle_lower)
      (by simpa [TerminalSiteKind.lowAllowance] using data.source_lower)
      data.first_numerator_nonneg data.second_numerator_nonneg
      data.first_denominator_nonneg data.second_denominator_nonneg
      data.cross_nonneg data.cross_polynomial_nonneg data.effective_pole_nonneg data.effective_pole_cap
      data.first_source_simple data.first_factor data.second_factor data.wronskian
      (hep_of n) (by simpa [TerminalSiteKind.lowAllowance] using data.determinant_lower)
      hsc hpe (by simpa [TerminalSiteKind.lowAllowance] using data.middle_plane) hpb
      data.cross_formula (hcr_of data)
      data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
      (by have := data.high_resultant rfl (Or.inr (Or.inl rfl)); omega) hg32 hzd0 (by have hz := data.originY1 rfl; rw [if_pos rootPos] at hz; exact hz)
    have h2 := logTight6413_exception_near_second
      n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
      n.firstDenominator n.secondDenominator n.crossOrder n.crossPolynomial n.effectivePole
      n.initialSource n.finalSource n.secondCoefficient n.wronskianOrder n.determinant
      n.determinantRoot n.shiftedLoss n.firstDirection n.firstCompanion n.terminalDenominator
      n.terminalVOrder n.resultantDirection n.halfPole (n.middlePayment 0)
      (data.exception_leading rfl) (by simpa [TerminalSiteKind.lowAllowance] using data.middle_lower)
      (by simpa [TerminalSiteKind.lowAllowance] using data.source_lower)
      data.first_numerator_nonneg data.second_numerator_nonneg
      data.first_denominator_nonneg data.second_denominator_nonneg
      data.cross_nonneg data.cross_polynomial_nonneg data.effective_pole_nonneg data.effective_pole_cap
      data.first_source_simple data.first_factor data.second_factor data.wronskian
      (hep_of n) (by simpa [TerminalSiteKind.lowAllowance] using data.determinant_lower)
      hsc hpe (by simpa [TerminalSiteKind.lowAllowance] using data.middle_plane) hpb
      data.cross_formula (hcr_of data)
      data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
      (by have := data.high_resultant rfl (Or.inr (Or.inl rfl)); omega) hg32 hzd0 (by have hz := data.originY1 rfl; rw [if_pos rootPos] at hz; exact hz)
    apply le_min
    · unfold TerminalPointNumbers.logFirst TerminalPointNumbers.signedCost; linarith only [h1]
    · unfold TerminalPointNumbers.logSecond TerminalPointNumbers.signedCost; linarith only [h2]
  | three =>
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.logTightBonus, mul_zero, add_zero, sub_zero] at hsc hpe hpb ⊢
    have h1 := logTight6413_three_near_first
      n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
      n.firstDenominator n.secondDenominator n.crossOrder n.crossPolynomial n.effectivePole
      n.initialSource n.finalSource n.secondCoefficient n.wronskianOrder n.determinant
      n.determinantRoot n.shiftedLoss n.firstDirection n.firstCompanion n.terminalDenominator
      n.terminalVOrder n.resultantDirection n.halfPole (n.middlePayment 0)
      (data.three_leading rfl) (data.three_middle rfl)
      (by simpa [TerminalSiteKind.lowAllowance] using data.source_lower)
      data.first_numerator_nonneg data.second_numerator_nonneg
      data.first_denominator_nonneg data.second_denominator_nonneg
      data.cross_nonneg data.cross_polynomial_nonneg data.effective_pole_nonneg (data.three_effective_pole_cap rfl)
      data.first_source_simple data.first_factor data.second_factor data.wronskian
      (hep_of n) (by simpa [TerminalSiteKind.lowAllowance] using data.determinant_lower)
      hsc hpe (by simpa [TerminalSiteKind.lowAllowance] using data.middle_plane) hpb
      data.cross_formula (hcr_of data)
      data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
      (by have := data.three_resultant rfl; omega) hg32 hzd0 (by have hz := data.originY1 rfl; rw [if_pos rootPos] at hz; exact hz)
    have h2 := logTight6413_three_near_second
      n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
      n.firstDenominator n.secondDenominator n.crossOrder n.crossPolynomial n.effectivePole
      n.initialSource n.finalSource n.secondCoefficient n.wronskianOrder n.determinant
      n.determinantRoot n.shiftedLoss n.firstDirection n.firstCompanion n.terminalDenominator
      n.terminalVOrder n.resultantDirection n.halfPole (n.middlePayment 0)
      (data.three_leading rfl) (data.three_middle rfl)
      (by simpa [TerminalSiteKind.lowAllowance] using data.source_lower)
      data.first_numerator_nonneg data.second_numerator_nonneg
      data.first_denominator_nonneg data.second_denominator_nonneg
      data.cross_nonneg data.cross_polynomial_nonneg data.effective_pole_nonneg (data.three_effective_pole_cap rfl)
      data.first_source_simple data.first_factor data.second_factor data.wronskian
      (hep_of n) (by simpa [TerminalSiteKind.lowAllowance] using data.determinant_lower)
      hsc hpe (by simpa [TerminalSiteKind.lowAllowance] using data.middle_plane) hpb
      data.cross_formula (hcr_of data)
      data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
      (by have := data.three_resultant rfl; omega) hg32 hzd0 (by have hz := data.originY1 rfl; rw [if_pos rootPos] at hz; exact hz)
    apply le_min
    · unfold TerminalPointNumbers.logFirst TerminalPointNumbers.signedCost; linarith only [h1]
    · unfold TerminalPointNumbers.logSecond TerminalPointNumbers.signedCost; linarith only [h2]
  | one =>
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.logTightBonus, mul_one] at hsc hpe hpb ⊢
    have h1 := logTight6413_one_near_first
      n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
      n.firstDenominator n.secondDenominator n.crossOrder n.crossPolynomial n.effectivePole
      n.initialSource n.finalSource n.secondCoefficient n.wronskianOrder n.determinant
      n.determinantRoot n.shiftedLoss n.firstDirection n.firstCompanion n.terminalDenominator
      n.terminalVOrder n.resultantDirection n.halfPole (n.middlePayment 1)
      data.leading_nonneg (by simpa [TerminalSiteKind.lowAllowance] using data.middle_lower)
      (by simpa [TerminalSiteKind.lowAllowance] using data.source_lower)
      data.first_numerator_nonneg data.second_numerator_nonneg
      data.first_denominator_nonneg data.second_denominator_nonneg
      data.cross_nonneg data.cross_polynomial_nonneg data.effective_pole_nonneg data.effective_pole_cap
      data.first_source_simple data.first_factor data.second_factor data.wronskian
      (hep_of n) (by simpa [TerminalSiteKind.lowAllowance] using data.determinant_lower)
      hsc hpe (by simpa [TerminalSiteKind.lowAllowance] using data.middle_plane) hpb
      data.cross_formula (hcr_of data)
      data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
      (by have := data.one_resultant rfl; omega) hg32 hzd0 (by have hz := data.originY1 rfl; rw [if_pos rootPos] at hz; exact hz)
    have h2 := logTight6413_one_near_second
      n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
      n.firstDenominator n.secondDenominator n.crossOrder n.crossPolynomial n.effectivePole
      n.initialSource n.finalSource n.secondCoefficient n.wronskianOrder n.determinant
      n.determinantRoot n.shiftedLoss n.firstDirection n.firstCompanion n.terminalDenominator
      n.terminalVOrder n.resultantDirection n.halfPole (n.middlePayment 1)
      data.leading_nonneg (by simpa [TerminalSiteKind.lowAllowance] using data.middle_lower)
      (by simpa [TerminalSiteKind.lowAllowance] using data.source_lower)
      data.first_numerator_nonneg data.second_numerator_nonneg
      data.first_denominator_nonneg data.second_denominator_nonneg
      data.cross_nonneg data.cross_polynomial_nonneg data.effective_pole_nonneg data.effective_pole_cap
      data.first_source_simple data.first_factor data.second_factor data.wronskian
      (hep_of n) (by simpa [TerminalSiteKind.lowAllowance] using data.determinant_lower)
      hsc hpe (by simpa [TerminalSiteKind.lowAllowance] using data.middle_plane) hpb
      data.cross_formula (hcr_of data)
      data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
      (by have := data.one_resultant rfl; omega) hg32 hzd0 (by have hz := data.originY1 rfl; rw [if_pos rootPos] at hz; exact hz)
    apply le_min
    · unfold TerminalPointNumbers.logFirst TerminalPointNumbers.signedCost; linarith only [h1]
    · unfold TerminalPointNumbers.logSecond TerminalPointNumbers.signedCost; linarith only [h2]
  | zero =>
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.logTightBonus, mul_one] at hsc hpe hpb ⊢
    have h1 := logTight6413_zero_near_first
      n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
      n.firstDenominator n.secondDenominator n.crossOrder n.crossPolynomial n.effectivePole
      n.initialSource n.finalSource n.secondCoefficient n.wronskianOrder n.determinant
      n.determinantRoot n.shiftedLoss n.firstDirection n.firstCompanion n.terminalDenominator
      n.terminalVOrder n.resultantDirection n.halfPole (n.middlePayment 1)
      data.leading_nonneg (by simpa [TerminalSiteKind.lowAllowance] using data.middle_lower)
      (by simpa [TerminalSiteKind.lowAllowance] using data.source_lower)
      data.first_numerator_nonneg data.second_numerator_nonneg
      data.first_denominator_nonneg data.second_denominator_nonneg
      data.cross_nonneg data.cross_polynomial_nonneg data.effective_pole_nonneg data.effective_pole_cap
      data.first_source_simple data.first_factor data.second_factor data.wronskian
      (hep_of n) (by simpa [TerminalSiteKind.lowAllowance] using data.determinant_lower)
      hsc hpe (by simpa [TerminalSiteKind.lowAllowance] using data.middle_plane) hpb
      data.cross_formula (hcr_of data)
      data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
      (by have := data.zero_resultant rfl; omega) hg32 hzd0 (by have hz := data.originY1 rfl; rw [if_pos rootPos] at hz; exact hz)
    have h2 := logTight6413_zero_near_second
      n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
      n.firstDenominator n.secondDenominator n.crossOrder n.crossPolynomial n.effectivePole
      n.initialSource n.finalSource n.secondCoefficient n.wronskianOrder n.determinant
      n.determinantRoot n.shiftedLoss n.firstDirection n.firstCompanion n.terminalDenominator
      n.terminalVOrder n.resultantDirection n.halfPole (n.middlePayment 1)
      data.leading_nonneg (by simpa [TerminalSiteKind.lowAllowance] using data.middle_lower)
      (by simpa [TerminalSiteKind.lowAllowance] using data.source_lower)
      data.first_numerator_nonneg data.second_numerator_nonneg
      data.first_denominator_nonneg data.second_denominator_nonneg
      data.cross_nonneg data.cross_polynomial_nonneg data.effective_pole_nonneg data.effective_pole_cap
      data.first_source_simple data.first_factor data.second_factor data.wronskian
      (hep_of n) (by simpa [TerminalSiteKind.lowAllowance] using data.determinant_lower)
      hsc hpe (by simpa [TerminalSiteKind.lowAllowance] using data.middle_plane) hpb
      data.cross_formula (hcr_of data)
      data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
      (by have := data.zero_resultant rfl; omega) hg32 hzd0 (by have hz := data.originY1 rfl; rw [if_pos rootPos] at hz; exact hz)
    apply le_min
    · unfold TerminalPointNumbers.logFirst TerminalPointNumbers.signedCost; linarith only [h1]
    · unfold TerminalPointNumbers.logSecond TerminalPointNumbers.signedCost; linarith only [h2]

theorem TerminalPointRows.log_tight_away {k : TerminalSiteKind} {n : TerminalPointNumbers}
    (data : TerminalPointRows k n) (rootZero : n.secondNumerator = 0) :
    2 * n.secondNumerator + k.logTightBonus - 8 * n.terminalDenominator + n.signedCost - 3 * n.finalSource +
      2 * |n.logSigma| ≤ 0 := by
  have hsc := hsc_of data
  have hpe := hpe_of data
  have hpb := hpb_of (k := k) (n := n)
  cases k with
  | exterior =>
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.logTightBonus, mul_zero, add_zero, sub_zero] at hsc hpe hpb ⊢
    have h1 := logTight6413_exterior_away_plus
      n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
      n.firstDenominator n.secondDenominator n.crossOrder n.crossPolynomial n.effectivePole
      n.initialSource n.finalSource n.secondCoefficient n.wronskianOrder n.determinant
      n.determinantRoot n.shiftedLoss n.firstDirection n.firstCompanion n.terminalDenominator
      n.terminalVOrder n.resultantDirection n.halfPole (n.middlePayment 0)
      data.leading_nonneg (by simpa [TerminalSiteKind.lowAllowance] using data.middle_lower)
      (by simpa [TerminalSiteKind.lowAllowance] using data.source_lower)
      data.first_numerator_nonneg data.second_numerator_nonneg
      data.first_denominator_nonneg data.second_denominator_nonneg
      data.cross_nonneg data.cross_polynomial_nonneg data.effective_pole_nonneg data.effective_pole_cap
      data.first_source_simple data.first_factor data.second_factor data.wronskian
      (hep_of n) (by simpa [TerminalSiteKind.lowAllowance] using data.determinant_lower)
      hsc hpe (by simpa [TerminalSiteKind.lowAllowance] using data.middle_plane) hpb
      data.cross_formula (hcr_of data)
      data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
       rootZero data.second_source_simple
    have h2 := logTight6413_exterior_away_minus
      n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
      n.firstDenominator n.secondDenominator n.crossOrder n.crossPolynomial n.effectivePole
      n.initialSource n.finalSource n.secondCoefficient n.wronskianOrder n.determinant
      n.determinantRoot n.shiftedLoss n.firstDirection n.firstCompanion n.terminalDenominator
      n.terminalVOrder n.resultantDirection n.halfPole (n.middlePayment 0)
      data.leading_nonneg (by simpa [TerminalSiteKind.lowAllowance] using data.middle_lower)
      (by simpa [TerminalSiteKind.lowAllowance] using data.source_lower)
      data.first_numerator_nonneg data.second_numerator_nonneg
      data.first_denominator_nonneg data.second_denominator_nonneg
      data.cross_nonneg data.cross_polynomial_nonneg data.effective_pole_nonneg data.effective_pole_cap
      data.first_source_simple data.first_factor data.second_factor data.wronskian
      (hep_of n) (by simpa [TerminalSiteKind.lowAllowance] using data.determinant_lower)
      hsc hpe (by simpa [TerminalSiteKind.lowAllowance] using data.middle_plane) hpb
      data.cross_formula (hcr_of data)
      data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
       rootZero data.second_source_simple
    unfold TerminalPointNumbers.logSigma TerminalPointNumbers.signedCost
    rcases le_total 0 (3 * n.determinantRoot - 2 * n.terminalDenominator - n.resultantDirection - n.finalSource) with hs | hs
    · rw [abs_of_nonneg hs]; linarith only [h1]
    · rw [abs_of_nonpos hs]; linarith only [h2]
  | high =>
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.logTightBonus, mul_zero, add_zero, sub_zero] at hsc hpe hpb ⊢
    have h1 := logTight6413_high_away_plus
      n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
      n.firstDenominator n.secondDenominator n.crossOrder n.crossPolynomial n.effectivePole
      n.initialSource n.finalSource n.secondCoefficient n.wronskianOrder n.determinant
      n.determinantRoot n.shiftedLoss n.firstDirection n.firstCompanion n.terminalDenominator
      n.terminalVOrder n.resultantDirection n.halfPole (n.middlePayment 0)
      (data.high_leading rfl) (by simpa [TerminalSiteKind.lowAllowance] using data.middle_lower)
      (by simpa [TerminalSiteKind.lowAllowance] using data.source_lower)
      data.first_numerator_nonneg data.second_numerator_nonneg
      data.first_denominator_nonneg data.second_denominator_nonneg
      data.cross_nonneg data.cross_polynomial_nonneg data.effective_pole_nonneg data.effective_pole_cap
      data.first_source_simple data.first_factor data.second_factor data.wronskian
      (hep_of n) (by simpa [TerminalSiteKind.lowAllowance] using data.determinant_lower)
      hsc hpe (by simpa [TerminalSiteKind.lowAllowance] using data.middle_plane) hpb
      data.cross_formula (hcr_of data)
      data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
      (by have := data.high_resultant rfl (Or.inl rfl); omega) rootZero (by have hz := data.originY1 rfl; rw [rootZero] at hz; simpa using hz)
    have h2 := logTight6413_high_away_minus
      n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
      n.firstDenominator n.secondDenominator n.crossOrder n.crossPolynomial n.effectivePole
      n.initialSource n.finalSource n.secondCoefficient n.wronskianOrder n.determinant
      n.determinantRoot n.shiftedLoss n.firstDirection n.firstCompanion n.terminalDenominator
      n.terminalVOrder n.resultantDirection n.halfPole (n.middlePayment 0)
      (data.high_leading rfl) (by simpa [TerminalSiteKind.lowAllowance] using data.middle_lower)
      (by simpa [TerminalSiteKind.lowAllowance] using data.source_lower)
      data.first_numerator_nonneg data.second_numerator_nonneg
      data.first_denominator_nonneg data.second_denominator_nonneg
      data.cross_nonneg data.cross_polynomial_nonneg data.effective_pole_nonneg data.effective_pole_cap
      data.first_source_simple data.first_factor data.second_factor data.wronskian
      (hep_of n) (by simpa [TerminalSiteKind.lowAllowance] using data.determinant_lower)
      hsc hpe (by simpa [TerminalSiteKind.lowAllowance] using data.middle_plane) hpb
      data.cross_formula (hcr_of data)
      data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
      (by have := data.high_resultant rfl (Or.inl rfl); omega) rootZero (by have hz := data.originY1 rfl; rw [rootZero] at hz; simpa using hz)
    unfold TerminalPointNumbers.logSigma TerminalPointNumbers.signedCost
    rcases le_total 0 (3 * n.determinantRoot - 2 * n.terminalDenominator - n.resultantDirection - n.finalSource) with hs | hs
    · rw [abs_of_nonneg hs]; linarith only [h1]
    · rw [abs_of_nonpos hs]; linarith only [h2]
  | exception =>
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.logTightBonus, mul_zero, add_zero, sub_zero] at hsc hpe hpb ⊢
    have h1 := logTight6413_exception_away_plus
      n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
      n.firstDenominator n.secondDenominator n.crossOrder n.crossPolynomial n.effectivePole
      n.initialSource n.finalSource n.secondCoefficient n.wronskianOrder n.determinant
      n.determinantRoot n.shiftedLoss n.firstDirection n.firstCompanion n.terminalDenominator
      n.terminalVOrder n.resultantDirection n.halfPole (n.middlePayment 0)
      (data.exception_leading rfl) (by simpa [TerminalSiteKind.lowAllowance] using data.middle_lower)
      (by simpa [TerminalSiteKind.lowAllowance] using data.source_lower)
      data.first_numerator_nonneg data.second_numerator_nonneg
      data.first_denominator_nonneg data.second_denominator_nonneg
      data.cross_nonneg data.cross_polynomial_nonneg data.effective_pole_nonneg data.effective_pole_cap
      data.first_source_simple data.first_factor data.second_factor data.wronskian
      (hep_of n) (by simpa [TerminalSiteKind.lowAllowance] using data.determinant_lower)
      hsc hpe (by simpa [TerminalSiteKind.lowAllowance] using data.middle_plane) hpb
      data.cross_formula (hcr_of data)
      data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
      (by have := data.high_resultant rfl (Or.inr (Or.inl rfl)); omega) rootZero (by have hz := data.originY1 rfl; rw [rootZero] at hz; simpa using hz)
    have h2 := logTight6413_exception_away_minus
      n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
      n.firstDenominator n.secondDenominator n.crossOrder n.crossPolynomial n.effectivePole
      n.initialSource n.finalSource n.secondCoefficient n.wronskianOrder n.determinant
      n.determinantRoot n.shiftedLoss n.firstDirection n.firstCompanion n.terminalDenominator
      n.terminalVOrder n.resultantDirection n.halfPole (n.middlePayment 0)
      (data.exception_leading rfl) (by simpa [TerminalSiteKind.lowAllowance] using data.middle_lower)
      (by simpa [TerminalSiteKind.lowAllowance] using data.source_lower)
      data.first_numerator_nonneg data.second_numerator_nonneg
      data.first_denominator_nonneg data.second_denominator_nonneg
      data.cross_nonneg data.cross_polynomial_nonneg data.effective_pole_nonneg data.effective_pole_cap
      data.first_source_simple data.first_factor data.second_factor data.wronskian
      (hep_of n) (by simpa [TerminalSiteKind.lowAllowance] using data.determinant_lower)
      hsc hpe (by simpa [TerminalSiteKind.lowAllowance] using data.middle_plane) hpb
      data.cross_formula (hcr_of data)
      data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
      (by have := data.high_resultant rfl (Or.inr (Or.inl rfl)); omega) rootZero (by have hz := data.originY1 rfl; rw [rootZero] at hz; simpa using hz)
    unfold TerminalPointNumbers.logSigma TerminalPointNumbers.signedCost
    rcases le_total 0 (3 * n.determinantRoot - 2 * n.terminalDenominator - n.resultantDirection - n.finalSource) with hs | hs
    · rw [abs_of_nonneg hs]; linarith only [h1]
    · rw [abs_of_nonpos hs]; linarith only [h2]
  | three =>
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.logTightBonus, mul_zero, add_zero, sub_zero] at hsc hpe hpb ⊢
    have h1 := logTight6413_three_away_plus
      n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
      n.firstDenominator n.secondDenominator n.crossOrder n.crossPolynomial n.effectivePole
      n.initialSource n.finalSource n.secondCoefficient n.wronskianOrder n.determinant
      n.determinantRoot n.shiftedLoss n.firstDirection n.firstCompanion n.terminalDenominator
      n.terminalVOrder n.resultantDirection n.halfPole (n.middlePayment 0)
      (data.three_leading rfl) (data.three_middle rfl)
      (by simpa [TerminalSiteKind.lowAllowance] using data.source_lower)
      data.first_numerator_nonneg data.second_numerator_nonneg
      data.first_denominator_nonneg data.second_denominator_nonneg
      data.cross_nonneg data.cross_polynomial_nonneg data.effective_pole_nonneg (data.three_effective_pole_cap rfl)
      data.first_source_simple data.first_factor data.second_factor data.wronskian
      (hep_of n) (by simpa [TerminalSiteKind.lowAllowance] using data.determinant_lower)
      hsc hpe (by simpa [TerminalSiteKind.lowAllowance] using data.middle_plane) hpb
      data.cross_formula (hcr_of data)
      data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
      (by have := data.three_resultant rfl; omega) rootZero (by have hz := data.originY1 rfl; rw [rootZero] at hz; simpa using hz)
    have h2 := logTight6413_three_away_minus
      n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
      n.firstDenominator n.secondDenominator n.crossOrder n.crossPolynomial n.effectivePole
      n.initialSource n.finalSource n.secondCoefficient n.wronskianOrder n.determinant
      n.determinantRoot n.shiftedLoss n.firstDirection n.firstCompanion n.terminalDenominator
      n.terminalVOrder n.resultantDirection n.halfPole (n.middlePayment 0)
      (data.three_leading rfl) (data.three_middle rfl)
      (by simpa [TerminalSiteKind.lowAllowance] using data.source_lower)
      data.first_numerator_nonneg data.second_numerator_nonneg
      data.first_denominator_nonneg data.second_denominator_nonneg
      data.cross_nonneg data.cross_polynomial_nonneg data.effective_pole_nonneg (data.three_effective_pole_cap rfl)
      data.first_source_simple data.first_factor data.second_factor data.wronskian
      (hep_of n) (by simpa [TerminalSiteKind.lowAllowance] using data.determinant_lower)
      hsc hpe (by simpa [TerminalSiteKind.lowAllowance] using data.middle_plane) hpb
      data.cross_formula (hcr_of data)
      data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
      (by have := data.three_resultant rfl; omega) rootZero (by have hz := data.originY1 rfl; rw [rootZero] at hz; simpa using hz)
    unfold TerminalPointNumbers.logSigma TerminalPointNumbers.signedCost
    rcases le_total 0 (3 * n.determinantRoot - 2 * n.terminalDenominator - n.resultantDirection - n.finalSource) with hs | hs
    · rw [abs_of_nonneg hs]; linarith only [h1]
    · rw [abs_of_nonpos hs]; linarith only [h2]
  | one =>
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.logTightBonus, mul_one] at hsc hpe hpb ⊢
    have h1 := logTight6413_one_away_plus
      n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
      n.firstDenominator n.secondDenominator n.crossOrder n.crossPolynomial n.effectivePole
      n.initialSource n.finalSource n.secondCoefficient n.wronskianOrder n.determinant
      n.determinantRoot n.shiftedLoss n.firstDirection n.firstCompanion n.terminalDenominator
      n.terminalVOrder n.resultantDirection n.halfPole (n.middlePayment 1)
      data.leading_nonneg (by simpa [TerminalSiteKind.lowAllowance] using data.middle_lower)
      (by simpa [TerminalSiteKind.lowAllowance] using data.source_lower)
      data.first_numerator_nonneg data.second_numerator_nonneg
      data.first_denominator_nonneg data.second_denominator_nonneg
      data.cross_nonneg data.cross_polynomial_nonneg data.effective_pole_nonneg data.effective_pole_cap
      data.first_source_simple data.first_factor data.second_factor data.wronskian
      (hep_of n) (by simpa [TerminalSiteKind.lowAllowance] using data.determinant_lower)
      hsc hpe (by simpa [TerminalSiteKind.lowAllowance] using data.middle_plane) hpb
      data.cross_formula (hcr_of data)
      data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
      (by have := data.one_resultant rfl; omega) rootZero (by have hz := data.originY1 rfl; rw [rootZero] at hz; simpa using hz)
    have h2 := logTight6413_one_away_minus
      n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
      n.firstDenominator n.secondDenominator n.crossOrder n.crossPolynomial n.effectivePole
      n.initialSource n.finalSource n.secondCoefficient n.wronskianOrder n.determinant
      n.determinantRoot n.shiftedLoss n.firstDirection n.firstCompanion n.terminalDenominator
      n.terminalVOrder n.resultantDirection n.halfPole (n.middlePayment 1)
      data.leading_nonneg (by simpa [TerminalSiteKind.lowAllowance] using data.middle_lower)
      (by simpa [TerminalSiteKind.lowAllowance] using data.source_lower)
      data.first_numerator_nonneg data.second_numerator_nonneg
      data.first_denominator_nonneg data.second_denominator_nonneg
      data.cross_nonneg data.cross_polynomial_nonneg data.effective_pole_nonneg data.effective_pole_cap
      data.first_source_simple data.first_factor data.second_factor data.wronskian
      (hep_of n) (by simpa [TerminalSiteKind.lowAllowance] using data.determinant_lower)
      hsc hpe (by simpa [TerminalSiteKind.lowAllowance] using data.middle_plane) hpb
      data.cross_formula (hcr_of data)
      data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
      (by have := data.one_resultant rfl; omega) rootZero (by have hz := data.originY1 rfl; rw [rootZero] at hz; simpa using hz)
    unfold TerminalPointNumbers.logSigma TerminalPointNumbers.signedCost
    rcases le_total 0 (3 * n.determinantRoot - 2 * n.terminalDenominator - n.resultantDirection - n.finalSource) with hs | hs
    · rw [abs_of_nonneg hs]; linarith only [h1]
    · rw [abs_of_nonpos hs]; linarith only [h2]
  | zero =>
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.logTightBonus, mul_one] at hsc hpe hpb ⊢
    have h1 := logTight6413_zero_away_plus
      n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
      n.firstDenominator n.secondDenominator n.crossOrder n.crossPolynomial n.effectivePole
      n.initialSource n.finalSource n.secondCoefficient n.wronskianOrder n.determinant
      n.determinantRoot n.shiftedLoss n.firstDirection n.firstCompanion n.terminalDenominator
      n.terminalVOrder n.resultantDirection n.halfPole (n.middlePayment 1)
      data.leading_nonneg (by simpa [TerminalSiteKind.lowAllowance] using data.middle_lower)
      (by simpa [TerminalSiteKind.lowAllowance] using data.source_lower)
      data.first_numerator_nonneg data.second_numerator_nonneg
      data.first_denominator_nonneg data.second_denominator_nonneg
      data.cross_nonneg data.cross_polynomial_nonneg data.effective_pole_nonneg data.effective_pole_cap
      data.first_source_simple data.first_factor data.second_factor data.wronskian
      (hep_of n) (by simpa [TerminalSiteKind.lowAllowance] using data.determinant_lower)
      hsc hpe (by simpa [TerminalSiteKind.lowAllowance] using data.middle_plane) hpb
      data.cross_formula (hcr_of data)
      data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
      (by have := data.zero_resultant rfl; omega) rootZero (by have hz := data.originY1 rfl; rw [rootZero] at hz; simpa using hz)
    have h2 := logTight6413_zero_away_minus
      n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
      n.firstDenominator n.secondDenominator n.crossOrder n.crossPolynomial n.effectivePole
      n.initialSource n.finalSource n.secondCoefficient n.wronskianOrder n.determinant
      n.determinantRoot n.shiftedLoss n.firstDirection n.firstCompanion n.terminalDenominator
      n.terminalVOrder n.resultantDirection n.halfPole (n.middlePayment 1)
      data.leading_nonneg (by simpa [TerminalSiteKind.lowAllowance] using data.middle_lower)
      (by simpa [TerminalSiteKind.lowAllowance] using data.source_lower)
      data.first_numerator_nonneg data.second_numerator_nonneg
      data.first_denominator_nonneg data.second_denominator_nonneg
      data.cross_nonneg data.cross_polynomial_nonneg data.effective_pole_nonneg data.effective_pole_cap
      data.first_source_simple data.first_factor data.second_factor data.wronskian
      (hep_of n) (by simpa [TerminalSiteKind.lowAllowance] using data.determinant_lower)
      hsc hpe (by simpa [TerminalSiteKind.lowAllowance] using data.middle_plane) hpb
      data.cross_formula (hcr_of data)
      data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
      (by have := data.zero_resultant rfl; omega) rootZero (by have hz := data.originY1 rfl; rw [rootZero] at hz; simpa using hz)
    unfold TerminalPointNumbers.logSigma TerminalPointNumbers.signedCost
    rcases le_total 0 (3 * n.determinantRoot - 2 * n.terminalDenominator - n.resultantDirection - n.finalSource) with hs | hs
    · rw [abs_of_nonneg hs]; linarith only [h1]
    · rw [abs_of_nonpos hs]; linarith only [h2]

/-- Scaled pointwise logarithmic estimate for doubled target (`8*I` scale). -/
theorem terminal_log_site_tight {F : Type*} [Field F] [CharP F 2] [PerfectRing F 2]
    (x : F) {U v : FractionRing F[X]} (vn : v ≠ 0)
    (dv : rationalDerivative v ≠ 0) (j : ℕ) (eq : U = v ^ (2 ^ j))
    (g target denOrder sigma : ℤ)
    (gn : 0 ≤ g) (denDiv : 8 * ((2 ^ j : ℕ) : ℤ) ∣ denOrder)
    (order : 4 * ord x U = denOrder + sigma)
    (near : 0 < g → 0 < target → target ≤ 8 * ord x (U + 1))
    (away : g = 0 → target + 2 * |sigma| ≤ 0) :
    target - (if 0 < g then 8 * ((2 ^ j : ℕ) : ℤ) else 0) ≤
      8 * ((2 ^ j : ℕ) : ℤ) * ord x (rationalDerivative v / v) := by
  let I : ℤ := (2 ^ j : ℕ)
  let m := ord x (rationalDerivative v / v)
  have ip : 0 < I := by dsimp only [I]; positivity
  have vl : -(ord x v % 2) ≤ m := terminal_log_lower x vn dv
  have min : -1 ≤ m := by omega
  have mn := mul_le_mul_of_nonneg_left min (show 0 ≤ 8 * I by omega)
  have n : v + 1 ≠ 0 := by
    intro z
    apply dv
    have t := (eq_neg_of_add_eq_zero_left z).trans (CharTwo.neg_eq _)
    rw [t, ← map_one (algebraMap F[X] (FractionRing F[X])), rationalDerivative_algebraMap, derivative_one, map_zero]
  have uz : U + 1 = (v + 1) ^ (2 ^ j) := by rw [eq, add_pow_char_pow _ _ 2 j, one_pow]
  have od : ord x U = I * ord x v := by rw [eq, ord_pow x vn] <;> rfl
  have ou : ord x (U + 1) = I * ord x (v + 1) := by rw [uz, ord_pow x n] <;> rfl
  by_cases gp : 0 < g
  · rw [ite_eq_left gp]
    change target - 8 * I ≤ 8 * I * m
    by_cases tp : 0 < target
    · have a := near gp tp
      rw [ou] at a
      have vpos : 0 < ord x (v + 1) := by
        by_contra! lo
        have cp := mul_nonpos_of_nonneg_of_nonpos ip.le lo
        linarith only [cp, a, tp]
      have b := terminal_log_near x vn dv n vpos
      have b' := mul_le_mul_of_nonneg_left b (show 0 ≤ 8 * I by omega)
      change 8 * I * (ord x (v + 1) - 1) ≤ 8 * I * m at b'
      nlinarith only [a, b']
    · nlinarith only [tp, mn]
  · have gz : g = 0 := by omega
    rw [ite_eq_right gp, sub_zero]
    have a := away gz
    change target ≤ 8 * I * m
    by_cases mz : 0 ≤ m
    · have abs := abs_nonneg sigma
      have b := mul_nonneg (show 0 ≤ 8 * I by omega) mz
      linarith only [a, abs, b]
    have me : m = -1 := by omega
    have odd : ord x v % 2 = 1 := by omega
    obtain ⟨z, dz⟩ := denDiv
    change denOrder = 8 * I * z at dz
    have s : sigma = (4 * I) * (ord x v - 2 * z) := by
      rw [od, dz] at order
      nlinarith only [order]
    have non : ord x v - 2 * z ≠ 0 := by omega
    have w : 1 ≤ |ord x v - 2 * z| := by
      rcases le_total 0 (ord x v - 2 * z) with h | h
      · rw [abs_of_nonneg h]; omega
      · rw [abs_of_nonpos h]; omega
    have h := mul_le_mul_of_nonneg_left w (show 0 ≤ 4 * I by omega)
    rw [s, abs_mul, abs_of_nonneg (show 0 ≤ 4 * I by omega)] at a
    rw [me]
    nlinarith only [a, h]

/-- Global summed tight logarithmic budget for `2*G - 8*D + C - 3*Y`. -/
theorem terminal_power_of_log_budget_tight {F : Type*} [Field F] [CharP F 2] [PerfectRing F 2] [IsAlgClosed F]
    (U : FractionRing F[X]) (j : ℕ) (hi : 5 ≤ j) (G_p D_p C_p Y_p : FractionRing F[X])
    (bonus denOrder sigma : F → ℤ)
    (gn : ∀ x, 0 ≤ ord x G_p)
    (gdiv : ∀ x, ((2 ^ j : ℕ) : ℤ) ∣ ord x G_p)
    (ddiv : ∀ x, ((2 ^ j : ℕ) : ℤ) ∣ denOrder x)
    (order : ∀ x, 4 * ord x U = denOrder x + sigma x)
    (near : ∀ x, let target := 2 * ord x G_p + bonus x - 8 * ord x D_p + ord x C_p - 3 * ord x Y_p;
      0 < ord x G_p → 0 < target → target ≤ 8 * ord x (U + 1))
    (away : ∀ x, ord x G_p = 0 → bonus x - 8 * ord x D_p + ord x C_p - 3 * ord x Y_p + 2 * |sigma x| ≤ 0)
    (markers : Finset F) (bonus_zero : ∀ x ∉ markers, bonus x = 0)
    (lower : ℤ)
    (total : lower ≤ ∑ x ∈ markers, bonus x)
    (positive : 0 < 7 * spatialDegree G_p - 32 * spatialDegree D_p + 4 * spatialDegree C_p - 12 * spatialDegree Y_p + 4 * lower) :
    ∃ V : FractionRing F[X], U = V ^ (2 ^ (j - 4)) := by
  rcases terminal_power_or_derivative U (j - 4) with h | ⟨i, ih, v, dv, eq⟩
  · exact h
  have vn : v ≠ 0 := fun z => dv (by
    rw [z, ← map_zero (algebraMap F[X] (FractionRing F[X])), rationalDerivative_algebraMap, derivative_zero, map_zero])
  let I : ℤ := (2 ^ i : ℕ)
  let H : ℤ := (2 ^ j : ℕ)
  let log := rationalDerivative v / v
  let sites := (terminalSupport G_p ∪ terminalSupport D_p) ∪
    ((terminalSupport C_p ∪ terminalSupport Y_p) ∪ (terminalSupport log ∪ markers))
  have gs : terminalSupport G_p ⊆ sites := Finset.subset_union_left.trans Finset.subset_union_left
  have ds : terminalSupport D_p ⊆ sites := Finset.subset_union_right.trans Finset.subset_union_left
  have cs : terminalSupport C_p ⊆ sites :=
    Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_right)
  have ys : terminalSupport Y_p ⊆ sites :=
    Finset.subset_union_right.trans (Finset.subset_union_left.trans Finset.subset_union_right)
  have ls : terminalSupport log ⊆ sites :=
    Finset.subset_union_left.trans (Finset.subset_union_right.trans Finset.subset_union_right)
  have ms : markers ⊆ sites :=
    Finset.subset_union_right.trans (Finset.subset_union_right.trans Finset.subset_union_right)
  have ip : 0 < I := by dsimp only [I]; positivity
  have jd : i + 5 ≤ j := by omega
  have h32 : 32 * I ≤ H := by
    calc
      32 * I = ((2 ^ (i + 5) : ℕ) : ℤ) := by unfold I; rw [pow_add, Nat.cast_mul]; ring
      _ ≤ H := by unfold H; exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) jd)
  have hdvd : 8 * I ∣ H := by
    have eq₁ : 8 * I = ((2 ^ (i + 3) : ℕ) : ℤ) := by unfold I; rw [pow_add, Nat.cast_mul]; ring
    rw [eq₁]
    unfold H
    exact_mod_cast pow_dvd_pow 2 (show i + 3 ≤ j by omega)
  have haway (x : F) (zero : ord x G_p = 0) :
      2 * ord x G_p + bonus x - 8 * ord x D_p + ord x C_p - 3 * ord x Y_p + 2 * |sigma x| ≤ 0 := by
    rw [zero, mul_zero, zero_add]
    exact away x zero
  have localProof (x : F) (_ : x ∈ sites) :
      2 * ord x G_p + bonus x - 8 * ord x D_p + ord x C_p - 3 * ord x Y_p -
        (if 0 < ord x G_p then 8 * I else 0) ≤ 8 * I * ord x log :=
    terminal_log_site_tight x vn dv i eq _ _ _ _ (gn x) (hdvd.trans (ddiv x))
      (order x) (near x) (haway x)
  have allowance (x : F) (_ : x ∈ sites) : 4 * (if 0 < ord x G_p then 8 * I else 0) ≤ ord x G_p := by
    by_cases gp : 0 < ord x G_p
    · rw [ite_eq_left gp]
      have dv : H ∣ ord x G_p := gdiv x
      have h := Int.le_of_dvd gp dv
      linarith only [h, h32]
    · rw [ite_eq_right gp, mul_zero]
      exact gn x
  have lsum := Finset.sum_le_sum localProof
  have asum := Finset.sum_le_sum allowance
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    terminal_sum_degree _ _ gs, terminal_sum_degree _ _ ds, terminal_sum_degree _ _ cs,
    terminal_sum_degree _ _ ys, terminal_sum_degree _ _ ls] at lsum asum
  have b : (∑ x ∈ sites, bonus x) = ∑ x ∈ markers, bonus x :=
    (Finset.sum_subset ms (fun x _ h => bonus_zero x h)).symm
  rw [b] at lsum
  have dl : spatialDegree log ≤ -1 := terminal_log_degree vn dv
  have neg := mul_le_mul_of_nonneg_left dl (show 0 ≤ 8 * I by omega)
  nlinarith only [lsum, asum, total, positive, neg, ip]

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)

noncomputable def terminalTransportLogTightBonus (D : KerD45Data) (x : L) : ℤ :=
  6 * alphaThreeCredit D x - 4 * terminalSiteCredit (fun i => D.k i = 1) x -
    6 * terminalSiteCredit (fun i => D.k i = 0) x

noncomputable def terminalTransportLogTightSites (D : KerD45Data) : Finset L :=
  alphaThreeSites D ∪ (terminalMarkedSites (fun i => D.k i = 1) ∪ terminalMarkedSites (fun i => D.k i = 0))

theorem terminalTransportLogTightBonus_zero (D : KerD45Data) (x : L)
    (out : x ∉ terminalTransportLogTightSites D) : terminalTransportLogTightBonus D x = 0 := by
  have ht : x ∉ alphaThreeSites D := fun h => out (Finset.mem_union_left _ h)
  have ho : x ∉ terminalMarkedSites (fun i => D.k i = 1) :=
    fun h => out (Finset.mem_union_right _ (Finset.mem_union_left _ h))
  have hz : x ∉ terminalMarkedSites (fun i => D.k i = 0) :=
    fun h => out (Finset.mem_union_right _ (Finset.mem_union_right _ h))
  simp only [terminalTransportLogTightBonus, alphaThreeCredit, terminalSiteCredit, ht, ho, hz,
    ite_false, mul_zero, sub_zero]

private theorem one_card_tight (D : KerD45Data) :
    (@Finset.filter I (fun i : I => D.k i = 1) (fun _ => Classical.propDecidable _) Finset.univ).card = D.n1 := by
  unfold KerD45Data.n1
  apply congrArg Finset.card
  ext i
  simp only [Finset.mem_filter]

private theorem zero_card_tight (D : KerD45Data) :
    (@Finset.filter I (fun i : I => D.k i = 0) (fun _ => Classical.propDecidable _) Finset.univ).card = D.n0 := by
  unfold KerD45Data.n0
  apply congrArg Finset.card
  ext i
  simp only [Finset.mem_filter]

theorem terminalTransportLogTightBonus_sum (D : KerD45Data) (cap : ∀ i, D.k i ≤ 3) :
    6 * (D.n3 : ℤ) - 4 * (D.n1 : ℤ) - 6 * (D.n0 : ℤ) ≤
      ∑ x ∈ terminalTransportLogTightSites D, terminalTransportLogTightBonus D x := by
  let s := terminalTransportLogTightSites D
  have ht : alphaThreeSites D ⊆ s := Finset.subset_union_left
  have ho : terminalMarkedSites (fun i => D.k i = 1) ⊆ s :=
    Finset.subset_union_left.trans Finset.subset_union_right
  have hz : terminalMarkedSites (fun i => D.k i = 0) ⊆ s :=
    Finset.subset_union_right.trans Finset.subset_union_right
  change _ ≤ ∑ x ∈ s, terminalTransportLogTightBonus D x
  unfold terminalTransportLogTightBonus
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [sum_three_credit D cap s ht, sum_terminalSiteCredit _ _ ho, sum_terminalSiteCredit _ _ hz,
    one_card_tight, zero_card_tight]

theorem site_logTightBonus {D : KerD45Data} {z : L} {k : TerminalSiteKind}
    (atSite : TerminalSiteAt D z k) :
    k.logTightBonus = terminalTransportLogTightBonus D z := by
  have t := atSite.site_values.2.2
  unfold terminalTransportLogTightBonus
  rw [t]
  cases atSite with
  | exterior n =>
    simp only [terminalSiteCredit_exterior _ _ n]; decide
  | high j jj eq _ =>
    simp only [terminalSiteCredit_at _ _ _ jj, eq, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ite_false]; decide
  | exception j jj ex =>
    simp only [terminalSiteCredit_at _ _ _ jj, ex.1, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ite_false]; decide
  | three j jj eq =>
    simp only [terminalSiteCredit_at _ _ _ jj, eq, show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide, ite_false]; decide
  | one j jj eq =>
    simp only [terminalSiteCredit_at _ _ _ jj, eq, show (1 : ℕ) ≠ 0 by decide, ite_true, ite_false]; decide
  | zero j jj eq =>
    simp only [terminalSiteCredit_at _ _ _ jj, eq, show (0 : ℕ) ≠ 1 by decide, ite_true, ite_false]; decide

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5600

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)

private theorem nz_t (f : K[X]) (h : f ≠ 0) : planeMap f ≠ 0 :=
  (_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr h

variable {D : KerD45Data} {s : KerD45Syzygy D} {p q r : K[X]} {R T : E}
variable {A : NativeAlphaData s p q R T}
variable {B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}

noncomputable def terminalLogTightTarget (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (r : K[X]) (bonus : L → ℤ) (x : L) : ℤ :=
  2 * ord x (ext (planeMap (A.secondG B))) + bonus x - 8 * ord x (ext (A.terminalD B)) +
    ord x (ext (terminalCost s p q r)) - 3 * ord x (ext (A.terminalY B))

structure TerminalLogTightPlaceRows (data : A.TerminalData B r) (bonus : L → ℤ) : Prop where
  near : ∀ x : L, 0 < ord x (ext (planeMap (A.secondG B))) →
    0 < terminalLogTightTarget A B r bonus x →
    terminalLogTightTarget A B r bonus x ≤
      2 * min (ord x (ext (terminalLogErrA data))) (ord x (ext (terminalLogErrB A B)))
  away : ∀ x : L, ord x (ext (planeMap (A.secondG B))) = 0 →
    terminalLogTightTarget A B r bonus x + 2 * |terminalLogSigma data x| ≤ 0

theorem native_terminal_log_tight_place_rows
    (data : A.TerminalData B r) (p0 : s.P0 ≠ 0) (bn : D.gj 1 ≠ 0) (qn : q ≠ 0)
    (p2 : p ^ 2 = (D.gj 2 * D.gj 0).derivative)
    (q2 : q ^ 2 = (D.gj 2 * D.gj 1).derivative) (r2 : r ^ 2 = (D.gj 1 * D.gj 0).derivative)
    (Tn : T ≠ 0) (norm : (D.f1.map planeMap).eval (planeValue s) / planeMap (D.gj 2) =
      (planeMap Ndom) ^ 3 * R ^ 4 + (planeMap Ndom) ^ 4 * T ^ 4)
    (width : D.W_F + 1 - 5 * wY + 2 * (D.n0 + D.n1) < 433774)
    (cap : ∀ i, D.k i ≤ 3)
    (primitive : ∀ i, D.f0.map (evalRingHom (BinaryIRSProfile.domain i)) ≠ 0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i)) ≠ 0)
    (j : ℕ) (level : 5 ≤ j) (J : K[X]) (Jn : J ≠ 0) (gPow : A.secondG B = J ^ (2 ^ j)) :
    TerminalLogTightPlaceRows data (terminalTransportLogTightBonus D) := by
  have un := native_shifted_quotient_nonzero s p0 q r q2 r2
  have cost (x : L) := terminalCost_order s p q r un data.det_ne x
  constructor
  · intro x pos _
    obtain ⟨kind, site⟩ := exists_terminalSiteAt D cap x
    obtain ⟨m, pr⟩ := data.point_rows p0 bn qn p2 q2 r2 Tn norm width cap primitive x site
    have root32 : (data.pointNumbers x m).secondNumerator % 32 = 0 := by
      have d := terminal_power_multiple j 5 level J Jn x
      change ord x (ext (planeMap (A.secondG B))) % 32 = 0
      rwa [← gPow] at d
    obtain ⟨e1, e2⟩ := terminalLogError_orders data x
    have e1' : ord x (ext (terminalLogErrA data)) = (data.pointNumbers x m).logFirst := by
      rw [e1]
      unfold TerminalPointNumbers.logFirst NativeAlphaData.TerminalData.pointNumbers
      change _ = ord x (ext (planeMap B.den)) + ord x (ext (planeMap (D.gj 2))) +
        ord x (ext data.S) + 2 * (ord x (ext (planeMap (A.secondG B))) -
        3 * ord x (ext (A.terminalD B))) - 2 * ord x (ext (A.terminalV B)) - ord x (ext (A.terminalY B))
      ring
    unfold terminalLogTightTarget
    rw [cost x, ← site_logTightBonus site, e1', e2]
    exact pr.log_tight_near root32 pos
  · intro x zero
    obtain ⟨kind, site⟩ := exists_terminalSiteAt D cap x
    obtain ⟨m, pr⟩ := data.point_rows p0 bn qn p2 q2 r2 Tn norm width cap primitive x site
    unfold terminalLogTightTarget
    rw [cost x, ← site_logTightBonus site]
    exact pr.log_tight_away zero

theorem native_terminal_log_lift_tight (data : A.TerminalData B r)
    (p0 : s.P0 ≠ 0) (q2 : q ^ 2 = (D.gj 2 * D.gj 1).derivative) (r2 : r ^ 2 = (D.gj 1 * D.gj 0).derivative)
    (j : ℕ) (level : 5 ≤ j) (J e : K[X]) (Jn : J ≠ 0)
    (gPow : A.secondG B = J ^ (2 ^ j)) (dPow : B.den = e ^ (2 ^ j))
    (C₄ : EL) (cPow : C₄ ^ 4 = ext (A.terminalV B) * ext data.S * ext (A.terminalY B))
    (bonus : L → ℤ) (localRows : TerminalLogTightPlaceRows data bonus)
    (markers : Finset L) (bonus_zero : ∀ x ∉ markers, bonus x = 0)
    (b : ℤ) (total : b ≤ ∑ x ∈ markers, bonus x)
    (positive : 0 < 7 * spatialDegree (planeMap (A.secondG B)) - 32 * spatialDegree (A.terminalD B) +
      4 * spatialDegree (terminalCost s p q r) - 12 * spatialDegree (A.terminalY B) + 4 * b) :
    ∃ root : EL, terminalNormalizedV A B j e C₄ = root ^ (2 ^ (j - 4)) := by
  let u := terminalNormalizedV A B j e C₄
  by_cases atOne : u + 1 = 0
  · refine ⟨1, ?_⟩
    rw [one_pow]
    exact (eq_neg_of_add_eq_zero_left atOne).trans (CharTwo.neg_eq _)
  let g := ext (planeMap (A.secondG B))
  let d := ext (A.terminalD B)
  let k := ext A.terminalK
  let cost := ext (terminalCost s p q r)
  let v := ext (A.terminalV B)
  let f := ext data.S
  let y := ext (A.terminalY B)
  let zd := ext (planeMap B.den)
  let z := (ext (planeMap e)) ^ (2 ^ (j - 2))
  have nz₀ (w : E) (h : w ≠ 0) : ext w ≠ 0 := (_root_.map_ne_zero ext).mpr h
  have Dn : d ≠ 0 := nz₀ _ data.den_ne
  have Vn : v ≠ 0 := nz₀ _ data.terminalV_ne
  have Sn : f ≠ 0 := nz₀ _ data.S_ne
  have Yn : y ≠ 0 := nz₀ _ (A.terminalY_ne B)
  have En : e ≠ 0 := fun z => B.den_ne (by rw [dPow, z, zero_pow (by positivity)])
  have zn : z ≠ 0 := pow_ne_zero _ (nz₀ _ (nz_t _ En))
  have cn : C₄ ≠ 0 := fun z => mul_ne_zero (mul_ne_zero Vn Sn) Yn
    (by rw [← cPow, z, zero_pow (by decide)])
  have pw : (2 : ℕ) ^ (j - 2) * 4 = 2 ^ j := by
    rw [← show (2 : ℕ) ^ 2 = 4 by decide, ← pow_add, Nat.sub_add_cancel ((by decide : 2 ≤ 5).trans level)]
  have zEq : z ^ 4 = zd := by
    unfold z zd
    rw [← pow_mul, pw, dPow, map_pow, map_pow]
  have id : (u + 1) ^ 4 = ext (terminalLogErrA data) + ext (terminalLogErrB A B) := by
    have clearance : d = ext B.next * ext (A.terminalCross B) := by
      unfold d NativeAlphaData.terminalD
      rw [map_mul]
    have core := congrArg ext data.fourth_error_identity
    simp only [map_mul, map_add, map_pow] at core
    have val := terminal_normalized_fourth d v f y zd z
      (ext ((planeMap (C A.gamma)) ^ 2 * planeMap (D.gj 2))) (ext (A.terminalZ B))
      g (ext (planeMap A.layer.den)) (ext B.next) (ext (A.terminalCross B)) C₄
      Vn Sn Yn (nz₀ _ B.next_ne) (nz₀ _ data.terminalCross_ne) zEq cPow clearance
      (by simpa only [v, f, y, zd, d, g, NativeAlphaData.TerminalData.fourthErrA,
          NativeAlphaData.TerminalData.fourthErrB, map_mul, map_pow, map_div₀] using core)
    simpa only [u, terminalNormalizedV, z, d, v, f, y, zd, g, terminalLogErrA, terminalLogErrB,
      map_mul, map_pow, map_div₀] using val
  have gLo (x : L) : 0 ≤ ord x g := by
    change 0 ≤ ord x (ext (planeMap (A.secondG B)))
    rw [extended_polynomial_order]; positivity
  have gd (x : L) : ((2 ^ j : ℕ) : ℤ) ∣ ord x g := by
    change ((2 ^ j : ℕ) : ℤ) ∣ ord x (ext (planeMap (A.secondG B)))
    rw [gPow, map_pow, map_pow, ord_pow x (nz₀ _ (nz_t _ Jn))]
    exact dvd_mul_right _ _
  have zdDiv (x : L) : ((2 ^ j : ℕ) : ℤ) ∣ ord x zd := by
    change ((2 ^ j : ℕ) : ℤ) ∣ ord x (ext (planeMap B.den))
    rw [dPow, map_pow, map_pow, ord_pow x (nz₀ _ (nz_t _ En))]
    exact dvd_mul_right _ _
  have uOrder (x : L) : 4 * ord x u = ord x zd + terminalLogSigma data x := by
    have eq := terminal_normalized_order x d v f y zd z C₄ Dn Vn Sn Yn zn cn zEq cPow
    have Vord : ord x v = ord x k - 2 * ord x d := by
      unfold v NativeAlphaData.terminalV
      rw [map_div₀, map_pow, ord_div x (nz₀ _ data.root_ne) (pow_ne_zero 2 Dn), ord_pow x Dn] <;> rfl
    change 4 * ord x u = ord x zd + (3 * ord x k - 2 * ord x d - ord x f - ord x y)
    change 4 * ord x u = _ at eq
    linarith only [eq, Vord]
  have aN : terminalLogErrA data ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (nz_t _ B.den_ne)
      (mul_ne_zero (pow_ne_zero _ (nz_t _ (C_ne_zero.mpr A.gamma_ne))) (nz_t _ D.g2_ne_zero)))
      (pow_ne_zero _ data.terminalZ_ne)) data.S_ne)
      (mul_ne_zero (pow_ne_zero _ data.terminalV_ne) (A.terminalY_ne B))
  have bN : terminalLogErrB A B ≠ 0 :=
    div_ne_zero (mul_ne_zero (nz_t _ data.secondG_ne) (nz_t _ A.layer.den_ne)) data.terminalCross_ne
  have n : ext (terminalLogErrA data) + ext (terminalLogErrB A B) ≠ 0 :=
    fun zero => pow_ne_zero 4 atOne (id.trans zero)
  have near (x : L) (h : 0 < ord x g)
      (t : 0 < 2 * ord x g + bonus x - 8 * ord x d + ord x cost - 3 * ord x y) :
      2 * ord x g + bonus x - 8 * ord x d + ord x cost - 3 * ord x y ≤ 8 * ord x (u + 1) := by
    have m := min_le_ord_add x (nz₀ _ aN) (nz₀ _ bN) n
    rw [← id, ord_pow x atOne] at m
    push_cast at m
    have b := localRows.near x h t
    unfold terminalLogTightTarget at b
    change 2 * ord x g + bonus x - 8 * ord x d + ord x cost - 3 * ord x y ≤
      2 * min (ord x (ext (terminalLogErrA data))) (ord x (ext (terminalLogErrB A B))) at b
    linarith only [b, m]
  have away (x : L) (h : ord x g = 0) :
      bonus x - 8 * ord x d + ord x cost - 3 * ord x y + 2 * |terminalLogSigma data x| ≤ 0 := by
    have e := localRows.away x h
    unfold terminalLogTightTarget at e
    change 2 * ord x g + bonus x - 8 * ord x d + ord x cost - 3 * ord x y + 2 * |terminalLogSigma data x| ≤ 0 at e
    rwa [h, mul_zero, zero_add] at e
  have uN_0 := native_shifted_quotient_nonzero s p0 q r q2 r2
  have cN : terminalCost s p q r ≠ 0 := inv_ne_zero (mul_ne_zero uN_0 data.det_ne)
  have pos : 0 < 7 * spatialDegree g - 32 * spatialDegree d + 4 * spatialDegree cost - 12 * spatialDegree y + 4 * b := by
    unfold g d cost y
    rw [spatialDegree_extend _ _ (nz_t _ data.secondG_ne), spatialDegree_extend _ _ data.den_ne,
      spatialDegree_extend _ _ cN, spatialDegree_extend _ _ (A.terminalY_ne B)]
    exact positive
  exact terminal_power_of_log_budget_tight u j level g d cost y bonus (fun x => ord x zd)
    (terminalLogSigma data) gLo gd zdDiv uOrder near away markers bonus_zero b total pos

end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table
