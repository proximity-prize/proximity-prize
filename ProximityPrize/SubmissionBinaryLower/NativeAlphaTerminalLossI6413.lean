import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalPointNative6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalPointTransport6407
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

/-- Site bonuses for `9*(g1 - R) <= 2*k + 26*D + 8*Y + 3*chg + bonus`. -/
def TerminalSiteKind.lossIBonus6413 : TerminalSiteKind → ℤ
  | .three => -24
  | .one => 15
  | .zero => 23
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

private theorem lossI6413_exterior_int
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
    (chg H az : ℤ) (hH : 16 ≤ H) (hchg : 0 ≤ chg) (hchgLo : g1 - H ≤ chg) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hg1c : (g1 = 0 ∧ zz = 0) ∨ (g1 = 0 ∧ zz = 1) ∨ (g1 = H ∧ zd = 0 ∧ zz = 0) ∨ (2 * H ≤ g1 ∧ zd = 0 ∧ zz = 0)) (hrg : 16 * az ≤ 5 * H ∨ 6 * H ≤ 16 * az) :
    9 * g1 - 9 * R - 2 * k - 26 * x - 3 * chg - 8 * zz ≤ 0 := by
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
  · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
    · have h_rd : (4 : ℤ) * (9 * g1 - 9 * R - 2 * k - 26 * x - 3 * chg - 8 * zz) ≤ (4 : ℤ) * (0) + (3) := by linarith only [hDeq, hP, hcf, hchg, hdl, hep0, hloss, hm, ho, hpeq, hsc2, hsf, hzz]
      clear * - h_rd; omega
    · have h_rd : (4 : ℤ) * (9 * g1 - 9 * R - 2 * k - 26 * x - 3 * chg - 8 * zz) ≤ (4 : ℤ) * (0) + (3) := by linarith only [hDeq, hP, hcf, hchg, hdl, hep0, hloss, hm, ho, hpeq, hsc2, hsf, hzz]
      clear * - h_rd; omega
    · have h_rd : (4 : ℤ) * (9 * g1 - 9 * R - 2 * k - 26 * x - 3 * chg - 8 * zz) ≤ (4 : ℤ) * (0) + (3) := by linarith only [hDeq, hP, hcf, hchg, hdl, hep0, hloss, hm, ho, hpeq, hsc2, hsf, hzz]
      clear * - h_rd; omega
    · linarith only [hDeq, hH, hP, hcf, hchgLo, hdl, hep0, hg1, hloss, hm, ho, hpeq, hsc2, hsf, hzz]
  · rcases hpe with ⟨hp, hpl⟩ | hp
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
        · have h_rd : (16 : ℤ) * (9 * g1 - 9 * R - 2 * k - 26 * x - 3 * chg - 8 * zz) ≤ (16 : ℤ) * (0) + (15) := by linarith only [hDeq, hP, hcf, hchg, hdl, hep0, hg1, hloss, hmcap, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hzz]
          clear * - h_rd; omega
        · linarith only [hDeq, hP, hcf, hchg, hdl, hep0, hg1, hm, hmcap, hmp, ho, hpb2, hsf, hwr, hzz]
        · have h_rd : (4 : ℤ) * (9 * g1 - 9 * R - 2 * k - 26 * x - 3 * chg - 8 * zz) ≤ (4 : ℤ) * (0) + (3) := by linarith only [hDeq, hP, ha, hcf, hchg, hdl, hep0, hff, hloss, ho, hp, hpb1, hpeq, hsc2, hsf, hyy1, hzz]
          clear * - h_rd; omega
        · linarith only [hDeq, hH, hP, ha, hcf, hchgLo, hdl, hep0, hff, hg1, hloss, ho, hp, hpb1, hpeq, hsc2, hsf, hyy1, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have h_rd : (20 : ℤ) * (9 * g1 - 9 * R - 2 * k - 26 * x - 3 * chg - 8 * zz) ≤ (20 : ℤ) * (0) + (19) := by linarith only [hDeq, hP, hcf, hchg, hdl, hep0, hg, hg1, hh, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hzz]
            clear * - h_rd; omega
          · linarith only [hDeq, hP, hcf, hchg, hdl, hep0, hg1, hh, hm, hmp, ho, hpb2, hsf, hwr, hzz]
          · have h_rd : (6 : ℤ) * (9 * g1 - 9 * R - 2 * k - 26 * x - 3 * chg - 8 * zz) ≤ (6 : ℤ) * (0) + (5) := by linarith only [hDeq, hP, hcf, hchg, hcr1, hdl, hep0, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hzd0, hzz]
            clear * - h_rd; omega
          · linarith only [hDeq, hH, hchgLo, hcr1, hdl, hep0, hg1, hloss, hmcap, hp, hpeq, hsc2, hsf, hwr, hzd0, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have h_rd : (16 : ℤ) * (9 * g1 - 9 * R - 2 * k - 26 * x - 3 * chg - 8 * zz) ≤ (16 : ℤ) * (0) + (15) := by linarith only [hDeq, hP, hcf, hchg, hdl, hep0, hg1, hh, hloss, hmcap, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hzz]
            clear * - h_rd; omega
          · linarith only [hDeq, hP, hcf, hchg, hdl, hep0, hg1, hh, hm, hmp, ho, hpb2, hsf, hwr, hzz]
          · linarith only [hDeq, hH, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, ho, hpeq, hpl, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, ho, hpeq, hpl, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have h_rd : (16 : ℤ) * (9 * g1 - 9 * R - 2 * k - 26 * x - 3 * chg - 8 * zz) ≤ (16 : ℤ) * (0) + (15) := by linarith only [hDeq, hP, hcf, hchg, hdl, hep0, hg1, hh, hloss, hmcap, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hzz]
            clear * - h_rd; omega
          · linarith only [hDeq, hP, hcf, hchg, hdl, hep0, hg1, hh, hm, hmp, ho, hpb2, hsf, hwr, hzz]
          · linarith only [hDeq, hH, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, ho, hpeq, hpl, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, ho, hpeq, hpl, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have h_rd : (6 : ℤ) * (9 * g1 - 9 * R - 2 * k - 26 * x - 3 * chg - 8 * zz) ≤ (6 : ℤ) * (0) + (5) := by linarith only [hDeq, hP, hcf, hchg, hcr1, hdl, hep0, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hzd, hzz]
            clear * - h_rd; omega
          · have h_rd : (6 : ℤ) * (9 * g1 - 9 * R - 2 * k - 26 * x - 3 * chg - 8 * zz) ≤ (6 : ℤ) * (0) + (5) := by linarith only [hDeq, hP, hcf, hchg, hcr1, hdl, hep0, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hzd, hzz]
            clear * - h_rd; omega
          · have h_rd : (6 : ℤ) * (9 * g1 - 9 * R - 2 * k - 26 * x - 3 * chg - 8 * zz) ≤ (6 : ℤ) * (0) + (5) := by linarith only [hDeq, hP, hcf, hchg, hcr1, hdl, hep0, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hzd0, hzz]
            clear * - h_rd; omega
          · linarith only [hDeq, hH, hchgLo, hcr1, hdl, hep0, hg1, hloss, hmcap, hp, hpeq, hsc2, hsf, hwr, hzd0, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have h_rd : (8 : ℤ) * (9 * g1 - 9 * R - 2 * k - 26 * x - 3 * chg - 8 * zz) ≤ (8 : ℤ) * (0) + (7) := by linarith only [hDeq, hP, hcf, hchg, hdl, hep0, hg1, hh, hloss, hmp, ho, hp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
            clear * - h_rd; omega
          · have h_rd : (8 : ℤ) * (9 * g1 - 9 * R - 2 * k - 26 * x - 3 * chg - 8 * zz) ≤ (8 : ℤ) * (0) + (7) := by linarith only [hDeq, hP, hcf, hchg, hdl, hep0, hg1, hh, hloss, hmp, ho, hp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
            clear * - h_rd; omega
          · linarith only [hDeq, hH, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, ho, hpeq, hpl, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, ho, hpeq, hpl, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have h_rd : (6 : ℤ) * (9 * g1 - 9 * R - 2 * k - 26 * x - 3 * chg - 8 * zz) ≤ (6 : ℤ) * (0) + (5) := by linarith only [hDeq, hP, hcf, hchg, hcr2, hdl, hep0, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hzd, hzz]
            clear * - h_rd; omega
          · have h_rd : (6 : ℤ) * (9 * g1 - 9 * R - 2 * k - 26 * x - 3 * chg - 8 * zz) ≤ (6 : ℤ) * (0) + (5) := by linarith only [hDeq, hP, hcf, hchg, hcr2, hdl, hep0, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hzd, hzz]
            clear * - h_rd; omega
          · linarith only [hDeq, hH, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, ho, hpeq, hpl, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, ho, hpeq, hpl, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have h_rd : (16 : ℤ) * (9 * g1 - 9 * R - 2 * k - 26 * x - 3 * chg - 8 * zz) ≤ (16 : ℤ) * (0) + (15) := by linarith only [hDeq, hP, hcf, hchg, hdl, hep0, hg1, hloss, hmcap, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hzz]
            clear * - h_rd; omega
          · linarith only [hDeq, hP, hcf, hchg, hdl, hep0, hg1, hm, hmcap, hmp, ho, hpb2, hsf, hwr, hzz]
          · rcases hrg with hrg | hrg
            · have h_rd : (2 : ℤ) * (9 * g1 - 9 * R - 2 * k - 26 * x - 3 * chg - 8 * zz) ≤ (2 : ℤ) * (0) + (1) := by linarith only [hDeq, hSeq, hVeq, ha, hchg, hcr1, hdeq, hdl, hep0, hg1, hloss, hp, hpeq, hratio, hrg, hsc2, hsf, hwr, hzd0, hzz]
              clear * - h_rd; omega
            · have h_rd : (2 : ℤ) * (9 * g1 - 9 * R - 2 * k - 26 * x - 3 * chg - 8 * zz) ≤ (2 : ℤ) * (0) + (1) := by linarith only [hDeq, hSeq, hVeq, hcf, hchg, hcr1, hdeq, hg1, hloss, hmcap, hmp, hpb2, hpeq, hratio, hrg, hsc2, hsf, hwr, hzd0, hzz]
              clear * - h_rd; omega
          · linarith only [hDeq, hH, hcf, hchgLo, hcr1, hdl, hep0, hg1, hloss, hmcap, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzd0, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have h_rd : (16 : ℤ) * (9 * g1 - 9 * R - 2 * k - 26 * x - 3 * chg - 8 * zz) ≤ (16 : ℤ) * (0) + (15) := by linarith only [hDeq, hP, hcf, hchg, hdl, hep0, hg1, hloss, hmcap, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hzz]
            clear * - h_rd; omega
          · linarith only [hDeq, hP, hcf, hchg, hdl, hep0, hg1, hm, hmcap, hmp, ho, hpb2, hsf, hwr, hzz]
          · linarith only [hDeq, hH, hcf, hchg, hcr1, hdl, hff, hg1, hh, hmcap, hmp, ho, hp, hpb1, hpb2, hsf, hwr, hyd, hyy1, hzz]
          · linarith only [hDeq, hH, hcf, hchgLo, hcr1, hdl, hff, hg1, hh, hmcap, hmp, ho, hp, hpb1, hpb2, hsf, hwr, hyd, hyy1, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have h_rd : (16 : ℤ) * (9 * g1 - 9 * R - 2 * k - 26 * x - 3 * chg - 8 * zz) ≤ (16 : ℤ) * (0) + (15) := by linarith only [hDeq, hP, hcf, hchg, hdl, hep0, hg1, hloss, hmcap, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hzz]
            clear * - h_rd; omega
          · linarith only [hDeq, hP, hcf, hchg, hdl, hep0, hg, hg1, hmp, ho, hpb2, hsc1, hsf, hwr, hzz]
          · linarith only [hDeq, hH, ha, hcf, hchg, hcr1, hcr2, hdl, hff, hg1, hmp, ho, hpb1, hpb2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, ha, hcf, hchgLo, hcr1, hcr2, hdl, hff, hg1, hmp, ho, hpb1, hpb2, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have h_rd : (16 : ℤ) * (9 * g1 - 9 * R - 2 * k - 26 * x - 3 * chg - 8 * zz) ≤ (16 : ℤ) * (0) + (15) := by linarith only [hDeq, hP, hcf, hchg, hdl, hep0, hg1, hh, hloss, hmcap, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hzz]
            clear * - h_rd; omega
          · linarith only [hDeq, hP, hcf, hchg, hdl, hep0, hg1, hh, hm, hmp, ho, hpb2, hsf, hwr, hzz]
          · rcases hrg with hrg | hrg
            · have h_rd : (2 : ℤ) * (9 * g1 - 9 * R - 2 * k - 26 * x - 3 * chg - 8 * zz) ≤ (2 : ℤ) * (0) + (1) := by linarith only [hDeq, hSeq, hVeq, ha, hchg, hcr1, hdeq, hdl, hep0, hg1, hloss, hp, hpeq, hratio, hrg, hsc2, hsf, hwr, hzd0, hzz]
              clear * - h_rd; omega
            · have h_rd : (2 : ℤ) * (9 * g1 - 9 * R - 2 * k - 26 * x - 3 * chg - 8 * zz) ≤ (2 : ℤ) * (0) + (1) := by linarith only [hDeq, hSeq, hVeq, hcf, hchg, hcr1, hdeq, hep0, hg1, hh, hloss, hmcap, hmp, hpb2, hpeq, hratio, hrg, hsc2, hsf, hwr, hzd0, hzz]
              clear * - h_rd; omega
          · linarith only [hDeq, hH, hcf, hchgLo, hcr1, hdl, hep0, hg1, hh, hloss, hmcap, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzd0, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have h_rd : (16 : ℤ) * (9 * g1 - 9 * R - 2 * k - 26 * x - 3 * chg - 8 * zz) ≤ (16 : ℤ) * (0) + (15) := by linarith only [hDeq, hP, hcf, hchg, hdl, hep0, hg1, hh, hloss, hmcap, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hzz]
            clear * - h_rd; omega
          · linarith only [hDeq, hP, hcf, hchg, hdl, hep0, hg1, hh, hm, hmp, ho, hpb2, hsf, hwr, hzz]
          · linarith only [hDeq, hH, hcf, hchg, hcr1, hdl, hep0, hff, hg1, hh, hmcap, hmp, ho, hp, hpb2, hsf, hwr, hyd, hyy1, hzz]
          · linarith only [hDeq, hH, hcf, hchgLo, hcr1, hdl, hep0, hff, hg1, hh, hmcap, hmp, ho, hp, hpb2, hsf, hwr, hyd, hyy1, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have h_rd : (16 : ℤ) * (9 * g1 - 9 * R - 2 * k - 26 * x - 3 * chg - 8 * zz) ≤ (16 : ℤ) * (0) + (15) := by linarith only [hDeq, hP, hcf, hchg, hdl, hep0, hg1, hh, hloss, hmcap, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hzz]
            clear * - h_rd; omega
          · linarith only [hDeq, hP, hcf, hchg, hdl, hep0, hg1, hh, hm, hmp, ho, hpb2, hsf, hwr, hzz]
          · linarith only [hDeq, hH, hcf, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hmp, ho, hp, hpb2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, hcf, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hmp, ho, hp, hpb2, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have h_rd : (6 : ℤ) * (9 * g1 - 9 * R - 2 * k - 26 * x - 3 * chg - 8 * zz) ≤ (6 : ℤ) * (0) + (5) := by linarith only [hDeq, hcf, hchg, hcr1, hdl, hep0, hg1, hh, hloss, hmcap, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzd, hzz]
            clear * - h_rd; omega
          · rcases hrg with hrg | hrg
            · rcases hyy with hyy | hyy
              · linarith only [hDeq, hP, hcf, hchg, hdl, hep0, hff, hg, hg1, hh, hmcap, hmp, hp, hpb2, hsf, hwr, hyy, hzz]
              · have h_rd : (24 : ℤ) * (9 * g1 - 9 * R - 2 * k - 26 * x - 3 * chg - 8 * zz) ≤ (24 : ℤ) * (0) + (23) := by linarith only [hDeq, hcf, hchg, hdl, hep0, hff, hg1, hh, hloss, hmcap, hmp, ho, hp, hpb2, hpeq, hsc2, hsf, hwr, hyy, hzz]
                clear * - h_rd; omega
            · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchg, hcr1, hdeq, hep0, hff, hg1, hh, hloss, hmcap, hmp, hp, hpb2, hpeq, hratio, hrg, hsc2, hsf, hwr, hyy1, hzz]
          · rcases hrg with hrg | hrg
            · have h_rd : (2 : ℤ) * (9 * g1 - 9 * R - 2 * k - 26 * x - 3 * chg - 8 * zz) ≤ (2 : ℤ) * (0) + (1) := by linarith only [hDeq, hSeq, hVeq, ha, hchg, hcr1, hdeq, hdl, hep0, hg1, hloss, hp, hpeq, hratio, hrg, hsc2, hsf, hwr, hzd0, hzz]
              clear * - h_rd; omega
            · rcases hyy with hyy | hyy
              · rcases hep with hep | hep
                · clear * - hDeq hSeq hVeq hcf hchgLo hcr1 hdeq hep hg1 hh hloss hmp hpb1 hpb2 hpeq hratio hrg hsc2 hsf hwr hzd0 hzz; omega
                · linarith only [hDeq, hSeq, hVeq, hcf, hchg, hcr1, hdeq, hep, hg1, hh, hloss, hmp, hpb1, hpb2, hpeq, hratio, hrg, hsc2, hsf, hwr, hzd0, hzz]
              · rcases hep with hep | hep
                · clear * - hDeq hSeq hVeq hcf hchgLo hcr1 hdeq hep hg1 hh hloss hmp hpb1 hpb2 hpeq hratio hrg hsc2 hsf hwr hzd0 hzz; omega
                · linarith only [hDeq, hSeq, hVeq, hcf, hchg, hcr1, hdeq, hep, hg1, hh, hloss, hmp, hpb1, hpb2, hpeq, hratio, hrg, hsc2, hsf, hwr, hzd0, hzz]
          · linarith only [hDeq, hH, hcf, hchgLo, hcr1, hdl, hep0, hg1, hh, hloss, hmcap, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzd0, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · rcases hrg with hrg | hrg
            · rcases hyy with hyy | hyy
              · have h_rd : (8 : ℤ) * (9 * g1 - 9 * R - 2 * k - 26 * x - 3 * chg - 8 * zz) ≤ (8 : ℤ) * (0) + (7) := by linarith only [hDeq, hP, hcf, hchg, hcr1, hdl, hep0, hff, hh, hmcap, hmp, hp, hpb2, hsf, hwr, hyd, hyy, hzz]
                clear * - h_rd; omega
              · have h_rd : (24 : ℤ) * (9 * g1 - 9 * R - 2 * k - 26 * x - 3 * chg - 8 * zz) ≤ (24 : ℤ) * (0) + (23) := by linarith only [hDeq, hcf, hchg, hdl, hep0, hff, hg1, hh, hloss, hmcap, hmp, ho, hp, hpb2, hpeq, hsc2, hsf, hwr, hyy, hzz]
                clear * - h_rd; omega
            · rcases hyy with hyy | hyy
              · have h_rd : (8 : ℤ) * (9 * g1 - 9 * R - 2 * k - 26 * x - 3 * chg - 8 * zz) ≤ (8 : ℤ) * (0) + (7) := by linarith only [hDeq, hP, hcf, hchg, hcr1, hdl, hep0, hff, hh, hmcap, hmp, hp, hpb2, hsf, hwr, hyd, hyy, hzz]
                clear * - h_rd; omega
              · have h_rd : (24 : ℤ) * (9 * g1 - 9 * R - 2 * k - 26 * x - 3 * chg - 8 * zz) ≤ (24 : ℤ) * (0) + (23) := by linarith only [hDeq, hcf, hchg, hdl, hep0, hff, hg1, hh, hloss, hmcap, hmp, ho, hp, hpb2, hpeq, hsc2, hsf, hwr, hyy, hzz]
                clear * - h_rd; omega
          · rcases hrg with hrg | hrg
            · rcases hyy with hyy | hyy
              · linarith only [hDeq, hP, hcf, hchg, hdl, hep0, hff, hg, hg1, hh, hmcap, hmp, hp, hpb2, hsf, hwr, hyy, hzz]
              · have h_rd : (24 : ℤ) * (9 * g1 - 9 * R - 2 * k - 26 * x - 3 * chg - 8 * zz) ≤ (24 : ℤ) * (0) + (23) := by linarith only [hDeq, hcf, hchg, hdl, hep0, hff, hg1, hh, hloss, hmcap, hmp, ho, hp, hpb2, hpeq, hsc2, hsf, hwr, hyy, hzz]
                clear * - h_rd; omega
            · rcases hyy with hyy | hyy
              · linarith only [hDeq, hP, hcf, hchg, hdl, hep0, hff, hg, hg1, hh, hmcap, hmp, hp, hpb2, hsf, hwr, hyy, hzz]
              · have h_rd : (24 : ℤ) * (9 * g1 - 9 * R - 2 * k - 26 * x - 3 * chg - 8 * zz) ≤ (24 : ℤ) * (0) + (23) := by linarith only [hDeq, hcf, hchg, hdl, hep0, hff, hg1, hh, hloss, hmcap, hmp, ho, hp, hpb2, hpeq, hsc2, hsf, hwr, hyy, hzz]
                clear * - h_rd; omega
          · linarith only [hDeq, hH, hcf, hchg, hcr1, hdl, hep0, hff, hg1, hh, hmcap, hmp, ho, hp, hpb2, hsf, hwr, hyd, hyy1, hzz]
          · linarith only [hDeq, hH, hcf, hchgLo, hcr1, hdl, hep0, hff, hg1, hh, hmcap, hmp, ho, hp, hpb2, hsf, hwr, hyd, hyy1, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have h_rd : (6 : ℤ) * (9 * g1 - 9 * R - 2 * k - 26 * x - 3 * chg - 8 * zz) ≤ (6 : ℤ) * (0) + (5) := by linarith only [hDeq, hcf, hchg, hcr2, hdl, hep0, hg1, hh, hloss, hmcap, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzd, hzz]
            clear * - h_rd; omega
          · rcases hrg with hrg | hrg
            · rcases hyy with hyy | hyy
              · linarith only [hDeq, hP, hcf, hchg, hdl, hep0, hff, hg, hg1, hh, hmcap, hmp, hp, hpb2, hsf, hwr, hyy, hzz]
              · have h_rd : (24 : ℤ) * (9 * g1 - 9 * R - 2 * k - 26 * x - 3 * chg - 8 * zz) ≤ (24 : ℤ) * (0) + (23) := by linarith only [hDeq, hcf, hchg, hdl, hep0, hff, hg1, hh, hloss, hmcap, hmp, ho, hp, hpb2, hpeq, hsc2, hsf, hwr, hyy, hzz]
                clear * - h_rd; omega
            · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchg, hcr2, hdeq, hep0, hg1, hh, hloss, hmcap, hmp, ho, hpb2, hpeq, hratio, hrg, hsc2, hsf, hwr, hzz]
          · linarith only [hDeq, hH, hcf, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hmp, ho, hp, hpb2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, hcf, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hmp, ho, hp, hpb2, hsf, hwr, hyd, hyy1, hzd0, hzz]
private theorem lossI6413_high_int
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
    (hres : 0 ≤ a + zz + 4 * sc) (chg H az : ℤ) (hH : 16 ≤ H) (hchg : 0 ≤ chg) (hchgLo : g1 - H ≤ chg) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hg1c : (g1 = 0 ∧ zz = 0) ∨ (g1 = H ∧ zd = 0 ∧ zz = 1) ∨ (2 * H ≤ g1 ∧ zd = 0 ∧ zz = 1)) (hrg : 16 * az ≤ 5 * H ∨ 6 * H ≤ 16 * az) :
    9 * g1 - 9 * R - 2 * k - 26 * x - 3 * chg - 8 * zz ≤ 0 := by
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
  · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
    · have h_rd : (2 : ℤ) * (9 * g1 - 9 * R - 2 * k - 26 * x - 3 * chg - 8 * zz) ≤ (2 : ℤ) * (0) + (1) := by linarith only [hDeq, hchg, hdl, hep0, hloss, hm, ho, hpeq, hsc2, hsf, hwp, hzz]
      clear * - h_rd; omega
    · have h_rd : (4 : ℤ) * (9 * g1 - 9 * R - 2 * k - 26 * x - 3 * chg - 8 * zz) ≤ (4 : ℤ) * (0) + (3) := by linarith only [hDeq, hP, hSeq, ha, hcf, hchg, hloss, ho, hpeq, hres, hsc2, hsf, hzz]
      clear * - h_rd; omega
    · linarith only [hDeq, hH, hP, hSeq, ha, hcf, hchgLo, hg1, hloss, ho, hpeq, hres, hsc2, hsf, hzz]
  · rcases hpe with ⟨hp, hpl⟩ | hp
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have h_rd : (16 : ℤ) * (9 * g1 - 9 * R - 2 * k - 26 * x - 3 * chg - 8 * zz) ≤ (16 : ℤ) * (0) + (15) := by linarith only [hDeq, hP, hSeq, ha, hcf, hchg, hg1, hloss, hmcap, hmp, ho, hpb2, hpeq, hres, hsc2, hsf, hwr, hzz]
            clear * - h_rd; omega
          · have h_rd : (6 : ℤ) * (9 * g1 - 9 * R - 2 * k - 26 * x - 3 * chg - 8 * zz) ≤ (6 : ℤ) * (0) + (5) := by linarith only [hDeq, hP, hcf, hchg, hcr1, hdl, hep0, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hzd0, hzz]
            clear * - h_rd; omega
          · linarith only [hDeq, hH, hSeq, ha, hchgLo, hcr1, hep0, hg1, hloss, hmcap, hp, hpeq, hres, hsc2, hsf, hwr, hzd0, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have h_rd : (16 : ℤ) * (9 * g1 - 9 * R - 2 * k - 26 * x - 3 * chg - 8 * zz) ≤ (16 : ℤ) * (0) + (15) := by linarith only [hDeq, hP, hSeq, ha, hcf, hchg, hg1, hloss, hmcap, hmp, ho, hpb2, hpeq, hres, hsc2, hsf, hwr, hzz]
            clear * - h_rd; omega
          · linarith only [hDeq, hH, hSeq, ha, hchg, hcr1, hcr2, hff, hg1, hloss, hp, hpb1, hpeq, hpl, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchgLo, hcr1, hcr2, hff, hg1, hloss, hp, hpb1, hpeq, hpl, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have h_rd : (16 : ℤ) * (9 * g1 - 9 * R - 2 * k - 26 * x - 3 * chg - 8 * zz) ≤ (16 : ℤ) * (0) + (15) := by linarith only [hDeq, hP, hSeq, ha, hcf, hchg, hg1, hloss, hmcap, hmp, ho, hpb2, hpeq, hres, hsc2, hsf, hwr, hzz]
            clear * - h_rd; omega
          · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, hep1, hff, hg1, hp, hpb1, hpl, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, ha, hchgLo, hcr1, hcr2, hdl, hep1, hff, hg1, hp, hpb1, hpl, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have h_rd : (16 : ℤ) * (9 * g1 - 9 * R - 2 * k - 26 * x - 3 * chg - 8 * zz) ≤ (16 : ℤ) * (0) + (15) := by linarith only [hDeq, hP, hcf, hchg, hdl, hep0, hg1, hh, hloss, hmp, ho, hpb1, hpb2, hpeq, hsc2, hsf, hwr, hzz]
            clear * - h_rd; omega
          · have h_rd : (6 : ℤ) * (9 * g1 - 9 * R - 2 * k - 26 * x - 3 * chg - 8 * zz) ≤ (6 : ℤ) * (0) + (5) := by linarith only [hDeq, hP, hcf, hchg, hcr1, hdl, hep0, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hzd0, hzz]
            clear * - h_rd; omega
          · linarith only [hDeq, hH, hSeq, ha, hchgLo, hcr1, hep0, hg1, hloss, hmcap, hp, hpeq, hres, hsc2, hsf, hwr, hzd0, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have h_rd : (8 : ℤ) * (9 * g1 - 9 * R - 2 * k - 26 * x - 3 * chg - 8 * zz) ≤ (8 : ℤ) * (0) + (7) := by linarith only [hDeq, hcf, hchg, hcr1, hdl, hep0, hg1, hh, hloss, hmp, ho, hpb1, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzz]
            clear * - h_rd; omega
          · linarith only [hDeq, hH, hSeq, ha, hchg, hcr1, hcr2, hep0, hg1, hloss, ho, hpeq, hpl, hres, hsc2, hsf, hwr, hyd, hzd0, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchgLo, hcr1, hcr2, hep0, hg1, hloss, ho, hpeq, hpl, hres, hsc2, hsf, hwr, hyd, hzd0, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have h_rd : (8 : ℤ) * (9 * g1 - 9 * R - 2 * k - 26 * x - 3 * chg - 8 * zz) ≤ (8 : ℤ) * (0) + (7) := by linarith only [hDeq, hcf, hchg, hdl, hep0, hg1, hh, hloss, hmp, ho, hpb1, hpb2, hpeq, hsc2, hsf, hwp, hwr, hzz]
            clear * - h_rd; omega
          · linarith only [hDeq, hH, hSeq, ha, hchg, hcr1, hcr2, hep0, hg1, hloss, ho, hpeq, hpl, hres, hsc2, hsf, hwr, hyd, hzd0, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchgLo, hcr1, hcr2, hep0, hg1, hloss, ho, hpeq, hpl, hres, hsc2, hsf, hwr, hyd, hzd0, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have h_rd : (16 : ℤ) * (9 * g1 - 9 * R - 2 * k - 26 * x - 3 * chg - 8 * zz) ≤ (16 : ℤ) * (0) + (15) := by linarith only [hDeq, hP, ha, hcf, hchg, hdl, hep0, hg1, hh, hloss, ho, hpb1, hpeq, hpl, hsc2, hsf, hzz]
            clear * - h_rd; omega
          · have h_rd : (6 : ℤ) * (9 * g1 - 9 * R - 2 * k - 26 * x - 3 * chg - 8 * zz) ≤ (6 : ℤ) * (0) + (5) := by linarith only [hDeq, hP, hcf, hchg, hcr1, hdl, hep0, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hzd0, hzz]
            clear * - h_rd; omega
          · linarith only [hDeq, hH, hSeq, ha, hchgLo, hcr1, hep0, hg1, hloss, hmcap, hp, hpeq, hres, hsc2, hsf, hwr, hzd0, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have h_rd : (8 : ℤ) * (9 * g1 - 9 * R - 2 * k - 26 * x - 3 * chg - 8 * zz) ≤ (8 : ℤ) * (0) + (7) := by linarith only [hDeq, ha, hchg, hcr1, hdl, hep0, hg1, hh, hloss, ho, hpb1, hpeq, hpl, hsc2, hsf, hyd, hzz]
            clear * - h_rd; omega
          · linarith only [hDeq, hH, hSeq, ha, hchg, hcr1, hcr2, hep0, hg1, hloss, ho, hpeq, hpl, hres, hsc2, hsf, hwr, hyd, hzd0, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchgLo, hcr1, hcr2, hep0, hg1, hloss, ho, hpeq, hpl, hres, hsc2, hsf, hwr, hyd, hzd0, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have h_rd : (8 : ℤ) * (9 * g1 - 9 * R - 2 * k - 26 * x - 3 * chg - 8 * zz) ≤ (8 : ℤ) * (0) + (7) := by linarith only [hDeq, ha, hchg, hdl, hep0, hg1, hh, hloss, ho, hpb1, hpeq, hpl, hsc2, hsf, hwp, hzz]
            clear * - h_rd; omega
          · linarith only [hDeq, hH, hSeq, ha, hchg, hcr1, hcr2, hep0, hg1, hloss, ho, hpeq, hpl, hres, hsc2, hsf, hwr, hyd, hzd0, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchgLo, hcr1, hcr2, hep0, hg1, hloss, ho, hpeq, hpl, hres, hsc2, hsf, hwr, hyd, hzd0, hzz]
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have h_rd : (12 : ℤ) * (9 * g1 - 9 * R - 2 * k - 26 * x - 3 * chg - 8 * zz) ≤ (12 : ℤ) * (0) + (11) := by linarith only [hDeq, hSeq, ha, hcf, hchg, hg1, hloss, hmcap, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzz]
            clear * - h_rd; omega
          · rcases hrg with hrg | hrg
            · rcases hyy with hyy | hyy
              · rcases hep with hep | hep
                · clear * - hDeq hSeq hVeq ha hchgLo hdeq hdl hep hg1 hloss hp hpeq hratio hres hrg hsc2 hsf hzd0 hzz; omega
                · linarith only [hDeq, hSeq, hVeq, ha, hchg, hcr1, hdeq, hdl, hep, hg1, hloss, hp, hpeq, hratio, hrg, hsc2, hsf, hwr, hzd0, hzz]
              · rcases hep with hep | hep
                · clear * - hDeq hSeq hVeq ha hchgLo hdeq hdl hep hg1 hloss hp hpeq hratio hres hrg hsc2 hsf hzd0 hzz; omega
                · linarith only [hDeq, hSeq, hVeq, ha, hchg, hcr1, hdeq, hdl, hep, hg1, hloss, hp, hpeq, hratio, hrg, hsc2, hsf, hwr, hzd0, hzz]
            · linarith only [hDeq, hSeq, hVeq, ha, hcf, hchg, hcr1, hdeq, hg1, hloss, hmp, hp, hpb2, hpeq, hratio, hrg, hsc2, hsf, hwr, hzd0, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hcf, hchgLo, hcr1, hg1, hloss, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzd0, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have h_rd : (12 : ℤ) * (9 * g1 - 9 * R - 2 * k - 26 * x - 3 * chg - 8 * zz) ≤ (12 : ℤ) * (0) + (11) := by linarith only [hDeq, hSeq, ha, hcf, hchg, hg1, hloss, hmcap, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzz]
            clear * - h_rd; omega
          · linarith only [hDeq, hH, ha, hcf, hchg, hcr1, hdl, hep0, hg1, hmcap, hmp, ho, hp, hpb2, hsf, hwr, hyd, hzz]
          · linarith only [hDeq, hH, ha, hcf, hchgLo, hcr1, hdl, hep0, hg1, hmcap, hmp, ho, hp, hpb2, hsf, hwr, hyd, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have h_rd : (4 : ℤ) * (9 * g1 - 9 * R - 2 * k - 26 * x - 3 * chg - 8 * zz) ≤ (4 : ℤ) * (0) + (3) := by linarith only [hDeq, hP, hSeq, ha, hcf, hchg, hg1, hmcap, hmp, ho, hp, hpb2, hres, hsf, hwr, hzz]
            clear * - h_rd; omega
          · linarith only [hDeq, hH, ha, hcf, hchg, hcr1, hcr2, hdl, hff, hg1, hmp, ho, hpb1, hpb2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, ha, hcf, hchgLo, hcr1, hcr2, hdl, hff, hg1, hmp, ho, hpb1, hpb2, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have h_rd : (8 : ℤ) * (9 * g1 - 9 * R - 2 * k - 26 * x - 3 * chg - 8 * zz) ≤ (8 : ℤ) * (0) + (7) := by linarith only [hDeq, hP, hSeq, ha, hcf, hchg, hep0, hg1, hh, hmcap, hmp, ho, hp, hpb2, hres, hsf, hwr, hzz]
            clear * - h_rd; omega
          · rcases hrg with hrg | hrg
            · rcases hyy with hyy | hyy
              · rcases hep with hep | hep
                · clear * - hDeq hSeq hVeq ha hchgLo hdeq hdl hep hg1 hloss hp hpeq hratio hres hrg hsc2 hsf hzd0 hzz; omega
                · linarith only [hDeq, hSeq, hVeq, ha, hchg, hcr1, hdeq, hdl, hep, hg1, hloss, hp, hpeq, hratio, hrg, hsc2, hsf, hwr, hzd0, hzz]
              · rcases hep with hep | hep
                · clear * - hDeq hSeq hVeq ha hchgLo hdeq hdl hep hg1 hloss hp hpeq hratio hres hrg hsc2 hsf hzd0 hzz; omega
                · linarith only [hDeq, hSeq, hVeq, ha, hchg, hcr1, hdeq, hdl, hep, hg1, hloss, hp, hpeq, hratio, hrg, hsc2, hsf, hwr, hzd0, hzz]
            · linarith only [hDeq, hSeq, hVeq, ha, hcf, hchg, hcr1, hdeq, hep0, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hratio, hrg, hsc2, hsf, hwr, hzd0, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hcf, hchgLo, hcr1, hep0, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzd0, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have h_rd : (8 : ℤ) * (9 * g1 - 9 * R - 2 * k - 26 * x - 3 * chg - 8 * zz) ≤ (8 : ℤ) * (0) + (7) := by linarith only [hDeq, hP, hSeq, ha, hcf, hchg, hep0, hg1, hh, hmcap, hmp, ho, hp, hpb2, hres, hsf, hwr, hzz]
            clear * - h_rd; omega
          · linarith only [hDeq, hH, ha, hcf, hchg, hcr1, hdl, hep0, hg1, hh, hmcap, hmp, ho, hp, hpb2, hsf, hwr, hyd, hzz]
          · linarith only [hDeq, hH, ha, hcf, hchgLo, hcr1, hdl, hep0, hg1, hh, hmcap, hmp, ho, hp, hpb2, hsf, hwr, hyd, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have h_rd : (8 : ℤ) * (9 * g1 - 9 * R - 2 * k - 26 * x - 3 * chg - 8 * zz) ≤ (8 : ℤ) * (0) + (7) := by linarith only [hDeq, hP, ha, hcf, hchg, hdl, hep0, hg1, hh, hmcap, hmp, ho, hp, hpb2, hsf, hwr, hzz]
            clear * - h_rd; omega
          · linarith only [hDeq, hH, ha, hcf, hchg, hcr1, hcr2, hdl, hep0, hg1, hh, hmp, ho, hp, hpb2, hsf, hwr, hyd, hzd0, hzz]
          · linarith only [hDeq, hH, ha, hcf, hchgLo, hcr1, hcr2, hdl, hep0, hg1, hh, hmp, ho, hp, hpb2, hsf, hwr, hyd, hzd0, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have h_rd : (4 : ℤ) * (9 * g1 - 9 * R - 2 * k - 26 * x - 3 * chg - 8 * zz) ≤ (4 : ℤ) * (0) + (3) := by linarith only [hDeq, hP, hSeq, ha, hcf, hchg, hcr1, hg1, hmcap, ho, hp, hres, hsf, hwr, hzd, hzz]
            clear * - h_rd; omega
          · rcases hrg with hrg | hrg
            · rcases hyy with hyy | hyy
              · rcases hep with hep | hep
                · clear * - hDeq hSeq hVeq ha hchgLo hdeq hdl hep hg1 hloss hp hpeq hratio hres hrg hsc2 hsf hzd0 hzz; omega
                · linarith only [hDeq, hSeq, hVeq, ha, hchg, hcr1, hdeq, hdl, hep, hg1, hloss, hp, hpeq, hratio, hrg, hsc2, hsf, hwr, hzd0, hzz]
              · rcases hep with hep | hep
                · clear * - hDeq hSeq hVeq ha hchgLo hdeq hdl hep hg1 hloss hp hpeq hratio hres hrg hsc2 hsf hzd0 hzz; omega
                · linarith only [hDeq, hSeq, hVeq, ha, hchg, hcr1, hdeq, hdl, hep, hg1, hloss, hp, hpeq, hratio, hrg, hsc2, hsf, hwr, hzd0, hzz]
            · rcases hyy with hyy | hyy
              · rcases hep with hep | hep
                · clear * - hDeq hSeq hVeq hcf hchgLo hcr1 hdeq hep hg1 hh hloss hmp hpb1 hpb2 hpeq hratio hrg hsc2 hsf hwr hzd0 hzz; omega
                · linarith only [hDeq, hSeq, hVeq, ha, hchg, hcr1, hdeq, hep, hg1, hh, hloss, hp, hpb1, hpeq, hratio, hrg, hsc2, hsf, hwr, hzd0, hzz]
              · linarith only [hDeq, hSeq, hVeq, ha, hchg, hcr1, hdeq, hep0, hff, hg1, hloss, ho, hp, hpb1, hpeq, hratio, hrg, hsc2, hsf, hwr, hyy, hzd0, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchgLo, hcr1, hg1, hloss, hmcap, hp, hpeq, hres, hsc2, hsf, hwr, hzd0, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have h_rd : (8 : ℤ) * (9 * g1 - 9 * R - 2 * k - 26 * x - 3 * chg - 8 * zz) ≤ (8 : ℤ) * (0) + (7) := by linarith only [hDeq, hP, ha, hcf, hchg, hdl, hep0, hg1, hh, hmcap, hmp, ho, hp, hpb2, hsf, hwr, hzz]
            clear * - h_rd; omega
          · linarith only [hDeq, hH, ha, hcf, hchg, hcr1, hdl, hep0, hg1, hh, hmcap, hmp, ho, hp, hpb2, hsf, hwr, hyd, hzz]
          · linarith only [hDeq, hH, ha, hcf, hchgLo, hcr1, hdl, hep0, hg1, hh, hmcap, hmp, ho, hp, hpb2, hsf, hwr, hyd, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have h_rd : (4 : ℤ) * (9 * g1 - 9 * R - 2 * k - 26 * x - 3 * chg - 8 * zz) ≤ (4 : ℤ) * (0) + (3) := by linarith only [hDeq, hP, ha, hcf, hchg, hcr2, hdl, hep0, hg1, hmcap, ho, hp, hsf, hwr, hzd, hzz]
            clear * - h_rd; omega
          · linarith only [hDeq, hH, ha, hcf, hchg, hcr1, hcr2, hdl, hep0, hg1, hh, hmp, ho, hp, hpb2, hsf, hwr, hyd, hzd0, hzz]
          · linarith only [hDeq, hH, ha, hcf, hchgLo, hcr1, hcr2, hdl, hep0, hg1, hh, hmp, ho, hp, hpb2, hsf, hwr, hyd, hzd0, hzz]
private theorem lossI6413_exception_int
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
    (hres : 0 ≤ a + zz + 4 * sc) (chg H az : ℤ) (hH : 16 ≤ H) (hchg : 0 ≤ chg) (hchgLo : g1 - H ≤ chg) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hg1c : (g1 = 0 ∧ zz = 0) ∨ (g1 = H ∧ zd = 0 ∧ zz = 1) ∨ (2 * H ≤ g1 ∧ zd = 0 ∧ zz = 1)) (hrg : 16 * az ≤ 5 * H ∨ 6 * H ≤ 16 * az) :
    9 * g1 - 9 * R - 2 * k - 26 * x - 3 * chg - 8 * zz ≤ 0 := by
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
  · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
    · have h_rd : (4 : ℤ) * (9 * g1 - 9 * R - 2 * k - 26 * x - 3 * chg - 8 * zz) ≤ (4 : ℤ) * (0) + (3) := by linarith only [hDeq, hP, hcf, hchg, hdl, hep0, hloss, hm, ho, hpeq, hsc2, hsf, hzz]
      clear * - h_rd; omega
    · have h_rd : (4 : ℤ) * (9 * g1 - 9 * R - 2 * k - 26 * x - 3 * chg - 8 * zz) ≤ (4 : ℤ) * (0) + (3) := by linarith only [hDeq, hP, hcf, hchg, hdl, hep0, hloss, hm, ho, hpeq, hsc2, hsf, hzz]
      clear * - h_rd; omega
    · linarith only [hDeq, hH, hP, hSeq, hcf, hchgLo, hff, hg1, hh, hloss, ho, hpeq, hres, hsc2, hsf, hyy1, hzz]
  · rcases hpe with ⟨hp, hpl⟩ | hp
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
        · linarith only [hDeq, hP, hcf, hchg, hdl, hep0, hg, hg1, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hzz]
        · have h_rd : (4 : ℤ) * (9 * g1 - 9 * R - 2 * k - 26 * x - 3 * chg - 8 * zz) ≤ (4 : ℤ) * (0) + (3) := by linarith only [hDeq, hP, ha, hcf, hchg, hdl, hep0, hff, hloss, ho, hp, hpb1, hpeq, hsc2, hsf, hyy1, hzz]
          clear * - h_rd; omega
        · linarith only [hDeq, hH, hP, hSeq, ha, hcf, hchgLo, hep0, hff, hg1, hloss, ho, hp, hpb1, hpeq, hres, hsc2, hsf, hyy1, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have h_rd : (32 : ℤ) * (9 * g1 - 9 * R - 2 * k - 26 * x - 3 * chg - 8 * zz) ≤ (32 : ℤ) * (0) + (31) := by linarith only [hDeq, hP, ha, hcf, hchg, hdl, hep0, hff, hg1, hh, hloss, hmcap, hmp, hpb2, hpeq, hsc2, hsf, hwr, hyy1, hzz]
            clear * - h_rd; omega
          · have h_rd : (6 : ℤ) * (9 * g1 - 9 * R - 2 * k - 26 * x - 3 * chg - 8 * zz) ≤ (6 : ℤ) * (0) + (5) := by linarith only [hDeq, hP, hcf, hchg, hcr1, hdl, hep0, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hzd0, hzz]
            clear * - h_rd; omega
          · linarith only [hDeq, hH, hP, hSeq, hcf, hchgLo, hcr1, hep0, hff, hg1, hh, hloss, hmcap, hp, hpeq, hres, hsc2, hsf, hwr, hyy1, hzd0, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have h_rd : (32 : ℤ) * (9 * g1 - 9 * R - 2 * k - 26 * x - 3 * chg - 8 * zz) ≤ (32 : ℤ) * (0) + (31) := by linarith only [hDeq, hP, ha, hcf, hchg, hdl, hep0, hff, hg1, hh, hloss, hmcap, hmp, hpb2, hpeq, hsc2, hsf, hwr, hyy1, hzz]
            clear * - h_rd; omega
          · linarith only [hDeq, hH, hSeq, hchg, hcr1, hcr2, hep0, hff, hg1, hh, hloss, ho, hpeq, hpl, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, hSeq, hchgLo, hcr1, hcr2, hep0, hff, hg1, hh, hloss, ho, hpeq, hpl, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have h_rd : (32 : ℤ) * (9 * g1 - 9 * R - 2 * k - 26 * x - 3 * chg - 8 * zz) ≤ (32 : ℤ) * (0) + (31) := by linarith only [hDeq, hP, ha, hcf, hchg, hdl, hep0, hff, hg1, hh, hloss, hmcap, hmp, hpb2, hpeq, hsc2, hsf, hwr, hyy1, hzz]
            clear * - h_rd; omega
          · linarith only [hDeq, hH, hSeq, hchg, hcr1, hcr2, hep0, hff, hg1, hh, hloss, ho, hpeq, hpl, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, hSeq, hchgLo, hcr1, hcr2, hep0, hff, hg1, hh, hloss, ho, hpeq, hpl, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have h_rd : (12 : ℤ) * (9 * g1 - 9 * R - 2 * k - 26 * x - 3 * chg - 8 * zz) ≤ (12 : ℤ) * (0) + (11) := by linarith only [hDeq, hP, ha, hcf, hchg, hcr1, hdl, hep0, hff, hh, hloss, hp, hpeq, hsc2, hsf, hwr, hyy1, hzd, hzz]
            clear * - h_rd; omega
          · have h_rd : (6 : ℤ) * (9 * g1 - 9 * R - 2 * k - 26 * x - 3 * chg - 8 * zz) ≤ (6 : ℤ) * (0) + (5) := by linarith only [hDeq, hP, hcf, hchg, hcr1, hdl, hep0, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hzd0, hzz]
            clear * - h_rd; omega
          · linarith only [hDeq, hH, hP, hSeq, hcf, hchgLo, hcr1, hep0, hff, hg1, hh, hloss, hmcap, hp, hpeq, hres, hsc2, hsf, hwr, hyy1, hzd0, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have h_rd : (8 : ℤ) * (9 * g1 - 9 * R - 2 * k - 26 * x - 3 * chg - 8 * zz) ≤ (8 : ℤ) * (0) + (7) := by linarith only [hDeq, hP, hcf, hchg, hdl, hep0, hg1, hh, hloss, hmp, ho, hp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
            clear * - h_rd; omega
          · linarith only [hDeq, hH, hSeq, hchg, hcr1, hcr2, hep0, hff, hg1, hh, hloss, ho, hpeq, hpl, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, hSeq, hchgLo, hcr1, hcr2, hep0, hff, hg1, hh, hloss, ho, hpeq, hpl, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have h_rd : (12 : ℤ) * (9 * g1 - 9 * R - 2 * k - 26 * x - 3 * chg - 8 * zz) ≤ (12 : ℤ) * (0) + (11) := by linarith only [hDeq, hP, ha, hcf, hchg, hcr2, hdl, hep0, hff, hh, hloss, hp, hpeq, hsc2, hsf, hwr, hyy1, hzd, hzz]
            clear * - h_rd; omega
          · linarith only [hDeq, hH, hSeq, hchg, hcr1, hcr2, hep0, hff, hg1, hh, hloss, ho, hpeq, hpl, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, hSeq, hchgLo, hcr1, hcr2, hep0, hff, hg1, hh, hloss, ho, hpeq, hpl, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hSeq, ha, hcf, hchg, hg1, hloss, hmcap, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzz]
          · rcases hrg with hrg | hrg
            · have h_rd : (2 : ℤ) * (9 * g1 - 9 * R - 2 * k - 26 * x - 3 * chg - 8 * zz) ≤ (2 : ℤ) * (0) + (1) := by linarith only [hDeq, hSeq, hVeq, ha, hchg, hcr1, hdeq, hdl, hep0, hg1, hloss, hp, hpeq, hratio, hrg, hsc2, hsf, hwr, hzd0, hzz]
              clear * - h_rd; omega
            · linarith only [hDeq, hSeq, hVeq, ha, hcf, hchg, hcr1, hdeq, hg1, hloss, hmp, hp, hpb2, hpeq, hratio, hrg, hsc2, hsf, hwr, hzd0, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hcf, hchgLo, hcr1, hg1, hloss, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzd0, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hSeq, ha, hcf, hchg, hg1, hloss, hmcap, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzz]
          · linarith only [hDeq, hH, hcf, hchg, hcr1, hdl, hff, hg1, hh, hmcap, hmp, ho, hp, hpb1, hpb2, hsf, hwr, hyd, hyy1, hzz]
          · linarith only [hDeq, hH, hcf, hchgLo, hcr1, hdl, hep0, hff, hg1, hh, hmcap, hmp, ho, hp, hpb2, hsf, hwr, hyd, hyy1, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hSeq, ha, hcf, hchg, hg1, hloss, hmcap, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzz]
          · linarith only [hDeq, hH, ha, hcf, hchg, hcr1, hcr2, hdl, hff, hg1, hmp, ho, hpb1, hpb2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, ha, hcf, hchgLo, hcr1, hcr2, hdl, hff, hg1, hmp, ho, hpb1, hpb2, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hSeq, ha, hcf, hchg, hcr1, hep0, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · rcases hrg with hrg | hrg
            · have h_rd : (2 : ℤ) * (9 * g1 - 9 * R - 2 * k - 26 * x - 3 * chg - 8 * zz) ≤ (2 : ℤ) * (0) + (1) := by linarith only [hDeq, hSeq, hVeq, ha, hchg, hcr1, hdeq, hdl, hep0, hg1, hloss, hp, hpeq, hratio, hrg, hsc2, hsf, hwr, hzd0, hzz]
              clear * - h_rd; omega
            · linarith only [hDeq, hSeq, hVeq, ha, hcf, hchg, hcr1, hdeq, hep0, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hratio, hrg, hsc2, hsf, hwr, hzd0, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hcf, hchgLo, hcr1, hep0, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzd0, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hSeq, ha, hcf, hchg, hdl, hep0, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzz]
          · linarith only [hDeq, hH, hcf, hchg, hcr1, hdl, hep0, hff, hg1, hh, hmcap, hmp, ho, hp, hpb2, hsf, hwr, hyd, hyy1, hzz]
          · linarith only [hDeq, hH, hcf, hchgLo, hcr1, hdl, hep0, hff, hg1, hh, hmcap, hmp, ho, hp, hpb2, hsf, hwr, hyd, hyy1, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hSeq, ha, hcf, hchg, hcr2, hep0, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, hcf, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hmp, ho, hp, hpb2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, hcf, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hmp, ho, hp, hpb2, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have h_rd : (24 : ℤ) * (9 * g1 - 9 * R - 2 * k - 26 * x - 3 * chg - 8 * zz) ≤ (24 : ℤ) * (0) + (23) := by linarith only [hDeq, ha, hcf, hchg, hdl, hep0, hg1, hh, hloss, hmcap, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
            clear * - h_rd; omega
          · rcases hrg with hrg | hrg
            · have h_rd : (2 : ℤ) * (9 * g1 - 9 * R - 2 * k - 26 * x - 3 * chg - 8 * zz) ≤ (2 : ℤ) * (0) + (1) := by linarith only [hDeq, hSeq, hVeq, ha, hchg, hcr1, hdeq, hdl, hep0, hg1, hloss, hp, hpeq, hratio, hrg, hsc2, hsf, hwr, hzd0, hzz]
              clear * - h_rd; omega
            · rcases hyy with hyy | hyy
              · rcases hep with hep | hep
                · clear * - hDeq hSeq hVeq hcf hchgLo hcr1 hdeq hep hg1 hh hloss hmp hpb1 hpb2 hpeq hratio hrg hsc2 hsf hwr hzd0 hzz; omega
                · linarith only [hDeq, hSeq, hVeq, ha, hcf, hchg, hcr1, hdeq, hep, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hratio, hrg, hsc2, hsf, hwr, hzd0, hzz]
              · rcases hep with hep | hep
                · clear * - hDeq hSeq hVeq hcf hchgLo hcr1 hdeq hep hg1 hh hloss hmp hpb1 hpb2 hpeq hratio hrg hsc2 hsf hwr hzd0 hzz; omega
                · linarith only [hDeq, hSeq, hVeq, hcf, hchg, hcr1, hdeq, hep, hff, hg1, hh, hloss, hmp, ho, hp, hpb2, hpeq, hratio, hrg, hsc2, hsf, hwr, hyy, hzd0, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hcf, hchgLo, hcr1, hep0, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzd0, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have h_rd : (24 : ℤ) * (9 * g1 - 9 * R - 2 * k - 26 * x - 3 * chg - 8 * zz) ≤ (24 : ℤ) * (0) + (23) := by linarith only [hDeq, ha, hcf, hchg, hdl, hep0, hg1, hh, hloss, hmcap, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
            clear * - h_rd; omega
          · linarith only [hDeq, hH, hcf, hchg, hcr1, hdl, hep0, hff, hg1, hh, hmcap, hmp, ho, hp, hpb2, hsf, hwr, hyd, hyy1, hzz]
          · linarith only [hDeq, hH, hcf, hchgLo, hcr1, hdl, hep0, hff, hg1, hh, hmcap, hmp, ho, hp, hpb2, hsf, hwr, hyd, hyy1, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have h_rd : (24 : ℤ) * (9 * g1 - 9 * R - 2 * k - 26 * x - 3 * chg - 8 * zz) ≤ (24 : ℤ) * (0) + (23) := by linarith only [hDeq, ha, hcf, hchg, hdl, hep0, hg1, hh, hloss, hmcap, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
            clear * - h_rd; omega
          · linarith only [hDeq, hH, hcf, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hmp, ho, hp, hpb2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, hcf, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hmp, ho, hp, hpb2, hsf, hwr, hyd, hyy1, hzd0, hzz]
private theorem lossI6413_three_int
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
    (hres : 18 ≤ a + zz + 4 * sc) (chg H az : ℤ) (hH : 16 ≤ H) (hchg : 0 ≤ chg) (hchgLo : g1 - H ≤ chg) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hg1c : (g1 = 0 ∧ zz = 0) ∨ (g1 = H ∧ zd = 0 ∧ zz = 1) ∨ (2 * H ≤ g1 ∧ zd = 0 ∧ zz = 1)) (hrg : 16 * az ≤ 5 * H ∨ 6 * H ≤ 16 * az) :
    9 * g1 - 9 * R - 2 * k - 26 * x - 3 * chg - 8 * zz ≤ -24 := by
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
  · rcases hpe with ⟨hp, hpl⟩ | hp
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hSeq, ha, hchg, hcr1, hep0, hg1, hm, hmcap, hpl, hres, hsf, hwr, hzd, hzz]
          · rcases hrg with hrg | hrg
            · rcases hyy with hyy | hyy
              · rcases hep with hep | hep
                · clear * - hDeq hchgLo hcr1 hdl hep hg1 hloss hm hmcap hpeq hsc2 hsf hwr hzd0 hzz; omega
                · clear * - hDeq hchgLo hcr1 hdl hep hg1 hloss hm hp hpeq hsc2 hsf hwr hzd0 hzz; omega
              · rcases hep with hep | hep
                · clear * - hDeq hchgLo hcr1 hdl hep hg1 hloss hm hmcap hpeq hsc2 hsf hwr hzd0 hzz; omega
                · clear * - hDeq hchgLo hcr1 hdl hep hg1 hloss hm hp hpeq hsc2 hsf hwr hzd0 hzz; omega
            · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr1, hdeq, hloss, hm, hmcap, hpeq, hratio, hrg, hsc2, hsf, hwr, hzd0, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchgLo, hcr1, hg1, hloss, hm, hmcap, hpeq, hres, hsc2, hsf, hwr, hzd0, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · rcases hrg with hrg | hrg
            · rcases hyy with hyy | hyy
              · linarith only [hDeq, hSeq, ha, hcf, hchg, hcr1, hff, hg1, hh, hm, hmcap, hmp, hpb2, hres, hsf, hwr, hyd, hyy, hzz]
              · rcases hep with hep | hep
                · clear * - hDeq hSeq ha hchg hep hff hloss hmcap hpb1 hpeq hres hsc2 hsf hwp hyy hzz; omega
                · clear * - hDeq hP hSeq hcf hchg hep hff hg1 hloss hm hmcap hpb1 hpeq hpl hres hsc2 hsf hwr hyy hzz; omega
            · rcases hyy with hyy | hyy
              · linarith only [hDeq, hSeq, ha, hcf, hchg, hcr1, hff, hg1, hh, hm, hmcap, hmp, hpb2, hres, hsf, hwr, hyd, hyy, hzz]
              · rcases hep with hep | hep
                · clear * - hDeq hSeq ha hchg hep hff hloss hmcap hpb1 hpeq hres hsc2 hsf hwp hyy hzz; omega
                · clear * - hDeq hP hSeq hcf hchg hep hff hg1 hloss hm hmcap hpb1 hpeq hpl hres hsc2 hsf hwr hyy hzz; omega
          · linarith only [hDeq, hH, hSeq, ha, hchg, hcr1, hff, hg1, hh, hloss, hpeq, hres, hsc2, hsf, hyd, hyy1, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchgLo, hcr1, hff, hg1, hh, hloss, hpeq, hres, hsc2, hsf, hyd, hyy1, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hSeq, ha, hchg, hcr2, hep0, hg1, hm, hmcap, hpl, hres, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, hep1, hff, hg1, hloss, hp, hpb1, hpeq, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, ha, hchgLo, hcr1, hcr2, hdl, hep1, hff, hg1, hloss, hp, hpb1, hpeq, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hSeq, ha, hchg, hcr1, hep0, hg1, hm, hmcap, hpl, hres, hsf, hwr, hzd, hzz]
          · rcases hrg with hrg | hrg
            · rcases hyy with hyy | hyy
              · rcases hep with hep | hep
                · clear * - hDeq hchgLo hcr1 hdl hep hg1 hloss hm hmcap hpeq hsc2 hsf hwr hzd0 hzz; omega
                · linarith only [hDeq, hSeq, ha, hchg, hcr1, hep, hh, hloss, hm, hpb1, hpeq, hres, hsc2, hsf, hwr, hzd0, hzz]
              · rcases hep with hep | hep
                · clear * - hDeq hchgLo hcr1 hdl hep hg1 hloss hm hmcap hpeq hsc2 hsf hwr hzd0 hzz; omega
                · linarith only [hDeq, hSeq, ha, hchg, hcr1, hep, hh, hloss, hm, hpb1, hpeq, hres, hsc2, hsf, hwr, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr1, hdeq, hloss, hm, hmcap, hpeq, hratio, hrg, hsc2, hsf, hwr, hzd0, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchgLo, hcr1, hg1, hloss, hm, hmcap, hpeq, hres, hsc2, hsf, hwr, hzd0, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · rcases hrg with hrg | hrg
            · rcases hyy with hyy | hyy
              · linarith only [hDeq, hSeq, ha, hcf, hchg, hcr1, hep0, hff, hg1, hh, hm, hmp, hpb2, hres, hsf, hwr, hyd, hyy, hzz]
              · rcases hep with hep | hep
                · clear * - hDeq hSeq ha hchg hff hh hloss hpeq hres hsc2 hsf hwp hyy hzz; omega
                · have h_rd : (4 : ℤ) * (9 * g1 - 9 * R - 2 * k - 26 * x - 3 * chg - 8 * zz) ≤ (4 : ℤ) * (-24) + (3) := by linarith only [hDeq, hSeq, ha, hcf, hchg, hcr1, hep, hff, hg1, hh, hm, hmp, hpb2, hres, hsf, hwr, hyd, hyy, hzz]
                  clear * - h_rd; omega
            · rcases hyy with hyy | hyy
              · linarith only [hDeq, hSeq, ha, hcf, hchg, hcr1, hep0, hff, hg1, hh, hm, hmp, hpb2, hres, hsf, hwr, hyd, hyy, hzz]
              · rcases hep with hep | hep
                · clear * - hDeq hSeq ha hchg hff hh hloss hpeq hres hsc2 hsf hwp hyy hzz; omega
                · have h_rd : (4 : ℤ) * (9 * g1 - 9 * R - 2 * k - 26 * x - 3 * chg - 8 * zz) ≤ (4 : ℤ) * (-24) + (3) := by linarith only [hDeq, hSeq, ha, hcf, hchg, hcr1, hep, hff, hg1, hh, hm, hmp, hpb2, hres, hsf, hwr, hyd, hyy, hzz]
                  clear * - h_rd; omega
          · linarith only [hDeq, hH, hSeq, ha, hchg, hcr1, hff, hg1, hh, hloss, hpeq, hres, hsc2, hsf, hyd, hyy1, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchgLo, hcr1, hff, hg1, hh, hloss, hpeq, hres, hsc2, hsf, hyd, hyy1, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hSeq, ha, hchg, hcr2, hep0, hg1, hm, hmcap, hpl, hres, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchg, hcr1, hcr2, hff, hg1, hh, hloss, hpeq, hres, hsc2, hsf, hyd, hyy1, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchgLo, hcr1, hcr2, hff, hg1, hh, hloss, hpeq, hres, hsc2, hsf, hyd, hyy1, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hSeq, ha, hchg, hcr1, hep0, hg1, hm, hmcap, hpl, hres, hsf, hwr, hzd, hzz]
          · rcases hrg with hrg | hrg
            · rcases hyy with hyy | hyy
              · rcases hep with hep | hep
                · clear * - hDeq hchgLo hcr1 hdl hep hg1 hloss hm hmcap hpeq hsc2 hsf hwr hzd0 hzz; omega
                · linarith only [hDeq, hSeq, ha, hchg, hcr1, hep, hh, hloss, hm, hpb1, hpeq, hres, hsc2, hsf, hwr, hzd0, hzz]
              · rcases hep with hep | hep
                · clear * - hDeq hchgLo hcr1 hdl hep hg1 hloss hm hmcap hpeq hsc2 hsf hwr hzd0 hzz; omega
                · linarith only [hDeq, hSeq, ha, hchg, hcr1, hep, hh, hloss, hm, hpb1, hpeq, hres, hsc2, hsf, hwr, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr1, hdeq, hloss, hm, hmcap, hpeq, hratio, hrg, hsc2, hsf, hwr, hzd0, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchgLo, hcr1, hg1, hloss, hm, hmcap, hpeq, hres, hsc2, hsf, hwr, hzd0, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · rcases hrg with hrg | hrg
            · rcases hyy with hyy | hyy
              · linarith only [hDeq, hSeq, ha, hchg, hcr1, hep0, hff, hg1, hh, hm, hpl, hres, hsf, hyd, hyy, hzz]
              · rcases hep with hep | hep
                · clear * - hDeq hSeq ha hchg hff hh hloss hpeq hres hsc2 hsf hwp hyy hzz; omega
                · clear * - hDeq hSeq ha hchg hff hh hloss hpeq hres hsc2 hsf hwp hyy hzz; omega
            · rcases hyy with hyy | hyy
              · linarith only [hDeq, hSeq, ha, hchg, hcr1, hep0, hff, hg1, hh, hm, hpl, hres, hsf, hyd, hyy, hzz]
              · rcases hep with hep | hep
                · clear * - hDeq hSeq ha hchg hff hh hloss hpeq hres hsc2 hsf hwp hyy hzz; omega
                · clear * - hDeq hSeq ha hchg hff hh hloss hpeq hres hsc2 hsf hwp hyy hzz; omega
          · linarith only [hDeq, hH, hSeq, ha, hchg, hcr1, hff, hg1, hh, hloss, hpeq, hres, hsc2, hsf, hyd, hyy1, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchgLo, hcr1, hff, hg1, hh, hloss, hpeq, hres, hsc2, hsf, hyd, hyy1, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hSeq, ha, hchg, hcr2, hep0, hg1, hm, hmcap, hpl, hres, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchg, hcr1, hcr2, hff, hg1, hh, hloss, hpeq, hres, hsc2, hsf, hyd, hyy1, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchgLo, hcr1, hcr2, hff, hg1, hh, hloss, hpeq, hres, hsc2, hsf, hyd, hyy1, hzz]
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
        · have h_rd : (4 : ℤ) * (9 * g1 - 9 * R - 2 * k - 26 * x - 3 * chg - 8 * zz) ≤ (4 : ℤ) * (-24) + (3) := by linarith only [hDeq, hSeq, ha, hcf, hchg, hff, hg1, hh, hmcap, hmp, hp, hpb2, hres, hsf, hwp, hwr, hyy1, hzz]
          clear * - h_rd; omega
        · linarith only [hDeq, hH, hSeq, ha, hchg, hep1, hff, hg1, hloss, hm, hp, hpb1, hpeq, hres, hsc2, hsf, hwp, hyy1, hzz]
        · linarith only [hDeq, hH, hSeq, ha, hchgLo, hep1, hff, hg1, hloss, hm, hp, hpb1, hpeq, hres, hsc2, hsf, hwp, hyy1, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hSeq, ha, hchg, hcr1, hg1, hm, hmcap, hp, hres, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchg, hcr1, hg1, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd0, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchgLo, hcr1, hg1, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd0, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have h_rd : (8 : ℤ) * (9 * g1 - 9 * R - 2 * k - 26 * x - 3 * chg - 8 * zz) ≤ (8 : ℤ) * (-24) + (7) := by linarith only [hDeq, hSeq, ha, hcf, hchg, hcr1, hep0, hff, hg1, hh, hmcap, hmp, hp, hpb2, hres, hsf, hwr, hyd, hyy1, hzz]
            clear * - h_rd; omega
          · linarith only [hDeq, hH, hSeq, ha, hchg, hcr1, hff, hg1, hh, hloss, hpeq, hres, hsc2, hsf, hyd, hyy1, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchgLo, hcr1, hff, hg1, hh, hloss, hpeq, hres, hsc2, hsf, hyd, hyy1, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hSeq, ha, hchg, hcr2, hg1, hm, hmcap, hp, hres, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchg, hcr1, hcr2, hff, hg1, hh, hloss, hpeq, hres, hsc2, hsf, hyd, hyy1, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchgLo, hcr1, hcr2, hff, hg1, hh, hloss, hpeq, hres, hsc2, hsf, hyd, hyy1, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hSeq, ha, hchg, hcr1, hg1, hm, hmcap, hp, hres, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchg, hcr1, hg1, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd0, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchgLo, hcr1, hg1, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd0, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · rcases hrg with hrg | hrg
            · rcases hyy with hyy | hyy
              · linarith only [hDeq, hSeq, ha, hchg, hcr1, hff, hg1, hh, hmcap, hp, hres, hsc1, hsf, hyd, hyy, hzz]
              · rcases hep with hep | hep
                · clear * - hDeq hP hSeq hcf hchg hep hff hg1 hh hloss hp hpb1 hpeq hres hsc1 hsc2 hsf hyy hzz; omega
                · have h_rd : (6 : ℤ) * (9 * g1 - 9 * R - 2 * k - 26 * x - 3 * chg - 8 * zz) ≤ (6 : ℤ) * (-24) + (5) := by linarith only [hDeq, hSeq, ha, hchg, hcr1, hep, hff, hg1, hh, hp, hpb1, hres, hsc1, hsf, hyd, hyy, hzz]
                  clear * - h_rd; omega
            · rcases hyy with hyy | hyy
              · linarith only [hDeq, hSeq, ha, hchg, hcr1, hff, hg1, hh, hmcap, hp, hres, hsc1, hsf, hyd, hyy, hzz]
              · rcases hep with hep | hep
                · clear * - hDeq hP hSeq hcf hchg hep hff hg1 hh hloss hp hpb1 hpeq hres hsc1 hsc2 hsf hyy hzz; omega
                · have h_rd : (6 : ℤ) * (9 * g1 - 9 * R - 2 * k - 26 * x - 3 * chg - 8 * zz) ≤ (6 : ℤ) * (-24) + (5) := by linarith only [hDeq, hSeq, ha, hchg, hcr1, hep, hff, hg1, hh, hp, hpb1, hres, hsc1, hsf, hyd, hyy, hzz]
                  clear * - h_rd; omega
          · linarith only [hDeq, hH, hSeq, ha, hchg, hcr1, hff, hg1, hh, hloss, hpeq, hres, hsc2, hsf, hyd, hyy1, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchgLo, hcr1, hff, hg1, hh, hloss, hpeq, hres, hsc2, hsf, hyd, hyy1, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hSeq, ha, hchg, hcr2, hg1, hm, hmcap, hp, hres, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchg, hcr1, hcr2, hff, hg1, hh, hloss, hpeq, hres, hsc2, hsf, hyd, hyy1, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchgLo, hcr1, hcr2, hff, hg1, hh, hloss, hpeq, hres, hsc2, hsf, hyd, hyy1, hzz]
  · rcases hpe with ⟨hp, hpl⟩ | hp
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hSeq, ha, hchg, hcr1, hep0, hg1, hmcap, hpl, hres, hsc1, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hSeq, ha, hchg, hcr1, hep0, hloss, hmcap, hp, hpeq, hres, hsc2, hsf, hwr, hzd0, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchgLo, hcr1, hep0, hg1, hloss, hmcap, hp, hpeq, hres, hsc2, hsf, hwr, hzd0, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have h_rd : (6 : ℤ) * (9 * g1 - 9 * R - 2 * k - 26 * x - 3 * chg - 8 * zz) ≤ (6 : ℤ) * (-24) + (5) := by linarith only [hDeq, hSeq, ha, hcf, hchg, hcr1, hff, hg1, hh, hmcap, hmp, hpb2, hres, hsc1, hsf, hwr, hyd, hyy1, hzz]
            clear * - h_rd; omega
          · linarith only [hDeq, hH, hSeq, ha, hchg, hcr1, hcr2, hff, hg1, hloss, hp, hpb1, hpeq, hpl, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchgLo, hcr1, hcr2, hff, hg1, hloss, hp, hpb1, hpeq, hpl, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hSeq, ha, hchg, hcr2, hep0, hg1, hmcap, hpl, hres, hsc1, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, hep1, hff, hg1, hp, hpb1, hpl, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, ha, hchgLo, hcr1, hcr2, hdl, hep1, hff, hg1, hp, hpb1, hpl, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hSeq, ha, hchg, hcr1, hep0, hg1, hmcap, hpl, hres, hsc1, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hSeq, ha, hchg, hcr1, hep0, hloss, hmcap, hp, hpeq, hres, hsc2, hsf, hwr, hzd0, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchgLo, hcr1, hep0, hg1, hloss, hmcap, hp, hpeq, hres, hsc2, hsf, hwr, hzd0, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have h_rd : (6 : ℤ) * (9 * g1 - 9 * R - 2 * k - 26 * x - 3 * chg - 8 * zz) ≤ (6 : ℤ) * (-24) + (5) := by linarith only [hDeq, hSeq, ha, hcf, hchg, hcr1, hep0, hff, hg1, hh, hmp, hpb1, hpb2, hres, hsc1, hsf, hwr, hyd, hyy1, hzz]
            clear * - h_rd; omega
          · linarith only [hDeq, hH, hSeq, ha, hchg, hcr1, hcr2, hep0, hff, hg1, hh, hloss, hpeq, hpl, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchgLo, hcr1, hcr2, hep0, hff, hg1, hh, hloss, hpeq, hpl, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hSeq, ha, hchg, hcr2, hep0, hg1, hmcap, hpl, hres, hsc1, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchg, hcr1, hcr2, hep0, hff, hg1, hh, hloss, hpeq, hpl, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchgLo, hcr1, hcr2, hep0, hff, hg1, hh, hloss, hpeq, hpl, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hSeq, ha, hchg, hcr1, hep0, hg1, hmcap, hpl, hres, hsc1, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hSeq, ha, hchg, hcr1, hep0, hloss, hmcap, hp, hpeq, hres, hsc2, hsf, hwr, hzd0, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchgLo, hcr1, hep0, hg1, hloss, hmcap, hp, hpeq, hres, hsc2, hsf, hwr, hzd0, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · rcases hrg with hrg | hrg
            · rcases hyy with hyy | hyy
              · linarith only [hDeq, hSeq, ha, hchg, hcr1, hep0, hff, hg1, hh, hpb1, hpl, hres, hsc1, hsf, hyd, hyy, hzz]
              · rcases hep with hep | hep
                · clear * - hDeq hSeq ha hchg hep hff hg1 hh hpb1 hpl hres hsc1 hsf hwp hyy hzz; omega
                · omega
            · rcases hyy with hyy | hyy
              · linarith only [hDeq, hSeq, ha, hchg, hcr1, hep0, hff, hg1, hh, hpb1, hpl, hres, hsc1, hsf, hyd, hyy, hzz]
              · rcases hep with hep | hep
                · clear * - hDeq hSeq ha hchg hep hff hg1 hh hpb1 hpl hres hsc1 hsf hwp hyy hzz; omega
                · omega
          · linarith only [hDeq, hH, hSeq, ha, hchg, hcr1, hcr2, hep0, hff, hg1, hh, hloss, hpeq, hpl, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchgLo, hcr1, hcr2, hep0, hff, hg1, hh, hloss, hpeq, hpl, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hSeq, ha, hchg, hcr2, hep0, hg1, hmcap, hpl, hres, hsc1, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchg, hcr1, hcr2, hep0, hff, hg1, hh, hloss, hpeq, hpl, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchgLo, hcr1, hcr2, hep0, hff, hg1, hh, hloss, hpeq, hpl, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hSeq, ha, hchg, hcr1, hg1, hmcap, hp, hres, hsc1, hsf, hwr, hzd, hzz]
          · rcases hrg with hrg | hrg
            · have h_rd : (2 : ℤ) * (9 * g1 - 9 * R - 2 * k - 26 * x - 3 * chg - 8 * zz) ≤ (2 : ℤ) * (-24) + (1) := by linarith only [hDeq, hSeq, hVeq, ha, hchg, hcr1, hdeq, hg1, hloss, hp, hpeq, hratio, hres, hrg, hsc2, hsf, hwr, hzd0, hzz]
              clear * - h_rd; omega
            · linarith only [hDeq, hSeq, hVeq, ha, hchg, hcr1, hdeq, hg1, hloss, hmcap, hp, hpeq, hratio, hrg, hsc2, hsf, hwr, hzd0, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchgLo, hcr1, hg1, hloss, hmcap, hp, hpeq, hres, hsc2, hsf, hwr, hzd0, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hSeq, ha, hcf, hchg, hg1, hmcap, hmp, hp, hpb2, hres, hsc1, hsf, hwr, hzz]
          · linarith only [hDeq, hH, ha, hcf, hchg, hcr1, hdl, hff, hg1, hh, hmcap, hmp, hp, hpb1, hpb2, hsf, hwr, hyd, hyy1, hzz]
          · linarith only [hDeq, hH, ha, hcf, hchgLo, hcr1, hdl, hff, hg1, hh, hmcap, hmp, hp, hpb1, hpb2, hsf, hwr, hyd, hyy1, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hSeq, ha, hchg, hcr2, hg1, hmcap, hp, hres, hsc1, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, ha, hcf, hchg, hcr1, hcr2, hdl, hff, hg1, hh, hmp, hpb1, hpb2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, ha, hcf, hchgLo, hcr1, hcr2, hdl, hff, hg1, hh, hmp, hpb1, hpb2, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hSeq, ha, hchg, hcr1, hg1, hmcap, hp, hres, hsc1, hsf, hwr, hzd, hzz]
          · rcases hrg with hrg | hrg
            · have h_rd : (2 : ℤ) * (9 * g1 - 9 * R - 2 * k - 26 * x - 3 * chg - 8 * zz) ≤ (2 : ℤ) * (-24) + (1) := by linarith only [hDeq, hSeq, hVeq, ha, hchg, hcr1, hdeq, hg1, hloss, hp, hpeq, hratio, hres, hrg, hsc2, hsf, hwr, hzd0, hzz]
              clear * - h_rd; omega
            · linarith only [hDeq, hSeq, hVeq, ha, hchg, hcr1, hdeq, hg1, hloss, hmcap, hp, hpeq, hratio, hrg, hsc2, hsf, hwr, hzd0, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchgLo, hcr1, hg1, hloss, hmcap, hp, hpeq, hres, hsc2, hsf, hwr, hzd0, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hSeq, ha, hcf, hchg, hep0, hg1, hh, hmcap, hmp, hp, hpb2, hres, hsc1, hsf, hwr, hzz]
          · linarith only [hDeq, hH, ha, hcf, hchg, hcr1, hdl, hep0, hff, hg1, hh, hmcap, hmp, hp, hpb2, hsf, hwr, hyd, hyy1, hzz]
          · linarith only [hDeq, hH, ha, hcf, hchgLo, hcr1, hdl, hep0, hff, hg1, hh, hmcap, hmp, hp, hpb2, hsf, hwr, hyd, hyy1, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hSeq, ha, hchg, hcr2, hg1, hmcap, hp, hres, hsc1, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, ha, hcf, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hmp, hp, hpb2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, ha, hcf, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hmp, hp, hpb2, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hSeq, ha, hchg, hcr1, hg1, hmcap, hp, hres, hsc1, hsf, hwr, hzd, hzz]
          · rcases hrg with hrg | hrg
            · have h_rd : (2 : ℤ) * (9 * g1 - 9 * R - 2 * k - 26 * x - 3 * chg - 8 * zz) ≤ (2 : ℤ) * (-24) + (1) := by linarith only [hDeq, hSeq, hVeq, ha, hchg, hcr1, hdeq, hg1, hloss, hp, hpeq, hratio, hres, hrg, hsc2, hsf, hwr, hzd0, hzz]
              clear * - h_rd; omega
            · linarith only [hDeq, hSeq, hVeq, ha, hchg, hcr1, hdeq, hg1, hloss, hmcap, hp, hpeq, hratio, hrg, hsc2, hsf, hwr, hzd0, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchgLo, hcr1, hg1, hloss, hmcap, hp, hpeq, hres, hsc2, hsf, hwr, hzd0, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · rcases hrg with hrg | hrg
            · rcases hyy with hyy | hyy
              · linarith only [hDeq, hSeq, ha, hcf, hchg, hcr1, hep0, hff, hg1, hh, hmcap, hmp, hp, hpb2, hres, hsf, hwr, hyd, hyy, hzz]
              · rcases hep with hep | hep
                · clear * - hDeq hP hcf hchg hdl hep hff hg1 hh hmp hp hpb1 hpb2 hsc1 hsf hwr hyy hzz; omega
                · have h_rd : (4 : ℤ) * (9 * g1 - 9 * R - 2 * k - 26 * x - 3 * chg - 8 * zz) ≤ (4 : ℤ) * (-24) + (3) := by linarith only [hDeq, hSeq, ha, hcf, hchg, hcr1, hep, hff, hg1, hh, hmp, hp, hpb1, hpb2, hres, hsf, hwr, hyd, hyy, hzz]
                  clear * - h_rd; omega
            · rcases hyy with hyy | hyy
              · linarith only [hDeq, hSeq, ha, hcf, hchg, hcr1, hep0, hff, hg1, hh, hmcap, hmp, hp, hpb2, hres, hsf, hwr, hyd, hyy, hzz]
              · rcases hep with hep | hep
                · clear * - hDeq hP hcf hchg hdl hep hff hg1 hh hmp hp hpb1 hpb2 hsc1 hsf hwr hyy hzz; omega
                · have h_rd : (4 : ℤ) * (9 * g1 - 9 * R - 2 * k - 26 * x - 3 * chg - 8 * zz) ≤ (4 : ℤ) * (-24) + (3) := by linarith only [hDeq, hSeq, ha, hcf, hchg, hcr1, hep, hff, hg1, hh, hmp, hp, hpb1, hpb2, hres, hsf, hwr, hyd, hyy, hzz]
                  clear * - h_rd; omega
          · linarith only [hDeq, hH, ha, hcf, hchg, hcr1, hdl, hep0, hff, hg1, hh, hmcap, hmp, hp, hpb2, hsf, hwr, hyd, hyy1, hzz]
          · linarith only [hDeq, hH, ha, hcf, hchgLo, hcr1, hdl, hep0, hff, hg1, hh, hmcap, hmp, hp, hpb2, hsf, hwr, hyd, hyy1, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hSeq, ha, hchg, hcr2, hg1, hmcap, hp, hres, hsc1, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, ha, hcf, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hmp, hp, hpb2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, ha, hcf, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hmp, hp, hpb2, hsf, hwr, hyd, hyy1, hzd0, hzz]
private theorem lossI6413_one_tail (b c d e f h : ℤ)
    (he : 0 ≤ e) (hrg : 16 * f ≤ 5 * d)
    (h1 : 0 ≤ c - 4 * f + 2 * h)
    (h2 : -1 ≤ b - c - d + 4 * f - h)
    (h3 : -4 ≤ 9 * b + 5 * c - d - 4 * f - h) :
    -14 ≤ 34 * b + 13 * c + 3 * e - 36 * f := by
  by_contra hlt
  have h0 : c - 4 * f + 2 * h = 0 := by
    have hu : 5 * (c - 4 * f + 2 * h) ≤ 4 := by linarith only [he, hrg, h1, h2, h3, hlt]
    omega
  have h2eq : b - c - d + 4 * f - h = -1 := by
    have hu : 7 * (b - c - d + 4 * f - h) ≤ -3 := by linarith only [he, hrg, h1, h2, h3, hlt]
    omega
  have hmod : 20 * h ≤ 8 * d + 16 * f - 5 := by linarith only [h0, h2eq, h3]
  have hmod' : 20 * h ≤ 8 * d + 16 * f - 8 := by omega
  linarith only [he, hrg, h0, h2eq, hmod', hlt]

private theorem lossI6413_one_int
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
    (hres : -10 ≤ a + zz + 4 * sc) (chg H az : ℤ) (hH : 16 ≤ H) (hchg : 0 ≤ chg) (hchgLo : g1 - H ≤ chg) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hg1c : (g1 = 0 ∧ zz = 0) ∨ (g1 = H ∧ zd = 0 ∧ zz = 1) ∨ (2 * H ≤ g1 ∧ zd = 0 ∧ zz = 1)) (hrg : 16 * az ≤ 5 * H ∨ 6 * H ≤ 16 * az) :
    9 * g1 - 9 * R - 2 * k - 26 * x - 3 * chg - 8 * zz ≤ 15 := by
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
  · rcases hpe with ⟨hp, hpl⟩ | hp
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hP, hSeq, hcf, hchg, hcr1, hff, hg1, hh, hm, hmcap, hmp, hpb2, hres, hsf, hwr, hyy1, hzd, hzz]
          · rcases hrg with hrg | hrg
            · rcases hyy with hyy | hyy
              · linarith only [hDeq, hP, hSeq, ha, hcf, hchg, hcr1, hdl, hff, hloss, hpb1, hpeq, hres, hsc2, hsf, hwr, hyy, hzd0, hzz]
              · rcases hep with hep | hep
                · clear * - hDeq hchgLo hcr1 hdl hep hg1 hloss hm hp hpeq hsc2 hsf hwr hzd0 hzz; omega
                · linarith only [hDeq, hchg, hcr1, hdl, hep, hloss, hm, hp, hpeq, hsc2, hsf, hwr, hzd0, hzz]
            · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchg, hdeq, hloss, ho, hpeq, hratio, hrg, hsc2, hsf, hzd0, hzz]
          · linarith only [hDeq, hH, hP, hSeq, hcf, hchgLo, hff, hg1, hh, hloss, ho, hpeq, hres, hsc2, hsf, hyy1, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have h_rd : (4 : ℤ) * (9 * g1 - 9 * R - 2 * k - 26 * x - 3 * chg - 8 * zz) ≤ (4 : ℤ) * (15) + (3) := by linarith only [hDeq, hP, hSeq, hcf, hchg, hff, hg1, hh, hm, hmcap, hmp, ho, hpb2, hres, hsf, hwr, hyy1, hzz]
            clear * - h_rd; omega
          · linarith only [hDeq, hH, hSeq, hchg, hcr1, hcr2, hep1, hff, hg1, hloss, ho, hp, hpb1, hpeq, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, hSeq, hchgLo, hcr1, hff, hg1, hh, hloss, ho, hpeq, hres, hsc2, hsf, hyd, hyy1, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hP, hSeq, hcf, hchg, hcr2, hff, hg1, hh, hm, hmcap, hmp, hpb2, hres, hsf, hwr, hyy1, hzd, hzz]
          · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, hep1, hff, hg1, hloss, hp, hpb1, hpeq, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, ha, hchgLo, hcr1, hcr2, hdl, hep1, hff, hg1, hloss, hp, hpb1, hpeq, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hP, hSeq, hcf, hchg, hcr1, hep0, hff, hg1, hh, hm, hmcap, hmp, hpb2, hres, hsf, hwr, hyy1, hzd, hzz]
          · rcases hrg with hrg | hrg
            · rcases hyy with hyy | hyy
              · have h_rd : (8 : ℤ) * (9 * g1 - 9 * R - 2 * k - 26 * x - 3 * chg - 8 * zz) ≤ (8 : ℤ) * (15) + (7) := by linarith only [hDeq, hP, hSeq, ha, hcf, hchg, hff, hh, hloss, hpeq, hres, hsc2, hsf, hyy, hzz]
                clear * - h_rd; omega
              · rcases hep with hep | hep
                · clear * - hDeq hchgLo hcr1 hdl hep hg1 hloss hm hp hpeq hsc2 hsf hwr hzd0 hzz; omega
                · linarith only [hDeq, hchg, hcr1, hdl, hep, hloss, hm, hp, hpeq, hsc2, hsf, hwr, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr1, hdeq, hloss, hm, hmcap, hpeq, hratio, hrg, hsc2, hsf, hwr, hzd0, hzz]
          · linarith only [hDeq, hH, hP, hSeq, hcf, hchgLo, hcr1, hff, hg1, hh, hloss, hm, hmcap, hpeq, hres, hsc2, hsf, hwr, hyy1, hzd0, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have h_rd : (4 : ℤ) * (9 * g1 - 9 * R - 2 * k - 26 * x - 3 * chg - 8 * zz) ≤ (4 : ℤ) * (15) + (3) := by linarith only [hDeq, hP, hSeq, hcf, hchg, hep0, hff, hg1, hh, hm, hmp, hpb2, hpl, hres, hsf, hwr, hyy1, hzz]
            clear * - h_rd; omega
          · linarith only [hDeq, hH, hSeq, hchg, hcr1, hff, hg1, hh, hloss, ho, hpeq, hres, hsc2, hsf, hyd, hyy1, hzz]
          · linarith only [hDeq, hH, hSeq, hchgLo, hcr1, hff, hg1, hh, hloss, ho, hpeq, hres, hsc2, hsf, hyd, hyy1, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hP, hSeq, hcf, hchg, hcr2, hep0, hff, hg1, hh, hm, hmcap, hmp, hpb2, hres, hsf, hwr, hyy1, hzd, hzz]
          · linarith only [hDeq, hH, hSeq, hchg, hcr1, hcr2, hff, hg1, hh, hloss, ho, hpeq, hres, hsc2, hsf, hyd, hyy1, hzz]
          · linarith only [hDeq, hH, hSeq, hchgLo, hcr1, hcr2, hff, hg1, hh, hloss, ho, hpeq, hres, hsc2, hsf, hyd, hyy1, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hP, hSeq, hcf, hchg, hcr1, hff, hh, hloss, hm, hmcap, hpeq, hres, hsc2, hsf, hwr, hyy1, hzd, hzz]
          · rcases hrg with hrg | hrg
            · rcases hyy with hyy | hyy
              · have h_rd : (8 : ℤ) * (9 * g1 - 9 * R - 2 * k - 26 * x - 3 * chg - 8 * zz) ≤ (8 : ℤ) * (15) + (7) := by linarith only [hDeq, hP, hSeq, ha, hcf, hchg, hff, hh, hloss, hpeq, hres, hsc2, hsf, hyy, hzz]
                clear * - h_rd; omega
              · rcases hep with hep | hep
                · clear * - hDeq hchgLo hcr1 hdl hep hg1 hloss hm hp hpeq hsc2 hsf hwr hzd0 hzz; omega
                · linarith only [hDeq, hchg, hcr1, hdl, hep, hloss, hm, hp, hpeq, hsc2, hsf, hwr, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr1, hdeq, hloss, hm, hmcap, hpeq, hratio, hrg, hsc2, hsf, hwr, hzd0, hzz]
          · linarith only [hDeq, hH, hP, hSeq, hcf, hchgLo, hcr1, hff, hg1, hh, hloss, hm, hmcap, hpeq, hres, hsc2, hsf, hwr, hyy1, hzd0, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have h_rd : (4 : ℤ) * (9 * g1 - 9 * R - 2 * k - 26 * x - 3 * chg - 8 * zz) ≤ (4 : ℤ) * (15) + (3) := by linarith only [hDeq, hP, hSeq, hcf, hchg, hep0, hff, hg1, hh, hloss, hm, hpeq, hpl, hres, hsc2, hsf, hyy1, hzz]
            clear * - h_rd; omega
          · linarith only [hDeq, hH, hSeq, hchg, hcr1, hff, hg1, hh, hloss, ho, hpeq, hres, hsc2, hsf, hyd, hyy1, hzz]
          · linarith only [hDeq, hH, hSeq, hchgLo, hcr1, hff, hg1, hh, hloss, ho, hpeq, hres, hsc2, hsf, hyd, hyy1, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hP, hSeq, hcf, hchg, hcr2, hff, hh, hloss, hm, hmcap, hpeq, hres, hsc2, hsf, hwr, hyy1, hzd, hzz]
          · linarith only [hDeq, hH, hSeq, hchg, hcr1, hcr2, hff, hg1, hh, hloss, ho, hpeq, hres, hsc2, hsf, hyd, hyy1, hzz]
          · linarith only [hDeq, hH, hSeq, hchgLo, hcr1, hcr2, hff, hg1, hh, hloss, ho, hpeq, hres, hsc2, hsf, hyd, hyy1, hzz]
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
        · have h_rd : (4 : ℤ) * (9 * g1 - 9 * R - 2 * k - 26 * x - 3 * chg - 8 * zz) ≤ (4 : ℤ) * (15) + (3) := by linarith only [hDeq, hP, hSeq, hcf, hchg, hff, hg1, hh, hmcap, hmp, ho, hp, hpb2, hres, hsf, hwr, hyy1, hzz]
          clear * - h_rd; omega
        · linarith only [hDeq, hH, hSeq, ha, hchg, hep1, hff, hg1, hloss, hm, hp, hpb1, hpeq, hres, hsc2, hsf, hwp, hyy1, hzz]
        · linarith only [hDeq, hH, hSeq, ha, hchgLo, hep1, hff, hg1, hloss, hm, hp, hpb1, hpeq, hres, hsc2, hsf, hwp, hyy1, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hSeq, hcf, hchg, hcr1, hep0, hg1, hh, hm, hmcap, hmp, hp, hpb2, hres, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchg, hcr1, hg1, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd0, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchgLo, hcr1, hg1, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd0, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have h_rd : (8 : ℤ) * (9 * g1 - 9 * R - 2 * k - 26 * x - 3 * chg - 8 * zz) ≤ (8 : ℤ) * (15) + (7) := by linarith only [hDeq, hP, hSeq, hcf, hchg, hep0, hff, hg1, hh, hmcap, hmp, ho, hp, hpb2, hres, hsf, hwr, hyy1, hzz]
            clear * - h_rd; omega
          · linarith only [hDeq, hH, hSeq, hchg, hcr1, hff, hg1, hh, hloss, ho, hpeq, hres, hsc2, hsf, hyd, hyy1, hzz]
          · linarith only [hDeq, hH, hSeq, hchgLo, hcr1, hff, hg1, hh, hloss, ho, hpeq, hres, hsc2, hsf, hyd, hyy1, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hSeq, hcf, hchg, hcr2, hep0, hg1, hh, hm, hmcap, hmp, hp, hpb2, hres, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, hSeq, hchg, hcr1, hcr2, hff, hg1, hh, hloss, ho, hpeq, hres, hsc2, hsf, hyd, hyy1, hzz]
          · linarith only [hDeq, hH, hSeq, hchgLo, hcr1, hcr2, hff, hg1, hh, hloss, ho, hpeq, hres, hsc2, hsf, hyd, hyy1, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hSeq, hchg, hcr1, hg1, hloss, hm, hmcap, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchg, hcr1, hg1, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd0, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchgLo, hcr1, hg1, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd0, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have h_rd : (6 : ℤ) * (9 * g1 - 9 * R - 2 * k - 26 * x - 3 * chg - 8 * zz) ≤ (6 : ℤ) * (15) + (5) := by linarith only [hDeq, hP, hSeq, hcf, hchg, hff, hg1, hh, hloss, hmcap, hp, hpeq, hres, hsc1, hsc2, hsf, hyy1, hzz]
            clear * - h_rd; omega
          · linarith only [hDeq, hH, hSeq, hchg, hcr1, hff, hg1, hh, hloss, ho, hpeq, hres, hsc2, hsf, hyd, hyy1, hzz]
          · linarith only [hDeq, hH, hSeq, hchgLo, hcr1, hff, hg1, hh, hloss, ho, hpeq, hres, hsc2, hsf, hyd, hyy1, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hSeq, hchg, hcr2, hg1, hloss, hm, hmcap, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, hSeq, hchg, hcr1, hcr2, hff, hg1, hh, hloss, ho, hpeq, hres, hsc2, hsf, hyd, hyy1, hzz]
          · linarith only [hDeq, hH, hSeq, hchgLo, hcr1, hcr2, hff, hg1, hh, hloss, ho, hpeq, hres, hsc2, hsf, hyd, hyy1, hzz]
  · rcases hpe with ⟨hp, hpl⟩ | hp
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hP, hSeq, hcf, hchg, hcr1, hff, hg1, hh, hm, hmcap, hmp, hpb2, hres, hsf, hwr, hyy1, hzd, hzz]
          · rcases hrg with hrg | hrg
            · rcases hyy with hyy | hyy
              · have h_rd : (2 : ℤ) * (9 * g1 - 9 * R - 2 * k - 26 * x - 3 * chg - 8 * zz) ≤ (2 : ℤ) * (15) + (1) := by linarith only [hDeq, hP, hSeq, ha, hcf, hchg, hcr1, hep0, hff, hloss, hp, hpb1, hpeq, hres, hsc2, hsf, hwr, hyy, hzd0, hzz]
                clear * - h_rd; omega
              · rcases hep with hep | hep
                · clear * - hDeq hchgLo hcr1 hdl hep hg1 hloss hp hpeq hsc1 hsc2 hsf hwr hzd0 hzz; omega
                · linarith only [hDeq, hchg, hcr1, hdl, hep, hloss, hp, hpeq, hsc1, hsc2, hsf, hwr, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr1, hdeq, hep0, hloss, hmcap, hp, hpeq, hratio, hrg, hsc2, hsf, hwr, hzd0, hzz]
          · linarith only [hDeq, hH, hP, hSeq, hcf, hchgLo, hcr1, hep0, hff, hg1, hh, hloss, hmcap, hp, hpeq, hres, hsc2, hsf, hwr, hyy1, hzd0, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have h_rd : (4 : ℤ) * (9 * g1 - 9 * R - 2 * k - 26 * x - 3 * chg - 8 * zz) ≤ (4 : ℤ) * (15) + (3) := by linarith only [hDeq, hP, hSeq, hcf, hchg, hff, hg1, hh, hm, hmcap, hmp, ho, hpb2, hres, hsf, hwr, hyy1, hzz]
            clear * - h_rd; omega
          · linarith only [hDeq, hH, hSeq, hchg, hcr1, hcr2, hff, hg1, hloss, ho, hp, hpb1, hpeq, hpl, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, hSeq, hchgLo, hcr1, hcr2, hff, hg1, hloss, ho, hp, hpb1, hpeq, hpl, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hP, hSeq, hcf, hchg, hcr2, hff, hg1, hh, hm, hmcap, hmp, hpb2, hres, hsf, hwr, hyy1, hzd, hzz]
          · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, hep1, hff, hg1, hp, hpb1, hpl, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, ha, hchgLo, hcr1, hcr2, hdl, hep1, hff, hg1, hp, hpb1, hpl, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hP, hSeq, hcf, hchg, hcr1, hep0, hff, hg1, hh, hm, hmcap, hmp, hpb2, hres, hsf, hwr, hyy1, hzd, hzz]
          · rcases hrg with hrg | hrg
            · rcases hyy with hyy | hyy
              · have h_rd : (12 : ℤ) * (9 * g1 - 9 * R - 2 * k - 26 * x - 3 * chg - 8 * zz) ≤ (12 : ℤ) * (15) + (11) := by linarith only [hDeq, hP, hSeq, ha, hcf, hchg, hcr1, hep0, hff, hh, hloss, hp, hpeq, hres, hsc2, hsf, hwr, hyy, hzd0, hzz]
                clear * - h_rd; omega
              · rcases hep with hep | hep
                · clear * - hDeq hchgLo hcr1 hdl hep hg1 hloss hp hpeq hsc1 hsc2 hsf hwr hzd0 hzz; omega
                · linarith only [hDeq, hchg, hcr1, hdl, hep, hloss, hp, hpeq, hsc1, hsc2, hsf, hwr, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr1, hdeq, hep0, hloss, hmcap, hp, hpeq, hratio, hrg, hsc2, hsf, hwr, hzd0, hzz]
          · linarith only [hDeq, hH, hP, hSeq, hcf, hchgLo, hcr1, hep0, hff, hg1, hh, hloss, hmcap, hp, hpeq, hres, hsc2, hsf, hwr, hyy1, hzd0, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have h_rd : (4 : ℤ) * (9 * g1 - 9 * R - 2 * k - 26 * x - 3 * chg - 8 * zz) ≤ (4 : ℤ) * (15) + (3) := by linarith only [hDeq, hP, ha, hcf, hchg, hdl, hep0, hff, hg1, hh, hm, hmp, hpb2, hsf, hwr, hyy1, hzz]
            clear * - h_rd; omega
          · linarith only [hDeq, hH, hSeq, hchg, hcr1, hcr2, hep0, hff, hg1, hh, hloss, ho, hpeq, hpl, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, hSeq, hchgLo, hcr1, hcr2, hep0, hff, hg1, hh, hloss, ho, hpeq, hpl, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hP, hSeq, hcf, hchg, hcr2, hep0, hff, hg1, hh, hm, hmcap, hmp, hpb2, hres, hsf, hwr, hyy1, hzd, hzz]
          · linarith only [hDeq, hH, hSeq, hchg, hcr1, hcr2, hep0, hff, hg1, hh, hloss, ho, hpeq, hpl, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, hSeq, hchgLo, hcr1, hcr2, hep0, hff, hg1, hh, hloss, ho, hpeq, hpl, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hP, hSeq, hcf, hchg, hcr1, hep0, hff, hh, hloss, hmcap, hp, hpeq, hres, hsc2, hsf, hwr, hyy1, hzd, hzz]
          · rcases hrg with hrg | hrg
            · rcases hyy with hyy | hyy
              · have h_rd : (12 : ℤ) * (9 * g1 - 9 * R - 2 * k - 26 * x - 3 * chg - 8 * zz) ≤ (12 : ℤ) * (15) + (11) := by linarith only [hDeq, hP, hSeq, ha, hcf, hchg, hcr1, hep0, hff, hh, hloss, hp, hpeq, hres, hsc2, hsf, hwr, hyy, hzd0, hzz]
                clear * - h_rd; omega
              · rcases hep with hep | hep
                · clear * - hDeq hchgLo hcr1 hdl hep hg1 hloss hp hpeq hsc1 hsc2 hsf hwr hzd0 hzz; omega
                · linarith only [hDeq, hchg, hcr1, hdl, hep, hloss, hp, hpeq, hsc1, hsc2, hsf, hwr, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr1, hdeq, hep0, hloss, hmcap, hp, hpeq, hratio, hrg, hsc2, hsf, hwr, hzd0, hzz]
          · linarith only [hDeq, hH, hP, hSeq, hcf, hchgLo, hcr1, hep0, hff, hg1, hh, hloss, hmcap, hp, hpeq, hres, hsc2, hsf, hwr, hyy1, hzd0, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have h_rd : (8 : ℤ) * (9 * g1 - 9 * R - 2 * k - 26 * x - 3 * chg - 8 * zz) ≤ (8 : ℤ) * (15) + (7) := by linarith only [hDeq, hP, hSeq, hcf, hchg, hep0, hff, hg1, hh, hloss, hmcap, hp, hpeq, hpl, hres, hsc2, hsf, hyy1, hzz]
            clear * - h_rd; omega
          · linarith only [hDeq, hH, hSeq, hchg, hcr1, hcr2, hep0, hff, hg1, hh, hloss, ho, hpeq, hpl, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, hSeq, hchgLo, hcr1, hcr2, hep0, hff, hg1, hh, hloss, ho, hpeq, hpl, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hP, hSeq, hcf, hchg, hcr2, hep0, hff, hh, hloss, hmcap, hp, hpeq, hres, hsc2, hsf, hwr, hyy1, hzd, hzz]
          · linarith only [hDeq, hH, hSeq, hchg, hcr1, hcr2, hep0, hff, hg1, hh, hloss, ho, hpeq, hpl, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, hSeq, hchgLo, hcr1, hcr2, hep0, hff, hg1, hh, hloss, ho, hpeq, hpl, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hSeq, hcf, hchg, hcr1, hg1, hm, hmcap, hmp, hp, hpb2, hres, hsf, hwr, hzd, hzz]
          · rcases hrg with hrg | hrg
            · rcases hyy with hyy | hyy
              · rcases hep with hep | hep
                · have htail := lossI6413_one_tail x Vv H chg az ep hchg hrg
                    (by linarith only [hDeq, hSeq, hVeq, ha, hchgLo, hcr1, hdeq, hep, hg1, hloss, hp, hpeq, hratio, hres, hsc2, hsf, hwr, hzd0, hzz])
                    (by linarith only [hDeq, hSeq, hVeq, ha, hchgLo, hcr1, hdeq, hep, hg1, hloss, hp, hpeq, hratio, hres, hsc2, hsf, hwr, hzd0, hzz])
                    (by linarith only [hDeq, hSeq, hVeq, ha, hchgLo, hcr1, hdeq, hep, hg1, hloss, hp, hpeq, hratio, hres, hsc2, hsf, hwr, hzd0, hzz])
                  linarith only [hDeq, hSeq, hVeq, ha, hchgLo, hcr1, hdeq, hep, hg1, hloss, hp, hpeq, hratio, hres, hsc2, hsf, hwr, hzd0, hzz, htail]
                · clear * - hDeq hSeq hVeq ha hchgLo hdeq hdl hep hg1 hloss hp hpeq hratio hres hrg hsc2 hsf hzd0 hzz; omega
              · rcases hep with hep | hep
                · have htail := lossI6413_one_tail x Vv H chg az ep hchg hrg
                    (by linarith only [hDeq, hSeq, hVeq, ha, hchgLo, hcr1, hdeq, hep, hg1, hloss, hp, hpeq, hratio, hres, hsc2, hsf, hwr, hzd0, hzz])
                    (by linarith only [hDeq, hSeq, hVeq, ha, hchgLo, hcr1, hdeq, hep, hg1, hloss, hp, hpeq, hratio, hres, hsc2, hsf, hwr, hzd0, hzz])
                    (by linarith only [hDeq, hSeq, hVeq, ha, hchgLo, hcr1, hdeq, hep, hg1, hloss, hp, hpeq, hratio, hres, hsc2, hsf, hwr, hzd0, hzz])
                  linarith only [hDeq, hSeq, hVeq, ha, hchgLo, hcr1, hdeq, hep, hg1, hloss, hp, hpeq, hratio, hres, hsc2, hsf, hwr, hzd0, hzz, htail]
                · clear * - hDeq hSeq hVeq ha hchgLo hdeq hdl hep hg1 hloss hp hpeq hratio hres hrg hsc2 hsf hzd0 hzz; omega
            · have h_rd : (2 : ℤ) * (9 * g1 - 9 * R - 2 * k - 26 * x - 3 * chg - 8 * zz) ≤ (2 : ℤ) * (15) + (1) := by linarith only [hDeq, hSeq, hVeq, hcf, hchg, hcr1, hdeq, hg1, hloss, hmcap, hmp, hpb2, hpeq, hratio, hrg, hsc2, hsf, hwr, hzd0, hzz]
              clear * - h_rd; omega
          · linarith only [hDeq, hH, hSeq, hcf, hchgLo, hcr1, hg1, hloss, hmcap, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzd0, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have h_rd : (4 : ℤ) * (9 * g1 - 9 * R - 2 * k - 26 * x - 3 * chg - 8 * zz) ≤ (4 : ℤ) * (15) + (3) := by linarith only [hDeq, hP, hSeq, hcf, hchg, hff, hg1, hh, hmcap, hmp, ho, hp, hpb2, hres, hsf, hwr, hyy1, hzz]
            clear * - h_rd; omega
          · linarith only [hDeq, hH, hcf, hchg, hcr1, hdl, hff, hg1, hh, hmcap, hmp, ho, hp, hpb1, hpb2, hsf, hwr, hyd, hyy1, hzz]
          · linarith only [hDeq, hH, hcf, hchgLo, hcr1, hdl, hep0, hff, hg1, hh, hmcap, hmp, ho, hp, hpb2, hsf, hwr, hyd, hyy1, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hSeq, hcf, hchg, hcr2, hg1, hm, hmcap, hmp, hp, hpb2, hres, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, ha, hcf, hchg, hcr1, hcr2, hdl, hff, hg1, hmp, ho, hpb1, hpb2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, ha, hcf, hchgLo, hcr1, hcr2, hdl, hff, hg1, hmp, ho, hpb1, hpb2, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hSeq, hcf, hchg, hcr1, hep0, hg1, hh, hm, hmcap, hmp, hp, hpb2, hres, hsf, hwr, hzd, hzz]
          · rcases hrg with hrg | hrg
            · rcases hyy with hyy | hyy
              · rcases hep with hep | hep
                · have htail := lossI6413_one_tail x Vv H chg az ep hchg hrg
                    (by linarith only [hDeq, hSeq, hVeq, ha, hchgLo, hcr1, hdeq, hep, hg1, hloss, hp, hpeq, hratio, hres, hsc2, hsf, hwr, hzd0, hzz])
                    (by linarith only [hDeq, hSeq, hVeq, ha, hchgLo, hcr1, hdeq, hep, hg1, hloss, hp, hpeq, hratio, hres, hsc2, hsf, hwr, hzd0, hzz])
                    (by linarith only [hDeq, hSeq, hVeq, ha, hchgLo, hcr1, hdeq, hep, hg1, hloss, hp, hpeq, hratio, hres, hsc2, hsf, hwr, hzd0, hzz])
                  linarith only [hDeq, hSeq, hVeq, ha, hchgLo, hcr1, hdeq, hep, hg1, hloss, hp, hpeq, hratio, hres, hsc2, hsf, hwr, hzd0, hzz, htail]
                · clear * - hDeq hSeq hVeq ha hchgLo hdeq hdl hep hg1 hloss hp hpeq hratio hres hrg hsc2 hsf hzd0 hzz; omega
              · rcases hep with hep | hep
                · have htail := lossI6413_one_tail x Vv H chg az ep hchg hrg
                    (by linarith only [hDeq, hSeq, hVeq, ha, hchgLo, hcr1, hdeq, hep, hg1, hloss, hp, hpeq, hratio, hres, hsc2, hsf, hwr, hzd0, hzz])
                    (by linarith only [hDeq, hSeq, hVeq, ha, hchgLo, hcr1, hdeq, hep, hg1, hloss, hp, hpeq, hratio, hres, hsc2, hsf, hwr, hzd0, hzz])
                    (by linarith only [hDeq, hSeq, hVeq, ha, hchgLo, hcr1, hdeq, hep, hg1, hloss, hp, hpeq, hratio, hres, hsc2, hsf, hwr, hzd0, hzz])
                  linarith only [hDeq, hSeq, hVeq, ha, hchgLo, hcr1, hdeq, hep, hg1, hloss, hp, hpeq, hratio, hres, hsc2, hsf, hwr, hzd0, hzz, htail]
                · clear * - hDeq hSeq hVeq ha hchgLo hdeq hdl hep hg1 hloss hp hpeq hratio hres hrg hsc2 hsf hzd0 hzz; omega
            · have h_rd : (2 : ℤ) * (9 * g1 - 9 * R - 2 * k - 26 * x - 3 * chg - 8 * zz) ≤ (2 : ℤ) * (15) + (1) := by linarith only [hDeq, hSeq, hVeq, hcf, hchg, hcr1, hdeq, hep0, hg1, hh, hloss, hmcap, hmp, hpb2, hpeq, hratio, hrg, hsc2, hsf, hwr, hzd0, hzz]
              clear * - h_rd; omega
          · linarith only [hDeq, hH, hSeq, hcf, hchgLo, hcr1, hep0, hg1, hh, hloss, hmcap, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzd0, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have h_rd : (8 : ℤ) * (9 * g1 - 9 * R - 2 * k - 26 * x - 3 * chg - 8 * zz) ≤ (8 : ℤ) * (15) + (7) := by linarith only [hDeq, hP, hSeq, ha, hcf, hchg, hep0, hff, hg1, hh, hmp, hp, hpb1, hpb2, hres, hsf, hwr, hyy1, hzz]
            clear * - h_rd; omega
          · linarith only [hDeq, hH, hcf, hchg, hcr1, hdl, hep0, hff, hg1, hh, hmcap, hmp, ho, hp, hpb2, hsf, hwr, hyd, hyy1, hzz]
          · linarith only [hDeq, hH, hcf, hchgLo, hcr1, hdl, hep0, hff, hg1, hh, hmcap, hmp, ho, hp, hpb2, hsf, hwr, hyd, hyy1, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hSeq, hcf, hchg, hcr2, hep0, hg1, hh, hm, hmcap, hmp, hp, hpb2, hres, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, hcf, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hmp, ho, hp, hpb2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, hcf, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hmp, ho, hp, hpb2, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hSeq, hcf, hchg, hcr1, hep0, hg1, hh, hloss, hmcap, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · rcases hrg with hrg | hrg
            · rcases hyy with hyy | hyy
              · rcases hep with hep | hep
                · have htail := lossI6413_one_tail x Vv H chg az ep hchg hrg
                    (by linarith only [hDeq, hSeq, hVeq, ha, hchgLo, hcr1, hdeq, hep, hg1, hloss, hp, hpeq, hratio, hres, hsc2, hsf, hwr, hzd0, hzz])
                    (by linarith only [hDeq, hSeq, hVeq, ha, hchgLo, hcr1, hdeq, hep, hg1, hloss, hp, hpeq, hratio, hres, hsc2, hsf, hwr, hzd0, hzz])
                    (by linarith only [hDeq, hSeq, hVeq, ha, hchgLo, hcr1, hdeq, hep, hg1, hloss, hp, hpeq, hratio, hres, hsc2, hsf, hwr, hzd0, hzz])
                  linarith only [hDeq, hSeq, hVeq, ha, hchgLo, hcr1, hdeq, hep, hg1, hloss, hp, hpeq, hratio, hres, hsc2, hsf, hwr, hzd0, hzz, htail]
                · clear * - hDeq hSeq hVeq ha hchgLo hdeq hdl hep hg1 hloss hp hpeq hratio hres hrg hsc2 hsf hzd0 hzz; omega
              · rcases hep with hep | hep
                · have htail := lossI6413_one_tail x Vv H chg az ep hchg hrg
                    (by linarith only [hDeq, hSeq, hVeq, ha, hchgLo, hcr1, hdeq, hep, hg1, hloss, hp, hpeq, hratio, hres, hsc2, hsf, hwr, hzd0, hzz])
                    (by linarith only [hDeq, hSeq, hVeq, ha, hchgLo, hcr1, hdeq, hep, hg1, hloss, hp, hpeq, hratio, hres, hsc2, hsf, hwr, hzd0, hzz])
                    (by linarith only [hDeq, hSeq, hVeq, ha, hchgLo, hcr1, hdeq, hep, hg1, hloss, hp, hpeq, hratio, hres, hsc2, hsf, hwr, hzd0, hzz])
                  linarith only [hDeq, hSeq, hVeq, ha, hchgLo, hcr1, hdeq, hep, hg1, hloss, hp, hpeq, hratio, hres, hsc2, hsf, hwr, hzd0, hzz, htail]
                · clear * - hDeq hSeq hVeq ha hchgLo hdeq hdl hep hg1 hloss hp hpeq hratio hres hrg hsc2 hsf hzd0 hzz; omega
            · rcases hyy with hyy | hyy
              · rcases hep with hep | hep
                · clear * - hDeq hSeq hVeq hcf hchgLo hcr1 hdeq hep hg1 hh hloss hmp hpb1 hpb2 hpeq hratio hrg hsc2 hsf hwr hzd0 hzz; omega
                · linarith only [hDeq, hSeq, hVeq, hcf, hchg, hcr1, hdeq, hep, hg1, hh, hloss, hmp, hpb1, hpb2, hpeq, hratio, hrg, hsc2, hsf, hwr, hzd0, hzz]
              · rcases hep with hep | hep
                · clear * - hDeq hSeq hVeq hcf hchgLo hcr1 hdeq hep hg1 hh hloss hmp hpb1 hpb2 hpeq hratio hrg hsc2 hsf hwr hzd0 hzz; omega
                · linarith only [hDeq, hSeq, hVeq, hcf, hchg, hcr1, hdeq, hep, hg1, hh, hloss, hmp, hpb1, hpb2, hpeq, hratio, hrg, hsc2, hsf, hwr, hzd0, hzz]
          · linarith only [hDeq, hH, hSeq, hcf, hchgLo, hcr1, hep0, hg1, hh, hloss, hmcap, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzd0, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · rcases hrg with hrg | hrg
            · rcases hyy with hyy | hyy
              · linarith only [hDeq, hP, hcf, hchg, hcr1, hdl, hep0, hff, hh, hmp, hp, hpb1, hpb2, hsf, hwr, hyd, hyy, hzz]
              · rcases hep with hep | hep
                · clear * - hDeq hP hcf hchg hdl hep hff hg1 hh hmp hp hpb1 hpb2 hsc1 hsf hwr hyy hzz; omega
                · linarith only [hDeq, hP, hcf, hchg, hdl, hep, hff, hg1, hh, hloss, hmp, hp, hpb1, hpb2, hpeq, hsc2, hsf, hwr, hyy, hzz]
            · rcases hyy with hyy | hyy
              · linarith only [hDeq, hP, hcf, hchg, hcr1, hdl, hep0, hff, hh, hmp, hp, hpb1, hpb2, hsf, hwr, hyd, hyy, hzz]
              · rcases hep with hep | hep
                · clear * - hDeq hP hcf hchg hdl hep hff hg1 hh hmp hp hpb1 hpb2 hsc1 hsf hwr hyy hzz; omega
                · linarith only [hDeq, hP, hcf, hchg, hdl, hep, hff, hg1, hh, hloss, hmp, hp, hpb1, hpb2, hpeq, hsc2, hsf, hwr, hyy, hzz]
          · linarith only [hDeq, hH, hcf, hchg, hcr1, hdl, hep0, hff, hg1, hh, hmcap, hmp, ho, hp, hpb2, hsf, hwr, hyd, hyy1, hzz]
          · linarith only [hDeq, hH, hcf, hchgLo, hcr1, hdl, hep0, hff, hg1, hh, hmcap, hmp, ho, hp, hpb2, hsf, hwr, hyd, hyy1, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hSeq, hcf, hchg, hcr2, hep0, hg1, hh, hloss, hmcap, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, hcf, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hmp, ho, hp, hpb2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, hcf, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hmp, ho, hp, hpb2, hsf, hwr, hyd, hyy1, hzd0, hzz]
private theorem lossI6413_zero_int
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
    (hres : -11 ≤ a + zz + 4 * sc) (chg H az : ℤ) (hH : 16 ≤ H) (hchg : 0 ≤ chg) (hchgLo : g1 - H ≤ chg) (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz) (hg1c : (g1 = 0 ∧ zz = 0) ∨ (g1 = H ∧ zd = 0 ∧ zz = 1) ∨ (2 * H ≤ g1 ∧ zd = 0 ∧ zz = 1)) (hrg : 16 * az ≤ 5 * H ∨ 6 * H ≤ 16 * az) :
    9 * g1 - 9 * R - 2 * k - 26 * x - 3 * chg - 8 * zz ≤ 23 := by
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
  · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
    · linarith only [hDeq, hP, hSeq, ha, hcf, hchg, hff, hh, hloss, hpeq, hres, hsc2, hsf, hyy1, hzz]
    · linarith only [hDeq, hP, hSeq, ha, hcf, hchg, hff, hh, hloss, hpeq, hres, hsc2, hsf, hyy1, hzz]
    · linarith only [hDeq, hH, hP, hSeq, hcf, hchgLo, hff, hg1, hh, hloss, ho, hpeq, hres, hsc2, hsf, hyy1, hzz]
  · rcases hpe with ⟨hp, hpl⟩ | hp
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
        · linarith only [hDeq, hP, hSeq, hcf, hchg, hff, hg1, hh, hm, hmcap, hmp, ho, hpb2, hres, hsf, hwr, hyy1, hzz]
        · linarith only [hDeq, hP, hSeq, ha, hcf, hchg, hep0, hff, hloss, ho, hp, hpb1, hpeq, hres, hsc2, hsf, hyy1, hzz]
        · linarith only [hDeq, hH, hP, hSeq, ha, hcf, hchgLo, hep0, hff, hg1, hloss, ho, hp, hpb1, hpeq, hres, hsc2, hsf, hyy1, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hP, hSeq, hcf, hchg, hcr1, hep0, hff, hg1, hh, hm, hmcap, hmp, hpb2, hres, hsf, hwr, hyy1, hzd, hzz]
          · linarith only [hDeq, hP, hSeq, hcf, hchg, hcr1, hep0, hff, hh, hloss, hmcap, hp, hpeq, hres, hsc2, hsf, hwr, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, hP, hSeq, hcf, hchgLo, hcr1, hep0, hff, hg1, hh, hloss, hmcap, hp, hpeq, hres, hsc2, hsf, hwr, hyy1, hzd0, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hP, hSeq, hcf, hchg, hep0, hff, hg1, hh, hm, hmp, ho, hpb2, hres, hsf, hwr, hyy1, hzz]
          · linarith only [hDeq, hH, hSeq, hchg, hcr1, hcr2, hep0, hff, hg1, hh, hloss, ho, hpeq, hpl, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, hSeq, hchgLo, hcr1, hcr2, hep0, hff, hg1, hh, hloss, ho, hpeq, hpl, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hP, hSeq, hcf, hchg, hep0, hff, hg1, hh, hm, hmp, ho, hpb2, hres, hsf, hwr, hyy1, hzz]
          · linarith only [hDeq, hH, hSeq, hchg, hcr1, hcr2, hep0, hff, hg1, hh, hloss, ho, hpeq, hpl, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, hSeq, hchgLo, hcr1, hcr2, hep0, hff, hg1, hh, hloss, ho, hpeq, hpl, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hP, hSeq, hcf, hchg, hcr1, hep0, hff, hh, hloss, hmcap, hp, hpeq, hres, hsc2, hsf, hwr, hyy1, hzd, hzz]
          · linarith only [hDeq, hP, hSeq, hcf, hchg, hcr1, hep0, hff, hh, hloss, hmcap, hp, hpeq, hres, hsc2, hsf, hwr, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, hP, hSeq, hcf, hchgLo, hcr1, hep0, hff, hg1, hh, hloss, hmcap, hp, hpeq, hres, hsc2, hsf, hwr, hyy1, hzd0, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hP, hSeq, hcf, hchg, hep0, hff, hg1, hh, hloss, hmcap, hp, hpeq, hpl, hres, hsc2, hsf, hyy1, hzz]
          · linarith only [hDeq, hH, hSeq, hchg, hcr1, hcr2, hep0, hff, hg1, hh, hloss, ho, hpeq, hpl, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, hSeq, hchgLo, hcr1, hcr2, hep0, hff, hg1, hh, hloss, ho, hpeq, hpl, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hP, hSeq, hcf, hchg, hep0, hff, hg1, hh, hloss, hmcap, hp, hpeq, hpl, hres, hsc2, hsf, hyy1, hzz]
          · linarith only [hDeq, hH, hSeq, hchg, hcr1, hcr2, hep0, hff, hg1, hh, hloss, ho, hpeq, hpl, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, hSeq, hchgLo, hcr1, hcr2, hep0, hff, hg1, hh, hloss, ho, hpeq, hpl, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hSeq, hcf, hchg, hcr1, hg1, hm, hmcap, hmp, hp, hpb2, hres, hsf, hwr, hzd, hzz]
          · rcases hrg with hrg | hrg
            · have h_rd : (2 : ℤ) * (9 * g1 - 9 * R - 2 * k - 26 * x - 3 * chg - 8 * zz) ≤ (2 : ℤ) * (23) + (1) := by linarith only [hDeq, hSeq, hVeq, ha, hchg, hcr1, hdeq, hg1, hloss, hp, hpeq, hratio, hres, hrg, hsc2, hsf, hwr, hzd0, hzz]
              clear * - h_rd; omega
            · linarith only [hDeq, hSeq, hVeq, hcf, hchg, hcr1, hdeq, hg1, hloss, hmcap, hmp, hpb2, hpeq, hratio, hrg, hsc2, hsf, hwr, hzd0, hzz]
          · linarith only [hDeq, hH, hSeq, hcf, hchgLo, hcr1, hg1, hloss, hmcap, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzd0, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hP, hSeq, hcf, hchg, hff, hg1, hh, hmcap, hmp, ho, hp, hpb2, hres, hsf, hwr, hyy1, hzz]
          · linarith only [hDeq, hH, hcf, hchg, hcr1, hdl, hff, hg1, hh, hmcap, hmp, ho, hp, hpb1, hpb2, hsf, hwr, hyd, hyy1, hzz]
          · linarith only [hDeq, hH, hcf, hchgLo, hcr1, hdl, hep0, hff, hg1, hh, hmcap, hmp, ho, hp, hpb2, hsf, hwr, hyd, hyy1, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hP, hSeq, hcf, hchg, hff, hg1, hh, hmcap, hmp, ho, hp, hpb2, hres, hsf, hwr, hyy1, hzz]
          · linarith only [hDeq, hH, ha, hcf, hchg, hcr1, hcr2, hdl, hff, hg1, hmp, ho, hpb1, hpb2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, ha, hcf, hchgLo, hcr1, hcr2, hdl, hff, hg1, hmp, ho, hpb1, hpb2, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hSeq, hcf, hchg, hcr1, hep0, hg1, hh, hm, hmcap, hmp, hp, hpb2, hres, hsf, hwr, hzd, hzz]
          · rcases hrg with hrg | hrg
            · have h_rd : (2 : ℤ) * (9 * g1 - 9 * R - 2 * k - 26 * x - 3 * chg - 8 * zz) ≤ (2 : ℤ) * (23) + (1) := by linarith only [hDeq, hSeq, hVeq, ha, hchg, hcr1, hdeq, hg1, hloss, hp, hpeq, hratio, hres, hrg, hsc2, hsf, hwr, hzd0, hzz]
              clear * - h_rd; omega
            · linarith only [hDeq, hSeq, hVeq, hcf, hchg, hcr1, hdeq, hep0, hg1, hh, hloss, hmcap, hmp, hpb2, hpeq, hratio, hrg, hsc2, hsf, hwr, hzd0, hzz]
          · linarith only [hDeq, hH, hSeq, hcf, hchgLo, hcr1, hep0, hg1, hh, hloss, hmcap, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzd0, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hP, hSeq, hcf, hchg, hep0, hff, hg1, hh, hmcap, hmp, ho, hp, hpb2, hres, hsf, hwr, hyy1, hzz]
          · linarith only [hDeq, hH, hcf, hchg, hcr1, hdl, hep0, hff, hg1, hh, hmcap, hmp, ho, hp, hpb2, hsf, hwr, hyd, hyy1, hzz]
          · linarith only [hDeq, hH, hcf, hchgLo, hcr1, hdl, hep0, hff, hg1, hh, hmcap, hmp, ho, hp, hpb2, hsf, hwr, hyd, hyy1, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hP, hSeq, hcf, hchg, hep0, hff, hg1, hh, hmcap, hmp, ho, hp, hpb2, hres, hsf, hwr, hyy1, hzz]
          · linarith only [hDeq, hH, hcf, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hmp, ho, hp, hpb2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, hcf, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hmp, ho, hp, hpb2, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hSeq, hcf, hchg, hcr1, hep0, hg1, hh, hloss, hmcap, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · rcases hrg with hrg | hrg
            · have h_rd : (2 : ℤ) * (9 * g1 - 9 * R - 2 * k - 26 * x - 3 * chg - 8 * zz) ≤ (2 : ℤ) * (23) + (1) := by linarith only [hDeq, hSeq, hVeq, ha, hchg, hcr1, hdeq, hg1, hloss, hp, hpeq, hratio, hres, hrg, hsc2, hsf, hwr, hzd0, hzz]
              clear * - h_rd; omega
            · linarith only [hDeq, hSeq, hVeq, hcf, hchg, hcr1, hdeq, hep0, hg1, hh, hloss, hmcap, hmp, hpb2, hpeq, hratio, hrg, hsc2, hsf, hwr, hzd0, hzz]
          · linarith only [hDeq, hH, hSeq, hcf, hchgLo, hcr1, hep0, hg1, hh, hloss, hmcap, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzd0, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hP, hSeq, hcf, hchg, hdl, hep0, hff, hg1, hh, hmcap, hmp, hp, hpb2, hres, hsf, hwr, hyy1, hzz]
          · linarith only [hDeq, hH, hcf, hchg, hcr1, hdl, hep0, hff, hg1, hh, hmcap, hmp, ho, hp, hpb2, hsf, hwr, hyd, hyy1, hzz]
          · linarith only [hDeq, hH, hcf, hchgLo, hcr1, hdl, hep0, hff, hg1, hh, hmcap, hmp, ho, hp, hpb2, hsf, hwr, hyd, hyy1, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hP, hSeq, hcf, hchg, hcr2, hep0, hff, hg1, hh, hmcap, hmp, hp, hpb2, hres, hsf, hwr, hyy1, hzd, hzz]
          · linarith only [hDeq, hH, hcf, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hmp, ho, hp, hpb2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, hcf, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hmp, ho, hp, hpb2, hsf, hwr, hyd, hyy1, hzd0, hzz]


theorem TerminalPointRows.loss_I_6413 {k : TerminalSiteKind} {n : TerminalPointNumbers}
    (data : TerminalPointRows k n) (az orderH charge : ℤ) (hH : 16 ≤ orderH)
    (ratioOrder : 4 * az = n.secondDenominator + 4 * n.terminalDenominator +
      3 * n.terminalVOrder - n.resultantDirection - n.finalSource)
    (chargeNonnegative : 0 ≤ charge) (chargeLower : n.secondNumerator - orderH ≤ charge)
    (g1ZeroOrH : n.secondNumerator ≤ 0 ∨ orderH ≤ n.secondNumerator)
    (g1HOr2H : n.secondNumerator ≤ orderH ∨ 2 * orderH ≤ n.secondNumerator)
    (ratioGap : 16 * az ≤ 5 * orderH ∨ 6 * orderH ≤ 16 * az) :
    9 * (n.secondNumerator - n.firstDirection) ≤
      2 * n.determinant + 26 * n.terminalDenominator + 8 * n.finalSource + 3 * charge + k.lossIBonus6413 := by
  have hsc := hsc_of data
  have hpe := hpe_of data
  have hpb := hpb_of (k := k) (n := n)
  have hg1_ext : k.isNode = 0 →
      (n.secondNumerator = 0 ∧ n.finalSource = 0) ∨ (n.secondNumerator = 0 ∧ n.finalSource = 1) ∨
      (n.secondNumerator = orderH ∧ n.secondDenominator = 0 ∧ n.finalSource = 0) ∨
      (2 * orderH ≤ n.secondNumerator ∧ n.secondDenominator = 0 ∧ n.finalSource = 0) := by
    intro hk
    have hg0 := data.second_numerator_nonneg
    rcases g1ZeroOrH with h0 | h1
    · have h0' : n.secondNumerator = 0 := by omega
      rcases data.second_source_simple with hz | hz
      · exact Or.inl ⟨h0', hz⟩
      · exact Or.inr (Or.inl ⟨h0', hz⟩)
    · have hzd : n.secondDenominator = 0 := by rcases data.coprime_second with h | h <;> omega
      have hzz := data.exteriorY1 hk (by omega)
      rcases g1HOr2H with hle | hge
      · exact Or.inr (Or.inr (Or.inl ⟨by omega, hzd, hzz⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨hge, hzd, hzz⟩))
  have hg1_node : k.isNode = 1 →
      (n.secondNumerator = 0 ∧ n.finalSource = 0) ∨
      (n.secondNumerator = orderH ∧ n.secondDenominator = 0 ∧ n.finalSource = 1) ∨
      (2 * orderH ≤ n.secondNumerator ∧ n.secondDenominator = 0 ∧ n.finalSource = 1) := by
    intro hk
    have hg0 := data.second_numerator_nonneg
    have hzz := data.originY1 hk
    rcases g1ZeroOrH with h0 | h1
    · have h0' : n.secondNumerator = 0 := by omega
      rw [h0'] at hzz; simp at hzz; exact Or.inl ⟨h0', hzz⟩
    · have hzd : n.secondDenominator = 0 := by rcases data.coprime_second with h | h <;> omega
      rw [ite_eq_left (by omega)] at hzz
      rcases g1HOr2H with hle | hge
      · exact Or.inr (Or.inl ⟨by omega, hzd, hzz⟩)
      · exact Or.inr (Or.inr ⟨hge, hzd, hzz⟩)
  cases k with
  | exterior =>
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.lossIBonus6413, mul_zero, add_zero, sub_zero] at hsc hpe hpb ⊢
    have hgoal := lossI6413_exterior_int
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
       charge orderH az hH chargeNonnegative chargeLower ratioOrder (hg1_ext rfl) ratioGap
    linarith only [hgoal]
  | high =>
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.lossIBonus6413, mul_zero, add_zero, sub_zero] at hsc hpe hpb ⊢
    have hgoal := lossI6413_high_int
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
      (by have := data.high_resultant rfl (Or.inl rfl); omega) charge orderH az hH chargeNonnegative chargeLower ratioOrder (hg1_node rfl) ratioGap
    linarith only [hgoal]
  | exception =>
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.lossIBonus6413, mul_zero, add_zero, sub_zero] at hsc hpe hpb ⊢
    have hgoal := lossI6413_exception_int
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
      (by have := data.high_resultant rfl (Or.inr (Or.inl rfl)); omega) charge orderH az hH chargeNonnegative chargeLower ratioOrder (hg1_node rfl) ratioGap
    linarith only [hgoal]
  | three =>
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.lossIBonus6413, mul_zero, add_zero, sub_zero] at hsc hpe hpb ⊢
    have hgoal := lossI6413_three_int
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
      (by have := data.three_resultant rfl; omega) charge orderH az hH chargeNonnegative chargeLower ratioOrder (hg1_node rfl) ratioGap
    linarith only [hgoal]
  | one =>
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.lossIBonus6413, mul_one] at hsc hpe hpb ⊢
    have hgoal := lossI6413_one_int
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
      (by have := data.one_resultant rfl; omega) charge orderH az hH chargeNonnegative chargeLower ratioOrder (hg1_node rfl) ratioGap
    linarith only [hgoal]
  | zero =>
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.lossIBonus6413, mul_one] at hsc hpe hpb ⊢
    have hgoal := lossI6413_zero_int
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
      (by have := data.zero_resultant rfl; omega) charge orderH az hH chargeNonnegative chargeLower ratioOrder (hg1_node rfl) ratioGap
    linarith only [hgoal]

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index

noncomputable def terminalLossIBonus6413 (D : KerD45Data) (x : L) : ℤ :=
  -24 * alphaThreeCredit D x + 15 * terminalSiteCredit (fun i => D.k i = 1) x +
    23 * terminalSiteCredit (fun i => D.k i = 0) x

private theorem one_card_lossI (D : KerD45Data) :
    (@Finset.filter I (fun i : I => D.k i = 1) (fun _ => Classical.propDecidable _) Finset.univ).card = D.n1 := by
  unfold KerD45Data.n1
  apply congrArg Finset.card
  ext i
  simp only [Finset.mem_filter]

private theorem zero_card_lossI (D : KerD45Data) :
    (@Finset.filter I (fun i : I => D.k i = 0) (fun _ => Classical.propDecidable _) Finset.univ).card = D.n0 := by
  unfold KerD45Data.n0
  apply congrArg Finset.card
  ext i
  simp only [Finset.mem_filter]

theorem terminalLossIBonus6413_sum (D : KerD45Data) (cap : ∀ i, D.k i ≤ 3) (s : Finset L)
    (ht : alphaThreeSites D ⊆ s)
    (ho : terminalMarkedSites (fun i => D.k i = 1) ⊆ s)
    (hz : terminalMarkedSites (fun i => D.k i = 0) ⊆ s) :
    (∑ x ∈ s, terminalLossIBonus6413 D x) =
      -24 * (D.n3 : ℤ) + 15 * (D.n1 : ℤ) + 23 * (D.n0 : ℤ) := by
  unfold terminalLossIBonus6413
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [sum_three_credit D cap s ht, sum_terminalSiteCredit _ _ ho, sum_terminalSiteCredit _ _ hz,
    one_card_lossI, zero_card_lossI]

theorem site_lossIBonus6413 {D : KerD45Data} {z : L} {k : TerminalSiteKind}
    (atSite : TerminalSiteAt D z k) :
    k.lossIBonus6413 = terminalLossIBonus6413 D z := by
  have t := atSite.site_values.2.2
  unfold terminalLossIBonus6413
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

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5200

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)

private theorem nz_li (u : K[X]) (h : u ≠ 0) : planeMap u ≠ 0 :=
  (_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr h

variable {D : KerD45Data} {s : KerD45Syzygy D} {p q r : K[X]} {R T : E}
variable {A : NativeAlphaData s p q R T}
variable {B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}

theorem native_terminal_loss_I_6413
    (data : A.TerminalData B r) (p0 : s.P0 ≠ 0) (bn : D.gj 1 ≠ 0) (qn : q ≠ 0)
    (p2 : p ^ 2 = (D.gj 2 * D.gj 0).derivative)
    (q2 : q ^ 2 = (D.gj 2 * D.gj 1).derivative) (r2 : r ^ 2 = (D.gj 1 * D.gj 0).derivative)
    (Tn : T ≠ 0) (norm : (D.f1.map planeMap).eval (planeValue s) / planeMap (D.gj 2) =
      (planeMap Ndom) ^ 3 * R ^ 4 + (planeMap Ndom) ^ 4 * T ^ 4)
    (width : D.W_F + 1 - 5 * wY + 2 * (D.n0 + D.n1) < 433774)
    (cap : ∀ i, D.k i ≤ 3)
    (primitive : ∀ i, D.f0.map (evalRingHom (BinaryIRSProfile.domain i)) ≠ 0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i)) ≠ 0)
    (j : ℕ) (level : 4 ≤ j) (J e : K[X]) (Jn : J ≠ 0) (en : e ≠ 0)
    (gPow : A.secondG B = J ^ (2 ^ j)) (dPow : B.den = e ^ (2 ^ j))
    (C₄ root : G) (cPow : C₄ ^ 4 = ext (A.terminalV B) * ext data.S * ext (A.terminalY B))
    (ratioPow : terminalNormalizedV A B j e C₄ = root ^ (2 ^ (j - 4))) (x : L) :
    let μ := ord x (ext (planeMap J))
    9 * (ord x (ext (planeMap (A.secondG B))) - ord x (ext R)) ≤
      2 * ord x (ext (nativeDeterminantValue p q r)) +
      26 * ord x (ext (A.terminalD B)) + 8 * ord x (ext (A.terminalY B)) +
      3 * ((2 ^ j : ℕ) : ℤ) * (μ - μ % 2) + terminalLossIBonus6413 D x := by
  let ratio := terminalNormalizedV A B j e C₄
  let d := ext (A.terminalD B)
  let v := ext (A.terminalV B)
  let S := ext data.S
  let y := ext (A.terminalY B)
  let zd := ext (planeMap B.den)
  let z := (ext (planeMap e)) ^ (2 ^ (j - 2))
  have nz₀ (f : E) (h : f ≠ 0) : ext f ≠ 0 := (_root_.map_ne_zero ext).mpr h
  have dn := nz₀ _ data.den_ne
  have vn := nz₀ _ data.terminalV_ne
  have sn := nz₀ _ data.S_ne
  have yn := nz₀ _ (A.terminalY_ne B)
  have zn : z ≠ 0 := pow_ne_zero _ (nz₀ _ (nz_li _ en))
  have cn : C₄ ≠ 0 := fun z => mul_ne_zero (mul_ne_zero vn sn) yn
    (by rw [← cPow, z, zero_pow (by decide)])
  have ratioN : ratio ≠ 0 := div_ne_zero (mul_ne_zero zn (mul_ne_zero dn vn)) cn
  have rn : root ≠ 0 := fun e => ratioN (by unfold ratio; rw [ratioPow, e, zero_pow (by positivity)])
  have pow : (2 : ℕ) ^ (j - 2) * 4 = 2 ^ j := by
    rw [← show (2 : ℕ) ^ 2 = 4 by decide, ← pow_add, Nat.sub_add_cancel ((by decide : 2 ≤ 4).trans level)]
  have zEq : z ^ 4 = zd := by unfold z zd; rw [← pow_mul, pow, dPow, map_pow, map_pow]
  have ordR := terminal_normalized_order x d v S y zd z C₄ dn vn sn yn zn cn zEq cPow
  have ordBase : ord x ratio = ((2 ^ (j - 4) : ℕ) : ℤ) * ord x root := by
    unfold ratio
    rw [ratioPow, ord_pow x rn]
  have gap := terminal_power_ratio_gap j level (ord x ratio) (ord x root) ordBase
  obtain ⟨kind, atSite⟩ := exists_terminalSiteAt D cap x
  obtain ⟨m, pr⟩ := data.point_rows p0 bn qn p2 q2 r2 Tn norm width cap primitive x atSite
  dsimp only
  rw [← site_lossIBonus6413 atSite]
  have nativeCharge := terminal_power_order j J Jn x
  dsimp only at nativeCharge
  rw [← gPow] at nativeCharge
  have hH : (16 : ℤ) ≤ ((2 ^ j : ℕ) : ℤ) := by
    have base : 16 ≤ (2 ^ j : ℕ) := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) level
    exact_mod_cast base
  have h := pr.loss_I_6413 (ord x ratio) ((2 ^ j : ℕ) : ℤ) (terminalDerivativeCharge j J x)
    hH ordR nativeCharge.2.2.2.1 nativeCharge.2.2.2.2.1 nativeCharge.2.2.2.2.2.1
    nativeCharge.2.2.2.2.2.2 gap
  have charge : 3 * terminalDerivativeCharge j J x = 3 * ((2 ^ j : ℕ) : ℤ) *
      (ord x (ext (planeMap J)) - ord x (ext (planeMap J)) % 2) := by
    unfold terminalDerivativeCharge
    rw [extended_polynomial_order]
    ring
  rwa [charge] at h

end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table
