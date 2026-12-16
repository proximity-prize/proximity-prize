import ProximityPrize.SubmissionBinaryLower.AlphaTerminalLogSum6430
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalLossE6410

namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1Hasse2 B6430Wall1R
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5500
attribute [local irreducible] Ndom

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)

/-! The TS_A local proof and the stronger LossE sum are ported from
    AlphaDiscBreakerTerminalLocal6419 and NativeAlphaTerminalPointTransport6407.
    Their native hypotheses are independent of the legacy comparison tables. -/

def tsABonus6419 : TerminalSiteKind → ℤ
  | .three => -36
  | .one => 24
  | .zero => 33
  | _ => 0

private theorem hep_of_6419 (n : TerminalPointNumbers) :
    2 * n.halfPole - n.effectivePole = 0 ∨ 2 * n.halfPole - n.effectivePole = 1 := by
  dsimp only [TerminalPointNumbers.halfPole]; omega

private theorem hcr_of_6419 {k : TerminalSiteKind} {n : TerminalPointNumbers}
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

private theorem hsc_of_6419 {k : TerminalSiteKind} {n : TerminalPointNumbers}
    (data : TerminalPointRows k n) :
    (2 * n.effectivePole ≤ n.wronskianOrder ∧ n.shiftedLoss ≤ 2 * k.lowAllowance) ∨
    (n.wronskianOrder ≤ 2 * n.effectivePole ∧
      n.shiftedLoss ≤ 2 * n.effectivePole - n.wronskianOrder + 2 * k.lowAllowance) := by
  have h := data.shift_cap
  rcases le_total (2 * n.effectivePole) n.wronskianOrder with hle | hle
  · left; exact ⟨hle, by rw [max_eq_left (by omega)] at h; omega⟩
  · right; exact ⟨hle, by rw [max_eq_right (by omega)] at h; omega⟩

private theorem hpe_of_6419 {k : TerminalSiteKind} {n : TerminalPointNumbers}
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

private theorem hpb_of_6419 {k : TerminalSiteKind} {n : TerminalPointNumbers} :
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

private theorem horigY_of_6419 {k : TerminalSiteKind} {n : TerminalPointNumbers}
    (data : TerminalPointRows k n) (hk : k.isNode = 1) :
    (n.firstNumerator = 0 ∧ n.initialSource = 0) ∨ (1 ≤ n.firstNumerator ∧ n.initialSource = 1) := by
  have hy := data.originY hk
  have hg := data.first_numerator_nonneg
  by_cases h : 0 < n.firstNumerator
  · right; rw [if_pos h] at hy; exact ⟨by omega, hy⟩
  · left; rw [if_neg h] at hy; exact ⟨by omega, hy⟩


private theorem tsA6419_exterior_int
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
    (chg H : ℤ) (hH : H = 8) (hchg : 0 ≤ chg) (hchgLo : g1 - H ≤ chg)
    (hg1c : (g1 = 0 ∧ zz = 0) ∨ (g1 = 0 ∧ zz = 1) ∨ (g1 = H ∧ zd = 0 ∧ zz = 0) ∨ (2 * H ≤ g1 ∧ zd = 0 ∧ zz = 0)) :
    6 * (loss - k) ≤ 9 * x + 2 * chg + 3 * zz + (0) := by
  suffices hgoal : 6 * (loss - k) - 9 * x - 2 * chg - 3 * zz ≤ (0) by linarith only [hgoal]
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
  · linarith only [hDeq, hP, hcf, hchg, hdl, hep0, hm, ho, hsc2, hsf, hwp]
  · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
    · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
      rcases hpe with ⟨hp, hpl⟩ | hp
      · linarith only [hDeq, hchg, hdl, hep0, hmcap, ho, hp, hsc2, hsf, hwp, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · linarith only [hDeq, ha, hcf, hchg, hdl, hep0, hg1, hloss, hmcap, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
        · linarith only [hDeq, hcf, hchg, hdl, hep0, hg1, hh, hloss, hmcap, hmp, ho, hpb2, hpeq, hsc2, hsf, hwp, hwr]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          linarith only [hDeq, hcf, hchg, hdl, hep0, hg1, hh, hloss, hmp, ho, hpb2, hpb_pos, hpeq, hsc2, hsf, hwp, hwr]
    · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
      rcases hpe with ⟨hp, hpl⟩ | hp
      · linarith only [hDeq, hchg, hdl, he2_lo, hep0, hg, hp, hsc2, hsf, hwp, hwr, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · linarith only [hDeq, hcf, hchg, hdl, he2_lo, hep0, hff, hg, hg1, hloss, hmp, hp, hpb1, hpb2, hpeq, hsc1, hsf, hwr, hyy1, hzz]
        · linarith only [hDeq, hcf, hchg, hdl, he2_lo, hep0, hff, hg, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hyy0, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          linarith only [hDeq, hcf, hchg, hdl, he2_lo, hep0, hg1, hh, hloss, hmp, hpb2, hpb_pos, hpeq, hsc2, hwp, hwr, hzz]
    · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
      rcases hpe with ⟨hp, hpl⟩ | hp
      · linarith only [hDeq, hchgLo, hdl, hep0, hg1, hmcap, ho, hp, hsc2, hsf, hwp, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          · omega
          · linarith only [hDeq, hH, hcf, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hloss, hmp, ho, hp, hpb1, hpb2, hpeq, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, hcf, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hloss, hmp, ho, hp, hpb1, hpb2, hpeq, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          · clear * - ha hh ho hg hg1_0 hzd hP hwp hm hmcap hyy hff hsf hwr hep hdl hsc1 hsc2 hp hmp hpb1 hpb2 hcf hcr1 hpeq hdeq hloss hDeq hchg hH hg1 hzd0 hzz he2_lo
            rcases hyy with rfl | rfl <;> rcases hep with hep | hep <;> omega
          · linarith only [hDeq, hH, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, ho, hp, hpeq, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, ho, hp, hpeq, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          · linarith only [hDeq, hH, hcf, hchg, hcr1, hdl, hep0, hg1, hh, hloss, hmp, hpb2, hpb_pos, hpeq, hsc2, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, ho, hp, hpeq, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, ho, hp, hpeq, hsf, hwr, hyd, hyy1, hzd0, hzz]
    · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
      rcases hpe with ⟨hp, hpl⟩ | hp
      · linarith only [hDeq, hH, hchgLo, hdl, hep0, hg1, hmcap, ho, hp, hsc2, hsf, hwp, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · linarith only [hDeq, ha, hcf, hchgLo, hdl, hep0, hg1, hloss, hmcap, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
        · linarith only [hDeq, ha, hcf, hchgLo, hdl, hep0, hg1, hh, hloss, hmcap, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          linarith only [hDeq, ha, hcf, hchgLo, hdl, hep0, hg1, hh, hloss, hmp, hp, hpb2, hpb_pos, hpeq, hsc2, hsf, hwr, hzz]

private theorem tsA6419_high_int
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
    (chg H : ℤ) (hH : H = 8) (hchg : 0 ≤ chg) (hchgLo : g1 - H ≤ chg)
    (hg1c : (g1 = 0 ∧ zz = 0) ∨ (g1 = H ∧ zd = 0 ∧ zz = 1) ∨ (2 * H ≤ g1 ∧ zd = 0 ∧ zz = 1)) :
    6 * (loss - k) ≤ 9 * x + 2 * chg + 3 * zz + (0) := by
  suffices hgoal : 6 * (loss - k) - 9 * x - 2 * chg - 3 * zz ≤ (0) by linarith only [hgoal]
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
  · linarith only [hDeq, hP, hcf, hchg, hdl, hep0, hm, ho, hsc2, hsf, hwp]
  · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
    · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
      rcases hpe with ⟨hp, hpl⟩ | hp
      · linarith only [hDeq, hchg, hdl, hep0, hmcap, ho, hp, hsc2, hsf, hwp, hzz]
      · linarith only [hDeq, hSeq, ha, hchg, hdl, hep0, hg1, hloss, hmcap, ho, hp, hpeq, hres, hsf, hwp, hzz]
    · have he2_lo : (0 : ℤ) ≤ e2 := by clear * - ho hsf hzz; omega
      rcases hpe with ⟨hp, hpl⟩ | hp
      · linarith only [hDeq, hchgLo, hdl, he2_lo, hep0, hg, hg1, hp, hsc2, hsf, hwp, hwr, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          · rcases horigY with ⟨hg0, hyy0'⟩ | ⟨hgpos, hyy1'⟩
            · omega
            · omega
          · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, he2_lo, hep0, hg1, hloss, hp, hpeq, hsf, hwr, hyd, hzd0, hzz]
          · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, he2_lo, hep0, hg1, hloss, hp, hpeq, hsf, hwr, hyd, hzd0, hzz]
        · linarith only [hDeq, hH, ha, hcf, hchgLo, hdl, he2_lo, hep0, hff, hg1, hloss, hmp, hp, hpb1, hpb2, hpeq, hsc2, hsf, hwr, hyy0, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          linarith only [hDeq, hH, ha, hcf, hchgLo, hdl, he2_lo, hep0, hff, hg1, hloss, hmp, hp, hpb2, hpb_pos, hpeq, hsc2, hsf, hwr, hyy0, hzz]
    · have he2_lo : (0 : ℤ) ≤ e2 := by clear * - ho hsf hzz; omega
      rcases hpe with ⟨hp, hpl⟩ | hp
      · linarith only [hDeq, hH, hchgLo, hdl, he2_lo, hep0, hg, hg1, hp, hsc2, hsf, hwp, hwr, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · linarith only [hDeq, hSeq, ha, hcf, hchgLo, hg1, hloss, hmcap, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzz]
        · linarith only [hDeq, ha, hcf, hchgLo, hdl, he2_lo, hep0, hff, hg1, hloss, hmp, hp, hpb1, hpb2, hpeq, hsc2, hsf, hwr, hyy0, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          linarith only [hDeq, ha, hcf, hchgLo, hdl, he2_lo, hep0, hff, hg1, hloss, hmp, hp, hpb2, hpb_pos, hpeq, hsc2, hsf, hwr, hyy0, hzz]

private theorem tsA6419_exception_int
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
    (chg H : ℤ) (hH : H = 8) (hchg : 0 ≤ chg) (hchgLo : g1 - H ≤ chg)
    (hg1c : (g1 = 0 ∧ zz = 0) ∨ (g1 = H ∧ zd = 0 ∧ zz = 1) ∨ (2 * H ≤ g1 ∧ zd = 0 ∧ zz = 1)) :
    6 * (loss - k) ≤ 9 * x + 2 * chg + 3 * zz + (0) := by
  suffices hgoal : 6 * (loss - k) - 9 * x - 2 * chg - 3 * zz ≤ (0) by linarith only [hgoal]
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
  · linarith only [hDeq, hP, hcf, hchg, hdl, hep0, hm, ho, hsc2, hsf, hwp]
  · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
    · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
      rcases hpe with ⟨hp, hpl⟩ | hp
      · linarith only [hDeq, hchg, hdl, hep0, hmcap, ho, hp, hsc2, hsf, hwp, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · linarith only [hDeq, hSeq, ha, hcf, hchg, hg1, hloss, hmcap, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzz]
        · linarith only [hDeq, ha, hcf, hchg, hdl, hep0, hg1, hh, hloss, hmcap, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          linarith only [hDeq, ha, hcf, hchg, hdl, hep0, hff, hg1, hh, hloss, hmp, hpb2, hpb_pos, hpeq, hsc2, hsf, hwp, hwr, hyy1]
    · have he2_lo : (0 : ℤ) ≤ e2 := by clear * - ho hsf hzz; omega
      rcases hpe with ⟨hp, hpl⟩ | hp
      · linarith only [hDeq, hchgLo, hdl, he2_lo, hep0, hg, hg1, hp, hsc2, hsf, hwp, hwr, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          · linarith only [hDeq, hH, ha, hcf, hchg, hcr1, hdl, hep0, hg1, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzd0, hzz]
          · linarith only [hDeq, hH, hcf, hchg, hcr1, hcr2, hdl, he2_lo, hep0, hff, hg1, hloss, hmp, hp, hpb1, hpb2, hpeq, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, hcf, hchg, hcr1, hcr2, hdl, he2_lo, hep0, hff, hg1, hloss, hmp, hp, hpb1, hpb2, hpeq, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          · linarith only [hDeq, hH, hcf, hchg, hcr1, hdl, he2_lo, hep0, hff, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hyy0, hzd0, hzz]
          · linarith only [hDeq, hH, hchg, hcr1, hcr2, hdl, he2_lo, hep0, hff, hg1, hh, hloss, hp, hpeq, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, hchg, hcr1, hcr2, hdl, he2_lo, hep0, hff, hg1, hh, hloss, hp, hpeq, hwr, hyd, hyy1, hzd0, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          · linarith only [hDeq, hH, hcf, hchg, hcr1, hdl, hep0, hg1, hh, hloss, hmp, hpb2, hpb_pos, hpeq, hsc2, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, hchg, hcr1, hcr2, hdl, he2_lo, hep0, hff, hg1, hh, hloss, hp, hpeq, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, hchg, hcr1, hcr2, hdl, he2_lo, hep0, hff, hg1, hh, hloss, hp, hpeq, hwr, hyd, hyy1, hzd0, hzz]
    · have he2_lo : (0 : ℤ) ≤ e2 := by clear * - ho hsf hzz; omega
      rcases hpe with ⟨hp, hpl⟩ | hp
      · linarith only [hDeq, hH, hchgLo, hdl, he2_lo, hep0, hg, hg1, hp, hsc2, hsf, hwp, hwr, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · linarith only [hDeq, hSeq, ha, hcf, hchgLo, hg1, hloss, hmcap, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzz]
        · linarith only [hDeq, hSeq, hcf, hchgLo, hdl, he2_lo, hep0, hff, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hyy0, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          linarith only [hDeq, hcf, hchgLo, hdl, he2_lo, hep0, hff, hg1, hh, hloss, hmp, hp, hpb2, hpb_pos, hpeq, hsc2, hsf, hwr, hyy0, hzz]

private theorem tsA6419_three_int
    (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb : ℤ)
    (ha : a = 1) (hh : 2 ≤ h) (ho : 0 ≤ o) (hg : 0 ≤ g) (hg1_0 : 0 ≤ g1)
    (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) (hP : 0 ≤ P) (hwp : 0 ≤ wp) (hm : 0 ≤ m) (hmcap : m ≤ 2 * th - 4)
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
    (chg H : ℤ) (hH : H = 8) (hchg : 0 ≤ chg) (hchgLo : g1 - H ≤ chg)
    (hg1c : (g1 = 0 ∧ zz = 0) ∨ (g1 = H ∧ zd = 0 ∧ zz = 1) ∨ (2 * H ≤ g1 ∧ zd = 0 ∧ zz = 1)) :
    6 * (loss - k) ≤ 9 * x + 2 * chg + 3 * zz + (-36) := by
  suffices hgoal : 6 * (loss - k) - 9 * x - 2 * chg - 3 * zz ≤ (-36) by linarith only [hgoal]
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
  · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
    · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
      rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · linarith only [hDeq, hSeq, ha, hcf, hchg, hff, hg1, hh, hloss, hm, hmcap, hmp, hpb2, hpeq, hres, hsf, hwp, hwr, hyy1]
        · linarith only [hDeq, hSeq, ha, hcf, hchg, hep0, hff, hg1, hh, hloss, hm, hmp, hpb2, hpeq, hres, hsf, hwp, hwr, hyy1]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          · linarith only [hDeq, hSeq, ha, hchg, hcr1, hep0, hg1, hh, hloss, hm, hpb2, hpb_pos, hpeq, hpl, hres, hsf, hwr, hzd, hzz]
          · rcases horigY with ⟨hg0, hyy0'⟩ | ⟨hgpos, hyy1'⟩
            · linarith
            · omega
          · linarith only [hDeq, hSeq, ha, hchg, hcr2, hep0, hg1, hh, hloss, hm, hpb2, hpb_pos, hpeq, hpl, hres, hsf, hwr, hzd, hzz]
      · linarith only [hDeq, hSeq, ha, hchg, hff, hg1, hh, hloss, hmcap, hp, hpeq, hres, hsc1, hsf, hwp, hyy1, hzz]
    · have he2_lo : (0 : ℤ) ≤ e2 := by clear * - ho hsf hzz; omega
      rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          · linarith only [hDeq, hSeq, ha, hchg, hcr1, hloss, hm, hmcap, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchg, hcr1, hcr2, hdl, hff, hg1, hloss, hpb1, hpeq, hpl, hres, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchg, hcr1, hcr2, hdl, hff, hg1, hloss, hpb1, hpeq, hpl, hres, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          · linarith only [hDeq, hSeq, ha, hchg, hcr1, hloss, hm, hmcap, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchg, hcr1, hff, hg1, hh, hloss, hpeq, hres, hsc2, hsf, hyd, hyy1, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchg, hcr1, hcr2, hff, hg1, hh, hloss, hpeq, hres, hsc2, hsf, hyd, hyy1, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          · linarith only [hDeq, hSeq, ha, hchg, hcr1, hep0, hh, hloss, hm, hpb2, hpb_pos, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchg, hcr1, hff, hg1, hh, hloss, hpeq, hres, hsc2, hsf, hyd, hyy1, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchg, hcr1, hcr2, hff, hg1, hh, hloss, hpeq, hres, hsc2, hsf, hyd, hyy1, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · linarith only [hDeq, hH, hSeq, ha, hchgLo, hep1, hff, hg1, hloss, hm, hp, hpb1, hpeq, hres, hsc2, hsf, hwp, hyy1, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          · linarith only [hDeq, hH, hSeq, ha, hchg, hcr1, hg1, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hp, hpeq, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hp, hpeq, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          · linarith only [hDeq, hH, hSeq, ha, hchg, hcr1, hg1, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hp, hpeq, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hp, hpeq, hsf, hwr, hyd, hyy1, hzd0, hzz]
    · have he2_lo : (0 : ℤ) ≤ e2 := by clear * - ho hsf hzz; omega
      linarith only [hDeq, hH, hSeq, ha, hchgLo, he2_lo, hg1, hloss, hpeq, hres, hsc2, hsf, hwp, hzz]
  · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
    · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
      rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · linarith only [hDeq, hSeq, ha, hcf, hchg, hff, hg1, hh, hloss, hmcap, hmp, hpb2, hpeq, hres, hsc1, hsf, hwp, hwr, hyy1]
        · linarith only [hDeq, hSeq, ha, hcf, hchg, hep0, hff, hg1, hh, hloss, hmcap, hmp, hpb2, hpeq, hres, hsc1, hsf, hwp, hwr, hyy1]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          linarith only [hDeq, hSeq, ha, hchg, hep0, hff, hg1, hh, hloss, hpb2, hpb_pos, hpeq, hpl, hres, hsc1, hsf, hwp, hyy1, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · linarith only [hDeq, hSeq, ha, hcf, hchg, hg1, hloss, hmcap, hmp, hp, hpb2, hpeq, hres, hsc1, hsf, hwr, hzz]
        · linarith only [hDeq, hSeq, ha, hcf, hchg, hep0, hg1, hh, hloss, hmcap, hmp, hp, hpb2, hpeq, hres, hsc1, hsf, hwr, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          linarith only [hDeq, hSeq, ha, hcf, hchg, hep0, hff, hg1, hh, hloss, hmp, hp, hpb2, hpb_pos, hpeq, hres, hsf, hwp, hwr, hyy1, hzz]
    · have he2_lo : (0 : ℤ) ≤ e2 := by clear * - ho hsf hzz; omega
      rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          · linarith only [hDeq, hSeq, ha, hchg, hcr1, hep0, hloss, hmcap, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hloss, hpb1, hpeq, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hloss, hpb1, hpeq, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          · linarith only [hDeq, hSeq, ha, hchg, hcr1, hep0, hloss, hmcap, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchg, hcr1, hcr2, hep0, hff, hg1, hh, hloss, hpeq, hpl, hres, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchg, hcr1, hcr2, hep0, hff, hg1, hh, hloss, hpeq, hpl, hres, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          · linarith only [hDeq, hSeq, ha, hchg, hcr1, hep0, hh, hloss, hp, hpb2, hpb_pos, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchg, hcr1, hcr2, hep0, hff, hg1, hh, hloss, hpeq, hpl, hres, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchg, hcr1, hcr2, hep0, hff, hg1, hh, hloss, hpeq, hpl, hres, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          · linarith only [hDeq, hH, hSeq, ha, hchg, hcr1, hg1, hloss, hmcap, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, he2_lo, hep0, hg1, hloss, hp, hpeq, hsf, hwr, hyd, hzd0, hzz]
          · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hloss, hmcap, hp, hpb1, hpeq, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          · linarith only [hDeq, hH, hSeq, ha, hchg, hcr1, hg1, hloss, hmcap, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hp, hpeq, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hp, hpeq, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          · linarith only [hDeq, hH, hSeq, ha, hchg, hcr1, hep0, hg1, hh, hloss, hp, hpb2, hpb_pos, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hp, hpeq, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hp, hpeq, hsf, hwr, hyd, hyy1, hzd0, hzz]
    · have he2_lo : (0 : ℤ) ≤ e2 := by clear * - ho hsf hzz; omega
      rcases hpe with ⟨hp, hpl⟩ | hp
      · linarith only [hDeq, hH, hSeq, ha, hchgLo, hdl, he2_lo, hep0, hg1, hloss, hp, hpeq, hres, hsc2, hsf, hwp, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · linarith only [hDeq, hSeq, ha, hcf, hchgLo, hg1, hloss, hmcap, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          · linarith only [hDeq, hSeq, ha, hchgLo, hcr1, hg1, hloss, hmcap, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hp, hpeq, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hp, hpeq, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          · linarith only [hDeq, hSeq, ha, hchgLo, hcr1, hep0, hg1, hh, hloss, hp, hpb2, hpb_pos, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hp, hpeq, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hp, hpeq, hsf, hwr, hyd, hyy1, hzd0, hzz]

private theorem tsA6419_one_int
    (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb : ℤ)
    (ha : 0 ≤ a) (hh : (-1) ≤ h) (ho : (-1) ≤ o) (hg : 0 ≤ g) (hg1_0 : 0 ≤ g1)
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
    (chg H : ℤ) (hH : H = 8) (hchg : 0 ≤ chg) (hchgLo : g1 - H ≤ chg)
    (hg1c : (g1 = 0 ∧ zz = 0) ∨ (g1 = H ∧ zd = 0 ∧ zz = 1) ∨ (2 * H ≤ g1 ∧ zd = 0 ∧ zz = 1)) :
    6 * (loss - k) ≤ 9 * x + 2 * chg + 3 * zz + (24) := by
  suffices hgoal : 6 * (loss - k) - 9 * x - 2 * chg - 3 * zz ≤ (24) by linarith only [hgoal]
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
  · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
    · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
      linarith only [hDeq, hchg, hdl, he2_lo, hep0, hm, hsc2, hwp, hzz]
    · have he2_lo : (-1 : ℤ) ≤ e2 := by clear * - ho hsf hzz; omega
      linarith only [hDeq, hP, hSeq, hcf, hchgLo, hff, hg1, hh, hloss, ho, hpeq, hres, hsc2, hsf, hyy1, hzz]
    · have he2_lo : (-1 : ℤ) ≤ e2 := by clear * - ho hsf hzz; omega
      linarith only [hDeq, hH, hP, hSeq, hcf, hchgLo, hff, hg1, hh, hloss, ho, hpeq, hres, hsc2, hsf, hyy1, hzz]
  · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
    · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
      rcases hpe with ⟨hp, hpl⟩ | hp
      · linarith only [hDeq, hchg, hdl, he2_lo, hep0, hmcap, hp, hsc2, hwp, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · linarith only [hDeq, hSeq, hcf, hchg, he2_lo, hg, hg1, hloss, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwp, hwr, hzz]
        · linarith only [hDeq, hSeq, hcf, hchg, he2_lo, hep0, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwp, hwr, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          linarith only [hDeq, hcf, hchg, hdl, he2_lo, hep0, hg1, hh, hloss, hmp, hpb2, hpb_pos, hpeq, hsc2, hwp, hwr, hzz]
    · have he2_lo : (-1 : ℤ) ≤ e2 := by clear * - ho hsf hzz; omega
      rcases hpe with ⟨hp, hpl⟩ | hp
      · have h_rd : (3 : ℤ) * (6 * (loss - k) - 9 * x - 2 * chg - 3 * zz) ≤ (3 : ℤ) * (24) + (2) := by linarith only [hDeq, hP, hSeq, hcf, hchgLo, hdl, hep0, hff, hg1, hh, hloss, ho, hp, hpeq, hres, hsc2, hsf, hyy1, hzz]
        clear * - h_rd; omega
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          · rcases horigY with ⟨hg0, hyy0'⟩ | ⟨hgpos, hyy1'⟩
            · omega
            · have hx2 : 2 ≤ x := by
                linarith only [ha, hp, hwr, hsf, hDeq, hcr1, hzd0, hzz, hH, hg1, hpeq, hloss, hsc2, hmp, hpb2, hcf]
              by_cases hx : x = 2
              · have hR : R = -3 := by
                  linarith only [hx, ha, hp, hwr, hsf, hDeq, hcr1, hzd0, hzz, hH, hg1, hpeq, hloss, hsc2, hmp, hpb2, hcf]
                have hm10 : m = 10 := by
                  linarith only [hx, hR, ha, hp, hwr, hsf, hDeq, hcr1, hzd0, hzz, hH, hg1, hpeq, hloss, hsc2]
                have hkr5 : 5 ≤ kr := by
                  have h8 : 33 ≤ 8 * kr := by
                    linarith only [hx, hR, hm10, hres, hSeq, hdeq, hp, hwr, hsf, hDeq, hcr1, hzd0, hzz, hH, hg1]
                  clear * - h8; omega
                linarith only [hx, hR, hkr5, hchg, hDeq, hcr1, hzd0, hzz, hH, hg1, hpeq, hloss, hdeq, hsf]
              · have hx3 : 3 ≤ x := by clear * - hx2 hx; omega
                linarith only [hx3, hchg, hsc2, hmp, hres, hSeq, hdeq, hp, hwr, hsf, hDeq, hcr1, hzd0, hzz, hH, hg1, hpeq, hloss, hpb2, hcf]
          · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hp, hpeq, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, ha, hcf, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hloss, hmp, hp, hpb1, hpb2, hpeq, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          · rcases horigY with ⟨hg0, hyy0'⟩ | ⟨hgpos, hyy1'⟩
            · linarith only [hDeq, hH, hcf, hchg, hcr1, hdl, hep0, hff, hg0, hg1, hloss, hmp, hp, hpb1, hpb2, hpeq, hsc2, hsf, hwr, hyy0, hzd0, hzz]
            · omega
          · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hp, hpeq, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hp, hpeq, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          · linarith only [hDeq, hH, hcf, hchg, hcr1, hdl, hep0, hg1, hh, hloss, hmp, hpb2, hpb_pos, hpeq, hsc2, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hp, hpeq, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hp, hpeq, hsf, hwr, hyd, hyy1, hzd0, hzz]
    · have he2_lo : (-1 : ℤ) ≤ e2 := by clear * - ho hsf hzz; omega
      rcases hpe with ⟨hp, hpl⟩ | hp
      · linarith only [hDeq, hH, hP, hSeq, hcf, hchgLo, hdl, hep0, hff, hg1, hh, hloss, ho, hp, hpeq, hres, hsc2, hsf, hyy1, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · linarith only [hDeq, hSeq, ha, hcf, hchgLo, hg1, hloss, hmcap, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzz]
        · linarith only [hDeq, hSeq, ha, hcf, hchgLo, hdl, hep0, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          linarith only [hDeq, ha, hcf, hchgLo, hdl, hep0, hg1, hh, hloss, hmp, hp, hpb2, hpb_pos, hpeq, hsc2, hsf, hwr, hzz]

private theorem tsA6419_zero_int
    (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb : ℤ)
    (ha : 0 ≤ a) (hh : (-1) ≤ h) (ho : (-1) ≤ o) (hg : 0 ≤ g) (hg1_0 : 0 ≤ g1)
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
    (chg H : ℤ) (hH : H = 8) (hchg : 0 ≤ chg) (hchgLo : g1 - H ≤ chg)
    (hg1c : (g1 = 0 ∧ zz = 0) ∨ (g1 = H ∧ zd = 0 ∧ zz = 1) ∨ (2 * H ≤ g1 ∧ zd = 0 ∧ zz = 1)) :
    6 * (loss - k) ≤ 9 * x + 2 * chg + 3 * zz + (33) := by
  suffices hgoal : 6 * (loss - k) - 9 * x - 2 * chg - 3 * zz ≤ (33) by linarith only [hgoal]
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
  · linarith only [hDeq, hP, hcf, hchg, hdl, hep0, hm, ho, hsc2, hsf, hwp]
  · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
    · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
      rcases hpe with ⟨hp, hpl⟩ | hp
      · linarith only [hDeq, hchg, hdl, he2_lo, hep0, hmcap, hp, hsc2, hwp, hzz]
      · linarith only [hDeq, hchg, hdl, he2_lo, hep0, hff, hg1, hh, hloss, hmcap, hp, hpeq, hsc2, hsf, hwp, hyy1]
    · have he2_lo : (-1 : ℤ) ≤ e2 := by clear * - ho hsf hzz; omega
      rcases hpe with ⟨hp, hpl⟩ | hp
      · linarith only [hDeq, hP, hcf, hchgLo, hdl, hep0, hg1, hmcap, ho, hp, hsc2, hsf, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · linarith only [hDeq, hH, hSeq, ha, hcf, hchgLo, hg1, hloss, hmcap, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzz]
        · linarith only [hDeq, hH, hSeq, ha, hcf, hchgLo, hdl, hep0, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          linarith only [hDeq, hH, ha, hcf, hchgLo, hdl, hep0, hg1, hh, hloss, hmp, hp, hpb2, hpb_pos, hpeq, hsc2, hsf, hwr, hzz]
    · have he2_lo : (-1 : ℤ) ≤ e2 := by clear * - ho hsf hzz; omega
      rcases hpe with ⟨hp, hpl⟩ | hp
      · linarith only [hDeq, hH, hP, hcf, hchgLo, hdl, hep0, hg1, hmcap, ho, hp, hsc2, hsf, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · linarith only [hDeq, hSeq, ha, hcf, hchgLo, hg1, hloss, hmcap, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzz]
        · linarith only [hDeq, hSeq, ha, hcf, hchgLo, hdl, hep0, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          linarith only [hDeq, ha, hcf, hchgLo, hdl, hep0, hg1, hh, hloss, hmp, hp, hpb2, hpb_pos, hpeq, hsc2, hsf, hwr, hzz]

private theorem tsA_place_row {k : TerminalSiteKind} {n : TerminalPointNumbers}
    (data : TerminalPointRows k n) (charge : ℤ)
    (chargeNonnegative : 0 ≤ charge) (chargeLower : n.secondNumerator - 8 ≤ charge)
    (g1ZeroOrH : n.secondNumerator ≤ 0 ∨ 8 ≤ n.secondNumerator)
    (g1HOr2H : n.secondNumerator ≤ 8 ∨ 16 ≤ n.secondNumerator) :
    6 * (n.shiftedLoss - n.determinant) ≤ 9 * n.terminalDenominator + 2 * charge + 3 * n.finalSource + tsABonus6419 k := by
  have hsc := hsc_of_6419 data
  have hpe := hpe_of_6419 data
  have hpb := hpb_of_6419 (k := k) (n := n)
  have hg1_ext : k.isNode = 0 →
      (n.secondNumerator = 0 ∧ n.finalSource = 0) ∨ (n.secondNumerator = 0 ∧ n.finalSource = 1) ∨
      (n.secondNumerator = (8 : ℤ) ∧ n.secondDenominator = 0 ∧ n.finalSource = 0) ∨
      (2 * (8 : ℤ) ≤ n.secondNumerator ∧ n.secondDenominator = 0 ∧ n.finalSource = 0) := by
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
      · exact Or.inr (Or.inr (Or.inr ⟨by omega, hzd, hzz⟩))
  have hg1_node : k.isNode = 1 →
      (n.secondNumerator = 0 ∧ n.finalSource = 0) ∨
      (n.secondNumerator = (8 : ℤ) ∧ n.secondDenominator = 0 ∧ n.finalSource = 1) ∨
      (2 * (8 : ℤ) ≤ n.secondNumerator ∧ n.secondDenominator = 0 ∧ n.finalSource = 1) := by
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
      · exact Or.inr (Or.inr ⟨by omega, hzd, hzz⟩)
  cases k with
  | exterior =>
    simp only [TerminalSiteKind.lowAllowance, tsABonus6419, mul_zero, add_zero, sub_zero] at hsc hpe hpb ⊢
    have hgoal := tsA6419_exterior_int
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
      (hep_of_6419 n) (by simpa [TerminalSiteKind.lowAllowance] using data.determinant_lower)
      hsc hpe (by simpa [TerminalSiteKind.lowAllowance] using data.middle_plane) hpb
      data.cross_formula (hcr_of_6419 data)
      data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
      charge 8 rfl chargeNonnegative chargeLower (hg1_ext rfl)
    linarith only [hgoal]
  | high =>
    simp only [TerminalSiteKind.lowAllowance, tsABonus6419, mul_zero, add_zero, sub_zero] at hsc hpe hpb ⊢
    have hgoal := tsA6419_high_int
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
      (hep_of_6419 n) (by simpa [TerminalSiteKind.lowAllowance] using data.determinant_lower)
      hsc hpe (by simpa [TerminalSiteKind.lowAllowance] using data.middle_plane) hpb
      data.cross_formula (hcr_of_6419 data)
      data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
      (by have := data.high_resultant rfl (Or.inl rfl); omega) (horigY_of_6419 data rfl) charge 8 rfl chargeNonnegative chargeLower (hg1_node rfl)
    linarith only [hgoal]
  | exception =>
    simp only [TerminalSiteKind.lowAllowance, tsABonus6419, mul_zero, add_zero, sub_zero] at hsc hpe hpb ⊢
    have hgoal := tsA6419_exception_int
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
      (hep_of_6419 n) (by simpa [TerminalSiteKind.lowAllowance] using data.determinant_lower)
      hsc hpe (by simpa [TerminalSiteKind.lowAllowance] using data.middle_plane) hpb
      data.cross_formula (hcr_of_6419 data)
      data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
      (by have := data.high_resultant rfl (Or.inr (Or.inl rfl)); omega) (horigY_of_6419 data rfl) charge 8 rfl chargeNonnegative chargeLower (hg1_node rfl)
    linarith only [hgoal]
  | three =>
    simp only [TerminalSiteKind.lowAllowance, tsABonus6419, mul_zero, add_zero, sub_zero] at hsc hpe hpb ⊢
    have hgoal := tsA6419_three_int
      n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
      n.firstDenominator n.secondDenominator n.crossOrder n.crossPolynomial n.effectivePole
      n.initialSource n.finalSource n.secondCoefficient n.wronskianOrder n.determinant
      n.determinantRoot n.shiftedLoss n.firstDirection n.firstCompanion n.terminalDenominator
      n.terminalVOrder n.resultantDirection n.halfPole (n.middlePayment 0)
      (data.three_leading rfl) (data.three_middle rfl)
      (by simpa [TerminalSiteKind.lowAllowance] using data.source_lower)
      data.first_numerator_nonneg data.second_numerator_nonneg
      data.first_denominator_nonneg data.second_denominator_nonneg
      data.cross_nonneg data.cross_polynomial_nonneg data.effective_pole_nonneg (by have := data.three_effective_pole_cap rfl; omega)
      data.first_source_simple data.first_factor data.second_factor data.wronskian
      (hep_of_6419 n) (by simpa [TerminalSiteKind.lowAllowance] using data.determinant_lower)
      hsc hpe (by simpa [TerminalSiteKind.lowAllowance] using data.middle_plane) hpb
      data.cross_formula (hcr_of_6419 data)
      data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
      (by have := data.three_resultant rfl; omega) (horigY_of_6419 data rfl) charge 8 rfl chargeNonnegative chargeLower (hg1_node rfl)
    linarith only [hgoal]
  | one =>
    simp only [TerminalSiteKind.lowAllowance, tsABonus6419, mul_one] at hsc hpe hpb ⊢
    have hgoal := tsA6419_one_int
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
      (hep_of_6419 n) (by simpa [TerminalSiteKind.lowAllowance] using data.determinant_lower)
      hsc hpe (by simpa [TerminalSiteKind.lowAllowance] using data.middle_plane) hpb
      data.cross_formula (hcr_of_6419 data)
      data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
      (by have := data.one_resultant rfl; omega) (horigY_of_6419 data rfl) charge 8 rfl chargeNonnegative chargeLower (hg1_node rfl)
    linarith only [hgoal]
  | zero =>
    simp only [TerminalSiteKind.lowAllowance, tsABonus6419, mul_one] at hsc hpe hpb ⊢
    have hgoal := tsA6419_zero_int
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
      (hep_of_6419 n) (by simpa [TerminalSiteKind.lowAllowance] using data.determinant_lower)
      hsc hpe (by simpa [TerminalSiteKind.lowAllowance] using data.middle_plane) hpb
      data.cross_formula (hcr_of_6419 data)
      data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
      (by have := data.zero_resultant rfl; omega) (horigY_of_6419 data rfl) charge 8 rfl chargeNonnegative chargeLower (hg1_node rfl)
    linarith only [hgoal]

noncomputable def terminalTsABonus6419 (D : KerD45Data) (x : L) : ℤ :=
  -36 * alphaThreeCredit D x + 24 * terminalSiteCredit (fun i => D.k i = 1) x +
    33 * terminalSiteCredit (fun i => D.k i = 0) x

private theorem one_card_6419 (D : KerD45Data) :
    (@Finset.filter I (fun i : I => D.k i = 1) (fun _ => Classical.propDecidable _) Finset.univ).card = D.n1 := by
  unfold KerD45Data.n1; apply congrArg Finset.card; ext i; simp only [Finset.mem_filter]

private theorem zero_card_6419 (D : KerD45Data) :
    (@Finset.filter I (fun i : I => D.k i = 0) (fun _ => Classical.propDecidable _) Finset.univ).card = D.n0 := by
  unfold KerD45Data.n0; apply congrArg Finset.card; ext i; simp only [Finset.mem_filter]

theorem terminalTsABonus6419_sum (D : KerD45Data) (cap : ∀ i, D.k i ≤ 3) (s : Finset L)
    (ht : alphaThreeSites D ⊆ s)
    (ho : terminalMarkedSites (fun i => D.k i = 1) ⊆ s)
    (hz : terminalMarkedSites (fun i => D.k i = 0) ⊆ s) :
    (∑ x ∈ s, terminalTsABonus6419 D x) = -36 * (D.n3 : ℤ) + 24 * (D.n1 : ℤ) + 33 * (D.n0 : ℤ) := by
  unfold terminalTsABonus6419
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [sum_three_credit D cap s ht, sum_terminalSiteCredit _ _ ho, sum_terminalSiteCredit _ _ hz,
    one_card_6419, zero_card_6419]

theorem site_tsABonus6419 {D : KerD45Data} {z : L} {k : TerminalSiteKind}
    (atSite : TerminalSiteAt D z k) : tsABonus6419 k = terminalTsABonus6419 D z := by
  have t := atSite.site_values.2.2; unfold terminalTsABonus6419; rw [t]
  cases atSite with
  | exterior n => simp only [terminalSiteCredit_exterior _ _ n]; decide
  | high j jj eq _ => simp only [terminalSiteCredit_at _ _ _ jj, eq, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ite_false]; decide
  | exception j jj ex => simp only [terminalSiteCredit_at _ _ _ jj, ex.1, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ite_false]; decide
  | three j jj eq => simp only [terminalSiteCredit_at _ _ _ jj, eq, show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide, ite_false]; decide
  | one j jj eq => simp only [terminalSiteCredit_at _ _ _ jj, eq, show (1 : ℕ) ≠ 0 by decide, ite_true, ite_false]; decide
  | zero j jj eq => simp only [terminalSiteCredit_at _ _ _ jj, eq, show (0 : ℕ) ≠ 1 by decide, ite_true, ite_false]; decide

private theorem site_lossEBonus6410 {D : KerD45Data} {z : L} {k : TerminalSiteKind}
    (atSite : TerminalSiteAt D z k) :
    k.lossEBonus6410 = terminalLossEBonus6410 D z := by
  have t := atSite.site_values.2.2
  unfold terminalLossEBonus6410
  rw [t]
  cases atSite with
  | exterior n =>
    simp only [terminalSiteCredit_exterior _ _ n]
    decide
  | high j jj eq _ =>
    simp only [terminalSiteCredit_at _ _ _ jj, eq, show (2:ℕ)≠0 by decide, show (2:ℕ)≠1 by decide, ite_false]
    decide
  | exception j jj ex =>
    simp only [terminalSiteCredit_at _ _ _ jj, ex.1, show (2:ℕ)≠0 by decide, show (2:ℕ)≠1 by decide, ite_false]
    decide
  | three j jj eq =>
    simp only [terminalSiteCredit_at _ _ _ jj, eq, show (3:ℕ)≠0 by decide, show (3:ℕ)≠1 by decide, ite_false]
    decide
  | one j jj eq =>
    simp only [terminalSiteCredit_at _ _ _ jj, eq, show (1:ℕ)≠0 by decide, ite_true, ite_false]
    decide
  | zero j jj eq =>
    simp only [terminalSiteCredit_at _ _ _ jj, eq, show (0:ℕ)≠1 by decide, ite_true, ite_false]
    decide

variable {D : KerD45Data} {s : KerD45Syzygy D} {p q r : K[X]} {R T : E}
variable {A : NativeAlphaData s p q R T}
variable {B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}

private theorem line100_mass_eq :
    4 * (B.den.natDegree : ℚ) + (spatialDegree (A.terminalY B) : ℚ) =
      terminalCoordinates A B r 15 + 2 * terminalCoordinates A B r 18 - 4 * terminalCoordinates A B r 19 := by
  rw [denominator_coordinate (A := A) (B := B) (r := r)]
  have src := source_coordinate (A := A) (B := B) (r := r)
  have h : (spatialDegree (A.terminalY B) : ℚ) = yDegree (terminalCoordinates A B r) := by
    rw [NativeAlphaData.terminalY, spatialDegree_algebraMap]
    exact_mod_cast src
  rw [h, yDegree]
  ring

private theorem rootMass_tight_of (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (j : ℕ) (J e : K[X]) (Jn : J ≠ 0) (en : e ≠ 0) (df : (J * e).derivative ≠ 0)
    (gPow : A.secondG B = J ^ (2 ^ j)) (dPow : B.den = e ^ (2 ^ j)) (places : Finset L) :
    4 * (∑ x ∈ places, terminalDerivativeCharge j J x) ≤
      4 * (B.den.natDegree : ℤ) + spatialDegree (A.terminalY B) := by
  rw [NativeAlphaData.terminalY, spatialDegree_algebraMap]
  exact second_ratio_even_root_cap_tight A B j J e Jn en df gPow dPow places

private theorem native_terminal_tsA_place_6430
    (data : A.TerminalData B r) (p0 : s.P0 ≠ 0) (bn : D.gj 1 ≠ 0) (qn : q ≠ 0)
    (p2 : p ^ 2 = (D.gj 2 * D.gj 0).derivative)
    (q2 : q ^ 2 = (D.gj 2 * D.gj 1).derivative) (r2 : r ^ 2 = (D.gj 1 * D.gj 0).derivative)
    (Tn : T ≠ 0) (norm : (D.f1.map planeMap).eval (planeValue s) / planeMap (D.gj 2) =
      (planeMap Ndom) ^ 3 * R ^ 4 + (planeMap Ndom) ^ 4 * T ^ 4)
    (width : D.W_F + 1 - 5 * wY + 2 * (D.n0 + D.n1) < 447200)
    (cap : ∀ i, D.k i ≤ 3)
    (primitive : ∀ i, D.f0.map (evalRingHom (BinaryIRSProfile.domain i)) ≠ 0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i)) ≠ 0)
    (J : K[X]) (Jn : J ≠ 0) (gPow : A.secondG B = J ^ (2 ^ 3)) (x : L) :
    6 * ord x (ext (terminalCost s p q r)) ≤
      9 * ord x (ext (A.terminalD B)) + 2 * terminalDerivativeCharge 3 J x +
      3 * ord x (ext (A.terminalY B)) + terminalTsABonus6419 D x := by
  obtain ⟨kind, atSite⟩ := exists_terminalSiteAt D cap x
  obtain ⟨m, pr⟩ := data.point_rows p0 bn qn p2 q2 r2 Tn norm width cap primitive x atSite
  have un := native_shifted_quotient_nonzero s p0 q r q2 r2
  rw [terminalCost_order s p q r un data.det_ne, ← site_tsABonus6419 atSite]
  have nativeCharge := terminal_power_order 3 J Jn x
  dsimp only at nativeCharge
  rw [← gPow] at nativeCharge
  have hchgLo : (data.pointNumbers x m).secondNumerator - 8 ≤ terminalDerivativeCharge 3 J x := by
    have hc := nativeCharge.2.2.2.2.1
    rw [show ((2 ^ 3 : ℕ) : ℤ) = 8 by decide] at hc; exact hc
  have h1 : (data.pointNumbers x m).secondNumerator ≤ 0 ∨ 8 ≤ (data.pointNumbers x m).secondNumerator := by
    have h := nativeCharge.2.2.2.2.2.1; rw [show ((2 ^ 3 : ℕ) : ℤ) = 8 by decide] at h; exact h
  have h2 : (data.pointNumbers x m).secondNumerator ≤ 8 ∨ 16 ≤ (data.pointNumbers x m).secondNumerator := by
    have h := nativeCharge.2.2.2.2.2.2
    change (data.pointNumbers x m).secondNumerator ≤ ((2 ^ 3 : ℕ) : ℤ) ∨
      2 * ((2 ^ 3 : ℕ) : ℤ) ≤ (data.pointNumbers x m).secondNumerator at h
    rw [show ((2 ^ 3 : ℕ) : ℤ) = 8 by decide] at h
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr (by omega)
  exact tsA_place_row pr (terminalDerivativeCharge 3 J x) nativeCharge.2.2.2.1 hchgLo h1 h2

theorem native_terminal_tsA_global_6430
    (data : A.TerminalData B r) (p0 : s.P0 ≠ 0) (bn : D.gj 1 ≠ 0) (qn : q ≠ 0)
    (p2 : p ^ 2 = (D.gj 2 * D.gj 0).derivative)
    (q2 : q ^ 2 = (D.gj 2 * D.gj 1).derivative) (r2 : r ^ 2 = (D.gj 1 * D.gj 0).derivative)
    (Tn : T ≠ 0) (norm : (D.f1.map planeMap).eval (planeValue s) / planeMap (D.gj 2) =
      (planeMap Ndom) ^ 3 * R ^ 4 + (planeMap Ndom) ^ 4 * T ^ 4)
    (width : D.W_F + 1 - 5 * wY + 2 * (D.n0 + D.n1) < 447200)
    (cap : ∀ i, D.k i ≤ 3)
    (primitive : ∀ i, D.f0.map (evalRingHom (BinaryIRSProfile.domain i)) ≠ 0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i)) ≠ 0)
    (J e : K[X]) (Jn : J ≠ 0) (en : e ≠ 0) (df : (J * e).derivative ≠ 0)
    (gPow : A.secondG B = J ^ (2 ^ 3)) (dPow : B.den = e ^ (2 ^ 3)) :
    let x := terminalCoordinates A B r
    24 * (1048576 + x 13 - x 11 - x 10) ≤
      18 * x 17 + 14 * x 15 + 4 * x 18 - 14 * x 19 + 4 * (-36 * x 6 + 24 * x 5 + 33 * x 4) := by
  let u := terminalCost s p q r
  let v := A.terminalD B
  let y := A.terminalY B
  let places := terminalSupport (ext u) ∪ (terminalSupport (ext v) ∪ (terminalSupport (ext y) ∪
    (alphaThreeSites D ∪ (terminalMarkedSites (fun i => D.k i = 1) ∪ terminalMarkedSites (fun i => D.k i = 0)))))
  have hu : terminalSupport (ext u) ⊆ places := Finset.subset_union_left
  have hv : terminalSupport (ext v) ⊆ places := Finset.subset_union_left.trans Finset.subset_union_right
  have hy : terminalSupport (ext y) ⊆ places := Finset.subset_union_left.trans
    (Finset.subset_union_right.trans Finset.subset_union_right)
  have markSub : alphaThreeSites D ∪ (terminalMarkedSites (fun i => D.k i = 1) ∪
      terminalMarkedSites (fun i => D.k i = 0)) ⊆ places :=
    Finset.subset_union_right.trans (Finset.subset_union_right.trans Finset.subset_union_right)
  have ht := Finset.subset_union_left.trans markSub
  have ho := Finset.subset_union_left.trans (Finset.subset_union_right.trans markSub)
  have hz := Finset.subset_union_right.trans (Finset.subset_union_right.trans markSub)
  have rootMass := rootMass_tight_of A B 3 J e Jn en df gPow dPow places
  have marker := terminalTsABonus6419_sum D cap places ht ho hz
  have hpt (x : L) (_ : x ∈ places) :
      6 * ord x (ext u) ≤ 9 * ord x (ext v) + 2 * terminalDerivativeCharge 3 J x +
        3 * ord x (ext y) + terminalTsABonus6419 D x :=
    native_terminal_tsA_place_6430 data p0 bn qn p2 q2 r2 Tn norm width cap primitive J Jn gPow x
  have hsum := Finset.sum_le_sum hpt
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, terminal_sum_degree (ext u) places hu,
    terminal_sum_degree (ext v) places hv, terminal_sum_degree (ext y) places hy, marker] at hsum
  have uN : u ≠ 0 := inv_ne_zero (mul_ne_zero (native_shifted_quotient_nonzero s p0 q r q2 r2) data.det_ne)
  rw [spatialDegree_extend _ _ uN, spatialDegree_extend _ _ data.den_ne,
    spatialDegree_extend _ _ (A.terminalY_ne B)] at hsum
  have bnd : 24 * spatialDegree u ≤ 36 * spatialDegree v +
      2 * (4 * (B.den.natDegree : ℤ) + spatialDegree y) + 12 * spatialDegree y +
      4 * (-36 * (D.n3 : ℤ) + 24 * (D.n1 : ℤ) + 33 * (D.n0 : ℤ)) := by
    linarith only [hsum, rootMass]
  have hb := Int.cast_le (R := ℚ).mpr bnd
  push_cast at hb
  have coords := native_terminal_high_degrees data bn qn p0 q2 r2 width
  have U := coords.degree_cost
  have V := coords.degree_D
  have YD := coords.degree_Y
  have M := line100_mass_eq (A := A) (B := B) (r := r)
  dsimp only
  change (spatialDegree u : ℚ) = _ at U
  change (spatialDegree v : ℚ) = _ at V
  change (spatialDegree y : ℚ) = _ at YD
  have hn0 : terminalCoordinates A B r 4 = (D.n0 : ℚ) := rfl
  have hn1 : terminalCoordinates A B r 5 = (D.n1 : ℚ) := rfl
  have hn3 : terminalCoordinates A B r 6 = (D.n3 : ℚ) := rfl
  linarith only [hb, U, V, YD, M, hn0, hn1, hn3]

private theorem native_terminal_loss_E_place_6430
    (data : A.TerminalData B r) (p0 : s.P0≠0) (bn : D.gj 1≠0) (qn : q≠0)
    (p2 : p^2=(D.gj 2*D.gj 0).derivative)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative)
    (Tn : T≠0) (norm : (D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
      (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
    (width : D.W_F+1-5*wY+2*(D.n0+D.n1)<447200)
    (cap : ∀ i,D.k i≤3)
    (primitive : ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
    (j : ℕ) (level : 4≤j) (J e : K[X]) (Jn : J≠0) (en : e≠0)
    (gPow : A.secondG B=J^(2^j)) (dPow : B.den=e^(2^j))
    (C₄ root : G) (cPow : C₄^4=ext (A.terminalV B)*ext data.S*ext (A.terminalY B))
    (ratioPow : wall1NormalizedV A B j e C₄=root^(2^(j-4))) (x : L) :
    let μ := ord x (ext (planeMap J))
    11*(ord x (ext (planeMap (A.secondG B)))-ord x (ext R))≤
      3*ord x (ext (nativeDeterminantValue p q r))+
      30*ord x (ext (A.terminalD B))+6*ord x (ext (A.terminalY B))+
      3*((2^j:ℕ):ℤ)*(μ-μ%2)+terminalLossEBonus6410 D x := by
  let ratio := wall1NormalizedV A B j e C₄
  let d := ext (A.terminalD B)
  let v := ext (A.terminalV B)
  let S := ext data.S
  let y := ext (A.terminalY B)
  let zd := ext (planeMap B.den)
  let z := (ext (planeMap e))^(2^(j-2))
  have nz₀ (f : E) (h : f≠0) : ext f≠0 := (_root_.map_ne_zero ext).mpr h
  have dn := nz₀ _ data.den_ne
  have vn := nz₀ _ data.terminalV_ne
  have sn := nz₀ _ data.S_ne
  have yn := nz₀ _ (A.terminalY_ne B)
  have zn : z≠0 := pow_ne_zero _ (nz₀ _ (plane_ne en))
  have cn : C₄≠0 := fun z => mul_ne_zero (mul_ne_zero vn sn) yn
    (by rw [←cPow,z,zero_pow (by decide)])
  have ratioN : ratio≠0 := div_ne_zero (mul_ne_zero zn (mul_ne_zero dn vn)) cn
  have rn : root≠0 := fun e => ratioN (by unfold ratio; rw [ratioPow,e,zero_pow (by positivity)])
  have pow : (2:ℕ)^(j-2)*4=2^j := by
    rw [←show (2:ℕ)^2=4 by decide,←pow_add,Nat.sub_add_cancel ((by decide : 2≤4).trans level)]
  have zEq : z^4=zd := by unfold z zd; rw [←pow_mul,pow,dPow,map_pow,map_pow]
  have ordR := terminal_normalized_order x d v S y zd z C₄ dn vn sn yn zn cn zEq cPow
  have ordBase : ord x ratio=((2^(j-4):ℕ):ℤ)*ord x root := by
    unfold ratio
    rw [ratioPow,ord_pow x rn]
  have gap := terminal_power_ratio_gap j level (ord x ratio) (ord x root) ordBase
  obtain ⟨kind,atSite⟩ := exists_terminalSiteAt D cap x
  obtain ⟨m,pr⟩ := data.point_rows p0 bn qn p2 q2 r2 Tn norm width cap primitive x atSite
  dsimp only
  rw [←site_lossEBonus6410 atSite]
  have nativeCharge := terminal_power_order j J Jn x
  dsimp only at nativeCharge
  rw [←gPow] at nativeCharge
  have hH : (16 : ℤ) ≤ ((2^j:ℕ):ℤ) := by
    have base : 16 ≤ (2^j:ℕ) := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) level
    exact_mod_cast base
  have h := pr.loss_E_6410 (ord x ratio) ((2^j:ℕ):ℤ) (terminalDerivativeCharge j J x)
    hH ordR nativeCharge.2.2.2.1 nativeCharge.2.2.2.2.1 nativeCharge.2.2.2.2.2.1
    nativeCharge.2.2.2.2.2.2 gap
  have charge : 3*terminalDerivativeCharge j J x=3*((2^j:ℕ):ℤ)*
      (ord x (ext (planeMap J))-ord x (ext (planeMap J))%2) := by
    unfold terminalDerivativeCharge
    rw [extended_polynomial_order]
    ring
  rwa [charge] at h

theorem native_terminal_lossE_global_6430
    (data : A.TerminalData B r) (p0 : s.P0 ≠ 0) (bn : D.gj 1 ≠ 0) (qn : q ≠ 0)
    (p2 : p ^ 2 = (D.gj 2 * D.gj 0).derivative)
    (q2 : q ^ 2 = (D.gj 2 * D.gj 1).derivative) (r2 : r ^ 2 = (D.gj 1 * D.gj 0).derivative)
    (Tn : T ≠ 0) (norm : (D.f1.map planeMap).eval (planeValue s) / planeMap (D.gj 2) =
      (planeMap Ndom) ^ 3 * R ^ 4 + (planeMap Ndom) ^ 4 * T ^ 4)
    (width : D.W_F + 1 - 5 * wY + 2 * (D.n0 + D.n1) < 447200)
    (cap : ∀ i, D.k i ≤ 3)
    (primitive : ∀ i, D.f0.map (evalRingHom (BinaryIRSProfile.domain i)) ≠ 0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i)) ≠ 0)
    (j : ℕ) (level : 4 ≤ j) (J e : K[X]) (Jn : J ≠ 0) (en : e ≠ 0) (df : (J * e).derivative ≠ 0)
    (gPow : A.secondG B = J ^ (2 ^ j)) (dPow : B.den = e ^ (2 ^ j))
    (C₄ root : G) (cPow : C₄ ^ 4 = ext (A.terminalV B) * ext data.S * ext (A.terminalY B))
    (ratioPow : wall1NormalizedV A B j e C₄ = root ^ (2 ^ (j - 4))) :
    let x := terminalCoordinates A B r
    44 * (524288 - x 14) + 16 * x 18 - 22 * x 19 ≤
      12 * x 10 + 60 * x 17 + 27 * x 15 + 4 * (-13 * x 6 + 28 * x 5 + 30 * x 4) := by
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
  have rootMass := rootMass_tight_of A B j J e Jn en df gPow dPow places
  have marker := terminalLossEBonus6410_sum D cap places ht ho hz
  have hpt (x : L) (_ : x ∈ places) :
      11 * (ord x (ext g) - ord x (ext R)) ≤
        3 * ord x (ext kd) + 30 * ord x (ext v) + 6 * ord x (ext y) +
        3 * terminalDerivativeCharge j J x + terminalLossEBonus6410 D x := by
    have h := native_terminal_loss_E_place_6430 data p0 bn qn p2 q2 r2 Tn norm width cap primitive
      j level J e Jn en gPow dPow C₄ root cPow ratioPow x
    have hc : 3 * terminalDerivativeCharge j J x = 3 * ((2 ^ j : ℕ) : ℤ) *
        (ord x (ext (planeMap J)) - ord x (ext (planeMap J)) % 2) := by
      unfold terminalDerivativeCharge; rw [extended_polynomial_order]; ring
    linarith only [h, hc]
  have hsum := Finset.sum_le_sum hpt
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    terminal_sum_degree (ext g) places hg, terminal_sum_degree (ext R) places hr,
    terminal_sum_degree (ext kd) places hk, terminal_sum_degree (ext v) places hv,
    terminal_sum_degree (ext y) places hy, marker] at hsum
  have gn : g ≠ 0 := plane_ne data.secondG_ne
  have Rn : R ≠ 0 := data.R_eq.symm ▸ mul_ne_zero (plane_ne data.secondG_ne) data.direction_ne
  rw [spatialDegree_extend _ _ gn, spatialDegree_extend _ _ Rn, spatialDegree_extend _ _ data.det_ne,
    spatialDegree_extend _ _ data.den_ne, spatialDegree_extend _ _ (A.terminalY_ne B)] at hsum
  have bnd : 44 * (spatialDegree g - spatialDegree R) ≤
      12 * spatialDegree kd + 120 * spatialDegree v + 24 * spatialDegree y +
      3 * (4 * (B.den.natDegree : ℤ) + spatialDegree y) +
      4 * (-13 * (D.n3 : ℤ) + 28 * (D.n1 : ℤ) + 30 * (D.n0 : ℤ)) := by
    linarith only [hsum, rootMass]
  have hb := Int.cast_le (R := ℚ).mpr bnd
  push_cast at hb
  have coords := native_terminal_high_degrees data bn qn p0 q2 r2 width
  have hG := coords.degree_G
  have V := coords.degree_D
  have YD := coords.degree_Y
  have M := line100_mass_eq (A := A) (B := B) (r := r)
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


end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
