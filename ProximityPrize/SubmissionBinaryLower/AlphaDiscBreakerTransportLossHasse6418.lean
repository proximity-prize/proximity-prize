import ProximityPrize.SubmissionBinaryLower.BandCaseBreaker6418CrossDirect
import ProximityPrize.SubmissionBinaryLower.NativeAlphaDerivativeCap6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalLogNative6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalLogErrorOrders6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalNormalized6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalPowerOrders6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalTransportBonuses6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalCoreOrders6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalGlobalSums6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalLossE6410
import ProximityPrize.SubmissionBinaryLower.BetaKernelAlphaTerminalPhysical

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
set_option linter.unusedTactic false

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
attribute [local irreducible] Ndom

/-! ### Part 1: Self-Contained Line-100 Tight Derivative Cap (`64.18`) -/

namespace NativeAlphaData

variable {D : KerD45Data} {s : KerD45Syzygy D} {p q : K[X]} {R T : E}

theorem second_ratio_derivative_cap_tight_6418 (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (j : ℕ) (a e : K[X]) (gd : A.secondG B = a ^ (2 ^ j)) (ed : B.den = e ^ (2 ^ j)) :
    4 * ((2 ^ j) * (a * e).derivative.natDegree) ≤
      4 * B.den.natDegree + (alphaY (C A.eta) B.num B.den).natDegree := by
  let H := (2 : ℕ) ^ j
  let Y₁ := alphaY (C A.eta) B.num B.den
  let source := (C A.gamma) ^ 4 * Y₁
  have en : e ≠ 0 := fun z => B.den_ne (by rw [ed, z, zero_pow (by positivity)])
  have Y_ne : Y₁ ≠ 0 := (alphaY_separable (c := C A.eta) B.coprime).ne_zero
  have sd : source.natDegree = Y₁.natDegree := by
    unfold source
    rw [natDegree_mul (pow_ne_zero 4 (C_ne_zero.mpr A.gamma_ne)) Y_ne, natDegree_pow, natDegree_C]
    omega
  have powEq : (2 : ℕ) ^ (j + 2) = H * 4 := by
    unfold H
    rw [pow_add]
    rfl
  have eq : source = Ndom * e ^ (2 ^ (j + 2)) + a ^ (2 ^ (j + 2)) := by
    have loc : Ndom * B.den ^ 4 = source + (A.secondG B) ^ 4 := B.locator
    rw [gd, ed, ← pow_mul, ← pow_mul, ← powEq] at loc
    linear_combination -loc - (a ^ (2 ^ (j + 2))) * CharTwo.two_eq_zero (R := K[X])
  obtain ⟨low, high, lo, hi, lin, split⟩ := native_locator_power_split (j + 2) (by omega)
  have cap := beta_level_derivative_cap (j + 2) Ndom low high a e source ⟨lo, hi⟩ en lin split eq
  let k := source.natDegree / (2 ^ (j + 2))
  have scale : (2 : ℕ) ^ (j + 2) = 4 * H := powEq.trans (mul_comm _ _)
  have hd : B.den.natDegree = H * e.natDegree := by
    rw [ed, natDegree_pow]
  have a₂ : 4 * (H * k) ≤ source.natDegree := by
    calc
      _ = (2 ^ (j + 2)) * k := by rw [scale, Nat.mul_assoc]
      _ ≤ _ := Nat.mul_div_le _ _
  have a₃ : H * (a * e).derivative.natDegree ≤ H * e.natDegree + H * k := by
    have b := Nat.mul_le_mul_left H cap
    rw [Nat.mul_add] at b
    simpa only [k] using b
  change 4 * (H * (a * e).derivative.natDegree) ≤ 4 * B.den.natDegree + Y₁.natDegree
  omega

theorem second_ratio_even_root_cap_tight_6418 (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (j : ℕ) (a e : K[X]) (an : a ≠ 0) (en : e ≠ 0) (df : (a * e).derivative ≠ 0)
    (gd : A.secondG B = a ^ (2 ^ j)) (ed : B.den = e ^ (2 ^ j))
    (sites : Finset (AlgebraicClosure K)) :
    let f := algebraMap K (AlgebraicClosure K)
    4 * ((2 ^ j : ℕ) : ℤ) * (∑ x ∈ sites, (((a.map f).rootMultiplicity x : ℤ) -
      ((a.map f).rootMultiplicity x : ℤ) % 2)) ≤
      4 * (B.den.natDegree : ℤ) + (alphaY (C A.eta) B.num B.den).natDegree := by
  dsimp only
  let f := algebraMap K (AlgebraicClosure K)
  have a₀ := (Polynomial.map_ne_zero_iff f.injective).mpr an
  have e₀ := (Polynomial.map_ne_zero_iff f.injective).mpr en
  have diff : (a.map f * e.map f).derivative = ((a * e).derivative).map f := by
    rw [← Polynomial.map_mul, derivative_map]
  have nz : (a.map f * e.map f).derivative ≠ 0 := by
    rw [diff]
    exact (Polynomial.map_ne_zero_iff f.injective).mpr df
  have h := even_root_mass_le_derivative (a.map f) (e.map f) a₀ e₀ nz sites
  rw [diff, natDegree_map_eq_of_injective f.injective] at h
  have w := A.second_ratio_derivative_cap_tight_6418 B j a e gd ed
  have q :
      4 * ((2 ^ j : ℕ) : ℤ) * ((a * e).derivative.natDegree : ℤ) ≤
        4 * (B.den.natDegree : ℤ) + (alphaY (C A.eta) B.num B.den).natDegree := by
    exact_mod_cast (show 4 * (2 ^ j) * (a * e).derivative.natDegree ≤
        4 * B.den.natDegree + (alphaY (C A.eta) B.num B.den).natDegree by
      rwa [Nat.mul_assoc])
  exact (mul_le_mul_of_nonneg_left h (by positivity)).trans q

end NativeAlphaData

/-! ### Part 2: Local Site Cuts (`lossEven6418` and `lossHasse6418`) -/

def TerminalSiteKind.lossEvenBonus6418 : TerminalSiteKind → ℤ
  | .three => -30
  | .one => 16
  | .zero => 16
  | _ => 0

def TerminalSiteKind.lossHasseBonus6418 : TerminalSiteKind → ℤ
  | .three => -149
  | .one => 150
  | .zero => 182
  | _ => 0

private theorem hep_of_h6418 (n : TerminalPointNumbers) :
    2 * n.halfPole - n.effectivePole = 0 ∨ 2 * n.halfPole - n.effectivePole = 1 := by
  dsimp only [TerminalPointNumbers.halfPole]; omega

private theorem hcr_of_h6418 {k : TerminalSiteKind} {n : TerminalPointNumbers}
    (data : TerminalPointRows k n) :
    (n.crossPolynomial = n.firstNumerator + n.secondDenominator ∧
      n.firstNumerator + n.secondDenominator ≤ n.secondNumerator + n.firstDenominator) ∨
    (n.crossPolynomial = n.secondNumerator + n.firstDenominator ∧
      n.secondNumerator + n.firstDenominator ≤ n.firstNumerator + n.secondDenominator) ∨
    (n.firstNumerator + n.secondDenominator = n.secondNumerator + n.firstDenominator ∧
      n.firstNumerator + n.secondDenominator ≤ n.crossPolynomial) := by
  have h1 := data.cross_low; have h2 := data.cross_upper_first; have h3 := data.cross_upper_second; omega

private theorem hsc_of_h6418 {k : TerminalSiteKind} {n : TerminalPointNumbers}
    (data : TerminalPointRows k n) :
    (2 * n.effectivePole ≤ n.wronskianOrder ∧ n.shiftedLoss ≤ 2 * k.lowAllowance) ∨
    (n.wronskianOrder ≤ 2 * n.effectivePole ∧
      n.shiftedLoss ≤ 2 * n.effectivePole - n.wronskianOrder + 2 * k.lowAllowance) := by
  have h := data.shift_cap
  rcases le_total (2 * n.effectivePole) n.wronskianOrder with hle | hle
  · left; exact ⟨hle, by rw [max_eq_left (by omega)] at h; omega⟩
  · right; exact ⟨hle, by rw [max_eq_right (by omega)] at h; omega⟩

private theorem hpe_of_h6418 {k : TerminalSiteKind} {n : TerminalPointNumbers}
    (data : TerminalPointRows k n) :
    (n.halfPole ≤ n.wronskianOrder - n.effectivePole ∧
      n.halfPole - k.lowAllowance ≤ n.leading + 2 * n.firstDirection) ∨
    n.wronskianOrder - n.effectivePole - k.lowAllowance - n.leading = 2 * n.firstDirection := by
  by_cases h : n.halfPole > n.wronskianOrder - n.effectivePole
  · exact Or.inr (data.polar_exact h)
  · left
    have hle : n.halfPole ≤ n.wronskianOrder - n.effectivePole := le_of_not_gt h
    have hp := data.polar_lower; rw [min_eq_left hle] at hp; exact ⟨hle, hp⟩

private theorem hpb_of_h6418 {k : TerminalSiteKind} {n : TerminalPointNumbers} :
    let rem := n.wronskianOrder - n.halfPole - n.middle - k.lowAllowance
    (rem ≤ 0 ∧ n.middlePayment k.lowAllowance = 0) ∨
    (0 ≤ rem ∧ 2 * n.middlePayment k.lowAllowance - rem = 0) ∨
    (0 ≤ rem ∧ 2 * n.middlePayment k.lowAllowance - rem = 1) := by
  dsimp only [TerminalPointNumbers.middlePayment]
  set rem := n.wronskianOrder - n.halfPole - n.middle - k.lowAllowance
  rcases le_total rem 0 with hle | hle
  · left; exact ⟨hle, by rw [max_eq_left hle]; decide⟩
  · right; rw [max_eq_right hle]; omega

private theorem horigY_of_h6418 {k : TerminalSiteKind} {n : TerminalPointNumbers}
    (data : TerminalPointRows k n) (hk : k.isNode = 1) :
    (n.firstNumerator = 0 ∧ n.initialSource = 0) ∨ (1 ≤ n.firstNumerator ∧ n.initialSource = 1) := by
  have hy := data.originY hk; have hg := data.first_numerator_nonneg
  by_cases h : 0 < n.firstNumerator
  · right; rw [ite_eq_left h] at hy; exact ⟨by omega, hy⟩
  · left; rw [ite_eq_right h] at hy; exact ⟨by omega, hy⟩


private theorem lossEven6418_exterior_int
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
    10 * (g1 - R) ≤ 3 * k + 25 * x + 8 * zz + 3 * chg + (0) := by
  suffices hgoal : 10 * (g1 - R) - (3 * k + 25 * x + 8 * zz + 3 * chg) ≤ (0) by linarith only [hgoal]
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
  · have he2_lo : (0 : ℤ) ≤ e2 := by clear * - ho hsf hzz; omega
    rcases hrg with hrg | hrg
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hchg, hdl, he2_lo, hep0, hloss, hm, ho, hpeq, hsc2, hsf, hwp]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hchg, hdl, he2_lo, hep0, hloss, hmcap, ho, hp, hpeq, hsc2, hsf, hwp]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, ha, hcf, hchg, hdl, hep0, hg1, hloss, hm, hmcap, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr]
          · linarith only [hDeq, hcf, hchg, hdl, he2_lo, hep0, hg1, hh, hloss, hmcap, hmp, ho, hpb2, hpeq, hsc2, hsf, hwp, hwr]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hP, hcf, hchg, hdl, hep0, hg1, hh, hloss, hmp, ho, hpb2, hpb_pos, hpeq, hsc2, hsf, hwp, hwr]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hchg, hdl, he2_lo, hep0, hloss, hm, ho, hpeq, hsc2, hsf, hwp]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hP, hcf, hchg, hdl, hep0, hloss, hmcap, ho, hp, hpeq, hsc2, hsf, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hcf, hchg, hdl, he2_lo, hep0, hg1, hloss, hmcap, hmp, ho, hpb2, hpeq, hsc2, hsf, hwp, hwr]
          · linarith only [hDeq, hcf, hchg, hdl, he2_lo, hep0, hg1, hh, hloss, hmcap, hmp, ho, hpb2, hpeq, hsc2, hsf, hwp, hwr]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hcf, hchg, hdl, he2_lo, hep0, hg1, hh, hloss, hmp, ho, hpb2, hpb_pos, hpeq, hsc2, hsf, hwp, hwr]
  · have he2_lo : (0 : ℤ) ≤ e2 := by clear * - ho hsf hzz; omega
    rcases hrg with hrg | hrg
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hchg, hdl, he2_lo, hep0, hloss, hm, hpeq, hsc2, hsf, hwp, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hchg, hdl, he2_lo, hep0, hg, hloss, hp, hpeq, hsc2, hsf, hwp, hwr, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hP, hcf, hchg, hdl, he2_lo, hep0, hg, hg1, hmp, hpb2, hsc1, hsf, hwr, hzz]
          · linarith only [hDeq, hcf, hchg, hdl, he2_lo, hep0, hff, hg, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hyy0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hP, hcf, hchg, hdl, he2_lo, hep0, hg1, hh, hloss, hmp, hpb2, hpb_pos, hpeq, hsc2, hsf, hwr, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hchg, hdl, he2_lo, hep0, hloss, hm, hpeq, hsc2, hsf, hwp, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hP, hcf, hchg, hdl, he2_lo, hep0, hg, hloss, hp, hpeq, hsc2, hsf, hwr, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hcf, hchg, hdl, he2_lo, hep0, hg, hg1, hmp, hpb2, hsc1, hsf, hwp, hwr, hzz]
          · linarith only [hDeq, hcf, hchg, hdl, he2_lo, hep0, hff, hg, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hyy0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hcf, hchg, hdl, he2_lo, hep0, hg1, hh, hloss, hmp, hpb2, hpb_pos, hpeq, hsc2, hsf, hwp, hwr, hzz]
  · have he2_lo : (0 : ℤ) ≤ e2 := by clear * - ho hsf hzz; omega
    rcases hrg with hrg | hrg
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hchg, hdl, he2_lo, hep0, hloss, hm, hpeq, hsc2, hsf, hwp, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hchgLo, hdl, he2_lo, hep0, hg1, hloss, hmcap, ho, hp, hpeq, hsc2, hsf, hwp]
        · linarith only [hDeq, hH, hSeq, hVeq, ha, hchgLo, hdeq, hdl, hep0, hg1, hloss, hmcap, hp, hpeq, hratio, hrg, hsc2, hsf, hzd0, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hdeq, he2_lo, hg1, hloss, hpeq, hratio, hrg, hsc2, hsf, hwp, hzd0, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchgLo, hdeq, hdl, hep0, hg1, hloss, ho, hp, hpeq, hratio, hrg, hsc2, hsf, hzd0, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hSeq, hVeq, ha, hcf, hchgLo, hdeq, hg1, hloss, hmcap, hmp, hp, hpb2, hpeq, hratio, hrg, hsc2, hsf, hwr, hzd0, hzz]
          · linarith only [hDeq, hSeq, hVeq, ha, hcf, hchgLo, hdeq, hep0, hg1, hh, hloss, hmcap, hmp, hp, hpb2, hpeq, hratio, hrg, hsc2, hsf, hwr, hzd0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hSeq, hVeq, hcf, hchgLo, hcr1, hdeq, hep0, hg1, hh, hloss, hmp, hpb2, hpb_pos, hpeq, hratio, hrg, hsc2, hsf, hwr, hzd0]
            · linarith only [hDeq, hH, hchg, hcr1, hcr2, hdl, he2_lo, hep0, hff, hg1, hh, hp, hpb2, hpb_pos, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, ho, hp, hpb2, hpb_pos, hsf, hwr, hyd, hyy1, hzd0, hzz]
  · have he2_lo : (0 : ℤ) ≤ e2 := by clear * - ho hsf hzz; omega
    rcases hrg with hrg | hrg
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hchgLo, hdl, hep0, hg1, hloss, hm, ho, hpeq, hsc2, hsf, hwp, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hH, hchgLo, hdl, hep0, hg, hg1, hloss, ho, hp, hpeq, hsc2, hsf, hwp, hwr, hzz]
        · linarith only [hDeq, hH, hSeq, hVeq, ha, hchgLo, hdeq, hdl, hep0, hg1, hloss, hmcap, hp, hpeq, hratio, hrg, hsc2, hsf, hzd0, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hdeq, he2_lo, hg1, hloss, hpeq, hratio, hrg, hsc2, hsf, hwp, hzd0, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hdeq, hdl, he2_lo, hep0, hg1, hloss, ho, hp, hpeq, hratio, hrg, hsc2, hsf, hwp, hzd0]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, ha, hcf, hchgLo, hdl, hep0, hg1, hloss, hmcap, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
          · linarith only [hDeq, hH, ha, hcf, hchgLo, hdl, he2_lo, hep0, hff, hg1, hh, hloss, hmcap, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hyy0]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hH, hcf, hchgLo, hdl, he2_lo, hep0, hff, hg1, hh, hloss, hmp, ho, hp, hpb2, hpb_pos, hpeq, hsc2, hsf, hwr, hyy0]

private theorem lossEven6418_high_int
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
    10 * (g1 - R) ≤ 3 * k + 25 * x + 8 * zz + 3 * chg + (0) := by
  suffices hgoal : 10 * (g1 - R) - (3 * k + 25 * x + 8 * zz + 3 * chg) ≤ (0) by linarith only [hgoal]
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
  · have he2_lo : (0 : ℤ) ≤ e2 := by clear * - ho hsf hzz; omega
    rcases hrg with hrg | hrg
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hSeq, ha, hchg, he2_lo, hloss, hpeq, hres, hsc2, hsf, hwp, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hP, hSeq, ha, hcf, hchg, hep0, hg1, hloss, ho, hp, hpeq, hpl, hres, hsc2, hsf, hzz]
        · linarith only [hDeq, hSeq, ha, hchg, hdl, he2_lo, hep0, hg1, hmcap, hp, hres, hwp, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hSeq, ha, hchg, he2_lo, hloss, ho, hpeq, hres, hsc2, hsf, hwp]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hP, hSeq, ha, hcf, hchg, hep0, hg1, hloss, ho, hp, hpeq, hpl, hres, hsc2, hsf, hzz]
        · linarith only [hDeq, hSeq, ha, hchg, hdl, he2_lo, hep0, hg1, hmcap, hp, hres, hwp, hzz]
  · have he2_lo : (0 : ℤ) ≤ e2 := by clear * - ho hsf hzz; omega
    rcases hrg with hrg | hrg
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hSeq, ha, hchgLo, he2_lo, hg1, hloss, hpeq, hres, hsc2, hsf, hwp, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hP, hcf, hchgLo, hdl, he2_lo, hep0, hg, hg1, hloss, hp, hpeq, hsc2, hsf, hwr, hzz]
        · linarith only [hDeq, hH, hSeq, hVeq, ha, hchgLo, hdeq, hdl, hep0, hg1, hloss, hp, hpeq, hratio, hres, hrg, hsc2, hsf, hzd0, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hdeq, he2_lo, hg1, hloss, hpeq, hratio, hrg, hsc2, hsf, hwp, hzd0, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hH, hP, hSeq, hVeq, ha, hcf, hchgLo, hdeq, he2_lo, hep0, hg1, hloss, hp, hpeq, hpl, hratio, hrg, hsc2, hsf, hzd0, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hSeq, hVeq, ha, hcf, hchgLo, hdeq, hg1, hloss, hmcap, hmp, hp, hpb2, hpeq, hratio, hrg, hsc2, hsf, hwr, hzd0, hzz]
          · linarith only [hDeq, hSeq, hVeq, ha, hcf, hchgLo, hdeq, he2_lo, hep0, hff, hg1, hloss, hmp, hp, hpb1, hpb2, hpeq, hratio, hrg, hsc2, hsf, hwr, hyy0, hzd0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hSeq, hVeq, ha, hcf, hchgLo, hdeq, he2_lo, hep0, hff, hg1, hloss, hmp, hp, hpb2, hpb_pos, hpeq, hratio, hrg, hsc2, hsf, hwr, hyy0, hzd0, hzz]
  · have he2_lo : (0 : ℤ) ≤ e2 := by clear * - ho hsf hzz; omega
    rcases hrg with hrg | hrg
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hP, hSeq, ha, hcf, hchgLo, he2_lo, hg1, hloss, hpeq, hres, hsc2, hsf, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hH, hP, hcf, hchgLo, hdl, he2_lo, hep0, hg, hg1, hloss, hp, hpeq, hsc2, hsf, hwr, hzz]
        · linarith only [hDeq, hH, hSeq, hVeq, ha, hchgLo, hdeq, hdl, hep0, hg1, hloss, hp, hpeq, hratio, hres, hrg, hsc2, hsf, hzd0, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hdeq, he2_lo, hg1, hloss, hpeq, hratio, hrg, hsc2, hsf, hwp, hzd0, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchgLo, hdeq, hdl, he2_lo, hep0, hg1, hloss, hp, hpeq, hratio, hrg, hsc2, hsf, hzd0, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hSeq, ha, hcf, hchgLo, hg1, hloss, hmcap, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzz]
          · linarith only [hDeq, hH, ha, hcf, hchgLo, hdl, he2_lo, hep0, hff, hg1, hloss, hmp, hp, hpb1, hpb2, hpeq, hsc2, hsf, hwr, hyy0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hH, ha, hcf, hchgLo, hdl, he2_lo, hep0, hff, hg1, hloss, hmp, hp, hpb2, hpb_pos, hpeq, hsc2, hsf, hwr, hyy0, hzz]

private theorem lossEven6418_exception_int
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
    10 * (g1 - R) ≤ 3 * k + 25 * x + 8 * zz + 3 * chg + (0) := by
  suffices hgoal : 10 * (g1 - R) - (3 * k + 25 * x + 8 * zz + 3 * chg) ≤ (0) by linarith only [hgoal]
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
        · linarith only [hDeq, hP, ha, hcf, hchg, hdl, hep0, hff, hh, hloss, hmcap, hp, hpeq, hsc2, hsf, hyy1, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, ha, hcf, hchg, hdl, hep0, hg1, hloss, hmcap, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
          · linarith only [hDeq, ha, hcf, hchg, hdl, hep0, hg1, hh, hloss, hmcap, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hcf, hchg, hdl, he2_lo, hep0, hff, hg1, hh, hloss, hmp, hp, hpb2, hpb_pos, hpeq, hsc2, hsf, hwp, hwr, hyy1]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hchg, hdl, he2_lo, hep0, hloss, hm, ho, hpeq, hsc2, hsf, hwp]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hP, ha, hcf, hchg, hdl, hep0, hff, hh, hloss, hmcap, hp, hpeq, hsc2, hsf, hyy1, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, ha, hcf, hchg, hdl, hep0, hg1, hloss, hmcap, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
          · linarith only [hDeq, ha, hcf, hchg, hdl, hep0, hg1, hh, hloss, hmcap, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hcf, hchg, hdl, he2_lo, hep0, hff, hg1, hh, hloss, hmp, hp, hpb2, hpb_pos, hpeq, hsc2, hsf, hwp, hwr, hyy1]
  · have he2_lo : (0 : ℤ) ≤ e2 := by clear * - ho hsf hzz; omega
    rcases hrg with hrg | hrg
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hchgLo, hdl, he2_lo, hep0, hg1, hloss, hm, hpeq, hsc2, hsf, hwp, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hP, hcf, hchgLo, hdl, he2_lo, hep0, hg, hg1, hloss, hp, hpeq, hsc2, hsf, hwr, hzz]
        · linarith only [hDeq, hH, hSeq, hVeq, ha, hchgLo, hdeq, hdl, hep0, hg1, hloss, hp, hpeq, hratio, hres, hrg, hsc2, hsf, hzd0, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hdeq, he2_lo, hg1, hloss, hpeq, hratio, hrg, hsc2, hsf, hwp, hzd0, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchgLo, hdeq, hdl, he2_lo, hep0, hg1, hloss, hp, hpeq, hratio, hrg, hsc2, hsf, hzd0, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hSeq, hVeq, ha, hcf, hchgLo, hdeq, hg1, hloss, hmcap, hmp, hp, hpb2, hpeq, hratio, hrg, hsc2, hsf, hwr, hzd0, hzz]
          · linarith only [hDeq, hSeq, hVeq, hcf, hchgLo, hdeq, he2_lo, hep0, hff, hg1, hh, hloss, hmcap, hmp, hp, hpb2, hpeq, hratio, hrg, hsc2, hsf, hwr, hyy0, hzd0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hSeq, hVeq, hcf, hchgLo, hdeq, he2_lo, hep0, hff, hg1, hh, hloss, hmp, hp, hpb2, hpb_pos, hpeq, hratio, hrg, hsc2, hsf, hwr, hyy0, hzd0, hzz]
  · have he2_lo : (0 : ℤ) ≤ e2 := by clear * - ho hsf hzz; omega
    rcases hrg with hrg | hrg
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hP, hcf, hchgLo, hdl, he2_lo, hep0, hg1, hloss, hm, hpeq, hsc2, hsf, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hH, hchgLo, hdl, he2_lo, hep0, hg, hg1, hloss, hp, hpeq, hsc2, hsf, hwp, hwr, hzz]
        · linarith only [hDeq, hH, hSeq, hVeq, ha, hchgLo, hdeq, hdl, hep0, hg1, hloss, hp, hpeq, hratio, hres, hrg, hsc2, hsf, hzd0, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hdeq, he2_lo, hg1, hloss, hpeq, hratio, hrg, hsc2, hsf, hwp, hzd0, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hdeq, hdl, he2_lo, hep0, hg1, hloss, hp, hpeq, hratio, hrg, hsc2, hsf, hwp, hzd0, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hSeq, ha, hcf, hchgLo, hg1, hloss, hmcap, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzz]
          · linarith only [hDeq, hH, hSeq, hcf, hchgLo, hdl, he2_lo, hep0, hff, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hyy0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hH, hcf, hchgLo, hdl, he2_lo, hep0, hff, hg1, hh, hloss, hmp, hp, hpb2, hpb_pos, hpeq, hsc2, hsf, hwr, hyy0, hzz]

private theorem lossEven6418_three_int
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
    10 * (g1 - R) ≤ 3 * k + 25 * x + 8 * zz + 3 * chg + (-30) := by
  suffices hgoal : 10 * (g1 - R) - (3 * k + 25 * x + 8 * zz + 3 * chg) ≤ (-30) by linarith only [hgoal]
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
  · have he2_lo : (0 : ℤ) ≤ e2 := by clear * - ho hsf hzz; omega
    rcases hrg with hrg | hrg
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hSeq, ha, hchg, hcr1, hep0, hg1, hm, hmcap, hpl, hres, hsf, hwr, hzd, hzz]
            · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
              · linarith only [hDeq, hSeq, ha, hchg, hcr1, hep0, hm, hmcap, hoy1, hpl, hres, hsf, hwp, hwr, hyd, hzz]
              · rcases hep with hep_eq | hep_eq
                · linarith only [hDeq, hSeq, ha, hcf, hchg, hep_eq, hff, hg1, hmp, hoy1, hoy2, hpb1, hpb2, hres, hsc1, hsf, hwp, hwr, hzz]
                · clear * - hDeq hH hP hSeq hVeq ha hcf hchg hchgLo hcr1 hcr2 hdeq hdl he2_lo hep0 hep1 hep_eq hff hg hg1 hg1_0 hh hloss hm hmcap hmp ho hoy1 hoy2 hp hpb1 hpb2 hpeq hpl hratio hres hrg hsc1 hsc2 hsf hwp hwr hyd hyy0 hyy1 hzd hzz
                  omega
            · linarith only [hDeq, hSeq, ha, hchg, hcr2, hep0, hg1, hm, hmcap, hpl, hres, hsf, hwr, hzd, hzz]
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hSeq, ha, hchg, hcr1, hep0, hg1, hm, hmcap, hpl, hres, hsf, hwr, hzd, hzz]
            · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
              · linarith only [ha, hep0, hff, hm, hmcap, hoy1, hoy2, hpb1, hwr]
              · rcases hep with hep_eq | hep_eq
                · clear * - hDeq hH hP hSeq hVeq ha hcf hchg hchgLo hcr1 hcr2 hdeq hdl he2_lo hep0 hep1 hep_eq hff hg hg1 hg1_0 hh hloss hm hmcap hmp ho hoy1 hoy2 hp hpb1 hpb2 hpeq hpl hratio hres hrg hsc1 hsc2 hsf hwp hwr hyd hyy0 hyy1 hzd hzz
                  omega
                · clear * - hDeq hH hP hSeq hVeq ha hcf hchg hchgLo hcr1 hcr2 hdeq hdl he2_lo hep0 hep1 hep_eq hff hg hg1 hg1_0 hh hloss hm hmcap hmp ho hoy1 hoy2 hp hpb1 hpb2 hpeq hpl hratio hres hrg hsc1 hsc2 hsf hwp hwr hyd hyy0 hyy1 hzd hzz
                  omega
            · linarith only [hDeq, hSeq, ha, hchg, hcr2, hep0, hg1, hm, hmcap, hpl, hres, hsf, hwr, hzd, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hSeq, ha, hchg, hcr1, hep0, hg1, hh, hm, hpb2, hpb_pos, hpl, hres, hsf, hwr, hzd, hzz]
            · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
              · linarith only [ha, hep0, hff, hm, hmcap, hoy1, hoy2, hpb2, hpb_pos, hwr]
              · rcases hep with hep_eq | hep_eq
                · clear * - hDeq hH hP hSeq hVeq ha hcf hchg hchgLo hcr1 hcr2 hdeq hdl he2_lo hep0 hep1 hep_eq hff hg hg1 hg1_0 hh hloss hm hmcap hmp ho hoy1 hoy2 hp hpb1 hpb2 hpb_pos hpeq hpl hratio hres hrg hsc1 hsc2 hsf hwp hwr hyd hyy0 hyy1 hzd hzz
                  omega
                · clear * - hDeq hH hP hSeq hVeq ha hcf hchg hchgLo hcr1 hcr2 hdeq hdl he2_lo hep0 hep1 hep_eq hff hg hg1 hg1_0 hh hloss hm hmcap hmp ho hoy1 hoy2 hp hpb1 hpb2 hpb_pos hpeq hpl hratio hres hrg hsc1 hsc2 hsf hwp hwr hyd hyy0 hyy1 hzd hzz
                  omega
            · linarith only [hDeq, hSeq, ha, hchg, hcr2, hep0, hg1, hh, hm, hpb2, hpb_pos, hpl, hres, hsf, hwr, hzd, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hSeq, ha, hchg, hcr1, hg1, hm, hmcap, hp, hres, hsf, hwr, hzd, hzz]
            · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
              · linarith only [hDeq, hSeq, ha, hchg, hcr1, hm, hmcap, hoy1, hp, hres, hsf, hwp, hwr, hyd, hzz]
              · rcases hep with hep_eq | hep_eq
                · linarith only [hDeq, hSeq, ha, hcf, hchg, hcr1, hep_eq, hff, hg1, hmp, hoy1, hp, hpb1, hpb2, hres, hsf, hwr, hyd, hyy1, hzz]
                · clear * - hDeq hH hP hSeq hVeq ha hcf hchg hchgLo hcr1 hcr2 hdeq hdl he2_lo hep0 hep1 hep_eq hff hg hg1 hg1_0 hh hloss hm hmcap hmp ho hoy1 hoy2 hp hpb1 hpb2 hpeq hratio hres hrg hsc1 hsc2 hsf hwp hwr hyd hyy0 hyy1 hzd hzz
                  omega
            · linarith only [hDeq, hSeq, ha, hchg, hcr2, hg1, hm, hmcap, hp, hres, hsf, hwr, hzd, hzz]
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hSeq, ha, hchg, hcr1, hg1, hm, hmcap, hp, hres, hsf, hwr, hzd, hzz]
            · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
              · linarith only [ha, hep0, hff, hm, hmcap, hoy1, hoy2, hpb1, hwr]
              · rcases hep with hep_eq | hep_eq
                · clear * - hDeq hH hP hSeq hVeq ha hcf hchg hchgLo hcr1 hcr2 hdeq hdl he2_lo hep0 hep1 hep_eq hff hg hg1 hg1_0 hh hloss hm hmcap hmp ho hoy1 hoy2 hp hpb1 hpb2 hpeq hratio hres hrg hsc1 hsc2 hsf hwp hwr hyd hyy0 hyy1 hzd hzz
                  omega
                · clear * - hDeq hH hP hSeq hVeq ha hcf hchg hchgLo hcr1 hcr2 hdeq hdl he2_lo hep0 hep1 hep_eq hff hg hg1 hg1_0 hh hloss hm hmcap hmp ho hoy1 hoy2 hp hpb1 hpb2 hpeq hratio hres hrg hsc1 hsc2 hsf hwp hwr hyd hyy0 hyy1 hzd hzz
                  omega
            · linarith only [hDeq, hSeq, ha, hchg, hcr2, hg1, hm, hmcap, hp, hres, hsf, hwr, hzd, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hSeq, ha, hchg, hcr1, hep0, hg1, hh, hm, hp, hpb2, hpb_pos, hres, hsf, hwr, hzd, hzz]
            · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
              · linarith only [ha, hep0, hff, hm, hmcap, hoy1, hoy2, hpb2, hpb_pos, hwr]
              · rcases hep with hep_eq | hep_eq
                · clear * - hDeq hH hP hSeq hVeq ha hcf hchg hchgLo hcr1 hcr2 hdeq hdl he2_lo hep0 hep1 hep_eq hff hg hg1 hg1_0 hh hloss hm hmcap hmp ho hoy1 hoy2 hp hpb1 hpb2 hpb_pos hpeq hratio hres hrg hsc1 hsc2 hsf hwp hwr hyd hyy0 hyy1 hzd hzz
                  omega
                · clear * - hDeq hH hP hSeq hVeq ha hcf hchg hchgLo hcr1 hcr2 hdeq hdl he2_lo hep0 hep1 hep_eq hff hg hg1 hg1_0 hh hloss hm hmcap hmp ho hoy1 hoy2 hp hpb1 hpb2 hpb_pos hpeq hratio hres hrg hsc1 hsc2 hsf hwp hwr hyd hyy0 hyy1 hzd hzz
                  omega
            · linarith only [hDeq, hSeq, ha, hchg, hcr2, hep0, hg1, hh, hm, hp, hpb2, hpb_pos, hres, hsf, hwr, hzd, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hSeq, ha, hchg, hcr1, hep0, hg1, hmcap, hpl, hres, hsc1, hsf, hwr, hzd, hzz]
            · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
              · linarith only [hDeq, hSeq, ha, hchg, hcr1, hep0, hmcap, hoy1, hpl, hres, hsc1, hsf, hwp, hwr, hyd, hzz]
              · rcases hep with hep_eq | hep_eq
                · clear * - hDeq hH hP hSeq hVeq ha hcf hchg hchgLo hcr1 hcr2 hdeq hdl he2_lo hep0 hep1 hep_eq hff hg hg1 hg1_0 hh hloss hm hmcap hmp ho hoy1 hoy2 hp hpb1 hpb2 hpeq hpl hratio hres hrg hsc1 hsc2 hsf hwp hwr hyd hyy0 hyy1 hzd hzz
                  omega
                · clear * - hDeq hH hP hSeq hVeq ha hcf hchg hchgLo hcr1 hcr2 hdeq hdl he2_lo hep0 hep1 hep_eq hff hg hg1 hg1_0 hh hloss hm hmcap hmp ho hoy1 hoy2 hp hpb1 hpb2 hpeq hpl hratio hres hrg hsc1 hsc2 hsf hwp hwr hyd hyy0 hyy1 hzd hzz
                  omega
            · linarith only [hDeq, hSeq, ha, hchg, hcr2, hep0, hg1, hmcap, hpl, hres, hsc1, hsf, hwr, hzd, hzz]
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hSeq, ha, hchg, hcr1, hep0, hg1, hmcap, hpl, hres, hsc1, hsf, hwr, hzd, hzz]
            · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
              · linarith only [ha, hep0, hff, hmcap, hoy1, hoy2, hpb1, hsc1, hwr]
              · rcases hep with hep_eq | hep_eq
                · clear * - hDeq hH hP hSeq hVeq ha hcf hchg hchgLo hcr1 hcr2 hdeq hdl he2_lo hep0 hep1 hep_eq hff hg hg1 hg1_0 hh hloss hm hmcap hmp ho hoy1 hoy2 hp hpb1 hpb2 hpeq hpl hratio hres hrg hsc1 hsc2 hsf hwp hwr hyd hyy0 hyy1 hzd hzz
                  omega
                · clear * - hDeq hH hP hSeq hVeq ha hcf hchg hchgLo hcr1 hcr2 hdeq hdl he2_lo hep0 hep1 hep_eq hff hg hg1 hg1_0 hh hloss hm hmcap hmp ho hoy1 hoy2 hp hpb1 hpb2 hpeq hpl hratio hres hrg hsc1 hsc2 hsf hwp hwr hyd hyy0 hyy1 hzd hzz
                  omega
            · linarith only [hDeq, hSeq, ha, hchg, hcr2, hep0, hg1, hmcap, hpl, hres, hsc1, hsf, hwr, hzd, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hSeq, ha, hchg, hcr1, hep0, hg1, hh, hpb2, hpb_pos, hpl, hres, hsc1, hsf, hwr, hzd, hzz]
            · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
              · linarith only [ha, hep0, hff, hmcap, hoy1, hoy2, hpb2, hpb_pos, hsc1, hwr]
              · rcases hep with hep_eq | hep_eq
                · clear * - hDeq hH hP hSeq hVeq ha hcf hchg hchgLo hcr1 hcr2 hdeq hdl he2_lo hep0 hep1 hep_eq hff hg hg1 hg1_0 hh hloss hm hmcap hmp ho hoy1 hoy2 hp hpb1 hpb2 hpb_pos hpeq hpl hratio hres hrg hsc1 hsc2 hsf hwp hwr hyd hyy0 hyy1 hzd hzz
                  omega
                · clear * - hDeq hH hP hSeq hVeq ha hcf hchg hchgLo hcr1 hcr2 hdeq hdl he2_lo hep0 hep1 hep_eq hff hg hg1 hg1_0 hh hloss hm hmcap hmp ho hoy1 hoy2 hp hpb1 hpb2 hpb_pos hpeq hpl hratio hres hrg hsc1 hsc2 hsf hwp hwr hyd hyy0 hyy1 hzd hzz
                  omega
            · linarith only [hDeq, hSeq, ha, hchg, hcr2, hep0, hg1, hh, hpb2, hpb_pos, hpl, hres, hsc1, hsf, hwr, hzd, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hSeq, ha, hchg, hcr1, hg1, hmcap, hp, hres, hsc1, hsf, hwr, hzd, hzz]
            · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
              · linarith only [hDeq, hSeq, ha, hchg, hg1, hmcap, hoy1, hp, hres, hsc1, hsf, hwp, hwr, hzz]
              · linarith only [hDeq, hSeq, ha, hcf, hchg, hff, hg1, hh, hmp, hoy1, hp, hpb2, hres, hsc1, hsf, hwr, hyy1, hzz]
            · linarith only [hDeq, hSeq, ha, hchg, hcr2, hg1, hmcap, hp, hres, hsc1, hsf, hwr, hzd, hzz]
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hSeq, ha, hchg, hcr1, hg1, hmcap, hp, hres, hsc1, hsf, hwr, hzd, hzz]
            · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
              · linarith only [ha, hep0, hff, hmcap, hoy1, hoy2, hpb1, hsc1, hwr]
              · rcases hep with hep_eq | hep_eq
                · clear * - hDeq hH hP hSeq hVeq ha hcf hchg hchgLo hcr1 hcr2 hdeq hdl he2_lo hep0 hep1 hep_eq hff hg hg1 hg1_0 hh hloss hm hmcap hmp ho hoy1 hoy2 hp hpb1 hpb2 hpeq hratio hres hrg hsc1 hsc2 hsf hwp hwr hyd hyy0 hyy1 hzd hzz
                  omega
                · linarith only [hDeq, hSeq, ha, hcf, hchg, hep_eq, hg1, hh, hmp, hp, hpb1, hpb2, hres, hsc1, hsf, hwr, hzz]
            · linarith only [hDeq, hSeq, ha, hchg, hcr2, hg1, hmcap, hp, hres, hsc1, hsf, hwr, hzd, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hSeq, ha, hchg, hcr1, hep0, hg1, hh, hp, hpb2, hpb_pos, hres, hsc1, hsf, hwr, hzd, hzz]
            · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
              · linarith only [ha, hep0, hff, hmcap, hoy1, hoy2, hpb2, hpb_pos, hsc1, hwr]
              · rcases hep with hep_eq | hep_eq
                · clear * - hDeq hH hP hSeq hVeq ha hcf hchg hchgLo hcr1 hcr2 hdeq hdl he2_lo hep0 hep1 hep_eq hff hg hg1 hg1_0 hh hloss hm hmcap hmp ho hoy1 hoy2 hp hpb1 hpb2 hpb_pos hpeq hratio hres hrg hsc1 hsc2 hsf hwp hwr hyd hyy0 hyy1 hzd hzz
                  omega
                · clear * - hDeq hH hP hSeq hVeq ha hcf hchg hchgLo hcr1 hcr2 hdeq hdl he2_lo hep0 hep1 hep_eq hff hg hg1 hg1_0 hh hloss hm hmcap hmp ho hoy1 hoy2 hp hpb1 hpb2 hpb_pos hpeq hratio hres hrg hsc1 hsc2 hsf hwp hwr hyd hyy0 hyy1 hzd hzz
                  omega
            · linarith only [hDeq, hSeq, ha, hchg, hcr2, hep0, hg1, hh, hp, hpb2, hpb_pos, hres, hsc1, hsf, hwr, hzd, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hcr1, hdeq, hep0, hg1, hm, hmcap, hpl, hratio, hrg, hsf, hwr, hzd, hzz]
            · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
              · linarith only [hDeq, hSeq, ha, hchg, hcr1, hep0, hm, hmcap, hoy1, hpl, hres, hsf, hwp, hwr, hyd, hzz]
              · rcases hep with hep_eq | hep_eq
                · linarith only [hDeq, hSeq, ha, hcf, hchg, hep_eq, hff, hg1, hmp, hoy1, hpb1, hpb2, hres, hsc1, hsf, hwp, hwr, hyy1, hzz]
                · clear * - hDeq hH hP hSeq hVeq ha hcf hchg hchgLo hcr1 hcr2 hdeq hdl he2_lo hep0 hep1 hep_eq hff hg hg1 hg1_0 hh hloss hm hmcap hmp ho hoy1 hoy2 hp hpb1 hpb2 hpeq hpl hratio hres hrg hsc1 hsc2 hsf hwp hwr hyd hyy0 hyy1 hzd hzz
                  omega
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hcr2, hdeq, hep0, hg1, hm, hmcap, hpl, hratio, hrg, hsf, hwr, hzd, hzz]
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hcr1, hdeq, hep0, hg1, hm, hmcap, hpl, hratio, hrg, hsf, hwr, hzd, hzz]
            · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
              · linarith only [ha, hep0, hff, hm, hmcap, hoy1, hoy2, hpb1, hwr]
              · rcases hep with hep_eq | hep_eq
                · clear * - hDeq hH hP hSeq hVeq ha hcf hchg hchgLo hcr1 hcr2 hdeq hdl he2_lo hep0 hep1 hep_eq hff hg hg1 hg1_0 hh hloss hm hmcap hmp ho hoy1 hoy2 hp hpb1 hpb2 hpeq hpl hratio hres hrg hsc1 hsc2 hsf hwp hwr hyd hyy0 hyy1 hzd hzz
                  omega
                · clear * - hDeq hH hP hSeq hVeq ha hcf hchg hchgLo hcr1 hcr2 hdeq hdl he2_lo hep0 hep1 hep_eq hff hg hg1 hg1_0 hh hloss hm hmcap hmp ho hoy1 hoy2 hp hpb1 hpb2 hpeq hpl hratio hres hrg hsc1 hsc2 hsf hwp hwr hyd hyy0 hyy1 hzd hzz
                  omega
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hcr2, hdeq, hep0, hg1, hm, hmcap, hpl, hratio, hrg, hsf, hwr, hzd, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hcr1, hdeq, hep0, hg1, hh, hm, hpb2, hpb_pos, hpl, hratio, hrg, hsf, hwr, hzd, hzz]
            · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
              · linarith only [ha, hep0, hff, hm, hmcap, hoy1, hoy2, hpb2, hpb_pos, hwr]
              · rcases hep with hep_eq | hep_eq
                · clear * - hDeq hH hP hSeq hVeq ha hcf hchg hchgLo hcr1 hcr2 hdeq hdl he2_lo hep0 hep1 hep_eq hff hg hg1 hg1_0 hh hloss hm hmcap hmp ho hoy1 hoy2 hp hpb1 hpb2 hpb_pos hpeq hpl hratio hres hrg hsc1 hsc2 hsf hwp hwr hyd hyy0 hyy1 hzd hzz
                  omega
                · clear * - hDeq hH hP hSeq hVeq ha hcf hchg hchgLo hcr1 hcr2 hdeq hdl he2_lo hep0 hep1 hep_eq hff hg hg1 hg1_0 hh hloss hm hmcap hmp ho hoy1 hoy2 hp hpb1 hpb2 hpb_pos hpeq hpl hratio hres hrg hsc1 hsc2 hsf hwp hwr hyd hyy0 hyy1 hzd hzz
                  omega
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hcr2, hdeq, hep0, hg1, hh, hm, hpb2, hpb_pos, hpl, hratio, hrg, hsf, hwr, hzd, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hcr1, hdeq, hg1, hm, hmcap, hp, hratio, hrg, hsf, hwr, hzd, hzz]
            · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
              · linarith only [hDeq, hSeq, ha, hchg, hcr1, hm, hmcap, hoy1, hp, hres, hsf, hwp, hwr, hyd, hzz]
              · rcases hep with hep_eq | hep_eq
                · linarith only [hDeq, hSeq, ha, hcf, hchg, hcr1, hep_eq, hff, hg1, hmp, hoy1, hp, hpb1, hpb2, hres, hsf, hwr, hyd, hyy1, hzz]
                · clear * - hDeq hH hP hSeq hVeq ha hcf hchg hchgLo hcr1 hcr2 hdeq hdl he2_lo hep0 hep1 hep_eq hff hg hg1 hg1_0 hh hloss hm hmcap hmp ho hoy1 hoy2 hp hpb1 hpb2 hpeq hratio hres hrg hsc1 hsc2 hsf hwp hwr hyd hyy0 hyy1 hzd hzz
                  omega
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hcr2, hdeq, hg1, hm, hmcap, hp, hratio, hrg, hsf, hwr, hzd, hzz]
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hcr1, hdeq, hg1, hm, hmcap, hp, hratio, hrg, hsf, hwr, hzd, hzz]
            · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
              · linarith only [ha, hep0, hff, hm, hmcap, hoy1, hoy2, hpb1, hwr]
              · rcases hep with hep_eq | hep_eq
                · clear * - hDeq hH hP hSeq hVeq ha hcf hchg hchgLo hcr1 hcr2 hdeq hdl he2_lo hep0 hep1 hep_eq hff hg hg1 hg1_0 hh hloss hm hmcap hmp ho hoy1 hoy2 hp hpb1 hpb2 hpeq hratio hres hrg hsc1 hsc2 hsf hwp hwr hyd hyy0 hyy1 hzd hzz
                  omega
                · clear * - hDeq hH hP hSeq hVeq ha hcf hchg hchgLo hcr1 hcr2 hdeq hdl he2_lo hep0 hep1 hep_eq hff hg hg1 hg1_0 hh hloss hm hmcap hmp ho hoy1 hoy2 hp hpb1 hpb2 hpeq hratio hres hrg hsc1 hsc2 hsf hwp hwr hyd hyy0 hyy1 hzd hzz
                  omega
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hcr2, hdeq, hg1, hm, hmcap, hp, hratio, hrg, hsf, hwr, hzd, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hcr1, hdeq, hep0, hg1, hh, hm, hp, hpb2, hpb_pos, hratio, hrg, hsf, hwr, hzd, hzz]
            · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
              · linarith only [ha, hep0, hff, hm, hmcap, hoy1, hoy2, hpb2, hpb_pos, hwr]
              · rcases hep with hep_eq | hep_eq
                · clear * - hDeq hH hP hSeq hVeq ha hcf hchg hchgLo hcr1 hcr2 hdeq hdl he2_lo hep0 hep1 hep_eq hff hg hg1 hg1_0 hh hloss hm hmcap hmp ho hoy1 hoy2 hp hpb1 hpb2 hpb_pos hpeq hratio hres hrg hsc1 hsc2 hsf hwp hwr hyd hyy0 hyy1 hzd hzz
                  omega
                · clear * - hDeq hH hP hSeq hVeq ha hcf hchg hchgLo hcr1 hcr2 hdeq hdl he2_lo hep0 hep1 hep_eq hff hg hg1 hg1_0 hh hloss hm hmcap hmp ho hoy1 hoy2 hp hpb1 hpb2 hpb_pos hpeq hratio hres hrg hsc1 hsc2 hsf hwp hwr hyd hyy0 hyy1 hzd hzz
                  omega
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hcr2, hdeq, hep0, hg1, hh, hm, hp, hpb2, hpb_pos, hratio, hrg, hsf, hwr, hzd, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hcr1, hdeq, hep0, hg1, hmcap, hpl, hratio, hrg, hsc1, hsf, hwr, hzd, hzz]
            · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
              · linarith only [hDeq, hSeq, ha, hchg, hcr1, hep0, hmcap, hoy1, hpl, hres, hsc1, hsf, hwp, hwr, hyd, hzz]
              · rcases hep with hep_eq | hep_eq
                · clear * - hDeq hH hP hSeq hVeq ha hcf hchg hchgLo hcr1 hcr2 hdeq hdl he2_lo hep0 hep1 hep_eq hff hg hg1 hg1_0 hh hloss hm hmcap hmp ho hoy1 hoy2 hp hpb1 hpb2 hpeq hpl hratio hres hrg hsc1 hsc2 hsf hwp hwr hyd hyy0 hyy1 hzd hzz
                  omega
                · clear * - hDeq hH hP hSeq hVeq ha hcf hchg hchgLo hcr1 hcr2 hdeq hdl he2_lo hep0 hep1 hep_eq hff hg hg1 hg1_0 hh hloss hm hmcap hmp ho hoy1 hoy2 hp hpb1 hpb2 hpeq hpl hratio hres hrg hsc1 hsc2 hsf hwp hwr hyd hyy0 hyy1 hzd hzz
                  omega
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hcr2, hdeq, hep0, hg1, hmcap, hpl, hratio, hrg, hsc1, hsf, hwr, hzd, hzz]
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hcr1, hdeq, hep0, hg1, hmcap, hpl, hratio, hrg, hsc1, hsf, hwr, hzd, hzz]
            · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
              · linarith only [ha, hep0, hff, hmcap, hoy1, hoy2, hpb1, hsc1, hwr]
              · rcases hep with hep_eq | hep_eq
                · clear * - hDeq hH hP hSeq hVeq ha hcf hchg hchgLo hcr1 hcr2 hdeq hdl he2_lo hep0 hep1 hep_eq hff hg hg1 hg1_0 hh hloss hm hmcap hmp ho hoy1 hoy2 hp hpb1 hpb2 hpeq hpl hratio hres hrg hsc1 hsc2 hsf hwp hwr hyd hyy0 hyy1 hzd hzz
                  omega
                · clear * - hDeq hH hP hSeq hVeq ha hcf hchg hchgLo hcr1 hcr2 hdeq hdl he2_lo hep0 hep1 hep_eq hff hg hg1 hg1_0 hh hloss hm hmcap hmp ho hoy1 hoy2 hp hpb1 hpb2 hpeq hpl hratio hres hrg hsc1 hsc2 hsf hwp hwr hyd hyy0 hyy1 hzd hzz
                  omega
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hcr2, hdeq, hep0, hg1, hmcap, hpl, hratio, hrg, hsc1, hsf, hwr, hzd, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hcr1, hdeq, hep0, hg1, hh, hpb2, hpb_pos, hpl, hratio, hrg, hsc1, hsf, hwr, hzd, hzz]
            · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
              · linarith only [ha, hep0, hff, hmcap, hoy1, hoy2, hpb2, hpb_pos, hsc1, hwr]
              · rcases hep with hep_eq | hep_eq
                · clear * - hDeq hH hP hSeq hVeq ha hcf hchg hchgLo hcr1 hcr2 hdeq hdl he2_lo hep0 hep1 hep_eq hff hg hg1 hg1_0 hh hloss hm hmcap hmp ho hoy1 hoy2 hp hpb1 hpb2 hpb_pos hpeq hpl hratio hres hrg hsc1 hsc2 hsf hwp hwr hyd hyy0 hyy1 hzd hzz
                  omega
                · clear * - hDeq hH hP hSeq hVeq ha hcf hchg hchgLo hcr1 hcr2 hdeq hdl he2_lo hep0 hep1 hep_eq hff hg hg1 hg1_0 hh hloss hm hmcap hmp ho hoy1 hoy2 hp hpb1 hpb2 hpb_pos hpeq hpl hratio hres hrg hsc1 hsc2 hsf hwp hwr hyd hyy0 hyy1 hzd hzz
                  omega
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hcr2, hdeq, hep0, hg1, hh, hpb2, hpb_pos, hpl, hratio, hrg, hsc1, hsf, hwr, hzd, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hcr1, hdeq, hg1, hmcap, hp, hratio, hrg, hsc1, hsf, hwr, hzd, hzz]
            · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
              · linarith only [hDeq, hSeq, ha, hchg, hcr1, hmcap, hoy1, hp, hres, hsc1, hsf, hwp, hwr, hyd, hzz]
              · linarith only [hDeq, hSeq, ha, hcf, hchg, hff, hg1, hh, hmp, hoy1, hp, hpb2, hres, hsc1, hsf, hwr, hyy1, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hcr2, hdeq, hg1, hmcap, hp, hratio, hrg, hsc1, hsf, hwr, hzd, hzz]
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hcr1, hdeq, hg1, hmcap, hp, hratio, hrg, hsc1, hsf, hwr, hzd, hzz]
            · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
              · linarith only [ha, hep0, hff, hmcap, hoy1, hoy2, hpb1, hsc1, hwr]
              · rcases hep with hep_eq | hep_eq
                · clear * - hDeq hH hP hSeq hVeq ha hcf hchg hchgLo hcr1 hcr2 hdeq hdl he2_lo hep0 hep1 hep_eq hff hg hg1 hg1_0 hh hloss hm hmcap hmp ho hoy1 hoy2 hp hpb1 hpb2 hpeq hratio hres hrg hsc1 hsc2 hsf hwp hwr hyd hyy0 hyy1 hzd hzz
                  omega
                · linarith only [hDeq, hSeq, ha, hcf, hchg, hep_eq, hg1, hh, hmp, hp, hpb1, hpb2, hres, hsc1, hsf, hwr, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hcr2, hdeq, hg1, hmcap, hp, hratio, hrg, hsc1, hsf, hwr, hzd, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hcr1, hdeq, hep0, hg1, hh, hp, hpb2, hpb_pos, hratio, hrg, hsc1, hsf, hwr, hzd, hzz]
            · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
              · linarith only [ha, hep0, hff, hmcap, hoy1, hoy2, hpb2, hpb_pos, hsc1, hwr]
              · rcases hep with hep_eq | hep_eq
                · clear * - hDeq hH hP hSeq hVeq ha hcf hchg hchgLo hcr1 hcr2 hdeq hdl he2_lo hep0 hep1 hep_eq hff hg hg1 hg1_0 hh hloss hm hmcap hmp ho hoy1 hoy2 hp hpb1 hpb2 hpb_pos hpeq hratio hres hrg hsc1 hsc2 hsf hwp hwr hyd hyy0 hyy1 hzd hzz
                  omega
                · clear * - hDeq hH hP hSeq hVeq ha hcf hchg hchgLo hcr1 hcr2 hdeq hdl he2_lo hep0 hep1 hep_eq hff hg hg1 hg1_0 hh hloss hm hmcap hmp ho hoy1 hoy2 hp hpb1 hpb2 hpb_pos hpeq hratio hres hrg hsc1 hsc2 hsf hwp hwr hyd hyy0 hyy1 hzd hzz
                  omega
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hcr2, hdeq, hep0, hg1, hh, hp, hpb2, hpb_pos, hratio, hrg, hsc1, hsf, hwr, hzd, hzz]
  · have he2_lo : (0 : ℤ) ≤ e2 := by clear * - ho hsf hzz; omega
    rcases hrg with hrg | hrg
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
              · rcases hep with hep_eq | hep_eq
                · clear * - hDeq hH hP hSeq hVeq ha hcf hchg hchgLo hcr1 hcr2 hdeq hdl he2_lo hep0 hep1 hep_eq hff hg hg1 hg1_0 hh hloss hm hmcap hmp ho hoy1 hoy2 hp hpb1 hpb2 hpeq hpl hratio hres hrg hsc1 hsc2 hsf hwp hwr hyd hyy0 hyy1 hzd hzd0 hzz
                  omega
                · clear * - hDeq hH hP hSeq hVeq ha hcf hchg hchgLo hcr1 hcr2 hdeq hdl he2_lo hep0 hep1 hep_eq hff hg hg1 hg1_0 hh hloss hm hmcap hmp ho hoy1 hoy2 hp hpb1 hpb2 hpeq hpl hratio hres hrg hsc1 hsc2 hsf hwp hwr hyd hyy0 hyy1 hzd hzd0 hzz
                  omega
              · linarith only [hDeq, hSeq, hchgLo, hcr1, he2_lo, hff, hg1, hh, hloss, hoy1, hoy2, hpeq, hres, hsc2, hsf, hzd0, hzz]
            · linarith only [hDeq, hH, ha, hchgLo, hcr1, hcr2, hdl, hep1, hff, hg1, hpb1, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, ha, hchgLo, hcr1, hcr2, hdl, hep1, hff, hg1, hpb1, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
              · linarith only [ha, hep0, hff, hm, hmcap, hoy1, hoy2, hpb1, hwr]
              · linarith only [hDeq, hSeq, hchgLo, hcr1, he2_lo, hff, hg1, hh, hloss, hoy1, hoy2, hpeq, hres, hsc2, hsf, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, ha, hchgLo, hcr1, he2_lo, hg1, hloss, hpeq, hres, hsc2, hsf, hyd, hzz]
            · linarith only [hDeq, hH, hSeq, ha, hchgLo, hcr1, hcr2, he2_lo, hff, hg1, hh, hloss, hpeq, hres, hsc2, hsf, hyd, hyy1]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hSeq, ha, hchgLo, hcr1, hep0, hg1, hh, hloss, hm, hpb2, hpb_pos, hpeq, hres, hsc2, hsf, hwr, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, ha, hchgLo, hcr1, he2_lo, hff, hg1, hh, hloss, hpeq, hres, hsc2, hsf, hyd, hyy1]
            · linarith only [hDeq, hH, hSeq, ha, hchgLo, hcr1, hcr2, he2_lo, hff, hg1, hh, hloss, hpeq, hres, hsc2, hsf, hyd, hyy1]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hSeq, ha, hchgLo, hep1, hff, hg1, hloss, hm, hp, hpb1, hpeq, hres, hsc2, hsf, hwp, hyy1, hzz]
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, ha, hchgLo, hcr1, hg1, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, ha, hchgLo, hcr1, hcr2, hdl, he2_lo, hep0, hff, hg1, hh, hp, hsc1, hsf, hwr, hyd, hyy1, hzd0]
            · linarith only [hDeq, hH, ha, hchgLo, hcr1, hcr2, hdl, he2_lo, hep0, hff, hg1, hh, hp, hsc1, hsf, hwr, hyd, hyy1, hzd0]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, ha, hchgLo, hcr1, hg1, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hp, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hp, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hSeq, ha, hchgLo, hcr1, hep0, hg1, hloss, hmcap, hp, hpeq, hres, hsc2, hsf, hwr, hzd0, hzz]
            · linarith only [hDeq, hH, ha, hchgLo, hcr1, hcr2, hdl, hep1, hff, hg1, hp, hpb1, hpl, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, ha, hchgLo, hcr1, hcr2, hdl, hep1, hff, hg1, hp, hpb1, hpl, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hSeq, ha, hchgLo, hcr1, hep0, hg1, hloss, hmcap, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hSeq, ha, hchgLo, hcr1, hep0, hg1, hh, hloss, hp, hpb2, hpb_pos, hpeq, hres, hsc2, hsf, hwr, hzd0, hzz]
            · linarith only [hDeq, hH, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · linarith only [hDeq, hH, hSeq, hVeq, ha, hchgLo, hdeq, hdl, hep0, hg1, hloss, hp, hpeq, hratio, hres, hrg, hsc2, hsf, hzd0, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hdeq, he2_lo, hg1, hloss, hpeq, hratio, hrg, hsc2, hsf, hwp, hzd0, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hSeq, hVeq, ha, hchgLo, hdeq, he2_lo, hep0, hff, hg1, hloss, hp, hpb1, hpeq, hratio, hrg, hsc2, hsf, hwp, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, hSeq, hVeq, ha, hcf, hchgLo, hdeq, he2_lo, hep0, hff, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hratio, hrg, hsc2, hsf, hwp, hwr, hyy1, hzd0]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hcr1, hdeq, hep0, hg1, hh, hloss, hp, hpb2, hpb_pos, hpeq, hratio, hrg, hsc2, hsf, hwr, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchgLo, hcr1, hcr2, hdeq, hep0, hff, hg1, hh, hpl, hratio, hrg, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchgLo, hcr1, hcr2, hdeq, hep0, hff, hg1, hh, hpl, hratio, hrg, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hSeq, hVeq, ha, hchgLo, hcr1, hdeq, hg1, hloss, hmcap, hp, hpeq, hratio, hrg, hsc2, hsf, hwr, hzd0, hzz]
            · linarith only [hDeq, hH, ha, hchgLo, hcr1, hcr2, hdl, he2_lo, hep0, hff, hg1, hmcap, hp, hpb1, hsf, hwr, hyd, hyy1, hzd0]
            · linarith only [hDeq, hH, ha, hchgLo, hcr1, hcr2, hdl, he2_lo, hep0, hff, hg1, hmcap, hp, hpb1, hsf, hwr, hyd, hyy1, hzd0]
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hSeq, hVeq, ha, hchgLo, hcr1, hdeq, hg1, hloss, hmcap, hp, hpeq, hratio, hrg, hsc2, hsf, hwr, hzd0, hzz]
            · linarith only [hDeq, hH, ha, hchgLo, hcr1, hcr2, hdl, he2_lo, hep0, hff, hg1, hh, hmcap, hp, hsf, hwr, hyd, hyy1, hzd0]
            · linarith only [hDeq, hH, ha, hchgLo, hcr1, hcr2, hdl, he2_lo, hep0, hff, hg1, hh, hmcap, hp, hsf, hwr, hyd, hyy1, hzd0]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hSeq, hVeq, ha, hchgLo, hcr1, hdeq, hep0, hg1, hh, hloss, hp, hpb2, hpb_pos, hpeq, hratio, hrg, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hp, hpb2, hpb_pos, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hp, hpb2, hpb_pos, hsf, hwr, hyd, hyy1, hzd0, hzz]
  · have he2_lo : (0 : ℤ) ≤ e2 := by clear * - ho hsf hzz; omega
    rcases hrg with hrg | hrg
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hP, hSeq, ha, hcf, hchgLo, he2_lo, hg1, hloss, hpeq, hres, hsc2, hsf, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hH, hP, hSeq, ha, hcf, hchgLo, hdl, he2_lo, hep0, hg1, hloss, hp, hpeq, hres, hsc2, hsf, hzz]
        · linarith only [hDeq, hH, hSeq, hVeq, ha, hchgLo, hdeq, hdl, hep0, hg1, hloss, hp, hpeq, hratio, hres, hrg, hsc2, hsf, hzd0, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hdeq, he2_lo, hg1, hloss, hpeq, hratio, hrg, hsc2, hsf, hwp, hzd0, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchgLo, hdeq, hdl, he2_lo, hep0, hg1, hloss, hp, hpeq, hratio, hrg, hsc2, hsf, hzd0, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hSeq, ha, hcf, hchgLo, hg1, hloss, hmcap, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hcf, hchgLo, hdl, hep0, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, ha, hchgLo, hcr1, hep0, hg1, hh, hloss, hp, hpb2, hpb_pos, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hchgLo, hcr1, hcr2, hdl, he2_lo, hep0, hff, hg1, hh, hp, hpb2, hpb_pos, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hchgLo, hcr1, hcr2, hdl, he2_lo, hep0, hff, hg1, hh, hp, hpb2, hpb_pos, hsf, hwr, hyd, hyy1, hzd0, hzz]

private theorem lossEven6418_one_int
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
    10 * (g1 - R) ≤ 3 * k + 25 * x + 8 * zz + 3 * chg + (16) := by
  suffices hgoal : 10 * (g1 - R) - (3 * k + 25 * x + 8 * zz + 3 * chg) ≤ (16) by linarith only [hgoal]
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
        · linarith only [hDeq, hP, hSeq, hcf, hchg, hdl, he2_lo, hep0, hff, hh, hloss, hp, hpeq, hres, hsc2, hsf, hyy1, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hP, hSeq, hcf, hchg, he2_lo, hg, hg1, hloss, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzz]
          · linarith only [hDeq, hP, hSeq, hcf, hchg, he2_lo, hep0, hg1, hh, hloss, hmcap, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hcf, hchg, hdl, he2_lo, hep0, hff, hg1, hh, hloss, hmp, hp, hpb2, hpb_pos, hpeq, hsc2, hsf, hwp, hwr, hyy1]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hSeq, hchg, he2_lo, hff, hh, hloss, hpeq, hres, hsc2, hsf, hwp, hyy1, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hP, hSeq, hcf, hchg, hdl, he2_lo, hep0, hff, hh, hloss, hp, hpeq, hres, hsc2, hsf, hyy1, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hP, hSeq, hcf, hchg, he2_lo, hg, hg1, hloss, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzz]
          · linarith only [hDeq, hP, hSeq, hcf, hchg, he2_lo, hep0, hg, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hcf, hchg, hdl, he2_lo, hep0, hff, hg1, hh, hloss, hmp, hp, hpb2, hpb_pos, hpeq, hsc2, hsf, hwp, hwr, hyy1]
  · have he2_lo : (-1 : ℤ) ≤ e2 := by clear * - ho hsf hzz; omega
    rcases hrg with hrg | hrg
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
              · linarith only [hDeq, hP, hSeq, hcf, hchgLo, hcr1, hdl, hff, hg1, hloss, hoy1, hoy2, hpb1, hpeq, hres, hsc2, hsf, hwr, hzd0, hzz]
              · linarith only [hDeq, ha, hchgLo, hcr1, hdl, hep1, hff, hg1, hloss, hoy1, hoy2, hp, hpb1, hpeq, hsc2, hsf, hwr, hzd0, hzz]
            · linarith only [hDeq, hH, ha, hchgLo, hcr1, hcr2, hdl, hep1, hff, hg1, hpb1, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, ha, hchgLo, hcr1, hcr2, hdl, hep1, hff, hg1, hpb1, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
              · linarith only [hDeq, hP, hSeq, hcf, hchgLo, hcr1, hff, hg1, hh, hloss, hoy1, hoy2, hpeq, hres, hsc2, hsf, hzd0, hzz]
              · linarith only [hDeq, hSeq, hchgLo, hcr1, he2_lo, hff, hg1, hh, hloss, hoy1, hoy2, hpeq, hres, hsc2, hsf, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, ha, hchgLo, hcr1, he2_lo, hff, hg1, hh, hloss, hpeq, hres, hsc2, hsf, hyd, hyy1]
            · linarith only [hDeq, hH, hSeq, ha, hchgLo, hcr1, hcr2, he2_lo, hff, hg1, hh, hloss, hpeq, hres, hsc2, hsf, hyd, hyy1]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hchgLo, hcr1, hdl, hep0, hg1, hh, hloss, hm, hpb2, hpb_pos, hpeq, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, ha, hchgLo, hcr1, he2_lo, hff, hg1, hh, hloss, hpeq, hres, hsc2, hsf, hyd, hyy1]
            · linarith only [hDeq, hH, hSeq, ha, hchgLo, hcr1, hcr2, he2_lo, hff, hg1, hh, hloss, hpeq, hres, hsc2, hsf, hyd, hyy1]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hSeq, ha, hchgLo, hep1, hff, hg1, hloss, hm, hp, hpb1, hpeq, hres, hsc2, hsf, hwp, hyy1, hzz]
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, ha, hchgLo, hcr1, hg1, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd0, hzz]
            · linarith only [hDeq, hH, hchgLo, hcr1, hcr2, hdl, he2_lo, hep0, hff, hg1, hh, ho, hp, hsc1, hsf, hwr, hyd, hyy1, hzd0]
            · linarith only [hDeq, hH, hchgLo, hcr1, hcr2, hdl, he2_lo, hep0, hff, hg1, hh, ho, hp, hsc1, hsf, hwr, hyd, hyy1, hzd0]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, ha, hchgLo, hcr1, hg1, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hp, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hp, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
              · linarith only [hDeq, hP, hcf, hchgLo, hcr1, hdl, hep0, hg1, hloss, hoy1, hp, hpeq, hsc2, hsf, hwr, hzd0, hzz]
              · linarith only [hDeq, hSeq, ha, hchgLo, hcr1, hep0, hff, hg1, hloss, hoy1, hoy2, hp, hpb1, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, ha, hchgLo, hcr1, hcr2, hdl, hep1, hff, hg1, hp, hpb1, hpl, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, ha, hchgLo, hcr1, hcr2, hdl, hep1, hff, hg1, hp, hpb1, hpl, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
              · linarith only [hDeq, hP, hcf, hchgLo, hcr1, hdl, hep0, hg1, hloss, hoy1, hp, hpeq, hsc2, hsf, hwr, hzd0, hzz]
              · linarith only [hDeq, hSeq, ha, hchgLo, hcr1, hep0, hff, hg1, hh, hloss, hoy1, hoy2, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hchgLo, hcr1, hdl, hep0, hg1, hh, hloss, hp, hpb2, hpb_pos, hpeq, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · linarith only [hDeq, hH, hSeq, hVeq, ha, hchgLo, hdeq, hdl, hep0, hg1, hloss, hp, hpeq, hratio, hres, hrg, hsc2, hsf, hzd0, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchgLo, hdeq, hg1, hloss, ho, hpeq, hratio, hrg, hsc2, hsf, hzd0, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchgLo, hdeq, hdl, hep0, hff, hg1, hh, hloss, hp, hpeq, hpl, hratio, hrg, hsc2, hsf, hyy1, hzd0, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hSeq, hVeq, ha, hcf, hchgLo, hdeq, hg1, hloss, hmcap, hmp, hp, hpb2, hpeq, hratio, hrg, hsc2, hsf, hwr, hzd0, hzz]
          · linarith only [hDeq, hSeq, hVeq, ha, hcf, hchgLo, hdeq, hep0, hg1, hh, hloss, hmcap, hmp, hp, hpb2, hpeq, hratio, hrg, hsc2, hsf, hwr, hzd0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hSeq, hVeq, hcf, hchgLo, hcr1, hdeq, hep0, hg1, hh, hloss, hmp, hpb2, hpb_pos, hpeq, hratio, hrg, hsc2, hsf, hwr, hzd]
            · linarith only [hDeq, hH, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hp, hpb2, hpb_pos, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hp, hpb2, hpb_pos, hsf, hwr, hyd, hyy1, hzd0, hzz]
  · have he2_lo : (-1 : ℤ) ≤ e2 := by clear * - ho hsf hzz; omega
    rcases hrg with hrg | hrg
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hP, hSeq, hcf, hchgLo, hff, hg1, hh, hloss, ho, hpeq, hres, hsc2, hsf, hyy1, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hH, hP, hSeq, hcf, hchgLo, hdl, he2_lo, hep0, hff, hg1, hh, hloss, hp, hpeq, hres, hsc2, hsf, hyy1, hzz]
        · linarith only [hDeq, hH, hSeq, hVeq, ha, hchgLo, hdeq, hdl, hep0, hg1, hloss, hp, hpeq, hratio, hres, hrg, hsc2, hsf, hzd0, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchgLo, hdeq, hg1, hloss, ho, hpeq, hratio, hrg, hsc2, hsf, hzd0, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchgLo, hdeq, hdl, he2_lo, hep0, hg1, hloss, hp, hpeq, hratio, hrg, hsc2, hsf, hzd0, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hSeq, ha, hcf, hchgLo, hg1, hloss, hmcap, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hcf, hchgLo, hdl, hep0, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hH, ha, hcf, hchgLo, hdl, hep0, hg1, hh, hloss, hmp, hp, hpb2, hpb_pos, hpeq, hsc2, hsf, hwr, hzz]

private theorem lossEven6418_zero_int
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
    10 * (g1 - R) ≤ 3 * k + 25 * x + 8 * zz + 3 * chg + (16) := by
  suffices hgoal : 10 * (g1 - R) - (3 * k + 25 * x + 8 * zz + 3 * chg) ≤ (16) by linarith only [hgoal]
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
        · linarith only [hDeq, hP, hcf, hchg, hdl, he2_lo, hep0, hloss, hmcap, hp, hpeq, hsc2, hsf, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hP, hcf, hchg, hdl, he2_lo, hep0, hg, hg1, hloss, hmcap, hmp, hpb2, hpeq, hsc2, hsf, hzz]
          · linarith only [hDeq, hP, hcf, hchg, hdl, he2_lo, hep0, hg1, hh, hloss, hmcap, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hcf, hchg, hdl, he2_lo, hep0, hff, hg1, hh, hloss, hmp, hp, hpb2, hpb_pos, hpeq, hsc2, hsf, hwp, hwr, hyy1]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hchg, hdl, he2_lo, hep0, hloss, hm, hpeq, hsc2, hsf, hwp, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hP, hcf, hchg, hdl, he2_lo, hep0, hloss, hmcap, hp, hpeq, hsc2, hsf, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hP, hcf, hchg, hdl, he2_lo, hep0, hg, hg1, hloss, hmcap, hmp, hpb2, hpeq, hsc2, hsf, hzz]
          · linarith only [hDeq, hP, hcf, hchg, hdl, he2_lo, hep0, hg, hg1, hh, hloss, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hcf, hchg, hdl, he2_lo, hep0, hff, hg1, hh, hloss, hmp, hp, hpb2, hpb_pos, hpeq, hsc2, hsf, hwp, hwr, hyy1]
  · have he2_lo : (-1 : ℤ) ≤ e2 := by clear * - ho hsf hzz; omega
    rcases hrg with hrg | hrg
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
              · linarith only [hDeq, hP, hSeq, hcf, hchgLo, hcr1, hdl, hff, hg1, hloss, hoy1, hoy2, hpb1, hpeq, hres, hsc2, hsf, hwr, hzd0, hzz]
              · linarith only [hDeq, ha, hchgLo, hcr1, hdl, hep1, hff, hg1, hloss, hoy1, hoy2, hp, hpb1, hpeq, hsc2, hsf, hwr, hzd0, hzz]
            · linarith only [hDeq, hH, ha, hchgLo, hcr1, hcr2, hdl, hep1, hff, hg1, hpb1, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, ha, hchgLo, hcr1, hcr2, hdl, hep1, hff, hg1, hpb1, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
              · linarith only [hDeq, hP, hcf, hchgLo, hcr1, hdl, hep0, hg1, hloss, hm, hoy1, hpeq, hsc2, hsf, hzd0, hzz]
              · linarith only [hDeq, hSeq, hchgLo, hcr1, he2_lo, hff, hg1, hh, hloss, hoy1, hoy2, hpeq, hres, hsc2, hsf, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, ha, hchgLo, hcr1, he2_lo, hff, hg1, hh, hloss, hpeq, hres, hsc2, hsf, hyd, hyy1]
            · linarith only [hDeq, hH, hSeq, ha, hchgLo, hcr1, hcr2, he2_lo, hff, hg1, hh, hloss, hpeq, hres, hsc2, hsf, hyd, hyy1]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hchgLo, hcr1, hdl, hep0, hg1, hh, hloss, hm, hpb2, hpb_pos, hpeq, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, ha, hchgLo, hcr1, he2_lo, hff, hg1, hh, hloss, hpeq, hres, hsc2, hsf, hyd, hyy1]
            · linarith only [hDeq, hH, hSeq, ha, hchgLo, hcr1, hcr2, he2_lo, hff, hg1, hh, hloss, hpeq, hres, hsc2, hsf, hyd, hyy1]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hSeq, ha, hchgLo, hep1, hff, hg1, hloss, hm, hp, hpb1, hpeq, hres, hsc2, hsf, hwp, hyy1, hzz]
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, ha, hchgLo, hcr1, hg1, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd0, hzz]
            · linarith only [hDeq, hH, hchgLo, hcr1, hcr2, hdl, he2_lo, hep0, hff, hg1, hh, ho, hp, hsc1, hsf, hwr, hyd, hyy1, hzd0]
            · linarith only [hDeq, hH, hchgLo, hcr1, hcr2, hdl, he2_lo, hep0, hff, hg1, hh, ho, hp, hsc1, hsf, hwr, hyd, hyy1, hzd0]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, ha, hchgLo, hcr1, hg1, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hp, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hp, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
              · linarith only [hDeq, hP, hcf, hchgLo, hcr1, hdl, hep0, hg1, hloss, hoy1, hp, hpeq, hsc2, hsf, hwr, hzd0, hzz]
              · linarith only [hDeq, ha, hchgLo, hcr1, hdl, hep0, hff, hg1, hloss, hoy1, hoy2, hp, hpb1, hpeq, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, ha, hchgLo, hcr1, hcr2, hdl, hep1, hff, hg1, hp, hpb1, hpl, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, ha, hchgLo, hcr1, hcr2, hdl, hep1, hff, hg1, hp, hpb1, hpl, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
              · linarith only [hDeq, hP, hcf, hchgLo, hcr1, hdl, hep0, hg1, hloss, hoy1, hp, hpeq, hsc2, hsf, hwr, hzd0, hzz]
              · linarith only [hDeq, ha, hchgLo, hcr1, hdl, hep0, hff, hg1, hh, hloss, hoy1, hoy2, hp, hpeq, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hchgLo, hcr1, hdl, hep0, hg1, hh, hloss, hp, hpb2, hpb_pos, hpeq, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · linarith only [hDeq, hH, hSeq, hVeq, ha, hchgLo, hdeq, hdl, hep0, hg1, hloss, hp, hpeq, hratio, hres, hrg, hsc2, hsf, hzd0, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchgLo, hdeq, hg1, hloss, ho, hpeq, hratio, hrg, hsc2, hsf, hzd0, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchgLo, hdeq, hdl, hep0, hff, hg1, hh, hloss, hp, hpeq, hpl, hratio, hrg, hsc2, hsf, hyy1, hzd0, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hSeq, hVeq, ha, hcf, hchgLo, hdeq, hg1, hloss, hmcap, hmp, hp, hpb2, hpeq, hratio, hrg, hsc2, hsf, hwr, hzd0, hzz]
          · linarith only [hDeq, hSeq, hVeq, ha, hcf, hchgLo, hdeq, hep0, hg1, hh, hloss, hmcap, hmp, hp, hpb2, hpeq, hratio, hrg, hsc2, hsf, hwr, hzd0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hSeq, hVeq, hcf, hchgLo, hcr1, hdeq, hep0, hg1, hh, hloss, hmp, hpb2, hpb_pos, hpeq, hratio, hrg, hsc2, hsf, hwr, hzd]
            · linarith only [hDeq, hH, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hp, hpb2, hpb_pos, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hp, hpb2, hpb_pos, hsf, hwr, hyd, hyy1, hzd0, hzz]
  · have he2_lo : (-1 : ℤ) ≤ e2 := by clear * - ho hsf hzz; omega
    rcases hrg with hrg | hrg
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hP, hSeq, hcf, hchgLo, hff, hg1, hh, hloss, ho, hpeq, hres, hsc2, hsf, hyy1, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hH, hP, hcf, hchgLo, hdl, he2_lo, hep0, hg1, hloss, hmcap, hp, hpeq, hsc2, hsf, hzz]
        · linarith only [hDeq, hH, hSeq, hVeq, ha, hchgLo, hdeq, hdl, hep0, hg1, hloss, hp, hpeq, hratio, hres, hrg, hsc2, hsf, hzd0, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchgLo, hdeq, hg1, hloss, ho, hpeq, hratio, hrg, hsc2, hsf, hzd0, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchgLo, hdeq, hdl, he2_lo, hep0, hg1, hloss, hp, hpeq, hratio, hrg, hsc2, hsf, hzd0, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hSeq, ha, hcf, hchgLo, hg1, hloss, hmcap, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hcf, hchgLo, hdl, hep0, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hH, ha, hcf, hchgLo, hdl, hep0, hg1, hh, hloss, hmp, hp, hpb2, hpb_pos, hpeq, hsc2, hsf, hwr, hzz]

theorem TerminalPointRows.lossEven6418 {k : TerminalSiteKind} {n : TerminalPointNumbers}
    (data : TerminalPointRows k n) (az H chg : ℤ) (hH : 16 ≤ H)
    (hratio : 4 * az = n.secondDenominator + 4 * n.terminalDenominator + 3 * n.terminalVOrder - n.resultantDirection - n.finalSource)
    (hchg : 0 ≤ chg) (hchgLo : n.secondNumerator - H ≤ chg)
    (hg1_0 : n.secondNumerator ≤ 0 ∨ H ≤ n.secondNumerator)
    (hg1_2 : n.secondNumerator ≤ H ∨ 2 * H ≤ n.secondNumerator)
    (hrg : 8 * az ≤ 2 * H ∨ 3 * H ≤ 8 * az) :
    10 * (n.secondNumerator - n.firstDirection) ≤ 3 * n.determinant + 25 * n.terminalDenominator + 8 * n.finalSource + 3 * chg + k.lossEvenBonus6418 := by
  have hep := hep_of_h6418 n
  have hcr := hcr_of_h6418 data
  have hsc := hsc_of_h6418 data
  have hpe := hpe_of_h6418 data
  have hpb := hpb_of_h6418 (k := k) (n := n)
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
    exact lossEven6418_exterior_int n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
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
        have hzz1 : n.finalSource = 1 := by rw [ite_eq_left hpos] at ho1; exact ho1
        have hzd0 : n.secondDenominator = 0 := by rcases hcop with h | h <;> omega
        rcases hg1_2 with hle2 | hge2
        · exact Or.inr (Or.inl ⟨by omega, hzd0, hzz1⟩)
        · exact Or.inr (Or.inr ⟨hge2, hzd0, hzz1⟩)
    exact lossEven6418_high_int n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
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
      (by have h := data.high_resultant rfl (Or.inl rfl); omega) (horigY_of_h6418 data rfl)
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
        have hzz1 : n.finalSource = 1 := by rw [ite_eq_left hpos] at ho1; exact ho1
        have hzd0 : n.secondDenominator = 0 := by rcases hcop with h | h <;> omega
        rcases hg1_2 with hle2 | hge2
        · exact Or.inr (Or.inl ⟨by omega, hzd0, hzz1⟩)
        · exact Or.inr (Or.inr ⟨hge2, hzd0, hzz1⟩)
    exact lossEven6418_exception_int n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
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
      (by have h := data.high_resultant rfl (Or.inr (Or.inl rfl)); omega) (horigY_of_h6418 data rfl)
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
        have hzz1 : n.finalSource = 1 := by rw [ite_eq_left hpos] at ho1; exact ho1
        have hzd0 : n.secondDenominator = 0 := by rcases hcop with h | h <;> omega
        rcases hg1_2 with hle2 | hge2
        · exact Or.inr (Or.inl ⟨by omega, hzd0, hzz1⟩)
        · exact Or.inr (Or.inr ⟨hge2, hzd0, hzz1⟩)
    exact lossEven6418_three_int n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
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
      (by have h := data.three_resultant rfl; omega) (horigY_of_h6418 data rfl)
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
        have hzz1 : n.finalSource = 1 := by rw [ite_eq_left hpos] at ho1; exact ho1
        have hzd0 : n.secondDenominator = 0 := by rcases hcop with h | h <;> omega
        rcases hg1_2 with hle2 | hge2
        · exact Or.inr (Or.inl ⟨by omega, hzd0, hzz1⟩)
        · exact Or.inr (Or.inr ⟨hge2, hzd0, hzz1⟩)
    exact lossEven6418_one_int n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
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
      (by have h := data.one_resultant rfl; omega) (horigY_of_h6418 data rfl)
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
        have hzz1 : n.finalSource = 1 := by rw [ite_eq_left hpos] at ho1; exact ho1
        have hzd0 : n.secondDenominator = 0 := by rcases hcop with h | h <;> omega
        rcases hg1_2 with hle2 | hge2
        · exact Or.inr (Or.inl ⟨by omega, hzd0, hzz1⟩)
        · exact Or.inr (Or.inr ⟨hge2, hzd0, hzz1⟩)
    exact lossEven6418_zero_int n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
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
      (by have h := data.zero_resultant rfl; omega) (horigY_of_h6418 data rfl)
      chg H az hH hchg hchgLo hratio hg1c hrg

private theorem lossHasse6418_exterior_int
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
    (hhell : let LF := zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz
      let LS := g1 + yd - wp
      (az = 0 ∧ 0 ≤ Hell ∧ 4 * LF ≤ H) ∨
      (az = 0 ∧ 0 ≤ Hell ∧ 4 * LS ≤ H) ∨
      (az = 0 ∧ 2 * H ≤ Hell ∧ 4 * LF ≤ 3 * H) ∨
      (az = 0 ∧ 2 * H ≤ Hell ∧ 4 * LS ≤ 3 * H) ∨
      (az = 0 ∧ 4 * H ≤ Hell ∧ 4 * LF ≤ 5 * H) ∨
      (az = 0 ∧ 4 * H ≤ Hell ∧ 4 * LS ≤ 5 * H) ∨
      (az = 0 ∧ 6 * H ≤ Hell ∧ 4 * LF - H ≤ Hell) ∨
      (az = 0 ∧ 6 * H ≤ Hell ∧ 4 * LS - H ≤ Hell) ∨
      (16 * az ≤ -2 * H ∧ 0 ≤ Hell ∧ LF ≤ 4 * az) ∨
      (16 * az ≤ -2 * H ∧ 0 ≤ Hell ∧ LS ≤ 4 * az) ∨
      (2 * H ≤ 16 * az ∧ 16 * az ≤ 4 * H ∧ 0 ≤ Hell ∧ LF ≤ 0) ∨
      (2 * H ≤ 16 * az ∧ 16 * az ≤ 4 * H ∧ 0 ≤ Hell ∧ LS ≤ 0) ∨
      (6 * H ≤ 16 * az ∧ 0 ≤ Hell ∧ LF ≤ 0) ∨
      (6 * H ≤ 16 * az ∧ 0 ≤ Hell ∧ LS ≤ 0) ∨
      (16 * az ≤ -H ∧ -H ≤ Hell ∧ H ≤ 16 * az - 4 * zd ∧ LF ≤ 4 * az) ∨
      (16 * az ≤ -H ∧ -H ≤ Hell ∧ H ≤ 16 * az - 4 * zd ∧ LS ≤ 4 * az) ∨
      (16 * az ≤ -H ∧ -H ≤ Hell ∧ H ≤ 4 * zd - 16 * az ∧ LF ≤ 4 * az) ∨
      (16 * az ≤ -H ∧ -H ≤ Hell ∧ H ≤ 4 * zd - 16 * az ∧ LS ≤ 4 * az) ∨
      (H ≤ 16 * az ∧ 16 * az ≤ 5 * H ∧ -H ≤ Hell ∧ H ≤ 16 * az - 4 * zd ∧ LF ≤ 0) ∨
      (H ≤ 16 * az ∧ 16 * az ≤ 5 * H ∧ -H ≤ Hell ∧ H ≤ 16 * az - 4 * zd ∧ LS ≤ 0) ∨
      (H ≤ 16 * az ∧ 16 * az ≤ 5 * H ∧ -H ≤ Hell ∧ H ≤ 4 * zd - 16 * az ∧ LF ≤ 0) ∨
      (H ≤ 16 * az ∧ 16 * az ≤ 5 * H ∧ -H ≤ Hell ∧ H ≤ 4 * zd - 16 * az ∧ LS ≤ 0) ∨
      (7 * H ≤ 16 * az ∧ -H ≤ Hell ∧ H ≤ 16 * az - 4 * zd) ∨
      (7 * H ≤ 16 * az ∧ -H ≤ Hell ∧ H ≤ 4 * zd - 16 * az)) :
    71 * g1 - 63 * R ≤ 12 * k + 218 * x + 66 * zz + 9 * chg + 2 * Hell + (0) := by
  suffices hgoal : 71 * g1 - 63 * R - (12 * k + 218 * x + 66 * zz + 9 * chg + 2 * Hell) ≤ (0) by linarith only [hgoal]
  dsimp only at hhell
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
  · have he2_lo : (0 : ℤ) ≤ e2 := by clear * - ho hsf hzz; omega
    rcases hhell with ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazlo, hazhi, hll, hlm⟩ | ⟨hazlo, hazhi, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hsig, hlm⟩ | ⟨hazz, hll, hsig, hlm⟩ | ⟨hazz, hll, hsig, hlm⟩ | ⟨hazz, hll, hsig, hlm⟩ | ⟨hazlo, hazhi, hll, hsig, hlm⟩ | ⟨hazlo, hazhi, hll, hsig, hlm⟩ | ⟨hazlo, hazhi, hll, hsig, hlm⟩ | ⟨hazlo, hazhi, hll, hsig, hlm⟩ | ⟨hazz, hll, hsig⟩ | ⟨hazz, hll, hsig⟩
    · linarith only [hDeq, hSeq, hVeq, hazz, hchg, hdeq, hdl, hep0, hg1, hll, hm, ho, hratio, hsf, hwp, hzd, hzz]
    · linarith only [hDeq, hP, hSeq, hVeq, hazz, hcf, hchg, hdeq, hdl, hep0, hg1, hll, hm, ho, hratio, hsf, hzd, hzz]
    · linarith only [hDeq, hH, hP, hSeq, hVeq, hazz, hcf, hchg, hdeq, hdl, hep0, hg1, hll, hm, ho, hratio, hsf, hzd, hzz]
    · linarith only [hDeq, hH, hP, hSeq, hVeq, hazz, hcf, hchg, hdeq, hdl, hep0, hg1, hll, hm, ho, hratio, hsf, hzd, hzz]
    · linarith only [hDeq, hH, hP, hSeq, hVeq, hazz, hcf, hchg, hdeq, hdl, hep0, hg1, hll, hm, ho, hratio, hsf, hzd, hzz]
    · linarith only [hDeq, hH, hP, hSeq, hVeq, hazz, hcf, hchg, hdeq, hdl, hep0, hg1, hll, hm, ho, hratio, hsf, hzd, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, hazz, hchg, hdeq, hdl, he2_lo, hep0, hg1, hll, hm, hratio, hwp, hzd, hzz]
    · linarith only [hDeq, hH, hP, hSeq, hVeq, hazz, hcf, hchg, hdeq, hdl, he2_lo, hep0, hg1, hll, hm, hratio, hzd, hzz]
    · linarith only [hH, hSeq, hVeq, ha, hazz, hchg, hdeq, hdl, hep0, hg1, hll, hlm, hm, hratio, hzd, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, hazz, hchg, hdeq, hdl, he2_lo, hep0, hg1, hll, hlm, hm, ho, hratio, hsf, hyd, hzd]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hSeq, hVeq, ha, hazlo, hchg, hdeq, he2_lo, hg1, hll, hlm, hloss, hpeq, hratio, hsc2, hsf, hwp, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hH, hSeq, hVeq, hazlo, hchg, hdeq, he2_lo, hep0, hg1, hll, hlm, hloss, ho, hp, hpeq, hpl, hratio, hsc2, hsf, hwp, hzd]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hSeq, hVeq, hazlo, hcf, hchg, hdeq, he2_lo, hg1, hll, hlm, hloss, hmcap, hmp, ho, hp, hpb2, hpeq, hratio, hsc2, hsf, hwp, hwr]
          · linarith only [hDeq, hH, hSeq, hVeq, hazlo, hcf, hchg, hdeq, he2_lo, hep0, hg1, hh, hll, hlm, hloss, hmcap, hmp, ho, hp, hpb2, hpeq, hratio, hsc2, hsf, hwp, hwr]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hH, hSeq, hVeq, hazlo, hcf, hchg, hdeq, he2_lo, hep0, hg1, hh, hll, hlm, hmp, ho, hp, hpb2, hpb_pos, hratio, hsf, hwp, hwr, hzd]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hchg, hdl, he2_lo, hep0, hll, hlm, hloss, hm, hpeq, hsc2, hsf, hwp, hyd, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hcf, hchg, hdl, he2_lo, hep0, hll, hlm, hloss, hmp, ho, hp, hpb2, hpeq, hsc2, hsf, hwp, hwr, hyd]
          · linarith only [hDeq, hcf, hchg, hdl, he2_lo, hep0, hh, hll, hlm, hloss, hmp, ho, hp, hpb2, hpeq, hsc2, hsf, hwp, hwr, hyd]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, hazlo, hchg, hcr1, hdeq, hep0, hg1, hh, hll, hloss, hp, hpb2, hpb_pos, hpeq, hratio, hsc2, hsf, hwr, hzd, hzz]
            · rcases hyy with hyy_eq | hyy_eq
              · linarith only [hDeq, ha, hchg, hdl, hep0, hff, hg1, hh, hll, hpb2, hpb_pos, hpl, hsc1, hsf, hwp, hyy_eq, hzz]
              · rcases hep with hep_eq | hep_eq
                · clear * - hDeq hH hP hSeq hVeq ha hazhi hazlo hcf hchg hchgLo hcr1 hcr2 hdeq hdl he2_lo hep0 hep1 hep_eq hff hg hg1 hg1_0 hh hll hlm hloss hm hmcap hmp ho hp hpb1 hpb2 hpb_pos hpeq hpl hratio hsc1 hsc2 hsf hwp hwr hyd hyy0 hyy1 hyy_eq hzd hzz
                  omega
                · linarith only [hDeq, hchg, hdl, hep_eq, hff, hg1, hh, hll, hloss, ho, hp, hpeq, hpl, hsc2, hsf, hwp, hyy_eq, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hazlo, hchg, hcr2, hdeq, hep0, hg1, hh, hll, hloss, hp, hpb2, hpb_pos, hpeq, hratio, hsc2, hsf, hwr, hzd, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hcf, hchg, hdl, he2_lo, hep0, hll, hlm, hloss, hmcap, hmp, ho, hpb2, hpeq, hsc2, hsf, hwp, hwr, hyd]
          · linarith only [hDeq, hcf, hchg, hdl, he2_lo, hep0, hh, hll, hlm, hloss, hmcap, hmp, ho, hpb2, hpeq, hsc2, hsf, hwp, hwr, hyd]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, hazlo, hcf, hchg, hcr1, hdeq, hep0, hg1, hh, hll, hloss, hmp, hpb2, hpb_pos, hpeq, hratio, hsc2, hsf, hwr, hzd, hzz]
            · rcases hyy with hyy_eq | hyy_eq
              · linarith only [hDeq, hcf, hchg, hcr1, hdl, he2_lo, hep0, hff, hh, hll, hmp, hp, hpb2, hpb_pos, hsf, hwp, hwr, hyd, hyy_eq, hzz]
              · rcases hep with hep_eq | hep_eq
                · clear * - hDeq hH hP hSeq hVeq ha hazhi hazlo hcf hchg hchgLo hcr1 hcr2 hdeq hdl he2_lo hep0 hep1 hep_eq hff hg hg1 hg1_0 hh hll hlm hloss hm hmcap hmp ho hp hpb1 hpb2 hpb_pos hpeq hratio hsc1 hsc2 hsf hwp hwr hyd hyy0 hyy1 hyy_eq hzd hzz
                  omega
                · linarith only [hDeq, hcf, hchg, hdl, hep_eq, hg1, hh, hll, hloss, hmp, ho, hpb2, hpb_pos, hpeq, hsc2, hsf, hwp, hwr, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hazlo, hcf, hchg, hcr2, hdeq, hep0, hg1, hh, hll, hloss, hmp, hpb2, hpb_pos, hpeq, hratio, hsc2, hsf, hwr, hzd, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hchg, hdeq, he2_lo, hg1, hll, hlm, hloss, hpeq, hratio, hsc2, hsf, hwp, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hH, hSeq, hVeq, hazz, hchg, hdeq, he2_lo, hep0, hg1, hll, hlm, hloss, hp, hpeq, hpl, hratio, hsc2, hsf, hwp, hzd, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hcf, hchg, hdeq, hg1, hll, hlm, hloss, hmcap, hmp, hpb2, hpeq, hratio, hsc2, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hcf, hchg, hdeq, hep0, hg1, hh, hll, hlm, hloss, hmcap, hmp, hp, hpb2, hpeq, hratio, hsc2, hsf, hwr, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hH, hSeq, hVeq, hazz, hcf, hchg, hdeq, he2_lo, hep0, hg1, hh, hll, hlm, hmp, hp, hpb2, hpb_pos, hratio, hsf, hwp, hwr, hzd, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hchg, hdl, he2_lo, hep0, hll, hlm, hloss, hm, hpeq, hsc2, hsf, hwp, hyd, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hcf, hchg, hdl, he2_lo, hep0, hg1, hll, hloss, hmp, ho, hp, hpb2, hpeq, hsc2, hsf, hwp, hwr]
          · linarith only [hDeq, hcf, hchg, hdl, he2_lo, hep0, hg1, hh, hll, hloss, hmp, ho, hp, hpb2, hpeq, hsc2, hsf, hwp, hwr]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, hazz, hchg, hcr1, hdeq, hep0, hg1, hh, hll, hloss, hp, hpb2, hpb_pos, hpeq, hratio, hsc2, hsf, hwr, hzd, hzz]
            · rcases hyy with hyy_eq | hyy_eq
              · linarith only [hDeq, ha, hchg, hdl, he2_lo, hep0, hff, hg1, hh, hll, hpb2, hpb_pos, hpl, hsc1, hsf, hwp, hyy_eq]
              · rcases hep with hep_eq | hep_eq
                · clear * - hDeq hH hP hSeq hVeq ha hazz hcf hchg hchgLo hcr1 hcr2 hdeq hdl he2_lo hep0 hep1 hep_eq hff hg hg1 hg1_0 hh hll hlm hloss hm hmcap hmp ho hp hpb1 hpb2 hpb_pos hpeq hpl hratio hsc1 hsc2 hsf hwp hwr hyd hyy0 hyy1 hyy_eq hzd hzz
                  omega
                · linarith only [hDeq, hchg, hdl, he2_lo, hep_eq, hff, hg1, hh, hll, hloss, ho, hp, hpeq, hpl, hsc2, hsf, hwp, hyy_eq]
            · linarith only [hDeq, hH, hSeq, hVeq, hazz, hchg, hcr2, hdeq, hep0, hg1, hh, hll, hloss, hp, hpb2, hpb_pos, hpeq, hratio, hsc2, hsf, hwr, hzd, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hcf, hchg, hdl, he2_lo, hep0, hg1, hll, hloss, hmcap, hmp, ho, hpb2, hpeq, hsc2, hsf, hwp, hwr]
          · linarith only [hDeq, hcf, hchg, hdl, he2_lo, hep0, hg1, hh, hll, hloss, hmcap, hmp, ho, hpb2, hpeq, hsc2, hsf, hwp, hwr]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, hazz, hcf, hchg, hcr1, hdeq, hep0, hg1, hh, hll, hloss, hmp, hpb2, hpb_pos, hpeq, hratio, hsc2, hsf, hwr, hzd, hzz]
            · rcases hyy with hyy_eq | hyy_eq
              · linarith only [hDeq, hP, hcf, hchg, hdl, hep0, hff, hg1, hh, hll, hmp, ho, hp, hpb2, hpb_pos, hsf, hwp, hwr, hyy_eq]
              · rcases hep with hep_eq | hep_eq
                · clear * - hDeq hH hP hSeq hVeq ha hazz hcf hchg hchgLo hcr1 hcr2 hdeq hdl he2_lo hep0 hep1 hep_eq hff hg hg1 hg1_0 hh hll hlm hloss hm hmcap hmp ho hp hpb1 hpb2 hpb_pos hpeq hratio hsc1 hsc2 hsf hwp hwr hyd hyy0 hyy1 hyy_eq hzd hzz
                  omega
                · linarith only [hDeq, hcf, hchg, hdl, he2_lo, hep_eq, hg1, hh, hll, hloss, hmp, ho, hpb2, hpb_pos, hpeq, hsc2, hsf, hwp, hwr]
            · linarith only [hDeq, hH, hSeq, hVeq, hazz, hcf, hchg, hcr2, hdeq, hep0, hg1, hh, hll, hloss, hmp, hpb2, hpb_pos, hpeq, hratio, hsc2, hsf, hwr, hzd, hzz]
    · linarith only [hH, hazz, hsig, hzd]
    · linarith only [hH, hazz, hsig, hzd]
    · linarith only [hH, hSeq, hVeq, ha, hchg, hdeq, hdl, hep0, hg1, hll, hlm, hm, hratio, hsig, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, hazz, hchg, hdeq, hdl, he2_lo, hep0, hg1, hll, hlm, hm, ho, hratio, hsf, hsig, hyd]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hdeq, hg1, hll, hlm, hloss, hpeq, hratio, hsc2, hsf, hsig, hzd, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hH, hP, hSeq, hVeq, ha, hcf, hchg, hdeq, hep0, hll, hlm, hloss, ho, hp, hpeq, hpl, hratio, hsc2, hsf, hsig, hzd, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hSeq, hVeq, ha, hcf, hchg, hdeq, hg1, hll, hlm, hloss, hmcap, hmp, hpb2, hpeq, hratio, hsc2, hsf, hsig, hwr, hzd, hzz]
          · linarith only [hDeq, hH, hSeq, hVeq, hcf, hchg, hdeq, he2_lo, hep0, hg1, hh, hll, hloss, hmcap, hmp, ho, hpb2, hpeq, hratio, hsc2, hsf, hsig, hwp, hwr]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hH, hSeq, hVeq, ha, hcf, hchg, hdeq, he2_lo, hep0, hg1, hh, hll, hlm, hmp, hp, hpb2, hpb_pos, hratio, hsf, hsig, hwp, hwr, hzd]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hSeq, hVeq, hchg, hdeq, he2_lo, hll, hlm, hloss, hpeq, hratio, hsc2, hsf, hsig, hwp, hyd, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hH, hSeq, hVeq, hchg, hdeq, he2_lo, hep0, hff, hh, hll, hlm, hloss, ho, hp, hpeq, hpl, hratio, hsc2, hsf, hsig, hwp, hyd, hyy1]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hSeq, hVeq, hcf, hchg, hdeq, he2_lo, hll, hlm, hloss, hmcap, hmp, ho, hpb2, hpeq, hratio, hsc2, hsf, hsig, hwp, hwr, hyd]
          · linarith only [hDeq, hH, hSeq, hVeq, hcf, hchg, hdeq, he2_lo, hep0, hh, hll, hlm, hloss, hmcap, hmp, ho, hpb2, hpeq, hratio, hsc2, hsf, hsig, hwp, hwr, hyd]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hH, hSeq, hVeq, hcf, hchg, hdeq, he2_lo, hep0, hff, hg1, hh, hll, hlm, hmp, ho, hp, hpb2, hpb_pos, hratio, hsf, hsig, hwr, hyd, hyy1]
    · linarith only [hH, hSeq, hVeq, ha, hazlo, hchg, hdeq, hdl, hep0, hg1, hll, hlm, hm, hratio, hsig, hzz]
    · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchg, hdeq, hdl, he2_lo, hep0, hg1, hll, hm, hratio, hsig, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hSeq, hVeq, hchg, hdeq, he2_lo, hg1, hll, hloss, ho, hpeq, hratio, hsc2, hsf, hsig, hwp]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchg, hdeq, hep0, hff, hg1, hh, hll, hloss, ho, hp, hpeq, hpl, hratio, hsc2, hsf, hsig, hyy1, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hSeq, hVeq, hcf, hchg, hdeq, he2_lo, hg1, hll, hloss, hmcap, hmp, ho, hpb2, hpeq, hratio, hsc2, hsf, hsig, hwp, hwr]
          · linarith only [hDeq, hH, hSeq, hVeq, hcf, hchg, hdeq, he2_lo, hep0, hg1, hh, hll, hloss, hmcap, hmp, ho, hpb2, hpeq, hratio, hsc2, hsf, hsig, hwp, hwr]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hH, hSeq, hVeq, hcf, hchg, hdeq, he2_lo, hep0, hg1, hh, hll, hloss, hmp, ho, hpb2, hpb_pos, hpeq, hratio, hsc2, hsf, hsig, hwp, hwr]
    · linarith only [hDeq, hH, hSeq, hVeq, hchg, hdeq, hdl, he2_lo, hep0, hg1, hll, hm, ho, hratio, hsf, hsig, hwp]
  · have he2_lo : (0 : ℤ) ≤ e2 := by clear * - ho hsf hzz; omega
    rcases hhell with ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazlo, hazhi, hll, hlm⟩ | ⟨hazlo, hazhi, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hsig, hlm⟩ | ⟨hazz, hll, hsig, hlm⟩ | ⟨hazz, hll, hsig, hlm⟩ | ⟨hazz, hll, hsig, hlm⟩ | ⟨hazlo, hazhi, hll, hsig, hlm⟩ | ⟨hazlo, hazhi, hll, hsig, hlm⟩ | ⟨hazlo, hazhi, hll, hsig, hlm⟩ | ⟨hazlo, hazhi, hll, hsig, hlm⟩ | ⟨hazz, hll, hsig⟩ | ⟨hazz, hll, hsig⟩
    · linarith only [hDeq, hSeq, hVeq, hazz, hchg, hdeq, hdl, he2_lo, hep0, hg1, hll, hm, hratio, hwp, hzd, hzz]
    · linarith only [hDeq, hP, hSeq, hVeq, hazz, hcf, hchg, hdeq, hdl, he2_lo, hep0, hg1, hll, hm, hratio, hzd, hzz]
    · linarith only [hDeq, hH, hP, hSeq, hVeq, hazz, hcf, hchg, hdeq, hdl, he2_lo, hep0, hg1, hll, hm, hratio, hzd, hzz]
    · linarith only [hDeq, hH, hP, hSeq, hVeq, hazz, hcf, hchg, hdeq, hdl, he2_lo, hep0, hg1, hll, hm, hratio, hzd, hzz]
    · linarith only [hDeq, hH, hP, hSeq, hVeq, hazz, hcf, hchg, hdeq, hdl, he2_lo, hep0, hg1, hll, hm, hratio, hzd, hzz]
    · linarith only [hDeq, hH, hP, hSeq, hVeq, hazz, hcf, hchg, hdeq, hdl, he2_lo, hep0, hg1, hll, hm, hratio, hzd, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, hazz, hchg, hdeq, hdl, he2_lo, hep0, hg1, hll, hm, hratio, hwp, hzd, hzz]
    · linarith only [hDeq, hH, hP, hSeq, hVeq, hazz, hcf, hchg, hdeq, hdl, he2_lo, hep0, hg1, hll, hm, hratio, hzd, hzz]
    · linarith only [hH, hSeq, hVeq, ha, hazz, hchg, hdeq, hdl, hep0, hg1, hll, hlm, hm, hratio, hzd, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, hazz, hchg, hdeq, hdl, he2_lo, hep0, hg1_0, hll, hlm, hm, hratio, hyd, hzd, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hSeq, hVeq, ha, hazlo, hchg, hdeq, he2_lo, hg1, hll, hlm, hloss, hpeq, hratio, hsc2, hsf, hwp, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hH, hSeq, hVeq, hazlo, hchg, hdeq, he2_lo, hep0, hg1, hll, hlm, hloss, hp, hpeq, hpl, hratio, hsc2, hsf, hwp, hzd, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hSeq, hVeq, ha, hazlo, hcf, hchg, hdeq, he2_lo, hg, hg1, hll, hlm, hmcap, hmp, hp, hpb2, hratio, hsf, hwr, hzz]
          · linarith only [hDeq, hH, hSeq, hVeq, hazlo, hcf, hchg, hdeq, he2_lo, hep0, hff, hg, hg1, hh, hll, hlm, hloss, hmp, hp, hpb2, hpeq, hratio, hsc2, hsf, hwr, hyy0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hH, hSeq, hVeq, hazlo, hcf, hchg, hdeq, he2_lo, hep0, hff, hg1, hh, hll, hlm, hmp, hp, hpb2, hpb_pos, hratio, hsf, hwr, hyy0, hzd, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hchg, hdl, he2_lo, hep0, hll, hlm, hloss, hm, hpeq, hsc2, hsf, hwp, hyd, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hchg, hdl, he2_lo, hep0, hff, hh, hll, hlm, hloss, hp, hpeq, hpl, hsc2, hsf, hwp, hyd, hyy1, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hcf, hchg, hdl, he2_lo, hep0, hg, hll, hlm, hmp, hpb2, hsc1, hsf, hwp, hwr, hyd, hzz]
          · linarith only [hDeq, hcf, hchg, hdl, he2_lo, hep0, hff, hg1, hh, hll, hloss, hmp, hp, hpb2, hpeq, hsc1, hsc2, hsf, hwr, hyy0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hcf, hchg, hdl, he2_lo, hep0, hh, hll, hlm, hloss, hmp, hpb2, hpb_pos, hpeq, hsc2, hsf, hwp, hwr, hyd, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hchg, hdeq, he2_lo, hg1, hll, hlm, hloss, hpeq, hratio, hsc2, hsf, hwp, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hH, hSeq, hVeq, hazz, hchg, hdeq, he2_lo, hep0, hg1, hll, hlm, hloss, hp, hpeq, hpl, hratio, hsc2, hsf, hwp, hzd, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hcf, hchg, hdeq, he2_lo, hg, hg1, hll, hlm, hmcap, hmp, hp, hpb2, hratio, hsf, hwr, hzz]
          · linarith only [hDeq, hH, hSeq, hVeq, hazz, hcf, hchg, hdeq, he2_lo, hep0, hff, hg, hg1, hh, hll, hlm, hloss, hmp, hp, hpb2, hpeq, hratio, hsc2, hsf, hwr, hyy0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hH, hSeq, hVeq, hazz, hcf, hchg, hdeq, he2_lo, hep0, hff, hg1, hh, hll, hlm, hmp, hp, hpb2, hpb_pos, hratio, hsf, hwr, hyy0, hzd, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hchg, hdl, he2_lo, hep0, hll, hlm, hloss, hm, hpeq, hsc2, hsf, hwp, hyd, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hP, hcf, hchg, hdl, he2_lo, hep0, hff, hg1, hh, hll, hloss, hp, hpeq, hpl, hsc2, hsf, hyy1, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hcf, hchg, hdl, he2_lo, hep0, hg, hg1, hll, hmp, hpb2, hsc1, hsf, hwp, hwr, hzz]
          · linarith only [hDeq, hcf, hchg, hdl, he2_lo, hep0, hff, hg1, hh, hll, hloss, hmp, hp, hpb2, hpeq, hsc1, hsc2, hsf, hwr, hyy0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hcf, hchg, hdl, he2_lo, hep0, hg1, hh, hll, hloss, hmp, hpb2, hpb_pos, hpeq, hsc2, hsf, hwp, hwr, hzz]
    · linarith only [hH, hazz, hsig, hzd]
    · linarith only [hH, hazz, hsig, hzd]
    · linarith only [hH, hSeq, hVeq, ha, hchg, hdeq, hdl, hep0, hg1, hll, hlm, hm, hratio, hsig, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, hazz, hchg, hdeq, hdl, he2_lo, hep0, hg1, hll, hlm, hm, hratio, hsig, hyd, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchg, hdeq, he2_lo, hg1, hll, hloss, hpeq, hratio, hsc2, hsf, hsig, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchg, hdeq, he2_lo, hep0, hg1, hll, hlm, hloss, hp, hpeq, hpl, hratio, hsc2, hsf, hsig, hzd, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchg, hdeq, he2_lo, hg, hg1, hll, hmp, hpb2, hratio, hsig, hzz]
          · linarith only [hDeq, hH, hSeq, hVeq, hcf, hchg, hdeq, he2_lo, hep0, hff, hg1, hh, hll, hlm, hloss, hmp, hp, hpb2, hpeq, hratio, hsc2, hsf, hsig, hwr, hyy0, hzd, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hH, hSeq, hVeq, hcf, hchg, hdeq, he2_lo, hep0, hff, hg1, hh, hll, hlm, hmp, hp, hpb2, hpb_pos, hratio, hsf, hsig, hwr, hyy0, hzd, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hSeq, hVeq, hchg, hdeq, he2_lo, hll, hlm, hloss, hpeq, hratio, hsc2, hsf, hsig, hwp, hyd, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hH, hSeq, hVeq, hchg, hdeq, he2_lo, hep0, hff, hh, hll, hlm, hloss, hp, hpeq, hpl, hratio, hsc2, hsf, hsig, hwp, hyd, hyy1, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hSeq, hVeq, hcf, hchg, hdeq, he2_lo, hg, hg1, hll, hlm, hmp, hpb2, hratio, hsig, hyd, hzz]
          · linarith only [hDeq, hH, hSeq, hVeq, hcf, hchg, hdeq, he2_lo, hep0, hff, hg1, hh, hll, hloss, hmp, hp, hpb2, hpeq, hratio, hsc1, hsc2, hsf, hsig, hwr, hyy0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hH, hSeq, hVeq, hcf, hchg, hdeq, he2_lo, hep0, hg1, hh, hll, hlm, hloss, hmp, hpb2, hpb_pos, hpeq, hratio, hsc2, hsf, hsig, hwr, hyd, hzz]
    · linarith only [hH, hSeq, hVeq, ha, hazlo, hchg, hdeq, hdl, hep0, hg1, hll, hlm, hm, hratio, hsig, hzz]
    · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchg, hdeq, hdl, he2_lo, hep0, hg1, hll, hm, hratio, hsig, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hSeq, hVeq, hchg, hdeq, he2_lo, hg1, hll, hloss, hpeq, hratio, hsc2, hsf, hsig, hwp, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchg, hdeq, he2_lo, hep0, hff, hg1, hh, hll, hloss, hp, hpeq, hpl, hratio, hsc2, hsf, hsig, hyy1, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hSeq, hVeq, hcf, hchg, hdeq, he2_lo, hg, hg1, hll, hmp, hpb2, hratio, hsig, hwp, hzz]
          · linarith only [hDeq, hH, hSeq, hVeq, hcf, hchg, hdeq, he2_lo, hep0, hff, hg1, hh, hll, hloss, hmp, hp, hpb2, hpeq, hratio, hsc1, hsc2, hsf, hsig, hwr, hyy0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hH, hSeq, hVeq, hcf, hchg, hdeq, he2_lo, hep0, hg1, hh, hll, hloss, hmp, hpb2, hpb_pos, hpeq, hratio, hsc2, hsf, hsig, hwp, hwr, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, hchg, hdeq, hdl, he2_lo, hep0, hg1, hll, hm, hratio, hsig, hwp, hzz]
  · have he2_lo : (0 : ℤ) ≤ e2 := by clear * - ho hsf hzz; omega
    rcases hhell with ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazlo, hazhi, hll, hlm⟩ | ⟨hazlo, hazhi, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hsig, hlm⟩ | ⟨hazz, hll, hsig, hlm⟩ | ⟨hazz, hll, hsig, hlm⟩ | ⟨hazz, hll, hsig, hlm⟩ | ⟨hazlo, hazhi, hll, hsig, hlm⟩ | ⟨hazlo, hazhi, hll, hsig, hlm⟩ | ⟨hazlo, hazhi, hll, hsig, hlm⟩ | ⟨hazlo, hazhi, hll, hsig, hlm⟩ | ⟨hazz, hll, hsig⟩ | ⟨hazz, hll, hsig⟩
    · linarith only [hH, hSeq, hVeq, ha, hazz, hchgLo, hdeq, hdl, hep0, hg1, hll, hlm, hm, hratio, hzd0, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, hazz, hchgLo, hdeq, hdl, hep0, hg1, hll, hlm, hm, ho, hratio, hsf, hyd, hzd, hzz]
    · linarith only [hH, hSeq, hVeq, ha, hazz, hchg, hdeq, hdl, hep0, hg1, hll, hlm, hm, hratio, hzd0, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, hazz, hchgLo, hdeq, hdl, hep0, hg1, hll, hlm, hm, ho, hratio, hsf, hyd, hzd, hzz]
    · linarith only [hH, hSeq, hVeq, ha, hazz, hchgLo, hdeq, hdl, hep0, hg1, hll, hlm, hm, hratio, hzd0, hzz]
    · linarith only [hDeq, hP, hSeq, hVeq, hazz, hcf, hchgLo, hdeq, hdl, hep0, hg1, hll, hm, ho, hratio, hsf, hzd0, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hchgLo, hdeq, hdl, he2_lo, hep0, hg1, hlm, hm, hratio, hwp, hzd0, hzz]
    · linarith only [hDeq, hH, hP, hSeq, hVeq, hazz, hcf, hchgLo, hdeq, hdl, hep0, hg1, hll, hm, ho, hratio, hsf, hzd0, hzz]
    · linarith only [hH, hSeq, hVeq, ha, hazz, hchg, hdeq, hdl, hep0, hg1, hll, hlm, hm, hratio, hzd0, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, hazz, hchg, hdeq, hdl, he2_lo, hep0, hg1, hll, hlm, hm, ho, hratio, hsf, hyd, hzd0]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hSeq, hVeq, ha, hazlo, hchg, hdeq, hg1, hll, hlm, hloss, hpeq, hratio, hsc2, hsf, hzd0, hzz]
      · linarith only [hDeq, hH, hSeq, hVeq, ha, hazhi, hchg, hdeq, hdl, hep0, hg1, hll, hlm, hloss, hmcap, hpeq, hratio, hsc2, hsf, hzd, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, hazhi, hchg, hdeq, hdl, he2_lo, hep0, hg1, hll, hlm, hm, hratio, hyd, hzd, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hchg, hdeq, hg1, hll, hlm, hloss, hpeq, hratio, hsc2, hsf, hzd0, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hchgLo, hdeq, hep0, hg1, hll, hlm, hloss, hp, hpeq, hpl, hratio, hsc2, hsf, hzd0, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hcf, hchgLo, hdeq, hg1, hll, hloss, hmcap, hmp, hp, hpb2, hpeq, hratio, hsc2, hsf, hwr, hzd0, hzz]
          · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hcf, hchgLo, hdeq, hep0, hg1, hh, hll, hlm, hloss, hmp, hp, hpb2, hpeq, hratio, hsc2, hsf, hwr, hzd0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hcf, hchgLo, hdeq, hep0, hg1, hh, hll, hlm, hmp, hp, hpb2, hpb_pos, hratio, hsf, hwr, hzd0, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hSeq, hVeq, hazz, hchg, hdeq, he2_lo, hg1, hll, hlm, hloss, ho, hpeq, hratio, hsc2, hsf, hyd, hzd0]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hH, hSeq, hVeq, hazz, hchgLo, hdeq, he2_lo, hep0, hff, hg1, hh, hll, hlm, hloss, ho, hp, hpeq, hpl, hratio, hsc2, hsf, hyd, hyy1, hzd0]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hcf, hchgLo, hdl, he2_lo, hep0, hff, hg1, hh, hll, hlm, hmcap, hmp, ho, hp, hpb2, hsf, hwr, hyd, hyy1]
          · linarith only [hDeq, hH, hcf, hchgLo, hdl, he2_lo, hep0, hff, hg1, hh, hll, hlm, hmcap, hmp, ho, hp, hpb2, hsf, hwr, hyd, hyy1]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hH, hcf, hchgLo, hdl, he2_lo, hep0, hff, hg1, hh, hll, hlm, hmp, ho, hp, hpb2, hpb_pos, hsf, hwr, hyd, hyy1]
    · linarith only [hH, hazz, hsig, hzd0]
    · linarith only [hH, hazz, hsig, hzd0]
    · linarith only [hH, hSeq, hVeq, ha, hchg, hdeq, hdl, hep0, hg1, hll, hlm, hm, hratio, hsig, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hdeq, hdl, hep0, hg1, hll, hlm, hm, ho, hratio, hsf, hsig, hyd, hzd0, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hSeq, hVeq, ha, hchgLo, hdeq, hg1, hll, hlm, hloss, hpeq, hratio, hsc2, hsf, hsig, hzd0, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hH, hSeq, hVeq, ha, hazlo, hchgLo, hdeq, hep0, hg1, hll, hlm, hloss, hp, hpeq, hpl, hratio, hsc2, hsf, hzd0, hzz]
        · linarith only [hDeq, hSeq, hVeq, ha, hazhi, hchgLo, hdeq, hdl, hep0, hg1, hll, hlm, hloss, hp, hpeq, hratio, hsc2, hsf, hzd0, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, hazhi, hchg, hdeq, hdl, hep0, hg1, hll, hlm, hm, ho, hratio, hsf, hyd, hzd0, hzz]
    · linarith only [hH, hazlo, hsig, hzd0]
    · linarith only [hH, hazlo, hsig, hzd0]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hP, hSeq, hVeq, hazz, hcf, hchgLo, hdeq, hg1, hll, hloss, ho, hpeq, hratio, hsc2, hsf, hzd0, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hchgLo, hdeq, he2_lo, hep0, hff, hg1, hll, hloss, ho, hp, hpb1, hpeq, hratio, hsc2, hsf, hwp, hyy1, hzd0]
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, hazz, hchgLo, hcr1, hdeq, he2_lo, hep0, hg1, hll, hloss, hmcap, hp, hpeq, hratio, hsc2, hsf, hwp, hwr, hzd0]
            · linarith only [hDeq, hH, hSeq, hVeq, hazz, hchgLo, hcr1, hcr2, hdeq, hep0, hff, hg1, hh, hll, ho, hpl, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hazz, hchgLo, hcr1, hcr2, hdeq, he2_lo, hep0, hff, hg1, hh, hll, ho, hpl, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, hazz, hchgLo, hcr1, hdeq, hep0, hg1, hh, hll, hloss, hp, hpb2, hpb_pos, hpeq, hratio, hsc2, hsf, hwr, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hazz, hchgLo, hcr1, hcr2, hdeq, hep0, hff, hg1, hh, hll, ho, hpl, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hazz, hchgLo, hcr1, hcr2, hdeq, hep0, hff, hg1, hh, hll, ho, hpl, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hcf, hchgLo, hdeq, hg1, hll, hloss, hmcap, hmp, hp, hpb2, hpeq, hratio, hsc2, hsf, hwr, hzd0, hzz]
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, hazz, hcf, hchgLo, hcr1, hdeq, hep0, hg1, hh, hll, hloss, hmcap, hmp, hpb2, hpeq, hratio, hsc2, hsf, hwr, hzd0, hzz]
            · linarith only [hDeq, hH, hcf, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hll, hmp, ho, hp, hpb2, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hcf, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hll, hmp, ho, hp, hpb2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, hazz, hcf, hchgLo, hcr1, hdeq, hep0, hg1, hh, hll, hloss, hmp, hpb2, hpb_pos, hpeq, hratio, hsc2, hsf, hwr, hzd0, hzz]
            · linarith only [hDeq, hH, hcf, hchgLo, hcr1, hdl, hep0, hff, hg1, hh, hll, hmp, ho, hp, hpb2, hpb_pos, hsf, hwr, hyd, hyy1, hzz]
            · linarith only [hDeq, hH, hchgLo, hcr1, hcr2, hdl, he2_lo, hep0, hff, hg1, hh, hll, hp, hpb2, hpb_pos, hsf, hwr, hyd, hyy1, hzd0, hzz]
    · linarith only [hH, hazz, hsig, hzd0]
  · have he2_lo : (0 : ℤ) ≤ e2 := by clear * - ho hsf hzz; omega
    rcases hhell with ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazlo, hazhi, hll, hlm⟩ | ⟨hazlo, hazhi, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hsig, hlm⟩ | ⟨hazz, hll, hsig, hlm⟩ | ⟨hazz, hll, hsig, hlm⟩ | ⟨hazz, hll, hsig, hlm⟩ | ⟨hazlo, hazhi, hll, hsig, hlm⟩ | ⟨hazlo, hazhi, hll, hsig, hlm⟩ | ⟨hazlo, hazhi, hll, hsig, hlm⟩ | ⟨hazlo, hazhi, hll, hsig, hlm⟩ | ⟨hazz, hll, hsig⟩ | ⟨hazz, hll, hsig⟩
    · linarith only [hH, hSeq, hVeq, ha, hazz, hchgLo, hdeq, hdl, hep0, hg1, hll, hlm, hm, hratio, hzd, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, hazz, hchgLo, hdeq, hdl, hep0, hg1, hll, hlm, hm, ho, hratio, hsf, hyd, hzd, hzz]
    · linarith only [hH, hSeq, hVeq, ha, hazz, hchgLo, hdeq, hdl, hep0, hg1, hll, hlm, hm, hratio, hzd0, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, hazz, hchgLo, hdeq, hdl, hep0, hg1, hll, hlm, hm, ho, hratio, hsf, hyd, hzd, hzz]
    · linarith only [hH, hSeq, hVeq, ha, hazz, hchgLo, hdeq, hdl, hep0, hg1, hll, hlm, hm, hratio, hzd0, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, hazz, hchgLo, hdeq, hdl, hep0, hg1, hll, hlm, hm, ho, hratio, hsf, hyd, hzd0, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hchgLo, hdeq, hdl, he2_lo, hep0, hg1, hlm, hm, hratio, hwp, hzd0, hzz]
    · linarith only [hDeq, hH, hP, hSeq, hVeq, hazz, hcf, hchgLo, hdeq, hdl, hep0, hg1, hlm, hm, ho, hratio, hsf, hyd, hzd0, hzz]
    · linarith only [hH, hSeq, hVeq, ha, hazz, hchgLo, hdeq, hdl, hep0, hg1, hll, hlm, hm, hratio, hzd, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, hazz, hchgLo, hdeq, hdl, he2_lo, hep0, hg1, hll, hlm, hm, hratio, hyd, hzd0, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hSeq, hVeq, ha, hazlo, hchgLo, hdeq, hg1, hll, hlm, hloss, hpeq, hratio, hsc2, hsf, hzd0, hzz]
      · linarith only [hDeq, hH, hSeq, hVeq, ha, hazhi, hchgLo, hdeq, hdl, hep0, hg1, hll, hlm, hloss, hmcap, hpeq, hratio, hsc2, hsf, hzd0, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, hazhi, hchgLo, hdeq, hdl, he2_lo, hep0, hg1, hll, hlm, hm, hratio, hyd, hzd0, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hchgLo, hdeq, hg1, hll, hlm, hloss, hpeq, hratio, hsc2, hsf, hzd0, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hchgLo, hdeq, hep0, hg1, hll, hlm, hloss, hp, hpeq, hpl, hratio, hsc2, hsf, hzd0, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, ha, hcf, hchgLo, hdl, hep0, hg1, hll, hloss, hmcap, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
          · linarith only [hDeq, hH, hSeq, hVeq, ha, hcf, hchgLo, hdeq, hdl, hep0, hg1, hh, hll, hlm, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzd0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hH, hSeq, hVeq, ha, hcf, hchgLo, hdeq, hdl, hep0, hg1, hh, hll, hlm, hmp, hp, hpb2, hpb_pos, hsf, hwr, hzd0, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hSeq, hVeq, hazz, hchgLo, hdeq, he2_lo, hg1, hll, hlm, hloss, ho, hpeq, hratio, hsc2, hsf, hyd, hzd0]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hH, hSeq, hVeq, hazz, hchgLo, hdeq, he2_lo, hep0, hff, hg1, hh, hll, hlm, hloss, ho, hp, hpeq, hpl, hratio, hsc2, hsf, hyd, hyy1, hzd0]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hcf, hchgLo, hdl, he2_lo, hff, hg1, hh, hll, hlm, hmcap, hmp, ho, hp, hpb1, hpb2, hsf, hwr, hyd, hyy1]
          · linarith only [hDeq, hH, hcf, hchgLo, hdl, he2_lo, hep0, hff, hg1, hh, hll, hlm, hmcap, hmp, ho, hp, hpb2, hsf, hwr, hyd, hyy1]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hH, hcf, hchgLo, hdl, he2_lo, hep0, hff, hg1, hh, hll, hlm, hmp, ho, hp, hpb2, hpb_pos, hsf, hwr, hyd, hyy1]
    · linarith only [hH, hazz, hsig, hzd0]
    · linarith only [hH, hazz, hsig, hzd0]
    · linarith only [hH, hSeq, hVeq, ha, hchgLo, hdeq, hdl, hep0, hg1, hll, hlm, hm, hratio, hsig, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, hazz, hchgLo, hdeq, hdl, hep0, hg1, hll, hlm, hm, ho, hratio, hsf, hyd, hzd, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hSeq, hVeq, ha, hchgLo, hdeq, hg1, hll, hlm, hloss, hpeq, hratio, hsc2, hsf, hsig, hzd0, hzz]
      · linarith only [hDeq, hH, hSeq, hVeq, ha, hazhi, hchgLo, hdeq, hdl, hep0, hg1, hll, hlm, hloss, hmcap, hpeq, hratio, hsc2, hsf, hzd0, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, hazhi, hchgLo, hdeq, hdl, he2_lo, hep0, hg1, hll, hlm, hm, ho, hratio, hsf, hyd, hzd0]
    · linarith only [hH, hazlo, hsig, hzd0]
    · linarith only [hH, hazlo, hsig, hzd0]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hP, hSeq, hVeq, hazz, hcf, hchgLo, hdeq, hg1, hll, hloss, ho, hpeq, hratio, hsc2, hsf, hzd0, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hP, hSeq, hVeq, ha, hazz, hcf, hchgLo, hdeq, hep0, hff, hg1, hll, hloss, ho, hp, hpb1, hpeq, hratio, hsc2, hsf, hyy1, hzd0, hzz]
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, hazz, hchgLo, hcr1, hdeq, hep0, hg1, hh, hll, hloss, hp, hpb1, hpeq, hratio, hsc2, hsf, hwr, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hazz, hchgLo, hcr1, hcr2, hdeq, he2_lo, hep0, hff, hg1, hh, hll, hpl, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hazz, hchgLo, hcr1, hcr2, hdeq, he2_lo, hep0, hff, hg1, hh, hll, hpl, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, hazz, hchgLo, hcr1, hdeq, hep0, hg1, hh, hll, hloss, hp, hpb2, hpb_pos, hpeq, hratio, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hazz, hchgLo, hcr1, hcr2, hdeq, he2_lo, hep0, hff, hg1, hh, hll, hpl, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hazz, hchgLo, hcr1, hcr2, hdeq, he2_lo, hep0, hff, hg1, hh, hll, hpl, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, ha, hcf, hchgLo, hdl, hep0, hg1, hll, hloss, hmcap, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, ha, hchgLo, hcr1, hdl, hep0, hg1, hll, hloss, hmcap, hp, hpeq, hsc2, hsf, hwr, hzd0, hzz]
            · linarith only [hDeq, hH, hcf, hchgLo, hcr1, hcr2, hdl, he2_lo, hep0, hff, hg1, hh, hll, hmp, ho, hp, hpb2, hsf, hwr, hyd, hyy1, hzd0]
            · linarith only [hDeq, hH, hcf, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hll, hmp, ho, hp, hpb2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, ha, hchgLo, hcr1, hdl, hep0, hg1, hh, hll, hloss, hp, hpb2, hpb_pos, hpeq, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hcf, hchgLo, hcr1, hdl, he2_lo, hep0, hff, hg1, hh, hll, hmp, ho, hp, hpb2, hpb_pos, hsf, hwr, hyd, hyy1]
            · linarith only [hDeq, hH, hchgLo, hcr1, hcr2, hdl, he2_lo, hep0, hff, hg1, hh, hll, hp, hpb2, hpb_pos, hsf, hwr, hyd, hyy1, hzd0, hzz]
    · linarith only [hH, hazz, hsig, hzd0]

private theorem lossHasse6418_high_int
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
    (hhell : let LF := zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz
      let LS := g1 + yd - wp
      (az = 0 ∧ 0 ≤ Hell ∧ 4 * LF ≤ H) ∨
      (az = 0 ∧ 0 ≤ Hell ∧ 4 * LS ≤ H) ∨
      (az = 0 ∧ 2 * H ≤ Hell ∧ 4 * LF ≤ 3 * H) ∨
      (az = 0 ∧ 2 * H ≤ Hell ∧ 4 * LS ≤ 3 * H) ∨
      (az = 0 ∧ 4 * H ≤ Hell ∧ 4 * LF ≤ 5 * H) ∨
      (az = 0 ∧ 4 * H ≤ Hell ∧ 4 * LS ≤ 5 * H) ∨
      (az = 0 ∧ 6 * H ≤ Hell ∧ 4 * LF - H ≤ Hell) ∨
      (az = 0 ∧ 6 * H ≤ Hell ∧ 4 * LS - H ≤ Hell) ∨
      (16 * az ≤ -2 * H ∧ 0 ≤ Hell ∧ LF ≤ 4 * az) ∨
      (16 * az ≤ -2 * H ∧ 0 ≤ Hell ∧ LS ≤ 4 * az) ∨
      (2 * H ≤ 16 * az ∧ 16 * az ≤ 4 * H ∧ 0 ≤ Hell ∧ LF ≤ 0) ∨
      (2 * H ≤ 16 * az ∧ 16 * az ≤ 4 * H ∧ 0 ≤ Hell ∧ LS ≤ 0) ∨
      (6 * H ≤ 16 * az ∧ 0 ≤ Hell ∧ LF ≤ 0) ∨
      (6 * H ≤ 16 * az ∧ 0 ≤ Hell ∧ LS ≤ 0) ∨
      (16 * az ≤ -H ∧ -H ≤ Hell ∧ H ≤ 16 * az - 4 * zd ∧ LF ≤ 4 * az) ∨
      (16 * az ≤ -H ∧ -H ≤ Hell ∧ H ≤ 16 * az - 4 * zd ∧ LS ≤ 4 * az) ∨
      (16 * az ≤ -H ∧ -H ≤ Hell ∧ H ≤ 4 * zd - 16 * az ∧ LF ≤ 4 * az) ∨
      (16 * az ≤ -H ∧ -H ≤ Hell ∧ H ≤ 4 * zd - 16 * az ∧ LS ≤ 4 * az) ∨
      (H ≤ 16 * az ∧ 16 * az ≤ 5 * H ∧ -H ≤ Hell ∧ H ≤ 16 * az - 4 * zd ∧ LF ≤ 0) ∨
      (H ≤ 16 * az ∧ 16 * az ≤ 5 * H ∧ -H ≤ Hell ∧ H ≤ 16 * az - 4 * zd ∧ LS ≤ 0) ∨
      (H ≤ 16 * az ∧ 16 * az ≤ 5 * H ∧ -H ≤ Hell ∧ H ≤ 4 * zd - 16 * az ∧ LF ≤ 0) ∨
      (H ≤ 16 * az ∧ 16 * az ≤ 5 * H ∧ -H ≤ Hell ∧ H ≤ 4 * zd - 16 * az ∧ LS ≤ 0) ∨
      (7 * H ≤ 16 * az ∧ -H ≤ Hell ∧ H ≤ 16 * az - 4 * zd) ∨
      (7 * H ≤ 16 * az ∧ -H ≤ Hell ∧ H ≤ 4 * zd - 16 * az)) :
    71 * g1 - 63 * R ≤ 12 * k + 218 * x + 66 * zz + 9 * chg + 2 * Hell + (0) := by
  suffices hgoal : 71 * g1 - 63 * R - (12 * k + 218 * x + 66 * zz + 9 * chg + 2 * Hell) ≤ (0) by linarith only [hgoal]
  dsimp only at hhell
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
  · have he2_lo : (0 : ℤ) ≤ e2 := by clear * - ho hsf hzz; omega
    rcases hhell with ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazlo, hazhi, hll, hlm⟩ | ⟨hazlo, hazhi, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hsig, hlm⟩ | ⟨hazz, hll, hsig, hlm⟩ | ⟨hazz, hll, hsig, hlm⟩ | ⟨hazz, hll, hsig, hlm⟩ | ⟨hazlo, hazhi, hll, hsig, hlm⟩ | ⟨hazlo, hazhi, hll, hsig, hlm⟩ | ⟨hazlo, hazhi, hll, hsig, hlm⟩ | ⟨hazlo, hazhi, hll, hsig, hlm⟩ | ⟨hazz, hll, hsig⟩ | ⟨hazz, hll, hsig⟩
    · linarith only [hDeq, hSeq, hVeq, hazz, hchg, hdeq, hdl, he2_lo, hep0, hg1, hll, hm, hratio, hwp, hzd, hzz]
    · linarith only [hDeq, hP, hSeq, hVeq, hazz, hcf, hchg, hdeq, hdl, hep0, hg1, hll, hm, ho, hratio, hsf, hzd, hzz]
    · linarith only [hDeq, hH, hP, hSeq, hVeq, hazz, hcf, hchg, hdeq, hdl, hep0, hg1, hll, hm, ho, hratio, hsf, hzd, hzz]
    · linarith only [hDeq, hH, hP, hSeq, hVeq, hazz, hcf, hchg, hdeq, hdl, hep0, hg1, hll, hm, ho, hratio, hsf, hzd, hzz]
    · linarith only [hDeq, hH, hP, hSeq, hVeq, hazz, hcf, hchg, hdeq, hdl, he2_lo, hep0, hg1, hll, hm, hratio, hzd, hzz]
    · linarith only [hDeq, hH, hP, hSeq, hVeq, hazz, hcf, hchg, hdeq, hdl, hep0, hg1, hll, hm, ho, hratio, hsf, hzd, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hchg, hdeq, he2_lo, hg1, hll, hratio, hres, hwp, hzd, hzz]
    · linarith only [hDeq, hH, hP, hSeq, hVeq, ha, hazz, hcf, hchg, hdeq, hg1, hll, ho, hratio, hres, hsf, hzd, hzz]
    · linarith only [hH, hSeq, hVeq, ha, hazz, hchg, hdeq, hg1, hll, hlm, hratio, hres, hzd, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hchg, hdeq, he2_lo, hg1, hll, hlm, hratio, hres, hyd, hzd, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hP, hSeq, hVeq, ha, hazlo, hcf, hchg, hdeq, hg1, hll, hlm, hloss, ho, hpeq, hratio, hsc2, hsf, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hH, hP, hSeq, hVeq, ha, hazlo, hcf, hchg, hdeq, he2_lo, hep0, hll, hlm, hloss, ho, hp, hpeq, hpl, hratio, hsc2, hsf, hzd]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hSeq, hVeq, ha, hazlo, hcf, hchg, hdeq, he2_lo, hg1, hll, hlm, hloss, hmcap, hmp, ho, hpb2, hpeq, hratio, hsc2, hsf, hwp, hwr]
          · linarith only [hDeq, hH, hSeq, hVeq, ha, hazlo, hcf, hchg, hdeq, hep0, hg1, hh, hll, hlm, hm, hmcap, hmp, hp, hpb2, hratio, hsf, hwr, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hH, hP, hSeq, hVeq, ha, hazlo, hcf, hchg, hdeq, hep0, hg1, hh, hll, hlm, hmp, ho, hp, hpb2, hpb_pos, hratio, hsf, hwr, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hSeq, ha, hchg, he2_lo, hg1, hll, hloss, ho, hpeq, hres, hsc2, hsf, hwp]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, ha, hchg, hdl, he2_lo, hep0, hll, hlm, hloss, ho, hp, hpeq, hpl, hsc2, hsf, hwp, hyd]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hcf, hchg, hdl, he2_lo, hep0, hll, hlm, hloss, hmcap, hmp, ho, hpb2, hpeq, hsc2, hsf, hwp, hwr, hyd]
          · linarith only [hDeq, ha, hcf, hchg, hdl, he2_lo, hep0, hh, hll, hlm, hmcap, hmp, ho, hp, hpb2, hsf, hwp, hwr, hyd]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hP, ha, hcf, hchg, hdl, hep0, hh, hll, hlm, hmp, ho, hp, hpb2, hpb_pos, hsf, hwr, hyd, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hchg, hdeq, he2_lo, hg1, hll, hlm, hloss, hpeq, hratio, hsc2, hsf, hwp, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hH, hSeq, hVeq, ha, hazz, hchg, hdeq, hep0, hg1_0, hll, hlm, hm, hpl, hratio, hzd, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hcf, hchg, hdeq, hg1, hll, hlm, hloss, hmcap, hmp, hp, hpb2, hpeq, hratio, hsc2, hsf, hwr, hzz]
          · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hcf, hchg, hdeq, hep0, hg1, hh, hll, hlm, hloss, hmcap, hmp, hp, hpb2, hpeq, hratio, hsc2, hsf, hwr, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hH, hP, hSeq, hVeq, ha, hazz, hcf, hchg, hdeq, hep0, hff, hg1, hll, hlm, hmp, ho, hp, hpb2, hpb_pos, hratio, hsf, hwr, hyy0, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hchg, hdl, he2_lo, hep0, hll, hlm, hloss, hm, hpeq, hsc2, hsf, hwp, hyd, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, ha, hchg, hdl, he2_lo, hep0, hll, hlm, hloss, ho, hp, hpeq, hpl, hsc2, hsf, hwp, hyd]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, ha, hcf, hchg, hdl, he2_lo, hep0, hll, hlm, hmcap, hmp, ho, hp, hpb2, hsf, hwp, hwr, hyd]
          · linarith only [hDeq, ha, hcf, hchg, hdl, he2_lo, hep0, hh, hll, hlm, hmcap, hmp, ho, hp, hpb2, hsf, hwp, hwr, hyd]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, ha, hcf, hchg, hdl, he2_lo, hep0, hh, hll, hlm, hmp, ho, hp, hpb2, hpb_pos, hsf, hwp, hwr, hyd]
    · linarith only [hH, hazz, hsig, hzd]
    · linarith only [hH, hazz, hsig, hzd]
    · linarith only [hH, hSeq, hVeq, ha, hchg, hdeq, hg1, hll, hlm, hratio, hres, hsig, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hchg, hdeq, hg1_0, hll, hlm, ho, hratio, hres, hsf, hsig, hyd, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hP, hSeq, hVeq, ha, hcf, hchg, hdeq, he2_lo, hg1, hll, hlm, hloss, hpeq, hratio, hsc2, hsf, hsig, hzd]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hH, hP, hSeq, hVeq, ha, hcf, hchg, hdeq, he2_lo, hep0, hll, hlm, hloss, ho, hp, hpeq, hpl, hratio, hsc2, hsf, hsig, hzd]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hP, hSeq, hVeq, ha, hcf, hchg, hdeq, he2_lo, hg1, hll, hmcap, hmp, hp, hpb2, hratio, hsf, hsig, hwr, hzz]
          · linarith only [hDeq, hH, hSeq, hVeq, ha, hcf, hchg, hdeq, hep0, hg1, hh, hll, hlm, hm, hmp, hpb2, hratio, hsf, hsig, hwr, hzd, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchg, hdeq, hep0, hg1, hh, hll, hlm, hmp, ho, hp, hpb2, hpb_pos, hratio, hsf, hsig, hwr, hzd, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hSeq, hVeq, hchg, hdeq, he2_lo, hll, hlm, hloss, hpeq, hratio, hsc2, hsf, hsig, hwp, hyd, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hdeq, he2_lo, hep0, hll, hlm, hloss, ho, hp, hpeq, hpl, hratio, hsc2, hsf, hsig, hwp, hyd]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hSeq, hVeq, ha, hcf, hchg, hdeq, hg1, hll, hm, hmcap, hmp, hp, hpb2, hratio, hsf, hsig, hwr, hzz]
          · linarith only [hDeq, hH, hSeq, hVeq, ha, hcf, hchg, hdeq, hep0, hg1, hh, hll, hlm, hloss, hmp, ho, hp, hpb2, hpeq, hratio, hsc2, hsf, hsig, hwr, hyd, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hH, hSeq, hVeq, ha, hcf, hchg, hdeq, hep0, hg1, hh, hll, hlm, hmp, ho, hp, hpb2, hpb_pos, hratio, hsf, hsig, hwr, hyd, hzz]
    · linarith only [hH, hSeq, hVeq, ha, hazlo, hchg, hdeq, hg1, hll, hlm, hratio, hres, hsig, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, hchg, hdeq, hdl, he2_lo, hep0, hg1, hll, hlm, hm, hratio, hsig, hyd, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hSeq, hVeq, hchg, hdeq, he2_lo, hg1, hll, hloss, hpeq, hratio, hsc2, hsf, hsig, hwp, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hdeq, he2_lo, hep0, hg1, hll, hloss, ho, hp, hpeq, hpl, hratio, hsc2, hsf, hsig, hwp]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hSeq, hVeq, hcf, hchg, hdeq, he2_lo, hg1, hll, hloss, hmcap, hmp, hpb2, hpeq, hratio, hsc2, hsf, hsig, hwp, hwr, hzz]
          · linarith only [hDeq, hH, hSeq, hVeq, hcf, hchg, hdeq, he2_lo, hep0, hg1, hh, hll, hloss, hmcap, hmp, hpb2, hpeq, hratio, hsc2, hsf, hsig, hwp, hwr, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hH, hSeq, hVeq, ha, hcf, hchg, hdeq, he2_lo, hep0, hg1, hh, hll, hmp, ho, hp, hpb2, hpb_pos, hratio, hsf, hsig, hwp, hwr]
    · linarith only [hDeq, hH, hSeq, hVeq, hchg, hdeq, hdl, he2_lo, hep0, hg1, hll, hm, hratio, hsig, hwp, hzz]
  · have he2_lo : (0 : ℤ) ≤ e2 := by clear * - ho hsf hzz; omega
    rcases hhell with ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazlo, hazhi, hll, hlm⟩ | ⟨hazlo, hazhi, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hsig, hlm⟩ | ⟨hazz, hll, hsig, hlm⟩ | ⟨hazz, hll, hsig, hlm⟩ | ⟨hazz, hll, hsig, hlm⟩ | ⟨hazlo, hazhi, hll, hsig, hlm⟩ | ⟨hazlo, hazhi, hll, hsig, hlm⟩ | ⟨hazlo, hazhi, hll, hsig, hlm⟩ | ⟨hazlo, hazhi, hll, hsig, hlm⟩ | ⟨hazz, hll, hsig⟩ | ⟨hazz, hll, hsig⟩
    · linarith only [hH, hSeq, hVeq, ha, hazz, hchg, hdeq, hg1, hll, hlm, hratio, hres, hzd0, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hchg, hdeq, he2_lo, hg1, hll, hlm, hratio, hres, hyd, hzd0, hzz]
    · linarith only [hH, hSeq, hVeq, ha, hazz, hchg, hdeq, hg1, hll, hlm, hratio, hres, hzd0, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hchg, hdeq, he2_lo, hg1, hll, hlm, hratio, hres, hyd, hzd0, hzz]
    · linarith only [hH, hSeq, hVeq, ha, hazz, hchgLo, hdeq, hg1, hll, hlm, hratio, hres, hzd0, hzz]
    · linarith only [hDeq, hP, hSeq, hVeq, ha, hazz, hcf, hchg, hdeq, he2_lo, hg1, hll, hratio, hres, hzd0, hzz]
    · linarith only [hDeq, hH, hP, hSeq, hVeq, ha, hazz, hcf, hchg, hdeq, he2_lo, hg1, hlm, hratio, hres, hzd0, hzz]
    · linarith only [hDeq, hH, hP, hSeq, hVeq, ha, hazz, hcf, hchgLo, hdeq, he2_lo, hg1, hll, hratio, hres, hzd0, hzz]
    · linarith only [hH, hSeq, hVeq, ha, hazz, hchgLo, hdeq, hg1, hll, hlm, hratio, hres, hzd0, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hchg, hdeq, he2_lo, hg1, hll, hlm, hratio, hres, hyd, hzd0, hzz]
    · linarith only [hH, hSeq, hVeq, ha, hazhi, hchg, hdeq, hg1, hll, hlm, hratio, hres, hzd0, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, ha, hazhi, hchgLo, hdeq, he2_lo, hg1, hll, hlm, hratio, hres, hyd, hzd0, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hchgLo, hdeq, hg1, hll, hlm, hloss, hpeq, hratio, hsc2, hsf, hzd0, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hchgLo, hdeq, hep0, hg1, hll, hlm, hloss, hp, hpeq, hpl, hratio, hsc2, hsf, hzd0, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hcf, hchgLo, hdeq, hg1, hll, hloss, hmcap, hmp, hp, hpb2, hpeq, hratio, hsc2, hsf, hwr, hzd0, hzz]
          · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hcf, hchgLo, hdeq, he2_lo, hep0, hff, hg1, hll, hlm, hmp, hp, hpb1, hpb2, hratio, hsf, hwr, hyy0, hzd0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hcf, hchgLo, hdeq, he2_lo, hep0, hff, hg1, hll, hlm, hmp, hp, hpb2, hpb_pos, hratio, hsf, hwr, hyy0, hzd0, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hSeq, hVeq, hazz, hchgLo, hdeq, he2_lo, hg1, hll, hlm, hloss, hpeq, hratio, hsc2, hsf, hyd, hzd0, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hchgLo, hdeq, he2_lo, hep0, hg, hg1, hll, hlm, hpl, hratio, hsc1, hsf, hwr, hyd, hzd0, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, ha, hcf, hchgLo, hdl, he2_lo, hep0, hg1, hll, hlm, hmcap, hmp, hp, hpb2, hsf, hwr, hyd, hzz]
          · linarith only [hDeq, hH, ha, hcf, hchgLo, hdl, he2_lo, hep0, hff, hg1, hll, hlm, hmp, hp, hpb1, hpb2, hsf, hwr, hyd, hyy0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hH, ha, hcf, hchgLo, hdl, he2_lo, hep0, hff, hg1, hll, hlm, hmp, hp, hpb2, hpb_pos, hsf, hwr, hyd, hyy0, hzz]
    · linarith only [hH, hazz, hsig, hzd0]
    · linarith only [hH, hazz, hsig, hzd0]
    · linarith only [hH, hSeq, hVeq, ha, hchg, hdeq, hg1, hll, hlm, hratio, hres, hsig, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hdeq, he2_lo, hg1, hll, hlm, hratio, hres, hsig, hyd, hzd0, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hdeq, hg1, hll, hlm, hloss, hpeq, hratio, hsc2, hsf, hsig, hzd0, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hH, hSeq, hVeq, ha, hchgLo, hdeq, hep0, hg1, hll, hlm, hloss, hp, hpeq, hpl, hratio, hsc2, hsf, hsig, hzd0, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
              · rcases hep with hep_eq | hep_eq
                · clear * - hDeq hH hP hSeq hVeq ha hazhi hazlo hcf hchg hchgLo hcr1 hcr2 hdeq hdl he2_lo hep0 hep1 hep_eq hff hg hg1 hg1_0 hh hll hlm hloss hm hmcap hmp ho hoy1 hoy2 hp hpb1 hpb2 hpeq hratio hres hsc1 hsc2 hsf hsig hwp hwr hyd hyy0 hyy1 hzd hzd0 hzz
                  omega
                · linarith only [hSeq, hVeq, ha, hazhi, hchg, hcr1, hdeq, hdl, hep_eq, hg1, hll, hlm, hloss, hpeq, hratio, hsc2, hwr, hzd, hzz]
              · rcases hep with hep_eq | hep_eq
                · clear * - hDeq hH hP hSeq hVeq ha hazhi hazlo hcf hchg hchgLo hcr1 hcr2 hdeq hdl he2_lo hep0 hep1 hep_eq hff hg hg1 hg1_0 hh hll hlm hloss hm hmcap hmp ho hoy1 hoy2 hp hpb1 hpb2 hpeq hratio hres hsc1 hsc2 hsf hsig hwp hwr hyd hyy0 hyy1 hzd hzd0 hzz
                  omega
                · linarith only [hDeq, hSeq, hVeq, ha, hazhi, hchg, hdeq, hdl, hep_eq, hg1, hll, hlm, hloss, hp, hpeq, hratio, hsc2, hsf, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hazhi, hchg, hcr1, hcr2, hdeq, hdl, hep0, hff, hg1, hll, hp, hpb1, hratio, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hazhi, hchg, hcr1, hcr2, hdeq, hdl, hep0, hff, hg1, hll, hp, hpb1, hratio, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
              · linarith only [hDeq, hH, hSeq, hVeq, ha, hazhi, hcr1, hdeq, hep0, hff, hg1, hloss, hoy1, hoy2, hp, hpb1, hpeq, hratio, hres, hsc2, hsf, hwr, hzd0, hzz]
              · rcases hep with hep_eq | hep_eq
                · clear * - hDeq hH hP hSeq hVeq ha hazhi hazlo hcf hchg hchgLo hcr1 hcr2 hdeq hdl he2_lo hep0 hep1 hep_eq hff hg hg1 hg1_0 hh hll hlm hloss hm hmcap hmp ho hoy1 hoy2 hp hpb1 hpb2 hpeq hratio hres hsc1 hsc2 hsf hsig hwp hwr hyd hyy0 hyy1 hzd hzd0 hzz
                  omega
                · linarith only [hDeq, hVeq, ha, hazhi, hchgLo, hcr1, hdeq, hdl, hep_eq, hg1, hll, hlm, hloss, hp, hpeq, hratio, hsc2, hsf, hwr, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hazhi, hchgLo, hcr1, hcr2, hdeq, hdl, he2_lo, hep0, hg1, hll, hp, hratio, hsf, hwr, hyd, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hazhi, hchgLo, hcr1, hcr2, hdeq, hdl, he2_lo, hep0, hg1, hll, hp, hratio, hsf, hwr, hyd, hzd0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
              · linarith only [hDeq, hH, hSeq, hVeq, ha, hazhi, hcr1, hdeq, hep0, hff, hg1, hloss, hoy1, hoy2, hp, hpb1, hpeq, hratio, hres, hsc2, hsf, hwr, hzd0, hzz]
              · rcases hep with hep_eq | hep_eq
                · clear * - hDeq hH hP hSeq hVeq ha hazhi hazlo hcf hchg hchgLo hcr1 hcr2 hdeq hdl he2_lo hep0 hep1 hep_eq hff hg hg1 hg1_0 hh hll hlm hloss hm hmcap hmp ho hoy1 hoy2 hp hpb1 hpb2 hpb_pos hpeq hratio hres hsc1 hsc2 hsf hsig hwp hwr hyd hyy0 hyy1 hzd hzd0 hzz
                  omega
                · linarith only [hDeq, hSeq, hVeq, ha, hazhi, hchgLo, hcr1, hdeq, hdl, hep_eq, hg1, hll, hlm, hp, hratio, hsf, hwr, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hazhi, hchgLo, hcr1, hcr2, hdeq, hdl, he2_lo, hep0, hg1, hll, hp, hratio, hsf, hwr, hyd, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hazhi, hchgLo, hcr1, hcr2, hdeq, hdl, he2_lo, hep0, hg1, hll, hp, hratio, hsf, hwr, hyd, hzd0, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, ha, hazhi, hchgLo, hdeq, he2_lo, hg1, hll, hlm, hratio, hres, hyd, hzd0, hzz]
    · linarith only [hH, hazlo, hsig, hzd0]
    · linarith only [hH, hazlo, hsig, hzd0]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hSeq, hVeq, hazz, hchgLo, hdeq, he2_lo, hg1, hll, hloss, hpeq, hratio, hsc2, hsf, hwp, hzd0, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hchgLo, hdeq, he2_lo, hep0, hff, hg1, hll, hloss, hp, hpb1, hpeq, hratio, hsc2, hsf, hwp, hyy1, hzd0, hzz]
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hchgLo, hcr1, hdeq, he2_lo, hep0, hff, hg1, hll, hloss, hp, hpb1, hpeq, hratio, hsc2, hsf, hwr, hyy0, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hchgLo, hcr1, hcr2, hdeq, he2_lo, hep0, hg1, hll, hpl, hratio, hsc1, hsf, hwr, hyd, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hchgLo, hcr1, hcr2, hdeq, he2_lo, hep0, hg1, hll, hpl, hratio, hsc1, hsf, hwr, hyd, hzd0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hchgLo, hcr1, hdeq, he2_lo, hep0, hff, hg1, hll, hloss, hp, hpb2, hpb_pos, hpeq, hratio, hsc2, hsf, hwr, hyy0, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hchgLo, hcr1, hcr2, hdeq, he2_lo, hep0, hg1, hll, hpl, hratio, hsc1, hsf, hwr, hyd, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hchgLo, hcr1, hcr2, hdeq, he2_lo, hep0, hg1, hll, hpl, hratio, hsc1, hsf, hwr, hyd, hzd0, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hcf, hchgLo, hdeq, hg1, hll, hloss, hmcap, hmp, hp, hpb2, hpeq, hratio, hsc2, hsf, hwr, hzd0, hzz]
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hchgLo, hcr1, hdeq, he2_lo, hep0, hff, hg1, hll, hloss, hp, hpb1, hpeq, hratio, hsc2, hsf, hwr, hyy0, hzd, hzz]
            · linarith only [hDeq, hH, ha, hcf, hchgLo, hcr1, hdl, he2_lo, hep0, hff, hg1, hll, hmp, hp, hpb1, hpb2, hsf, hwr, hyd, hyy0, hzz]
            · linarith only [hDeq, hH, ha, hchgLo, hcr1, hcr2, hdl, he2_lo, hep0, hff, hg1, hll, hp, hpb1, hsf, hwr, hyd, hyy0, hzd0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hchgLo, hcr1, hdeq, he2_lo, hep0, hff, hg1, hll, hloss, hp, hpb2, hpb_pos, hpeq, hratio, hsc2, hsf, hwr, hyy0, hzd0, hzz]
            · linarith only [hDeq, hH, ha, hcf, hchgLo, hcr1, hdl, he2_lo, hep0, hff, hg1, hll, hmp, hp, hpb2, hpb_pos, hsf, hwr, hyd, hyy0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hchgLo, hcr1, hcr2, hdeq, he2_lo, hep0, hff, hg1, hll, hp, hpb2, hpb_pos, hratio, hsf, hwr, hyd, hyy0, hzd0, hzz]
    · linarith only [hH, hazz, hsig, hzd0]
  · have he2_lo : (0 : ℤ) ≤ e2 := by clear * - ho hsf hzz; omega
    rcases hhell with ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazlo, hazhi, hll, hlm⟩ | ⟨hazlo, hazhi, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hsig, hlm⟩ | ⟨hazz, hll, hsig, hlm⟩ | ⟨hazz, hll, hsig, hlm⟩ | ⟨hazz, hll, hsig, hlm⟩ | ⟨hazlo, hazhi, hll, hsig, hlm⟩ | ⟨hazlo, hazhi, hll, hsig, hlm⟩ | ⟨hazlo, hazhi, hll, hsig, hlm⟩ | ⟨hazlo, hazhi, hll, hsig, hlm⟩ | ⟨hazz, hll, hsig⟩ | ⟨hazz, hll, hsig⟩
    · linarith only [hH, hSeq, hVeq, ha, hazz, hchgLo, hdeq, hg1, hll, hlm, hratio, hres, hzd0, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hchgLo, hdeq, he2_lo, hg1, hll, hlm, hratio, hres, hyd, hzd0, hzz]
    · linarith only [hH, hSeq, hVeq, ha, hazz, hchgLo, hdeq, hg1, hll, hlm, hratio, hres, hzd0, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hchgLo, hdeq, he2_lo, hg1, hll, hlm, hratio, hres, hyd, hzd0, hzz]
    · linarith only [hH, hSeq, hVeq, ha, hazz, hchgLo, hdeq, hg1, hll, hlm, hratio, hres, hzd0, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hchgLo, hdeq, he2_lo, hg1, hll, hlm, hratio, hres, hyd, hzd0, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hchgLo, hdeq, he2_lo, hg1, hlm, hratio, hres, hwp, hzd, hzz]
    · linarith only [hDeq, hH, hP, hSeq, hVeq, ha, hazz, hcf, hchgLo, hdeq, he2_lo, hg1, hlm, hratio, hres, hyd, hzd0, hzz]
    · linarith only [hH, hSeq, hVeq, ha, hazz, hchgLo, hdeq, hg1, hll, hlm, hratio, hres, hzd0, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hchgLo, hdeq, he2_lo, hg1, hll, hlm, hratio, hres, hyd, hzd0, hzz]
    · linarith only [hH, hSeq, hVeq, ha, hazhi, hchgLo, hdeq, hg1, hll, hlm, hratio, hres, hzd, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, ha, hazhi, hchgLo, hdeq, he2_lo, hg1, hll, hlm, hratio, hres, hyd, hzd0, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hchgLo, hdeq, hg1, hll, hlm, hloss, hpeq, hratio, hsc2, hsf, hzd0, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hchgLo, hdeq, hep0, hg1, hll, hlm, hloss, hp, hpeq, hpl, hratio, hsc2, hsf, hzd0, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, ha, hcf, hchgLo, hdl, hep0, hg1, hll, hloss, hmcap, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
          · linarith only [hDeq, hH, hSeq, hVeq, ha, hcf, hchgLo, hdeq, hdl, he2_lo, hep0, hff, hg1, hll, hlm, hmp, hp, hpb1, hpb2, hsf, hwr, hyy0, hzd0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hH, hSeq, hVeq, ha, hcf, hchgLo, hdeq, hdl, he2_lo, hep0, hff, hg1, hll, hlm, hmp, hp, hpb2, hpb_pos, hsf, hwr, hyy0, hzd0, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hSeq, hVeq, hazz, hchgLo, hdeq, he2_lo, hg1, hll, hlm, hloss, hpeq, hratio, hsc2, hsf, hyd, hzd0, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hchgLo, hdeq, he2_lo, hep0, hg, hg1, hll, hlm, hpl, hratio, hsc1, hsf, hwr, hyd, hzd0, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, ha, hcf, hchgLo, hdl, he2_lo, hep0, hg1, hll, hlm, hmcap, hmp, hp, hpb2, hsf, hwr, hyd, hzz]
          · linarith only [hDeq, hH, ha, hcf, hchgLo, hdl, he2_lo, hep0, hff, hg1, hll, hlm, hmp, hp, hpb1, hpb2, hsf, hwr, hyd, hyy0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hH, ha, hcf, hchgLo, hdl, he2_lo, hep0, hff, hg1, hll, hlm, hmp, hp, hpb2, hpb_pos, hsf, hwr, hyd, hyy0, hzz]
    · linarith only [hH, hazz, hsig, hzd0]
    · linarith only [hH, hazz, hsig, hzd0]
    · linarith only [hH, hSeq, hVeq, ha, hchgLo, hdeq, hg1, hll, hlm, hratio, hres, hsig, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hchgLo, hdeq, he2_lo, hg1, hll, hlm, hratio, hres, hyd, hzd0, hzz]
    · linarith only [hH, hSeq, hVeq, ha, hazhi, hchgLo, hdeq, hg1, hll, hlm, hratio, hres, hzd0, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, ha, hazhi, hchgLo, hdeq, he2_lo, hg1, hll, hlm, hratio, hres, hyd, hzd0, hzz]
    · linarith only [hH, hazlo, hsig, hzd0]
    · linarith only [hH, hazlo, hsig, hzd0]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hSeq, hVeq, hazz, hchgLo, hdeq, he2_lo, hg1, hll, hloss, hpeq, hratio, hsc2, hsf, hwp, hzd0, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hchgLo, hdeq, he2_lo, hep0, hff, hg1, hll, hloss, hp, hpb1, hpeq, hratio, hsc2, hsf, hwp, hyy1, hzd0, hzz]
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hchgLo, hcr1, hdeq, he2_lo, hep0, hff, hg1, hll, hloss, hp, hpb1, hpeq, hratio, hsc2, hsf, hwr, hyy0, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hchgLo, hcr1, hcr2, hdeq, he2_lo, hep0, hg1, hll, hpl, hratio, hsc1, hsf, hwr, hyd, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hchgLo, hcr1, hcr2, hdeq, he2_lo, hep0, hg1, hll, hpl, hratio, hsc1, hsf, hwr, hyd, hzd0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hchgLo, hcr1, hdeq, he2_lo, hep0, hff, hg1, hll, hloss, hp, hpb2, hpb_pos, hpeq, hratio, hsc2, hsf, hwr, hyy0, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hchgLo, hcr1, hcr2, hdeq, he2_lo, hep0, hg1, hll, hpl, hratio, hsc1, hsf, hwr, hyd, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hchgLo, hcr1, hcr2, hdeq, he2_lo, hep0, hg1, hll, hpl, hratio, hsc1, hsf, hwr, hyd, hzd0, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, ha, hcf, hchgLo, hcr1, hdl, hep0, hg1, hll, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzd0, hzz]
            · linarith only [hDeq, hH, ha, hcf, hchgLo, hcr1, hcr2, hdl, he2_lo, hep0, hg1, hll, hmp, hp, hpb2, hsf, hwr, hyd, hzd0, hzz]
            · linarith only [hDeq, hH, ha, hcf, hchgLo, hcr1, hcr2, hdl, he2_lo, hep0, hg1, hll, hmp, hp, hpb2, hsf, hwr, hyd, hzd0, hzz]
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, ha, hchgLo, hcr1, hdl, he2_lo, hep0, hff, hg1, hll, hloss, hp, hpb1, hpeq, hsc2, hsf, hwr, hyy0, hzd0, hzz]
            · linarith only [hDeq, hH, ha, hcf, hchgLo, hcr1, hdl, he2_lo, hep0, hff, hg1, hll, hmp, hp, hpb1, hpb2, hsf, hwr, hyd, hyy0, hzz]
            · linarith only [hDeq, hH, ha, hchgLo, hcr1, hcr2, hdl, he2_lo, hep0, hff, hg1, hll, hp, hpb1, hsf, hwr, hyd, hyy0, hzd0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, ha, hchgLo, hcr1, hdl, he2_lo, hep0, hff, hg1, hll, hloss, hp, hpb2, hpb_pos, hpeq, hsc2, hsf, hwr, hyy0, hzd, hzz]
            · linarith only [hDeq, hH, ha, hcf, hchgLo, hcr1, hdl, he2_lo, hep0, hff, hg1, hll, hmp, hp, hpb2, hpb_pos, hsf, hwr, hyd, hyy0, hzz]
            · linarith only [hDeq, hH, ha, hchgLo, hcr1, hcr2, hdl, he2_lo, hep0, hff, hg1, hll, hp, hpb2, hpb_pos, hsf, hwr, hyd, hyy0, hzd0, hzz]
    · linarith only [hH, hazz, hsig, hzd0]

private theorem lossHasse6418_exception_int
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
    (hhell : let LF := zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz
      let LS := g1 + yd - wp
      (az = 0 ∧ 0 ≤ Hell ∧ 4 * LF ≤ H) ∨
      (az = 0 ∧ 0 ≤ Hell ∧ 4 * LS ≤ H) ∨
      (az = 0 ∧ 2 * H ≤ Hell ∧ 4 * LF ≤ 3 * H) ∨
      (az = 0 ∧ 2 * H ≤ Hell ∧ 4 * LS ≤ 3 * H) ∨
      (az = 0 ∧ 4 * H ≤ Hell ∧ 4 * LF ≤ 5 * H) ∨
      (az = 0 ∧ 4 * H ≤ Hell ∧ 4 * LS ≤ 5 * H) ∨
      (az = 0 ∧ 6 * H ≤ Hell ∧ 4 * LF - H ≤ Hell) ∨
      (az = 0 ∧ 6 * H ≤ Hell ∧ 4 * LS - H ≤ Hell) ∨
      (16 * az ≤ -2 * H ∧ 0 ≤ Hell ∧ LF ≤ 4 * az) ∨
      (16 * az ≤ -2 * H ∧ 0 ≤ Hell ∧ LS ≤ 4 * az) ∨
      (2 * H ≤ 16 * az ∧ 16 * az ≤ 4 * H ∧ 0 ≤ Hell ∧ LF ≤ 0) ∨
      (2 * H ≤ 16 * az ∧ 16 * az ≤ 4 * H ∧ 0 ≤ Hell ∧ LS ≤ 0) ∨
      (6 * H ≤ 16 * az ∧ 0 ≤ Hell ∧ LF ≤ 0) ∨
      (6 * H ≤ 16 * az ∧ 0 ≤ Hell ∧ LS ≤ 0) ∨
      (16 * az ≤ -H ∧ -H ≤ Hell ∧ H ≤ 16 * az - 4 * zd ∧ LF ≤ 4 * az) ∨
      (16 * az ≤ -H ∧ -H ≤ Hell ∧ H ≤ 16 * az - 4 * zd ∧ LS ≤ 4 * az) ∨
      (16 * az ≤ -H ∧ -H ≤ Hell ∧ H ≤ 4 * zd - 16 * az ∧ LF ≤ 4 * az) ∨
      (16 * az ≤ -H ∧ -H ≤ Hell ∧ H ≤ 4 * zd - 16 * az ∧ LS ≤ 4 * az) ∨
      (H ≤ 16 * az ∧ 16 * az ≤ 5 * H ∧ -H ≤ Hell ∧ H ≤ 16 * az - 4 * zd ∧ LF ≤ 0) ∨
      (H ≤ 16 * az ∧ 16 * az ≤ 5 * H ∧ -H ≤ Hell ∧ H ≤ 16 * az - 4 * zd ∧ LS ≤ 0) ∨
      (H ≤ 16 * az ∧ 16 * az ≤ 5 * H ∧ -H ≤ Hell ∧ H ≤ 4 * zd - 16 * az ∧ LF ≤ 0) ∨
      (H ≤ 16 * az ∧ 16 * az ≤ 5 * H ∧ -H ≤ Hell ∧ H ≤ 4 * zd - 16 * az ∧ LS ≤ 0) ∨
      (7 * H ≤ 16 * az ∧ -H ≤ Hell ∧ H ≤ 16 * az - 4 * zd) ∨
      (7 * H ≤ 16 * az ∧ -H ≤ Hell ∧ H ≤ 4 * zd - 16 * az)) :
    71 * g1 - 63 * R ≤ 12 * k + 218 * x + 66 * zz + 9 * chg + 2 * Hell + (0) := by
  suffices hgoal : 71 * g1 - 63 * R - (12 * k + 218 * x + 66 * zz + 9 * chg + 2 * Hell) ≤ (0) by linarith only [hgoal]
  dsimp only at hhell
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
  · have he2_lo : (0 : ℤ) ≤ e2 := by clear * - ho hsf hzz; omega
    rcases hhell with ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazlo, hazhi, hll, hlm⟩ | ⟨hazlo, hazhi, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hsig, hlm⟩ | ⟨hazz, hll, hsig, hlm⟩ | ⟨hazz, hll, hsig, hlm⟩ | ⟨hazz, hll, hsig, hlm⟩ | ⟨hazlo, hazhi, hll, hsig, hlm⟩ | ⟨hazlo, hazhi, hll, hsig, hlm⟩ | ⟨hazlo, hazhi, hll, hsig, hlm⟩ | ⟨hazlo, hazhi, hll, hsig, hlm⟩ | ⟨hazz, hll, hsig⟩ | ⟨hazz, hll, hsig⟩
    · linarith only [hDeq, hSeq, hVeq, hazz, hchg, hdeq, hdl, he2_lo, hep0, hg1, hll, hm, hratio, hwp, hzd, hzz]
    · linarith only [hDeq, hP, hSeq, hVeq, ha, hazz, hcf, hchg, hdeq, hdl, hep0, hff, hg1, hh, hll, hm, hratio, hsf, hyy1, hzd, hzz]
    · linarith only [hDeq, hH, hP, hSeq, hVeq, ha, hazz, hcf, hchg, hdeq, hdl, hep0, hff, hg1, hh, hll, hm, hratio, hsf, hyy1, hzd, hzz]
    · linarith only [hDeq, hH, hP, hSeq, hVeq, ha, hazz, hcf, hchg, hdeq, hdl, hep0, hff, hg1, hh, hll, hm, hratio, hsf, hyy1, hzd, hzz]
    · linarith only [hDeq, hH, hP, hSeq, hVeq, hazz, hcf, hchg, hdeq, hdl, he2_lo, hep0, hg1, hll, hm, hratio, hzd, hzz]
    · linarith only [hDeq, hH, hP, hSeq, hVeq, hazz, hcf, hchg, hdeq, hdl, hep0, hg1, hll, hm, ho, hratio, hsf, hzd, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, hazz, hchg, hdeq, hdl, he2_lo, hep0, hg1, hll, hm, hratio, hwp, hzd, hzz]
    · linarith only [hDeq, hH, hP, hSeq, hVeq, ha, hazz, hcf, hchg, hdeq, hdl, hep0, hff, hg1, hh, hll, hm, hratio, hsf, hyy1, hzd, hzz]
    · linarith only [hH, hSeq, hVeq, ha, hazz, hchg, hdeq, hg1, hll, hlm, hratio, hres, hzd, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, hazz, hchg, hdeq, he2_lo, hff, hg1, hh, hll, hlm, hratio, hres, hsf, hyd, hyy1, hzd, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hSeq, hVeq, ha, hazlo, hchg, hdeq, hg1, hll, hlm, hloss, hpeq, hratio, hsc2, hsf, hzd, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hH, hSeq, hVeq, ha, hazlo, hchg, hdeq, hep0, hg1, hll, hlm, hloss, hp, hpeq, hpl, hratio, hsc2, hsf, hzd, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hSeq, hVeq, ha, hazlo, hcf, hchg, hdeq, hg1, hll, hlm, hloss, hmcap, hmp, hp, hpb2, hpeq, hratio, hsc2, hsf, hwr, hzz]
          · linarith only [hDeq, hH, hSeq, hVeq, ha, hazlo, hcf, hchg, hdeq, hep0, hg1, hh, hll, hlm, hloss, hmcap, hmp, hp, hpb2, hpeq, hratio, hsc2, hsf, hwr, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hH, hSeq, hVeq, ha, hazlo, hcf, hchg, hdeq, hep0, hg1, hh, hll, hlm, hmp, hp, hpb2, hpb_pos, hratio, hsf, hwr, hzd, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hchg, hdl, he2_lo, hep0, hg1, hll, hloss, hm, ho, hpeq, hsc2, hsf, hwp]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hP, hcf, hchg, hdl, hep0, hg, hll, hlm, hmcap, hmp, ho, hpb2, hsc1, hsf, hyd, hzz]
          · linarith only [hDeq, ha, hcf, hchg, hdl, hep0, hff, hh, hll, hlm, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwp, hwr, hyd, hyy1, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, hazlo, hchg, hcr2, hdeq, hep0, hg1, hh, hll, hlm, hloss, hp, hpb2, hpb_pos, hpeq, hratio, hsc2, hsf, hwr, hzd, hzz]
            · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
              · linarith only [hDeq, hchg, hdl, hep0, hg1, hh, hll, hloss, hoy1, hpb2, hpb_pos, hpeq, hsc1, hsc2, hsf, hwp, hwr, hzz]
              · linarith only [hDeq, hP, ha, hcf, hchg, hcr1, hdl, hep0, hff, hh, hll, hloss, hmp, hoy1, hoy2, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hazlo, hchg, hcr1, hdeq, hep0, hg1, hh, hll, hlm, hloss, hp, hpb2, hpb_pos, hpeq, hratio, hsc2, hsf, hwr, hzd, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, ha, hcf, hchg, hdl, hep0, hg1, hll, hloss, hmcap, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
          · linarith only [hDeq, ha, hcf, hchg, hdl, hep0, hg1, hh, hll, hloss, hmp, hp, hpb2, hpeq, hsc1, hsc2, hsf, hwr, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, hazlo, hcf, hchg, hcr1, hdeq, hep0, hg1, hh, hll, hloss, hmp, hpb2, hpb_pos, hpeq, hratio, hsc2, hsf, hwr, hzd, hzz]
            · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
              · linarith only [hDeq, hchg, hdl, hep0, hff, hg1_0, hh, hll, hloss, hoy1, hoy2, hp, hpb2, hpb_pos, hpeq, hsc2, hsf, hwp, hwr, hzz]
              · linarith only [hDeq, hcf, hchg, hdl, hep0, hff, hh, hll, hlm, hmp, ho, hoy1, hoy2, hp, hpb2, hsf, hwp, hwr, hyd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hazlo, hcf, hchg, hcr1, hdeq, hep0, hg1, hh, hll, hlm, hloss, hmp, hpb2, hpb_pos, hpeq, hratio, hsc2, hsf, hwr, hzd, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hchg, hdeq, hg1, hll, hlm, hloss, hpeq, hratio, hsc2, hsf, hzd, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hchg, hdeq, hep0, hg1_0, hll, hlm, hloss, hp, hpeq, hpl, hratio, hsc2, hsf, hzd, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hcf, hchg, hdeq, hg1, hll, hlm, hloss, hmcap, hmp, hp, hpb2, hpeq, hratio, hsc2, hsf, hwr, hzz]
          · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hcf, hchg, hdeq, hep0, hg1, hh, hll, hlm, hloss, hmcap, hmp, hp, hpb2, hpeq, hratio, hsc2, hsf, hwr, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hcf, hchg, hdeq, hep0, hg1, hh, hll, hlm, hmp, hp, hpb2, hpb_pos, hratio, hsf, hwr, hzd, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hchg, hdl, he2_lo, hep0, hg1, hll, hloss, hm, ho, hpeq, hsc2, hsf, hwp]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, ha, hchg, hdl, he2_lo, hep0, hff, hll, hlm, hloss, hmcap, hp, hpb1, hpeq, hsc2, hsf, hwp, hyd, hyy1]
          · linarith only [hDeq, hcf, hchg, hdl, he2_lo, hep0, hh, hll, hlm, hloss, hmp, ho, hp, hpb2, hpeq, hsc2, hsf, hwp, hwr, hyd]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, hazz, hchg, hcr2, hdeq, hep0, hg1, hh, hll, hlm, hloss, hp, hpb2, hpb_pos, hpeq, hratio, hsc2, hsf, hwr, hzd, hzz]
            · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
              · linarith only [hDeq, hchg, hcr1, hdl, hep0, hh, hll, hloss, hoy1, hpb2, hpb_pos, hpeq, hsc1, hsc2, hsf, hwp, hwr, hyd, hzz]
              · linarith only [hDeq, hP, hcf, hchg, hcr1, hdl, hep0, hh, hll, hloss, hmp, ho, hoy1, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hazz, hchg, hcr1, hdeq, hep0, hg1, hh, hll, hlm, hloss, hp, hpb2, hpb_pos, hpeq, hratio, hsc2, hsf, hwr, hzd, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, ha, hcf, hchg, hdl, hep0, hg1, hll, hloss, hmcap, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
          · linarith only [hDeq, ha, hcf, hchg, hdl, hep0, hg1, hh, hll, hloss, hmp, hp, hpb2, hpeq, hsc1, hsc2, hsf, hwr, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, hazz, hcf, hchg, hcr1, hdeq, hep0, hg1, hh, hll, hloss, hmp, hpb2, hpb_pos, hpeq, hratio, hsc2, hsf, hwr, hzd, hzz]
            · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
              · linarith only [hDeq, hchg, hdl, hep0, hff, hg1, hh, hll, hloss, hoy1, hoy2, hp, hpb2, hpb_pos, hpeq, hsc2, hsf, hwp, hwr, hzz]
              · linarith only [hDeq, ha, hcf, hchg, hdl, hep0, hff, hg1, hh, hll, hmp, hoy1, hoy2, hp, hpb2, hsf, hwp, hwr, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hazz, hcf, hchg, hcr2, hdeq, hep0, hg1, hh, hll, hloss, hmp, hpb2, hpb_pos, hpeq, hratio, hsc2, hsf, hwr, hzd, hzz]
    · linarith only [hH, hazz, hsig, hzd]
    · linarith only [hH, hazz, hsig, hzd]
    · linarith only [hH, hSeq, hVeq, ha, hchg, hdeq, hg1, hll, hlm, hratio, hres, hsig, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hchg, hdeq, hff, hg1, hh, hll, hlm, hratio, hres, hsf, hsig, hyd, hyy1, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hdeq, hg1, hll, hlm, hloss, hpeq, hratio, hsc2, hsf, hsig, hzd, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hH, hSeq, hVeq, ha, hazlo, hchg, hdeq, hep0, hg1, hll, hlm, hloss, hp, hpeq, hpl, hratio, hsc2, hsf, hzd, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hSeq, hVeq, ha, hcf, hchg, hdeq, hg1, hll, hloss, hmcap, hmp, hp, hpb2, hpeq, hratio, hsc2, hsf, hsig, hwr, hzz]
          · linarith only [hDeq, hH, hSeq, hVeq, ha, hcf, hchg, hdeq, hep0, hg1, hh, hll, hlm, hloss, hmp, hp, hpb2, hpeq, hratio, hsc2, hsf, hsig, hwr, hzd, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hH, hSeq, hVeq, ha, hcf, hchg, hdeq, hep0, hg1, hh, hll, hlm, hmp, hp, hpb2, hpb_pos, hratio, hsf, hsig, hwr, hzd, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hSeq, hVeq, hchg, hdeq, he2_lo, hll, hlm, hloss, hpeq, hratio, hsc2, hsf, hsig, hwp, hyd, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hH, hSeq, hVeq, hchg, hdeq, he2_lo, hep0, hff, hh, hll, hlm, hloss, ho, hp, hpeq, hpl, hratio, hsc2, hsf, hsig, hwp, hyd, hyy1]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hSeq, hVeq, ha, hcf, hchg, hdeq, hg1, hll, hloss, hmcap, hmp, hp, hpb2, hpeq, hratio, hsc2, hsf, hsig, hwr, hzz]
          · linarith only [hDeq, hH, hSeq, hVeq, ha, hcf, hchg, hdeq, hep0, hg1, hh, hll, hloss, hmp, hp, hpb2, hpeq, hratio, hsc1, hsc2, hsf, hsig, hwr, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hH, hSeq, hVeq, ha, hcf, hchg, hdeq, hep0, hg1, hh, hll, hlm, hloss, hmp, ho, hp, hpb2, hpeq, hratio, hsc2, hsf, hsig, hwr, hyd, hzz]
    · linarith only [hH, hSeq, hVeq, ha, hazlo, hchg, hdeq, hg1, hll, hlm, hratio, hres, hsig, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, hchg, hdeq, hdl, he2_lo, hep0, hg1, hll, hlm, hm, hratio, hsig, hyd, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hSeq, hVeq, hchg, hdeq, he2_lo, hg1, hll, hloss, hpeq, hratio, hsc2, hsf, hsig, hwp, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hH, hSeq, hVeq, hchg, hdeq, he2_lo, hep0, hff, hg1, hh, hll, hloss, ho, hp, hpeq, hpl, hratio, hsc2, hsf, hsig, hwp, hyy1]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hSeq, hVeq, ha, hcf, hchg, hdeq, hg1, hll, hloss, hmcap, hmp, hp, hpb2, hpeq, hratio, hsc2, hsf, hsig, hwr, hzz]
          · linarith only [hDeq, hH, hSeq, hVeq, ha, hcf, hchg, hdeq, hep0, hg1, hh, hll, hloss, hmp, hp, hpb2, hpeq, hratio, hsc1, hsc2, hsf, hsig, hwr, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hH, hSeq, hVeq, hcf, hchg, hdeq, he2_lo, hep0, hg1, hh, hll, hloss, hmp, ho, hpb2, hpb_pos, hpeq, hratio, hsc2, hsf, hsig, hwp, hwr]
    · linarith only [hDeq, hH, hSeq, hVeq, hchg, hdeq, hdl, he2_lo, hep0, hg1, hll, hm, hratio, hsig, hwp, hzz]
  · have he2_lo : (0 : ℤ) ≤ e2 := by clear * - ho hsf hzz; omega
    rcases hhell with ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazlo, hazhi, hll, hlm⟩ | ⟨hazlo, hazhi, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hsig, hlm⟩ | ⟨hazz, hll, hsig, hlm⟩ | ⟨hazz, hll, hsig, hlm⟩ | ⟨hazz, hll, hsig, hlm⟩ | ⟨hazlo, hazhi, hll, hsig, hlm⟩ | ⟨hazlo, hazhi, hll, hsig, hlm⟩ | ⟨hazlo, hazhi, hll, hsig, hlm⟩ | ⟨hazlo, hazhi, hll, hsig, hlm⟩ | ⟨hazz, hll, hsig⟩ | ⟨hazz, hll, hsig⟩
    · linarith only [hH, hSeq, hVeq, ha, hazz, hchg, hdeq, hg1, hll, hlm, hratio, hres, hzd0, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, hazz, hchg, hdeq, he2_lo, hff, hg1, hh, hll, hlm, hratio, hres, hsf, hyd, hyy1, hzd0, hzz]
    · linarith only [hH, hSeq, hVeq, ha, hazz, hchg, hdeq, hg1, hll, hlm, hratio, hres, hzd0, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, hazz, hchg, hdeq, he2_lo, hff, hg1, hh, hll, hlm, hratio, hres, hsf, hyd, hyy1, hzd0, hzz]
    · linarith only [hH, hSeq, hVeq, ha, hazz, hchgLo, hdeq, hg1, hll, hlm, hratio, hres, hzd0, hzz]
    · linarith only [hDeq, hP, hSeq, hVeq, hazz, hcf, hchg, hdeq, hdl, he2_lo, hep0, hg1, hll, hm, hratio, hzd0, hzz]
    · linarith only [hDeq, hH, hP, hSeq, hVeq, ha, hazz, hcf, hchg, hdeq, he2_lo, hg1, hlm, hratio, hres, hzd0, hzz]
    · linarith only [hDeq, hH, hP, hSeq, hVeq, hazz, hcf, hchgLo, hdeq, he2_lo, hff, hg1, hh, hll, hratio, hres, hsf, hyy1, hzd0, hzz]
    · linarith only [hH, hSeq, hVeq, ha, hazz, hchgLo, hdeq, hg1, hll, hlm, hratio, hres, hzd0, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, hazz, hchg, hdeq, he2_lo, hff, hg1, hh, hll, hlm, hratio, hres, hsf, hyd, hyy1, hzd0, hzz]
    · linarith only [hH, hSeq, hVeq, ha, hazhi, hchg, hdeq, hg1, hll, hlm, hratio, hres, hzd0, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, hazhi, hchgLo, hdeq, he2_lo, hff, hg1, hh, hll, hlm, hratio, hres, hsf, hyd, hyy1, hzd0, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hchgLo, hdeq, hg1, hll, hlm, hloss, hpeq, hratio, hsc2, hsf, hzd0, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hchgLo, hdeq, hep0, hg1, hll, hlm, hloss, hp, hpeq, hpl, hratio, hsc2, hsf, hzd0, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hcf, hchgLo, hdeq, hg1, hll, hloss, hmcap, hmp, hp, hpb2, hpeq, hratio, hsc2, hsf, hwr, hzd0, hzz]
          · linarith only [hDeq, hH, hSeq, hVeq, hazz, hcf, hchgLo, hdeq, he2_lo, hep0, hff, hg1, hh, hll, hlm, hloss, hmp, hp, hpb2, hpeq, hratio, hsc2, hsf, hwr, hyy0, hzd0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hH, hSeq, hVeq, hazz, hcf, hchgLo, hdeq, he2_lo, hep0, hff, hg1, hh, hll, hlm, hmp, hp, hpb2, hpb_pos, hratio, hsf, hwr, hyy0, hzd0, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hSeq, hVeq, hazz, hchgLo, hdeq, he2_lo, hg1, hll, hlm, hloss, hpeq, hratio, hsc2, hsf, hyd, hzd0, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hH, hSeq, hVeq, hazz, hchgLo, hdeq, he2_lo, hep0, hff, hg1, hh, hll, hlm, hloss, hp, hpeq, hpl, hratio, hsc2, hsf, hyd, hyy1, hzd0, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hcf, hchgLo, hdl, he2_lo, hff, hg1, hh, hll, hlm, hmcap, hmp, hp, hpb1, hpb2, hsf, hwr, hyd, hyy1, hzz]
          · linarith only [hDeq, hH, hcf, hchgLo, hdl, he2_lo, hep0, hff, hg1, hh, hll, hlm, hmcap, hmp, hp, hpb2, hsf, hwr, hyd, hyy1, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hH, hcf, hchgLo, hdl, he2_lo, hep0, hff, hg1, hh, hll, hlm, hmp, hp, hpb2, hpb_pos, hsf, hwr, hyd, hyy1, hzz]
    · linarith only [hH, hazz, hsig, hzd0]
    · linarith only [hH, hazz, hsig, hzd0]
    · linarith only [hH, hSeq, hVeq, ha, hchg, hdeq, hg1, hll, hlm, hratio, hres, hsig, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, hchg, hdeq, he2_lo, hff, hg1, hh, hll, hlm, hratio, hres, hsf, hsig, hyd, hyy1, hzd0, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hdeq, hg1, hll, hlm, hloss, hpeq, hratio, hsc2, hsf, hsig, hzd0, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hH, hSeq, hVeq, ha, hchgLo, hdeq, hep0, hg1, hll, hlm, hloss, hp, hpeq, hpl, hratio, hsc2, hsf, hsig, hzd0, hzz]
        · linarith only [hDeq, hSeq, hVeq, ha, hazhi, hchg, hdeq, hdl, hep0, hg1, hll, hlm, hloss, hp, hpeq, hratio, hsc2, hsf, hzd0, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, hazhi, hchgLo, hdeq, he2_lo, hff, hg1, hh, hll, hlm, hratio, hres, hsf, hyd, hyy1, hzd0, hzz]
    · linarith only [hH, hazlo, hsig, hzd0]
    · linarith only [hH, hazlo, hsig, hzd0]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hSeq, hVeq, hazz, hchgLo, hdeq, he2_lo, hg1, hll, hloss, hpeq, hratio, hsc2, hsf, hwp, hzd0, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hchgLo, hdeq, he2_lo, hep0, hff, hg1, hll, hloss, hp, hpb1, hpeq, hratio, hsc2, hsf, hwp, hyy1, hzd0, hzz]
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hP, hSeq, hVeq, hazz, hcf, hchgLo, hcr1, hdeq, he2_lo, hep0, hg1, hll, hloss, hp, hpeq, hratio, hsc2, hsf, hwr, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hazz, hchgLo, hcr1, hcr2, hdeq, he2_lo, hep0, hff, hg1, hh, hll, hpl, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hazz, hchgLo, hcr1, hcr2, hdeq, he2_lo, hep0, hff, hg1, hh, hll, hpl, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, hazz, hchgLo, hcr1, hdeq, hep0, hg1, hh, hll, hloss, hp, hpb2, hpb_pos, hpeq, hratio, hsc2, hsf, hwr, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hazz, hchgLo, hcr1, hcr2, hdeq, he2_lo, hep0, hff, hg1, hh, hll, hpl, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hazz, hchgLo, hcr1, hcr2, hdeq, he2_lo, hep0, hff, hg1, hh, hll, hpl, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hcf, hchgLo, hdeq, hg1, hll, hloss, hmcap, hmp, hp, hpb2, hpeq, hratio, hsc2, hsf, hwr, hzd0, hzz]
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, hazz, hcf, hchgLo, hcr1, hdeq, he2_lo, hep0, hff, hg1, hh, hll, hloss, hmp, hp, hpb2, hpeq, hratio, hsc2, hsf, hwr, hyy0, hzd0, hzz]
            · linarith only [hDeq, hH, hcf, hchgLo, hcr1, hcr2, hdl, he2_lo, hep0, hff, hg1, hh, hll, hmp, hp, hpb2, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hcf, hchgLo, hcr1, hcr2, hdl, he2_lo, hep0, hff, hg1, hh, hll, hmp, hp, hpb2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, hazz, hcf, hchgLo, hcr1, hdeq, hep0, hg1, hh, hll, hloss, hmp, hpb2, hpb_pos, hpeq, hratio, hsc2, hsf, hwr, hzd0, hzz]
            · linarith only [hDeq, hH, hcf, hchgLo, hcr1, hdl, he2_lo, hep0, hff, hg1, hh, hll, hmp, hp, hpb2, hpb_pos, hsf, hwr, hyd, hyy1, hzz]
            · linarith only [hDeq, hH, hcf, hchgLo, hcr1, hcr2, hdl, he2_lo, hep0, hff, hg1, hh, hll, hmp, hp, hpb2, hsf, hwr, hyd, hyy1, hzd0, hzz]
    · linarith only [hH, hazz, hsig, hzd0]
  · have he2_lo : (0 : ℤ) ≤ e2 := by clear * - ho hsf hzz; omega
    rcases hhell with ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazlo, hazhi, hll, hlm⟩ | ⟨hazlo, hazhi, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hsig, hlm⟩ | ⟨hazz, hll, hsig, hlm⟩ | ⟨hazz, hll, hsig, hlm⟩ | ⟨hazz, hll, hsig, hlm⟩ | ⟨hazlo, hazhi, hll, hsig, hlm⟩ | ⟨hazlo, hazhi, hll, hsig, hlm⟩ | ⟨hazlo, hazhi, hll, hsig, hlm⟩ | ⟨hazlo, hazhi, hll, hsig, hlm⟩ | ⟨hazz, hll, hsig⟩ | ⟨hazz, hll, hsig⟩
    · linarith only [hH, hSeq, hVeq, ha, hazz, hchgLo, hdeq, hg1, hll, hlm, hratio, hres, hzd0, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, hazz, hchgLo, hdeq, he2_lo, hff, hg1, hh, hll, hlm, hratio, hres, hsf, hyd, hyy1, hzd0, hzz]
    · linarith only [hH, hSeq, hVeq, ha, hazz, hchgLo, hdeq, hg1, hll, hlm, hratio, hres, hzd0, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, hazz, hchgLo, hdeq, he2_lo, hff, hg1, hh, hll, hlm, hratio, hres, hsf, hyd, hyy1, hzd0, hzz]
    · linarith only [hH, hSeq, hVeq, ha, hazz, hchgLo, hdeq, hg1, hll, hlm, hratio, hres, hzd0, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, hazz, hchgLo, hdeq, he2_lo, hff, hg1, hh, hll, hlm, hratio, hres, hsf, hyd, hyy1, hzd0, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hchgLo, hdeq, he2_lo, hg1, hlm, hratio, hres, hwp, hzd, hzz]
    · linarith only [hDeq, hH, hP, hSeq, hVeq, hazz, hcf, hchgLo, hdeq, he2_lo, hff, hg1, hh, hlm, hratio, hres, hsf, hyd, hyy1, hzd0, hzz]
    · linarith only [hH, hSeq, hVeq, ha, hazz, hchgLo, hdeq, hg1, hll, hlm, hratio, hres, hzd0, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, hazz, hchgLo, hdeq, he2_lo, hff, hg1, hh, hll, hlm, hratio, hres, hsf, hyd, hyy1, hzd0, hzz]
    · linarith only [hH, hSeq, hVeq, ha, hazhi, hchgLo, hdeq, hg1, hll, hlm, hratio, hres, hzd0, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, hazhi, hchgLo, hdeq, he2_lo, hff, hg1, hh, hll, hlm, hratio, hres, hsf, hyd, hyy1, hzd0, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hchgLo, hdeq, hg1, hll, hlm, hloss, hpeq, hratio, hsc2, hsf, hzd0, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hchgLo, hdeq, hep0, hg1, hll, hlm, hloss, hp, hpeq, hpl, hratio, hsc2, hsf, hzd0, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, ha, hcf, hchgLo, hdl, hep0, hg1, hll, hloss, hmcap, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
          · linarith only [hDeq, hH, hSeq, hVeq, ha, hcf, hchgLo, hdeq, hdl, he2_lo, hep0, hff, hg1, hll, hlm, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hyy0, hzd0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hH, hSeq, hVeq, hcf, hchgLo, hdeq, hdl, he2_lo, hep0, hff, hg1, hh, hll, hlm, hmp, hp, hpb2, hpb_pos, hsf, hwr, hyy0, hzd0, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hSeq, hVeq, hazz, hchgLo, hdeq, he2_lo, hg1, hll, hlm, hloss, hpeq, hratio, hsc2, hsf, hyd, hzd0, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hH, hSeq, hVeq, hazz, hchgLo, hdeq, he2_lo, hep0, hff, hg1, hh, hll, hlm, hloss, hp, hpeq, hpl, hratio, hsc2, hsf, hyd, hyy1, hzd0, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hcf, hchgLo, hdl, he2_lo, hff, hg1, hh, hll, hlm, hmcap, hmp, hp, hpb1, hpb2, hsf, hwr, hyd, hyy1, hzz]
          · linarith only [hDeq, hH, hcf, hchgLo, hdl, he2_lo, hep0, hff, hg1, hh, hll, hlm, hmcap, hmp, hp, hpb2, hsf, hwr, hyd, hyy1, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hH, hcf, hchgLo, hdl, he2_lo, hep0, hff, hg1, hh, hll, hlm, hmp, hp, hpb2, hpb_pos, hsf, hwr, hyd, hyy1, hzz]
    · linarith only [hH, hazz, hsig, hzd0]
    · linarith only [hH, hazz, hsig, hzd0]
    · linarith only [hH, hSeq, hVeq, ha, hchgLo, hdeq, hg1, hll, hlm, hratio, hres, hsig, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, hazz, hchgLo, hdeq, he2_lo, hff, hg1, hh, hll, hlm, hratio, hres, hsf, hyd, hyy1, hzd0, hzz]
    · linarith only [hH, hSeq, hVeq, ha, hazhi, hchgLo, hdeq, hg1, hll, hlm, hratio, hres, hzd0, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, hazhi, hchgLo, hdeq, he2_lo, hff, hg1, hh, hll, hlm, hratio, hres, hsf, hyd, hyy1, hzd0, hzz]
    · linarith only [hH, hazlo, hsig, hzd0]
    · linarith only [hH, hazlo, hsig, hzd0]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hSeq, hVeq, hazz, hchgLo, hdeq, he2_lo, hg1, hll, hloss, hpeq, hratio, hsc2, hsf, hwp, hzd0, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hchgLo, hdeq, he2_lo, hep0, hff, hg1, hll, hloss, hp, hpb1, hpeq, hratio, hsc2, hsf, hwp, hyy1, hzd0, hzz]
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, hazz, hchgLo, hcr1, hdeq, he2_lo, hep0, hg1, hll, hloss, hp, hpeq, hratio, hsc2, hsf, hwp, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hazz, hchgLo, hcr1, hcr2, hdeq, he2_lo, hep0, hff, hg1, hh, hll, hpl, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hazz, hchgLo, hcr1, hcr2, hdeq, he2_lo, hep0, hff, hg1, hh, hll, hpl, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, hazz, hchgLo, hcr1, hdeq, hep0, hg1, hh, hll, hloss, hp, hpb2, hpb_pos, hpeq, hratio, hsc2, hsf, hwr, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hazz, hchgLo, hcr1, hcr2, hdeq, he2_lo, hep0, hff, hg1, hh, hll, hpl, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hazz, hchgLo, hcr1, hcr2, hdeq, he2_lo, hep0, hff, hg1, hh, hll, hpl, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hSeq, ha, hcf, hchgLo, hg1, hll, hloss, hmcap, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzz]
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, ha, hcf, hchgLo, hcr1, hdl, he2_lo, hep0, hff, hg1, hll, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hyy0, hzd0, hzz]
            · linarith only [hDeq, hH, hcf, hchgLo, hcr1, hcr2, hdl, he2_lo, hep0, hff, hg1, hh, hll, hmp, hp, hpb2, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hcf, hchgLo, hcr1, hcr2, hdl, he2_lo, hep0, hff, hg1, hh, hll, hmp, hp, hpb2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hchgLo, hcr1, hdl, he2_lo, hep0, hff, hg1, hh, hll, hloss, hp, hpb2, hpb_pos, hpeq, hsc2, hsf, hwr, hyy0, hzd, hzz]
            · linarith only [hDeq, hH, hcf, hchgLo, hcr1, hcr2, hdl, he2_lo, hep0, hff, hg1, hh, hll, hmp, hp, hpb2, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hcf, hchgLo, hcr1, hcr2, hdl, he2_lo, hep0, hff, hg1, hh, hll, hmp, hp, hpb2, hsf, hwr, hyd, hyy1, hzd0, hzz]
    · linarith only [hH, hazz, hsig, hzd0]

private theorem lossHasse6418_three_int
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
    (hhell : let LF := zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz
      let LS := g1 + yd - wp
      (az = 0 ∧ 0 ≤ Hell ∧ 4 * LF ≤ H) ∨
      (az = 0 ∧ 0 ≤ Hell ∧ 4 * LS ≤ H) ∨
      (az = 0 ∧ 2 * H ≤ Hell ∧ 4 * LF ≤ 3 * H) ∨
      (az = 0 ∧ 2 * H ≤ Hell ∧ 4 * LS ≤ 3 * H) ∨
      (az = 0 ∧ 4 * H ≤ Hell ∧ 4 * LF ≤ 5 * H) ∨
      (az = 0 ∧ 4 * H ≤ Hell ∧ 4 * LS ≤ 5 * H) ∨
      (az = 0 ∧ 6 * H ≤ Hell ∧ 4 * LF - H ≤ Hell) ∨
      (az = 0 ∧ 6 * H ≤ Hell ∧ 4 * LS - H ≤ Hell) ∨
      (16 * az ≤ -2 * H ∧ 0 ≤ Hell ∧ LF ≤ 4 * az) ∨
      (16 * az ≤ -2 * H ∧ 0 ≤ Hell ∧ LS ≤ 4 * az) ∨
      (2 * H ≤ 16 * az ∧ 16 * az ≤ 4 * H ∧ 0 ≤ Hell ∧ LF ≤ 0) ∨
      (2 * H ≤ 16 * az ∧ 16 * az ≤ 4 * H ∧ 0 ≤ Hell ∧ LS ≤ 0) ∨
      (6 * H ≤ 16 * az ∧ 0 ≤ Hell ∧ LF ≤ 0) ∨
      (6 * H ≤ 16 * az ∧ 0 ≤ Hell ∧ LS ≤ 0) ∨
      (16 * az ≤ -H ∧ -H ≤ Hell ∧ H ≤ 16 * az - 4 * zd ∧ LF ≤ 4 * az) ∨
      (16 * az ≤ -H ∧ -H ≤ Hell ∧ H ≤ 16 * az - 4 * zd ∧ LS ≤ 4 * az) ∨
      (16 * az ≤ -H ∧ -H ≤ Hell ∧ H ≤ 4 * zd - 16 * az ∧ LF ≤ 4 * az) ∨
      (16 * az ≤ -H ∧ -H ≤ Hell ∧ H ≤ 4 * zd - 16 * az ∧ LS ≤ 4 * az) ∨
      (H ≤ 16 * az ∧ 16 * az ≤ 5 * H ∧ -H ≤ Hell ∧ H ≤ 16 * az - 4 * zd ∧ LF ≤ 0) ∨
      (H ≤ 16 * az ∧ 16 * az ≤ 5 * H ∧ -H ≤ Hell ∧ H ≤ 16 * az - 4 * zd ∧ LS ≤ 0) ∨
      (H ≤ 16 * az ∧ 16 * az ≤ 5 * H ∧ -H ≤ Hell ∧ H ≤ 4 * zd - 16 * az ∧ LF ≤ 0) ∨
      (H ≤ 16 * az ∧ 16 * az ≤ 5 * H ∧ -H ≤ Hell ∧ H ≤ 4 * zd - 16 * az ∧ LS ≤ 0) ∨
      (7 * H ≤ 16 * az ∧ -H ≤ Hell ∧ H ≤ 16 * az - 4 * zd) ∨
      (7 * H ≤ 16 * az ∧ -H ≤ Hell ∧ H ≤ 4 * zd - 16 * az)) :
    71 * g1 - 63 * R ≤ 12 * k + 218 * x + 66 * zz + 9 * chg + 2 * Hell + (-149) := by
  suffices hgoal : 71 * g1 - 63 * R - (12 * k + 218 * x + 66 * zz + 9 * chg + 2 * Hell) ≤ (-149) by linarith only [hgoal]
  dsimp only at hhell
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
  · have he2_lo : (0 : ℤ) ≤ e2 := by clear * - ho hsf hzz; omega
    rcases hhell with ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazlo, hazhi, hll, hlm⟩ | ⟨hazlo, hazhi, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hsig, hlm⟩ | ⟨hazz, hll, hsig, hlm⟩ | ⟨hazz, hll, hsig, hlm⟩ | ⟨hazz, hll, hsig, hlm⟩ | ⟨hazlo, hazhi, hll, hsig, hlm⟩ | ⟨hazlo, hazhi, hll, hsig, hlm⟩ | ⟨hazlo, hazhi, hll, hsig, hlm⟩ | ⟨hazlo, hazhi, hll, hsig, hlm⟩ | ⟨hazz, hll, hsig⟩ | ⟨hazz, hll, hsig⟩
    · linarith only [hDeq, hSeq, hVeq, ha, hazz, hchg, hdeq, hff, hg1, hh, hll, hratio, hres, hsf, hwp, hyy1, hzd, hzz]
    · linarith only [hDeq, hSeq, hVeq, ha, hazz, hchg, hdeq, hff, hg1, hh, hll, hratio, hres, hsf, hwp, hyy1, hzd, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hchg, hdeq, hff, hg1, hh, hll, hratio, hres, hsf, hwp, hyy1, hzd, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hchg, hdeq, hff, hg1, hh, hll, hratio, hres, hsf, hwp, hyy1, hzd, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hchg, hdeq, hff, hg1, hh, hll, hratio, hres, hsf, hwp, hyy1, hzd, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hchg, hdeq, hff, hg1, hh, hll, hratio, hres, hsf, hwp, hyy1, hzd, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hchg, hdeq, hff, hg1, hh, hll, hratio, hres, hsf, hwp, hyy1, hzd, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hchg, hdeq, hff, hg1, hh, hll, hratio, hres, hsf, hwp, hyy1, hzd, hzz]
    · linarith only [hH, hSeq, hVeq, ha, hazz, hchg, hdeq, hg1, hll, hlm, hratio, hres, hzd, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hchg, hdeq, hff, hg1, hh, hll, hlm, hratio, hres, hsf, hyd, hyy1, hzd, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hSeq, hVeq, ha, hazlo, hchg, hdeq, hff, hg1, hh, hll, hlm, hloss, hpeq, hratio, hsc2, hsf, hwp, hyy1, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hH, hSeq, hVeq, ha, hazlo, hchg, hdeq, hep0, hff, hg1, hh, hll, hlm, hmcap, hpl, hratio, hsc1, hsf, hwp, hyy1, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hSeq, hVeq, ha, hazlo, hcf, hchg, hdeq, hg1, hll, hlm, hmcap, hmp, hp, hpb2, hratio, hsc1, hsf, hwr, hzz]
          · linarith only [hDeq, hH, hSeq, hVeq, ha, hazlo, hcf, hchg, hdeq, hep0, hg1, hh, hll, hlm, hmcap, hmp, hp, hpb2, hratio, hsc1, hsf, hwr, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hH, hSeq, hVeq, ha, hazlo, hcf, hchg, hdeq, hep0, hg1, hh, hll, hlm, hmp, hp, hpb2, hpb_pos, hratio, hsf, hwr, hzd, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hSeq, ha, hcf, hchg, hff, hh, hll, hlm, hm, hmcap, hmp, hpb2, hres, hsf, hwp, hwr, hyd, hyy1, hzz]
          · linarith only [hDeq, hSeq, ha, hcf, hchg, hep0, hff, hh, hll, hlm, hm, hmp, hpb2, hres, hsf, hwp, hwr, hyd, hyy1, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hazlo, hchg, hcr1, hdeq, hep0, hg1, hh, hll, hm, hpb2, hpb_pos, hpl, hratio, hsf, hwr, hzd, hzz]
            · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
              · linarith only [ha, hep0, hff, hm, hmcap, hoy1, hoy2, hpb2, hpb_pos, hwr]
              · rcases hep with hep_eq | hep_eq
                · clear * - hDeq hH hP hSeq hVeq ha hazhi hazlo hcf hchg hchgLo hcr1 hcr2 hdeq hdl he2_lo hep0 hep1 hep_eq hff hg hg1 hg1_0 hh hll hlm hloss hm hmcap hmp ho hoy1 hoy2 hp hpb1 hpb2 hpb_pos hpeq hpl hratio hres hsc1 hsc2 hsf hwp hwr hyd hyy0 hyy1 hzd hzz
                  omega
                · clear * - hDeq hH hP hSeq hVeq ha hazhi hazlo hcf hchg hchgLo hcr1 hcr2 hdeq hdl he2_lo hep0 hep1 hep_eq hff hg hg1 hg1_0 hh hll hlm hloss hm hmcap hmp ho hoy1 hoy2 hp hpb1 hpb2 hpb_pos hpeq hpl hratio hres hsc1 hsc2 hsf hwp hwr hyd hyy0 hyy1 hzd hzz
                  omega
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hazlo, hchg, hcr2, hdeq, hep0, hg1, hh, hll, hm, hpb2, hpb_pos, hpl, hratio, hsf, hwr, hzd, hzz]
        · linarith only [hDeq, hSeq, ha, hchg, hff, hh, hll, hlm, hmcap, hp, hres, hsc1, hsf, hwp, hyd, hyy1, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hSeq, ha, hchg, hep0, hff, hh, hll, hlm, hmcap, hpl, hres, hsc1, hsf, hwp, hyd, hyy1, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hSeq, ha, hcf, hchg, hg1, hll, hmcap, hmp, hp, hpb2, hres, hsc1, hsf, hwr, hzz]
          · linarith only [hDeq, hSeq, ha, hcf, hchg, hep0, hff, hg1, hh, hll, hlm, hmp, hp, hpb2, hres, hsc1, hsf, hwr, hyd, hyy1, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hSeq, ha, hcf, hchg, hep0, hff, hh, hll, hlm, hmp, hp, hpb2, hpb_pos, hres, hsf, hwp, hwr, hyd, hyy1, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hchg, hdeq, hff, hg1, hh, hll, hlm, hloss, hpeq, hratio, hsc2, hsf, hwp, hyy1, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hchg, hdeq, hep0, hff, hg1, hh, hll, hlm, hmcap, hpl, hratio, hsc1, hsf, hwp, hyy1, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hcf, hchg, hdeq, hg1, hll, hlm, hmcap, hmp, hp, hpb2, hratio, hsc1, hsf, hwr, hzz]
          · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hcf, hchg, hdeq, hep0, hg1, hh, hll, hlm, hmcap, hmp, hp, hpb2, hratio, hsc1, hsf, hwr, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hcf, hchg, hdeq, hep0, hg1, hh, hll, hlm, hmp, hp, hpb2, hpb_pos, hratio, hsf, hwr, hzd, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hSeq, ha, hcf, hchg, hff, hg1, hh, hll, hm, hmcap, hmp, hpb2, hres, hsf, hwp, hwr, hyy1, hzz]
          · linarith only [hDeq, hSeq, ha, hcf, hchg, hep0, hff, hg1, hh, hll, hm, hmp, hpb2, hres, hsf, hwp, hwr, hyy1, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hchg, hcr1, hdeq, hep0, hg1, hh, hll, hm, hpb2, hpb_pos, hpl, hratio, hsf, hwr, hzd, hzz]
            · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
              · linarith only [ha, hep0, hff, hm, hmcap, hoy1, hoy2, hpb2, hpb_pos, hwr]
              · rcases hep with hep_eq | hep_eq
                · clear * - hDeq hH hP hSeq hVeq ha hazz hcf hchg hchgLo hcr1 hcr2 hdeq hdl he2_lo hep0 hep1 hep_eq hff hg hg1 hg1_0 hh hll hlm hloss hm hmcap hmp ho hoy1 hoy2 hp hpb1 hpb2 hpb_pos hpeq hpl hratio hres hsc1 hsc2 hsf hwp hwr hyd hyy0 hyy1 hzd hzz
                  omega
                · clear * - hDeq hH hP hSeq hVeq ha hazz hcf hchg hchgLo hcr1 hcr2 hdeq hdl he2_lo hep0 hep1 hep_eq hff hg hg1 hg1_0 hh hll hlm hloss hm hmcap hmp ho hoy1 hoy2 hp hpb1 hpb2 hpb_pos hpeq hpl hratio hres hsc1 hsc2 hsf hwp hwr hyd hyy0 hyy1 hzd hzz
                  omega
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hchg, hcr1, hdeq, hep0, hg1, hh, hll, hlm, hm, hpb2, hpb_pos, hpl, hratio, hsf, hwr, hzd, hzz]
        · linarith only [hDeq, hSeq, ha, hchg, hff, hh, hll, hlm, hmcap, hp, hres, hsc1, hsf, hwp, hyd, hyy1, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hSeq, ha, hchg, hep0, hff, hh, hll, hlm, hmcap, hpl, hres, hsc1, hsf, hwp, hyd, hyy1, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hSeq, ha, hcf, hchg, hg1, hll, hmcap, hmp, hp, hpb2, hres, hsc1, hsf, hwr, hzz]
          · linarith only [hDeq, hSeq, ha, hcf, hchg, hep0, hff, hg1, hh, hll, hlm, hmp, hp, hpb2, hres, hsc1, hsf, hwr, hyd, hyy1, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hSeq, ha, hcf, hchg, hep0, hff, hh, hll, hlm, hmp, hp, hpb2, hpb_pos, hres, hsf, hwp, hwr, hyd, hyy1, hzz]
    · linarith only [hH, hazz, hsig, hzd]
    · linarith only [hH, hazz, hsig, hzd]
    · linarith only [hH, hSeq, hVeq, ha, hchg, hdeq, hg1, hll, hlm, hratio, hres, hsig, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hchg, hdeq, hff, hg1, hh, hll, hlm, hratio, hres, hsf, hsig, hyd, hyy1, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hdeq, hff, hg1, hh, hll, hloss, hpeq, hratio, hsc2, hsf, hsig, hwp, hyy1, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hdeq, hep0, hff, hg1, hh, hll, hmcap, hpl, hratio, hsc1, hsf, hsig, hwp, hyy1, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hSeq, hVeq, ha, hcf, hchg, hdeq, hg1, hll, hmcap, hmp, hp, hpb2, hratio, hsc1, hsf, hsig, hwr, hzz]
          · linarith only [hDeq, hH, hSeq, hVeq, ha, hcf, hchg, hdeq, hep0, hg1, hh, hll, hlm, hmcap, hmp, hp, hpb2, hratio, hsf, hsig, hwr, hzd, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hH, hSeq, hVeq, ha, hcf, hchg, hdeq, hep0, hg1, hh, hll, hlm, hmp, hp, hpb2, hpb_pos, hratio, hsf, hsig, hwr, hzd, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hdeq, hff, hh, hll, hlm, hloss, hpeq, hratio, hsc2, hsf, hsig, hwp, hyd, hyy1, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hdeq, hep0, hff, hh, hll, hlm, hmcap, hpl, hratio, hsc1, hsf, hsig, hwp, hyd, hyy1, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hSeq, hVeq, ha, hcf, hchg, hdeq, hg1, hll, hmcap, hmp, hp, hpb2, hratio, hsc1, hsf, hsig, hwr, hzz]
          · linarith only [hDeq, hH, hSeq, hVeq, ha, hcf, hchg, hdeq, hep0, hg1, hh, hll, hmcap, hmp, hp, hpb2, hratio, hsc1, hsf, hsig, hwr, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hH, hSeq, hVeq, ha, hcf, hchg, hdeq, hep0, hff, hg1, hh, hll, hlm, hmp, hp, hpb2, hpb_pos, hratio, hsf, hsig, hwr, hyd, hyy1, hzz]
    · linarith only [hH, hSeq, hVeq, ha, hazlo, hchg, hdeq, hg1, hll, hlm, hratio, hres, hsig, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hdeq, hff, hg1, hh, hll, hlm, hratio, hres, hsf, hsig, hyd, hyy1, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hdeq, hff, hg1, hh, hll, hloss, hpeq, hratio, hsc2, hsf, hsig, hwp, hyy1, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hdeq, hep0, hff, hg1, hh, hll, hmcap, hpl, hratio, hsc1, hsf, hsig, hwp, hyy1, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hSeq, hVeq, ha, hcf, hchg, hdeq, hg1, hll, hmcap, hmp, hp, hpb2, hratio, hsc1, hsf, hsig, hwr, hzz]
          · linarith only [hDeq, hH, hSeq, hVeq, ha, hcf, hchg, hdeq, hep0, hg1, hh, hll, hmcap, hmp, hp, hpb2, hratio, hsc1, hsf, hsig, hwr, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hH, hSeq, hVeq, ha, hcf, hchg, hdeq, hep0, hff, hg1, hh, hll, hmp, hp, hpb2, hpb_pos, hratio, hsf, hsig, hwp, hwr, hyy1, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hdeq, hff, hg1, hh, hll, hratio, hres, hsf, hsig, hwp, hyy1, hzz]
  · have he2_lo : (0 : ℤ) ≤ e2 := by clear * - ho hsf hzz; omega
    rcases hhell with ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazlo, hazhi, hll, hlm⟩ | ⟨hazlo, hazhi, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hsig, hlm⟩ | ⟨hazz, hll, hsig, hlm⟩ | ⟨hazz, hll, hsig, hlm⟩ | ⟨hazz, hll, hsig, hlm⟩ | ⟨hazlo, hazhi, hll, hsig, hlm⟩ | ⟨hazlo, hazhi, hll, hsig, hlm⟩ | ⟨hazlo, hazhi, hll, hsig, hlm⟩ | ⟨hazlo, hazhi, hll, hsig, hlm⟩ | ⟨hazz, hll, hsig⟩ | ⟨hazz, hll, hsig⟩
    · linarith only [hH, hSeq, hVeq, ha, hazz, hchg, hdeq, hg1, hll, hlm, hratio, hres, hzd0, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hchg, hdeq, hff, hg1, hh, hll, hlm, hratio, hres, hsf, hyd, hyy1, hzd0, hzz]
    · linarith only [hH, hSeq, hVeq, ha, hazz, hchg, hdeq, hg1, hll, hlm, hratio, hres, hzd0, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hchg, hdeq, hff, hg1, hh, hll, hlm, hratio, hres, hsf, hyd, hyy1, hzd0, hzz]
    · linarith only [hH, hSeq, hVeq, ha, hazz, hchgLo, hdeq, hg1, hll, hlm, hratio, hres, hzd0, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hSeq, hVeq, ha, hazz, hchg, hchgLo, hcr1, hdeq, hll, hm, hmcap, hratio, hres, hsf, hwr, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hchg, hcr1, hcr2, hdeq, hep1, hff, hg1, hll, hpb1, hpl, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hchg, hcr1, hcr2, hdeq, hep1, hff, hg1, hll, hpb1, hpl, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hSeq, hVeq, ha, hazz, hchgLo, hcr1, hdeq, hg1, hll, hm, hmcap, hratio, hres, hsf, hwr, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hchgLo, hcr1, hdeq, hff, hg1, hh, hll, hloss, hpeq, hratio, hsc2, hsf, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hchgLo, hcr1, hcr2, hdeq, hff, hg1, hh, hll, hloss, hpeq, hratio, hsc2, hsf, hyd, hyy1, hzd0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hSeq, hVeq, ha, hazz, hchgLo, hcr1, hdeq, hep0, hg1, hh, hll, hm, hpb2, hpb_pos, hratio, hres, hsf, hwr, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hchgLo, hcr1, hdeq, hff, hg1, hh, hll, hloss, hpeq, hratio, hsc2, hsf, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hchgLo, hcr1, hcr2, hdeq, hff, hg1, hh, hll, hloss, hpeq, hratio, hsc2, hsf, hyd, hyy1, hzd0, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hchg, hdeq, hep1, hff, hg1, hll, hloss, hm, hp, hpb1, hpeq, hratio, hsc2, hsf, hwp, hyy1, hzd0, hzz]
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hchg, hcr1, hdeq, hg1, hll, hloss, hm, hp, hpeq, hratio, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hchg, hcr1, hcr2, hdeq, hff, hg1, hh, hll, hp, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hchg, hcr1, hcr2, hdeq, hff, hg1, hh, hll, hp, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hchg, hcr1, hdeq, hg1, hll, hloss, hm, hp, hpeq, hratio, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hchg, hcr1, hcr2, hdeq, hff, hg1, hh, hll, hp, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hchg, hcr1, hcr2, hdeq, hff, hg1, hh, hll, hp, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hSeq, hVeq, ha, hazz, hchg, hchgLo, hcr1, hdeq, hll, hmcap, hratio, hres, hsc1, hsf, hwr, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hchg, hcr1, hcr2, hdeq, hep1, hff, hg1, hll, hp, hpb1, hpl, hratio, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hchg, hcr1, hcr2, hdeq, hep1, hff, hg1, hll, hp, hpb1, hpl, hratio, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hSeq, hVeq, ha, hazz, hchg, hcr1, hdeq, hep0, hg1, hh, hll, hpb1, hratio, hres, hsc1, hsf, hwr, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hchgLo, hcr1, hcr2, hdeq, hep0, hff, hg1, hh, hll, hpl, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hchg, hcr1, hcr2, hdeq, hep0, hff, hg1, hh, hll, hpl, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hSeq, hVeq, ha, hazz, hchg, hcr1, hdeq, hep0, hg1, hh, hll, hpb2, hpb_pos, hratio, hres, hsc1, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hchgLo, hcr1, hcr2, hdeq, hep0, hff, hg1, hh, hll, hpl, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hchg, hcr1, hcr2, hdeq, hep0, hff, hg1, hh, hll, hpl, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hchg, hdeq, hdl, hep0, hg1, hll, hloss, hp, hpeq, hratio, hsc1, hsc2, hsf, hzd0, hzz]
    · linarith only [hDeq, hH, hP, hSeq, hVeq, ha, hazz, hcf, hchg, hdeq, hff, hg1, hh, hlm, hratio, hres, hsf, hyy1, hzd0, hzz]
    · linarith only [hDeq, hH, hP, hSeq, hVeq, ha, hazz, hcf, hchgLo, hdeq, hff, hg1, hh, hll, hratio, hres, hsf, hyy1, hzd0, hzz]
    · linarith only [hH, hSeq, hVeq, ha, hazz, hchgLo, hdeq, hg1, hll, hlm, hratio, hres, hzd0, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hchg, hdeq, he2_lo, hg1, hll, hlm, hratio, hres, hyd, hzd0, hzz]
    · linarith only [hH, hSeq, hVeq, ha, hazhi, hchg, hdeq, hg1, hll, hlm, hratio, hres, hzd0, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, ha, hazhi, hchgLo, hdeq, he2_lo, hg1, hll, hlm, hratio, hres, hyd, hzd0, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hchgLo, hdeq, hg1, hll, hlm, hloss, hpeq, hratio, hsc2, hsf, hzd0, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hchgLo, hdeq, hep0, hg1, hll, hlm, hloss, hp, hpeq, hpl, hratio, hsc2, hsf, hzd0, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hcf, hchgLo, hdeq, hg1, hll, hlm, hmcap, hmp, hp, hpb2, hratio, hsf, hwr, hzd0, hzz]
          · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hcf, hchgLo, hdeq, hep0, hg1, hh, hll, hlm, hmcap, hmp, hp, hpb2, hratio, hsf, hwr, hzd0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hcf, hchgLo, hdeq, hep0, hg1, hh, hll, hlm, hmp, hp, hpb2, hpb_pos, hratio, hsf, hwr, hzd0, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hSeq, hVeq, hazz, hchgLo, hdeq, he2_lo, hg1, hll, hlm, hloss, hpeq, hratio, hsc2, hsf, hyd, hzd0, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hchgLo, hdeq, he2_lo, hep0, hg1, hll, hlm, hmcap, hpl, hratio, hsc1, hyd, hzd0, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, ha, hcf, hchgLo, hdl, he2_lo, hff, hg1, hh, hll, hlm, hmcap, hmp, hp, hpb1, hpb2, hsf, hwr, hyd, hyy1]
          · linarith only [hDeq, hH, ha, hcf, hchgLo, hdl, he2_lo, hep0, hff, hg1, hh, hll, hlm, hmcap, hmp, hp, hpb2, hsf, hwr, hyd, hyy1]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hH, ha, hcf, hchgLo, hdl, hep0, hff, hg1, hh, hll, hlm, hmp, hp, hpb2, hpb_pos, hsf, hwr, hyd, hyy1, hzz]
    · linarith only [hH, hazz, hsig, hzd0]
    · linarith only [hH, hazz, hsig, hzd0]
    · linarith only [hH, hSeq, hVeq, ha, hchg, hdeq, hg1, hll, hlm, hratio, hres, hsig, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hdeq, he2_lo, hg1, hll, hlm, hratio, hres, hsig, hyd, hzd0, hzz]
    · linarith only [hSeq, hVeq, ha, hazhi, hchg, hdeq, hg1, hll, hlm, hratio, hres, hzd0, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, ha, hazhi, hchgLo, hdeq, he2_lo, hg1, hll, hlm, hratio, hres, hyd, hzd0, hzz]
    · linarith only [hH, hazlo, hsig, hzd0]
    · linarith only [hH, hazlo, hsig, hzd0]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hSeq, hVeq, hazz, hchgLo, hdeq, he2_lo, hg1, hll, hloss, hpeq, hratio, hsc2, hsf, hwp, hzd0, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hchgLo, hdeq, he2_lo, hep0, hff, hg1, hll, hloss, hp, hpb1, hpeq, hratio, hsc2, hsf, hwp, hyy1, hzd0, hzz]
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, hazz, hchgLo, hcr1, hdeq, hep0, hg1, hll, hloss, hmcap, hp, hpeq, hratio, hsc2, hsf, hwr, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hazz, hchgLo, hcr1, hcr2, hdeq, he2_lo, hep0, hff, hg1, hh, hll, hpl, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hazz, hchgLo, hcr1, hcr2, hdeq, he2_lo, hep0, hff, hg1, hh, hll, hpl, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, hazz, hchgLo, hcr1, hdeq, hep0, hg1, hh, hll, hloss, hp, hpb2, hpb_pos, hpeq, hratio, hsc2, hsf, hwr, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hchgLo, hcr1, hcr2, hdeq, he2_lo, hep0, hff, hg1, hh, hll, hpl, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0]
            · linarith only [hDeq, hH, hSeq, hVeq, hazz, hchgLo, hcr1, hcr2, hdeq, he2_lo, hep0, hff, hg1, hh, hll, hpl, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hcf, hchgLo, hdeq, hg1, hll, hloss, hmcap, hmp, hp, hpb2, hpeq, hratio, hsc2, hsf, hwr, hzd0, hzz]
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hchgLo, hcr1, hdeq, hg1, hll, hloss, hmcap, hp, hpeq, hratio, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, ha, hcf, hchgLo, hcr1, hdl, he2_lo, hep0, hff, hg1, hh, hll, hmcap, hmp, hp, hpb2, hsf, hwr, hyd, hyy1]
            · linarith only [hDeq, hH, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hll, hmcap, hp, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hchgLo, hcr1, hdeq, hep0, hg1, hh, hll, hloss, hp, hpb2, hpb_pos, hpeq, hratio, hsc2, hsf, hwr, hzd0, hzz]
            · linarith only [hDeq, hH, hcf, hchgLo, hcr1, hdl, he2_lo, hep0, hff, hg1, hh, hll, hmp, hp, hpb2, hpb_pos, hsf, hwr, hyd, hyy1, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hazz, hchgLo, hcr1, hcr2, hdeq, he2_lo, hep0, hff, hg1, hh, hll, hp, hpb2, hpb_pos, hratio, hsf, hwr, hyd, hyy1, hzd0, hzz]
    · linarith only [hH, hazz, hsig, hzd0]
  · have he2_lo : (0 : ℤ) ≤ e2 := by clear * - ho hsf hzz; omega
    rcases hhell with ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazlo, hazhi, hll, hlm⟩ | ⟨hazlo, hazhi, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hsig, hlm⟩ | ⟨hazz, hll, hsig, hlm⟩ | ⟨hazz, hll, hsig, hlm⟩ | ⟨hazz, hll, hsig, hlm⟩ | ⟨hazlo, hazhi, hll, hsig, hlm⟩ | ⟨hazlo, hazhi, hll, hsig, hlm⟩ | ⟨hazlo, hazhi, hll, hsig, hlm⟩ | ⟨hazlo, hazhi, hll, hsig, hlm⟩ | ⟨hazz, hll, hsig⟩ | ⟨hazz, hll, hsig⟩
    · linarith only [hH, hSeq, hVeq, ha, hazz, hchgLo, hdeq, hg1, hll, hlm, hratio, hres, hzd0, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hchgLo, hdeq, hff, hg1, hh, hll, hlm, hratio, hres, hsf, hyd, hyy1, hzd0, hzz]
    · linarith only [hH, hSeq, hVeq, ha, hazz, hchgLo, hdeq, hg1, hll, hlm, hratio, hres, hzd0, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hchgLo, hdeq, hff, hg1, hh, hll, hlm, hratio, hres, hsf, hyd, hyy1, hzd0, hzz]
    · linarith only [hH, hSeq, hVeq, ha, hazz, hchgLo, hdeq, hg1, hll, hlm, hratio, hres, hzd0, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hchgLo, hdeq, hff, hg1, hh, hll, hlm, hratio, hres, hsf, hyd, hyy1, hzd0, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hchgLo, hdeq, he2_lo, hg1, hlm, hratio, hres, hwp, hzd, hzz]
    · linarith only [hDeq, hH, hP, hSeq, hVeq, ha, hazz, hcf, hchgLo, hdeq, he2_lo, hg1, hlm, hratio, hres, hyd, hzd0, hzz]
    · linarith only [hH, hSeq, hVeq, ha, hazz, hchgLo, hdeq, hg1, hll, hlm, hratio, hres, hzd0, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hchgLo, hdeq, he2_lo, hg1, hll, hlm, hratio, hres, hyd, hzd0, hzz]
    · linarith only [hH, hSeq, hVeq, ha, hazhi, hchgLo, hdeq, hg1, hll, hlm, hratio, hres, hzd, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, ha, hazhi, hchgLo, hdeq, he2_lo, hg1, hll, hlm, hratio, hres, hyd, hzd0, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hchgLo, hdeq, hg1, hll, hlm, hloss, hpeq, hratio, hsc2, hsf, hzd0, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hchgLo, hdeq, hep0, hg1, hll, hlm, hloss, hp, hpeq, hpl, hratio, hsc2, hsf, hzd0, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hSeq, hVeq, ha, hcf, hchgLo, hdeq, hg1, hll, hlm, hmcap, hmp, hp, hpb2, hres, hsf, hwr, hzd0, hzz]
          · linarith only [hDeq, hH, hSeq, hVeq, ha, hcf, hchgLo, hdeq, hep0, hg1, hh, hll, hlm, hmcap, hmp, hp, hpb2, hres, hsf, hwr, hzd0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hH, hSeq, hVeq, ha, hcf, hchgLo, hdeq, hep0, hg1, hh, hll, hlm, hmp, hp, hpb2, hpb_pos, hres, hsf, hwr, hzd0, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hSeq, hVeq, hazz, hchgLo, hdeq, he2_lo, hg1, hll, hlm, hloss, hpeq, hratio, hsc2, hsf, hyd, hzd0, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hchgLo, hdeq, hep0, hff, hg1, hh, hll, hlm, hmcap, hpl, hratio, hsc1, hsf, hyd, hyy1, hzd0, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, ha, hcf, hchgLo, hdl, he2_lo, hff, hg1, hh, hll, hlm, hmcap, hmp, hp, hpb1, hpb2, hsf, hwr, hyd, hyy1]
          · linarith only [hDeq, hH, hcf, hchgLo, hdl, he2_lo, hep0, hff, hg1, hh, hll, hlm, hmcap, hmp, hp, hpb2, hsf, hwr, hyd, hyy1, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hH, hcf, hchgLo, hdl, he2_lo, hep0, hff, hg1, hh, hll, hlm, hmp, hp, hpb2, hpb_pos, hsf, hwr, hyd, hyy1, hzz]
    · linarith only [hH, hazz, hsig, hzd0]
    · linarith only [hH, hazz, hsig, hzd0]
    · linarith only [hH, hSeq, hVeq, ha, hchgLo, hdeq, hg1, hll, hlm, hratio, hres, hsig, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hchgLo, hdeq, he2_lo, hg1, hll, hlm, hratio, hres, hyd, hzd0, hzz]
    · linarith only [hH, hSeq, hVeq, ha, hazhi, hchgLo, hdeq, hg1, hll, hlm, hratio, hres, hzd0, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, ha, hazhi, hchgLo, hdeq, he2_lo, hg1, hll, hlm, hratio, hres, hyd, hzd0, hzz]
    · linarith only [hH, hazlo, hsig, hzd0]
    · linarith only [hH, hazlo, hsig, hzd0]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hSeq, hVeq, hazz, hchgLo, hdeq, he2_lo, hg1, hll, hloss, hpeq, hratio, hsc2, hsf, hwp, hzd0, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hchgLo, hdeq, he2_lo, hep0, hff, hg1, hll, hloss, hp, hpb1, hpeq, hratio, hsc2, hsf, hwp, hyy1, hzd0, hzz]
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, hazz, hchgLo, hcr1, hdeq, hep0, hg1, hll, hloss, hmcap, hp, hpeq, hratio, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hazz, hchgLo, hcr1, hcr2, hdeq, he2_lo, hep0, hff, hg1, hh, hll, hpl, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hazz, hchgLo, hcr1, hcr2, hdeq, he2_lo, hep0, hff, hg1, hh, hll, hpl, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, hazz, hchgLo, hcr1, hdeq, hep0, hg1, hh, hll, hloss, hp, hpb2, hpb_pos, hpeq, hratio, hsc2, hsf, hwr, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hchgLo, hcr1, hcr2, hdeq, he2_lo, hep0, hg1, hll, hpl, hratio, hsc1, hsf, hwr, hyd, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hchgLo, hcr1, hcr2, hdeq, he2_lo, hep0, hg1, hll, hpl, hratio, hsc1, hsf, hwr, hyd, hzd0, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, ha, hchgLo, hcr1, hg1, hll, hloss, hmcap, hp, hpeq, hres, hsc2, hsf, hwr, hzd0, hzz]
            · linarith only [hDeq, hH, ha, hcf, hchgLo, hcr1, hdl, hep0, hff, hg1, hh, hll, hmcap, hmp, hp, hpb2, hsf, hwr, hyd, hyy1, hzz]
            · linarith only [hDeq, hH, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hll, hmcap, hp, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, ha, hchgLo, hcr1, hg1, hll, hloss, hmcap, hp, hpeq, hres, hsc2, hsf, hwr, hzd0, hzz]
            · linarith only [hDeq, hH, hcf, hchgLo, hcr1, hdl, he2_lo, hep0, hff, hg1, hh, hll, hmcap, hmp, hp, hpb2, hsf, hwr, hyd, hyy1, hzz]
            · linarith only [hDeq, hH, hchgLo, hcr1, hcr2, hdl, he2_lo, hep0, hff, hg1, hh, hll, hmcap, hp, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, ha, hchgLo, hcr1, hep0, hg1, hh, hll, hloss, hp, hpb2, hpb_pos, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hcf, hchgLo, hcr1, hdl, he2_lo, hep0, hff, hg1, hh, hll, hmp, hp, hpb2, hpb_pos, hsf, hwr, hyd, hyy1, hzz]
            · linarith only [hDeq, hH, hchgLo, hcr1, hcr2, hdl, he2_lo, hep0, hff, hg1, hh, hll, hp, hpb2, hpb_pos, hsf, hwr, hyd, hyy1, hzd0, hzz]
    · linarith only [hH, hazz, hsig, hzd0]

private theorem lossHasse6418_one_int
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
    (hhell : let LF := zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz
      let LS := g1 + yd - wp
      (az = 0 ∧ 0 ≤ Hell ∧ 4 * LF ≤ H) ∨
      (az = 0 ∧ 0 ≤ Hell ∧ 4 * LS ≤ H) ∨
      (az = 0 ∧ 2 * H ≤ Hell ∧ 4 * LF ≤ 3 * H) ∨
      (az = 0 ∧ 2 * H ≤ Hell ∧ 4 * LS ≤ 3 * H) ∨
      (az = 0 ∧ 4 * H ≤ Hell ∧ 4 * LF ≤ 5 * H) ∨
      (az = 0 ∧ 4 * H ≤ Hell ∧ 4 * LS ≤ 5 * H) ∨
      (az = 0 ∧ 6 * H ≤ Hell ∧ 4 * LF - H ≤ Hell) ∨
      (az = 0 ∧ 6 * H ≤ Hell ∧ 4 * LS - H ≤ Hell) ∨
      (16 * az ≤ -2 * H ∧ 0 ≤ Hell ∧ LF ≤ 4 * az) ∨
      (16 * az ≤ -2 * H ∧ 0 ≤ Hell ∧ LS ≤ 4 * az) ∨
      (2 * H ≤ 16 * az ∧ 16 * az ≤ 4 * H ∧ 0 ≤ Hell ∧ LF ≤ 0) ∨
      (2 * H ≤ 16 * az ∧ 16 * az ≤ 4 * H ∧ 0 ≤ Hell ∧ LS ≤ 0) ∨
      (6 * H ≤ 16 * az ∧ 0 ≤ Hell ∧ LF ≤ 0) ∨
      (6 * H ≤ 16 * az ∧ 0 ≤ Hell ∧ LS ≤ 0) ∨
      (16 * az ≤ -H ∧ -H ≤ Hell ∧ H ≤ 16 * az - 4 * zd ∧ LF ≤ 4 * az) ∨
      (16 * az ≤ -H ∧ -H ≤ Hell ∧ H ≤ 16 * az - 4 * zd ∧ LS ≤ 4 * az) ∨
      (16 * az ≤ -H ∧ -H ≤ Hell ∧ H ≤ 4 * zd - 16 * az ∧ LF ≤ 4 * az) ∨
      (16 * az ≤ -H ∧ -H ≤ Hell ∧ H ≤ 4 * zd - 16 * az ∧ LS ≤ 4 * az) ∨
      (H ≤ 16 * az ∧ 16 * az ≤ 5 * H ∧ -H ≤ Hell ∧ H ≤ 16 * az - 4 * zd ∧ LF ≤ 0) ∨
      (H ≤ 16 * az ∧ 16 * az ≤ 5 * H ∧ -H ≤ Hell ∧ H ≤ 16 * az - 4 * zd ∧ LS ≤ 0) ∨
      (H ≤ 16 * az ∧ 16 * az ≤ 5 * H ∧ -H ≤ Hell ∧ H ≤ 4 * zd - 16 * az ∧ LF ≤ 0) ∨
      (H ≤ 16 * az ∧ 16 * az ≤ 5 * H ∧ -H ≤ Hell ∧ H ≤ 4 * zd - 16 * az ∧ LS ≤ 0) ∨
      (7 * H ≤ 16 * az ∧ -H ≤ Hell ∧ H ≤ 16 * az - 4 * zd) ∨
      (7 * H ≤ 16 * az ∧ -H ≤ Hell ∧ H ≤ 4 * zd - 16 * az)) :
    71 * g1 - 63 * R ≤ 12 * k + 218 * x + 66 * zz + 9 * chg + 2 * Hell + (150) := by
  suffices hgoal : 71 * g1 - 63 * R - (12 * k + 218 * x + 66 * zz + 9 * chg + 2 * Hell) ≤ (150) by linarith only [hgoal]
  dsimp only at hhell
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
  · have he2_lo : (0 : ℤ) ≤ e2 := by clear * - ho hsf hzz; omega
    rcases hhell with ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazlo, hazhi, hll, hlm⟩ | ⟨hazlo, hazhi, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hsig, hlm⟩ | ⟨hazz, hll, hsig, hlm⟩ | ⟨hazz, hll, hsig, hlm⟩ | ⟨hazz, hll, hsig, hlm⟩ | ⟨hazlo, hazhi, hll, hsig, hlm⟩ | ⟨hazlo, hazhi, hll, hsig, hlm⟩ | ⟨hazlo, hazhi, hll, hsig, hlm⟩ | ⟨hazlo, hazhi, hll, hsig, hlm⟩ | ⟨hazz, hll, hsig⟩ | ⟨hazz, hll, hsig⟩
    · linarith only [hDeq, hSeq, hVeq, hazz, hchg, hdeq, he2_lo, hff, hg1, hh, hll, hratio, hres, hsf, hwp, hyy1, hzd, hzz]
    · linarith only [hDeq, hP, hSeq, hVeq, hazz, hcf, hchg, hdeq, hdl, he2_lo, hep0, hg1, hll, hm, hratio, hzd, hzz]
    · linarith only [hDeq, hH, hP, hSeq, hVeq, hazz, hcf, hchg, hdeq, hdl, he2_lo, hep0, hg1, hll, hm, hratio, hzd, hzz]
    · linarith only [hDeq, hH, hP, hSeq, hVeq, hazz, hcf, hchg, hdeq, hdl, he2_lo, hep0, hg1, hll, hm, hratio, hzd, hzz]
    · linarith only [hDeq, hH, hP, hSeq, hVeq, hazz, hcf, hchg, hdeq, hdl, he2_lo, hep0, hg1, hll, hm, hratio, hzd, hzz]
    · linarith only [hDeq, hH, hP, hSeq, hVeq, hazz, hcf, hchg, hdeq, hdl, he2_lo, hep0, hg1, hll, hm, hratio, hzd, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, hazz, hchg, hdeq, hdl, he2_lo, hep0, hg1, hll, hm, hratio, hwp, hzd, hzz]
    · linarith only [hDeq, hH, hP, hSeq, hVeq, hazz, hcf, hchg, hdeq, he2_lo, hff, hg1, hh, hll, hratio, hres, hsf, hyy1, hzd, hzz]
    · linarith only [hH, hSeq, hVeq, ha, hazz, hchg, hdeq, hg1, hll, hlm, hratio, hres, hzd, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, hazz, hchg, hdeq, he2_lo, hff, hg1, hh, hll, hlm, hratio, hres, hsf, hyd, hyy1, hzd, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hP, hSeq, hVeq, ha, hazlo, hcf, hchg, hdeq, he2_lo, hg1, hll, hlm, hloss, hpeq, hratio, hsc2, hsf, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hH, hP, hSeq, hVeq, hazlo, hcf, hchg, hdeq, he2_lo, hep0, hg1, hll, hlm, hloss, hp, hpeq, hpl, hratio, hsc2, hsf, hzd, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hSeq, hVeq, hazlo, hcf, hchg, hdeq, he2_lo, hg1, hll, hlm, hloss, hmcap, hmp, hp, hpb2, hpeq, hratio, hsc2, hsf, hwp, hwr, hzz]
          · linarith only [hDeq, hH, hP, hSeq, hVeq, hazlo, hcf, hchg, hdeq, he2_lo, hep0, hg1, hh, hll, hlm, hloss, hmcap, hmp, hp, hpb2, hpeq, hratio, hsc2, hsf, hwr, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hH, hSeq, hVeq, hazlo, hcf, hchg, hdeq, he2_lo, hep0, hff, hg1, hh, hll, hlm, hmp, hp, hpb2, hpb_pos, hratio, hsf, hwr, hyy0, hzd, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hSeq, hchg, he2_lo, hff, hg1, hh, hll, hloss, hpeq, hres, hsc2, hsf, hwp, hyy1, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hchg, hdl, he2_lo, hep0, hff, hh, hll, hlm, hloss, hp, hpeq, hpl, hsc2, hsf, hwp, hyd, hyy1, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hSeq, hcf, hchg, he2_lo, hll, hlm, hloss, hmcap, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwp, hwr, hyd, hzz]
          · linarith only [hDeq, hSeq, hcf, hchg, he2_lo, hep0, hh, hll, hlm, hloss, hmcap, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwp, hwr, hyd, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hP, hcf, hchg, hdl, he2_lo, hep0, hh, hll, hlm, hloss, hmp, hpb2, hpb_pos, hpeq, hsc2, hsf, hwr, hyd, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hchg, hdeq, he2_lo, hg1, hll, hlm, hloss, hpeq, hratio, hsc2, hsf, hwp, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hH, hP, hSeq, hVeq, hazz, hcf, hchg, hdeq, he2_lo, hep0, hg1, hll, hlm, hm, hpl, hratio, hzd, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hSeq, hVeq, hazz, hcf, hchg, hdeq, he2_lo, hg1, hll, hlm, hloss, hmcap, hmp, hp, hpb2, hpeq, hratio, hsc2, hsf, hwp, hwr, hzz]
          · linarith only [hDeq, hH, hSeq, hVeq, hazz, hcf, hchg, hdeq, he2_lo, hep0, hg1, hh, hll, hlm, hloss, hmcap, hmp, hp, hpb2, hpeq, hratio, hsc2, hsf, hwp, hwr, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hH, hP, hSeq, hVeq, hazz, hcf, hchg, hdeq, he2_lo, hep0, hg1, hh, hll, hlm, hmp, hp, hpb2, hpb_pos, hratio, hsf, hwr, hzd, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hchg, hdl, he2_lo, hep0, hg1, hll, hloss, hm, hpeq, hsc2, hsf, hwp, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hchg, hdl, he2_lo, hep0, hff, hh, hll, hlm, hloss, hp, hpeq, hpl, hsc2, hsf, hwp, hyd, hyy1, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hSeq, hcf, hchg, he2_lo, hll, hlm, hloss, hmcap, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwp, hwr, hyd, hzz]
          · linarith only [hDeq, hSeq, hcf, hchg, he2_lo, hep0, hh, hll, hlm, hloss, hmcap, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwp, hwr, hyd, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hcf, hchg, hdl, he2_lo, hep0, hff, hh, hll, hlm, hmp, hp, hpb2, hpb_pos, hsf, hwp, hwr, hyd, hyy1, hzz]
    · linarith only [hH, hazz, hsig, hzd]
    · linarith only [hH, hazz, hsig, hzd]
    · linarith only [hH, hSeq, hVeq, ha, hchg, hdeq, hg1, hll, hlm, hratio, hres, hsig, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, hazz, hchg, hdeq, he2_lo, hff, hg1, hh, hll, hlm, hratio, hres, hsf, hsig, hyd, hyy1, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchg, hdeq, he2_lo, hg1, hll, hloss, hpeq, hratio, hsc2, hsf, hsig, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hH, hP, hSeq, hVeq, hazlo, hcf, hchg, hdeq, he2_lo, hep0, hg1, hll, hlm, hloss, hp, hpeq, hpl, hratio, hsc2, hsf, hzd, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchg, hdeq, he2_lo, hg, hg1, hll, hmp, hpb2, hratio, hsig, hzz]
          · linarith only [hDeq, hH, hSeq, hVeq, hcf, hchg, hdeq, he2_lo, hep0, hg1, hh, hll, hm, hmp, hpb2, hratio, hsf, hsig, hwp, hwr, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchg, hdeq, he2_lo, hep0, hg1, hh, hll, hlm, hmp, hp, hpb2, hpb_pos, hratio, hsf, hsig, hwr, hzd, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hSeq, hVeq, hchg, hdeq, he2_lo, hll, hlm, hloss, hpeq, hratio, hsc2, hsf, hsig, hwp, hyd, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hH, hSeq, hVeq, hchg, hdeq, he2_lo, hep0, hff, hh, hll, hlm, hloss, hp, hpeq, hpl, hratio, hsc2, hsf, hsig, hwp, hyd, hyy1, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchg, hdeq, he2_lo, hg1, hll, hm, hmcap, hmp, hpb2, hratio, hsf, hsig, hwr, hzz]
          · linarith only [hDeq, hH, hSeq, hVeq, hcf, hchg, hdeq, he2_lo, hep0, hg1, hh, hll, hlm, hm, hmp, hpb2, hratio, hsf, hsig, hwr, hyd, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hH, hSeq, hVeq, hcf, hchg, hdeq, he2_lo, hep0, hg1, hh, hll, hlm, hloss, hmp, hpb2, hpb_pos, hpeq, hratio, hsc2, hsf, hsig, hwr, hyd, hzz]
    · linarith only [hH, hSeq, hVeq, ha, hazlo, hchg, hdeq, hg1, hll, hlm, hratio, hres, hsig, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, hchg, hdeq, hdl, he2_lo, hep0, hg1, hll, hlm, hm, hratio, hsig, hyd, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hSeq, hVeq, hchg, hdeq, he2_lo, hg1, hll, hloss, hpeq, hratio, hsc2, hsf, hsig, hwp, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hH, hSeq, hVeq, hchg, hdeq, he2_lo, hep0, hff, hg1, hh, hll, hloss, hp, hpeq, hpl, hratio, hsc2, hsf, hsig, hwp, hyy1, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hSeq, hVeq, hcf, hchg, hdeq, he2_lo, hg1, hll, hloss, hmcap, hmp, hpb2, hpeq, hratio, hsc2, hsf, hsig, hwp, hwr, hzz]
          · linarith only [hDeq, hH, hSeq, hVeq, hcf, hchg, hdeq, he2_lo, hep0, hg1, hh, hll, hloss, hmcap, hmp, hpb2, hpeq, hratio, hsc2, hsf, hsig, hwp, hwr, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hH, hSeq, hVeq, hcf, hchg, hdeq, he2_lo, hep0, hg1, hh, hll, hloss, hmp, hpb2, hpb_pos, hpeq, hratio, hsc2, hsf, hsig, hwp, hwr, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, hchg, hdeq, hdl, he2_lo, hep0, hg1, hll, hm, hratio, hsig, hwp, hzz]
  · have he2_lo : (-1 : ℤ) ≤ e2 := by clear * - ho hsf hzz; omega
    rcases hhell with ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazlo, hazhi, hll, hlm⟩ | ⟨hazlo, hazhi, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hsig, hlm⟩ | ⟨hazz, hll, hsig, hlm⟩ | ⟨hazz, hll, hsig, hlm⟩ | ⟨hazz, hll, hsig, hlm⟩ | ⟨hazlo, hazhi, hll, hsig, hlm⟩ | ⟨hazlo, hazhi, hll, hsig, hlm⟩ | ⟨hazlo, hazhi, hll, hsig, hlm⟩ | ⟨hazlo, hazhi, hll, hsig, hlm⟩ | ⟨hazz, hll, hsig⟩ | ⟨hazz, hll, hsig⟩
    · linarith only [hH, hSeq, hVeq, ha, hazz, hchg, hdeq, hg1, hll, hlm, hratio, hres, hzd0, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hchg, hdeq, hff, hg1, hh, hll, hlm, hratio, hres, hsf, hyd, hyy1, hzd0, hzz]
    · linarith only [hH, hSeq, hVeq, ha, hazz, hchg, hdeq, hg1, hll, hlm, hratio, hres, hzd0, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hchg, hdeq, hff, hg1, hh, hll, hlm, hratio, hres, hsf, hyd, hyy1, hzd0, hzz]
    · linarith only [hH, hSeq, hVeq, ha, hazz, hchgLo, hdeq, hg1, hll, hlm, hratio, hres, hzd0, hzz]
    · linarith only [hDeq, hP, hSeq, hVeq, hazz, hcf, hchg, hdeq, hff, hg1, hh, hll, ho, hratio, hres, hsf, hyy1, hzd0, hzz]
    · linarith only [hDeq, hH, hP, hSeq, hVeq, ha, hazz, hcf, hchg, hdeq, hff, hg1, hh, hlm, hratio, hres, hsf, hyy1, hzd0, hzz]
    · linarith only [hDeq, hH, hP, hSeq, hVeq, ha, hazz, hcf, hchgLo, hdeq, hff, hg1, hh, hll, hratio, hres, hsf, hyy1, hzd0, hzz]
    · linarith only [hH, hSeq, hVeq, ha, hazz, hchgLo, hdeq, hg1, hll, hlm, hratio, hres, hzd0, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, hazz, hchg, hdeq, he2_lo, hff, hg1, hh, hll, hlm, hratio, hres, hsf, hyd, hyy1, hzd0, hzz]
    · linarith only [hH, hSeq, hVeq, ha, hazhi, hchg, hdeq, hg1, hll, hlm, hratio, hres, hzd0, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, hazhi, hchgLo, hdeq, he2_lo, hff, hg1, hh, hll, hlm, ho, hratio, hres, hsf, hyd, hyy1, hzd0]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hchgLo, hdeq, hg1, hll, hlm, hloss, hpeq, hratio, hsc2, hsf, hzd0, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hchgLo, hdeq, hep0, hg1, hll, hlm, hloss, hp, hpeq, hpl, hratio, hsc2, hsf, hzd0, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hcf, hchgLo, hdeq, hg1, hll, hloss, hmcap, hmp, hp, hpb2, hpeq, hratio, hsc2, hsf, hwr, hzd0, hzz]
          · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hcf, hchgLo, hdeq, hep0, hg1, hh, hll, hlm, hloss, hmp, hp, hpb2, hpeq, hratio, hsc2, hsf, hwr, hzd0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hcf, hchgLo, hdeq, hep0, hg1, hh, hll, hlm, hmp, hp, hpb2, hpb_pos, hratio, hsf, hwr, hzd0, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hSeq, hVeq, hazz, hchgLo, hdeq, he2_lo, hg1, hll, hlm, hloss, ho, hpeq, hratio, hsc2, hsf, hyd, hzd0]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hchgLo, hdeq, he2_lo, hep0, hff, hg1, hh, hll, hlm, hloss, hp, hpeq, hpl, hratio, hsc2, hsf, hyd, hyy1, hzd0]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, ha, hcf, hchgLo, hdl, he2_lo, hff, hg1, hh, hll, hlm, hmcap, hmp, hp, hpb1, hpb2, hsf, hwr, hyd, hyy1]
          · linarith only [hDeq, hH, ha, hcf, hchgLo, hdl, he2_lo, hep0, hff, hg1, hh, hll, hlm, hmcap, hmp, hp, hpb2, hsf, hwr, hyd, hyy1]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hH, hcf, hchgLo, hdl, hep0, hff, hg1, hh, hll, hlm, hmp, ho, hp, hpb2, hpb_pos, hsf, hwr, hyd, hyy1, hzz]
    · linarith only [hH, hazz, hsig, hzd0]
    · linarith only [hH, hazz, hsig, hzd0]
    · linarith only [hH, hSeq, hVeq, ha, hchg, hdeq, hg1, hll, hlm, hratio, hres, hsig, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, hchg, hdeq, hff, hg1, hh, hll, hlm, ho, hratio, hres, hsf, hsig, hyd, hyy1, hzd0, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hdeq, hg1, hll, hlm, hloss, hpeq, hratio, hsc2, hsf, hsig, hzd0, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hH, hSeq, hVeq, ha, hchgLo, hdeq, hep0, hg1, hll, hlm, hloss, hp, hpeq, hpl, hratio, hsc2, hsf, hsig, hzd0, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
              · rcases hep with hep_eq | hep_eq
                · clear * - hDeq hH hP hSeq hVeq ha hazhi hazlo hcf hchg hchgLo hcr1 hcr2 hdeq hdl he2_lo hep0 hep1 hep_eq hff hg hg1 hg1_0 hh hll hlm hloss hm hmcap hmp ho hoy1 hoy2 hp hpb1 hpb2 hpeq hratio hres hsc1 hsc2 hsf hsig hwp hwr hyd hyy0 hyy1 hzd hzd0 hzz
                  omega
                · linarith only [hSeq, hVeq, ha, hazhi, hchg, hcr1, hdeq, hdl, hep_eq, hg1, hll, hlm, hloss, hoy1, hpeq, hratio, hsc2, hwp, hwr, hzz]
              · rcases hep with hep_eq | hep_eq
                · clear * - hDeq hH hP hSeq hVeq ha hazhi hazlo hcf hchg hchgLo hcr1 hcr2 hdeq hdl he2_lo hep0 hep1 hep_eq hff hg hg1 hg1_0 hh hll hlm hloss hm hmcap hmp ho hoy1 hoy2 hp hpb1 hpb2 hpeq hratio hres hsc1 hsc2 hsf hsig hwp hwr hyd hyy0 hyy1 hzd hzd0 hzz
                  omega
                · linarith only [hSeq, hVeq, ha, hazhi, hchg, hcr1, hdeq, hdl, hep_eq, hg1, hll, hlm, hloss, hpeq, hratio, hsc2, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hazhi, hchg, hcr1, hcr2, hdeq, hdl, hep0, hff, hg1, hll, hp, hpb1, hratio, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hazhi, hchg, hcr1, hcr2, hdeq, hdl, hep0, hff, hg1, hll, hp, hpb1, hratio, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
              · linarith only [hDeq, hH, hSeq, hVeq, hcf, hchgLo, hcr1, hdeq, hep0, hff, hg1, hll, hloss, hmp, hoy1, hoy2, hp, hpb1, hpb2, hpeq, hratio, hsc2, hsig, hwr, hzd0, hzz]
              · rcases hep with hep_eq | hep_eq
                · clear * - hDeq hH hP hSeq hVeq ha hazhi hazlo hcf hchg hchgLo hcr1 hcr2 hdeq hdl he2_lo hep0 hep1 hep_eq hff hg hg1 hg1_0 hh hll hlm hloss hm hmcap hmp ho hoy1 hoy2 hp hpb1 hpb2 hpeq hratio hres hsc1 hsc2 hsf hsig hwp hwr hyd hyy0 hyy1 hzd hzd0 hzz
                  omega
                · linarith only [hDeq, hVeq, ha, hazhi, hchgLo, hcr1, hdeq, hdl, hep_eq, hg1, hll, hlm, hloss, hp, hpeq, hratio, hsc2, hsf, hwr, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hazhi, hchgLo, hcr1, hcr2, hdeq, hdl, hep0, hff, hg1, hh, hll, hp, hratio, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hazhi, hchgLo, hcr1, hcr2, hdeq, hdl, hep0, hff, hg1, hh, hll, hp, hratio, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
              · linarith only [hDeq, hH, hSeq, hVeq, hcf, hchgLo, hcr1, hdeq, hep0, hff, hg1, hll, hloss, hmp, hoy1, hoy2, hp, hpb2, hpb_pos, hpeq, hratio, hsc2, hsig, hwr, hzd0, hzz]
              · rcases hep with hep_eq | hep_eq
                · clear * - hDeq hH hP hSeq hVeq ha hazhi hazlo hcf hchg hchgLo hcr1 hcr2 hdeq hdl he2_lo hep0 hep1 hep_eq hff hg hg1 hg1_0 hh hll hlm hloss hm hmcap hmp ho hoy1 hoy2 hp hpb1 hpb2 hpb_pos hpeq hratio hres hsc1 hsc2 hsf hsig hwp hwr hyd hyy0 hyy1 hzd hzd0 hzz
                  omega
                · linarith only [hDeq, hSeq, hVeq, ha, hazhi, hchgLo, hdeq, hdl, hep_eq, hg1, hll, hlm, hloss, hp, hpeq, hratio, hsc2, hsf, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hazhi, hchgLo, hcr1, hcr2, hdeq, hdl, hep0, hff, hg1, hh, hll, hp, hratio, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hazhi, hchgLo, hcr1, hcr2, hdeq, hdl, he2_lo, hep0, hff, hg1, hh, hll, hp, hratio, hsf, hwr, hyd, hyy1, hzd0]
    · linarith only [hDeq, hH, hSeq, hVeq, hazhi, hchgLo, hdeq, hff, hg1, hh, hll, hlm, ho, hratio, hres, hsf, hyd, hyy1, hzd0, hzz]
    · linarith only [hH, hazlo, hsig, hzd0]
    · linarith only [hH, hazlo, hsig, hzd0]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hP, hSeq, hVeq, hazz, hcf, hchgLo, hdeq, hg1, hll, hloss, ho, hpeq, hratio, hsc2, hsf, hzd0, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hP, hSeq, hVeq, ha, hazz, hcf, hchgLo, hdeq, he2_lo, hep0, hff, hg1, hll, hloss, hp, hpb1, hpeq, hratio, hsc2, hsf, hyy1, hzd0, hzz]
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hP, hSeq, hVeq, hazz, hcf, hchgLo, hcr1, hdeq, he2_lo, hep0, hg1, hll, hloss, hp, hpeq, hratio, hsc2, hsf, hwr, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hazz, hchgLo, hcr1, hcr2, hdeq, he2_lo, hep0, hff, hg1, hh, hll, hpl, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hazz, hchgLo, hcr1, hcr2, hdeq, he2_lo, hep0, hff, hg1, hh, hll, hpl, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, hazz, hchgLo, hcr1, hdeq, hep0, hg1, hh, hll, hloss, hp, hpb2, hpb_pos, hpeq, hratio, hsc2, hsf, hwr, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hchgLo, hcr1, hcr2, hdeq, he2_lo, hep0, hff, hg1, hh, hll, hpl, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0]
            · linarith only [hDeq, hH, hSeq, hVeq, hazz, hchgLo, hcr1, hcr2, hdeq, he2_lo, hep0, hff, hg1, hh, hll, hpl, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hcf, hchgLo, hdeq, hg1, hll, hloss, hmcap, hmp, hp, hpb2, hpeq, hratio, hsc2, hsf, hwr, hzd0, hzz]
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, hazz, hcf, hchgLo, hcr1, hdeq, hep0, hg1, hh, hll, hloss, hmcap, hmp, hpb2, hpeq, hratio, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, ha, hcf, hchgLo, hcr1, hdl, he2_lo, hep0, hff, hg1, hh, hll, hmcap, hmp, hp, hpb2, hsf, hwr, hyd, hyy1]
            · linarith only [hDeq, hH, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hll, hmcap, ho, hp, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, hazz, hcf, hchgLo, hcr1, hdeq, hep0, hg1, hh, hll, hloss, hmp, hpb2, hpb_pos, hpeq, hratio, hsc2, hsf, hwr, hzd0, hzz]
            · linarith only [hDeq, hH, hcf, hchgLo, hcr1, hdl, he2_lo, hep0, hff, hg1, hh, hll, hmp, hp, hpb2, hpb_pos, hsf, hwr, hyd, hyy1, hzz]
            · linarith only [hDeq, hH, hchgLo, hcr1, hcr2, hdl, he2_lo, hep0, hff, hg1, hh, hll, hp, hpb2, hpb_pos, hsf, hwr, hyd, hyy1, hzd0, hzz]
    · linarith only [hH, hazz, hsig, hzd0]
  · have he2_lo : (-1 : ℤ) ≤ e2 := by clear * - ho hsf hzz; omega
    rcases hhell with ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazlo, hazhi, hll, hlm⟩ | ⟨hazlo, hazhi, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hsig, hlm⟩ | ⟨hazz, hll, hsig, hlm⟩ | ⟨hazz, hll, hsig, hlm⟩ | ⟨hazz, hll, hsig, hlm⟩ | ⟨hazlo, hazhi, hll, hsig, hlm⟩ | ⟨hazlo, hazhi, hll, hsig, hlm⟩ | ⟨hazlo, hazhi, hll, hsig, hlm⟩ | ⟨hazlo, hazhi, hll, hsig, hlm⟩ | ⟨hazz, hll, hsig⟩ | ⟨hazz, hll, hsig⟩
    · linarith only [hH, hSeq, hVeq, ha, hazz, hchgLo, hdeq, hg1, hll, hlm, hratio, hres, hzd0, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hchgLo, hdeq, hff, hg1, hh, hll, hlm, hratio, hres, hsf, hyd, hyy1, hzd0, hzz]
    · linarith only [hH, hSeq, hVeq, ha, hazz, hchgLo, hdeq, hg1, hll, hlm, hratio, hres, hzd0, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hchgLo, hdeq, hff, hg1, hh, hll, hlm, hratio, hres, hsf, hyd, hyy1, hzd0, hzz]
    · linarith only [hH, hSeq, hVeq, ha, hazz, hchgLo, hdeq, hg1, hll, hlm, hratio, hres, hzd0, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, hazz, hchgLo, hdeq, hff, hg1, hh, hll, hlm, ho, hratio, hres, hsf, hyd, hyy1, hzd0, hzz]
    · linarith only [hDeq, hH, hP, hSeq, hVeq, ha, hazz, hcf, hchgLo, hdeq, he2_lo, hg1, hlm, hratio, hres, hzd, hzz]
    · linarith only [hDeq, hH, hP, hSeq, hVeq, hazz, hcf, hchgLo, hdeq, hff, hg1, hh, hlm, ho, hratio, hres, hsf, hyd, hyy1, hzd0, hzz]
    · linarith only [hH, hSeq, hVeq, ha, hazz, hchgLo, hdeq, hg1, hll, hlm, hratio, hres, hzd0, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, hazz, hchgLo, hdeq, he2_lo, hff, hg1, hh, hll, hlm, hratio, hres, hsf, hyd, hyy1, hzd0, hzz]
    · linarith only [hH, hSeq, hVeq, ha, hazhi, hchgLo, hdeq, hg1, hll, hlm, hratio, hres, hzd0, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, hazhi, hchgLo, hdeq, hff, hg1, hh, hll, hlm, ho, hratio, hres, hsf, hyd, hyy1, hzd0, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hchgLo, hdeq, hg1, hll, hlm, hloss, hpeq, hratio, hsc2, hsf, hzd0, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hchgLo, hdeq, hep0, hg1, hll, hlm, hloss, hp, hpeq, hpl, hratio, hsc2, hsf, hzd0, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hSeq, ha, hcf, hchgLo, hg1, hll, hloss, hmcap, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzz]
          · linarith only [hDeq, hH, hSeq, hVeq, ha, hcf, hchgLo, hdeq, hep0, hg1, hh, hll, hlm, hloss, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzd0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hH, hSeq, hVeq, ha, hcf, hchgLo, hdeq, hdl, hep0, hg1, hh, hll, hlm, hmp, hp, hpb2, hpb_pos, hsf, hwr, hzd0, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hSeq, hVeq, hazz, hchgLo, hdeq, he2_lo, hg1, hll, hlm, hloss, hpeq, hratio, hsc2, hsf, hyd, hzd0, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hchgLo, hdeq, hep0, hff, hg1, hh, hll, hlm, hloss, hmcap, hpeq, hpl, hratio, hsc2, hsf, hyd, hyy1, hzd0, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, ha, hcf, hchgLo, hdl, he2_lo, hff, hg1, hh, hll, hlm, hmcap, hmp, hp, hpb1, hpb2, hsf, hwr, hyd, hyy1]
          · linarith only [hDeq, hH, hcf, hchgLo, hdl, he2_lo, hep0, hff, hg1, hh, hll, hlm, hmcap, hmp, hp, hpb2, hsf, hwr, hyd, hyy1, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hH, hcf, hchgLo, hdl, he2_lo, hep0, hff, hg1, hh, hll, hlm, hmp, hp, hpb2, hpb_pos, hsf, hwr, hyd, hyy1, hzz]
    · linarith only [hH, hazz, hsig, hzd0]
    · linarith only [hH, hazz, hsig, hzd0]
    · linarith only [hH, hSeq, hVeq, ha, hchgLo, hdeq, hg1, hll, hlm, hratio, hres, hsig, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, hazz, hchgLo, hdeq, hff, hg1, hh, hll, hlm, ho, hratio, hres, hsf, hyd, hyy1, hzd0, hzz]
    · linarith only [hH, hSeq, hVeq, ha, hazhi, hchgLo, hdeq, hg1, hll, hlm, hratio, hres, hzd0, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, hazhi, hchgLo, hdeq, hff, hg1, hh, hll, hlm, ho, hratio, hres, hsf, hyd, hyy1, hzd0, hzz]
    · linarith only [hH, hazlo, hsig, hzd0]
    · linarith only [hH, hazlo, hsig, hzd0]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hP, hSeq, hVeq, hazz, hcf, hchgLo, hdeq, he2_lo, hg1, hll, hloss, hpeq, hratio, hsc2, hsf, hzd0, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hP, hSeq, hVeq, ha, hazz, hcf, hchgLo, hdeq, he2_lo, hep0, hff, hg1, hll, hloss, hp, hpb1, hpeq, hratio, hsc2, hsf, hyy1, hzd0, hzz]
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hP, hSeq, hVeq, hazz, hcf, hchgLo, hcr1, hdeq, he2_lo, hep0, hg1, hll, hloss, hp, hpeq, hratio, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hazz, hchgLo, hcr1, hcr2, hdeq, he2_lo, hep0, hff, hg1, hh, hll, hpl, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hazz, hchgLo, hcr1, hcr2, hdeq, he2_lo, hep0, hff, hg1, hh, hll, hpl, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, hazz, hchgLo, hcr1, hdeq, hep0, hg1, hh, hll, hloss, hp, hpb2, hpb_pos, hpeq, hratio, hsc2, hsf, hwr, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hazz, hchgLo, hcr1, hcr2, hdeq, he2_lo, hep0, hff, hg1, hh, hll, hpl, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hazz, hchgLo, hcr1, hcr2, hdeq, he2_lo, hep0, hff, hg1, hh, hll, hpl, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hSeq, ha, hcf, hchgLo, hg1, hll, hloss, hmcap, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzz]
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hcf, hchgLo, hcr1, hep0, hg1, hh, hll, hloss, hmcap, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzd0, hzz]
            · linarith only [hDeq, hH, hcf, hchgLo, hcr1, hcr2, hdl, he2_lo, hep0, hff, hg1, hh, hll, hmp, hp, hpb2, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hcf, hchgLo, hcr1, hcr2, hdl, he2_lo, hep0, hff, hg1, hh, hll, hmp, hp, hpb2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hchgLo, hcr1, hdl, hep0, hg1, hh, hll, hloss, hp, hpb2, hpb_pos, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hcf, hchgLo, hcr1, hdl, he2_lo, hep0, hff, hg1, hh, hll, hmp, hp, hpb2, hpb_pos, hsf, hwr, hyd, hyy1, hzz]
            · linarith only [hDeq, hH, hchgLo, hcr1, hcr2, hdl, he2_lo, hep0, hff, hg1, hh, hll, hp, hpb2, hpb_pos, hsf, hwr, hyd, hyy1, hzd0, hzz]
    · linarith only [hH, hazz, hsig, hzd0]

private theorem lossHasse6418_zero_int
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
    (hhell : let LF := zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz
      let LS := g1 + yd - wp
      (az = 0 ∧ 0 ≤ Hell ∧ 4 * LF ≤ H) ∨
      (az = 0 ∧ 0 ≤ Hell ∧ 4 * LS ≤ H) ∨
      (az = 0 ∧ 2 * H ≤ Hell ∧ 4 * LF ≤ 3 * H) ∨
      (az = 0 ∧ 2 * H ≤ Hell ∧ 4 * LS ≤ 3 * H) ∨
      (az = 0 ∧ 4 * H ≤ Hell ∧ 4 * LF ≤ 5 * H) ∨
      (az = 0 ∧ 4 * H ≤ Hell ∧ 4 * LS ≤ 5 * H) ∨
      (az = 0 ∧ 6 * H ≤ Hell ∧ 4 * LF - H ≤ Hell) ∨
      (az = 0 ∧ 6 * H ≤ Hell ∧ 4 * LS - H ≤ Hell) ∨
      (16 * az ≤ -2 * H ∧ 0 ≤ Hell ∧ LF ≤ 4 * az) ∨
      (16 * az ≤ -2 * H ∧ 0 ≤ Hell ∧ LS ≤ 4 * az) ∨
      (2 * H ≤ 16 * az ∧ 16 * az ≤ 4 * H ∧ 0 ≤ Hell ∧ LF ≤ 0) ∨
      (2 * H ≤ 16 * az ∧ 16 * az ≤ 4 * H ∧ 0 ≤ Hell ∧ LS ≤ 0) ∨
      (6 * H ≤ 16 * az ∧ 0 ≤ Hell ∧ LF ≤ 0) ∨
      (6 * H ≤ 16 * az ∧ 0 ≤ Hell ∧ LS ≤ 0) ∨
      (16 * az ≤ -H ∧ -H ≤ Hell ∧ H ≤ 16 * az - 4 * zd ∧ LF ≤ 4 * az) ∨
      (16 * az ≤ -H ∧ -H ≤ Hell ∧ H ≤ 16 * az - 4 * zd ∧ LS ≤ 4 * az) ∨
      (16 * az ≤ -H ∧ -H ≤ Hell ∧ H ≤ 4 * zd - 16 * az ∧ LF ≤ 4 * az) ∨
      (16 * az ≤ -H ∧ -H ≤ Hell ∧ H ≤ 4 * zd - 16 * az ∧ LS ≤ 4 * az) ∨
      (H ≤ 16 * az ∧ 16 * az ≤ 5 * H ∧ -H ≤ Hell ∧ H ≤ 16 * az - 4 * zd ∧ LF ≤ 0) ∨
      (H ≤ 16 * az ∧ 16 * az ≤ 5 * H ∧ -H ≤ Hell ∧ H ≤ 16 * az - 4 * zd ∧ LS ≤ 0) ∨
      (H ≤ 16 * az ∧ 16 * az ≤ 5 * H ∧ -H ≤ Hell ∧ H ≤ 4 * zd - 16 * az ∧ LF ≤ 0) ∨
      (H ≤ 16 * az ∧ 16 * az ≤ 5 * H ∧ -H ≤ Hell ∧ H ≤ 4 * zd - 16 * az ∧ LS ≤ 0) ∨
      (7 * H ≤ 16 * az ∧ -H ≤ Hell ∧ H ≤ 16 * az - 4 * zd) ∨
      (7 * H ≤ 16 * az ∧ -H ≤ Hell ∧ H ≤ 4 * zd - 16 * az)) :
    71 * g1 - 63 * R ≤ 12 * k + 218 * x + 66 * zz + 9 * chg + 2 * Hell + (182) := by
  suffices hgoal : 71 * g1 - 63 * R - (12 * k + 218 * x + 66 * zz + 9 * chg + 2 * Hell) ≤ (182) by linarith only [hgoal]
  dsimp only at hhell
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
  · have he2_lo : (0 : ℤ) ≤ e2 := by clear * - ho hsf hzz; omega
    rcases hhell with ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazlo, hazhi, hll, hlm⟩ | ⟨hazlo, hazhi, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hsig, hlm⟩ | ⟨hazz, hll, hsig, hlm⟩ | ⟨hazz, hll, hsig, hlm⟩ | ⟨hazz, hll, hsig, hlm⟩ | ⟨hazlo, hazhi, hll, hsig, hlm⟩ | ⟨hazlo, hazhi, hll, hsig, hlm⟩ | ⟨hazlo, hazhi, hll, hsig, hlm⟩ | ⟨hazlo, hazhi, hll, hsig, hlm⟩ | ⟨hazz, hll, hsig⟩ | ⟨hazz, hll, hsig⟩
    · linarith only [hDeq, hSeq, hVeq, hazz, hchg, hdeq, hdl, he2_lo, hep0, hg1, hll, hm, hratio, hwp, hzd, hzz]
    · linarith only [hDeq, hP, hSeq, hVeq, hazz, hcf, hchg, hdeq, hdl, he2_lo, hep0, hg1, hll, hm, hratio, hzd, hzz]
    · linarith only [hDeq, hH, hP, hSeq, hVeq, hazz, hcf, hchg, hdeq, hdl, he2_lo, hep0, hg1, hll, hm, hratio, hzd, hzz]
    · linarith only [hDeq, hH, hP, hSeq, hVeq, hazz, hcf, hchg, hdeq, hdl, he2_lo, hep0, hg1, hll, hm, hratio, hzd, hzz]
    · linarith only [hDeq, hH, hP, hSeq, hVeq, hazz, hcf, hchg, hdeq, hdl, he2_lo, hep0, hg1, hll, hm, hratio, hzd, hzz]
    · linarith only [hDeq, hH, hP, hSeq, hVeq, hazz, hcf, hchg, hdeq, hdl, he2_lo, hep0, hg1, hll, hm, hratio, hzd, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, hazz, hchg, hdeq, hdl, he2_lo, hep0, hg1, hll, hm, hratio, hwp, hzd, hzz]
    · linarith only [hDeq, hH, hP, hSeq, hVeq, hazz, hcf, hchg, hdeq, hdl, he2_lo, hep0, hg1, hll, hm, hratio, hzd, hzz]
    · linarith only [hH, hSeq, hVeq, ha, hazz, hchg, hdeq, hdl, hep0, hg1, hll, hlm, hm, hratio, hzd, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, hazz, hchg, hdeq, he2_lo, hff, hg1, hh, hll, hlm, hratio, hres, hsf, hyd, hyy1, hzd, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hP, hSeq, hVeq, ha, hazlo, hcf, hchg, hdeq, he2_lo, hg1, hll, hlm, hloss, hpeq, hratio, hsc2, hsf, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hH, hP, hSeq, hVeq, hazlo, hcf, hchg, hdeq, he2_lo, hep0, hg1, hll, hlm, hloss, hp, hpeq, hpl, hratio, hsc2, hsf, hzd, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hSeq, hVeq, hazlo, hcf, hchg, hdeq, he2_lo, hg1, hll, hlm, hloss, hmcap, hmp, hp, hpb2, hpeq, hratio, hsc2, hsf, hwp, hwr, hzz]
          · linarith only [hDeq, hH, hP, hSeq, hVeq, hazlo, hcf, hchg, hdeq, he2_lo, hep0, hg1, hh, hll, hlm, hloss, hmcap, hmp, hp, hpb2, hpeq, hratio, hsc2, hsf, hwr, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hH, hSeq, hVeq, hazlo, hcf, hchg, hdeq, he2_lo, hep0, hff, hg1, hh, hll, hlm, hmp, hp, hpb2, hpb_pos, hratio, hsf, hwr, hyy0, hzd, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hchg, hdl, he2_lo, hep0, hg1, hll, hloss, hm, hpeq, hsc2, hsf, hwp, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hchg, hdl, he2_lo, hep0, hff, hh, hll, hlm, hloss, hp, hpeq, hpl, hsc2, hsf, hwp, hyd, hyy1, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hcf, hchg, hdl, he2_lo, hep0, hll, hlm, hloss, hmcap, hmp, hpb2, hpeq, hsc2, hsf, hwp, hwr, hyd, hzz]
          · linarith only [hDeq, hcf, hchg, hdl, he2_lo, hep0, hh, hll, hlm, hloss, hmcap, hmp, hpb2, hpeq, hsc2, hsf, hwp, hwr, hyd, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hP, hcf, hchg, hdl, he2_lo, hep0, hh, hll, hlm, hloss, hmp, hpb2, hpb_pos, hpeq, hsc2, hsf, hwr, hyd, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hchg, hdeq, he2_lo, hg1, hll, hlm, hloss, hpeq, hratio, hsc2, hsf, hwp, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hH, hP, hSeq, hVeq, hazz, hcf, hchg, hdeq, he2_lo, hep0, hg1, hll, hlm, hm, hpl, hratio, hzd, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hSeq, hVeq, hazz, hcf, hchg, hdeq, he2_lo, hg1, hll, hlm, hloss, hmcap, hmp, hp, hpb2, hpeq, hratio, hsc2, hsf, hwp, hwr, hzz]
          · linarith only [hDeq, hH, hSeq, hVeq, hazz, hcf, hchg, hdeq, he2_lo, hep0, hg1, hh, hll, hlm, hloss, hmcap, hmp, hp, hpb2, hpeq, hratio, hsc2, hsf, hwp, hwr, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hH, hP, hSeq, hVeq, hazz, hcf, hchg, hdeq, he2_lo, hep0, hg1, hh, hll, hlm, hmp, hp, hpb2, hpb_pos, hratio, hsf, hwr, hzd, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hchg, hdl, he2_lo, hep0, hg1, hll, hloss, hm, hpeq, hsc2, hsf, hwp, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hchg, hdl, he2_lo, hep0, hff, hh, hll, hlm, hloss, hp, hpeq, hpl, hsc2, hsf, hwp, hyd, hyy1, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hcf, hchg, hdl, he2_lo, hep0, hll, hlm, hloss, hmcap, hmp, hpb2, hpeq, hsc2, hsf, hwp, hwr, hyd, hzz]
          · linarith only [hDeq, hcf, hchg, hdl, he2_lo, hep0, hh, hll, hlm, hloss, hmcap, hmp, hpb2, hpeq, hsc2, hsf, hwp, hwr, hyd, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hcf, hchg, hdl, he2_lo, hep0, hff, hh, hll, hlm, hmp, hp, hpb2, hpb_pos, hsf, hwp, hwr, hyd, hyy1, hzz]
    · linarith only [hH, hazz, hsig, hzd]
    · linarith only [hH, hazz, hsig, hzd]
    · linarith only [hH, hSeq, hVeq, ha, hchg, hdeq, hdl, hep0, hg1_0, hll, hlm, hm, hratio, hsig, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, hazz, hchg, hdeq, he2_lo, hff, hg1, hh, hll, hlm, hratio, hres, hsf, hsig, hyd, hyy1, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchg, hdeq, he2_lo, hg1, hll, hloss, hpeq, hratio, hsc2, hsf, hsig, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hH, hP, hSeq, hVeq, hazlo, hcf, hchg, hdeq, he2_lo, hep0, hg1, hll, hlm, hloss, hp, hpeq, hpl, hratio, hsc2, hsf, hzd, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchg, hdeq, he2_lo, hg, hg1, hll, hmp, hpb2, hratio, hsig, hzz]
          · linarith only [hDeq, hH, hSeq, hVeq, hcf, hchg, hdeq, he2_lo, hep0, hg1, hh, hll, hm, hmp, hpb2, hratio, hsf, hsig, hwp, hwr, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchg, hdeq, he2_lo, hep0, hg1, hh, hll, hlm, hmp, hp, hpb2, hpb_pos, hratio, hsf, hsig, hwr, hzd, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hSeq, hVeq, hchg, hdeq, he2_lo, hll, hlm, hloss, hpeq, hratio, hsc2, hsf, hsig, hwp, hyd, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hH, hSeq, hVeq, hchg, hdeq, he2_lo, hep0, hff, hh, hll, hlm, hloss, hp, hpeq, hpl, hratio, hsc2, hsf, hsig, hwp, hyd, hyy1, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchg, hdeq, he2_lo, hg1, hll, hm, hmcap, hmp, hpb2, hratio, hsf, hsig, hwr, hzz]
          · linarith only [hDeq, hH, hSeq, hVeq, hcf, hchg, hdeq, he2_lo, hep0, hg1, hh, hll, hlm, hm, hmp, hpb2, hratio, hsf, hsig, hwr, hyd, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hH, hSeq, hVeq, hcf, hchg, hdeq, he2_lo, hep0, hg1, hh, hll, hlm, hloss, hmp, hpb2, hpb_pos, hpeq, hratio, hsc2, hsf, hsig, hwr, hyd, hzz]
    · linarith only [hH, hSeq, hVeq, ha, hazlo, hchg, hdeq, hg1, hll, hlm, hratio, hres, hsig, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, hchg, hdeq, hdl, he2_lo, hep0, hg1, hll, hlm, hm, hratio, hsig, hyd, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hSeq, hVeq, hchg, hdeq, he2_lo, hg1, hll, hloss, hpeq, hratio, hsc2, hsf, hsig, hwp, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hH, hSeq, hVeq, hchg, hdeq, he2_lo, hep0, hff, hg1, hh, hll, hloss, hp, hpeq, hpl, hratio, hsc2, hsf, hsig, hwp, hyy1, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hSeq, hVeq, hcf, hchg, hdeq, he2_lo, hg1, hll, hloss, hmcap, hmp, hpb2, hpeq, hratio, hsc2, hsf, hsig, hwp, hwr, hzz]
          · linarith only [hDeq, hH, hSeq, hVeq, hcf, hchg, hdeq, he2_lo, hep0, hg1, hh, hll, hloss, hmcap, hmp, hpb2, hpeq, hratio, hsc2, hsf, hsig, hwp, hwr, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hH, hSeq, hVeq, hcf, hchg, hdeq, he2_lo, hep0, hg1, hh, hll, hloss, hmp, hpb2, hpb_pos, hpeq, hratio, hsc2, hsf, hsig, hwp, hwr, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, hchg, hdeq, hdl, he2_lo, hep0, hg1, hll, hm, hratio, hsig, hwp, hzz]
  · have he2_lo : (-1 : ℤ) ≤ e2 := by clear * - ho hsf hzz; omega
    rcases hhell with ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazlo, hazhi, hll, hlm⟩ | ⟨hazlo, hazhi, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hsig, hlm⟩ | ⟨hazz, hll, hsig, hlm⟩ | ⟨hazz, hll, hsig, hlm⟩ | ⟨hazz, hll, hsig, hlm⟩ | ⟨hazlo, hazhi, hll, hsig, hlm⟩ | ⟨hazlo, hazhi, hll, hsig, hlm⟩ | ⟨hazlo, hazhi, hll, hsig, hlm⟩ | ⟨hazlo, hazhi, hll, hsig, hlm⟩ | ⟨hazz, hll, hsig⟩ | ⟨hazz, hll, hsig⟩
    · linarith only [hH, hSeq, hVeq, ha, hazz, hchg, hdeq, hg1, hll, hlm, hratio, hres, hzd0, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hchg, hdeq, hff, hg1, hh, hll, hlm, hratio, hres, hsf, hyd, hyy1, hzd0, hzz]
    · linarith only [hH, hSeq, hVeq, ha, hazz, hchg, hdeq, hg1, hll, hlm, hratio, hres, hzd0, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hchg, hdeq, hff, hg1, hh, hll, hlm, hratio, hres, hsf, hyd, hyy1, hzd0, hzz]
    · linarith only [hH, hSeq, hVeq, ha, hazz, hchgLo, hdeq, hg1, hll, hlm, hratio, hres, hzd0, hzz]
    · linarith only [hDeq, hP, hSeq, hVeq, hazz, hcf, hchg, hdeq, hdl, hep0, hg1, hll, hm, ho, hratio, hsf, hzd0, hzz]
    · linarith only [hDeq, hH, hP, hSeq, hVeq, ha, hazz, hcf, hchg, hdeq, hff, hg1, hh, hlm, hratio, hres, hsf, hyy1, hzd0, hzz]
    · linarith only [hDeq, hH, hP, hSeq, hVeq, ha, hazz, hcf, hchgLo, hdeq, hff, hg1, hh, hll, hratio, hres, hsf, hyy1, hzd0, hzz]
    · linarith only [hH, hSeq, hVeq, ha, hazz, hchgLo, hdeq, hg1, hll, hlm, hratio, hres, hzd0, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, hazz, hchg, hdeq, he2_lo, hff, hg1, hh, hll, hlm, hratio, hres, hsf, hyd, hyy1, hzd0, hzz]
    · linarith only [hH, hSeq, hVeq, ha, hazhi, hchg, hdeq, hg1, hll, hlm, hratio, hres, hzd0, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, hazhi, hchgLo, hdeq, he2_lo, hff, hg1, hh, hll, hlm, ho, hratio, hres, hsf, hyd, hyy1, hzd0]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hchgLo, hdeq, hg1, hll, hlm, hloss, hpeq, hratio, hsc2, hsf, hzd0, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hchgLo, hdeq, hep0, hg1, hll, hlm, hloss, hp, hpeq, hpl, hratio, hsc2, hsf, hzd0, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hcf, hchgLo, hdeq, hg1, hll, hloss, hmcap, hmp, hp, hpb2, hpeq, hratio, hsc2, hsf, hwr, hzd0, hzz]
          · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hcf, hchgLo, hdeq, hep0, hg1, hh, hll, hlm, hloss, hmp, hp, hpb2, hpeq, hratio, hsc2, hsf, hwr, hzd0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hcf, hchgLo, hdeq, hep0, hg1, hh, hll, hlm, hmp, hp, hpb2, hpb_pos, hratio, hsf, hwr, hzd0, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hSeq, hVeq, hazz, hchgLo, hdeq, he2_lo, hg1, hll, hlm, hloss, ho, hpeq, hratio, hsc2, hsf, hyd, hzd0]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hchgLo, hdeq, he2_lo, hep0, hff, hg1, hh, hll, hlm, hloss, hp, hpeq, hpl, hratio, hsc2, hsf, hyd, hyy1, hzd0]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, ha, hcf, hchgLo, hdl, he2_lo, hff, hg1, hh, hll, hlm, hmcap, hmp, hp, hpb1, hpb2, hsf, hwr, hyd, hyy1]
          · linarith only [hDeq, hH, ha, hcf, hchgLo, hdl, he2_lo, hep0, hff, hg1, hh, hll, hlm, hmcap, hmp, hp, hpb2, hsf, hwr, hyd, hyy1]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hH, hcf, hchgLo, hdl, hep0, hff, hg1, hh, hll, hlm, hmp, ho, hp, hpb2, hpb_pos, hsf, hwr, hyd, hyy1, hzz]
    · linarith only [hH, hazz, hsig, hzd0]
    · linarith only [hH, hazz, hsig, hzd0]
    · linarith only [hH, hSeq, hVeq, ha, hchg, hdeq, hg1, hll, hlm, hratio, hres, hsig, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, hchg, hdeq, hff, hg1, hh, hll, hlm, ho, hratio, hres, hsf, hsig, hyd, hyy1, hzd0, hzz]
    · linarith only [hSeq, hVeq, ha, hazhi, hchg, hdeq, hg1, hll, hlm, hratio, hres, hzd0, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, hazhi, hchgLo, hdeq, hff, hg1, hh, hll, hlm, ho, hratio, hres, hsf, hyd, hyy1, hzd0, hzz]
    · linarith only [hH, hazlo, hsig, hzd0]
    · linarith only [hH, hazlo, hsig, hzd0]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hP, hSeq, hVeq, hazz, hcf, hchgLo, hdeq, hg1, hll, hloss, ho, hpeq, hratio, hsc2, hsf, hzd0, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hP, hSeq, hVeq, ha, hazz, hcf, hchgLo, hdeq, he2_lo, hep0, hff, hg1, hll, hloss, hp, hpb1, hpeq, hratio, hsc2, hsf, hyy1, hzd0, hzz]
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hP, hSeq, hVeq, hazz, hcf, hchgLo, hcr1, hdeq, he2_lo, hep0, hg1, hll, hloss, hp, hpeq, hratio, hsc2, hsf, hwr, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hazz, hchgLo, hcr1, hcr2, hdeq, he2_lo, hep0, hff, hg1, hh, hll, hpl, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hazz, hchgLo, hcr1, hcr2, hdeq, he2_lo, hep0, hff, hg1, hh, hll, hpl, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, hazz, hchgLo, hcr1, hdeq, hep0, hg1, hh, hll, hloss, hp, hpb2, hpb_pos, hpeq, hratio, hsc2, hsf, hwr, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hchgLo, hcr1, hcr2, hdeq, he2_lo, hep0, hff, hg1, hh, hll, hpl, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0]
            · linarith only [hDeq, hH, hSeq, hVeq, hazz, hchgLo, hcr1, hcr2, hdeq, he2_lo, hep0, hff, hg1, hh, hll, hpl, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hcf, hchgLo, hdeq, hg1, hll, hloss, hmcap, hmp, hp, hpb2, hpeq, hratio, hsc2, hsf, hwr, hzd0, hzz]
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, hazz, hcf, hchgLo, hcr1, hdeq, hep0, hg1, hh, hll, hloss, hmcap, hmp, hpb2, hpeq, hratio, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, ha, hcf, hchgLo, hcr1, hdl, he2_lo, hep0, hff, hg1, hh, hll, hmcap, hmp, hp, hpb2, hsf, hwr, hyd, hyy1]
            · linarith only [hDeq, hH, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hll, hmcap, ho, hp, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, hazz, hcf, hchgLo, hcr1, hdeq, hep0, hg1, hh, hll, hloss, hmp, hpb2, hpb_pos, hpeq, hratio, hsc2, hsf, hwr, hzd0, hzz]
            · linarith only [hDeq, hH, hcf, hchgLo, hcr1, hdl, he2_lo, hep0, hff, hg1, hh, hll, hmp, hp, hpb2, hpb_pos, hsf, hwr, hyd, hyy1, hzz]
            · linarith only [hDeq, hH, hchgLo, hcr1, hcr2, hdl, he2_lo, hep0, hff, hg1, hh, hll, hp, hpb2, hpb_pos, hsf, hwr, hyd, hyy1, hzd0, hzz]
    · linarith only [hH, hazz, hsig, hzd0]
  · have he2_lo : (-1 : ℤ) ≤ e2 := by clear * - ho hsf hzz; omega
    rcases hhell with ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazlo, hazhi, hll, hlm⟩ | ⟨hazlo, hazhi, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hlm⟩ | ⟨hazz, hll, hsig, hlm⟩ | ⟨hazz, hll, hsig, hlm⟩ | ⟨hazz, hll, hsig, hlm⟩ | ⟨hazz, hll, hsig, hlm⟩ | ⟨hazlo, hazhi, hll, hsig, hlm⟩ | ⟨hazlo, hazhi, hll, hsig, hlm⟩ | ⟨hazlo, hazhi, hll, hsig, hlm⟩ | ⟨hazlo, hazhi, hll, hsig, hlm⟩ | ⟨hazz, hll, hsig⟩ | ⟨hazz, hll, hsig⟩
    · linarith only [hH, hSeq, hVeq, ha, hazz, hchgLo, hdeq, hg1, hll, hlm, hratio, hres, hzd0, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hchgLo, hdeq, hff, hg1, hh, hll, hlm, hratio, hres, hsf, hyd, hyy1, hzd0, hzz]
    · linarith only [hH, hSeq, hVeq, ha, hazz, hchgLo, hdeq, hg1, hll, hlm, hratio, hres, hzd0, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hchgLo, hdeq, hff, hg1, hh, hll, hlm, hratio, hres, hsf, hyd, hyy1, hzd0, hzz]
    · linarith only [hH, hSeq, hVeq, ha, hazz, hchgLo, hdeq, hg1, hll, hlm, hratio, hres, hzd0, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, hazz, hchgLo, hdeq, hff, hg1, hh, hll, hlm, ho, hratio, hres, hsf, hyd, hyy1, hzd0, hzz]
    · linarith only [hDeq, hH, hP, hSeq, hVeq, ha, hazz, hcf, hchgLo, hdeq, he2_lo, hg1, hlm, hratio, hres, hzd, hzz]
    · linarith only [hDeq, hH, hP, hSeq, hVeq, hazz, hcf, hchgLo, hdeq, hff, hg1, hh, hlm, ho, hratio, hres, hsf, hyd, hyy1, hzd0, hzz]
    · linarith only [hH, hSeq, hVeq, ha, hazz, hchgLo, hdeq, hg1, hll, hlm, hratio, hres, hzd0, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, hazz, hchgLo, hdeq, he2_lo, hff, hg1, hh, hll, hlm, hratio, hres, hsf, hyd, hyy1, hzd0, hzz]
    · linarith only [hH, hSeq, hVeq, ha, hazhi, hchgLo, hdeq, hg1, hll, hlm, hratio, hres, hzd0, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, hazhi, hchgLo, hdeq, hff, hg1, hh, hll, hlm, ho, hratio, hres, hsf, hyd, hyy1, hzd0, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hchgLo, hdeq, hg1, hll, hlm, hloss, hpeq, hratio, hsc2, hsf, hzd0, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hchgLo, hdeq, hep0, hg1, hll, hlm, hloss, hp, hpeq, hpl, hratio, hsc2, hsf, hzd0, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, ha, hcf, hchgLo, hdl, hep0, hg1, hll, hloss, hmcap, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
          · linarith only [hDeq, hH, hSeq, hVeq, ha, hcf, hchgLo, hdeq, hdl, hep0, hg1, hh, hll, hlm, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzd0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hH, hSeq, hVeq, ha, hcf, hchgLo, hdeq, hdl, hep0, hg1, hh, hll, hlm, hmp, hp, hpb2, hpb_pos, hsf, hwr, hzd0, hzz]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hSeq, hVeq, hazz, hchgLo, hdeq, he2_lo, hg1, hll, hlm, hloss, hpeq, hratio, hsc2, hsf, hyd, hzd0, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · linarith only [hDeq, hH, hSeq, hVeq, ha, hazz, hchgLo, hdeq, hep0, hff, hg1, hh, hll, hlm, hloss, hmcap, hpeq, hpl, hratio, hsc2, hsf, hyd, hyy1, hzd0, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, ha, hcf, hchgLo, hdl, he2_lo, hff, hg1, hh, hll, hlm, hmcap, hmp, hp, hpb1, hpb2, hsf, hwr, hyd, hyy1]
          · linarith only [hDeq, hH, hcf, hchgLo, hdl, he2_lo, hep0, hff, hg1, hh, hll, hlm, hmcap, hmp, hp, hpb2, hsf, hwr, hyd, hyy1, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hH, hcf, hchgLo, hdl, he2_lo, hep0, hff, hg1, hh, hll, hlm, hmp, hp, hpb2, hpb_pos, hsf, hwr, hyd, hyy1, hzz]
    · linarith only [hH, hazz, hsig, hzd0]
    · linarith only [hH, hazz, hsig, hzd0]
    · linarith only [hH, hSeq, hVeq, ha, hchgLo, hdeq, hg1, hll, hlm, hratio, hres, hsig, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, hazz, hchgLo, hdeq, hff, hg1, hh, hll, hlm, ho, hratio, hres, hsf, hyd, hyy1, hzd0, hzz]
    · linarith only [hH, hSeq, hVeq, ha, hazhi, hchgLo, hdeq, hg1, hll, hlm, hratio, hres, hzd0, hzz]
    · linarith only [hDeq, hH, hSeq, hVeq, hazhi, hchgLo, hdeq, hff, hg1, hh, hll, hlm, ho, hratio, hres, hsf, hyd, hyy1, hzd0, hzz]
    · linarith only [hH, hazlo, hsig, hzd0]
    · linarith only [hH, hazlo, hsig, hzd0]
    · rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
      · linarith only [hDeq, hH, hP, hSeq, hVeq, hazz, hcf, hchgLo, hdeq, he2_lo, hg1, hll, hloss, hpeq, hratio, hsc2, hsf, hzd0, hzz]
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hP, hSeq, hVeq, ha, hazz, hcf, hchgLo, hdeq, he2_lo, hep0, hff, hg1, hll, hloss, hp, hpb1, hpeq, hratio, hsc2, hsf, hyy1, hzd0, hzz]
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hP, hSeq, hVeq, hazz, hcf, hchgLo, hcr1, hdeq, he2_lo, hep0, hg1, hll, hloss, hp, hpeq, hratio, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hazz, hchgLo, hcr1, hcr2, hdeq, he2_lo, hep0, hff, hg1, hh, hll, hpl, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hazz, hchgLo, hcr1, hcr2, hdeq, he2_lo, hep0, hff, hg1, hh, hll, hpl, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hVeq, hazz, hchgLo, hcr1, hdeq, hep0, hg1, hh, hll, hloss, hp, hpb2, hpb_pos, hpeq, hratio, hsc2, hsf, hwr, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hazz, hchgLo, hcr1, hcr2, hdeq, he2_lo, hep0, hff, hg1, hh, hll, hpl, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hazz, hchgLo, hcr1, hcr2, hdeq, he2_lo, hep0, hff, hg1, hh, hll, hpl, hratio, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
          · linarith only [hDeq, hH, hSeq, ha, hcf, hchgLo, hg1, hll, hloss, hmcap, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzz]
          · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hcf, hchgLo, hcr1, hep0, hg1, hh, hll, hloss, hmcap, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzd0, hzz]
            · linarith only [hDeq, hH, hcf, hchgLo, hcr1, hcr2, hdl, he2_lo, hep0, hff, hg1, hh, hll, hmp, hp, hpb2, hsf, hwr, hyd, hyy1, hzd0, hzz]
            · linarith only [hDeq, hH, hcf, hchgLo, hcr1, hcr2, hdl, he2_lo, hep0, hff, hg1, hh, hll, hmp, hp, hpb2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb1 hpb2; omega
            rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
            · linarith only [hDeq, hH, hSeq, hchgLo, hcr1, hdl, hep0, hg1, hh, hll, hloss, hp, hpb2, hpb_pos, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hcf, hchgLo, hcr1, hdl, he2_lo, hep0, hff, hg1, hh, hll, hmp, hp, hpb2, hpb_pos, hsf, hwr, hyd, hyy1, hzz]
            · linarith only [hDeq, hH, hchgLo, hcr1, hcr2, hdl, he2_lo, hep0, hff, hg1, hh, hll, hp, hpb2, hpb_pos, hsf, hwr, hyd, hyy1, hzd0, hzz]
    · linarith only [hH, hazz, hsig, hzd0]

theorem TerminalPointRows.lossHasse6418 {k : TerminalSiteKind} {n : TerminalPointNumbers}
    (data : TerminalPointRows k n) (az H chg Hell : ℤ) (hH : 16 ≤ H)
    (hratio : 4 * az = n.secondDenominator + 4 * n.terminalDenominator + 3 * n.terminalVOrder - n.resultantDirection - n.finalSource)
    (hchg : 0 ≤ chg) (hchgLo : n.secondNumerator - H ≤ chg)
    (hg1_0 : n.secondNumerator ≤ 0 ∨ H ≤ n.secondNumerator)
    (hg1_2 : n.secondNumerator ≤ H ∨ 2 * H ≤ n.secondNumerator)
    (hhell : let LF := n.logFirst; let LS := n.logSecond
      (az = 0 ∧ 0 ≤ Hell ∧ 4 * LF ≤ H) ∨
      (az = 0 ∧ 0 ≤ Hell ∧ 4 * LS ≤ H) ∨
      (az = 0 ∧ 2 * H ≤ Hell ∧ 4 * LF ≤ 3 * H) ∨
      (az = 0 ∧ 2 * H ≤ Hell ∧ 4 * LS ≤ 3 * H) ∨
      (az = 0 ∧ 4 * H ≤ Hell ∧ 4 * LF ≤ 5 * H) ∨
      (az = 0 ∧ 4 * H ≤ Hell ∧ 4 * LS ≤ 5 * H) ∨
      (az = 0 ∧ 6 * H ≤ Hell ∧ 4 * LF - H ≤ Hell) ∨
      (az = 0 ∧ 6 * H ≤ Hell ∧ 4 * LS - H ≤ Hell) ∨
      (16 * az ≤ -2 * H ∧ 0 ≤ Hell ∧ LF ≤ 4 * az) ∨
      (16 * az ≤ -2 * H ∧ 0 ≤ Hell ∧ LS ≤ 4 * az) ∨
      (2 * H ≤ 16 * az ∧ 16 * az ≤ 4 * H ∧ 0 ≤ Hell ∧ LF ≤ 0) ∨
      (2 * H ≤ 16 * az ∧ 16 * az ≤ 4 * H ∧ 0 ≤ Hell ∧ LS ≤ 0) ∨
      (6 * H ≤ 16 * az ∧ 0 ≤ Hell ∧ LF ≤ 0) ∨
      (6 * H ≤ 16 * az ∧ 0 ≤ Hell ∧ LS ≤ 0) ∨
      (16 * az ≤ -H ∧ -H ≤ Hell ∧ H ≤ 16 * az - 4 * n.secondDenominator ∧ LF ≤ 4 * az) ∨
      (16 * az ≤ -H ∧ -H ≤ Hell ∧ H ≤ 16 * az - 4 * n.secondDenominator ∧ LS ≤ 4 * az) ∨
      (16 * az ≤ -H ∧ -H ≤ Hell ∧ H ≤ 4 * n.secondDenominator - 16 * az ∧ LF ≤ 4 * az) ∨
      (16 * az ≤ -H ∧ -H ≤ Hell ∧ H ≤ 4 * n.secondDenominator - 16 * az ∧ LS ≤ 4 * az) ∨
      (H ≤ 16 * az ∧ 16 * az ≤ 5 * H ∧ -H ≤ Hell ∧ H ≤ 16 * az - 4 * n.secondDenominator ∧ LF ≤ 0) ∨
      (H ≤ 16 * az ∧ 16 * az ≤ 5 * H ∧ -H ≤ Hell ∧ H ≤ 16 * az - 4 * n.secondDenominator ∧ LS ≤ 0) ∨
      (H ≤ 16 * az ∧ 16 * az ≤ 5 * H ∧ -H ≤ Hell ∧ H ≤ 4 * n.secondDenominator - 16 * az ∧ LF ≤ 0) ∨
      (H ≤ 16 * az ∧ 16 * az ≤ 5 * H ∧ -H ≤ Hell ∧ H ≤ 4 * n.secondDenominator - 16 * az ∧ LS ≤ 0) ∨
      (7 * H ≤ 16 * az ∧ -H ≤ Hell ∧ H ≤ 16 * az - 4 * n.secondDenominator) ∨
      (7 * H ≤ 16 * az ∧ -H ≤ Hell ∧ H ≤ 4 * n.secondDenominator - 16 * az)) :
    71 * n.secondNumerator - 63 * n.firstDirection ≤ 12 * n.determinant + 218 * n.terminalDenominator + 66 * n.finalSource + 9 * chg + 2 * Hell + k.lossHasseBonus6418 := by
  have hep := hep_of_h6418 n
  have hcr := hcr_of_h6418 data
  have hsc := hsc_of_h6418 data
  have hpe := hpe_of_h6418 data
  have hpb := hpb_of_h6418 (k := k) (n := n)
  dsimp only [TerminalPointNumbers.logFirst, TerminalPointNumbers.logSecond] at hhell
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
    exact lossHasse6418_exterior_int n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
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
      chg H az Hell hH hchg hchgLo hratio hg1c hhell
  | high =>
    have hg1c : (n.secondNumerator = 0 ∧ n.finalSource = 0) ∨
        (n.secondNumerator = H ∧ n.secondDenominator = 0 ∧ n.finalSource = 1) ∨
        (2 * H ≤ n.secondNumerator ∧ n.secondDenominator = 0 ∧ n.finalSource = 1) := by
      have h0 := data.second_numerator_nonneg; have hcop := data.coprime_second; have ho1 := data.originY1 rfl
      rcases hg1_0 with hle | hge
      · have hz : n.secondNumerator = 0 := by omega
        rw [hz] at ho1; exact Or.inl ⟨hz, by simpa using ho1⟩
      · have hpos : 0 < n.secondNumerator := by omega
        have hzz1 : n.finalSource = 1 := by rw [ite_eq_left hpos] at ho1; exact ho1
        have hzd0 : n.secondDenominator = 0 := by rcases hcop with h | h <;> omega
        rcases hg1_2 with hle2 | hge2
        · exact Or.inr (Or.inl ⟨by omega, hzd0, hzz1⟩)
        · exact Or.inr (Or.inr ⟨hge2, hzd0, hzz1⟩)
    exact lossHasse6418_high_int n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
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
      (by have h := data.high_resultant rfl (Or.inl rfl); omega) (horigY_of_h6418 data rfl)
      chg H az Hell hH hchg hchgLo hratio hg1c hhell
  | exception =>
    have hg1c : (n.secondNumerator = 0 ∧ n.finalSource = 0) ∨
        (n.secondNumerator = H ∧ n.secondDenominator = 0 ∧ n.finalSource = 1) ∨
        (2 * H ≤ n.secondNumerator ∧ n.secondDenominator = 0 ∧ n.finalSource = 1) := by
      have h0 := data.second_numerator_nonneg; have hcop := data.coprime_second; have ho1 := data.originY1 rfl
      rcases hg1_0 with hle | hge
      · have hz : n.secondNumerator = 0 := by omega
        rw [hz] at ho1; exact Or.inl ⟨hz, by simpa using ho1⟩
      · have hpos : 0 < n.secondNumerator := by omega
        have hzz1 : n.finalSource = 1 := by rw [ite_eq_left hpos] at ho1; exact ho1
        have hzd0 : n.secondDenominator = 0 := by rcases hcop with h | h <;> omega
        rcases hg1_2 with hle2 | hge2
        · exact Or.inr (Or.inl ⟨by omega, hzd0, hzz1⟩)
        · exact Or.inr (Or.inr ⟨hge2, hzd0, hzz1⟩)
    exact lossHasse6418_exception_int n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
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
      (by have h := data.high_resultant rfl (Or.inr (Or.inl rfl)); omega) (horigY_of_h6418 data rfl)
      chg H az Hell hH hchg hchgLo hratio hg1c hhell
  | three =>
    have hg1c : (n.secondNumerator = 0 ∧ n.finalSource = 0) ∨
        (n.secondNumerator = H ∧ n.secondDenominator = 0 ∧ n.finalSource = 1) ∨
        (2 * H ≤ n.secondNumerator ∧ n.secondDenominator = 0 ∧ n.finalSource = 1) := by
      have h0 := data.second_numerator_nonneg; have hcop := data.coprime_second; have ho1 := data.originY1 rfl
      rcases hg1_0 with hle | hge
      · have hz : n.secondNumerator = 0 := by omega
        rw [hz] at ho1; exact Or.inl ⟨hz, by simpa using ho1⟩
      · have hpos : 0 < n.secondNumerator := by omega
        have hzz1 : n.finalSource = 1 := by rw [ite_eq_left hpos] at ho1; exact ho1
        have hzd0 : n.secondDenominator = 0 := by rcases hcop with h | h <;> omega
        rcases hg1_2 with hle2 | hge2
        · exact Or.inr (Or.inl ⟨by omega, hzd0, hzz1⟩)
        · exact Or.inr (Or.inr ⟨hge2, hzd0, hzz1⟩)
    exact lossHasse6418_three_int n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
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
      (by have h := data.three_resultant rfl; omega) (horigY_of_h6418 data rfl)
      chg H az Hell hH hchg hchgLo hratio hg1c hhell
  | one =>
    have hg1c : (n.secondNumerator = 0 ∧ n.finalSource = 0) ∨
        (n.secondNumerator = H ∧ n.secondDenominator = 0 ∧ n.finalSource = 1) ∨
        (2 * H ≤ n.secondNumerator ∧ n.secondDenominator = 0 ∧ n.finalSource = 1) := by
      have h0 := data.second_numerator_nonneg; have hcop := data.coprime_second; have ho1 := data.originY1 rfl
      rcases hg1_0 with hle | hge
      · have hz : n.secondNumerator = 0 := by omega
        rw [hz] at ho1; exact Or.inl ⟨hz, by simpa using ho1⟩
      · have hpos : 0 < n.secondNumerator := by omega
        have hzz1 : n.finalSource = 1 := by rw [ite_eq_left hpos] at ho1; exact ho1
        have hzd0 : n.secondDenominator = 0 := by rcases hcop with h | h <;> omega
        rcases hg1_2 with hle2 | hge2
        · exact Or.inr (Or.inl ⟨by omega, hzd0, hzz1⟩)
        · exact Or.inr (Or.inr ⟨hge2, hzd0, hzz1⟩)
    exact lossHasse6418_one_int n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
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
      (by have h := data.one_resultant rfl; omega) (horigY_of_h6418 data rfl)
      chg H az Hell hH hchg hchgLo hratio hg1c hhell
  | zero =>
    have hg1c : (n.secondNumerator = 0 ∧ n.finalSource = 0) ∨
        (n.secondNumerator = H ∧ n.secondDenominator = 0 ∧ n.finalSource = 1) ∨
        (2 * H ≤ n.secondNumerator ∧ n.secondDenominator = 0 ∧ n.finalSource = 1) := by
      have h0 := data.second_numerator_nonneg; have hcop := data.coprime_second; have ho1 := data.originY1 rfl
      rcases hg1_0 with hle | hge
      · have hz : n.secondNumerator = 0 := by omega
        rw [hz] at ho1; exact Or.inl ⟨hz, by simpa using ho1⟩
      · have hpos : 0 < n.secondNumerator := by omega
        have hzz1 : n.finalSource = 1 := by rw [ite_eq_left hpos] at ho1; exact ho1
        have hzd0 : n.secondDenominator = 0 := by rcases hcop with h | h <;> omega
        rcases hg1_2 with hle2 | hge2
        · exact Or.inr (Or.inl ⟨by omega, hzd0, hzz1⟩)
        · exact Or.inr (Or.inr ⟨hge2, hzd0, hzz1⟩)
    exact lossHasse6418_zero_int n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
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
      (by have h := data.zero_resultant rfl; omega) (horigY_of_h6418 data rfl)
      chg H az Hell hH hchg hchgLo hratio hg1c hhell


/-! ### Part 3: Site Bonuses, Char-2 Even-d + Nonzero-r Ultrametric Case Splits -/

noncomputable def terminalLossEvenBonus6418 (D : KerD45Data) (x : L) : ℤ :=
  -30 * alphaThreeCredit D x + 16 * terminalSiteCredit (fun i => D.k i = 1) x +
    16 * terminalSiteCredit (fun i => D.k i = 0) x

noncomputable def terminalLossHasseBonus6418 (D : KerD45Data) (x : L) : ℤ :=
  -149 * alphaThreeCredit D x + 150 * terminalSiteCredit (fun i => D.k i = 1) x +
    182 * terminalSiteCredit (fun i => D.k i = 0) x

private theorem one_card_h6418 (D : KerD45Data) :
    (@Finset.filter I (fun i : I => D.k i = 1) (fun _ => Classical.propDecidable _) Finset.univ).card = D.n1 := by
  unfold KerD45Data.n1; apply congrArg Finset.card; ext i; simp only [Finset.mem_filter]

private theorem zero_card_h6418 (D : KerD45Data) :
    (@Finset.filter I (fun i : I => D.k i = 0) (fun _ => Classical.propDecidable _) Finset.univ).card = D.n0 := by
  unfold KerD45Data.n0; apply congrArg Finset.card; ext i; simp only [Finset.mem_filter]

theorem terminalLossEvenBonus6418_sum (D : KerD45Data) (cap : ∀ i, D.k i ≤ 3) (s : Finset L)
    (ht : alphaThreeSites D ⊆ s)
    (ho : terminalMarkedSites (fun i => D.k i = 1) ⊆ s)
    (hz : terminalMarkedSites (fun i => D.k i = 0) ⊆ s) :
    (∑ x ∈ s, terminalLossEvenBonus6418 D x) = -30 * (D.n3 : ℤ) + 16 * (D.n1 : ℤ) + 16 * (D.n0 : ℤ) := by
  unfold terminalLossEvenBonus6418
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [sum_three_credit D cap s ht, sum_terminalSiteCredit _ s ho, sum_terminalSiteCredit _ s hz,
    one_card_h6418 D, zero_card_h6418 D]

theorem terminalLossHasseBonus6418_sum (D : KerD45Data) (cap : ∀ i, D.k i ≤ 3) (s : Finset L)
    (ht : alphaThreeSites D ⊆ s)
    (ho : terminalMarkedSites (fun i => D.k i = 1) ⊆ s)
    (hz : terminalMarkedSites (fun i => D.k i = 0) ⊆ s) :
    (∑ x ∈ s, terminalLossHasseBonus6418 D x) = -149 * (D.n3 : ℤ) + 150 * (D.n1 : ℤ) + 182 * (D.n0 : ℤ) := by
  unfold terminalLossHasseBonus6418
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [sum_three_credit D cap s ht, sum_terminalSiteCredit _ s ho, sum_terminalSiteCredit _ s hz,
    one_card_h6418 D, zero_card_h6418 D]

theorem site_lossEBonus6410_h6418 {D : KerD45Data} {z : L} {k : TerminalSiteKind}
    (atSite : TerminalSiteAt D z k) : k.lossEBonus6410 = terminalLossEBonus6410 D z := by
  have t := atSite.site_values.2.2
  unfold terminalLossEBonus6410; rw [t]
  cases atSite with
  | exterior n => simp only [terminalSiteCredit_exterior _ _ n]; decide
  | high j jj eq _ => simp only [terminalSiteCredit_at _ _ _ jj, eq, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ite_false]; decide
  | exception j jj ex => simp only [terminalSiteCredit_at _ _ _ jj, ex.1, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ite_false]; decide
  | three j jj eq => simp only [terminalSiteCredit_at _ _ _ jj, eq, show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide, ite_false]; decide
  | one j jj eq => simp only [terminalSiteCredit_at _ _ _ jj, eq, show (1 : ℕ) ≠ 0 by decide, ite_true, ite_false]; decide
  | zero j jj eq => simp only [terminalSiteCredit_at _ _ _ jj, eq, show (0 : ℕ) ≠ 1 by decide, ite_true, ite_false]; decide

theorem site_lossEvenBonus6418 {D : KerD45Data} {z : L} {k : TerminalSiteKind}
    (atSite : TerminalSiteAt D z k) : k.lossEvenBonus6418 = terminalLossEvenBonus6418 D z := by
  have t := atSite.site_values.2.2
  unfold terminalLossEvenBonus6418; rw [t]
  cases atSite with
  | exterior n => simp only [terminalSiteCredit_exterior _ _ n]; decide
  | high j jj eq _ => simp only [terminalSiteCredit_at _ _ _ jj, eq, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ite_false]; decide
  | exception j jj ex => simp only [terminalSiteCredit_at _ _ _ jj, ex.1, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ite_false]; decide
  | three j jj eq => simp only [terminalSiteCredit_at _ _ _ jj, eq, show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide, ite_false]; decide
  | one j jj eq => simp only [terminalSiteCredit_at _ _ _ jj, eq, show (1 : ℕ) ≠ 0 by decide, ite_true, ite_false]; decide
  | zero j jj eq => simp only [terminalSiteCredit_at _ _ _ jj, eq, show (0 : ℕ) ≠ 1 by decide, ite_true, ite_false]; decide

theorem site_lossHasseBonus6418 {D : KerD45Data} {z : L} {k : TerminalSiteKind}
    (atSite : TerminalSiteAt D z k) : k.lossHasseBonus6418 = terminalLossHasseBonus6418 D z := by
  have t := atSite.site_values.2.2
  unfold terminalLossHasseBonus6418; rw [t]
  cases atSite with
  | exterior n => simp only [terminalSiteCredit_exterior _ _ n]; decide
  | high j jj eq _ => simp only [terminalSiteCredit_at _ _ _ jj, eq, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ite_false]; decide
  | exception j jj ex => simp only [terminalSiteCredit_at _ _ _ jj, ex.1, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ite_false]; decide
  | three j jj eq => simp only [terminalSiteCredit_at _ _ _ jj, eq, show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide, ite_false]; decide
  | one j jj eq => simp only [terminalSiteCredit_at _ _ _ jj, eq, show (1 : ℕ) ≠ 0 by decide, ite_true, ite_false]; decide
  | zero j jj eq => simp only [terminalSiteCredit_at _ _ _ jj, eq, show (0 : ℕ) ≠ 1 by decide, ite_true, ite_false]; decide

theorem terminal_power_ratio_gap_even_6418 (j : ℕ) (level : 4 ≤ j) (az z : ℤ)
    (p : az = ((2 ^ (j - 3) : ℕ) : ℤ) * z) :
    8 * az ≤ 2 * ((2 ^ j : ℕ) : ℤ) ∨ 3 * ((2 ^ j : ℕ) : ℤ) ≤ 8 * az := by
  have e : (2 : ℕ) ^ j = 8 * 2 ^ (j - 3) := by
    rw [← show (2 : ℕ) ^ 3 = 8 by decide, ← pow_add, Nat.add_sub_of_le (by omega)]
  have w : ((2 ^ j : ℕ) : ℤ) = 8 * ((2 ^ (j - 3) : ℕ) : ℤ) := by exact_mod_cast e
  have pos : 0 ≤ 8 * ((2 ^ (j - 3) : ℕ) : ℤ) := by positivity
  by_cases h : z ≤ 2
  · left; rw [p, w]; nlinarith only [h, pos]
  · right; rw [p, w]; nlinarith only [h, pos]

/-- Char-2 parity-sharp near-order lower bound: at a unit site `ord x B = 0`,
`ord x (B + 1) - ord x (B + 1) % 2 ≤ ord x (B' / B)`. -/
theorem terminal_log_near_even_6418 {F : Type*} [Field F] [CharP F 2] [PerfectRing F 2]
    (x : F) {B : FractionRing F[X]} (Bn : B ≠ 0) (dB : rationalDerivative B ≠ 0)
    (ne : B + 1 ≠ 0) (unit : ord x B = 0) :
    ord x (B + 1) - ord x (B + 1) % 2 ≤ ord x (rationalDerivative B / B) := by
  have d : rationalDerivative (B + 1) = rationalDerivative B := by
    rw [rationalDerivative_add, ← map_one (algebraMap F[X] (FractionRing F[X])),
      rationalDerivative_algebraMap, derivative_one, map_zero, add_zero]
  rw [ord_div x dB Bn, unit, sub_zero, ← d]
  have lo := rational_derivative_lower_order x ne (d.symm ▸ dB)
  omega

/-- 24-case char-2 parity-sharp + strict ultrametric log-derivative split for ALL `j ≥ 4`.
At `r > 0` (`ord x u > 0`), `ord x (u + 1) = 0` forces `min(LF, LS) ≤ 0`.
At `r < 0` (`ord x u < 0`), `ord x (u + 1) = az` forces `min(LF, LS) ≤ 4 * az`.
This lifts the pure `k=2` homogeneous floor by `+3,015.31 WF` over the `r=0`-only split. -/
theorem terminal_root_log_cases_6418 {F : Type*} [Field F] [CharP F 2] [PerfectRing F 2]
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
    (az = 0 ∧ 0 ≤ Hell ∧ 4 * LF ≤ H) ∨
    (az = 0 ∧ 0 ≤ Hell ∧ 4 * LS ≤ H) ∨
    (az = 0 ∧ 2 * H ≤ Hell ∧ 4 * LF ≤ 3 * H) ∨
    (az = 0 ∧ 2 * H ≤ Hell ∧ 4 * LS ≤ 3 * H) ∨
    (az = 0 ∧ 4 * H ≤ Hell ∧ 4 * LF ≤ 5 * H) ∨
    (az = 0 ∧ 4 * H ≤ Hell ∧ 4 * LS ≤ 5 * H) ∨
    (az = 0 ∧ 6 * H ≤ Hell ∧ 4 * LF - H ≤ Hell) ∨
    (az = 0 ∧ 6 * H ≤ Hell ∧ 4 * LS - H ≤ Hell) ∨
    (16 * az ≤ -2 * H ∧ 0 ≤ Hell ∧ LF ≤ 4 * az) ∨
    (16 * az ≤ -2 * H ∧ 0 ≤ Hell ∧ LS ≤ 4 * az) ∨
    (2 * H ≤ 16 * az ∧ 16 * az ≤ 4 * H ∧ 0 ≤ Hell ∧ LF ≤ 0) ∨
    (2 * H ≤ 16 * az ∧ 16 * az ≤ 4 * H ∧ 0 ≤ Hell ∧ LS ≤ 0) ∨
    (6 * H ≤ 16 * az ∧ 0 ≤ Hell ∧ LF ≤ 0) ∨
    (6 * H ≤ 16 * az ∧ 0 ≤ Hell ∧ LS ≤ 0) ∨
    (16 * az ≤ -H ∧ -H ≤ Hell ∧ H ≤ 16 * az - 4 * zd ∧ LF ≤ 4 * az) ∨
    (16 * az ≤ -H ∧ -H ≤ Hell ∧ H ≤ 16 * az - 4 * zd ∧ LS ≤ 4 * az) ∨
    (16 * az ≤ -H ∧ -H ≤ Hell ∧ H ≤ 4 * zd - 16 * az ∧ LF ≤ 4 * az) ∨
    (16 * az ≤ -H ∧ -H ≤ Hell ∧ H ≤ 4 * zd - 16 * az ∧ LS ≤ 4 * az) ∨
    (H ≤ 16 * az ∧ 16 * az ≤ 5 * H ∧ -H ≤ Hell ∧ H ≤ 16 * az - 4 * zd ∧ LF ≤ 0) ∨
    (H ≤ 16 * az ∧ 16 * az ≤ 5 * H ∧ -H ≤ Hell ∧ H ≤ 16 * az - 4 * zd ∧ LS ≤ 0) ∨
    (H ≤ 16 * az ∧ 16 * az ≤ 5 * H ∧ -H ≤ Hell ∧ H ≤ 4 * zd - 16 * az ∧ LF ≤ 0) ∨
    (H ≤ 16 * az ∧ 16 * az ≤ 5 * H ∧ -H ≤ Hell ∧ H ≤ 4 * zd - 16 * az ∧ LS ≤ 0) ∨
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
  have un : u ≠ 0 := by rw [uPow]; exact pow_ne_zero _ rn
  have haz : az = Ival * r := by
    change ord x u = Ival * ord x root
    rw [uPow, ord_pow x rn]
  have haz16 : 16 * az = H * r := by rw [haz, hHI]; ring
  have hlow : -(r % 2) ≤ ell := terminal_log_lower x rn dr
  have ult_pos : 0 < r → LF ≤ 0 ∨ LS ≤ 0 := by
    intro hrpos
    have haz_pos : 0 < az := by rw [haz]; exact mul_pos hI_pos hrpos
    have hlt : ord x (1 : FractionRing F[X]) < ord x u := by rw [ord_one]; exact haz_pos
    obtain ⟨h1u_ne, h1u_ord⟩ := ord_add_of_lt x (one_ne_zero) un hlt
    have u1n : u + 1 ≠ 0 := by rwa [add_comm]
    have u1ord : ord x (u + 1) = 0 := by rw [add_comm, h1u_ord, ord_one]
    have sum_ne : errA + errB ≠ 0 := by rw [← id]; exact pow_ne_zero 4 u1n
    have htri := min_le_ord_add x an bn sum_ne
    rw [← id, ord_pow x u1n, u1ord, mul_zero] at htri
    change min LF LS ≤ 0 at htri
    rcases le_total LF LS with hle | hle
    · left; rwa [min_eq_left hle] at htri
    · right; rwa [min_eq_right hle] at htri
  have ult_neg : r < 0 → LF ≤ 4 * az ∨ LS ≤ 4 * az := by
    intro hrneg
    have haz_neg : az < 0 := by rw [haz]; nlinarith only [hI_pos, hrneg]
    have hlt : ord x u < ord x (1 : FractionRing F[X]) := by rw [ord_one]; exact haz_neg
    obtain ⟨hu1_ne, hu1_ord⟩ := ord_add_of_lt x un (one_ne_zero) hlt
    have sum_ne : errA + errB ≠ 0 := by rw [← id]; exact pow_ne_zero 4 hu1_ne
    have htri := min_le_ord_add x an bn sum_ne
    rw [← id, ord_pow x hu1_ne, hu1_ord] at htri
    change min LF LS ≤ 4 * az at htri
    rcases le_total LF LS with hle | hle
    · left; rwa [min_eq_left hle] at htri
    · right; rwa [min_eq_right hle] at htri
  rcases Int.emod_two_eq_zero_or_one r with hev | hodd
  · have hell0 : 0 ≤ ell := by omega
    have hHell0 : 0 ≤ Hell := mul_nonneg hH_pos.le hell0
    by_cases hr0 : r = 0
    · have haz0 : az = 0 := by rw [haz, hr0, mul_zero]
      have r1n : root + 1 ≠ 0 := by
        intro z
        apply dr
        have t := (eq_neg_of_add_eq_zero_left z).trans (CharTwo.neg_eq _)
        rw [t, ← map_one (algebraMap F[X] (FractionRing F[X])), rationalDerivative_algebraMap,
          derivative_one, map_zero]
      have u1eq : u + 1 = (root + 1) ^ (2 ^ (j - 4)) := by
        rw [uPow, add_pow_char_pow _ _ 2 (j - 4), one_pow]
      have u1n : u + 1 ≠ 0 := by rw [u1eq]; exact pow_ne_zero _ r1n
      have sum_ne : errA + errB ≠ 0 := by rw [← id]; exact pow_ne_zero 4 u1n
      set d : ℤ := ord x (root + 1)
      have htri := min_le_ord_add x an bn sum_ne
      rw [← id, ord_pow x u1n, u1eq, ord_pow x r1n] at htri
      change min LF LS ≤ 4 * (Ival * d) at htri
      have h4m : 4 * min LF LS ≤ H * d := by rw [hHI]; linarith only [htri]
      have hnear : d - d % 2 ≤ ell := terminal_log_near_even_6418 x rn dr r1n hr0
      have hd_cases : d ≤ 1 ∨ (2 ≤ d ∧ d ≤ 3) ∨ (4 ≤ d ∧ d ≤ 5) ∨ 6 ≤ d := by omega
      rcases hd_cases with hd1 | ⟨hd2, hd3⟩ | ⟨hd4, hd5⟩ | hd6
      · have hm1 : 4 * min LF LS ≤ H := by nlinarith only [h4m, hd1, hH_pos]
        rcases le_total LF LS with hle | hle
        · rw [min_eq_left hle] at hm1
          exact Or.inl ⟨haz0, hHell0, hm1⟩
        · rw [min_eq_right hle] at hm1
          exact Or.inr (Or.inl ⟨haz0, hHell0, hm1⟩)
      · have hell2 : 2 ≤ ell := by omega
        have hHell2 : 2 * H ≤ Hell := by change 2 * H ≤ H * ell; nlinarith only [hell2, hH_pos]
        have hm3 : 4 * min LF LS ≤ 3 * H := by nlinarith only [h4m, hd3, hH_pos]
        rcases le_total LF LS with hle | hle
        · rw [min_eq_left hle] at hm3
          exact Or.inr (Or.inr (Or.inl ⟨haz0, hHell2, hm3⟩))
        · rw [min_eq_right hle] at hm3
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨haz0, hHell2, hm3⟩)))
      · have hell4 : 4 ≤ ell := by omega
        have hHell4 : 4 * H ≤ Hell := by change 4 * H ≤ H * ell; nlinarith only [hell4, hH_pos]
        have hm5 : 4 * min LF LS ≤ 5 * H := by nlinarith only [h4m, hd5, hH_pos]
        rcases le_total LF LS with hle | hle
        · rw [min_eq_left hle] at hm5
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨haz0, hHell4, hm5⟩))))
        · rw [min_eq_right hle] at hm5
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨haz0, hHell4, hm5⟩)))))
      · have hell6 : 6 ≤ ell := by omega
        have hell_d : d - 1 ≤ ell := by omega
        have hHell6 : 6 * H ≤ Hell := by change 6 * H ≤ H * ell; nlinarith only [hell6, hH_pos]
        have hm6 : 4 * min LF LS - H ≤ Hell := by change 4 * min LF LS - H ≤ H * ell; nlinarith only [h4m, hell_d, hH_pos]
        rcases le_total LF LS with hle | hle
        · rw [min_eq_left hle] at hm6
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨haz0, hHell6, hm6⟩))))))
        · rw [min_eq_right hle] at hm6
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨haz0, hHell6, hm6⟩)))))))
    · have hcases : r ≤ -2 ∨ (2 ≤ r ∧ r ≤ 4) ∨ 6 ≤ r := by omega
      rcases hcases with hneg | ⟨h2, h4⟩ | h6
      · have ha : 16 * az ≤ -2 * H := by rw [haz16]; nlinarith only [hneg, hH_pos]
        rcases ult_neg (by omega) with hlm | hlm
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ha, hHell0, hlm⟩))))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ha, hHell0, hlm⟩)))))))))
      · have ha1 : 2 * H ≤ 16 * az := by rw [haz16]; nlinarith only [h2, hH_pos]
        have ha2 : 16 * az ≤ 4 * H := by rw [haz16]; nlinarith only [h4, hH_pos]
        rcases ult_pos (by omega) with hlm | hlm
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ha1, ha2, hHell0, hlm⟩))))))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ha1, ha2, hHell0, hlm⟩)))))))))))
      · have ha : 6 * H ≤ 16 * az := by rw [haz16]; nlinarith only [h6, hH_pos]
        rcases ult_pos (by omega) with hlm | hlm
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ha, hHell0, hlm⟩))))))))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ha, hHell0, hlm⟩)))))))))))))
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
    have hodd_cases : r ≤ -1 ∨ (1 ≤ r ∧ r ≤ 5) ∨ 7 ≤ r := by omega
    rcases hodd_cases with hneg | ⟨h1, h5⟩ | h7
    · have ha : 16 * az ≤ -H := by rw [haz16]; nlinarith only [hneg, hH_pos]
      rcases hsig with hs | hs <;> rcases ult_neg (by omega) with hlm | hlm
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ha, hHell1, hs, hlm⟩))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ha, hHell1, hs, hlm⟩)))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ha, hHell1, hs, hlm⟩))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ha, hHell1, hs, hlm⟩)))))))))))))))))
    · have ha1 : H ≤ 16 * az := by rw [haz16]; nlinarith only [h1, hH_pos]
      have ha5 : 16 * az ≤ 5 * H := by rw [haz16]; nlinarith only [h5, hH_pos]
      rcases hsig with hs | hs <;> rcases ult_pos (by omega) with hlm | hlm
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ha1, ha5, hHell1, hs, hlm⟩))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ha1, ha5, hHell1, hs, hlm⟩)))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ha1, ha5, hHell1, hs, hlm⟩))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ha1, ha5, hHell1, hs, hlm⟩)))))))))))))))))))))
    · have ha7 : 7 * H ≤ 16 * az := by rw [haz16]; nlinarith only [h7, hH_pos]
      rcases hsig with hs | hs
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ha7, hHell1, hs⟩))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨ha7, hHell1, hs⟩))))))))))))))))))))))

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

private theorem nz_h6418 (u : K[X]) (h : u ≠ 0) : planeMap u ≠ 0 :=
  (_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr h

variable {D : KerD45Data} {s : KerD45Syzygy D} {p q r : K[X]} {R T : E}
variable {A : NativeAlphaData s p q R T}
variable {B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}

private theorem terminal_gdy_degrees_h6418 (data : A.TerminalData B r)
    (bn : D.gj 1 ≠ 0) (qn : q ≠ 0)
    (q2 : q ^ 2 = (D.gj 2 * D.gj 1).derivative)
    (width : D.W_F + 1 - 5 * wY + 2 * (D.n0 + D.n1) < 433774) :
    let x := terminalCoordinates A B r
    (spatialDegree (planeMap (A.secondG B)) : ℚ) = 524288 + (x 18 - x 19) / 2 ∧
    (spatialDegree (A.terminalD B) : ℚ) = (x 17 + x 19) / 2 ∧
    (spatialDegree (A.terminalY B) : ℚ) = x 15 - 2 * x 19 := by
  let x := terminalCoordinates A B r
  have dq := (A.second_G_degree B bn width).2
  have odd := congrArg spatialDegree B.odd_eq
  have ed := nz_h6418 _ B.den_ne
  rw [spatialDegree_mul B.next_ne (pow_ne_zero 2 ed), spatialDegree_pow ed,
    spatialDegree_algebraMap] at odd
  have hG : (spatialDegree (planeMap (A.secondG B)) : ℚ) = 524288 + (x 18 - x 19) / 2 := by
    rw [spatialDegree_algebraMap, dq]
    change ((524288 + B.den.natDegree : ℕ) : ℚ) = 524288 +
      ((spatialDegree (rationalOdd A.layer.next) : ℚ) - (spatialDegree B.next : ℚ)) / 2
    have e := congrArg (fun n : ℤ => (n : ℚ)) odd
    push_cast at e ⊢
    linarith only [e]
  obtain ⟨_, dd, _⟩ := data.signed_degree_rows bn qn q2 width
  have hD : (spatialDegree (A.terminalD B) : ℚ) = (x 17 + x 19) / 2 := by
    have e := congrArg (fun n : ℤ => (n : ℚ)) dd
    push_cast at e
    change (spatialDegree (A.terminalD B) : ℚ) =
      ((spatialDegree A.P : ℚ) + (spatialDegree B.next : ℚ)) / 2
    linarith only [e]
  have hY : (spatialDegree (A.terminalY B) : ℚ) = x 15 - 2 * x 19 := by
    change (spatialDegree (planeMap (alphaY (C A.eta) B.num B.den)) : ℚ) = _
    rw [spatialDegree_algebraMap]
    change ((alphaY (C A.eta) B.num B.den).natDegree : ℚ) =
      (spatialDegree A.layer.next : ℚ) - 2 * (spatialDegree B.next : ℚ)
    have e := congrArg (fun n : ℤ => (n : ℚ)) (A.second_layer_degree_eq B)
    push_cast at e
    linarith only [e]
  exact ⟨hG, hD, hY⟩

private theorem line100_mass_eq_h6418 (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (r : K[X]) (bn : D.gj 1 ≠ 0) (qn : q ≠ 0)
    (q2 : q ^ 2 = (D.gj 2 * D.gj 1).derivative)
    (width : D.W_F + 1 - 5 * wY + 2 * (D.n0 + D.n1) < 433774)
    (data : A.TerminalData B r) :
    4 * (B.den.natDegree : ℚ) + (spatialDegree (A.terminalY B) : ℚ) =
      terminalCoordinates A B r 15 + 2 * terminalCoordinates A B r 18 - 4 * terminalCoordinates A B r 19 := by
  obtain ⟨_, _, YD⟩ := terminal_gdy_degrees_h6418 data bn qn q2 width
  have eq := congrArg spatialDegree B.odd_eq
  have dn := nz_h6418 _ B.den_ne
  rw [spatialDegree_mul B.next_ne (pow_ne_zero _ dn), spatialDegree_pow dn, spatialDegree_algebraMap] at eq
  have eqQ : (terminalCoordinates A B r 18 : ℚ) = terminalCoordinates A B r 19 + 2 * (B.den.natDegree : ℚ) := by
    change (spatialDegree (rationalOdd A.layer.next) : ℚ) = (spatialDegree B.next : ℚ) + 2 * (B.den.natDegree : ℚ)
    exact_mod_cast eq
  linarith only [YD, eqQ]

private theorem rootMass_tight_of_h6418 (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (j : ℕ) (J e : K[X]) (Jn : J ≠ 0) (en : e ≠ 0) (df : (J * e).derivative ≠ 0)
    (gPow : A.secondG B = J ^ (2 ^ j)) (dPow : B.den = e ^ (2 ^ j)) (places : Finset L) :
    4 * (∑ x ∈ places, terminalDerivativeCharge j J x) ≤
      4 * (B.den.natDegree : ℤ) + spatialDegree (A.terminalY B) := by
  have yn : spatialDegree (A.terminalY B) = (alphaY (C A.eta) B.num B.den).natDegree :=
    spatialDegree_algebraMap _
  have charge := A.second_ratio_even_root_cap_tight_6418 B j J e Jn en df gPow dPow places
  rw [yn]; unfold terminalDerivativeCharge; rw [← Finset.mul_sum, ← mul_assoc]; exact charge

/-! ### Part 4: Global Bridges (`LossE`, `Even`, and `Hasse`) for ALL `j ≥ 4` at `64.18` -/

private theorem native_terminal_lossE_global_6418_hasse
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
    (ratioPow : terminalNormalizedV A B j e C₄ = root ^ (2 ^ (j - 4))) :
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
  have rootMass := rootMass_tight_of_h6418 A B j J e Jn en df gPow dPow places
  have marker := terminalLossEBonus6410_sum D cap places ht ho hz
  have hpt (x : L) (_ : x ∈ places) :
      11 * (ord x (ext g) - ord x (ext R)) ≤
        3 * ord x (ext kd) + 30 * ord x (ext v) + 6 * ord x (ext y) +
        3 * terminalDerivativeCharge j J x + terminalLossEBonus6410 D x := by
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
    have zn : z ≠ 0 := pow_ne_zero _ (nz₀ _ (nz_h6418 _ en))
    have cn : C₄ ≠ 0 := fun z => mul_ne_zero (mul_ne_zero vn sn) yn (by rw [← cPow, z, zero_pow (by decide)])
    have ratioN : ratio ≠ 0 := div_ne_zero (mul_ne_zero zn (mul_ne_zero dn vn)) cn
    have rn : root ≠ 0 := fun z => ratioN (by unfold ratio; rw [ratioPow, z, zero_pow (by positivity)])
    have pw : (2 : ℕ) ^ (j - 2) * 4 = 2 ^ j := by
      rw [← show (2 : ℕ) ^ 2 = 4 by decide, ← pow_add, Nat.sub_add_cancel (by omega)]
    have zEq : z ^ 4 = zd := by unfold z zd; rw [← pow_mul, pw, dPow, map_pow, map_pow]
    have ordR := terminal_normalized_order x d vv S yy zd z C₄ dn vn sn yn zn cn zEq cPow
    have ordBase : ord x ratio = ((2 ^ (j - 4) : ℕ) : ℤ) * ord x root := by
      unfold ratio; rw [ratioPow, ord_pow x rn]
    have gap := terminal_power_ratio_gap j level (ord x ratio) (ord x root) ordBase
    obtain ⟨kind, atSite⟩ := exists_terminalSiteAt D cap x
    obtain ⟨m, pr⟩ := data.point_rows p0 bn qn p2 q2 r2 Tn norm width cap primitive x atSite
    have nativeCharge := terminal_power_order j J Jn x
    dsimp only at nativeCharge
    rw [← gPow] at nativeCharge
    have hH16 : (16 : ℤ) ≤ ((2 ^ j : ℕ) : ℤ) := by
      exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) level)
    have h := pr.loss_E_6410 (ord x ratio) ((2 ^ j : ℕ) : ℤ) (terminalDerivativeCharge j J x) hH16
      ordR nativeCharge.2.2.2.1 nativeCharge.2.2.2.2.1 nativeCharge.2.2.2.2.2.1
      nativeCharge.2.2.2.2.2.2 gap
    rw [site_lossEBonus6410_h6418 atSite] at h
    exact h
  have hsum := Finset.sum_le_sum hpt
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    terminal_sum_degree (ext g) places hg, terminal_sum_degree (ext R) places hr,
    terminal_sum_degree (ext kd) places hk, terminal_sum_degree (ext v) places hv,
    terminal_sum_degree (ext y) places hy, marker] at hsum
  have gn : g ≠ 0 := nz_h6418 _ data.secondG_ne
  have Rn : R ≠ 0 := data.R_eq.symm ▸ mul_ne_zero (nz_h6418 _ data.secondG_ne) data.direction_ne
  rw [spatialDegree_extend _ _ gn, spatialDegree_extend _ _ Rn, spatialDegree_extend _ _ data.det_ne,
    spatialDegree_extend _ _ data.den_ne, spatialDegree_extend _ _ (A.terminalY_ne B)] at hsum
  have bnd : 44 * (spatialDegree g - spatialDegree R) ≤
      12 * spatialDegree kd + 120 * spatialDegree v + 24 * spatialDegree y +
      3 * (4 * (B.den.natDegree : ℤ) + spatialDegree y) +
      4 * (-13 * (D.n3 : ℤ) + 28 * (D.n1 : ℤ) + 30 * (D.n0 : ℤ)) := by
    linarith only [hsum, rootMass]
  have hb := Int.cast_le (R := ℚ).mpr bnd
  push_cast at hb
  obtain ⟨hG, V, YD⟩ := terminal_gdy_degrees_h6418 data bn qn q2 width
  have M := line100_mass_eq_h6418 A B r bn qn q2 width data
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

theorem native_terminal_loss_even_global_6418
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
    40 * (524288 - x 14) + 14 * x 18 + 6 * x 19 ≤
      12 * x 10 + 50 * x 17 + 35 * x 15 + 4 * (-30 * x 6 + 16 * x 5 + 16 * x 4) := by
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
  have rootMass := rootMass_tight_of_h6418 A B j J e Jn en df gPow dPow places
  have marker := terminalLossEvenBonus6418_sum D cap places ht ho hz
  have hpt (x : L) (_ : x ∈ places) :
      10 * (ord x (ext g) - ord x (ext R)) ≤
        3 * ord x (ext kd) + 25 * ord x (ext v) + 8 * ord x (ext y) +
        3 * terminalDerivativeCharge j J x + terminalLossEvenBonus6418 D x := by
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
    have zn : z ≠ 0 := pow_ne_zero _ (nz₀ _ (nz_h6418 _ en))
    have cn : C₄ ≠ 0 := fun z => mul_ne_zero (mul_ne_zero vn sn) yn (by rw [← cPow, z, zero_pow (by decide)])
    have ratioN : ratio ≠ 0 := div_ne_zero (mul_ne_zero zn (mul_ne_zero dn vn)) cn
    have wn : w ≠ 0 := fun z => ratioN (by unfold ratio; rw [ratioPow, z, zero_pow (by positivity)])
    have pw : (2 : ℕ) ^ (j - 2) * 4 = 2 ^ j := by
      rw [← show (2 : ℕ) ^ 2 = 4 by decide, ← pow_add, Nat.sub_add_cancel (by omega)]
    have zEq : z ^ 4 = zd := by unfold z zd; rw [← pow_mul, pw, dPow, map_pow, map_pow]
    have ordR := terminal_normalized_order x d vv S yy zd z C₄ dn vn sn yn zn cn zEq cPow
    have ordBase : ord x ratio = ((2 ^ (j - 3) : ℕ) : ℤ) * ord x w := by
      unfold ratio; rw [ratioPow, ord_pow x wn]
    have gap := terminal_power_ratio_gap_even_6418 j level (ord x ratio) (ord x w) ordBase
    obtain ⟨kind, atSite⟩ := exists_terminalSiteAt D cap x
    obtain ⟨m, pr⟩ := data.point_rows p0 bn qn p2 q2 r2 Tn norm width cap primitive x atSite
    have nativeCharge := terminal_power_order j J Jn x
    dsimp only at nativeCharge
    rw [← gPow] at nativeCharge
    have hH16 : (16 : ℤ) ≤ ((2 ^ j : ℕ) : ℤ) := by
      exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) level)
    have h := pr.lossEven6418 (ord x ratio) ((2 ^ j : ℕ) : ℤ) (terminalDerivativeCharge j J x) hH16
      ordR nativeCharge.2.2.2.1 nativeCharge.2.2.2.2.1 nativeCharge.2.2.2.2.2.1
      nativeCharge.2.2.2.2.2.2 gap
    rw [site_lossEvenBonus6418 atSite] at h
    exact h
  have hsum := Finset.sum_le_sum hpt
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    terminal_sum_degree (ext g) places hg, terminal_sum_degree (ext R) places hr,
    terminal_sum_degree (ext kd) places hk, terminal_sum_degree (ext v) places hv,
    terminal_sum_degree (ext y) places hy, marker] at hsum
  have gn : g ≠ 0 := nz_h6418 _ data.secondG_ne
  have Rn : R ≠ 0 := data.R_eq.symm ▸ mul_ne_zero (nz_h6418 _ data.secondG_ne) data.direction_ne
  rw [spatialDegree_extend _ _ gn, spatialDegree_extend _ _ Rn, spatialDegree_extend _ _ data.det_ne,
    spatialDegree_extend _ _ data.den_ne, spatialDegree_extend _ _ (A.terminalY_ne B)] at hsum
  have bnd : 40 * (spatialDegree g - spatialDegree R) ≤
      12 * spatialDegree kd + 100 * spatialDegree v + 32 * spatialDegree y +
      3 * (4 * (B.den.natDegree : ℤ) + spatialDegree y) +
      4 * (-30 * (D.n3 : ℤ) + 16 * (D.n1 : ℤ) + 16 * (D.n0 : ℤ)) := by
    linarith only [hsum, rootMass]
  have hb := Int.cast_le (R := ℚ).mpr bnd
  push_cast at hb
  obtain ⟨hG, V, YD⟩ := terminal_gdy_degrees_h6418 data bn qn q2 width
  have M := line100_mass_eq_h6418 A B r bn qn q2 width data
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

theorem native_terminal_loss_hasse_global_6418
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
    284 * 524288 - 252 * x 14 + 124 * x 18 - 14 * x 19 ≤
      48 * x 10 + 436 * x 17 + 273 * x 15 + 4 * (-149 * x 6 + 150 * x 5 + 182 * x 4) := by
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
  have rootMass := rootMass_tight_of_h6418 A B j J e Jn en df gPow dPow places
  have marker := terminalLossHasseBonus6418_sum D cap places ht ho hz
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
  have zn : z ≠ 0 := pow_ne_zero _ (nz₀ _ (nz_h6418 _ en))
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
  have aN : ext (terminalLogErrA data) ≠ 0 := nz₀ _ (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (nz_h6418 _ B.den_ne)
    (mul_ne_zero (pow_ne_zero _ (nz_h6418 _ (C_ne_zero.mpr A.gamma_ne))) (nz_h6418 _ D.g2_ne_zero)))
    (pow_ne_zero _ data.terminalZ_ne)) data.S_ne)
    (mul_ne_zero (pow_ne_zero _ data.terminalV_ne) (A.terminalY_ne B)))
  have bN : ext (terminalLogErrB A B) ≠ 0 := nz₀ _ (div_ne_zero (mul_ne_zero (nz_h6418 _ data.secondG_ne)
    (nz_h6418 _ A.layer.den_ne)) data.terminalCross_ne)
  have hpt (x : L) (_ : x ∈ places) :
      71 * ord x (ext g) - 63 * ord x (ext R) ≤
        12 * ord x (ext kd) + 218 * ord x (ext v) + 66 * ord x (ext y) +
        9 * terminalDerivativeCharge j J x + 2 * (((2 ^ j : ℕ) : ℤ) * ord x logR) +
        terminalLossHasseBonus6418 D x := by
    have ordR := terminal_normalized_order x d vv S yy zd z C₄ dn vn sn yn zn cn zEq cPow
    have zdDiv : ((2 ^ j : ℕ) : ℤ) ∣ ord x zd := by
      change ((2 ^ j : ℕ) : ℤ) ∣ ord x (ext (planeMap B.den))
      rw [dPow, map_pow, map_pow, ord_pow x (nz₀ _ (nz_h6418 _ en))]; exact dvd_mul_right _ _
    have hcases := terminal_root_log_cases_6418 x j level ratio root (ext (terminalLogErrA data))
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
    have h := pr.lossHasse6418 (ord x ratio) ((2 ^ j : ℕ) : ℤ) (terminalDerivativeCharge j J x)
      (((2 ^ j : ℕ) : ℤ) * ord x logR) hH16 ordR nativeCharge.2.2.2.1 nativeCharge.2.2.2.2.1
      nativeCharge.2.2.2.2.2.1 nativeCharge.2.2.2.2.2.2 hcases
    rw [site_lossHasseBonus6418 atSite] at h
    exact h
  have hsum := Finset.sum_le_sum hpt
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    terminal_sum_degree (ext g) places hg, terminal_sum_degree (ext R) places hr,
    terminal_sum_degree (ext kd) places hk, terminal_sum_degree (ext v) places hv,
    terminal_sum_degree (ext y) places hy, terminal_sum_degree logR places hl, marker] at hsum
  have hdegLog : spatialDegree logR ≤ -1 := terminal_log_degree rn droot
  have hH_nonneg : (0 : ℤ) ≤ ((2 ^ j : ℕ) : ℤ) := by positivity
  have hLogNeg : ((2 ^ j : ℕ) : ℤ) * spatialDegree logR ≤ 0 := by nlinarith only [hdegLog, hH_nonneg]
  have gn : g ≠ 0 := nz_h6418 _ data.secondG_ne
  have Rn : R ≠ 0 := data.R_eq.symm ▸ mul_ne_zero (nz_h6418 _ data.secondG_ne) data.direction_ne
  rw [spatialDegree_extend _ _ gn, spatialDegree_extend _ _ Rn, spatialDegree_extend _ _ data.det_ne,
    spatialDegree_extend _ _ data.den_ne, spatialDegree_extend _ _ (A.terminalY_ne B)] at hsum
  have bnd : 284 * spatialDegree g - 252 * spatialDegree R ≤
      48 * spatialDegree kd + 872 * spatialDegree v + 264 * spatialDegree y +
      9 * (4 * (B.den.natDegree : ℤ) + spatialDegree y) +
      4 * (-149 * (D.n3 : ℤ) + 150 * (D.n1 : ℤ) + 182 * (D.n0 : ℤ)) := by
    linarith only [hsum, rootMass, hLogNeg]
  have hb := Int.cast_le (R := ℚ).mpr bnd
  push_cast at hb
  obtain ⟨hG, V, YD⟩ := terminal_gdy_degrees_h6418 data bn qn q2 width
  have M := line100_mass_eq_h6418 A B r bn qn q2 width data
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

/-! ### Part 5: Global 32+32 Branch Exclusions (`Even` & `Hasse`) and Unified `j ≥ 4` Closure at `64.18` -/

theorem TerminalComparisonRows.exclude_transport_loss_even_6418 {x : ℕ → ℚ}
    (z : TerminalComparisonRows x)
    (hLossE : 44 * (524288 - x 14) + 16 * x 18 - 22 * x 19 ≤
      12 * x 10 + 60 * x 17 + 27 * x 15 + 4 * (-13 * x 6 + 28 * x 5 + 30 * x 4))
    (hEven : 40 * (524288 - x 14) + 14 * x 18 + 6 * x 19 ≤
      12 * x 10 + 50 * x 17 + 35 * x 15 + 4 * (-30 * x 6 + 16 * x 5 + 16 * x 4)) : False := by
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
  rcases z.scope with ⟨w0, hi, hc, np, fpFlat⟩ | ⟨gate, fit, hi, lo, jp⟩
  · rcases np with p | p | p | p | p | p
    · unfold flatWronskianNative6412.Predicate13 at p
      rcases fpFlat with q | q | q | q | q | q
      · unfold flatWronskianNative6412.P200 at q; linarith only [b0, b1, b2, b3, b4, b5, b6, b7, w0, hi, hc, p, q]
      · unfold flatWronskianNative6412.P201 at q; linarith only [b0, b1, b2, b3, b4, b5, b6, b7, w0, hi, hc, p, q]
      · unfold flatWronskianNative6412.P202 at q
        rcases hfp with fp | fp <;> rcases hsh with sh | sh <;> rcases hpo with po | po <;>
          linarith only [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, bdy, hrlo, w0, hi, hc, hLossE, hEven, fp, sh, po, p, q]
      · unfold flatWronskianNative6412.P203 at q
        rcases hfp with fp | fp <;> rcases hsh with sh | sh <;> rcases hpo with po | po <;>
          linarith only [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, bdy, hrlo, w0, hi, hc, hLossE, hEven, fp, sh, po, p, q]
      · unfold flatWronskianNative6412.P204 at q
        rcases hfp with fp | fp <;> rcases hsh with sh | sh <;> rcases hpo with po | po <;>
          linarith only [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, bdy, hrlo, w0, hi, hc, hLossE, hEven, fp, sh, po, p, q]
      · unfold flatWronskianNative6412.P205 at q
        rcases hfp with fp | fp <;> rcases hsh with sh | sh <;> rcases hpo with po | po <;>
          linarith only [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, bdy, hrlo, w0, hi, hc, hLossE, hEven, fp, sh, po, p, q]
    · unfold flatWronskianNative6412.Predicate18 at p
      rcases fpFlat with q | q | q | q | q | q
      · unfold flatWronskianNative6412.P200 at q; linarith only [b0, b1, b2, b3, b4, b5, b6, b7, w0, hi, hc, p, q]
      · unfold flatWronskianNative6412.P201 at q; linarith only [b0, b1, b2, b3, b4, b5, b6, b7, w0, hi, hc, p, q]
      · unfold flatWronskianNative6412.P202 at q
        rcases hfp with fp | fp <;> rcases hsh with sh | sh <;> rcases hpo with po | po <;>
          linarith only [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, bdy, hrlo, w0, hi, hc, hLossE, hEven, fp, sh, po, p, q]
      · unfold flatWronskianNative6412.P203 at q
        rcases hfp with fp | fp <;> rcases hsh with sh | sh <;> rcases hpo with po | po <;>
          linarith only [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, bdy, hrlo, w0, hi, hc, hLossE, hEven, fp, sh, po, p, q]
      · unfold flatWronskianNative6412.P204 at q
        rcases hfp with fp | fp <;> rcases hsh with sh | sh <;> rcases hpo with po | po <;>
          linarith only [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, bdy, hrlo, w0, hi, hc, hLossE, hEven, fp, sh, po, p, q]
      · unfold flatWronskianNative6412.P205 at q
        rcases hfp with fp | fp <;> rcases hsh with sh | sh <;> rcases hpo with po | po <;>
          linarith only [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, bdy, hrlo, w0, hi, hc, hLossE, hEven, fp, sh, po, p, q]
    · unfold flatWronskianNative6412.Predicate19 at p
      rcases hfp with fp | fp <;> rcases hsh with sh | sh <;> rcases hpo with po | po <;>
        linarith only [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, bdy, hrlo, w0, hi, hc, hLossE, hEven, fp, sh, po, p]
    · unfold flatWronskianNative6412.Predicate20 at p
      rcases hfp with fp | fp <;> rcases hsh with sh | sh <;> rcases hpo with po | po <;>
        linarith only [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, bdy, hrlo, w0, hi, hc, hLossE, hEven, fp, sh, po, p]
    · unfold flatWronskianNative6412.Predicate21 at p
      rcases hfp with fp | fp <;> rcases hsh with sh | sh <;> rcases hpo with po | po <;>
        linarith only [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, bdy, hrlo, w0, hi, hc, hLossE, hEven, fp, sh, po, p]
    · unfold flatWronskianNative6412.Predicate22 at p
      rcases hfp with fp | fp <;> rcases hsh with sh | sh <;> rcases hpo with po | po <;>
        linarith only [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, bdy, hrlo, w0, hi, hc, hLossE, hEven, fp, sh, po, p]
  · rcases jp with p | p | p | p | p | p
    · unfold flatWronskianJoint6412.Predicate13 at p
      linarith only [b0, b1, b2, b3, b4, b5, b6, b7, gate, lo, p]
    · unfold flatWronskianJoint6412.Predicate18 at p
      linarith only [b0, b1, b2, b3, b4, b5, b6, b7, gate, lo, hi, p]
    · unfold flatWronskianJoint6412.Predicate19 at p
      rcases hfp with fp | fp <;> rcases hsh with sh | sh <;> rcases hpo with po | po <;>
        linarith only [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, bdy, hrlo, gate, fit, hi, lo, hLossE, hEven, fp, sh, po, p]
    · unfold flatWronskianJoint6412.Predicate20 at p
      rcases hfp with fp | fp <;> rcases hsh with sh | sh <;> rcases hpo with po | po <;>
        linarith only [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, bdy, hrlo, gate, fit, hi, lo, hLossE, hEven, fp, sh, po, p]
    · unfold flatWronskianJoint6412.Predicate21 at p
      rcases hfp with fp | fp <;> rcases hsh with sh | sh <;> rcases hpo with po | po <;>
        linarith only [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, bdy, hrlo, gate, fit, hi, lo, hLossE, hEven, fp, sh, po, p]
    · unfold flatWronskianJoint6412.Predicate22 at p
      rcases hfp with fp | fp <;> rcases hsh with sh | sh <;> rcases hpo with po | po <;>
        linarith only [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, bdy, hrlo, gate, fit, hi, lo, hLossE, hEven, fp, sh, po, p]

theorem TerminalComparisonRows.exclude_transport_loss_hasse_6418 {x : ℕ → ℚ}
    (z : TerminalComparisonRows x)
    (hLossE : 44 * (524288 - x 14) + 16 * x 18 - 22 * x 19 ≤
      12 * x 10 + 60 * x 17 + 27 * x 15 + 4 * (-13 * x 6 + 28 * x 5 + 30 * x 4))
    (hHasse : 284 * 524288 - 252 * x 14 + 124 * x 18 - 14 * x 19 ≤
      48 * x 10 + 436 * x 17 + 273 * x 15 + 4 * (-149 * x 6 + 150 * x 5 + 182 * x 4)) : False := by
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
  rcases z.scope with ⟨w0, hi, hc, np, fpFlat⟩ | ⟨gate, fit, hi, lo, jp⟩
  · rcases np with p | p | p | p | p | p
    · unfold flatWronskianNative6412.Predicate13 at p
      rcases fpFlat with q | q | q | q | q | q
      · unfold flatWronskianNative6412.P200 at q; linarith only [b0, b1, b2, b3, b4, b5, b6, b7, w0, hi, hc, p, q]
      · unfold flatWronskianNative6412.P201 at q; linarith only [b0, b1, b2, b3, b4, b5, b6, b7, w0, hi, hc, p, q]
      · unfold flatWronskianNative6412.P202 at q
        rcases hfp with fp | fp <;> rcases hsh with sh | sh <;> rcases hpo with po | po <;>
          linarith only [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, bdy, hrlo, w0, hi, hc, hLossE, hHasse, fp, sh, po, p, q]
      · unfold flatWronskianNative6412.P203 at q
        rcases hfp with fp | fp <;> rcases hsh with sh | sh <;> rcases hpo with po | po <;>
          linarith only [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, bdy, hrlo, w0, hi, hc, hLossE, hHasse, fp, sh, po, p, q]
      · unfold flatWronskianNative6412.P204 at q
        rcases hfp with fp | fp <;> rcases hsh with sh | sh <;> rcases hpo with po | po <;>
          linarith only [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, bdy, hrlo, w0, hi, hc, hLossE, hHasse, fp, sh, po, p, q]
      · unfold flatWronskianNative6412.P205 at q
        rcases hfp with fp | fp <;> rcases hsh with sh | sh <;> rcases hpo with po | po <;>
          linarith only [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, bdy, hrlo, w0, hi, hc, hLossE, hHasse, fp, sh, po, p, q]
    · unfold flatWronskianNative6412.Predicate18 at p
      rcases fpFlat with q | q | q | q | q | q
      · unfold flatWronskianNative6412.P200 at q; linarith only [b0, b1, b2, b3, b4, b5, b6, b7, w0, hi, hc, p, q]
      · unfold flatWronskianNative6412.P201 at q; linarith only [b0, b1, b2, b3, b4, b5, b6, b7, w0, hi, hc, p, q]
      · unfold flatWronskianNative6412.P202 at q
        rcases hfp with fp | fp <;> rcases hsh with sh | sh <;> rcases hpo with po | po <;>
          linarith only [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, bdy, hrlo, w0, hi, hc, hLossE, hHasse, fp, sh, po, p, q]
      · unfold flatWronskianNative6412.P203 at q
        rcases hfp with fp | fp <;> rcases hsh with sh | sh <;> rcases hpo with po | po <;>
          linarith only [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, bdy, hrlo, w0, hi, hc, hLossE, hHasse, fp, sh, po, p, q]
      · unfold flatWronskianNative6412.P204 at q
        rcases hfp with fp | fp <;> rcases hsh with sh | sh <;> rcases hpo with po | po <;>
          linarith only [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, bdy, hrlo, w0, hi, hc, hLossE, hHasse, fp, sh, po, p, q]
      · unfold flatWronskianNative6412.P205 at q
        rcases hfp with fp | fp <;> rcases hsh with sh | sh <;> rcases hpo with po | po <;>
          linarith only [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, bdy, hrlo, w0, hi, hc, hLossE, hHasse, fp, sh, po, p, q]
    · unfold flatWronskianNative6412.Predicate19 at p
      rcases hfp with fp | fp <;> rcases hsh with sh | sh <;> rcases hpo with po | po <;>
        linarith only [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, bdy, hrlo, w0, hi, hc, hLossE, hHasse, fp, sh, po, p]
    · unfold flatWronskianNative6412.Predicate20 at p
      rcases hfp with fp | fp <;> rcases hsh with sh | sh <;> rcases hpo with po | po <;>
        linarith only [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, bdy, hrlo, w0, hi, hc, hLossE, hHasse, fp, sh, po, p]
    · unfold flatWronskianNative6412.Predicate21 at p
      rcases hfp with fp | fp <;> rcases hsh with sh | sh <;> rcases hpo with po | po <;>
        linarith only [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, bdy, hrlo, w0, hi, hc, hLossE, hHasse, fp, sh, po, p]
    · unfold flatWronskianNative6412.Predicate22 at p
      rcases hfp with fp | fp <;> rcases hsh with sh | sh <;> rcases hpo with po | po <;>
        linarith only [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, bdy, hrlo, w0, hi, hc, hLossE, hHasse, fp, sh, po, p]
  · rcases jp with p | p | p | p | p | p
    · unfold flatWronskianJoint6412.Predicate13 at p
      linarith only [b0, b1, b2, b3, b4, b5, b6, b7, gate, lo, p]
    · unfold flatWronskianJoint6412.Predicate18 at p
      linarith only [b0, b1, b2, b3, b4, b5, b6, b7, gate, lo, hi, p]
    · unfold flatWronskianJoint6412.Predicate19 at p
      rcases hfp with fp | fp <;> rcases hsh with sh | sh <;> rcases hpo with po | po <;>
        linarith only [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, bdy, hrlo, gate, fit, hi, lo, hLossE, hHasse, fp, sh, po, p]
    · unfold flatWronskianJoint6412.Predicate20 at p
      rcases hfp with fp | fp <;> rcases hsh with sh | sh <;> rcases hpo with po | po <;>
        linarith only [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, bdy, hrlo, gate, fit, hi, lo, hLossE, hHasse, fp, sh, po, p]
    · unfold flatWronskianJoint6412.Predicate21 at p
      rcases hfp with fp | fp <;> rcases hsh with sh | sh <;> rcases hpo with po | po <;>
        linarith only [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, bdy, hrlo, gate, fit, hi, lo, hLossE, hHasse, fp, sh, po, p]
    · unfold flatWronskianJoint6412.Predicate22 at p
      rcases hfp with fp | fp <;> rcases hsh with sh | sh <;> rcases hpo with po | po <;>
        linarith only [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, bdy, hrlo, gate, fit, hi, lo, hLossE, hHasse, fp, sh, po, p]

/-- Unified closure of BOTH `TransportLossNative` AND `TransportLossJoint` for ALL `j ≥ 4` at `64.18`
by splitting on `rationalDerivative root = 0` (`u = w^(2^(j-3))` vs char-2 parity-sharp + strict-ultrametric
24-case `H * ord(root'/root)`). -/
theorem native_terminal_transport_loss_j4_ge_excluded_6418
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
  have hLossE := native_terminal_lossE_global_6418_hasse data p0 bn qn p2 q2 r2 Tn norm width cap primitive
    j level J e Jn en df gPow dPow C₄ root cPow ratioPow
  by_cases hder : rationalDerivative root = 0
  · obtain ⟨w, hw⟩ := (rational_derivative_eq_zero_iff_square root).mp hder
    have hPow2 : terminalNormalizedV A B j e C₄ = w ^ (2 ^ (j - 3)) := by
      have hexp : 2 * 2 ^ (j - 4) = 2 ^ (j - 3) := by
        have hsub : j - 3 = (j - 4) + 1 := by omega
        rw [hsub, pow_succ, mul_comm]
      rw [ratioPow, hw, ← pow_mul, hexp]
    have hEven := native_terminal_loss_even_global_6418 data p0 bn qn p2 q2 r2 Tn norm width cap primitive
      j level J e Jn en df gPow dPow C₄ w cPow hPow2
    exact rows.exclude_transport_loss_even_6418 hLossE hEven
  · have hHasse := native_terminal_loss_hasse_global_6418 data p0 bn qn p2 q2 r2 Tn norm width cap primitive
      j level J e Jn en df gPow dPow C₄ root cPow ratioPow hder
    exact rows.exclude_transport_loss_hasse_6418 hLossE hHasse

end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table

