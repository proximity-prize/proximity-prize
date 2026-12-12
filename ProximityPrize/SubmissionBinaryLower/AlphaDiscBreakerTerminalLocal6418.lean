import ProximityPrize.SubmissionBinaryLower.NativeAlphaDerivativeCap6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalPointNative6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalPointTransport6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalTransportBonuses6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalHighDegrees6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalGlobalSums6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalLossE6410
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalLogTight6413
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
attribute [local irreducible] Ndom

/-! ### Part 1: Tight Line-100 Derivative Cap (`4 * H * deg((a*e)') ≤ 4 * deg(B.den) + deg(Y₁)`) -/

namespace NativeAlphaData

variable {D : KerD45Data} {s : KerD45Syzygy D} {p q : K[X]} {R T : E}

theorem second_ratio_derivative_cap_tight (A : NativeAlphaData s p q R T)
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

theorem second_ratio_even_root_cap_tight (A : NativeAlphaData s p q R T)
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
  have w := A.second_ratio_derivative_cap_tight B j a e gd ed
  have q :
      4 * ((2 ^ j : ℕ) : ℤ) * ((a * e).derivative.natDegree : ℤ) ≤
        4 * (B.den.natDegree : ℤ) + (alphaY (C A.eta) B.num B.den).natDegree := by
    exact_mod_cast (show 4 * (2 ^ j) * (a * e).derivative.natDegree ≤
        4 * B.den.natDegree + (alphaY (C A.eta) B.num B.den).natDegree by
      rwa [Nat.mul_assoc])
  exact (mul_le_mul_of_nonneg_left h (by positivity)).trans q

end NativeAlphaData

/-! ### Part 2: Local Integer Lemmas & `TerminalPointRows` Wrappers (`TS_A`, `G8`, `M6`) -/

def TerminalSiteKind.tsABonus6418 : TerminalSiteKind → ℤ
  | .three => -36
  | .one => 24
  | .zero => 33
  | _ => 0

def TerminalSiteKind.tsG8Bonus6418 : TerminalSiteKind → ℤ
  | .three => -20
  | .one => 18
  | .zero => 22
  | _ => 0

def TerminalSiteKind.lossM6Bonus6418 : TerminalSiteKind → ℤ
  | .three => -24
  | .one => 15
  | .zero => 23
  | _ => 0

private theorem hep_of_6418 (n : TerminalPointNumbers) :
    2 * n.halfPole - n.effectivePole = 0 ∨ 2 * n.halfPole - n.effectivePole = 1 := by
  dsimp only [TerminalPointNumbers.halfPole]; omega

private theorem hcr_of_6418 {k : TerminalSiteKind} {n : TerminalPointNumbers}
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

private theorem hsc_of_6418 {k : TerminalSiteKind} {n : TerminalPointNumbers}
    (data : TerminalPointRows k n) :
    (2 * n.effectivePole ≤ n.wronskianOrder ∧ n.shiftedLoss ≤ 2 * k.lowAllowance) ∨
    (n.wronskianOrder ≤ 2 * n.effectivePole ∧
      n.shiftedLoss ≤ 2 * n.effectivePole - n.wronskianOrder + 2 * k.lowAllowance) := by
  have h := data.shift_cap
  rcases le_total (2 * n.effectivePole) n.wronskianOrder with hle | hle
  · left; exact ⟨hle, by rw [max_eq_left (by omega)] at h; omega⟩
  · right; exact ⟨hle, by rw [max_eq_right (by omega)] at h; omega⟩

private theorem hpe_of_6418 {k : TerminalSiteKind} {n : TerminalPointNumbers}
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

private theorem hpb_of_6418 {k : TerminalSiteKind} {n : TerminalPointNumbers} :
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

private theorem horigY_of_6418 {k : TerminalSiteKind} {n : TerminalPointNumbers}
    (data : TerminalPointRows k n) (hk : k.isNode = 1) :
    (n.firstNumerator = 0 ∧ n.initialSource = 0) ∨ (1 ≤ n.firstNumerator ∧ n.initialSource = 1) := by
  have hy := data.originY hk
  have hg := data.first_numerator_nonneg
  by_cases h : 0 < n.firstNumerator
  · right; rw [if_pos h] at hy; exact ⟨by omega, hy⟩
  · left; rw [if_neg h] at hy; exact ⟨by omega, hy⟩


private theorem tsA6418_exterior_int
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

private theorem tsA6418_high_int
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

private theorem tsA6418_exception_int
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

private theorem tsA6418_three_int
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

private theorem tsA6418_one_int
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

private theorem tsA6418_zero_int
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

private theorem tsG86418_exterior_int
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
    8 * (g1 - R) ≤ 2 * k + 22 * x + 6 * zz + 3 * chg + (0) := by
  suffices hgoal : 8 * (g1 - R) - 2 * k - 22 * x - 6 * zz - 3 * chg ≤ (0) by linarith only [hgoal]
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
  · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
    · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
      linarith only [hDeq, hchg, hdl, hep0, hloss, hm, ho, hpeq, hsc2, hsf, hwp, hzz]
    · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
      linarith only [hDeq, hchg, hdl, he2_lo, hep0, hloss, hm, hpeq, hsc2, hsf, hwp, hzz]
    · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
      linarith only [hDeq, hchgLo, hdl, hep0, hg1, hloss, hm, ho, hpeq, hsc2, hsf, hwp, hzz]
    · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
      linarith only [hDeq, hH, hchgLo, hdl, hep0, hg1, hloss, hm, ho, hpeq, hsc2, hsf, hwp, hzz]
  · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
    · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
      rcases hpe with ⟨hp, hpl⟩ | hp
      · linarith only [hDeq, hchg, hdl, hep0, hloss, ho, hp, hpeq, hsc2, hsf, hwp, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · linarith only [hDeq, hcf, hchg, hdl, hep0, hg, hg1, hm, hmp, ho, hpb2, hsf, hwp, hzz]
        · linarith only [hDeq, hcf, hchg, hdl, hep0, hg, hg1, hh, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwp, hwr, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          linarith only [hDeq, hchg, hdl, hep0, hff, hg1, hh, ho, hp, hpb2, hpb_pos, hsf, hwp, hyy1, hzz]
    · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
      rcases hpe with ⟨hp, hpl⟩ | hp
      · linarith only [hDeq, hchg, hdl, he2_lo, hep0, hloss, hp, hpeq, hsc2, hsf, hwp, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · linarith only [hDeq, hcf, hchg, hdl, he2_lo, hep0, hg, hg1, hmp, hpb2, hsc1, hsf, hwp, hwr, hzz]
        · linarith only [hDeq, hcf, hchg, hdl, he2_lo, hep0, hff, hg, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hyy0, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          linarith only [hDeq, hcf, hchg, hdl, he2_lo, hep0, hg1, hh, hloss, hmp, hpb2, hpb_pos, hpeq, hsc2, hsf, hwp, hwr, hzz]
    · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
      rcases hpe with ⟨hp, hpl⟩ | hp
      · linarith only [hDeq, hchgLo, hdl, hep0, hg1, hloss, ho, hp, hpeq, hsc2, hsf, hwp, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          · omega
          · linarith only [hDeq, hH, hcf, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hmp, ho, hp, hpb1, hpb2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, hcf, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hmp, ho, hp, hpb1, hpb2, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          · omega
          · linarith only [hDeq, hH, hcf, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hmp, ho, hp, hpb2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, hcf, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hmp, ho, hp, hpb2, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          · linarith only [hDeq, hH, hcf, hchg, hcr1, hdl, hep0, hg1, hh, hloss, hmp, hpb2, hpb_pos, hpeq, hsc2, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, hchg, hcr1, hdl, hep0, hff, hg1, hh, ho, hp, hpb2, hpb_pos, hsf, hyd, hyy1, hzz]
          · linarith only [hDeq, hH, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, ho, hp, hpb2, hpb_pos, hsf, hyd, hyy1, hzz]
    · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
      rcases hpe with ⟨hp, hpl⟩ | hp
      · linarith only [hDeq, hH, hchgLo, hdl, hep0, hg1, hloss, ho, hp, hpeq, hsc2, hsf, hwp, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · linarith only [hDeq, hH, ha, hcf, hchgLo, hdl, hep0, hg1, hloss, hmcap, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
        · linarith only [hDeq, hH, hcf, hchgLo, hdl, hep0, hff, hg1, hh, hloss, hmcap, hmp, ho, hp, hpb2, hpeq, hsc2, hsf, hwr, hyy0, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          linarith only [hDeq, hH, hcf, hchgLo, hdl, hep0, hff, hg1, hh, hloss, hmp, ho, hp, hpb2, hpb_pos, hpeq, hsc2, hsf, hwr, hyy0, hzz]

private theorem tsG86418_high_int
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
    8 * (g1 - R) ≤ 2 * k + 22 * x + 6 * zz + 3 * chg + (0) := by
  suffices hgoal : 8 * (g1 - R) - 2 * k - 22 * x - 6 * zz - 3 * chg ≤ (0) by linarith only [hgoal]
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
  · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
    · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
      linarith only [hDeq, hSeq, ha, hchg, hloss, ho, hpeq, hres, hsc2, hsf, hwp, hzz]
    · have he2_lo : (0 : ℤ) ≤ e2 := by clear * - ho hsf hzz; omega
      linarith only [hDeq, hSeq, ha, hchgLo, he2_lo, hg1, hloss, hpeq, hres, hsc2, hsf, hwp, hzz]
    · have he2_lo : (0 : ℤ) ≤ e2 := by clear * - ho hsf hzz; omega
      linarith only [hDeq, hH, hSeq, ha, hchgLo, he2_lo, hg1, hloss, hpeq, hres, hsc2, hsf, hwp, hzz]
  · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
    · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
      rcases hpe with ⟨hp, hpl⟩ | hp
      · linarith only [hDeq, hSeq, ha, hchg, hep0, hg1, hm, ho, hpl, hres, hsf, hwp, hzz]
      · linarith only [hDeq, ha, hchg, hdl, hep0, hg1, hmcap, ho, hp, hsf, hwp, hzz]
    · have he2_lo : (0 : ℤ) ≤ e2 := by clear * - ho hsf hzz; omega
      rcases hpe with ⟨hp, hpl⟩ | hp
      · linarith only [hDeq, hchgLo, hdl, he2_lo, hep0, hg1, hloss, hp, hpeq, hsc2, hsf, hwp, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          · rcases horigY with ⟨hg0, hyy0'⟩ | ⟨hgpos, hyy1'⟩
            · omega
            · omega
          · linarith only [hDeq, hH, ha, hcf, hchg, hcr1, hcr2, hdl, he2_lo, hep0, hg1, hmp, hp, hpb2, hsf, hwr, hyd, hzd0, hzz]
          · linarith only [hDeq, hH, ha, hcf, hchg, hcr1, hcr2, hdl, he2_lo, hep0, hg1, hmp, hp, hpb2, hsf, hwr, hyd, hzd0, hzz]
        · linarith only [hDeq, hH, ha, hcf, hchgLo, hdl, he2_lo, hep0, hff, hg1, hloss, hmp, hp, hpb1, hpb2, hpeq, hsc2, hsf, hwr, hyy0, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          · linarith only [hDeq, hH, ha, hchg, hcr1, hdl, he2_lo, hep0, hff, hg1, hloss, hp, hpb2, hpb_pos, hpeq, hsc2, hsf, hwr, hyy0, hzd, hzz]
          · linarith only [hDeq, hH, ha, hchg, hcr1, hdl, he2_lo, hep0, hff, hg1, hp, hpb2, hpb_pos, hsf, hyd, hyy0, hzz]
          · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, he2_lo, hep0, hff, hg1, hp, hpb2, hpb_pos, hsf, hyd, hyy0, hzz]
    · have he2_lo : (0 : ℤ) ≤ e2 := by clear * - ho hsf hzz; omega
      rcases hpe with ⟨hp, hpl⟩ | hp
      · linarith only [hDeq, hH, hchgLo, hdl, he2_lo, hep0, hg1, hloss, hp, hpeq, hsc2, hsf, hwp, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · linarith only [hDeq, hH, ha, hcf, hchgLo, hdl, hep0, hg1, hloss, hmcap, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
        · linarith only [hDeq, hH, ha, hcf, hchgLo, hdl, he2_lo, hep0, hff, hg1, hloss, hmp, hp, hpb1, hpb2, hpeq, hsc2, hsf, hwr, hyy0, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          linarith only [hDeq, hH, ha, hcf, hchgLo, hdl, he2_lo, hep0, hff, hg1, hloss, hmp, hp, hpb2, hpb_pos, hpeq, hsc2, hsf, hwr, hyy0, hzz]

private theorem tsG86418_exception_int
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
    8 * (g1 - R) ≤ 2 * k + 22 * x + 6 * zz + 3 * chg + (0) := by
  suffices hgoal : 8 * (g1 - R) - 2 * k - 22 * x - 6 * zz - 3 * chg ≤ (0) by linarith only [hgoal]
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
  · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
    · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
      linarith only [hDeq, hchg, hdl, hep0, hloss, hm, ho, hpeq, hsc2, hsf, hwp, hzz]
    · have he2_lo : (0 : ℤ) ≤ e2 := by clear * - ho hsf hzz; omega
      linarith only [hDeq, hchgLo, hdl, he2_lo, hep0, hg1, hloss, hm, hpeq, hsc2, hsf, hwp, hzz]
    · have he2_lo : (0 : ℤ) ≤ e2 := by clear * - ho hsf hzz; omega
      linarith only [hDeq, hH, hchgLo, hdl, he2_lo, hep0, hg1, hloss, hm, hpeq, hsc2, hsf, hwp, hzz]
  · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
    · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
      rcases hpe with ⟨hp, hpl⟩ | hp
      · linarith only [hDeq, hchg, hdl, hep0, hloss, ho, hp, hpeq, hsc2, hsf, hwp, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · linarith only [hDeq, hSeq, ha, hcf, hchg, hg1, hloss, hmcap, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzz]
        · linarith only [hDeq, ha, hcf, hchg, hdl, hep0, hg1, hh, hloss, hmcap, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          linarith only [hDeq, ha, hcf, hchg, hdl, hep0, hg1, hh, hloss, hmp, hp, hpb2, hpb_pos, hpeq, hsc2, hsf, hwr, hzz]
    · have he2_lo : (0 : ℤ) ≤ e2 := by clear * - ho hsf hzz; omega
      rcases hpe with ⟨hp, hpl⟩ | hp
      · linarith only [hDeq, hchgLo, hdl, he2_lo, hep0, hg1, hloss, hp, hpeq, hsc2, hsf, hwp, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          · linarith only [hDeq, hH, ha, hcf, hchg, hcr1, hdl, hep0, hg1, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzd0, hzz]
          · linarith only [hDeq, hH, hcf, hchg, hcr1, hcr2, hdl, he2_lo, hep0, hff, hg1, hmp, hp, hpb1, hpb2, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, hcf, hchg, hcr1, hcr2, hdl, he2_lo, hep0, hff, hg1, hmp, hp, hpb1, hpb2, hwr, hyd, hyy1, hzd0, hzz]
        · linarith only [hDeq, hH, hSeq, hcf, hchgLo, hdl, he2_lo, hep0, hff, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hyy0, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          · linarith only [hDeq, hH, hcf, hchg, hcr1, hdl, hep0, hg1, hh, hloss, hmp, hpb2, hpb_pos, hpeq, hsc2, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, hchg, hcr1, hdl, he2_lo, hep0, hff, hg1, hh, hp, hpb2, hpb_pos, hsf, hyd, hyy1, hzz]
          · linarith only [hDeq, hH, hcf, hchg, hcr1, hcr2, hdl, he2_lo, hep0, hff, hg1, hh, hmp, hp, hpb2, hsf, hwr, hyd, hyy1, hzd0, hzz]
    · have he2_lo : (0 : ℤ) ≤ e2 := by clear * - ho hsf hzz; omega
      rcases hpe with ⟨hp, hpl⟩ | hp
      · linarith only [hDeq, hH, hchgLo, hdl, he2_lo, hep0, hg1, hloss, hp, hpeq, hsc2, hsf, hwp, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · linarith only [hDeq, hH, hSeq, ha, hcf, hchgLo, hg1, hloss, hmcap, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzz]
        · linarith only [hDeq, hH, hSeq, hcf, hchgLo, hdl, he2_lo, hep0, hff, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hyy0, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          linarith only [hDeq, hH, hcf, hchgLo, hdl, he2_lo, hep0, hff, hg1, hh, hloss, hmp, hp, hpb2, hpb_pos, hpeq, hsc2, hsf, hwr, hyy0, hzz]

private theorem tsG86418_three_int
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
    8 * (g1 - R) ≤ 2 * k + 22 * x + 6 * zz + 3 * chg + (-20) := by
  suffices hgoal : 8 * (g1 - R) - 2 * k - 22 * x - 6 * zz - 3 * chg ≤ (-20) by linarith only [hgoal]
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
  · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
    · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
      rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · have h_rd : (3 : ℤ) * (8 * (g1 - R) - 2 * k - 22 * x - 6 * zz - 3 * chg) ≤ (3 : ℤ) * (-20) + (2) := by linarith only [hDeq, hSeq, ha, hcf, hchg, hff, hg1, hh, hm, hmcap, hmp, hpb2, hres, hsf, hwp, hwr, hyy1, hzz]
          clear * - h_rd; omega
        · have h_rd : (3 : ℤ) * (8 * (g1 - R) - 2 * k - 22 * x - 6 * zz - 3 * chg) ≤ (3 : ℤ) * (-20) + (2) := by linarith only [hDeq, hSeq, ha, hcf, hchg, hep0, hff, hg1, hh, hm, hmp, hpb2, hres, hsf, hwp, hwr, hyy1, hzz]
          clear * - h_rd; omega
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          · linarith only [hDeq, hSeq, ha, hchg, hcr1, hep0, hg1, hh, hm, hpb2, hpb_pos, hpl, hres, hsf, hwr, hzd, hzz]
          · rcases horigY with ⟨hg0, hyy0'⟩ | ⟨hgpos, hyy1'⟩
            · linarith
            · omega
          · linarith only [hDeq, hSeq, ha, hchg, hcr2, hep0, hg1, hh, hm, hpb2, hpb_pos, hpl, hres, hsf, hwr, hzd, hzz]
      · linarith only [hDeq, hSeq, ha, hchg, hff, hg1, hh, hmcap, hp, hres, hsc1, hsf, hwp, hyy1, hzz]
    · have he2_lo : (0 : ℤ) ≤ e2 := by clear * - ho hsf hzz; omega
      rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          · rcases horigY with ⟨hg0, hyy0'⟩ | ⟨hgpos, hyy1'⟩
            · omega
            · linarith only [hDeq, hSeq, ha, hchg, hcr1, he2_lo, hgpos, hloss, hpeq, hres, hsc2, hsf, hzd, hzz]
          · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, hep1, hff, hg1, hpb1, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, hep1, hff, hg1, hpb1, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          · rcases horigY with ⟨hg0, hyy0'⟩ | ⟨hgpos, hyy1'⟩
            · linarith
            · linarith only [hDeq, hSeq, ha, hchg, hcr1, he2_lo, hgpos, hloss, hpeq, hres, hsc2, hsf, hzd, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchg, hcr1, hep0, hff, hg1, hh, hm, hpl, hres, hsf, hyd, hyy1, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchg, hcr1, hcr2, hff, hg1, hh, hloss, hpeq, hres, hsc2, hsf, hyd, hyy1, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          · linarith only [hDeq, hSeq, ha, hchg, hcr1, hep0, hh, hloss, hm, hpb2, hpb_pos, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchg, hcr1, hep0, hff, hg1, hh, hm, hpl, hres, hsf, hyd, hyy1, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchg, hcr1, hcr2, hff, hg1, hh, hloss, hpeq, hres, hsc2, hsf, hyd, hyy1, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · linarith only [hDeq, hH, hSeq, ha, hchgLo, hep1, hff, hg1, hloss, hm, hp, hpb1, hpeq, hres, hsc2, hsf, hwp, hyy1, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          · linarith only [hDeq, hH, hSeq, ha, hchg, hcr1, hg1, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hp, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hp, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          · linarith only [hDeq, hH, hSeq, ha, hchg, hcr1, hg1, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hp, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hp, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
    · have he2_lo : (0 : ℤ) ≤ e2 := by clear * - ho hsf hzz; omega
      linarith only [hDeq, hH, hSeq, ha, hchgLo, he2_lo, hg1, hloss, hpeq, hres, hsc2, hsf, hwp, hzz]
  · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
    · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
      rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · linarith only [hDeq, hSeq, ha, hcf, hchg, hff, hg1, hh, hmcap, hmp, hpb2, hres, hsc1, hsf, hwp, hwr, hyy1, hzz]
        · linarith only [hDeq, hSeq, ha, hcf, hchg, hep0, hff, hg1, hh, hmcap, hmp, hpb2, hres, hsc1, hsf, hwp, hwr, hyy1, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          have h_rd : (3 : ℤ) * (8 * (g1 - R) - 2 * k - 22 * x - 6 * zz - 3 * chg) ≤ (3 : ℤ) * (-20) + (2) := by linarith only [hDeq, hSeq, ha, hchg, hep0, hff, hg1, hh, hpb2, hpb_pos, hpl, hres, hsc1, hsf, hwp, hyy1, hzz]
          clear * - h_rd; omega
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · linarith only [hDeq, hSeq, ha, hcf, hchg, hg1, hmcap, hmp, hp, hpb2, hres, hsc1, hsf, hwr]
        · linarith only [hDeq, hSeq, ha, hcf, hchg, hep0, hg1, hh, hmcap, hmp, hp, hpb2, hres, hsc1, hsf, hwr]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          linarith only [hDeq, hSeq, ha, hcf, hchg, hep0, hff, hg1, hh, hmp, hp, hpb2, hpb_pos, hres, hsf, hwp, hwr, hyy1, hzz]
    · have he2_lo : (0 : ℤ) ≤ e2 := by clear * - ho hsf hzz; omega
      rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          · linarith only [hDeq, hSeq, ha, hchg, hcr1, hep0, hloss, hmcap, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, hep1, hff, hg1, hp, hpb1, hpl, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, hep1, hff, hg1, hp, hpb1, hpl, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          · linarith only [hDeq, hSeq, ha, hchg, hcr1, hep0, hloss, hmcap, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchg, hcr1, hcr2, hep0, hff, hg1, hh, hpl, hres, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchg, hcr1, hcr2, hep0, hff, hg1, hh, hpl, hres, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          · linarith only [hDeq, hSeq, ha, hchg, hcr1, hep0, hh, hloss, hp, hpb2, hpb_pos, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchg, hcr1, hcr2, hep0, hff, hg1, hh, hpl, hres, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchg, hcr1, hcr2, hep0, hff, hg1, hh, hpl, hres, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          · linarith only [hDeq, hH, hSeq, ha, hchg, hcr1, hg1, hloss, hmcap, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, ha, hchg, hcr1, hdl, he2_lo, hep0, hg1, hmcap, hp, hyd, hzz]
          · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, he2_lo, hep0, hg1, hmcap, hp, hyd, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          · linarith only [hDeq, hH, hSeq, ha, hchg, hcr1, hg1, hloss, hmcap, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, ha, hchg, hcr1, hdl, hep0, hff, hg1, hh, hmcap, hp, hsf, hyd, hyy1, hzz]
          · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hmcap, hp, hsf, hyd, hyy1, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          · linarith only [hDeq, hH, hSeq, ha, hchg, hcr1, hep0, hg1, hh, hloss, hp, hpb2, hpb_pos, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, ha, hchg, hcr1, hdl, hep0, hff, hg1, hh, hp, hpb2, hpb_pos, hsf, hyd, hyy1, hzz]
          · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hp, hpb2, hpb_pos, hsf, hyd, hyy1, hzz]
    · have he2_lo : (0 : ℤ) ≤ e2 := by clear * - ho hsf hzz; omega
      rcases hpe with ⟨hp, hpl⟩ | hp
      · linarith only [hDeq, hH, hchgLo, hdl, he2_lo, hep0, hg1, hloss, hp, hpeq, hsc2, hsf, hwp, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · linarith only [hDeq, hH, hSeq, ha, hcf, hchgLo, hg1, hloss, hmcap, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzz]
        · linarith only [hDeq, hH, hSeq, ha, hcf, hchgLo, hdl, hep0, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          linarith only [hDeq, hH, hSeq, ha, hcf, hchgLo, hdl, hep0, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzz]

private theorem tsG86418_one_int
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
    8 * (g1 - R) ≤ 2 * k + 22 * x + 6 * zz + 3 * chg + (18) := by
  suffices hgoal : 8 * (g1 - R) - 2 * k - 22 * x - 6 * zz - 3 * chg ≤ (18) by linarith only [hgoal]
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
  · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
    · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
      linarith only [hDeq, hSeq, hchg, he2_lo, hff, hh, hloss, hpeq, hres, hsc2, hsf, hwp, hyy1, hzz]
    · have he2_lo : (-1 : ℤ) ≤ e2 := by clear * - ho hsf hzz; omega
      linarith only [hDeq, hP, hSeq, hcf, hchgLo, hff, hg1, hh, hloss, ho, hpeq, hres, hsc2, hsf, hyy1, hzz]
    · have he2_lo : (-1 : ℤ) ≤ e2 := by clear * - ho hsf hzz; omega
      linarith only [hDeq, hH, hP, hSeq, hcf, hchgLo, hff, hg1, hh, hloss, ho, hpeq, hres, hsc2, hsf, hyy1, hzz]
  · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
    · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
      rcases hpe with ⟨hp, hpl⟩ | hp
      · linarith only [hDeq, hchg, hdl, he2_lo, hep0, hloss, hp, hpeq, hsc2, hsf, hwp, hzz]
      · linarith only [hDeq, hchg, hdl, he2_lo, hep0, hff, hg1, hh, hmcap, hp, hsf, hwp, hyy1, hzz]
    · have he2_lo : (-1 : ℤ) ≤ e2 := by clear * - ho hsf hzz; omega
      rcases hpe with ⟨hp, hpl⟩ | hp
      · linarith only [hDeq, hP, hcf, hchgLo, hdl, hep0, hg1, hloss, ho, hp, hpeq, hsc2, hsf, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          · rcases horigY with ⟨hg0, hyy0'⟩ | ⟨hgpos, hyy1'⟩
            · omega
            · omega
          · linarith only [hDeq, hH, ha, hchg, hcr1, hdl, hep0, hff, hg1, hh, hmcap, hp, hsf, hyd, hyy1, hzz]
          · linarith only [hDeq, hH, ha, hcf, hchg, hcr1, hcr2, hdl, hff, hg1, hh, hmp, hpb1, hpb2, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          · rcases horigY with ⟨hg0, hyy0'⟩ | ⟨hgpos, hyy1'⟩
            · linarith only [hDeq, hH, hcf, hchg, hcr1, hdl, hep0, hff, hg0, hg1, hloss, hmp, hp, hpb1, hpb2, hpeq, hsc2, hwr, hyy0, hzd0, hzz]
            · omega
          · linarith only [hDeq, hH, ha, hchg, hcr1, hdl, hep0, hff, hg1, hh, hmcap, hp, hsf, hyd, hyy1, hzz]
          · linarith only [hDeq, hH, ha, hcf, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hmp, hp, hpb2, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          · linarith only [hDeq, hH, hcf, hchg, hcr1, hdl, hep0, hg1, hh, hloss, hmp, hpb2, hpb_pos, hpeq, hsc2, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, ha, hchg, hcr1, hdl, hep0, hff, hg1, hh, hp, hpb2, hpb_pos, hsf, hyd, hyy1, hzz]
          · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hp, hpb2, hpb_pos, hsf, hyd, hyy1, hzz]
    · have he2_lo : (-1 : ℤ) ≤ e2 := by clear * - ho hsf hzz; omega
      rcases hpe with ⟨hp, hpl⟩ | hp
      · linarith only [hDeq, hH, hP, hcf, hchgLo, hdl, hep0, hg1, hloss, ho, hp, hpeq, hsc2, hsf, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · linarith only [hDeq, hH, hSeq, ha, hcf, hchgLo, hg1, hloss, hmcap, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzz]
        · linarith only [hDeq, hH, hSeq, ha, hcf, hchgLo, hdl, hep0, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          linarith only [hDeq, hH, ha, hcf, hchgLo, hdl, hep0, hg1, hh, hloss, hmp, hp, hpb2, hpb_pos, hpeq, hsc2, hsf, hwr, hzz]

private theorem tsG86418_zero_int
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
    8 * (g1 - R) ≤ 2 * k + 22 * x + 6 * zz + 3 * chg + (22) := by
  suffices hgoal : 8 * (g1 - R) - 2 * k - 22 * x - 6 * zz - 3 * chg ≤ (22) by linarith only [hgoal]
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
  · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
    · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
      linarith only [hDeq, hchg, hdl, he2_lo, hep0, hloss, hm, hpeq, hsc2, hsf, hwp, hzz]
    · have he2_lo : (-1 : ℤ) ≤ e2 := by clear * - ho hsf hzz; omega
      linarith only [hDeq, hP, hSeq, hcf, hchgLo, hff, hg1, hh, hloss, ho, hpeq, hres, hsc2, hsf, hyy1, hzz]
    · have he2_lo : (-1 : ℤ) ≤ e2 := by clear * - ho hsf hzz; omega
      linarith only [hDeq, hH, hP, hSeq, hcf, hchgLo, hff, hg1, hh, hloss, ho, hpeq, hres, hsc2, hsf, hyy1, hzz]
  · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
    · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
      rcases hpe with ⟨hp, hpl⟩ | hp
      · linarith only [hDeq, hchg, hdl, he2_lo, hep0, hloss, hp, hpeq, hsc2, hsf, hwp, hzz]
      · linarith only [hDeq, hchg, hdl, he2_lo, hep0, hff, hg1, hh, hmcap, hp, hsf, hwp, hyy1, hzz]
    · have he2_lo : (-1 : ℤ) ≤ e2 := by clear * - ho hsf hzz; omega
      rcases hpe with ⟨hp, hpl⟩ | hp
      · linarith only [hDeq, hP, hcf, hchgLo, hdl, hep0, hg1, hloss, ho, hp, hpeq, hsc2, hsf, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · linarith only [hDeq, hH, hSeq, ha, hcf, hchgLo, hg1, hloss, hmcap, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzz]
        · linarith only [hDeq, hH, hSeq, ha, hcf, hchgLo, hdl, hep0, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          · linarith only [hDeq, hH, hcf, hchg, hcr1, hdl, hep0, hg1, hh, hloss, hmp, hpb2, hpb_pos, hpeq, hsc2, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, ha, hchg, hcr1, hdl, hep0, hff, hg1, hh, hp, hpb2, hpb_pos, hsf, hyd, hyy1, hzz]
          · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hp, hpb2, hpb_pos, hsf, hyd, hyy1, hzz]
    · have he2_lo : (-1 : ℤ) ≤ e2 := by clear * - ho hsf hzz; omega
      rcases hpe with ⟨hp, hpl⟩ | hp
      · linarith only [hDeq, hH, hP, hcf, hchgLo, hdl, hep0, hg1, hloss, ho, hp, hpeq, hsc2, hsf, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · linarith only [hDeq, hH, hSeq, ha, hcf, hchgLo, hg1, hloss, hmcap, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzz]
        · linarith only [hDeq, hH, hSeq, ha, hcf, hchgLo, hdl, hep0, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          linarith only [hDeq, hH, ha, hcf, hchgLo, hdl, hep0, hg1, hh, hloss, hmp, hp, hpb2, hpb_pos, hpeq, hsc2, hsf, hwr, hzz]

private theorem lossM66418_exterior_int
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
    (hrg : 16 * az ≤ 5 * H ∨ 6 * H ≤ 16 * az) :
    9 * (g1 - R) ≤ 2 * k + 26 * x + 8 * zz + 2 * chg + (0) := by
  suffices hgoal : 9 * (g1 - R) - 2 * k - 26 * x - 8 * zz - 2 * chg ≤ (0) by linarith only [hgoal]
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
  · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
    · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
      linarith only [hDeq, hchg, hdl, hep0, hloss, hm, ho, hpeq, hsc2, hsf, hwp, hzz]
    · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
      linarith only [hDeq, hchg, hdl, he2_lo, hep0, hloss, hm, hpeq, hsc2, hsf, hwp, hzz]
    · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
      linarith only [hDeq, hchg, hdl, hep0, hloss, hm, ho, hpeq, hsc2, hsf, hwp, hzz]
    · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
      linarith only [hDeq, hH, hchgLo, hdl, hep0, hg1, hloss, hm, ho, hpeq, hsc2, hsf, hwp, hzz]
  · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
    · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
      rcases hpe with ⟨hp, hpl⟩ | hp
      · have h_rd : (2 : ℤ) * (9 * (g1 - R) - 2 * k - 26 * x - 8 * zz - 2 * chg) ≤ (2 : ℤ) * (0) + (1) := by linarith only [hDeq, hchg, hdl, hep0, hff, hg1, hh, hloss, ho, hp, hpeq, hpl, hsc2, hsf, hwp, hyy1, hzz]
        clear * - h_rd; omega
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · linarith only [hDeq, hcf, hchg, hdl, hep0, hg1, hloss, hmcap, hmp, ho, hpb2, hpeq, hsc2, hsf, hwp, hwr, hzz]
        · linarith only [hDeq, hcf, hchg, hdl, hep0, hg1, hh, hloss, hmcap, hmp, ho, hpb2, hpeq, hsc2, hsf, hwp, hwr, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          have h_rd : (2 : ℤ) * (9 * (g1 - R) - 2 * k - 26 * x - 8 * zz - 2 * chg) ≤ (2 : ℤ) * (0) + (1) := by linarith only [hDeq, hcf, hchg, hdl, hep0, hff, hg1, hh, hmp, ho, hp, hpb2, hpb_pos, hsf, hwp, hwr, hyy1, hzz]
          clear * - h_rd; omega
    · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
      rcases hpe with ⟨hp, hpl⟩ | hp
      · linarith only [hDeq, hchg, hdl, he2_lo, hep0, hff, hg1, hh, hloss, hp, hpeq, hpl, hsc2, hsf, hwp, hyy1, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · linarith only [hDeq, hcf, hchg, hdl, he2_lo, hep0, hg, hg1, hmp, hpb2, hsc1, hsf, hwp, hwr, hzz]
        · linarith only [hDeq, hcf, hchg, hdl, he2_lo, hep0, hff, hg, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hyy0, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          linarith only [hDeq, hcf, hchg, hdl, he2_lo, hep0, hff, hg1, hh, hloss, hmp, hp, hpb2, hpb_pos, hpeq, hsc2, hsf, hwr, hyy0, hzz]
    · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
      rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · have h_rd : (2 : ℤ) * (9 * (g1 - R) - 2 * k - 26 * x - 8 * zz - 2 * chg) ≤ (2 : ℤ) * (0) + (1) := by linarith only [hDeq, ha, hchg, hdl, hep0, hff, hloss, ho, hp, hpb1, hpeq, hsc2, hsf, hwp, hyy1, hzz]
          clear * - h_rd; omega
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          · linarith only [hDeq, hchg, hcr1, hdl, hep0, hg, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, ho, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, ho, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          · linarith only [hDeq, hchg, hcr1, hdl, hep0, hh, hloss, hp, hpb2, hpb_pos, hpeq, hsc2, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, ho, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, ho, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          · rcases hrg with hrg | hrg
            · linarith only [hDeq, hSeq, hVeq, ha, hchg, hcr1, hdeq, hdl, hep0, hg1, hloss, hp, hpeq, hratio, hrg, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hSeq, hVeq, hcf, hchg, hcr1, hdeq, hg1, hloss, hmcap, hmp, hpb2, hpeq, hratio, hrg, hsc2, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, hcf, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hmp, ho, hp, hpb1, hpb2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, hcf, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hmp, ho, hp, hpb1, hpb2, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          · rcases hrg with hrg | hrg
            · linarith only [hDeq, hSeq, hVeq, ha, hchg, hcr1, hdeq, hdl, hep0, hg1, hloss, hp, hpeq, hratio, hrg, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hSeq, hVeq, hcf, hchg, hcr1, hdeq, hep0, hg1, hh, hloss, hmcap, hmp, hpb2, hpeq, hratio, hrg, hsc2, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, hcf, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hmp, ho, hp, hpb2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, hcf, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hmp, ho, hp, hpb2, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          · rcases hrg with hrg | hrg
            · linarith only [hDeq, hSeq, hVeq, ha, hchg, hcr1, hdeq, hdl, hep0, hg1, hloss, hp, hpeq, hratio, hrg, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hSeq, hVeq, hcf, hchg, hcr1, hdeq, hep0, hg1, hh, hloss, hmp, hpb2, hpb_pos, hpeq, hratio, hrg, hsc2, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, hcf, hchg, hcr1, hdl, hep0, hff, hg1, hh, hmp, ho, hp, hpb2, hpb_pos, hsf, hwr, hyd, hyy1, hzz]
          · linarith only [hDeq, hH, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, ho, hp, hpb2, hpb_pos, hsf, hwr, hyd, hyy1, hzd, hzz]
    · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
      rcases hpe with ⟨hp, hpl⟩ | hp
      · linarith only [hDeq, hH, hchgLo, hdl, hep0, hff, hg1, hh, hloss, ho, hp, hpeq, hpl, hsc2, hsf, hwp, hyy1, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · linarith only [hDeq, hH, ha, hcf, hchgLo, hdl, hep0, hg1, hloss, hmcap, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
        · linarith only [hDeq, hH, hcf, hchgLo, hdl, hep0, hff, hg1, hh, hloss, hmcap, hmp, ho, hp, hpb2, hpeq, hsc2, hsf, hwr, hyy0, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          linarith only [hDeq, hH, hcf, hchgLo, hdl, hep0, hff, hg1, hh, hloss, hmp, ho, hp, hpb2, hpb_pos, hpeq, hsc2, hsf, hwr, hyy0, hzz]

private theorem lossM66418_high_int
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
    (hrg : 16 * az ≤ 5 * H ∨ 6 * H ≤ 16 * az) :
    9 * (g1 - R) ≤ 2 * k + 26 * x + 8 * zz + 2 * chg + (0) := by
  suffices hgoal : 9 * (g1 - R) - 2 * k - 26 * x - 8 * zz - 2 * chg ≤ (0) by linarith only [hgoal]
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
  · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
    · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
      linarith only [hDeq, hSeq, ha, hchg, hloss, ho, hpeq, hres, hsc2, hsf, hwp, hzz]
    · have he2_lo : (0 : ℤ) ≤ e2 := by clear * - ho hsf hzz; omega
      linarith only [hDeq, hSeq, ha, hchg, he2_lo, hloss, hpeq, hres, hsc2, hsf, hwp, hzz]
    · have he2_lo : (0 : ℤ) ≤ e2 := by clear * - ho hsf hzz; omega
      linarith only [hDeq, hH, hSeq, ha, hchgLo, he2_lo, hg1, hloss, hpeq, hres, hsc2, hsf, hwp, hzz]
  · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
    · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
      rcases hpe with ⟨hp, hpl⟩ | hp
      · linarith only [hDeq, hSeq, ha, hchg, hep0, hg1, hm, ho, hpl, hres, hsf, hwp, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · linarith only [hDeq, ha, hcf, hchg, hdl, hep0, hg1, hmcap, hmp, ho, hp, hpb2, hsf, hwp, hwr, hzz]
        · linarith only [hDeq, ha, hcf, hchg, hdl, hep0, hff, hg1, hmcap, hmp, ho, hp, hpb2, hsf, hwp, hwr, hyy0, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          linarith only [hDeq, ha, hcf, hchg, hdl, hep0, hff, hg1, hmp, ho, hp, hpb2, hpb_pos, hsf, hwp, hwr, hyy0, hzz]
    · have he2_lo : (0 : ℤ) ≤ e2 := by clear * - ho hsf hzz; omega
      rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · linarith only [hDeq, ha, hchg, hdl, he2_lo, hep0, hff, hloss, hp, hpb1, hpeq, hsc2, hsf, hwp, hyy1, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          · linarith only [hDeq, ha, hchg, hcr1, hdl, he2_lo, hep0, hff, hloss, hp, hpb1, hpeq, hsc2, hsf, hwr, hyy0, hzd, hzz]
          · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, he2_lo, hep0, hg1, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
          · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, he2_lo, hep0, hg1, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          · linarith only [hDeq, ha, hchg, hcr1, hdl, he2_lo, hep0, hff, hloss, hp, hpb2, hpb_pos, hpeq, hsc2, hsf, hwr, hyy0, hzd, hzz]
          · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, he2_lo, hep0, hg1, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
          · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, he2_lo, hep0, hg1, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          · rcases horigY with ⟨hg0, hyy0'⟩ | ⟨hgpos, hyy1'⟩
            · rcases hrg with hrg | hrg
              · omega
              · linarith only [hDeq, hSeq, hVeq, ha, hcf, hchg, hcr1, hdeq, hg1, hloss, hmp, hp, hpb2, hpeq, hratio, hrg, hsc2, hsf, hwr, hzd0, hzz]
            · rcases hrg with hrg | hrg
              · omega
              · linarith only [hDeq, hSeq, hVeq, ha, hcf, hchg, hcr1, hdeq, hg1, hloss, hmp, hp, hpb2, hpeq, hratio, hrg, hsc2, hsf, hwr, hzd0, hzz]
          · linarith only [hDeq, hH, ha, hcf, hchg, hcr1, hcr2, hdl, he2_lo, hep0, hg1, hmp, hp, hpb2, hsf, hwr, hyd, hzd0, hzz]
          · linarith only [hDeq, hH, ha, hcf, hchg, hcr1, hcr2, hdl, he2_lo, hep0, hg1, hmp, hp, hpb2, hsf, hwr, hyd, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          · rcases horigY with ⟨hg0, hyy0'⟩ | ⟨hgpos, hyy1'⟩
            · linarith
            · rcases hrg with hrg | hrg
              · omega
              · linarith only [hDeq, hSeq, hVeq, ha, hchg, hcr1, hdeq, he2_lo, hep0, hff, hg1, hloss, hp, hpb1, hpeq, hratio, hrg, hsc2, hsf, hwr, hyy1', hzd, hzz]
          · linarith only [hDeq, hH, ha, hcf, hchg, hcr1, hdl, he2_lo, hep0, hff, hg1, hmp, hp, hpb1, hpb2, hsf, hwr, hyd, hyy0, hzz]
          · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, he2_lo, hep0, hff, hg1, hp, hpb1, hsf, hwr, hyd, hyy0, hzd, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          · rcases horigY with ⟨hg0, hyy0'⟩ | ⟨hgpos, hyy1'⟩
            · linarith
            · rcases hrg with hrg | hrg
              · omega
              · linarith only [hDeq, hSeq, hVeq, ha, hchg, hcr1, hdeq, he2_lo, hep0, hff, hg1, hloss, hp, hpb2, hpb_pos, hpeq, hratio, hrg, hsc2, hsf, hwr, hyy1', hzd, hzz]
          · linarith only [hDeq, hH, ha, hcf, hchg, hcr1, hdl, he2_lo, hep0, hff, hg1, hmp, hp, hpb2, hpb_pos, hsf, hwr, hyd, hyy0, hzz]
          · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, he2_lo, hep0, hff, hg1, hp, hpb2, hpb_pos, hsf, hwr, hyd, hyy0, hzd, hzz]
    · have he2_lo : (0 : ℤ) ≤ e2 := by clear * - ho hsf hzz; omega
      rcases hpe with ⟨hp, hpl⟩ | hp
      · linarith only [hDeq, hH, ha, hchgLo, hdl, he2_lo, hep0, hg1, hloss, hp, hpeq, hpl, hsc2, hsf, hwp, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · linarith only [hDeq, hH, ha, hcf, hchgLo, hdl, hep0, hg1, hloss, hmcap, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
        · linarith only [hDeq, hH, ha, hcf, hchgLo, hdl, he2_lo, hep0, hff, hg1, hloss, hmp, hp, hpb1, hpb2, hpeq, hsc2, hsf, hwr, hyy0, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          linarith only [hDeq, hH, ha, hcf, hchgLo, hdl, he2_lo, hep0, hff, hg1, hloss, hmp, hp, hpb2, hpb_pos, hpeq, hsc2, hsf, hwr, hyy0, hzz]

private theorem lossM66418_exception_int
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
    (hrg : 16 * az ≤ 5 * H ∨ 6 * H ≤ 16 * az) :
    9 * (g1 - R) ≤ 2 * k + 26 * x + 8 * zz + 2 * chg + (0) := by
  suffices hgoal : 9 * (g1 - R) - 2 * k - 26 * x - 8 * zz - 2 * chg ≤ (0) by linarith only [hgoal]
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
  · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
    · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
      linarith only [hDeq, hchg, hdl, hep0, hloss, hm, ho, hpeq, hsc2, hsf, hwp, hzz]
    · have he2_lo : (0 : ℤ) ≤ e2 := by clear * - ho hsf hzz; omega
      linarith only [hDeq, hchg, hdl, he2_lo, hep0, hloss, hm, hpeq, hsc2, hsf, hwp, hzz]
    · have he2_lo : (0 : ℤ) ≤ e2 := by clear * - ho hsf hzz; omega
      linarith only [hDeq, hH, hchgLo, hdl, he2_lo, hep0, hg1, hloss, hm, hpeq, hsc2, hsf, hwp, hzz]
  · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
    · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
      rcases hpe with ⟨hp, hpl⟩ | hp
      · have h_rd : (2 : ℤ) * (9 * (g1 - R) - 2 * k - 26 * x - 8 * zz - 2 * chg) ≤ (2 : ℤ) * (0) + (1) := by linarith only [hDeq, hchg, hdl, hep0, hff, hg1, hh, hloss, ho, hp, hpeq, hpl, hsc2, hsf, hwp, hyy1, hzz]
        clear * - h_rd; omega
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · linarith only [hDeq, hSeq, ha, hcf, hchg, hg1, hloss, hmcap, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzz]
        · linarith only [hDeq, ha, hcf, hchg, hdl, hep0, hg1, hh, hloss, hmcap, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          have h_rd : (2 : ℤ) * (9 * (g1 - R) - 2 * k - 26 * x - 8 * zz - 2 * chg) ≤ (2 : ℤ) * (0) + (1) := by linarith only [hDeq, ha, hcf, hchg, hdl, hep0, hff, hg1, hh, hmp, hp, hpb2, hpb_pos, hsf, hwp, hwr, hyy1, hzz]
          clear * - h_rd; omega
    · have he2_lo : (0 : ℤ) ≤ e2 := by clear * - ho hsf hzz; omega
      rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · linarith only [hDeq, ha, hchg, hdl, he2_lo, hep0, hff, hloss, hp, hpb1, hpeq, hsc2, hsf, hwp, hyy1, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          · linarith only [hDeq, hchg, hcr1, hdl, he2_lo, hep0, hg, hloss, hp, hpeq, hsc2, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, hchg, hcr1, hcr2, hdl, he2_lo, hep0, hff, hg1, hh, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, hchg, hcr1, hcr2, hdl, he2_lo, hep0, hff, hg1, hh, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          · linarith only [hDeq, hchg, hcr1, hdl, hep0, hh, hloss, hp, hpb2, hpb_pos, hpeq, hsc2, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, hchg, hcr1, hcr2, hdl, he2_lo, hep0, hff, hg1, hh, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, hchg, hcr1, hcr2, hdl, he2_lo, hep0, hff, hg1, hh, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          · rcases horigY with ⟨hg0, hyy0'⟩ | ⟨hgpos, hyy1'⟩
            · rcases hrg with hrg | hrg
              · linarith only [hDeq, hSeq, hVeq, ha, hchg, hcr1, hdeq, hdl, hep0, hg1, hloss, hp, hpeq, hratio, hrg, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hVeq, ha, hcf, hchg, hcr1, hdeq, hg1, hloss, hmp, hp, hpb2, hpeq, hratio, hrg, hsc2, hsf, hwr, hzd0, hzz]
            · rcases hrg with hrg | hrg
              · linarith only [hDeq, hSeq, hVeq, ha, hchg, hcr1, hdeq, hdl, hep0, hg1, hloss, hp, hpeq, hratio, hrg, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hVeq, ha, hcf, hchg, hcr1, hdeq, hg1, hloss, hmp, hp, hpb2, hpeq, hratio, hrg, hsc2, hsf, hwr, hzd0, hzz]
          · linarith only [hDeq, hH, hcf, hchg, hcr1, hcr2, hdl, he2_lo, hep0, hff, hg1, hmp, hp, hpb1, hpb2, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, hcf, hchg, hcr1, hcr2, hdl, he2_lo, hep0, hff, hg1, hmp, hp, hpb1, hpb2, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          · rcases horigY with ⟨hg0, hyy0'⟩ | ⟨hgpos, hyy1'⟩
            · linarith only [hDeq, hH, hcf, hchg, hcr1, hdl, hep0, hff, hg0, hg1, hloss, hmp, hp, hpb1, hpb2, hpeq, hsc2, hwr, hyy0, hzd0, hzz]
            · rcases hrg with hrg | hrg
              · linarith only [hDeq, hSeq, hVeq, ha, hchg, hcr1, hdeq, hdl, hep0, hg1, hloss, hp, hpeq, hratio, hrg, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hVeq, hcf, hchg, hcr1, hdeq, he2_lo, hep0, hff, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hratio, hrg, hsc2, hsf, hwr, hyy1', hzd0, hzz]
          · linarith only [hDeq, hH, hcf, hchg, hcr1, hcr2, hdl, he2_lo, hep0, hff, hg1, hh, hmp, hp, hpb2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, hcf, hchg, hcr1, hcr2, hdl, he2_lo, hep0, hff, hg1, hh, hmp, hp, hpb2, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          · rcases horigY with ⟨hg0, hyy0'⟩ | ⟨hgpos, hyy1'⟩
            · linarith only [hDeq, hH, hcf, hchg, hcr1, hdl, hep0, hff, hg0, hg1, hloss, hmp, hp, hpb2, hpb_pos, hpeq, hsc2, hwr, hyy0, hzd0, hzz]
            · rcases hrg with hrg | hrg
              · linarith only [hDeq, hSeq, hVeq, ha, hchg, hcr1, hdeq, hdl, hep0, hg1, hloss, hp, hpeq, hratio, hrg, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hVeq, hcf, hchg, hcr1, hdeq, he2_lo, hep0, hff, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hratio, hrg, hsc2, hsf, hwr, hyy1', hzd0, hzz]
          · linarith only [hDeq, hH, hcf, hchg, hcr1, hdl, he2_lo, hep0, hff, hg1, hh, hmp, hp, hpb2, hpb_pos, hsf, hwr, hyd, hyy1, hzz]
          · linarith only [hDeq, hH, hcf, hchg, hcr1, hcr2, hdl, he2_lo, hep0, hff, hg1, hh, hmp, hp, hpb2, hsf, hwr, hyd, hyy1, hzd0, hzz]
    · have he2_lo : (0 : ℤ) ≤ e2 := by clear * - ho hsf hzz; omega
      rcases hpe with ⟨hp, hpl⟩ | hp
      · linarith only [hDeq, hH, hchgLo, hdl, he2_lo, hep0, hff, hg1, hh, hloss, hp, hpeq, hpl, hsc2, hsf, hwp, hyy1, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · linarith only [hDeq, hH, hSeq, ha, hcf, hchgLo, hg1, hloss, hmcap, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzz]
        · linarith only [hDeq, hH, hSeq, hcf, hchgLo, hdl, he2_lo, hep0, hff, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hyy0, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          linarith only [hDeq, hH, hcf, hchgLo, hdl, he2_lo, hep0, hff, hg1, hh, hloss, hmp, hp, hpb2, hpb_pos, hpeq, hsc2, hsf, hwr, hyy0, hzz]

private theorem lossM66418_three_int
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
    (chg H az : ℤ) (hH : 16 ≤ H) (hchg : 0 ≤ chg) (hchgLo : g1 - H ≤ chg)
    (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz)
    (hg1c : (g1 = 0 ∧ zz = 0) ∨ (g1 = H ∧ zd = 0 ∧ zz = 1) ∨ (2 * H ≤ g1 ∧ zd = 0 ∧ zz = 1))
    (hrg : 16 * az ≤ 5 * H ∨ 6 * H ≤ 16 * az) :
    9 * (g1 - R) ≤ 2 * k + 26 * x + 8 * zz + 2 * chg + (-24) := by
  suffices hgoal : 9 * (g1 - R) - 2 * k - 26 * x - 8 * zz - 2 * chg ≤ (-24) by linarith only [hgoal]
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
  · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
    · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
      rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          · linarith only [hDeq, hSeq, ha, hchg, hcr1, hep0, hg1, hm, hmcap, hpl, hres, hsf, hwr, hzd, hzz]
          · rcases horigY with ⟨hg0, hyy0'⟩ | ⟨hgpos, hyy1'⟩
            · linarith only [hDeq, hSeq, ha, hchg, hep0, hg0, hg1, hm, hmcap, hpl, hres, hsf, hwp, hwr, hzz]
            · linarith only [hDeq, hSeq, ha, hcf, hchg, hff, hg1, hgpos, hh, hmp, hpb2, hres, hsf, hwp, hyy1, hzz]
          · linarith only [hDeq, hSeq, ha, hchg, hcr2, hep0, hg1, hm, hmcap, hpl, hres, hsf, hwr, hzd, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          · linarith only [hDeq, hSeq, ha, hchg, hcr1, hep0, hg1, hm, hmcap, hpl, hres, hsf, hwr, hzd, hzz]
          · rcases horigY with ⟨hg0, hyy0'⟩ | ⟨hgpos, hyy1'⟩
            · linarith
            · rcases hrg with hrg | hrg
              · omega
              · omega
          · linarith only [hDeq, hSeq, ha, hchg, hcr2, hep0, hg1, hm, hmcap, hpl, hres, hsf, hwr, hzd, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          · linarith only [hDeq, hSeq, ha, hchg, hcr1, hep0, hg1, hh, hm, hpb2, hpb_pos, hpl, hres, hsf, hwr, hzd, hzz]
          · rcases horigY with ⟨hg0, hyy0'⟩ | ⟨hgpos, hyy1'⟩
            · linarith
            · rcases hrg with hrg | hrg
              · omega
              · omega
          · linarith only [hDeq, hSeq, ha, hchg, hcr2, hep0, hg1, hh, hm, hpb2, hpb_pos, hpl, hres, hsf, hwr, hzd, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · have h_rd : (5 : ℤ) * (9 * (g1 - R) - 2 * k - 26 * x - 8 * zz - 2 * chg) ≤ (5 : ℤ) * (-24) + (4) := by linarith only [hDeq, hSeq, ha, hcf, hchg, hff, hg1, hh, hmcap, hmp, hp, hpb2, hres, hsf, hwp, hwr, hyy1, hzz]
          clear * - h_rd; omega
        · have h_rd : (5 : ℤ) * (9 * (g1 - R) - 2 * k - 26 * x - 8 * zz - 2 * chg) ≤ (5 : ℤ) * (-24) + (4) := by linarith only [hDeq, hSeq, ha, hcf, hchg, hep0, hff, hg1, hh, hmcap, hmp, hp, hpb2, hres, hsf, hwp, hwr, hyy1, hzz]
          clear * - h_rd; omega
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          linarith only [hDeq, hSeq, ha, hchg, hep0, hff, hg1, hh, hp, hpb2, hpb_pos, hres, hsc1, hsf, hwp, hyy1, hzz]
    · have he2_lo : (0 : ℤ) ≤ e2 := by clear * - ho hsf hzz; omega
      rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          · rcases horigY with ⟨hg0, hyy0'⟩ | ⟨hgpos, hyy1'⟩
            · rcases hrg with hrg | hrg
              · omega
              · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr1, hdeq, hloss, hm, hmcap, hpeq, hratio, hrg, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hSeq, ha, hchg, hcr1, he2_lo, hgpos, hloss, hpeq, hres, hsc2, hsf, hzd, hzz]
          · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, hep1, hff, hg1, hpb1, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, hep1, hff, hg1, hpb1, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          · rcases horigY with ⟨hg0, hyy0'⟩ | ⟨hgpos, hyy1'⟩
            · linarith
            · linarith only [hDeq, hSeq, ha, hchg, hcr1, he2_lo, hgpos, hloss, hpeq, hres, hsc2, hsf, hzd, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchg, hcr1, hep0, hff, hg1, hh, hm, hpl, hres, hsf, hyd, hyy1, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchg, hcr1, hcr2, hff, hg1, hh, hloss, hpeq, hres, hsc2, hsf, hyd, hyy1, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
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
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          · linarith only [hDeq, hH, hSeq, ha, hchg, hcr1, hg1, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hp, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hp, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
    · have he2_lo : (0 : ℤ) ≤ e2 := by clear * - ho hsf hzz; omega
      linarith only [hDeq, hH, hSeq, ha, hchgLo, he2_lo, hg1, hloss, hpeq, hres, hsc2, hsf, hwp, hzz]
  · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
    · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
      rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · have h_rd : (2 : ℤ) * (9 * (g1 - R) - 2 * k - 26 * x - 8 * zz - 2 * chg) ≤ (2 : ℤ) * (-24) + (1) := by linarith only [hDeq, hSeq, ha, hcf, hchg, hff, hg1, hh, hmcap, hmp, hpb2, hres, hsc1, hsf, hwp, hwr, hyy1, hzz]
          clear * - h_rd; omega
        · have h_rd : (2 : ℤ) * (9 * (g1 - R) - 2 * k - 26 * x - 8 * zz - 2 * chg) ≤ (2 : ℤ) * (-24) + (1) := by linarith only [hDeq, hSeq, ha, hcf, hchg, hep0, hff, hg1, hh, hmcap, hmp, hpb2, hres, hsc1, hsf, hwp, hwr, hyy1, hzz]
          clear * - h_rd; omega
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          · linarith only [hDeq, hSeq, ha, hchg, hcr1, hep0, hg1, hh, hpb2, hpb_pos, hpl, hres, hsc1, hsf, hwr, hzd, hzz]
          · rcases horigY with ⟨hg0, hyy0'⟩ | ⟨hgpos, hyy1'⟩
            · linarith
            · rcases hrg with hrg | hrg
              · omega
              · omega
          · linarith only [hDeq, hSeq, ha, hchg, hcr2, hep0, hg1, hh, hpb2, hpb_pos, hpl, hres, hsc1, hsf, hwr, hzd, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · linarith only [hDeq, hSeq, ha, hcf, hchg, hg1, hmcap, hmp, hp, hpb2, hres, hsc1, hsf, hwr, hzz]
        · linarith only [hDeq, hSeq, ha, hcf, hchg, hep0, hg1, hh, hmcap, hmp, hp, hpb2, hres, hsc1, hsf, hwr, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          have h_rd : (5 : ℤ) * (9 * (g1 - R) - 2 * k - 26 * x - 8 * zz - 2 * chg) ≤ (5 : ℤ) * (-24) + (4) := by linarith only [hDeq, hSeq, ha, hcf, hchg, hep0, hff, hg1, hh, hmp, hp, hpb2, hpb_pos, hres, hsf, hwp, hwr, hyy1, hzz]
          clear * - h_rd; omega
    · have he2_lo : (0 : ℤ) ≤ e2 := by clear * - ho hsf hzz; omega
      rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          · linarith only [hDeq, hSeq, ha, hchg, hcr1, hep0, hloss, hmcap, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, hep1, hff, hg1, hp, hpb1, hpl, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, hep1, hff, hg1, hp, hpb1, hpl, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          · linarith only [hDeq, hSeq, ha, hchg, hcr1, hep0, hloss, hmcap, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          · linarith only [hDeq, hSeq, ha, hchg, hcr1, hep0, hh, hloss, hp, hpb2, hpb_pos, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          · rcases horigY with ⟨hg0, hyy0'⟩ | ⟨hgpos, hyy1'⟩
            · rcases hrg with hrg | hrg
              · linarith only [hDeq, hSeq, hVeq, ha, hchg, hcr1, hdeq, hg1, hloss, hp, hpeq, hratio, hres, hrg, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hVeq, ha, hchg, hcr1, hdeq, hg1, hloss, hmcap, hp, hpeq, hratio, hrg, hsc2, hsf, hwr, hzd, hzz]
            · rcases hrg with hrg | hrg
              · linarith only [hDeq, hSeq, hVeq, ha, hchg, hcr1, hdeq, hg1, hloss, hp, hpeq, hratio, hres, hrg, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hVeq, ha, hchg, hcr1, hdeq, hg1, hloss, hmcap, hp, hpeq, hratio, hrg, hsc2, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, ha, hcf, hchg, hcr1, hdl, he2_lo, hep0, hg1, hmcap, hmp, hp, hpb2, hsf, hwr, hyd, hzz]
          · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, he2_lo, hep0, hg1, hmcap, hp, hsf, hwr, hyd, hzd, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          · rcases horigY with ⟨hg0, hyy0'⟩ | ⟨hgpos, hyy1'⟩
            · linarith
            · rcases hrg with hrg | hrg
              · linarith only [hDeq, hSeq, hVeq, ha, hchg, hcr1, hdeq, hg1, hloss, hp, hpeq, hratio, hres, hrg, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hVeq, ha, hchg, hcr1, hdeq, hg1, hloss, hmcap, hp, hpeq, hratio, hrg, hsc2, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, ha, hcf, hchg, hcr1, hdl, hep0, hff, hg1, hh, hmcap, hmp, hp, hpb2, hsf, hwr, hyd, hyy1, hzz]
          · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hmcap, hp, hsf, hwr, hyd, hyy1, hzd, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          · rcases horigY with ⟨hg0, hyy0'⟩ | ⟨hgpos, hyy1'⟩
            · linarith
            · rcases hrg with hrg | hrg
              · linarith only [hDeq, hSeq, hVeq, ha, hchg, hcr1, hdeq, hg1, hloss, hp, hpeq, hratio, hres, hrg, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hVeq, ha, hchg, hcr1, hdeq, he2_lo, hep0, hff, hg1, hloss, hp, hpb2, hpb_pos, hpeq, hratio, hrg, hsc2, hsf, hwr, hyy1', hzd, hzz]
          · linarith only [hDeq, hH, ha, hcf, hchg, hcr1, hdl, hep0, hff, hg1, hh, hmp, hp, hpb2, hpb_pos, hsf, hwr, hyd, hyy1, hzz]
          · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hp, hpb2, hpb_pos, hsf, hwr, hyd, hyy1, hzd, hzz]
    · have he2_lo : (0 : ℤ) ≤ e2 := by clear * - ho hsf hzz; omega
      rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · linarith only [hDeq, hH, hSeq, ha, hchgLo, he2_lo, hep0, hff, hg1, hloss, hp, hpb1, hpeq, hres, hsc2, hsf, hwp, hyy1, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          · linarith only [hDeq, hH, hSeq, ha, hchgLo, hcr1, hep0, hg1, hloss, hmcap, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          · linarith only [hDeq, hH, hSeq, ha, hchgLo, hcr1, hep0, hg1, hh, hloss, hp, hpb2, hpb_pos, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · linarith only [hDeq, hH, hSeq, ha, hcf, hchgLo, hg1, hloss, hmcap, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzz]
        · have h_rd : (2 : ℤ) * (9 * (g1 - R) - 2 * k - 26 * x - 8 * zz - 2 * chg) ≤ (2 : ℤ) * (-24) + (1) := by linarith only [hDeq, hH, hSeq, ha, hcf, hchgLo, hdl, hep0, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzz]
          clear * - h_rd; omega
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          · linarith only [hDeq, hH, hSeq, ha, hchgLo, hcr1, hep0, hg1, hh, hloss, hp, hpb2, hpb_pos, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, ha, hcf, hchgLo, hcr1, hdl, hep0, hff, hg1, hh, hmp, hp, hpb2, hpb_pos, hsf, hwr, hyd, hyy1, hzz]
          · linarith only [hDeq, hH, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hp, hpb2, hpb_pos, hsf, hwr, hyd, hyy1, hzd, hzz]

private theorem lossM66418_one_tail (b c d e f h : ℤ)
    (he : 0 ≤ e) (hrg : 16 * f ≤ 5 * d)
    (h1 : 0 ≤ c - 4 * f + 2 * h)
    (h2 : -1 ≤ b - c - d + 4 * f - h)
    (h3 : -4 ≤ 9 * b + 5 * c - d - 4 * f - h) :
    -14 ≤ 34 * b + 13 * c + 2 * e - 36 * f := by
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

private theorem lossM66418_one_int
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
    (chg H az : ℤ) (hH : 16 ≤ H) (hchg : 0 ≤ chg) (hchgLo : g1 - H ≤ chg)
    (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz)
    (hg1c : (g1 = 0 ∧ zz = 0) ∨ (g1 = H ∧ zd = 0 ∧ zz = 1) ∨ (2 * H ≤ g1 ∧ zd = 0 ∧ zz = 1))
    (hrg : 16 * az ≤ 5 * H ∨ 6 * H ≤ 16 * az) :
    9 * (g1 - R) ≤ 2 * k + 26 * x + 8 * zz + 2 * chg + (15) := by
  suffices hgoal : 9 * (g1 - R) - 2 * k - 26 * x - 8 * zz - 2 * chg ≤ (15) by linarith only [hgoal]
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
  · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
    · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
      linarith only [hDeq, hSeq, hchg, he2_lo, hff, hh, hloss, hpeq, hres, hsc2, hsf, hwp, hyy1, hzz]
    · have he2_lo : (-1 : ℤ) ≤ e2 := by clear * - ho hsf hzz; omega
      rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          · rcases horigY with ⟨hg0, hyy0'⟩ | ⟨hgpos, hyy1'⟩
            · linarith only [hDeq, hP, hSeq, hcf, hchg, hcr1, hdl, hff, hg0, hloss, hpb1, hpeq, hres, hsc2, hsf, hwr, hyy0', hzd0, hzz]
            · linarith only [hDeq, ha, hchg, hcr1, hdl, hep1, hff, hgpos, hloss, hp, hpb1, hpeq, hsc2, hsf, hwr, hyy1, hzd, hzz]
          · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, hep1, hff, hg1, hpb1, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, hep1, hff, hg1, hpb1, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          · rcases horigY with ⟨hg0, hyy0'⟩ | ⟨hgpos, hyy1'⟩
            · linarith only [hDeq, hP, hSeq, hcf, hchg, hcr1, hff, hg0, hh, hloss, hpeq, hres, hsc2, hsf, hyy0', hzd0, hzz]
            · linarith only [hDeq, hSeq, hchg, hcr1, hff, hgpos, hh, hloss, ho, hpeq, hres, hsc2, hsf, hyy1, hzd, hzz]
          · linarith only [hDeq, hH, hSeq, hchg, hcr1, hep0, hff, hg1, hh, hm, ho, hpl, hres, hsf, hyd, hyy1, hzz]
          · linarith only [hDeq, hH, hSeq, hchg, hcr1, hcr2, hep0, hff, hg1, hh, hm, ho, hpl, hres, hsf, hyd, hyy1, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          · linarith only [hDeq, hchg, hcr1, hdl, hep0, hh, hloss, hm, hpb2, hpb_pos, hpeq, hsc2, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, hSeq, hchg, hcr1, hep0, hff, hg1, hh, hm, ho, hpl, hres, hsf, hyd, hyy1, hzz]
          · linarith only [hDeq, hH, hSeq, hchg, hcr1, hcr2, hep0, hff, hg1, hh, hm, ho, hpl, hres, hsf, hyd, hyy1, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · linarith only [hDeq, hH, hSeq, ha, hchg, hep1, hff, hg1, hloss, hm, hp, hpb1, hpeq, hres, hsc2, hsf, hwp, hyy1, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          · linarith only [hDeq, hH, hSeq, ha, hchg, hcr1, hg1, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hp, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hp, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          · linarith only [hDeq, hH, hSeq, ha, hchg, hcr1, hg1, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hp, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hp, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
    · have he2_lo : (-1 : ℤ) ≤ e2 := by clear * - ho hsf hzz; omega
      linarith only [hDeq, hH, hP, hSeq, hcf, hchgLo, hff, hg1, hh, hloss, ho, hpeq, hres, hsc2, hsf, hyy1, hzz]
  · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
    · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
      rcases hpe with ⟨hp, hpl⟩ | hp
      · linarith only [hDeq, hchg, hdl, he2_lo, hep0, hff, hg1, hh, hloss, hp, hpeq, hpl, hsc2, hsf, hwp, hyy1, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · linarith only [hDeq, hSeq, hcf, hchg, he2_lo, hg1, hloss, hmcap, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwp, hwr, hzz]
        · linarith only [hDeq, hSeq, hcf, hchg, he2_lo, hep0, hg1, hh, hloss, hmcap, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwp, hwr, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          linarith only [hDeq, hcf, hchg, hdl, he2_lo, hep0, hff, hg1, hh, hmp, hp, hpb2, hpb_pos, hsf, hwp, hwr, hyy1, hzz]
    · have he2_lo : (-1 : ℤ) ≤ e2 := by clear * - ho hsf hzz; omega
      rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          · rcases horigY with ⟨hg0, hyy0'⟩ | ⟨hgpos, hyy1'⟩
            · linarith only [hDeq, hP, hcf, hchg, hcr1, hdl, hep0, hg0, hloss, hp, hpeq, hsc2, hsf, hwr, hzd0, hzz]
            · linarith only [hDeq, hSeq, ha, hchg, hcr1, hep0, hff, hgpos, hloss, hp, hpb1, hpeq, hres, hsc2, hsf, hwr, hyy1, hzd, hzz]
          · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, hep1, hff, hg1, hp, hpb1, hpl, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, hep1, hff, hg1, hp, hpb1, hpl, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          · rcases horigY with ⟨hg0, hyy0'⟩ | ⟨hgpos, hyy1'⟩
            · linarith only [hDeq, hP, hcf, hchg, hcr1, hdl, hep0, hg0, hloss, hp, hpeq, hsc2, hsf, hwr, hzd0, hzz]
            · linarith only [hDeq, hSeq, hchg, hcr1, hep0, hff, hgpos, hh, hloss, ho, hp, hpeq, hres, hsc2, hsf, hwr, hyy1, hzd, hzz]
          · linarith only [hDeq, hH, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, ho, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, ho, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          · linarith only [hDeq, hchg, hcr1, hdl, hep0, hh, hloss, hp, hpb2, hpb_pos, hpeq, hsc2, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, ho, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, ho, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          · rcases horigY with ⟨hg0, hyy0'⟩ | ⟨hgpos, hyy1'⟩
            · rcases hrg with hrg | hrg
              · rcases hep with hep | hep
                · have htail := lossM66418_one_tail x Vv H chg az ep hchg hrg
                    (by linarith only [hDeq, hSeq, hVeq, ha, hchgLo, hcr1, hdeq, hep, hg1, hloss, hp, hpeq, hratio, hres, hsc2, hsf, hwr, hzd0, hzz])
                    (by linarith only [hDeq, hSeq, hVeq, ha, hchgLo, hcr1, hdeq, hep, hg1, hloss, hp, hpeq, hratio, hres, hsc2, hsf, hwr, hzd0, hzz])
                    (by linarith only [hDeq, hSeq, hVeq, ha, hchgLo, hcr1, hdeq, hep, hg1, hloss, hp, hpeq, hratio, hres, hsc2, hsf, hwr, hzd0, hzz])
                  linarith only [hDeq, hSeq, hVeq, ha, hchgLo, hcr1, hdeq, hep, hg1, hloss, hp, hpeq, hratio, hres, hsc2, hsf, hwr, hzd0, hzz, htail]
                · clear * - hDeq hSeq hVeq ha hchgLo hdeq hdl hep hg1 hloss hp hpeq hratio hres hrg hsc2 hsf hzd0 hzz; omega
              · linarith only [hDeq, hSeq, hVeq, hcf, hchg, hcr1, hdeq, hg1, hloss, hmcap, hmp, hpb2, hpeq, hratio, hrg, hsc2, hsf, hwr, hzd, hzz]
            · rcases hrg with hrg | hrg
              · rcases hep with hep | hep
                · have htail := lossM66418_one_tail x Vv H chg az ep hchg hrg
                    (by linarith only [hDeq, hSeq, hVeq, ha, hchgLo, hcr1, hdeq, hep, hg1, hloss, hp, hpeq, hratio, hres, hsc2, hsf, hwr, hzd0, hzz])
                    (by linarith only [hDeq, hSeq, hVeq, ha, hchgLo, hcr1, hdeq, hep, hg1, hloss, hp, hpeq, hratio, hres, hsc2, hsf, hwr, hzd0, hzz])
                    (by linarith only [hDeq, hSeq, hVeq, ha, hchgLo, hcr1, hdeq, hep, hg1, hloss, hp, hpeq, hratio, hres, hsc2, hsf, hwr, hzd0, hzz])
                  linarith only [hDeq, hSeq, hVeq, ha, hchgLo, hcr1, hdeq, hep, hg1, hloss, hp, hpeq, hratio, hres, hsc2, hsf, hwr, hzd0, hzz, htail]
                · clear * - hDeq hSeq hVeq ha hchgLo hdeq hdl hep hg1 hloss hp hpeq hratio hres hrg hsc2 hsf hzd0 hzz; omega
              · linarith only [hDeq, hSeq, hVeq, hcf, hchg, hcr1, hdeq, hg1, hloss, hmcap, hmp, hpb2, hpeq, hratio, hrg, hsc2, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, ha, hcf, hchg, hcr1, hdl, hep0, hff, hg1, hh, hmcap, hmp, hp, hpb2, hsf, hwr, hyd, hyy1, hzz]
          · linarith only [hDeq, hH, ha, hcf, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hmp, hp, hpb2, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          · rcases horigY with ⟨hg0, hyy0'⟩ | ⟨hgpos, hyy1'⟩
            · linarith only [hDeq, hH, hcf, hchg, hcr1, hdl, hep0, hff, hg0, hg1, hloss, hmp, hp, hpb1, hpb2, hpeq, hsc2, hwr, hyy0, hzd0, hzz]
            · rcases hrg with hrg | hrg
              · rcases hep with hep | hep
                · have htail := lossM66418_one_tail x Vv H chg az ep hchg hrg
                    (by linarith only [hDeq, hSeq, hVeq, ha, hchgLo, hcr1, hdeq, hep, hg1, hloss, hp, hpeq, hratio, hres, hsc2, hsf, hwr, hzd0, hzz])
                    (by linarith only [hDeq, hSeq, hVeq, ha, hchgLo, hcr1, hdeq, hep, hg1, hloss, hp, hpeq, hratio, hres, hsc2, hsf, hwr, hzd0, hzz])
                    (by linarith only [hDeq, hSeq, hVeq, ha, hchgLo, hcr1, hdeq, hep, hg1, hloss, hp, hpeq, hratio, hres, hsc2, hsf, hwr, hzd0, hzz])
                  linarith only [hDeq, hSeq, hVeq, ha, hchgLo, hcr1, hdeq, hep, hg1, hloss, hp, hpeq, hratio, hres, hsc2, hsf, hwr, hzd0, hzz, htail]
                · clear * - hDeq hSeq hVeq ha hchgLo hdeq hdl hep hg1 hloss hp hpeq hratio hres hrg hsc2 hsf hzd0 hzz; omega
              · linarith only [hDeq, hSeq, hVeq, hcf, hchg, hcr1, hdeq, hep0, hg1, hh, hloss, hmcap, hmp, hpb2, hpeq, hratio, hrg, hsc2, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, ha, hcf, hchg, hcr1, hdl, hep0, hff, hg1, hh, hmcap, hmp, hp, hpb2, hsf, hwr, hyd, hyy1, hzz]
          · linarith only [hDeq, hH, ha, hcf, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hmp, hp, hpb2, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          · rcases horigY with ⟨hg0, hyy0'⟩ | ⟨hgpos, hyy1'⟩
            · linarith only [hDeq, hH, hcf, hchg, hcr1, hdl, hep0, hff, hg0, hg1, hloss, hmp, hp, hpb2, hpb_pos, hpeq, hsc2, hwr, hyy0, hzd0, hzz]
            · rcases hrg with hrg | hrg
              · rcases hep with hep | hep
                · have htail := lossM66418_one_tail x Vv H chg az ep hchg hrg
                    (by linarith only [hDeq, hSeq, hVeq, ha, hchgLo, hcr1, hdeq, hep, hg1, hloss, hp, hpeq, hratio, hres, hsc2, hsf, hwr, hzd0, hzz])
                    (by linarith only [hDeq, hSeq, hVeq, ha, hchgLo, hcr1, hdeq, hep, hg1, hloss, hp, hpeq, hratio, hres, hsc2, hsf, hwr, hzd0, hzz])
                    (by linarith only [hDeq, hSeq, hVeq, ha, hchgLo, hcr1, hdeq, hep, hg1, hloss, hp, hpeq, hratio, hres, hsc2, hsf, hwr, hzd0, hzz])
                  linarith only [hDeq, hSeq, hVeq, ha, hchgLo, hcr1, hdeq, hep, hg1, hloss, hp, hpeq, hratio, hres, hsc2, hsf, hwr, hzd0, hzz, htail]
                · clear * - hDeq hSeq hVeq ha hchgLo hdeq hdl hep hg1 hloss hp hpeq hratio hres hrg hsc2 hsf hzd0 hzz; omega
              · linarith only [hDeq, hSeq, hVeq, hcf, hchg, hcr1, hdeq, hep0, hg1, hh, hloss, hmp, hpb2, hpb_pos, hpeq, hratio, hrg, hsc2, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, ha, hcf, hchg, hcr1, hdl, hep0, hff, hg1, hh, hmp, hp, hpb2, hpb_pos, hsf, hwr, hyd, hyy1, hzz]
          · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hp, hpb2, hpb_pos, hsf, hwr, hyd, hyy1, hzd, hzz]
    · have he2_lo : (-1 : ℤ) ≤ e2 := by clear * - ho hsf hzz; omega
      rcases hpe with ⟨hp, hpl⟩ | hp
      · linarith only [hDeq, hH, hP, hcf, hchgLo, hdl, hep0, hff, hg1, hh, hloss, ho, hp, hpeq, hpl, hsc2, hsf, hyy1, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · linarith only [hDeq, hH, hSeq, ha, hcf, hchgLo, hg1, hloss, hmcap, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzz]
        · linarith only [hDeq, hH, hSeq, ha, hcf, hchgLo, hdl, hep0, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          linarith only [hDeq, hH, ha, hcf, hchgLo, hdl, hep0, hg1, hh, hloss, hmp, hp, hpb2, hpb_pos, hpeq, hsc2, hsf, hwr, hzz]

private theorem lossM66418_zero_int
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
    (chg H az : ℤ) (hH : 16 ≤ H) (hchg : 0 ≤ chg) (hchgLo : g1 - H ≤ chg)
    (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz)
    (hg1c : (g1 = 0 ∧ zz = 0) ∨ (g1 = H ∧ zd = 0 ∧ zz = 1) ∨ (2 * H ≤ g1 ∧ zd = 0 ∧ zz = 1))
    (hrg : 16 * az ≤ 5 * H ∨ 6 * H ≤ 16 * az) :
    9 * (g1 - R) ≤ 2 * k + 26 * x + 8 * zz + 2 * chg + (23) := by
  suffices hgoal : 9 * (g1 - R) - 2 * k - 26 * x - 8 * zz - 2 * chg ≤ (23) by linarith only [hgoal]
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
  · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
    · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
      linarith only [hDeq, hchg, hdl, he2_lo, hep0, hloss, hm, hpeq, hsc2, hsf, hwp, hzz]
    · have he2_lo : (-1 : ℤ) ≤ e2 := by clear * - ho hsf hzz; omega
      linarith only [hDeq, hP, hSeq, hcf, hchg, hff, hh, hloss, ho, hpeq, hres, hsc2, hsf, hyy1, hzz]
    · have he2_lo : (-1 : ℤ) ≤ e2 := by clear * - ho hsf hzz; omega
      linarith only [hDeq, hH, hP, hSeq, hcf, hchgLo, hff, hg1, hh, hloss, ho, hpeq, hres, hsc2, hsf, hyy1, hzz]
  · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
    · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
      rcases hpe with ⟨hp, hpl⟩ | hp
      · linarith only [hDeq, hchg, hdl, he2_lo, hep0, hff, hg1, hh, hloss, hp, hpeq, hpl, hsc2, hsf, hwp, hyy1, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · linarith only [hDeq, hcf, hchg, hdl, he2_lo, hep0, hg1, hloss, hmcap, hmp, hpb2, hpeq, hsc2, hsf, hwp, hwr, hzz]
        · linarith only [hDeq, hcf, hchg, hdl, he2_lo, hep0, hg1, hh, hloss, hmcap, hmp, hpb2, hpeq, hsc2, hsf, hwp, hwr, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          linarith only [hDeq, hcf, hchg, hdl, he2_lo, hep0, hff, hg1, hh, hmp, hp, hpb2, hpb_pos, hsf, hwp, hwr, hyy1, hzz]
    · have he2_lo : (-1 : ℤ) ≤ e2 := by clear * - ho hsf hzz; omega
      rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · linarith only [hDeq, hP, hSeq, ha, hcf, hchg, hep0, hff, hh, hloss, hp, hpb1, hpeq, hres, hsc2, hsf, hyy1, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          · linarith only [hDeq, hP, hSeq, hcf, hchg, hcr1, hep0, hff, hh, hloss, ho, hp, hpeq, hres, hsc2, hsf, hwr, hyy1, hzd, hzz]
          · linarith only [hDeq, hH, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, ho, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, ho, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          · linarith only [hDeq, hchg, hcr1, hdl, hep0, hh, hloss, hp, hpb2, hpb_pos, hpeq, hsc2, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, ho, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, ho, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          · rcases horigY with ⟨hg0, hyy0'⟩ | ⟨hgpos, hyy1'⟩
            · rcases hrg with hrg | hrg
              · linarith only [hDeq, hSeq, hVeq, ha, hchg, hcr1, hdeq, hg1, hloss, hp, hpeq, hratio, hres, hrg, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hVeq, hcf, hchg, hcr1, hdeq, hg1, hloss, hmcap, hmp, hpb2, hpeq, hratio, hrg, hsc2, hsf, hwr, hzd, hzz]
            · rcases hrg with hrg | hrg
              · linarith only [hDeq, hSeq, hVeq, ha, hchg, hcr1, hdeq, hg1, hloss, hp, hpeq, hratio, hres, hrg, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hVeq, hcf, hchg, hcr1, hdeq, hg1, hloss, hmcap, hmp, hpb2, hpeq, hratio, hrg, hsc2, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, ha, hcf, hchg, hcr1, hdl, hep0, hff, hg1, hh, hmcap, hmp, hp, hpb2, hsf, hwr, hyd, hyy1, hzz]
          · linarith only [hDeq, hH, ha, hcf, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hmp, hp, hpb2, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          · rcases horigY with ⟨hg0, hyy0'⟩ | ⟨hgpos, hyy1'⟩
            · linarith only [hDeq, hH, hcf, hchg, hcr1, hdl, hep0, hff, hg0, hg1, hloss, hmp, hp, hpb1, hpb2, hpeq, hsc2, hwr, hyy0, hzd0, hzz]
            · rcases hrg with hrg | hrg
              · linarith only [hDeq, hSeq, hVeq, ha, hchg, hcr1, hdeq, hg1, hloss, hp, hpeq, hratio, hres, hrg, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hVeq, hcf, hchg, hcr1, hdeq, hep0, hg1, hh, hloss, hmcap, hmp, hpb2, hpeq, hratio, hrg, hsc2, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, ha, hcf, hchg, hcr1, hdl, hep0, hff, hg1, hh, hmcap, hmp, hp, hpb2, hsf, hwr, hyd, hyy1, hzz]
          · linarith only [hDeq, hH, ha, hcf, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hmp, hp, hpb2, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          · rcases horigY with ⟨hg0, hyy0'⟩ | ⟨hgpos, hyy1'⟩
            · linarith only [hDeq, hH, hcf, hchg, hcr1, hdl, hep0, hff, hg0, hg1, hloss, hmp, hp, hpb2, hpb_pos, hpeq, hsc2, hwr, hyy0, hzd0, hzz]
            · rcases hrg with hrg | hrg
              · linarith only [hDeq, hSeq, hVeq, ha, hchg, hcr1, hdeq, hg1, hloss, hp, hpeq, hratio, hres, hrg, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hVeq, hcf, hchg, hcr1, hdeq, hep0, hg1, hh, hloss, hmp, hpb2, hpb_pos, hpeq, hratio, hrg, hsc2, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, ha, hcf, hchg, hcr1, hdl, hep0, hff, hg1, hh, hmp, hp, hpb2, hpb_pos, hsf, hwr, hyd, hyy1, hzz]
          · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hp, hpb2, hpb_pos, hsf, hwr, hyd, hyy1, hzd, hzz]
    · have he2_lo : (-1 : ℤ) ≤ e2 := by clear * - ho hsf hzz; omega
      rcases hpe with ⟨hp, hpl⟩ | hp
      · linarith only [hDeq, hH, hP, hcf, hchgLo, hdl, hep0, hff, hg1, hh, hloss, ho, hp, hpeq, hpl, hsc2, hsf, hyy1, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · linarith only [hDeq, hH, hSeq, ha, hcf, hchgLo, hg1, hloss, hmcap, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzz]
        · linarith only [hDeq, hH, hSeq, ha, hcf, hchgLo, hdl, hep0, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          linarith only [hDeq, hH, ha, hcf, hchgLo, hdl, hep0, hg1, hh, hloss, hmp, hp, hpb2, hpb_pos, hpeq, hsc2, hsf, hwr, hzz]

theorem TerminalPointRows.tsA_6418 {k : TerminalSiteKind} {n : TerminalPointNumbers}
    (data : TerminalPointRows k n) (charge : ℤ)
    (chargeNonnegative : 0 ≤ charge) (chargeLower : n.secondNumerator - 8 ≤ charge)
    (g1ZeroOrH : n.secondNumerator ≤ 0 ∨ 8 ≤ n.secondNumerator)
    (g1HOr2H : n.secondNumerator ≤ 8 ∨ 16 ≤ n.secondNumerator) :
    6 * (n.shiftedLoss - n.determinant) ≤ 9 * n.terminalDenominator + 2 * charge + 3 * n.finalSource + k.tsABonus6418 := by
  have hsc := hsc_of_6418 data
  have hpe := hpe_of_6418 data
  have hpb := hpb_of_6418 (k := k) (n := n)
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
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.tsABonus6418, mul_zero, add_zero, sub_zero] at hsc hpe hpb ⊢
    have hgoal := tsA6418_exterior_int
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
      (hep_of_6418 n) (by simpa [TerminalSiteKind.lowAllowance] using data.determinant_lower)
      hsc hpe (by simpa [TerminalSiteKind.lowAllowance] using data.middle_plane) hpb
      data.cross_formula (hcr_of_6418 data)
      data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
      charge 8 rfl chargeNonnegative chargeLower (hg1_ext rfl)
    linarith only [hgoal]
  | high =>
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.tsABonus6418, mul_zero, add_zero, sub_zero] at hsc hpe hpb ⊢
    have hgoal := tsA6418_high_int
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
      (hep_of_6418 n) (by simpa [TerminalSiteKind.lowAllowance] using data.determinant_lower)
      hsc hpe (by simpa [TerminalSiteKind.lowAllowance] using data.middle_plane) hpb
      data.cross_formula (hcr_of_6418 data)
      data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
      (by have := data.high_resultant rfl (Or.inl rfl); omega) (horigY_of_6418 data rfl) charge 8 rfl chargeNonnegative chargeLower (hg1_node rfl)
    linarith only [hgoal]
  | exception =>
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.tsABonus6418, mul_zero, add_zero, sub_zero] at hsc hpe hpb ⊢
    have hgoal := tsA6418_exception_int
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
      (hep_of_6418 n) (by simpa [TerminalSiteKind.lowAllowance] using data.determinant_lower)
      hsc hpe (by simpa [TerminalSiteKind.lowAllowance] using data.middle_plane) hpb
      data.cross_formula (hcr_of_6418 data)
      data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
      (by have := data.high_resultant rfl (Or.inr (Or.inl rfl)); omega) (horigY_of_6418 data rfl) charge 8 rfl chargeNonnegative chargeLower (hg1_node rfl)
    linarith only [hgoal]
  | three =>
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.tsABonus6418, mul_zero, add_zero, sub_zero] at hsc hpe hpb ⊢
    have hgoal := tsA6418_three_int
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
      (hep_of_6418 n) (by simpa [TerminalSiteKind.lowAllowance] using data.determinant_lower)
      hsc hpe (by simpa [TerminalSiteKind.lowAllowance] using data.middle_plane) hpb
      data.cross_formula (hcr_of_6418 data)
      data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
      (by have := data.three_resultant rfl; omega) (horigY_of_6418 data rfl) charge 8 rfl chargeNonnegative chargeLower (hg1_node rfl)
    linarith only [hgoal]
  | one =>
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.tsABonus6418, mul_one] at hsc hpe hpb ⊢
    have hgoal := tsA6418_one_int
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
      (hep_of_6418 n) (by simpa [TerminalSiteKind.lowAllowance] using data.determinant_lower)
      hsc hpe (by simpa [TerminalSiteKind.lowAllowance] using data.middle_plane) hpb
      data.cross_formula (hcr_of_6418 data)
      data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
      (by have := data.one_resultant rfl; omega) (horigY_of_6418 data rfl) charge 8 rfl chargeNonnegative chargeLower (hg1_node rfl)
    linarith only [hgoal]
  | zero =>
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.tsABonus6418, mul_one] at hsc hpe hpb ⊢
    have hgoal := tsA6418_zero_int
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
      (hep_of_6418 n) (by simpa [TerminalSiteKind.lowAllowance] using data.determinant_lower)
      hsc hpe (by simpa [TerminalSiteKind.lowAllowance] using data.middle_plane) hpb
      data.cross_formula (hcr_of_6418 data)
      data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
      (by have := data.zero_resultant rfl; omega) (horigY_of_6418 data rfl) charge 8 rfl chargeNonnegative chargeLower (hg1_node rfl)
    linarith only [hgoal]

theorem TerminalPointRows.tsG8_6418 {k : TerminalSiteKind} {n : TerminalPointNumbers}
    (data : TerminalPointRows k n) (charge : ℤ)
    (chargeNonnegative : 0 ≤ charge) (chargeLower : n.secondNumerator - 8 ≤ charge)
    (g1ZeroOrH : n.secondNumerator ≤ 0 ∨ 8 ≤ n.secondNumerator)
    (g1HOr2H : n.secondNumerator ≤ 8 ∨ 16 ≤ n.secondNumerator) :
    8 * (n.secondNumerator - n.firstDirection) ≤ 2 * n.determinant + 22 * n.terminalDenominator + 6 * n.finalSource + 3 * charge + k.tsG8Bonus6418 := by
  have hsc := hsc_of_6418 data
  have hpe := hpe_of_6418 data
  have hpb := hpb_of_6418 (k := k) (n := n)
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
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.tsG8Bonus6418, mul_zero, add_zero, sub_zero] at hsc hpe hpb ⊢
    have hgoal := tsG86418_exterior_int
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
      (hep_of_6418 n) (by simpa [TerminalSiteKind.lowAllowance] using data.determinant_lower)
      hsc hpe (by simpa [TerminalSiteKind.lowAllowance] using data.middle_plane) hpb
      data.cross_formula (hcr_of_6418 data)
      data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
      charge 8 rfl chargeNonnegative chargeLower (hg1_ext rfl)
    linarith only [hgoal]
  | high =>
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.tsG8Bonus6418, mul_zero, add_zero, sub_zero] at hsc hpe hpb ⊢
    have hgoal := tsG86418_high_int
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
      (hep_of_6418 n) (by simpa [TerminalSiteKind.lowAllowance] using data.determinant_lower)
      hsc hpe (by simpa [TerminalSiteKind.lowAllowance] using data.middle_plane) hpb
      data.cross_formula (hcr_of_6418 data)
      data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
      (by have := data.high_resultant rfl (Or.inl rfl); omega) (horigY_of_6418 data rfl) charge 8 rfl chargeNonnegative chargeLower (hg1_node rfl)
    linarith only [hgoal]
  | exception =>
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.tsG8Bonus6418, mul_zero, add_zero, sub_zero] at hsc hpe hpb ⊢
    have hgoal := tsG86418_exception_int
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
      (hep_of_6418 n) (by simpa [TerminalSiteKind.lowAllowance] using data.determinant_lower)
      hsc hpe (by simpa [TerminalSiteKind.lowAllowance] using data.middle_plane) hpb
      data.cross_formula (hcr_of_6418 data)
      data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
      (by have := data.high_resultant rfl (Or.inr (Or.inl rfl)); omega) (horigY_of_6418 data rfl) charge 8 rfl chargeNonnegative chargeLower (hg1_node rfl)
    linarith only [hgoal]
  | three =>
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.tsG8Bonus6418, mul_zero, add_zero, sub_zero] at hsc hpe hpb ⊢
    have hgoal := tsG86418_three_int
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
      (hep_of_6418 n) (by simpa [TerminalSiteKind.lowAllowance] using data.determinant_lower)
      hsc hpe (by simpa [TerminalSiteKind.lowAllowance] using data.middle_plane) hpb
      data.cross_formula (hcr_of_6418 data)
      data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
      (by have := data.three_resultant rfl; omega) (horigY_of_6418 data rfl) charge 8 rfl chargeNonnegative chargeLower (hg1_node rfl)
    linarith only [hgoal]
  | one =>
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.tsG8Bonus6418, mul_one] at hsc hpe hpb ⊢
    have hgoal := tsG86418_one_int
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
      (hep_of_6418 n) (by simpa [TerminalSiteKind.lowAllowance] using data.determinant_lower)
      hsc hpe (by simpa [TerminalSiteKind.lowAllowance] using data.middle_plane) hpb
      data.cross_formula (hcr_of_6418 data)
      data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
      (by have := data.one_resultant rfl; omega) (horigY_of_6418 data rfl) charge 8 rfl chargeNonnegative chargeLower (hg1_node rfl)
    linarith only [hgoal]
  | zero =>
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.tsG8Bonus6418, mul_one] at hsc hpe hpb ⊢
    have hgoal := tsG86418_zero_int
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
      (hep_of_6418 n) (by simpa [TerminalSiteKind.lowAllowance] using data.determinant_lower)
      hsc hpe (by simpa [TerminalSiteKind.lowAllowance] using data.middle_plane) hpb
      data.cross_formula (hcr_of_6418 data)
      data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
      (by have := data.zero_resultant rfl; omega) (horigY_of_6418 data rfl) charge 8 rfl chargeNonnegative chargeLower (hg1_node rfl)
    linarith only [hgoal]

theorem TerminalPointRows.lossM6_6418 {k : TerminalSiteKind} {n : TerminalPointNumbers}
    (data : TerminalPointRows k n) (az orderH charge : ℤ) (hH : 16 ≤ orderH)
    (ratioOrder : 4 * az = n.secondDenominator + 4 * n.terminalDenominator +
      3 * n.terminalVOrder - n.resultantDirection - n.finalSource)
    (chargeNonnegative : 0 ≤ charge) (chargeLower : n.secondNumerator - orderH ≤ charge)
    (g1ZeroOrH : n.secondNumerator ≤ 0 ∨ orderH ≤ n.secondNumerator)
    (g1HOr2H : n.secondNumerator ≤ orderH ∨ 2 * orderH ≤ n.secondNumerator)
    (ratioGap : 16 * az ≤ 5 * orderH ∨ 6 * orderH ≤ 16 * az) :
    9 * (n.secondNumerator - n.firstDirection) ≤ 2 * n.determinant + 26 * n.terminalDenominator + 8 * n.finalSource + 2 * charge + k.lossM6Bonus6418 := by
  have hsc := hsc_of_6418 data
  have hpe := hpe_of_6418 data
  have hpb := hpb_of_6418 (k := k) (n := n)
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
      · exact Or.inr (Or.inr (Or.inr ⟨by omega, hzd, hzz⟩))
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
      · exact Or.inr (Or.inr ⟨by omega, hzd, hzz⟩)
  cases k with
  | exterior =>
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.lossM6Bonus6418, mul_zero, add_zero, sub_zero] at hsc hpe hpb ⊢
    have hgoal := lossM66418_exterior_int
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
      (hep_of_6418 n) (by simpa [TerminalSiteKind.lowAllowance] using data.determinant_lower)
      hsc hpe (by simpa [TerminalSiteKind.lowAllowance] using data.middle_plane) hpb
      data.cross_formula (hcr_of_6418 data)
      data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
      charge orderH az hH chargeNonnegative chargeLower ratioOrder (hg1_ext rfl) ratioGap
    linarith only [hgoal]
  | high =>
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.lossM6Bonus6418, mul_zero, add_zero, sub_zero] at hsc hpe hpb ⊢
    have hgoal := lossM66418_high_int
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
      (hep_of_6418 n) (by simpa [TerminalSiteKind.lowAllowance] using data.determinant_lower)
      hsc hpe (by simpa [TerminalSiteKind.lowAllowance] using data.middle_plane) hpb
      data.cross_formula (hcr_of_6418 data)
      data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
      (by have := data.high_resultant rfl (Or.inl rfl); omega) (horigY_of_6418 data rfl) charge orderH az hH chargeNonnegative chargeLower ratioOrder (hg1_node rfl) ratioGap
    linarith only [hgoal]
  | exception =>
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.lossM6Bonus6418, mul_zero, add_zero, sub_zero] at hsc hpe hpb ⊢
    have hgoal := lossM66418_exception_int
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
      (hep_of_6418 n) (by simpa [TerminalSiteKind.lowAllowance] using data.determinant_lower)
      hsc hpe (by simpa [TerminalSiteKind.lowAllowance] using data.middle_plane) hpb
      data.cross_formula (hcr_of_6418 data)
      data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
      (by have := data.high_resultant rfl (Or.inr (Or.inl rfl)); omega) (horigY_of_6418 data rfl) charge orderH az hH chargeNonnegative chargeLower ratioOrder (hg1_node rfl) ratioGap
    linarith only [hgoal]
  | three =>
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.lossM6Bonus6418, mul_zero, add_zero, sub_zero] at hsc hpe hpb ⊢
    have hgoal := lossM66418_three_int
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
      (hep_of_6418 n) (by simpa [TerminalSiteKind.lowAllowance] using data.determinant_lower)
      hsc hpe (by simpa [TerminalSiteKind.lowAllowance] using data.middle_plane) hpb
      data.cross_formula (hcr_of_6418 data)
      data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
      (by have := data.three_resultant rfl; omega) (horigY_of_6418 data rfl) charge orderH az hH chargeNonnegative chargeLower ratioOrder (hg1_node rfl) ratioGap
    linarith only [hgoal]
  | one =>
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.lossM6Bonus6418, mul_one] at hsc hpe hpb ⊢
    have hgoal := lossM66418_one_int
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
      (hep_of_6418 n) (by simpa [TerminalSiteKind.lowAllowance] using data.determinant_lower)
      hsc hpe (by simpa [TerminalSiteKind.lowAllowance] using data.middle_plane) hpb
      data.cross_formula (hcr_of_6418 data)
      data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
      (by have := data.one_resultant rfl; omega) (horigY_of_6418 data rfl) charge orderH az hH chargeNonnegative chargeLower ratioOrder (hg1_node rfl) ratioGap
    linarith only [hgoal]
  | zero =>
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.lossM6Bonus6418, mul_one] at hsc hpe hpb ⊢
    have hgoal := lossM66418_zero_int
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
      (hep_of_6418 n) (by simpa [TerminalSiteKind.lowAllowance] using data.determinant_lower)
      hsc hpe (by simpa [TerminalSiteKind.lowAllowance] using data.middle_plane) hpb
      data.cross_formula (hcr_of_6418 data)
      data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
      (by have := data.zero_resultant rfl; omega) (horigY_of_6418 data rfl) charge orderH az hH chargeNonnegative chargeLower ratioOrder (hg1_node rfl) ratioGap
    linarith only [hgoal]

/-! ### Part 3: Bonus Sums & Pointwise + Global Line-100 Degree Inequalities -/

noncomputable def terminalTsABonus6418 (D : KerD45Data) (x : L) : ℤ :=
  -36 * alphaThreeCredit D x + 24 * terminalSiteCredit (fun i => D.k i = 1) x +
    33 * terminalSiteCredit (fun i => D.k i = 0) x

noncomputable def terminalTsG8Bonus6418 (D : KerD45Data) (x : L) : ℤ :=
  -20 * alphaThreeCredit D x + 18 * terminalSiteCredit (fun i => D.k i = 1) x +
    22 * terminalSiteCredit (fun i => D.k i = 0) x

noncomputable def terminalLossM6Bonus6418 (D : KerD45Data) (x : L) : ℤ :=
  -24 * alphaThreeCredit D x + 15 * terminalSiteCredit (fun i => D.k i = 1) x +
    23 * terminalSiteCredit (fun i => D.k i = 0) x

private theorem one_card_6418 (D : KerD45Data) :
    (@Finset.filter I (fun i : I => D.k i = 1) (fun _ => Classical.propDecidable _) Finset.univ).card = D.n1 := by
  unfold KerD45Data.n1; apply congrArg Finset.card; ext i; simp only [Finset.mem_filter]

private theorem zero_card_6418 (D : KerD45Data) :
    (@Finset.filter I (fun i : I => D.k i = 0) (fun _ => Classical.propDecidable _) Finset.univ).card = D.n0 := by
  unfold KerD45Data.n0; apply congrArg Finset.card; ext i; simp only [Finset.mem_filter]

theorem terminalTsABonus6418_sum (D : KerD45Data) (cap : ∀ i, D.k i ≤ 3) (s : Finset L)
    (ht : alphaThreeSites D ⊆ s)
    (ho : terminalMarkedSites (fun i => D.k i = 1) ⊆ s)
    (hz : terminalMarkedSites (fun i => D.k i = 0) ⊆ s) :
    (∑ x ∈ s, terminalTsABonus6418 D x) = -36 * (D.n3 : ℤ) + 24 * (D.n1 : ℤ) + 33 * (D.n0 : ℤ) := by
  unfold terminalTsABonus6418
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [sum_three_credit D cap s ht, sum_terminalSiteCredit _ _ ho, sum_terminalSiteCredit _ _ hz,
    one_card_6418, zero_card_6418]

theorem terminalTsG8Bonus6418_sum (D : KerD45Data) (cap : ∀ i, D.k i ≤ 3) (s : Finset L)
    (ht : alphaThreeSites D ⊆ s)
    (ho : terminalMarkedSites (fun i => D.k i = 1) ⊆ s)
    (hz : terminalMarkedSites (fun i => D.k i = 0) ⊆ s) :
    (∑ x ∈ s, terminalTsG8Bonus6418 D x) = -20 * (D.n3 : ℤ) + 18 * (D.n1 : ℤ) + 22 * (D.n0 : ℤ) := by
  unfold terminalTsG8Bonus6418
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [sum_three_credit D cap s ht, sum_terminalSiteCredit _ _ ho, sum_terminalSiteCredit _ _ hz,
    one_card_6418, zero_card_6418]

theorem terminalLossM6Bonus6418_sum (D : KerD45Data) (cap : ∀ i, D.k i ≤ 3) (s : Finset L)
    (ht : alphaThreeSites D ⊆ s)
    (ho : terminalMarkedSites (fun i => D.k i = 1) ⊆ s)
    (hz : terminalMarkedSites (fun i => D.k i = 0) ⊆ s) :
    (∑ x ∈ s, terminalLossM6Bonus6418 D x) = -24 * (D.n3 : ℤ) + 15 * (D.n1 : ℤ) + 23 * (D.n0 : ℤ) := by
  unfold terminalLossM6Bonus6418
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [sum_three_credit D cap s ht, sum_terminalSiteCredit _ _ ho, sum_terminalSiteCredit _ _ hz,
    one_card_6418, zero_card_6418]

theorem site_tsABonus6418 {D : KerD45Data} {z : L} {k : TerminalSiteKind}
    (atSite : TerminalSiteAt D z k) : k.tsABonus6418 = terminalTsABonus6418 D z := by
  have t := atSite.site_values.2.2; unfold terminalTsABonus6418; rw [t]
  cases atSite with
  | exterior n => simp only [terminalSiteCredit_exterior _ _ n]; decide
  | high j jj eq _ => simp only [terminalSiteCredit_at _ _ _ jj, eq, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ite_false]; decide
  | exception j jj ex => simp only [terminalSiteCredit_at _ _ _ jj, ex.1, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ite_false]; decide
  | three j jj eq => simp only [terminalSiteCredit_at _ _ _ jj, eq, show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide, ite_false]; decide
  | one j jj eq => simp only [terminalSiteCredit_at _ _ _ jj, eq, show (1 : ℕ) ≠ 0 by decide, ite_true, ite_false]; decide
  | zero j jj eq => simp only [terminalSiteCredit_at _ _ _ jj, eq, show (0 : ℕ) ≠ 1 by decide, ite_true, ite_false]; decide

theorem site_tsG8Bonus6418 {D : KerD45Data} {z : L} {k : TerminalSiteKind}
    (atSite : TerminalSiteAt D z k) : k.tsG8Bonus6418 = terminalTsG8Bonus6418 D z := by
  have t := atSite.site_values.2.2; unfold terminalTsG8Bonus6418; rw [t]
  cases atSite with
  | exterior n => simp only [terminalSiteCredit_exterior _ _ n]; decide
  | high j jj eq _ => simp only [terminalSiteCredit_at _ _ _ jj, eq, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ite_false]; decide
  | exception j jj ex => simp only [terminalSiteCredit_at _ _ _ jj, ex.1, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ite_false]; decide
  | three j jj eq => simp only [terminalSiteCredit_at _ _ _ jj, eq, show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide, ite_false]; decide
  | one j jj eq => simp only [terminalSiteCredit_at _ _ _ jj, eq, show (1 : ℕ) ≠ 0 by decide, ite_true, ite_false]; decide
  | zero j jj eq => simp only [terminalSiteCredit_at _ _ _ jj, eq, show (0 : ℕ) ≠ 1 by decide, ite_true, ite_false]; decide

theorem site_lossM6Bonus6418 {D : KerD45Data} {z : L} {k : TerminalSiteKind}
    (atSite : TerminalSiteAt D z k) : k.lossM6Bonus6418 = terminalLossM6Bonus6418 D z := by
  have t := atSite.site_values.2.2; unfold terminalLossM6Bonus6418; rw [t]
  cases atSite with
  | exterior n => simp only [terminalSiteCredit_exterior _ _ n]; decide
  | high j jj eq _ => simp only [terminalSiteCredit_at _ _ _ jj, eq, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ite_false]; decide
  | exception j jj ex => simp only [terminalSiteCredit_at _ _ _ jj, ex.1, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ite_false]; decide
  | three j jj eq => simp only [terminalSiteCredit_at _ _ _ jj, eq, show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide, ite_false]; decide
  | one j jj eq => simp only [terminalSiteCredit_at _ _ _ jj, eq, show (1 : ℕ) ≠ 0 by decide, ite_true, ite_false]; decide
  | zero j jj eq => simp only [terminalSiteCredit_at _ _ _ jj, eq, show (0 : ℕ) ≠ 1 by decide, ite_true, ite_false]; decide


/-! ### 64.17 NEWLOG, LOGNAT, and j=4 LOSSJ4 Local Integer Lemmas -/

private theorem logNew6418_exterior_away_pos
    (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb : ℤ)
    (ha : 0 ≤ a) (hh : 0 ≤ h) (ho : 0 ≤ o) (hg : 0 ≤ g) (hg1_0 : 0 ≤ g1)
    (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) (hP : 0 ≤ P) (hwp : 0 ≤ wp) (hm : 0 ≤ m)
    (hmcap : m ≤ 2 * th)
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
    (H : ℤ) (hH : 32 ≤ H)
    (hg1 : g1 = 0) (hzz : zz = 0 ∨ zz = 1) :
    4 * g1 - 2 * R - k - 10 * x - 2 * zz + 2 * (3 * kr - 2 * x - sc - zz) ≤ (0) := by
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  have hzz0 : 0 ≤ zz := by rcases hzz with h | h <;> omega
  have hzz1 : zz ≤ 1 := by rcases hzz with h | h <;> omega
  rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
  · rcases hpe with ⟨hp, hpl⟩ | hp
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · linarith only [hDeq, hP, hSeq, hcf, hdeq, hg, hg1, hmp, ho, hpb2, hsf, hwp]
      · linarith only [hDeq, hP, hSeq, hcf, hdeq, hep0, hg1, hh, hloss, hm, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · omega
        · omega
        · omega
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · linarith only [hDeq, hP, hSeq, hcf, hdeq, hg, hg1, hmp, ho, hpb2, hsf, hwp]
      · linarith only [hDeq, hP, hSeq, hcf, hdeq, hep0, hg1, hh, hloss, hm, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · omega
        · omega
        · omega
  · rcases hpe with ⟨hp, hpl⟩ | hp
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · linarith only [hDeq, hP, hSeq, hcf, hdeq, hg, hg1, hmp, ho, hpb2, hsf, hwp]
      · linarith only [hDeq, hP, hSeq, hcf, hdeq, hep0, hg, hg1, hh, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwp, hwr]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · omega
        · omega
        · omega
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · linarith only [hDeq, hP, hSeq, hcf, hdeq, hg1, hloss, hmcap, hmp, ho, hpb2, hpeq, hsc2, hsf, hwp, hwr]
      · linarith only [hDeq, hP, hSeq, hcf, hdeq, hep0, hff, hg1, hh, hloss, hmp, ho, hp, hpb2, hpeq, hsc2, hsf, hwr, hyy0]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · omega
        · omega
        · omega

private theorem logNew6418_exterior_away_neg
    (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb : ℤ)
    (ha : 0 ≤ a) (hh : 0 ≤ h) (ho : 0 ≤ o) (hg : 0 ≤ g) (hg1_0 : 0 ≤ g1)
    (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) (hP : 0 ≤ P) (hwp : 0 ≤ wp) (hm : 0 ≤ m)
    (hmcap : m ≤ 2 * th)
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
    (H : ℤ) (hH : 32 ≤ H)
    (hg1 : g1 = 0) (hzz : zz = 0 ∨ zz = 1) :
    4 * g1 - 2 * R - k - 10 * x - 2 * zz - 2 * (3 * kr - 2 * x - sc - zz) ≤ (0) := by
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  have hzz0 : 0 ≤ zz := by rcases hzz with h | h <;> omega
  have hzz1 : zz ≤ 1 := by rcases hzz with h | h <;> omega
  rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
  · rcases hpe with ⟨hp, hpl⟩ | hp
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · omega
        · omega
        · omega
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · omega
        · omega
        · omega
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · omega
        · omega
        · omega
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · omega
        · omega
        · omega
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · omega
        · omega
        · omega
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · omega
        · omega
        · omega
  · rcases hpe with ⟨hp, hpl⟩ | hp
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · omega
        · omega
        · omega
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · omega
        · omega
        · omega
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · omega
        · omega
        · omega
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · omega
        · omega
        · omega
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · omega
        · omega
        · omega
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · omega
        · omega
        · omega

private theorem logNew6418_exterior_near_A
    (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb : ℤ)
    (ha : 0 ≤ a) (hh : 0 ≤ h) (ho : 0 ≤ o) (hg : 0 ≤ g) (hg1_0 : 0 ≤ g1)
    (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) (hP : 0 ≤ P) (hwp : 0 ≤ wp) (hm : 0 ≤ m)
    (hmcap : m ≤ 2 * th)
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
    (H : ℤ) (hH : 32 ≤ H)
    (hg1 : H ≤ g1) (hzd0 : zd = 0) (hzz : zz = 0) :
    4 * g1 - 2 * R - k - 10 * x - 2 * zz - 2 * (zd + a + 2 * g1 - 6 * x + sc - 2 * Vv - zz) ≤ (0) := by
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
  · linarith only [hDeq, hH, hSeq, hVeq, ha, hdeq, hdl, hep0, hg1, hloss, hm, ho, hpeq, hsc2, hsf, hwp, hzd, hzz]
  · rcases hpe with ⟨hp, hpl⟩ | hp
    · linarith only [hDeq, hH, hSeq, hVeq, ha, hdeq, hdl, hep0, hg1, hloss, ho, hp, hpeq, hsc2, hsf, hwp, hzd, hzz]
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · linarith only [hDeq, hSeq, hVeq, ha, hcf, hdeq, hdl, hep0, hloss, hmcap, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzd, hzz]
      · linarith only [hDeq, hSeq, hVeq, ha, hcf, hdeq, hdl, hep0, hh, hloss, hmcap, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzd, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · linarith only [hDeq, hSeq, hVeq, ha, hcr1, hdeq, hdl, hep0, hloss, hmcap, hp, hpeq, hsc2, hsf, hwr, hzd, hzz]
        · linarith only [hDeq, hH, hSeq, hVeq, hcr1, hdeq, hdl, hep0, hg1, hmcap, ho, hp, hsf, hyd, hzd, hzz]
        · linarith only [hDeq, hH, hSeq, hVeq, hcr1, hcr2, hdeq, hdl, hep0, hg1, hmcap, ho, hp, hsf, hyd, hzd, hzz]

private theorem logNew6418_exterior_near_B
    (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb : ℤ)
    (ha : 0 ≤ a) (hh : 0 ≤ h) (ho : 0 ≤ o) (hg : 0 ≤ g) (hg1_0 : 0 ≤ g1)
    (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) (hP : 0 ≤ P) (hwp : 0 ≤ wp) (hm : 0 ≤ m)
    (hmcap : m ≤ 2 * th)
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
    (H : ℤ) (hH : 32 ≤ H)
    (hg1 : H ≤ g1) (hzd0 : zd = 0) (hzz : zz = 0) :
    4 * g1 - 2 * R - k - 10 * x - 2 * zz - 2 * (g1 + yd - wp) ≤ (0) := by
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
  · linarith only [hDeq, hdl, hep0, hloss, hm, ho, hpeq, hsc2, hsf, hwp, hyd, hzz]
  · rcases hpe with ⟨hp, hpl⟩ | hp
    · linarith only [hDeq, hdl, hep0, hloss, hmcap, ho, hp, hpeq, hsc2, hsf, hwp, hyd, hzz]
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · linarith only [hDeq, hH, ha, hcf, hdl, hep0, hg1, hloss, hmcap, hmp, ho, hp, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzz]
      · linarith only [hDeq, hH, ha, hcf, hdl, hep0, hff, hg1, hloss, hmp, ho, hp, hpb2, hpeq, hsc2, hsf, hwp, hwr, hyd, hyy0, hzz]
      · linarith only [hDeq, hH, ha, hcf, hdl, hep0, hff, hg1, hloss, hmp, ho, hp, hpb2, hpeq, hsc2, hsf, hwp, hwr, hyd, hyy0, hzz]

private theorem logNew6418_high_away_pos
    (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb : ℤ)
    (ha : 0 ≤ a) (hh : 0 ≤ h) (ho : 0 ≤ o) (hg : 0 ≤ g) (hg1_0 : 0 ≤ g1)
    (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) (hP : 0 ≤ P) (hwp : 0 ≤ wp) (hm : 0 ≤ m)
    (hmcap : m ≤ 2 * th) (hres : 0 ≤ a + zz + 4 * sc)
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
    (horigY : (g = 0 ∧ yy = 0) ∨ (1 ≤ g ∧ yy = 1))
    (H : ℤ) (hH : 32 ≤ H)
    (hg1 : g1 = 0) (hzz : zz = 0) :
    4 * g1 - 2 * R - k - 10 * x - 2 * zz + 2 * (3 * kr - 2 * x - sc - zz) ≤ (0) := by
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
  · linarith only [hDeq, hSeq, hdeq, hg1, hloss, ho, hpeq, hsc2, hsf, hwp, hzz]
  · rcases hpe with ⟨hp, hpl⟩ | hp
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · linarith only [hDeq, hSeq, hcf, hdeq, hg, hg1, hmp, ho, hpb2, hsf, hwp, hzz]
      · linarith only [hDeq, hSeq, hcf, hdeq, hep0, hg, hg1, hh, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwp, hwr, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · linarith only [hDeq, hSeq, hcr1, hdeq, hep0, hg, hg1, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hzd, hzz]
        · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
          · linarith only [hDeq, hSeq, hdeq, hep0, hff, hg, hg1, hh, hloss, ho, hoy2, hpeq, hpl, hsc2, hsf, hwp, hwr, hzz]
          · omega
        · linarith only [hDeq, hSeq, hcr2, hdeq, hep0, hg, hg1, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hzd, hzz]
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · linarith only [hDeq, hSeq, hcf, hdeq, hg1, hloss, hmcap, hmp, ho, hpb2, hpeq, hsc2, hsf, hwp, hwr, hzz]
      · linarith only [hDeq, hSeq, hcf, hdeq, hep0, hg1, hh, hloss, hmcap, hmp, ho, hpb2, hpeq, hsc2, hsf, hwp, hwr, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
          · linarith only [hDeq, hSeq, hdeq, hff, hg1, hh, hmcap, ho, hoy1, hoy2, hp, hsf, hwp, hwr, hzz]
          · linarith only [hDeq, hSeq, hcf, hcr1, hdeq, hep0, hff, hg1, hh, hmp, ho, hoy1, hp, hpb2, hsf, hwr, hyy1, hzd, hzz]
        · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
          · linarith only [hDeq, hSeq, hdeq, hff, hg1, hh, hmcap, ho, hoy1, hoy2, hp, hsf, hwp, hwr, hzz]
          · omega
        · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
          · linarith only [hDeq, hSeq, hdeq, hff, hg1, hh, hmcap, ho, hoy1, hoy2, hp, hsf, hwp, hwr, hzz]
          · linarith only [hDeq, hSeq, hcf, hcr2, hdeq, hep0, hff, hg1, hh, hmp, ho, hoy1, hp, hpb2, hsf, hwr, hyy1, hzd, hzz]

private theorem logNew6418_high_away_neg
    (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb : ℤ)
    (ha : 0 ≤ a) (hh : 0 ≤ h) (ho : 0 ≤ o) (hg : 0 ≤ g) (hg1_0 : 0 ≤ g1)
    (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) (hP : 0 ≤ P) (hwp : 0 ≤ wp) (hm : 0 ≤ m)
    (hmcap : m ≤ 2 * th) (hres : 0 ≤ a + zz + 4 * sc)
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
    (horigY : (g = 0 ∧ yy = 0) ∨ (1 ≤ g ∧ yy = 1))
    (H : ℤ) (hH : 32 ≤ H)
    (hg1 : g1 = 0) (hzz : zz = 0) :
    4 * g1 - 2 * R - k - 10 * x - 2 * zz - 2 * (3 * kr - 2 * x - sc - zz) ≤ (0) := by
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  linarith only [hDeq, hSeq, hdeq, hdl, hep0, hg1, hm, ho, hsf, hwp, hzz]

private theorem logNew6418_high_near_A
    (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb : ℤ)
    (ha : 0 ≤ a) (hh : 0 ≤ h) (ho : 0 ≤ o) (hg : 0 ≤ g) (hg1_0 : 0 ≤ g1)
    (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) (hP : 0 ≤ P) (hwp : 0 ≤ wp) (hm : 0 ≤ m)
    (hmcap : m ≤ 2 * th) (hres : 0 ≤ a + zz + 4 * sc)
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
    (horigY : (g = 0 ∧ yy = 0) ∨ (1 ≤ g ∧ yy = 1))
    (H : ℤ) (hH : 32 ≤ H)
    (hg1 : H ≤ g1) (hzd0 : zd = 0) (hzz : zz = 1) :
    4 * g1 - 2 * R - k - 10 * x - 2 * zz - 2 * (zd + a + 2 * g1 - 6 * x + sc - 2 * Vv - zz) ≤ (0) := by
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
  · linarith only [hDeq, hH, hP, hSeq, hVeq, ha, hcf, hdeq, hg1, hloss, ho, hpeq, hres, hsc2, hsf, hzd, hzz]
  · rcases hpe with ⟨hp, hpl⟩ | hp
    · linarith only [hDeq, hH, hP, hSeq, hVeq, ha, hcf, hdeq, hdl, hep0, hg1, hloss, ho, hp, hpeq, hsc2, hsf, hzd, hzz]
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
          · omega
          · omega
        · linarith only [hDeq, hH, hSeq, hVeq, ha, hcf, hcr1, hcr2, hdeq, hdl, hep0, hg1, hmp, ho, hp, hpb2, hsf, hwr, hyd, hzd0, hzz]
        · linarith only [hDeq, hH, hSeq, hVeq, ha, hcf, hcr1, hcr2, hdeq, hdl, hep0, hg1, hmp, ho, hp, hpb2, hsf, hwr, hyd, hzd0, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
          · linarith only [hDeq, hH, hSeq, hVeq, hcf, hcr1, hdeq, hdl, hep0, hff, hg1, hloss, hmp, hoy1, hp, hpb1, hpb2, hpeq, hsc2, hsf, hwr, hyy0, hzd0, hzz]
          · linarith only [hDeq, hSeq, hVeq, hcf, hdeq, hdl, hep0, hff, hloss, hmp, ho, hoy2, hpb1, hpb2, hpeq, hsc2, hsf, hwr, hzd, hzz]
        · linarith only [hDeq, hH, hSeq, hVeq, ha, hcf, hcr1, hcr2, hdeq, hdl, hep0, hg1, hh, hmp, ho, hp, hpb2, hsf, hwr, hyd, hzd0, hzz]
        · linarith only [hDeq, hH, hSeq, hVeq, ha, hcf, hcr1, hcr2, hdeq, hdl, hep0, hg1, hh, hmp, ho, hp, hpb2, hsf, hwr, hyd, hzd0, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
          · linarith only [hDeq, hH, hSeq, hVeq, hcf, hcr1, hdeq, hdl, hep0, hff, hg1, hloss, hmp, hoy1, hp, hpb1, hpb2, hpeq, hsc2, hsf, hwr, hyy0, hzd0, hzz]
          · omega
        · linarith only [hDeq, hH, hSeq, hVeq, hcr1, hdeq, hdl, hep0, hg1, hmcap, ho, hp, hsf, hyd, hzd, hzz]
        · linarith only [hDeq, hH, hSeq, hVeq, ha, hcf, hcr1, hcr2, hdeq, hdl, hep0, hg1, hh, hmp, ho, hp, hpb2, hsf, hwr, hyd, hzd0, hzz]

private theorem logNew6418_high_near_B
    (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb : ℤ)
    (ha : 0 ≤ a) (hh : 0 ≤ h) (ho : 0 ≤ o) (hg : 0 ≤ g) (hg1_0 : 0 ≤ g1)
    (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) (hP : 0 ≤ P) (hwp : 0 ≤ wp) (hm : 0 ≤ m)
    (hmcap : m ≤ 2 * th) (hres : 0 ≤ a + zz + 4 * sc)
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
    (horigY : (g = 0 ∧ yy = 0) ∨ (1 ≤ g ∧ yy = 1))
    (H : ℤ) (hH : 32 ≤ H)
    (hg1 : H ≤ g1) (hzd0 : zd = 0) (hzz : zz = 1) :
    4 * g1 - 2 * R - k - 10 * x - 2 * zz - 2 * (g1 + yd - wp) ≤ (0) := by
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
  · rcases hpe with ⟨hp, hpl⟩ | hp
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
          · linarith only [hDeq, hP, hSeq, hcf, hcr1, hdl, hff, hloss, hoy1, hoy2, hpb1, hpeq, hres, hsc2, hsf, hwr, hyd, hzd0, hzz]
          · linarith only [hDeq, ha, hcr1, hdl, hff, hloss, ho, hoy1, hpb1, hpeq, hsc2, hsf, hwr, hyd, hyy1, hzd, hzz]
        · linarith only [hDeq, hH, ha, hcr1, hcr2, hdl, hep1, hff, hg1, hpb1, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · linarith only [hDeq, hH, ha, hcr1, hcr2, hdl, hep1, hff, hg1, hpb1, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
          · linarith only [hDeq, hP, hcf, hcr1, hdl, hep0, hloss, hm, hoy1, hpeq, hsc2, hsf, hyd, hzd0, hzz]
          · linarith only [hDeq, hSeq, hcr1, hff, hh, hloss, ho, hoy1, hpeq, hres, hsc2, hsf, hyd, hyy1, hzd, hzz]
        · linarith only [hDeq, hH, hSeq, hcr1, hff, hg1, hh, hloss, ho, hpeq, hres, hsc2, hsf, hyd, hyy1, hzz]
        · linarith only [hDeq, hH, hSeq, hcr1, hcr2, hff, hg1, hh, hloss, ho, hpeq, hres, hsc2, hsf, hyd, hyy1, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
          · linarith only [hDeq, hP, hcf, hcr1, hdl, hep0, hloss, hm, hoy1, hpeq, hsc2, hsf, hyd, hzd0, hzz]
          · linarith only [hDeq, hSeq, hcr1, hff, hh, hloss, ho, hoy1, hpeq, hres, hsc2, hsf, hyd, hyy1, hzd, hzz]
        · linarith only [hDeq, hH, hSeq, hcr1, hff, hg1, hh, hloss, ho, hpeq, hres, hsc2, hsf, hyd, hyy1, hzz]
        · linarith only [hDeq, hH, hSeq, hcr1, hcr2, hff, hg1, hh, hloss, ho, hpeq, hres, hsc2, hsf, hyd, hyy1, hzz]
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · linarith only [hDeq, hH, hSeq, ha, hep1, hff, hg1, hloss, hm, hp, hpb1, hpeq, hres, hsc2, hsf, hwp, hyd, hyy1, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · linarith only [hDeq, hH, hSeq, ha, hcr1, hg1, hloss, hm, ho, hp, hpeq, hres, hsc2, hsf, hwr, hyd, hzd, hzz]
        · linarith only [hDeq, hH, hcr1, hcr2, hdl, hep0, hff, hg1, hh, ho, hp, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · linarith only [hDeq, hH, hcr1, hcr2, hdl, hep0, hff, hg1, hh, ho, hp, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · linarith only [hDeq, hH, hSeq, ha, hcr1, hg1, hloss, hm, ho, hp, hpeq, hres, hsc2, hsf, hwr, hyd, hzd, hzz]
        · linarith only [hDeq, hH, hcr1, hcr2, hdl, hep0, hff, hg1, hh, ho, hp, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · linarith only [hDeq, hH, hcr1, hcr2, hdl, hep0, hff, hg1, hh, ho, hp, hsf, hwr, hyd, hyy1, hzd0, hzz]
  · rcases hpe with ⟨hp, hpl⟩ | hp
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
          · linarith only [hDeq, hP, hcf, hcr1, hdl, hep0, hloss, hoy1, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
          · linarith only [hDeq, ha, hcr1, hdl, hep0, hff, hloss, hoy1, hp, hpb1, hpeq, hsc2, hsf, hwr, hyd, hyy1, hzd, hzz]
        · linarith only [hDeq, hH, ha, hcr1, hcr2, hdl, hep1, hff, hg1, hp, hpb1, hpl, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · linarith only [hDeq, hH, ha, hcr1, hcr2, hdl, hep1, hff, hg1, hp, hpb1, hpl, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
          · linarith only [hDeq, hP, hcf, hcr1, hdl, hep0, hloss, hoy1, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
          · linarith only [hDeq, hcr1, hdl, hep0, hloss, ho, hoy1, hp, hpeq, hsc2, hsf, hwr, hyd, hzd, hzz]
        · linarith only [hDeq, hH, hcr1, hcr2, hdl, hep0, hff, hg1, hh, ho, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · linarith only [hDeq, hH, hcr1, hcr2, hdl, hep0, hff, hg1, hh, ho, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
          · linarith only [hDeq, hP, hcf, hcr1, hdl, hep0, hloss, hoy1, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
          · linarith only [hDeq, hcr1, hdl, hep0, hloss, ho, hoy1, hp, hpeq, hsc2, hsf, hwr, hyd, hzd, hzz]
        · linarith only [hDeq, hH, hcr1, hcr2, hdl, hep0, hff, hg1, hh, ho, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · linarith only [hDeq, hH, hcr1, hcr2, hdl, hep0, hff, hg1, hh, ho, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · linarith only [hDeq, hH, hSeq, ha, hcf, hg1, hloss, hmcap, hmp, ho, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hyd, hzz]
      · linarith only [hDeq, hH, hP, ha, hcf, hdl, hep0, hff, hg1, hloss, hmp, ho, hp, hpb2, hpeq, hsc2, hsf, hwr, hyd, hyy0, hzz]
      · linarith only [hDeq, hH, hP, ha, hcf, hdl, hep0, hff, hg1, hloss, hmp, ho, hp, hpb2, hpeq, hsc2, hsf, hwr, hyd, hyy0, hzz]

private theorem logNew6418_exception_away_pos
    (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb : ℤ)
    (ha : 0 ≤ a) (hh : 0 ≤ h) (ho : 0 ≤ o) (hg : 0 ≤ g) (hg1_0 : 0 ≤ g1)
    (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) (hP : 0 ≤ P) (hwp : 0 ≤ wp) (hm : 0 ≤ m)
    (hmcap : m ≤ 2 * th) (hres : 0 ≤ a + zz + 4 * sc)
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
    (horigY : (g = 0 ∧ yy = 0) ∨ (1 ≤ g ∧ yy = 1))
    (H : ℤ) (hH : 32 ≤ H)
    (hg1 : g1 = 0) (hzz : zz = 0) :
    4 * g1 - 2 * R - k - 10 * x - 2 * zz + 2 * (3 * kr - 2 * x - sc - zz) ≤ (0) := by
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
  · linarith only [hDeq, hSeq, hdeq, hg1, hloss, ho, hpeq, hsc2, hsf, hwp, hzz]
  · rcases hpe with ⟨hp, hpl⟩ | hp
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · linarith only [hDeq, hSeq, hcf, hdeq, hg, hg1, hmp, ho, hpb2, hsf, hwp, hzz]
      · linarith only [hDeq, hSeq, hcf, hdeq, hep0, hg, hg1, hh, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwp, hwr, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · linarith only [hDeq, hSeq, hcr1, hdeq, hep0, hg, hg1, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hzd, hzz]
        · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
          · linarith only [hDeq, hSeq, hdeq, hep0, hff, hg, hg1, hh, hloss, ho, hoy2, hpeq, hpl, hsc2, hsf, hwp, hwr, hzz]
          · omega
        · linarith only [hDeq, hSeq, hcr2, hdeq, hep0, hg, hg1, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hzd, hzz]
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · linarith only [hDeq, hSeq, hcf, hdeq, hg1, hloss, hmcap, hmp, ho, hpb2, hpeq, hsc2, hsf, hwp, hwr, hzz]
      · linarith only [hDeq, hSeq, hcf, hdeq, hep0, hg1, hh, hloss, hmcap, hmp, ho, hpb2, hpeq, hsc2, hsf, hwp, hwr, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
          · linarith only [hDeq, hSeq, hdeq, hff, hg1, hh, hmcap, ho, hoy1, hoy2, hp, hsf, hwp, hwr, hzz]
          · linarith only [hDeq, hSeq, hcf, hcr1, hdeq, hep0, hff, hg1, hh, hmp, ho, hoy1, hp, hpb2, hsf, hwr, hyy1, hzd, hzz]
        · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
          · linarith only [hDeq, hSeq, hdeq, hff, hg1, hh, hmcap, ho, hoy1, hoy2, hp, hsf, hwp, hwr, hzz]
          · omega
        · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
          · linarith only [hDeq, hSeq, hdeq, hff, hg1, hh, hmcap, ho, hoy1, hoy2, hp, hsf, hwp, hwr, hzz]
          · linarith only [hDeq, hSeq, hcf, hcr2, hdeq, hep0, hff, hg1, hh, hmp, ho, hoy1, hp, hpb2, hsf, hwr, hyy1, hzd, hzz]

private theorem logNew6418_exception_away_neg
    (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb : ℤ)
    (ha : 0 ≤ a) (hh : 0 ≤ h) (ho : 0 ≤ o) (hg : 0 ≤ g) (hg1_0 : 0 ≤ g1)
    (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) (hP : 0 ≤ P) (hwp : 0 ≤ wp) (hm : 0 ≤ m)
    (hmcap : m ≤ 2 * th) (hres : 0 ≤ a + zz + 4 * sc)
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
    (horigY : (g = 0 ∧ yy = 0) ∨ (1 ≤ g ∧ yy = 1))
    (H : ℤ) (hH : 32 ≤ H)
    (hg1 : g1 = 0) (hzz : zz = 0) :
    4 * g1 - 2 * R - k - 10 * x - 2 * zz - 2 * (3 * kr - 2 * x - sc - zz) ≤ (0) := by
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  linarith only [hDeq, hSeq, hdeq, hdl, hep0, hg1, hm, ho, hsf, hwp, hzz]

private theorem logNew6418_exception_near_A
    (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb : ℤ)
    (ha : 0 ≤ a) (hh : 0 ≤ h) (ho : 0 ≤ o) (hg : 0 ≤ g) (hg1_0 : 0 ≤ g1)
    (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) (hP : 0 ≤ P) (hwp : 0 ≤ wp) (hm : 0 ≤ m)
    (hmcap : m ≤ 2 * th) (hres : 0 ≤ a + zz + 4 * sc)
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
    (horigY : (g = 0 ∧ yy = 0) ∨ (1 ≤ g ∧ yy = 1))
    (H : ℤ) (hH : 32 ≤ H)
    (hg1 : H ≤ g1) (hzd0 : zd = 0) (hzz : zz = 1) :
    4 * g1 - 2 * R - k - 10 * x - 2 * zz - 2 * (zd + a + 2 * g1 - 6 * x + sc - 2 * Vv - zz) ≤ (0) := by
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
  · linarith only [hDeq, hH, hP, hSeq, hVeq, ha, hcf, hdeq, hg1, hloss, ho, hpeq, hres, hsc2, hsf, hzd, hzz]
  · rcases hpe with ⟨hp, hpl⟩ | hp
    · linarith only [hDeq, hH, hP, hSeq, hVeq, ha, hcf, hdeq, hdl, hep0, hg1, hloss, ho, hp, hpeq, hsc2, hsf, hzd, hzz]
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
          · omega
          · omega
        · linarith only [hDeq, hH, hSeq, hVeq, ha, hcf, hcr1, hcr2, hdeq, hdl, hep0, hg1, hmp, ho, hp, hpb2, hsf, hwr, hyd, hzd0, hzz]
        · linarith only [hDeq, hH, hSeq, hVeq, ha, hcf, hcr1, hcr2, hdeq, hdl, hep0, hg1, hmp, ho, hp, hpb2, hsf, hwr, hyd, hzd0, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
          · linarith only [hDeq, hH, hSeq, hVeq, hcf, hcr1, hdeq, hdl, hep0, hff, hg1, hloss, hmp, hoy1, hp, hpb1, hpb2, hpeq, hsc2, hsf, hwr, hyy0, hzd0, hzz]
          · linarith only [hDeq, hSeq, hVeq, hcf, hdeq, hdl, hep0, hff, hloss, hmp, ho, hoy2, hpb1, hpb2, hpeq, hsc2, hsf, hwr, hzd, hzz]
        · linarith only [hDeq, hH, hSeq, hVeq, ha, hcf, hcr1, hcr2, hdeq, hdl, hep0, hg1, hh, hmp, ho, hp, hpb2, hsf, hwr, hyd, hzd0, hzz]
        · linarith only [hDeq, hH, hSeq, hVeq, ha, hcf, hcr1, hcr2, hdeq, hdl, hep0, hg1, hh, hmp, ho, hp, hpb2, hsf, hwr, hyd, hzd0, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
          · linarith only [hDeq, hH, hSeq, hVeq, hcf, hcr1, hdeq, hdl, hep0, hff, hg1, hloss, hmp, hoy1, hp, hpb1, hpb2, hpeq, hsc2, hsf, hwr, hyy0, hzd0, hzz]
          · omega
        · linarith only [hDeq, hH, hSeq, hVeq, hcr1, hdeq, hdl, hep0, hg1, hmcap, ho, hp, hsf, hyd, hzd, hzz]
        · linarith only [hDeq, hH, hSeq, hVeq, ha, hcf, hcr1, hcr2, hdeq, hdl, hep0, hg1, hh, hmp, ho, hp, hpb2, hsf, hwr, hyd, hzd0, hzz]

private theorem logNew6418_exception_near_B
    (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb : ℤ)
    (ha : 0 ≤ a) (hh : 0 ≤ h) (ho : 0 ≤ o) (hg : 0 ≤ g) (hg1_0 : 0 ≤ g1)
    (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) (hP : 0 ≤ P) (hwp : 0 ≤ wp) (hm : 0 ≤ m)
    (hmcap : m ≤ 2 * th) (hres : 0 ≤ a + zz + 4 * sc)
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
    (horigY : (g = 0 ∧ yy = 0) ∨ (1 ≤ g ∧ yy = 1))
    (H : ℤ) (hH : 32 ≤ H)
    (hg1 : H ≤ g1) (hzd0 : zd = 0) (hzz : zz = 1) :
    4 * g1 - 2 * R - k - 10 * x - 2 * zz - 2 * (g1 + yd - wp) ≤ (0) := by
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
  · rcases hpe with ⟨hp, hpl⟩ | hp
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
          · linarith only [hDeq, hP, hSeq, hcf, hcr1, hdl, hff, hloss, hoy1, hoy2, hpb1, hpeq, hres, hsc2, hsf, hwr, hyd, hzd0, hzz]
          · linarith only [hDeq, ha, hcr1, hdl, hff, hloss, ho, hoy1, hpb1, hpeq, hsc2, hsf, hwr, hyd, hyy1, hzd, hzz]
        · linarith only [hDeq, hH, ha, hcr1, hcr2, hdl, hep1, hff, hg1, hpb1, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · linarith only [hDeq, hH, ha, hcr1, hcr2, hdl, hep1, hff, hg1, hpb1, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
          · linarith only [hDeq, hP, hcf, hcr1, hdl, hep0, hloss, hm, hoy1, hpeq, hsc2, hsf, hyd, hzd0, hzz]
          · linarith only [hDeq, hSeq, hcr1, hff, hh, hloss, ho, hoy1, hpeq, hres, hsc2, hsf, hyd, hyy1, hzd, hzz]
        · linarith only [hDeq, hH, hSeq, hcr1, hff, hg1, hh, hloss, ho, hpeq, hres, hsc2, hsf, hyd, hyy1, hzz]
        · linarith only [hDeq, hH, hSeq, hcr1, hcr2, hff, hg1, hh, hloss, ho, hpeq, hres, hsc2, hsf, hyd, hyy1, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
          · linarith only [hDeq, hP, hcf, hcr1, hdl, hep0, hloss, hm, hoy1, hpeq, hsc2, hsf, hyd, hzd0, hzz]
          · linarith only [hDeq, hSeq, hcr1, hff, hh, hloss, ho, hoy1, hpeq, hres, hsc2, hsf, hyd, hyy1, hzd, hzz]
        · linarith only [hDeq, hH, hSeq, hcr1, hff, hg1, hh, hloss, ho, hpeq, hres, hsc2, hsf, hyd, hyy1, hzz]
        · linarith only [hDeq, hH, hSeq, hcr1, hcr2, hff, hg1, hh, hloss, ho, hpeq, hres, hsc2, hsf, hyd, hyy1, hzz]
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · linarith only [hDeq, hH, hSeq, ha, hep1, hff, hg1, hloss, hm, hp, hpb1, hpeq, hres, hsc2, hsf, hwp, hyd, hyy1, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · linarith only [hDeq, hH, hSeq, ha, hcr1, hg1, hloss, hm, ho, hp, hpeq, hres, hsc2, hsf, hwr, hyd, hzd, hzz]
        · linarith only [hDeq, hH, hcr1, hcr2, hdl, hep0, hff, hg1, hh, ho, hp, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · linarith only [hDeq, hH, hcr1, hcr2, hdl, hep0, hff, hg1, hh, ho, hp, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · linarith only [hDeq, hH, hSeq, ha, hcr1, hg1, hloss, hm, ho, hp, hpeq, hres, hsc2, hsf, hwr, hyd, hzd, hzz]
        · linarith only [hDeq, hH, hcr1, hcr2, hdl, hep0, hff, hg1, hh, ho, hp, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · linarith only [hDeq, hH, hcr1, hcr2, hdl, hep0, hff, hg1, hh, ho, hp, hsf, hwr, hyd, hyy1, hzd0, hzz]
  · rcases hpe with ⟨hp, hpl⟩ | hp
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
          · linarith only [hDeq, hP, hcf, hcr1, hdl, hep0, hloss, hoy1, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
          · linarith only [hDeq, ha, hcr1, hdl, hep0, hff, hloss, hoy1, hp, hpb1, hpeq, hsc2, hsf, hwr, hyd, hyy1, hzd, hzz]
        · linarith only [hDeq, hH, ha, hcr1, hcr2, hdl, hep1, hff, hg1, hp, hpb1, hpl, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · linarith only [hDeq, hH, ha, hcr1, hcr2, hdl, hep1, hff, hg1, hp, hpb1, hpl, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
          · linarith only [hDeq, hP, hcf, hcr1, hdl, hep0, hloss, hoy1, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
          · linarith only [hDeq, hcr1, hdl, hep0, hloss, ho, hoy1, hp, hpeq, hsc2, hsf, hwr, hyd, hzd, hzz]
        · linarith only [hDeq, hH, hcr1, hcr2, hdl, hep0, hff, hg1, hh, ho, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · linarith only [hDeq, hH, hcr1, hcr2, hdl, hep0, hff, hg1, hh, ho, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
          · linarith only [hDeq, hP, hcf, hcr1, hdl, hep0, hloss, hoy1, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
          · linarith only [hDeq, hcr1, hdl, hep0, hloss, ho, hoy1, hp, hpeq, hsc2, hsf, hwr, hyd, hzd, hzz]
        · linarith only [hDeq, hH, hcr1, hcr2, hdl, hep0, hff, hg1, hh, ho, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · linarith only [hDeq, hH, hcr1, hcr2, hdl, hep0, hff, hg1, hh, ho, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · linarith only [hDeq, hH, hSeq, ha, hcf, hg1, hloss, hmcap, hmp, ho, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hyd, hzz]
      · linarith only [hDeq, hH, hP, ha, hcf, hdl, hep0, hff, hg1, hloss, hmp, ho, hp, hpb2, hpeq, hsc2, hsf, hwr, hyd, hyy0, hzz]
      · linarith only [hDeq, hH, hP, ha, hcf, hdl, hep0, hff, hg1, hloss, hmp, ho, hp, hpb2, hpeq, hsc2, hsf, hwr, hyd, hyy0, hzz]

private theorem logNew6418_three_away_pos
    (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb : ℤ)
    (ha : 0 ≤ a) (hh : 0 ≤ h) (ho : 0 ≤ o) (hg : 0 ≤ g) (hg1_0 : 0 ≤ g1)
    (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) (hP : 0 ≤ P) (hwp : 0 ≤ wp) (hm : 0 ≤ m)
    (ha1 : a = 1) (hh2 : 2 ≤ h) (hmcap : m ≤ 2 * th - 4) (hres : 18 ≤ a + zz + 4 * sc)
    (hyy : yy = 0 ∨ yy = 1) (hff : a + h = 2 * o + yy) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g)
    (hep : 2 * ep - m = 0 ∨ 2 * ep - m = 1) (hdl : 2 * ep + 4 ≤ k)
    (hsc : (2 * m ≤ th ∧ loss ≤ 0) ∨ (th ≤ 2 * m ∧ loss ≤ 2 * m - th))
    (hpe : (ep ≤ th - m ∧ ep ≤ a + 2 * R) ∨ th - m - a = 2 * R)
    (hmp : g - R - pb ≤ P)
    (hpb : (th - ep - h ≤ 0 ∧ pb = 0) ∨ (0 ≤ th - ep - h ∧ 2 * pb - (th - ep - h) = 0) ∨ (0 ≤ th - ep - h ∧ 2 * pb - (th - ep - h) = 1))
    (hcf : P = e2 + 2 * wp)
    (hcr : (wp = g + zd ∧ g + zd ≤ g1 + yd) ∨ (wp = g1 + yd ∧ g1 + yd ≤ g + zd) ∨ (g + zd = g1 + yd ∧ g + zd ≤ wp))
    (hpeq : fw = wp + (R - g1)) (hdeq : k = 2 * kr)
    (hloss : loss = -(o + 2 * fw)) (hDeq : x = e2 + wp) (hVeq : Vv = kr - 2 * x)
    (hSeq : sc = k + R - g1)
    (horigY : (g = 0 ∧ yy = 0) ∨ (1 ≤ g ∧ yy = 1))
    (H : ℤ) (hH : 32 ≤ H)
    (hg1 : g1 = 0) (hzz : zz = 0) :
    4 * g1 - 2 * R - k - 10 * x - 2 * zz + 2 * (3 * kr - 2 * x - sc - zz) ≤ (-10) := by
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
  · 
    rcases hpe with ⟨hp, hpl⟩ | hp
    · 
      rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · 
        rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · linarith only [hDeq, hSeq, ha1, hcr1, hdeq, hep0, hg1, hm, hmcap, hpl, hsf, hwr, hzd, hzz]
        · 
          rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
          · linarith only [hDeq, hSeq, ha1, hdeq, hep0, hg1, hm, hmcap, hoy1, hpl, hsf, hwp, hwr, hzz]
          · omega
        · linarith only [hDeq, hSeq, ha1, hcr2, hdeq, hep0, hg1, hm, hmcap, hpl, hsf, hwr, hzd, hzz]
      · 
        rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · linarith only [hDeq, hSeq, ha1, hcr1, hdeq, hep0, hg1, hm, hmcap, hpl, hsf, hwr, hzd, hzz]
        · 
          rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
          · linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, ha1, hh2, hmcap, hres, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hdl, hmp, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, hH, hg1, hzz, hsc1, hsc2, hp, hpl, hpb1, hpb2, hcr1, hcr2, hoy1, hoy2]
          · omega
        · linarith only [hDeq, hSeq, ha1, hcr2, hdeq, hep0, hg1, hm, hmcap, hpl, hsf, hwr, hzd, hzz]
      · 
        rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · linarith only [hDeq, hSeq, ha1, hcr1, hdeq, hep0, hg1, hm, hmcap, hpl, hsf, hwr, hzd, hzz]
        · 
          rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
          · linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, ha1, hh2, hmcap, hres, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hdl, hmp, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, hH, hg1, hzz, hsc1, hsc2, hp, hpl, hpb1, hpb2, hcr1, hcr2, hoy1, hoy2]
          · omega
        · linarith only [hDeq, hSeq, ha1, hcr2, hdeq, hep0, hg1, hm, hmcap, hpl, hsf, hwr, hzd, hzz]
    · 
      rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · 
        rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · linarith only [hDeq, hSeq, ha1, hcr1, hdeq, hg1, hm, hmcap, hp, hsf, hwr, hzd, hzz]
        · 
          rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
          · linarith only [hDeq, hSeq, ha1, hdeq, hg1, hm, hmcap, hoy1, hp, hsf, hwp, hwr, hzz]
          · omega
        · linarith only [hDeq, hSeq, ha1, hcr2, hdeq, hg1, hm, hmcap, hp, hsf, hwr, hzd, hzz]
      · 
        rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · linarith only [hDeq, hSeq, ha1, hcr1, hdeq, hg1, hm, hmcap, hp, hsf, hwr, hzd, hzz]
        · 
          rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
          · linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, ha1, hh2, hmcap, hres, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hdl, hmp, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, hH, hg1, hzz, hsc1, hsc2, hp, hpb1, hpb2, hcr1, hcr2, hoy1, hoy2]
          · omega
        · linarith only [hDeq, hSeq, ha1, hcr2, hdeq, hg1, hm, hmcap, hp, hsf, hwr, hzd, hzz]
      · 
        rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · linarith only [hDeq, hSeq, ha1, hcr1, hdeq, hg1, hm, hmcap, hp, hsf, hwr, hzd, hzz]
        · 
          rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
          · linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, ha1, hh2, hmcap, hres, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hdl, hmp, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, hH, hg1, hzz, hsc1, hsc2, hp, hpb1, hpb2, hcr1, hcr2, hoy1, hoy2]
          · omega
        · linarith only [hDeq, hSeq, ha1, hcr2, hdeq, hg1, hm, hmcap, hp, hsf, hwr, hzd, hzz]
  · 
    rcases hpe with ⟨hp, hpl⟩ | hp
    · 
      rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · 
        rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · linarith only [hDeq, hSeq, ha1, hcr1, hdeq, hep0, hg1, hmcap, hpl, hsc1, hsf, hwr, hzd, hzz]
        · 
          rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
          · linarith only [hDeq, hSeq, ha1, hdeq, hep0, hg1, hmcap, hoy1, hpl, hsc1, hsf, hwp, hwr, hzz]
          · omega
        · linarith only [hDeq, hSeq, ha1, hcr2, hdeq, hep0, hg1, hmcap, hpl, hsc1, hsf, hwr, hzd, hzz]
      · 
        rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · linarith only [hDeq, hSeq, ha1, hcr1, hdeq, hep0, hg1, hmcap, hpl, hsc1, hsf, hwr, hzd, hzz]
        · 
          rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
          · linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, ha1, hh2, hmcap, hres, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hdl, hmp, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, hH, hg1, hzz, hsc1, hsc2, hp, hpl, hpb1, hpb2, hcr1, hcr2, hoy1, hoy2]
          · omega
        · linarith only [hDeq, hSeq, ha1, hcr2, hdeq, hep0, hg1, hmcap, hpl, hsc1, hsf, hwr, hzd, hzz]
      · 
        rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · linarith only [hDeq, hSeq, ha1, hcr1, hdeq, hep0, hg1, hmcap, hpl, hsc1, hsf, hwr, hzd, hzz]
        · 
          rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
          · linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, ha1, hh2, hmcap, hres, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hdl, hmp, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, hH, hg1, hzz, hsc1, hsc2, hp, hpl, hpb1, hpb2, hcr1, hcr2, hoy1, hoy2]
          · omega
        · linarith only [hDeq, hSeq, ha1, hcr2, hdeq, hep0, hg1, hmcap, hpl, hsc1, hsf, hwr, hzd, hzz]
    · 
      rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · 
        rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · linarith only [hDeq, hSeq, ha1, hcr1, hdeq, hg1, hmcap, hp, hsc1, hsf, hwr, hzd, hzz]
        · 
          rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
          · linarith only [hDeq, hSeq, ha1, hdeq, hg1, hmcap, hoy1, hp, hsc1, hsf, hwp, hwr, hzz]
          · omega
        · linarith only [hDeq, hSeq, ha1, hcr2, hdeq, hg1, hmcap, hp, hsc1, hsf, hwr, hzd, hzz]
      · 
        rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · linarith only [hDeq, hSeq, ha1, hcr1, hdeq, hg1, hmcap, hp, hsc1, hsf, hwr, hzd, hzz]
        · 
          rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
          · linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, ha1, hh2, hmcap, hres, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hdl, hmp, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, hH, hg1, hzz, hsc1, hsc2, hp, hpb1, hpb2, hcr1, hcr2, hoy1, hoy2]
          · omega
        · linarith only [hDeq, hSeq, ha1, hcr2, hdeq, hg1, hmcap, hp, hsc1, hsf, hwr, hzd, hzz]
      · 
        rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · linarith only [hDeq, hSeq, ha1, hcr1, hdeq, hg1, hmcap, hp, hsc1, hsf, hwr, hzd, hzz]
        · 
          rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
          · linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, ha1, hh2, hmcap, hres, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hdl, hmp, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, hH, hg1, hzz, hsc1, hsc2, hp, hpb1, hpb2, hcr1, hcr2, hoy1, hoy2]
          · omega
        · linarith only [hDeq, hSeq, ha1, hcr2, hdeq, hg1, hmcap, hp, hsc1, hsf, hwr, hzd, hzz]

private theorem logNew6418_three_away_neg
    (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb : ℤ)
    (ha : 0 ≤ a) (hh : 0 ≤ h) (ho : 0 ≤ o) (hg : 0 ≤ g) (hg1_0 : 0 ≤ g1)
    (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) (hP : 0 ≤ P) (hwp : 0 ≤ wp) (hm : 0 ≤ m)
    (ha1 : a = 1) (hh2 : 2 ≤ h) (hmcap : m ≤ 2 * th - 4) (hres : 18 ≤ a + zz + 4 * sc)
    (hyy : yy = 0 ∨ yy = 1) (hff : a + h = 2 * o + yy) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g)
    (hep : 2 * ep - m = 0 ∨ 2 * ep - m = 1) (hdl : 2 * ep + 4 ≤ k)
    (hsc : (2 * m ≤ th ∧ loss ≤ 0) ∨ (th ≤ 2 * m ∧ loss ≤ 2 * m - th))
    (hpe : (ep ≤ th - m ∧ ep ≤ a + 2 * R) ∨ th - m - a = 2 * R)
    (hmp : g - R - pb ≤ P)
    (hpb : (th - ep - h ≤ 0 ∧ pb = 0) ∨ (0 ≤ th - ep - h ∧ 2 * pb - (th - ep - h) = 0) ∨ (0 ≤ th - ep - h ∧ 2 * pb - (th - ep - h) = 1))
    (hcf : P = e2 + 2 * wp)
    (hcr : (wp = g + zd ∧ g + zd ≤ g1 + yd) ∨ (wp = g1 + yd ∧ g1 + yd ≤ g + zd) ∨ (g + zd = g1 + yd ∧ g + zd ≤ wp))
    (hpeq : fw = wp + (R - g1)) (hdeq : k = 2 * kr)
    (hloss : loss = -(o + 2 * fw)) (hDeq : x = e2 + wp) (hVeq : Vv = kr - 2 * x)
    (hSeq : sc = k + R - g1)
    (horigY : (g = 0 ∧ yy = 0) ∨ (1 ≤ g ∧ yy = 1))
    (H : ℤ) (hH : 32 ≤ H)
    (hg1 : g1 = 0) (hzz : zz = 0) :
    4 * g1 - 2 * R - k - 10 * x - 2 * zz - 2 * (3 * kr - 2 * x - sc - zz) ≤ (-10) := by
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  linarith only [hDeq, hSeq, ha1, hdeq, hdl, hep0, hff, hg1, hh2, hm, hsf, hwp, hyy1, hzz]

private theorem logNew6418_three_near_A
    (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb : ℤ)
    (ha : 0 ≤ a) (hh : 0 ≤ h) (ho : 0 ≤ o) (hg : 0 ≤ g) (hg1_0 : 0 ≤ g1)
    (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) (hP : 0 ≤ P) (hwp : 0 ≤ wp) (hm : 0 ≤ m)
    (ha1 : a = 1) (hh2 : 2 ≤ h) (hmcap : m ≤ 2 * th - 4) (hres : 18 ≤ a + zz + 4 * sc)
    (hyy : yy = 0 ∨ yy = 1) (hff : a + h = 2 * o + yy) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g)
    (hep : 2 * ep - m = 0 ∨ 2 * ep - m = 1) (hdl : 2 * ep + 4 ≤ k)
    (hsc : (2 * m ≤ th ∧ loss ≤ 0) ∨ (th ≤ 2 * m ∧ loss ≤ 2 * m - th))
    (hpe : (ep ≤ th - m ∧ ep ≤ a + 2 * R) ∨ th - m - a = 2 * R)
    (hmp : g - R - pb ≤ P)
    (hpb : (th - ep - h ≤ 0 ∧ pb = 0) ∨ (0 ≤ th - ep - h ∧ 2 * pb - (th - ep - h) = 0) ∨ (0 ≤ th - ep - h ∧ 2 * pb - (th - ep - h) = 1))
    (hcf : P = e2 + 2 * wp)
    (hcr : (wp = g + zd ∧ g + zd ≤ g1 + yd) ∨ (wp = g1 + yd ∧ g1 + yd ≤ g + zd) ∨ (g + zd = g1 + yd ∧ g + zd ≤ wp))
    (hpeq : fw = wp + (R - g1)) (hdeq : k = 2 * kr)
    (hloss : loss = -(o + 2 * fw)) (hDeq : x = e2 + wp) (hVeq : Vv = kr - 2 * x)
    (hSeq : sc = k + R - g1)
    (horigY : (g = 0 ∧ yy = 0) ∨ (1 ≤ g ∧ yy = 1))
    (H : ℤ) (hH : 32 ≤ H)
    (hg1 : H ≤ g1) (hzd0 : zd = 0) (hzz : zz = 1) :
    4 * g1 - 2 * R - k - 10 * x - 2 * zz - 2 * (zd + a + 2 * g1 - 6 * x + sc - 2 * Vv - zz) ≤ (-10) := by
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
  · linarith only [hDeq, hH, hSeq, hVeq, ha1, hdeq, hff, hg1, hh2, hloss, hpeq, hres, hsc2, hsf, hwp, hyy1, hzd, hzz]
  · 
    rcases hpe with ⟨hp, hpl⟩ | hp
    · linarith only [hDeq, hH, hSeq, hVeq, ha1, hdeq, hdl, hep0, hff, hg1, hh2, hloss, hp, hpeq, hsc2, hsf, hwp, hyy1, hzd, hzz]
    · 
      rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · 
        rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · linarith only [hDeq, hSeq, hVeq, ha1, hcr1, hdeq, hdl, hep0, hloss, hmcap, hp, hpeq, hsc2, hsf, hwr, hzd, hzz]
        · linarith only [hDeq, hH, hSeq, hVeq, ha1, hcr1, hdeq, hdl, hep0, hff, hg1, hh2, hmcap, hp, hsf, hyd, hyy1, hzd, hzz]
        · linarith only [hDeq, hH, hSeq, hVeq, ha1, hcr1, hcr2, hdeq, hdl, hep0, hff, hg1, hmcap, hp, hpb1, hsf, hyd, hyy1, hzd, hzz]
      · 
        rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · linarith only [hDeq, hSeq, hVeq, ha1, hcr1, hdeq, hdl, hep0, hloss, hmcap, hp, hpeq, hsc2, hsf, hwr, hzd, hzz]
        · linarith only [hDeq, hH, hSeq, hVeq, ha1, hcr1, hdeq, hdl, hep0, hff, hg1, hh2, hmcap, hp, hsf, hyd, hyy1, hzd, hzz]
        · linarith only [hDeq, hH, hSeq, hVeq, ha1, hcr1, hcr2, hdeq, hdl, hep0, hff, hg1, hh2, hmcap, hp, hsf, hyd, hyy1, hzd, hzz]
      · 
        rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · linarith only [hDeq, hSeq, hVeq, ha1, hcr1, hdeq, hdl, hep0, hloss, hmcap, hp, hpeq, hsc2, hsf, hwr, hzd, hzz]
        · linarith only [hDeq, hH, hSeq, hVeq, ha1, hcr1, hdeq, hdl, hep0, hff, hg1, hh2, hmcap, hp, hsf, hyd, hyy1, hzd, hzz]
        · linarith only [hDeq, hH, hSeq, hVeq, ha1, hcr1, hcr2, hdeq, hdl, hep0, hff, hg1, hh2, hmcap, hp, hsf, hyd, hyy1, hzd, hzz]

private theorem logNew6418_three_near_B
    (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb : ℤ)
    (ha : 0 ≤ a) (hh : 0 ≤ h) (ho : 0 ≤ o) (hg : 0 ≤ g) (hg1_0 : 0 ≤ g1)
    (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) (hP : 0 ≤ P) (hwp : 0 ≤ wp) (hm : 0 ≤ m)
    (ha1 : a = 1) (hh2 : 2 ≤ h) (hmcap : m ≤ 2 * th - 4) (hres : 18 ≤ a + zz + 4 * sc)
    (hyy : yy = 0 ∨ yy = 1) (hff : a + h = 2 * o + yy) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g)
    (hep : 2 * ep - m = 0 ∨ 2 * ep - m = 1) (hdl : 2 * ep + 4 ≤ k)
    (hsc : (2 * m ≤ th ∧ loss ≤ 0) ∨ (th ≤ 2 * m ∧ loss ≤ 2 * m - th))
    (hpe : (ep ≤ th - m ∧ ep ≤ a + 2 * R) ∨ th - m - a = 2 * R)
    (hmp : g - R - pb ≤ P)
    (hpb : (th - ep - h ≤ 0 ∧ pb = 0) ∨ (0 ≤ th - ep - h ∧ 2 * pb - (th - ep - h) = 0) ∨ (0 ≤ th - ep - h ∧ 2 * pb - (th - ep - h) = 1))
    (hcf : P = e2 + 2 * wp)
    (hcr : (wp = g + zd ∧ g + zd ≤ g1 + yd) ∨ (wp = g1 + yd ∧ g1 + yd ≤ g + zd) ∨ (g + zd = g1 + yd ∧ g + zd ≤ wp))
    (hpeq : fw = wp + (R - g1)) (hdeq : k = 2 * kr)
    (hloss : loss = -(o + 2 * fw)) (hDeq : x = e2 + wp) (hVeq : Vv = kr - 2 * x)
    (hSeq : sc = k + R - g1)
    (horigY : (g = 0 ∧ yy = 0) ∨ (1 ≤ g ∧ yy = 1))
    (H : ℤ) (hH : 32 ≤ H)
    (hg1 : H ≤ g1) (hzd0 : zd = 0) (hzz : zz = 1) :
    4 * g1 - 2 * R - k - 10 * x - 2 * zz - 2 * (g1 + yd - wp) ≤ (-10) := by
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
  · 
    rcases hpe with ⟨hp, hpl⟩ | hp
    · 
      rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · 
        rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · 
          rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
          · linarith only [hDeq, hSeq, ha1, hcr1, hloss, hm, hmcap, hoy1, hpeq, hres, hsc2, hsf, hwr, hyd, hzd, hzz]
          · linarith only [hDeq, ha1, hcr1, hdl, hff, hh2, hloss, hoy1, hpb1, hpeq, hsc2, hsf, hwr, hyd, hyy1, hzd, hzz]
        · linarith only [hDeq, hH, ha1, hcr1, hcr2, hdl, hep1, hff, hg1, hpb1, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · linarith only [hDeq, hH, ha1, hcr1, hcr2, hdl, hep1, hff, hg1, hpb1, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · 
        rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · 
          rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
          · linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, ha1, hh2, hmcap, hres, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hdl, hmp, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, hH, hg1, hzd0, hzz, hsc1, hsc2, hp, hpl, hpb1, hpb2, hcr1, hcr2, hoy1, hoy2]
          · linarith only [hDeq, hSeq, ha1, hcr1, hff, hh2, hloss, hoy1, hpeq, hres, hsc2, hsf, hyd, hyy1, hzd, hzz]
        · linarith only [hDeq, hH, hSeq, ha1, hcr1, hep0, hff, hg1, hh2, hm, hpl, hres, hsf, hyd, hyy1, hzz]
        · linarith only [hDeq, hH, hSeq, ha1, hcr1, hcr2, hff, hg1, hh2, hloss, hpeq, hres, hsc2, hsf, hyd, hyy1, hzz]
      · 
        rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · 
          rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
          · linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, ha1, hh2, hmcap, hres, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hdl, hmp, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, hH, hg1, hzd0, hzz, hsc1, hsc2, hp, hpl, hpb1, hpb2, hcr1, hcr2, hoy1, hoy2]
          · linarith only [hDeq, hSeq, ha1, hcr1, hff, hh2, hloss, hoy1, hpeq, hres, hsc2, hsf, hyd, hyy1, hzd, hzz]
        · linarith only [hDeq, hH, hSeq, ha1, hcr1, hep0, hff, hg1, hh2, hm, hpl, hres, hsf, hyd, hyy1, hzz]
        · linarith only [hDeq, hH, hSeq, ha1, hcr1, hcr2, hff, hg1, hh2, hloss, hpeq, hres, hsc2, hsf, hyd, hyy1, hzz]
    · 
      rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · linarith only [hDeq, hH, hSeq, ha1, hep1, hff, hg1, hloss, hm, hp, hpb1, hpeq, hres, hsc2, hsf, hwp, hyd, hyy1, hzz]
      · 
        rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · linarith only [hDeq, hH, hSeq, ha1, hcr1, hff, hg1, hh2, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hyd, hyy1, hzd, hzz]
        · linarith only [hDeq, hH, ha1, hcr1, hcr2, hdl, hep0, hff, hg1, hh2, hp, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · linarith only [hDeq, hH, ha1, hcr1, hcr2, hdl, hep0, hff, hg1, hh2, hp, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · 
        rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · linarith only [hDeq, hH, hSeq, ha1, hcr1, hff, hg1, hh2, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hyd, hyy1, hzd, hzz]
        · linarith only [hDeq, hH, ha1, hcr1, hcr2, hdl, hep0, hff, hg1, hh2, hp, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · linarith only [hDeq, hH, ha1, hcr1, hcr2, hdl, hep0, hff, hg1, hh2, hp, hsf, hwr, hyd, hyy1, hzd0, hzz]
  · 
    rcases hpe with ⟨hp, hpl⟩ | hp
    · 
      rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · 
        rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · linarith only [hDeq, ha1, hcr1, hdl, hep0, hff, hh2, hloss, hmcap, hpeq, hsc1, hsc2, hsf, hwr, hyd, hyy1, hzd, hzz]
        · linarith only [hDeq, hH, ha1, hcr1, hcr2, hdl, hep1, hff, hg1, hp, hpb1, hpl, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · linarith only [hDeq, hH, ha1, hcr1, hcr2, hdl, hep1, hff, hg1, hp, hpb1, hpl, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · 
        rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · linarith only [hDeq, ha1, hcr1, hdl, hep0, hff, hh2, hloss, hmcap, hpeq, hsc1, hsc2, hsf, hwr, hyd, hyy1, hzd, hzz]
        · linarith only [hDeq, hH, ha1, hcr1, hcr2, hdl, hep0, hff, hg1, hh2, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · linarith only [hDeq, hH, ha1, hcr1, hcr2, hdl, hep0, hff, hg1, hh2, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · 
        rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · linarith only [hDeq, ha1, hcr1, hdl, hep0, hff, hh2, hloss, hmcap, hpeq, hsc1, hsc2, hsf, hwr, hyd, hyy1, hzd, hzz]
        · linarith only [hDeq, hH, ha1, hcr1, hcr2, hdl, hep0, hff, hg1, hh2, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · linarith only [hDeq, hH, ha1, hcr1, hcr2, hdl, hep0, hff, hg1, hh2, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
    · 
      rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · linarith only [hDeq, hH, ha1, hcf, hdl, hep0, hff, hg1, hh2, hloss, hmcap, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hyd, hyy1, hzz]
      · linarith only [hDeq, hH, ha1, hcf, hdl, hep0, hff, hg1, hh2, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwp, hwr, hyd, hyy1, hzz]
      · linarith only [hDeq, hH, ha1, hcf, hdl, hep0, hff, hg1, hh2, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwp, hwr, hyd, hyy1, hzz]

private theorem logNew6418_one_away_pos
    (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb : ℤ)
    (ha : 0 ≤ a) (hh : (-1 : ℤ) ≤ h) (ho : (-1 : ℤ) ≤ o) (hg : 0 ≤ g) (hg1_0 : 0 ≤ g1)
    (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) (hP : 0 ≤ P) (hwp : 0 ≤ wp) (hm : 0 ≤ m)
    (hmcap : m ≤ 2 * th) (hres : -10 ≤ a + zz + 4 * sc)
    (hyy : yy = 0 ∨ yy = 1) (hff : a + h = 2 * o + yy) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g)
    (hep : 2 * ep - m = 0 ∨ 2 * ep - m = 1) (hdl : 2 * ep ≤ k + 2)
    (hsc : (2 * m ≤ th ∧ loss ≤ 2) ∨ (th ≤ 2 * m ∧ loss ≤ 2 * m - th + 2))
    (hpe : (ep ≤ th - m ∧ ep ≤ a + 2 * R + 1) ∨ th - m - a = 2 * R + 1)
    (hmp : g - R - pb ≤ P + 1)
    (hpb : (th - ep - h ≤ 1 ∧ pb = 0) ∨ (1 ≤ th - ep - h ∧ 2 * pb - (th - ep - h) = -1) ∨ (1 ≤ th - ep - h ∧ 2 * pb - (th - ep - h) = 0))
    (hcf : P = e2 + 2 * wp)
    (hcr : (wp = g + zd ∧ g + zd ≤ g1 + yd) ∨ (wp = g1 + yd ∧ g1 + yd ≤ g + zd) ∨ (g + zd = g1 + yd ∧ g + zd ≤ wp))
    (hpeq : fw = wp + (R - g1)) (hdeq : k = 2 * kr)
    (hloss : loss = -(o + 2 * fw)) (hDeq : x = e2 + wp) (hVeq : Vv = kr - 2 * x)
    (hSeq : sc = k + R - g1)
    (horigY : (g = 0 ∧ yy = 0) ∨ (1 ≤ g ∧ yy = 1))
    (H : ℤ) (hH : 32 ≤ H)
    (hg1 : g1 = 0) (hzz : zz = 0) :
    4 * g1 - 2 * R - k - 10 * x - 2 * zz + 2 * (3 * kr - 2 * x - sc - zz) ≤ (6) := by
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
  · rcases hpe with ⟨hp, hpl⟩ | hp
    · linarith only [hDeq, hP, hSeq, hcf, hdeq, hep0, hff, hg1, hh, hloss, hm, hpeq, hpl, hsc2, hsf, hyy1, hzz]
    · linarith only [hDeq, hP, hSeq, hcf, hdeq, hff, hg1, hh, hloss, hmcap, hp, hpeq, hsc1, hsc2, hsf, hyy1, hzz]
  · rcases hpe with ⟨hp, hpl⟩ | hp
    · linarith only [hDeq, hP, hSeq, hcf, hdeq, hep0, hff, hg1, hh, hloss, hm, hmcap, hpeq, hpl, hsc2, hsf, hyy1, hzz]
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · linarith only [hDeq, hP, hSeq, ha, hcf, hdeq, hff, hg1, hh, hmcap, hmp, hp, hpb2, hsf, hwr, hyy1, hzz]
      · linarith only [hDeq, hP, hSeq, ha, hcf, hdeq, hep0, hff, hg1, hh, hmcap, hmp, hp, hpb2, hsf, hwr, hyy1, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · linarith only [hDeq, hSeq, hcf, hcr1, hdeq, hep0, hg1, hh, hloss, hmcap, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzd, hzz]
        · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
          · linarith only [hDeq, hSeq, hdeq, hff, hg1, hh, hm, hmcap, hoy1, hoy2, hp, hsf, hwp, hwr, hzz]
          · omega
        · linarith only [hDeq, hSeq, hcf, hcr2, hdeq, hep0, hg1, hh, hloss, hmcap, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzd, hzz]

private theorem logNew6418_one_away_neg
    (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb : ℤ)
    (ha : 0 ≤ a) (hh : (-1 : ℤ) ≤ h) (ho : (-1 : ℤ) ≤ o) (hg : 0 ≤ g) (hg1_0 : 0 ≤ g1)
    (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) (hP : 0 ≤ P) (hwp : 0 ≤ wp) (hm : 0 ≤ m)
    (hmcap : m ≤ 2 * th) (hres : -10 ≤ a + zz + 4 * sc)
    (hyy : yy = 0 ∨ yy = 1) (hff : a + h = 2 * o + yy) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g)
    (hep : 2 * ep - m = 0 ∨ 2 * ep - m = 1) (hdl : 2 * ep ≤ k + 2)
    (hsc : (2 * m ≤ th ∧ loss ≤ 2) ∨ (th ≤ 2 * m ∧ loss ≤ 2 * m - th + 2))
    (hpe : (ep ≤ th - m ∧ ep ≤ a + 2 * R + 1) ∨ th - m - a = 2 * R + 1)
    (hmp : g - R - pb ≤ P + 1)
    (hpb : (th - ep - h ≤ 1 ∧ pb = 0) ∨ (1 ≤ th - ep - h ∧ 2 * pb - (th - ep - h) = -1) ∨ (1 ≤ th - ep - h ∧ 2 * pb - (th - ep - h) = 0))
    (hcf : P = e2 + 2 * wp)
    (hcr : (wp = g + zd ∧ g + zd ≤ g1 + yd) ∨ (wp = g1 + yd ∧ g1 + yd ≤ g + zd) ∨ (g + zd = g1 + yd ∧ g + zd ≤ wp))
    (hpeq : fw = wp + (R - g1)) (hdeq : k = 2 * kr)
    (hloss : loss = -(o + 2 * fw)) (hDeq : x = e2 + wp) (hVeq : Vv = kr - 2 * x)
    (hSeq : sc = k + R - g1)
    (horigY : (g = 0 ∧ yy = 0) ∨ (1 ≤ g ∧ yy = 1))
    (H : ℤ) (hH : 32 ≤ H)
    (hg1 : g1 = 0) (hzz : zz = 0) :
    4 * g1 - 2 * R - k - 10 * x - 2 * zz - 2 * (3 * kr - 2 * x - sc - zz) ≤ (6) := by
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  linarith only [hDeq, hP, hSeq, hcf, hdeq, hdl, hep0, hg1, hm, ho, hsf, hzz]

private theorem logNew6418_one_near_A
    (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb : ℤ)
    (ha : 0 ≤ a) (hh : (-1 : ℤ) ≤ h) (ho : (-1 : ℤ) ≤ o) (hg : 0 ≤ g) (hg1_0 : 0 ≤ g1)
    (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) (hP : 0 ≤ P) (hwp : 0 ≤ wp) (hm : 0 ≤ m)
    (hmcap : m ≤ 2 * th) (hres : -10 ≤ a + zz + 4 * sc)
    (hyy : yy = 0 ∨ yy = 1) (hff : a + h = 2 * o + yy) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g)
    (hep : 2 * ep - m = 0 ∨ 2 * ep - m = 1) (hdl : 2 * ep ≤ k + 2)
    (hsc : (2 * m ≤ th ∧ loss ≤ 2) ∨ (th ≤ 2 * m ∧ loss ≤ 2 * m - th + 2))
    (hpe : (ep ≤ th - m ∧ ep ≤ a + 2 * R + 1) ∨ th - m - a = 2 * R + 1)
    (hmp : g - R - pb ≤ P + 1)
    (hpb : (th - ep - h ≤ 1 ∧ pb = 0) ∨ (1 ≤ th - ep - h ∧ 2 * pb - (th - ep - h) = -1) ∨ (1 ≤ th - ep - h ∧ 2 * pb - (th - ep - h) = 0))
    (hcf : P = e2 + 2 * wp)
    (hcr : (wp = g + zd ∧ g + zd ≤ g1 + yd) ∨ (wp = g1 + yd ∧ g1 + yd ≤ g + zd) ∨ (g + zd = g1 + yd ∧ g + zd ≤ wp))
    (hpeq : fw = wp + (R - g1)) (hdeq : k = 2 * kr)
    (hloss : loss = -(o + 2 * fw)) (hDeq : x = e2 + wp) (hVeq : Vv = kr - 2 * x)
    (hSeq : sc = k + R - g1)
    (horigY : (g = 0 ∧ yy = 0) ∨ (1 ≤ g ∧ yy = 1))
    (H : ℤ) (hH : 32 ≤ H)
    (hg1 : H ≤ g1) (hzd0 : zd = 0) (hzz : zz = 1) :
    4 * g1 - 2 * R - k - 10 * x - 2 * zz - 2 * (zd + a + 2 * g1 - 6 * x + sc - 2 * Vv - zz) ≤ (6) := by
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
  · linarith only [hDeq, hH, hP, hSeq, hVeq, ha, hcf, hdeq, hff, hg1, hh, hloss, hpeq, hres, hsc2, hsf, hyy1, hzd, hzz]
  · rcases hpe with ⟨hp, hpl⟩ | hp
    · linarith only [hDeq, hH, hP, hSeq, hVeq, ha, hcf, hdeq, hdl, hep0, hff, hg1, hh, hloss, hp, hpeq, hsc2, hsf, hyy1, hzd, hzz]
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
          · omega
          · omega
        · linarith only [hDeq, hH, hSeq, hVeq, ha, hcr1, hdeq, hdl, hep0, hff, hg1, hh, hmcap, hp, hsf, hyd, hyy1, hzd, hzz]
        · linarith only [hDeq, hH, hSeq, hVeq, ha, hcf, hcr1, hcr2, hdeq, hdl, hep0, hff, hg1, hh, hmp, hp, hpb2, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
          · linarith only [hDeq, hH, hSeq, hVeq, hcf, hcr1, hdeq, hdl, hep0, hff, hg1, hloss, hmp, hoy1, hp, hpb1, hpb2, hpeq, hsc2, hsf, hwr, hyy0, hzd0, hzz]
          · omega
        · linarith only [hDeq, hH, hSeq, hVeq, ha, hcr1, hdeq, hdl, hep0, hff, hg1, hh, hmcap, hp, hsf, hyd, hyy1, hzd, hzz]
        · linarith only [hDeq, hH, hSeq, hVeq, ha, hcf, hcr1, hcr2, hdeq, hdl, hep0, hff, hg1, hh, hmp, hp, hpb2, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
          · linarith only [hDeq, hH, hSeq, hVeq, hcf, hcr1, hdeq, hdl, hep0, hff, hg1, hloss, hmp, hoy1, hp, hpb1, hpb2, hpeq, hsc2, hsf, hwr, hyy0, hzd0, hzz]
          · omega
        · linarith only [hDeq, hH, hSeq, hVeq, ha, hcr1, hdeq, hdl, hep0, hff, hg1, hh, hmcap, hp, hsf, hyd, hyy1, hzd, hzz]
        · linarith only [hDeq, hH, hSeq, hVeq, ha, hcr1, hcr2, hdeq, hdl, hep0, hff, hg1, hh, hmcap, hp, hsf, hyd, hyy1, hzd, hzz]

private theorem logNew6418_one_near_B
    (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb : ℤ)
    (ha : 0 ≤ a) (hh : (-1 : ℤ) ≤ h) (ho : (-1 : ℤ) ≤ o) (hg : 0 ≤ g) (hg1_0 : 0 ≤ g1)
    (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) (hP : 0 ≤ P) (hwp : 0 ≤ wp) (hm : 0 ≤ m)
    (hmcap : m ≤ 2 * th) (hres : -10 ≤ a + zz + 4 * sc)
    (hyy : yy = 0 ∨ yy = 1) (hff : a + h = 2 * o + yy) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g)
    (hep : 2 * ep - m = 0 ∨ 2 * ep - m = 1) (hdl : 2 * ep ≤ k + 2)
    (hsc : (2 * m ≤ th ∧ loss ≤ 2) ∨ (th ≤ 2 * m ∧ loss ≤ 2 * m - th + 2))
    (hpe : (ep ≤ th - m ∧ ep ≤ a + 2 * R + 1) ∨ th - m - a = 2 * R + 1)
    (hmp : g - R - pb ≤ P + 1)
    (hpb : (th - ep - h ≤ 1 ∧ pb = 0) ∨ (1 ≤ th - ep - h ∧ 2 * pb - (th - ep - h) = -1) ∨ (1 ≤ th - ep - h ∧ 2 * pb - (th - ep - h) = 0))
    (hcf : P = e2 + 2 * wp)
    (hcr : (wp = g + zd ∧ g + zd ≤ g1 + yd) ∨ (wp = g1 + yd ∧ g1 + yd ≤ g + zd) ∨ (g + zd = g1 + yd ∧ g + zd ≤ wp))
    (hpeq : fw = wp + (R - g1)) (hdeq : k = 2 * kr)
    (hloss : loss = -(o + 2 * fw)) (hDeq : x = e2 + wp) (hVeq : Vv = kr - 2 * x)
    (hSeq : sc = k + R - g1)
    (horigY : (g = 0 ∧ yy = 0) ∨ (1 ≤ g ∧ yy = 1))
    (H : ℤ) (hH : 32 ≤ H)
    (hg1 : H ≤ g1) (hzd0 : zd = 0) (hzz : zz = 1) :
    4 * g1 - 2 * R - k - 10 * x - 2 * zz - 2 * (g1 + yd - wp) ≤ (6) := by
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
  · rcases hpe with ⟨hp, hpl⟩ | hp
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
          · linarith only [hDeq, hP, hSeq, hcf, hcr1, hdl, hff, hloss, hoy1, hoy2, hpb1, hpeq, hres, hsc2, hsf, hwr, hyd, hzd0, hzz]
          · linarith only [hDeq, ha, hcr1, hdl, hep1, hff, hloss, hoy1, hp, hpb1, hpeq, hsc2, hsf, hwr, hyd, hyy1, hzd, hzz]
        · linarith only [hDeq, hH, ha, hcr1, hcr2, hdl, hep1, hff, hg1, hpb1, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · linarith only [hDeq, hH, ha, hcr1, hcr2, hdl, hep1, hff, hg1, hpb1, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
          · linarith only [hDeq, hP, hSeq, hcf, hcr1, hff, hh, hloss, hoy1, hoy2, hpeq, hres, hsc2, hsf, hyd, hzd0, hzz]
          · linarith only [hDeq, hSeq, hcr1, hff, hh, hloss, ho, hoy1, hpeq, hres, hsc2, hsf, hyd, hyy1, hzd, hzz]
        · linarith only [hDeq, hH, hSeq, hcr1, hep0, hff, hg1, hh, hm, ho, hpl, hres, hsf, hyd, hyy1, hzz]
        · linarith only [hDeq, hH, hSeq, hcr1, hcr2, hff, hg1, hh, hloss, ho, hpeq, hres, hsc2, hsf, hyd, hyy1, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
          · linarith only [hDeq, hP, hSeq, hcf, hcr1, hff, hh, hloss, hoy1, hoy2, hpeq, hres, hsc2, hsf, hyd, hzd0, hzz]
          · linarith only [hDeq, hSeq, hcr1, hff, hh, hloss, ho, hoy1, hpeq, hres, hsc2, hsf, hyd, hyy1, hzd, hzz]
        · linarith only [hDeq, hH, hSeq, hcr1, hep0, hff, hg1, hh, hm, ho, hpl, hres, hsf, hyd, hyy1, hzz]
        · linarith only [hDeq, hH, hSeq, hcr1, hcr2, hff, hg1, hh, hloss, ho, hpeq, hres, hsc2, hsf, hyd, hyy1, hzz]
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · linarith only [hDeq, hH, hSeq, ha, hep1, hff, hg1, hloss, hm, hp, hpb1, hpeq, hres, hsc2, hsf, hwp, hyd, hyy1, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · linarith only [hDeq, hH, hSeq, ha, hcr1, hff, hg1, hh, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hyd, hyy1, hzd, hzz]
        · linarith only [hDeq, hH, ha, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hp, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · linarith only [hDeq, hH, ha, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hp, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · linarith only [hDeq, hH, hSeq, ha, hcr1, hff, hg1, hh, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hyd, hyy1, hzd, hzz]
        · linarith only [hDeq, hH, ha, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hp, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · linarith only [hDeq, hH, ha, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hp, hsf, hwr, hyd, hyy1, hzd0, hzz]
  · rcases hpe with ⟨hp, hpl⟩ | hp
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
          · linarith only [hDeq, hP, hcf, hcr1, hdl, hep0, hloss, hoy1, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
          · linarith only [hDeq, hSeq, ha, hcr1, hdl, hff, hloss, hoy1, hp, hpb1, hpeq, hres, hsc2, hsf, hwr, hyd, hyy1, hzd, hzz]
        · linarith only [hDeq, hH, ha, hcr1, hcr2, hdl, hep1, hff, hg1, hp, hpb1, hpl, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · linarith only [hDeq, hH, ha, hcr1, hcr2, hdl, hep1, hff, hg1, hp, hpb1, hpl, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
          · linarith only [hDeq, hP, hcf, hcr1, hdl, hep0, hloss, hoy1, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
          · linarith only [hDeq, hSeq, hcr1, hep0, hff, hh, hloss, ho, hoy1, hp, hpeq, hres, hsc2, hsf, hwr, hyd, hyy1, hzd, hzz]
        · linarith only [hDeq, hH, hcr1, hcr2, hdl, hep0, hff, hg1, hh, ho, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · linarith only [hDeq, hH, hcr1, hcr2, hdl, hep0, hff, hg1, hh, ho, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
          · linarith only [hDeq, hP, hcf, hcr1, hdl, hep0, hloss, hoy1, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
          · linarith only [hDeq, hSeq, hcr1, hep0, hff, hh, hloss, ho, hoy1, hp, hpeq, hres, hsc2, hsf, hwr, hyd, hyy1, hzd, hzz]
        · linarith only [hDeq, hH, hcr1, hcr2, hdl, hep0, hff, hg1, hh, ho, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · linarith only [hDeq, hH, hcr1, hcr2, hdl, hep0, hff, hg1, hh, ho, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · linarith only [hDeq, hH, hSeq, ha, hcf, hff, hg1, hh, hloss, hmcap, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hyd, hyy1, hzz]
      · linarith only [hDeq, hH, hP, ha, hcf, hdl, hep0, hff, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hyd, hyy1, hzz]
      · linarith only [hDeq, hH, hP, ha, hcf, hdl, hep0, hff, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hyd, hyy1, hzz]

private theorem logNew6418_zero_away_pos
    (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb : ℤ)
    (ha : 0 ≤ a) (hh : (-1 : ℤ) ≤ h) (ho : (-1 : ℤ) ≤ o) (hg : 0 ≤ g) (hg1_0 : 0 ≤ g1)
    (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) (hP : 0 ≤ P) (hwp : 0 ≤ wp) (hm : 0 ≤ m)
    (hmcap : m ≤ 2 * th) (hres : -11 ≤ a + zz + 4 * sc)
    (hyy : yy = 0 ∨ yy = 1) (hff : a + h = 2 * o + yy) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g)
    (hep : 2 * ep - m = 0 ∨ 2 * ep - m = 1) (hdl : 2 * ep ≤ k + 2)
    (hsc : (2 * m ≤ th ∧ loss ≤ 2) ∨ (th ≤ 2 * m ∧ loss ≤ 2 * m - th + 2))
    (hpe : (ep ≤ th - m ∧ ep ≤ a + 2 * R + 1) ∨ th - m - a = 2 * R + 1)
    (hmp : g - R - pb ≤ P + 1)
    (hpb : (th - ep - h ≤ 1 ∧ pb = 0) ∨ (1 ≤ th - ep - h ∧ 2 * pb - (th - ep - h) = -1) ∨ (1 ≤ th - ep - h ∧ 2 * pb - (th - ep - h) = 0))
    (hcf : P = e2 + 2 * wp)
    (hcr : (wp = g + zd ∧ g + zd ≤ g1 + yd) ∨ (wp = g1 + yd ∧ g1 + yd ≤ g + zd) ∨ (g + zd = g1 + yd ∧ g + zd ≤ wp))
    (hpeq : fw = wp + (R - g1)) (hdeq : k = 2 * kr)
    (hloss : loss = -(o + 2 * fw)) (hDeq : x = e2 + wp) (hVeq : Vv = kr - 2 * x)
    (hSeq : sc = k + R - g1)
    (horigY : (g = 0 ∧ yy = 0) ∨ (1 ≤ g ∧ yy = 1))
    (H : ℤ) (hH : 32 ≤ H)
    (hg1 : g1 = 0) (hzz : zz = 0) :
    4 * g1 - 2 * R - k - 10 * x - 2 * zz + 2 * (3 * kr - 2 * x - sc - zz) ≤ (8) := by
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
  · linarith only [hDeq, hP, hSeq, hcf, hdeq, hg1, hloss, ho, hpeq, hsc2, hsf, hzz]
  · rcases hpe with ⟨hp, hpl⟩ | hp
    · linarith only [hDeq, hP, hSeq, hcf, hdeq, hep0, hff, hg1, hh, hloss, hm, hmcap, hpeq, hpl, hsc2, hsf, hyy1, hzz]
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · linarith only [hDeq, hP, hSeq, ha, hcf, hdeq, hff, hg1, hh, hmcap, hmp, hp, hpb2, hsf, hwr, hyy1, hzz]
      · linarith only [hDeq, hP, hSeq, ha, hcf, hdeq, hep0, hff, hg1, hh, hmcap, hmp, hp, hpb2, hsf, hwr, hyy1, hzz]
      · linarith only [hDeq, hP, hSeq, ha, hcf, hdeq, hep0, hff, hg1, hh, hmcap, hmp, hp, hpb2, hsf, hwr, hyy1, hzz]

private theorem logNew6418_zero_away_neg
    (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb : ℤ)
    (ha : 0 ≤ a) (hh : (-1 : ℤ) ≤ h) (ho : (-1 : ℤ) ≤ o) (hg : 0 ≤ g) (hg1_0 : 0 ≤ g1)
    (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) (hP : 0 ≤ P) (hwp : 0 ≤ wp) (hm : 0 ≤ m)
    (hmcap : m ≤ 2 * th) (hres : -11 ≤ a + zz + 4 * sc)
    (hyy : yy = 0 ∨ yy = 1) (hff : a + h = 2 * o + yy) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g)
    (hep : 2 * ep - m = 0 ∨ 2 * ep - m = 1) (hdl : 2 * ep ≤ k + 2)
    (hsc : (2 * m ≤ th ∧ loss ≤ 2) ∨ (th ≤ 2 * m ∧ loss ≤ 2 * m - th + 2))
    (hpe : (ep ≤ th - m ∧ ep ≤ a + 2 * R + 1) ∨ th - m - a = 2 * R + 1)
    (hmp : g - R - pb ≤ P + 1)
    (hpb : (th - ep - h ≤ 1 ∧ pb = 0) ∨ (1 ≤ th - ep - h ∧ 2 * pb - (th - ep - h) = -1) ∨ (1 ≤ th - ep - h ∧ 2 * pb - (th - ep - h) = 0))
    (hcf : P = e2 + 2 * wp)
    (hcr : (wp = g + zd ∧ g + zd ≤ g1 + yd) ∨ (wp = g1 + yd ∧ g1 + yd ≤ g + zd) ∨ (g + zd = g1 + yd ∧ g + zd ≤ wp))
    (hpeq : fw = wp + (R - g1)) (hdeq : k = 2 * kr)
    (hloss : loss = -(o + 2 * fw)) (hDeq : x = e2 + wp) (hVeq : Vv = kr - 2 * x)
    (hSeq : sc = k + R - g1)
    (horigY : (g = 0 ∧ yy = 0) ∨ (1 ≤ g ∧ yy = 1))
    (H : ℤ) (hH : 32 ≤ H)
    (hg1 : g1 = 0) (hzz : zz = 0) :
    4 * g1 - 2 * R - k - 10 * x - 2 * zz - 2 * (3 * kr - 2 * x - sc - zz) ≤ (8) := by
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  linarith only [hDeq, hP, hSeq, hcf, hdeq, hdl, hep0, hg1, hm, ho, hsf, hzz]

private theorem logNew6418_zero_near_A
    (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb : ℤ)
    (ha : 0 ≤ a) (hh : (-1 : ℤ) ≤ h) (ho : (-1 : ℤ) ≤ o) (hg : 0 ≤ g) (hg1_0 : 0 ≤ g1)
    (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) (hP : 0 ≤ P) (hwp : 0 ≤ wp) (hm : 0 ≤ m)
    (hmcap : m ≤ 2 * th) (hres : -11 ≤ a + zz + 4 * sc)
    (hyy : yy = 0 ∨ yy = 1) (hff : a + h = 2 * o + yy) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g)
    (hep : 2 * ep - m = 0 ∨ 2 * ep - m = 1) (hdl : 2 * ep ≤ k + 2)
    (hsc : (2 * m ≤ th ∧ loss ≤ 2) ∨ (th ≤ 2 * m ∧ loss ≤ 2 * m - th + 2))
    (hpe : (ep ≤ th - m ∧ ep ≤ a + 2 * R + 1) ∨ th - m - a = 2 * R + 1)
    (hmp : g - R - pb ≤ P + 1)
    (hpb : (th - ep - h ≤ 1 ∧ pb = 0) ∨ (1 ≤ th - ep - h ∧ 2 * pb - (th - ep - h) = -1) ∨ (1 ≤ th - ep - h ∧ 2 * pb - (th - ep - h) = 0))
    (hcf : P = e2 + 2 * wp)
    (hcr : (wp = g + zd ∧ g + zd ≤ g1 + yd) ∨ (wp = g1 + yd ∧ g1 + yd ≤ g + zd) ∨ (g + zd = g1 + yd ∧ g + zd ≤ wp))
    (hpeq : fw = wp + (R - g1)) (hdeq : k = 2 * kr)
    (hloss : loss = -(o + 2 * fw)) (hDeq : x = e2 + wp) (hVeq : Vv = kr - 2 * x)
    (hSeq : sc = k + R - g1)
    (horigY : (g = 0 ∧ yy = 0) ∨ (1 ≤ g ∧ yy = 1))
    (H : ℤ) (hH : 32 ≤ H)
    (hg1 : H ≤ g1) (hzd0 : zd = 0) (hzz : zz = 1) :
    4 * g1 - 2 * R - k - 10 * x - 2 * zz - 2 * (zd + a + 2 * g1 - 6 * x + sc - 2 * Vv - zz) ≤ (8) := by
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
  · linarith only [hDeq, hH, hP, hSeq, hVeq, ha, hcf, hdeq, hff, hg1, hh, hloss, hpeq, hres, hsc2, hsf, hyy1, hzd, hzz]
  · rcases hpe with ⟨hp, hpl⟩ | hp
    · linarith only [hDeq, hH, hP, hSeq, hVeq, ha, hcf, hdeq, hdl, hep0, hff, hg1, hh, hloss, hp, hpeq, hsc2, hsf, hyy1, hzd, hzz]
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · linarith only [hDeq, hSeq, hVeq, ha, hcf, hdeq, hdl, hep0, hloss, hmcap, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzd, hzz]
      · linarith only [hDeq, hSeq, hVeq, ha, hcf, hdeq, hep0, hh, hloss, hmcap, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · linarith only [hDeq, hSeq, hVeq, ha, hcr1, hdeq, hloss, hmcap, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
        · linarith only [hDeq, hH, hSeq, hVeq, ha, hcr1, hdeq, hdl, hep0, hff, hg1, hh, hmcap, hp, hsf, hyd, hyy1, hzd, hzz]
        · linarith only [hDeq, hH, hSeq, hVeq, ha, hcr1, hcr2, hdeq, hdl, hep0, hff, hg1, hh, hmcap, hp, hsf, hyd, hyy1, hzd, hzz]

private theorem logNew6418_zero_near_B
    (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb : ℤ)
    (ha : 0 ≤ a) (hh : (-1 : ℤ) ≤ h) (ho : (-1 : ℤ) ≤ o) (hg : 0 ≤ g) (hg1_0 : 0 ≤ g1)
    (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) (hP : 0 ≤ P) (hwp : 0 ≤ wp) (hm : 0 ≤ m)
    (hmcap : m ≤ 2 * th) (hres : -11 ≤ a + zz + 4 * sc)
    (hyy : yy = 0 ∨ yy = 1) (hff : a + h = 2 * o + yy) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g)
    (hep : 2 * ep - m = 0 ∨ 2 * ep - m = 1) (hdl : 2 * ep ≤ k + 2)
    (hsc : (2 * m ≤ th ∧ loss ≤ 2) ∨ (th ≤ 2 * m ∧ loss ≤ 2 * m - th + 2))
    (hpe : (ep ≤ th - m ∧ ep ≤ a + 2 * R + 1) ∨ th - m - a = 2 * R + 1)
    (hmp : g - R - pb ≤ P + 1)
    (hpb : (th - ep - h ≤ 1 ∧ pb = 0) ∨ (1 ≤ th - ep - h ∧ 2 * pb - (th - ep - h) = -1) ∨ (1 ≤ th - ep - h ∧ 2 * pb - (th - ep - h) = 0))
    (hcf : P = e2 + 2 * wp)
    (hcr : (wp = g + zd ∧ g + zd ≤ g1 + yd) ∨ (wp = g1 + yd ∧ g1 + yd ≤ g + zd) ∨ (g + zd = g1 + yd ∧ g + zd ≤ wp))
    (hpeq : fw = wp + (R - g1)) (hdeq : k = 2 * kr)
    (hloss : loss = -(o + 2 * fw)) (hDeq : x = e2 + wp) (hVeq : Vv = kr - 2 * x)
    (hSeq : sc = k + R - g1)
    (horigY : (g = 0 ∧ yy = 0) ∨ (1 ≤ g ∧ yy = 1))
    (H : ℤ) (hH : 32 ≤ H)
    (hg1 : H ≤ g1) (hzd0 : zd = 0) (hzz : zz = 1) :
    4 * g1 - 2 * R - k - 10 * x - 2 * zz - 2 * (g1 + yd - wp) ≤ (8) := by
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
  · linarith only [hDeq, hP, hSeq, hcf, hff, hh, hloss, ho, hpeq, hres, hsc2, hsf, hyd, hyy1, hzz]
  · rcases hpe with ⟨hp, hpl⟩ | hp
    · linarith only [hDeq, hP, hcf, hdl, hep0, hloss, hmcap, ho, hp, hpeq, hsc2, hsf, hyd, hzz]
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · linarith only [hDeq, hH, hSeq, ha, hcf, hff, hg1, hh, hloss, hmcap, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hyd, hyy1, hzz]
      · linarith only [hDeq, hH, hP, ha, hcf, hdl, hep0, hff, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hyd, hyy1, hzz]
      · linarith only [hDeq, hH, hP, ha, hcf, hdl, hep0, hff, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hyd, hyy1, hzz]

private theorem logNat6418_exterior_away_pos
    (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb : ℤ)
    (ha : 0 ≤ a) (hh : 0 ≤ h) (ho : 0 ≤ o) (hg : 0 ≤ g) (hg1_0 : 0 ≤ g1)
    (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) (hP : 0 ≤ P) (hwp : 0 ≤ wp) (hm : 0 ≤ m)
    (hmcap : m ≤ 2 * th)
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
    (H : ℤ) (hH : 32 ≤ H)
    (hg1 : g1 = 0) (hzz : zz = 0 ∨ zz = 1) :
    7 * g1 - 5 * R - 3 * k - 14 * x - 7 * zz + 2 * (3 * kr - 2 * x - sc - zz) ≤ (0) := by
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  have hzz0 : 0 ≤ zz := by rcases hzz with h | h <;> omega
  have hzz1 : zz ≤ 1 := by rcases hzz with h | h <;> omega
  rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
  · linarith only [hDeq, hSeq, hdeq, hdl, hep0, hg1, hloss, hm, ho, hpeq, hsc2, hsf, hwp]
  · rcases hpe with ⟨hp, hpl⟩ | hp
    · linarith only [hDeq, hSeq, hdeq, hdl, hep0, hg1, hloss, hmcap, ho, hp, hpeq, hsc2, hsf, hwp]
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · linarith only [hDeq, hSeq, hcf, hdeq, hdl, hep0, hg, hg1, hloss, hmcap, hmp, ho, hpb2, hpeq, hsc2, hsf, hwp, hzz0]
      · linarith only [hDeq, hSeq, hcf, hdeq, hdl, hep0, hg, hg1, hh, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwp, hwr, hzz0]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · omega
        · omega
        · omega

private theorem logNat6418_exterior_away_neg
    (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb : ℤ)
    (ha : 0 ≤ a) (hh : 0 ≤ h) (ho : 0 ≤ o) (hg : 0 ≤ g) (hg1_0 : 0 ≤ g1)
    (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) (hP : 0 ≤ P) (hwp : 0 ≤ wp) (hm : 0 ≤ m)
    (hmcap : m ≤ 2 * th)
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
    (H : ℤ) (hH : 32 ≤ H)
    (hg1 : g1 = 0) (hzz : zz = 0 ∨ zz = 1) :
    7 * g1 - 5 * R - 3 * k - 14 * x - 7 * zz - 2 * (3 * kr - 2 * x - sc - zz) ≤ (0) := by
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  have hzz0 : 0 ≤ zz := by rcases hzz with h | h <;> omega
  have hzz1 : zz ≤ 1 := by rcases hzz with h | h <;> omega
  rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
  · linarith only [hDeq, hSeq, hdeq, hdl, hep0, hg1, hloss, hm, ho, hpeq, hsc2, hsf, hwp]
  · linarith only [hDeq, hSeq, hdeq, hdl, hep0, hg1, hloss, hm, hmcap, ho, hpeq, hsc2, hsf, hwp]

private theorem logNat6418_exterior_near_A
    (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb : ℤ)
    (ha : 0 ≤ a) (hh : 0 ≤ h) (ho : 0 ≤ o) (hg : 0 ≤ g) (hg1_0 : 0 ≤ g1)
    (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) (hP : 0 ≤ P) (hwp : 0 ≤ wp) (hm : 0 ≤ m)
    (hmcap : m ≤ 2 * th)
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
    (H : ℤ) (hH : 32 ≤ H)
    (hg1 : H ≤ g1) (hzd0 : zd = 0) (hzz : zz = 0) :
    7 * g1 - 5 * R - 3 * k - 14 * x - 7 * zz - 2 * (zd + a + 2 * g1 - 6 * x + sc - 2 * Vv - zz) ≤ (0) := by
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
  · linarith only [hDeq, hH, hSeq, hVeq, ha, hdeq, hdl, hep0, hg1, hloss, hm, ho, hpeq, hsc2, hsf, hwp, hzd]
  · rcases hpe with ⟨hp, hpl⟩ | hp
    · linarith only [hDeq, hH, hSeq, hVeq, ha, hdeq, hdl, hep0, hg1, hloss, hmcap, ho, hp, hpeq, hsc2, hsf, hwp, hzd]
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · linarith only [hDeq, hSeq, hVeq, ha, hcf, hdeq, hdl, hep0, hloss, hmcap, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzd, hzz]
      · linarith only [hDeq, hSeq, hVeq, ha, hcf, hdeq, hdl, hep0, hh, hloss, hmcap, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzd, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · linarith only [hDeq, hSeq, hVeq, ha, hcr1, hdeq, hdl, hep0, hloss, hmcap, hp, hpeq, hsc2, hsf, hwr, hzd]
        · linarith only [hDeq, hH, hSeq, hVeq, hcr1, hcr2, hdeq, hdl, hep0, hff, hg1, hh, hmcap, ho, hp, hsf, hwr, hyd, hyy1, hzd0]
        · linarith only [hDeq, hH, hSeq, hVeq, hcf, hcr1, hcr2, hdeq, hdl, hep0, hff, hg1, hh, hmp, ho, hp, hpb2, hsf, hwr, hyd, hyy1, hzd0, hzz]

private theorem logNat6418_exterior_near_B
    (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb : ℤ)
    (ha : 0 ≤ a) (hh : 0 ≤ h) (ho : 0 ≤ o) (hg : 0 ≤ g) (hg1_0 : 0 ≤ g1)
    (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) (hP : 0 ≤ P) (hwp : 0 ≤ wp) (hm : 0 ≤ m)
    (hmcap : m ≤ 2 * th)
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
    (H : ℤ) (hH : 32 ≤ H)
    (hg1 : H ≤ g1) (hzd0 : zd = 0) (hzz : zz = 0) :
    7 * g1 - 5 * R - 3 * k - 14 * x - 7 * zz - 2 * (g1 + yd - wp) ≤ (0) := by
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
  · linarith only [hDeq, hdl, hep0, hloss, hm, ho, hpeq, hsc2, hsf, hwp, hyd]
  · rcases hpe with ⟨hp, hpl⟩ | hp
    · linarith only [hDeq, hdl, hep0, hloss, hmcap, ho, hp, hpeq, hsc2, hsf, hwp, hyd]
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · linarith only [hDeq, hH, ha, hcf, hdl, hep0, hg1, hloss, hmcap, hmp, ho, hp, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzz]
      · linarith only [hDeq, hH, ha, hcf, hdl, hep0, hff, hg1, hloss, hmcap, hmp, ho, hp, hpb2, hpeq, hsc2, hsf, hwr, hyd, hyy0, hzz]
      · linarith only [hDeq, hH, ha, hcf, hdl, hep0, hff, hg1, hloss, hmcap, hmp, ho, hp, hpb2, hpeq, hsc2, hsf, hwr, hyd, hyy0, hzz]

private theorem logNat6418_high_away_pos
    (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb : ℤ)
    (ha : 0 ≤ a) (hh : 0 ≤ h) (ho : 0 ≤ o) (hg : 0 ≤ g) (hg1_0 : 0 ≤ g1)
    (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) (hP : 0 ≤ P) (hwp : 0 ≤ wp) (hm : 0 ≤ m)
    (hmcap : m ≤ 2 * th) (hres : 0 ≤ a + zz + 4 * sc)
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
    (horigY : (g = 0 ∧ yy = 0) ∨ (1 ≤ g ∧ yy = 1))
    (H : ℤ) (hH : 32 ≤ H)
    (hg1 : g1 = 0) (hzz : zz = 0) :
    7 * g1 - 5 * R - 3 * k - 14 * x - 7 * zz + 2 * (3 * kr - 2 * x - sc - zz) ≤ (0) := by
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
  · linarith only [hDeq, hSeq, hdeq, hdl, hep0, hg1, hloss, hm, ho, hpeq, hsc2, hsf, hwp]
  · rcases hpe with ⟨hp, hpl⟩ | hp
    · linarith only [hDeq, hSeq, hdeq, hdl, hep0, hg1, hloss, hmcap, ho, hp, hpeq, hsc2, hsf, hwp]
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · linarith only [hDeq, hcf, hdeq, hg1, hloss, hmcap, hmp, ho, hp, hpb2, hpeq, hres, hsc2, hsf, hwp, hwr, hzz]
      · linarith only [hDeq, hcf, hdeq, hep0, hg1, hh, hloss, hmcap, hmp, ho, hp, hpb2, hpeq, hres, hsc2, hsf, hwp, hwr, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
          · linarith only [hDeq, hdeq, hff, hg1, hh, hmcap, ho, hoy1, hoy2, hp, hres, hsf, hwp, hwr, hzz]
          · linarith only [hDeq, hSeq, hcf, hcr1, hdeq, hdl, hep0, hff, hg1, hh, hmp, ho, hoy1, hp, hpb2, hsf, hwr, hyy1, hzd, hzz]
        · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
          · linarith only [hDeq, hdeq, hff, hg1, hh, hmcap, ho, hoy1, hoy2, hp, hres, hsf, hwp, hwr, hzz]
          · linarith only [hDeq, hSeq, hcf, hdeq, hdl, hep0, hff, hg1, hh, hmp, ho, hoy1, hp, hpb2, hsf, hwp, hwr, hyy1, hzz]
        · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
          · linarith only [hDeq, hdeq, hff, hg1, hh, hmcap, ho, hoy1, hoy2, hp, hres, hsf, hwp, hwr, hzz]
          · linarith only [hDeq, hSeq, hcf, hcr2, hdeq, hdl, hep0, hff, hg1, hh, hmp, ho, hoy1, hp, hpb2, hsf, hwr, hyy1, hzd, hzz]

private theorem logNat6418_high_away_neg
    (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb : ℤ)
    (ha : 0 ≤ a) (hh : 0 ≤ h) (ho : 0 ≤ o) (hg : 0 ≤ g) (hg1_0 : 0 ≤ g1)
    (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) (hP : 0 ≤ P) (hwp : 0 ≤ wp) (hm : 0 ≤ m)
    (hmcap : m ≤ 2 * th) (hres : 0 ≤ a + zz + 4 * sc)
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
    (horigY : (g = 0 ∧ yy = 0) ∨ (1 ≤ g ∧ yy = 1))
    (H : ℤ) (hH : 32 ≤ H)
    (hg1 : g1 = 0) (hzz : zz = 0) :
    7 * g1 - 5 * R - 3 * k - 14 * x - 7 * zz - 2 * (3 * kr - 2 * x - sc - zz) ≤ (0) := by
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
  · linarith only [hDeq, hSeq, hdeq, hdl, hep0, hg1, hloss, hm, ho, hpeq, hsc2, hsf, hwp]
  · linarith only [hDeq, hSeq, hdeq, hdl, hep0, hg1, hloss, hm, hmcap, ho, hpeq, hsc2, hsf, hwp]

private theorem logNat6418_high_near_A
    (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb : ℤ)
    (ha : 0 ≤ a) (hh : 0 ≤ h) (ho : 0 ≤ o) (hg : 0 ≤ g) (hg1_0 : 0 ≤ g1)
    (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) (hP : 0 ≤ P) (hwp : 0 ≤ wp) (hm : 0 ≤ m)
    (hmcap : m ≤ 2 * th) (hres : 0 ≤ a + zz + 4 * sc)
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
    (horigY : (g = 0 ∧ yy = 0) ∨ (1 ≤ g ∧ yy = 1))
    (H : ℤ) (hH : 32 ≤ H)
    (hg1 : H ≤ g1) (hzd0 : zd = 0) (hzz : zz = 1) :
    7 * g1 - 5 * R - 3 * k - 14 * x - 7 * zz - 2 * (zd + a + 2 * g1 - 6 * x + sc - 2 * Vv - zz) ≤ (0) := by
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
  · linarith only [hDeq, hH, hP, hSeq, hVeq, ha, hcf, hdeq, hg1, hloss, ho, hpeq, hres, hsc2, hsf, hzd, hzz]
  · rcases hpe with ⟨hp, hpl⟩ | hp
    · linarith only [hDeq, hH, hP, hSeq, hVeq, ha, hcf, hdeq, hdl, hep0, hg1, hloss, ho, hp, hpeq, hres, hsc2, hsf, hzd, hzz]
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · linarith only [hDeq, hSeq, hVeq, ha, hcf, hdeq, hloss, hmcap, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
      · linarith only [hDeq, hSeq, hVeq, ha, hcf, hdeq, hep0, hh, hloss, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
      · linarith only [hDeq, hSeq, hVeq, ha, hcf, hdeq, hdl, hep0, hh, hloss, hmcap, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzd, hzz]

private theorem logNat6418_high_near_B
    (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb : ℤ)
    (ha : 0 ≤ a) (hh : 0 ≤ h) (ho : 0 ≤ o) (hg : 0 ≤ g) (hg1_0 : 0 ≤ g1)
    (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) (hP : 0 ≤ P) (hwp : 0 ≤ wp) (hm : 0 ≤ m)
    (hmcap : m ≤ 2 * th) (hres : 0 ≤ a + zz + 4 * sc)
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
    (horigY : (g = 0 ∧ yy = 0) ∨ (1 ≤ g ∧ yy = 1))
    (H : ℤ) (hH : 32 ≤ H)
    (hg1 : H ≤ g1) (hzd0 : zd = 0) (hzz : zz = 1) :
    7 * g1 - 5 * R - 3 * k - 14 * x - 7 * zz - 2 * (g1 + yd - wp) ≤ (0) := by
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
  · linarith only [hDeq, hP, hcf, hdl, hep0, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
  · rcases hpe with ⟨hp, hpl⟩ | hp
    · linarith only [hDeq, hP, hcf, hdl, hep0, hloss, hmcap, ho, hp, hpeq, hsc2, hsf, hyd, hzz]
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · linarith only [hDeq, hH, hSeq, ha, hcf, hg1, hloss, hmcap, hmp, ho, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hyd, hzz]
      · linarith only [hDeq, hH, hSeq, ha, hcf, hdl, hep0, hff, hg1, hloss, hmp, ho, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hyd, hyy0, hzz]
      · linarith only [hDeq, hH, ha, hcf, hdl, hep0, hff, hg1, hloss, hmcap, hmp, ho, hp, hpb2, hpeq, hsc2, hsf, hwr, hyd, hyy0, hzz]

private theorem logNat6418_exception_away_pos
    (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb : ℤ)
    (ha : 0 ≤ a) (hh : 0 ≤ h) (ho : 0 ≤ o) (hg : 0 ≤ g) (hg1_0 : 0 ≤ g1)
    (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) (hP : 0 ≤ P) (hwp : 0 ≤ wp) (hm : 0 ≤ m)
    (hmcap : m ≤ 2 * th) (hres : 0 ≤ a + zz + 4 * sc)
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
    (horigY : (g = 0 ∧ yy = 0) ∨ (1 ≤ g ∧ yy = 1))
    (H : ℤ) (hH : 32 ≤ H)
    (hg1 : g1 = 0) (hzz : zz = 0) :
    7 * g1 - 5 * R - 3 * k - 14 * x - 7 * zz + 2 * (3 * kr - 2 * x - sc - zz) ≤ (0) := by
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
  · linarith only [hDeq, hSeq, hdeq, hdl, hep0, hg1, hloss, hm, ho, hpeq, hsc2, hsf, hwp]
  · rcases hpe with ⟨hp, hpl⟩ | hp
    · linarith only [hDeq, hSeq, hdeq, hdl, hep0, hg1, hloss, hmcap, ho, hp, hpeq, hsc2, hsf, hwp]
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · linarith only [hDeq, hcf, hdeq, hg1, hloss, hmcap, hmp, ho, hp, hpb2, hpeq, hres, hsc2, hsf, hwp, hwr, hzz]
      · linarith only [hDeq, hcf, hdeq, hep0, hg1, hh, hloss, hmcap, hmp, ho, hp, hpb2, hpeq, hres, hsc2, hsf, hwp, hwr, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
          · linarith only [hDeq, hdeq, hff, hg1, hh, hmcap, ho, hoy1, hoy2, hp, hres, hsf, hwp, hwr, hzz]
          · linarith only [hDeq, hSeq, hcf, hcr1, hdeq, hdl, hep0, hff, hg1, hh, hmp, ho, hoy1, hp, hpb2, hsf, hwr, hyy1, hzd, hzz]
        · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
          · linarith only [hDeq, hdeq, hff, hg1, hh, hmcap, ho, hoy1, hoy2, hp, hres, hsf, hwp, hwr, hzz]
          · linarith only [hDeq, hSeq, hcf, hdeq, hdl, hep0, hff, hg1, hh, hmp, ho, hoy1, hp, hpb2, hsf, hwp, hwr, hyy1, hzz]
        · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
          · linarith only [hDeq, hdeq, hff, hg1, hh, hmcap, ho, hoy1, hoy2, hp, hres, hsf, hwp, hwr, hzz]
          · linarith only [hDeq, hSeq, hcf, hcr2, hdeq, hdl, hep0, hff, hg1, hh, hmp, ho, hoy1, hp, hpb2, hsf, hwr, hyy1, hzd, hzz]

private theorem logNat6418_exception_away_neg
    (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb : ℤ)
    (ha : 0 ≤ a) (hh : 0 ≤ h) (ho : 0 ≤ o) (hg : 0 ≤ g) (hg1_0 : 0 ≤ g1)
    (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) (hP : 0 ≤ P) (hwp : 0 ≤ wp) (hm : 0 ≤ m)
    (hmcap : m ≤ 2 * th) (hres : 0 ≤ a + zz + 4 * sc)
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
    (horigY : (g = 0 ∧ yy = 0) ∨ (1 ≤ g ∧ yy = 1))
    (H : ℤ) (hH : 32 ≤ H)
    (hg1 : g1 = 0) (hzz : zz = 0) :
    7 * g1 - 5 * R - 3 * k - 14 * x - 7 * zz - 2 * (3 * kr - 2 * x - sc - zz) ≤ (0) := by
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
  · linarith only [hDeq, hSeq, hdeq, hdl, hep0, hg1, hloss, hm, ho, hpeq, hsc2, hsf, hwp]
  · linarith only [hDeq, hSeq, hdeq, hdl, hep0, hg1, hloss, hm, hmcap, ho, hpeq, hsc2, hsf, hwp]

private theorem logNat6418_exception_near_A
    (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb : ℤ)
    (ha : 0 ≤ a) (hh : 0 ≤ h) (ho : 0 ≤ o) (hg : 0 ≤ g) (hg1_0 : 0 ≤ g1)
    (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) (hP : 0 ≤ P) (hwp : 0 ≤ wp) (hm : 0 ≤ m)
    (hmcap : m ≤ 2 * th) (hres : 0 ≤ a + zz + 4 * sc)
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
    (horigY : (g = 0 ∧ yy = 0) ∨ (1 ≤ g ∧ yy = 1))
    (H : ℤ) (hH : 32 ≤ H)
    (hg1 : H ≤ g1) (hzd0 : zd = 0) (hzz : zz = 1) :
    7 * g1 - 5 * R - 3 * k - 14 * x - 7 * zz - 2 * (zd + a + 2 * g1 - 6 * x + sc - 2 * Vv - zz) ≤ (0) := by
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
  · linarith only [hDeq, hH, hP, hSeq, hVeq, ha, hcf, hdeq, hg1, hloss, ho, hpeq, hres, hsc2, hsf, hzd, hzz]
  · rcases hpe with ⟨hp, hpl⟩ | hp
    · linarith only [hDeq, hH, hP, hSeq, hVeq, ha, hcf, hdeq, hdl, hep0, hg1, hloss, ho, hp, hpeq, hres, hsc2, hsf, hzd, hzz]
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · linarith only [hDeq, hSeq, hVeq, ha, hcf, hdeq, hloss, hmcap, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
      · linarith only [hDeq, hSeq, hVeq, ha, hcf, hdeq, hep0, hh, hloss, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
      · linarith only [hDeq, hSeq, hVeq, ha, hcf, hdeq, hdl, hep0, hh, hloss, hmcap, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzd, hzz]

private theorem logNat6418_exception_near_B
    (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb : ℤ)
    (ha : 0 ≤ a) (hh : 0 ≤ h) (ho : 0 ≤ o) (hg : 0 ≤ g) (hg1_0 : 0 ≤ g1)
    (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) (hP : 0 ≤ P) (hwp : 0 ≤ wp) (hm : 0 ≤ m)
    (hmcap : m ≤ 2 * th) (hres : 0 ≤ a + zz + 4 * sc)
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
    (horigY : (g = 0 ∧ yy = 0) ∨ (1 ≤ g ∧ yy = 1))
    (H : ℤ) (hH : 32 ≤ H)
    (hg1 : H ≤ g1) (hzd0 : zd = 0) (hzz : zz = 1) :
    7 * g1 - 5 * R - 3 * k - 14 * x - 7 * zz - 2 * (g1 + yd - wp) ≤ (0) := by
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
  · linarith only [hDeq, hP, hcf, hdl, hep0, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
  · rcases hpe with ⟨hp, hpl⟩ | hp
    · linarith only [hDeq, hP, hcf, hdl, hep0, hloss, hmcap, ho, hp, hpeq, hsc2, hsf, hyd, hzz]
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · linarith only [hDeq, hH, hSeq, ha, hcf, hg1, hloss, hmcap, hmp, ho, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hyd, hzz]
      · linarith only [hDeq, hH, hSeq, ha, hcf, hdl, hep0, hff, hg1, hloss, hmp, ho, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hyd, hyy0, hzz]
      · linarith only [hDeq, hH, ha, hcf, hdl, hep0, hff, hg1, hloss, hmcap, hmp, ho, hp, hpb2, hpeq, hsc2, hsf, hwr, hyd, hyy0, hzz]

private theorem logNat6418_three_away_pos
    (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb : ℤ)
    (ha : 0 ≤ a) (hh : 0 ≤ h) (ho : 0 ≤ o) (hg : 0 ≤ g) (hg1_0 : 0 ≤ g1)
    (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) (hP : 0 ≤ P) (hwp : 0 ≤ wp) (hm : 0 ≤ m)
    (ha1 : a = 1) (hh2 : 2 ≤ h) (hmcap : m ≤ 2 * th - 4) (hres : 18 ≤ a + zz + 4 * sc)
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
    (horigY : (g = 0 ∧ yy = 0) ∨ (1 ≤ g ∧ yy = 1))
    (H : ℤ) (hH : 32 ≤ H)
    (hg1 : g1 = 0) (hzz : zz = 0) :
    7 * g1 - 5 * R - 3 * k - 14 * x - 7 * zz + 2 * (3 * kr - 2 * x - sc - zz) ≤ (-25) := by
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
  · rcases hpe with ⟨hp, hpl⟩ | hp
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
          · omega
          · linarith only [hDeq, ha1, hcr1, hdeq, hff, hg1, hh2, hoy1, hpb1, hpl, hres, hsf, hwr, hyy1, hzd, hzz]
        · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
          · omega
          · omega
        · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
          · omega
          · linarith only [hDeq, ha1, hcr2, hdeq, hff, hg1, hh2, hoy1, hpb1, hpl, hres, hsf, hwr, hyy1, hzd, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
          · linarith only [hDeq, hH, hP, hSeq, hVeq, ha, ha1, hcf, hcr1, hcr2, hdeq, hdl, hep0, hep1, hff, hg, hg1, hg1_0, hh, hh2, hloss, hm, hmcap, hmp, ho, hoy1, hoy2, hp, hpb1, hpb2, hpeq, hpl, hres, hsc1, hsc2, hsf, hwp, hwr, hyd, hyy0, hyy1, hzd, hzz]
          · linarith only [hDeq, ha1, hcr1, hdeq, hep0, hff, hg1, hh2, hm, hoy1, hpl, hres, hsf, hyy1, hzd, hzz]
        · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
          · linarith only [hDeq, hH, hP, hSeq, hVeq, ha, ha1, hcf, hcr1, hcr2, hdeq, hdl, hep0, hep1, hff, hg, hg1, hg1_0, hh, hh2, hloss, hm, hmcap, hmp, ho, hoy1, hoy2, hp, hpb1, hpb2, hpeq, hpl, hres, hsc1, hsc2, hsf, hwp, hwr, hyd, hyy0, hyy1, hzd, hzz]
          · omega
        · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
          · linarith only [hDeq, hH, hP, hSeq, hVeq, ha, ha1, hcf, hcr1, hcr2, hdeq, hdl, hep0, hep1, hff, hg, hg1, hg1_0, hh, hh2, hloss, hm, hmcap, hmp, ho, hoy1, hoy2, hp, hpb1, hpb2, hpeq, hpl, hres, hsc1, hsc2, hsf, hwp, hwr, hyd, hyy0, hyy1, hzd, hzz]
          · linarith only [hDeq, ha1, hcr2, hdeq, hep0, hff, hg1, hh2, hm, hoy1, hpl, hres, hsf, hyy1, hzd, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
          · linarith only [hDeq, hH, hP, hSeq, hVeq, ha, ha1, hcf, hcr1, hcr2, hdeq, hdl, hep0, hep1, hff, hg, hg1, hg1_0, hh, hh2, hloss, hm, hmcap, hmp, ho, hoy1, hoy2, hp, hpb1, hpb2, hpeq, hpl, hres, hsc1, hsc2, hsf, hwp, hwr, hyd, hyy0, hyy1, hzd, hzz]
          · linarith only [hDeq, ha1, hcr1, hdeq, hep0, hff, hg1, hh2, hm, hoy1, hpl, hres, hsf, hyy1, hzd, hzz]
        · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
          · linarith only [hDeq, hH, hP, hSeq, hVeq, ha, ha1, hcf, hcr1, hcr2, hdeq, hdl, hep0, hep1, hff, hg, hg1, hg1_0, hh, hh2, hloss, hm, hmcap, hmp, ho, hoy1, hoy2, hp, hpb1, hpb2, hpeq, hpl, hres, hsc1, hsc2, hsf, hwp, hwr, hyd, hyy0, hyy1, hzd, hzz]
          · omega
        · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
          · linarith only [hDeq, hH, hP, hSeq, hVeq, ha, ha1, hcf, hcr1, hcr2, hdeq, hdl, hep0, hep1, hff, hg, hg1, hg1_0, hh, hh2, hloss, hm, hmcap, hmp, ho, hoy1, hoy2, hp, hpb1, hpb2, hpeq, hpl, hres, hsc1, hsc2, hsf, hwp, hwr, hyd, hyy0, hyy1, hzd, hzz]
          · linarith only [hDeq, ha1, hcr2, hdeq, hep0, hff, hg1, hh2, hm, hoy1, hpl, hres, hsf, hyy1, hzd, hzz]
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · linarith only [hDeq, ha1, hcr1, hdeq, hg1, hm, hmcap, hp, hres, hsf, hwr, hzd, hzz]
        · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
          · linarith only [hDeq, ha1, hdeq, hg1, hm, hmcap, hoy1, hp, hres, hsf, hwp, hwr, hzz]
          · omega
        · linarith only [hDeq, ha1, hcr2, hdeq, hg1, hm, hmcap, hp, hres, hsf, hwr, hzd, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · linarith only [hDeq, ha1, hcr1, hdeq, hg1, hm, hmcap, hp, hres, hsf, hwr, hzd, hzz]
        · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
          · linarith only [hDeq, hH, hP, hSeq, hVeq, ha, ha1, hcf, hcr1, hcr2, hdeq, hdl, hep0, hep1, hff, hg, hg1, hg1_0, hh, hh2, hloss, hm, hmcap, hmp, ho, hoy1, hoy2, hp, hpb1, hpb2, hpeq, hres, hsc1, hsc2, hsf, hwp, hwr, hyd, hyy0, hyy1, hzd, hzz]
          · omega
        · linarith only [hDeq, ha1, hcr2, hdeq, hg1, hm, hmcap, hp, hres, hsf, hwr, hzd, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · linarith only [hDeq, ha1, hcr1, hdeq, hg1, hm, hmcap, hp, hres, hsf, hwr, hzd, hzz]
        · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
          · linarith only [hDeq, hH, hP, hSeq, hVeq, ha, ha1, hcf, hcr1, hcr2, hdeq, hdl, hep0, hep1, hff, hg, hg1, hg1_0, hh, hh2, hloss, hm, hmcap, hmp, ho, hoy1, hoy2, hp, hpb1, hpb2, hpeq, hres, hsc1, hsc2, hsf, hwp, hwr, hyd, hyy0, hyy1, hzd, hzz]
          · omega
        · linarith only [hDeq, ha1, hcr2, hdeq, hg1, hm, hmcap, hp, hres, hsf, hwr, hzd, hzz]
  · rcases hpe with ⟨hp, hpl⟩ | hp
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · linarith only [hDeq, ha1, hcr1, hdeq, hep0, hg1, hmcap, hpl, hres, hsc1, hsf, hwr, hzd, hzz]
        · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
          · linarith only [hDeq, ha1, hdeq, hep0, hg1, hmcap, hoy1, hpl, hres, hsc1, hsf, hwp, hwr, hzz]
          · omega
        · linarith only [hDeq, ha1, hcr2, hdeq, hep0, hg1, hmcap, hpl, hres, hsc1, hsf, hwr, hzd, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · linarith only [hDeq, ha1, hcr1, hdeq, hep0, hg1, hmcap, hpl, hres, hsc1, hsf, hwr, hzd, hzz]
        · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
          · linarith only [hDeq, hH, hP, hSeq, hVeq, ha, ha1, hcf, hcr1, hcr2, hdeq, hdl, hep0, hep1, hff, hg, hg1, hg1_0, hh, hh2, hloss, hm, hmcap, hmp, ho, hoy1, hoy2, hp, hpb1, hpb2, hpeq, hpl, hres, hsc1, hsc2, hsf, hwp, hwr, hyd, hyy0, hyy1, hzd, hzz]
          · omega
        · linarith only [hDeq, ha1, hcr2, hdeq, hep0, hg1, hmcap, hpl, hres, hsc1, hsf, hwr, hzd, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · linarith only [hDeq, ha1, hcr1, hdeq, hep0, hg1, hmcap, hpl, hres, hsc1, hsf, hwr, hzd, hzz]
        · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
          · linarith only [hDeq, hH, hP, hSeq, hVeq, ha, ha1, hcf, hcr1, hcr2, hdeq, hdl, hep0, hep1, hff, hg, hg1, hg1_0, hh, hh2, hloss, hm, hmcap, hmp, ho, hoy1, hoy2, hp, hpb1, hpb2, hpeq, hpl, hres, hsc1, hsc2, hsf, hwp, hwr, hyd, hyy0, hyy1, hzd, hzz]
          · omega
        · linarith only [hDeq, ha1, hcr2, hdeq, hep0, hg1, hmcap, hpl, hres, hsc1, hsf, hwr, hzd, hzz]
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · linarith only [hDeq, ha1, hcr1, hdeq, hg1, hmcap, hp, hres, hsc1, hsf, hwr, hzd, hzz]
        · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
          · linarith only [hDeq, ha1, hdeq, hg1, hmcap, hoy1, hp, hres, hsc1, hsf, hwp, hwr, hzz]
          · omega
        · linarith only [hDeq, ha1, hcr2, hdeq, hg1, hmcap, hp, hres, hsc1, hsf, hwr, hzd, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · linarith only [hDeq, ha1, hcr1, hdeq, hg1, hmcap, hp, hres, hsc1, hsf, hwr, hzd, hzz]
        · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
          · linarith only [hDeq, hH, hP, hSeq, hVeq, ha, ha1, hcf, hcr1, hcr2, hdeq, hdl, hep0, hep1, hff, hg, hg1, hg1_0, hh, hh2, hloss, hm, hmcap, hmp, ho, hoy1, hoy2, hp, hpb1, hpb2, hpeq, hres, hsc1, hsc2, hsf, hwp, hwr, hyd, hyy0, hyy1, hzd, hzz]
          · omega
        · linarith only [hDeq, ha1, hcr2, hdeq, hg1, hmcap, hp, hres, hsc1, hsf, hwr, hzd, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · linarith only [hDeq, ha1, hcr1, hdeq, hg1, hmcap, hp, hres, hsc1, hsf, hwr, hzd, hzz]
        · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
          · linarith only [hDeq, hH, hP, hSeq, hVeq, ha, ha1, hcf, hcr1, hcr2, hdeq, hdl, hep0, hep1, hff, hg, hg1, hg1_0, hh, hh2, hloss, hm, hmcap, hmp, ho, hoy1, hoy2, hp, hpb1, hpb2, hpeq, hres, hsc1, hsc2, hsf, hwp, hwr, hyd, hyy0, hyy1, hzd, hzz]
          · omega
        · linarith only [hDeq, ha1, hcr2, hdeq, hg1, hmcap, hp, hres, hsc1, hsf, hwr, hzd, hzz]

private theorem logNat6418_three_away_neg
    (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb : ℤ)
    (ha : 0 ≤ a) (hh : 0 ≤ h) (ho : 0 ≤ o) (hg : 0 ≤ g) (hg1_0 : 0 ≤ g1)
    (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) (hP : 0 ≤ P) (hwp : 0 ≤ wp) (hm : 0 ≤ m)
    (ha1 : a = 1) (hh2 : 2 ≤ h) (hmcap : m ≤ 2 * th - 4) (hres : 18 ≤ a + zz + 4 * sc)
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
    (horigY : (g = 0 ∧ yy = 0) ∨ (1 ≤ g ∧ yy = 1))
    (H : ℤ) (hH : 32 ≤ H)
    (hg1 : g1 = 0) (hzz : zz = 0) :
    7 * g1 - 5 * R - 3 * k - 14 * x - 7 * zz - 2 * (3 * kr - 2 * x - sc - zz) ≤ (-25) := by
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
  · rcases hpe with ⟨hp, hpl⟩ | hp
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
          · omega
          · linarith only [hDeq, hSeq, ha1, hcr1, hdeq, hdl, hff, hg1, hh2, hoy1, hpb1, hres, hsf, hwr, hyy1, hzd, hzz]
        · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
          · omega
          · omega
        · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
          · omega
          · linarith only [hDeq, hSeq, ha1, hcr2, hdeq, hdl, hff, hg1, hh2, hoy1, hpb1, hres, hsf, hwr, hyy1, hzd, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
          · linarith only [hDeq, hH, hP, hSeq, hVeq, ha, ha1, hcf, hcr1, hcr2, hdeq, hdl, hep0, hep1, hff, hg, hg1, hg1_0, hh, hh2, hloss, hm, hmcap, hmp, ho, hoy1, hoy2, hp, hpb1, hpb2, hpeq, hpl, hres, hsc1, hsc2, hsf, hwp, hwr, hyd, hyy0, hyy1, hzd, hzz]
          · linarith only [hDeq, hSeq, ha1, hcr1, hdeq, hdl, hep0, hff, hg1, hh2, hm, hoy1, hres, hsf, hyy1, hzd, hzz]
        · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
          · linarith only [hDeq, hH, hP, hSeq, hVeq, ha, ha1, hcf, hcr1, hcr2, hdeq, hdl, hep0, hep1, hff, hg, hg1, hg1_0, hh, hh2, hloss, hm, hmcap, hmp, ho, hoy1, hoy2, hp, hpb1, hpb2, hpeq, hpl, hres, hsc1, hsc2, hsf, hwp, hwr, hyd, hyy0, hyy1, hzd, hzz]
          · omega
        · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
          · linarith only [hDeq, hH, hP, hSeq, hVeq, ha, ha1, hcf, hcr1, hcr2, hdeq, hdl, hep0, hep1, hff, hg, hg1, hg1_0, hh, hh2, hloss, hm, hmcap, hmp, ho, hoy1, hoy2, hp, hpb1, hpb2, hpeq, hpl, hres, hsc1, hsc2, hsf, hwp, hwr, hyd, hyy0, hyy1, hzd, hzz]
          · linarith only [hDeq, hSeq, ha1, hcr2, hdeq, hdl, hep0, hff, hg1, hh2, hm, hoy1, hres, hsf, hyy1, hzd, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
          · linarith only [hDeq, hH, hP, hSeq, hVeq, ha, ha1, hcf, hcr1, hcr2, hdeq, hdl, hep0, hep1, hff, hg, hg1, hg1_0, hh, hh2, hloss, hm, hmcap, hmp, ho, hoy1, hoy2, hp, hpb1, hpb2, hpeq, hpl, hres, hsc1, hsc2, hsf, hwp, hwr, hyd, hyy0, hyy1, hzd, hzz]
          · linarith only [hDeq, hSeq, ha1, hcr1, hdeq, hdl, hep0, hff, hg1, hh2, hm, hoy1, hres, hsf, hyy1, hzd, hzz]
        · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
          · linarith only [hDeq, hH, hP, hSeq, hVeq, ha, ha1, hcf, hcr1, hcr2, hdeq, hdl, hep0, hep1, hff, hg, hg1, hg1_0, hh, hh2, hloss, hm, hmcap, hmp, ho, hoy1, hoy2, hp, hpb1, hpb2, hpeq, hpl, hres, hsc1, hsc2, hsf, hwp, hwr, hyd, hyy0, hyy1, hzd, hzz]
          · omega
        · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
          · linarith only [hDeq, hH, hP, hSeq, hVeq, ha, ha1, hcf, hcr1, hcr2, hdeq, hdl, hep0, hep1, hff, hg, hg1, hg1_0, hh, hh2, hloss, hm, hmcap, hmp, ho, hoy1, hoy2, hp, hpb1, hpb2, hpeq, hpl, hres, hsc1, hsc2, hsf, hwp, hwr, hyd, hyy0, hyy1, hzd, hzz]
          · linarith only [hDeq, hSeq, ha1, hcr2, hdeq, hdl, hep0, hff, hg1, hh2, hm, hoy1, hres, hsf, hyy1, hzd, hzz]
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · linarith only [hDeq, hSeq, ha1, hcr1, hdeq, hg1, hm, hmcap, hp, hres, hsf, hwr, hzd, hzz]
        · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
          · linarith only [hDeq, hSeq, ha1, hdeq, hg1, hm, hmcap, hoy1, hp, hres, hsf, hwp, hwr, hzz]
          · omega
        · linarith only [hDeq, hSeq, ha1, hcr2, hdeq, hg1, hm, hmcap, hp, hres, hsf, hwr, hzd, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · linarith only [hDeq, hSeq, ha1, hcr1, hdeq, hg1, hm, hmcap, hp, hres, hsf, hwr, hzd, hzz]
        · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
          · linarith only [hDeq, hH, hP, hSeq, hVeq, ha, ha1, hcf, hcr1, hcr2, hdeq, hdl, hep0, hep1, hff, hg, hg1, hg1_0, hh, hh2, hloss, hm, hmcap, hmp, ho, hoy1, hoy2, hp, hpb1, hpb2, hpeq, hres, hsc1, hsc2, hsf, hwp, hwr, hyd, hyy0, hyy1, hzd, hzz]
          · omega
        · linarith only [hDeq, hSeq, ha1, hcr2, hdeq, hg1, hm, hmcap, hp, hres, hsf, hwr, hzd, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · linarith only [hDeq, hSeq, ha1, hcr1, hdeq, hg1, hm, hmcap, hp, hres, hsf, hwr, hzd, hzz]
        · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
          · linarith only [hDeq, hH, hP, hSeq, hVeq, ha, ha1, hcf, hcr1, hcr2, hdeq, hdl, hep0, hep1, hff, hg, hg1, hg1_0, hh, hh2, hloss, hm, hmcap, hmp, ho, hoy1, hoy2, hp, hpb1, hpb2, hpeq, hres, hsc1, hsc2, hsf, hwp, hwr, hyd, hyy0, hyy1, hzd, hzz]
          · omega
        · linarith only [hDeq, hSeq, ha1, hcr2, hdeq, hg1, hm, hmcap, hp, hres, hsf, hwr, hzd, hzz]
  · rcases hpe with ⟨hp, hpl⟩ | hp
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · linarith only [hDeq, hSeq, ha1, hcr1, hdeq, hdl, hep0, hg1, hmcap, hres, hsc1, hsf, hwr, hzd, hzz]
        · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
          · linarith only [hDeq, hSeq, ha1, hdeq, hdl, hep0, hg1, hmcap, hoy1, hres, hsc1, hsf, hwp, hwr, hzz]
          · omega
        · linarith only [hDeq, hSeq, ha1, hcr2, hdeq, hdl, hep0, hg1, hmcap, hres, hsc1, hsf, hwr, hzd, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · linarith only [hDeq, hSeq, ha1, hcr1, hdeq, hdl, hep0, hg1, hmcap, hres, hsc1, hsf, hwr, hzd, hzz]
        · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
          · linarith only [hDeq, hH, hP, hSeq, hVeq, ha, ha1, hcf, hcr1, hcr2, hdeq, hdl, hep0, hep1, hff, hg, hg1, hg1_0, hh, hh2, hloss, hm, hmcap, hmp, ho, hoy1, hoy2, hp, hpb1, hpb2, hpeq, hpl, hres, hsc1, hsc2, hsf, hwp, hwr, hyd, hyy0, hyy1, hzd, hzz]
          · omega
        · linarith only [hDeq, hSeq, ha1, hcr2, hdeq, hdl, hep0, hg1, hmcap, hres, hsc1, hsf, hwr, hzd, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · linarith only [hDeq, hSeq, ha1, hcr1, hdeq, hdl, hep0, hg1, hmcap, hres, hsc1, hsf, hwr, hzd, hzz]
        · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
          · linarith only [hDeq, hH, hP, hSeq, hVeq, ha, ha1, hcf, hcr1, hcr2, hdeq, hdl, hep0, hep1, hff, hg, hg1, hg1_0, hh, hh2, hloss, hm, hmcap, hmp, ho, hoy1, hoy2, hp, hpb1, hpb2, hpeq, hpl, hres, hsc1, hsc2, hsf, hwp, hwr, hyd, hyy0, hyy1, hzd, hzz]
          · omega
        · linarith only [hDeq, hSeq, ha1, hcr2, hdeq, hdl, hep0, hg1, hmcap, hres, hsc1, hsf, hwr, hzd, hzz]
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · linarith only [hDeq, hSeq, ha1, hcr1, hdeq, hg1, hmcap, hp, hres, hsc1, hsf, hwr, hzd, hzz]
        · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
          · linarith only [hDeq, hSeq, ha1, hdeq, hg1, hmcap, hoy1, hp, hres, hsc1, hsf, hwp, hwr, hzz]
          · omega
        · linarith only [hDeq, hSeq, ha1, hcr2, hdeq, hg1, hmcap, hp, hres, hsc1, hsf, hwr, hzd, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · linarith only [hDeq, hSeq, ha1, hcr1, hdeq, hg1, hmcap, hp, hres, hsc1, hsf, hwr, hzd, hzz]
        · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
          · linarith only [hDeq, hH, hP, hSeq, hVeq, ha, ha1, hcf, hcr1, hcr2, hdeq, hdl, hep0, hep1, hff, hg, hg1, hg1_0, hh, hh2, hloss, hm, hmcap, hmp, ho, hoy1, hoy2, hp, hpb1, hpb2, hpeq, hres, hsc1, hsc2, hsf, hwp, hwr, hyd, hyy0, hyy1, hzd, hzz]
          · omega
        · linarith only [hDeq, hSeq, ha1, hcr2, hdeq, hg1, hmcap, hp, hres, hsc1, hsf, hwr, hzd, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · linarith only [hDeq, hSeq, ha1, hcr1, hdeq, hg1, hmcap, hp, hres, hsc1, hsf, hwr, hzd, hzz]
        · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
          · linarith only [hDeq, hH, hP, hSeq, hVeq, ha, ha1, hcf, hcr1, hcr2, hdeq, hdl, hep0, hep1, hff, hg, hg1, hg1_0, hh, hh2, hloss, hm, hmcap, hmp, ho, hoy1, hoy2, hp, hpb1, hpb2, hpeq, hres, hsc1, hsc2, hsf, hwp, hwr, hyd, hyy0, hyy1, hzd, hzz]
          · omega
        · linarith only [hDeq, hSeq, ha1, hcr2, hdeq, hg1, hmcap, hp, hres, hsc1, hsf, hwr, hzd, hzz]

private theorem logNat6418_three_near_A
    (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb : ℤ)
    (ha : 0 ≤ a) (hh : 0 ≤ h) (ho : 0 ≤ o) (hg : 0 ≤ g) (hg1_0 : 0 ≤ g1)
    (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) (hP : 0 ≤ P) (hwp : 0 ≤ wp) (hm : 0 ≤ m)
    (ha1 : a = 1) (hh2 : 2 ≤ h) (hmcap : m ≤ 2 * th - 4) (hres : 18 ≤ a + zz + 4 * sc)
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
    (horigY : (g = 0 ∧ yy = 0) ∨ (1 ≤ g ∧ yy = 1))
    (H : ℤ) (hH : 32 ≤ H)
    (hg1 : H ≤ g1) (hzd0 : zd = 0) (hzz : zz = 1) :
    7 * g1 - 5 * R - 3 * k - 14 * x - 7 * zz - 2 * (zd + a + 2 * g1 - 6 * x + sc - 2 * Vv - zz) ≤ (-25) := by
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
  · linarith only [hDeq, hH, hSeq, hVeq, ha1, hdeq, hff, hg1, hh2, hloss, hpeq, hres, hsc2, hsf, hwp, hyy1, hzd, hzz]
  · rcases hpe with ⟨hp, hpl⟩ | hp
    · linarith only [hDeq, hH, hSeq, hVeq, ha1, hdeq, hdl, hep0, hff, hg1, hh2, hloss, hp, hpeq, hres, hsc2, hsf, hwp, hyy1, hzd, hzz]
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · linarith only [hDeq, hSeq, hVeq, ha1, hcr1, hdeq, hloss, hmcap, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
        · linarith only [hDeq, hH, hSeq, hVeq, ha1, hcr1, hcr2, hdeq, hdl, hep0, hff, hg1, hh2, hmcap, hp, hsf, hwr, hyd, hyy1, hzd0]
        · linarith only [hDeq, hH, hSeq, hVeq, ha1, hcr1, hcr2, hdeq, hdl, hep0, hff, hg1, hmcap, hp, hpb1, hsf, hwr, hyd, hyy1, hzd0]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · linarith only [hDeq, hSeq, hVeq, ha1, hcr1, hdeq, hloss, hmcap, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
        · linarith only [hDeq, hH, hSeq, hVeq, ha1, hcr1, hcr2, hdeq, hdl, hep0, hff, hg1, hh2, hmcap, hp, hsf, hwr, hyd, hyy1, hzd0]
        · linarith only [hDeq, hH, hSeq, hVeq, ha1, hcr1, hcr2, hdeq, hdl, hep0, hff, hg1, hh2, hmcap, hp, hsf, hwr, hyd, hyy1, hzd0]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · linarith only [hDeq, hSeq, hVeq, ha1, hcr1, hdeq, hloss, hmcap, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
        · linarith only [hDeq, hH, hSeq, hVeq, ha1, hcr1, hcr2, hdeq, hdl, hep0, hff, hg1, hh2, hmcap, hp, hsf, hwr, hyd, hyy1, hzd0]
        · linarith only [hDeq, hH, hSeq, hVeq, ha1, hcr1, hcr2, hdeq, hdl, hep0, hff, hg1, hh2, hmcap, hp, hsf, hwr, hyd, hyy1, hzd0]

private theorem logNat6418_three_near_B
    (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb : ℤ)
    (ha : 0 ≤ a) (hh : 0 ≤ h) (ho : 0 ≤ o) (hg : 0 ≤ g) (hg1_0 : 0 ≤ g1)
    (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) (hP : 0 ≤ P) (hwp : 0 ≤ wp) (hm : 0 ≤ m)
    (ha1 : a = 1) (hh2 : 2 ≤ h) (hmcap : m ≤ 2 * th - 4) (hres : 18 ≤ a + zz + 4 * sc)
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
    (horigY : (g = 0 ∧ yy = 0) ∨ (1 ≤ g ∧ yy = 1))
    (H : ℤ) (hH : 32 ≤ H)
    (hg1 : H ≤ g1) (hzd0 : zd = 0) (hzz : zz = 1) :
    7 * g1 - 5 * R - 3 * k - 14 * x - 7 * zz - 2 * (g1 + yd - wp) ≤ (-25) := by
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
  · rcases hpe with ⟨hp, hpl⟩ | hp
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
          · omega
          · linarith only [hDeq, hSeq, ha1, hcr1, hff, hh2, hloss, hoy1, hpeq, hres, hsc2, hsf, hyd, hyy1, hzd, hzz]
        · linarith only [hDeq, hH, hSeq, ha1, hcr1, hcr2, hdl, hff, hg1, hpb1, hpl, hres, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · linarith only [hDeq, hH, hSeq, ha1, hcr1, hcr2, hdl, hff, hg1, hpb1, hpl, hres, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
          · linarith only [hDeq, hH, hP, hSeq, hVeq, ha, ha1, hcf, hcr1, hcr2, hdeq, hdl, hep0, hep1, hff, hg, hg1, hg1_0, hh, hh2, hloss, hm, hmcap, hmp, ho, hoy1, hoy2, hp, hpb1, hpb2, hpeq, hpl, hres, hsc1, hsc2, hsf, hwp, hwr, hyd, hyy0, hyy1, hzd, hzd0, hzz]
          · linarith only [hDeq, hSeq, ha1, hcr1, hff, hh2, hloss, hoy1, hpeq, hres, hsc2, hsf, hyd, hyy1, hzd, hzz]
        · linarith only [hDeq, hH, hSeq, ha1, hcr1, hep0, hff, hg1, hh2, hm, hpl, hres, hsf, hyd, hyy1, hzz]
        · linarith only [hDeq, hH, hSeq, ha1, hcr1, hcr2, hep0, hff, hg1, hh2, hm, hpl, hres, hsf, hyd, hyy1, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
          · linarith only [hDeq, hH, hP, hSeq, hVeq, ha, ha1, hcf, hcr1, hcr2, hdeq, hdl, hep0, hep1, hff, hg, hg1, hg1_0, hh, hh2, hloss, hm, hmcap, hmp, ho, hoy1, hoy2, hp, hpb1, hpb2, hpeq, hpl, hres, hsc1, hsc2, hsf, hwp, hwr, hyd, hyy0, hyy1, hzd, hzd0, hzz]
          · linarith only [hDeq, hSeq, ha1, hcr1, hff, hh2, hloss, hoy1, hpeq, hres, hsc2, hsf, hyd, hyy1, hzd, hzz]
        · linarith only [hDeq, hH, hSeq, ha1, hcr1, hep0, hff, hg1, hh2, hm, hpl, hres, hsf, hyd, hyy1, hzz]
        · linarith only [hDeq, hH, hSeq, ha1, hcr1, hcr2, hep0, hff, hg1, hh2, hm, hpl, hres, hsf, hyd, hyy1, hzz]
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · linarith only [hDeq, hH, hSeq, ha1, hep1, hff, hg1, hloss, hm, hp, hpb1, hpeq, hres, hsc2, hsf, hwp, hyd, hyy1, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · linarith only [hDeq, hH, hSeq, ha1, hcr1, hff, hg1, hh2, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hyd, hyy1, hzd, hzz]
        · linarith only [hDeq, hH, hSeq, ha1, hcr1, hcr2, hdl, hep0, hff, hg1, hh2, hp, hres, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · linarith only [hDeq, hH, hSeq, ha1, hcr1, hcr2, hdl, hep0, hff, hg1, hh2, hp, hres, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · linarith only [hDeq, hH, hSeq, ha1, hcr1, hff, hg1, hh2, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hyd, hyy1, hzd, hzz]
        · linarith only [hDeq, hH, hSeq, ha1, hcr1, hcr2, hdl, hep0, hff, hg1, hh2, hp, hres, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · linarith only [hDeq, hH, hSeq, ha1, hcr1, hcr2, hdl, hep0, hff, hg1, hh2, hp, hres, hsf, hwr, hyd, hyy1, hzd0, hzz]
  · rcases hpe with ⟨hp, hpl⟩ | hp
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · linarith only [hDeq, hSeq, ha1, hcr1, hff, hh2, hloss, hmcap, hpeq, hres, hsc1, hsc2, hsf, hwr, hyd, hyy1, hzd, hzz]
        · linarith only [hDeq, hH, ha1, hcr1, hcr2, hdl, hep0, hff, hg1, hpb1, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0]
        · linarith only [hDeq, hH, ha1, hcr1, hcr2, hdl, hep0, hff, hg1, hpb1, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · linarith only [hDeq, hSeq, ha1, hcr1, hff, hh2, hloss, hmcap, hpeq, hres, hsc1, hsc2, hsf, hwr, hyd, hyy1, hzd, hzz]
        · linarith only [hDeq, hH, ha1, hcr1, hcr2, hdl, hep0, hff, hg1, hh2, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0]
        · linarith only [hDeq, hH, ha1, hcr1, hcr2, hdl, hep0, hff, hg1, hh2, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · linarith only [hDeq, hSeq, ha1, hcr1, hff, hh2, hloss, hmcap, hpeq, hres, hsc1, hsc2, hsf, hwr, hyd, hyy1, hzd, hzz]
        · linarith only [hDeq, hH, ha1, hcr1, hcr2, hdl, hep0, hff, hg1, hh2, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0]
        · linarith only [hDeq, hH, ha1, hcr1, hcr2, hdl, hep0, hff, hg1, hh2, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0]
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · linarith only [hDeq, hH, hSeq, ha1, hcf, hff, hg1, hh2, hloss, hmcap, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hyd, hyy1, hzz]
      · linarith only [hDeq, hH, hSeq, ha1, hcf, hdl, hep0, hff, hg1, hh2, hloss, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hyd, hyy1, hzz]
      · linarith only [hDeq, hH, hSeq, ha1, hcf, hdl, hep0, hff, hg1, hh2, hloss, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hyd, hyy1, hzz]

private theorem logNat6418_one_away_pos
    (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb : ℤ)
    (ha : 0 ≤ a) (hh : (-1 : ℤ) ≤ h) (ho : (-1 : ℤ) ≤ o) (hg : 0 ≤ g) (hg1_0 : 0 ≤ g1)
    (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) (hP : 0 ≤ P) (hwp : 0 ≤ wp) (hm : 0 ≤ m)
    (hmcap : m ≤ 2 * th) (hres : -10 ≤ a + zz + 4 * sc)
    (hyy : yy = 0 ∨ yy = 1) (hff : a + h = 2 * o + yy) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g)
    (hep : 2 * ep - m = 0 ∨ 2 * ep - m = 1) (hdl : 2 * ep ≤ k + 2)
    (hsc : (2 * m ≤ th ∧ loss ≤ 2) ∨ (th ≤ 2 * m ∧ loss ≤ 2 * m - th + 2))
    (hpe : (ep ≤ th - m ∧ ep ≤ a + 2 * R + 1) ∨ th - m - a = 2 * R + 1)
    (hmp : g - R - pb ≤ P + 1)
    (hpb : (th - ep - h ≤ 1 ∧ pb = 0) ∨ (1 ≤ th - ep - h ∧ 2 * pb - (th - ep - h) = -1) ∨ (1 ≤ th - ep - h ∧ 2 * pb - (th - ep - h) = 0))
    (hcf : P = e2 + 2 * wp)
    (hcr : (wp = g + zd ∧ g + zd ≤ g1 + yd) ∨ (wp = g1 + yd ∧ g1 + yd ≤ g + zd) ∨ (g + zd = g1 + yd ∧ g + zd ≤ wp))
    (hpeq : fw = wp + (R - g1)) (hdeq : k = 2 * kr)
    (hloss : loss = -(o + 2 * fw)) (hDeq : x = e2 + wp) (hVeq : Vv = kr - 2 * x)
    (hSeq : sc = k + R - g1)
    (horigY : (g = 0 ∧ yy = 0) ∨ (1 ≤ g ∧ yy = 1))
    (H : ℤ) (hH : 32 ≤ H)
    (hg1 : g1 = 0) (hzz : zz = 0) :
    7 * g1 - 5 * R - 3 * k - 14 * x - 7 * zz + 2 * (3 * kr - 2 * x - sc - zz) ≤ (11) := by
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
  · rcases hpe with ⟨hp, hpl⟩ | hp
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · linarith only [hDeq, hP, hcf, hcr1, hdeq, hff, hg1, hh, hm, hmcap, hmp, hpb2, hres, hsf, hwr, hyy1, hzd, hzz]
        · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
          · linarith only [hDeq, hdeq, hep0, hff, hg1, hh, hm, hmcap, hoy1, hoy2, hpl, hres, hsf, hwp, hwr, hzz]
          · linarith only [hDeq, hP, hSeq, ha, hcf, hdeq, hdl, hep1, hff, hg1, hmp, hoy1, hp, hpb1, hpb2, hsf, hwr, hyy1, hzz]
        · linarith only [hDeq, hP, hcf, hcr2, hdeq, hff, hg1, hh, hm, hmcap, hmp, hpb2, hres, hsf, hwr, hyy1, hzd, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · linarith only [hDeq, hP, hcf, hcr1, hdeq, hff, hg1, hh, hloss, hm, hmcap, hpeq, hres, hsc2, hsf, hwr, hyy1, hzd, hzz]
        · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
          · linarith only [hDeq, hdeq, hep0, hff, hg1, hh, hm, hmcap, hoy1, hoy2, hpl, hres, hsf, hwp, hwr, hzz]
          · omega
        · linarith only [hDeq, hP, hcf, hcr2, hdeq, hff, hg1, hh, hloss, hm, hmcap, hpeq, hres, hsc2, hsf, hwr, hyy1, hzd, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · linarith only [hDeq, hP, hcf, hcr1, hdeq, hff, hg1, hh, hloss, hm, hmcap, hpeq, hres, hsc2, hsf, hwr, hyy1, hzd, hzz]
        · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
          · linarith only [hDeq, hdeq, hep0, hff, hg1, hh, hm, hmcap, hoy1, hoy2, hpl, hres, hsf, hwp, hwr, hzz]
          · omega
        · linarith only [hDeq, hP, hcf, hcr2, hdeq, hff, hg1, hh, hloss, hm, hmcap, hpeq, hres, hsc2, hsf, hwr, hyy1, hzd, hzz]
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · linarith only [hDeq, hcr1, hdeq, hg1, hloss, hm, hmcap, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
        · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
          · linarith only [hDeq, hdeq, hff, hg1, hh, hm, hmcap, hoy1, hoy2, hp, hres, hsf, hwp, hwr, hzz]
          · linarith only [hDeq, hP, hSeq, ha, hcf, hdeq, hdl, hep1, hff, hg1, hmp, hoy1, hp, hpb1, hpb2, hsf, hwr, hyy1, hzz]
        · linarith only [hDeq, hcf, hcr2, hdeq, hg1, hm, hmcap, hmp, hp, hpb2, hres, hsf, hwr, hzd, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · linarith only [hDeq, hcr1, hdeq, hg1, hloss, hm, hmcap, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
        · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
          · linarith only [hDeq, hdeq, hff, hg1, hh, hm, hmcap, hoy1, hoy2, hp, hres, hsf, hwp, hwr, hzz]
          · linarith only [hDeq, hP, hSeq, ha, hcf, hdeq, hdl, hep0, hff, hg1, hh, hoy1, hp, hsc1, hsf, hwr, hyy1, hzz]
        · linarith only [hDeq, hcr2, hdeq, hg1, hloss, hm, hp, hpeq, hres, hsc1, hsc2, hsf, hwr, hzd, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · linarith only [hDeq, hcr1, hdeq, hg1, hloss, hm, hmcap, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
        · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
          · linarith only [hDeq, hdeq, hff, hg1, hh, hm, hmcap, hoy1, hoy2, hp, hres, hsf, hwp, hwr, hzz]
          · linarith only [hDeq, hP, hSeq, ha, hcf, hdeq, hdl, hep0, hff, hg1, hh, hoy1, hp, hsc1, hsf, hwr, hyy1, hzz]
        · linarith only [hDeq, hcr2, hdeq, hg1, hloss, hm, hp, hpeq, hres, hsc1, hsc2, hsf, hwr, hzd, hzz]
  · rcases hpe with ⟨hp, hpl⟩ | hp
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · linarith only [hDeq, hP, hcf, hcr1, hdeq, hff, hg1, hh, hm, hmcap, hmp, hpb2, hres, hsf, hwr, hyy1, hzd, hzz]
        · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
          · linarith only [hDeq, hdeq, hep0, hff, hg1, hh, hm, hmcap, hoy1, hoy2, hpl, hres, hsf, hwp, hwr, hzz]
          · linarith only [hDeq, hP, hSeq, ha, hcf, hdeq, hdl, hff, hg1, hmp, hoy1, hp, hpb1, hpb2, hsc1, hsf, hwr, hyy1, hzz]
        · linarith only [hDeq, hP, hcf, hcr2, hdeq, hff, hg1, hh, hm, hmcap, hmp, hpb2, hres, hsf, hwr, hyy1, hzd, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · linarith only [hDeq, hP, hcf, hcr1, hdeq, hep0, hff, hg1, hh, hloss, hmcap, hmp, hpb2, hpeq, hres, hsc2, hsf, hwr, hyy1, hzd, hzz]
        · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
          · linarith only [hDeq, hdeq, hep0, hff, hg1, hh, hm, hmcap, hoy1, hoy2, hpl, hres, hsf, hwp, hwr, hzz]
          · linarith only [hDeq, hP, hSeq, hcf, hdeq, hdl, hep0, hff, hg1, hh, hmp, hoy1, hpb2, hpl, hsc1, hsf, hwr, hyy1, hzz]
        · linarith only [hDeq, hP, hcf, hcr2, hdeq, hep0, hff, hg1, hh, hloss, hmcap, hmp, hpb2, hpeq, hres, hsc2, hsf, hwr, hyy1, hzd, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · linarith only [hDeq, hP, hcf, hcr1, hdeq, hep0, hff, hg1, hh, hloss, hmcap, hp, hpeq, hres, hsc2, hsf, hwr, hyy1, hzd, hzz]
        · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
          · linarith only [hDeq, hdeq, hep0, hff, hg1, hh, hm, hmcap, hoy1, hoy2, hpl, hres, hsf, hwp, hwr, hzz]
          · linarith only [hDeq, hP, hSeq, hcf, hdeq, hdl, hep0, hff, hg1, hh, hloss, hoy1, hpeq, hpl, hsc1, hsc2, hsf, hwr, hyy1, hzz]
        · linarith only [hDeq, hP, hcf, hcr2, hdeq, hep0, hff, hg1, hh, hloss, hmcap, hp, hpeq, hres, hsc2, hsf, hwr, hyy1, hzd, hzz]
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · linarith only [hDeq, hcf, hcr1, hdeq, hg1, hloss, hmcap, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
        · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
          · linarith only [hDeq, hdeq, hff, hg1, hh, hm, hmcap, hoy1, hoy2, hp, hres, hsf, hwp, hwr, hzz]
          · linarith only [hDeq, hSeq, ha, hcf, hdeq, hdl, hff, hg1, hmp, hoy1, hp, hpb1, hpb2, hsc1, hsf, hwr, hyy1, hzz]
        · linarith only [hDeq, hcf, hcr2, hdeq, hg1, hm, hmcap, hmp, hp, hpb2, hres, hsf, hwr, hzd, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · linarith only [hDeq, hcf, hcr1, hdeq, hep0, hg1, hh, hloss, hmcap, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
        · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
          · linarith only [hDeq, hdeq, hff, hg1, hh, hm, hmcap, hoy1, hoy2, hp, hres, hsf, hwp, hwr, hzz]
          · linarith only [hDeq, hP, hSeq, ha, hcf, hdeq, hdl, hep0, hff, hg1, hh, hmp, hoy1, hp, hpb2, hsf, hwr, hyy1, hzz]
        · linarith only [hDeq, hcf, hcr2, hdeq, hep0, hg1, hh, hloss, hmcap, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
          · linarith only [hDeq, hdeq, hff, hg1, hh, hm, hmcap, hoy1, hoy2, hp, hres, hsf, hwp, hwr, hzz]
          · linarith only [hDeq, hSeq, ha, hcr1, hdeq, hdl, hep0, hff, hg1, hh, hmcap, hoy1, hp, hsf, hwr, hyy1, hzd]
        · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
          · linarith only [hDeq, hdeq, hff, hg1, hh, hm, hmcap, hoy1, hoy2, hp, hres, hsf, hwp, hwr, hzz]
          · linarith only [hDeq, hP, hSeq, ha, hcf, hdeq, hdl, hep0, hff, hg1, hh, hmp, hoy1, hp, hpb2, hsf, hwr, hyy1, hzz]
        · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
          · linarith only [hDeq, hdeq, hff, hg1, hh, hm, hmcap, hoy1, hoy2, hp, hres, hsf, hwp, hwr, hzz]
          · linarith only [hDeq, hSeq, ha, hcr2, hdeq, hdl, hep0, hff, hg1, hh, hmcap, hoy1, hp, hsf, hwr, hyy1, hzd]

private theorem logNat6418_one_away_neg
    (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb : ℤ)
    (ha : 0 ≤ a) (hh : (-1 : ℤ) ≤ h) (ho : (-1 : ℤ) ≤ o) (hg : 0 ≤ g) (hg1_0 : 0 ≤ g1)
    (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) (hP : 0 ≤ P) (hwp : 0 ≤ wp) (hm : 0 ≤ m)
    (hmcap : m ≤ 2 * th) (hres : -10 ≤ a + zz + 4 * sc)
    (hyy : yy = 0 ∨ yy = 1) (hff : a + h = 2 * o + yy) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g)
    (hep : 2 * ep - m = 0 ∨ 2 * ep - m = 1) (hdl : 2 * ep ≤ k + 2)
    (hsc : (2 * m ≤ th ∧ loss ≤ 2) ∨ (th ≤ 2 * m ∧ loss ≤ 2 * m - th + 2))
    (hpe : (ep ≤ th - m ∧ ep ≤ a + 2 * R + 1) ∨ th - m - a = 2 * R + 1)
    (hmp : g - R - pb ≤ P + 1)
    (hpb : (th - ep - h ≤ 1 ∧ pb = 0) ∨ (1 ≤ th - ep - h ∧ 2 * pb - (th - ep - h) = -1) ∨ (1 ≤ th - ep - h ∧ 2 * pb - (th - ep - h) = 0))
    (hcf : P = e2 + 2 * wp)
    (hcr : (wp = g + zd ∧ g + zd ≤ g1 + yd) ∨ (wp = g1 + yd ∧ g1 + yd ≤ g + zd) ∨ (g + zd = g1 + yd ∧ g + zd ≤ wp))
    (hpeq : fw = wp + (R - g1)) (hdeq : k = 2 * kr)
    (hloss : loss = -(o + 2 * fw)) (hDeq : x = e2 + wp) (hVeq : Vv = kr - 2 * x)
    (hSeq : sc = k + R - g1)
    (horigY : (g = 0 ∧ yy = 0) ∨ (1 ≤ g ∧ yy = 1))
    (H : ℤ) (hH : 32 ≤ H)
    (hg1 : g1 = 0) (hzz : zz = 0) :
    7 * g1 - 5 * R - 3 * k - 14 * x - 7 * zz - 2 * (3 * kr - 2 * x - sc - zz) ≤ (11) := by
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
  · rcases hpe with ⟨hp, hpl⟩ | hp
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · linarith only [hDeq, hP, hSeq, hcf, hcr1, hdeq, hdl, hep0, hff, hg1, hh, hm, hmcap, hres, hsf, hwr, hyy1, hzd, hzz]
        · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
          · linarith only [hDeq, hSeq, hdeq, hdl, hep0, hff, hg1, hh, hm, hmcap, hoy1, hoy2, hres, hsf, hwp, hwr, hzz]
          · linarith only [hDeq, hSeq, ha, hcf, hdeq, hdl, hep0, hff, hg1, hm, hmp, hoy1, hpb1, hpb2, hsf, hwp, hwr, hyy1, hzz]
        · linarith only [hDeq, hP, hSeq, hcf, hcr2, hdeq, hdl, hep0, hff, hg1, hh, hm, hmcap, hres, hsf, hwr, hyy1, hzd, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · linarith only [hDeq, hP, hSeq, hcf, hcr1, hdeq, hdl, hep0, hff, hg1, hh, hm, hres, hsc1, hsf, hwr, hyy1, hzd, hzz]
        · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
          · linarith only [hDeq, hSeq, hdeq, hdl, hep0, hff, hg1, hh, hm, hmcap, hoy1, hoy2, hres, hsf, hwp, hwr, hzz]
          · omega
        · linarith only [hDeq, hP, hSeq, hcf, hcr2, hdeq, hdl, hep0, hff, hg1, hh, hm, hres, hsc1, hsf, hwr, hyy1, hzd, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · linarith only [hDeq, hP, hSeq, hcf, hcr1, hdeq, hdl, hep0, hff, hg1, hh, hm, hres, hsc1, hsf, hwr, hyy1, hzd, hzz]
        · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
          · linarith only [hDeq, hSeq, hdeq, hdl, hep0, hff, hg1, hh, hm, hmcap, hoy1, hoy2, hres, hsf, hwp, hwr, hzz]
          · omega
        · linarith only [hDeq, hP, hSeq, hcf, hcr2, hdeq, hdl, hep0, hff, hg1, hh, hm, hres, hsc1, hsf, hwr, hyy1, hzd, hzz]
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · linarith only [hDeq, hSeq, hcr1, hdeq, hloss, hm, hmcap, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
        · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
          · linarith only [hDeq, hSeq, hdeq, hff, hg1, hh, hm, hmcap, hoy1, hoy2, hp, hres, hsf, hwp, hwr, hzz]
          · linarith only [hDeq, hP, hSeq, ha, hcf, hdeq, hdl, hep0, hff, hg1, hoy1, hp, hpb1, hsf, hwp, hwr, hyy1, hzz]
        · linarith only [hDeq, hSeq, hcf, hcr2, hdeq, hg1, hm, hmcap, hmp, hp, hpb2, hres, hsf, hwr, hzd, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · linarith only [hDeq, hSeq, hcr1, hdeq, hloss, hm, hmcap, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
        · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
          · linarith only [hDeq, hSeq, hdeq, hff, hg1, hh, hm, hmcap, hoy1, hoy2, hp, hres, hsf, hwp, hwr, hzz]
          · linarith only [hDeq, hP, hSeq, ha, hcf, hdeq, hdl, hep0, hff, hg1, hh, hm, hoy1, hp, hsf, hwr, hyy1, hzz]
        · linarith only [hDeq, hSeq, hcf, hcr2, hdeq, hep0, hg1, hh, hm, hmcap, hmp, hp, hpb2, hres, hsf, hwr, hzd, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · linarith only [hDeq, hSeq, hcr1, hdeq, hloss, hm, hmcap, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
        · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
          · linarith only [hDeq, hSeq, hdeq, hff, hg1, hh, hm, hmcap, hoy1, hoy2, hp, hres, hsf, hwp, hwr, hzz]
          · linarith only [hDeq, hP, hSeq, ha, hcf, hdeq, hdl, hep0, hff, hg1, hh, hm, hoy1, hp, hsf, hwr, hyy1, hzz]
        · linarith only [hDeq, hSeq, hcr2, hdeq, hloss, hm, hmcap, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
  · rcases hpe with ⟨hp, hpl⟩ | hp
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · linarith only [hDeq, hP, hSeq, hcf, hcr1, hdeq, hdl, hep0, hff, hg1, hh, hm, hmcap, hres, hsf, hwr, hyy1, hzd, hzz]
        · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
          · linarith only [hDeq, hSeq, hdeq, hdl, hep0, hff, hg1, hh, hm, hmcap, hoy1, hoy2, hres, hsf, hwp, hwr, hzz]
          · linarith only [hDeq, hP, hSeq, ha, hcf, hdeq, hdl, hep0, hff, hg1, hmp, hoy1, hpb1, hpb2, hsc1, hsf, hwr, hyy1, hzz]
        · linarith only [hDeq, hP, hSeq, hcf, hcr2, hdeq, hdl, hep0, hff, hg1, hh, hm, hmcap, hres, hsf, hwr, hyy1, hzd, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · linarith only [hDeq, hP, hSeq, hcf, hcr1, hdeq, hdl, hep0, hff, hg1, hh, hm, hmcap, hres, hsf, hwr, hyy1, hzd, hzz]
        · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
          · linarith only [hDeq, hSeq, hdeq, hdl, hep0, hff, hg1, hh, hm, hmcap, hoy1, hoy2, hres, hsf, hwp, hwr, hzz]
          · linarith only [hDeq, hP, hSeq, hcf, hdeq, hdl, hep0, hff, hg1, hh, ho, hoy1, hpl, hsc1, hsf, hwr, hyy1, hzz]
        · linarith only [hDeq, hP, hSeq, hcf, hcr2, hdeq, hdl, hep0, hff, hg1, hh, hm, hmcap, hres, hsf, hwr, hyy1, hzd, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · linarith only [hDeq, hP, hSeq, hcf, hcr1, hdeq, hdl, hep0, hff, hg1, hh, hm, hmcap, hres, hsf, hwr, hyy1, hzd, hzz]
        · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
          · linarith only [hDeq, hSeq, hdeq, hdl, hep0, hff, hg1, hh, hm, hmcap, hoy1, hoy2, hres, hsf, hwp, hwr, hzz]
          · linarith only [hDeq, hP, hSeq, hcf, hdeq, hdl, hep0, hff, hg1, hh, ho, hoy1, hpl, hsc1, hsf, hwr, hyy1, hzz]
        · linarith only [hDeq, hP, hSeq, hcf, hcr2, hdeq, hdl, hep0, hff, hg1, hh, hm, hmcap, hres, hsf, hwr, hyy1, hzd, hzz]
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · linarith only [hDeq, hSeq, hcr1, hdeq, hloss, hmcap, hp, hpeq, hres, hsc1, hsc2, hsf, hwr, hzd, hzz]
        · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
          · linarith only [hDeq, hSeq, hdeq, hff, hg1, hh, hm, hmcap, hoy1, hoy2, hp, hres, hsf, hwp, hwr, hzz]
          · linarith only [hDeq, hSeq, ha, hcf, hdeq, hdl, hep0, hff, hg1, hmp, hoy1, hp, hpb1, hpb2, hsc1, hsf, hwr, hyy1, hzz]
        · linarith only [hDeq, hSeq, hcf, hcr2, hdeq, hg1, hm, hmcap, hmp, hp, hpb2, hres, hsf, hwr, hzd, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · linarith only [hDeq, hSeq, hcr1, hdeq, hloss, hm, hmcap, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
        · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
          · linarith only [hDeq, hSeq, hdeq, hff, hg1, hh, hm, hmcap, hoy1, hoy2, hp, hres, hsf, hwp, hwr, hzz]
          · linarith only [hDeq, hP, hSeq, ha, hcf, hdeq, hdl, hep0, hff, hg1, hh, hoy1, hp, hsc1, hsf, hwr, hyy1, hzz]
        · linarith only [hDeq, hSeq, hcf, hcr2, hdeq, hep0, hg1, hh, hmcap, hmp, hp, hpb2, hres, hsc1, hsf, hwr, hzd, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · linarith only [hDeq, hSeq, hcr1, hdeq, hloss, hm, hmcap, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
        · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
          · linarith only [hDeq, hSeq, hdeq, hff, hg1, hh, hm, hmcap, hoy1, hoy2, hp, hres, hsf, hwp, hwr, hzz]
          · linarith only [hDeq, hP, hSeq, ha, hcf, hdeq, hdl, hep0, hff, hg1, hh, hoy1, hp, hsc1, hsf, hwr, hyy1, hzz]
        · linarith only [hDeq, hSeq, hcr2, hdeq, hloss, hmcap, hp, hpeq, hres, hsc1, hsc2, hsf, hwr, hzd, hzz]

private theorem logNat6418_one_near_A
    (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb : ℤ)
    (ha : 0 ≤ a) (hh : (-1 : ℤ) ≤ h) (ho : (-1 : ℤ) ≤ o) (hg : 0 ≤ g) (hg1_0 : 0 ≤ g1)
    (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) (hP : 0 ≤ P) (hwp : 0 ≤ wp) (hm : 0 ≤ m)
    (hmcap : m ≤ 2 * th) (hres : -10 ≤ a + zz + 4 * sc)
    (hyy : yy = 0 ∨ yy = 1) (hff : a + h = 2 * o + yy) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g)
    (hep : 2 * ep - m = 0 ∨ 2 * ep - m = 1) (hdl : 2 * ep ≤ k + 2)
    (hsc : (2 * m ≤ th ∧ loss ≤ 2) ∨ (th ≤ 2 * m ∧ loss ≤ 2 * m - th + 2))
    (hpe : (ep ≤ th - m ∧ ep ≤ a + 2 * R + 1) ∨ th - m - a = 2 * R + 1)
    (hmp : g - R - pb ≤ P + 1)
    (hpb : (th - ep - h ≤ 1 ∧ pb = 0) ∨ (1 ≤ th - ep - h ∧ 2 * pb - (th - ep - h) = -1) ∨ (1 ≤ th - ep - h ∧ 2 * pb - (th - ep - h) = 0))
    (hcf : P = e2 + 2 * wp)
    (hcr : (wp = g + zd ∧ g + zd ≤ g1 + yd) ∨ (wp = g1 + yd ∧ g1 + yd ≤ g + zd) ∨ (g + zd = g1 + yd ∧ g + zd ≤ wp))
    (hpeq : fw = wp + (R - g1)) (hdeq : k = 2 * kr)
    (hloss : loss = -(o + 2 * fw)) (hDeq : x = e2 + wp) (hVeq : Vv = kr - 2 * x)
    (hSeq : sc = k + R - g1)
    (horigY : (g = 0 ∧ yy = 0) ∨ (1 ≤ g ∧ yy = 1))
    (H : ℤ) (hH : 32 ≤ H)
    (hg1 : H ≤ g1) (hzd0 : zd = 0) (hzz : zz = 1) :
    7 * g1 - 5 * R - 3 * k - 14 * x - 7 * zz - 2 * (zd + a + 2 * g1 - 6 * x + sc - 2 * Vv - zz) ≤ (11) := by
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
  · linarith only [hDeq, hH, hP, hSeq, hVeq, ha, hcf, hdeq, hff, hg1, hh, hloss, hpeq, hres, hsc2, hsf, hyy1, hzd, hzz]
  · rcases hpe with ⟨hp, hpl⟩ | hp
    · linarith only [hDeq, hH, hP, hSeq, hVeq, ha, hcf, hdeq, hdl, hep0, hff, hg1, hh, hloss, hp, hpeq, hres, hsc2, hsf, hyy1, hzd, hzz]
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
          · omega
          · omega
        · linarith only [hDeq, hH, hSeq, hVeq, ha, hcr1, hcr2, hdeq, hdl, hep0, hff, hg1, hh, hmcap, hp, hsf, hwr, hyd, hyy1, hzd0]
        · linarith only [hDeq, hH, hSeq, hVeq, ha, hcf, hcr1, hcr2, hdeq, hdl, hep0, hff, hg1, hh, hmp, hp, hpb2, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
          · linarith only [hDeq, hH, hSeq, hVeq, hcf, hcr1, hdeq, hdl, hep0, hff, hg1, hloss, hmp, hoy1, hp, hpb1, hpb2, hpeq, hsc2, hsf, hwr, hyy0, hzd0, hzz]
          · omega
        · linarith only [hDeq, hH, hSeq, hVeq, ha, hcr1, hcr2, hdeq, hdl, hep0, hff, hg1, hh, hmcap, hp, hsf, hwr, hyd, hyy1, hzd0]
        · linarith only [hDeq, hH, hSeq, hVeq, ha, hcf, hcr1, hcr2, hdeq, hdl, hep0, hff, hg1, hh, hmp, hp, hpb2, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
          · linarith only [hDeq, hH, hSeq, hVeq, hcf, hcr1, hdeq, hdl, hep0, hff, hg1, hloss, hmp, hoy1, hp, hpb1, hpb2, hpeq, hsc2, hsf, hwr, hyy0, hzd0, hzz]
          · omega
        · linarith only [hDeq, hH, hSeq, hVeq, ha, hcr1, hcr2, hdeq, hdl, hep0, hff, hg1, hh, hmcap, hp, hsf, hwr, hyd, hyy1, hzd0]
        · linarith only [hDeq, hH, hSeq, hVeq, ha, hcr1, hcr2, hdeq, hdl, hep0, hff, hg1, hh, hmcap, hp, hsf, hwr, hyd, hyy1, hzd0]

private theorem logNat6418_one_near_B
    (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb : ℤ)
    (ha : 0 ≤ a) (hh : (-1 : ℤ) ≤ h) (ho : (-1 : ℤ) ≤ o) (hg : 0 ≤ g) (hg1_0 : 0 ≤ g1)
    (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) (hP : 0 ≤ P) (hwp : 0 ≤ wp) (hm : 0 ≤ m)
    (hmcap : m ≤ 2 * th) (hres : -10 ≤ a + zz + 4 * sc)
    (hyy : yy = 0 ∨ yy = 1) (hff : a + h = 2 * o + yy) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g)
    (hep : 2 * ep - m = 0 ∨ 2 * ep - m = 1) (hdl : 2 * ep ≤ k + 2)
    (hsc : (2 * m ≤ th ∧ loss ≤ 2) ∨ (th ≤ 2 * m ∧ loss ≤ 2 * m - th + 2))
    (hpe : (ep ≤ th - m ∧ ep ≤ a + 2 * R + 1) ∨ th - m - a = 2 * R + 1)
    (hmp : g - R - pb ≤ P + 1)
    (hpb : (th - ep - h ≤ 1 ∧ pb = 0) ∨ (1 ≤ th - ep - h ∧ 2 * pb - (th - ep - h) = -1) ∨ (1 ≤ th - ep - h ∧ 2 * pb - (th - ep - h) = 0))
    (hcf : P = e2 + 2 * wp)
    (hcr : (wp = g + zd ∧ g + zd ≤ g1 + yd) ∨ (wp = g1 + yd ∧ g1 + yd ≤ g + zd) ∨ (g + zd = g1 + yd ∧ g + zd ≤ wp))
    (hpeq : fw = wp + (R - g1)) (hdeq : k = 2 * kr)
    (hloss : loss = -(o + 2 * fw)) (hDeq : x = e2 + wp) (hVeq : Vv = kr - 2 * x)
    (hSeq : sc = k + R - g1)
    (horigY : (g = 0 ∧ yy = 0) ∨ (1 ≤ g ∧ yy = 1))
    (H : ℤ) (hH : 32 ≤ H)
    (hg1 : H ≤ g1) (hzd0 : zd = 0) (hzz : zz = 1) :
    7 * g1 - 5 * R - 3 * k - 14 * x - 7 * zz - 2 * (g1 + yd - wp) ≤ (11) := by
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
  · rcases hpe with ⟨hp, hpl⟩ | hp
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
          · linarith only [hDeq, hP, hSeq, hcf, hcr1, hdl, hff, hloss, hoy1, hoy2, hpb1, hpeq, hres, hsc2, hsf, hwr, hyd, hzd0, hzz]
          · linarith only [hDeq, hSeq, ha, hcr1, hdl, hff, hloss, hoy1, hpb1, hpeq, hres, hsc2, hsf, hwr, hyd, hyy1, hzd, hzz]
        · linarith only [hDeq, hH, hSeq, ha, hcr1, hcr2, hdl, hff, hg1, hpb1, hpl, hres, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · linarith only [hDeq, hH, hSeq, ha, hcr1, hcr2, hdl, hff, hg1, hpb1, hpl, hres, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
          · linarith only [hDeq, hP, hSeq, hcf, hcr1, hff, hh, hloss, hoy1, hoy2, hpeq, hres, hsc2, hsf, hyd, hzd0, hzz]
          · linarith only [hDeq, hSeq, hcr1, hff, hh, hloss, ho, hoy1, hpeq, hres, hsc2, hsf, hyd, hyy1, hzd, hzz]
        · linarith only [hDeq, hH, hSeq, hcr1, hep0, hff, hg1, hh, hm, ho, hpl, hres, hsf, hyd, hyy1, hzz]
        · linarith only [hDeq, hH, hSeq, hcr1, hcr2, hff, hg1, hh, hloss, ho, hpeq, hres, hsc2, hsf, hyd, hyy1, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
          · linarith only [hDeq, hP, hSeq, hcf, hcr1, hff, hh, hloss, hoy1, hoy2, hpeq, hres, hsc2, hsf, hyd, hzd0, hzz]
          · linarith only [hDeq, hSeq, hcr1, hff, hh, hloss, ho, hoy1, hpeq, hres, hsc2, hsf, hyd, hyy1, hzd, hzz]
        · linarith only [hDeq, hH, hSeq, hcr1, hep0, hff, hg1, hh, hm, ho, hpl, hres, hsf, hyd, hyy1, hzz]
        · linarith only [hDeq, hH, hSeq, hcr1, hcr2, hff, hg1, hh, hloss, ho, hpeq, hres, hsc2, hsf, hyd, hyy1, hzz]
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · linarith only [hDeq, hH, hSeq, ha, hep1, hff, hg1, hloss, hm, hp, hpb1, hpeq, hres, hsc2, hsf, hwp, hyd, hyy1, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · linarith only [hDeq, hH, hSeq, ha, hcr1, hff, hg1, hh, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hyd, hyy1, hzd, hzz]
        · linarith only [hDeq, hH, hSeq, ha, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hp, hres, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · linarith only [hDeq, hH, hSeq, ha, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hp, hres, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · linarith only [hDeq, hH, hSeq, ha, hcr1, hff, hg1, hh, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hyd, hyy1, hzd, hzz]
        · linarith only [hDeq, hH, hSeq, ha, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hp, hres, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · linarith only [hDeq, hH, hSeq, ha, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hp, hres, hsf, hwr, hyd, hyy1, hzd0, hzz]
  · rcases hpe with ⟨hp, hpl⟩ | hp
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
          · linarith only [hDeq, hP, hcf, hcr1, hdl, hep0, hloss, hoy1, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
          · linarith only [hDeq, hSeq, ha, hcr1, hdl, hff, hloss, hoy1, hp, hpb1, hpeq, hres, hsc2, hsf, hwr, hyd, hyy1, hzd, hzz]
        · linarith only [hDeq, hH, ha, hcr1, hcr2, hdl, hep0, hff, hg1, hpb1, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0]
        · linarith only [hDeq, hH, ha, hcr1, hcr2, hdl, hep0, hff, hg1, hpb1, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
          · linarith only [hDeq, hP, hcf, hcr1, hdl, hep0, hloss, hoy1, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
          · linarith only [hDeq, hSeq, hcr1, hep0, hff, hh, hloss, ho, hoy1, hp, hpeq, hres, hsc2, hsf, hwr, hyd, hyy1, hzd, hzz]
        · linarith only [hDeq, hH, hcr1, hcr2, hdl, hep0, hff, hg1, hh, ho, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0]
        · linarith only [hDeq, hH, hcr1, hcr2, hdl, hep0, hff, hg1, hh, ho, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
          · linarith only [hDeq, hP, hcf, hcr1, hdl, hep0, hloss, hoy1, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
          · linarith only [hDeq, hSeq, hcr1, hep0, hff, hh, hloss, ho, hoy1, hp, hpeq, hres, hsc2, hsf, hwr, hyd, hyy1, hzd, hzz]
        · linarith only [hDeq, hH, hcr1, hcr2, hdl, hep0, hff, hg1, hh, ho, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0]
        · linarith only [hDeq, hH, hcr1, hcr2, hdl, hep0, hff, hg1, hh, ho, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0]
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · linarith only [hDeq, hH, hSeq, ha, hcf, hff, hg1, hh, hloss, hmcap, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hyd, hyy1, hzz]
      · linarith only [hDeq, hH, hSeq, ha, hcf, hdl, hep0, hff, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hyd, hyy1, hzz]
      · linarith only [hDeq, hH, hSeq, ha, hcf, hdl, hep0, hff, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hyd, hyy1, hzz]

private theorem logNat6418_zero_away_pos
    (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb : ℤ)
    (ha : 0 ≤ a) (hh : (-1 : ℤ) ≤ h) (ho : (-1 : ℤ) ≤ o) (hg : 0 ≤ g) (hg1_0 : 0 ≤ g1)
    (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) (hP : 0 ≤ P) (hwp : 0 ≤ wp) (hm : 0 ≤ m)
    (hmcap : m ≤ 2 * th) (hres : -11 ≤ a + zz + 4 * sc)
    (hyy : yy = 0 ∨ yy = 1) (hff : a + h = 2 * o + yy) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g)
    (hep : 2 * ep - m = 0 ∨ 2 * ep - m = 1) (hdl : 2 * ep ≤ k + 2)
    (hsc : (2 * m ≤ th ∧ loss ≤ 2) ∨ (th ≤ 2 * m ∧ loss ≤ 2 * m - th + 2))
    (hpe : (ep ≤ th - m ∧ ep ≤ a + 2 * R + 1) ∨ th - m - a = 2 * R + 1)
    (hmp : g - R - pb ≤ P + 1)
    (hpb : (th - ep - h ≤ 1 ∧ pb = 0) ∨ (1 ≤ th - ep - h ∧ 2 * pb - (th - ep - h) = -1) ∨ (1 ≤ th - ep - h ∧ 2 * pb - (th - ep - h) = 0))
    (hcf : P = e2 + 2 * wp)
    (hcr : (wp = g + zd ∧ g + zd ≤ g1 + yd) ∨ (wp = g1 + yd ∧ g1 + yd ≤ g + zd) ∨ (g + zd = g1 + yd ∧ g + zd ≤ wp))
    (hpeq : fw = wp + (R - g1)) (hdeq : k = 2 * kr)
    (hloss : loss = -(o + 2 * fw)) (hDeq : x = e2 + wp) (hVeq : Vv = kr - 2 * x)
    (hSeq : sc = k + R - g1)
    (horigY : (g = 0 ∧ yy = 0) ∨ (1 ≤ g ∧ yy = 1))
    (H : ℤ) (hH : 32 ≤ H)
    (hg1 : g1 = 0) (hzz : zz = 0) :
    7 * g1 - 5 * R - 3 * k - 14 * x - 7 * zz + 2 * (3 * kr - 2 * x - sc - zz) ≤ (12) := by
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
  · rcases hpe with ⟨hp, hpl⟩ | hp
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · linarith only [hDeq, hP, hSeq, hcf, hdeq, hdl, hep0, hff, hg1, hh, hm, hmcap, hmp, hpb2, hpl, hsf, hwr, hyy1, hzz]
      · linarith only [hDeq, hP, hSeq, hcf, hdeq, hdl, hep0, hff, hg1, hh, hm, hmp, hpb2, hpl, hsf, hwr, hyy1, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · linarith only [hDeq, hSeq, hcr1, hdeq, hdl, hep0, hg1, hloss, hm, hmcap, hpeq, hsc2, hsf, hwr, hzd]
        · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
          · linarith only [hDeq, hdeq, hep0, hff, hg1, hh, hm, hmcap, hoy1, hoy2, hpl, hres, hsf, hwp, hwr, hzz]
          · omega
        · linarith only [hDeq, hSeq, hcr2, hdeq, hdl, hep0, hg1, hloss, hm, hmcap, hpeq, hsc2, hsf, hwr, hzd]
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · linarith only [hDeq, hP, hSeq, hcf, hdeq, hdl, hep0, hff, hg1, hh, hm, hmcap, hmp, hp, hpb2, hsf, hwr, hyy1, hzz]
      · linarith only [hDeq, hP, hSeq, hcf, hdeq, hdl, hep0, hff, hg1, hh, hm, hmcap, hmp, hp, hpb2, hsf, hwr, hyy1, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · linarith only [hDeq, hcr1, hdeq, hg1, hloss, hm, hmcap, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
        · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
          · linarith only [hDeq, hdeq, hff, hg1, hh, hm, hmcap, hoy1, hoy2, hp, hres, hsf, hwp, hwr, hzz]
          · linarith only [hDeq, hP, hSeq, ha, hcf, hdeq, hdl, hep0, hff, hg1, hh, hoy1, hp, hsc1, hsf, hwr, hyy1, hzz]
        · linarith only [hDeq, hcr2, hdeq, hg1, hloss, hm, hp, hpeq, hres, hsc1, hsc2, hsf, hwr, hzd, hzz]
  · rcases hpe with ⟨hp, hpl⟩ | hp
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · linarith only [hDeq, hP, hSeq, hcf, hdeq, hdl, hep0, hff, hg1, hh, hm, hmcap, hmp, hpb2, hpl, hsf, hwr, hyy1, hzz]
      · linarith only [hDeq, hP, hSeq, hcf, hdeq, hdl, hep0, hff, hg1, hh, hm, hmp, hpb2, hpl, hsf, hwr, hyy1, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · linarith only [hDeq, hSeq, hcr1, hdeq, hdl, hep0, hg1, hloss, hmcap, hp, hpeq, hsc2, hsf, hwr, hzd]
        · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
          · linarith only [hDeq, hdeq, hep0, hff, hg1, hh, hm, hmcap, hoy1, hoy2, hpl, hres, hsf, hwp, hwr, hzz]
          · linarith only [hDeq, hP, hSeq, hcf, hdeq, hdl, hep0, hff, hg1, hh, hloss, hoy1, hpeq, hpl, hsc1, hsc2, hsf, hwr, hyy1, hzz]
        · linarith only [hDeq, hSeq, hcr2, hdeq, hdl, hep0, hg1, hloss, hmcap, hp, hpeq, hsc2, hsf, hwr, hzd]
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · linarith only [hDeq, hP, hSeq, hcf, hdeq, hdl, hep0, hff, hg1, hh, hm, hmcap, hmp, hp, hpb2, hsf, hwr, hyy1, hzz]
      · linarith only [hDeq, hP, hSeq, hcf, hdeq, hdl, hep0, hff, hg1, hh, hm, hmcap, hmp, hp, hpb2, hsf, hwr, hyy1, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · linarith only [hDeq, hSeq, hcf, hcr1, hdeq, hdl, hep0, hg1, hh, hloss, hmcap, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzd, hzz]
        · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
          · linarith only [hDeq, hdeq, hff, hg1, hh, hm, hmcap, hoy1, hoy2, hp, hres, hsf, hwp, hwr, hzz]
          · linarith only [hDeq, hP, hSeq, ha, hcf, hdeq, hdl, hep0, hff, hg1, hh, hmp, hoy1, hp, hpb2, hsf, hwr, hyy1, hzz]
        · linarith only [hDeq, hSeq, hcf, hcr2, hdeq, hdl, hep0, hg1, hh, hloss, hmcap, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzd, hzz]

private theorem logNat6418_zero_away_neg
    (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb : ℤ)
    (ha : 0 ≤ a) (hh : (-1 : ℤ) ≤ h) (ho : (-1 : ℤ) ≤ o) (hg : 0 ≤ g) (hg1_0 : 0 ≤ g1)
    (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) (hP : 0 ≤ P) (hwp : 0 ≤ wp) (hm : 0 ≤ m)
    (hmcap : m ≤ 2 * th) (hres : -11 ≤ a + zz + 4 * sc)
    (hyy : yy = 0 ∨ yy = 1) (hff : a + h = 2 * o + yy) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g)
    (hep : 2 * ep - m = 0 ∨ 2 * ep - m = 1) (hdl : 2 * ep ≤ k + 2)
    (hsc : (2 * m ≤ th ∧ loss ≤ 2) ∨ (th ≤ 2 * m ∧ loss ≤ 2 * m - th + 2))
    (hpe : (ep ≤ th - m ∧ ep ≤ a + 2 * R + 1) ∨ th - m - a = 2 * R + 1)
    (hmp : g - R - pb ≤ P + 1)
    (hpb : (th - ep - h ≤ 1 ∧ pb = 0) ∨ (1 ≤ th - ep - h ∧ 2 * pb - (th - ep - h) = -1) ∨ (1 ≤ th - ep - h ∧ 2 * pb - (th - ep - h) = 0))
    (hcf : P = e2 + 2 * wp)
    (hcr : (wp = g + zd ∧ g + zd ≤ g1 + yd) ∨ (wp = g1 + yd ∧ g1 + yd ≤ g + zd) ∨ (g + zd = g1 + yd ∧ g + zd ≤ wp))
    (hpeq : fw = wp + (R - g1)) (hdeq : k = 2 * kr)
    (hloss : loss = -(o + 2 * fw)) (hDeq : x = e2 + wp) (hVeq : Vv = kr - 2 * x)
    (hSeq : sc = k + R - g1)
    (horigY : (g = 0 ∧ yy = 0) ∨ (1 ≤ g ∧ yy = 1))
    (H : ℤ) (hH : 32 ≤ H)
    (hg1 : g1 = 0) (hzz : zz = 0) :
    7 * g1 - 5 * R - 3 * k - 14 * x - 7 * zz - 2 * (3 * kr - 2 * x - sc - zz) ≤ (12) := by
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
  · rcases hpe with ⟨hp, hpl⟩ | hp
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · linarith only [hDeq, hP, hSeq, hcf, hdeq, hdl, hep0, hff, hg1, hh, hm, hmp, hpb2, hpl, hsc1, hsf, hwr, hyy1, hzz]
      · linarith only [hDeq, hP, hSeq, hcf, hdeq, hdl, hep0, hff, hg1, hh, hm, hmp, hpb2, hpl, hsf, hwr, hyy1, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · linarith only [hDeq, hSeq, hcr1, hdeq, hdl, hep0, hg1, hloss, hm, hpeq, hsc1, hsc2, hsf, hwr, hzd]
        · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
          · linarith only [hDeq, hSeq, hdeq, hdl, hep0, hff, hg1, hh, hm, hmcap, hoy1, hoy2, hres, hsf, hwp, hwr, hzz]
          · omega
        · linarith only [hDeq, hSeq, hcr2, hdeq, hdl, hep0, hg1, hloss, hm, hpeq, hsc1, hsc2, hsf, hwr, hzd]
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · linarith only [hDeq, hP, hSeq, hcf, hdeq, hdl, hep0, hff, hg1, hh, hm, hmcap, hmp, hp, hpb2, hsf, hwr, hyy1, hzz]
      · linarith only [hDeq, hP, hSeq, hcf, hdeq, hdl, hep0, hff, hg1, hh, hm, hmcap, hmp, hp, hpb2, hsf, hwr, hyy1, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · linarith only [hDeq, hSeq, hcr1, hdeq, hloss, hm, hmcap, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
        · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
          · linarith only [hDeq, hSeq, hdeq, hff, hg1, hh, hm, hmcap, hoy1, hoy2, hp, hres, hsf, hwp, hwr, hzz]
          · linarith only [hDeq, hP, hSeq, ha, hcf, hdeq, hdl, hep0, hff, hg1, hh, hm, hoy1, hp, hsf, hwr, hyy1, hzz]
        · linarith only [hDeq, hSeq, hcr2, hdeq, hloss, hm, hmcap, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
  · rcases hpe with ⟨hp, hpl⟩ | hp
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · linarith only [hDeq, hP, hSeq, hcf, hdeq, hdl, hep0, hff, hg1, hh, hm, hmcap, hmp, hpb2, hpl, hsf, hwr, hyy1, hzz]
      · linarith only [hDeq, hP, hSeq, hcf, hdeq, hdl, hep0, hff, hg1, hh, hm, hmp, hpb2, hpl, hsf, hwr, hyy1, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · linarith only [hDeq, hSeq, hcr1, hdeq, hdl, hep0, hg1, hloss, hm, hmcap, hpeq, hsc2, hsf, hwr, hzd]
        · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
          · linarith only [hDeq, hSeq, hdeq, hdl, hep0, hff, hg1, hh, hm, hmcap, hoy1, hoy2, hres, hsf, hwp, hwr, hzz]
          · linarith only [hDeq, hP, hSeq, hcf, hdeq, hdl, hep0, hff, hg1, hh, ho, hoy1, hpl, hsc1, hsf, hwr, hyy1, hzz]
        · linarith only [hDeq, hSeq, hcr2, hdeq, hdl, hep0, hg1, hloss, hm, hmcap, hpeq, hsc2, hsf, hwr, hzd]
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · linarith only [hDeq, hP, hSeq, hcf, hdeq, hdl, hep0, hff, hg1, hh, hm, hmcap, hmp, hp, hpb2, hsf, hwr, hyy1, hzz]
      · linarith only [hDeq, hP, hSeq, hcf, hdeq, hdl, hep0, hff, hg1, hh, hm, hmcap, hmp, hp, hpb2, hsf, hwr, hyy1, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · linarith only [hDeq, hSeq, hcr1, hdeq, hloss, hm, hmcap, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
        · rcases horigY with ⟨hoy1, hoy2⟩ | ⟨hoy1, hoy2⟩
          · linarith only [hDeq, hSeq, hdeq, hff, hg1, hh, hm, hmcap, hoy1, hoy2, hp, hres, hsf, hwp, hwr, hzz]
          · linarith only [hDeq, hP, hSeq, ha, hcf, hdeq, hdl, hep0, hff, hg1, hh, hoy1, hp, hsc1, hsf, hwr, hyy1, hzz]
        · linarith only [hDeq, hSeq, hcr2, hdeq, hloss, hmcap, hp, hpeq, hres, hsc1, hsc2, hsf, hwr, hzd, hzz]

private theorem logNat6418_zero_near_A
    (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb : ℤ)
    (ha : 0 ≤ a) (hh : (-1 : ℤ) ≤ h) (ho : (-1 : ℤ) ≤ o) (hg : 0 ≤ g) (hg1_0 : 0 ≤ g1)
    (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) (hP : 0 ≤ P) (hwp : 0 ≤ wp) (hm : 0 ≤ m)
    (hmcap : m ≤ 2 * th) (hres : -11 ≤ a + zz + 4 * sc)
    (hyy : yy = 0 ∨ yy = 1) (hff : a + h = 2 * o + yy) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g)
    (hep : 2 * ep - m = 0 ∨ 2 * ep - m = 1) (hdl : 2 * ep ≤ k + 2)
    (hsc : (2 * m ≤ th ∧ loss ≤ 2) ∨ (th ≤ 2 * m ∧ loss ≤ 2 * m - th + 2))
    (hpe : (ep ≤ th - m ∧ ep ≤ a + 2 * R + 1) ∨ th - m - a = 2 * R + 1)
    (hmp : g - R - pb ≤ P + 1)
    (hpb : (th - ep - h ≤ 1 ∧ pb = 0) ∨ (1 ≤ th - ep - h ∧ 2 * pb - (th - ep - h) = -1) ∨ (1 ≤ th - ep - h ∧ 2 * pb - (th - ep - h) = 0))
    (hcf : P = e2 + 2 * wp)
    (hcr : (wp = g + zd ∧ g + zd ≤ g1 + yd) ∨ (wp = g1 + yd ∧ g1 + yd ≤ g + zd) ∨ (g + zd = g1 + yd ∧ g + zd ≤ wp))
    (hpeq : fw = wp + (R - g1)) (hdeq : k = 2 * kr)
    (hloss : loss = -(o + 2 * fw)) (hDeq : x = e2 + wp) (hVeq : Vv = kr - 2 * x)
    (hSeq : sc = k + R - g1)
    (horigY : (g = 0 ∧ yy = 0) ∨ (1 ≤ g ∧ yy = 1))
    (H : ℤ) (hH : 32 ≤ H)
    (hg1 : H ≤ g1) (hzd0 : zd = 0) (hzz : zz = 1) :
    7 * g1 - 5 * R - 3 * k - 14 * x - 7 * zz - 2 * (zd + a + 2 * g1 - 6 * x + sc - 2 * Vv - zz) ≤ (12) := by
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
  · linarith only [hDeq, hH, hP, hSeq, hVeq, ha, hcf, hdeq, hff, hg1, hh, hloss, hpeq, hres, hsc2, hsf, hyy1, hzd, hzz]
  · rcases hpe with ⟨hp, hpl⟩ | hp
    · linarith only [hDeq, hH, hP, hSeq, hVeq, ha, hcf, hdeq, hdl, hep0, hff, hg1, hh, hloss, hp, hpeq, hres, hsc2, hsf, hyy1, hzd, hzz]
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · linarith only [hDeq, hSeq, hVeq, ha, hcf, hdeq, hloss, hmcap, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
      · linarith only [hDeq, hSeq, hVeq, ha, hcf, hdeq, hep0, hh, hloss, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · linarith only [hDeq, hSeq, hVeq, ha, hcr1, hdeq, hloss, hmcap, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
        · linarith only [hDeq, hH, hSeq, hVeq, ha, hcr1, hcr2, hdeq, hdl, hep0, hff, hg1, hh, hmcap, hp, hsf, hwr, hyd, hyy1, hzd0]
        · linarith only [hDeq, hH, hSeq, hVeq, ha, hcr1, hcr2, hdeq, hdl, hep0, hff, hg1, hh, hmcap, hp, hsf, hwr, hyd, hyy1, hzd0]

private theorem logNat6418_zero_near_B
    (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb : ℤ)
    (ha : 0 ≤ a) (hh : (-1 : ℤ) ≤ h) (ho : (-1 : ℤ) ≤ o) (hg : 0 ≤ g) (hg1_0 : 0 ≤ g1)
    (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) (hP : 0 ≤ P) (hwp : 0 ≤ wp) (hm : 0 ≤ m)
    (hmcap : m ≤ 2 * th) (hres : -11 ≤ a + zz + 4 * sc)
    (hyy : yy = 0 ∨ yy = 1) (hff : a + h = 2 * o + yy) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g)
    (hep : 2 * ep - m = 0 ∨ 2 * ep - m = 1) (hdl : 2 * ep ≤ k + 2)
    (hsc : (2 * m ≤ th ∧ loss ≤ 2) ∨ (th ≤ 2 * m ∧ loss ≤ 2 * m - th + 2))
    (hpe : (ep ≤ th - m ∧ ep ≤ a + 2 * R + 1) ∨ th - m - a = 2 * R + 1)
    (hmp : g - R - pb ≤ P + 1)
    (hpb : (th - ep - h ≤ 1 ∧ pb = 0) ∨ (1 ≤ th - ep - h ∧ 2 * pb - (th - ep - h) = -1) ∨ (1 ≤ th - ep - h ∧ 2 * pb - (th - ep - h) = 0))
    (hcf : P = e2 + 2 * wp)
    (hcr : (wp = g + zd ∧ g + zd ≤ g1 + yd) ∨ (wp = g1 + yd ∧ g1 + yd ≤ g + zd) ∨ (g + zd = g1 + yd ∧ g + zd ≤ wp))
    (hpeq : fw = wp + (R - g1)) (hdeq : k = 2 * kr)
    (hloss : loss = -(o + 2 * fw)) (hDeq : x = e2 + wp) (hVeq : Vv = kr - 2 * x)
    (hSeq : sc = k + R - g1)
    (horigY : (g = 0 ∧ yy = 0) ∨ (1 ≤ g ∧ yy = 1))
    (H : ℤ) (hH : 32 ≤ H)
    (hg1 : H ≤ g1) (hzd0 : zd = 0) (hzz : zz = 1) :
    7 * g1 - 5 * R - 3 * k - 14 * x - 7 * zz - 2 * (g1 + yd - wp) ≤ (12) := by
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
  · linarith only [hDeq, hP, hSeq, hcf, hff, hh, hloss, ho, hpeq, hres, hsc2, hsf, hyd, hyy1, hzz]
  · rcases hpe with ⟨hp, hpl⟩ | hp
    · linarith only [hDeq, hP, hcf, hdl, hep0, hloss, hmcap, ho, hp, hpeq, hsc2, hsf, hyd, hzz]
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · linarith only [hDeq, hH, hSeq, ha, hcf, hff, hg1, hh, hloss, hmcap, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hyd, hyy1, hzz]
      · linarith only [hDeq, hH, hSeq, ha, hcf, hdl, hep0, hff, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hyd, hyy1, hzz]
      · linarith only [hDeq, hH, ha, hcf, hdl, hep0, hff, hg1, hh, hloss, hmcap, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hyd, hyy1, hzz]

def TerminalSiteKind.logNewBonus6418 : TerminalSiteKind → ℤ
  | .exterior => 0
  | .high => 0
  | .exception => 0
  | .three => 10
  | .one => -6
  | .zero => -8

theorem TerminalPointRows.logNew6418_near_6418 {k : TerminalSiteKind} {n : TerminalPointNumbers}
    (data : TerminalPointRows k n) (root32 : n.secondNumerator % 32 = 0) (rootPos : 0 < n.secondNumerator)
    (h3det : k = .three → 2 * n.halfPole + 4 ≤ n.determinant) :
    4 * n.secondNumerator - 2 * n.firstDirection - n.determinant - 10 * n.terminalDenominator - 2 * n.finalSource + k.logNewBonus6418 ≤ 2 * min n.logFirst n.logSecond := by
  have hsc := hsc_of_6418 data
  have hpe := hpe_of_6418 data
  have hpb := hpb_of_6418 (k := k) (n := n)
  have h32 : 32 ≤ n.secondNumerator := by omega
  cases k with
  | exterior =>
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.logNewBonus6418, mul_zero, add_zero, sub_zero] at hsc hpe hpb ⊢
    have hA := logNew6418_exterior_near_A
      n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
      n.firstDenominator n.secondDenominator n.crossOrder n.crossPolynomial n.effectivePole
      n.initialSource n.finalSource n.secondCoefficient n.wronskianOrder n.determinant
      n.determinantRoot n.shiftedLoss n.firstDirection n.firstCompanion n.terminalDenominator
      n.terminalVOrder n.resultantDirection n.halfPole (n.middlePayment 0)
      data.leading_nonneg (by simpa [TerminalSiteKind.lowAllowance] using data.middle_lower)
      (by simpa [TerminalSiteKind.lowAllowance] using data.source_lower)
      data.first_numerator_nonneg data.second_numerator_nonneg
      data.first_denominator_nonneg data.second_denominator_nonneg
      data.cross_nonneg data.cross_polynomial_nonneg data.effective_pole_nonneg
      data.effective_pole_cap
      data.first_source_simple data.first_factor data.second_factor data.wronskian
      (hep_of_6418 n) (by simpa [TerminalSiteKind.lowAllowance] using data.determinant_lower)
      hsc hpe (by simpa [TerminalSiteKind.lowAllowance] using data.middle_plane) hpb
      data.cross_formula (hcr_of_6418 data)
      data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
      (32 : ℤ) le_rfl
      (by omega) (by rcases data.coprime_second with h | h <;> omega)
      (data.exteriorY1 rfl rootPos)
    have hB := logNew6418_exterior_near_B
      n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
      n.firstDenominator n.secondDenominator n.crossOrder n.crossPolynomial n.effectivePole
      n.initialSource n.finalSource n.secondCoefficient n.wronskianOrder n.determinant
      n.determinantRoot n.shiftedLoss n.firstDirection n.firstCompanion n.terminalDenominator
      n.terminalVOrder n.resultantDirection n.halfPole (n.middlePayment 0)
      data.leading_nonneg (by simpa [TerminalSiteKind.lowAllowance] using data.middle_lower)
      (by simpa [TerminalSiteKind.lowAllowance] using data.source_lower)
      data.first_numerator_nonneg data.second_numerator_nonneg
      data.first_denominator_nonneg data.second_denominator_nonneg
      data.cross_nonneg data.cross_polynomial_nonneg data.effective_pole_nonneg
      data.effective_pole_cap
      data.first_source_simple data.first_factor data.second_factor data.wronskian
      (hep_of_6418 n) (by simpa [TerminalSiteKind.lowAllowance] using data.determinant_lower)
      hsc hpe (by simpa [TerminalSiteKind.lowAllowance] using data.middle_plane) hpb
      data.cross_formula (hcr_of_6418 data)
      data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
      (32 : ℤ) le_rfl
      (by omega) (by rcases data.coprime_second with h | h <;> omega)
      (data.exteriorY1 rfl rootPos)
    unfold TerminalPointNumbers.logFirst TerminalPointNumbers.logSecond
    rcases le_total (n.secondDenominator + n.leading + n.resultantDirection + 2 * (n.secondNumerator - 3 * n.terminalDenominator) - 2 * n.terminalVOrder - n.finalSource) (n.secondNumerator + n.firstDenominator - n.crossPolynomial) with hm | hm
    · rw [min_eq_left hm]; linarith only [hA]
    · rw [min_eq_right hm]; linarith only [hB]
  | high =>
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.logNewBonus6418, mul_zero, add_zero, sub_zero] at hsc hpe hpb ⊢
    have hA := logNew6418_high_near_A
      n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
      n.firstDenominator n.secondDenominator n.crossOrder n.crossPolynomial n.effectivePole
      n.initialSource n.finalSource n.secondCoefficient n.wronskianOrder n.determinant
      n.determinantRoot n.shiftedLoss n.firstDirection n.firstCompanion n.terminalDenominator
      n.terminalVOrder n.resultantDirection n.halfPole (n.middlePayment 0)
      data.leading_nonneg (by simpa [TerminalSiteKind.lowAllowance] using data.middle_lower)
      (by simpa [TerminalSiteKind.lowAllowance] using data.source_lower)
      data.first_numerator_nonneg data.second_numerator_nonneg
      data.first_denominator_nonneg data.second_denominator_nonneg
      data.cross_nonneg data.cross_polynomial_nonneg data.effective_pole_nonneg
      data.effective_pole_cap (by have := data.high_resultant rfl (Or.inl rfl); omega)
      data.first_source_simple data.first_factor data.second_factor data.wronskian
      (hep_of_6418 n) (by simpa [TerminalSiteKind.lowAllowance] using data.determinant_lower)
      hsc hpe (by simpa [TerminalSiteKind.lowAllowance] using data.middle_plane) hpb
      data.cross_formula (hcr_of_6418 data)
      data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
      (horigY_of_6418 data rfl)
      (32 : ℤ) le_rfl
      (by omega) (by rcases data.coprime_second with h | h <;> omega)
      (by have hz := data.originY1 rfl; rw [ite_eq_left rootPos] at hz; exact hz)
    have hB := logNew6418_high_near_B
      n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
      n.firstDenominator n.secondDenominator n.crossOrder n.crossPolynomial n.effectivePole
      n.initialSource n.finalSource n.secondCoefficient n.wronskianOrder n.determinant
      n.determinantRoot n.shiftedLoss n.firstDirection n.firstCompanion n.terminalDenominator
      n.terminalVOrder n.resultantDirection n.halfPole (n.middlePayment 0)
      data.leading_nonneg (by simpa [TerminalSiteKind.lowAllowance] using data.middle_lower)
      (by simpa [TerminalSiteKind.lowAllowance] using data.source_lower)
      data.first_numerator_nonneg data.second_numerator_nonneg
      data.first_denominator_nonneg data.second_denominator_nonneg
      data.cross_nonneg data.cross_polynomial_nonneg data.effective_pole_nonneg
      data.effective_pole_cap (by have := data.high_resultant rfl (Or.inl rfl); omega)
      data.first_source_simple data.first_factor data.second_factor data.wronskian
      (hep_of_6418 n) (by simpa [TerminalSiteKind.lowAllowance] using data.determinant_lower)
      hsc hpe (by simpa [TerminalSiteKind.lowAllowance] using data.middle_plane) hpb
      data.cross_formula (hcr_of_6418 data)
      data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
      (horigY_of_6418 data rfl)
      (32 : ℤ) le_rfl
      (by omega) (by rcases data.coprime_second with h | h <;> omega)
      (by have hz := data.originY1 rfl; rw [ite_eq_left rootPos] at hz; exact hz)
    unfold TerminalPointNumbers.logFirst TerminalPointNumbers.logSecond
    rcases le_total (n.secondDenominator + n.leading + n.resultantDirection + 2 * (n.secondNumerator - 3 * n.terminalDenominator) - 2 * n.terminalVOrder - n.finalSource) (n.secondNumerator + n.firstDenominator - n.crossPolynomial) with hm | hm
    · rw [min_eq_left hm]; linarith only [hA]
    · rw [min_eq_right hm]; linarith only [hB]
  | exception =>
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.logNewBonus6418, mul_zero, add_zero, sub_zero] at hsc hpe hpb ⊢
    have hA := logNew6418_exception_near_A
      n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
      n.firstDenominator n.secondDenominator n.crossOrder n.crossPolynomial n.effectivePole
      n.initialSource n.finalSource n.secondCoefficient n.wronskianOrder n.determinant
      n.determinantRoot n.shiftedLoss n.firstDirection n.firstCompanion n.terminalDenominator
      n.terminalVOrder n.resultantDirection n.halfPole (n.middlePayment 0)
      data.leading_nonneg (by simpa [TerminalSiteKind.lowAllowance] using data.middle_lower)
      (by simpa [TerminalSiteKind.lowAllowance] using data.source_lower)
      data.first_numerator_nonneg data.second_numerator_nonneg
      data.first_denominator_nonneg data.second_denominator_nonneg
      data.cross_nonneg data.cross_polynomial_nonneg data.effective_pole_nonneg
      data.effective_pole_cap (by have := data.high_resultant rfl (Or.inr (Or.inl rfl)); omega)
      data.first_source_simple data.first_factor data.second_factor data.wronskian
      (hep_of_6418 n) (by simpa [TerminalSiteKind.lowAllowance] using data.determinant_lower)
      hsc hpe (by simpa [TerminalSiteKind.lowAllowance] using data.middle_plane) hpb
      data.cross_formula (hcr_of_6418 data)
      data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
      (horigY_of_6418 data rfl)
      (32 : ℤ) le_rfl
      (by omega) (by rcases data.coprime_second with h | h <;> omega)
      (by have hz := data.originY1 rfl; rw [ite_eq_left rootPos] at hz; exact hz)
    have hB := logNew6418_exception_near_B
      n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
      n.firstDenominator n.secondDenominator n.crossOrder n.crossPolynomial n.effectivePole
      n.initialSource n.finalSource n.secondCoefficient n.wronskianOrder n.determinant
      n.determinantRoot n.shiftedLoss n.firstDirection n.firstCompanion n.terminalDenominator
      n.terminalVOrder n.resultantDirection n.halfPole (n.middlePayment 0)
      data.leading_nonneg (by simpa [TerminalSiteKind.lowAllowance] using data.middle_lower)
      (by simpa [TerminalSiteKind.lowAllowance] using data.source_lower)
      data.first_numerator_nonneg data.second_numerator_nonneg
      data.first_denominator_nonneg data.second_denominator_nonneg
      data.cross_nonneg data.cross_polynomial_nonneg data.effective_pole_nonneg
      data.effective_pole_cap (by have := data.high_resultant rfl (Or.inr (Or.inl rfl)); omega)
      data.first_source_simple data.first_factor data.second_factor data.wronskian
      (hep_of_6418 n) (by simpa [TerminalSiteKind.lowAllowance] using data.determinant_lower)
      hsc hpe (by simpa [TerminalSiteKind.lowAllowance] using data.middle_plane) hpb
      data.cross_formula (hcr_of_6418 data)
      data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
      (horigY_of_6418 data rfl)
      (32 : ℤ) le_rfl
      (by omega) (by rcases data.coprime_second with h | h <;> omega)
      (by have hz := data.originY1 rfl; rw [ite_eq_left rootPos] at hz; exact hz)
    unfold TerminalPointNumbers.logFirst TerminalPointNumbers.logSecond
    rcases le_total (n.secondDenominator + n.leading + n.resultantDirection + 2 * (n.secondNumerator - 3 * n.terminalDenominator) - 2 * n.terminalVOrder - n.finalSource) (n.secondNumerator + n.firstDenominator - n.crossPolynomial) with hm | hm
    · rw [min_eq_left hm]; linarith only [hA]
    · rw [min_eq_right hm]; linarith only [hB]
  | three =>
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.logNewBonus6418, mul_zero, add_zero, sub_zero] at hsc hpe hpb ⊢
    have hA := logNew6418_three_near_A
      n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
      n.firstDenominator n.secondDenominator n.crossOrder n.crossPolynomial n.effectivePole
      n.initialSource n.finalSource n.secondCoefficient n.wronskianOrder n.determinant
      n.determinantRoot n.shiftedLoss n.firstDirection n.firstCompanion n.terminalDenominator
      n.terminalVOrder n.resultantDirection n.halfPole (n.middlePayment 0)
      data.leading_nonneg (by simpa [TerminalSiteKind.lowAllowance] using data.middle_lower)
      (by simpa [TerminalSiteKind.lowAllowance] using data.source_lower)
      data.first_numerator_nonneg data.second_numerator_nonneg
      data.first_denominator_nonneg data.second_denominator_nonneg
      data.cross_nonneg data.cross_polynomial_nonneg data.effective_pole_nonneg
      (data.three_leading rfl) (data.three_middle rfl) (by have := data.three_effective_pole_cap rfl; omega) (by have := data.three_resultant rfl; omega)
      data.first_source_simple data.first_factor data.second_factor data.wronskian
      (hep_of_6418 n) (h3det rfl)
      hsc hpe (by simpa [TerminalSiteKind.lowAllowance] using data.middle_plane) hpb
      data.cross_formula (hcr_of_6418 data)
      data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
      (horigY_of_6418 data rfl)
      (32 : ℤ) le_rfl
      (by omega) (by rcases data.coprime_second with h | h <;> omega)
      (by have hz := data.originY1 rfl; rw [ite_eq_left rootPos] at hz; exact hz)
    have hB := logNew6418_three_near_B
      n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
      n.firstDenominator n.secondDenominator n.crossOrder n.crossPolynomial n.effectivePole
      n.initialSource n.finalSource n.secondCoefficient n.wronskianOrder n.determinant
      n.determinantRoot n.shiftedLoss n.firstDirection n.firstCompanion n.terminalDenominator
      n.terminalVOrder n.resultantDirection n.halfPole (n.middlePayment 0)
      data.leading_nonneg (by simpa [TerminalSiteKind.lowAllowance] using data.middle_lower)
      (by simpa [TerminalSiteKind.lowAllowance] using data.source_lower)
      data.first_numerator_nonneg data.second_numerator_nonneg
      data.first_denominator_nonneg data.second_denominator_nonneg
      data.cross_nonneg data.cross_polynomial_nonneg data.effective_pole_nonneg
      (data.three_leading rfl) (data.three_middle rfl) (by have := data.three_effective_pole_cap rfl; omega) (by have := data.three_resultant rfl; omega)
      data.first_source_simple data.first_factor data.second_factor data.wronskian
      (hep_of_6418 n) (h3det rfl)
      hsc hpe (by simpa [TerminalSiteKind.lowAllowance] using data.middle_plane) hpb
      data.cross_formula (hcr_of_6418 data)
      data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
      (horigY_of_6418 data rfl)
      (32 : ℤ) le_rfl
      (by omega) (by rcases data.coprime_second with h | h <;> omega)
      (by have hz := data.originY1 rfl; rw [ite_eq_left rootPos] at hz; exact hz)
    unfold TerminalPointNumbers.logFirst TerminalPointNumbers.logSecond
    rcases le_total (n.secondDenominator + n.leading + n.resultantDirection + 2 * (n.secondNumerator - 3 * n.terminalDenominator) - 2 * n.terminalVOrder - n.finalSource) (n.secondNumerator + n.firstDenominator - n.crossPolynomial) with hm | hm
    · rw [min_eq_left hm]; linarith only [hA]
    · rw [min_eq_right hm]; linarith only [hB]
  | one =>
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.logNewBonus6418, mul_one] at hsc hpe hpb ⊢
    have hA := logNew6418_one_near_A
      n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
      n.firstDenominator n.secondDenominator n.crossOrder n.crossPolynomial n.effectivePole
      n.initialSource n.finalSource n.secondCoefficient n.wronskianOrder n.determinant
      n.determinantRoot n.shiftedLoss n.firstDirection n.firstCompanion n.terminalDenominator
      n.terminalVOrder n.resultantDirection n.halfPole (n.middlePayment 1)
      data.leading_nonneg (by simpa [TerminalSiteKind.lowAllowance] using data.middle_lower)
      (by simpa [TerminalSiteKind.lowAllowance] using data.source_lower)
      data.first_numerator_nonneg data.second_numerator_nonneg
      data.first_denominator_nonneg data.second_denominator_nonneg
      data.cross_nonneg data.cross_polynomial_nonneg data.effective_pole_nonneg
      data.effective_pole_cap (by have := data.one_resultant rfl; omega)
      data.first_source_simple data.first_factor data.second_factor data.wronskian
      (hep_of_6418 n) (by simpa [TerminalSiteKind.lowAllowance] using data.determinant_lower)
      hsc (by rcases hpe with ⟨h1, h2⟩ | h3; { exact Or.inl ⟨h1, by omega⟩ }; { exact Or.inr (by omega) }) (by have := data.middle_plane; simp only [TerminalSiteKind.lowAllowance] at this; omega) (by rcases hpb with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩; { exact Or.inl ⟨by omega, h2⟩ }; { exact Or.inr (Or.inl ⟨by omega, by omega⟩) }; { exact Or.inr (Or.inr ⟨by omega, by omega⟩) })
      data.cross_formula (hcr_of_6418 data)
      data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
      (horigY_of_6418 data rfl)
      (32 : ℤ) le_rfl
      (by omega) (by rcases data.coprime_second with h | h <;> omega)
      (by have hz := data.originY1 rfl; rw [ite_eq_left rootPos] at hz; exact hz)
    have hB := logNew6418_one_near_B
      n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
      n.firstDenominator n.secondDenominator n.crossOrder n.crossPolynomial n.effectivePole
      n.initialSource n.finalSource n.secondCoefficient n.wronskianOrder n.determinant
      n.determinantRoot n.shiftedLoss n.firstDirection n.firstCompanion n.terminalDenominator
      n.terminalVOrder n.resultantDirection n.halfPole (n.middlePayment 1)
      data.leading_nonneg (by simpa [TerminalSiteKind.lowAllowance] using data.middle_lower)
      (by simpa [TerminalSiteKind.lowAllowance] using data.source_lower)
      data.first_numerator_nonneg data.second_numerator_nonneg
      data.first_denominator_nonneg data.second_denominator_nonneg
      data.cross_nonneg data.cross_polynomial_nonneg data.effective_pole_nonneg
      data.effective_pole_cap (by have := data.one_resultant rfl; omega)
      data.first_source_simple data.first_factor data.second_factor data.wronskian
      (hep_of_6418 n) (by simpa [TerminalSiteKind.lowAllowance] using data.determinant_lower)
      hsc (by rcases hpe with ⟨h1, h2⟩ | h3; { exact Or.inl ⟨h1, by omega⟩ }; { exact Or.inr (by omega) }) (by have := data.middle_plane; simp only [TerminalSiteKind.lowAllowance] at this; omega) (by rcases hpb with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩; { exact Or.inl ⟨by omega, h2⟩ }; { exact Or.inr (Or.inl ⟨by omega, by omega⟩) }; { exact Or.inr (Or.inr ⟨by omega, by omega⟩) })
      data.cross_formula (hcr_of_6418 data)
      data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
      (horigY_of_6418 data rfl)
      (32 : ℤ) le_rfl
      (by omega) (by rcases data.coprime_second with h | h <;> omega)
      (by have hz := data.originY1 rfl; rw [ite_eq_left rootPos] at hz; exact hz)
    unfold TerminalPointNumbers.logFirst TerminalPointNumbers.logSecond
    rcases le_total (n.secondDenominator + n.leading + n.resultantDirection + 2 * (n.secondNumerator - 3 * n.terminalDenominator) - 2 * n.terminalVOrder - n.finalSource) (n.secondNumerator + n.firstDenominator - n.crossPolynomial) with hm | hm
    · rw [min_eq_left hm]; linarith only [hA]
    · rw [min_eq_right hm]; linarith only [hB]
  | zero =>
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.logNewBonus6418, mul_one] at hsc hpe hpb ⊢
    have hA := logNew6418_zero_near_A
      n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
      n.firstDenominator n.secondDenominator n.crossOrder n.crossPolynomial n.effectivePole
      n.initialSource n.finalSource n.secondCoefficient n.wronskianOrder n.determinant
      n.determinantRoot n.shiftedLoss n.firstDirection n.firstCompanion n.terminalDenominator
      n.terminalVOrder n.resultantDirection n.halfPole (n.middlePayment 1)
      data.leading_nonneg (by simpa [TerminalSiteKind.lowAllowance] using data.middle_lower)
      (by simpa [TerminalSiteKind.lowAllowance] using data.source_lower)
      data.first_numerator_nonneg data.second_numerator_nonneg
      data.first_denominator_nonneg data.second_denominator_nonneg
      data.cross_nonneg data.cross_polynomial_nonneg data.effective_pole_nonneg
      data.effective_pole_cap (by have := data.zero_resultant rfl; omega)
      data.first_source_simple data.first_factor data.second_factor data.wronskian
      (hep_of_6418 n) (by simpa [TerminalSiteKind.lowAllowance] using data.determinant_lower)
      hsc (by rcases hpe with ⟨h1, h2⟩ | h3; { exact Or.inl ⟨h1, by omega⟩ }; { exact Or.inr (by omega) }) (by have := data.middle_plane; simp only [TerminalSiteKind.lowAllowance] at this; omega) (by rcases hpb with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩; { exact Or.inl ⟨by omega, h2⟩ }; { exact Or.inr (Or.inl ⟨by omega, by omega⟩) }; { exact Or.inr (Or.inr ⟨by omega, by omega⟩) })
      data.cross_formula (hcr_of_6418 data)
      data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
      (horigY_of_6418 data rfl)
      (32 : ℤ) le_rfl
      (by omega) (by rcases data.coprime_second with h | h <;> omega)
      (by have hz := data.originY1 rfl; rw [ite_eq_left rootPos] at hz; exact hz)
    have hB := logNew6418_zero_near_B
      n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
      n.firstDenominator n.secondDenominator n.crossOrder n.crossPolynomial n.effectivePole
      n.initialSource n.finalSource n.secondCoefficient n.wronskianOrder n.determinant
      n.determinantRoot n.shiftedLoss n.firstDirection n.firstCompanion n.terminalDenominator
      n.terminalVOrder n.resultantDirection n.halfPole (n.middlePayment 1)
      data.leading_nonneg (by simpa [TerminalSiteKind.lowAllowance] using data.middle_lower)
      (by simpa [TerminalSiteKind.lowAllowance] using data.source_lower)
      data.first_numerator_nonneg data.second_numerator_nonneg
      data.first_denominator_nonneg data.second_denominator_nonneg
      data.cross_nonneg data.cross_polynomial_nonneg data.effective_pole_nonneg
      data.effective_pole_cap (by have := data.zero_resultant rfl; omega)
      data.first_source_simple data.first_factor data.second_factor data.wronskian
      (hep_of_6418 n) (by simpa [TerminalSiteKind.lowAllowance] using data.determinant_lower)
      hsc (by rcases hpe with ⟨h1, h2⟩ | h3; { exact Or.inl ⟨h1, by omega⟩ }; { exact Or.inr (by omega) }) (by have := data.middle_plane; simp only [TerminalSiteKind.lowAllowance] at this; omega) (by rcases hpb with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩; { exact Or.inl ⟨by omega, h2⟩ }; { exact Or.inr (Or.inl ⟨by omega, by omega⟩) }; { exact Or.inr (Or.inr ⟨by omega, by omega⟩) })
      data.cross_formula (hcr_of_6418 data)
      data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
      (horigY_of_6418 data rfl)
      (32 : ℤ) le_rfl
      (by omega) (by rcases data.coprime_second with h | h <;> omega)
      (by have hz := data.originY1 rfl; rw [ite_eq_left rootPos] at hz; exact hz)
    unfold TerminalPointNumbers.logFirst TerminalPointNumbers.logSecond
    rcases le_total (n.secondDenominator + n.leading + n.resultantDirection + 2 * (n.secondNumerator - 3 * n.terminalDenominator) - 2 * n.terminalVOrder - n.finalSource) (n.secondNumerator + n.firstDenominator - n.crossPolynomial) with hm | hm
    · rw [min_eq_left hm]; linarith only [hA]
    · rw [min_eq_right hm]; linarith only [hB]

theorem TerminalPointRows.logNew6418_away_6418 {k : TerminalSiteKind} {n : TerminalPointNumbers}
    (data : TerminalPointRows k n) (rootZero : n.secondNumerator = 0)
    (h3det : k = .three → 2 * n.halfPole + 4 ≤ n.determinant) :
    4 * n.secondNumerator - 2 * n.firstDirection - n.determinant - 10 * n.terminalDenominator - 2 * n.finalSource + k.logNewBonus6418 + 2 * |n.logSigma| ≤ 0 := by
  have hsc := hsc_of_6418 data
  have hpe := hpe_of_6418 data
  have hpb := hpb_of_6418 (k := k) (n := n)
  cases k with
  | exterior =>
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.logNewBonus6418, mul_zero, add_zero, sub_zero] at hsc hpe hpb ⊢
    have h1 := logNew6418_exterior_away_pos
      n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
      n.firstDenominator n.secondDenominator n.crossOrder n.crossPolynomial n.effectivePole
      n.initialSource n.finalSource n.secondCoefficient n.wronskianOrder n.determinant
      n.determinantRoot n.shiftedLoss n.firstDirection n.firstCompanion n.terminalDenominator
      n.terminalVOrder n.resultantDirection n.halfPole (n.middlePayment 0)
      data.leading_nonneg (by simpa [TerminalSiteKind.lowAllowance] using data.middle_lower)
      (by simpa [TerminalSiteKind.lowAllowance] using data.source_lower)
      data.first_numerator_nonneg data.second_numerator_nonneg
      data.first_denominator_nonneg data.second_denominator_nonneg
      data.cross_nonneg data.cross_polynomial_nonneg data.effective_pole_nonneg
      data.effective_pole_cap
      data.first_source_simple data.first_factor data.second_factor data.wronskian
      (hep_of_6418 n) (by simpa [TerminalSiteKind.lowAllowance] using data.determinant_lower)
      hsc hpe (by simpa [TerminalSiteKind.lowAllowance] using data.middle_plane) hpb
      data.cross_formula (hcr_of_6418 data)
      data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
      (32 : ℤ) le_rfl
      rootZero data.second_source_simple
    have h2 := logNew6418_exterior_away_neg
      n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
      n.firstDenominator n.secondDenominator n.crossOrder n.crossPolynomial n.effectivePole
      n.initialSource n.finalSource n.secondCoefficient n.wronskianOrder n.determinant
      n.determinantRoot n.shiftedLoss n.firstDirection n.firstCompanion n.terminalDenominator
      n.terminalVOrder n.resultantDirection n.halfPole (n.middlePayment 0)
      data.leading_nonneg (by simpa [TerminalSiteKind.lowAllowance] using data.middle_lower)
      (by simpa [TerminalSiteKind.lowAllowance] using data.source_lower)
      data.first_numerator_nonneg data.second_numerator_nonneg
      data.first_denominator_nonneg data.second_denominator_nonneg
      data.cross_nonneg data.cross_polynomial_nonneg data.effective_pole_nonneg
      data.effective_pole_cap
      data.first_source_simple data.first_factor data.second_factor data.wronskian
      (hep_of_6418 n) (by simpa [TerminalSiteKind.lowAllowance] using data.determinant_lower)
      hsc hpe (by simpa [TerminalSiteKind.lowAllowance] using data.middle_plane) hpb
      data.cross_formula (hcr_of_6418 data)
      data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
      (32 : ℤ) le_rfl
      rootZero data.second_source_simple
    unfold TerminalPointNumbers.logSigma
    rcases le_total 0 (3 * n.determinantRoot - 2 * n.terminalDenominator - n.resultantDirection - n.finalSource) with hs | hs
    · rw [abs_of_nonneg hs]; linarith only [h1]
    · rw [abs_of_nonpos hs]; linarith only [h2]
  | high =>
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.logNewBonus6418, mul_zero, add_zero, sub_zero] at hsc hpe hpb ⊢
    have h1 := logNew6418_high_away_pos
      n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
      n.firstDenominator n.secondDenominator n.crossOrder n.crossPolynomial n.effectivePole
      n.initialSource n.finalSource n.secondCoefficient n.wronskianOrder n.determinant
      n.determinantRoot n.shiftedLoss n.firstDirection n.firstCompanion n.terminalDenominator
      n.terminalVOrder n.resultantDirection n.halfPole (n.middlePayment 0)
      data.leading_nonneg (by simpa [TerminalSiteKind.lowAllowance] using data.middle_lower)
      (by simpa [TerminalSiteKind.lowAllowance] using data.source_lower)
      data.first_numerator_nonneg data.second_numerator_nonneg
      data.first_denominator_nonneg data.second_denominator_nonneg
      data.cross_nonneg data.cross_polynomial_nonneg data.effective_pole_nonneg
      data.effective_pole_cap (by have := data.high_resultant rfl (Or.inl rfl); omega)
      data.first_source_simple data.first_factor data.second_factor data.wronskian
      (hep_of_6418 n) (by simpa [TerminalSiteKind.lowAllowance] using data.determinant_lower)
      hsc hpe (by simpa [TerminalSiteKind.lowAllowance] using data.middle_plane) hpb
      data.cross_formula (hcr_of_6418 data)
      data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
      (horigY_of_6418 data rfl)
      (32 : ℤ) le_rfl
      rootZero (by have hz := data.originY1 rfl; rw [rootZero] at hz; simpa using hz)
    have h2 := logNew6418_high_away_neg
      n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
      n.firstDenominator n.secondDenominator n.crossOrder n.crossPolynomial n.effectivePole
      n.initialSource n.finalSource n.secondCoefficient n.wronskianOrder n.determinant
      n.determinantRoot n.shiftedLoss n.firstDirection n.firstCompanion n.terminalDenominator
      n.terminalVOrder n.resultantDirection n.halfPole (n.middlePayment 0)
      data.leading_nonneg (by simpa [TerminalSiteKind.lowAllowance] using data.middle_lower)
      (by simpa [TerminalSiteKind.lowAllowance] using data.source_lower)
      data.first_numerator_nonneg data.second_numerator_nonneg
      data.first_denominator_nonneg data.second_denominator_nonneg
      data.cross_nonneg data.cross_polynomial_nonneg data.effective_pole_nonneg
      data.effective_pole_cap (by have := data.high_resultant rfl (Or.inl rfl); omega)
      data.first_source_simple data.first_factor data.second_factor data.wronskian
      (hep_of_6418 n) (by simpa [TerminalSiteKind.lowAllowance] using data.determinant_lower)
      hsc hpe (by simpa [TerminalSiteKind.lowAllowance] using data.middle_plane) hpb
      data.cross_formula (hcr_of_6418 data)
      data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
      (horigY_of_6418 data rfl)
      (32 : ℤ) le_rfl
      rootZero (by have hz := data.originY1 rfl; rw [rootZero] at hz; simpa using hz)
    unfold TerminalPointNumbers.logSigma
    rcases le_total 0 (3 * n.determinantRoot - 2 * n.terminalDenominator - n.resultantDirection - n.finalSource) with hs | hs
    · rw [abs_of_nonneg hs]; linarith only [h1]
    · rw [abs_of_nonpos hs]; linarith only [h2]
  | exception =>
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.logNewBonus6418, mul_zero, add_zero, sub_zero] at hsc hpe hpb ⊢
    have h1 := logNew6418_exception_away_pos
      n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
      n.firstDenominator n.secondDenominator n.crossOrder n.crossPolynomial n.effectivePole
      n.initialSource n.finalSource n.secondCoefficient n.wronskianOrder n.determinant
      n.determinantRoot n.shiftedLoss n.firstDirection n.firstCompanion n.terminalDenominator
      n.terminalVOrder n.resultantDirection n.halfPole (n.middlePayment 0)
      data.leading_nonneg (by simpa [TerminalSiteKind.lowAllowance] using data.middle_lower)
      (by simpa [TerminalSiteKind.lowAllowance] using data.source_lower)
      data.first_numerator_nonneg data.second_numerator_nonneg
      data.first_denominator_nonneg data.second_denominator_nonneg
      data.cross_nonneg data.cross_polynomial_nonneg data.effective_pole_nonneg
      data.effective_pole_cap (by have := data.high_resultant rfl (Or.inr (Or.inl rfl)); omega)
      data.first_source_simple data.first_factor data.second_factor data.wronskian
      (hep_of_6418 n) (by simpa [TerminalSiteKind.lowAllowance] using data.determinant_lower)
      hsc hpe (by simpa [TerminalSiteKind.lowAllowance] using data.middle_plane) hpb
      data.cross_formula (hcr_of_6418 data)
      data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
      (horigY_of_6418 data rfl)
      (32 : ℤ) le_rfl
      rootZero (by have hz := data.originY1 rfl; rw [rootZero] at hz; simpa using hz)
    have h2 := logNew6418_exception_away_neg
      n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
      n.firstDenominator n.secondDenominator n.crossOrder n.crossPolynomial n.effectivePole
      n.initialSource n.finalSource n.secondCoefficient n.wronskianOrder n.determinant
      n.determinantRoot n.shiftedLoss n.firstDirection n.firstCompanion n.terminalDenominator
      n.terminalVOrder n.resultantDirection n.halfPole (n.middlePayment 0)
      data.leading_nonneg (by simpa [TerminalSiteKind.lowAllowance] using data.middle_lower)
      (by simpa [TerminalSiteKind.lowAllowance] using data.source_lower)
      data.first_numerator_nonneg data.second_numerator_nonneg
      data.first_denominator_nonneg data.second_denominator_nonneg
      data.cross_nonneg data.cross_polynomial_nonneg data.effective_pole_nonneg
      data.effective_pole_cap (by have := data.high_resultant rfl (Or.inr (Or.inl rfl)); omega)
      data.first_source_simple data.first_factor data.second_factor data.wronskian
      (hep_of_6418 n) (by simpa [TerminalSiteKind.lowAllowance] using data.determinant_lower)
      hsc hpe (by simpa [TerminalSiteKind.lowAllowance] using data.middle_plane) hpb
      data.cross_formula (hcr_of_6418 data)
      data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
      (horigY_of_6418 data rfl)
      (32 : ℤ) le_rfl
      rootZero (by have hz := data.originY1 rfl; rw [rootZero] at hz; simpa using hz)
    unfold TerminalPointNumbers.logSigma
    rcases le_total 0 (3 * n.determinantRoot - 2 * n.terminalDenominator - n.resultantDirection - n.finalSource) with hs | hs
    · rw [abs_of_nonneg hs]; linarith only [h1]
    · rw [abs_of_nonpos hs]; linarith only [h2]
  | three =>
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.logNewBonus6418, mul_zero, add_zero, sub_zero] at hsc hpe hpb ⊢
    have h1 := logNew6418_three_away_pos
      n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
      n.firstDenominator n.secondDenominator n.crossOrder n.crossPolynomial n.effectivePole
      n.initialSource n.finalSource n.secondCoefficient n.wronskianOrder n.determinant
      n.determinantRoot n.shiftedLoss n.firstDirection n.firstCompanion n.terminalDenominator
      n.terminalVOrder n.resultantDirection n.halfPole (n.middlePayment 0)
      data.leading_nonneg (by simpa [TerminalSiteKind.lowAllowance] using data.middle_lower)
      (by simpa [TerminalSiteKind.lowAllowance] using data.source_lower)
      data.first_numerator_nonneg data.second_numerator_nonneg
      data.first_denominator_nonneg data.second_denominator_nonneg
      data.cross_nonneg data.cross_polynomial_nonneg data.effective_pole_nonneg
      (data.three_leading rfl) (data.three_middle rfl) (by have := data.three_effective_pole_cap rfl; omega) (by have := data.three_resultant rfl; omega)
      data.first_source_simple data.first_factor data.second_factor data.wronskian
      (hep_of_6418 n) (h3det rfl)
      hsc hpe (by simpa [TerminalSiteKind.lowAllowance] using data.middle_plane) hpb
      data.cross_formula (hcr_of_6418 data)
      data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
      (horigY_of_6418 data rfl)
      (32 : ℤ) le_rfl
      rootZero (by have hz := data.originY1 rfl; rw [rootZero] at hz; simpa using hz)
    have h2 := logNew6418_three_away_neg
      n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
      n.firstDenominator n.secondDenominator n.crossOrder n.crossPolynomial n.effectivePole
      n.initialSource n.finalSource n.secondCoefficient n.wronskianOrder n.determinant
      n.determinantRoot n.shiftedLoss n.firstDirection n.firstCompanion n.terminalDenominator
      n.terminalVOrder n.resultantDirection n.halfPole (n.middlePayment 0)
      data.leading_nonneg (by simpa [TerminalSiteKind.lowAllowance] using data.middle_lower)
      (by simpa [TerminalSiteKind.lowAllowance] using data.source_lower)
      data.first_numerator_nonneg data.second_numerator_nonneg
      data.first_denominator_nonneg data.second_denominator_nonneg
      data.cross_nonneg data.cross_polynomial_nonneg data.effective_pole_nonneg
      (data.three_leading rfl) (data.three_middle rfl) (by have := data.three_effective_pole_cap rfl; omega) (by have := data.three_resultant rfl; omega)
      data.first_source_simple data.first_factor data.second_factor data.wronskian
      (hep_of_6418 n) (h3det rfl)
      hsc hpe (by simpa [TerminalSiteKind.lowAllowance] using data.middle_plane) hpb
      data.cross_formula (hcr_of_6418 data)
      data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
      (horigY_of_6418 data rfl)
      (32 : ℤ) le_rfl
      rootZero (by have hz := data.originY1 rfl; rw [rootZero] at hz; simpa using hz)
    unfold TerminalPointNumbers.logSigma
    rcases le_total 0 (3 * n.determinantRoot - 2 * n.terminalDenominator - n.resultantDirection - n.finalSource) with hs | hs
    · rw [abs_of_nonneg hs]; linarith only [h1]
    · rw [abs_of_nonpos hs]; linarith only [h2]
  | one =>
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.logNewBonus6418, mul_one] at hsc hpe hpb ⊢
    have h1 := logNew6418_one_away_pos
      n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
      n.firstDenominator n.secondDenominator n.crossOrder n.crossPolynomial n.effectivePole
      n.initialSource n.finalSource n.secondCoefficient n.wronskianOrder n.determinant
      n.determinantRoot n.shiftedLoss n.firstDirection n.firstCompanion n.terminalDenominator
      n.terminalVOrder n.resultantDirection n.halfPole (n.middlePayment 1)
      data.leading_nonneg (by simpa [TerminalSiteKind.lowAllowance] using data.middle_lower)
      (by simpa [TerminalSiteKind.lowAllowance] using data.source_lower)
      data.first_numerator_nonneg data.second_numerator_nonneg
      data.first_denominator_nonneg data.second_denominator_nonneg
      data.cross_nonneg data.cross_polynomial_nonneg data.effective_pole_nonneg
      data.effective_pole_cap (by have := data.one_resultant rfl; omega)
      data.first_source_simple data.first_factor data.second_factor data.wronskian
      (hep_of_6418 n) (by simpa [TerminalSiteKind.lowAllowance] using data.determinant_lower)
      hsc (by rcases hpe with ⟨h1, h2⟩ | h3; { exact Or.inl ⟨h1, by omega⟩ }; { exact Or.inr (by omega) }) (by have := data.middle_plane; simp only [TerminalSiteKind.lowAllowance] at this; omega) (by rcases hpb with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩; { exact Or.inl ⟨by omega, h2⟩ }; { exact Or.inr (Or.inl ⟨by omega, by omega⟩) }; { exact Or.inr (Or.inr ⟨by omega, by omega⟩) })
      data.cross_formula (hcr_of_6418 data)
      data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
      (horigY_of_6418 data rfl)
      (32 : ℤ) le_rfl
      rootZero (by have hz := data.originY1 rfl; rw [rootZero] at hz; simpa using hz)
    have h2 := logNew6418_one_away_neg
      n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
      n.firstDenominator n.secondDenominator n.crossOrder n.crossPolynomial n.effectivePole
      n.initialSource n.finalSource n.secondCoefficient n.wronskianOrder n.determinant
      n.determinantRoot n.shiftedLoss n.firstDirection n.firstCompanion n.terminalDenominator
      n.terminalVOrder n.resultantDirection n.halfPole (n.middlePayment 1)
      data.leading_nonneg (by simpa [TerminalSiteKind.lowAllowance] using data.middle_lower)
      (by simpa [TerminalSiteKind.lowAllowance] using data.source_lower)
      data.first_numerator_nonneg data.second_numerator_nonneg
      data.first_denominator_nonneg data.second_denominator_nonneg
      data.cross_nonneg data.cross_polynomial_nonneg data.effective_pole_nonneg
      data.effective_pole_cap (by have := data.one_resultant rfl; omega)
      data.first_source_simple data.first_factor data.second_factor data.wronskian
      (hep_of_6418 n) (by simpa [TerminalSiteKind.lowAllowance] using data.determinant_lower)
      hsc (by rcases hpe with ⟨h1, h2⟩ | h3; { exact Or.inl ⟨h1, by omega⟩ }; { exact Or.inr (by omega) }) (by have := data.middle_plane; simp only [TerminalSiteKind.lowAllowance] at this; omega) (by rcases hpb with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩; { exact Or.inl ⟨by omega, h2⟩ }; { exact Or.inr (Or.inl ⟨by omega, by omega⟩) }; { exact Or.inr (Or.inr ⟨by omega, by omega⟩) })
      data.cross_formula (hcr_of_6418 data)
      data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
      (horigY_of_6418 data rfl)
      (32 : ℤ) le_rfl
      rootZero (by have hz := data.originY1 rfl; rw [rootZero] at hz; simpa using hz)
    unfold TerminalPointNumbers.logSigma
    rcases le_total 0 (3 * n.determinantRoot - 2 * n.terminalDenominator - n.resultantDirection - n.finalSource) with hs | hs
    · rw [abs_of_nonneg hs]; linarith only [h1]
    · rw [abs_of_nonpos hs]; linarith only [h2]
  | zero =>
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.logNewBonus6418, mul_one] at hsc hpe hpb ⊢
    have h1 := logNew6418_zero_away_pos
      n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
      n.firstDenominator n.secondDenominator n.crossOrder n.crossPolynomial n.effectivePole
      n.initialSource n.finalSource n.secondCoefficient n.wronskianOrder n.determinant
      n.determinantRoot n.shiftedLoss n.firstDirection n.firstCompanion n.terminalDenominator
      n.terminalVOrder n.resultantDirection n.halfPole (n.middlePayment 1)
      data.leading_nonneg (by simpa [TerminalSiteKind.lowAllowance] using data.middle_lower)
      (by simpa [TerminalSiteKind.lowAllowance] using data.source_lower)
      data.first_numerator_nonneg data.second_numerator_nonneg
      data.first_denominator_nonneg data.second_denominator_nonneg
      data.cross_nonneg data.cross_polynomial_nonneg data.effective_pole_nonneg
      data.effective_pole_cap (by have := data.zero_resultant rfl; omega)
      data.first_source_simple data.first_factor data.second_factor data.wronskian
      (hep_of_6418 n) (by simpa [TerminalSiteKind.lowAllowance] using data.determinant_lower)
      hsc (by rcases hpe with ⟨h1, h2⟩ | h3; { exact Or.inl ⟨h1, by omega⟩ }; { exact Or.inr (by omega) }) (by have := data.middle_plane; simp only [TerminalSiteKind.lowAllowance] at this; omega) (by rcases hpb with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩; { exact Or.inl ⟨by omega, h2⟩ }; { exact Or.inr (Or.inl ⟨by omega, by omega⟩) }; { exact Or.inr (Or.inr ⟨by omega, by omega⟩) })
      data.cross_formula (hcr_of_6418 data)
      data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
      (horigY_of_6418 data rfl)
      (32 : ℤ) le_rfl
      rootZero (by have hz := data.originY1 rfl; rw [rootZero] at hz; simpa using hz)
    have h2 := logNew6418_zero_away_neg
      n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
      n.firstDenominator n.secondDenominator n.crossOrder n.crossPolynomial n.effectivePole
      n.initialSource n.finalSource n.secondCoefficient n.wronskianOrder n.determinant
      n.determinantRoot n.shiftedLoss n.firstDirection n.firstCompanion n.terminalDenominator
      n.terminalVOrder n.resultantDirection n.halfPole (n.middlePayment 1)
      data.leading_nonneg (by simpa [TerminalSiteKind.lowAllowance] using data.middle_lower)
      (by simpa [TerminalSiteKind.lowAllowance] using data.source_lower)
      data.first_numerator_nonneg data.second_numerator_nonneg
      data.first_denominator_nonneg data.second_denominator_nonneg
      data.cross_nonneg data.cross_polynomial_nonneg data.effective_pole_nonneg
      data.effective_pole_cap (by have := data.zero_resultant rfl; omega)
      data.first_source_simple data.first_factor data.second_factor data.wronskian
      (hep_of_6418 n) (by simpa [TerminalSiteKind.lowAllowance] using data.determinant_lower)
      hsc (by rcases hpe with ⟨h1, h2⟩ | h3; { exact Or.inl ⟨h1, by omega⟩ }; { exact Or.inr (by omega) }) (by have := data.middle_plane; simp only [TerminalSiteKind.lowAllowance] at this; omega) (by rcases hpb with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩; { exact Or.inl ⟨by omega, h2⟩ }; { exact Or.inr (Or.inl ⟨by omega, by omega⟩) }; { exact Or.inr (Or.inr ⟨by omega, by omega⟩) })
      data.cross_formula (hcr_of_6418 data)
      data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
      (horigY_of_6418 data rfl)
      (32 : ℤ) le_rfl
      rootZero (by have hz := data.originY1 rfl; rw [rootZero] at hz; simpa using hz)
    unfold TerminalPointNumbers.logSigma
    rcases le_total 0 (3 * n.determinantRoot - 2 * n.terminalDenominator - n.resultantDirection - n.finalSource) with hs | hs
    · rw [abs_of_nonneg hs]; linarith only [h1]
    · rw [abs_of_nonpos hs]; linarith only [h2]
def TerminalSiteKind.logNatBonus6418 : TerminalSiteKind → ℤ
  | .exterior => 0
  | .high => 0
  | .exception => 0
  | .three => 25
  | .one => -11
  | .zero => -12

theorem TerminalPointRows.logNat6418_near_6418 {k : TerminalSiteKind} {n : TerminalPointNumbers}
    (data : TerminalPointRows k n) (root32 : n.secondNumerator % 32 = 0) (rootPos : 0 < n.secondNumerator) :
    7 * n.secondNumerator - 5 * n.firstDirection - 3 * n.determinant - 14 * n.terminalDenominator - 7 * n.finalSource + k.logNatBonus6418 ≤ 2 * min n.logFirst n.logSecond := by
  have hsc := hsc_of_6418 data
  have hpe := hpe_of_6418 data
  have hpb := hpb_of_6418 (k := k) (n := n)
  have h32 : 32 ≤ n.secondNumerator := by omega
  cases k with
  | exterior =>
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.logNatBonus6418, mul_zero, add_zero, sub_zero] at hsc hpe hpb ⊢
    have hA := logNat6418_exterior_near_A
      n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
      n.firstDenominator n.secondDenominator n.crossOrder n.crossPolynomial n.effectivePole
      n.initialSource n.finalSource n.secondCoefficient n.wronskianOrder n.determinant
      n.determinantRoot n.shiftedLoss n.firstDirection n.firstCompanion n.terminalDenominator
      n.terminalVOrder n.resultantDirection n.halfPole (n.middlePayment 0)
      data.leading_nonneg (by simpa [TerminalSiteKind.lowAllowance] using data.middle_lower)
      (by simpa [TerminalSiteKind.lowAllowance] using data.source_lower)
      data.first_numerator_nonneg data.second_numerator_nonneg
      data.first_denominator_nonneg data.second_denominator_nonneg
      data.cross_nonneg data.cross_polynomial_nonneg data.effective_pole_nonneg
      data.effective_pole_cap
      data.first_source_simple data.first_factor data.second_factor data.wronskian
      (hep_of_6418 n) (by simpa [TerminalSiteKind.lowAllowance] using data.determinant_lower)
      hsc hpe (by simpa [TerminalSiteKind.lowAllowance] using data.middle_plane) hpb
      data.cross_formula (hcr_of_6418 data)
      data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
      (32 : ℤ) le_rfl
      (by omega) (by rcases data.coprime_second with h | h <;> omega)
      (data.exteriorY1 rfl rootPos)
    have hB := logNat6418_exterior_near_B
      n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
      n.firstDenominator n.secondDenominator n.crossOrder n.crossPolynomial n.effectivePole
      n.initialSource n.finalSource n.secondCoefficient n.wronskianOrder n.determinant
      n.determinantRoot n.shiftedLoss n.firstDirection n.firstCompanion n.terminalDenominator
      n.terminalVOrder n.resultantDirection n.halfPole (n.middlePayment 0)
      data.leading_nonneg (by simpa [TerminalSiteKind.lowAllowance] using data.middle_lower)
      (by simpa [TerminalSiteKind.lowAllowance] using data.source_lower)
      data.first_numerator_nonneg data.second_numerator_nonneg
      data.first_denominator_nonneg data.second_denominator_nonneg
      data.cross_nonneg data.cross_polynomial_nonneg data.effective_pole_nonneg
      data.effective_pole_cap
      data.first_source_simple data.first_factor data.second_factor data.wronskian
      (hep_of_6418 n) (by simpa [TerminalSiteKind.lowAllowance] using data.determinant_lower)
      hsc hpe (by simpa [TerminalSiteKind.lowAllowance] using data.middle_plane) hpb
      data.cross_formula (hcr_of_6418 data)
      data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
      (32 : ℤ) le_rfl
      (by omega) (by rcases data.coprime_second with h | h <;> omega)
      (data.exteriorY1 rfl rootPos)
    unfold TerminalPointNumbers.logFirst TerminalPointNumbers.logSecond
    rcases le_total (n.secondDenominator + n.leading + n.resultantDirection + 2 * (n.secondNumerator - 3 * n.terminalDenominator) - 2 * n.terminalVOrder - n.finalSource) (n.secondNumerator + n.firstDenominator - n.crossPolynomial) with hm | hm
    · rw [min_eq_left hm]; linarith only [hA]
    · rw [min_eq_right hm]; linarith only [hB]
  | high =>
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.logNatBonus6418, mul_zero, add_zero, sub_zero] at hsc hpe hpb ⊢
    have hA := logNat6418_high_near_A
      n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
      n.firstDenominator n.secondDenominator n.crossOrder n.crossPolynomial n.effectivePole
      n.initialSource n.finalSource n.secondCoefficient n.wronskianOrder n.determinant
      n.determinantRoot n.shiftedLoss n.firstDirection n.firstCompanion n.terminalDenominator
      n.terminalVOrder n.resultantDirection n.halfPole (n.middlePayment 0)
      data.leading_nonneg (by simpa [TerminalSiteKind.lowAllowance] using data.middle_lower)
      (by simpa [TerminalSiteKind.lowAllowance] using data.source_lower)
      data.first_numerator_nonneg data.second_numerator_nonneg
      data.first_denominator_nonneg data.second_denominator_nonneg
      data.cross_nonneg data.cross_polynomial_nonneg data.effective_pole_nonneg
      data.effective_pole_cap (by have := data.high_resultant rfl (Or.inl rfl); omega)
      data.first_source_simple data.first_factor data.second_factor data.wronskian
      (hep_of_6418 n) (by simpa [TerminalSiteKind.lowAllowance] using data.determinant_lower)
      hsc hpe (by simpa [TerminalSiteKind.lowAllowance] using data.middle_plane) hpb
      data.cross_formula (hcr_of_6418 data)
      data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
      (horigY_of_6418 data rfl)
      (32 : ℤ) le_rfl
      (by omega) (by rcases data.coprime_second with h | h <;> omega)
      (by have hz := data.originY1 rfl; rw [ite_eq_left rootPos] at hz; exact hz)
    have hB := logNat6418_high_near_B
      n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
      n.firstDenominator n.secondDenominator n.crossOrder n.crossPolynomial n.effectivePole
      n.initialSource n.finalSource n.secondCoefficient n.wronskianOrder n.determinant
      n.determinantRoot n.shiftedLoss n.firstDirection n.firstCompanion n.terminalDenominator
      n.terminalVOrder n.resultantDirection n.halfPole (n.middlePayment 0)
      data.leading_nonneg (by simpa [TerminalSiteKind.lowAllowance] using data.middle_lower)
      (by simpa [TerminalSiteKind.lowAllowance] using data.source_lower)
      data.first_numerator_nonneg data.second_numerator_nonneg
      data.first_denominator_nonneg data.second_denominator_nonneg
      data.cross_nonneg data.cross_polynomial_nonneg data.effective_pole_nonneg
      data.effective_pole_cap (by have := data.high_resultant rfl (Or.inl rfl); omega)
      data.first_source_simple data.first_factor data.second_factor data.wronskian
      (hep_of_6418 n) (by simpa [TerminalSiteKind.lowAllowance] using data.determinant_lower)
      hsc hpe (by simpa [TerminalSiteKind.lowAllowance] using data.middle_plane) hpb
      data.cross_formula (hcr_of_6418 data)
      data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
      (horigY_of_6418 data rfl)
      (32 : ℤ) le_rfl
      (by omega) (by rcases data.coprime_second with h | h <;> omega)
      (by have hz := data.originY1 rfl; rw [ite_eq_left rootPos] at hz; exact hz)
    unfold TerminalPointNumbers.logFirst TerminalPointNumbers.logSecond
    rcases le_total (n.secondDenominator + n.leading + n.resultantDirection + 2 * (n.secondNumerator - 3 * n.terminalDenominator) - 2 * n.terminalVOrder - n.finalSource) (n.secondNumerator + n.firstDenominator - n.crossPolynomial) with hm | hm
    · rw [min_eq_left hm]; linarith only [hA]
    · rw [min_eq_right hm]; linarith only [hB]
  | exception =>
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.logNatBonus6418, mul_zero, add_zero, sub_zero] at hsc hpe hpb ⊢
    have hA := logNat6418_exception_near_A
      n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
      n.firstDenominator n.secondDenominator n.crossOrder n.crossPolynomial n.effectivePole
      n.initialSource n.finalSource n.secondCoefficient n.wronskianOrder n.determinant
      n.determinantRoot n.shiftedLoss n.firstDirection n.firstCompanion n.terminalDenominator
      n.terminalVOrder n.resultantDirection n.halfPole (n.middlePayment 0)
      data.leading_nonneg (by simpa [TerminalSiteKind.lowAllowance] using data.middle_lower)
      (by simpa [TerminalSiteKind.lowAllowance] using data.source_lower)
      data.first_numerator_nonneg data.second_numerator_nonneg
      data.first_denominator_nonneg data.second_denominator_nonneg
      data.cross_nonneg data.cross_polynomial_nonneg data.effective_pole_nonneg
      data.effective_pole_cap (by have := data.high_resultant rfl (Or.inr (Or.inl rfl)); omega)
      data.first_source_simple data.first_factor data.second_factor data.wronskian
      (hep_of_6418 n) (by simpa [TerminalSiteKind.lowAllowance] using data.determinant_lower)
      hsc hpe (by simpa [TerminalSiteKind.lowAllowance] using data.middle_plane) hpb
      data.cross_formula (hcr_of_6418 data)
      data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
      (horigY_of_6418 data rfl)
      (32 : ℤ) le_rfl
      (by omega) (by rcases data.coprime_second with h | h <;> omega)
      (by have hz := data.originY1 rfl; rw [ite_eq_left rootPos] at hz; exact hz)
    have hB := logNat6418_exception_near_B
      n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
      n.firstDenominator n.secondDenominator n.crossOrder n.crossPolynomial n.effectivePole
      n.initialSource n.finalSource n.secondCoefficient n.wronskianOrder n.determinant
      n.determinantRoot n.shiftedLoss n.firstDirection n.firstCompanion n.terminalDenominator
      n.terminalVOrder n.resultantDirection n.halfPole (n.middlePayment 0)
      data.leading_nonneg (by simpa [TerminalSiteKind.lowAllowance] using data.middle_lower)
      (by simpa [TerminalSiteKind.lowAllowance] using data.source_lower)
      data.first_numerator_nonneg data.second_numerator_nonneg
      data.first_denominator_nonneg data.second_denominator_nonneg
      data.cross_nonneg data.cross_polynomial_nonneg data.effective_pole_nonneg
      data.effective_pole_cap (by have := data.high_resultant rfl (Or.inr (Or.inl rfl)); omega)
      data.first_source_simple data.first_factor data.second_factor data.wronskian
      (hep_of_6418 n) (by simpa [TerminalSiteKind.lowAllowance] using data.determinant_lower)
      hsc hpe (by simpa [TerminalSiteKind.lowAllowance] using data.middle_plane) hpb
      data.cross_formula (hcr_of_6418 data)
      data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
      (horigY_of_6418 data rfl)
      (32 : ℤ) le_rfl
      (by omega) (by rcases data.coprime_second with h | h <;> omega)
      (by have hz := data.originY1 rfl; rw [ite_eq_left rootPos] at hz; exact hz)
    unfold TerminalPointNumbers.logFirst TerminalPointNumbers.logSecond
    rcases le_total (n.secondDenominator + n.leading + n.resultantDirection + 2 * (n.secondNumerator - 3 * n.terminalDenominator) - 2 * n.terminalVOrder - n.finalSource) (n.secondNumerator + n.firstDenominator - n.crossPolynomial) with hm | hm
    · rw [min_eq_left hm]; linarith only [hA]
    · rw [min_eq_right hm]; linarith only [hB]
  | three =>
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.logNatBonus6418, mul_zero, add_zero, sub_zero] at hsc hpe hpb ⊢
    have hA := logNat6418_three_near_A
      n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
      n.firstDenominator n.secondDenominator n.crossOrder n.crossPolynomial n.effectivePole
      n.initialSource n.finalSource n.secondCoefficient n.wronskianOrder n.determinant
      n.determinantRoot n.shiftedLoss n.firstDirection n.firstCompanion n.terminalDenominator
      n.terminalVOrder n.resultantDirection n.halfPole (n.middlePayment 0)
      data.leading_nonneg (by simpa [TerminalSiteKind.lowAllowance] using data.middle_lower)
      (by simpa [TerminalSiteKind.lowAllowance] using data.source_lower)
      data.first_numerator_nonneg data.second_numerator_nonneg
      data.first_denominator_nonneg data.second_denominator_nonneg
      data.cross_nonneg data.cross_polynomial_nonneg data.effective_pole_nonneg
      (data.three_leading rfl) (data.three_middle rfl) (by have := data.three_effective_pole_cap rfl; omega) (by have := data.three_resultant rfl; omega)
      data.first_source_simple data.first_factor data.second_factor data.wronskian
      (hep_of_6418 n) (by simpa [TerminalSiteKind.lowAllowance] using data.determinant_lower)
      hsc hpe (by simpa [TerminalSiteKind.lowAllowance] using data.middle_plane) hpb
      data.cross_formula (hcr_of_6418 data)
      data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
      (horigY_of_6418 data rfl)
      (32 : ℤ) le_rfl
      (by omega) (by rcases data.coprime_second with h | h <;> omega)
      (by have hz := data.originY1 rfl; rw [ite_eq_left rootPos] at hz; exact hz)
    have hB := logNat6418_three_near_B
      n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
      n.firstDenominator n.secondDenominator n.crossOrder n.crossPolynomial n.effectivePole
      n.initialSource n.finalSource n.secondCoefficient n.wronskianOrder n.determinant
      n.determinantRoot n.shiftedLoss n.firstDirection n.firstCompanion n.terminalDenominator
      n.terminalVOrder n.resultantDirection n.halfPole (n.middlePayment 0)
      data.leading_nonneg (by simpa [TerminalSiteKind.lowAllowance] using data.middle_lower)
      (by simpa [TerminalSiteKind.lowAllowance] using data.source_lower)
      data.first_numerator_nonneg data.second_numerator_nonneg
      data.first_denominator_nonneg data.second_denominator_nonneg
      data.cross_nonneg data.cross_polynomial_nonneg data.effective_pole_nonneg
      (data.three_leading rfl) (data.three_middle rfl) (by have := data.three_effective_pole_cap rfl; omega) (by have := data.three_resultant rfl; omega)
      data.first_source_simple data.first_factor data.second_factor data.wronskian
      (hep_of_6418 n) (by simpa [TerminalSiteKind.lowAllowance] using data.determinant_lower)
      hsc hpe (by simpa [TerminalSiteKind.lowAllowance] using data.middle_plane) hpb
      data.cross_formula (hcr_of_6418 data)
      data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
      (horigY_of_6418 data rfl)
      (32 : ℤ) le_rfl
      (by omega) (by rcases data.coprime_second with h | h <;> omega)
      (by have hz := data.originY1 rfl; rw [ite_eq_left rootPos] at hz; exact hz)
    unfold TerminalPointNumbers.logFirst TerminalPointNumbers.logSecond
    rcases le_total (n.secondDenominator + n.leading + n.resultantDirection + 2 * (n.secondNumerator - 3 * n.terminalDenominator) - 2 * n.terminalVOrder - n.finalSource) (n.secondNumerator + n.firstDenominator - n.crossPolynomial) with hm | hm
    · rw [min_eq_left hm]; linarith only [hA]
    · rw [min_eq_right hm]; linarith only [hB]
  | one =>
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.logNatBonus6418, mul_one] at hsc hpe hpb ⊢
    have hA := logNat6418_one_near_A
      n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
      n.firstDenominator n.secondDenominator n.crossOrder n.crossPolynomial n.effectivePole
      n.initialSource n.finalSource n.secondCoefficient n.wronskianOrder n.determinant
      n.determinantRoot n.shiftedLoss n.firstDirection n.firstCompanion n.terminalDenominator
      n.terminalVOrder n.resultantDirection n.halfPole (n.middlePayment 1)
      data.leading_nonneg (by simpa [TerminalSiteKind.lowAllowance] using data.middle_lower)
      (by simpa [TerminalSiteKind.lowAllowance] using data.source_lower)
      data.first_numerator_nonneg data.second_numerator_nonneg
      data.first_denominator_nonneg data.second_denominator_nonneg
      data.cross_nonneg data.cross_polynomial_nonneg data.effective_pole_nonneg
      data.effective_pole_cap (by have := data.one_resultant rfl; omega)
      data.first_source_simple data.first_factor data.second_factor data.wronskian
      (hep_of_6418 n) (by simpa [TerminalSiteKind.lowAllowance] using data.determinant_lower)
      hsc (by rcases hpe with ⟨h1, h2⟩ | h3; { exact Or.inl ⟨h1, by omega⟩ }; { exact Or.inr (by omega) }) (by have := data.middle_plane; simp only [TerminalSiteKind.lowAllowance] at this; omega) (by rcases hpb with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩; { exact Or.inl ⟨by omega, h2⟩ }; { exact Or.inr (Or.inl ⟨by omega, by omega⟩) }; { exact Or.inr (Or.inr ⟨by omega, by omega⟩) })
      data.cross_formula (hcr_of_6418 data)
      data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
      (horigY_of_6418 data rfl)
      (32 : ℤ) le_rfl
      (by omega) (by rcases data.coprime_second with h | h <;> omega)
      (by have hz := data.originY1 rfl; rw [ite_eq_left rootPos] at hz; exact hz)
    have hB := logNat6418_one_near_B
      n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
      n.firstDenominator n.secondDenominator n.crossOrder n.crossPolynomial n.effectivePole
      n.initialSource n.finalSource n.secondCoefficient n.wronskianOrder n.determinant
      n.determinantRoot n.shiftedLoss n.firstDirection n.firstCompanion n.terminalDenominator
      n.terminalVOrder n.resultantDirection n.halfPole (n.middlePayment 1)
      data.leading_nonneg (by simpa [TerminalSiteKind.lowAllowance] using data.middle_lower)
      (by simpa [TerminalSiteKind.lowAllowance] using data.source_lower)
      data.first_numerator_nonneg data.second_numerator_nonneg
      data.first_denominator_nonneg data.second_denominator_nonneg
      data.cross_nonneg data.cross_polynomial_nonneg data.effective_pole_nonneg
      data.effective_pole_cap (by have := data.one_resultant rfl; omega)
      data.first_source_simple data.first_factor data.second_factor data.wronskian
      (hep_of_6418 n) (by simpa [TerminalSiteKind.lowAllowance] using data.determinant_lower)
      hsc (by rcases hpe with ⟨h1, h2⟩ | h3; { exact Or.inl ⟨h1, by omega⟩ }; { exact Or.inr (by omega) }) (by have := data.middle_plane; simp only [TerminalSiteKind.lowAllowance] at this; omega) (by rcases hpb with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩; { exact Or.inl ⟨by omega, h2⟩ }; { exact Or.inr (Or.inl ⟨by omega, by omega⟩) }; { exact Or.inr (Or.inr ⟨by omega, by omega⟩) })
      data.cross_formula (hcr_of_6418 data)
      data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
      (horigY_of_6418 data rfl)
      (32 : ℤ) le_rfl
      (by omega) (by rcases data.coprime_second with h | h <;> omega)
      (by have hz := data.originY1 rfl; rw [ite_eq_left rootPos] at hz; exact hz)
    unfold TerminalPointNumbers.logFirst TerminalPointNumbers.logSecond
    rcases le_total (n.secondDenominator + n.leading + n.resultantDirection + 2 * (n.secondNumerator - 3 * n.terminalDenominator) - 2 * n.terminalVOrder - n.finalSource) (n.secondNumerator + n.firstDenominator - n.crossPolynomial) with hm | hm
    · rw [min_eq_left hm]; linarith only [hA]
    · rw [min_eq_right hm]; linarith only [hB]
  | zero =>
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.logNatBonus6418, mul_one] at hsc hpe hpb ⊢
    have hA := logNat6418_zero_near_A
      n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
      n.firstDenominator n.secondDenominator n.crossOrder n.crossPolynomial n.effectivePole
      n.initialSource n.finalSource n.secondCoefficient n.wronskianOrder n.determinant
      n.determinantRoot n.shiftedLoss n.firstDirection n.firstCompanion n.terminalDenominator
      n.terminalVOrder n.resultantDirection n.halfPole (n.middlePayment 1)
      data.leading_nonneg (by simpa [TerminalSiteKind.lowAllowance] using data.middle_lower)
      (by simpa [TerminalSiteKind.lowAllowance] using data.source_lower)
      data.first_numerator_nonneg data.second_numerator_nonneg
      data.first_denominator_nonneg data.second_denominator_nonneg
      data.cross_nonneg data.cross_polynomial_nonneg data.effective_pole_nonneg
      data.effective_pole_cap (by have := data.zero_resultant rfl; omega)
      data.first_source_simple data.first_factor data.second_factor data.wronskian
      (hep_of_6418 n) (by simpa [TerminalSiteKind.lowAllowance] using data.determinant_lower)
      hsc (by rcases hpe with ⟨h1, h2⟩ | h3; { exact Or.inl ⟨h1, by omega⟩ }; { exact Or.inr (by omega) }) (by have := data.middle_plane; simp only [TerminalSiteKind.lowAllowance] at this; omega) (by rcases hpb with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩; { exact Or.inl ⟨by omega, h2⟩ }; { exact Or.inr (Or.inl ⟨by omega, by omega⟩) }; { exact Or.inr (Or.inr ⟨by omega, by omega⟩) })
      data.cross_formula (hcr_of_6418 data)
      data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
      (horigY_of_6418 data rfl)
      (32 : ℤ) le_rfl
      (by omega) (by rcases data.coprime_second with h | h <;> omega)
      (by have hz := data.originY1 rfl; rw [ite_eq_left rootPos] at hz; exact hz)
    have hB := logNat6418_zero_near_B
      n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
      n.firstDenominator n.secondDenominator n.crossOrder n.crossPolynomial n.effectivePole
      n.initialSource n.finalSource n.secondCoefficient n.wronskianOrder n.determinant
      n.determinantRoot n.shiftedLoss n.firstDirection n.firstCompanion n.terminalDenominator
      n.terminalVOrder n.resultantDirection n.halfPole (n.middlePayment 1)
      data.leading_nonneg (by simpa [TerminalSiteKind.lowAllowance] using data.middle_lower)
      (by simpa [TerminalSiteKind.lowAllowance] using data.source_lower)
      data.first_numerator_nonneg data.second_numerator_nonneg
      data.first_denominator_nonneg data.second_denominator_nonneg
      data.cross_nonneg data.cross_polynomial_nonneg data.effective_pole_nonneg
      data.effective_pole_cap (by have := data.zero_resultant rfl; omega)
      data.first_source_simple data.first_factor data.second_factor data.wronskian
      (hep_of_6418 n) (by simpa [TerminalSiteKind.lowAllowance] using data.determinant_lower)
      hsc (by rcases hpe with ⟨h1, h2⟩ | h3; { exact Or.inl ⟨h1, by omega⟩ }; { exact Or.inr (by omega) }) (by have := data.middle_plane; simp only [TerminalSiteKind.lowAllowance] at this; omega) (by rcases hpb with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩; { exact Or.inl ⟨by omega, h2⟩ }; { exact Or.inr (Or.inl ⟨by omega, by omega⟩) }; { exact Or.inr (Or.inr ⟨by omega, by omega⟩) })
      data.cross_formula (hcr_of_6418 data)
      data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
      (horigY_of_6418 data rfl)
      (32 : ℤ) le_rfl
      (by omega) (by rcases data.coprime_second with h | h <;> omega)
      (by have hz := data.originY1 rfl; rw [ite_eq_left rootPos] at hz; exact hz)
    unfold TerminalPointNumbers.logFirst TerminalPointNumbers.logSecond
    rcases le_total (n.secondDenominator + n.leading + n.resultantDirection + 2 * (n.secondNumerator - 3 * n.terminalDenominator) - 2 * n.terminalVOrder - n.finalSource) (n.secondNumerator + n.firstDenominator - n.crossPolynomial) with hm | hm
    · rw [min_eq_left hm]; linarith only [hA]
    · rw [min_eq_right hm]; linarith only [hB]

theorem TerminalPointRows.logNat6418_away_6418 {k : TerminalSiteKind} {n : TerminalPointNumbers}
    (data : TerminalPointRows k n) (rootZero : n.secondNumerator = 0) :
    7 * n.secondNumerator - 5 * n.firstDirection - 3 * n.determinant - 14 * n.terminalDenominator - 7 * n.finalSource + k.logNatBonus6418 + 2 * |n.logSigma| ≤ 0 := by
  have hsc := hsc_of_6418 data
  have hpe := hpe_of_6418 data
  have hpb := hpb_of_6418 (k := k) (n := n)
  cases k with
  | exterior =>
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.logNatBonus6418, mul_zero, add_zero, sub_zero] at hsc hpe hpb ⊢
    have h1 := logNat6418_exterior_away_pos
      n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
      n.firstDenominator n.secondDenominator n.crossOrder n.crossPolynomial n.effectivePole
      n.initialSource n.finalSource n.secondCoefficient n.wronskianOrder n.determinant
      n.determinantRoot n.shiftedLoss n.firstDirection n.firstCompanion n.terminalDenominator
      n.terminalVOrder n.resultantDirection n.halfPole (n.middlePayment 0)
      data.leading_nonneg (by simpa [TerminalSiteKind.lowAllowance] using data.middle_lower)
      (by simpa [TerminalSiteKind.lowAllowance] using data.source_lower)
      data.first_numerator_nonneg data.second_numerator_nonneg
      data.first_denominator_nonneg data.second_denominator_nonneg
      data.cross_nonneg data.cross_polynomial_nonneg data.effective_pole_nonneg
      data.effective_pole_cap
      data.first_source_simple data.first_factor data.second_factor data.wronskian
      (hep_of_6418 n) (by simpa [TerminalSiteKind.lowAllowance] using data.determinant_lower)
      hsc hpe (by simpa [TerminalSiteKind.lowAllowance] using data.middle_plane) hpb
      data.cross_formula (hcr_of_6418 data)
      data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
      (32 : ℤ) le_rfl
      rootZero data.second_source_simple
    have h2 := logNat6418_exterior_away_neg
      n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
      n.firstDenominator n.secondDenominator n.crossOrder n.crossPolynomial n.effectivePole
      n.initialSource n.finalSource n.secondCoefficient n.wronskianOrder n.determinant
      n.determinantRoot n.shiftedLoss n.firstDirection n.firstCompanion n.terminalDenominator
      n.terminalVOrder n.resultantDirection n.halfPole (n.middlePayment 0)
      data.leading_nonneg (by simpa [TerminalSiteKind.lowAllowance] using data.middle_lower)
      (by simpa [TerminalSiteKind.lowAllowance] using data.source_lower)
      data.first_numerator_nonneg data.second_numerator_nonneg
      data.first_denominator_nonneg data.second_denominator_nonneg
      data.cross_nonneg data.cross_polynomial_nonneg data.effective_pole_nonneg
      data.effective_pole_cap
      data.first_source_simple data.first_factor data.second_factor data.wronskian
      (hep_of_6418 n) (by simpa [TerminalSiteKind.lowAllowance] using data.determinant_lower)
      hsc hpe (by simpa [TerminalSiteKind.lowAllowance] using data.middle_plane) hpb
      data.cross_formula (hcr_of_6418 data)
      data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
      (32 : ℤ) le_rfl
      rootZero data.second_source_simple
    unfold TerminalPointNumbers.logSigma
    rcases le_total 0 (3 * n.determinantRoot - 2 * n.terminalDenominator - n.resultantDirection - n.finalSource) with hs | hs
    · rw [abs_of_nonneg hs]; linarith only [h1]
    · rw [abs_of_nonpos hs]; linarith only [h2]
  | high =>
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.logNatBonus6418, mul_zero, add_zero, sub_zero] at hsc hpe hpb ⊢
    have h1 := logNat6418_high_away_pos
      n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
      n.firstDenominator n.secondDenominator n.crossOrder n.crossPolynomial n.effectivePole
      n.initialSource n.finalSource n.secondCoefficient n.wronskianOrder n.determinant
      n.determinantRoot n.shiftedLoss n.firstDirection n.firstCompanion n.terminalDenominator
      n.terminalVOrder n.resultantDirection n.halfPole (n.middlePayment 0)
      data.leading_nonneg (by simpa [TerminalSiteKind.lowAllowance] using data.middle_lower)
      (by simpa [TerminalSiteKind.lowAllowance] using data.source_lower)
      data.first_numerator_nonneg data.second_numerator_nonneg
      data.first_denominator_nonneg data.second_denominator_nonneg
      data.cross_nonneg data.cross_polynomial_nonneg data.effective_pole_nonneg
      data.effective_pole_cap (by have := data.high_resultant rfl (Or.inl rfl); omega)
      data.first_source_simple data.first_factor data.second_factor data.wronskian
      (hep_of_6418 n) (by simpa [TerminalSiteKind.lowAllowance] using data.determinant_lower)
      hsc hpe (by simpa [TerminalSiteKind.lowAllowance] using data.middle_plane) hpb
      data.cross_formula (hcr_of_6418 data)
      data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
      (horigY_of_6418 data rfl)
      (32 : ℤ) le_rfl
      rootZero (by have hz := data.originY1 rfl; rw [rootZero] at hz; simpa using hz)
    have h2 := logNat6418_high_away_neg
      n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
      n.firstDenominator n.secondDenominator n.crossOrder n.crossPolynomial n.effectivePole
      n.initialSource n.finalSource n.secondCoefficient n.wronskianOrder n.determinant
      n.determinantRoot n.shiftedLoss n.firstDirection n.firstCompanion n.terminalDenominator
      n.terminalVOrder n.resultantDirection n.halfPole (n.middlePayment 0)
      data.leading_nonneg (by simpa [TerminalSiteKind.lowAllowance] using data.middle_lower)
      (by simpa [TerminalSiteKind.lowAllowance] using data.source_lower)
      data.first_numerator_nonneg data.second_numerator_nonneg
      data.first_denominator_nonneg data.second_denominator_nonneg
      data.cross_nonneg data.cross_polynomial_nonneg data.effective_pole_nonneg
      data.effective_pole_cap (by have := data.high_resultant rfl (Or.inl rfl); omega)
      data.first_source_simple data.first_factor data.second_factor data.wronskian
      (hep_of_6418 n) (by simpa [TerminalSiteKind.lowAllowance] using data.determinant_lower)
      hsc hpe (by simpa [TerminalSiteKind.lowAllowance] using data.middle_plane) hpb
      data.cross_formula (hcr_of_6418 data)
      data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
      (horigY_of_6418 data rfl)
      (32 : ℤ) le_rfl
      rootZero (by have hz := data.originY1 rfl; rw [rootZero] at hz; simpa using hz)
    unfold TerminalPointNumbers.logSigma
    rcases le_total 0 (3 * n.determinantRoot - 2 * n.terminalDenominator - n.resultantDirection - n.finalSource) with hs | hs
    · rw [abs_of_nonneg hs]; linarith only [h1]
    · rw [abs_of_nonpos hs]; linarith only [h2]
  | exception =>
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.logNatBonus6418, mul_zero, add_zero, sub_zero] at hsc hpe hpb ⊢
    have h1 := logNat6418_exception_away_pos
      n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
      n.firstDenominator n.secondDenominator n.crossOrder n.crossPolynomial n.effectivePole
      n.initialSource n.finalSource n.secondCoefficient n.wronskianOrder n.determinant
      n.determinantRoot n.shiftedLoss n.firstDirection n.firstCompanion n.terminalDenominator
      n.terminalVOrder n.resultantDirection n.halfPole (n.middlePayment 0)
      data.leading_nonneg (by simpa [TerminalSiteKind.lowAllowance] using data.middle_lower)
      (by simpa [TerminalSiteKind.lowAllowance] using data.source_lower)
      data.first_numerator_nonneg data.second_numerator_nonneg
      data.first_denominator_nonneg data.second_denominator_nonneg
      data.cross_nonneg data.cross_polynomial_nonneg data.effective_pole_nonneg
      data.effective_pole_cap (by have := data.high_resultant rfl (Or.inr (Or.inl rfl)); omega)
      data.first_source_simple data.first_factor data.second_factor data.wronskian
      (hep_of_6418 n) (by simpa [TerminalSiteKind.lowAllowance] using data.determinant_lower)
      hsc hpe (by simpa [TerminalSiteKind.lowAllowance] using data.middle_plane) hpb
      data.cross_formula (hcr_of_6418 data)
      data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
      (horigY_of_6418 data rfl)
      (32 : ℤ) le_rfl
      rootZero (by have hz := data.originY1 rfl; rw [rootZero] at hz; simpa using hz)
    have h2 := logNat6418_exception_away_neg
      n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
      n.firstDenominator n.secondDenominator n.crossOrder n.crossPolynomial n.effectivePole
      n.initialSource n.finalSource n.secondCoefficient n.wronskianOrder n.determinant
      n.determinantRoot n.shiftedLoss n.firstDirection n.firstCompanion n.terminalDenominator
      n.terminalVOrder n.resultantDirection n.halfPole (n.middlePayment 0)
      data.leading_nonneg (by simpa [TerminalSiteKind.lowAllowance] using data.middle_lower)
      (by simpa [TerminalSiteKind.lowAllowance] using data.source_lower)
      data.first_numerator_nonneg data.second_numerator_nonneg
      data.first_denominator_nonneg data.second_denominator_nonneg
      data.cross_nonneg data.cross_polynomial_nonneg data.effective_pole_nonneg
      data.effective_pole_cap (by have := data.high_resultant rfl (Or.inr (Or.inl rfl)); omega)
      data.first_source_simple data.first_factor data.second_factor data.wronskian
      (hep_of_6418 n) (by simpa [TerminalSiteKind.lowAllowance] using data.determinant_lower)
      hsc hpe (by simpa [TerminalSiteKind.lowAllowance] using data.middle_plane) hpb
      data.cross_formula (hcr_of_6418 data)
      data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
      (horigY_of_6418 data rfl)
      (32 : ℤ) le_rfl
      rootZero (by have hz := data.originY1 rfl; rw [rootZero] at hz; simpa using hz)
    unfold TerminalPointNumbers.logSigma
    rcases le_total 0 (3 * n.determinantRoot - 2 * n.terminalDenominator - n.resultantDirection - n.finalSource) with hs | hs
    · rw [abs_of_nonneg hs]; linarith only [h1]
    · rw [abs_of_nonpos hs]; linarith only [h2]
  | three =>
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.logNatBonus6418, mul_zero, add_zero, sub_zero] at hsc hpe hpb ⊢
    have h1 := logNat6418_three_away_pos
      n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
      n.firstDenominator n.secondDenominator n.crossOrder n.crossPolynomial n.effectivePole
      n.initialSource n.finalSource n.secondCoefficient n.wronskianOrder n.determinant
      n.determinantRoot n.shiftedLoss n.firstDirection n.firstCompanion n.terminalDenominator
      n.terminalVOrder n.resultantDirection n.halfPole (n.middlePayment 0)
      data.leading_nonneg (by simpa [TerminalSiteKind.lowAllowance] using data.middle_lower)
      (by simpa [TerminalSiteKind.lowAllowance] using data.source_lower)
      data.first_numerator_nonneg data.second_numerator_nonneg
      data.first_denominator_nonneg data.second_denominator_nonneg
      data.cross_nonneg data.cross_polynomial_nonneg data.effective_pole_nonneg
      (data.three_leading rfl) (data.three_middle rfl) (by have := data.three_effective_pole_cap rfl; omega) (by have := data.three_resultant rfl; omega)
      data.first_source_simple data.first_factor data.second_factor data.wronskian
      (hep_of_6418 n) (by simpa [TerminalSiteKind.lowAllowance] using data.determinant_lower)
      hsc hpe (by simpa [TerminalSiteKind.lowAllowance] using data.middle_plane) hpb
      data.cross_formula (hcr_of_6418 data)
      data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
      (horigY_of_6418 data rfl)
      (32 : ℤ) le_rfl
      rootZero (by have hz := data.originY1 rfl; rw [rootZero] at hz; simpa using hz)
    have h2 := logNat6418_three_away_neg
      n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
      n.firstDenominator n.secondDenominator n.crossOrder n.crossPolynomial n.effectivePole
      n.initialSource n.finalSource n.secondCoefficient n.wronskianOrder n.determinant
      n.determinantRoot n.shiftedLoss n.firstDirection n.firstCompanion n.terminalDenominator
      n.terminalVOrder n.resultantDirection n.halfPole (n.middlePayment 0)
      data.leading_nonneg (by simpa [TerminalSiteKind.lowAllowance] using data.middle_lower)
      (by simpa [TerminalSiteKind.lowAllowance] using data.source_lower)
      data.first_numerator_nonneg data.second_numerator_nonneg
      data.first_denominator_nonneg data.second_denominator_nonneg
      data.cross_nonneg data.cross_polynomial_nonneg data.effective_pole_nonneg
      (data.three_leading rfl) (data.three_middle rfl) (by have := data.three_effective_pole_cap rfl; omega) (by have := data.three_resultant rfl; omega)
      data.first_source_simple data.first_factor data.second_factor data.wronskian
      (hep_of_6418 n) (by simpa [TerminalSiteKind.lowAllowance] using data.determinant_lower)
      hsc hpe (by simpa [TerminalSiteKind.lowAllowance] using data.middle_plane) hpb
      data.cross_formula (hcr_of_6418 data)
      data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
      (horigY_of_6418 data rfl)
      (32 : ℤ) le_rfl
      rootZero (by have hz := data.originY1 rfl; rw [rootZero] at hz; simpa using hz)
    unfold TerminalPointNumbers.logSigma
    rcases le_total 0 (3 * n.determinantRoot - 2 * n.terminalDenominator - n.resultantDirection - n.finalSource) with hs | hs
    · rw [abs_of_nonneg hs]; linarith only [h1]
    · rw [abs_of_nonpos hs]; linarith only [h2]
  | one =>
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.logNatBonus6418, mul_one] at hsc hpe hpb ⊢
    have h1 := logNat6418_one_away_pos
      n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
      n.firstDenominator n.secondDenominator n.crossOrder n.crossPolynomial n.effectivePole
      n.initialSource n.finalSource n.secondCoefficient n.wronskianOrder n.determinant
      n.determinantRoot n.shiftedLoss n.firstDirection n.firstCompanion n.terminalDenominator
      n.terminalVOrder n.resultantDirection n.halfPole (n.middlePayment 1)
      data.leading_nonneg (by simpa [TerminalSiteKind.lowAllowance] using data.middle_lower)
      (by simpa [TerminalSiteKind.lowAllowance] using data.source_lower)
      data.first_numerator_nonneg data.second_numerator_nonneg
      data.first_denominator_nonneg data.second_denominator_nonneg
      data.cross_nonneg data.cross_polynomial_nonneg data.effective_pole_nonneg
      data.effective_pole_cap (by have := data.one_resultant rfl; omega)
      data.first_source_simple data.first_factor data.second_factor data.wronskian
      (hep_of_6418 n) (by simpa [TerminalSiteKind.lowAllowance] using data.determinant_lower)
      hsc (by rcases hpe with ⟨h1, h2⟩ | h3; { exact Or.inl ⟨h1, by omega⟩ }; { exact Or.inr (by omega) }) (by have := data.middle_plane; simp only [TerminalSiteKind.lowAllowance] at this; omega) (by rcases hpb with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩; { exact Or.inl ⟨by omega, h2⟩ }; { exact Or.inr (Or.inl ⟨by omega, by omega⟩) }; { exact Or.inr (Or.inr ⟨by omega, by omega⟩) })
      data.cross_formula (hcr_of_6418 data)
      data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
      (horigY_of_6418 data rfl)
      (32 : ℤ) le_rfl
      rootZero (by have hz := data.originY1 rfl; rw [rootZero] at hz; simpa using hz)
    have h2 := logNat6418_one_away_neg
      n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
      n.firstDenominator n.secondDenominator n.crossOrder n.crossPolynomial n.effectivePole
      n.initialSource n.finalSource n.secondCoefficient n.wronskianOrder n.determinant
      n.determinantRoot n.shiftedLoss n.firstDirection n.firstCompanion n.terminalDenominator
      n.terminalVOrder n.resultantDirection n.halfPole (n.middlePayment 1)
      data.leading_nonneg (by simpa [TerminalSiteKind.lowAllowance] using data.middle_lower)
      (by simpa [TerminalSiteKind.lowAllowance] using data.source_lower)
      data.first_numerator_nonneg data.second_numerator_nonneg
      data.first_denominator_nonneg data.second_denominator_nonneg
      data.cross_nonneg data.cross_polynomial_nonneg data.effective_pole_nonneg
      data.effective_pole_cap (by have := data.one_resultant rfl; omega)
      data.first_source_simple data.first_factor data.second_factor data.wronskian
      (hep_of_6418 n) (by simpa [TerminalSiteKind.lowAllowance] using data.determinant_lower)
      hsc (by rcases hpe with ⟨h1, h2⟩ | h3; { exact Or.inl ⟨h1, by omega⟩ }; { exact Or.inr (by omega) }) (by have := data.middle_plane; simp only [TerminalSiteKind.lowAllowance] at this; omega) (by rcases hpb with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩; { exact Or.inl ⟨by omega, h2⟩ }; { exact Or.inr (Or.inl ⟨by omega, by omega⟩) }; { exact Or.inr (Or.inr ⟨by omega, by omega⟩) })
      data.cross_formula (hcr_of_6418 data)
      data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
      (horigY_of_6418 data rfl)
      (32 : ℤ) le_rfl
      rootZero (by have hz := data.originY1 rfl; rw [rootZero] at hz; simpa using hz)
    unfold TerminalPointNumbers.logSigma
    rcases le_total 0 (3 * n.determinantRoot - 2 * n.terminalDenominator - n.resultantDirection - n.finalSource) with hs | hs
    · rw [abs_of_nonneg hs]; linarith only [h1]
    · rw [abs_of_nonpos hs]; linarith only [h2]
  | zero =>
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.logNatBonus6418, mul_one] at hsc hpe hpb ⊢
    have h1 := logNat6418_zero_away_pos
      n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
      n.firstDenominator n.secondDenominator n.crossOrder n.crossPolynomial n.effectivePole
      n.initialSource n.finalSource n.secondCoefficient n.wronskianOrder n.determinant
      n.determinantRoot n.shiftedLoss n.firstDirection n.firstCompanion n.terminalDenominator
      n.terminalVOrder n.resultantDirection n.halfPole (n.middlePayment 1)
      data.leading_nonneg (by simpa [TerminalSiteKind.lowAllowance] using data.middle_lower)
      (by simpa [TerminalSiteKind.lowAllowance] using data.source_lower)
      data.first_numerator_nonneg data.second_numerator_nonneg
      data.first_denominator_nonneg data.second_denominator_nonneg
      data.cross_nonneg data.cross_polynomial_nonneg data.effective_pole_nonneg
      data.effective_pole_cap (by have := data.zero_resultant rfl; omega)
      data.first_source_simple data.first_factor data.second_factor data.wronskian
      (hep_of_6418 n) (by simpa [TerminalSiteKind.lowAllowance] using data.determinant_lower)
      hsc (by rcases hpe with ⟨h1, h2⟩ | h3; { exact Or.inl ⟨h1, by omega⟩ }; { exact Or.inr (by omega) }) (by have := data.middle_plane; simp only [TerminalSiteKind.lowAllowance] at this; omega) (by rcases hpb with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩; { exact Or.inl ⟨by omega, h2⟩ }; { exact Or.inr (Or.inl ⟨by omega, by omega⟩) }; { exact Or.inr (Or.inr ⟨by omega, by omega⟩) })
      data.cross_formula (hcr_of_6418 data)
      data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
      (horigY_of_6418 data rfl)
      (32 : ℤ) le_rfl
      rootZero (by have hz := data.originY1 rfl; rw [rootZero] at hz; simpa using hz)
    have h2 := logNat6418_zero_away_neg
      n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
      n.firstDenominator n.secondDenominator n.crossOrder n.crossPolynomial n.effectivePole
      n.initialSource n.finalSource n.secondCoefficient n.wronskianOrder n.determinant
      n.determinantRoot n.shiftedLoss n.firstDirection n.firstCompanion n.terminalDenominator
      n.terminalVOrder n.resultantDirection n.halfPole (n.middlePayment 1)
      data.leading_nonneg (by simpa [TerminalSiteKind.lowAllowance] using data.middle_lower)
      (by simpa [TerminalSiteKind.lowAllowance] using data.source_lower)
      data.first_numerator_nonneg data.second_numerator_nonneg
      data.first_denominator_nonneg data.second_denominator_nonneg
      data.cross_nonneg data.cross_polynomial_nonneg data.effective_pole_nonneg
      data.effective_pole_cap (by have := data.zero_resultant rfl; omega)
      data.first_source_simple data.first_factor data.second_factor data.wronskian
      (hep_of_6418 n) (by simpa [TerminalSiteKind.lowAllowance] using data.determinant_lower)
      hsc (by rcases hpe with ⟨h1, h2⟩ | h3; { exact Or.inl ⟨h1, by omega⟩ }; { exact Or.inr (by omega) }) (by have := data.middle_plane; simp only [TerminalSiteKind.lowAllowance] at this; omega) (by rcases hpb with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩; { exact Or.inl ⟨by omega, h2⟩ }; { exact Or.inr (Or.inl ⟨by omega, by omega⟩) }; { exact Or.inr (Or.inr ⟨by omega, by omega⟩) })
      data.cross_formula (hcr_of_6418 data)
      data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
      (horigY_of_6418 data rfl)
      (32 : ℤ) le_rfl
      rootZero (by have hz := data.originY1 rfl; rw [rootZero] at hz; simpa using hz)
    unfold TerminalPointNumbers.logSigma
    rcases le_total 0 (3 * n.determinantRoot - 2 * n.terminalDenominator - n.resultantDirection - n.finalSource) with hs | hs
    · rw [abs_of_nonneg hs]; linarith only [h1]
    · rw [abs_of_nonpos hs]; linarith only [h2]
/-- Generic summed logarithmic budget for `cG*G + cR*Rv + cK*Kv + cD*Dv + cY*Yv + bonus` (`m = 2`). -/
theorem terminal_power_of_log_budget_6418 {F : Type*} [Field F] [CharP F 2] [PerfectRing F 2] [IsAlgClosed F]
    (U : FractionRing F[X]) (j : ℕ) (hi : 5 ≤ j)
    (G Rv Kv Dv Yv : FractionRing F[X]) (cG cR cK cD cY : ℤ)
    (bonus denOrder sigma : F → ℤ)
    (gn : ∀ x, 0 ≤ ord x G)
    (gdiv : ∀ x, ((2 ^ j : ℕ) : ℤ) ∣ ord x G)
    (ddiv : ∀ x, ((2 ^ j : ℕ) : ℤ) ∣ denOrder x)
    (order : ∀ x, 4 * ord x U = denOrder x + sigma x)
    (near : ∀ x, let target := cG * ord x G + cR * ord x Rv + cK * ord x Kv + cD * ord x Dv + cY * ord x Yv + bonus x;
      0 < ord x G → 0 < target → target ≤ 8 * ord x (U + 1))
    (away : ∀ x, ord x G = 0 →
      cR * ord x Rv + cK * ord x Kv + cD * ord x Dv + cY * ord x Yv + bonus x + 2 * |sigma x| ≤ 0)
    (markers : Finset F) (bonus_zero : ∀ x ∉ markers, bonus x = 0)
    (lower : ℤ)
    (total : lower ≤ ∑ x ∈ markers, bonus x)
    (positive : 0 < (4 * cG - 1) * spatialDegree G + 4 * cR * spatialDegree Rv +
      4 * cK * spatialDegree Kv + 4 * cD * spatialDegree Dv + 4 * cY * spatialDegree Yv + 4 * lower) :
    ∃ V : FractionRing F[X], U = V ^ (2 ^ (j - 4)) := by
  rcases terminal_power_or_derivative U (j - 4) with h | ⟨i, ih, v, dv, eq⟩
  · exact h
  have vn : v ≠ 0 := fun z => dv (by
    rw [z, ← map_zero (algebraMap F[X] (FractionRing F[X])), rationalDerivative_algebraMap, derivative_zero, map_zero])
  let Ival : ℤ := (2 ^ i : ℕ)
  let H : ℤ := (2 ^ j : ℕ)
  let log := rationalDerivative v / v
  let sites := (terminalSupport G ∪ terminalSupport Rv) ∪
    ((terminalSupport Kv ∪ terminalSupport Dv) ∪ ((terminalSupport Yv ∪ terminalSupport log) ∪ markers))
  have gs : terminalSupport G ⊆ sites := Finset.subset_union_left.trans Finset.subset_union_left
  have rs : terminalSupport Rv ⊆ sites := Finset.subset_union_right.trans Finset.subset_union_left
  have ks : terminalSupport Kv ⊆ sites :=
    Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_right)
  have ds : terminalSupport Dv ⊆ sites :=
    Finset.subset_union_right.trans (Finset.subset_union_left.trans Finset.subset_union_right)
  have ys : terminalSupport Yv ⊆ sites :=
    Finset.subset_union_left.trans (Finset.subset_union_left.trans (Finset.subset_union_right.trans Finset.subset_union_right))
  have ls : terminalSupport log ⊆ sites :=
    Finset.subset_union_right.trans (Finset.subset_union_left.trans (Finset.subset_union_right.trans Finset.subset_union_right))
  have ms : markers ⊆ sites :=
    Finset.subset_union_right.trans (Finset.subset_union_right.trans Finset.subset_union_right)
  have ip : 0 < Ival := by dsimp only [Ival]; positivity
  have jd : i + 5 ≤ j := by omega
  have h32 : 32 * Ival ≤ H := by
    calc 32 * Ival = ((2 ^ (i + 5) : ℕ) : ℤ) := by unfold Ival; rw [pow_add, Nat.cast_mul]; ring
      _ ≤ H := by unfold H; exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) jd)
  have hdvd : 8 * Ival ∣ H := by
    have eq₁ : 8 * Ival = ((2 ^ (i + 3) : ℕ) : ℤ) := by unfold Ival; rw [pow_add, Nat.cast_mul]; ring
    rw [eq₁]; unfold H; exact_mod_cast pow_dvd_pow 2 (show i + 3 ≤ j by omega)
  have haway (x : F) (zero : ord x G = 0) :
      cG * ord x G + cR * ord x Rv + cK * ord x Kv + cD * ord x Dv + cY * ord x Yv + bonus x + 2 * |sigma x| ≤ 0 := by
    rw [zero, mul_zero, zero_add]; exact away x zero
  have localProof (x : F) (_ : x ∈ sites) :
      cG * ord x G + cR * ord x Rv + cK * ord x Kv + cD * ord x Dv + cY * ord x Yv + bonus x -
        (if 0 < ord x G then 8 * Ival else 0) ≤ 8 * Ival * ord x log :=
    terminal_log_site_tight x vn dv i eq _ _ _ _ (gn x) (hdvd.trans (ddiv x))
      (order x) (near x) (haway x)
  have allowance (x : F) (_ : x ∈ sites) : 4 * (if 0 < ord x G then 8 * Ival else 0) ≤ ord x G := by
    by_cases gp : 0 < ord x G
    · rw [ite_eq_left gp]; have h := Int.le_of_dvd gp (gdiv x); linarith only [h, h32]
    · rw [ite_eq_right gp, mul_zero]; exact gn x
  have lsum := Finset.sum_le_sum localProof
  have asum := Finset.sum_le_sum allowance
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    terminal_sum_degree _ _ gs, terminal_sum_degree _ _ rs, terminal_sum_degree _ _ ks,
    terminal_sum_degree _ _ ds, terminal_sum_degree _ _ ys, terminal_sum_degree _ _ ls] at lsum asum
  have b : (∑ x ∈ sites, bonus x) = ∑ x ∈ markers, bonus x :=
    (Finset.sum_subset ms (fun x _ h => bonus_zero x h)).symm
  rw [b] at lsum
  have dl : spatialDegree log ≤ -1 := terminal_log_degree vn dv
  have neg := mul_le_mul_of_nonneg_left dl (show 0 ≤ 8 * Ival by omega)
  nlinarith only [lsum, asum, total, positive, neg, ip]

noncomputable def terminalLogNewBonus6418 (D : KerD45Data) (x : L) : ℤ :=
  10 * alphaThreeCredit D x - 6 * terminalSiteCredit (fun i => D.k i = 1) x -
    8 * terminalSiteCredit (fun i => D.k i = 0) x

noncomputable def terminalLogNatBonus6418 (D : KerD45Data) (x : L) : ℤ :=
  25 * alphaThreeCredit D x - 11 * terminalSiteCredit (fun i => D.k i = 1) x -
    12 * terminalSiteCredit (fun i => D.k i = 0) x

noncomputable def terminalLossJ4Bonus6418 (D : KerD45Data) (x : L) : ℤ :=
  -37 * alphaThreeCredit D x + 20 * terminalSiteCredit (fun i => D.k i = 1) x +
    20 * terminalSiteCredit (fun i => D.k i = 0) x

theorem terminalLogNewBonus6418_zero (D : KerD45Data) (x : L)
    (out : x ∉ terminalTransportLogTightSites D) : terminalLogNewBonus6418 D x = 0 := by
  have ht : x ∉ alphaThreeSites D := fun h => out (Finset.mem_union_left _ h)
  have ho : x ∉ terminalMarkedSites (fun i => D.k i = 1) :=
    fun h => out (Finset.mem_union_right _ (Finset.mem_union_left _ h))
  have hz : x ∉ terminalMarkedSites (fun i => D.k i = 0) :=
    fun h => out (Finset.mem_union_right _ (Finset.mem_union_right _ h))
  simp only [terminalLogNewBonus6418, alphaThreeCredit, terminalSiteCredit, ht, ho, hz,
    ite_false, mul_zero, sub_zero]

theorem terminalLogNatBonus6418_zero (D : KerD45Data) (x : L)
    (out : x ∉ terminalTransportLogTightSites D) : terminalLogNatBonus6418 D x = 0 := by
  have ht : x ∉ alphaThreeSites D := fun h => out (Finset.mem_union_left _ h)
  have ho : x ∉ terminalMarkedSites (fun i => D.k i = 1) :=
    fun h => out (Finset.mem_union_right _ (Finset.mem_union_left _ h))
  have hz : x ∉ terminalMarkedSites (fun i => D.k i = 0) :=
    fun h => out (Finset.mem_union_right _ (Finset.mem_union_right _ h))
  simp only [terminalLogNatBonus6418, alphaThreeCredit, terminalSiteCredit, ht, ho, hz,
    ite_false, mul_zero, sub_zero]

theorem terminalLogNewBonus6418_sum (D : KerD45Data) (cap : ∀ i, D.k i ≤ 3) :
    10 * (D.n3 : ℤ) - 6 * (D.n1 : ℤ) - 8 * (D.n0 : ℤ) ≤
      ∑ x ∈ terminalTransportLogTightSites D, terminalLogNewBonus6418 D x := by
  have ht : alphaThreeSites D ⊆ terminalTransportLogTightSites D := Finset.subset_union_left
  have ho : terminalMarkedSites (fun i => D.k i = 1) ⊆ terminalTransportLogTightSites D := Finset.subset_union_left.trans Finset.subset_union_right
  have hz : terminalMarkedSites (fun i => D.k i = 0) ⊆ terminalTransportLogTightSites D := Finset.subset_union_right.trans Finset.subset_union_right
  unfold terminalLogNewBonus6418
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [sum_three_credit D cap _ ht, sum_terminalSiteCredit _ _ ho, sum_terminalSiteCredit _ _ hz,
    one_card_6418 D, zero_card_6418 D]

theorem terminalLogNatBonus6418_sum (D : KerD45Data) (cap : ∀ i, D.k i ≤ 3) :
    25 * (D.n3 : ℤ) - 11 * (D.n1 : ℤ) - 12 * (D.n0 : ℤ) ≤
      ∑ x ∈ terminalTransportLogTightSites D, terminalLogNatBonus6418 D x := by
  have ht : alphaThreeSites D ⊆ terminalTransportLogTightSites D := Finset.subset_union_left
  have ho : terminalMarkedSites (fun i => D.k i = 1) ⊆ terminalTransportLogTightSites D := Finset.subset_union_left.trans Finset.subset_union_right
  have hz : terminalMarkedSites (fun i => D.k i = 0) ⊆ terminalTransportLogTightSites D := Finset.subset_union_right.trans Finset.subset_union_right
  unfold terminalLogNatBonus6418
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [sum_three_credit D cap _ ht, sum_terminalSiteCredit _ _ ho, sum_terminalSiteCredit _ _ hz,
    one_card_6418 D, zero_card_6418 D]

theorem terminalLossJ4Bonus6418_sum (D : KerD45Data) (cap : ∀ i, D.k i ≤ 3) (s : Finset L)
    (ht : alphaThreeSites D ⊆ s)
    (ho : terminalMarkedSites (fun i => D.k i = 1) ⊆ s)
    (hz : terminalMarkedSites (fun i => D.k i = 0) ⊆ s) :
    (∑ x ∈ s, terminalLossJ4Bonus6418 D x) = -37 * (D.n3 : ℤ) + 20 * (D.n1 : ℤ) + 20 * (D.n0 : ℤ) := by
  unfold terminalLossJ4Bonus6418
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [sum_three_credit D cap s ht, sum_terminalSiteCredit _ s ho, sum_terminalSiteCredit _ s hz,
    one_card_6418 D, zero_card_6418 D]

theorem site_logNewBonus6418 {D : KerD45Data} {z : L} {k : TerminalSiteKind}
    (atSite : TerminalSiteAt D z k) : k.logNewBonus6418 = terminalLogNewBonus6418 D z := by
  have t := atSite.site_values.2.2
  unfold terminalLogNewBonus6418; rw [t]
  cases atSite with
  | exterior n => simp only [terminalSiteCredit_exterior _ _ n]; decide
  | high j jj eq _ => simp only [terminalSiteCredit_at _ _ _ jj, eq, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ite_false]; decide
  | exception j jj ex => simp only [terminalSiteCredit_at _ _ _ jj, ex.1, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ite_false]; decide
  | three j jj eq => simp only [terminalSiteCredit_at _ _ _ jj, eq, show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide, ite_false]; decide
  | one j jj eq => simp only [terminalSiteCredit_at _ _ _ jj, eq, show (1 : ℕ) ≠ 0 by decide, ite_true, ite_false]; decide
  | zero j jj eq => simp only [terminalSiteCredit_at _ _ _ jj, eq, show (0 : ℕ) ≠ 1 by decide, ite_true, ite_false]; decide

theorem site_logNatBonus6418 {D : KerD45Data} {z : L} {k : TerminalSiteKind}
    (atSite : TerminalSiteAt D z k) : k.logNatBonus6418 = terminalLogNatBonus6418 D z := by
  have t := atSite.site_values.2.2
  unfold terminalLogNatBonus6418; rw [t]
  cases atSite with
  | exterior n => simp only [terminalSiteCredit_exterior _ _ n]; decide
  | high j jj eq _ => simp only [terminalSiteCredit_at _ _ _ jj, eq, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ite_false]; decide
  | exception j jj ex => simp only [terminalSiteCredit_at _ _ _ jj, ex.1, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ite_false]; decide
  | three j jj eq => simp only [terminalSiteCredit_at _ _ _ jj, eq, show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide, ite_false]; decide
  | one j jj eq => simp only [terminalSiteCredit_at _ _ _ jj, eq, show (1 : ℕ) ≠ 0 by decide, ite_true, ite_false]; decide
  | zero j jj eq => simp only [terminalSiteCredit_at _ _ _ jj, eq, show (0 : ℕ) ≠ 1 by decide, ite_true, ite_false]; decide


local notation "G" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)

private theorem nz_wc6418 (p : K[X]) (h : p ≠ 0) : planeMap p ≠ 0 :=
  (_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr h

private theorem le_drop_credit_wc6418 (m i c k : ℤ) (c0 : 0 ≤ c)
    (h : 2 * m - 2 * i + 4 * c ≤ k) : 2 * m - 2 * i ≤ k := by omega

theorem NativeAlphaData.TerminalData.point_rows_with_credit {D : KerD45Data} {s : KerD45Syzygy D}
    {p q : K[X]} {R T : E} {A : NativeAlphaData s p q R T}
    {B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q} {r : K[X]}
    (data : A.TerminalData B r) (p0 : s.P0 ≠ 0) (bn : D.gj 1 ≠ 0) (qn : q ≠ 0)
    (p2 : p ^ 2 = (D.gj 2 * D.gj 0).derivative)
    (q2 : q ^ 2 = (D.gj 2 * D.gj 1).derivative) (r2 : r ^ 2 = (D.gj 1 * D.gj 0).derivative)
    (Tn : T ≠ 0) (norm : (D.f1.map planeMap).eval (planeValue s) / planeMap (D.gj 2) =
      (planeMap Ndom) ^ 3 * R ^ 4 + (planeMap Ndom) ^ 4 * T ^ 4)
    (width : D.W_F + 1 - 5 * wY + 2 * (D.n0 + D.n1) < 433774)
    (cap : ∀ i, D.k i ≤ 3)
    (primitive : ∀ i, D.f0.map (evalRingHom (BinaryIRSProfile.domain i)) ≠ 0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i)) ≠ 0) (x : L)
    {kind : TerminalSiteKind} (atSite : TerminalSiteAt D x kind) :
    ∃ m, TerminalPointRows kind (data.pointNumbers x m) ∧
      (kind = .three → 2 * (data.pointNumbers x m).halfPole + 4 ≤ (data.pointNumbers x m).determinant) := by
  obtain ⟨y,e,m,site,me,aReg,bh,ol,factor,qOrd,m0,mθ,kC,uC,vO,pos,cO,zB,yB,oB,
    polar,polarLower,payer,wL,tL,nodes⟩ :=
    native_alpha_terminal_plane_orders_credit A B p0 bn qn r p2 q2 r2 data.R_ne Tn data norm width cap primitive x
  let n := data.pointNumbers x m
  obtain ⟨me',allow,three⟩ := atSite.site_values
  have en : e=kind.isNode := me.symm.trans me'
  subst e
  obtain ⟨xxEq,vEq,kEq,scEq,jEq,fwEq,fwEq',qEq,lossEq,tri,wpC,_,_⟩ := data.order_rows qn p0 q2 r2 x
  let a := ext (planeMap (D.gj 2))
  let b := ext (planeMap (D.gj 1))
  let H := ext ((D.f1.map planeMap).eval (planeValue s))
  let M := ext (planeMap Ndom)
  let Gpol := ext (planeMap (A.cross B))
  let R₀ := ext R
  let T₀ := ext T
  let W := R₀^4+M*T₀^4
  have pol (u : K[X]) : 0≤ord x (ext (planeMap u)) := by rw [extended_polynomial_order]; positivity
  have an : a≠0 := (_root_.map_ne_zero ext).mpr (nz_wc6418 _ D.g2_ne_zero)
  have bn' : b≠0 := (_root_.map_ne_zero ext).mpr (nz_wc6418 _ bn)
  have Rn' : R₀≠0 := (_root_.map_ne_zero ext).mpr data.R_ne
  have Tn' : T₀≠0 := (_root_.map_ne_zero ext).mpr Tn
  have MN : Ndom≠0 := fun z => by
    have h := locator_degree
    rw [z,natDegree_zero] at h
    omega
  have mn : M≠0 := (_root_.map_ne_zero ext).mpr (nz_wc6418 _ MN)
  have Pn : A.P≠0 := by
    intro z
    have eq := A.cross_eq B
    rw [z] at eq
    exact mul_ne_zero B.next_ne (pow_ne_zero 2 (nz_wc6418 _ data.cross_ne)) eq.symm
  have cross0 : 0≤n.crossPolynomial := by
    change 0≤ord x (ext (A.terminalCross B))
    unfold NativeAlphaData.terminalCross
    rw [map_mul,ord_mul x ((_root_.map_ne_zero ext).mpr (nz_wc6418 _ (C_ne_zero.mpr A.gamma_ne)))
      ((_root_.map_ne_zero ext).mpr (nz_wc6418 _ data.cross_ne)),extended_constant_order,zero_add]
    exact pol _
  have third0 : 0≤alphaThreeCredit D x := by unfold alphaThreeCredit; split <;> decide
  have kLower : 2*n.halfPole-2*kind.lowAllowance≤n.determinant := by
    have hh := le_drop_credit_wc6418 _ _ _ _ third0 kC
    rw [allow] at hh
    exact hh
  have sourceU := (data.source_orders x)
  have phiC : n.firstCompanion=n.crossPolynomial+(n.firstDirection-n.secondNumerator) := by
    change n.firstCompanion=n.crossPolynomial+n.firstDirection-n.secondNumerator at fwEq'
    linarith only [fwEq']
  have rBound := data.resultant_order p2 q2 r2 x
  have ordRes : ord x (ext (planeMap D.ResY))=11*kind.isNode+n.leading+n.finalSource+
      4*n.resultantDirection := by
    rw [me'] at rBound
    exact rBound
  obtain ⟨Hn,hSlope⟩ := data.slope_order x
  change H≠0 at Hn
  change ord x H=n.leading+3*ord x M+n.finalSource+4*(n.firstDirection-n.secondNumerator) at hSlope
  have hSlope' : ord x H=n.leading+3*kind.isNode+n.finalSource+
      4*(n.firstDirection-n.secondNumerator) := by rwa [me'] at hSlope
  have Wform : H=(a*M^3)*W := by
    have eq : H/a=M^3*R₀^4+M^4*T₀^4 := by
      simpa only [H,a,M,R₀,T₀,map_mul,map_pow,map_add,map_div₀] using congrArg ext norm
    have hh := (div_eq_iff an).mp eq
    unfold W
    rw [hh]
    ring
  have Wn : W≠0 := fun h => Hn (by rw [Wform,h,mul_zero])
  have W_eq : ord x W=n.finalSource+4*(n.firstDirection-n.secondNumerator) := by
    have wh := congrArg (ord x) Wform
    rw [ord_mul x (mul_ne_zero an (pow_ne_zero 3 mn)) Wn,ord_mul x an (pow_ne_zero 3 mn),
      ord_pow x mn,me'] at wh
    change ord x H=n.leading+3*kind.isNode+ord x W at wh
    linarith only [hSlope',wh]
  let piLimit := max (n.leading+3*kind.lowAllowance)
    (max (4*n.effectivePole+4*kind.lowAllowance-kind.isNode)
      (2*n.effectivePole+n.leading+2*kind.lowAllowance-n.middle))
  have Wlower : -piLimit≤ord x W := by
    rw [allow] at wL
    unfold piLimit
    dsimp only [n,NativeAlphaData.TerminalData.pointNumbers]
    simpa only [me'] using wL
  have quartic (hm : 0<n.effectivePole) :
      min (3*(kind.isNode-kind.lowAllowance))
        (min (n.middle+kind.isNode+2*(kind.isNode-kind.lowAllowance)-2*n.effectivePole)
          (n.leading+3*kind.isNode+n.finalSource+4*(n.firstDirection-n.secondNumerator)))≤
        n.leading+4*(kind.isNode-kind.lowAllowance)-4*n.effectivePole := by
    let V := ext (planeValue s+planeMap (C y))
    let c := ext (planeMap (D.f1.eval (C y)))
    obtain ⟨vn,vo⟩ := pos hm
    change V≠0 at vn
    change ord x V=ord x M-squarePolarAllowance D x-n.effectivePole at vo
    rw [me',allow] at vo
    have eq : H=a*V^4+b*V^2+c := by
      simpa only [H,a,b,V,c,map_add,map_mul,map_pow] using
        congrArg ext (native_alpha_terminal_shifted_slope_eq s y)
    rw [me',allow] at cO
    have hh := terminal_quartic_first_bound x an bn' vn Hn eq (3*(kind.isNode-kind.lowAllowance)) cO
    rw [vo,hSlope'] at hh
    have ag : ord x a+4*(kind.isNode-kind.lowAllowance-n.effectivePole)=
        n.leading+4*(kind.isNode-kind.lowAllowance)-4*n.effectivePole := by
      change n.leading+4*(kind.isNode-kind.lowAllowance-n.effectivePole)=_
      ring
    have bg : ord x b+2*(kind.isNode-kind.lowAllowance-n.effectivePole)=
        n.middle+kind.isNode+2*(kind.isNode-kind.lowAllowance)-2*n.effectivePole := by
      dsimp only [n,NativeAlphaData.TerminalData.pointNumbers]
      rw [←me']
      change ord x b+_=_ 
      ring
    rwa [ag,bg] at hh
  refine ⟨m, ⟨{
    leading_nonneg := aReg
    middle_lower := ?_
    source_lower := ?_
    first_numerator_nonneg := pol _
    second_numerator_nonneg := pol _
    first_denominator_nonneg := pol _
    second_denominator_nonneg := pol _
    cross_nonneg := A.cross_order_nonnegative bn x Pn
    cross_polynomial_nonneg := cross0
    effective_pole_nonneg := m0
    effective_pole_cap := by
      change n.effectivePole+4*alphaThreeCredit D x≤2*n.wronskianOrder at mθ
      linarith only [mθ, third0]
    first_source_simple := yB
    second_source_simple := zB
    first_factor := ?_
    second_factor := oB
    wronskian := qOrd
    determinant_lower := kLower
    shift_cap := ?_
    polar_exact := ?_
    middle_plane := ?_
    cross_formula := data.cross_order x
    cross_low := wpC.1
    cross_upper_first := ?_
    cross_upper_second := ?_
    w_eq := fwEq
    phi_eq := phiC
    det_eq := kEq
    polar_eq := jEq
    polar_triangle := tri.2.1
    root_triangle := tri.2.2
    shift_triangle := tri.1
    loss := lossEq
    D_eq := xxEq
    V_eq := vEq
    S_eq := scEq
    coprime_second := sourceU.1
    originY := fun h => (nodes (me'.trans h)).1
    originY1 := fun h => (nodes (me'.trans h)).2
    exteriorY1 := ?_
    quartic_limit := ?_
    quartic_first := quartic
    R_lower_node := ?_
    polar_lower := ?_
    high_leading := ?_
    exception_leading := ?_
    three_leading := ?_
    three_middle := ?_
    high_resultant := ?_
    zero_resultant := ?_
    three_resultant := ?_
    one_resultant := ?_
    three_effective_pole_cap := ?_
  }, ?_⟩⟩
  · rw [allow] at bh
    simpa only [n,NativeAlphaData.TerminalData.pointNumbers,me'] using bh
  · rw [allow] at ol
    exact ol
  · simpa only [n,NativeAlphaData.TerminalData.pointNumbers,me'] using factor
  · rw [allow] at uC
    exact uC
  · rw [allow] at polar
    exact polar
  · rw [allow] at payer
    simpa only [TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole,n,
      NativeAlphaData.TerminalData.pointNumbers,me'] using payer
  · rw [min_comm]
    exact wpC.2.2
  · rw [min_comm]
    exact wpC.2.1
  · intro e
    exact sourceU.2.2 (me'.trans e)
  · rw [←W_eq]
    exact Wlower
  · intro h
    exact terminal_node_quartic_R_bound x Rn' Tn' mn (me'.trans h) _ Wlower
  · rw [allow] at polarLower
    exact polarLower
  · intro h
    subst kind
    cases atSite with
    | high j jx two reg =>
      have h := terminal_middle_charge_at_two j two x jx
      rw [if_neg reg] at h
      exact h
  · intro h
    subst kind
    cases atSite with
    | exception j jx ex =>
      have h := terminal_middle_charge_at_two j ex.1 x jx
      rw [if_pos ex] at h
      exact h
  · intro h
    subst kind
    cases atSite with
    | three j jx th => exact terminal_leading_at_three j th (primitive j) x jx
  · intro h
    subst kind
    cases atSite with
    | three j jx th =>
      change 2≤ord x b-ord x M
      rw [me']
      exact terminal_middle_at_three j th bn x jx
  · intro h knd
    rw [h, mul_one] at ordRes
    rw [←ordRes]
    rcases knd with hh|hh|hh <;> subst kind
    · cases atSite with
      | high j jx two reg =>
        have t := terminal_resultant_lower (D:=D) j x jx
        rwa [two] at t
    · cases atSite with
      | exception j jx ex =>
        have t := terminal_resultant_lower (D:=D) j x jx
        rwa [ex.1] at t
    · cases atSite with
      | three j jx th =>
        have t := terminal_resultant_lower (D:=D) j x jx
        rw [th] at t
        exact le_trans (by decide : (11:ℤ)≤29) t
  · intro h
    subst kind
    change ord x (ext (planeMap D.ResY))=11+n.leading+n.finalSource+4*n.resultantDirection at ordRes
    rw [←ordRes]
    exact pol _
  · intro h
    subst kind
    change ord x (ext (planeMap D.ResY))=11+n.leading+n.finalSource+4*n.resultantDirection at ordRes
    rw [←ordRes]
    cases atSite with
    | three j jx th =>
      have u := terminal_resultant_lower (D:=D) j x jx
      rwa [th] at u
  · intro h
    subst kind
    change ord x (ext (planeMap D.ResY))=11+n.leading+n.finalSource+4*n.resultantDirection at ordRes
    rw [←ordRes]
    cases atSite with
    | one j jx th =>
      have u := terminal_resultant_lower (D:=D) j x jx
      rwa [th] at u
  · intro h
    subst kind
    cases atSite with
    | three j jx th =>
      have tc : alphaThreeCredit D x=1 := by
        rw [alphaThreeCredit_at D j x jx, if_pos th]
      change n.effectivePole+4*alphaThreeCredit D x≤2*n.wronskianOrder at mθ
      rw [tc] at mθ
      linarith only [mθ]
  · intro h
    subst kind
    cases atSite with
    | three j jx th =>
      have tc : alphaThreeCredit D x = 1 := by
        rw [alphaThreeCredit_at D j x jx, ite_eq_left th]
      have ha0 : squarePolarAllowance D x = 0 := allow
      change 2 * n.halfPole - 2 * squarePolarAllowance D x + 4 * alphaThreeCredit D x ≤ n.determinant at kC
      rw [tc, ha0] at kC
      linarith only [kC]

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5500

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)

private theorem nz_tb (u : K[X]) (h : u ≠ 0) : planeMap u ≠ 0 :=
  (_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr h

variable {D : KerD45Data} {s : KerD45Syzygy D} {p q r : K[X]} {R T : E}
variable {A : NativeAlphaData s p q R T}
variable {B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}

private theorem line100_mass_eq (A : NativeAlphaData s p q R T)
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
  have dn := nz_tb _ B.den_ne
  rw [spatialDegree_mul B.next_ne (pow_ne_zero _ dn), spatialDegree_pow dn, spatialDegree_algebraMap] at eq
  have eqQ : (terminalCoordinates A B r 18 : ℚ) = terminalCoordinates A B r 19 + 2 * (B.den.natDegree : ℚ) := by
    change (spatialDegree (rationalOdd A.layer.next) : ℚ) = (spatialDegree B.next : ℚ) + 2 * (B.den.natDegree : ℚ)
    exact_mod_cast eq
  change (spatialDegree (A.terminalY B) : ℚ) =
    terminalCoordinates A B r 15 - 2 * terminalCoordinates A B r 19 at YD
  linarith only [YD, eqQ]

private theorem rootMass_tight_of (A : NativeAlphaData s p q R T)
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

theorem native_terminal_tsA_place_6418
    (data : A.TerminalData B r) (p0 : s.P0 ≠ 0) (bn : D.gj 1 ≠ 0) (qn : q ≠ 0)
    (p2 : p ^ 2 = (D.gj 2 * D.gj 0).derivative)
    (q2 : q ^ 2 = (D.gj 2 * D.gj 1).derivative) (r2 : r ^ 2 = (D.gj 1 * D.gj 0).derivative)
    (Tn : T ≠ 0) (norm : (D.f1.map planeMap).eval (planeValue s) / planeMap (D.gj 2) =
      (planeMap Ndom) ^ 3 * R ^ 4 + (planeMap Ndom) ^ 4 * T ^ 4)
    (width : D.W_F + 1 - 5 * wY + 2 * (D.n0 + D.n1) < 433774)
    (cap : ∀ i, D.k i ≤ 3)
    (primitive : ∀ i, D.f0.map (evalRingHom (BinaryIRSProfile.domain i)) ≠ 0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i)) ≠ 0)
    (J : K[X]) (Jn : J ≠ 0) (gPow : A.secondG B = J ^ (2 ^ 3)) (x : L) :
    6 * ord x (ext (terminalCost s p q r)) ≤
      9 * ord x (ext (A.terminalD B)) + 2 * terminalDerivativeCharge 3 J x +
      3 * ord x (ext (A.terminalY B)) + terminalTsABonus6418 D x := by
  obtain ⟨kind, atSite⟩ := exists_terminalSiteAt D cap x
  obtain ⟨m, pr⟩ := data.point_rows p0 bn qn p2 q2 r2 Tn norm width cap primitive x atSite
  have un := native_shifted_quotient_nonzero s p0 q r q2 r2
  rw [terminalCost_order s p q r un data.det_ne, ← site_tsABonus6418 atSite]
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
  exact pr.tsA_6418 (terminalDerivativeCharge 3 J x) nativeCharge.2.2.2.1 hchgLo h1 h2

theorem native_terminal_tsG8_place_6418
    (data : A.TerminalData B r) (p0 : s.P0 ≠ 0) (bn : D.gj 1 ≠ 0) (qn : q ≠ 0)
    (p2 : p ^ 2 = (D.gj 2 * D.gj 0).derivative)
    (q2 : q ^ 2 = (D.gj 2 * D.gj 1).derivative) (r2 : r ^ 2 = (D.gj 1 * D.gj 0).derivative)
    (Tn : T ≠ 0) (norm : (D.f1.map planeMap).eval (planeValue s) / planeMap (D.gj 2) =
      (planeMap Ndom) ^ 3 * R ^ 4 + (planeMap Ndom) ^ 4 * T ^ 4)
    (width : D.W_F + 1 - 5 * wY + 2 * (D.n0 + D.n1) < 433774)
    (cap : ∀ i, D.k i ≤ 3)
    (primitive : ∀ i, D.f0.map (evalRingHom (BinaryIRSProfile.domain i)) ≠ 0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i)) ≠ 0)
    (J : K[X]) (Jn : J ≠ 0) (gPow : A.secondG B = J ^ (2 ^ 3)) (x : L) :
    8 * (ord x (ext (planeMap (A.secondG B))) - ord x (ext R)) ≤
      2 * ord x (ext (nativeDeterminantValue p q r)) +
      22 * ord x (ext (A.terminalD B)) + 6 * ord x (ext (A.terminalY B)) +
      3 * terminalDerivativeCharge 3 J x + terminalTsG8Bonus6418 D x := by
  obtain ⟨kind, atSite⟩ := exists_terminalSiteAt D cap x
  obtain ⟨m, pr⟩ := data.point_rows p0 bn qn p2 q2 r2 Tn norm width cap primitive x atSite
  rw [← site_tsG8Bonus6418 atSite]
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
  exact pr.tsG8_6418 (terminalDerivativeCharge 3 J x) nativeCharge.2.2.2.1 hchgLo h1 h2

theorem native_terminal_lossM6_place_6418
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
    9 * (ord x (ext (planeMap (A.secondG B))) - ord x (ext R)) ≤
      2 * ord x (ext (nativeDeterminantValue p q r)) +
      26 * ord x (ext (A.terminalD B)) + 8 * ord x (ext (A.terminalY B)) +
      2 * terminalDerivativeCharge j J x + terminalLossM6Bonus6418 D x := by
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
  have zn : z ≠ 0 := pow_ne_zero _ (nz₀ _ (nz_tb _ en))
  have cn : C₄ ≠ 0 := fun z => mul_ne_zero (mul_ne_zero vn sn) yn
    (by rw [← cPow, z, zero_pow (by decide)])
  have ratioN : ratio ≠ 0 := div_ne_zero (mul_ne_zero zn (mul_ne_zero dn vn)) cn
  have rn : root ≠ 0 := fun e => ratioN (by unfold ratio; rw [ratioPow, e, zero_pow (by positivity)])
  have pow : (2 : ℕ) ^ (j - 2) * 4 = 2 ^ j := by
    rw [← show (2 : ℕ) ^ 2 = 4 by decide, ← pow_add, Nat.sub_add_cancel ((by decide : 2 ≤ 4).trans level)]
  have zEq : z ^ 4 = zd := by unfold z zd; rw [← pow_mul, pow, dPow, map_pow, map_pow]
  have ordR := terminal_normalized_order x d v S y zd z C₄ dn vn sn yn zn cn zEq cPow
  have ordBase : ord x ratio = ((2 ^ (j - 4) : ℕ) : ℤ) * ord x root := by
    unfold ratio; rw [ratioPow, ord_pow x rn]
  have gap := terminal_power_ratio_gap j level (ord x ratio) (ord x root) ordBase
  obtain ⟨kind, atSite⟩ := exists_terminalSiteAt D cap x
  obtain ⟨m, pr⟩ := data.point_rows p0 bn qn p2 q2 r2 Tn norm width cap primitive x atSite
  rw [← site_lossM6Bonus6418 atSite]
  have nativeCharge := terminal_power_order j J Jn x
  dsimp only at nativeCharge
  rw [← gPow] at nativeCharge
  have hH : (16 : ℤ) ≤ ((2 ^ j : ℕ) : ℤ) := by
    have base : 16 ≤ (2 ^ j : ℕ) := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) level
    exact_mod_cast base
  exact pr.lossM6_6418 (ord x ratio) ((2 ^ j : ℕ) : ℤ) (terminalDerivativeCharge j J x)
    hH ordR nativeCharge.2.2.2.1 nativeCharge.2.2.2.2.1 nativeCharge.2.2.2.2.2.1
    nativeCharge.2.2.2.2.2.2 gap

/-! ### Global Line-100 Summed Inequalities on `terminalCoordinates A B r` -/

theorem native_terminal_tsA_global_6418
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
  have marker := terminalTsABonus6418_sum D cap places ht ho hz
  have hpt (x : L) (_ : x ∈ places) :
      6 * ord x (ext u) ≤ 9 * ord x (ext v) + 2 * terminalDerivativeCharge 3 J x +
        3 * ord x (ext y) + terminalTsABonus6418 D x :=
    native_terminal_tsA_place_6418 data p0 bn qn p2 q2 r2 Tn norm width cap primitive J Jn gPow x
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
  have M := line100_mass_eq A B r bn qn p0 q2 r2 width data
  dsimp only
  change (spatialDegree u : ℚ) = _ at U
  change (spatialDegree v : ℚ) = _ at V
  change (spatialDegree y : ℚ) = _ at YD
  have hn0 : terminalCoordinates A B r 4 = (D.n0 : ℚ) := rfl
  have hn1 : terminalCoordinates A B r 5 = (D.n1 : ℚ) := rfl
  have hn3 : terminalCoordinates A B r 6 = (D.n3 : ℚ) := rfl
  linarith only [hb, U, V, YD, M, hn0, hn1, hn3]

theorem native_terminal_tsG8_global_6418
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
    32 * (524288 - x 14) + 10 * x 18 ≤
      8 * x 10 + 44 * x 17 + 27 * x 15 + 4 * (-20 * x 6 + 18 * x 5 + 22 * x 4) := by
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
  have rootMass := rootMass_tight_of A B 3 J e Jn en df gPow dPow places
  have marker := terminalTsG8Bonus6418_sum D cap places ht ho hz
  have hpt (x : L) (_ : x ∈ places) :
      8 * (ord x (ext g) - ord x (ext R)) ≤
        2 * ord x (ext kd) + 22 * ord x (ext v) + 6 * ord x (ext y) +
        3 * terminalDerivativeCharge 3 J x + terminalTsG8Bonus6418 D x :=
    native_terminal_tsG8_place_6418 data p0 bn qn p2 q2 r2 Tn norm width cap primitive J Jn gPow x
  have hsum := Finset.sum_le_sum hpt
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    terminal_sum_degree (ext g) places hg, terminal_sum_degree (ext R) places hr,
    terminal_sum_degree (ext kd) places hk, terminal_sum_degree (ext v) places hv,
    terminal_sum_degree (ext y) places hy, marker] at hsum
  have gn : g ≠ 0 := nz_tb _ data.secondG_ne
  have Rn : R ≠ 0 := data.R_eq.symm ▸ mul_ne_zero (nz_tb _ data.secondG_ne) data.direction_ne
  rw [spatialDegree_extend _ _ gn, spatialDegree_extend _ _ Rn, spatialDegree_extend _ _ data.det_ne,
    spatialDegree_extend _ _ data.den_ne, spatialDegree_extend _ _ (A.terminalY_ne B)] at hsum
  have bnd : 32 * (spatialDegree g - spatialDegree R) ≤
      8 * spatialDegree kd + 88 * spatialDegree v + 24 * spatialDegree y +
      3 * (4 * (B.den.natDegree : ℤ) + spatialDegree y) +
      4 * (-20 * (D.n3 : ℤ) + 18 * (D.n1 : ℤ) + 22 * (D.n0 : ℤ)) := by
    linarith only [hsum, rootMass]
  have hb := Int.cast_le (R := ℚ).mpr bnd
  push_cast at hb
  have coords := native_terminal_high_degrees data bn qn p0 q2 r2 width
  have hG := coords.degree_G
  have V := coords.degree_D
  have YD := coords.degree_Y
  have M := line100_mass_eq A B r bn qn p0 q2 r2 width data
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

theorem native_terminal_lossE_global_6418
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
    (C₄ root : G) (cPow : C₄ ^ 4 = ext (A.terminalV B) * ext data.S * ext (A.terminalY B))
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
  have rootMass := rootMass_tight_of A B j J e Jn en df gPow dPow places
  have marker := terminalLossEBonus6410_sum D cap places ht ho hz
  have hpt (x : L) (_ : x ∈ places) :
      11 * (ord x (ext g) - ord x (ext R)) ≤
        3 * ord x (ext kd) + 30 * ord x (ext v) + 6 * ord x (ext y) +
        3 * terminalDerivativeCharge j J x + terminalLossEBonus6410 D x := by
    have h := native_terminal_loss_E_6410 data p0 bn qn p2 q2 r2 Tn norm width cap primitive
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
  have gn : g ≠ 0 := nz_tb _ data.secondG_ne
  have Rn : R ≠ 0 := data.R_eq.symm ▸ mul_ne_zero (nz_tb _ data.secondG_ne) data.direction_ne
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
  have M := line100_mass_eq A B r bn qn p0 q2 r2 width data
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

theorem native_terminal_lossM6_global_6418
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
    (C₄ root : G) (cPow : C₄ ^ 4 = ext (A.terminalV B) * ext data.S * ext (A.terminalY B))
    (ratioPow : terminalNormalizedV A B j e C₄ = root ^ (2 ^ (j - 4))) :
    let x := terminalCoordinates A B r
    36 * (524288 - x 14) + 14 * x 18 + 2 * x 19 ≤
      8 * x 10 + 52 * x 17 + 34 * x 15 + 4 * (-24 * x 6 + 15 * x 5 + 23 * x 4) := by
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
  have marker := terminalLossM6Bonus6418_sum D cap places ht ho hz
  have hpt (x : L) (_ : x ∈ places) :
      9 * (ord x (ext g) - ord x (ext R)) ≤
        2 * ord x (ext kd) + 26 * ord x (ext v) + 8 * ord x (ext y) +
        2 * terminalDerivativeCharge j J x + terminalLossM6Bonus6418 D x :=
    native_terminal_lossM6_place_6418 data p0 bn qn p2 q2 r2 Tn norm width cap primitive
      j level J e Jn en gPow dPow C₄ root cPow ratioPow x
  have hsum := Finset.sum_le_sum hpt
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    terminal_sum_degree (ext g) places hg, terminal_sum_degree (ext R) places hr,
    terminal_sum_degree (ext kd) places hk, terminal_sum_degree (ext v) places hv,
    terminal_sum_degree (ext y) places hy, marker] at hsum
  have gn : g ≠ 0 := nz_tb _ data.secondG_ne
  have Rn : R ≠ 0 := data.R_eq.symm ▸ mul_ne_zero (nz_tb _ data.secondG_ne) data.direction_ne
  rw [spatialDegree_extend _ _ gn, spatialDegree_extend _ _ Rn, spatialDegree_extend _ _ data.det_ne,
    spatialDegree_extend _ _ data.den_ne, spatialDegree_extend _ _ (A.terminalY_ne B)] at hsum
  have bnd : 36 * (spatialDegree g - spatialDegree R) ≤
      8 * spatialDegree kd + 104 * spatialDegree v + 32 * spatialDegree y +
      2 * (4 * (B.den.natDegree : ℤ) + spatialDegree y) +
      4 * (-24 * (D.n3 : ℤ) + 15 * (D.n1 : ℤ) + 23 * (D.n0 : ℤ)) := by
    linarith only [hsum, rootMass]
  have hb := Int.cast_le (R := ℚ).mpr bnd
  push_cast at hb
  have coords := native_terminal_high_degrees data bn qn p0 q2 r2 width
  have hG := coords.degree_G
  have V := coords.degree_D
  have YD := coords.degree_Y
  have M := line100_mass_eq A B r bn qn p0 q2 r2 width data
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


/-! ### 64.17 Transport Log (`NEWLOG` + `LOGNAT`) & `j = 4` `LOSSJ4` Global Bridges -/

theorem native_terminal_log_lift_gen_6418 (data : A.TerminalData B r)
    (p0 : s.P0 ≠ 0) (q2 : q ^ 2 = (D.gj 2 * D.gj 1).derivative) (r2 : r ^ 2 = (D.gj 1 * D.gj 0).derivative)
    (j : ℕ) (level : 5 ≤ j) (J e : K[X]) (Jn : J ≠ 0)
    (gPow : A.secondG B = J ^ (2 ^ j)) (dPow : B.den = e ^ (2 ^ j))
    (C₄ : G) (cPow : C₄ ^ 4 = ext (A.terminalV B) * ext data.S * ext (A.terminalY B))
    (cG cR cK cD cY : ℤ) (bonus : L → ℤ)
    (near : ∀ x : L, 0 < ord x (ext (planeMap (A.secondG B))) →
      let target := cG * ord x (ext (planeMap (A.secondG B))) + cR * ord x (ext R) +
        cK * ord x (ext (nativeDeterminantValue p q r)) + cD * ord x (ext (A.terminalD B)) +
        cY * ord x (ext (A.terminalY B)) + bonus x
      0 < target → target ≤ 2 * min (ord x (ext (terminalLogErrA data))) (ord x (ext (terminalLogErrB A B))))
    (away : ∀ x : L, ord x (ext (planeMap (A.secondG B))) = 0 →
      cR * ord x (ext R) + cK * ord x (ext (nativeDeterminantValue p q r)) +
        cD * ord x (ext (A.terminalD B)) + cY * ord x (ext (A.terminalY B)) + bonus x +
        2 * |terminalLogSigma data x| ≤ 0)
    (markers : Finset L) (bonus_zero : ∀ x ∉ markers, bonus x = 0)
    (b : ℤ) (total : b ≤ ∑ x ∈ markers, bonus x)
    (positive : 0 < (4 * cG - 1) * spatialDegree (planeMap (A.secondG B)) +
      4 * cR * spatialDegree R + 4 * cK * spatialDegree (nativeDeterminantValue p q r) +
      4 * cD * spatialDegree (A.terminalD B) + 4 * cY * spatialDegree (A.terminalY B) + 4 * b) :
    ∃ root : G, terminalNormalizedV A B j e C₄ = root ^ (2 ^ (j - 4)) := by
  let u := terminalNormalizedV A B j e C₄
  by_cases atOne : u + 1 = 0
  · refine ⟨1, ?_⟩; rw [one_pow]; exact (eq_neg_of_add_eq_zero_left atOne).trans (CharTwo.neg_eq _)
  let g := ext (planeMap (A.secondG B))
  let rv := ext R
  let kv := ext (nativeDeterminantValue p q r)
  let dv := ext (A.terminalD B)
  let yv := ext (A.terminalY B)
  let k := ext A.terminalK
  let v := ext (A.terminalV B)
  let f := ext data.S
  let zd := ext (planeMap B.den)
  let z := (ext (planeMap e)) ^ (2 ^ (j - 2))
  have nz₀ (w : E) (h : w ≠ 0) : ext w ≠ 0 := (_root_.map_ne_zero ext).mpr h
  have Dn : dv ≠ 0 := nz₀ _ data.den_ne
  have Vn : v ≠ 0 := nz₀ _ data.terminalV_ne
  have Sn : f ≠ 0 := nz₀ _ data.S_ne
  have Yn : yv ≠ 0 := nz₀ _ (A.terminalY_ne B)
  have En : e ≠ 0 := fun z => B.den_ne (by rw [dPow, z, zero_pow (by positivity)])
  have zn : z ≠ 0 := pow_ne_zero _ (nz₀ _ (nz_tb _ En))
  have cn : C₄ ≠ 0 := fun z => mul_ne_zero (mul_ne_zero Vn Sn) Yn
    (by rw [← cPow, z, zero_pow (by decide)])
  have pw : (2 : ℕ) ^ (j - 2) * 4 = 2 ^ j := by
    rw [← show (2 : ℕ) ^ 2 = 4 by decide, ← pow_add, Nat.sub_add_cancel ((by decide : 2 ≤ 5).trans level)]
  have zEq : z ^ 4 = zd := by unfold z zd; rw [← pow_mul, pw, dPow, map_pow, map_pow]
  have id : (u + 1) ^ 4 = ext (terminalLogErrA data) + ext (terminalLogErrB A B) := by
    have clearance : dv = ext B.next * ext (A.terminalCross B) := by
      unfold dv NativeAlphaData.terminalD; rw [map_mul]
    have core := congrArg ext data.fourth_error_identity
    simp only [map_mul, map_add, map_pow] at core
    have val := terminal_normalized_fourth dv v f yv zd z
      (ext ((planeMap (C A.gamma)) ^ 2 * planeMap (D.gj 2))) (ext (A.terminalZ B))
      g (ext (planeMap A.layer.den)) (ext B.next) (ext (A.terminalCross B)) C₄
      Vn Sn Yn (nz₀ _ B.next_ne) (nz₀ _ data.terminalCross_ne) zEq cPow clearance
      (by simpa only [v, f, yv, zd, dv, g, NativeAlphaData.TerminalData.fourthErrA,
          NativeAlphaData.TerminalData.fourthErrB, map_mul, map_pow, map_div₀] using core)
    simpa only [u, terminalNormalizedV, z, dv, v, f, yv, zd, g, terminalLogErrA, terminalLogErrB,
      map_mul, map_pow, map_div₀] using val
  have gLo (x : L) : 0 ≤ ord x g := by
    change 0 ≤ ord x (ext (planeMap (A.secondG B))); rw [extended_polynomial_order]; positivity
  have gd (x : L) : ((2 ^ j : ℕ) : ℤ) ∣ ord x g := by
    change ((2 ^ j : ℕ) : ℤ) ∣ ord x (ext (planeMap (A.secondG B)))
    rw [gPow, map_pow, map_pow, ord_pow x (nz₀ _ (nz_tb _ Jn))]; exact dvd_mul_right _ _
  have zdDiv (x : L) : ((2 ^ j : ℕ) : ℤ) ∣ ord x zd := by
    change ((2 ^ j : ℕ) : ℤ) ∣ ord x (ext (planeMap B.den))
    rw [dPow, map_pow, map_pow, ord_pow x (nz₀ _ (nz_tb _ En))]; exact dvd_mul_right _ _
  have uOrder (x : L) : 4 * ord x u = ord x zd + terminalLogSigma data x := by
    have eq := terminal_normalized_order x dv v f yv zd z C₄ Dn Vn Sn Yn zn cn zEq cPow
    have Vord : ord x v = ord x k - 2 * ord x dv := by
      unfold v NativeAlphaData.terminalV
      rw [map_div₀, map_pow, ord_div x (nz₀ _ data.root_ne) (pow_ne_zero 2 Dn), ord_pow x Dn] <;> rfl
    change 4 * ord x u = ord x zd + (3 * ord x k - 2 * ord x dv - ord x f - ord x yv)
    change 4 * ord x u = _ at eq
    linarith only [eq, Vord]
  have aN : terminalLogErrA data ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (nz_tb _ B.den_ne)
      (mul_ne_zero (pow_ne_zero _ (nz_tb _ (C_ne_zero.mpr A.gamma_ne))) (nz_tb _ D.g2_ne_zero)))
      (pow_ne_zero _ data.terminalZ_ne)) data.S_ne)
      (mul_ne_zero (pow_ne_zero _ data.terminalV_ne) (A.terminalY_ne B))
  have bN : terminalLogErrB A B ≠ 0 :=
    div_ne_zero (mul_ne_zero (nz_tb _ data.secondG_ne) (nz_tb _ A.layer.den_ne)) data.terminalCross_ne
  have n : ext (terminalLogErrA data) + ext (terminalLogErrB A B) ≠ 0 :=
    fun zero => pow_ne_zero 4 atOne (id.trans zero)
  have hnear (x : L) (h : 0 < ord x g)
      (ht : 0 < cG * ord x g + cR * ord x rv + cK * ord x kv + cD * ord x dv + cY * ord x yv + bonus x) :
      cG * ord x g + cR * ord x rv + cK * ord x kv + cD * ord x dv + cY * ord x yv + bonus x ≤ 8 * ord x (u + 1) := by
    have m := min_le_ord_add x (nz₀ _ aN) (nz₀ _ bN) n
    rw [← id, ord_pow x atOne] at m; push_cast at m
    have bnd := near x h ht
    linarith only [bnd, m]
  have Rn : R ≠ 0 := data.R_eq.symm ▸ mul_ne_zero (nz_tb _ data.secondG_ne) data.direction_ne
  have pos : 0 < (4 * cG - 1) * spatialDegree g + 4 * cR * spatialDegree rv +
      4 * cK * spatialDegree kv + 4 * cD * spatialDegree dv + 4 * cY * spatialDegree yv + 4 * b := by
    unfold g rv kv dv yv
    rw [spatialDegree_extend _ _ (nz_tb _ data.secondG_ne), spatialDegree_extend _ _ Rn,
      spatialDegree_extend _ _ data.det_ne, spatialDegree_extend _ _ data.den_ne,
      spatialDegree_extend _ _ (A.terminalY_ne B)]
    exact positive
  exact terminal_power_of_log_budget_6418 u j level g rv kv dv yv cG cR cK cD cY bonus
    (fun x => ord x zd) (terminalLogSigma data) gLo gd zdDiv uOrder hnear away markers bonus_zero b total pos

theorem native_terminal_log_new_lift_6418 (data : A.TerminalData B r)
    (p0 : s.P0 ≠ 0) (bn : D.gj 1 ≠ 0) (qn : q ≠ 0)
    (p2 : p ^ 2 = (D.gj 2 * D.gj 0).derivative)
    (q2 : q ^ 2 = (D.gj 2 * D.gj 1).derivative) (r2 : r ^ 2 = (D.gj 1 * D.gj 0).derivative)
    (Tn : T ≠ 0) (norm : (D.f1.map planeMap).eval (planeValue s) / planeMap (D.gj 2) =
      (planeMap Ndom) ^ 3 * R ^ 4 + (planeMap Ndom) ^ 4 * T ^ 4)
    (width : D.W_F + 1 - 5 * wY + 2 * (D.n0 + D.n1) < 433774)
    (cap : ∀ i, D.k i ≤ 3)
    (primitive : ∀ i, D.f0.map (evalRingHom (BinaryIRSProfile.domain i)) ≠ 0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i)) ≠ 0)
    (j : ℕ) (level : 5 ≤ j) (J e : K[X]) (Jn : J ≠ 0)
    (gPow : A.secondG B = J ^ (2 ^ j)) (dPow : B.den = e ^ (2 ^ j))
    (C₄ : G) (cPow : C₄ ^ 4 = ext (A.terminalV B) * ext data.S * ext (A.terminalY B))
    (positive : 0 < 15 * spatialDegree (planeMap (A.secondG B)) - 8 * spatialDegree R -
      4 * spatialDegree (nativeDeterminantValue p q r) - 40 * spatialDegree (A.terminalD B) -
      8 * spatialDegree (A.terminalY B) + 4 * (10 * (D.n3 : ℤ) - 6 * (D.n1 : ℤ) - 8 * (D.n0 : ℤ))) :
    ∃ root : G, terminalNormalizedV A B j e C₄ = root ^ (2 ^ (j - 4)) := by
  apply native_terminal_log_lift_gen_6418 data p0 q2 r2 j level J e Jn gPow dPow C₄ cPow
    4 (-2) (-1) (-10) (-2) (terminalLogNewBonus6418 D) _ _ (terminalTransportLogTightSites D)
    (terminalLogNewBonus6418_zero D) (10 * (D.n3 : ℤ) - 6 * (D.n1 : ℤ) - 8 * (D.n0 : ℤ))
    (terminalLogNewBonus6418_sum D cap) (by linarith only [positive])
  · intro x pos _ _
    obtain ⟨kind, site⟩ := exists_terminalSiteAt D cap x
    obtain ⟨m, pr, h3det⟩ := data.point_rows_with_credit p0 bn qn p2 q2 r2 Tn norm width cap primitive x site
    have root32 : (data.pointNumbers x m).secondNumerator % 32 = 0 := by
      have d := terminal_power_multiple j 5 level J Jn x
      change ord x (ext (planeMap (A.secondG B))) % 32 = 0; rwa [← gPow] at d
    obtain ⟨e1, e2⟩ := terminalLogError_orders data x
    have e1' : ord x (ext (terminalLogErrA data)) = (data.pointNumbers x m).logFirst := by
      rw [e1]; unfold TerminalPointNumbers.logFirst NativeAlphaData.TerminalData.pointNumbers
      change _ = ord x (ext (planeMap B.den)) + ord x (ext (planeMap (D.gj 2))) +
        ord x (ext data.S) + 2 * (ord x (ext (planeMap (A.secondG B))) -
        3 * ord x (ext (A.terminalD B))) - 2 * ord x (ext (A.terminalV B)) - ord x (ext (A.terminalY B))
      ring
    have e2' : ord x (ext (terminalLogErrB A B)) = (data.pointNumbers x m).logSecond := e2
    have hb := pr.logNew6418_near_6418 root32 pos h3det
    rw [site_logNewBonus6418 site] at hb
    rw [e1', e2']
    change 4 * (data.pointNumbers x m).secondNumerator + (-2) * (data.pointNumbers x m).firstDirection +
      (-1) * (data.pointNumbers x m).determinant + (-10) * (data.pointNumbers x m).terminalDenominator +
      (-2) * (data.pointNumbers x m).finalSource + terminalLogNewBonus6418 D x ≤ _
    linarith only [hb]
  · intro x zero
    obtain ⟨kind, site⟩ := exists_terminalSiteAt D cap x
    obtain ⟨m, pr, h3det⟩ := data.point_rows_with_credit p0 bn qn p2 q2 r2 Tn norm width cap primitive x site
    have hb := pr.logNew6418_away_6418 zero h3det
    rw [site_logNewBonus6418 site] at hb
    change (-2) * (data.pointNumbers x m).firstDirection + (-1) * (data.pointNumbers x m).determinant +
      (-10) * (data.pointNumbers x m).terminalDenominator + (-2) * (data.pointNumbers x m).finalSource +
      terminalLogNewBonus6418 D x + 2 * |(data.pointNumbers x m).logSigma| ≤ 0
    have hz : (data.pointNumbers x m).secondNumerator = 0 := zero
    linarith only [hb, hz]

theorem native_terminal_log_nat_lift_6418 (data : A.TerminalData B r)
    (p0 : s.P0 ≠ 0) (bn : D.gj 1 ≠ 0) (qn : q ≠ 0)
    (p2 : p ^ 2 = (D.gj 2 * D.gj 0).derivative)
    (q2 : q ^ 2 = (D.gj 2 * D.gj 1).derivative) (r2 : r ^ 2 = (D.gj 1 * D.gj 0).derivative)
    (Tn : T ≠ 0) (norm : (D.f1.map planeMap).eval (planeValue s) / planeMap (D.gj 2) =
      (planeMap Ndom) ^ 3 * R ^ 4 + (planeMap Ndom) ^ 4 * T ^ 4)
    (width : D.W_F + 1 - 5 * wY + 2 * (D.n0 + D.n1) < 433774)
    (cap : ∀ i, D.k i ≤ 3)
    (primitive : ∀ i, D.f0.map (evalRingHom (BinaryIRSProfile.domain i)) ≠ 0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i)) ≠ 0)
    (j : ℕ) (level : 5 ≤ j) (J e : K[X]) (Jn : J ≠ 0)
    (gPow : A.secondG B = J ^ (2 ^ j)) (dPow : B.den = e ^ (2 ^ j))
    (C₄ : G) (cPow : C₄ ^ 4 = ext (A.terminalV B) * ext data.S * ext (A.terminalY B))
    (positive : 0 < 27 * spatialDegree (planeMap (A.secondG B)) - 20 * spatialDegree R -
      12 * spatialDegree (nativeDeterminantValue p q r) - 56 * spatialDegree (A.terminalD B) -
      28 * spatialDegree (A.terminalY B) + 4 * (25 * (D.n3 : ℤ) - 11 * (D.n1 : ℤ) - 12 * (D.n0 : ℤ))) :
    ∃ root : G, terminalNormalizedV A B j e C₄ = root ^ (2 ^ (j - 4)) := by
  apply native_terminal_log_lift_gen_6418 data p0 q2 r2 j level J e Jn gPow dPow C₄ cPow
    7 (-5) (-3) (-14) (-7) (terminalLogNatBonus6418 D) _ _ (terminalTransportLogTightSites D)
    (terminalLogNatBonus6418_zero D) (25 * (D.n3 : ℤ) - 11 * (D.n1 : ℤ) - 12 * (D.n0 : ℤ))
    (terminalLogNatBonus6418_sum D cap) (by linarith only [positive])
  · intro x pos _ _
    obtain ⟨kind, site⟩ := exists_terminalSiteAt D cap x
    obtain ⟨m, pr⟩ := data.point_rows p0 bn qn p2 q2 r2 Tn norm width cap primitive x site
    have root32 : (data.pointNumbers x m).secondNumerator % 32 = 0 := by
      have d := terminal_power_multiple j 5 level J Jn x
      change ord x (ext (planeMap (A.secondG B))) % 32 = 0; rwa [← gPow] at d
    obtain ⟨e1, e2⟩ := terminalLogError_orders data x
    have e1' : ord x (ext (terminalLogErrA data)) = (data.pointNumbers x m).logFirst := by
      rw [e1]; unfold TerminalPointNumbers.logFirst NativeAlphaData.TerminalData.pointNumbers
      change _ = ord x (ext (planeMap B.den)) + ord x (ext (planeMap (D.gj 2))) +
        ord x (ext data.S) + 2 * (ord x (ext (planeMap (A.secondG B))) -
        3 * ord x (ext (A.terminalD B))) - 2 * ord x (ext (A.terminalV B)) - ord x (ext (A.terminalY B))
      ring
    have e2' : ord x (ext (terminalLogErrB A B)) = (data.pointNumbers x m).logSecond := e2
    have hb := pr.logNat6418_near_6418 root32 pos
    rw [site_logNatBonus6418 site] at hb
    rw [e1', e2']
    change 7 * (data.pointNumbers x m).secondNumerator + (-5) * (data.pointNumbers x m).firstDirection +
      (-3) * (data.pointNumbers x m).determinant + (-14) * (data.pointNumbers x m).terminalDenominator +
      (-7) * (data.pointNumbers x m).finalSource + terminalLogNatBonus6418 D x ≤ _
    linarith only [hb]
  · intro x zero
    obtain ⟨kind, site⟩ := exists_terminalSiteAt D cap x
    obtain ⟨m, pr⟩ := data.point_rows p0 bn qn p2 q2 r2 Tn norm width cap primitive x site
    have hb := pr.logNat6418_away_6418 zero
    rw [site_logNatBonus6418 site] at hb
    change (-5) * (data.pointNumbers x m).firstDirection + (-3) * (data.pointNumbers x m).determinant +
      (-14) * (data.pointNumbers x m).terminalDenominator + (-7) * (data.pointNumbers x m).finalSource +
      terminalLogNatBonus6418 D x + 2 * |(data.pointNumbers x m).logSigma| ≤ 0
    have hz : (data.pointNumbers x m).secondNumerator = 0 := zero
    linarith only [hb, hz]


end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table
