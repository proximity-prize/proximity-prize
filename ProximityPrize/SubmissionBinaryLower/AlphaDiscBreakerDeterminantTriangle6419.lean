import ProximityPrize.SubmissionBinaryLower.NativeAlphaDerivativeCap6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalLossTight6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalFourthErrorOrders6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalNormalized6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalPowerOrders6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalTransportBonuses6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalCoreOrders6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalGlobalSums6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalPointNative6407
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

/-! ### Part 1: Self-Contained Line-100 Tight Derivative Cap -/

namespace NativeAlphaData

variable {D : KerD45Data} {s : KerD45Syzygy D} {p q : K[X]} {R T : E}

theorem second_ratio_derivative_cap_tight_det_6419 (A : NativeAlphaData s p q R T)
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

theorem second_ratio_even_root_cap_tight_det_6419 (A : NativeAlphaData s p q R T)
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
  have w := A.second_ratio_derivative_cap_tight_det_6419 B j a e gd ed
  have q :
      4 * ((2 ^ j : ℕ) : ℤ) * ((a * e).derivative.natDegree : ℤ) ≤
        4 * (B.den.natDegree : ℤ) + (alphaY (C A.eta) B.num B.den).natDegree := by
    exact_mod_cast (show 4 * (2 ^ j) * (a * e).derivative.natDegree ≤
        4 * B.den.natDegree + (alphaY (C A.eta) B.num B.den).natDegree by
      rwa [Nat.mul_assoc])
  exact (mul_le_mul_of_nonneg_left h (by positivity)).trans q

end NativeAlphaData

/-! ### Part 2: Strict-Ultrametric & Parity-Sharp Log Rules for `S` and `T` -/

theorem terminal_log_near_even_det_6419 {F : Type*} [Field F] [CharP F 2] [PerfectRing F 2]
    (x : F) {B : FractionRing F[X]} (Bn : B ≠ 0) (dB : rationalDerivative B ≠ 0)
    (ne : B + 1 ≠ 0) (unit : ord x B = 0) :
    ord x (B + 1) - ord x (B + 1) % 2 ≤ ord x (rationalDerivative B / B) := by
  have d : rationalDerivative (B + 1) = rationalDerivative B := by
    rw [rationalDerivative_add, ← map_one (algebraMap F[X] (FractionRing F[X])),
      rationalDerivative_algebraMap, derivative_one, map_zero, add_zero]
  rw [ord_div x dB Bn, unit, sub_zero, ← d]
  have lo := rational_derivative_lower_order x ne (d.symm ▸ dB)
  omega

/-- All local log-derivative facts needed for `finding-2.md` §1–§3 (`S` case). -/
structure TerminalLogFactsS (H az lam LF LS zd b : ℤ) : Prop where
  haz16 : 16 * az = b * H
  hlam_lo : -H ≤ lam
  hlam_even : b % 2 = 0 → 0 ≤ lam
  hlam_abs : -4 * (4 * az - zd) ≤ lam ∨ 4 * (4 * az - zd) ≤ lam
  hpos_unit : 0 < LF → 0 < LS → b = 0 ∧ 0 ≤ lam
  hnear4 : 3 * H < 4 * LF → 3 * H < 4 * LS → 4 * H ≤ lam

theorem terminal_log_facts_S_6419 {F : Type*} [Field F] [CharP F 2] [PerfectRing F 2]
    (x : F) (j : ℕ) (level : 4 ≤ j) (u root errA errB : FractionRing F[X])
    (rn : root ≠ 0) (dr : rationalDerivative root ≠ 0)
    (uPow : u = root ^ (2 ^ (j - 4)))
    (id : (u + 1) ^ 4 = errA + errB) (an : errA ≠ 0) (bn : errB ≠ 0)
    (zd : ℤ) (zdDiv : ((2 ^ j : ℕ) : ℤ) ∣ zd) :
    TerminalLogFactsS ((2 ^ j : ℕ) : ℤ) (ord x u)
      (((2 ^ j : ℕ) : ℤ) * ord x (rationalDerivative root / root))
      (ord x errA) (ord x errB) zd (ord x root) := by
  set H : ℤ := ((2 ^ j : ℕ) : ℤ)
  set Ival : ℤ := ((2 ^ (j - 4) : ℕ) : ℤ)
  set b : ℤ := ord x root
  set az : ℤ := ord x u
  set ell : ℤ := ord x (rationalDerivative root / root)
  set lam : ℤ := H * ell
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
  have haz : az = Ival * b := by
    change ord x u = Ival * ord x root
    rw [uPow, ord_pow x rn]
  have haz16 : 16 * az = b * H := by rw [haz, hHI]; ring
  have hlow : -(b % 2) ≤ ell := terminal_log_lower x rn dr
  have hlam_lo : -H ≤ lam := by
    have h1 : -1 ≤ ell := by omega
    have hm := mul_le_mul_of_nonneg_left h1 hH_pos.le
    change H * (-1) ≤ lam at hm
    linarith only [hm]
  have hlam_even : b % 2 = 0 → 0 ≤ lam := by
    intro hev
    have h0 : 0 ≤ ell := by omega
    exact mul_nonneg hH_pos.le h0
  have hlam_abs : -4 * (4 * az - zd) ≤ lam ∨ 4 * (4 * az - zd) ≤ lam := by
    rcases Int.emod_two_eq_zero_or_one b with hev | hodd
    · have h0 := hlam_even hev
      rcases le_total 0 (4 * az - zd) with hle | hle
      · left; linarith only [h0, hle]
      · right; linarith only [h0, hle]
    · obtain ⟨kz, hzd⟩ := zdDiv
      have hdiff : 4 * (4 * az - zd) = (b - 4 * kz) * H := by rw [hzd]; linarith only [haz16]
      have hsign : 1 ≤ b - 4 * kz ∨ b - 4 * kz ≤ -1 := by omega
      rcases hsign with hp | hn
      · left; nlinarith only [hdiff, hp, hH_pos, hlam_lo]
      · right; nlinarith only [hdiff, hn, hH_pos, hlam_lo]
  have ult_pos : 0 < b → LF ≤ 0 ∨ LS ≤ 0 := by
    intro hbpos
    have haz_pos : 0 < az := by rw [haz]; exact mul_pos hI_pos hbpos
    have hlt : ord x (1 : FractionRing F[X]) < ord x u := by rw [ord_one]; exact haz_pos
    obtain ⟨h1u_ne, h1u_ord⟩ := ord_add_of_lt x one_ne_zero un hlt
    have u1n : u + 1 ≠ 0 := by rwa [add_comm]
    have u1ord : ord x (u + 1) = 0 := by rw [add_comm, h1u_ord, ord_one]
    have sum_ne : errA + errB ≠ 0 := by rw [← id]; exact pow_ne_zero 4 u1n
    have htri := min_le_ord_add x an bn sum_ne
    rw [← id, ord_pow x u1n, u1ord, mul_zero] at htri
    change min LF LS ≤ 0 at htri
    rcases le_total LF LS with hle | hle
    · left; rwa [min_eq_left hle] at htri
    · right; rwa [min_eq_right hle] at htri
  have ult_neg : b < 0 → LF ≤ 4 * az ∨ LS ≤ 4 * az := by
    intro hbneg
    have haz_neg : az < 0 := by rw [haz]; nlinarith only [hI_pos, hbneg]
    have hlt : ord x u < ord x (1 : FractionRing F[X]) := by rw [ord_one]; exact haz_neg
    obtain ⟨hu1_ne, hu1_ord⟩ := ord_add_of_lt x un one_ne_zero hlt
    have sum_ne : errA + errB ≠ 0 := by rw [← id]; exact pow_ne_zero 4 hu1_ne
    have htri := min_le_ord_add x an bn sum_ne
    rw [← id, ord_pow x hu1_ne, hu1_ord] at htri
    change min LF LS ≤ 4 * az at htri
    rcases le_total LF LS with hle | hle
    · left; rwa [min_eq_left hle] at htri
    · right; rwa [min_eq_right hle] at htri
  have hpos_unit : 0 < LF → 0 < LS → b = 0 ∧ 0 ≤ lam := by
    intro hLF hLS
    have hb0 : b = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hbneg | hbpos
      · have haz_neg : az < 0 := by rw [haz]; nlinarith only [hI_pos, hbneg]
        rcases ult_neg hbneg with h | h <;> omega
      · rcases ult_pos hbpos with h | h <;> omega
    exact ⟨hb0, hlam_even (by rw [hb0]; decide)⟩
  have hnear4 : 3 * H < 4 * LF → 3 * H < 4 * LS → 4 * H ≤ lam := by
    intro hLF3 hLS3
    have hLF0 : 0 < LF := by omega
    have hLS0 : 0 < LS := by omega
    have hb0 : b = 0 := (hpos_unit hLF0 hLS0).1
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
    have h3H : 3 * H < 4 * min LF LS := by
      rcases le_total LF LS with hle | hle
      · rwa [min_eq_left hle]
      · rwa [min_eq_right hle]
    have hd4 : 4 ≤ d := by
      by_contra hlt
      have hd3 : d ≤ 3 := by omega
      have hmul : H * d ≤ 3 * H := by nlinarith only [hd3, hH_pos]
      omega
    have hnear : d - d % 2 ≤ ell := terminal_log_near_even_det_6419 x rn dr r1n hb0
    have hell4 : 4 ≤ ell := by omega
    change 4 * H ≤ H * ell
    nlinarith only [hell4, hH_pos]
  exact ⟨haz16, hlam_lo, hlam_even, hlam_abs, hpos_unit, hnear4⟩

theorem terminal_log_facts_T_6419 (j : ℕ) (level : 4 ≤ j) (az zw : ℤ)
    (p : az = ((2 ^ (j - 3) : ℕ) : ℤ) * zw) :
    ∃ b : ℤ, 16 * az = b * ((2 ^ j : ℕ) : ℤ) ∧ b % 2 = 0 := by
  refine ⟨2 * zw, ?_, by omega⟩
  have e : (2 : ℕ) ^ j = 8 * 2 ^ (j - 3) := by
    rw [← show (2 : ℕ) ^ 3 = 8 by decide, ← pow_add, Nat.add_sub_of_le (by omega)]
  have w : ((2 ^ j : ℕ) : ℤ) = 8 * ((2 ^ (j - 3) : ℕ) : ℤ) := by exact_mod_cast e
  rw [p, w]
  ring

/-! ### Part 3: Local Determinant-Triangle Proofs (`S` and `T`) on `TerminalPointRows` -/

private theorem pow2_j4_cases (j : ℕ) (level : 4 ≤ j) :
    let H : ℤ := ((2 ^ j : ℕ) : ℤ)
    16 ≤ H ∧ 2 ∣ H ∧ (H = 16 ∨ H = 32 ∨ 64 ≤ H) := by
  have hj : j = 4 ∨ j = 5 ∨ 6 ≤ j := by omega
  rcases hj with rfl | rfl | h6
  · exact ⟨by decide, ⟨8, by decide⟩, Or.inl rfl⟩
  · exact ⟨by decide, ⟨16, by decide⟩, Or.inr (Or.inl rfl)⟩
  · have h64 : (64 : ℕ) ≤ 2 ^ j := by
      calc (64 : ℕ) = 2 ^ 6 := by decide
        _ ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) h6
    have hd : (2 : ℕ) ∣ 2 ^ j := dvd_pow_self 2 (by omega)
    exact ⟨by exact_mod_cast (by omega : 16 ≤ 2 ^ j), by exact_mod_cast hd,
      Or.inr (Or.inr (by exact_mod_cast h64))⟩

/-- Shared structural consequences of `TerminalPointRows` for the hard side (`G > 0, C < G, w > r`). -/
private theorem hard_side_bounds {k : TerminalSiteKind} {n : TerminalPointNumbers}
    (pr : TerminalPointRows k n) (hGpos : 0 < n.secondNumerator)
    (hCG : n.crossPolynomial < n.secondNumerator)
    (hwr : 2 * n.terminalDenominator + n.finalSource < n.secondNumerator - n.firstDirection) :
    let r := 2 * n.terminalDenominator + n.finalSource
    let w := n.secondNumerator - n.firstDirection
    let δ := k.lowAllowance
    let v := k.threeCredit
    n.secondDenominator = 0 ∧
    n.firstNumerator = n.crossPolynomial ∧
    n.wronskianOrder = r ∧
    w = 2 * n.secondNumerator + n.leading - r ∧
    n.effectivePole = w - δ ∧
    w ≤ 2 * r + δ - 4 * v ∧
    w - 3 * δ ≤ 2 * n.determinantRoot ∧
    5 * w ≤ 4 * n.secondNumerator + 4 * r - 2 * n.finalSource + 5 * δ + 2 ∧
    2 * n.secondNumerator + n.leading - δ + 4 * v ≤ 3 * r := by
  dsimp only
  set r := 2 * n.terminalDenominator + n.finalSource
  set w := n.secondNumerator - n.firstDirection
  set δ := k.lowAllowance
  set v := k.threeCredit
  have hz0 : n.secondDenominator = 0 := pr.coprime_second.resolve_left (by omega)
  have hr_eq : r = n.firstCoefficient + 2 * n.crossPolynomial := by
    have := pr.D_eq; have := pr.second_factor; omega
  have huC : n.firstNumerator = n.crossPolynomial := by
    have h1 := pr.cross_low; have h2 := pr.cross_upper_first
    have hfd := pr.first_denominator_nonneg
    omega
  have hθ : n.wronskianOrder = r := by
    have := pr.wronskian; omega
  have hr0 : 0 ≤ r := by
    have := pr.effective_pole_nonneg; have := pr.effective_pole_cap; omega
  have hF : n.shiftedRoot = r - w := by
    have := pr.w_eq; have := pr.phi_eq; omega
  have hP : n.polarOrder = n.leading + 2 * n.secondNumerator - 2 * w := by
    have := pr.polar_eq; omega
  have hloss : n.shiftedLoss = 2 * w - r := by
    have := pr.loss; have := pr.phi_eq; omega
  have hδ_cases : (δ = 0 ∧ k.isNode = 0) ∨ (δ = 0 ∧ k.isNode = 1) ∨ (δ = 1 ∧ k.isNode = 1) := by
    cases k <;> simp [δ, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode]
  have hm_pos : 0 < n.effectivePole := by
    by_contra hm0
    have hmeq : n.effectivePole = 0 := by have := pr.effective_pole_nonneg; omega
    have hsc := pr.shift_cap
    rw [hmeq, hθ, hloss] at hsc
    have hmax : max 0 (2 * 0 - r) = 0 := max_eq_left (by omega)
    rw [hmax] at hsc
    rcases hδ_cases with ⟨hδ0, _⟩ | ⟨hδ0, _⟩ | ⟨hδ1, hnode⟩
    · omega
    · omega
    · have he1 : n.finalSource = 1 := by
        have := pr.originY1 hnode
        rw [if_pos hGpos] at this
        exact this
      omega
  have hhp : 1 ≤ n.halfPole := by
    unfold TerminalPointNumbers.halfPole; omega
  have hK0 : 0 ≤ n.determinantRoot := by
    have := pr.determinant_lower; have := pr.det_eq
    rcases hδ_cases with ⟨hδ0, _⟩ | ⟨hδ0, _⟩ | ⟨hδ1, _⟩ <;> omega
  have hPF : n.polarOrder = n.shiftedRoot := by
    have ht1 := pr.polar_triangle; have ht2 := pr.root_triangle; have ht3 := pr.shift_triangle
    omega
  have hw_eq : w = 2 * n.secondNumerator + n.leading - r := by omega
  have hpe_cond : n.halfPole > n.wronskianOrder - n.effectivePole := by
    by_contra hle
    have hpl := pr.polar_lower
    have hmin : min n.halfPole (n.wronskianOrder - n.effectivePole) = n.halfPole :=
      min_eq_left (by omega)
    rw [hmin] at hpl
    rcases hδ_cases with ⟨hδ0, _⟩ | ⟨hδ0, _⟩ | ⟨hδ1, _⟩ <;> omega
  have hpe := pr.polar_exact hpe_cond
  have hm_eq : n.effectivePole = w - δ := by omega
  have hm_cap : n.effectivePole + 4 * v ≤ 2 * n.wronskianOrder := by
    cases k with
    | three => exact pr.three_effective_pole_cap rfl
    | _ => simp [v, TerminalSiteKind.threeCredit]; exact pr.effective_pole_cap
  have hw_ub : w ≤ 2 * r + δ - 4 * v := by omega
  have h2K : w - 3 * δ ≤ 2 * n.determinantRoot := by
    have := pr.determinant_lower; have := pr.det_eq
    unfold TerminalPointNumbers.halfPole at *; omega
  have h5w : 5 * w ≤ 4 * n.secondNumerator + 4 * r - 2 * n.finalSource + 5 * δ + 2 := by
    have hmp := pr.middle_plane
    have hcf := pr.cross_formula
    have hsf := pr.second_factor
    have hmid := pr.middle_lower
    have hv0 : 0 ≤ v := by cases k <;> simp [v, TerminalSiteKind.threeCredit]
    have hpb : 4 * n.middlePayment k.lowAllowance ≤ 2 * r - w + δ + 2 := by
      unfold TerminalPointNumbers.middlePayment TerminalPointNumbers.halfPole
      have h2hp : n.effectivePole ≤ 2 * ((n.effectivePole + 1) / 2) := by omega
      set rem := n.wronskianOrder - (n.effectivePole + 1) / 2 - n.middle - k.lowAllowance
      rcases le_total rem 0 with hle | hle
      · rw [max_eq_left hle]; omega
      · rw [max_eq_right hle]; omega
    omega
  have h3r : 2 * n.secondNumerator + n.leading - δ + 4 * v ≤ 3 * r := by omega
  exact ⟨hz0, huC, hθ, hw_eq, hm_eq, hw_ub, h2K, h5w, h3r⟩

/-- Local `G = 0` structural facts for `finding-2.md` §1. -/
private theorem zero_G_bounds {k : TerminalSiteKind} {n : TerminalPointNumbers}
    (pr : TerminalPointRows k n) (hG0 : n.secondNumerator = 0) :
    let r := 2 * n.terminalDenominator + n.finalSource
    let w := n.secondNumerator - n.firstDirection
    let δ := k.lowAllowance
    let v := k.threeCredit
    0 ≤ n.firstCoefficient ∧
    n.finalSource ≤ r ∧
    w ≤ r + 1 ∧
    (δ = 1 → n.finalSource = 0) ∧
    (v = 1 → n.finalSource = 0 ∧ 2 ≤ r ∧ w ≤ 0 ∧ 4 ≤ 2 * n.determinantRoot - w) ∧
    (δ = 0 → w = r + 1 → n.finalSource = 0 ∧ 2 ≤ r ∧ r + 1 ≤ 2 * n.determinantRoot) := by
  dsimp only
  set r := 2 * n.terminalDenominator + n.finalSource
  set w := n.secondNumerator - n.firstDirection
  set δ := k.lowAllowance
  set v := k.threeCredit
  have hr_eq : r = n.firstCoefficient + 2 * n.crossPolynomial := by
    have := pr.D_eq; have := pr.second_factor; omega
  have hδ_node : δ = 1 → k.isNode = 1 := by
    cases k <;> simp [δ, TerminalSiteKind.lowAllowance, TerminalSiteKind.isNode]
  have hδ1_e0 : δ = 1 → n.finalSource = 0 := by
    intro hδ1
    have := pr.originY1 (hδ_node hδ1)
    rw [hG0] at this; simpa using this
  have ho0 : 0 ≤ n.firstCoefficient := by
    have hsf := pr.second_factor; have hsl := pr.source_lower
    cases k with
    | one => have := hδ1_e0 rfl; simp [TerminalSiteKind.lowAllowance] at hsl; omega
    | zero => have := hδ1_e0 rfl; simp [TerminalSiteKind.lowAllowance] at hsl; omega
    | _ => simp [TerminalSiteKind.lowAllowance] at hsl; omega
  have he_le_r : n.finalSource ≤ r := by
    have hsf := pr.second_factor; have hC := pr.cross_polynomial_nonneg
    have hDeq := pr.D_eq; have he := pr.second_source_simple
    omega
  have hδ01 : δ = 0 ∨ δ = 1 := by cases k <;> simp [δ, TerminalSiteKind.lowAllowance]
  have hK_lo : -δ ≤ n.determinantRoot := by
    have := pr.determinant_lower; have := pr.det_eq; have := pr.effective_pole_nonneg
    unfold TerminalPointNumbers.halfPole at *
    cases k <;> simp [δ, TerminalSiteKind.lowAllowance] at * <;> omega
  have hP_eq : n.polarOrder = n.leading - 2 * w := by have := pr.polar_eq; omega
  have hF_eq : n.shiftedRoot = n.firstCoefficient + n.firstNumerator + n.crossPolynomial - w := by
    have := pr.w_eq; have := pr.phi_eq; omega
  have ha_ub : n.leading ≤ 2 * n.firstCoefficient + n.initialSource + δ := by
    have := pr.first_factor; have := pr.middle_lower; omega
  have hynode : k.isNode = 1 → n.initialSource ≤ n.firstNumerator := by
    intro hn; have ho := pr.originY hn; have hu := pr.first_numerator_nonneg
    split_ifs at ho <;> omega
  have hw_ub : w ≤ r + 1 := by
    by_contra hbig
    have hP_lt : n.polarOrder < -δ := by
      have hy := pr.first_source_simple; have hC := pr.cross_polynomial_nonneg; omega
    have hFP : n.shiftedRoot = n.polarOrder := by
      have ht1 := pr.polar_triangle; have ht2 := pr.root_triangle; have ht3 := pr.shift_triangle
      omega
    have hu := pr.first_numerator_nonneg; have hC := pr.cross_polynomial_nonneg
    have hy := pr.first_source_simple
    cases k with
    | exterior => simp [δ, TerminalSiteKind.lowAllowance] at *; omega
    | _ => have := hynode rfl; simp [δ, TerminalSiteKind.lowAllowance] at *; omega
  have hv1 : v = 1 → n.finalSource = 0 ∧ 2 ≤ r ∧ w ≤ 0 ∧ 4 ≤ 2 * n.determinantRoot - w := by
    intro hv
    cases k with
    | three =>
      have he0 : n.finalSource = 0 := by have := pr.originY1 rfl; rw [hG0] at this; simpa using this
      have ha1 : n.leading = 1 := pr.three_leading rfl
      have hh2 : 2 ≤ n.middle := pr.three_middle rfl
      have hff := pr.first_factor; have hsf := pr.second_factor; have hy := pr.first_source_simple
      have hC := pr.cross_polynomial_nonneg; have hu := pr.first_numerator_nonneg
      have ho2 : 2 ≤ n.firstCoefficient := by omega
      have hr2 : 2 ≤ r := by omega
      have h2Kw : 4 ≤ 2 * n.determinantRoot - w := by
        have hres := pr.three_resultant rfl; have hSeq := pr.S_eq; have hdeq := pr.det_eq; omega
      have hw0 : w ≤ 0 := by
        by_contra hwp
        have hP_neg : n.polarOrder < 0 := by omega
        have hK_nn : 0 ≤ n.determinantRoot := by simpa [δ, TerminalSiteKind.lowAllowance] using hK_lo
        have hFP : n.shiftedRoot = n.polarOrder := by
          have ht1 := pr.polar_triangle; have ht2 := pr.root_triangle; have ht3 := pr.shift_triangle
          omega
        omega
      exact ⟨he0, hr2, hw0, h2Kw⟩
    | _ => simp [v, TerminalSiteKind.threeCredit] at hv
  have hδ0_wr1 : δ = 0 → w = r + 1 → n.finalSource = 0 ∧ 2 ≤ r ∧ r + 1 ≤ 2 * n.determinantRoot := by
    intro hδ0 hwr1
    have hK_nn : 0 ≤ n.determinantRoot := by omega
    have hy := pr.first_source_simple; have hC := pr.cross_polynomial_nonneg
    have hu := pr.first_numerator_nonneg; have hff := pr.first_factor; have hmid := pr.middle_lower
    have hP_neg : n.polarOrder < 0 := by omega
    have hFP : n.shiftedRoot = n.polarOrder := by
      have ht1 := pr.polar_triangle; have ht2 := pr.root_triangle; have ht3 := pr.shift_triangle
      omega
    have hC0 : n.crossPolynomial = 0 := by omega
    have hu0 : n.firstNumerator = 0 := by omega
    have hh0 : n.middle = 0 := by omega
    have hy1 : n.initialSource = 1 := by omega
    have hext : k.isNode = 0 := by
      cases k with
      | exterior => rfl
      | _ => have := hynode rfl; omega
    have hθr : n.wronskianOrder = r := by have := pr.wronskian; omega
    have ha_eq : n.leading = 2 * r + 1 := by omega
    have hP_m1 : n.polarOrder = -1 := by omega
    have hpe_cond : n.halfPole > n.wronskianOrder - n.effectivePole := by
      by_contra hle
      have hpl := pr.polar_lower
      have hmin : min n.halfPole (n.wronskianOrder - n.effectivePole) = n.halfPole := min_eq_left (by omega)
      rw [hmin] at hpl
      have hm0 := pr.effective_pole_nonneg
      unfold TerminalPointNumbers.halfPole at hpl
      omega
    have hpe := pr.polar_exact hpe_cond
    have hm_eq : n.effectivePole = r + 1 := by omega
    have hm_pos : 0 < n.effectivePole := by omega
    have he0 : n.finalSource = 0 := by
      by_contra hne
      have he1 : n.finalSource = 1 := by have := pr.second_source_simple; omega
      have hqf := pr.quartic_first hm_pos
      have hδ0' : k.lowAllowance = 0 := hδ0
      rw [hext, hδ0', hh0, he1, hG0, ha_eq, hm_eq] at hqf
      omega
    have hr2 : 2 ≤ r := by
      have hcap := pr.effective_pole_cap
      omega
    have h2K : r + 1 ≤ 2 * n.determinantRoot := by
      have := pr.determinant_lower; have := pr.det_eq
      unfold TerminalPointNumbers.halfPole at *; omega
    exact ⟨he0, hr2, h2K⟩
  exact ⟨ho0, he_le_r, hw_ub, hδ1_e0, hv1, hδ0_wr1⟩

/-- Local `S` inequality (`finding-2.md` §1–§3, `×20` integer form) for `root' ≠ 0`. -/
theorem TerminalPointRows.detTriangleS6419 {k : TerminalSiteKind} {n : TerminalPointNumbers}
    (pr : TerminalPointRows k n)
    (j : ℕ) (level : 4 ≤ j) (az chg lam b : ℤ)
    (hratio : 4 * az = n.secondDenominator + 4 * n.terminalDenominator +
      3 * n.terminalVOrder - n.resultantDirection - n.finalSource)
    (hG_cases : n.secondNumerator = 0 ∨ n.secondNumerator = ((2 ^ j : ℕ) : ℤ) ∨
      2 * ((2 ^ j : ℕ) : ℤ) ≤ n.secondNumerator)
    (hchg0 : 0 ≤ chg) (hchgLo : n.secondNumerator - ((2 ^ j : ℕ) : ℤ) ≤ chg)
    (hlog : TerminalLogFactsS ((2 ^ j : ℕ) : ℤ) az lam n.logFirst n.logSecond n.secondDenominator b) :
    600 * k.threeCredit - 680 * k.lowAllowance ≤
      40 * n.determinant + 882 * n.terminalDenominator + 241 * n.finalSource +
        80 * chg + 20 * lam - 280 * n.secondNumerator + 200 * n.firstDirection := by
  set H : ℤ := ((2 ^ j : ℕ) : ℤ)
  obtain ⟨hH16, hH2, hHsplit⟩ := pow2_j4_cases j level
  set r := 2 * n.terminalDenominator + n.finalSource
  set w := n.secondNumerator - n.firstDirection
  set Kdet := n.determinantRoot
  set δ := k.lowAllowance
  set v := k.threeCredit
  have hdeq : n.determinant = 2 * Kdet := pr.det_eq
  -- Rewrite goal in terms of Kdet, r, w, e, G, chg, lam
  suffices hS : 600 * v - 680 * δ ≤
      80 * Kdet + 441 * r - 200 * n.finalSource + 80 * chg + 20 * lam - 80 * n.secondNumerator - 200 * w by
    omega
  have h4az : 4 * az - n.secondDenominator = Kdet - r + w := by
    have hV := pr.V_eq; have hS_eq := pr.S_eq; omega
  have hδ01 : (δ = 0 ∧ v = 0) ∨ (δ = 0 ∧ v = 1) ∨ (δ = 1 ∧ v = 0) := by
    cases k <;> simp [δ, v, TerminalSiteKind.lowAllowance, TerminalSiteKind.threeCredit]
  have he01 : n.finalSource = 0 ∨ n.finalSource = 1 := pr.second_source_simple
  have hK_lo : -δ ≤ Kdet := by
    have := pr.determinant_lower; have := pr.effective_pole_nonneg
    unfold TerminalPointNumbers.halfPole at *
    rcases hδ01 with ⟨hδ0, _⟩ | ⟨hδ0, _⟩ | ⟨hδ1, _⟩ <;> omega
  -- Case 1: G = 0
  rcases hG_cases with hG0 | hGH | hG2H
  · obtain ⟨ho0, he_le_r, hw_ub, hδ1_e0, hv1, hδ0_wr1⟩ := zero_G_bounds pr hG0
    have habs : -4 * (Kdet - r + w) ≤ lam ∨ 4 * (Kdet - r + w) ≤ lam := by
      rw [← h4az]; exact hlog.hlam_abs
    rcases hδ01 with ⟨hδ0, hv0⟩ | ⟨hδ0, hv1'⟩ | ⟨hδ1, hv0⟩
    · by_cases hwr : w ≤ r
      · rcases habs with hA | hB <;> omega
      · have hwr1 : w = r + 1 := by omega
        obtain ⟨he0, hr2, h2K⟩ := hδ0_wr1 hδ0 hwr1
        rcases habs with hA | hB <;> omega
    · obtain ⟨he0, hr2, hw0, h2Kw⟩ := hv1 hv1'
      rcases habs with hA | hB <;> omega
    · have he0 := hδ1_e0 hδ1
      rcases habs with hA | hB <;> omega
  -- Cases 2 & 3: G > 0 (G = H or G ≥ 2H)
  all_goals
    have hGpos : 0 < n.secondNumerator := by omega
    have hz0 : n.secondDenominator = 0 := pr.coprime_second.resolve_left (by omega)
    have hr_eq : r = n.firstCoefficient + 2 * n.crossPolynomial := by
      have := pr.D_eq; have := pr.second_factor; omega
    have hLF_eq : n.logFirst = n.leading + 2 * n.secondNumerator - w - r := by
      unfold TerminalPointNumbers.logFirst
      have hV := pr.V_eq; have hS_eq := pr.S_eq; omega
    have hLS_eq : n.logSecond = n.secondNumerator + n.firstDenominator - n.crossPolynomial := rfl
    have hlam_lo := hlog.hlam_lo
    have h4K : 4 * (Kdet - r + w) = b * H := by
      have := hlog.haz16; omega
    -- Subcase 2a: C ≥ G
    by_cases hCG : n.secondNumerator ≤ n.crossPolynomial
    · have huG : n.secondNumerator ≤ n.firstNumerator := by
        have h2 := pr.cross_upper_first; have hfd := pr.first_denominator_nonneg; omega
      have hw_le_r : w ≤ r := by
        by_contra hbig
        have hP_lt : n.polarOrder < -δ := by
          have := pr.polar_eq; have := pr.first_factor; have := pr.middle_lower
          have hy := pr.first_source_simple; omega
        have hFP : n.shiftedRoot = n.polarOrder := by
          have ht1 := pr.polar_triangle; have ht2 := pr.root_triangle; have ht3 := pr.shift_triangle
          omega
        have := pr.w_eq; have := pr.phi_eq; have := pr.polar_eq
        have := pr.first_factor; have := pr.middle_lower; have hy := pr.first_source_simple
        omega
      have ho_lo := pr.source_lower
      rcases hδ01 with ⟨hδ0, hv0⟩ | ⟨hδ0, hv1'⟩ | ⟨hδ1, hv0⟩ <;> omega
    -- Now C < G:
    · have huC : n.firstNumerator = n.crossPolynomial := by
        have h1 := pr.cross_low; have h2 := pr.cross_upper_first; have hfd := pr.first_denominator_nonneg
        omega
      have hθ : n.wronskianOrder = r := by have := pr.wronskian; omega
      have hr0 : 0 ≤ r := by have := pr.effective_pole_nonneg; have := pr.effective_pole_cap; omega
      -- Subcase 2b: w ≤ r
      by_cases hwr : w ≤ r
      · have hv_extra : v = 1 → 3 ≤ r ∧ 4 ≤ 2 * Kdet - w ∧ n.finalSource = 1 := by
          intro hv1'
          cases k with
          | three =>
            have he1 : n.finalSource = 1 := by
              have := pr.originY1 rfl; rw [if_pos hGpos] at this; exact this
            have ha1 := pr.three_leading rfl
            have hcap := pr.three_effective_pole_cap rfl
            have hm0 := pr.effective_pole_nonneg
            have hres := pr.three_resultant rfl; have hSeq := pr.S_eq
            exact ⟨by omega, by omega, he1⟩
          | _ => simp [v, TerminalSiteKind.threeCredit] at hv1'
        by_cases hrG : n.secondNumerator ≤ r
        · rcases hδ01 with ⟨hδ0, hv0⟩ | ⟨hδ0, hv1'⟩ | ⟨hδ1, hv0⟩ <;> omega
        · by_cases hrHalf : n.secondNumerator ≤ 2 * r
          · have hLFp : 0 < n.logFirst := by have := pr.leading_nonneg; omega
            have hLSp : 0 < n.logSecond := by have := pr.first_denominator_nonneg; omega
            have hlam0 : 0 ≤ lam := (hlog.hpos_unit hLFp hLSp).2
            rcases hδ01 with ⟨hδ0, hv0⟩ | ⟨hδ0, hv1'⟩ | ⟨hδ1, hv0⟩
            · omega
            · obtain ⟨hr3, h2Kw, he1⟩ := hv_extra hv1'
              obtain ⟨hH2k, hH2eq⟩ := hH2
              omega
            · omega
          · -- 2 * r < G
            have ho_lo := pr.source_lower
            have hLF_gt : n.secondNumerator < n.logFirst := by have := pr.leading_nonneg; omega
            have h2LS : 2 * n.secondNumerator - r - δ ≤ 2 * n.logSecond := by
              have := pr.first_denominator_nonneg; omega
            by_cases hnear : 3 * H < 4 * n.logFirst ∧ 3 * H < 4 * n.logSecond
            · have hlam4 : 4 * H ≤ lam := hlog.hnear4 hnear.1 hnear.2
              rcases hδ01 with ⟨hδ0, hv0⟩ | ⟨hδ0, hv1'⟩ | ⟨hδ1, hv0⟩
              · rcases he01 with he0 | he1 <;> omega
              · obtain ⟨hr3, h2Kw, he1⟩ := hv_extra hv1'; omega
              · omega
            · -- Only possible when G = H, δ = 1, 2*r + 2 ≥ H
              have hLFp : 0 < n.logFirst := by omega
              have hLSp : 0 < n.logSecond := by have := pr.first_denominator_nonneg; omega
              have hlam0 : 0 ≤ lam := (hlog.hpos_unit hLFp hLSp).2
              rcases hδ01 with ⟨hδ0, hv0⟩ | ⟨hδ0, hv1'⟩ | ⟨hδ1, hv0⟩ <;> omega
      -- Subcase 3: Hard side (C < G, w > r)
      · obtain ⟨_, _, _, hw_eq, hm_eq, hw_ub, h2K, h5w, h3r⟩ := hard_side_bounds pr hGpos (by omega) (by omega)
        have ha0 := pr.leading_nonneg
        -- If G ≥ 2H:
        by_cases hG2 : 2 * H ≤ n.secondNumerator
        · rcases hδ01 with ⟨hδ0, hv0⟩ | ⟨hδ0, hv1'⟩ | ⟨hδ1, hv0⟩ <;> omega
        · -- Now G = H:
          have hGeH : n.secondNumerator = H := by omega
          by_cases hb6 : 6 ≤ b
          · have h4Klam : 6 * H + 4 * r - 4 * w ≤ 4 * Kdet + lam := by
              by_cases hb6eq : b = 6
              · have hlam0 : 0 ≤ lam := hlog.hlam_even (by rw [hb6eq]; decide)
                rw [hb6eq] at h4K; omega
              · have hb7 : 7 ≤ b := by omega
                have h7H : 7 * H ≤ b * H := by nlinarith only [hb7, hH16]
                omega
            -- 20 * S ≥ 40 * H + 521 * r - 280 * w - 200 * e
            rcases hδ01 with ⟨hδ0, hv0⟩ | ⟨hδ0, hv1'⟩ | ⟨hδ1, hv0⟩ <;> omega
          · -- b ≤ 5:
            have hb5 : b ≤ 5 := by omega
            have h5H : b * H ≤ 5 * H := by nlinarith only [hb5, hH16]
            have h4K_le5 : 4 * (Kdet - r + w) ≤ 5 * H := by omega
            rcases hδ01 with ⟨hδ0, hv0⟩ | ⟨hδ0, hv1'⟩ | ⟨hδ1, hv0⟩
            · -- v = 0, δ = 0:
              by_cases htight : n.finalSource = 1 ∧ n.leading = 0
              · obtain ⟨he1, ha_z⟩ := htight
                -- w = 2H - r is odd (since H even, r = 2X + 1 odd), so 2K ≥ w + 1
                obtain ⟨hH2k, hH2eq⟩ := hH2
                have h2K_odd : w + 1 ≤ 2 * Kdet := by omega
                by_cases hb4 : b ≤ 4
                · have h4H : b * H ≤ 4 * H := by nlinarith only [hb4, hH16]
                  omega
                · have hb5eq : b = 5 := by omega
                  rw [hb5eq] at h4K
                  rcases hHsplit with hH16' | hH32' | hH64' <;> omega
              · rcases he01 with he0 | he1
                · omega
                · have ha1 : 1 ≤ n.leading := by omega
                  omega
            · -- v = 1, δ = 0:
              cases k with
              | three =>
                have ha1 := pr.three_leading rfl
                have hres := pr.three_resultant rfl; have hSeq := pr.S_eq
                have h2Kw : w + 4 ≤ 2 * Kdet := by omega
                by_cases hb4 : b ≤ 4
                · have h4H : b * H ≤ 4 * H := by nlinarith only [hb4, hH16]
                  omega
                · have hb5eq : b = 5 := by omega
                  rw [hb5eq] at h4K
                  omega
              | _ => simp [v, TerminalSiteKind.threeCredit] at hv1'
            · -- v = 0, δ = 1:
              omega

/-- Local `T` inequality (`finding-2.md` §1–§3, `×2` integer form) for `root' = 0`. -/
theorem TerminalPointRows.detTriangleT6419 {k : TerminalSiteKind} {n : TerminalPointNumbers}
    (pr : TerminalPointRows k n)
    (j : ℕ) (level : 4 ≤ j) (az chg : ℤ)
    (hratio : 4 * az = n.secondDenominator + 4 * n.terminalDenominator +
      3 * n.terminalVOrder - n.resultantDirection - n.finalSource)
    (hG_cases : n.secondNumerator = 0 ∨ n.secondNumerator = ((2 ^ j : ℕ) : ℤ) ∨
      2 * ((2 ^ j : ℕ) : ℤ) ≤ n.secondNumerator)
    (hchg0 : 0 ≤ chg) (hchgLo : n.secondNumerator - ((2 ^ j : ℕ) : ℤ) ≤ chg)
    (heven : ∃ b : ℤ, 16 * az = b * ((2 ^ j : ℕ) : ℤ) ∧ b % 2 = 0) :
    44 * k.threeCredit - 60 * k.lowAllowance ≤
      8 * n.determinant + 42 * n.terminalDenominator + 11 * n.finalSource +
        6 * chg - 20 * n.secondNumerator + 20 * n.firstDirection := by
  set H : ℤ := ((2 ^ j : ℕ) : ℤ)
  obtain ⟨hH16, hH2, hHsplit⟩ := pow2_j4_cases j level
  obtain ⟨b, hb16, hbeven⟩ := heven
  set r := 2 * n.terminalDenominator + n.finalSource
  set w := n.secondNumerator - n.firstDirection
  set Kdet := n.determinantRoot
  set δ := k.lowAllowance
  set v := k.threeCredit
  have hdeq : n.determinant = 2 * Kdet := pr.det_eq
  suffices hT : 44 * v - 60 * δ ≤ 16 * Kdet + 21 * r - 10 * n.finalSource + 6 * chg - 20 * w by
    omega
  have h4az : 4 * az - n.secondDenominator = Kdet - r + w := by
    have hV := pr.V_eq; have hS_eq := pr.S_eq; omega
  have hδ01 : (δ = 0 ∧ v = 0) ∨ (δ = 0 ∧ v = 1) ∨ (δ = 1 ∧ v = 0) := by
    cases k <;> simp [δ, v, TerminalSiteKind.lowAllowance, TerminalSiteKind.threeCredit]
  have he01 : n.finalSource = 0 ∨ n.finalSource = 1 := pr.second_source_simple
  have hK_lo : -δ ≤ Kdet := by
    have := pr.determinant_lower; have := pr.effective_pole_nonneg
    unfold TerminalPointNumbers.halfPole at *
    rcases hδ01 with ⟨hδ0, _⟩ | ⟨hδ0, _⟩ | ⟨hδ1, _⟩ <;> omega
  -- Case 1: G = 0
  rcases hG_cases with hG0 | hGH | hG2H
  · obtain ⟨ho0, he_le_r, hw_ub, hδ1_e0, hv1, hδ0_wr1⟩ := zero_G_bounds pr hG0
    rcases hδ01 with ⟨hδ0, hv0⟩ | ⟨hδ0, hv1'⟩ | ⟨hδ1, hv0⟩
    · by_cases hwr : w ≤ r
      · by_cases hK1 : 1 ≤ Kdet
        · omega
        · have hK0 : Kdet = 0 := by omega
          have hm0 : n.effectivePole = 0 := by
            have := pr.determinant_lower; have := pr.effective_pole_nonneg
            unfold TerminalPointNumbers.halfPole at *; omega
          have hθ0 : 0 ≤ n.wronskianOrder := by
            have := pr.wronskian; have := pr.first_numerator_nonneg; omega
          have hsc := pr.shift_cap
          have hloss : n.shiftedLoss = 2 * w - r := by
            have := pr.loss; have := pr.phi_eq; have := pr.D_eq; have := pr.second_factor; omega
          have hδ0' : k.lowAllowance = 0 := hδ0
          rw [hm0, hloss, hδ0'] at hsc
          have hmax : max 0 (2 * 0 - n.wronskianOrder) = 0 := max_eq_left (by omega)
          rw [hmax] at hsc
          omega
      · have hwr1 : w = r + 1 := by omega
        obtain ⟨he0, hr2, h2K⟩ := hδ0_wr1 hδ0 hwr1
        omega
    · obtain ⟨he0, hr2, hw0, h2Kw⟩ := hv1 hv1'
      omega
    · have he0 := hδ1_e0 hδ1
      omega
  -- Cases 2 & 3: G > 0
  all_goals
    have hGpos : 0 < n.secondNumerator := by omega
    have hz0 : n.secondDenominator = 0 := pr.coprime_second.resolve_left (by omega)
    have hr_eq : r = n.firstCoefficient + 2 * n.crossPolynomial := by
      have := pr.D_eq; have := pr.second_factor; omega
    have h4K : 4 * (Kdet - r + w) = b * H := by omega
    -- Subcase 2a: C ≥ G
    by_cases hCG : n.secondNumerator ≤ n.crossPolynomial
    · have huG : n.secondNumerator ≤ n.firstNumerator := by
        have h2 := pr.cross_upper_first; have hfd := pr.first_denominator_nonneg; omega
      have hw_le_r : w ≤ r := by
        by_contra hbig
        have hP_lt : n.polarOrder < -δ := by
          have := pr.polar_eq; have := pr.first_factor; have := pr.middle_lower
          have hy := pr.first_source_simple; omega
        have hFP : n.shiftedRoot = n.polarOrder := by
          have ht1 := pr.polar_triangle; have ht2 := pr.root_triangle; have ht3 := pr.shift_triangle
          omega
        have := pr.w_eq; have := pr.phi_eq; have := pr.polar_eq
        have := pr.first_factor; have := pr.middle_lower; have hy := pr.first_source_simple
        omega
      have ho_lo := pr.source_lower
      rcases hδ01 with ⟨hδ0, hv0⟩ | ⟨hδ0, hv1'⟩ | ⟨hδ1, hv0⟩
      · omega
      · cases k with
        | three =>
          have ha1 := pr.three_leading rfl; have hres := pr.three_resultant rfl
          have hSeq := pr.S_eq; omega
        | _ => simp [v, TerminalSiteKind.threeCredit] at hv1'
      · omega
    -- Now C < G:
    · have huC : n.firstNumerator = n.crossPolynomial := by
        have h1 := pr.cross_low; have h2 := pr.cross_upper_first; have hfd := pr.first_denominator_nonneg
        omega
      have hθ : n.wronskianOrder = r := by have := pr.wronskian; omega
      have hr0 : 0 ≤ r := by have := pr.effective_pole_nonneg; have := pr.effective_pole_cap; omega
      -- Subcase 2b: w ≤ r
      by_cases hwr : w ≤ r
      · rcases hδ01 with ⟨hδ0, hv0⟩ | ⟨hδ0, hv1'⟩ | ⟨hδ1, hv0⟩
        · by_cases hK1 : 1 ≤ Kdet
          · omega
          · have hK0 : Kdet = 0 := by omega
            have hm0 : n.effectivePole = 0 := by
              have := pr.determinant_lower; have := pr.effective_pole_nonneg
              unfold TerminalPointNumbers.halfPole at *; omega
            have hsc := pr.shift_cap
            have hloss : n.shiftedLoss = 2 * w - r := by
              have := pr.loss; have := pr.phi_eq; omega
            have hδ0' : k.lowAllowance = 0 := hδ0
            rw [hm0, hθ, hloss, hδ0'] at hsc
            have hmax : max 0 (2 * 0 - r) = 0 := max_eq_left (by omega)
            rw [hmax] at hsc
            rcases he01 with he0 | he1 <;> omega
        · cases k with
          | three =>
            have he1 : n.finalSource = 1 := by
              have := pr.originY1 rfl; rw [if_pos hGpos] at this; exact this
            have ha1 := pr.three_leading rfl
            have hcap := pr.three_effective_pole_cap rfl
            have hm0 := pr.effective_pole_nonneg
            have hres := pr.three_resultant rfl; have hSeq := pr.S_eq
            omega
          | _ => simp [v, TerminalSiteKind.threeCredit] at hv1'
        · omega
      -- Subcase 3: Hard side (C < G, w > r)
      · obtain ⟨_, _, _, hw_eq, hm_eq, hw_ub, h2K, h5w, h3r⟩ := hard_side_bounds pr hGpos (by omega) (by omega)
        have ha0 := pr.leading_nonneg
        by_cases hG2 : 2 * H ≤ n.secondNumerator
        · rcases hδ01 with ⟨hδ0, hv0⟩ | ⟨hδ0, hv1'⟩ | ⟨hδ1, hv0⟩
          · omega
          · cases k with
            | three =>
              have ha1 := pr.three_leading rfl; have hres := pr.three_resultant rfl
              have hSeq := pr.S_eq; omega
            | _ => simp [v, TerminalSiteKind.threeCredit] at hv1'
          · omega
        · have hGeH : n.secondNumerator = H := by omega
          have hb_split : b ≤ 4 ∨ 6 ≤ b := by omega
          rcases hb_split with hb4 | hb6
          · have h4H : b * H ≤ 4 * H := by nlinarith only [hb4, hH16]
            rcases hδ01 with ⟨hδ0, hv0⟩ | ⟨hδ0, hv1'⟩ | ⟨hδ1, hv0⟩
            · omega
            · cases k with
              | three =>
                have ha1 := pr.three_leading rfl; have hres := pr.three_resultant rfl
                have hSeq := pr.S_eq; omega
              | _ => simp [v, TerminalSiteKind.threeCredit] at hv1'
            · omega
          · have h6H : 6 * H ≤ b * H := by nlinarith only [hb6, hH16]
            rcases hδ01 with ⟨hδ0, hv0⟩ | ⟨hδ0, hv1'⟩ | ⟨hδ1, hv0⟩
            · rcases he01 with he0 | he1
              · rcases hHsplit with hH16' | hH32' | hH64' <;> omega
              · omega
            · cases k with
              | three =>
                have ha1 := pr.three_leading rfl; omega
              | _ => simp [v, TerminalSiteKind.threeCredit] at hv1'
            · omega

/-! ### Part 4: Site Bonus Sums & Global `terminalCoordinates` Inequalities -/

def TerminalSiteKind.detBonusS6419 : TerminalSiteKind → ℤ
  | .three => 600
  | .one => -680
  | .zero => -680
  | _ => 0

def TerminalSiteKind.detBonusT6419 : TerminalSiteKind → ℤ
  | .three => 44
  | .one => -60
  | .zero => -60
  | _ => 0

noncomputable def terminalDetBonusS6419 (D : KerD45Data) (x : L) : ℤ :=
  600 * alphaThreeCredit D x - 680 * terminalSiteCredit (fun i => D.k i = 1) x -
    680 * terminalSiteCredit (fun i => D.k i = 0) x

noncomputable def terminalDetBonusT6419 (D : KerD45Data) (x : L) : ℤ :=
  44 * alphaThreeCredit D x - 60 * terminalSiteCredit (fun i => D.k i = 1) x -
    60 * terminalSiteCredit (fun i => D.k i = 0) x

private theorem one_card_det6419 (D : KerD45Data) :
    (@Finset.filter I (fun i : I => D.k i = 1) (fun _ => Classical.propDecidable _) Finset.univ).card = D.n1 := by
  unfold KerD45Data.n1; apply congrArg Finset.card; ext i; simp only [Finset.mem_filter]

private theorem zero_card_det6419 (D : KerD45Data) :
    (@Finset.filter I (fun i : I => D.k i = 0) (fun _ => Classical.propDecidable _) Finset.univ).card = D.n0 := by
  unfold KerD45Data.n0; apply congrArg Finset.card; ext i; simp only [Finset.mem_filter]

theorem terminalDetBonusS6419_sum (D : KerD45Data) (cap : ∀ i, D.k i ≤ 3) (s : Finset L)
    (ht : alphaThreeSites D ⊆ s)
    (ho : terminalMarkedSites (fun i => D.k i = 1) ⊆ s)
    (hz : terminalMarkedSites (fun i => D.k i = 0) ⊆ s) :
    (∑ x ∈ s, terminalDetBonusS6419 D x) =
      600 * (D.n3 : ℤ) - 680 * (D.n1 : ℤ) - 680 * (D.n0 : ℤ) := by
  unfold terminalDetBonusS6419
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [sum_three_credit D cap s ht, sum_terminalSiteCredit _ s ho, sum_terminalSiteCredit _ s hz,
    one_card_det6419 D, zero_card_det6419 D]

theorem terminalDetBonusT6419_sum (D : KerD45Data) (cap : ∀ i, D.k i ≤ 3) (s : Finset L)
    (ht : alphaThreeSites D ⊆ s)
    (ho : terminalMarkedSites (fun i => D.k i = 1) ⊆ s)
    (hz : terminalMarkedSites (fun i => D.k i = 0) ⊆ s) :
    (∑ x ∈ s, terminalDetBonusT6419 D x) =
      44 * (D.n3 : ℤ) - 60 * (D.n1 : ℤ) - 60 * (D.n0 : ℤ) := by
  unfold terminalDetBonusT6419
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [sum_three_credit D cap s ht, sum_terminalSiteCredit _ s ho, sum_terminalSiteCredit _ s hz,
    one_card_det6419 D, zero_card_det6419 D]

theorem site_detBonusS6419 {D : KerD45Data} {z : L} {k : TerminalSiteKind}
    (atSite : TerminalSiteAt D z k) :
    600 * k.threeCredit - 680 * k.lowAllowance = terminalDetBonusS6419 D z := by
  have t := atSite.site_values.2.2
  unfold terminalDetBonusS6419; rw [t]
  cases atSite with
  | exterior n => simp only [terminalSiteCredit_exterior _ _ n]; decide
  | high j jj eq _ => simp only [terminalSiteCredit_at _ _ _ jj, eq, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ite_false]; decide
  | exception j jj ex => simp only [terminalSiteCredit_at _ _ _ jj, ex.1, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ite_false]; decide
  | three j jj eq => simp only [terminalSiteCredit_at _ _ _ jj, eq, show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide, ite_false]; decide
  | one j jj eq => simp only [terminalSiteCredit_at _ _ _ jj, eq, show (1 : ℕ) ≠ 0 by decide, ite_true, ite_false]; decide
  | zero j jj eq => simp only [terminalSiteCredit_at _ _ _ jj, eq, show (0 : ℕ) ≠ 1 by decide, ite_true, ite_false]; decide

theorem site_detBonusT6419 {D : KerD45Data} {z : L} {k : TerminalSiteKind}
    (atSite : TerminalSiteAt D z k) :
    44 * k.threeCredit - 60 * k.lowAllowance = terminalDetBonusT6419 D z := by
  have t := atSite.site_values.2.2
  unfold terminalDetBonusT6419; rw [t]
  cases atSite with
  | exterior n => simp only [terminalSiteCredit_exterior _ _ n]; decide
  | high j jj eq _ => simp only [terminalSiteCredit_at _ _ _ jj, eq, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ite_false]; decide
  | exception j jj ex => simp only [terminalSiteCredit_at _ _ _ jj, ex.1, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ite_false]; decide
  | three j jj eq => simp only [terminalSiteCredit_at _ _ _ jj, eq, show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide, ite_false]; decide
  | one j jj eq => simp only [terminalSiteCredit_at _ _ _ jj, eq, show (1 : ℕ) ≠ 0 by decide, ite_true, ite_false]; decide
  | zero j jj eq => simp only [terminalSiteCredit_at _ _ _ jj, eq, show (0 : ℕ) ≠ 1 by decide, ite_true, ite_false]; decide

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

private theorem nz_det6419 (u : K[X]) (h : u ≠ 0) : planeMap u ≠ 0 :=
  (_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr h

variable {D : KerD45Data} {s : KerD45Syzygy D} {p q r : K[X]} {R T : E}
variable {A : NativeAlphaData s p q R T}
variable {B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}

private noncomputable def detLogErrA (data : A.TerminalData B r) : E :=
  planeMap B.den * ((planeMap (C A.gamma)) ^ 2 * planeMap (D.gj 2)) *
    (A.terminalZ B) ^ 2 * data.S / ((A.terminalV B) ^ 2 * A.terminalY B)

private noncomputable def detLogErrB (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q) : E :=
  planeMap (A.secondG B) * planeMap A.layer.den / (A.terminalCross B)

/-- Definitionally identical (`rfl`) to `BetaKernel.Table.detNormalizedV A B j e C₄`,
avoiding any transitive dependency on `EasyFourthCuts6412`. -/
noncomputable abbrev detNormalizedV (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (j : ℕ) (e : K[X]) (C₄ : EL) : EL :=
  (ext (planeMap e)) ^ (2 ^ (j - 2)) * (ext (A.terminalD B) * ext (A.terminalV B)) / C₄

private theorem detLogError_orders (data : A.TerminalData B r) (z : L) :
    let d := ord z (ext (A.terminalD B))
    let g := ord z (ext (planeMap (A.secondG B)))
    let v := ord z (ext (A.terminalV B))
    let sc := ord z (ext data.S)
    let a := ord z (ext (planeMap (D.gj 2)))
    let zd := ord z (ext (planeMap B.den))
    let yd := ord z (ext (planeMap A.layer.den))
    let y := ord z (ext (A.terminalY B))
    let wp := ord z (ext (A.terminalCross B))
    ord z (ext (detLogErrA data)) = zd + a + 2 * (g - 3 * d) + sc - 2 * v - y ∧
      ord z (ext (detLogErrB A B)) = g + yd - wp := by
  have vn := data.terminalV_ne
  have sn := data.S_ne
  have yn := A.terminalY_ne B
  have lift (u : E) (un : u ≠ 0) : ext u ≠ 0 := (_root_.map_ne_zero ext).mpr un
  have eq : detLogErrA data = data.fourthErrA / (A.terminalV B * data.S * A.terminalY B) := by
    unfold detLogErrA NativeAlphaData.TerminalData.fourthErrA
    field_simp
    <;> ring
  constructor
  · have row := (data.fourth_error_orders z).1
    rw [eq, map_div₀, map_mul, map_mul,
      ord_div z (lift _ data.fourthErrA_ne) (mul_ne_zero (mul_ne_zero (lift _ vn) (lift _ sn)) (lift _ yn)),
      ord_mul z (mul_ne_zero (lift _ vn) (lift _ sn)) (lift _ yn), ord_mul z (lift _ vn) (lift _ sn)]
    linarith only [row]
  · unfold detLogErrB
    rw [map_div₀, map_mul, ord_div z
      (mul_ne_zero (lift _ (nz_det6419 _ data.secondG_ne)) (lift _ (nz_det6419 _ A.layer.den_ne)))
      (lift _ data.terminalCross_ne), ord_mul z (lift _ (nz_det6419 _ data.secondG_ne)) (lift _ (nz_det6419 _ A.layer.den_ne))]

private theorem terminal_gdy_degrees_det6419 (data : A.TerminalData B r)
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
  have ed := nz_det6419 _ B.den_ne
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

private theorem line100_mass_eq_det6419 (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (r : K[X]) (bn : D.gj 1 ≠ 0) (qn : q ≠ 0)
    (q2 : q ^ 2 = (D.gj 2 * D.gj 1).derivative)
    (width : D.W_F + 1 - 5 * wY + 2 * (D.n0 + D.n1) < 433774)
    (data : A.TerminalData B r) :
    4 * (B.den.natDegree : ℚ) + (spatialDegree (A.terminalY B) : ℚ) =
      terminalCoordinates A B r 15 + 2 * terminalCoordinates A B r 18 - 4 * terminalCoordinates A B r 19 := by
  obtain ⟨_, _, YD⟩ := terminal_gdy_degrees_det6419 data bn qn q2 width
  have eq := congrArg spatialDegree B.odd_eq
  have dn := nz_det6419 _ B.den_ne
  rw [spatialDegree_mul B.next_ne (pow_ne_zero _ dn), spatialDegree_pow dn, spatialDegree_algebraMap] at eq
  have eqQ : (terminalCoordinates A B r 18 : ℚ) = terminalCoordinates A B r 19 + 2 * (B.den.natDegree : ℚ) := by
    change (spatialDegree (rationalOdd A.layer.next) : ℚ) = (spatialDegree B.next : ℚ) + 2 * (B.den.natDegree : ℚ)
    exact_mod_cast eq
  linarith only [YD, eqQ]

private theorem rootMass_tight_det6419 (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (j : ℕ) (J e : K[X]) (Jn : J ≠ 0) (en : e ≠ 0) (df : (J * e).derivative ≠ 0)
    (gPow : A.secondG B = J ^ (2 ^ j)) (dPow : B.den = e ^ (2 ^ j)) (places : Finset L) :
    4 * (∑ x ∈ places, terminalDerivativeCharge j J x) ≤
      4 * (B.den.natDegree : ℤ) + spatialDegree (A.terminalY B) := by
  have yn : spatialDegree (A.terminalY B) = (alphaY (C A.eta) B.num B.den).natDegree :=
    spatialDegree_algebraMap _
  have charge := A.second_ratio_even_root_cap_tight_det_6419 B j J e Jn en df gPow dPow places
  rw [yn]; unfold terminalDerivativeCharge; rw [← Finset.mul_sum, ← mul_assoc]; exact charge

/-- Score-independent `finding-2.md` Wall 1 cut `S` (`root' ≠ 0`, `×20` integer-coefficient form).
Equivalently `14*L - 10*x14 + 10*Z ≤ 2*x10 + (441/20)*U - 9*Y + 34*(x4+x5) - 30*x6`. -/
theorem native_terminal_det_triangle_S_global_6419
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
    (ratioPow : detNormalizedV A B j e C₄ = root ^ (2 ^ (j - 4)))
    (droot : rationalDerivative root ≠ 0) :
    let x := terminalCoordinates A B r
    280 * 524288 - 200 * x 14 + 100 * x 18 - 19 * x 19 ≤
      40 * x 10 + 441 * x 17 + 261 * x 15 + 680 * (x 4 + x 5) - 600 * x 6 := by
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
  have rootMass := rootMass_tight_det6419 A B j J e Jn en df gPow dPow places
  have marker := terminalDetBonusS6419_sum D cap places ht ho hz
  have nz₀ (f : E) (h : f ≠ 0) : ext f ≠ 0 := (_root_.map_ne_zero ext).mpr h
  let ratio := detNormalizedV A B j e C₄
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
  have zn : z ≠ 0 := pow_ne_zero _ (nz₀ _ (nz_det6419 _ en))
  have cn : C₄ ≠ 0 := fun z => mul_ne_zero (mul_ne_zero vn sn) yn (by rw [← cPow, z, zero_pow (by decide)])
  have ratioN : ratio ≠ 0 := div_ne_zero (mul_ne_zero zn (mul_ne_zero dn vn)) cn
  have rn : root ≠ 0 := fun z => ratioN (by unfold ratio; rw [ratioPow, z, zero_pow (by positivity)])
  have pw : (2 : ℕ) ^ (j - 2) * 4 = 2 ^ j := by
    rw [← show (2 : ℕ) ^ 2 = 4 by decide, ← pow_add, Nat.sub_add_cancel (by omega)]
  have zEq : z ^ 4 = zd := by unfold z zd; rw [← pow_mul, pw, dPow, map_pow, map_pow]
  have id4 : (ratio + 1) ^ 4 = ext (detLogErrA data) + ext (detLogErrB A B) := by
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
    simpa only [ratio, detNormalizedV, z, d, vv, S, yy, zd, g, detLogErrA, detLogErrB,
      map_mul, map_pow, map_div₀] using val
  have aN : ext (detLogErrA data) ≠ 0 := nz₀ _ (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (nz_det6419 _ B.den_ne)
    (mul_ne_zero (pow_ne_zero _ (nz_det6419 _ (C_ne_zero.mpr A.gamma_ne))) (nz_det6419 _ D.g2_ne_zero)))
    (pow_ne_zero _ data.terminalZ_ne)) data.S_ne)
    (mul_ne_zero (pow_ne_zero _ data.terminalV_ne) (A.terminalY_ne B)))
  have bN : ext (detLogErrB A B) ≠ 0 := nz₀ _ (div_ne_zero (mul_ne_zero (nz_det6419 _ data.secondG_ne)
    (nz_det6419 _ A.layer.den_ne)) data.terminalCross_ne)
  have hpt (x : L) (_ : x ∈ places) :
      terminalDetBonusS6419 D x ≤
        40 * ord x (ext kd) + 882 * ord x (ext v) + 241 * ord x (ext y) +
        80 * terminalDerivativeCharge j J x + 20 * (((2 ^ j : ℕ) : ℤ) * ord x logR) -
        280 * ord x (ext g) + 200 * ord x (ext R) := by
    have ordR := terminal_normalized_order x d vv S yy zd z C₄ dn vn sn yn zn cn zEq cPow
    have zdDiv : ((2 ^ j : ℕ) : ℤ) ∣ ord x zd := by
      change ((2 ^ j : ℕ) : ℤ) ∣ ord x (ext (planeMap B.den))
      rw [dPow, map_pow, map_pow, ord_pow x (nz₀ _ (nz_det6419 _ en))]; exact dvd_mul_right _ _
    have hlog := terminal_log_facts_S_6419 x j level ratio root (ext (detLogErrA data))
      (ext (detLogErrB A B)) rn droot ratioPow id4 aN bN (ord x zd) zdDiv
    obtain ⟨kind, atSite⟩ := exists_terminalSiteAt D cap x
    obtain ⟨m, pr⟩ := data.point_rows p0 bn qn p2 q2 r2 Tn norm width cap primitive x atSite
    obtain ⟨e1, e2⟩ := detLogError_orders data x
    have e1' : ord x (ext (detLogErrA data)) = (data.pointNumbers x m).logFirst := by
      rw [e1]; unfold TerminalPointNumbers.logFirst NativeAlphaData.TerminalData.pointNumbers
      change _ = ord x (ext (planeMap B.den)) + ord x (ext (planeMap (D.gj 2))) +
        ord x (ext data.S) + 2 * (ord x (ext (planeMap (A.secondG B))) -
        3 * ord x (ext (A.terminalD B))) - 2 * ord x (ext (A.terminalV B)) - ord x (ext (A.terminalY B))
      ring
    have e2' : ord x (ext (detLogErrB A B)) = (data.pointNumbers x m).logSecond := e2
    rw [e1', e2'] at hlog
    have nativeCharge := terminal_power_order j J Jn x
    dsimp only at nativeCharge
    rw [← gPow] at nativeCharge
    obtain ⟨hg0, _, _, hchg0, hchgLo, hgap1, hgap2⟩ := nativeCharge
    have hG_cases : (data.pointNumbers x m).secondNumerator = 0 ∨
        (data.pointNumbers x m).secondNumerator = ((2 ^ j : ℕ) : ℤ) ∨
        2 * ((2 ^ j : ℕ) : ℤ) ≤ (data.pointNumbers x m).secondNumerator := by
      change ord x (ext (planeMap (A.secondG B))) = 0 ∨
        ord x (ext (planeMap (A.secondG B))) = ((2 ^ j : ℕ) : ℤ) ∨
        2 * ((2 ^ j : ℕ) : ℤ) ≤ ord x (ext (planeMap (A.secondG B)))
      omega
    have h := pr.detTriangleS6419 j level (ord x ratio) (terminalDerivativeCharge j J x)
      (((2 ^ j : ℕ) : ℤ) * ord x logR) (ord x root) ordR hG_cases
      hchg0 hchgLo hlog
    rw [site_detBonusS6419 atSite] at h
    exact h
  have hsum := Finset.sum_le_sum hpt
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    terminal_sum_degree (ext g) places hg, terminal_sum_degree (ext R) places hr,
    terminal_sum_degree (ext kd) places hk, terminal_sum_degree (ext v) places hv,
    terminal_sum_degree (ext y) places hy, terminal_sum_degree logR places hl, marker] at hsum
  have hdegLog : spatialDegree logR ≤ -1 := terminal_log_degree rn droot
  have hH_nonneg : (0 : ℤ) ≤ ((2 ^ j : ℕ) : ℤ) := by positivity
  have hLogNeg : ((2 ^ j : ℕ) : ℤ) * spatialDegree logR ≤ 0 := by nlinarith only [hdegLog, hH_nonneg]
  have gn : g ≠ 0 := nz_det6419 _ data.secondG_ne
  have Rn : R ≠ 0 := data.R_eq.symm ▸ mul_ne_zero (nz_det6419 _ data.secondG_ne) data.direction_ne
  rw [spatialDegree_extend _ _ gn, spatialDegree_extend _ _ Rn, spatialDegree_extend _ _ data.det_ne,
    spatialDegree_extend _ _ data.den_ne, spatialDegree_extend _ _ (A.terminalY_ne B)] at hsum
  have bnd : 280 * spatialDegree g - 200 * spatialDegree R ≤
      40 * spatialDegree kd + 882 * spatialDegree v + 241 * spatialDegree y +
      20 * (4 * (B.den.natDegree : ℤ) + spatialDegree y) +
      680 * (D.n0 : ℤ) + 680 * (D.n1 : ℤ) - 600 * (D.n3 : ℤ) := by
    linarith only [hsum, rootMass, hLogNeg]
  have hb := Int.cast_le (R := ℚ).mpr bnd
  push_cast at hb
  obtain ⟨hG, V, YD⟩ := terminal_gdy_degrees_det6419 data bn qn q2 width
  have M := line100_mass_eq_det6419 A B r bn qn q2 width data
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

/-- Exact `finding-2.md` `Z, Y, U, L` form of the `S` (`root' ≠ 0`) cut. -/
theorem native_terminal_det_triangle_S_global_6419_ZUY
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
    (ratioPow : detNormalizedV A B j e C₄ = root ^ (2 ^ (j - 4)))
    (droot : rationalDerivative root ≠ 0) :
    let x := terminalCoordinates A B r
    let zVal := (x 18 - x 19) / 2
    let yVal := x 15 - 2 * x 19
    let uVal := x 17 + x 19 + yVal
    14 * (524288 : ℚ) - 10 * x 14 + 10 * zVal ≤
      2 * x 10 + (441 / 20 : ℚ) * uVal - 9 * yVal + 34 * (x 4 + x 5) - 30 * x 6 := by
  have h := native_terminal_det_triangle_S_global_6419 data p0 bn qn p2 q2 r2 Tn norm width cap primitive
    j level J e Jn en df gPow dPow C₄ root cPow ratioPow droot
  dsimp only at h ⊢
  linarith only [h]

/-- Score-independent `finding-2.md` Wall 1 cut `T` (`root' = 0`, `×4` integer-coefficient form).
Equivalently `10*L - 10*x14 + 7*Z ≤ 4*x10 + (21/2)*U - (17/4)*Y + 30*(x4+x5) - 22*x6`. -/
theorem native_terminal_det_triangle_T_global_6419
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
    (ratioPow : detNormalizedV A B j e C₄ = w ^ (2 ^ (j - 3))) :
    let x := terminalCoordinates A B r
    40 * 524288 - 40 * x 14 + 14 * x 18 - 6 * x 19 ≤
      16 * x 10 + 42 * x 17 + 25 * x 15 + 120 * (x 4 + x 5) - 88 * x 6 := by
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
  have rootMass := rootMass_tight_det6419 A B j J e Jn en df gPow dPow places
  have marker := terminalDetBonusT6419_sum D cap places ht ho hz
  have hpt (x : L) (_ : x ∈ places) :
      terminalDetBonusT6419 D x ≤
        8 * ord x (ext kd) + 42 * ord x (ext v) + 11 * ord x (ext y) +
        6 * terminalDerivativeCharge j J x - 20 * ord x (ext g) + 20 * ord x (ext R) := by
    let ratio := detNormalizedV A B j e C₄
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
    have zn : z ≠ 0 := pow_ne_zero _ (nz₀ _ (nz_det6419 _ en))
    have cn : C₄ ≠ 0 := fun z => mul_ne_zero (mul_ne_zero vn sn) yn (by rw [← cPow, z, zero_pow (by decide)])
    have ratioN : ratio ≠ 0 := div_ne_zero (mul_ne_zero zn (mul_ne_zero dn vn)) cn
    have wn : w ≠ 0 := fun z => ratioN (by unfold ratio; rw [ratioPow, z, zero_pow (by positivity)])
    have pw : (2 : ℕ) ^ (j - 2) * 4 = 2 ^ j := by
      rw [← show (2 : ℕ) ^ 2 = 4 by decide, ← pow_add, Nat.sub_add_cancel (by omega)]
    have zEq : z ^ 4 = zd := by unfold z zd; rw [← pow_mul, pw, dPow, map_pow, map_pow]
    have ordR := terminal_normalized_order x d vv S yy zd z C₄ dn vn sn yn zn cn zEq cPow
    have ordBase : ord x ratio = ((2 ^ (j - 3) : ℕ) : ℤ) * ord x w := by
      unfold ratio; rw [ratioPow, ord_pow x wn]
    have heven := terminal_log_facts_T_6419 j level (ord x ratio) (ord x w) ordBase
    obtain ⟨kind, atSite⟩ := exists_terminalSiteAt D cap x
    obtain ⟨m, pr⟩ := data.point_rows p0 bn qn p2 q2 r2 Tn norm width cap primitive x atSite
    have nativeCharge := terminal_power_order j J Jn x
    dsimp only at nativeCharge
    rw [← gPow] at nativeCharge
    obtain ⟨hg0, _, _, hchg0, hchgLo, hgap1, hgap2⟩ := nativeCharge
    have hG_cases : (data.pointNumbers x m).secondNumerator = 0 ∨
        (data.pointNumbers x m).secondNumerator = ((2 ^ j : ℕ) : ℤ) ∨
        2 * ((2 ^ j : ℕ) : ℤ) ≤ (data.pointNumbers x m).secondNumerator := by
      change ord x (ext (planeMap (A.secondG B))) = 0 ∨
        ord x (ext (planeMap (A.secondG B))) = ((2 ^ j : ℕ) : ℤ) ∨
        2 * ((2 ^ j : ℕ) : ℤ) ≤ ord x (ext (planeMap (A.secondG B)))
      omega
    have h := pr.detTriangleT6419 j level (ord x ratio) (terminalDerivativeCharge j J x)
      ordR hG_cases hchg0 hchgLo heven
    rw [site_detBonusT6419 atSite] at h
    exact h
  have hsum := Finset.sum_le_sum hpt
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    terminal_sum_degree (ext g) places hg, terminal_sum_degree (ext R) places hr,
    terminal_sum_degree (ext kd) places hk, terminal_sum_degree (ext v) places hv,
    terminal_sum_degree (ext y) places hy, marker] at hsum
  have gn : g ≠ 0 := nz_det6419 _ data.secondG_ne
  have Rn : R ≠ 0 := data.R_eq.symm ▸ mul_ne_zero (nz_det6419 _ data.secondG_ne) data.direction_ne
  rw [spatialDegree_extend _ _ gn, spatialDegree_extend _ _ Rn, spatialDegree_extend _ _ data.det_ne,
    spatialDegree_extend _ _ data.den_ne, spatialDegree_extend _ _ (A.terminalY_ne B)] at hsum
  have bnd : 40 * spatialDegree g - 40 * spatialDegree R ≤
      16 * spatialDegree kd + 84 * spatialDegree v + 22 * spatialDegree y +
      3 * (4 * (B.den.natDegree : ℤ) + spatialDegree y) +
      120 * (D.n0 : ℤ) + 120 * (D.n1 : ℤ) - 88 * (D.n3 : ℤ) := by
    linarith only [hsum, rootMass]
  have hb := Int.cast_le (R := ℚ).mpr bnd
  push_cast at hb
  obtain ⟨hG, V, YD⟩ := terminal_gdy_degrees_det6419 data bn qn q2 width
  have M := line100_mass_eq_det6419 A B r bn qn q2 width data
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

/-- Exact `finding-2.md` `Z, Y, U, L` form of the `T` (`root' = 0`) cut. -/
theorem native_terminal_det_triangle_T_global_6419_ZUY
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
    (ratioPow : detNormalizedV A B j e C₄ = w ^ (2 ^ (j - 3))) :
    let x := terminalCoordinates A B r
    let zVal := (x 18 - x 19) / 2
    let yVal := x 15 - 2 * x 19
    let uVal := x 17 + x 19 + yVal
    10 * (524288 : ℚ) - 10 * x 14 + 7 * zVal ≤
      4 * x 10 + (21 / 2 : ℚ) * uVal - (17 / 4 : ℚ) * yVal + 30 * (x 4 + x 5) - 22 * x 6 := by
  have h := native_terminal_det_triangle_T_global_6419 data p0 bn qn p2 q2 r2 Tn norm width cap primitive
    j level J e Jn en df gPow dPow C₄ w cPow ratioPow
  dsimp only at h ⊢
  linarith only [h]

/-- Unified score-independent `j ≥ 4` disjunction exporting BOTH `T` (`root' = 0`) and `S` (`root' ≠ 0`)
determinant-triangle cuts directly from `ratioPow`. -/
theorem native_terminal_det_triangle_j4_ge_6419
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
    (ratioPow : detNormalizedV A B j e C₄ = root ^ (2 ^ (j - 4))) :
    let x := terminalCoordinates A B r
    (40 * 524288 - 40 * x 14 + 14 * x 18 - 6 * x 19 ≤
      16 * x 10 + 42 * x 17 + 25 * x 15 + 120 * (x 4 + x 5) - 88 * x 6) ∨
    (280 * 524288 - 200 * x 14 + 100 * x 18 - 19 * x 19 ≤
      40 * x 10 + 441 * x 17 + 261 * x 15 + 680 * (x 4 + x 5) - 600 * x 6) := by
  by_cases hder : rationalDerivative root = 0
  · left
    obtain ⟨w, hw⟩ := (rational_derivative_eq_zero_iff_square root).mp hder
    have hPow2 : detNormalizedV A B j e C₄ = w ^ (2 ^ (j - 3)) := by
      have hexp : 2 * 2 ^ (j - 4) = 2 ^ (j - 3) := by
        have hsub : j - 3 = (j - 4) + 1 := by omega
        rw [hsub, pow_succ, mul_comm]
      rw [ratioPow, hw, ← pow_mul, hexp]
    exact native_terminal_det_triangle_T_global_6419 data p0 bn qn p2 q2 r2 Tn norm width cap primitive
      j level J e Jn en df gPow dPow C₄ w cPow hPow2
  · right
    exact native_terminal_det_triangle_S_global_6419 data p0 bn qn p2 q2 r2 Tn norm width cap primitive
      j level J e Jn en df gPow dPow C₄ root cPow ratioPow hder

end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table
