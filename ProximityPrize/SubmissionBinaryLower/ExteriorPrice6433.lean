import ProximityPrize.SubmissionBinaryLower.ExteriorMoments6430
import ProximityPrize.SubmissionBinaryLower.ZeroMiddleDirect6430
import ProximityPrize.SubmissionBinaryLower.StrongFourthGates6430
import ProximityPrize.SubmissionBinaryLower.ExteriorNativeCapture6412
import ProximityPrize.SubmissionBinaryLower.ExteriorPlanDefs6412
import ProximityPrize.SubmissionBinaryLower.ExteriorBreaker6419
import ProximityPrize.SubmissionBinaryLower.BetaKernelZeroMiddleProfile
import ProximityPrize.SubmissionBinaryLower.NativePlaceZeroMiddleSimple6407
import ProximityPrize.SubmissionBinaryLower.ReceiverNativeExteriorFamily6411
import ProximityPrize.SubmissionBinaryLower.ReceiverNativeUnits6411
import ProximityPrize.SubmissionBinaryLower.B6410AffineMomentRanges

/-!
# `64.38` Single `JetCap1` Zero-Middle Exterior Payer

Reuses `ExteriorBreaker6419` (`2 * h` exterior slope from `JetCap1`), `NativeExteriorPackage`,
and the direct zero-middle resultant row `(Z)` from `ZeroMiddleDirect6430` (`16 * v` coefficient,
unconditional for `k ≤ 3`) to close the zero-middle branch at `A = 1,479,863` with ONE payer:

- Plan `(m, s, b, J, boost, seed, r, u, v) = (4050, 2580, 1060, 8890, 0, 360000000, 0, 0, 144)`,
  `base = 2990`, exterior depth `1290`.
- Bypasses ALL `ZeroMiddleCases` splits, `Witness`, `Remaining`, `tangent`, and `PM` bounds.
- Price at `A = 1,479,863`: `4,600,000,000,000,000,000 * q` (`B = 19210`, `W ≤ 20900000000`,
  `D = 212400000`, `Hseed = 360108360 * q`).
-/

namespace ProximityPrize.SubmissionBinaryLower.B6430ExteriorJetCap1

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY N Ndom)
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor B6402LocalMoments
open B6402SeedCoordinates B6402PrimarySystem B6402MixedDegree B6402FibreSlice B6402ExceptionalSystem B6402ExceptionalSupport
open B6401FactorBound (G_val)
open B6407Table4Common B6407Table4Common.KerD45Data B6407Table4Common.KerD45Syzygy
open B6407NativeLabelAssembly B6407NativePlace B6407ZeroMiddle B6407ZeroMiddleHybrid
open B6407GradedShear B6407MixedGradedShear B6407HomogeneousShear B6407ScaledShearPullback
open B6407TotalDegree (diagonalTop)
open B6407MixedTotal (regular three)
open B6407GateOrdinary (count same_counts)
open B6407TerminalResultant (planeMap planeValue)
open B6407HybridP64 (linePow eval_linePow)
open B6407IntFarkas (CapWitness)
open B6419ExteriorBreaker
open B6430StrongFourthGates (A6430 allowance6430)
open BetaKernel.Table.ZeroMiddle (tax exceptional finiteOnes finiteOnes_le)
open P64LineOrder P64Caps.Weighted
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 6500

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X

/-! ### Part 1: Plan Constants, `64.38` P64 Allowance Receipt, and Moment Receipts -/

abbrev plan6430 : Plan := ⟨4050, 2580, 1060, 8890, 0, 360000000, 0, 0, 144⟩

def jetcap1Witness (q : ℕ) : CapWitness :=
  ⟨true, 991, 9419697888, 142, 129, 431078, 12426931398, 9419777615 * q, 0, 0⟩

theorem jetcap1_allowance_receipt (q : ℕ) (hq : q = 1 ∨ q = 2) :
    allowance6430 2990 19210 20900000000 212400000 q (360108360 * q)
      (4600000000000000000 * q) (jetcap1Witness q) = true := by
  rcases hq with rfl | rfl <;> decide +kernel

def cornerH6430 (q : ℕ) (c : Fin 3) : ℕ := ![5*q,42*q,42*q] c
def cornerS6430 (q : ℕ) (c : Fin 3) : ℕ := ![0,0,37*q] c

private theorem loc_2990_2580 :
    rankKerD 2990 2580 = 15984720215 ∧ localMoment 2990 2580 = 47840727747835 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem loc_2990_2579 :
    rankKerD 2990 2579 = 15980164415 ∧ localMoment 2990 2579 = 47820040511635 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem loc_2989_2579 :
    rankKerD 2989 2579 = 15968065915 ∧ localMoment 2989 2579 = 47773930634235 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem loc_4050_2580 :
    rankKerD 4050 2580 = 31714919345 ∧ localMoment 4050 2580 = 116140156979015 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem loc_4048_2579 :
    rankKerD 4048 2579 = 31670505964 ∧ localMoment 4048 2579 = 115923836774717 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem loc_4047_2579 :
    rankKerD 4047 2579 = 31652949242 ∧ localMoment 4047 2579 = 115839317389103 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem loc_3134_2580 :
    rankKerD 3134 2580 = 17781274655 ∧ localMoment 3134 2580 = 54810468415915 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem loc_3132_2579 :
    rankKerD 3132 2579 = 17750530742 ∧ localMoment 3132 2579 = 54685795134633 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

attribute [local irreducible] rankKerD localMoment

/-! ### Part 2: Exact Debt & Exterior Margin Formulas at `A = 1479863` -/

def primaryCoeff6430 (c : Fin 6) : ℤ × ℤ × ℤ :=
  ![(4555800, 15980164415, -20687236200),
    (16654300, 15968065915, -66797113600),
    (16654300, 15968065915, -66797113600),
    (44413381, 31670505964, -216320204298),
    (30743913, 17750530742, -124673281282),
    (61970103, 31652949242, -300839589912)] c

def regularUnits6430 : Fin 6 → ℤ := ![0, 0, 0, 4695800, 0, 0]
def tailColumns6430 : Fin 6 → ℤ := ![0, 0, 0, 0, 402552, 0]
def tailSpectral6430 : Fin 6 → ℤ := ![0, 0, 0, 0, 4794847560, 0]

def exteriorUnits6430 : ℕ := 23116800

theorem exteriorUnits_eq6430 :
    (∑ i : Fin 1290, (plan6430.J + 3 * plan6430.s + 2 * i.val + 1)) = exteriorUnits6430 := by
  have total (a : ℕ) : (∑ i : Fin 1290, (a + 2 * i.val + 1)) = 1290 * (a + 1) + 2 * (1290 * 1289 / 2) := by
    have eq (i : Fin 1290) : a + 2 * i.val + 1 = (a + 1) + 2 * i.val := by omega
    simp only [eq, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    rw [Finset.sum_fin_eq_sum_range]
    have cutEq : (∑ i ∈ Finset.range 1290, if h : i < 1290 then (⟨i, h⟩ : Fin 1290).val else 0) =
        ∑ i ∈ Finset.range 1290, i := by
      apply Finset.sum_congr rfl
      intro i hi
      simp [Finset.mem_range.mp hi]
    rw [cutEq, Finset.sum_range_id]
    omega
  rw [total]
  decide

private theorem sum_range_quad6430 (n : ℕ) (a b c : ℤ) :
    6 * (∑ i ∈ Finset.range n, (a + b * (i : ℤ) + c * (i : ℤ) * (i : ℤ))) =
      6 * (n : ℤ) * a + 3 * (n : ℤ) * ((n : ℤ) - 1) * b +
        (n : ℤ) * ((n : ℤ) - 1) * (2 * (n : ℤ) - 1) * c := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

private theorem tailBill_linear6430 (s J T H depth d : ℕ) :
    tailBill s J T H depth d =
      (∑ i ∈ Finset.range depth, (((s : ℤ) + 3 * i + 1) * d)) * ((T : ℤ) + 1) +
      (∑ i ∈ Finset.range depth, (((s : ℤ) + 3 * i + 1) * (d * i + J + 5 * i + 1))) * (H : ℤ) := by
  unfold tailBill
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem tail_col_144 :
    (∑ i ∈ Finset.range 144, (((((2580 : ℕ) : ℤ) + 3 * i + 1) * ((1 : ℕ) : ℤ)))) = 402552 := by
  have h := sum_range_quad6430 144 2581 3 0
  have eq : (∑ i ∈ Finset.range 144, (((((2580 : ℕ) : ℤ) + 3 * i + 1) * ((1 : ℕ) : ℤ)))) =
      ∑ i ∈ Finset.range 144, ((2581 : ℤ) + 3 * (i : ℤ) + 0 * (i : ℤ) * (i : ℤ)) := by
    apply Finset.sum_congr rfl; intro i _; ring
  rw [eq]
  generalize (∑ i ∈ Finset.range 144, ((2581 : ℤ) + 3 * (i : ℤ) + 0 * (i : ℤ) * (i : ℤ))) = v at h ⊢
  norm_num at h
  omega

private theorem tail_spec_144 :
    (∑ i ∈ Finset.range 144,
      (((((2580 : ℕ) : ℤ) + 3 * i + 1) * (((1 : ℕ) : ℤ) * i + ((8890 + 2580 : ℕ) : ℤ) + 5 * i + 1)))) =
      4794847560 := by
  have h := sum_range_quad6430 144 29606651 49899 18
  have eq : (∑ i ∈ Finset.range 144,
      (((((2580 : ℕ) : ℤ) + 3 * i + 1) * (((1 : ℕ) : ℤ) * i + ((8890 + 2580 : ℕ) : ℤ) + 5 * i + 1)))) =
      ∑ i ∈ Finset.range 144, ((29606651 : ℤ) + (49899 : ℤ) * (i : ℤ) + 18 * (i : ℤ) * (i : ℤ)) := by
    apply Finset.sum_congr rfl; intro i _; push_cast; ring
  rw [eq]
  generalize (∑ i ∈ Finset.range 144, ((29606651 : ℤ) + (49899 : ℤ) * (i : ℤ) + 18 * (i : ℤ) * (i : ℤ))) = v at h ⊢
  norm_num at h
  omega

def debtFormula6430 (q H : ℕ) (n : Fin 6 → ℤ) : ℤ :=
  let T : ℤ := q * plan6430.seed
  ∑ c, n c * ((primaryCoeff6430 c).1 * (T + 1) + (primaryCoeff6430 c).2.1 * H + (primaryCoeff6430 c).2.2 * q +
    regularUnits6430 c * (T + (plan6430.s : ℤ) * H + 1) +
    tailColumns6430 c * (T + 1) + tailSpectral6430 c * H)

theorem debt_formula_eq6430 (q H : ℕ) (n : Fin 6 → ℕ) :
    classDebt plan6430 q H n = debtFormula6430 q H (fun c => n c) := by
  unfold classDebt debtFormula6430
  apply Finset.sum_congr rfl
  intro c _
  have hp : primaryDebt plan6430 q H c =
      (primaryCoeff6430 c).1 * (q * plan6430.seed + 1) +
      (primaryCoeff6430 c).2.1 * H + (primaryCoeff6430 c).2.2 * q := by
    fin_cases c <;>
      norm_num [primaryDebt, primaryCoeff6430, plan6430, Plan.base, classOrder, classPrimary, classMiss,
        loc_2990_2580.1, loc_2990_2580.2, loc_2990_2579.1, loc_2990_2579.2,
        loc_2989_2579.1, loc_2989_2579.2, loc_4050_2580.1, loc_4050_2580.2,
        loc_4048_2579.1, loc_4048_2579.2, loc_4047_2579.1, loc_4047_2579.2,
        loc_3134_2580.1, loc_3134_2580.2, loc_3132_2579.1, loc_3132_2579.2] <;>
      ring
  have hr : regularDebt plan6430 q H c =
      regularUnits6430 c * (q * plan6430.seed + (plan6430.s : ℤ) * H + 1) := by
    fin_cases c
    · simp [regularDebt, regularUnits6430]
    · simp [regularDebt, regularUnits6430, Plan.base, classPrimary, classMiss]
    · simp [regularDebt, regularUnits6430]
    · change (Fintype.card (B6402RegularSystem.Tests 4050 2580 1060 8890
        (q * 360000000 + 2580 * H)) : ℤ) = 4695800 * ((q : ℤ) * 360000000 + 2580 * H + 1)
      rw [B6402RegularSystem.card_tests 4050 2580 1060 8890 _ (by decide) (by decide)]
      push_cast; ring
    · simp [regularDebt, regularUnits6430]
    · simp [regularDebt, regularUnits6430]
  have ht : tailDebt plan6430 q H c =
      tailColumns6430 c * (q * plan6430.seed + 1) + tailSpectral6430 c * H := by
    fin_cases c
    · simp [tailDebt, tailColumns6430, tailSpectral6430]
    · simp [tailDebt, tailColumns6430, tailSpectral6430]
    · simp [tailDebt, tailColumns6430, tailSpectral6430, tailBill]
    · simp [tailDebt, tailColumns6430, tailSpectral6430]
    · change tailBill 2580 (8890 + 2580) (q * 360000000) H 144 1 =
        402552 * ((q : ℤ) * 360000000 + 1) + 4794847560 * H
      rw [tailBill_linear6430, tail_col_144, tail_spec_144]
      push_cast; ring
    · simp [tailDebt, tailColumns6430, tailSpectral6430]
  rw [hp, hr, ht]
  ring

def planWidth6430 (n : Fin 6 → ℤ) : ℤ :=
  2 * ((plan6430.base : ℤ) * A6430 + (∑ c, n c * classMiss plan6430 c) +
    ((plan6430.b : ℤ) + plan6430.boost) * n 5) - 1

def rawMargin6430 (q H h : ℕ) (a : Profile) : ℤ :=
  let W := planWidth6430 a.counts
  let T : ℤ := q * plan6430.seed
  momentFormula sourceMoments6430 W T q h a.tau 1 -
    momentFormula cofactorMoments6430 (W - a.wf) (T - H) q h a.tau 2 -
    2 * debtFormula6430 q H a.counts

def exteriorDelta6430 (q H h : ℕ) : ℤ :=
  let T : ℤ := q * plan6430.seed
  2580 * (exteriorSlope6412 sourceMoments6430 T q h -
          exteriorSlope6412 cofactorMoments6430 (T - H) q h) -
  2 * (exteriorUnits6430 : ℤ) * (T + (plan6430.s : ℤ) * H + 1)

def exteriorRaw6430 (q H h : ℕ) (a : Profile) (r : ℤ) : ℤ :=
  rawMargin6430 q H h a + exteriorDelta6430 q H h * r

def ExteriorLowerPass6430 (a : Profile) (r : ℤ) : Prop :=
  let W := planWidth6430 a.counts + 2580 * r
  1048575 * ((plan6430.J : ℤ) + plan6430.s) + a.tau * plan6430.s ≤ W ∧
  1048575 * ((plan6430.J : ℤ) + plan6430.s - 5) + a.tau * (plan6430.s - 1) ≤ W - a.wf ∧
  ∀ q : ℕ, q = 1 ∨ q = 2 → ∀ c : Fin 3,
    0 < exteriorRaw6430 q (cornerH6430 q c) (cornerS6430 q c) a r

/-! ### Part 3: Direct Closure of `ExteriorLowerPass6430` from `(Z)` Alone -/

/-- The same common-root count B appears in both the resultant and locator bounds. -/
theorem exterior_pass_of_direct_row (a : Profile) (r B : ℤ) (hb : 0 ≤ B) (upper : a.wf ≤ 5592400)
    (ht : 0 ≤ a.wf - 5242874) (hn0 : 0 ≤ a.n0) (hn1 : 0 ≤ a.n1) (hv : 0 ≤ a.n3)
    (hE : 0 ≤ a.e2) (_hf : 0 ≤ a.e1) (hr : 0 ≤ r) (hfle : a.e1 ≤ a.n1)
    (hZ : 2097176 + 16 * a.n3 + a.e2 + 4 * B ≤ 8 * (a.wf - 5242874) + 12 * a.n0 + 7 * a.n1)
    (hzt : a.tau ≤ a.wf - 5242874)
    (hzsup : a.tau ≤ r + a.n0 + a.n3 + a.e2 + a.e1 + B)
    (hplane : (a.wf - 5242874) + 2 * (a.n0 + a.n1) ≤ 447200)
    (hderiv : 3 * (a.wf - 5242874) + 4 * (a.n0 + a.n1) < 1048576)
    (hEv : a.e2 + 3 * a.n3 ≤ 200000) :
    ExteriorLowerPass6430 a r := by
  set t : ℤ := a.wf - 5242874
  have hwf : a.wf = t + 5242874 := by dsimp [t]; omega
  have hWexp : planWidth6430 a.counts =
      13295542979 - 2120 * (a.n0 + a.n1) - 1832 * a.e2 := by
    unfold planWidth6430 Profile.counts plan6430 Plan.base classMiss A6430
    rw [Fin.sum_univ_six]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Nat.cast_ofNat]
    ring
  refine ⟨?_, ?_, ?_⟩
  · -- Source room: 1048575 * (8890 + 2580) + 2580 * tau ≤ planWidth6430 + 2580 * r
    dsimp only
    rw [hWexp]
    change 1048575 * ((8890 : ℤ) + 2580) + a.tau * 2580 ≤ _
    omega
  · -- Cofactor room: 1048575 * (8890 + 2580 - 5) + 2579 * tau ≤ planWidth6430 + 2580 * r - wf
    dsimp only
    rw [hWexp, hwf]
    change 1048575 * ((8890 : ℤ) + 2580 - 5) + a.tau * (2580 - 1) ≤ _
    omega
  · have all := exterior_corners6430 t a.n0 a.n1 a.n3 a.e2 a.tau r B hn0 hn1 hv hE hr hb
      (by omega) hzt (by omega) hZ
    obtain ⟨c0,c1,c2,c3,c4,c5⟩ := all
    intro q hq c
    rcases hq with rfl | rfl <;> fin_cases c
    · have hval : exteriorRaw6430 1 (cornerH6430 1 0) (cornerS6430 1 0) a r =
          -2160681121378844797440 + 8252514622105728 * t + 17418124396897496 * a.n0 + 8707296713440296 * a.n1 - 9259573499743396 * a.n3 + 264561768753604 * a.e2 - 1198119551713240 * a.tau + 1196490440056440 * r := by
        unfold exteriorRaw6430 rawMargin6430 exteriorDelta6430 exteriorSlope6412
          momentFormula debtFormula6430 cornerH6430 cornerS6430
        rw [hWexp, hwf, Fin.sum_univ_six]
        simp only [Profile.counts, primaryCoeff6430, regularUnits6430, tailColumns6430,
          tailSpectral6430, sourceMoments6430, cofactorMoments6430, exteriorUnits6430,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Nat.cast_ofNat]
        ring
      change 0 < exteriorRaw6430 1 (cornerH6430 1 0) (cornerS6430 1 0) a r
      rw [hval]; exact c0
    · have hval : exteriorRaw6430 1 (cornerH6430 1 1) (cornerS6430 1 1) a r =
          -2161301706461877100408 + 8252513773917099 * t + 17418383844414642 * a.n0 + 8707557056246442 * a.n1 - 9258675678409968 * a.n3 + 264579668768264 * a.e2 - 1198225393497360 * a.tau + 1194265307263260 * r := by
        unfold exteriorRaw6430 rawMargin6430 exteriorDelta6430 exteriorSlope6412
          momentFormula debtFormula6430 cornerH6430 cornerS6430
        rw [hWexp, hwf, Fin.sum_univ_six]
        simp only [Profile.counts, primaryCoeff6430, regularUnits6430, tailColumns6430,
          tailSpectral6430, sourceMoments6430, cofactorMoments6430, exteriorUnits6430,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Nat.cast_ofNat]
        ring
      change 0 < exteriorRaw6430 1 (cornerH6430 1 1) (cornerS6430 1 1) a r
      rw [hval]; exact c1
    · have hval : exteriorRaw6430 1 (cornerH6430 1 2) (cornerS6430 1 2) a r =
          -2161679930705448078198 + 8252407932132979 * t + 17418644908422642 * a.n0 + 8707818120254442 * a.n1 - 9258675678409968 * a.n3 + 264805267477064 * a.e2 - 1198013586785720 * a.tau + 1193947597291260 * r := by
        unfold exteriorRaw6430 rawMargin6430 exteriorDelta6430 exteriorSlope6412
          momentFormula debtFormula6430 cornerH6430 cornerS6430
        rw [hWexp, hwf, Fin.sum_univ_six]
        simp only [Profile.counts, primaryCoeff6430, regularUnits6430, tailColumns6430,
          tailSpectral6430, sourceMoments6430, cofactorMoments6430, exteriorUnits6430,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Nat.cast_ofNat]
        ring
      change 0 < exteriorRaw6430 1 (cornerH6430 1 2) (cornerS6430 1 2) a r
      rw [hval]; exact c2
    · have hval : exteriorRaw6430 2 (cornerH6430 2 0) (cornerS6430 2 0) a r =
          -4321362236757030730134 + 16505029221287439 * t + 34836248745411310 * a.n0 + 17414593402693910 * a.n1 - 18519146973764948 * a.n3 + 529123536772664 * a.e2 - 2396239100098280 * a.tau + 2392980876787260 * r := by
        unfold exteriorRaw6430 rawMargin6430 exteriorDelta6430 exteriorSlope6412
          momentFormula debtFormula6430 cornerH6430 cornerS6430
        rw [hWexp, hwf, Fin.sum_univ_six]
        simp only [Profile.counts, primaryCoeff6430, regularUnits6430, tailColumns6430,
          tailSpectral6430, sourceMoments6430, cofactorMoments6430, exteriorUnits6430,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Nat.cast_ofNat]
        ring
      change 0 < exteriorRaw6430 2 (cornerH6430 2 0) (cornerS6430 2 0) a r
      rw [hval]; exact c3
    · have hval : exteriorRaw6430 2 (cornerH6430 2 1) (cornerS6430 2 1) a r =
          -4322603406923095336070 + 16505027524910181 * t + 34836767640445602 * a.n0 + 17415114088306202 * a.n1 - 18517351331098092 * a.n3 + 529159336801984 * a.e2 - 2396450783666520 * a.tau + 2388530611200900 * r := by
        unfold exteriorRaw6430 rawMargin6430 exteriorDelta6430 exteriorSlope6412
          momentFormula debtFormula6430 cornerH6430 cornerS6430
        rw [hWexp, hwf, Fin.sum_univ_six]
        simp only [Profile.counts, primaryCoeff6430, regularUnits6430, tailColumns6430,
          tailSpectral6430, sourceMoments6430, cofactorMoments6430, exteriorUnits6430,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Nat.cast_ofNat]
        ring
      change 0 < exteriorRaw6430 2 (cornerH6430 2 1) (cornerS6430 2 1) a r
      rw [hval]; exact c4
    · have hval : exteriorRaw6430 2 (cornerH6430 2 2) (cornerS6430 2 2) a r =
          -4323359855410237291650 + 16504815841341941 * t + 34837289768461602 * a.n0 + 17415636216322202 * a.n1 - 18517351331098092 * a.n3 + 529610534219584 * a.e2 - 2396027170243240 * a.tau + 2387895191256900 * r := by
        unfold exteriorRaw6430 rawMargin6430 exteriorDelta6430 exteriorSlope6412
          momentFormula debtFormula6430 cornerH6430 cornerS6430
        rw [hWexp, hwf, Fin.sum_univ_six]
        simp only [Profile.counts, primaryCoeff6430, regularUnits6430, tailColumns6430,
          tailSpectral6430, sourceMoments6430, cofactorMoments6430, exteriorUnits6430,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Nat.cast_ofNat]
        ring
      change 0 < exteriorRaw6430 2 (cornerH6430 2 2) (cornerS6430 2 2) a r
      rw [hval]; exact c5

end ProximityPrize.SubmissionBinaryLower.B6430ExteriorJetCap1
