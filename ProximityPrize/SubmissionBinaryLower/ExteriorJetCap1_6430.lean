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
# `64.30` Single `JetCap1` Zero-Middle Exterior Payer

Reuses `ExteriorBreaker6419` (`2 * h` exterior slope from `JetCap1`), `NativeExteriorPackage`,
and the direct zero-middle resultant row `(Z)` from `ZeroMiddleDirect6430` (`16 * v` coefficient,
unconditional for `k ≤ 3`) to close the zero-middle branch at `A = 1,480,504` with ONE payer:

- Plan `(m, s, b, J, boost, seed, r, u, v) = (4035, 2580, 1035, 8870, 0, 380000000, 0, 0, 144)`,
  `base = 3000`, exterior depth `1290`.
- Bypasses ALL `ZeroMiddleCases` splits, `Witness`, `Remaining`, `tangent`, and `PM` bounds.
- Price at `A = 1,480,504`: `4,194,552,741,713,265,820 * q` (`B = 19190`, `W ≤ 20708503079`,
  `D = 188784000`, `Hseed = 380105780 * q`).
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

/-! ### Part 1: Plan Constants, `64.30` P64 Allowance Receipt, and Moment Receipts -/

abbrev plan6430 : Plan := ⟨4035, 2580, 1035, 8870, 0, 380000000, 0, 0, 144⟩

def jetcap1Witness (q : ℕ) : CapWitness :=
  ⟨true, 900, 4417776518, 300, 300, 431629, 11034198256,
    if q = 1 then 7354734070 else 11032101104, 0, 0⟩

theorem jetcap1_allowance_receipt (q : ℕ) (hq : q = 1 ∨ q = 2) :
    allowance6430 3000 19190 20708503079 188784000 q (380105780 * q)
      (4194552741713265820 * q) (jetcap1Witness q) = true := by
  rcases hq with rfl | rfl <;> decide +kernel

def cornerH6430 (q : ℕ) (c : Fin 3) : ℕ := ![5*q,41*q,41*q] c
def cornerS6430 (q : ℕ) (c : Fin 3) : ℕ := ![0,0,36*q] c

private theorem loc_3000_2580 :
    rankKerD 3000 2580 = 16106023070 ∧ localMoment 3000 2580 = 48303704445865 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem loc_3000_2579 :
    rankKerD 3000 2579 = 16101433160 ∧ localMoment 3000 2579 = 48282837783205 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem loc_2999_2579 :
    rankKerD 2999 2579 = 16089283070 ∧ localMoment 2999 2579 = 48236418933295 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem loc_4035_2580 :
    rankKerD 4035 2580 = 31451872850 ∧ localMoment 4035 2580 = 114875004680095 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem loc_4033_2579 :
    rankKerD 4033 2579 = 31407696829 ∧ localMoment 4033 2579 = 114660425775147 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem loc_4032_2579 :
    rankKerD 4032 2579 = 31390217492 ∧ localMoment 4032 2579 = 114576531660333 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem loc_3144_2580 :
    rankKerD 3144 2580 = 17910009350 ∧ localMoment 3144 2580 = 55319032020505 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem loc_3142_2579 :
    rankKerD 3142 2579 = 17879125267 ∧ localMoment 3142 2579 = 55193514089163 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

attribute [local irreducible] rankKerD localMoment

/-! ### Part 2: Exact Debt & Exterior Margin Formulas at `A = 1480504` -/

def primaryCoeff6430 (c : Fin 6) : ℤ × ℤ × ℤ :=
  ![(4589910, 16101433160, -20866662660),
    (16740000, 16089283070, -67285512570),
    (16740000, 16089283070, -67285512570),
    (44176021, 31407696829, -214578904948),
    (30884083, 17879125267, -125517931342),
    (61655358, 31390217492, -298473019762)] c

def regularUnits6430 : Fin 6 → ℤ := ![0, 0, 0, 4569525, 0, 0]
def tailColumns6430 : Fin 6 → ℤ := ![0, 0, 0, 0, 402552, 0]
def tailSpectral6430 : Fin 6 → ℤ := ![0, 0, 0, 0, 4786796520, 0]

def exteriorUnits6430 : ℕ := 23091000

private theorem exteriorUnits_eq6430 :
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
      (((((2580 : ℕ) : ℤ) + 3 * i + 1) * (((1 : ℕ) : ℤ) * i + ((8870 + 2580 : ℕ) : ℤ) + 5 * i + 1)))) =
      4786796520 := by
  have h := sum_range_quad6430 144 29555031 49839 18
  have eq : (∑ i ∈ Finset.range 144,
      (((((2580 : ℕ) : ℤ) + 3 * i + 1) * (((1 : ℕ) : ℤ) * i + ((8870 + 2580 : ℕ) : ℤ) + 5 * i + 1)))) =
      ∑ i ∈ Finset.range 144, ((29555031 : ℤ) + (49839 : ℤ) * (i : ℤ) + 18 * (i : ℤ) * (i : ℤ)) := by
    apply Finset.sum_congr rfl; intro i _; push_cast; ring
  rw [eq]
  generalize (∑ i ∈ Finset.range 144, ((29555031 : ℤ) + (49839 : ℤ) * (i : ℤ) + 18 * (i : ℤ) * (i : ℤ))) = v at h ⊢
  norm_num at h
  omega

def debtFormula6430 (q H : ℕ) (n : Fin 6 → ℤ) : ℤ :=
  let T : ℤ := q * plan6430.seed
  ∑ c, n c * ((primaryCoeff6430 c).1 * (T + 1) + (primaryCoeff6430 c).2.1 * H + (primaryCoeff6430 c).2.2 * q +
    regularUnits6430 c * (T + (plan6430.s : ℤ) * H + 1) +
    tailColumns6430 c * (T + 1) + tailSpectral6430 c * H)

private theorem debt_formula_eq6430 (q H : ℕ) (n : Fin 6 → ℕ) :
    classDebt plan6430 q H n = debtFormula6430 q H (fun c => n c) := by
  unfold classDebt debtFormula6430
  apply Finset.sum_congr rfl
  intro c _
  have hp : primaryDebt plan6430 q H c =
      (primaryCoeff6430 c).1 * (q * plan6430.seed + 1) +
      (primaryCoeff6430 c).2.1 * H + (primaryCoeff6430 c).2.2 * q := by
    fin_cases c <;>
      norm_num [primaryDebt, primaryCoeff6430, plan6430, Plan.base, classOrder, classPrimary, classMiss,
        loc_3000_2580.1, loc_3000_2580.2, loc_3000_2579.1, loc_3000_2579.2,
        loc_2999_2579.1, loc_2999_2579.2, loc_4035_2580.1, loc_4035_2580.2,
        loc_4033_2579.1, loc_4033_2579.2, loc_4032_2579.1, loc_4032_2579.2,
        loc_3144_2580.1, loc_3144_2580.2, loc_3142_2579.1, loc_3142_2579.2] <;>
      ring
  have hr : regularDebt plan6430 q H c =
      regularUnits6430 c * (q * plan6430.seed + (plan6430.s : ℤ) * H + 1) := by
    fin_cases c
    · simp [regularDebt, regularUnits6430]
    · simp [regularDebt, regularUnits6430, Plan.base, classPrimary, classMiss]
    · simp [regularDebt, regularUnits6430]
    · change (Fintype.card (B6402RegularSystem.Tests 4035 2580 1035 8870
        (q * 380000000 + 2580 * H)) : ℤ) = 4569525 * ((q : ℤ) * 380000000 + 2580 * H + 1)
      rw [B6402RegularSystem.card_tests 4035 2580 1035 8870 _ (by decide) (by decide)]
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
    · change tailBill 2580 (8870 + 2580) (q * 380000000) H 144 1 =
        402552 * ((q : ℤ) * 380000000 + 1) + 4786796520 * H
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
theorem exterior_pass_of_direct_row (a : Profile) (r B : ℤ) (hb : 0 ≤ B) (upper : a.wf ≤ 5600000)
    (ht : 0 ≤ a.wf - 5242874) (hn0 : 0 ≤ a.n0) (hn1 : 0 ≤ a.n1) (hv : 0 ≤ a.n3)
    (hE : 0 ≤ a.e2) (_hf : 0 ≤ a.e1) (hr : 0 ≤ r) (hfle : a.e1 ≤ a.n1)
    (hZ : 2097176 + 16 * a.n3 + a.e2 + 4 * B ≤ 8 * (a.wf - 5242874) + 12 * a.n0 + 7 * a.n1)
    (hzt : a.tau ≤ a.wf - 5242874)
    (hzsup : a.tau ≤ r + a.n0 + a.n3 + a.e2 + a.e1 + B)
    (hplane : (a.wf - 5242874) + 2 * (a.n0 + a.n1) ≤ 431929)
    (hEv : a.e2 + 3 * a.n3 ≤ 118000) :
    ExteriorLowerPass6430 a r := by
  set t : ℤ := a.wf - 5242874
  have hwf : a.wf = t + 5242874 := by dsimp [t]; omega
  have hWexp : planWidth6430 a.counts =
      13224128639 - 2070 * (a.n0 + a.n1) - 1782 * a.e2 := by
    unfold planWidth6430 Profile.counts plan6430 Plan.base classMiss A6430
    rw [Fin.sum_univ_six]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Nat.cast_ofNat]
    ring
  refine ⟨?_, ?_, ?_⟩
  · -- Source room: 1048575 * (8870 + 2580) + 2580 * tau ≤ planWidth6430 + 2580 * r
    dsimp only
    rw [hWexp]
    change 1048575 * ((8870 : ℤ) + 2580) + a.tau * 2580 ≤ _
    omega
  · -- Cofactor room: 1048575 * (8870 + 2580 - 5) + 2579 * tau ≤ planWidth6430 + 2580 * r - wf
    dsimp only
    rw [hWexp, hwf]
    change 1048575 * ((8870 : ℤ) + 2580 - 5) + a.tau * (2580 - 1) ≤ _
    omega
  · have all := exterior_corners6430 t a.n0 a.n1 a.n3 a.e2 a.tau r B hn0 hn1 hv hE hr hb
      (by omega) hzt (by omega) hZ
    obtain ⟨c0,c1,c2,c3,c4,c5⟩ := all
    intro q hq c
    rcases hq with rfl | rfl <;> fin_cases c
    · have hval : exteriorRaw6430 1 (cornerH6430 1 0) (cornerS6430 1 0) a r =
          -2252126815556710509830 + 8691391286763138 * t + 18464208569790426 * a.n0 + 9230233104690966 * a.n1 - 9811171289051626 * a.n3 + 274870170280134 * a.e2 - 1264683618277240 * a.tau + 1263003963930240 * r := by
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
          -2252705441680037378414 + 8691390463355766 * t + 18464455002478554 * a.n0 + 9230480412185574 * a.n1 - 9810321195575362 * a.n3 + 274881101110254 * a.e2 - 1264786599472600 * a.tau + 1260838970790000 * r := by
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
          -2253067399827791918534 + 8691287482160406 * t + 18464703019942554 * a.n0 + 9230728429649574 * a.n1 - 9810321195575362 * a.n3 + 275094611796654 * a.e2 - 1264580517266680 * a.tau + 1260529847574000 * r := by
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
          -4504253625187914717434 + 17382782550653849 * t + 36928417090990810 * a.n0 + 18460466185092070 * a.n1 - 19622342552283628 * a.n3 + 549740339837244 * a.e2 - 2529367233226280 * a.tau + 2526007924534860 * r := by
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
          -4505410877434568454602 + 17382780903839105 * t + 36928909956367066 * a.n0 + 18460960800081286 * a.n1 - 19620642365331100 * a.n3 + 549762201497484 * a.e2 - 2529573195617000 * a.tau + 2521677938254380 * r := by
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
          -4506134793730077534842 + 17382574941448385 * t + 36929405991295066 * a.n0 + 18461456835009286 * a.n1 - 19620642365331100 * a.n3 + 550189222870284 * a.e2 - 2529161031205160 * a.tau + 2521059691822380 * r := by
        unfold exteriorRaw6430 rawMargin6430 exteriorDelta6430 exteriorSlope6412
          momentFormula debtFormula6430 cornerH6430 cornerS6430
        rw [hWexp, hwf, Fin.sum_univ_six]
        simp only [Profile.counts, primaryCoeff6430, regularUnits6430, tailColumns6430,
          tailSpectral6430, sourceMoments6430, cofactorMoments6430, exteriorUnits6430,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Nat.cast_ofNat]
        ring
      change 0 < exteriorRaw6430 2 (cornerH6430 2 2) (cornerS6430 2 2) a r
      rw [hval]; exact c5

/-! ### Part 4: Surplus, Capture, and Priced Certificate at `A = 1480504` -/

noncomputable def spatialCap6430 {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) : ℕ :=
  2 * (plan6430.base * A6430 + (∑ i, missed plan6430 f i) +
    (plan6430.b + plan6430.boost) * (three f).card) - 1

def NativeExteriorSurplus6430 {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q)
    (d : K[X][X]) (rho : K[X]) : Prop :=
  let S := plan6430.s
  let J := plan6430.J
  let T := q * plan6430.seed
  let H := mixed q f.F
  let W := spatialCap6430 f + 2580 * rho.natDegree
  let R := ↥(regularSites f)
  let E := ↥(exceptionalSites f)
  (∑ i, Fintype.card (Seeds (primary plan6430 f i) S q T)) +
    (∑ i : R, Fintype.card (B6402RegularSystem.Tests (primaryTest plan6430 f i.val) S (missed plan6430 f i.val) J (T + S * H))) +
    Fintype.card (ExceptionalRows E S (J + S) T H (fun e => missed plan6430 f e.val)) +
    Fintype.card (ExteriorTests2 1290 J S (T + S * H) rho.natDegree) +
    Fintype.card (GradedSlots wY (W - f.WF) (S - 1) q (T - H) (J - 4) d.natDegree (seedDegree d)) <
  Fintype.card (GradedSlots wY W S q T J d.natDegree (seedDegree d)) +
    (∑ i, Fintype.card (Seeds (primary plan6430 f i - f.k i) (S - 1) q (T - H))) +
    Fintype.card (ExceptionalColumns E S (J + S) T H (fun e => missed plan6430 f e.val) (fun e => tailDegree f e.val))

def NativeExteriorFactor6430 {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q)
    (d : K[X][X]) (rho : K[X]) : Prop :=
  ∀ u : Global K wY (spatialCap6430 f + 2 * 1290 * rho.natDegree) plan6430.s q (q * plan6430.seed),
    (changedOrdinate (shearRatio d) (source q (q * plan6430.seed) u)).natDegree ≤ plan6430.J →
    exteriorTests2 f.F rho 1290 plan6430.J (q * plan6430.seed + plan6430.s * mixed q f.F) u = 0 →
    spatialEmbed6411 (rho ^ (2 * 1290)) ∣ resultant f.F (source q (q * plan6430.seed) u) 1 plan6430.s

private theorem moments_line6430 (M : Fin 8 → ℕ) (q H h W T tau a k : ℤ) :
    36 * q * momentFormula M W (T - k * H) q h tau a =
      (41 * q - H) * momentFormula M W (T - k * (5 * q)) q 0 tau a +
      (H - 5 * q - h) * momentFormula M W (T - k * (41 * q)) q 0 tau a +
      h * momentFormula M W (T - k * (41 * q)) q (36 * q) tau a := by
  unfold momentFormula
  ring

private theorem exterior_positive6430 (q H h : ℕ) (hq : q = 1 ∨ q = 2) (hi : H ≤ 41 * q)
    (room : h + 5 * q ≤ H) (a : Profile) (r : ℤ)
    (positive : ∀ c : Fin 3, 0 < exteriorRaw6430 q (cornerH6430 q c) (cornerS6430 q c) a r) :
    0 < exteriorRaw6430 q H h a r := by
  have p₀ : 0 < exteriorRaw6430 q (5 * q) 0 a r := positive 0
  have p₁ : 0 < exteriorRaw6430 q (41 * q) 0 a r := positive 1
  have p₂ : 0 < exteriorRaw6430 q (41 * q) (36 * q) a r := positive 2
  have debtLine : 36 * (q : ℤ) * debtFormula6430 q H a.counts =
      (41 * (q : ℤ) - H) * debtFormula6430 q (5 * q) a.counts +
      ((H : ℤ) - 5 * q - h) * debtFormula6430 q (41 * q) a.counts +
      h * debtFormula6430 q (41 * q) a.counts := by
    unfold debtFormula6430
    push_cast
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro c _; ring
  have eq : 36 * (q : ℤ) * rawMargin6430 q H h a =
      (41 * (q : ℤ) - H) * rawMargin6430 q (5 * q) 0 a +
      ((H : ℤ) - 5 * q - h) * rawMargin6430 q (41 * q) 0 a +
      h * rawMargin6430 q (41 * q) (36 * q) a := by
    unfold rawMargin6430
    push_cast
    have lhs := moments_line6430 sourceMoments6430 q H h (planWidth6430 a.counts)
      (q * plan6430.seed) a.tau 1 0
    have rhs := moments_line6430 cofactorMoments6430 q H h (planWidth6430 a.counts - a.wf)
      (q * plan6430.seed) a.tau 2 1
    simp only [zero_mul, sub_zero, one_mul] at lhs rhs
    linear_combination lhs - rhs - 2 * debtLine
  have delta : 36 * (q : ℤ) * exteriorDelta6430 q H h =
      (41 * (q : ℤ) - H) * exteriorDelta6430 q (5 * q) 0 +
      ((H : ℤ) - 5 * q - h) * exteriorDelta6430 q (41 * q) 0 +
      h * exteriorDelta6430 q (41 * q) (36 * q) := by
    unfold exteriorDelta6430 exteriorSlope6412
    push_cast; ring
  have eq' : 36 * (q : ℤ) * exteriorRaw6430 q H h a r =
      (41 * (q : ℤ) - H) * exteriorRaw6430 q (5 * q) 0 a r +
      ((H : ℤ) - 5 * q - h) * exteriorRaw6430 q (41 * q) 0 a r +
      h * exteriorRaw6430 q (41 * q) (36 * q) a r := by
    unfold exteriorRaw6430
    linear_combination eq + r * delta
  have qp : 0 < q := by omega
  have z₀ : 0 ≤ 41 * (q : ℤ) - H := by omega
  have z₁ : 0 ≤ (H : ℤ) - 5 * q - h := by omega
  have z₂ : 0 ≤ (h : ℤ) := by omega
  by_contra! bad
  have left := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 36 * (q : ℤ)) bad
  rcases (show 0 < 41 * (q : ℤ) - H ∨ 0 < (H : ℤ) - 5 * q - h ∨ 0 < (h : ℤ) by omega) with e | e | e
  · have := mul_pos e p₀; have := mul_nonneg z₁ p₁.le; have := mul_nonneg z₂ p₂.le; omega
  · have := mul_nonneg z₀ p₀.le; have := mul_pos e p₁; have := mul_nonneg z₂ p₂.le; omega
  · have := mul_nonneg z₀ p₀.le; have := mul_nonneg z₁ p₁.le; have := mul_pos e p₂; omega

private theorem counts_native6430 {u₀ u₁ : I → K} {q : ℕ} {f : Model u₀ u₁ q}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az) (cap : ∀ i, f.k i ≤ 3) (tau : ℕ) :
    (fun c => (classCount f c : ℤ)) = (nativeProfile d tau).counts := by
  obtain ⟨a₀, a₁, a₂, a₃⟩ := same_counts d cap
  obtain ⟨c₀, c₁, c₂, c₃, c₄, c₅⟩ := class_counts f cap
  have cOne := c₁.trans (B6407LowTangent.regular_one_count f)
  have fin : (B6407BetaMarked.finiteOnes f).card = (nativeFiniteOneSites d.D).card := by
    have b : B6407BetaMarked.finiteOnes f =
        (Finset.univ.filter fun i => f.k i = 1 ∧ B6407LabelFibre.exceptional f i) := by
      simp only [B6407BetaMarked.finiteOnes, ite_true]
    exact congrArg Finset.card (b.trans (native_representative_marker_sites d).1.symm)
  have exc := B6407H16Total.exceptional_eq_native d
  have regLe : (regular f).card ≤ count f.k 2 := by
    unfold regular count
    exact Finset.card_le_card (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.1⟩)
  have regEq : (regular f).card + B6407H16Total.nativeExceptional d.D = d.D.n2 := by
    have c : (regular f).card ≤ d.D.n2 := regLe.trans (le_of_eq a₂.symm)
    have ex : d.D.n2 - (regular f).card = B6407H16Total.nativeExceptional d.D :=
      (congrArg (fun n : ℕ => n - (regular f).card) a₂).trans exc
    omega
  have finLe : (nativeFiniteOneSites d.D).card ≤ d.D.n1 := finiteOnes_le d.D
  have all := d.D.n_sum_eq_N
  change d.D.n0 + d.D.n1 + d.D.n2 + d.D.n3 = 2097152 at all
  funext c
  fin_cases c
  · change (classCount f 0 : ℤ) = d.D.n0; exact congrArg Int.ofNat (c₀.trans a₀.symm)
  · change (classCount f 1 : ℤ) = (d.D.n1 : ℤ) - (nativeFiniteOneSites d.D).card
    rw [cOne, ← a₁, fin, Nat.cast_sub finLe]
  · change (classCount f 2 : ℤ) = (nativeFiniteOneSites d.D).card
    exact congrArg Int.ofNat (c₂.trans fin)
  · change (classCount f 3 : ℤ) = 2097152 - (d.D.n0 : ℤ) - d.D.n1 - d.D.n3 - B6407H16Total.nativeExceptional d.D
    rw [c₃]; omega
  · change (classCount f 4 : ℤ) = B6407H16Total.nativeExceptional d.D
    exact congrArg Int.ofNat (c₄.trans exc)
  · change (classCount f 5 : ℤ) = d.D.n3
    exact congrArg Int.ofNat (c₅.trans a₃.symm)

private theorem width_native6430 {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q)
    (cap : ∀ i, f.k i ≤ 3) :
    (spatialCap6430 f : ℤ) = planWidth6430 (fun c => classCount f c) := by
  have hmiss : (∑ i, missed plan6430 f i) = ∑ c, classCount f c * classMiss plan6430 c := by
    have hre : (∑ i, missed plan6430 f i) = ∑ i, classMiss plan6430 (pointClass f i) :=
      Finset.sum_congr rfl (fun i _ => (classify_site plan6430 f i (cap i)).2.1.symm)
    rw [hre]
    exact sum_class f (classMiss plan6430)
  have h3 : (three f).card = classCount f 5 := by
    have same : three f = Finset.univ.filter (fun i => f.k i = 3) := by ext i; simp [three]
    exact (congrArg Finset.card same).trans (class_counts f cap).2.2.2.2.2.symm
  have hpos : 1 ≤ 2 * (plan6430.base * A6430 + (∑ i, missed plan6430 f i) +
      (plan6430.b + plan6430.boost) * (three f).card) := by
    have h1 : 1 ≤ plan6430.base * A6430 := by decide
    omega
  unfold spatialCap6430 planWidth6430
  rw [Nat.cast_sub hpos, hmiss, h3]
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_sum, Nat.cast_ofNat, Nat.cast_one]

theorem surplus_of_exterior_pass6430 {u₀ u₁ : I → K} {q : ℕ} (hq : q = 1 ∨ q = 2)
    (f : Model u₀ u₁ q) (height : mixed q f.F ≤ 41 * q)
    {z : K} {P : K[X]} {Az : Finset I} (native : NativeAt f z P Az)
    (cap : ∀ i, f.k i ≤ 3) (d : K[X][X]) (red : IsReduced ((f.F.coeff 1).coeff 4) d)
    (rho : K[X]) (pass : ExteriorLowerPass6430 (nativeProfile native d.natDegree) rho.natDegree) :
    NativeExteriorSurplus6430 f d rho := by
  let p := plan6430
  let H := mixed q f.F
  let h := seedDegree d
  let tau := d.natDegree
  let r := rho.natDegree
  let W := spatialCap6430 f + 2580 * r
  let T := q * p.seed
  let a := nativeProfile native tau
  have wEq : (W : ℤ) = planWidth6430 a.counts + 2580 * (r : ℤ) := by
    dsimp only [W]
    push_cast
    rw [← counts_native6430 native cap tau, width_native6430 f cap]
  have aW : a.wf = (f.WF : ℤ) := by simp only [a, nativeProfile, native.weight]
  have aT : a.tau = (tau : ℤ) := rfl
  have hrooms : f.WF ≤ W ∧ 1048575 * (p.J + p.s) + tau * p.s ≤ W ∧
      1048575 * (p.J - 4 + (p.s - 1)) + tau * (p.s - 1) ≤ W - f.WF := by
    have sr := pass.1
    have cr := pass.2.1
    rw [← wEq, aT] at sr
    rw [← wEq, aW, aT] at cr
    dsimp only [p, plan6430] at sr cr ⊢
    omega
  obtain ⟨wle, sr, cr⟩ := hrooms
  have hshape := (factor_shear_of_reduction f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).2.2
  have hseedRooms : H ≤ T ∧ q * (p.J + p.s) + h * p.s ≤ T + 1 ∧
      q * (p.J - 4 + (p.s - 1)) + h * (p.s - 1) ≤ T - H + 1 := by
    dsimp only [T, p, plan6430, H, h] at *
    rcases hq with rfl | rfl <;> omega
  obtain ⟨hT, ss, cs⟩ := hseedRooms
  have pos := exterior_positive6430 q H h hq height hshape a r (pass.2.2 q hq)
  have src := (rectangle_bounds 1048575 W p.s q T p.J tau h (by decide) sr ss).1
  have cof := (rectangle_bounds 1048575 (W - f.WF) (p.s - 1) q (T - H) (p.J - 4) tau h (by decide) cr cs).2
  have hsrcEq : rectangleDimension 1048575 W p.s q T p.J tau h 1 =
      momentFormula sourceMoments6430 W ((q : ℤ) * p.seed) q h tau 1 := by
    change rectangleDimension 1048575 W 2580 q (q * 380000000) 8870 tau h 1 =
      momentFormula sourceMoments6430 W ((q : ℤ) * 380000000) q h tau 1
    have ht : ((q * 380000000 : ℕ) : ℤ) = (q : ℤ) * 380000000 := by push_cast; rfl
    rw [← ht]
    exact (rectangle_moment_formula 1048575 W 2580 q (q * 380000000) 8870 tau h 1 (by decide) (by decide)).trans
      (congrArg (fun m => momentFormula m W (q * 380000000 : ℕ) q h tau 1) source6430_receipt)
  have hcofEq : rectangleDimension 1048575 (W - f.WF) (p.s - 1) q (T - H) (p.J - 4) tau h 2 =
      momentFormula cofactorMoments6430 ((W : ℤ) - f.WF) ((q : ℤ) * p.seed - H) q h tau 2 := by
    change rectangleDimension 1048575 (W - f.WF) 2579 q (q * 380000000 - H) 8866 tau h 2 =
      momentFormula cofactorMoments6430 ((W : ℤ) - f.WF) ((q : ℤ) * 380000000 - H) q h tau 2
    have ht : ((q * 380000000 - H : ℕ) : ℤ) = (q : ℤ) * 380000000 - H := by
      rw [Nat.cast_sub hT, Nat.cast_mul, Nat.cast_ofNat]
    rw [← Nat.cast_sub wle, ← ht]
    exact (rectangle_moment_formula 1048575 (W - f.WF) 2579 q (q * 380000000 - H) 8866 tau h 2 (by decide) (by decide)).trans
      (congrArg (fun m => momentFormula m (W - f.WF : ℕ) (q * 380000000 - H : ℕ) q h tau 2) cofactor6430_receipt)
  rw [hsrcEq] at src
  rw [hcofEq] at cof
  have hprim : ∀ i : I, primary p f i ≤ 5500 := by
    intro i; unfold B6407ZeroMiddleHybrid.primary missed; dsimp only [p, plan6430, Plan.base]; split_ifs <;> decide
  have debt := native_debt_le p f cap H hT (by decide)
    (fun i => by have := hprim i; dsimp only [p, plan6430] at *; rcases hq with rfl | rfl <;> omega)
    (fun i => by have := hprim i; have := Nat.sub_le (primary p f i) (f.k i); dsimp only [p, plan6430] at *; rcases hq with rfl | rfl <;> omega)
  have de : classDebt p q H (classCount f) ≤ debtFormula6430 q H a.counts :=
    le_of_eq ((debt_formula_eq6430 q H (classCount f)).trans
      (congrArg (debtFormula6430 q H) (counts_native6430 native cap tau)))
  have debt' := le_trans debt de
  let extRows := Fintype.card (ExteriorTests2 1290 p.J p.s (T + p.s * H) r)
  have eRows : (extRows : ℤ) = (exteriorUnits6430 : ℤ) * ((q : ℤ) * p.seed + (p.s : ℤ) * H + 1) * r := by
    dsimp only [extRows, T, p]
    rw [exteriorTests2_card, exteriorUnits_eq6430]
    push_cast; rfl
  have hwfEq : momentFormula sourceMoments6430 W ((q : ℤ) * p.seed) q h tau 1 -
      momentFormula cofactorMoments6430 ((W : ℤ) - f.WF) ((q : ℤ) * p.seed - H) q h tau 2 -
      2 * debtFormula6430 q H a.counts - 2 * (extRows : ℤ) = exteriorRaw6430 q H h a r := by
    unfold exteriorRaw6430 rawMargin6430 exteriorDelta6430 exteriorSlope6412 momentFormula
    rw [wEq, ← aW, ← aT, eRows]
    ring
  have hpos' : 0 < momentFormula sourceMoments6430 W ((q : ℤ) * p.seed) q h tau 1 -
      momentFormula cofactorMoments6430 ((W : ℤ) - f.WF) ((q : ℤ) * p.seed - H) q h tau 2 -
      2 * debtFormula6430 q H a.counts - 2 * (extRows : ℤ) := hwfEq.symm ▸ pos
  dsimp only [NativeExteriorSurplus6430]
  rw [gradedCount_card wY (spatialCap6430 f + 2580 * rho.natDegree - f.WF) (plan6430.s - 1) q
      (q * plan6430.seed - mixed q f.F) (plan6430.J - 4) d.natDegree (seedDegree d) (by decide : 1 < wY),
    gradedCount_card wY (spatialCap6430 f + 2580 * rho.natDegree) plan6430.s q
      (q * plan6430.seed) plan6430.J d.natDegree (seedDegree d) (by decide : 1 < wY)]
  dsimp only [p, T, H, h, tau, r, W, extRows, plan6430] at src cof debt' hpos' ⊢
  dsimp only [wY]
  apply Int.ofNat_lt.mp
  simp only [Nat.cast_add]
  linarith only [src, cof, debt', hpos']

private theorem ext_tail_at6430 {u₀ u₁ : I → K} {q H : ℕ} (f : Model u₀ u₁ q)
    (height : mixed q f.F ≤ H) (mid : (f.F.coeff 1).coeff 2 = 0) (i : I) (hi : i ∈ exceptionalSites f) :
    ∃ L : Fibre K, L ≠ 0 ∧ Bounds L 0 (tailDegree f i) H ∧
      (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) f.fc).coeff 0 =
        (X : Fibre K) ^ (tailPower f i) * L := by
  obtain ⟨ord, ex⟩ := (Finset.mem_filter.mp hi).2
  rcases ord with one | two
  · obtain ⟨L, n, cap, eq⟩ := exceptional_fibre f height i ex
    have h1 : 5 - (2 * f.k i - 1) = tailDegree f i := by simp [tailDegree, one]
    have h2 : 2 * f.k i - 1 = tailPower f i := by simp [tailPower, one]
    rw [h1] at cap
    rw [h2] at eq
    exact ⟨L, n, cap, eq⟩
  · obtain ⟨L, n, cap, eq⟩ := exceptional_two_of_zero_middle f height mid i two ex
    have h1 : 1 = tailDegree f i := by unfold tailDegree; rw [ite_eq_right (fun h => by omega)]
    have h2 : 4 = tailPower f i := by unfold tailPower; rw [ite_eq_right (fun h => by omega)]
    rw [h1] at cap
    rw [h2] at eq
    exact ⟨L, n, cap, eq⟩

private theorem ext_regular_sum_gen {u₀ u₁ : I → K} {q : ℕ} (p : Plan) (hr : p.r = 0)
    (f : Model u₀ u₁ q) (T H : ℕ) :
    (∑ r : ↥(regular f), Fintype.card (B6402RegularSystem.Tests (primary p f r.val) p.s p.b p.J (T + p.s * H))) =
      (∑ i : ↥(regularSites f), Fintype.card (B6402RegularSystem.Tests (primaryTest p f i.val) p.s (missed p f i.val) p.J (T + p.s * H))) := by
  classical
  rw [Finset.sum_coe_sort (regular f) (fun i : I => Fintype.card (B6402RegularSystem.Tests (primary p f i) p.s p.b p.J (T + p.s * H)))]
  rw [Finset.sum_coe_sort (regularSites f) (fun i : I => Fintype.card (B6402RegularSystem.Tests (primaryTest p f i) p.s (missed p f i) p.J (T + p.s * H)))]
  have sub : regular f ⊆ regularSites f := fun i hi => by
    obtain ⟨_, hk, hreg⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr hk, hreg⟩
  calc
    _ = ∑ i ∈ regular f, Fintype.card (B6402RegularSystem.Tests (primaryTest p f i) p.s (missed p f i) p.J (T + p.s * H)) := by
      apply Finset.sum_congr rfl
      intro i hi
      obtain ⟨_, hk, hreg⟩ := Finset.mem_filter.mp hi
      simp [primaryTest, missed, hk, hreg]
    _ = _ := by
      apply Finset.sum_subset sub
      intro i hi hnot
      obtain ⟨_, h12, hreg⟩ := Finset.mem_filter.mp hi
      rcases h12 with h1 | h2
      · have hm : missed p f i = 0 := by simp [missed, h1, hreg, hr]
        rw [hm]; simp [B6402RegularSystem.Tests, B6402RegularSystem.Slice]
      · exact (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2, hreg⟩)).elim

private theorem model_exterior_capture_gen {u₀ u₁ : I → K} {q : ℕ}
    (p : Plan) (hr : p.r = 0) (hs : 1 ≤ p.s) (room : 4 ≤ p.J + p.s) (old depthE : ℕ)
    (f : Model u₀ u₁ q)
    (mid : (f.F.coeff 1).coeff 2 = 0) (d : K[X][X]) (red : IsReduced ((f.F.coeff 1).coeff 4) d)
    (hH : mixed q f.F ≤ q * p.seed) (wf : wY - 1 ≤ f.WF)
    (rho : K[X]) (pn : rho ≠ 0) (away : ∀ i : I, rho.eval (BinaryIRSProfile.domain i) ≠ 0)
    (jetFactor : ∀ u : Global K wY (old + 2 * depthE * rho.natDegree) p.s q (q * p.seed),
      (changedOrdinate (shearRatio d) (source q (q * p.seed) u)).natDegree ≤ p.J →
      exteriorTests2 f.F rho depthE p.J (q * p.seed + p.s * mixed q f.F) u = 0 →
      spatialEmbed6411 (rho ^ (2 * depthE)) ∣ resultant f.F (source q (q * p.seed) u) 1 p.s)
    (test :
      (∑ i, Fintype.card (Seeds (primary p f i) p.s q (q * p.seed))) +
        (∑ i : ↥(regularSites f), Fintype.card (B6402RegularSystem.Tests (primaryTest p f i.val) p.s (missed p f i.val) p.J (q * p.seed + p.s * mixed q f.F))) +
        Fintype.card (ExceptionalRows (↥(exceptionalSites f)) p.s (p.J + p.s) (q * p.seed) (mixed q f.F) (fun e => missed p f e.val)) +
        Fintype.card (ExteriorTests2 depthE p.J p.s (q * p.seed + p.s * mixed q f.F) rho.natDegree) +
        Fintype.card (GradedSlots wY (old + 2 * depthE * rho.natDegree - f.WF) (p.s - 1) q (q * p.seed - mixed q f.F) (p.J - 4) d.natDegree (seedDegree d)) <
      Fintype.card (GradedSlots wY (old + 2 * depthE * rho.natDegree) p.s q (q * p.seed) p.J d.natDegree (seedDegree d)) +
        (∑ i, Fintype.card (Seeds (primary p f i - f.k i) (p.s - 1) q (q * p.seed - mixed q f.F))) +
        Fintype.card (ExceptionalColumns (↥(exceptionalSites f)) p.s (p.J + p.s) (q * p.seed) (mixed q f.F) (fun e => missed p f e.val) (fun e => tailDegree f e.val))) :
    ∃ (Q : BiPoly (Polynomial K)) (E : Finset K), Q ≠ 0 ∧ Q.natDegree ≤ p.J + 4 * p.s ∧
      E.card ≤ 2097152 * mixed q f.F ∧
      (∀ j a, ((Q.coeff j).coeff a).natDegree ≤ q * p.seed + p.s * mixed q f.F) ∧
      weightedSupportDegree Q wY + 2 * p.b * (regular f).card ≤
        old + p.s * (f.WF - (wY - 1)) ∧
      (∀ i, resultantOrder (primary p f i) (f.k i) p.s ≤
        lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) + (if i ∈ regular f then 2 * p.b else 0)) ∧
      ∀ z ∉ E, ∀ (P : K[X]) (fits : Finset I), P.natDegree ≤ wY → evalContact (evalZContact f.F z) P = 0 →
        (∀ i, i ∈ fits ↔ P.eval (BinaryIRSProfile.domain i) = (linePow u₀ u₁ q i).eval z) →
        IsCoprime rho (((evalZContact f.F z).coeff 1).eval P) →
        old < (∑ i, if i ∈ fits then 2 * primary p f i else 2 * missed p f i) →
        BCHKSSubstitutionVanish.triEval Q z P = 0 := by
  classical
  let R := ↥(regular f)
  let E := ↥(exceptionalSites f)
  let reg : R → I := Subtype.val
  let ex : E → I := Subtype.val
  choose L Ln Lb Lf using fun e : E => ext_tail_at6430 f le_rfl mid e.val e.property
  have cover (i : I) (hi : i ∈ regular f) : ∃ r : R, reg r = i ∧ p.b = p.b := ⟨⟨i, hi⟩, rfl, rfl⟩
  have mark (i : I) (n : missed p f i ≠ 0) :
      (∃ r : R, reg r = i ∧ p.b = missed p f i) ∨
        (∃ e : E, ex e = i ∧ missed p f (ex e) = missed p f i) := by
    rcases missed_site p f i n with r | e
    · obtain ⟨_, h12, hreg⟩ := Finset.mem_filter.mp r
      rcases h12 with h1 | h2
      · exact (n (by simp [missed, h1, hreg, hr])).elim
      · have hm : missed p f i = p.b := by simp [missed, h2, hreg]
        exact Or.inl ⟨⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2, hreg⟩⟩, rfl, hm.symm⟩
    · exact Or.inr ⟨⟨i, e⟩, rfl, rfl⟩
  have budget : (∑ i, Fintype.card (Seeds (primary p f i) p.s q (q * p.seed))) +
      (∑ r : R, Fintype.card (B6402RegularSystem.Tests (primary p f r.val) p.s p.b p.J (q * p.seed + p.s * mixed q f.F))) +
      Fintype.card (ExceptionalRows E p.s (p.J + p.s) (q * p.seed) (mixed q f.F) (fun e => missed p f e.val)) +
      Fintype.card (ExteriorTests2 depthE p.J p.s (q * p.seed + p.s * mixed q f.F) rho.natDegree) +
      Fintype.card (GradedSlots wY (old + 2 * depthE * rho.natDegree - wdeg wY f.F) (p.s - 1) q (q * p.seed - mixed q f.F) (p.J - 4) d.natDegree (seedDegree d)) <
    Fintype.card (GradedSlots wY (old + 2 * depthE * rho.natDegree) p.s q (q * p.seed) p.J d.natDegree (seedDegree d)) +
      (∑ i, Fintype.card (Seeds (primary p f i - f.k i) (p.s - 1) q (q * p.seed - mixed q f.F))) +
      Fintype.card (ExceptionalColumns E p.s (p.J + p.s) (q * p.seed) (mixed q f.F) (fun e => missed p f e.val) (fun e => tailDegree f e.val)) := by
    rw [ext_regular_sum_gen p hr f (q * p.seed) (mixed q f.F), f.fw]
    exact test
  have cap := (factor_shear_of_reduction f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).1
  obtain ⟨Q, drop, qn, qd, loss, seed, wt, ord, capture⟩ := interpolate_cleared_exterior6419
    (w := wY) (W := old + 2 * depthE * rho.natDegree) (WF := f.WF) (s := p.s) (T := q * p.seed)
    (H := mixed q f.F) (J := p.J) (JB := p.J + p.s) (by decide) hs hH (Or.inr le_rfl)
    BinaryIRSProfile.domain (linePow u₀ u₁ q) reg ex
    (regular f) p.b f.k (primary p f) (missed p f) (fun _ => p.b) (fun e => missed p f e.val)
    (fun e => tailPower f e.val) cover mark f.fc f.F f.eq le_rfl f.irreducible
    f.slope f.invariant f.fw.le wf f.quartic f.ord f.degree f.lifted f.exactOrd
    (B6407HybridP64.linePow_natDegree_le u₀ u₁ q) d red.1 red.2.1 cap
    (fun r => (Finset.mem_filter.mp r.property).2.1) (fun r => (Finset.mem_filter.mp r.property).2.2)
    L (fun e => tailDegree f e.val)
    (fun e => (show tailDegree f e.val ≤ 4 by unfold tailDegree; split_ifs <;> decide).trans room)
    Ln (fun e => by unfold tailPower; split_ifs <;> decide) Lb Lf rho pn away depthE old
    rfl jetFactor budget
  have card : Fintype.card R ≤ 2097152 := by
    rw [Fintype.card_coe]
    exact (Finset.card_le_univ _).trans (le_of_eq BinaryLargeGap.index_card)
  exact ⟨Q, drop, qn, qd, loss.trans (Nat.mul_le_mul_right _ card), seed, wt, ord, capture⟩

/-- Priced `JetCap1` certificate at `A = 1,480,504` (`4,194,552,741,713,265,820 * q` via
`jetcap1_allowance_receipt`). -/
def JetCap1Certificate6430 (u₀ u₁ : I → K) (q : ℕ) (S : Finset K) (P : K → K[X]) (Az : K → Finset I) : Prop :=
  ∃ (Q : BiPoly (Polynomial K)) (E : Finset K), Q ≠ 0 ∧ Q.natDegree ≤ 19190 ∧
    E.card ≤ 2097152 * (41 * q) + 10000000000000000 * q ∧
    (∀ j a, ((Q.coeff j).coeff a).natDegree ≤ 380105780 * q) ∧
    weightedSupportDegree Q wY ≤ 20708503079 ∧
    (∀ z ∈ S, z ∉ E → BCHKSSubstitutionVanish.triEval Q z (P z) = 0) ∧
    (∀ z ∈ S, (weightedSupportDegree Q wY : ℤ) -
      (∑ i ∈ Az z, (lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) : ℤ)) +
      2 * (3000 : ℤ) * ((Az z).card - (A6430 : ℤ)) ≤ 188784000)

private theorem native_load6430 {u₀ u₁ : I → K} {q : ℕ} {f : Model u₀ u₁ q}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az) (agreement : A6430 ≤ Az.card) :
    spatialCap6430 f < ∑ i, if i ∈ Az then 2 * primary plan6430 f i else 2 * missed plan6430 f i := by
  have hsub : three f ⊆ Az := B6407BetaMarked.all_three_fits d
  have hsplit (i : I) :
      (if i ∈ Az then 2 * primary plan6430 f i else 2 * missed plan6430 f i) =
      (if i ∈ Az then 2 * plan6430.base else 0) + 2 * missed plan6430 f i +
        (if i ∈ three f then 2 * (plan6430.b + plan6430.boost) else 0) := by
    by_cases hf : i ∈ Az
    · unfold B6407ZeroMiddleHybrid.primary
      have h3 : (f.k i = 3) ↔ i ∈ three f := by simp [three]
      simp only [hf, ite_true, h3]
      split_ifs <;> ring
    · have n3 : i ∉ three f := fun h => hf (hsub h)
      simp [hf, n3]
  simp only [hsplit, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
    Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
  unfold spatialCap6430
  have hbase : 0 < plan6430.base * A6430 := by decide
  have hmul : plan6430.base * A6430 ≤ plan6430.base * Az.card := Nat.mul_le_mul_left _ agreement
  rw [← Finset.mul_sum]
  dsimp only [plan6430, Plan.base, A6430] at hbase hmul ⊢
  omega

private theorem jetcap1_wmax_aux (w reg ex3 ex2 wf : ℕ) (hwf : wf ≤ 5600000)
    (hev : ex2 + 3 * ex3 ≤ 118000) (hv : ex3 ≤ 40000)
    (h : w + 2 * 1035 * reg ≤
      2 * (3000 * 1480504 + (1035 * reg + 144 * ex2) + (1035 + 0) * ex3) - 1 +
      2580 * (wf - 1048574)) : w ≤ 20708503079 := by omega

private theorem jetcap1_wtZ_aux (w reg ex3 ex2 wf : ℕ) (hwf : 1048574 ≤ wf)
    (h : w + 2 * 1035 * reg ≤
      2 * (3000 * 1480504 + (1035 * reg + 144 * ex2) + (1035 + 0) * ex3) - 1 +
      2580 * (wf - 1048574)) :
    (w : ℤ) + 2070 * (reg : ℤ) ≤
      2 * (3000 * (1480504 : ℤ) + 1035 * (reg : ℤ) + 144 * (ex2 : ℤ) + 1035 * (ex3 : ℤ)) - 1 +
      2580 * ((wf : ℤ) - 1048574) := by omega

/-- Core `64.30` single `JetCap1` payer: given ANY exterior locator package `(rho, bad, units, jetFactor)`
and the fourth normal form at anchor `d`, produces the full `JetCap1Certificate6430` at `A = 1,480,504`
with ZERO `ZeroMiddleCases`, ZERO `Witness`/`Remaining`, ZERO tangent/PM bounds. -/
theorem exterior_jetcap1_certificate_6430 {u₀ u₁ : I → K} {q : ℕ} (hq : q = 1 ∨ q = 2)
    (f : Model u₀ u₁ q) (wfLo : 5242874 ≤ f.WF) (wfHi : f.WF ≤ 5600000)
    (height : mixed q f.F ≤ 41 * q) (kcap : ∀ i, f.k i ≤ 3)
    (plane : (f.WF - 5242874) + 2 * (count f.k 0 + count f.k 1) ≤ 431929)
    (evCap : B6407H16Total.exceptionalCount f + 3 * (three f).card ≤ 118000)
    (vCap : (three f).card ≤ 40000)
    (S : Finset K) (P : K → K[X]) (Az : K → Finset I)
    (native : ∀ t ∈ S, Nonempty (NativeAt f t (P t) (Az t)))
    (agreement : ∀ t ∈ S, A6430 ≤ (Az t).card)
    (gap : ∀ t ∈ S, G_val f.WF f.k (Az t) < 60001)
    {z : K} (hz : z ∈ S) (d : NativeAt f z (P z) (Az z))
    (s : KerD45Syzygy d.D) (mid : d.D.gj 1 = 0) (mzero : (f.F.coeff 1).coeff 2 = 0)
    (R T : FractionRing K[X])
    (normal : (d.D.f1.map planeMap).eval (planeValue s) / planeMap (d.D.gj 2) =
      (planeMap Ndom) ^ 3 * R ^ 4 + (planeMap Ndom) ^ 4 * T ^ 4)
    (den : K[X][X]) (red : IsReduced ((f.F.coeff 1).coeff 4) den) (stable : tax d.D = den.natDegree)
    (rho : K[X]) (pn : rho ≠ 0) (away : ∀ i : I, rho.eval (BinaryIRSProfile.domain i) ≠ 0)
    (supply : ExteriorLoss6430 d.D rho.natDegree)
    (bad : Finset K) (badCard : bad.card ≤ 10000000000000000 * q)
    (units : ∀ t ∈ S, t ∉ bad → IsCoprime rho (((evalZContact f.F t).coeff 1).eval (P t)))
    (jetFactor : NativeExteriorFactor6430 f den rho) :
    JetCap1Certificate6430 u₀ u₁ q S P Az := by
  have dcap : ∀ i, d.D.k i ≤ 3 := fun i => d.orders.symm ▸ kcap i
  obtain ⟨c0, c1, _, c3⟩ := same_counts d kcap
  have hExEq : B6407H16Total.exceptionalCount f = exceptional d.D := B6407H16Total.exceptional_eq_native d
  have h3eq : (three f).card = count f.k 3 := by
    unfold three count; congr 1
  have hPlaneD : (d.D.W_F - 5242874) + 2 * (d.D.n0 + d.D.n1) ≤ 431929 := by
    rw [d.weight, c0, c1]; exact plane
  have hEvD : exceptional d.D + 3 * d.D.n3 ≤ 118000 := by
    rw [← hExEq, c3, ← h3eq]; exact evCap
  obtain ⟨B,_,countB,common⟩ := supply
  have hZ := B6430ZeroMiddleDirect.zero_middle_exterior_row s mid dcap R T normal B common
  have hwD : 5242874 ≤ d.D.W_F := by rw [d.weight]; exact wfLo
  have taxB : tax d.D ≤ rho.natDegree + d.D.n0 + finiteOnes d.D + exceptional d.D + d.D.n3 + B.card := countB
  have hDegG2 : (d.D.gj 2).natDegree ≤ d.D.W_F - 5242874 := by
    have h := d.D.natDegree_gj_le 2
    have hw5 : (2 * ((2 : Fin 3) : ℕ) + 1) * wY = 5242875 := by decide
    rw [hw5] at h
    have hsub : d.D.W_F + 1 - 5242875 = d.D.W_F - 5242874 := Nat.succ_sub_succ d.D.W_F 5242874
    exact hsub ▸ h
  have hzt : tax d.D ≤ d.D.W_F - 5242874 := by
    have hden : (denominator (d.D.gj 2)).natDegree ≤ (d.D.gj 2).natDegree := by
      obtain ⟨g, gn, _, fact⟩ := B6407ExteriorHasse.denominator_factor (d.D.gj 2) d.D.g2_ne_zero
      have hdn : denominator (d.D.gj 2) ≠ 0 := fun h => d.D.g2_ne_zero (by simpa [h] using fact.symm)
      have hd := congrArg Polynomial.natDegree fact
      rw [Polynomial.natDegree_mul gn hdn] at hd
      omega
    exact hden.trans hDegG2
  have hpass : ExteriorLowerPass6430 (nativeProfile d den.natDegree) rho.natDegree := by
    apply exterior_pass_of_direct_row (nativeProfile d den.natDegree) rho.natDegree B.card
    · exact Int.natCast_nonneg _
    · simp only [nativeProfile,d.weight]; omega
    · simp only [nativeProfile]; rw [d.weight]; omega
    · simp only [nativeProfile]; exact Int.natCast_nonneg _
    · simp only [nativeProfile]; exact Int.natCast_nonneg _
    · simp only [nativeProfile]; exact Int.natCast_nonneg _
    · simp only [nativeProfile]; exact Int.natCast_nonneg _
    · simp only [nativeProfile]; exact Int.natCast_nonneg _
    · exact Int.natCast_nonneg _
    · simp only [nativeProfile]; exact_mod_cast finiteOnes_le d.D
    · simp only [nativeProfile]; omega
    · simp only [nativeProfile, ← stable]; rw [d.weight] at hzt ⊢; omega
    · simp only [nativeProfile, ← stable]; unfold exceptional finiteOnes at taxB; omega
    · simp only [nativeProfile]
      have hw : 5242874 ≤ d.D.W_F := by rw [d.weight]; exact wfLo
      have h1 : ((d.D.W_F - 5242874 : ℕ) : ℤ) + 2 * ((d.D.n0 : ℤ) + d.D.n1) ≤ 431929 := by
        exact_mod_cast hPlaneD
      rwa [Nat.cast_sub hw] at h1
    · simp only [nativeProfile]; unfold exceptional at hEvD; exact_mod_cast hEvD
  have hsurp := surplus_of_exterior_pass6430 hq f height d kcap den red rho hpass
  have hH : mixed q f.F ≤ q * plan6430.seed :=
    height.trans (by simpa only [Nat.mul_comm 41 q] using Nat.mul_le_mul_left q (by decide : 41 ≤ plan6430.seed))
  have hwf : wY - 1 ≤ f.WF := (by decide : wY - 1 ≤ 5242874).trans wfLo
  obtain ⟨Q, Eold, qn, qd, lossOld, seed, wt, ord, capture⟩ :=
    model_exterior_capture_gen plan6430 rfl (by decide) (by decide) (spatialCap6430 f) 1290
      f mzero den red hH hwf rho pn away jetFactor
      (by rw [show 2 * 1290 = 2580 by decide]; exact hsurp)
  have qd' : Q.natDegree ≤ 19190 := qd.trans (by decide : plan6430.J + 4 * plan6430.s ≤ 19190)
  let E := Eold ∪ bad
  have hLoss : E.card ≤ 2097152 * (41 * q) + 10000000000000000 * q :=
    (Finset.card_union_le Eold bad).trans
      (Nat.add_le_add (lossOld.trans (Nat.mul_le_mul_left 2097152 height)) badCard)
  have hSeed : ∀ j a, ((Q.coeff j).coeff a).natDegree ≤ 380105780 * q := by
    intro j a
    have h2 : q * plan6430.seed + plan6430.s * mixed q f.F ≤ 380105780 * q := by
      change q * 380000000 + 2580 * mixed q f.F ≤ 380105780 * q; omega
    exact (seed j a).trans h2
  have hEx2Eq : (ex2 f).card = B6407H16Total.exceptionalCount f := by
    have h1 := (class_counts f kcap).2.2.2.2.1
    have h2 : ex2 f = classSites f 4 := by
      unfold ex2 classSites
      apply Finset.filter_congr
      intro i _
      have hk := kcap i
      interval_cases h : f.k i <;> by_cases e : B6407LabelFibre.exceptional f i <;>
        simp [pointClass, h, e]
    rw [h2]; exact h1
  have hms : (∑ i, missed plan6430 f i) = 1035 * (regular f).card + 144 * (ex2 f).card := by
    simpa only [plan6430, Nat.zero_mul, Nat.add_zero] using missed_sum_r0 plan6430 rfl f kcap
  have hbase3000 : plan6430.base = 3000 := by decide
  have hw1 : wY - 1 = 1048574 := by decide
  have hWmax : weightedSupportDegree Q wY ≤ 20708503079 := by
    unfold spatialCap6430 at wt
    rw [hms, hbase3000, hw1] at wt
    dsimp only [plan6430, A6430] at wt
    have hev' : (ex2 f).card + 3 * (three f).card ≤ 118000 := by rw [hEx2Eq]; exact evCap
    exact jetcap1_wmax_aux _ _ _ _ _ wfHi hev' vCap wt
  have hRoot : ∀ t ∈ S, t ∉ E → BCHKSSubstitutionVanish.triEval Q t (P t) = 0 := by
    intro t ht he
    obtain ⟨b⟩ := native t ht
    have pd : (P t).natDegree ≤ wY := b.message ▸ b.D.hPdeg
    have eq : evalContact (evalZContact f.F t) (P t) = 0 := by
      rw [← b.message, ← b.contact]
      unfold B6407Table4Common.KerD45Data.F
      exact b.D.hFvan
    have fit (i : I) : i ∈ Az t ↔ (P t).eval (BinaryIRSProfile.domain i) = (linePow u₀ u₁ q i).eval t := by
      rw [eval_linePow, ← b.fitSet, b.fullFits, b.message, b.received]
    exact capture t (fun h => he (Finset.mem_union_left _ h)) (P t) (Az t) pd eq fit
      (units t ht (fun h => he (Finset.mem_union_right _ h))) (native_load6430 b (agreement t ht))
  have hDef : ∀ t ∈ S, (weightedSupportDegree Q wY : ℤ) -
      (∑ i ∈ Az t, (lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) : ℤ)) +
      2 * (3000 : ℤ) * ((Az t).card - (A6430 : ℤ)) ≤ 188784000 := by
    intro t ht
    obtain ⟨b⟩ := native t ht
    have hg : G_val f.WF f.k (Az t) ≤ 60000 := by have := gap t ht; omega
    have hcharge := B6407BetaMarked.charge_identity b kcap
    have hord := order_sum_zm plan6430 rfl rfl b kcap
      (fun i => lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)) ord
    unfold spatialCap6430 at wt
    rw [hms, hbase3000, hw1] at wt
    dsimp only [plan6430, A6430] at wt
    have hfl : 1048574 ≤ f.WF := by omega
    have hwtZ : (weightedSupportDegree Q wY : ℤ) + 2070 * ((regular f).card : ℤ) ≤
        2 * (3000 * (A6430 : ℤ) + 1035 * ((regular f).card : ℤ) + 144 * ((ex2 f).card : ℤ) +
          1035 * ((three f).card : ℤ)) - 1 + 2580 * ((f.WF : ℤ) - 1048574) :=
      jetcap1_wtZ_aux _ _ _ _ _ hfl wt
    have hE2le : ((ex2 f).card : ℤ) ≤ 118000 := by rw [hEx2Eq]; omega
    change (2 * (3000 : ℤ)) * ((Az t).card : ℤ) + 2 * (1035 : ℤ) * ((three f).card : ℤ) +
      (2580 : ℤ) * _ ≤ _ at hord
    linarith only [hwtZ, hord, hcharge, hg, hE2le]
  exact ⟨Q, E, qn, qd', hLoss, hSeed, hWmax, hRoot, hDef⟩

/-- End-to-end native `JetCap1` certificate using `native_exterior_family6430` +
`native_exterior_units6411` + `native_exterior_factor_jetcap1` + `ZeroMiddleDirect6430`. -/
theorem native_jetcap1_certificate_6430 {u₀ u₁ : I → K} {q : ℕ} (hq : q = 1 ∨ q = 2)
    (f : Model u₀ u₁ q) (wfLo : 5242874 ≤ f.WF) (wfHi : f.WF ≤ 5600000)
    (height : mixed q f.F ≤ 41 * q)
    (plane : (f.WF - 5242874) + 2 * (count f.k 0 + count f.k 1) ≤ 431929)
    (evCap : B6407H16Total.exceptionalCount f + 3 * (three f).card ≤ 118000)
    (vCap : (three f).card ≤ 40000)
    (geom : B6407SmallGateOrdinary.Geometry f)
    (S : Finset K) (P : K → K[X]) (Az : K → Finset I)
    (native : ∀ t ∈ S, Nonempty (NativeAt f t (P t) (Az t)))
    (agreement : ∀ t ∈ S, A6430 ≤ (Az t).card)
    (gap : ∀ t ∈ S, G_val f.WF f.k (Az t) < 60001)
    {z : K} (hz : z ∈ S) (d : NativeAt f z (P z) (Az z)) (low : LowRepresentative d)
    (s : KerD45Syzygy d.D) (mid : d.D.gj 1 = 0) (clean : MiddleStable f z)
    (R T : FractionRing K[X])
    (normal : (d.D.f1.map planeMap).eval (planeValue s) / planeMap (d.D.gj 2) =
      (planeMap Ndom) ^ 3 * R ^ 4 + (planeMap Ndom) ^ 4 * T ^ 4)
    (den : K[X][X]) (red : IsReduced ((f.F.coeff 1).coeff 4) den) (stable : tax d.D = den.natDegree)
    (large : 1000000 < S.card) :
    JetCap1Certificate6430 u₀ u₁ q S P Az := by
  let use (t : K) (ht : t ∈ S) : NativeAt f t (P t) (Az t) :=
    if eq : t = z then eq ▸ d else (native t ht).some
  have anchor : use z hz = d := by simp [use]
  have low' : LowRepresentative (use z hz) := anchor.symm ▸ low
  have mid' : (use z hz).D.gj 1 = 0 := anchor.symm ▸ mid
  obtain ⟨z₁, h₁, sep⟩ := Finset.exists_mem_ne (s := S) (by omega) z
  have big : 2 * (f.WF - 5242874) < S.card := by omega
  have many : mixed q f.F + (f.WF - 5242874) / 3 < S.card := by rcases hq with rfl | rfl <;> omega
  obtain ⟨rho, mon, degree, simple, countSup, points⟩ :=
    native_exterior_family6430 hq S P Az use hz h₁ sep.symm low' geom clean mid' big many den red
  rw [anchor] at degree countSup points
  have mzero := d.generic_middle_zero clean mid
  obtain ⟨bad, price, units⟩ := native_exterior_units6411 S P Az use z d mzero rho mon
    (fun x hx => ⟨(points x hx).2.1, (points x hx).2.2.2.1⟩)
  have dmax := d.D.natDegree_gj_le 2
  change (d.D.gj 2).natDegree ≤ d.D.W_F + 1 - 5242875 at dmax
  rw [d.weight] at dmax
  have dr : rho.natDegree ≤ 357126 := by omega
  have cm : rho.natDegree * mixed q f.F ≤ 357126 * (41 * q) := Nat.mul_le_mul dr height
  have reserve : 357126 * (41 * q) ≤ 10000000000000000 * q := by
    rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right q (by decide)
  have away : ∀ i : I, rho.eval (BinaryIRSProfile.domain i) ≠ 0 := by
    intro i zeros
    have mapped : (rho.map (algebraMap K (AlgebraicClosure K))).eval
        (algebraMap K (AlgebraicClosure K) (BinaryIRSProfile.domain i)) = 0 := by
      rw [eval_map_apply, zeros, map_zero]
    exact (points _ mapped).1 i rfl
  have jfac : NativeExteriorFactor6430 f den rho := by
    intro u capU tests
    exact native_exterior_factor_jetcap1 f den red mzero
      (spatialCap6430 f + 2 * 1290 * rho.natDegree) plan6430.s (q * plan6430.seed) plan6430.J 1290
      rho mon simple (fun x hx => (points x hx).2.2) u capU tests
  have kcap : ∀ i, f.k i ≤ 3 := fun i => d.orders ▸ low.orderCap i
  exact exterior_jetcap1_certificate_6430 hq f wfLo wfHi height kcap plane evCap vCap S P Az
    native agreement gap hz d s mid mzero R T normal den red stable rho mon.ne_zero away
    countSup bad (price.trans (cm.trans reserve)) units jfac

end ProximityPrize.SubmissionBinaryLower.B6430ExteriorJetCap1
