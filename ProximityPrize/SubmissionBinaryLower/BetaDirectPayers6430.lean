import ProximityPrize.SubmissionBinaryLower.BetaDirectInequalities6430
import ProximityPrize.SubmissionBinaryLower.GradedShearAffineMoments6407
import ProximityPrize.SubmissionBinaryLower.BetaMarkedProfile6407
import ProximityPrize.SubmissionBinaryLower.BetaMarkedRows6407
import ProximityPrize.SubmissionBinaryLower.BetaMarkedCapture6407
import ProximityPrize.SubmissionBinaryLower.NativeDenominatorProtocol6407
import ProximityPrize.SubmissionBinaryLower.H16TotalEligibility6407
import ProximityPrize.SubmissionBinaryLower.H16TotalNativeFailure6407
import ProximityPrize.SubmissionBinaryLower.B6410AffineMomentRanges
import ProximityPrize.SubmissionBinaryLower.NativePlaceLowRepresentative6407

namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430

/-! ### Self-contained `64.30` (`A = 1,480,504`) cap/checker helpers -/

open B6401Params (wY N)
open B6407IntFarkas (CapWitness)
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6407NativeLabelAssembly B6407HybridP64 P64LineOrder P64Caps.Weighted

/-- Target agreement threshold for `64.30` (`A = 1,480,504`). -/
abbrev A6430 : ℕ := 1480504

/-- Self-contained pure-`ℕ` check of all 22 Hybrid-P64 side conditions at `A = 1,480,504`. -/
def checkSideP64_6430 (d m B W_Phi DeltaMax q₀ : ℕ) (w : CapWitness) : Bool :=
  let M_W : ℕ := (4 * W_Phi) / wY
  let N_eff : ℕ := (A6430 - wY) + DeltaMax
  let tNum : ℕ := N - wY
  let tDen : ℕ := A6430 - wY
  let psi0 : ℕ := 1 + (2 * wY - 1) * (2 * w.h0 - 1) + 2 * (w.h0 - (2 * wY + 1))
  (d == 1) && (q₀ == 1 || q₀ == 2) &&
  (2 * B * W_Phi < 2 ^ 64) &&
  ((M_W + B) * (4 * W_Phi) < 2 ^ 64) &&
  (1 ≤ w.h0) && (1 ≤ w.q_aux) && (0 < w.M0) &&
  (B ≤ 2 * m * (w.h0 + 1)) &&
  (A6430 + 4 * DeltaMax + 1 ≤ 4 * (w.h0 + 1) * wY) &&
  (4 * B ≤ w.q_aux) &&
  (M_W * (8 * N) ≤ w.q_aux * w.slack) &&
  (8 * wY * w.slack * (w.h0 + 1) ^ 2 +
    16 * wY * (A6430 - wY + 10000) * (w.h0 + 1) + (wY + 2) ^ 2 ≤
    64 * wY * w.P0 * (w.h0 + 1) ^ 2) &&
  (w.M0 + w.P0 == A6430 - wY) &&
  (2 * N_eff ≤ w.M0 * (w.h0 + 1)) &&
  ((2 * w.h0 - 1) * tDen + tNum * psi0 ≤ w.Cd * tDen) &&
  (208984 ≤ w.Cd) &&
  (2 * N_eff * N * 6 + N * w.M0 ≤ w.Cd * w.M0) &&
  (16 * N_eff * N + N * 10000 ^ 2 ≤ w.Cd * 10000 ^ 2) &&
  (q₀ * (w.q_aux + M_W) ≤ w.Ch) &&
  (159215215179 ≤ w.Ch * (w.h0 + 1)) &&
  (q₀ * (tNum + (N - wY - 1) * tDen) ≤ w.Ch * tDen) &&
  (2 * N_eff * N * (2 * q₀ + 2) ≤ w.Ch * w.M0) &&
  (2 * N_eff * (4 * q₀ + 1) ≤ w.Ch * 10000)

/-- Self-contained `64.30` (`A = 1,480,504`) line-order cap allowance checker. -/
def allowance6430 (m B W D q H cap : ℕ) (c : CapWitness) : Bool :=
  if c.useP64 then
    let mb := max (4 * W / 1048575) (4 * B)
    checkSideP64_6430 1 m B W D q c &&
    decide ((c.Cd + mb + B + 1) * H + (c.Cd + mb + B) * q * B + c.Ch * B ≤ cap)
  else
    let den := A6430 - 1048575
    let num := 2097152 - 1048575
    let psi := 1 + (2 * 1048575 - 1) * (2 * B - 1) + 2 * (B - (2 * 1048575 + 1))
    decide (1 ≤ B ∧ (((2 * B - 1) * den + num * psi) * H + num * q * B +
      q * (2097152 - 1048575 - 1) * B * den ≤ cap * den))

/-- Complete `64.30` priced capture output at `A = 1,480,504`, carrying the
explicit exception set `E`, capturing trivariate `Q`, checked `64.30` cap witness,
and exact line-order deficit bound at `A6430 = 1,480,504`. -/
inductive PricedCapture6430 (u₀ u₁ : BinaryIRSProfile.Index → BinaryIRSProfile.Field)
    (q : ℕ) (S : Finset BinaryIRSProfile.Field)
    (P : BinaryIRSProfile.Field → BinaryIRSProfile.Field[X])
    (Az : BinaryIRSProfile.Field → Finset BinaryIRSProfile.Index)
    (budget : ℕ) : Prop
  | mk (exceptions : Finset BinaryIRSProfile.Field)
      (Q : B6401ContactKerD.BiPoly (Polynomial BinaryIRSProfile.Field))
      (m degree height weight gap cost : ℕ)
      (witness : CapWitness)
      (check : allowance6430 m degree weight gap q height cost witness = true)
      (nonzero : Q ≠ 0)
      (deg : Q.natDegree ≤ degree)
      (seed : ∀ j x, ((Q.coeff j).coeff x).natDegree ≤ height)
      (spatial : weightedSupportDegree Q wY ≤ weight)
      (capture : ∀ z ∈ S, z ∉ exceptions → BCHKSSubstitutionVanish.triEval Q z (P z) = 0)
      (deficit : ∀ z ∈ S, (weightedSupportDegree Q wY : ℤ) -
        (∑ i ∈ Az z, (lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) : ℤ)) +
        (2 * (m : ℤ)) * ((Az z).card - (A6430 : ℤ)) ≤ (gap : ℤ))
      (totalBudget : exceptions.card + cost ≤ budget)

end ProximityPrize.SubmissionBinaryLower.BetaDirect6430

/-! ### Payer 1 (`H ≤ 2`): `(s, regularDepth, J) = (2020, 1020, 9040)`, `base = 3000`, `threeDepth = 400`, `T = 1500000000*q` -/

namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430.PayerHle2

open B6407GradedShear
open B6407HomogeneousShear (cut)
open B6407TotalDegree (diagonalTop)
open scoped BigOperators

set_option maxRecDepth 6500
set_option maxHeartbeats 2800000

private theorem sourcePrefix2021 :
    affineMoments 1048575 2020 9040 2021 =
      ![2043231, 2751551080, 0, 2885206297935460, 4371808842946705765, 0, 0, 0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem sourcePrefix9041 :
    affineMoments 1048575 2020 9040 9041 =
      ![16227141, 81195667090, 0, 85139730920917210, 520358977650228004165, 0, 0, 0] := by
  apply extendPairReceipt 1048575 2020 9040 2021 3510 0 2020 0 2021 0 0 (by decide) _ _ sourcePrefix2021
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem sourcePrefix11061 :
    affineMoments 1048575 2020 9040 11061 =
      ![18267341, 101013830530, 1374755440, 105920558902545540,
        722705440272134145380, 14487777667986038015, 13816636626440, 1388847448840] := by
  apply extendPairReceipt 1048575 2020 9040 9041 1010 1 2019 2 2019 2 (-2) (by decide) _ _ sourcePrefix9041
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

theorem source_moments :
    affineMoments 1048575 2020 9040 11061 =
      ![18267341, 101013830530, 1374755440, 105920558902545540,
        722705440272134145380, 14487777667986038015, 13816636626440, 1388847448840] :=
  sourcePrefix11061

private theorem cofactorPrefix2020 :
    affineMoments 1048575 2019 9036 2020 =
      ![2041210, 2747468660, 0, 2880925576425170, 4363161785495919965, 0, 0, 0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem cofactorPrefix9036 :
    affineMoments 1048575 2019 9036 9036 =
      ![16210022, 81065578744, 0, 85003323557881082, 519238711006715183969, 0, 0, 0] := by
  apply extendPairReceipt 1048575 2019 9036 2020 3508 0 2019 0 2020 0 0 (by decide) _ _ cofactorPrefix2020
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem cofactorPrefix9037 :
    affineMoments 1048575 2019 9036 9037 =
      ![16212041, 81083822428, 0, 85022453426794211, 519411568502214217613, 0, 0, 0] := by
  rw [show 9037 = 9036 + 1 by decide, momentsNext, cofactorPrefix9036]
  decide +kernel

private theorem cofactorPrefix11055 :
    affineMoments 1048575 2019 9036 11055 =
      ![18250221, 100873530129, 1372713221, 105773443435980006,
        721377290687943161644, 14459776462726100411, 13789932566755, 1386095901799] := by
  apply extendPairReceipt 1048575 2019 9036 9037 1009 1 2019 2 2017 2 (-2) (by decide) _ _ cofactorPrefix9037
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem cofactorPrefix11056 :
    affineMoments 1048575 2019 9036 11056 =
      ![18250222, 100873541184, 1372715240, 105773455027974612,
        721377418837443530974, 14459799866963209925, 13789954886800, 1386099978160] := by
  rw [show 11056 = 11055 + 1 by decide, momentsNext, cofactorPrefix11055]
  decide +kernel

theorem cofactor_moments :
    affineMoments 1048575 2019 9036 11056 =
      ![18250222, 100873541184, 1372715240, 105773455027974612,
        721377418837443530974, 14459799866963209925, 13789954886800, 1386099978160] :=
  cofactorPrefix11056

open P64Caps.Weighted B6407IntFarkas
set_option autoImplicit false

abbrev base : ℕ := 3000
abbrev slopeCap : ℕ := 2020
abbrev regularDepth : ℕ := 1020
abbrev threeDepth : ℕ := 400
abbrev finiteDepth : ℕ := 0
abbrev ordinateCap : ℕ := 9040
abbrev priceDegree : ℕ := 17120
abbrev priceWeight : ℕ := 18108904519
abbrev priceGap : ℕ := 42361420
abbrev auxSeed (q : ℕ) := 1500000000 * q
abbrev priceSeed (q : ℕ) := 1500214120 * q
abbrev priceBudget (q : ℕ) := 4989999999777701888 * q

def priceWitness6430 (q : ℕ) : CapWitness :=
  ⟨true, 315, 2897425204, 400, 400, 431529, 3202343999, 2897494284 * q, 0, 0⟩

def priceWitness6419 (q : ℕ) : CapWitness :=
  ⟨true, 315, 2897425204, 400, 401, 432410, 3202343999, 2897494284 * q, 0, 0⟩

theorem priced_check_6430 (q : ℕ) (hq : q = 1 ∨ q = 2) :
    allowance6430 base priceDegree priceWeight priceGap q (priceSeed q)
      (priceBudget q) (priceWitness6430 q) = true := by
  rcases hq with rfl | rfl <;> decide +kernel

theorem priced_check_6419 (q : ℕ) (hq : q = 1 ∨ q = 2) :
    Binary6407NativeCaps.allowance base priceDegree priceWeight priceGap q (priceSeed q)
      (priceBudget q) (priceWitness6419 q) = true := by
  rcases hq with rfl | rfl <;> decide +kernel

theorem height_budget (q H : ℕ) (height : H ≤ 106 * q) :
    auxSeed q + slopeCap * H ≤ priceSeed q := by
  simp only [auxSeed, slopeCap, priceSeed]
  omega

def sourceWeight (nReg nThree nFinite : ℕ) : ℕ :=
  2 * (base * A6430 + (regularDepth * nReg + threeDepth * nThree) + finiteDepth * nFinite) - 1

theorem cleaned_weight {W WF nReg nThree nFinite : ℕ}
    (wf : WF ≤ 5600000) (three : nThree ≤ 40000)
    (raw : W + 2 * regularDepth * nReg ≤ sourceWeight nReg nThree nFinite + slopeCap * (WF - 1048574)) :
    W ≤ priceWeight := by
  have raw' := raw.trans (Nat.add_le_add_left
    (Nat.mul_le_mul_left slopeCap (Nat.sub_le_sub_right wf 1048574))
    (sourceWeight nReg nThree nFinite))
  have pos : 1 ≤ 2 * (base * A6430 + (regularDepth * nReg + threeDepth * nThree) + finiteDepth * nFinite) :=
    (by decide : 1 ≤ 2 * (base * A6430)).trans
      (Nat.mul_le_mul_left _ ((Nat.le_add_right ..).trans (Nat.le_add_right ..)))
  unfold sourceWeight at raw'
  zify [pos] at raw' three ⊢
  norm_num [base, A6430, regularDepth, threeDepth, finiteDepth, slopeCap, priceWeight] at raw' ⊢
  linarith only [raw', three]

theorem cleaned_deficit (W WF nReg nThree nFinite fits fitFinite : ℕ)
    (G lineSum charge : ℤ)
    (raw : W + 2 * regularDepth * nReg ≤ sourceWeight nReg nThree nFinite + slopeCap * (WF - 1048574))
    (wf : 1048574 ≤ WF)
    (gap : G < 20972) (rootGap : G = (WF : ℤ) - 1048574 - charge)
    (order : (2 * base : ℤ) * fits + 2 * threeDepth * nThree + 2 * finiteDepth * fitFinite + slopeCap * charge ≤ lineSum) :
    (W : ℤ) - lineSum + 2 * base * (fits - (A6430 : ℤ)) ≤ priceGap := by
  have sp : 1 ≤ 2 * (base * A6430 + (regularDepth * nReg + threeDepth * nThree) + finiteDepth * nFinite) := by
    simp only [base, A6430, regularDepth, threeDepth, finiteDepth]
    omega
  unfold sourceWeight at raw
  zify [sp, wf] at raw
  simp only [base, A6430, threeDepth, finiteDepth, slopeCap, priceGap] at raw order ⊢
  omega

open B6407BetaMarked (finiteOnes finiteOnes_spec)
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor
open B6402PrimarySystem B6402SeedCoordinates B6402QuotientSpace B6402MixedDegree
open B6402ExceptionalSystem B6402ExceptionalSupport
open B6407NativeLabelAssembly B6407HomogeneousShear B6407ScaledShearPullback
open B6407MixedGradedShear
open B6407MixedTotal (regular three)
open B6407LabelFibre (exceptional)
open B6407HybridP64 (linePow)
open B6401FactorBound (G_val)
open B6407GateOrdinary (count)
open B6407H16Total (exceptionalCount)
open B6407TotalDegree (seeds_exact)
open B6402LocalMoments P64LineOrder
open scoped Classical

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X

noncomputable def primary {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) (i : I) (marks : Bool := true) :=
  base + (if i ∈ regular f then regularDepth else 0) + (if i ∈ three f then threeDepth else 0) +
    (if i ∈ finiteOnes f marks then finiteDepth else 0)

noncomputable def missed {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) (i : I) (marks : Bool := true) :=
  (if i ∈ regular f then regularDepth else 0) + (if i ∈ finiteOnes f marks then finiteDepth else 0)

noncomputable def W {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) (marks : Bool := true) : ℕ :=
  sourceWeight (regular f).card (three f).card (finiteOnes f marks).card

private theorem abstract_load {J : Type} [Fintype J] [DecidableEq J]
    (R F B A : Finset J) (all : B ⊆ A) (many : A6430 ≤ A.card) :
    sourceWeight R.card B.card F.card <
      ∑ i, if i ∈ A then 2 * (base + (if i ∈ R then regularDepth else 0) +
          (if i ∈ B then threeDepth else 0) + (if i ∈ F then finiteDepth else 0))
        else 2 * ((if i ∈ R then regularDepth else 0) + (if i ∈ F then finiteDepth else 0)) := by
  have h (i : J) :
      (if i ∈ A then 2 * (base + (if i ∈ R then regularDepth else 0) +
          (if i ∈ B then threeDepth else 0) + (if i ∈ F then finiteDepth else 0))
        else 2 * ((if i ∈ R then regularDepth else 0) + (if i ∈ F then finiteDepth else 0))) =
      ((if i ∈ A then 2 * base else 0) + (if i ∈ R then 2 * regularDepth else 0) +
        (if i ∈ B then 2 * threeDepth else 0) + (if i ∈ F then 2 * finiteDepth else 0)) := by
    by_cases hi : i ∈ A
    · simp only [ite_eq_left hi]; split_ifs <;> rfl
    · have nb : i ∉ B := fun h => hi (all h)
      simp only [ite_eq_right hi, ite_eq_right nb, zero_add, add_zero]
      split_ifs <;> rfl
  simp only [h, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.sum_const, smul_eq_mul, sourceWeight, base, A6430, regularDepth, threeDepth, finiteDepth]
  dsimp only [A6430] at many
  omega

theorem all_three_fits {u₀ u₁ : I → K} {q : ℕ} {f : Model u₀ u₁ q}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az) :
    three f ⊆ Az := by
  intro i hi
  rw [← d.fitSet]
  exact d.forcedFits i (d.orders ▸ (Finset.mem_filter.mp hi).2)

theorem fit_load {u₀ u₁ : I → K} {q : ℕ} {marks : Bool} {f : Model u₀ u₁ q}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az) (many : A6430 ≤ Az.card) :
    W f marks < ∑ i, if i ∈ Az then 2 * primary f i marks else 2 * missed f i marks :=
  abstract_load (regular f) (finiteOnes f marks) (three f) Az (all_three_fits d) many

theorem order_at (k r t b l : ℕ) (hk : k ≤ 3)
    (eq : resultantOrder (3000 + r + t + b) k slopeCap ≤ l + 2 * r) :
    (2 * 3000 : ℤ) + 2 * t + 2 * b + slopeCap * (2 * (k : ℤ) - 1) ≤ l := by
  interval_cases k <;> simp [resultantOrder, slopeCap] at eq ⊢ <;> omega

theorem order_sum {u₀ u₁ : I → K} {q : ℕ} {marks : Bool} {f : Model u₀ u₁ q}
    {Az : Finset I} (forced : three f ⊆ Az) (cap : ∀ i, f.k i ≤ 3)
    (L : I → ℕ) (low : ∀ i, resultantOrder (primary f i marks) (f.k i) slopeCap ≤
      L i + (if i ∈ regular f then 2 * regularDepth else 0)) :
    (2 * base : ℤ) * Az.card + 2 * threeDepth * (three f).card +
      2 * finiteDepth * (Az ∩ finiteOnes f marks).card + slopeCap * (∑ i ∈ Az, (2 * (f.k i : ℤ) - 1)) ≤
      ∑ i ∈ Az, (L i : ℤ) := by
  have site (i : I) :
      (2 * base : ℤ) + (if i ∈ three f then (2 * threeDepth : ℤ) else 0) +
        (if i ∈ finiteOnes f marks then (2 * finiteDepth : ℤ) else 0) + slopeCap * (2 * (f.k i : ℤ) - 1) ≤ L i := by
    have h := order_at (f.k i) (if i ∈ regular f then regularDepth else 0)
      (if i ∈ three f then threeDepth else 0) (if i ∈ finiteOnes f marks then finiteDepth else 0)
      (L i) (cap i) (by simpa only [primary, base, slopeCap, mul_ite, mul_zero] using low i)
    push_cast at h
    norm_num [base, slopeCap, regularDepth, threeDepth, finiteDepth, mul_ite, mul_zero] at h ⊢
    exact h
  have h := Finset.sum_le_sum (s := Az) (fun i _ => site i)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib] at h
  rw [← Finset.sum_filter, ← Finset.sum_filter] at h
  rw [Finset.filter_mem_eq_inter, Finset.filter_mem_eq_inter,
    Finset.inter_eq_right.mpr forced, Finset.sum_const, Finset.sum_const, Finset.sum_const,
    ← Finset.mul_sum] at h
  simpa only [nsmul_eq_mul, mul_comm] using h

def SurplusAt {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) (d : K[X][X])
    (s J T H : ℕ) (marks : Bool := true) : Prop :=
  (∑ i, Fintype.card (Seeds (primary f i marks) s q T)) +
    (regular f).card * Fintype.card (B6402RegularSystem.Tests 4020 s 1020 J (T + s * H)) +
    Fintype.card (ExceptionalRows (Fin (finiteOnes f marks).card) s (J + s) T H (fun _ => 0)) +
    Fintype.card (GradedSlots wY (W f marks - f.WF) (s - 1) q (T - mixed q f.F) (J - 4) d.natDegree (seedDegree d)) <
  Fintype.card (GradedSlots wY (W f marks) s q T J d.natDegree (seedDegree d)) +
    (∑ i, Fintype.card (Seeds (primary f i marks - f.k i) (s - 1) q (T - H))) +
    Fintype.card (ExceptionalColumns (Fin (finiteOnes f marks).card) s (J + s) T H (fun _ => 0) (fun _ => 4))

def NativeSurplus {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) (d : K[X][X]) (marks : Bool := true) : Prop :=
  SurplusAt f d slopeCap ordinateCap (auxSeed q) (mixed q f.F) marks

private theorem enum {J : Type} [DecidableEq J] (S : Finset J) :
    ∃ reg : Fin S.card → J, (∀ r, reg r ∈ S) ∧ ∀ i ∈ S, ∃ r, reg r = i := by
  let e : Fin S.card ≃ ↥S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  refine ⟨fun r => (e r).val, fun r => (e r).property, ?_⟩
  intro i hi
  exact ⟨e.symm ⟨i, hi⟩, congrArg Subtype.val (e.apply_symm_apply ⟨i, hi⟩)⟩

private theorem regular_site {u₀ u₁ : I → K} {q : ℕ} {marks : Bool} (f : Model u₀ u₁ q)
    (i : I) (hit : i ∈ regular f) : f.k i = 2 ∧
      evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i) ≠ 0 ∧ primary f i marks = 4020 ∧ missed f i marks = 1020 := by
  have h := (Finset.mem_filter.mp hit).2
  have hn : i ∉ three f := fun m => (by decide : (2 : ℕ) ≠ 3)
    (h.1.symm.trans (Finset.mem_filter.mp m).2)
  have hf : i ∉ finiteOnes f marks := fun m => (by decide : (2 : ℕ) ≠ 1)
    (h.1.symm.trans (finiteOnes_spec m).1)
  exact ⟨h.1, h.2, by simp [primary, base, regularDepth, hit, hn, hf], by simp [missed, regularDepth, hit, hf]⟩

private theorem finite_site {u₀ u₁ : I → K} {q : ℕ} {marks : Bool} (f : Model u₀ u₁ q)
    (i : I) (hit : i ∈ finiteOnes f marks) : f.k i = 1 ∧ exceptional f i ∧ missed f i marks = 0 := by
  have h := finiteOnes_spec hit
  have hr : i ∉ regular f := fun m => (by decide : (1 : ℕ) ≠ 2)
    (h.1.symm.trans (Finset.mem_filter.mp m).2.1)
  exact ⟨h.1, h.2, by simp [missed, finiteDepth, hit, hr]⟩

private theorem tests_const {R : Type} [Fintype R] (m : R → ℕ) (s J T : ℕ)
    (h : ∀ i, m i = 4020) :
    (∑ i, Fintype.card (B6402RegularSystem.Tests (m i) s 1020 J T)) =
      Fintype.card R * Fintype.card (B6402RegularSystem.Tests 4020 s 1020 J T) := by
  simp only [h, Finset.sum_const, smul_eq_mul, Finset.card_univ]

private theorem finite_tail {u₀ u₁ : I → K} {q H : ℕ} {marks : Bool} (f : Model u₀ u₁ q)
    (height : mixed q f.F ≤ H) (i : I) (hi : i ∈ finiteOnes f marks) :
    ∃ L : Fibre K, L ≠ 0 ∧ Bounds L 0 4 H ∧
      (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) f.fc).coeff 0 =
        (X : Fibre K) ^ 1 * L := by
  obtain ⟨k, ex, _⟩ := finite_site f i hi
  obtain ⟨L, n, b, e⟩ := exceptional_fibre f height i ex
  rw [k] at b e
  exact ⟨L, n, b, e⟩

theorem model_capture {u₀ u₁ : I → K} {q : ℕ} {marks : Bool} (f : Model u₀ u₁ q)
    (d : K[X][X]) (red : IsReduced ((f.F.coeff 1).coeff 4) d)
    (s J T H : ℕ) (hs : 1 ≤ s) (hH : H ≤ T) (room : 4 ≤ J + s)
    (height : mixed q f.F ≤ H) (wf : wY - 1 ≤ f.WF) (surplus : SurplusAt f d s J T H marks) :
    ∃ (Q : BiPoly (Polynomial K)) (E : Finset K), Q ≠ 0 ∧ Q.natDegree ≤ J + 4 * s ∧
      E.card ≤ (regular f).card * H ∧ (∀ j a, ((Q.coeff j).coeff a).natDegree ≤ T + s * H) ∧
      weightedSupportDegree Q wY + 2 * regularDepth * (regular f).card ≤ W f marks + s * (f.WF - (wY - 1)) ∧
      (∀ i, resultantOrder (primary f i marks) (f.k i) s ≤ lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) +
        (if i ∈ regular f then 2 * regularDepth else 0)) ∧
      ∀ z ∉ E, ∀ (P : K[X]) (fits : Finset I), P.natDegree ≤ wY → evalContact (evalZContact f.F z) P = 0 →
        (∀ i, i ∈ fits ↔ P.eval (BinaryIRSProfile.domain i) = (linePow u₀ u₁ q i).eval z) →
        W f marks < (∑ i, if i ∈ fits then 2 * primary f i marks else 2 * missed f i marks) →
        BCHKSSubstitutionVanish.triEval Q z P = 0 := by
  obtain ⟨r, rmem, ronto⟩ := enum (regular f)
  obtain ⟨e, emem, eonto⟩ := enum (finiteOnes f marks)
  choose L Ln Lb Lf using fun i => finite_tail f height (e i) (emem i)
  have budget :
      (∑ i, Fintype.card (Seeds (primary f i marks) s q T)) +
        (∑ j, Fintype.card (B6402RegularSystem.Tests (primary f (r j) marks) s 1020 J (T + s * H))) +
        Fintype.card (ExceptionalRows (Fin (finiteOnes f marks).card) s (J + s) T H (fun _ => 0)) +
        Fintype.card (GradedSlots wY (W f marks - wdeg wY f.F) (s - 1) q (T - mixed q f.F) (J - 4) d.natDegree (seedDegree d)) <
      Fintype.card (GradedSlots wY (W f marks) s q T J d.natDegree (seedDegree d)) +
        (∑ i, Fintype.card (Seeds (primary f i marks - f.k i) (s - 1) q (T - H))) +
        Fintype.card (ExceptionalColumns (Fin (finiteOnes f marks).card) s (J + s) T H (fun _ => 0) (fun _ => 4)) := by
    rw [tests_const _ s J _ (fun i => (regular_site (marks := marks) f _ (rmem i)).2.2.1), Fintype.card_fin, f.fw]
    exact surplus
  have cover (i : I) (hi : i ∈ regular f) : ∃ j, r j = i ∧ (1020 : ℕ) = regularDepth := by
    obtain ⟨j, hj⟩ := ronto i hi
    exact ⟨j, hj, rfl⟩
  have mark (i : I) (non : missed f i marks ≠ 0) :
      (∃ j, r j = i ∧ 1020 = missed f i marks) ∨ (∃ j, e j = i ∧ 0 = missed f i marks) := by
    by_cases hr : i ∈ regular f
    · obtain ⟨j, hj⟩ := ronto i hr
      exact Or.inl ⟨j, hj, (regular_site (marks := marks) f i hr).2.2.2.symm⟩
    by_cases hf : i ∈ finiteOnes f marks
    · obtain ⟨j, hj⟩ := eonto i hf
      exact Or.inr ⟨j, hj, (finite_site f i hf).2.2.symm⟩
    · simp [missed, hr, hf] at non
  have cd := (factor_shear_of_reduction f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).1
  obtain ⟨Q, E, qn, qd, loss, seed, wt, ord, van⟩ := interpolate_cleared
    (J := J) (JB := J + s) (by decide : 1 < wY) hs hH (Or.inr le_rfl)
    BinaryIRSProfile.domain (linePow u₀ u₁ q) r e (regular f) regularDepth f.k
    (fun i => primary f i marks) (fun i => missed f i marks)
    (fun _ => 1020) (fun _ => 0) (fun _ => 1) cover mark f.fc f.F f.eq height f.irreducible f.slope f.invariant
    f.fw.le wf f.quartic f.ord f.degree f.lifted f.exactOrd (B6407HybridP64.linePow_natDegree_le u₀ u₁ q)
    d red.1 red.2.1 cd (fun i => (regular_site (marks := marks) f _ (rmem i)).1)
    (fun i => (regular_site (marks := marks) f _ (rmem i)).2.1)
    L (fun _ => 4) (fun _ => room) Ln (fun _ => by decide) Lb Lf budget
  rw [Fintype.card_fin] at loss
  exact ⟨Q, E, qn, qd, loss, seed, wt, ord, van⟩

noncomputable def marginAtWith {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) (tau h J T : ℕ) (marks : Bool := true) : ℤ :=
  let s := slopeCap
  let H := mixed q f.F
  let lhs :=
    (∑ i, Fintype.card (Seeds (primary f i marks) s q T)) +
    (regular f).card * Fintype.card (B6402RegularSystem.Tests 4020 s 1020 J (T + s * H)) +
    Fintype.card (ExceptionalRows (Fin (finiteOnes f marks).card) s (J + s) T H (fun _ => 0)) +
    gradedCount wY (W f marks - f.WF) (s - 1) q (T - H) (J - 4) tau h
  let rhs := gradedCount wY (W f marks) s q T J tau h +
    (∑ i, Fintype.card (Seeds (primary f i marks - f.k i) (s - 1) q (T - H))) +
    Fintype.card (ExceptionalColumns (Fin (finiteOnes f marks).card) s (J + s) T H (fun _ => 0) (fun _ => 4))
  (rhs : ℤ) - lhs

theorem surplus_iff_positive {u₀ u₁ : I → K} {q : ℕ} {marks : Bool}
    (f : Model u₀ u₁ q) (d : K[X][X]) :
    NativeSurplus f d marks ↔
      0 < marginAtWith f d.natDegree (seedDegree d) ordinateCap (auxSeed q) marks := by
  unfold NativeSurplus SurplusAt marginAtWith
  simp only [sub_pos, Int.ofNat_lt, gradedCount_card _ _ _ _ _ _ _ _ (by decide : 1 < wY)]

def primaryCost (q T H m k : ℕ) : ℤ :=
  (rankKerD m 2020 : ℤ) * (T + 1) - q * localMoment m 2020 -
    ((rankKerD (m - k) 2019 : ℤ) * ((T : ℤ) - H + 1) - q * localMoment (m - k) 2019)

def groupedPrimary (q T H n₀ n₁ n₃ nReg nFin : ℕ) : ℤ :=
  let c := primaryCost q T H 3000 2
  let a := primaryCost q T H 3000 1
  2097152 * c + (n₀ : ℤ) * (primaryCost q T H 3000 0 - c) + n₁ * (a - c) +
    n₃ * (primaryCost q T H 3400 3 - c) + nReg * (primaryCost q T H 4020 2 - c) +
    nFin * (primaryCost q T H 3000 1 - a)

theorem primary_grouped {u₀ u₁ : I → K} {q : ℕ} {marks : Bool} (f : Model u₀ u₁ q) (T H : ℕ)
    (cap : ∀ i, f.k i ≤ 3) :
    (∑ i, primaryCost q T H (primary f i marks) (f.k i)) =
      groupedPrimary q T H (count f.k 0) (count f.k 1) (count f.k 3)
        (regular f).card (finiteOnes f marks).card := by
  let c := primaryCost q T H 3000 2
  let a := primaryCost q T H 3000 1
  have term (i : I) :
      primaryCost q T H (primary f i marks) (f.k i) =
      c + (if f.k i = 0 then primaryCost q T H 3000 0 - c else 0) +
        (if f.k i = 1 then a - c else 0) + (if f.k i = 3 then primaryCost q T H 3400 3 - c else 0) +
        (if i ∈ regular f then primaryCost q T H 4020 2 - c else 0) +
        (if i ∈ finiteOnes f marks then primaryCost q T H 3000 1 - a else 0) := by
    have hi := cap i
    interval_cases k : f.k i <;>
      simp [primary, regular, three, finiteOnes, k, c, a, base, regularDepth, threeDepth, finiteDepth] <;>
      split_ifs <;> simp_all [Finset.mem_filter]
  simp only [term, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
    Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
    BinaryLargeGap.index_card, count, groupedPrimary]
  rfl

private theorem seed_delta (q T H m k : ℕ) (height : H ≤ T)
    (p : q * (2020 + 2 * m) ≤ T + 1) (c : q * (2019 + 2 * (m - k)) ≤ T - H + 1) :
    (Fintype.card (Seeds m 2020 q T) : ℤ) - Fintype.card (Seeds (m - k) 2019 q (T - H)) =
      primaryCost q T H m k := by
  have a := seeds_exact m 2020 q T p
  have b := seeds_exact (m - k) 2019 q (T - H) c
  unfold primaryCost
  zify [height] at a b
  omega

theorem primary_rows_exact {u₀ u₁ : I → K} {q : ℕ} {marks : Bool} (hq : q = 1 ∨ q = 2)
    (f : Model u₀ u₁ q) (H : ℕ) (height : H ≤ 106 * q) (cap : ∀ i, f.k i ≤ 3) :
    let T := auxSeed q
    ((∑ i, Fintype.card (Seeds (primary f i marks) 2020 q T) : ℕ) : ℤ) -
      ((∑ i, Fintype.card (Seeds (primary f i marks - f.k i) 2019 q (T - H)) : ℕ) : ℤ) =
      groupedPrimary q T H (count f.k 0) (count f.k 1) (count f.k 3)
        (regular f).card (finiteOnes f marks).card := by
  intro T
  have wide : 30000 * q ≤ T := Nat.mul_le_mul_right q (by decide)
  have room (m k : ℕ) (hm : m ≤ 12000) :
      H ≤ T ∧ q * (2020 + 2 * m) ≤ T + 1 ∧ q * (2019 + 2 * (m - k)) ≤ T - H + 1 := by
    have sub := Nat.sub_le m k
    rcases hq with rfl | rfl <;> omega
  have eq (i : I) : (Fintype.card (Seeds (primary f i marks) 2020 q T) : ℤ) -
      Fintype.card (Seeds (primary f i marks - f.k i) 2019 q (T - H)) =
      primaryCost q T H (primary f i marks) (f.k i) := by
    have upper : primary f i marks ≤ 12000 := by unfold primary; split_ifs <;> decide
    obtain ⟨h, p, c⟩ := room (primary f i marks) (f.k i) upper
    exact seed_delta q T H _ _ h p c
  rw [← primary_grouped (marks := marks) f T H cap]
  simp only [Nat.cast_sum, ← Finset.sum_sub_distrib, eq]

theorem tail_debt (n T H : ℕ) (_ht : H ≤ T) :
    (Fintype.card (ExceptionalRows (Fin n) 2020 11060 T H (fun _ => 0)) : ℤ) -
      Fintype.card (ExceptionalColumns (Fin n) 2020 11060 T H (fun _ => 0) (fun _ => 4)) ≤
      n * (0 * ((T : ℤ) + 1) + 0 * H) := by
  simp [ExceptionalRows, ExceptionalColumns]

def affineWeight (n₀ n₁ n₃ E f : ℤ) : ℤ :=
  13161214079 - 2040 * (n₀ + n₁ + E) - 1240 * n₃ + 0 * f

def sourcePart (q h : ℕ) (W tau : ℤ) : ℤ :=
  let T : ℤ := 1500000000 * q
  (W + 1) * ((T + 1) * 18267341 - q * 101013830530 - h * 1374755440) -
    (T + 1) * 105920558902545540 + q * 722705440272134145380 + h * 14487777667986038015 -
    tau * ((T + 1) * 1374755440 - q * 13816636626440 - h * 1388847448840)

def cofactorPart (q H h : ℕ) (W WF tau : ℤ) : ℤ :=
  let T : ℤ := 1500000000 * q
  (W - WF + 2) * ((T - H + 1) * 18250222 - q * 100873541184 - h * 1372715240) -
    (T - H + 1) * 105773455027974612 + q * 721377418837443530974 + h * 14459799866963209925 -
    tau * ((T - H + 1) * 1372715240 - q * 13789954886800 - h * 1386099978160)

def affineDebt (q H : ℕ) (n₀ n₁ n₃ nReg f : ℤ) : ℤ :=
  let T : ℕ := 1500000000 * q
  let c := primaryCost q T H 3000 2
  let a := primaryCost q T H 3000 1
  2097152 * c + n₀ * (primaryCost q T H 3000 0 - c) + n₁ * (a - c) +
    n₃ * (primaryCost q T H 3400 3 - c) + nReg * (primaryCost q T H 4020 2 - c) +
    f * (primaryCost q T H 3000 1 - a) +
    nReg * 4120800 * ((T : ℤ) + 2020 * H + 1) + f * (0 * ((T : ℤ) + 1) + 0 * H)

def rawMargin (q H h : ℕ) (t n₀ n₁ n₃ E f tau : ℤ) : ℤ :=
  let W := affineWeight n₀ n₁ n₃ E f
  sourcePart q h W tau - cofactorPart q H h W (t + 5242874) tau -
    2 * affineDebt q H n₀ n₁ n₃ (2097152 - n₀ - n₁ - n₃ - E) f

def AffinePass (q : ℕ) (t n₀ n₁ n₃ E f tau : ℤ) : Prop :=
  (1048575 * (9040 + 2020) + 2020 * tau ≤ affineWeight n₀ n₁ n₃ E f) ∧
  (1048575 * (9040 + 2020 - 5) + 2019 * tau ≤ affineWeight n₀ n₁ n₃ E f - (t + 5242874)) ∧
  0 < rawMargin q (5 * q) 0 t n₀ n₁ n₃ E f tau ∧
  0 < rawMargin q (106 * q) 0 t n₀ n₁ n₃ E f tau ∧
  0 < rawMargin q (106 * q) (101 * q) t n₀ n₁ n₃ E f tau

theorem raw_margin_positive (q H h : ℕ) (hq : q = 1 ∨ q = 2)
    (_lo : 5 * q ≤ H) (hi : H ≤ 106 * q) (seed : h + 5 * q ≤ H)
    (t n₀ n₁ n₃ E f tau : ℤ) (positive : AffinePass q t n₀ n₁ n₃ E f tau) :
    0 < rawMargin q H h t n₀ n₁ n₃ E f tau := by
  obtain ⟨_, _, p₀, p₁, p₂⟩ := positive
  have eq : 101 * (q : ℤ) * rawMargin q H h t n₀ n₁ n₃ E f tau =
      (106 * (q : ℤ) - H) * rawMargin q (5 * q) 0 t n₀ n₁ n₃ E f tau +
      ((H : ℤ) - 5 * q - h) * rawMargin q (106 * q) 0 t n₀ n₁ n₃ E f tau +
      h * rawMargin q (106 * q) (101 * q) t n₀ n₁ n₃ E f tau := by
    unfold rawMargin sourcePart cofactorPart affineDebt primaryCost
    push_cast
    ring
  have qp : 0 < q := by omega
  have a : 0 ≤ 106 * (q : ℤ) - H := by omega
  have b : 0 ≤ (H : ℤ) - 5 * q - h := by omega
  have c : 0 ≤ (h : ℤ) := by omega
  by_contra! bad
  have left := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 101 * (q : ℤ)) bad
  rcases (show 0 < 106 * (q : ℤ) - H ∨ 0 < (H : ℤ) - 5 * q - h ∨ 0 < (h : ℤ) by omega) with e | e | e
  · have ap := mul_pos e p₀; have bp := mul_nonneg b p₁.le; have cp := mul_nonneg c p₂.le; omega
  · have ap := mul_nonneg a p₀.le; have bp := mul_pos e p₁; have cp := mul_nonneg c p₂.le; omega
  · have ap := mul_nonneg a p₀.le; have bp := mul_nonneg b p₁.le; have cp := mul_pos e p₂; omega

def AffinePassFor {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) (tau : ℕ) (marks : Bool := true) : Prop :=
  AffinePass q ((f.WF : ℤ) - 5242874) (count f.k 0) (count f.k 1) (count f.k 3)
    (exceptionalCount f) (finiteOnes f marks).card tau

private theorem weight_affine (r n₀ n₁ n₃ E f : ℕ) (part : n₀ + n₁ + n₃ + r + E = 2097152) :
    (sourceWeight r n₃ f : ℤ) = affineWeight n₀ n₁ n₃ E f := by
  have nz : 1 ≤ 2 * (base * A6430 + (regularDepth * r + threeDepth * n₃) + finiteDepth * f) :=
    (by decide : 1 ≤ 2 * (base * A6430)).trans
      (Nat.mul_le_mul_left _ ((Nat.le_add_right ..).trans (Nat.le_add_right ..)))
  unfold sourceWeight affineWeight
  push_cast [Nat.cast_sub nz]
  norm_num [base, A6430, regularDepth, threeDepth, finiteDepth]
  omega

private theorem widths_from_affine (q W WF tau : ℕ) (n₀ n₁ n₃ E f : ℤ)
    (w : (W : ℤ) = affineWeight n₀ n₁ n₃ E f)
    (pass : AffinePass q ((WF : ℤ) - 5242874) n₀ n₁ n₃ E f tau) :
    1048575 * (9040 + 2020) + 2020 * tau ≤ W ∧ 1048575 * (9036 + 2019) + 2019 * tau ≤ W - WF ∧ WF ≤ W := by
  obtain ⟨sr, cr, _, _, _⟩ := pass
  rw [← w] at sr cr
  exact ⟨by omega, by omega, by omega⟩

private theorem seed_room (q H h : ℕ) (hq : q = 1 ∨ q = 2) (height : H ≤ 106 * q) (bound : h + 5 * q ≤ H) :
    q * (9040 + 2020) + h * 2020 ≤ auxSeed q + 1 ∧ q * (9040 + 2020 - 5) + h * 2019 ≤ auxSeed q - H + 1 ∧ H ≤ auxSeed q := by
  rcases hq with rfl | rfl <;> simp only [auxSeed] <;> omega

private theorem source_linear (q h W tau : ℕ) :
    rectangleDimension 1048575 W 2020 q (auxSeed q) 9040 tau h 1 = sourcePart q h W tau := by
  rw [rectangle_moment_formula _ _ _ _ _ _ _ _ _ (by decide) (by decide)]
  rw [source_moments]
  norm_num [sourcePart, auxSeed]

private theorem cofactor_linear (q H h W WF tau : ℕ) (hWF : WF ≤ W) (hH : H ≤ auxSeed q) :
    rectangleDimension 1048575 (W - WF) 2019 q (auxSeed q - H) 9036 tau h 2 =
      cofactorPart q H h W WF tau := by
  rw [rectangle_moment_formula _ _ _ _ _ _ _ _ _ (by decide) (by decide)]
  rw [cofactor_moments]
  norm_num [cofactorPart, auxSeed, Nat.cast_sub hWF, Nat.cast_sub hH]

private theorem profile_partition {u₀ u₁ : I → K} {q : ℕ} {f : Model u₀ u₁ q}
    (cap : ∀ i, f.k i ≤ 3) :
    count f.k 0 + count f.k 1 + count f.k 3 + (regular f).card + exceptionalCount f = 2097152 := by
  have regs : (regular f).card ≤ count f.k 2 := by
    unfold regular count
    apply Finset.card_le_card
    intro i hi
    obtain ⟨hu, hok⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨hu, hok.1⟩
  have part := B6407GateOrdinary.sum_by_k (Finset.univ : Finset I) f.k cap (fun _ => 1)
  simp only [Finset.sum_const, smul_eq_mul, Finset.card_univ, BinaryLargeGap.index_card, mul_one] at part
  change 2097152 = count f.k 0 + count f.k 1 + count f.k 2 + count f.k 3 at part
  unfold exceptionalCount
  omega

private theorem total_linear (W WF : ℤ) (q H h : ℕ)
    (t n₀ n₁ n₃ nReg E f tau : ℤ) (part : n₀ + n₁ + n₃ + nReg + E = 2097152)
    (ww : W = affineWeight n₀ n₁ n₃ E f) (tw : WF = t + 5242874) :
    sourcePart q h W tau - cofactorPart q H h W WF tau - 2 * affineDebt q H n₀ n₁ n₃ nReg f =
      rawMargin q H h t n₀ n₁ n₃ E f tau := by
  unfold rawMargin
  have rr : nReg = 2097152 - n₀ - n₁ - n₃ - E := by omega
  rw [ww, tw, rr]

theorem surplus_of_affine {u₀ u₁ : I → K} {q : ℕ} {marks : Bool} (hq : q = 1 ∨ q = 2) (f : Model u₀ u₁ q)
    (wfLo : 5242874 ≤ f.WF) (height : mixed q f.F ≤ 106 * q)
    (cap : ∀ i, f.k i ≤ 3)
    (d : K[X][X]) (red : IsReduced ((f.F.coeff 1).coeff 4) d)
    (pass : AffinePassFor f d.natDegree marks) : NativeSurplus f d marks := by
  let H := mixed q f.F
  let h := seedDegree d
  let T := auxSeed q
  let tau := d.natDegree
  let t : ℤ := (f.WF : ℤ) - 5242874
  let n₀ := count f.k 0
  let n₁ := count f.k 1
  let n₃ := count f.k 3
  let nR := (regular f).card
  let nF := (finiteOnes f marks).card
  let nE := exceptionalCount f
  let wt := W f marks
  have part : n₀ + n₁ + n₃ + nR + nE = 2097152 := profile_partition cap
  have intPart : (n₀ : ℤ) + n₁ + n₃ + nR + nE = 2097152 := by exact_mod_cast part
  have weight : (wt : ℤ) = affineWeight n₀ n₁ n₃ nE nF :=
    weight_affine nR n₀ n₁ n₃ nE nF part
  obtain ⟨sr, cr, hW⟩ := widths_from_affine q wt f.WF tau n₀ n₁ n₃ nE nF weight pass
  have seed := (factor_shear_of_reduction f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).2.2
  have Hhi : H ≤ 106 * q := height
  obtain ⟨sT, cT, hT⟩ := seed_room q H h hq Hhi seed
  have src := (rectangle_bounds 1048575 wt 2020 q T 9040 tau h (by decide) (by simpa only [Nat.mul_comm tau] using sr) sT).1
  have cof := (rectangle_bounds 1048575 (wt - f.WF) 2019 q (T - H) 9036 tau h (by decide) (by simpa only [Nat.mul_comm tau] using cr) cT).2
  rw [source_linear] at src
  rw [cofactor_linear _ _ _ _ _ _ hW hT] at cof
  have p := primary_rows_exact (marks := marks) hq f H Hhi cap
  have ex := tail_debt nF T H hT
  have rr : (Fintype.card (B6402RegularSystem.Tests 4020 2020 1020 9040 (T + 2020 * H)) : ℤ)
      = 4120800 * ((T : ℤ) + 2020 * H + 1) := by
    rw [B6402RegularSystem.card_tests 4020 2020 1020 9040 _ (by decide) (by decide)]
    norm_num [B6402InterpolationPrice.regularCost, Nat.cast_mul, Nat.cast_add]
  have zt : 0 ≤ t := by dsimp [t]; omega
  have positive := raw_margin_positive q H h hq (by omega) Hhi seed t n₀ n₁ n₃ nE nF tau pass
  rw [← total_linear (wt : ℤ) f.WF q H h t n₀ n₁ n₃ nR nE nF tau intPart weight (by dsimp [t]; ring)] at positive
  apply (surplus_iff_positive f d).mpr
  unfold marginAtWith
  simp only [slopeCap, ordinateCap, show wY = 1048575 from rfl,
    show 2020 - 1 = 2019 by decide, show 9040 - 4 = 9036 by decide,
    show 9040 + 2020 = 11060 by decide, Nat.cast_add, Nat.cast_mul]
  unfold affineDebt at positive
  unfold groupedPrimary at p
  dsimp only [T, H, h, tau, n₀, n₁, n₃, nR, nF, nE, wt, auxSeed] at src cof p ex rr positive ⊢
  rw [rr]
  linarith only [src, cof, p, ex, positive]

private theorem localBaseM2 :
    rankKerD 2998 2019 = 13415532059 ∧ localMoment 2998 2019 = 36976133186887 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem localBaseM1 :
    rankKerD 2999 2019 = 13425605830 ∧ localMoment 2999 2019 = 37012449883155 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem localBaseC :
    rankKerD 3000 2019 = 13435683640 ∧ localMoment 3000 2019 = 37048790805345 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem localBaseS :
    rankKerD 3000 2020 = 13440665830 ∧ localMoment 3000 2020 = 37068168558485 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem localRegM2 :
    rankKerD 4018 2019 = 25789806389 ∧ localMoment 4018 2019 = 88033673059347 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem localRegS :
    rankKerD 4020 2020 = 25828280740 ∧ localMoment 4020 2020 = 88208845594745 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem localThirdS :
    rankKerD 3400 2020 = 17797470030 ∧ localMoment 3400 2020 = 53642472503685 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem localThirdC :
    rankKerD 3397 2019 = 17755667327 ∧ localMoment 3397 2019 = 53474936199663 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

def encodedCorner (q : ℕ) (corner : Fin 3) (t n₀ n₁ n₃ E f tau : ℤ) : ℤ :=
  if q = 1 then
    ![
      -7156056472018083817990 + 27375232053457928 * t + 60454738270127576 * n₀ +
        30221381032594436 * n₁ - 29463786903142156 * n₃ + 140746577140 * E + 0 * f - 3060280183876760 * tau,
      -7156941009977268798304 + 27375230210185506 * t + 60455154978413994 * n₀ +
        30221799776598474 * n₁ - 29462768213622912 * n₃ + 561525482920 * E + 0 * f - 3060418828116000 * tau,
      -7157554148618047713734 + 27375091565946266 * t + 60455575341221994 * n₀ +
        30222220139406474 * n₁ - 29462512698974912 * n₃ + 981888290920 * E + 0 * f - 3060141333577320 * tau] corner
  else
    ![
      -14312112939265700848474 + 54750464088665634 * t + 120909476499951990 * n₀ +
        60442762045041330 * n₁ - 58927573786641648 * n₃ + 281493154280 * E + 0 * f - 6120560365713320 * tau,
      -14313882015184070809102 + 54750460402120790 * t + 120910309916524826 * n₀ +
        60443599533049406 * n₁ - 58925536407603160 * n₃ + 1123050965840 * E + 0 * f - 6120837654191800 * tau,
      -14315108292465628639962 + 54750183113642310 * t + 120911150642140826 * n₀ +
        60444440258665406 * n₁ - 58925025378307160 * n₃ + 1963776581840 * E + 0 * f - 6120282665114440 * tau] corner

attribute [local irreducible] rankKerD localMoment in
theorem raw_margin_eq_corner (q : ℕ) (hq : q = 1 ∨ q = 2) (corner : Fin 3) (t n₀ n₁ n₃ E f tau : ℤ) :
    rawMargin q (![5 * q, 106 * q, 106 * q] corner) (![0, 0, 101 * q] corner) t n₀ n₁ n₃ E f tau =
      encodedCorner q corner t n₀ n₁ n₃ E f tau := by
  rcases hq with rfl | rfl <;> fin_cases corner <;>
    norm_num [rawMargin, sourcePart, cofactorPart, affineWeight, affineDebt, primaryCost, encodedCorner,
      localBaseM2.1, localBaseM2.2, localBaseM1.1, localBaseM1.2, localBaseC.1, localBaseC.2,
      localBaseS.1, localBaseS.2, localRegM2.1, localRegM2.2, localRegS.1, localRegS.2,
      localThirdS.1, localThirdS.2, localThirdC.1, localThirdC.2] <;> ring

theorem affine_failure (q : ℕ) (hq : q = 1 ∨ q = 2) (t n₀ n₁ n₃ E f tau : ℤ) :
    ¬AffinePass q t n₀ n₁ n₃ E f tau ↔
      affineWeight n₀ n₁ n₃ E f < 11597239500 + 2020 * tau ∨
      affineWeight n₀ n₁ n₃ E f - (t + 5242874) < 11591996625 + 2019 * tau ∨
      encodedCorner q 0 t n₀ n₁ n₃ E f tau ≤ 0 ∨
      encodedCorner q 1 t n₀ n₁ n₃ E f tau ≤ 0 ∨
      encodedCorner q 2 t n₀ n₁ n₃ E f tau ≤ 0 := by
  have zero := raw_margin_eq_corner q hq 0 t n₀ n₁ n₃ E f tau
  have one := raw_margin_eq_corner q hq 1 t n₀ n₁ n₃ E f tau
  have two := raw_margin_eq_corner q hq 2 t n₀ n₁ n₃ E f tau
  change rawMargin q (5 * q) 0 t n₀ n₁ n₃ E f tau = _ at zero
  change rawMargin q (106 * q) 0 t n₀ n₁ n₃ E f tau = _ at one
  change rawMargin q (106 * q) (101 * q) t n₀ n₁ n₃ E f tau = _ at two
  simp only [AffinePass, not_and_or, not_le, not_lt, zero, one, two,
    show (1048575 : ℤ) * (9040 + 2020) = 11597239500 by decide,
    show (1048575 : ℤ) * (9040 + 2020 - 5) = 11591996625 by decide]

theorem conservative_of_encodedCorner (q : ℕ) (hq : q = 1 ∨ q = 2) (corner : Fin 3)
    {t n₀ n₁ n₃ E f tau : ℤ}
    (hn0 : 0 ≤ n₀) (hn1 : 0 ≤ n₁) (hn3 : 0 ≤ n₃) (hE : 0 ≤ E) (htau : 0 ≤ tau)
    (hfail : encodedCorner q corner t n₀ n₁ n₃ E f tau ≤ 0) :
    -261462290687731 + 1000000000 * t + 2208373545 * n₀ + 1103968031 * n₁ -
      1076293595 * n₃ + 5141 * E + 0 * f - 111795182 * tau ≤ 0 := by
  have step : ∀ {c : ℤ}, 0 < c →
      c * (-261462290687731 + 1000000000 * t + 2208373545 * n₀ + 1103968031 * n₁ -
        1076293595 * n₃ + 5141 * E + 0 * f - 111795182 * tau) ≤ 0 →
      -261462290687731 + 1000000000 * t + 2208373545 * n₀ + 1103968031 * n₁ -
        1076293595 * n₃ + 5141 * E + 0 * f - 111795182 * tau ≤ 0 := fun hc h =>
    le_of_not_gt fun hpos => not_lt_of_ge h (mul_pos hc hpos)
  rcases hq with rfl | rfl <;> fin_cases corner
  · norm_num [encodedCorner] at hfail
    exact step (c := 27375232053457928) (by decide) (by linarith only [hfail, hn0, hn1, hn3, hE, htau])
  · norm_num [encodedCorner] at hfail
    exact step (c := 27375230210185506) (by decide) (by linarith only [hfail, hn0, hn1, hn3, hE, htau])
  · norm_num [encodedCorner] at hfail
    exact step (c := 27375091565946266) (by decide) (by linarith only [hfail, hn0, hn1, hn3, hE, htau])
  · norm_num [encodedCorner] at hfail
    exact step (c := 54750464088665634) (by decide) (by linarith only [hfail, hn0, hn1, hn3, hE, htau])
  · norm_num [encodedCorner] at hfail
    exact step (c := 54750460402120790) (by decide) (by linarith only [hfail, hn0, hn1, hn3, hE, htau])
  · norm_num [encodedCorner] at hfail
    exact step (c := 54750183113642310) (by decide) (by linarith only [hfail, hn0, hn1, hn3, hE, htau])

/-- The `H ≤ 2` global Beta inequality forces `AffinePass` unconditionally under coarse bounds. -/
theorem affinePass_of_H_le_2_ineq (q : ℕ) (hq : q = 1 ∨ q = 2)
    {t n₀ n₁ n₃ E f tau : ℤ}
    (ht0 : 0 ≤ t) (hthi : t ≤ 357126)
    (hn0 : 0 ≤ n₀) (hn1 : 0 ≤ n₁) (hn3 : 0 ≤ n₃) (hE : 0 ≤ E) (htau0 : 0 ≤ tau)
    (h01 : n₀ + n₁ ≤ 220000) (hEn3 : E + n₃ ≤ 118000) (htau_le : tau ≤ t)
    (hineq : 80 * 262144 + 9 * tau ≤ 80 * t + 160 + 130 * n₀ + 80 * n₁ - 100 * n₃) :
    AffinePass q t n₀ n₁ n₃ E f tau := by
  by_contra hfail
  rw [affine_failure q hq] at hfail
  rcases hfail with hS | hC | h0 | h1 | h2
  · unfold affineWeight at hS; omega
  · unfold affineWeight at hC; omega
  · have hc := conservative_of_encodedCorner q hq 0 hn0 hn1 hn3 hE htau0 h0
    linarith only [hc, hineq, hn0, hn1, hn3, hE, htau0]
  · have hc := conservative_of_encodedCorner q hq 1 hn0 hn1 hn3 hE htau0 h1
    linarith only [hc, hineq, hn0, hn1, hn3, hE, htau0]
  · have hc := conservative_of_encodedCorner q hq 2 hn0 hn1 hn3 hE htau0 h2
    linarith only [hc, hineq, hn0, hn1, hn3, hE, htau0]

private theorem reserved_room {u₀ u₁ : I → K} {q : ℕ} (_f : Model u₀ u₁ q) :
    2097152 * (106 * q) + priceBudget q ≤
      5000000000000000000 * q - 500000000 * q - escapeReserve q - denominatorReserve q := by
  unfold escapeReserve denominatorReserve
  simp only [priceBudget]
  omega

private theorem card_regular {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) :
    (regular f).card ≤ 2097152 :=
  (Finset.card_le_univ _).trans (le_of_eq BinaryLargeGap.index_card)

theorem capture_6430_of_surplus {u₀ u₁ : I → K} {q : ℕ} {marks : Bool} (hq : q = 1 ∨ q = 2)
    (f : Model u₀ u₁ q) (wfLo : 5242874 ≤ f.WF) (wfHi : f.WF ≤ 5600000)
    (height : mixed q f.F ≤ 106 * q)
    (den : K[X][X]) (red : IsReduced ((f.F.coeff 1).coeff 4) den)
    (cap : ∀ i, f.k i ≤ 3) (n3 : (three f).card ≤ 40000)
    (S : Finset K) (P : K → K[X]) (Az : K → Finset I)
    (native : ∀ z ∈ S, Nonempty (NativeAt f z (P z) (Az z)))
    (gap : ∀ z ∈ S, G_val f.WF f.k (Az z) < 20972)
    (many : ∀ z ∈ S, A6430 ≤ (Az z).card)
    (surplus : NativeSurplus f den marks) :
    PricedCapture6430 u₀ u₁ q S P Az
      (5000000000000000000 * q - 500000000 * q - escapeReserve q - denominatorReserve q) := by
  let H := mixed q f.F
  have hT : H ≤ auxSeed q := height.trans (Nat.mul_le_mul_right q (by decide))
  have wf : wY - 1 ≤ f.WF := (by decide : wY - 1 ≤ 5242874).trans wfLo
  obtain ⟨Q, E, qn, qd, loss, zcap, weight, order, root⟩ := model_capture f den red
    slopeCap ordinateCap (auxSeed q) H (by decide) hT (by decide) le_rfl wf surplus
  have qw : weightedSupportDegree Q wY ≤ priceWeight := cleaned_weight wfHi n3 weight
  have zc (j a : ℕ) : ((Q.coeff j).coeff a).natDegree ≤ priceSeed q :=
    (zcap j a).trans (height_budget q H height)
  have van (z : K) (hz : z ∈ S) (he : z ∉ E) : BCHKSSubstitutionVanish.triEval Q z (P z) = 0 := by
    obtain ⟨d⟩ := native z hz
    have pd : (P z).natDegree ≤ wY := d.message ▸ d.D.hPdeg
    have onF : evalContact (evalZContact f.F z) (P z) = 0 := by
      rw [← d.message, ← d.contact]
      unfold B6407Table4Common.KerD45Data.F
      exact d.D.hFvan
    have fit (i : I) : i ∈ Az z ↔ (P z).eval (BinaryIRSProfile.domain i) = (linePow u₀ u₁ q i).eval z := by
      rw [B6407HybridP64.eval_linePow, ← d.fitSet, d.fullFits, d.message, d.received]
    exact root z he (P z) (Az z) pd onF fit (fit_load (marks := marks) d (many z hz))
  have deficit (z : K) (hz : z ∈ S) :
      (weightedSupportDegree Q wY : ℤ) -
        (∑ i ∈ Az z, (lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) : ℤ)) +
        2 * (base : ℤ) * ((Az z).card - (A6430 : ℤ)) ≤ priceGap := by
    obtain ⟨d⟩ := native z hz
    have ch : G_val f.WF f.k (Az z) = (f.WF : ℤ) - 1048574 - ∑ i ∈ Az z, (2 * (f.k i : ℤ) - 1) :=
      B6407BetaMarked.charge_identity d cap
    have forced : three f ⊆ Az z := all_three_fits d
    exact cleaned_deficit _ f.WF _ _ _ _ _ _ _ _ weight wf (gap z hz) ch
      (order_sum (marks := marks) forced cap
        (fun i => lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)) order)
  exact ⟨E, Q, base, priceDegree, priceSeed q, priceWeight, priceGap, priceBudget q, priceWitness6430 q,
    priced_check_6430 q hq, qn, qd, zc, qw, van, deficit,
    (Nat.add_le_add_right (loss.trans (Nat.mul_le_mul (card_regular f) height)) _).trans (reserved_room f)⟩

theorem payment_6419_of_surplus {u₀ u₁ : I → K} {q : ℕ} {marks : Bool} (hq : q = 1 ∨ q = 2)
    (f : Model u₀ u₁ q) (wfLo : 5242874 ≤ f.WF) (wfHi : f.WF ≤ 5600000)
    (height : mixed q f.F ≤ 106 * q)
    (den : K[X][X]) (red : IsReduced ((f.F.coeff 1).coeff 4) den)
    (cap : ∀ i, f.k i ≤ 3) (n3 : (three f).card ≤ 40000)
    (S : Finset K) (P : K → K[X]) (Az : K → Finset I)
    (native : ∀ z ∈ S, Nonempty (NativeAt f z (P z) (Az z)))
    (gap : ∀ z ∈ S, G_val f.WF f.k (Az z) < 20972)
    (surplus : NativeSurplus f den marks) :
    FamilyPayment u₀ u₁ q S P Az
      (5000000000000000000 * q - 500000000 * q - escapeReserve q - denominatorReserve q) := by
  have many : ∀ z ∈ S, A6430 ≤ (Az z).card := by
    intro z hz
    obtain ⟨d⟩ := native z hz
    exact (by decide : A6430 ≤ B6407HybridP64.A).trans (d.fitSet ▸ d.D.hAz_card)
  let H := mixed q f.F
  have hT : H ≤ auxSeed q := height.trans (Nat.mul_le_mul_right q (by decide))
  have wf : wY - 1 ≤ f.WF := (by decide : wY - 1 ≤ 5242874).trans wfLo
  obtain ⟨Q', E', qn', qd', loss', zcap', weight', order', root'⟩ := model_capture f den red
    slopeCap ordinateCap (auxSeed q) H (by decide) hT (by decide) le_rfl wf surplus
  have qw' : weightedSupportDegree Q' wY ≤ priceWeight := cleaned_weight wfHi n3 weight'
  have zc' (j a : ℕ) : ((Q'.coeff j).coeff a).natDegree ≤ priceSeed q :=
    (zcap' j a).trans (height_budget q H height)
  have van' (z : K) (hz : z ∈ S) (he : z ∉ E') : BCHKSSubstitutionVanish.triEval Q' z (P z) = 0 := by
    obtain ⟨d⟩ := native z hz
    have pd : (P z).natDegree ≤ wY := d.message ▸ d.D.hPdeg
    have onF : evalContact (evalZContact f.F z) (P z) = 0 := by
      rw [← d.message, ← d.contact]
      unfold B6407Table4Common.KerD45Data.F
      exact d.D.hFvan
    have fit (i : I) : i ∈ Az z ↔ (P z).eval (BinaryIRSProfile.domain i) = (linePow u₀ u₁ q i).eval z := by
      rw [B6407HybridP64.eval_linePow, ← d.fitSet, d.fullFits, d.message, d.received]
    exact root' z he (P z) (Az z) pd onF fit (fit_load (marks := marks) d (many z hz))
  have deficit' (z : K) (hz : z ∈ S) :
      (weightedSupportDegree Q' wY : ℤ) -
        (∑ i ∈ Az z, (lineOrd Q' (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) : ℤ)) +
        2 * (base : ℤ) * ((Az z).card - (B6407HybridP64.A : ℤ)) ≤ priceGap := by
    obtain ⟨d⟩ := native z hz
    have ch : G_val f.WF f.k (Az z) = (f.WF : ℤ) - 1048574 - ∑ i ∈ Az z, (2 * (f.k i : ℤ) - 1) :=
      B6407BetaMarked.charge_identity d cap
    have forced : three f ⊆ Az z := all_three_fits d
    have hdef := cleaned_deficit _ f.WF _ _ _ _ _ _ _ _ weight' wf (gap z hz) ch
      (order_sum (marks := marks) forced cap
        (fun i => lineOrd Q' (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)) order')
    have hA : (A6430 : ℤ) ≤ (B6407HybridP64.A : ℤ) := by decide
    have hbase : (0 : ℤ) ≤ 2 * (base : ℤ) := by decide
    nlinarith only [hdef, hA, hbase]
  have ticket : SliceTicket u₀ u₁ q (S \ E') P Az (priceBudget q) :=
    SliceTicket.lineOrder Q' base priceDegree (priceSeed q) priceWeight priceGap (priceWitness6419 q)
      (priced_check_6419 q hq) qn' qd' zc' qw'
      (fun z hz => van' z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
      (fun z hz => deficit' z (Finset.mem_sdiff.mp hz).1)
  refine ⟨E', 1, fun _ => S \ E', fun _ => priceBudget q, fun _ => Finset.sdiff_subset, ?_, fun _ => ticket, ?_⟩
  · intro z hz
    by_cases zz : z ∈ E'
    · exact Finset.mem_union_left _ zz
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ _, Finset.mem_sdiff.mpr ⟨hz, zz⟩⟩)
  · rw [Fin.sum_univ_one]
    exact (Nat.add_le_add_right (loss'.trans (Nat.mul_le_mul (card_regular f) height)) _).trans (reserved_room f)

end ProximityPrize.SubmissionBinaryLower.BetaDirect6430.PayerHle2

/-! ### Payer 2 (`4 ∣ H`): `(s, regularDepth, J) = (2310, 1200, 9000)`, `base = 3000`, `threeDepth = 400`, `T = 1500000000*q` -/

namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430.Payer4dvdH

open B6407GradedShear
open B6407HomogeneousShear (cut)
open B6407TotalDegree (diagonalTop)
open scoped BigOperators

set_option maxRecDepth 6500
set_option maxHeartbeats 2800000

private theorem sourcePrefix2311 :
    affineMoments 1048575 2310 9000 2311 =
      ![2671516, 4114134640, 0, 4313976673070680, 7475043080263220770, 0, 0, 0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem sourcePrefix9001 :
    affineMoments 1048575 2310 9000 9001 =
      ![18128761, 91532585410, 0, 95978760839968930, 586336111798559224795, 0, 0, 0] := by
  apply extendPairReceipt 1048575 2310 9000 2311 3345 0 2310 0 2311 0 0 (by decide) _ _ sourcePrefix2311
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem sourcePrefix11311 :
    affineMoments 1048575 2310 9000 11311 =
      ![20796811, 117600768705, 2055733295, 123313202029726170,
        854236640824148002190, 21890558317773617395, 20876486545145, 2374886890145] := by
  apply extendPairReceipt 1048575 2310 9000 9001 1155 1 2309 2 2309 2 (-2) (by decide) _ _ sourcePrefix9001
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

theorem source_moments :
    affineMoments 1048575 2310 9000 11311 =
      ![20796811, 117600768705, 2055733295, 123313202029726170,
        854236640824148002190, 21890558317773617395, 20876486545145, 2374886890145] :=
  sourcePrefix11311

private theorem cofactorPrefix2310 :
    affineMoments 1048575 2309 8996 2310 =
      ![2669205, 4108796230, 0, 4308378952474135, 7462112345685201820, 0, 0, 0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem cofactorPrefix8996 :
    affineMoments 1048575 2309 8996 8996 =
      ![18110522, 91390842244, 0, 95830132528463202, 585105222402209707669, 0, 0, 0] := by
  apply extendPairReceipt 1048575 2309 8996 2310 3343 0 2309 0 2310 0 0 (by decide) _ _ cofactorPrefix2310
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem cofactorPrefix8997 :
    affineMoments 1048575 2309 8996 8997 =
      ![18112831, 91411614008, 0, 95851913278234916, 585301162027156046813, 0, 0, 0] := by
  rw [show 8997 = 8996 + 1 by decide, momentsNext, cofactorPrefix8996]
  decide +kernel

private theorem cofactorPrefix11305 :
    affineMoments 1048575 2309 8996 11305 =
      ![20778571, 117445673984, 2053062936, 123150573614106676,
        852732342951644151404, 21852432542985751631, 20840126932380, 2370772760124] := by
  apply extendPairReceipt 1048575 2309 8996 8997 1154 1 2309 2 2307 2 (-2) (by decide) _ _ cofactorPrefix8997
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem cofactorPrefix11306 :
    affineMoments 1048575 2309 8996 11306 =
      ![20778572, 117445685289, 2053065245, 123150585468244742,
        852732476962674987534, 21852459914190546025, 20840153035625, 2370778091605] := by
  rw [show 11306 = 11305 + 1 by decide, momentsNext, cofactorPrefix11305]
  decide +kernel

theorem cofactor_moments :
    affineMoments 1048575 2309 8996 11306 =
      ![20778572, 117445685289, 2053065245, 123150585468244742,
        852732476962674987534, 21852459914190546025, 20840153035625, 2370778091605] :=
  cofactorPrefix11306

open P64Caps.Weighted B6407IntFarkas
set_option autoImplicit false

abbrev base : ℕ := 3000
abbrev slopeCap : ℕ := 2310
abbrev regularDepth : ℕ := 1200
abbrev threeDepth : ℕ := 400
abbrev finiteDepth : ℕ := 0
abbrev ordinateCap : ℕ := 9000
abbrev priceDegree : ℕ := 18240
abbrev priceWeight : ℕ := 19428818059
abbrev priceGap : ℕ := 48443010
abbrev auxSeed (q : ℕ) := 1500000000 * q
abbrev priceSeed (q : ℕ) := 1500244860 * q
abbrev priceBudget (q : ℕ) := 4989999999777701888 * q

def priceWitness6430 (q : ℕ) : CapWitness :=
  ⟨true, 315, 3108608410, 400, 400, 431529, 3202343999, 3108682525 * q, 0, 0⟩

def priceWitness6419 (q : ℕ) : CapWitness :=
  ⟨true, 315, 3108608410, 400, 401, 432410, 3202343999, 3108682525 * q, 0, 0⟩

theorem priced_check_6430 (q : ℕ) (hq : q = 1 ∨ q = 2) :
    allowance6430 base priceDegree priceWeight priceGap q (priceSeed q)
      (priceBudget q) (priceWitness6430 q) = true := by
  rcases hq with rfl | rfl <;> decide +kernel

theorem priced_check_6419 (q : ℕ) (hq : q = 1 ∨ q = 2) :
    Binary6407NativeCaps.allowance base priceDegree priceWeight priceGap q (priceSeed q)
      (priceBudget q) (priceWitness6419 q) = true := by
  rcases hq with rfl | rfl <;> decide +kernel

theorem height_budget (q H : ℕ) (height : H ≤ 106 * q) :
    auxSeed q + slopeCap * H ≤ priceSeed q := by
  simp only [auxSeed, slopeCap, priceSeed]
  omega

def sourceWeight (nReg nThree nFinite : ℕ) : ℕ :=
  2 * (base * A6430 + (regularDepth * nReg + threeDepth * nThree) + finiteDepth * nFinite) - 1

theorem cleaned_weight {W WF nReg nThree nFinite : ℕ}
    (wf : WF ≤ 5600000) (three : nThree ≤ 40000)
    (raw : W + 2 * regularDepth * nReg ≤ sourceWeight nReg nThree nFinite + slopeCap * (WF - 1048574)) :
    W ≤ priceWeight := by
  have raw' := raw.trans (Nat.add_le_add_left
    (Nat.mul_le_mul_left slopeCap (Nat.sub_le_sub_right wf 1048574))
    (sourceWeight nReg nThree nFinite))
  have pos : 1 ≤ 2 * (base * A6430 + (regularDepth * nReg + threeDepth * nThree) + finiteDepth * nFinite) :=
    (by decide : 1 ≤ 2 * (base * A6430)).trans
      (Nat.mul_le_mul_left _ ((Nat.le_add_right ..).trans (Nat.le_add_right ..)))
  unfold sourceWeight at raw'
  zify [pos] at raw' three ⊢
  norm_num [base, A6430, regularDepth, threeDepth, finiteDepth, slopeCap, priceWeight] at raw' ⊢
  linarith only [raw', three]

theorem cleaned_deficit (W WF nReg nThree nFinite fits fitFinite : ℕ)
    (G lineSum charge : ℤ)
    (raw : W + 2 * regularDepth * nReg ≤ sourceWeight nReg nThree nFinite + slopeCap * (WF - 1048574))
    (wf : 1048574 ≤ WF)
    (gap : G < 20972) (rootGap : G = (WF : ℤ) - 1048574 - charge)
    (order : (2 * base : ℤ) * fits + 2 * threeDepth * nThree + 2 * finiteDepth * fitFinite + slopeCap * charge ≤ lineSum) :
    (W : ℤ) - lineSum + 2 * base * (fits - (A6430 : ℤ)) ≤ priceGap := by
  have sp : 1 ≤ 2 * (base * A6430 + (regularDepth * nReg + threeDepth * nThree) + finiteDepth * nFinite) := by
    simp only [base, A6430, regularDepth, threeDepth, finiteDepth]
    omega
  unfold sourceWeight at raw
  zify [sp, wf] at raw
  simp only [base, A6430, threeDepth, finiteDepth, slopeCap, priceGap] at raw order ⊢
  omega

open B6407BetaMarked (finiteOnes finiteOnes_spec)
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor
open B6402PrimarySystem B6402SeedCoordinates B6402QuotientSpace B6402MixedDegree
open B6402ExceptionalSystem B6402ExceptionalSupport
open B6407NativeLabelAssembly B6407HomogeneousShear B6407ScaledShearPullback
open B6407MixedGradedShear
open B6407MixedTotal (regular three)
open B6407LabelFibre (exceptional)
open B6407HybridP64 (linePow)
open B6401FactorBound (G_val)
open B6407GateOrdinary (count)
open B6407H16Total (exceptionalCount)
open B6407TotalDegree (seeds_exact)
open B6402LocalMoments P64LineOrder
open scoped Classical

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X

noncomputable def primary {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) (i : I) (marks : Bool := true) :=
  base + (if i ∈ regular f then regularDepth else 0) + (if i ∈ three f then threeDepth else 0) +
    (if i ∈ finiteOnes f marks then finiteDepth else 0)

noncomputable def missed {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) (i : I) (marks : Bool := true) :=
  (if i ∈ regular f then regularDepth else 0) + (if i ∈ finiteOnes f marks then finiteDepth else 0)

noncomputable def W {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) (marks : Bool := true) : ℕ :=
  sourceWeight (regular f).card (three f).card (finiteOnes f marks).card

private theorem abstract_load {J : Type} [Fintype J] [DecidableEq J]
    (R F B A : Finset J) (all : B ⊆ A) (many : A6430 ≤ A.card) :
    sourceWeight R.card B.card F.card <
      ∑ i, if i ∈ A then 2 * (base + (if i ∈ R then regularDepth else 0) +
          (if i ∈ B then threeDepth else 0) + (if i ∈ F then finiteDepth else 0))
        else 2 * ((if i ∈ R then regularDepth else 0) + (if i ∈ F then finiteDepth else 0)) := by
  have h (i : J) :
      (if i ∈ A then 2 * (base + (if i ∈ R then regularDepth else 0) +
          (if i ∈ B then threeDepth else 0) + (if i ∈ F then finiteDepth else 0))
        else 2 * ((if i ∈ R then regularDepth else 0) + (if i ∈ F then finiteDepth else 0))) =
      ((if i ∈ A then 2 * base else 0) + (if i ∈ R then 2 * regularDepth else 0) +
        (if i ∈ B then 2 * threeDepth else 0) + (if i ∈ F then 2 * finiteDepth else 0)) := by
    by_cases hi : i ∈ A
    · simp only [ite_eq_left hi]; split_ifs <;> rfl
    · have nb : i ∉ B := fun h => hi (all h)
      simp only [ite_eq_right hi, ite_eq_right nb, zero_add, add_zero]
      split_ifs <;> rfl
  simp only [h, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.sum_const, smul_eq_mul, sourceWeight, base, A6430, regularDepth, threeDepth, finiteDepth]
  dsimp only [A6430] at many
  omega

theorem all_three_fits {u₀ u₁ : I → K} {q : ℕ} {f : Model u₀ u₁ q}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az) :
    three f ⊆ Az := by
  intro i hi
  rw [← d.fitSet]
  exact d.forcedFits i (d.orders ▸ (Finset.mem_filter.mp hi).2)

theorem fit_load {u₀ u₁ : I → K} {q : ℕ} {marks : Bool} {f : Model u₀ u₁ q}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az) (many : A6430 ≤ Az.card) :
    W f marks < ∑ i, if i ∈ Az then 2 * primary f i marks else 2 * missed f i marks :=
  abstract_load (regular f) (finiteOnes f marks) (three f) Az (all_three_fits d) many

theorem order_at (k r t b l : ℕ) (hk : k ≤ 3)
    (eq : resultantOrder (3000 + r + t + b) k slopeCap ≤ l + 2 * r) :
    (2 * 3000 : ℤ) + 2 * t + 2 * b + slopeCap * (2 * (k : ℤ) - 1) ≤ l := by
  interval_cases k <;> simp [resultantOrder, slopeCap] at eq ⊢ <;> omega

theorem order_sum {u₀ u₁ : I → K} {q : ℕ} {marks : Bool} {f : Model u₀ u₁ q}
    {Az : Finset I} (forced : three f ⊆ Az) (cap : ∀ i, f.k i ≤ 3)
    (L : I → ℕ) (low : ∀ i, resultantOrder (primary f i marks) (f.k i) slopeCap ≤
      L i + (if i ∈ regular f then 2 * regularDepth else 0)) :
    (2 * base : ℤ) * Az.card + 2 * threeDepth * (three f).card +
      2 * finiteDepth * (Az ∩ finiteOnes f marks).card + slopeCap * (∑ i ∈ Az, (2 * (f.k i : ℤ) - 1)) ≤
      ∑ i ∈ Az, (L i : ℤ) := by
  have site (i : I) :
      (2 * base : ℤ) + (if i ∈ three f then (2 * threeDepth : ℤ) else 0) +
        (if i ∈ finiteOnes f marks then (2 * finiteDepth : ℤ) else 0) + slopeCap * (2 * (f.k i : ℤ) - 1) ≤ L i := by
    have h := order_at (f.k i) (if i ∈ regular f then regularDepth else 0)
      (if i ∈ three f then threeDepth else 0) (if i ∈ finiteOnes f marks then finiteDepth else 0)
      (L i) (cap i) (by simpa only [primary, base, slopeCap, mul_ite, mul_zero] using low i)
    push_cast at h
    norm_num [base, slopeCap, regularDepth, threeDepth, finiteDepth, mul_ite, mul_zero] at h ⊢
    exact h
  have h := Finset.sum_le_sum (s := Az) (fun i _ => site i)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib] at h
  rw [← Finset.sum_filter, ← Finset.sum_filter] at h
  rw [Finset.filter_mem_eq_inter, Finset.filter_mem_eq_inter,
    Finset.inter_eq_right.mpr forced, Finset.sum_const, Finset.sum_const, Finset.sum_const,
    ← Finset.mul_sum] at h
  simpa only [nsmul_eq_mul, mul_comm] using h

def SurplusAt {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) (d : K[X][X])
    (s J T H : ℕ) (marks : Bool := true) : Prop :=
  (∑ i, Fintype.card (Seeds (primary f i marks) s q T)) +
    (regular f).card * Fintype.card (B6402RegularSystem.Tests 4200 s 1200 J (T + s * H)) +
    Fintype.card (ExceptionalRows (Fin (finiteOnes f marks).card) s (J + s) T H (fun _ => 0)) +
    Fintype.card (GradedSlots wY (W f marks - f.WF) (s - 1) q (T - mixed q f.F) (J - 4) d.natDegree (seedDegree d)) <
  Fintype.card (GradedSlots wY (W f marks) s q T J d.natDegree (seedDegree d)) +
    (∑ i, Fintype.card (Seeds (primary f i marks - f.k i) (s - 1) q (T - H))) +
    Fintype.card (ExceptionalColumns (Fin (finiteOnes f marks).card) s (J + s) T H (fun _ => 0) (fun _ => 4))

def NativeSurplus {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) (d : K[X][X]) (marks : Bool := true) : Prop :=
  SurplusAt f d slopeCap ordinateCap (auxSeed q) (mixed q f.F) marks

private theorem enum {J : Type} [DecidableEq J] (S : Finset J) :
    ∃ reg : Fin S.card → J, (∀ r, reg r ∈ S) ∧ ∀ i ∈ S, ∃ r, reg r = i := by
  let e : Fin S.card ≃ ↥S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  refine ⟨fun r => (e r).val, fun r => (e r).property, ?_⟩
  intro i hi
  exact ⟨e.symm ⟨i, hi⟩, congrArg Subtype.val (e.apply_symm_apply ⟨i, hi⟩)⟩

private theorem regular_site {u₀ u₁ : I → K} {q : ℕ} {marks : Bool} (f : Model u₀ u₁ q)
    (i : I) (hit : i ∈ regular f) : f.k i = 2 ∧
      evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i) ≠ 0 ∧ primary f i marks = 4200 ∧ missed f i marks = 1200 := by
  have h := (Finset.mem_filter.mp hit).2
  have hn : i ∉ three f := fun m => (by decide : (2 : ℕ) ≠ 3)
    (h.1.symm.trans (Finset.mem_filter.mp m).2)
  have hf : i ∉ finiteOnes f marks := fun m => (by decide : (2 : ℕ) ≠ 1)
    (h.1.symm.trans (finiteOnes_spec m).1)
  exact ⟨h.1, h.2, by simp [primary, base, regularDepth, hit, hn, hf], by simp [missed, regularDepth, hit, hf]⟩

private theorem finite_site {u₀ u₁ : I → K} {q : ℕ} {marks : Bool} (f : Model u₀ u₁ q)
    (i : I) (hit : i ∈ finiteOnes f marks) : f.k i = 1 ∧ exceptional f i ∧ missed f i marks = 0 := by
  have h := finiteOnes_spec hit
  have hr : i ∉ regular f := fun m => (by decide : (1 : ℕ) ≠ 2)
    (h.1.symm.trans (Finset.mem_filter.mp m).2.1)
  exact ⟨h.1, h.2, by simp [missed, finiteDepth, hit, hr]⟩

private theorem tests_const {R : Type} [Fintype R] (m : R → ℕ) (s J T : ℕ)
    (h : ∀ i, m i = 4200) :
    (∑ i, Fintype.card (B6402RegularSystem.Tests (m i) s 1200 J T)) =
      Fintype.card R * Fintype.card (B6402RegularSystem.Tests 4200 s 1200 J T) := by
  simp only [h, Finset.sum_const, smul_eq_mul, Finset.card_univ]

private theorem finite_tail {u₀ u₁ : I → K} {q H : ℕ} {marks : Bool} (f : Model u₀ u₁ q)
    (height : mixed q f.F ≤ H) (i : I) (hi : i ∈ finiteOnes f marks) :
    ∃ L : Fibre K, L ≠ 0 ∧ Bounds L 0 4 H ∧
      (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) f.fc).coeff 0 =
        (X : Fibre K) ^ 1 * L := by
  obtain ⟨k, ex, _⟩ := finite_site f i hi
  obtain ⟨L, n, b, e⟩ := exceptional_fibre f height i ex
  rw [k] at b e
  exact ⟨L, n, b, e⟩

theorem model_capture {u₀ u₁ : I → K} {q : ℕ} {marks : Bool} (f : Model u₀ u₁ q)
    (d : K[X][X]) (red : IsReduced ((f.F.coeff 1).coeff 4) d)
    (s J T H : ℕ) (hs : 1 ≤ s) (hH : H ≤ T) (room : 4 ≤ J + s)
    (height : mixed q f.F ≤ H) (wf : wY - 1 ≤ f.WF) (surplus : SurplusAt f d s J T H marks) :
    ∃ (Q : BiPoly (Polynomial K)) (E : Finset K), Q ≠ 0 ∧ Q.natDegree ≤ J + 4 * s ∧
      E.card ≤ (regular f).card * H ∧ (∀ j a, ((Q.coeff j).coeff a).natDegree ≤ T + s * H) ∧
      weightedSupportDegree Q wY + 2 * regularDepth * (regular f).card ≤ W f marks + s * (f.WF - (wY - 1)) ∧
      (∀ i, resultantOrder (primary f i marks) (f.k i) s ≤ lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) +
        (if i ∈ regular f then 2 * regularDepth else 0)) ∧
      ∀ z ∉ E, ∀ (P : K[X]) (fits : Finset I), P.natDegree ≤ wY → evalContact (evalZContact f.F z) P = 0 →
        (∀ i, i ∈ fits ↔ P.eval (BinaryIRSProfile.domain i) = (linePow u₀ u₁ q i).eval z) →
        W f marks < (∑ i, if i ∈ fits then 2 * primary f i marks else 2 * missed f i marks) →
        BCHKSSubstitutionVanish.triEval Q z P = 0 := by
  obtain ⟨r, rmem, ronto⟩ := enum (regular f)
  obtain ⟨e, emem, eonto⟩ := enum (finiteOnes f marks)
  choose L Ln Lb Lf using fun i => finite_tail f height (e i) (emem i)
  have budget :
      (∑ i, Fintype.card (Seeds (primary f i marks) s q T)) +
        (∑ j, Fintype.card (B6402RegularSystem.Tests (primary f (r j) marks) s 1200 J (T + s * H))) +
        Fintype.card (ExceptionalRows (Fin (finiteOnes f marks).card) s (J + s) T H (fun _ => 0)) +
        Fintype.card (GradedSlots wY (W f marks - wdeg wY f.F) (s - 1) q (T - mixed q f.F) (J - 4) d.natDegree (seedDegree d)) <
      Fintype.card (GradedSlots wY (W f marks) s q T J d.natDegree (seedDegree d)) +
        (∑ i, Fintype.card (Seeds (primary f i marks - f.k i) (s - 1) q (T - H))) +
        Fintype.card (ExceptionalColumns (Fin (finiteOnes f marks).card) s (J + s) T H (fun _ => 0) (fun _ => 4)) := by
    rw [tests_const _ s J _ (fun i => (regular_site (marks := marks) f _ (rmem i)).2.2.1), Fintype.card_fin, f.fw]
    exact surplus
  have cover (i : I) (hi : i ∈ regular f) : ∃ j, r j = i ∧ (1200 : ℕ) = regularDepth := by
    obtain ⟨j, hj⟩ := ronto i hi
    exact ⟨j, hj, rfl⟩
  have mark (i : I) (non : missed f i marks ≠ 0) :
      (∃ j, r j = i ∧ 1200 = missed f i marks) ∨ (∃ j, e j = i ∧ 0 = missed f i marks) := by
    by_cases hr : i ∈ regular f
    · obtain ⟨j, hj⟩ := ronto i hr
      exact Or.inl ⟨j, hj, (regular_site (marks := marks) f i hr).2.2.2.symm⟩
    by_cases hf : i ∈ finiteOnes f marks
    · obtain ⟨j, hj⟩ := eonto i hf
      exact Or.inr ⟨j, hj, (finite_site f i hf).2.2.symm⟩
    · simp [missed, hr, hf] at non
  have cd := (factor_shear_of_reduction f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).1
  obtain ⟨Q, E, qn, qd, loss, seed, wt, ord, van⟩ := interpolate_cleared
    (J := J) (JB := J + s) (by decide : 1 < wY) hs hH (Or.inr le_rfl)
    BinaryIRSProfile.domain (linePow u₀ u₁ q) r e (regular f) regularDepth f.k
    (fun i => primary f i marks) (fun i => missed f i marks)
    (fun _ => 1200) (fun _ => 0) (fun _ => 1) cover mark f.fc f.F f.eq height f.irreducible f.slope f.invariant
    f.fw.le wf f.quartic f.ord f.degree f.lifted f.exactOrd (B6407HybridP64.linePow_natDegree_le u₀ u₁ q)
    d red.1 red.2.1 cd (fun i => (regular_site (marks := marks) f _ (rmem i)).1)
    (fun i => (regular_site (marks := marks) f _ (rmem i)).2.1)
    L (fun _ => 4) (fun _ => room) Ln (fun _ => by decide) Lb Lf budget
  rw [Fintype.card_fin] at loss
  exact ⟨Q, E, qn, qd, loss, seed, wt, ord, van⟩

noncomputable def marginAtWith {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) (tau h J T : ℕ) (marks : Bool := true) : ℤ :=
  let s := slopeCap
  let H := mixed q f.F
  let lhs :=
    (∑ i, Fintype.card (Seeds (primary f i marks) s q T)) +
    (regular f).card * Fintype.card (B6402RegularSystem.Tests 4200 s 1200 J (T + s * H)) +
    Fintype.card (ExceptionalRows (Fin (finiteOnes f marks).card) s (J + s) T H (fun _ => 0)) +
    gradedCount wY (W f marks - f.WF) (s - 1) q (T - H) (J - 4) tau h
  let rhs := gradedCount wY (W f marks) s q T J tau h +
    (∑ i, Fintype.card (Seeds (primary f i marks - f.k i) (s - 1) q (T - H))) +
    Fintype.card (ExceptionalColumns (Fin (finiteOnes f marks).card) s (J + s) T H (fun _ => 0) (fun _ => 4))
  (rhs : ℤ) - lhs

theorem surplus_iff_positive {u₀ u₁ : I → K} {q : ℕ} {marks : Bool}
    (f : Model u₀ u₁ q) (d : K[X][X]) :
    NativeSurplus f d marks ↔
      0 < marginAtWith f d.natDegree (seedDegree d) ordinateCap (auxSeed q) marks := by
  unfold NativeSurplus SurplusAt marginAtWith
  simp only [sub_pos, Int.ofNat_lt, gradedCount_card _ _ _ _ _ _ _ _ (by decide : 1 < wY)]

def primaryCost (q T H m k : ℕ) : ℤ :=
  (rankKerD m 2310 : ℤ) * (T + 1) - q * localMoment m 2310 -
    ((rankKerD (m - k) 2309 : ℤ) * ((T : ℤ) - H + 1) - q * localMoment (m - k) 2309)

def groupedPrimary (q T H n₀ n₁ n₃ nReg nFin : ℕ) : ℤ :=
  let c := primaryCost q T H 3000 2
  let a := primaryCost q T H 3000 1
  2097152 * c + (n₀ : ℤ) * (primaryCost q T H 3000 0 - c) + n₁ * (a - c) +
    n₃ * (primaryCost q T H 3400 3 - c) + nReg * (primaryCost q T H 4200 2 - c) +
    nFin * (primaryCost q T H 3000 1 - a)

theorem primary_grouped {u₀ u₁ : I → K} {q : ℕ} {marks : Bool} (f : Model u₀ u₁ q) (T H : ℕ)
    (cap : ∀ i, f.k i ≤ 3) :
    (∑ i, primaryCost q T H (primary f i marks) (f.k i)) =
      groupedPrimary q T H (count f.k 0) (count f.k 1) (count f.k 3)
        (regular f).card (finiteOnes f marks).card := by
  let c := primaryCost q T H 3000 2
  let a := primaryCost q T H 3000 1
  have term (i : I) :
      primaryCost q T H (primary f i marks) (f.k i) =
      c + (if f.k i = 0 then primaryCost q T H 3000 0 - c else 0) +
        (if f.k i = 1 then a - c else 0) + (if f.k i = 3 then primaryCost q T H 3400 3 - c else 0) +
        (if i ∈ regular f then primaryCost q T H 4200 2 - c else 0) +
        (if i ∈ finiteOnes f marks then primaryCost q T H 3000 1 - a else 0) := by
    have hi := cap i
    interval_cases k : f.k i <;>
      simp [primary, regular, three, finiteOnes, k, c, a, base, regularDepth, threeDepth, finiteDepth] <;>
      split_ifs <;> simp_all [Finset.mem_filter]
  simp only [term, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
    Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
    BinaryLargeGap.index_card, count, groupedPrimary]
  rfl

private theorem seed_delta (q T H m k : ℕ) (height : H ≤ T)
    (p : q * (2310 + 2 * m) ≤ T + 1) (c : q * (2309 + 2 * (m - k)) ≤ T - H + 1) :
    (Fintype.card (Seeds m 2310 q T) : ℤ) - Fintype.card (Seeds (m - k) 2309 q (T - H)) =
      primaryCost q T H m k := by
  have a := seeds_exact m 2310 q T p
  have b := seeds_exact (m - k) 2309 q (T - H) c
  unfold primaryCost
  zify [height] at a b
  omega

theorem primary_rows_exact {u₀ u₁ : I → K} {q : ℕ} {marks : Bool} (hq : q = 1 ∨ q = 2)
    (f : Model u₀ u₁ q) (H : ℕ) (height : H ≤ 106 * q) (cap : ∀ i, f.k i ≤ 3) :
    let T := auxSeed q
    ((∑ i, Fintype.card (Seeds (primary f i marks) 2310 q T) : ℕ) : ℤ) -
      ((∑ i, Fintype.card (Seeds (primary f i marks - f.k i) 2309 q (T - H)) : ℕ) : ℤ) =
      groupedPrimary q T H (count f.k 0) (count f.k 1) (count f.k 3)
        (regular f).card (finiteOnes f marks).card := by
  intro T
  have wide : 30000 * q ≤ T := Nat.mul_le_mul_right q (by decide)
  have room (m k : ℕ) (hm : m ≤ 12000) :
      H ≤ T ∧ q * (2310 + 2 * m) ≤ T + 1 ∧ q * (2309 + 2 * (m - k)) ≤ T - H + 1 := by
    have sub := Nat.sub_le m k
    rcases hq with rfl | rfl <;> omega
  have eq (i : I) : (Fintype.card (Seeds (primary f i marks) 2310 q T) : ℤ) -
      Fintype.card (Seeds (primary f i marks - f.k i) 2309 q (T - H)) =
      primaryCost q T H (primary f i marks) (f.k i) := by
    have upper : primary f i marks ≤ 12000 := by unfold primary; split_ifs <;> decide
    obtain ⟨h, p, c⟩ := room (primary f i marks) (f.k i) upper
    exact seed_delta q T H _ _ h p c
  rw [← primary_grouped (marks := marks) f T H cap]
  simp only [Nat.cast_sum, ← Finset.sum_sub_distrib, eq]

theorem tail_debt (n T H : ℕ) (_ht : H ≤ T) :
    (Fintype.card (ExceptionalRows (Fin n) 2310 11310 T H (fun _ => 0)) : ℤ) -
      Fintype.card (ExceptionalColumns (Fin n) 2310 11310 T H (fun _ => 0) (fun _ => 4)) ≤
      n * (0 * ((T : ℤ) + 1) + 0 * H) := by
  simp [ExceptionalRows, ExceptionalColumns]

def affineWeight (n₀ n₁ n₃ E f : ℤ) : ℤ :=
  13916188799 - 2400 * (n₀ + n₁ + E) - 1600 * n₃ + 0 * f

def sourcePart (q h : ℕ) (W tau : ℤ) : ℤ :=
  let T : ℤ := 1500000000 * q
  (W + 1) * ((T + 1) * 20796811 - q * 117600768705 - h * 2055733295) -
    (T + 1) * 123313202029726170 + q * 854236640824148002190 + h * 21890558317773617395 -
    tau * ((T + 1) * 2055733295 - q * 20876486545145 - h * 2374886890145)

def cofactorPart (q H h : ℕ) (W WF tau : ℤ) : ℤ :=
  let T : ℤ := 1500000000 * q
  (W - WF + 2) * ((T - H + 1) * 20778572 - q * 117445685289 - h * 2053065245) -
    (T - H + 1) * 123150585468244742 + q * 852732476962674987534 + h * 21852459914190546025 -
    tau * ((T - H + 1) * 2053065245 - q * 20840153035625 - h * 2370778091605)

def affineDebt (q H : ℕ) (n₀ n₁ n₃ nReg f : ℤ) : ℤ :=
  let T : ℕ := 1500000000 * q
  let c := primaryCost q T H 3000 2
  let a := primaryCost q T H 3000 1
  2097152 * c + n₀ * (primaryCost q T H 3000 0 - c) + n₁ * (a - c) +
    n₃ * (primaryCost q T H 3400 3 - c) + nReg * (primaryCost q T H 4200 2 - c) +
    f * (primaryCost q T H 3000 1 - a) +
    nReg * 4932000 * ((T : ℤ) + 2310 * H + 1) + f * (0 * ((T : ℤ) + 1) + 0 * H)

def rawMargin (q H h : ℕ) (t n₀ n₁ n₃ E f tau : ℤ) : ℤ :=
  let W := affineWeight n₀ n₁ n₃ E f
  sourcePart q h W tau - cofactorPart q H h W (t + 5242874) tau -
    2 * affineDebt q H n₀ n₁ n₃ (2097152 - n₀ - n₁ - n₃ - E) f

def AffinePass (q : ℕ) (t n₀ n₁ n₃ E f tau : ℤ) : Prop :=
  (1048575 * (9000 + 2310) + 2310 * tau ≤ affineWeight n₀ n₁ n₃ E f) ∧
  (1048575 * (9000 + 2310 - 5) + 2309 * tau ≤ affineWeight n₀ n₁ n₃ E f - (t + 5242874)) ∧
  0 < rawMargin q (5 * q) 0 t n₀ n₁ n₃ E f tau ∧
  0 < rawMargin q (106 * q) 0 t n₀ n₁ n₃ E f tau ∧
  0 < rawMargin q (106 * q) (101 * q) t n₀ n₁ n₃ E f tau

theorem raw_margin_positive (q H h : ℕ) (hq : q = 1 ∨ q = 2)
    (_lo : 5 * q ≤ H) (hi : H ≤ 106 * q) (seed : h + 5 * q ≤ H)
    (t n₀ n₁ n₃ E f tau : ℤ) (positive : AffinePass q t n₀ n₁ n₃ E f tau) :
    0 < rawMargin q H h t n₀ n₁ n₃ E f tau := by
  obtain ⟨_, _, p₀, p₁, p₂⟩ := positive
  have eq : 101 * (q : ℤ) * rawMargin q H h t n₀ n₁ n₃ E f tau =
      (106 * (q : ℤ) - H) * rawMargin q (5 * q) 0 t n₀ n₁ n₃ E f tau +
      ((H : ℤ) - 5 * q - h) * rawMargin q (106 * q) 0 t n₀ n₁ n₃ E f tau +
      h * rawMargin q (106 * q) (101 * q) t n₀ n₁ n₃ E f tau := by
    unfold rawMargin sourcePart cofactorPart affineDebt primaryCost
    push_cast
    ring
  have qp : 0 < q := by omega
  have a : 0 ≤ 106 * (q : ℤ) - H := by omega
  have b : 0 ≤ (H : ℤ) - 5 * q - h := by omega
  have c : 0 ≤ (h : ℤ) := by omega
  by_contra! bad
  have left := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 101 * (q : ℤ)) bad
  rcases (show 0 < 106 * (q : ℤ) - H ∨ 0 < (H : ℤ) - 5 * q - h ∨ 0 < (h : ℤ) by omega) with e | e | e
  · have ap := mul_pos e p₀; have bp := mul_nonneg b p₁.le; have cp := mul_nonneg c p₂.le; omega
  · have ap := mul_nonneg a p₀.le; have bp := mul_pos e p₁; have cp := mul_nonneg c p₂.le; omega
  · have ap := mul_nonneg a p₀.le; have bp := mul_nonneg b p₁.le; have cp := mul_pos e p₂; omega

def AffinePassFor {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) (tau : ℕ) (marks : Bool := true) : Prop :=
  AffinePass q ((f.WF : ℤ) - 5242874) (count f.k 0) (count f.k 1) (count f.k 3)
    (exceptionalCount f) (finiteOnes f marks).card tau

private theorem weight_affine (r n₀ n₁ n₃ E f : ℕ) (part : n₀ + n₁ + n₃ + r + E = 2097152) :
    (sourceWeight r n₃ f : ℤ) = affineWeight n₀ n₁ n₃ E f := by
  have nz : 1 ≤ 2 * (base * A6430 + (regularDepth * r + threeDepth * n₃) + finiteDepth * f) :=
    (by decide : 1 ≤ 2 * (base * A6430)).trans
      (Nat.mul_le_mul_left _ ((Nat.le_add_right ..).trans (Nat.le_add_right ..)))
  unfold sourceWeight affineWeight
  push_cast [Nat.cast_sub nz]
  norm_num [base, A6430, regularDepth, threeDepth, finiteDepth]
  omega

private theorem widths_from_affine (q W WF tau : ℕ) (n₀ n₁ n₃ E f : ℤ)
    (w : (W : ℤ) = affineWeight n₀ n₁ n₃ E f)
    (pass : AffinePass q ((WF : ℤ) - 5242874) n₀ n₁ n₃ E f tau) :
    1048575 * (9000 + 2310) + 2310 * tau ≤ W ∧ 1048575 * (8996 + 2309) + 2309 * tau ≤ W - WF ∧ WF ≤ W := by
  obtain ⟨sr, cr, _, _, _⟩ := pass
  rw [← w] at sr cr
  exact ⟨by omega, by omega, by omega⟩

private theorem seed_room (q H h : ℕ) (hq : q = 1 ∨ q = 2) (height : H ≤ 106 * q) (bound : h + 5 * q ≤ H) :
    q * (9000 + 2310) + h * 2310 ≤ auxSeed q + 1 ∧ q * (9000 + 2310 - 5) + h * 2309 ≤ auxSeed q - H + 1 ∧ H ≤ auxSeed q := by
  rcases hq with rfl | rfl <;> simp only [auxSeed] <;> omega

private theorem source_linear (q h W tau : ℕ) :
    rectangleDimension 1048575 W 2310 q (auxSeed q) 9000 tau h 1 = sourcePart q h W tau := by
  rw [rectangle_moment_formula _ _ _ _ _ _ _ _ _ (by decide) (by decide)]
  rw [source_moments]
  norm_num [sourcePart, auxSeed]

private theorem cofactor_linear (q H h W WF tau : ℕ) (hWF : WF ≤ W) (hH : H ≤ auxSeed q) :
    rectangleDimension 1048575 (W - WF) 2309 q (auxSeed q - H) 8996 tau h 2 =
      cofactorPart q H h W WF tau := by
  rw [rectangle_moment_formula _ _ _ _ _ _ _ _ _ (by decide) (by decide)]
  rw [cofactor_moments]
  norm_num [cofactorPart, auxSeed, Nat.cast_sub hWF, Nat.cast_sub hH]

private theorem profile_partition {u₀ u₁ : I → K} {q : ℕ} {f : Model u₀ u₁ q}
    (cap : ∀ i, f.k i ≤ 3) :
    count f.k 0 + count f.k 1 + count f.k 3 + (regular f).card + exceptionalCount f = 2097152 := by
  have regs : (regular f).card ≤ count f.k 2 := by
    unfold regular count
    apply Finset.card_le_card
    intro i hi
    obtain ⟨hu, hok⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨hu, hok.1⟩
  have part := B6407GateOrdinary.sum_by_k (Finset.univ : Finset I) f.k cap (fun _ => 1)
  simp only [Finset.sum_const, smul_eq_mul, Finset.card_univ, BinaryLargeGap.index_card, mul_one] at part
  change 2097152 = count f.k 0 + count f.k 1 + count f.k 2 + count f.k 3 at part
  unfold exceptionalCount
  omega

private theorem total_linear (W WF : ℤ) (q H h : ℕ)
    (t n₀ n₁ n₃ nReg E f tau : ℤ) (part : n₀ + n₁ + n₃ + nReg + E = 2097152)
    (ww : W = affineWeight n₀ n₁ n₃ E f) (tw : WF = t + 5242874) :
    sourcePart q h W tau - cofactorPart q H h W WF tau - 2 * affineDebt q H n₀ n₁ n₃ nReg f =
      rawMargin q H h t n₀ n₁ n₃ E f tau := by
  unfold rawMargin
  have rr : nReg = 2097152 - n₀ - n₁ - n₃ - E := by omega
  rw [ww, tw, rr]

theorem surplus_of_affine {u₀ u₁ : I → K} {q : ℕ} {marks : Bool} (hq : q = 1 ∨ q = 2) (f : Model u₀ u₁ q)
    (wfLo : 5242874 ≤ f.WF) (height : mixed q f.F ≤ 106 * q)
    (cap : ∀ i, f.k i ≤ 3)
    (d : K[X][X]) (red : IsReduced ((f.F.coeff 1).coeff 4) d)
    (pass : AffinePassFor f d.natDegree marks) : NativeSurplus f d marks := by
  let H := mixed q f.F
  let h := seedDegree d
  let T := auxSeed q
  let tau := d.natDegree
  let t : ℤ := (f.WF : ℤ) - 5242874
  let n₀ := count f.k 0
  let n₁ := count f.k 1
  let n₃ := count f.k 3
  let nR := (regular f).card
  let nF := (finiteOnes f marks).card
  let nE := exceptionalCount f
  let wt := W f marks
  have part : n₀ + n₁ + n₃ + nR + nE = 2097152 := profile_partition cap
  have intPart : (n₀ : ℤ) + n₁ + n₃ + nR + nE = 2097152 := by exact_mod_cast part
  have weight : (wt : ℤ) = affineWeight n₀ n₁ n₃ nE nF :=
    weight_affine nR n₀ n₁ n₃ nE nF part
  obtain ⟨sr, cr, hW⟩ := widths_from_affine q wt f.WF tau n₀ n₁ n₃ nE nF weight pass
  have seed := (factor_shear_of_reduction f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).2.2
  have Hhi : H ≤ 106 * q := height
  obtain ⟨sT, cT, hT⟩ := seed_room q H h hq Hhi seed
  have src := (rectangle_bounds 1048575 wt 2310 q T 9000 tau h (by decide) (by simpa only [Nat.mul_comm tau] using sr) sT).1
  have cof := (rectangle_bounds 1048575 (wt - f.WF) 2309 q (T - H) 8996 tau h (by decide) (by simpa only [Nat.mul_comm tau] using cr) cT).2
  rw [source_linear] at src
  rw [cofactor_linear _ _ _ _ _ _ hW hT] at cof
  have p := primary_rows_exact (marks := marks) hq f H Hhi cap
  have ex := tail_debt nF T H hT
  have rr : (Fintype.card (B6402RegularSystem.Tests 4200 2310 1200 9000 (T + 2310 * H)) : ℤ)
      = 4932000 * ((T : ℤ) + 2310 * H + 1) := by
    rw [B6402RegularSystem.card_tests 4200 2310 1200 9000 _ (by decide) (by decide)]
    norm_num [B6402InterpolationPrice.regularCost, Nat.cast_mul, Nat.cast_add]
  have zt : 0 ≤ t := by dsimp [t]; omega
  have positive := raw_margin_positive q H h hq (by omega) Hhi seed t n₀ n₁ n₃ nE nF tau pass
  rw [← total_linear (wt : ℤ) f.WF q H h t n₀ n₁ n₃ nR nE nF tau intPart weight (by dsimp [t]; ring)] at positive
  apply (surplus_iff_positive f d).mpr
  unfold marginAtWith
  simp only [slopeCap, ordinateCap, show wY = 1048575 from rfl,
    show 2310 - 1 = 2309 by decide, show 9000 - 4 = 8996 by decide,
    show 9000 + 2310 = 11310 by decide, Nat.cast_add, Nat.cast_mul]
  unfold affineDebt at positive
  unfold groupedPrimary at p
  dsimp only [T, H, h, tau, n₀, n₁, n₃, nR, nF, nE, wt, auxSeed] at src cof p ex rr positive ⊢
  rw [rr]
  linarith only [src, cof, p, ex, positive]

private theorem localBaseM2 :
    rankKerD 2998 2309 = 14821099129 ∧ localMoment 2998 2309 = 42679240132107 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem localBaseM1 :
    rankKerD 2999 2309 = 14832284615 ∧ localMoment 2999 2309 = 42720772237240 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem localBaseC :
    rankKerD 3000 2309 = 14843474720 ∧ localMoment 3000 2309 = 42762332047135 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem localBaseS :
    rankKerD 3000 2310 = 14848214615 ∧ localMoment 3000 2310 = 42782390706355 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem localRegM2 :
    rankKerD 4198 2309 = 31566590929 ∧ localMoment 4198 2309 = 115102468409707 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem localRegS :
    rankKerD 4200 2310 = 31610661215 ∧ localMoment 4200 2310 = 115316807903955 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem localThirdS :
    rankKerD 3400 2310 = 19696336815 ∧ localMoment 3400 2310 = 61735719105555 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem localThirdC :
    rankKerD 3397 2309 = 19650861262 ∧ localMoment 3397 2309 = 61547403239698 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

def encodedCorner (q : ℕ) (corner : Fin 3) (t n₀ n₁ n₃ E f tau : ℤ) : ℤ :=
  if q = 1 then
    ![
      -8085838220376199362435 + 31167740471200423 * t + 67126788500777616 * n₀ +
        33556556709918246 * n₁ - 33193138077999446 * n₃ + 181863612400 * E + 0 * f - 4002048934484755 * tau,
      -8087281130865014570749 + 31167738372564651 * t + 67127431214239034 * n₀ +
        33557201683780874 * n₁ - 33191787548001912 * n₃ + 829096943200 * E + 0 * f - 4002256294074500 * tau,
      -8088270389937801339764 + 31167531012974906 * t + 67128077949559034 * n₀ +
        33557848419100874 * n₁ - 33191356391121912 * n₃ + 1475832263200 * E + 0 * f - 4001841305421960 * tau] corner
  else
    ![
      -16171676435362134705054 + 62335480921622274 * t + 134253576956804050 * n₀ +
        67113113397465520 * n₁ - 66386276133869958 * n₃ + 363727224800 * E + 0 * f - 8004097866301460 * tau,
      -16174562256339765121682 + 62335476724350730 * t + 134254862383726886 * n₀ +
        67114403345190776 * n₁ - 66383575073874890 * n₃ + 1658193886400 * E + 0 * f - 8004512585480950 * tau,
      -16176540774485338659712 + 62335062005171240 * t + 134256155854366886 * n₀ +
        67115696815830776 * n₁ - 66382712760114890 * n₃ + 2951664526400 * E + 0 * f - 8003682608175870 * tau] corner

attribute [local irreducible] rankKerD localMoment in
theorem raw_margin_eq_corner (q : ℕ) (hq : q = 1 ∨ q = 2) (corner : Fin 3) (t n₀ n₁ n₃ E f tau : ℤ) :
    rawMargin q (![5 * q, 106 * q, 106 * q] corner) (![0, 0, 101 * q] corner) t n₀ n₁ n₃ E f tau =
      encodedCorner q corner t n₀ n₁ n₃ E f tau := by
  rcases hq with rfl | rfl <;> fin_cases corner <;>
    norm_num [rawMargin, sourcePart, cofactorPart, affineWeight, affineDebt, primaryCost, encodedCorner,
      localBaseM2.1, localBaseM2.2, localBaseM1.1, localBaseM1.2, localBaseC.1, localBaseC.2,
      localBaseS.1, localBaseS.2, localRegM2.1, localRegM2.2, localRegS.1, localRegS.2,
      localThirdS.1, localThirdS.2, localThirdC.1, localThirdC.2] <;> ring

theorem affine_failure (q : ℕ) (hq : q = 1 ∨ q = 2) (t n₀ n₁ n₃ E f tau : ℤ) :
    ¬AffinePass q t n₀ n₁ n₃ E f tau ↔
      affineWeight n₀ n₁ n₃ E f < 11859383250 + 2310 * tau ∨
      affineWeight n₀ n₁ n₃ E f - (t + 5242874) < 11854140375 + 2309 * tau ∨
      encodedCorner q 0 t n₀ n₁ n₃ E f tau ≤ 0 ∨
      encodedCorner q 1 t n₀ n₁ n₃ E f tau ≤ 0 ∨
      encodedCorner q 2 t n₀ n₁ n₃ E f tau ≤ 0 := by
  have zero := raw_margin_eq_corner q hq 0 t n₀ n₁ n₃ E f tau
  have one := raw_margin_eq_corner q hq 1 t n₀ n₁ n₃ E f tau
  have two := raw_margin_eq_corner q hq 2 t n₀ n₁ n₃ E f tau
  change rawMargin q (5 * q) 0 t n₀ n₁ n₃ E f tau = _ at zero
  change rawMargin q (106 * q) 0 t n₀ n₁ n₃ E f tau = _ at one
  change rawMargin q (106 * q) (101 * q) t n₀ n₁ n₃ E f tau = _ at two
  simp only [AffinePass, not_and_or, not_le, not_lt, zero, one, two,
    show (1048575 : ℤ) * (9000 + 2310) = 11859383250 by decide,
    show (1048575 : ℤ) * (9000 + 2310 - 5) = 11854140375 by decide]

theorem conservative_of_encodedCorner (q : ℕ) (hq : q = 1 ∨ q = 2) (corner : Fin 3)
    {t n₀ n₁ n₃ E f tau : ℤ}
    (hn0 : 0 ≤ n₀) (hn1 : 0 ≤ n₁) (hn3 : 0 ≤ n₃) (hE : 0 ≤ E) (htau : 0 ≤ tau)
    (hfail : encodedCorner q corner t n₀ n₁ n₃ E f tau ≤ 0) :
    -259509500016915 + 1000000000 * t + 2153726496 * n₀ + 1076643869 * n₁ -
      1064983781 * n₃ + 5834 * E + 0 * f - 128410225 * tau ≤ 0 := by
  have step : ∀ {c : ℤ}, 0 < c →
      c * (-259509500016915 + 1000000000 * t + 2153726496 * n₀ + 1076643869 * n₁ -
        1064983781 * n₃ + 5834 * E + 0 * f - 128410225 * tau) ≤ 0 →
      -259509500016915 + 1000000000 * t + 2153726496 * n₀ + 1076643869 * n₁ -
        1064983781 * n₃ + 5834 * E + 0 * f - 128410225 * tau ≤ 0 := fun hc h =>
    le_of_not_gt fun hpos => not_lt_of_ge h (mul_pos hc hpos)
  rcases hq with rfl | rfl <;> fin_cases corner
  · norm_num [encodedCorner] at hfail
    exact step (c := 31167740471200423) (by decide) (by linarith only [hfail, hn0, hn1, hn3, hE, htau])
  · norm_num [encodedCorner] at hfail
    exact step (c := 31167738372564651) (by decide) (by linarith only [hfail, hn0, hn1, hn3, hE, htau])
  · norm_num [encodedCorner] at hfail
    exact step (c := 31167531012974906) (by decide) (by linarith only [hfail, hn0, hn1, hn3, hE, htau])
  · norm_num [encodedCorner] at hfail
    exact step (c := 62335480921622274) (by decide) (by linarith only [hfail, hn0, hn1, hn3, hE, htau])
  · norm_num [encodedCorner] at hfail
    exact step (c := 62335476724350730) (by decide) (by linarith only [hfail, hn0, hn1, hn3, hE, htau])
  · norm_num [encodedCorner] at hfail
    exact step (c := 62335062005171240) (by decide) (by linarith only [hfail, hn0, hn1, hn3, hE, htau])

/-- The `4 ∣ H` global Beta inequality forces `AffinePass` unconditionally under coarse bounds. -/
theorem affinePass_of_4_dvd_H_ineq (q : ℕ) (hq : q = 1 ∨ q = 2)
    {t n₀ n₁ n₃ E f tau : ℤ}
    (ht0 : 0 ≤ t) (hthi : t ≤ 357126)
    (hn0 : 0 ≤ n₀) (hn1 : 0 ≤ n₁) (hn3 : 0 ≤ n₃) (hE : 0 ≤ E) (htau0 : 0 ≤ tau)
    (h01 : n₀ + n₁ ≤ 220000) (hEn3 : E + n₃ ≤ 118000) (htau_le : tau ≤ t)
    (hineq : 144 * 262144 + 19 * tau ≤ 145 * t + 288 + 234 * n₀ + 144 * n₁ - 180 * n₃) :
    AffinePass q t n₀ n₁ n₃ E f tau := by
  by_contra hfail
  rw [affine_failure q hq] at hfail
  rcases hfail with hS | hC | h0 | h1 | h2
  · unfold affineWeight at hS; omega
  · unfold affineWeight at hC; omega
  · have hc := conservative_of_encodedCorner q hq 0 hn0 hn1 hn3 hE htau0 h0
    linarith only [hc, hineq, hn0, hn1, hn3, hE, htau0]
  · have hc := conservative_of_encodedCorner q hq 1 hn0 hn1 hn3 hE htau0 h1
    linarith only [hc, hineq, hn0, hn1, hn3, hE, htau0]
  · have hc := conservative_of_encodedCorner q hq 2 hn0 hn1 hn3 hE htau0 h2
    linarith only [hc, hineq, hn0, hn1, hn3, hE, htau0]

private theorem reserved_room {u₀ u₁ : I → K} {q : ℕ} (_f : Model u₀ u₁ q) :
    2097152 * (106 * q) + priceBudget q ≤
      5000000000000000000 * q - 500000000 * q - escapeReserve q - denominatorReserve q := by
  unfold escapeReserve denominatorReserve
  simp only [priceBudget]
  omega

private theorem card_regular {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) :
    (regular f).card ≤ 2097152 :=
  (Finset.card_le_univ _).trans (le_of_eq BinaryLargeGap.index_card)

theorem capture_6430_of_surplus {u₀ u₁ : I → K} {q : ℕ} {marks : Bool} (hq : q = 1 ∨ q = 2)
    (f : Model u₀ u₁ q) (wfLo : 5242874 ≤ f.WF) (wfHi : f.WF ≤ 5600000)
    (height : mixed q f.F ≤ 106 * q)
    (den : K[X][X]) (red : IsReduced ((f.F.coeff 1).coeff 4) den)
    (cap : ∀ i, f.k i ≤ 3) (n3 : (three f).card ≤ 40000)
    (S : Finset K) (P : K → K[X]) (Az : K → Finset I)
    (native : ∀ z ∈ S, Nonempty (NativeAt f z (P z) (Az z)))
    (gap : ∀ z ∈ S, G_val f.WF f.k (Az z) < 20972)
    (many : ∀ z ∈ S, A6430 ≤ (Az z).card)
    (surplus : NativeSurplus f den marks) :
    PricedCapture6430 u₀ u₁ q S P Az
      (5000000000000000000 * q - 500000000 * q - escapeReserve q - denominatorReserve q) := by
  let H := mixed q f.F
  have hT : H ≤ auxSeed q := height.trans (Nat.mul_le_mul_right q (by decide))
  have wf : wY - 1 ≤ f.WF := (by decide : wY - 1 ≤ 5242874).trans wfLo
  obtain ⟨Q, E, qn, qd, loss, zcap, weight, order, root⟩ := model_capture f den red
    slopeCap ordinateCap (auxSeed q) H (by decide) hT (by decide) le_rfl wf surplus
  have qw : weightedSupportDegree Q wY ≤ priceWeight := cleaned_weight wfHi n3 weight
  have zc (j a : ℕ) : ((Q.coeff j).coeff a).natDegree ≤ priceSeed q :=
    (zcap j a).trans (height_budget q H height)
  have van (z : K) (hz : z ∈ S) (he : z ∉ E) : BCHKSSubstitutionVanish.triEval Q z (P z) = 0 := by
    obtain ⟨d⟩ := native z hz
    have pd : (P z).natDegree ≤ wY := d.message ▸ d.D.hPdeg
    have onF : evalContact (evalZContact f.F z) (P z) = 0 := by
      rw [← d.message, ← d.contact]
      unfold B6407Table4Common.KerD45Data.F
      exact d.D.hFvan
    have fit (i : I) : i ∈ Az z ↔ (P z).eval (BinaryIRSProfile.domain i) = (linePow u₀ u₁ q i).eval z := by
      rw [B6407HybridP64.eval_linePow, ← d.fitSet, d.fullFits, d.message, d.received]
    exact root z he (P z) (Az z) pd onF fit (fit_load (marks := marks) d (many z hz))
  have deficit (z : K) (hz : z ∈ S) :
      (weightedSupportDegree Q wY : ℤ) -
        (∑ i ∈ Az z, (lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) : ℤ)) +
        2 * (base : ℤ) * ((Az z).card - (A6430 : ℤ)) ≤ priceGap := by
    obtain ⟨d⟩ := native z hz
    have ch : G_val f.WF f.k (Az z) = (f.WF : ℤ) - 1048574 - ∑ i ∈ Az z, (2 * (f.k i : ℤ) - 1) :=
      B6407BetaMarked.charge_identity d cap
    have forced : three f ⊆ Az z := all_three_fits d
    exact cleaned_deficit _ f.WF _ _ _ _ _ _ _ _ weight wf (gap z hz) ch
      (order_sum (marks := marks) forced cap
        (fun i => lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)) order)
  exact ⟨E, Q, base, priceDegree, priceSeed q, priceWeight, priceGap, priceBudget q, priceWitness6430 q,
    priced_check_6430 q hq, qn, qd, zc, qw, van, deficit,
    (Nat.add_le_add_right (loss.trans (Nat.mul_le_mul (card_regular f) height)) _).trans (reserved_room f)⟩

theorem payment_6419_of_surplus {u₀ u₁ : I → K} {q : ℕ} {marks : Bool} (hq : q = 1 ∨ q = 2)
    (f : Model u₀ u₁ q) (wfLo : 5242874 ≤ f.WF) (wfHi : f.WF ≤ 5600000)
    (height : mixed q f.F ≤ 106 * q)
    (den : K[X][X]) (red : IsReduced ((f.F.coeff 1).coeff 4) den)
    (cap : ∀ i, f.k i ≤ 3) (n3 : (three f).card ≤ 40000)
    (S : Finset K) (P : K → K[X]) (Az : K → Finset I)
    (native : ∀ z ∈ S, Nonempty (NativeAt f z (P z) (Az z)))
    (gap : ∀ z ∈ S, G_val f.WF f.k (Az z) < 20972)
    (surplus : NativeSurplus f den marks) :
    FamilyPayment u₀ u₁ q S P Az
      (5000000000000000000 * q - 500000000 * q - escapeReserve q - denominatorReserve q) := by
  have many : ∀ z ∈ S, A6430 ≤ (Az z).card := by
    intro z hz
    obtain ⟨d⟩ := native z hz
    exact (by decide : A6430 ≤ B6407HybridP64.A).trans (d.fitSet ▸ d.D.hAz_card)
  let H := mixed q f.F
  have hT : H ≤ auxSeed q := height.trans (Nat.mul_le_mul_right q (by decide))
  have wf : wY - 1 ≤ f.WF := (by decide : wY - 1 ≤ 5242874).trans wfLo
  obtain ⟨Q', E', qn', qd', loss', zcap', weight', order', root'⟩ := model_capture f den red
    slopeCap ordinateCap (auxSeed q) H (by decide) hT (by decide) le_rfl wf surplus
  have qw' : weightedSupportDegree Q' wY ≤ priceWeight := cleaned_weight wfHi n3 weight'
  have zc' (j a : ℕ) : ((Q'.coeff j).coeff a).natDegree ≤ priceSeed q :=
    (zcap' j a).trans (height_budget q H height)
  have van' (z : K) (hz : z ∈ S) (he : z ∉ E') : BCHKSSubstitutionVanish.triEval Q' z (P z) = 0 := by
    obtain ⟨d⟩ := native z hz
    have pd : (P z).natDegree ≤ wY := d.message ▸ d.D.hPdeg
    have onF : evalContact (evalZContact f.F z) (P z) = 0 := by
      rw [← d.message, ← d.contact]
      unfold B6407Table4Common.KerD45Data.F
      exact d.D.hFvan
    have fit (i : I) : i ∈ Az z ↔ (P z).eval (BinaryIRSProfile.domain i) = (linePow u₀ u₁ q i).eval z := by
      rw [B6407HybridP64.eval_linePow, ← d.fitSet, d.fullFits, d.message, d.received]
    exact root' z he (P z) (Az z) pd onF fit (fit_load (marks := marks) d (many z hz))
  have deficit' (z : K) (hz : z ∈ S) :
      (weightedSupportDegree Q' wY : ℤ) -
        (∑ i ∈ Az z, (lineOrd Q' (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) : ℤ)) +
        2 * (base : ℤ) * ((Az z).card - (B6407HybridP64.A : ℤ)) ≤ priceGap := by
    obtain ⟨d⟩ := native z hz
    have ch : G_val f.WF f.k (Az z) = (f.WF : ℤ) - 1048574 - ∑ i ∈ Az z, (2 * (f.k i : ℤ) - 1) :=
      B6407BetaMarked.charge_identity d cap
    have forced : three f ⊆ Az z := all_three_fits d
    have hdef := cleaned_deficit _ f.WF _ _ _ _ _ _ _ _ weight' wf (gap z hz) ch
      (order_sum (marks := marks) forced cap
        (fun i => lineOrd Q' (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)) order')
    have hA : (A6430 : ℤ) ≤ (B6407HybridP64.A : ℤ) := by decide
    have hbase : (0 : ℤ) ≤ 2 * (base : ℤ) := by decide
    nlinarith only [hdef, hA, hbase]
  have ticket : SliceTicket u₀ u₁ q (S \ E') P Az (priceBudget q) :=
    SliceTicket.lineOrder Q' base priceDegree (priceSeed q) priceWeight priceGap (priceWitness6419 q)
      (priced_check_6419 q hq) qn' qd' zc' qw'
      (fun z hz => van' z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
      (fun z hz => deficit' z (Finset.mem_sdiff.mp hz).1)
  refine ⟨E', 1, fun _ => S \ E', fun _ => priceBudget q, fun _ => Finset.sdiff_subset, ?_, fun _ => ticket, ?_⟩
  · intro z hz
    by_cases zz : z ∈ E'
    · exact Finset.mem_union_left _ zz
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ _, Finset.mem_sdiff.mpr ⟨hz, zz⟩⟩)
  · rw [Fin.sum_univ_one]
    exact (Nat.add_le_add_right (loss'.trans (Nat.mul_le_mul (card_regular f) height)) _).trans (reserved_room f)

end ProximityPrize.SubmissionBinaryLower.BetaDirect6430.Payer4dvdH

/-! ### Unified Zero-Palette Beta Branch Closers (`64.30` and `64.19` bridge) -/

namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open P64LineOrder B6402HardFactor B6402MixedDegree B6407Table4Common B6407NativePlace
open B6407NativeLabelAssembly B6407GradedShear B6407ScaledShearPullback
open B6401FactorBound (G_val)
open B6407MixedTotal (three)
open B6407GateOrdinary (count same_counts)
open B6407H16Total (exceptionalCount)
open BetaKernel.NativeTypes
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 3000000

local notation "Fld" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

private theorem reduced_den_le_weight {u₀ u₁ : I → Fld} {q : ℕ}
    (f : Model u₀ u₁ q) (den : Fld[X][X]) (red : IsReduced ((f.F.coeff 1).coeff 4) den) :
    (den.natDegree : ℤ) ≤ (f.WF : ℤ) - 5242874 := by
  have part := factor_shear_of_reduction f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red
  have w := part.2.1
  rw [f.fw] at w
  change den.natDegree + 4 * 1048575 + (1048575 - 1) ≤ f.WF at w
  omega

/-- **Complete `64.30` (`A = 1,480,504`) Zero-Palette Beta Closer:**
Covers the ENTIRE flat Beta branch (`J0`, `PM0`–`PM3`, AND arbitrary high Frobenius
levels `j ≥ 2`) through `64.30` using ONLY the two direct payers `PayerHle2` and
`Payer4dvdH`, with ZERO PM palettes. -/
theorem beta_direct_close_6430 {u₀ u₁ : I → Fld} {q : ℕ} (hq : q = 1 ∨ q = 2)
    (f : Model u₀ u₁ q)
    (wfLo : 5242874 ≤ f.WF) (wfHi : f.WF ≤ 5600000) (height : mixed q f.F ≤ 106 * q)
    (cap : ∀ i, f.k i ≤ 3)
    (h01 : count f.k 0 + count f.k 1 ≤ 220000)
    (hEn3 : exceptionalCount f + (three f).card ≤ 118000)
    (hn3 : (three f).card ≤ 40000)
    (den : Fld[X][X]) (red : IsReduced ((f.F.coeff 1).coeff 4) den)
    (S : Finset Fld) (P : Fld → Fld[X]) (Az : Fld → Finset I)
    (native : ∀ z ∈ S, Nonempty (NativeAt f z (P z) (Az z)))
    (gap : ∀ z ∈ S, G_val f.WF f.k (Az z) < 20972)
    (many : ∀ z ∈ S, A6430 ≤ (Az z).card)
    {z : Fld} (d : NativeAt f z (P z) (Az z))
    (s : KerD45Syzygy d.D) (p0 : s.P0 = 0) (m21 : s.M21 ≠ 0)
    {p Q r : Fld[X]} (data : NativeFlatBetaData s p Q r) (G : PlaceInputs d.D p Q r)
    (stable : (denominator (d.D.gj 2)).natDegree = den.natDegree) :
    PricedCapture6430 u₀ u₁ q S P Az
      (5000000000000000000 * q - 500000000 * q - escapeReserve q - denominatorReserve q) := by
  have capD : ∀ i, d.D.k i ≤ 3 := fun i => d.orders.symm ▸ cap i
  have sc := same_counts d cap
  have hwt : betaWeight d.D = (f.WF : ℤ) - 5242874 := by
    unfold betaWeight; rw [d.weight]
  have hn0_eq : (d.D.n0 : ℤ) = (count f.k 0 : ℤ) := by exact_mod_cast sc.1
  have hn1_eq : (d.D.n1 : ℤ) = (count f.k 1 : ℤ) := by exact_mod_cast sc.2.1
  have hn3_eq : (d.D.n3 : ℤ) = (count f.k 3 : ℤ) := by exact_mod_cast sc.2.2.2
  have htau_le : (den.natDegree : ℤ) ≤ (f.WF : ℤ) - 5242874 := reduced_den_le_weight f den red
  have hthree_eq : (three f).card = count f.k 3 := rfl
  rcases beta_direct_dichotomy data G p0 m21 capD (fun i _ => d.primitiveFibre i) with hle2 | h4dvd
  · rw [hwt, hn0_eq, hn1_eq, hn3_eq, stable] at hle2
    have hpass : PayerHle2.AffinePassFor f den.natDegree false :=
      PayerHle2.affinePass_of_H_le_2_ineq q hq (by omega) (by omega)
        (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
        (Int.natCast_nonneg _) (Int.natCast_nonneg _)
        (by exact_mod_cast h01) (by rw [← hthree_eq]; exact_mod_cast hEn3) htau_le hle2
    exact PayerHle2.capture_6430_of_surplus hq f wfLo wfHi height den red cap hn3 S P Az native gap many
      (PayerHle2.surplus_of_affine hq f wfLo height cap den red hpass)
  · rw [hwt, hn0_eq, hn1_eq, hn3_eq, stable] at h4dvd
    have hpass : Payer4dvdH.AffinePassFor f den.natDegree false :=
      Payer4dvdH.affinePass_of_4_dvd_H_ineq q hq (by omega) (by omega)
        (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
        (Int.natCast_nonneg _) (Int.natCast_nonneg _)
        (by exact_mod_cast h01) (by rw [← hthree_eq]; exact_mod_cast hEn3) htau_le h4dvd
    exact Payer4dvdH.capture_6430_of_surplus hq f wfLo wfHi height den red cap hn3 S P Az native gap many
      (Payer4dvdH.surplus_of_affine hq f wfLo height cap den red hpass)

/-- **`64.19` (`A = 1,481,386`) Zero-Palette Bridge Theorem:**
Instant drop-in closer for the ENTIRE flat Beta branch (`J0`, `PM0`–`PM3`, and
all higher Frobenius levels) at `64.19` using zero PM palettes. -/
theorem beta_direct_payment_6419 {u₀ u₁ : I → Fld} {seed : ℕ} (hq : seed = 1 ∨ seed = 2)
    (f : Model u₀ u₁ seed) (window : ResidualWindow f)
    (geom : B6407SmallGateOrdinary.Geometry f)
    (S : Finset Fld) (P : Fld → Fld[X]) (Az : Fld → Finset I)
    (native : ∀ z ∈ S, Nonempty (NativeAt f z (P z) (Az z)))
    (gap : ∀ z ∈ S, G_val f.WF f.k (Az z) < 20972)
    {z : Fld} (d : NativeAt f z (P z) (Az z)) (low : LowRepresentative d)
    (s : KerD45Syzygy d.D) (p0 : s.P0 = 0)
    {p Q r : Fld[X]} (data : NativeFlatBetaData s p Q r) (G : PlaceInputs d.D p Q r)
    (den : Fld[X][X]) (red : IsReduced ((f.F.coeff 1).coeff 4) den)
    (stable : (denominator (d.D.gj 2)).natDegree = den.natDegree)
    (h01 : d.D.n0 + d.D.n1 ≤ 220000) :
    FamilyPayment u₀ u₁ seed S P Az
      (5000000000000000000 * seed - 500000000 * seed - escapeReserve seed - denominatorReserve seed) := by
  have cap : ∀ i, f.k i ≤ 3 := fun i => d.orders ▸ low.orderCap i
  have wfLo : 5242874 ≤ f.WF := window.lower
  have wfHi : f.WF ≤ 5600000 := window.weightCap.trans (by decide)
  have height : mixed seed f.F ≤ 106 * seed := by have := window.height; omega
  have sc := same_counts d cap
  have h01f : count f.k 0 + count f.k 1 ≤ 220000 := by omega
  have hchg : exceptionalCount f + 3 * (three f).card ≤ 75001 := by
    have h := window.charge
    unfold B6407LabelAlphabet.charge at h
    have he : exceptionalCount f = (B6407LabelAlphabet.exceptions f).card := by
      have hpart := Finset.card_filter_add_card_filter_not (s := Finset.univ.filter fun i : I => f.k i = 2)
        (fun i => evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i) = 0)
      have ha : ((Finset.univ.filter fun i : I => f.k i = 2).filter
          fun i => evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i) = 0).card =
          (B6407LabelAlphabet.exceptions f).card := by
        unfold B6407LabelAlphabet.exceptions B6407LabelFibre.exceptional
        apply congrArg Finset.card; ext i; simp
      have hb : ((Finset.univ.filter fun i : I => f.k i = 2).filter
          fun i => ¬evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i) = 0).card =
          (B6407MixedTotal.regular f).card := by
        unfold B6407MixedTotal.regular B6407LabelFibre.exceptional
        apply congrArg Finset.card; ext i; simp
      have hc : (Finset.univ.filter fun i : I => f.k i = 2).card = B6407GateOrdinary.count f.k 2 := by
        apply congrArg Finset.card; ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [ha, hb, hc] at hpart
      unfold exceptionalCount
      omega
    have h3 : (three f).card = (B6407LabelAlphabet.forced f).card := by
      unfold three B6407LabelAlphabet.forced
      apply congrArg Finset.card; ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hEn3 : exceptionalCount f + (three f).card ≤ 118000 := by omega
  have hn3 : (three f).card ≤ 40000 := by omega
  have m21 : s.M21 ≠ 0 := native_M21_nonzero_of_middle s G.middle (native_representative_beta_gates d low geom).2
  have hwt : betaWeight d.D = (f.WF : ℤ) - 5242874 := by
    unfold betaWeight; rw [d.weight]
  have hn0_eq : (d.D.n0 : ℤ) = (count f.k 0 : ℤ) := by exact_mod_cast sc.1
  have hn1_eq : (d.D.n1 : ℤ) = (count f.k 1 : ℤ) := by exact_mod_cast sc.2.1
  have hn3_eq : (d.D.n3 : ℤ) = (count f.k 3 : ℤ) := by exact_mod_cast sc.2.2.2
  have htau_le : (den.natDegree : ℤ) ≤ (f.WF : ℤ) - 5242874 := reduced_den_le_weight f den red
  have hthree_eq : (three f).card = count f.k 3 := rfl
  rcases beta_direct_dichotomy data G p0 m21 low.orderCap (fun i _ => d.primitiveFibre i) with hle2 | h4dvd
  · rw [hwt, hn0_eq, hn1_eq, hn3_eq, stable] at hle2
    have hpass : PayerHle2.AffinePassFor f den.natDegree false :=
      PayerHle2.affinePass_of_H_le_2_ineq seed hq (by omega) (by omega)
        (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
        (Int.natCast_nonneg _) (Int.natCast_nonneg _)
        (by exact_mod_cast h01f) (by rw [← hthree_eq]; exact_mod_cast hEn3) htau_le hle2
    exact PayerHle2.payment_6419_of_surplus hq f wfLo wfHi height den red cap hn3 S P Az native gap
      (PayerHle2.surplus_of_affine hq f wfLo height cap den red hpass)
  · rw [hwt, hn0_eq, hn1_eq, hn3_eq, stable] at h4dvd
    have hpass : Payer4dvdH.AffinePassFor f den.natDegree false :=
      Payer4dvdH.affinePass_of_4_dvd_H_ineq seed hq (by omega) (by omega)
        (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
        (Int.natCast_nonneg _) (Int.natCast_nonneg _)
        (by exact_mod_cast h01f) (by rw [← hthree_eq]; exact_mod_cast hEn3) htau_le h4dvd
    exact Payer4dvdH.payment_6419_of_surplus hq f wfLo wfHi height den red cap hn3 S P Az native gap
      (Payer4dvdH.surplus_of_affine hq f wfLo height cap den red hpass)

/-- Convenience overload of `beta_direct_payment_6419` taking the standard `64.19`
`tangent` and `alphabet` bounds (matching `BetaKernel6410Models.native_positive_levels_payment_6410`
and `BetaKernelAfterLevelZero` verbatim, without requiring `hpos : 1 ≤ F.j` or `unpaidLong`). -/
theorem beta_direct_payment_6419_of_tangent_alphabet {u₀ u₁ : I → Fld} {seed : ℕ} (hq : seed = 1 ∨ seed = 2)
    (f : Model u₀ u₁ seed) (window : ResidualWindow f)
    (geom : B6407SmallGateOrdinary.Geometry f)
    (S : Finset Fld) (P : Fld → Fld[X]) (Az : Fld → Finset I)
    (native : ∀ z ∈ S, Nonempty (NativeAt f z (P z) (Az z)))
    (gap : ∀ z ∈ S, G_val f.WF f.k (Az z) < 20972)
    {z : Fld} (d : NativeAt f z (P z) (Az z)) (low : LowRepresentative d)
    (s : KerD45Syzygy d.D) (p0 : s.P0 = 0)
    {p Q r : Fld[X]} (data : NativeFlatBetaData s p Q r) (G : PlaceInputs d.D p Q r)
    (den : Fld[X][X]) (red : IsReduced ((f.F.coeff 1).coeff 4) den)
    (stable : (denominator (d.D.gj 2)).natDegree = den.natDegree)
    (tangent : 6 * d.D.n0 + 3 * (d.D.n1 - (nativeFiniteOneSites d.D).card) ≤ 52109)
    (alphabet : (nativeFiniteOneSites d.D).card + 2 * B6407H16Total.nativeExceptional d.D + 6 * d.D.n3 ≤ 150004) :
    FamilyPayment u₀ u₁ seed S P Az
      (5000000000000000000 * seed - 500000000 * seed - escapeReserve seed - denominatorReserve seed) :=
  beta_direct_payment_6419 hq f window geom S P Az native gap d low s p0 data G den red stable (by omega)

end ProximityPrize.SubmissionBinaryLower.BetaDirect6430
