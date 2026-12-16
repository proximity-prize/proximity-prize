import ProximityPrize.SubmissionBinaryLower.BetaDirectInequalities6430
import ProximityPrize.SubmissionBinaryLower.GradedShearAffineMoments6407
import ProximityPrize.SubmissionBinaryLower.BetaMarkedProfile6407
import ProximityPrize.SubmissionBinaryLower.MixedGradedPricedCapture6407
import ProximityPrize.SubmissionBinaryLower.GradedShearNativeFactor6407
import ProximityPrize.SubmissionBinaryLower.TotalDegreeBudgetBridge6407
import ProximityPrize.SubmissionBinaryLower.NativeDenominatorProtocol6407
import ProximityPrize.SubmissionBinaryLower.H16TotalNativeFailure6407
import ProximityPrize.SubmissionBinaryLower.B6410AffineMomentRanges
import ProximityPrize.SubmissionBinaryLower.NativePlaceLowRepresentative6407

namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430

open B6401Params (wY N)
open B6407IntFarkas (CapWitness)
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6407NativeLabelAssembly B6407HybridP64 P64LineOrder P64Caps.Weighted

/-- Target agreement threshold for `64.37` (`A = 1,479,943`). -/
abbrev A6430 : ℕ := 1479782


end ProximityPrize.SubmissionBinaryLower.BetaDirect6430

/-! ### Payer 1 (`H = 1`): `(s, regularDepth, J) = (1740, 851, 8940)`, `base = 3000`, `threeDepth = 335`, `T = 790000000*q` -/

namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430.PayerHle2

open B6407GradedShear
open B6407HomogeneousShear (cut)
open B6407TotalDegree (diagonalTop)
open scoped BigOperators

set_option maxRecDepth 6500
set_option maxHeartbeats 2800000

private theorem sourcePrefix1741 :
    affineMoments 1048575 1740 8940 1741 =
      ![1516411, 1759036760, 0, 1844481091098620, 2407508944156473755, 0, 0, 0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem sourcePrefix8941 :
    affineMoments 1048575 1740 8940 8941 =
      ![14048011, 68684048360, 0, 72020364230208620, 433948014903790041755, 0, 0, 0] := by
  apply extendPairReceipt 1048575 1740 8940 1741 3600 0 1740 0 1741 0 0 (by decide) _ _ sourcePrefix1741
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem sourcePrefix10681 :
    affineMoments 1048575 1740 8940 10681 =
      ![15561811, 83096181840, 878761480, 87132565337991330,
        578090720816549485660, 9039628009182016505, 8620870377280, 764742746080] := by
  apply extendPairReceipt 1048575 1740 8940 8941 870 1 1739 2 1739 2 (-2) (by decide) _ _ sourcePrefix8941
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

theorem source_moments :
    affineMoments 1048575 1740 8940 10681 =
      ![15561811, 83096181840, 878761480, 87132565337991330,
        578090720816549485660, 9039628009182016505, 8620870377280, 764742746080] :=
  sourcePrefix10681

private theorem cofactorPrefix1740 :
    affineMoments 1048575 1739 8936 1740 =
      ![1514670, 1756007420, 0, 1841304602422790, 2401981853860529555, 0, 0, 0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem cofactorPrefix8936 :
    affineMoments 1048575 1739 8936 8936 =
      ![14032112, 68567855894, 0, 71898527735259982, 432971494051480668269, 0, 0, 0] := by
  apply extendPairReceipt 1048575 1739 8936 1740 3598 0 1739 0 1740 0 0 (by decide) _ _ cofactorPrefix1740
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem cofactorPrefix8937 :
    affineMoments 1048575 1739 8936 8937 =
      ![14033851, 68583395598, 0, 71914822278870591, 433117102093185070293, 0, 0, 0] := by
  rw [show 8937 = 8936 + 1 by decide, momentsNext, cofactorPrefix8936]
  decide +kernel

private theorem cofactorPrefix10675 :
    affineMoments 1048575 1739 8936 10675 =
      ![15545911, 82972409699, 877245941, 87002780986845106,
        576962998151106762554, 9019897043461426221, 8602053441575, 762983712799] := by
  apply extendPairReceipt 1048575 1739 8936 8937 869 1 1739 2 1737 2 (-2) (by decide) _ _ cofactorPrefix8937
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem cofactorPrefix10676 :
    affineMoments 1048575 1739 8936 10676 =
      ![15545912, 82972420374, 877247680, 87002792180381492,
        576963117642107683104, 9019916509021201475, 8602072005400, 762986736920] := by
  rw [show 10676 = 10675 + 1 by decide, momentsNext, cofactorPrefix10675]
  decide +kernel

theorem cofactor_moments :
    affineMoments 1048575 1739 8936 10676 =
      ![15545912, 82972420374, 877247680, 87002792180381492,
        576963117642107683104, 9019916509021201475, 8602072005400, 762986736920] :=
  cofactorPrefix10676

open P64Caps.Weighted B6407IntFarkas
set_option autoImplicit false

abbrev base : ℕ := 3000
abbrev slopeCap : ℕ := 1740
abbrev regularDepth : ℕ := 851
abbrev threeDepth : ℕ := 335
abbrev finiteDepth : ℕ := 0
abbrev ordinateCap : ℕ := 8940
abbrev priceDegree : ℕ := 15906
abbrev priceWeight : ℕ := 16831473829
abbrev priceGap : ℕ := 104400000
abbrev auxSeed (q : ℕ) := 790000000 * q
abbrev priceSeed (q : ℕ) := 790071340 * q
abbrev priceBudget (q : ℕ) := 4837467512469344142 * q

def priceWitness6430 (q : ℕ) : CapWitness :=
  ⟨true, 491, 9882703741, 109, 238, 430969, 6123566922, 9882767948 * q, 0, 0⟩

theorem priced_check_6430 (q : ℕ) (hq : q = 1 ∨ q = 2) :
    Binary6407NativeCaps.allowance base priceDegree priceWeight priceGap q (priceSeed q)
      (priceBudget q) (priceWitness6430 q) = true := by
  rcases hq with rfl | rfl <;> decide +kernel

theorem height_budget (q H : ℕ) (height : H ≤ 41 * q) :
    auxSeed q + slopeCap * H ≤ priceSeed q := by
  simp only [auxSeed, slopeCap, priceSeed]
  omega

def sourceWeight (nReg nThree nFinite : ℕ) : ℕ :=
  2 * (base * A6430 + (regularDepth * nReg + threeDepth * nThree) + finiteDepth * nFinite) - 1

theorem cleaned_weight {W WF nReg nThree nFinite : ℕ}
    (wf : WF ≤ 5600000) (three : nThree ≤ 48977)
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
    (gap : G < 60001) (rootGap : G = (WF : ℤ) - 1048574 - charge)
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
    (regular f).card * Fintype.card (B6402RegularSystem.Tests 3851 s 851 J (T + s * H)) +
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
      evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i) ≠ 0 ∧ primary f i marks = 3851 ∧ missed f i marks = 851 := by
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
    (h : ∀ i, m i = 3851) :
    (∑ i, Fintype.card (B6402RegularSystem.Tests (m i) s 851 J T)) =
      Fintype.card R * Fintype.card (B6402RegularSystem.Tests 3851 s 851 J T) := by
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
        (∑ j, Fintype.card (B6402RegularSystem.Tests (primary f (r j) marks) s 851 J (T + s * H))) +
        Fintype.card (ExceptionalRows (Fin (finiteOnes f marks).card) s (J + s) T H (fun _ => 0)) +
        Fintype.card (GradedSlots wY (W f marks - wdeg wY f.F) (s - 1) q (T - mixed q f.F) (J - 4) d.natDegree (seedDegree d)) <
      Fintype.card (GradedSlots wY (W f marks) s q T J d.natDegree (seedDegree d)) +
        (∑ i, Fintype.card (Seeds (primary f i marks - f.k i) (s - 1) q (T - H))) +
        Fintype.card (ExceptionalColumns (Fin (finiteOnes f marks).card) s (J + s) T H (fun _ => 0) (fun _ => 4)) := by
    rw [tests_const _ s J _ (fun i => (regular_site (marks := marks) f _ (rmem i)).2.2.1), Fintype.card_fin, f.fw]
    exact surplus
  have cover (i : I) (hi : i ∈ regular f) : ∃ j, r j = i ∧ (851 : ℕ) = regularDepth := by
    obtain ⟨j, hj⟩ := ronto i hi
    exact ⟨j, hj, rfl⟩
  have mark (i : I) (non : missed f i marks ≠ 0) :
      (∃ j, r j = i ∧ 851 = missed f i marks) ∨ (∃ j, e j = i ∧ 0 = missed f i marks) := by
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
    (fun _ => 851) (fun _ => 0) (fun _ => 1) cover mark f.fc f.F f.eq height f.irreducible f.slope f.invariant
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
    (regular f).card * Fintype.card (B6402RegularSystem.Tests 3851 s 851 J (T + s * H)) +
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
  (rankKerD m 1740 : ℤ) * (T + 1) - q * localMoment m 1740 -
    ((rankKerD (m - k) 1739 : ℤ) * ((T : ℤ) - H + 1) - q * localMoment (m - k) 1739)

def groupedPrimary (q T H n₀ n₁ n₃ nReg nFin : ℕ) : ℤ :=
  let c := primaryCost q T H 3000 2
  let a := primaryCost q T H 3000 1
  2097152 * c + (n₀ : ℤ) * (primaryCost q T H 3000 0 - c) + n₁ * (a - c) +
    n₃ * (primaryCost q T H 3335 3 - c) + nReg * (primaryCost q T H 3851 2 - c) +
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
        (if f.k i = 1 then a - c else 0) + (if f.k i = 3 then primaryCost q T H 3335 3 - c else 0) +
        (if i ∈ regular f then primaryCost q T H 3851 2 - c else 0) +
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
    (p : q * (1740 + 2 * m) ≤ T + 1) (c : q * (1739 + 2 * (m - k)) ≤ T - H + 1) :
    (Fintype.card (Seeds m 1740 q T) : ℤ) - Fintype.card (Seeds (m - k) 1739 q (T - H)) =
      primaryCost q T H m k := by
  have a := seeds_exact m 1740 q T p
  have b := seeds_exact (m - k) 1739 q (T - H) c
  unfold primaryCost
  zify [height] at a b
  omega

theorem primary_rows_exact {u₀ u₁ : I → K} {q : ℕ} {marks : Bool} (hq : q = 1 ∨ q = 2)
    (f : Model u₀ u₁ q) (H : ℕ) (height : H ≤ 41 * q) (cap : ∀ i, f.k i ≤ 3) :
    let T := auxSeed q
    ((∑ i, Fintype.card (Seeds (primary f i marks) 1740 q T) : ℕ) : ℤ) -
      ((∑ i, Fintype.card (Seeds (primary f i marks - f.k i) 1739 q (T - H)) : ℕ) : ℤ) =
      groupedPrimary q T H (count f.k 0) (count f.k 1) (count f.k 3)
        (regular f).card (finiteOnes f marks).card := by
  intro T
  have wide : 30000 * q ≤ T := Nat.mul_le_mul_right q (by decide)
  have room (m k : ℕ) (hm : m ≤ 12000) :
      H ≤ T ∧ q * (1740 + 2 * m) ≤ T + 1 ∧ q * (1739 + 2 * (m - k)) ≤ T - H + 1 := by
    have sub := Nat.sub_le m k
    rcases hq with rfl | rfl <;> omega
  have eq (i : I) : (Fintype.card (Seeds (primary f i marks) 1740 q T) : ℤ) -
      Fintype.card (Seeds (primary f i marks - f.k i) 1739 q (T - H)) =
      primaryCost q T H (primary f i marks) (f.k i) := by
    have upper : primary f i marks ≤ 12000 := by unfold primary; split_ifs <;> decide
    obtain ⟨h, p, c⟩ := room (primary f i marks) (f.k i) upper
    exact seed_delta q T H _ _ h p c
  rw [← primary_grouped (marks := marks) f T H cap]
  simp only [Nat.cast_sum, ← Finset.sum_sub_distrib, eq]

theorem tail_debt (n T H : ℕ) (_ht : H ≤ T) :
    (Fintype.card (ExceptionalRows (Fin n) 1740 10680 T H (fun _ => 0)) : ℤ) -
      Fintype.card (ExceptionalColumns (Fin n) 1740 10680 T H (fun _ => 0) (fun _ => 4)) ≤
      n * (0 * ((T : ℤ) + 1) + 0 * H) := by
  simp [ExceptionalRows, ExceptionalColumns]

def affineWeight (n₀ n₁ n₃ E f : ℤ) : ℤ :=
  12448530703 - 1702 * (n₀ + n₁ + E) - 1032 * n₃ + 0 * f

def sourcePart (q h : ℕ) (W tau : ℤ) : ℤ :=
  let T : ℤ := 790000000 * q
  (W + 1) * ((T + 1) * 15561811 - q * 83096181840 - h * 878761480) -
    (T + 1) * 87132565337991330 + q * 578090720816549485660 + h * 9039628009182016505 -
    tau * ((T + 1) * 878761480 - q * 8620870377280 - h * 764742746080)

def cofactorPart (q H h : ℕ) (W WF tau : ℤ) : ℤ :=
  let T : ℤ := 790000000 * q
  (W - WF + 2) * ((T - H + 1) * 15545912 - q * 82972420374 - h * 877247680) -
    (T - H + 1) * 87002792180381492 + q * 576963117642107683104 + h * 9019916509021201475 -
    tau * ((T - H + 1) * 877247680 - q * 8602072005400 - h * 762986736920)

def affineDebt (q H : ℕ) (n₀ n₁ n₃ nReg f : ℤ) : ℤ :=
  let T : ℕ := 790000000 * q
  let c := primaryCost q T H 3000 2
  let a := primaryCost q T H 3000 1
  2097152 * c + n₀ * (primaryCost q T H 3000 0 - c) + n₁ * (a - c) +
    n₃ * (primaryCost q T H 3335 3 - c) + nReg * (primaryCost q T H 3851 2 - c) +
    f * (primaryCost q T H 3000 1 - a) +
    nReg * 3258479 * ((T : ℤ) + 1740 * H + 1) + f * (0 * ((T : ℤ) + 1) + 0 * H)

def rawMargin (q H h : ℕ) (t n₀ n₁ n₃ E f tau : ℤ) : ℤ :=
  let W := affineWeight n₀ n₁ n₃ E f
  sourcePart q h W tau - cofactorPart q H h W (t + 5242874) tau -
    2 * affineDebt q H n₀ n₁ n₃ (2097152 - n₀ - n₁ - n₃ - E) f

def AffinePass (q : ℕ) (t n₀ n₁ n₃ E f tau : ℤ) : Prop :=
  (1048575 * (8940 + 1740) + 1740 * tau ≤ affineWeight n₀ n₁ n₃ E f) ∧
  (1048575 * (8940 + 1740 - 5) + 1739 * tau ≤ affineWeight n₀ n₁ n₃ E f - (t + 5242874)) ∧
  0 < rawMargin q (5 * q) 0 t n₀ n₁ n₃ E f tau ∧
  0 < rawMargin q (41 * q) 0 t n₀ n₁ n₃ E f tau ∧
  0 < rawMargin q (41 * q) (36 * q) t n₀ n₁ n₃ E f tau

theorem raw_margin_positive (q H h : ℕ) (hq : q = 1 ∨ q = 2)
    (_lo : 5 * q ≤ H) (hi : H ≤ 41 * q) (seed : h + 5 * q ≤ H)
    (t n₀ n₁ n₃ E f tau : ℤ) (positive : AffinePass q t n₀ n₁ n₃ E f tau) :
    0 < rawMargin q H h t n₀ n₁ n₃ E f tau := by
  obtain ⟨_, _, p₀, p₁, p₂⟩ := positive
  have eq : 36 * (q : ℤ) * rawMargin q H h t n₀ n₁ n₃ E f tau =
      (41 * (q : ℤ) - H) * rawMargin q (5 * q) 0 t n₀ n₁ n₃ E f tau +
      ((H : ℤ) - 5 * q - h) * rawMargin q (41 * q) 0 t n₀ n₁ n₃ E f tau +
      h * rawMargin q (41 * q) (36 * q) t n₀ n₁ n₃ E f tau := by
    unfold rawMargin sourcePart cofactorPart affineDebt primaryCost
    push_cast
    ring
  have qp : 0 < q := by omega
  have a : 0 ≤ 41 * (q : ℤ) - H := by omega
  have b : 0 ≤ (H : ℤ) - 5 * q - h := by omega
  have c : 0 ≤ (h : ℤ) := by omega
  by_contra! bad
  have left := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 36 * (q : ℤ)) bad
  rcases (show 0 < 41 * (q : ℤ) - H ∨ 0 < (H : ℤ) - 5 * q - h ∨ 0 < (h : ℤ) by omega) with e | e | e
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
    1048575 * (8940 + 1740) + 1740 * tau ≤ W ∧ 1048575 * (8936 + 1739) + 1739 * tau ≤ W - WF ∧ WF ≤ W := by
  obtain ⟨sr, cr, _, _, _⟩ := pass
  rw [← w] at sr cr
  exact ⟨by omega, by omega, by omega⟩

private theorem seed_room (q H h : ℕ) (hq : q = 1 ∨ q = 2) (height : H ≤ 41 * q) (bound : h + 5 * q ≤ H) :
    q * (8940 + 1740) + h * 1740 ≤ auxSeed q + 1 ∧ q * (8940 + 1740 - 5) + h * 1739 ≤ auxSeed q - H + 1 ∧ H ≤ auxSeed q := by
  rcases hq with rfl | rfl <;> simp only [auxSeed] <;> omega

private theorem source_linear (q h W tau : ℕ) :
    rectangleDimension 1048575 W 1740 q (auxSeed q) 8940 tau h 1 = sourcePart q h W tau := by
  rw [rectangle_moment_formula _ _ _ _ _ _ _ _ _ (by decide) (by decide)]
  rw [source_moments]
  norm_num [sourcePart, auxSeed]

private theorem cofactor_linear (q H h W WF tau : ℕ) (hWF : WF ≤ W) (hH : H ≤ auxSeed q) :
    rectangleDimension 1048575 (W - WF) 1739 q (auxSeed q - H) 8936 tau h 2 =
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
    (wfLo : 5242874 ≤ f.WF) (height : mixed q f.F ≤ 41 * q)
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
  have Hhi : H ≤ 41 * q := height
  obtain ⟨sT, cT, hT⟩ := seed_room q H h hq Hhi seed
  have src := (rectangle_bounds 1048575 wt 1740 q T 8940 tau h (by decide) (by simpa only [Nat.mul_comm tau] using sr) sT).1
  have cof := (rectangle_bounds 1048575 (wt - f.WF) 1739 q (T - H) 8936 tau h (by decide) (by simpa only [Nat.mul_comm tau] using cr) cT).2
  rw [source_linear] at src
  rw [cofactor_linear _ _ _ _ _ _ hW hT] at cof
  have p := primary_rows_exact (marks := marks) hq f H Hhi cap
  have ex := tail_debt nF T H hT
  have rr : (Fintype.card (B6402RegularSystem.Tests 3851 1740 851 8940 (T + 1740 * H)) : ℤ)
      = 3258479 * ((T : ℤ) + 1740 * H + 1) := by
    rw [B6402RegularSystem.card_tests 3851 1740 851 8940 _ (by decide) (by decide)]
    norm_num [B6402InterpolationPrice.regularCost, Nat.cast_mul, Nat.cast_add]
  have zt : 0 ≤ t := by dsimp [t]; omega
  have positive := raw_margin_positive q H h hq (by omega) Hhi seed t n₀ n₁ n₃ nE nF tau pass
  rw [← total_linear (wt : ℤ) f.WF q H h t n₀ n₁ n₃ nR nE nF tau intPart weight (by dsimp [t]; ring)] at positive
  apply (surplus_iff_positive f d).mpr
  unfold marginAtWith
  simp only [slopeCap, ordinateCap, show wY = 1048575 from rfl,
    show 1740 - 1 = 1739 by decide, show 8940 - 4 = 8936 by decide,
    show 8940 + 1740 = 10680 by decide, Nat.cast_add, Nat.cast_mul]
  unfold affineDebt at positive
  unfold groupedPrimary at p
  dsimp only [T, H, h, tau, n₀, n₁, n₃, nR, nF, nE, wt, auxSeed] at src cof p ex rr positive ⊢
  rw [rr]
  linarith only [src, cof, p, ex, positive]

private theorem localBaseM2 :
    rankKerD 2998 1739 = 11980574619 ∧ localMoment 2998 1739 = 31633568147397 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem localBaseM1 :
    rankKerD 2999 1739 = 11989495210 ∧ localMoment 2999 1739 = 31664849356285 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem localBaseC :
    rankKerD 3000 1739 = 11998419280 ∧ localMoment 3000 1739 = 31696151432215 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem localBaseS :
    rankKerD 3000 1740 = 12003715210 ∧ localMoment 3000 1740 = 31715033140995 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem localRegM2 :
    rankKerD 3849 1739 = 20830264885 ∧ localMoment 3849 1739 = 66513143632385 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem localRegS :
    rankKerD 3851 1740 = 20863677046 ∧ localMoment 3851 1740 = 66655238871565 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem localThirdS :
    rankKerD 3335 1740 = 15190616440 ∧ localMoment 3335 1740 = 43426344008525 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem localThirdC :
    rankKerD 3332 1739 = 15153522682 ∧ localMoment 3332 1739 = 43284750496723 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

def encodedCorner (q : ℕ) (corner : Fin 3) (t n₀ n₁ n₃ E f tau : ℤ) : ℤ :=
  rawMargin q (![5 * q, 41 * q, 41 * q] corner) (![0, 0, 36 * q] corner) t n₀ n₁ n₃ E f tau

theorem raw_margin_eq_corner (q : ℕ) (hq : q = 1 ∨ q = 2) (corner : Fin 3) (t n₀ n₁ n₃ E f tau : ℤ) :
    rawMargin q (![5 * q, 41 * q, 41 * q] corner) (![0, 0, 36 * q] corner) t n₀ n₁ n₃ E f tau =
      encodedCorner q corner t n₀ n₁ n₃ E f tau := by
  rfl

theorem affine_failure (q : ℕ) (hq : q = 1 ∨ q = 2) (t n₀ n₁ n₃ E f tau : ℤ) :
    ¬AffinePass q t n₀ n₁ n₃ E f tau ↔
      affineWeight n₀ n₁ n₃ E f < 11198781000 + 1740 * tau ∨
      affineWeight n₀ n₁ n₃ E f - (t + 5242874) < 11193538125 + 1739 * tau ∨
      encodedCorner q 0 t n₀ n₁ n₃ E f tau ≤ 0 ∨
      encodedCorner q 1 t n₀ n₁ n₃ E f tau ≤ 0 ∨
      encodedCorner q 2 t n₀ n₁ n₃ E f tau ≤ 0 := by
  have zero := raw_margin_eq_corner q hq 0 t n₀ n₁ n₃ E f tau
  have one := raw_margin_eq_corner q hq 1 t n₀ n₁ n₃ E f tau
  have two := raw_margin_eq_corner q hq 2 t n₀ n₁ n₃ E f tau
  change rawMargin q (5 * q) 0 t n₀ n₁ n₃ E f tau = _ at zero
  change rawMargin q (41 * q) 0 t n₀ n₁ n₃ E f tau = _ at one
  change rawMargin q (41 * q) (36 * q) t n₀ n₁ n₃ E f tau = _ at two
  simp only [AffinePass, not_and_or, not_le, not_lt, zero, one, two,
    show (1048575 : ℤ) * (8940 + 1740) = 11198781000 by decide,
    show (1048575 : ℤ) * (8940 + 1740 - 5) = 11193538125 by decide]

attribute [local irreducible] rankKerD localMoment in
theorem conservative_of_encodedCorner (q : ℕ) (hq : q = 1 ∨ q = 2) (corner : Fin 3)
    {t n₀ n₁ n₃ E f tau : ℤ}
    (hn0 : 0 ≤ n₀) (hn1 : 0 ≤ n₁) (hn3 : 0 ≤ n₃) (hE : 0 ≤ E) (htau : 0 ≤ tau)
    (hfail : encodedCorner q corner t n₀ n₁ n₃ E f tau ≤ 0) :
    -26742144638590 + 100000000 * t + 229575042 * n₀ + 114765559 * n₁ - 110986851 * n₃ - 9737815 * tau ≤ 0 := by
  rcases hq with rfl | rfl <;> fin_cases corner <;>
    norm_num [rawMargin, sourcePart, cofactorPart, affineWeight, affineDebt, primaryCost, encodedCorner,
      localBaseM2.1, localBaseM2.2, localBaseM1.1, localBaseM1.2, localBaseC.1, localBaseC.2,
      localBaseS.1, localBaseS.2, localRegM2.1, localRegM2.2, localRegS.1, localRegS.2,
      localThirdS.1, localThirdS.2, localThirdC.1, localThirdC.2] at hfail <;>
    linarith only [hfail, hn0, hn1, hn3, hE, htau]

/-- The `H = 1` global Beta inequality forces `AffinePass` unconditionally under coarse bounds. -/
theorem affinePass_of_H_eq_1_ineq (q : ℕ) (hq : q = 1 ∨ q = 2)
    {t n₀ n₁ n₃ E f tau : ℤ}
    (ht0 : 0 ≤ t) (hthi : t ≤ 357126)
    (hn0 : 0 ≤ n₀) (hn1 : 0 ≤ n₁) (hn3 : 0 ≤ n₃) (hE : 0 ≤ E) (htau0 : 0 ≤ tau)
    (h01 : n₀ + n₁ ≤ 223600) (hEn3 : E + n₃ ≤ 146934) (htau_le : tau ≤ t)
    (plane : t + 2 * (n₀ + n₁) ≤ 447200)
    (hineq : 2170 * 262144 + 207 * tau ≤ 2127 * t + 3510 * n₀ + 2160 * n₁ - 2700 * n₃) :
    AffinePass q t n₀ n₁ n₃ E f tau := by
  by_contra hfail
  rw [affine_failure q hq] at hfail
  rcases hfail with hS | hC | h0 | h1 | h2
  · unfold affineWeight at hS; omega
  · unfold affineWeight at hC; omega
  · have hc := conservative_of_encodedCorner q hq 0 hn0 hn1 hn3 hE htau0 h0
    linarith only [hc, hineq, hn0, hn1, hn3, hthi, htau_le, htau0]
  · have hc := conservative_of_encodedCorner q hq 1 hn0 hn1 hn3 hE htau0 h1
    linarith only [hc, hineq, hn0, hn1, hn3, hthi, htau_le, htau0]
  · have hc := conservative_of_encodedCorner q hq 2 hn0 hn1 hn3 hE htau0 h2
    linarith only [hc, hineq, hn0, hn1, hn3, hthi, htau_le, htau0]

private theorem reserved_room {u₀ u₁ : I → K} {q : ℕ} (_f : Model u₀ u₁ q) :
    2097152 * (41 * q) + priceBudget q ≤
      6450000000000000000 * q - 500000000 * q - escapeReserve q - denominatorReserve q := by
  unfold escapeReserve denominatorReserve
  simp only [priceBudget]
  omega

private theorem card_regular {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) :
    (regular f).card ≤ 2097152 :=
  (Finset.card_le_univ _).trans (le_of_eq BinaryLargeGap.index_card)

theorem payment_6430_of_surplus {u₀ u₁ : I → K} {q : ℕ} {marks : Bool} (hq : q = 1 ∨ q = 2)
    (f : Model u₀ u₁ q) (wfLo : 5242874 ≤ f.WF) (wfHi : f.WF ≤ 5600000)
    (height : mixed q f.F ≤ 41 * q)
    (den : K[X][X]) (red : IsReduced ((f.F.coeff 1).coeff 4) den)
    (cap : ∀ i, f.k i ≤ 3) (n3 : (three f).card ≤ 48977)
    (S : Finset K) (P : K → K[X]) (Az : K → Finset I)
    (native : ∀ z ∈ S, Nonempty (NativeAt f z (P z) (Az z)))
    (gap : ∀ z ∈ S, G_val f.WF f.k (Az z) < 60001)
    (surplus : NativeSurplus f den marks) :
    FamilyPayment u₀ u₁ q S P Az
      (6450000000000000000 * q - 500000000 * q - escapeReserve q - denominatorReserve q) := by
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
    SliceTicket.lineOrder Q' base priceDegree (priceSeed q) priceWeight priceGap (priceWitness6430 q)
      (priced_check_6430 q hq) qn' (qd'.trans (by decide)) zc' qw'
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

/-! ### Payer 2 (`H = 2`): `(s, regularDepth, J) = (2604, 1240, 9054)`, `base = 3000`, `threeDepth = 437`, `T = 546600000*q` -/

namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430.Payer4dvdH

open B6407GradedShear
open B6407HomogeneousShear (cut)
open B6407TotalDegree (diagonalTop)
open scoped BigOperators

set_option maxRecDepth 6500
set_option maxHeartbeats 2800000

private theorem sourcePrefix2605 :
    affineMoments 1048575 2604 9054 2605 =
      ![3394315, 5892530840, 0, 6178757579287580, 12068658241743465635, 0, 0, 0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem sourcePrefix9055 :
    affineMoments 1048575 2604 9054 9055 =
      ![20193340, 103822448690, 0, 108865599320719730, 671750744178183474485, 0, 0, 0] := by
  apply extendPairReceipt 1048575 2604 9054 2605 3225 0 2604 0 2605 0 0 (by decide) _ _ sourcePrefix2605
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem sourcePrefix11659 :
    affineMoments 1048575 2604 9054 11659 =
      ![23583748, 137463772938, 2944570216, 144141045008317608,
        1023110610626530848298, 31975981192836186401, 30494706571504, 3834567835840] := by
  apply extendPairReceipt 1048575 2604 9054 9055 1302 1 2603 2 2603 2 (-2) (by decide) _ _ sourcePrefix9055
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

theorem source_moments :
    affineMoments 1048575 2604 9054 11659 =
      ![23583748, 137463772938, 2944570216, 144141045008317608,
        1023110610626530848298, 31975981192836186401, 30494706571504, 3834567835840] :=
  sourcePrefix11659

private theorem cofactorPrefix2604 :
    affineMoments 1048575 2603 9050 2604 =
      ![3391710, 5885747420, 0, 6171644658052790, 12050136194848072475, 0, 0, 0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem cofactorPrefix9050 :
    affineMoments 1048575 2603 9050 9050 =
      ![20173871, 103667010098, 0, 108702610332848833, 670378999197182426855, 0, 0, 0] := by
  apply extendPairReceipt 1048575 2603 9050 2604 3223 0 2603 0 2604 0 0 (by decide) _ _ cofactorPrefix2604
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem cofactorPrefix9051 :
    affineMoments 1048575 2603 9050 9051 =
      ![20176474, 103690567248, 0, 108727311768023580, 670602547185513887205, 0, 0, 0] := by
  rw [show 9051 = 9050 + 1 by decide, momentsNext, cofactorPrefix9050]
  decide +kernel

private theorem cofactorPrefix11653 :
    affineMoments 1048575 2603 9050 11653 =
      ![23564278, 137291370653, 2941177205, 143960268319452247,
        1021386057681781231070, 31925253705837907515, 30446329015457, 3828675310207] := by
  apply extendPairReceipt 1048575 2603 9050 9051 1301 1 2603 2 2601 2 (-2) (by decide) _ _ cofactorPrefix9051
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem cofactorPrefix11654 :
    affineMoments 1048575 2603 9050 11654 =
      ![23564279, 137291382306, 2941179808, 143960280538494119,
        1021386200070276165486, 31925285512003900331, 30446359348216, 3828682085816] := by
  rw [show 11654 = 11653 + 1 by decide, momentsNext, cofactorPrefix11653]
  decide +kernel

theorem cofactor_moments :
    affineMoments 1048575 2603 9050 11654 =
      ![23564279, 137291382306, 2941179808, 143960280538494119,
        1021386200070276165486, 31925285512003900331, 30446359348216, 3828682085816] :=
  cofactorPrefix11654

open P64Caps.Weighted B6407IntFarkas
set_option autoImplicit false

abbrev base : ℕ := 3000
abbrev slopeCap : ℕ := 2604
abbrev regularDepth : ℕ := 1240
abbrev threeDepth : ℕ := 437
abbrev finiteDepth : ℕ := 0
abbrev ordinateCap : ℕ := 9054
abbrev priceDegree : ℕ := 19470
abbrev priceWeight : ℕ := 20773897201
abbrev priceGap : ℕ := 156240000
abbrev auxSeed (q : ℕ) := 546300000 * q
abbrev priceSeed (q : ℕ) := 546406764 * q
abbrev priceBudget (q : ℕ) := 4998670359591265986 * q

def priceWitness6430 (q : ℕ) : CapWitness :=
  ⟨true, 731, 10227132763, 130, 167, 431040, 9149183319, 10227212009 * q, 0, 0⟩

theorem priced_check_6430 (q : ℕ) (hq : q = 1 ∨ q = 2) :
    Binary6407NativeCaps.allowance base priceDegree priceWeight priceGap q (priceSeed q)
      (priceBudget q) (priceWitness6430 q) = true := by
  rcases hq with rfl | rfl <;> decide +kernel

theorem height_budget (q H : ℕ) (height : H ≤ 41 * q) :
    auxSeed q + slopeCap * H ≤ priceSeed q := by
  simp only [auxSeed, slopeCap, priceSeed]
  omega

def sourceWeight (nReg nThree nFinite : ℕ) : ℕ :=
  2 * (base * A6430 + (regularDepth * nReg + threeDepth * nThree) + finiteDepth * nFinite) - 1

theorem cleaned_weight {W WF nReg nThree nFinite : ℕ}
    (wf : WF ≤ 5600000) (three : nThree ≤ 48977)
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
    (gap : G < 60001) (rootGap : G = (WF : ℤ) - 1048574 - charge)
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
    (regular f).card * Fintype.card (B6402RegularSystem.Tests 4240 s 1240 J (T + s * H)) +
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
      evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i) ≠ 0 ∧ primary f i marks = 4240 ∧ missed f i marks = 1240 := by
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
    (h : ∀ i, m i = 4240) :
    (∑ i, Fintype.card (B6402RegularSystem.Tests (m i) s 1240 J T)) =
      Fintype.card R * Fintype.card (B6402RegularSystem.Tests 4240 s 1240 J T) := by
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
        (∑ j, Fintype.card (B6402RegularSystem.Tests (primary f (r j) marks) s 1240 J (T + s * H))) +
        Fintype.card (ExceptionalRows (Fin (finiteOnes f marks).card) s (J + s) T H (fun _ => 0)) +
        Fintype.card (GradedSlots wY (W f marks - wdeg wY f.F) (s - 1) q (T - mixed q f.F) (J - 4) d.natDegree (seedDegree d)) <
      Fintype.card (GradedSlots wY (W f marks) s q T J d.natDegree (seedDegree d)) +
        (∑ i, Fintype.card (Seeds (primary f i marks - f.k i) (s - 1) q (T - H))) +
        Fintype.card (ExceptionalColumns (Fin (finiteOnes f marks).card) s (J + s) T H (fun _ => 0) (fun _ => 4)) := by
    rw [tests_const _ s J _ (fun i => (regular_site (marks := marks) f _ (rmem i)).2.2.1), Fintype.card_fin, f.fw]
    exact surplus
  have cover (i : I) (hi : i ∈ regular f) : ∃ j, r j = i ∧ (1240 : ℕ) = regularDepth := by
    obtain ⟨j, hj⟩ := ronto i hi
    exact ⟨j, hj, rfl⟩
  have mark (i : I) (non : missed f i marks ≠ 0) :
      (∃ j, r j = i ∧ 1240 = missed f i marks) ∨ (∃ j, e j = i ∧ 0 = missed f i marks) := by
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
    (fun _ => 1240) (fun _ => 0) (fun _ => 1) cover mark f.fc f.F f.eq height f.irreducible f.slope f.invariant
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
    (regular f).card * Fintype.card (B6402RegularSystem.Tests 4240 s 1240 J (T + s * H)) +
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
  (rankKerD m 2604 : ℤ) * (T + 1) - q * localMoment m 2604 -
    ((rankKerD (m - k) 2603 : ℤ) * ((T : ℤ) - H + 1) - q * localMoment (m - k) 2603)

def groupedPrimary (q T H n₀ n₁ n₃ nReg nFin : ℕ) : ℤ :=
  let c := primaryCost q T H 3000 2
  let a := primaryCost q T H 3000 1
  2097152 * c + (n₀ : ℤ) * (primaryCost q T H 3000 0 - c) + n₁ * (a - c) +
    n₃ * (primaryCost q T H 3437 3 - c) + nReg * (primaryCost q T H 4240 2 - c) +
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
        (if f.k i = 1 then a - c else 0) + (if f.k i = 3 then primaryCost q T H 3437 3 - c else 0) +
        (if i ∈ regular f then primaryCost q T H 4240 2 - c else 0) +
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
    (p : q * (2604 + 2 * m) ≤ T + 1) (c : q * (2603 + 2 * (m - k)) ≤ T - H + 1) :
    (Fintype.card (Seeds m 2604 q T) : ℤ) - Fintype.card (Seeds (m - k) 2603 q (T - H)) =
      primaryCost q T H m k := by
  have a := seeds_exact m 2604 q T p
  have b := seeds_exact (m - k) 2603 q (T - H) c
  unfold primaryCost
  zify [height] at a b
  omega

theorem primary_rows_exact {u₀ u₁ : I → K} {q : ℕ} {marks : Bool} (hq : q = 1 ∨ q = 2)
    (f : Model u₀ u₁ q) (H : ℕ) (height : H ≤ 41 * q) (cap : ∀ i, f.k i ≤ 3) :
    let T := auxSeed q
    ((∑ i, Fintype.card (Seeds (primary f i marks) 2604 q T) : ℕ) : ℤ) -
      ((∑ i, Fintype.card (Seeds (primary f i marks - f.k i) 2603 q (T - H)) : ℕ) : ℤ) =
      groupedPrimary q T H (count f.k 0) (count f.k 1) (count f.k 3)
        (regular f).card (finiteOnes f marks).card := by
  intro T
  have wide : 30000 * q ≤ T := Nat.mul_le_mul_right q (by decide)
  have room (m k : ℕ) (hm : m ≤ 12000) :
      H ≤ T ∧ q * (2604 + 2 * m) ≤ T + 1 ∧ q * (2603 + 2 * (m - k)) ≤ T - H + 1 := by
    have sub := Nat.sub_le m k
    rcases hq with rfl | rfl <;> omega
  have eq (i : I) : (Fintype.card (Seeds (primary f i marks) 2604 q T) : ℤ) -
      Fintype.card (Seeds (primary f i marks - f.k i) 2603 q (T - H)) =
      primaryCost q T H (primary f i marks) (f.k i) := by
    have upper : primary f i marks ≤ 12000 := by unfold primary; split_ifs <;> decide
    obtain ⟨h, p, c⟩ := room (primary f i marks) (f.k i) upper
    exact seed_delta q T H _ _ h p c
  rw [← primary_grouped (marks := marks) f T H cap]
  simp only [Nat.cast_sum, ← Finset.sum_sub_distrib, eq]

theorem tail_debt (n T H : ℕ) (_ht : H ≤ T) :
    (Fintype.card (ExceptionalRows (Fin n) 2604 11658 T H (fun _ => 0)) : ℤ) -
      Fintype.card (ExceptionalColumns (Fin n) 2604 11658 T H (fun _ => 0) (fun _ => 4)) ≤
      n * (0 * ((T : ℤ) + 1) + 0 * H) := by
  simp [ExceptionalRows, ExceptionalColumns]

def affineWeight (n₀ n₁ n₃ E f : ℤ) : ℤ :=
  14080114959 - 2480 * (n₀ + n₁ + E) - 1606 * n₃ + 0 * f

def sourcePart (q h : ℕ) (W tau : ℤ) : ℤ :=
  let T : ℤ := 546300000 * q
  (W + 1) * ((T + 1) * 23583748 - q * 137463772938 - h * 2944570216) -
    (T + 1) * 144141045008317608 + q * 1023110610626530848298 + h * 31975981192836186401 -
    tau * ((T + 1) * 2944570216 - q * 30494706571504 - h * 3834567835840)

def cofactorPart (q H h : ℕ) (W WF tau : ℤ) : ℤ :=
  let T : ℤ := 546300000 * q
  (W - WF + 2) * ((T - H + 1) * 23564279 - q * 137291382306 - h * 2941179808) -
    (T - H + 1) * 143960280538494119 + q * 1021386200070276165486 + h * 31925285512003900331 -
    tau * ((T - H + 1) * 2941179808 - q * 30446359348216 - h * 3828682085816)

def affineDebt (q H : ℕ) (n₀ n₁ n₃ nReg f : ℤ) : ℤ :=
  let T : ℕ := 546300000 * q
  let c := primaryCost q T H 3000 2
  let a := primaryCost q T H 3000 1
  2097152 * c + n₀ * (primaryCost q T H 3000 0 - c) + n₁ * (a - c) +
    n₃ * (primaryCost q T H 3437 3 - c) + nReg * (primaryCost q T H 4240 2 - c) +
    f * (primaryCost q T H 3000 1 - a) +
    nReg * 5478320 * ((T : ℤ) + 2604 * H + 1) + f * (0 * ((T : ℤ) + 1) + 0 * H)

def rawMargin (q H h : ℕ) (t n₀ n₁ n₃ E f tau : ℤ) : ℤ :=
  let W := affineWeight n₀ n₁ n₃ E f
  sourcePart q h W tau - cofactorPart q H h W (t + 5242874) tau -
    2 * affineDebt q H n₀ n₁ n₃ (2097152 - n₀ - n₁ - n₃ - E) f

def AffinePass (q : ℕ) (t n₀ n₁ n₃ E f tau : ℤ) : Prop :=
  (1048575 * (9054 + 2604) + 2604 * tau ≤ affineWeight n₀ n₁ n₃ E f) ∧
  (1048575 * (9054 + 2604 - 5) + 2603 * tau ≤ affineWeight n₀ n₁ n₃ E f - (t + 5242874)) ∧
  0 < rawMargin q (5 * q) 0 t n₀ n₁ n₃ E f tau ∧
  0 < rawMargin q (41 * q) 0 t n₀ n₁ n₃ E f tau ∧
  0 < rawMargin q (41 * q) (36 * q) t n₀ n₁ n₃ E f tau

theorem raw_margin_positive (q H h : ℕ) (hq : q = 1 ∨ q = 2)
    (_lo : 5 * q ≤ H) (hi : H ≤ 41 * q) (seed : h + 5 * q ≤ H)
    (t n₀ n₁ n₃ E f tau : ℤ) (positive : AffinePass q t n₀ n₁ n₃ E f tau) :
    0 < rawMargin q H h t n₀ n₁ n₃ E f tau := by
  obtain ⟨_, _, p₀, p₁, p₂⟩ := positive
  have eq : 36 * (q : ℤ) * rawMargin q H h t n₀ n₁ n₃ E f tau =
      (41 * (q : ℤ) - H) * rawMargin q (5 * q) 0 t n₀ n₁ n₃ E f tau +
      ((H : ℤ) - 5 * q - h) * rawMargin q (41 * q) 0 t n₀ n₁ n₃ E f tau +
      h * rawMargin q (41 * q) (36 * q) t n₀ n₁ n₃ E f tau := by
    unfold rawMargin sourcePart cofactorPart affineDebt primaryCost
    push_cast
    ring
  have qp : 0 < q := by omega
  have a : 0 ≤ 41 * (q : ℤ) - H := by omega
  have b : 0 ≤ (H : ℤ) - 5 * q - h := by omega
  have c : 0 ≤ (h : ℤ) := by omega
  by_contra! bad
  have left := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 36 * (q : ℤ)) bad
  rcases (show 0 < 41 * (q : ℤ) - H ∨ 0 < (H : ℤ) - 5 * q - h ∨ 0 < (h : ℤ) by omega) with e | e | e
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
    1048575 * (9054 + 2604) + 2604 * tau ≤ W ∧ 1048575 * (9050 + 2603) + 2603 * tau ≤ W - WF ∧ WF ≤ W := by
  obtain ⟨sr, cr, _, _, _⟩ := pass
  rw [← w] at sr cr
  exact ⟨by omega, by omega, by omega⟩

private theorem seed_room (q H h : ℕ) (hq : q = 1 ∨ q = 2) (height : H ≤ 41 * q) (bound : h + 5 * q ≤ H) :
    q * (9054 + 2604) + h * 2604 ≤ auxSeed q + 1 ∧ q * (9054 + 2604 - 5) + h * 2603 ≤ auxSeed q - H + 1 ∧ H ≤ auxSeed q := by
  rcases hq with rfl | rfl <;> simp only [auxSeed] <;> omega

private theorem source_linear (q h W tau : ℕ) :
    rectangleDimension 1048575 W 2604 q (auxSeed q) 9054 tau h 1 = sourcePart q h W tau := by
  rw [rectangle_moment_formula _ _ _ _ _ _ _ _ _ (by decide) (by decide)]
  rw [source_moments]
  norm_num [sourcePart, auxSeed]

private theorem cofactor_linear (q H h W WF tau : ℕ) (hWF : WF ≤ W) (hH : H ≤ auxSeed q) :
    rectangleDimension 1048575 (W - WF) 2603 q (auxSeed q - H) 9050 tau h 2 =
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
    (wfLo : 5242874 ≤ f.WF) (height : mixed q f.F ≤ 41 * q)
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
  have Hhi : H ≤ 41 * q := height
  obtain ⟨sT, cT, hT⟩ := seed_room q H h hq Hhi seed
  have src := (rectangle_bounds 1048575 wt 2604 q T 9054 tau h (by decide) (by simpa only [Nat.mul_comm tau] using sr) sT).1
  have cof := (rectangle_bounds 1048575 (wt - f.WF) 2603 q (T - H) 9050 tau h (by decide) (by simpa only [Nat.mul_comm tau] using cr) cT).2
  rw [source_linear] at src
  rw [cofactor_linear _ _ _ _ _ _ hW hT] at cof
  have p := primary_rows_exact (marks := marks) hq f H Hhi cap
  have ex := tail_debt nF T H hT
  have rr : (Fintype.card (B6402RegularSystem.Tests 4240 2604 1240 9054 (T + 2604 * H)) : ℤ)
      = 5478320 * ((T : ℤ) + 2604 * H + 1) := by
    rw [B6402RegularSystem.card_tests 4240 2604 1240 9054 _ (by decide) (by decide)]
    norm_num [B6402InterpolationPrice.regularCost, Nat.cast_mul, Nat.cast_add]
  have zt : 0 ≤ t := by dsimp [t]; omega
  have positive := raw_margin_positive q H h hq (by omega) Hhi seed t n₀ n₁ n₃ nE nF tau pass
  rw [← total_linear (wt : ℤ) f.WF q H h t n₀ n₁ n₃ nR nE nF tau intPart weight (by dsimp [t]; ring)] at positive
  apply (surplus_iff_positive f d).mpr
  unfold marginAtWith
  simp only [slopeCap, ordinateCap, show wY = 1048575 from rfl,
    show 2604 - 1 = 2603 by decide, show 9054 - 4 = 9050 by decide,
    show 9054 + 2604 = 11658 by decide, Nat.cast_add, Nat.cast_mul]
  unfold affineDebt at positive
  unfold groupedPrimary at p
  dsimp only [T, H, h, tau, n₀, n₁, n₃, nR, nF, nE, wt, auxSeed] at src cof p ex rr positive ⊢
  rw [rr]
  linarith only [src, cof, p, ex, positive]

private theorem localBaseM2 :
    rankKerD 2998 2603 = 16187018523 ∧ localMoment 2998 2603 = 48690891670125 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem localBaseM1 :
    rankKerD 2999 2603 = 16199245210 ∧ localMoment 2999 2603 = 48737711206645 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem localBaseC :
    rankKerD 3000 2603 = 16211477104 ∧ localMoment 3000 2603 = 48784561974751 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem localBaseS :
    rankKerD 3000 2604 = 16216057210 ∧ localMoment 3000 2604 = 48805509269355 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem localRegM2 :
    rankKerD 4238 2603 = 35348023663 ∧ localMoment 4238 2603 = 134039858432325 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem localRegS :
    rankKerD 4240 2604 = 35395725590 ∧ localMoment 4240 2604 = 134280762842035 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem localThirdS :
    rankKerD 3437 2604 = 22061395867 ∧ localMoment 3437 2604 = 72423163263073 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem localThirdC :
    rankKerD 3434 2603 = 22011633865 ∧ localMoment 3434 2603 = 72208767851585 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

def encodedCorner (q : ℕ) (corner : Fin 3) (t n₀ n₁ n₃ E f tau : ℤ) : ℤ :=
  rawMargin q (![5 * q, 41 * q, 41 * q] corner) (![0, 0, 36 * q] corner) t n₀ n₁ n₃ E f tau

theorem raw_margin_eq_corner (q : ℕ) (hq : q = 1 ∨ q = 2) (corner : Fin 3) (t n₀ n₁ n₃ E f tau : ℤ) :
    rawMargin q (![5 * q, 41 * q, 41 * q] corner) (![0, 0, 36 * q] corner) t n₀ n₁ n₃ E f tau =
      encodedCorner q corner t n₀ n₁ n₃ E f tau := by
  rfl

theorem affine_failure (q : ℕ) (hq : q = 1 ∨ q = 2) (t n₀ n₁ n₃ E f tau : ℤ) :
    ¬AffinePass q t n₀ n₁ n₃ E f tau ↔
      affineWeight n₀ n₁ n₃ E f < 12224287350 + 2604 * tau ∨
      affineWeight n₀ n₁ n₃ E f - (t + 5242874) < 12219044475 + 2603 * tau ∨
      encodedCorner q 0 t n₀ n₁ n₃ E f tau ≤ 0 ∨
      encodedCorner q 1 t n₀ n₁ n₃ E f tau ≤ 0 ∨
      encodedCorner q 2 t n₀ n₁ n₃ E f tau ≤ 0 := by
  have zero := raw_margin_eq_corner q hq 0 t n₀ n₁ n₃ E f tau
  have one := raw_margin_eq_corner q hq 1 t n₀ n₁ n₃ E f tau
  have two := raw_margin_eq_corner q hq 2 t n₀ n₁ n₃ E f tau
  change rawMargin q (5 * q) 0 t n₀ n₁ n₃ E f tau = _ at zero
  change rawMargin q (41 * q) 0 t n₀ n₁ n₃ E f tau = _ at one
  change rawMargin q (41 * q) (36 * q) t n₀ n₁ n₃ E f tau = _ at two
  simp only [AffinePass, not_and_or, not_le, not_lt, zero, one, two,
    show (1048575 : ℤ) * (9054 + 2604) = 12224287350 by decide,
    show (1048575 : ℤ) * (9054 + 2604 - 5) = 12219044475 by decide]

attribute [local irreducible] rankKerD localMoment in
theorem conservative_of_encodedCorner (q : ℕ) (hq : q = 1 ∨ q = 2) (corner : Fin 3)
    {t n₀ n₁ n₃ E f tau : ℤ}
    (hn0 : 0 ≤ n₀) (hn1 : 0 ≤ n₁) (hn3 : 0 ≤ n₃) (hE : 0 ≤ E) (htau : 0 ≤ tau)
    (hfail : encodedCorner q corner t n₀ n₁ n₃ E f tau ≤ 0) :
    -26105339547245 + 100000000 * t + 207592763 * n₀ + 103775127 * n₁ - 103675637 * n₃ - 14388629 * tau ≤ 0 := by
  rcases hq with rfl | rfl <;> fin_cases corner <;>
    norm_num [rawMargin, sourcePart, cofactorPart, affineWeight, affineDebt, primaryCost, encodedCorner,
      localBaseM2.1, localBaseM2.2, localBaseM1.1, localBaseM1.2, localBaseC.1, localBaseC.2,
      localBaseS.1, localBaseS.2, localRegM2.1, localRegM2.2, localRegS.1, localRegS.2,
      localThirdS.1, localThirdS.2, localThirdC.1, localThirdC.2] at hfail <;>
    linarith only [hfail, hn0, hn1, hn3, hE, htau]

/-- The `H = 2` global Beta inequality forces `AffinePass` unconditionally under coarse bounds. -/
theorem affinePass_of_H_eq_2_ineq (q : ℕ) (hq : q = 1 ∨ q = 2)
    {t n₀ n₁ n₃ E f tau : ℤ}
    (ht0 : 0 ≤ t) (hthi : t ≤ 357126)
    (hn0 : 0 ≤ n₀) (hn1 : 0 ≤ n₁) (hn3 : 0 ≤ n₃) (hE : 0 ≤ E) (htau0 : 0 ≤ tau)
    (h01 : n₀ + n₁ ≤ 223600) (hEn3 : E + n₃ ≤ 146934) (htau_le : tau ≤ t)
    (hineq : 640 * 262144 + 96 * tau ≤ 640 * t + 1079 * n₀ + 664 * n₁ - 830 * n₃) :
    AffinePass q t n₀ n₁ n₃ E f tau := by
  by_contra hfail
  rw [affine_failure q hq] at hfail
  rcases hfail with hS | hC | h0 | h1 | h2
  · unfold affineWeight at hS; omega
  · unfold affineWeight at hC; omega
  · have hc := conservative_of_encodedCorner q hq 0 hn0 hn1 hn3 hE htau0 h0
    linarith only [hc, hineq, hn0, hn1, hn3, hthi, htau_le, htau0]
  · have hc := conservative_of_encodedCorner q hq 1 hn0 hn1 hn3 hE htau0 h1
    linarith only [hc, hineq, hn0, hn1, hn3, hthi, htau_le, htau0]
  · have hc := conservative_of_encodedCorner q hq 2 hn0 hn1 hn3 hE htau0 h2
    linarith only [hc, hineq, hn0, hn1, hn3, hthi, htau_le, htau0]

private theorem reserved_room {u₀ u₁ : I → K} {q : ℕ} (_f : Model u₀ u₁ q) :
    2097152 * (41 * q) + priceBudget q ≤
      6450000000000000000 * q - 500000000 * q - escapeReserve q - denominatorReserve q := by
  unfold escapeReserve denominatorReserve
  simp only [priceBudget]
  omega

private theorem card_regular {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) :
    (regular f).card ≤ 2097152 :=
  (Finset.card_le_univ _).trans (le_of_eq BinaryLargeGap.index_card)

theorem payment_6430_of_surplus {u₀ u₁ : I → K} {q : ℕ} {marks : Bool} (hq : q = 1 ∨ q = 2)
    (f : Model u₀ u₁ q) (wfLo : 5242874 ≤ f.WF) (wfHi : f.WF ≤ 5600000)
    (height : mixed q f.F ≤ 41 * q)
    (den : K[X][X]) (red : IsReduced ((f.F.coeff 1).coeff 4) den)
    (cap : ∀ i, f.k i ≤ 3) (n3 : (three f).card ≤ 48977)
    (S : Finset K) (P : K → K[X]) (Az : K → Finset I)
    (native : ∀ z ∈ S, Nonempty (NativeAt f z (P z) (Az z)))
    (gap : ∀ z ∈ S, G_val f.WF f.k (Az z) < 60001)
    (surplus : NativeSurplus f den marks) :
    FamilyPayment u₀ u₁ q S P Az
      (6450000000000000000 * q - 500000000 * q - escapeReserve q - denominatorReserve q) := by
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
    SliceTicket.lineOrder Q' base priceDegree (priceSeed q) priceWeight priceGap (priceWitness6430 q)
      (priced_check_6430 q hq) qn' (qd'.trans (by decide)) zc' qw'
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
