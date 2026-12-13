import ProximityPrize.SubmissionBinaryLower.BetaDirectBase6436

/-! ### Payer 1 (`H = 1`): `(s, regularDepth, J) = (2446, 1052, 13576)`, `base = 4578`, `threeDepth = 697`, `T = 581600000*q` -/

namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430.PayerFar37

open B6407GradedShear
open B6407HomogeneousShear (cut)
open B6407TotalDegree (diagonalTop)
open scoped BigOperators

set_option maxRecDepth 6500
set_option maxHeartbeats 2800000

private theorem sourcePrefix2447 :
    affineMoments 1048575 2446 13576 2447 =
      ![2995128, 4884055392, 0, 5121295940638704, 9396297727086862164, 0, 0, 0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem sourcePrefix13577 :
    affineMoments 1048575 2446 13576 13577 =
      ![30224673, 223033557942, 0, 233867377282077414, 2136742259397683444709, 0, 0, 0] := by
  apply extendPairReceipt 1048575 2446 13576 2447 5565 0 2446 0 2447 0 0 (by decide) _ _ sourcePrefix2447
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem sourcePrefix16023 :
    affineMoments 1048575 2446 13576 16023 =
      ![33216131, 266086123717, 2440531967, 279011216561526786,
        2787487494792956084854, 37872473337467965873, 36118043835033, 2985381851041] := by
  apply extendPairReceipt 1048575 2446 13576 13577 1223 1 2445 2 2445 2 (-2) (by decide) _ _ sourcePrefix13577
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

theorem source_moments :
    affineMoments 1048575 2446 13576 16023 =
      ![33216131, 266086123717, 2440531967, 279011216561526786,
        2787487494792956084854, 37872473337467965873, 36118043835033, 2985381851041] :=
  sourcePrefix16023

private theorem cofactorPrefix2446 :
    affineMoments 1048575 2445 13572 2446 =
      ![2992681, 4878070030, 0, 5115019842672235, 9380946391460878990, 0, 0, 0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem cofactorPrefix13572 :
    affineMoments 1048575 2445 13572 13572 =
      ![30201314, 222778410192, 0, 233599835772288310, 2133510306695181995035, 0, 0, 0] := by
  apply extendPairReceipt 1048575 2445 13572 2446 5563 0 2445 0 2446 0 0 (by decide) _ _ cofactorPrefix2446
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem cofactorPrefix13573 :
    affineMoments 1048575 2445 13572 13573 =
      ![30203759, 222811593732, 0, 233634631199756020, 2133982550236773755155, 0, 0, 0] := by
  rw [show 13573 = 13572 + 1 by decide, momentsNext, cofactorPrefix13572]
  decide +kernel

private theorem cofactorPrefix16017 :
    affineMoments 1048575 2445 13572 16017 =
      ![33192771, 265816002660, 2437538064, 278727974419344060,
        2783803913129620525820, 37814508716597891785, 36062764405148, 2980497800540] := by
  apply extendPairReceipt 1048575 2445 13572 13573 1222 1 2445 2 2443 2 (-2) (by decide) _ _ cofactorPrefix13573
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem cofactorPrefix16018 :
    affineMoments 1048575 2445 13572 16018 =
      ![33192772, 265816018677, 2437540509, 278727991214367390,
        2783804182135509202430, 37814549780429933635, 36062803566713, 2980503778565] := by
  rw [show 16018 = 16017 + 1 by decide, momentsNext, cofactorPrefix16017]
  decide +kernel

theorem cofactor_moments :
    affineMoments 1048575 2445 13572 16018 =
      ![33192772, 265816018677, 2437540509, 278727991214367390,
        2783804182135509202430, 37814549780429933635, 36062803566713, 2980503778565] :=
  cofactorPrefix16018

open P64Caps.Weighted B6407IntFarkas
set_option autoImplicit false

abbrev base : ℕ := 4578
abbrev slopeCap : ℕ := 2446
abbrev regularDepth : ℕ := 1052
abbrev threeDepth : ℕ := 697
abbrev finiteDepth : ℕ := 0
abbrev ordinateCap : ℕ := 13576
abbrev priceDegree : ℕ := 23360
abbrev priceWeight : ℕ := 24749688693
abbrev priceGap : ℕ := 146760000
abbrev auxSeed (q : ℕ) := 581600000 * q
abbrev priceSeed (q : ℕ) := 581700286 * q
abbrev priceBudget (q : ℕ) := 4998954482882953454 * q

def priceWitness6430 (q : ℕ) : CapWitness :=
  ⟨true, 683, 7199865987, 220, 189, 431179, 8592942396, 7199960399 * q, 0, 0⟩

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
    (wf : WF ≤ 5600000) (three : nThree ≤ 47735)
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
    (eq : resultantOrder (4578 + r + t + b) k slopeCap ≤ l + 2 * r) :
    (2 * 4578 : ℤ) + 2 * t + 2 * b + slopeCap * (2 * (k : ℤ) - 1) ≤ l := by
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
    (regular f).card * Fintype.card (B6402RegularSystem.Tests 5630 s 1052 J (T + s * H)) +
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
      evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i) ≠ 0 ∧ primary f i marks = 5630 ∧ missed f i marks = 1052 := by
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
    (h : ∀ i, m i = 5630) :
    (∑ i, Fintype.card (B6402RegularSystem.Tests (m i) s 1052 J T)) =
      Fintype.card R * Fintype.card (B6402RegularSystem.Tests 5630 s 1052 J T) := by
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
        (∑ j, Fintype.card (B6402RegularSystem.Tests (primary f (r j) marks) s 1052 J (T + s * H))) +
        Fintype.card (ExceptionalRows (Fin (finiteOnes f marks).card) s (J + s) T H (fun _ => 0)) +
        Fintype.card (GradedSlots wY (W f marks - wdeg wY f.F) (s - 1) q (T - mixed q f.F) (J - 4) d.natDegree (seedDegree d)) <
      Fintype.card (GradedSlots wY (W f marks) s q T J d.natDegree (seedDegree d)) +
        (∑ i, Fintype.card (Seeds (primary f i marks - f.k i) (s - 1) q (T - H))) +
        Fintype.card (ExceptionalColumns (Fin (finiteOnes f marks).card) s (J + s) T H (fun _ => 0) (fun _ => 4)) := by
    rw [tests_const _ s J _ (fun i => (regular_site (marks := marks) f _ (rmem i)).2.2.1), Fintype.card_fin, f.fw]
    exact surplus
  have cover (i : I) (hi : i ∈ regular f) : ∃ j, r j = i ∧ (1052 : ℕ) = regularDepth := by
    obtain ⟨j, hj⟩ := ronto i hi
    exact ⟨j, hj, rfl⟩
  have mark (i : I) (non : missed f i marks ≠ 0) :
      (∃ j, r j = i ∧ 1052 = missed f i marks) ∨ (∃ j, e j = i ∧ 0 = missed f i marks) := by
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
    (fun _ => 1052) (fun _ => 0) (fun _ => 1) cover mark f.fc f.F f.eq height f.irreducible f.slope f.invariant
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
    (regular f).card * Fintype.card (B6402RegularSystem.Tests 5630 s 1052 J (T + s * H)) +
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
  (rankKerD m 2446 : ℤ) * (T + 1) - q * localMoment m 2446 -
    ((rankKerD (m - k) 2445 : ℤ) * ((T : ℤ) - H + 1) - q * localMoment (m - k) 2445)

def groupedPrimary (q T H n₀ n₁ n₃ nReg nFin : ℕ) : ℤ :=
  let c := primaryCost q T H 4578 2
  let a := primaryCost q T H 4578 1
  2097152 * c + (n₀ : ℤ) * (primaryCost q T H 4578 0 - c) + n₁ * (a - c) +
    n₃ * (primaryCost q T H 5275 3 - c) + nReg * (primaryCost q T H 5630 2 - c) +
    nFin * (primaryCost q T H 4578 1 - a)

theorem primary_grouped {u₀ u₁ : I → K} {q : ℕ} {marks : Bool} (f : Model u₀ u₁ q) (T H : ℕ)
    (cap : ∀ i, f.k i ≤ 3) :
    (∑ i, primaryCost q T H (primary f i marks) (f.k i)) =
      groupedPrimary q T H (count f.k 0) (count f.k 1) (count f.k 3)
        (regular f).card (finiteOnes f marks).card := by
  let c := primaryCost q T H 4578 2
  let a := primaryCost q T H 4578 1
  have term (i : I) :
      primaryCost q T H (primary f i marks) (f.k i) =
      c + (if f.k i = 0 then primaryCost q T H 4578 0 - c else 0) +
        (if f.k i = 1 then a - c else 0) + (if f.k i = 3 then primaryCost q T H 5275 3 - c else 0) +
        (if i ∈ regular f then primaryCost q T H 5630 2 - c else 0) +
        (if i ∈ finiteOnes f marks then primaryCost q T H 4578 1 - a else 0) := by
    have hi := cap i
    interval_cases k : f.k i <;>
      simp [primary, regular, three, finiteOnes, k, c, a, base, regularDepth, threeDepth, finiteDepth] <;>
      split_ifs <;> simp_all [Finset.mem_filter]
  simp only [term, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
    Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
    BinaryLargeGap.index_card, count, groupedPrimary]
  rfl

private theorem seed_delta (q T H m k : ℕ) (height : H ≤ T)
    (p : q * (2446 + 2 * m) ≤ T + 1) (c : q * (2445 + 2 * (m - k)) ≤ T - H + 1) :
    (Fintype.card (Seeds m 2446 q T) : ℤ) - Fintype.card (Seeds (m - k) 2445 q (T - H)) =
      primaryCost q T H m k := by
  have a := seeds_exact m 2446 q T p
  have b := seeds_exact (m - k) 2445 q (T - H) c
  unfold primaryCost
  zify [height] at a b
  omega

theorem primary_rows_exact {u₀ u₁ : I → K} {q : ℕ} {marks : Bool} (hq : q = 1 ∨ q = 2)
    (f : Model u₀ u₁ q) (H : ℕ) (height : H ≤ 41 * q) (cap : ∀ i, f.k i ≤ 3) :
    let T := auxSeed q
    ((∑ i, Fintype.card (Seeds (primary f i marks) 2446 q T) : ℕ) : ℤ) -
      ((∑ i, Fintype.card (Seeds (primary f i marks - f.k i) 2445 q (T - H)) : ℕ) : ℤ) =
      groupedPrimary q T H (count f.k 0) (count f.k 1) (count f.k 3)
        (regular f).card (finiteOnes f marks).card := by
  intro T
  have wide : 30000 * q ≤ T := Nat.mul_le_mul_right q (by decide)
  have room (m k : ℕ) (hm : m ≤ 12000) :
      H ≤ T ∧ q * (2446 + 2 * m) ≤ T + 1 ∧ q * (2445 + 2 * (m - k)) ≤ T - H + 1 := by
    have sub := Nat.sub_le m k
    rcases hq with rfl | rfl <;> omega
  have eq (i : I) : (Fintype.card (Seeds (primary f i marks) 2446 q T) : ℤ) -
      Fintype.card (Seeds (primary f i marks - f.k i) 2445 q (T - H)) =
      primaryCost q T H (primary f i marks) (f.k i) := by
    have upper : primary f i marks ≤ 12000 := by unfold primary; split_ifs <;> decide
    obtain ⟨h, p, c⟩ := room (primary f i marks) (f.k i) upper
    exact seed_delta q T H _ _ h p c
  rw [← primary_grouped (marks := marks) f T H cap]
  simp only [Nat.cast_sum, ← Finset.sum_sub_distrib, eq]

theorem tail_debt (n T H : ℕ) (_ht : H ≤ T) :
    (Fintype.card (ExceptionalRows (Fin n) 2446 16022 T H (fun _ => 0)) : ℤ) -
      Fintype.card (ExceptionalColumns (Fin n) 2446 16022 T H (fun _ => 0) (fun _ => 4)) ≤
      n * (0 * ((T : ℤ) + 1) + 0 * H) := by
  simp [ExceptionalRows, ExceptionalColumns]

def affineWeight (n₀ n₁ n₃ E f : ℤ) : ℤ :=
  17962765915 - 2104 * (n₀ + n₁ + E) - 710 * n₃ + 0 * f

def sourcePart (q h : ℕ) (W tau : ℤ) : ℤ :=
  let T : ℤ := 581600000 * q
  (W + 1) * ((T + 1) * 33216131 - q * 266086123717 - h * 2440531967) -
    (T + 1) * 279011216561526786 + q * 2787487494792956084854 + h * 37872473337467965873 -
    tau * ((T + 1) * 2440531967 - q * 36118043835033 - h * 2985381851041)

def cofactorPart (q H h : ℕ) (W WF tau : ℤ) : ℤ :=
  let T : ℤ := 581600000 * q
  (W - WF + 2) * ((T - H + 1) * 33192772 - q * 265816018677 - h * 2437540509) -
    (T - H + 1) * 278727991214367390 + q * 2783804182135509202430 + h * 37814549780429933635 -
    tau * ((T - H + 1) * 2437540509 - q * 36062803566713 - h * 2980503778565)

def affineDebt (q H : ℕ) (n₀ n₁ n₃ nReg f : ℤ) : ℤ :=
  let T : ℕ := 581600000 * q
  let c := primaryCost q T H 4578 2
  let a := primaryCost q T H 4578 1
  2097152 * c + n₀ * (primaryCost q T H 4578 0 - c) + n₁ * (a - c) +
    n₃ * (primaryCost q T H 5275 3 - c) + nReg * (primaryCost q T H 5630 2 - c) +
    f * (primaryCost q T H 4578 1 - a) +
    nReg * 6116328 * ((T : ℤ) + 2446 * H + 1) + f * (0 * ((T : ℤ) + 1) + 0 * H)

def rawMargin (q H h : ℕ) (t n₀ n₁ n₃ E f tau : ℤ) : ℤ :=
  let W := affineWeight n₀ n₁ n₃ E f
  sourcePart q h W tau - cofactorPart q H h W (t + 5242874) tau -
    2 * affineDebt q H n₀ n₁ n₃ (2097152 - n₀ - n₁ - n₃ - E) f

def AffinePass (q : ℕ) (t n₀ n₁ n₃ E f tau : ℤ) : Prop :=
  (1048575 * (13576 + 2446) + 2446 * tau ≤ affineWeight n₀ n₁ n₃ E f) ∧
  (1048575 * (13576 + 2446 - 5) + 2445 * tau ≤ affineWeight n₀ n₁ n₃ E f - (t + 5242874)) ∧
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
    1048575 * (13576 + 2446) + 2446 * tau ≤ W ∧ 1048575 * (13572 + 2445) + 2445 * tau ≤ W - WF ∧ WF ≤ W := by
  obtain ⟨sr, cr, _, _, _⟩ := pass
  rw [← w] at sr cr
  exact ⟨by omega, by omega, by omega⟩

private theorem seed_room (q H h : ℕ) (hq : q = 1 ∨ q = 2) (height : H ≤ 41 * q) (bound : h + 5 * q ≤ H) :
    q * (13576 + 2446) + h * 2446 ≤ auxSeed q + 1 ∧ q * (13576 + 2446 - 5) + h * 2445 ≤ auxSeed q - H + 1 ∧ H ≤ auxSeed q := by
  rcases hq with rfl | rfl <;> simp only [auxSeed] <;> omega

private theorem source_linear (q h W tau : ℕ) :
    rectangleDimension 1048575 W 2446 q (auxSeed q) 13576 tau h 1 = sourcePart q h W tau := by
  rw [rectangle_moment_formula _ _ _ _ _ _ _ _ _ (by decide) (by decide)]
  rw [source_moments]
  norm_num [sourcePart, auxSeed]

private theorem cofactor_linear (q H h W WF tau : ℕ) (hWF : WF ≤ W) (hH : H ≤ auxSeed q) :
    rectangleDimension 1048575 (W - WF) 2445 q (auxSeed q - H) 13572 tau h 2 =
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
  have src := (rectangle_bounds 1048575 wt 2446 q T 13576 tau h (by decide) (by simpa only [Nat.mul_comm tau] using sr) sT).1
  have cof := (rectangle_bounds 1048575 (wt - f.WF) 2445 q (T - H) 13572 tau h (by decide) (by simpa only [Nat.mul_comm tau] using cr) cT).2
  rw [source_linear] at src
  rw [cofactor_linear _ _ _ _ _ _ hW hT] at cof
  have p := primary_rows_exact (marks := marks) hq f H Hhi cap
  have ex := tail_debt nF T H hT
  have rr : (Fintype.card (B6402RegularSystem.Tests 5630 2446 1052 13576 (T + 2446 * H)) : ℤ)
      = 6116328 * ((T : ℤ) + 2446 * H + 1) := by
    rw [B6402RegularSystem.card_tests 5630 2446 1052 13576 _ (by decide) (by decide)]
    norm_num [B6402InterpolationPrice.regularCost, Nat.cast_mul, Nat.cast_add]
  have zt : 0 ≤ t := by dsimp [t]; omega
  have positive := raw_margin_positive q H h hq (by omega) Hhi seed t n₀ n₁ n₃ nE nF tau pass
  rw [← total_linear (wt : ℤ) f.WF q H h t n₀ n₁ n₃ nR nE nF tau intPart weight (by dsimp [t]; ring)] at positive
  apply (surplus_iff_positive f d).mpr
  unfold marginAtWith
  simp only [slopeCap, ordinateCap, show wY = 1048575 from rfl,
    show 2446 - 1 = 2445 by decide, show 13576 - 4 = 13572 by decide,
    show 13576 + 2446 = 16022 by decide, Nat.cast_add, Nat.cast_mul]
  unfold affineDebt at positive
  unfold groupedPrimary at p
  dsimp only [T, H, h, tau, n₀, n₁, n₃, nR, nF, nE, wt, auxSeed] at src cof p ex rr positive ⊢
  rw [rr]
  linarith only [src, cof, p, ex, positive]

private theorem localBaseM2 :
    rankKerD 4576 2445 = 39972142236 ∧ localMoment 4576 2445 = 157720706753545 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem localBaseM1 :
    rankKerD 4577 2445 = 39991538108 ∧ localMoment 4577 2445 = 157823148569412 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem localBaseC :
    rankKerD 4578 2445 = 40010938871 ∧ localMoment 4578 2445 = 157925635157493 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem localBaseS :
    rankKerD 4578 2446 = 40023693980 ∧ localMoment 4578 2446 = 157992046469377 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem localRegM2 :
    rankKerD 5628 2445 = 63080471546 ∧ localMoment 5628 2445 = 292133451398593 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem localRegS :
    rankKerD 5630 2446 = 63150480630 ∧ localMoment 5630 2446 = 292564825162665 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem localThirdS :
    rankKerD 5275 2446 = 54740939590 ∧ localMoment 5275 2446 = 240904488511040 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem localThirdC :
    rankKerD 5272 2445 = 54654606408 ∧ localMoment 5272 2445 = 240396123913977 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

def encodedCorner (q : ℕ) (corner : Fin 3) (t n₀ n₁ n₃ E f tau : ℤ) : ℤ :=
  rawMargin q (![5 * q, 41 * q, 41 * q] corner) (![0, 0, 36 * q] corner) t n₀ n₁ n₃ E f tau

theorem raw_margin_eq_corner (q : ℕ) (hq : q = 1 ∨ q = 2) (corner : Fin 3) (t n₀ n₁ n₃ E f tau : ℤ) :
    rawMargin q (![5 * q, 41 * q, 41 * q] corner) (![0, 0, 36 * q] corner) t n₀ n₁ n₃ E f tau =
      encodedCorner q corner t n₀ n₁ n₃ E f tau := by
  rfl

theorem affine_failure (q : ℕ) (hq : q = 1 ∨ q = 2) (t n₀ n₁ n₃ E f tau : ℤ) :
    ¬AffinePass q t n₀ n₁ n₃ E f tau ↔
      affineWeight n₀ n₁ n₃ E f < 16800268650 + 2446 * tau ∨
      affineWeight n₀ n₁ n₃ E f - (t + 5242874) < 16795025775 + 2445 * tau ∨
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
    show (1048575 : ℤ) * (13576 + 2446) = 16800268650 by decide,
    show (1048575 : ℤ) * (13576 + 2446 - 5) = 16795025775 by decide]

attribute [local irreducible] rankKerD localMoment in
theorem conservative_of_encodedCorner (q : ℕ) (hq : q = 1 ∨ q = 2) (corner : Fin 3)
    {t n₀ n₁ n₃ E f tau : ℤ}
    (hn0 : 0 ≤ n₀) (hn1 : 0 ≤ n₁) (hn3 : 0 ≤ n₃) (hE : 0 ≤ E) (htau : 0 ≤ tau)
    (hfail : encodedCorner q corner t n₀ n₁ n₃ E f tau ≤ 0) :
    -268233838000 + 1000000 * t + 2337681 * n₀ + 1168700 * n₁ - 1114705 * n₃ - 90128 * tau ≤ 0 := by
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
    (h01 : n₀ + n₁ ≤ 221400) (hEn3 : E + 3*n₃ ≤ 143207) (htau_le : tau ≤ t)
    (plane : t + 2 * (n₀ + n₁) ≤ 442799)
    (deriv : 3*t + 4*(n₀+n₁) ≤ 1048575)
    (region : t + 4*n₀ + 2*n₁ > 288029)
    (hineq : 498 * 262144 + 49 * tau ≤ 490 * t + 858 * n₀ + 528 * n₁ - 660 * n₃) :
    AffinePass q t n₀ n₁ n₃ E f tau := by
  by_contra hfail
  rw [affine_failure q hq] at hfail
  rcases hfail with hS | hC | h0 | h1 | h2
  · unfold affineWeight at hS; omega
  · unfold affineWeight at hC; omega
  · have hc := conservative_of_encodedCorner q hq 0 hn0 hn1 hn3 hE htau0 h0
    linarith only [hc, hineq, hn0, hn1, hn3, hthi, htau_le, htau0, region, plane, deriv, hEn3, hE]
  · have hc := conservative_of_encodedCorner q hq 1 hn0 hn1 hn3 hE htau0 h1
    linarith only [hc, hineq, hn0, hn1, hn3, hthi, htau_le, htau0, region, plane, deriv, hEn3, hE]
  · have hc := conservative_of_encodedCorner q hq 2 hn0 hn1 hn3 hE htau0 h2
    linarith only [hc, hineq, hn0, hn1, hn3, hthi, htau_le, htau0, region, plane, deriv, hEn3, hE]

private theorem reserved_room {u₀ u₁ : I → K} {q : ℕ} (_f : Model u₀ u₁ q) :
    2097152 * (41 * q) + priceBudget q ≤
      5000000000000000000 * q - 500000000 * q - escapeReserve q - denominatorReserve q := by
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
    (cap : ∀ i, f.k i ≤ 3) (n3 : (three f).card ≤ 47735)
    (S : Finset K) (P : K → K[X]) (Az : K → Finset I)
    (native : ∀ z ∈ S, Nonempty (NativeAt f z (P z) (Az z)))
    (gap : ∀ z ∈ S, G_val f.WF f.k (Az z) < 60001)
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
    SliceTicket.lineOrder Q' base priceDegree (priceSeed q) priceWeight priceGap (priceWitness6430 q)
      (priced_check_6430 q hq) qn' qd' zc' qw'
      (fun z hz => van' z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
      (fun z hz => deficit' z (Finset.mem_sdiff.mp hz).1)
  refine ⟨E', 1, fun _ => S \ E', fun _ => priceBudget q, fun _ => Finset.sdiff_subset, ?_, fun _ => ticket, ?_⟩
  · intro z hz
    by_cases zz : z ∈ E'
    · exact Finset.mem_union_left _ zz
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ _, Finset.mem_sdiff.mpr ⟨hz, zz⟩⟩)
  · rw [Fin.sum_univ_one]
    exact (Nat.add_le_add_right (loss'.trans (Nat.mul_le_mul (card_regular f) height)) _).trans (reserved_room f)

end ProximityPrize.SubmissionBinaryLower.BetaDirect6430.PayerFar37
