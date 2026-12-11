import ProximityPrize.SubmissionLower.Fast068
import ProximityPrize.SubmissionLower.Jet4_Defs
import ProximityPrize.SubmissionLower.Wide50EulerPrimaryFamily

set_option Elab.async true
-- merged module: Jet4_NodeRank
section
set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 4000000
set_option maxRecDepth 25000

/-!
# Order-4 (`JetVariable 4`) 0-Pivot Local Rank, Exact `C₃`-Sum Cardinalities, and `cumPrefix` Collapse

Provides the shared combinatorial linear-algebra engine for both `Jet4_Anchor70` (`m = 70`) and
`Jet4_PrimaryBank` (`m = 1000`):
1. General `d = 4` (`Fin 5`) block decomposition and 0-pivot rank bound `origin_block_rank_5`:
   `finrank (range (originBlock5 m B J T s a)) ≤ min (oldColumns5 F).card (targetColumns5 F).card`.
2. Exact 5-variable-to-4-variable fiber bijections expressing `oldColumns5.card`,
   `targetColumns5.card`, `layerCard5`, and `layerIdx24` via `K1_13_2.cumulative` and
   `TaperMoments.cumPrefix` (reusing `K1_13_2_2_2.proof : CumulativeCount` verbatim).
3. Collapsed `O(T)`-per-row upper bound `rowSum24 m J T d s a_cut` and master node-rank theorem
   `node_rank_le_5` for any `(m, B, J, T)` and any split-point schedule `a_cut : ℕ → ℕ`.
-/

namespace Koala6978.Jet4.NodeRank

noncomputable section

open Polynomial MvPolynomial Finset
open K1 K1_13 K1_13_2
open PolynomialDifferential ReedSolomon.HiddenDerivative
open scoped BigOperators

/-! ### Core Types and Weights in `JetVariable 4` (`Fin 5`) -/

abbrev SourcePoly5 := DifferentialPolynomial K1_13.Geom 4
abbrev SourceExp5 := JetVariable 4 →₀ ℕ
abbrev Local5 := LocalPolynomial K1_13.Geom 4
abbrev JetPoly5 := MvPolynomial (Fin 5) K1_13.Geom
abbrev JetExp5 := Fin 5 →₀ ℕ

def gradeWeight5 : Fin 5 → ℕ := fun _ => 1
def oldWeight5 : Fin 5 → ℕ := Fin.val
def contactWeight5 : Fin 5 → ℕ := ![4, 0, 1, 2, 3]
def scaledWeight5 (j : Fin 5) : ℕ := contactWeight5 j + gradeWeight5 j

theorem weight_gradeWeight5 (e : JetExp5) :
    e.weight gradeWeight5 = e 0 + e 1 + e 2 + e 3 + e 4 := by
  simp [Finsupp.weight_eq_sum, Fin.sum_univ_five, gradeWeight5]

theorem weight_oldWeight5 (e : JetExp5) :
    e.weight oldWeight5 = e 1 + 2 * e 2 + 3 * e 3 + 4 * e 4 := by
  simp [Finsupp.weight_eq_sum, Fin.sum_univ_five, oldWeight5]
  ring

theorem weight_contactWeight5 (e : JetExp5) :
    e.weight contactWeight5 = 4 * e 0 + e 2 + 2 * e 3 + 3 * e 4 := by
  simp [Finsupp.weight_eq_sum, Fin.sum_univ_five, contactWeight5]
  ring

theorem weight_scaledWeight5 (e : JetExp5) :
    e.weight scaledWeight5 = e.weight contactWeight5 + e.weight gradeWeight5 := by
  simp [Finsupp.weight_eq_sum, scaledWeight5, smul_eq_mul, Nat.mul_add, Finset.sum_add_distrib]

theorem oldWeight5_add_five_zero (e : JetExp5) :
    e.weight oldWeight5 + 5 * e 0 = e.weight gradeWeight5 + e.weight contactWeight5 := by
  rw [weight_oldWeight5, weight_gradeWeight5, weight_contactWeight5]
  ring

theorem source_jetDegree5 (e : SourceExp5) :
    e.weight (jetDegreeWeight (d := 4)) =
      e (some 0) + e (some 1) + e (some 2) + e (some 3) + e (some 4) := by
  simp [Finsupp.weight_eq_sum, Fintype.sum_option, Fin.sum_univ_five, jetDegreeWeight]

theorem source_jetDerivative5 (e : SourceExp5) :
    e.weight (jetDerivativeWeight (d := 4)) =
      e (some 1) + 2 * e (some 2) + 3 * e (some 3) + 4 * e (some 4) := by
  simp [Finsupp.weight_eq_sum, Fintype.sum_option, Fin.sum_univ_five, jetDerivativeWeight]
  ring

theorem finite_of_grade5 {s : Set JetExp5} {d : ℤ}
    (hs : ∀ e ∈ s, (e.weight gradeWeight5 : ℤ) = d) : s.Finite := by
  refine (Finsupp.finite_of_nat_weight_le gradeWeight5 (fun _ => by simp [gradeWeight5])
    d.toNat).subset ?_
  intro e he
  change e.weight gradeWeight5 ≤ d.toNat
  have hd := hs e he
  omega

/-! ### Exact `C₃`-Sum Fiber Reductions Using `K1_13_2_2_2.proof` -/

private def fiber4_dropLast (k : ℕ) (e : K1_13_2_2.JetExp) : JetExp5 :=
  Finsupp.equivFunOnFinite.symm ![e 0, e 1, e 2, e 3, k]

private def fiber4_dropZero (k : ℕ) (e : K1_13_2_2.JetExp) : JetExp5 :=
  Finsupp.equivFunOnFinite.symm ![k, e 0, e 1, e 2, e 3]

private theorem fiber4_dropLast_injective (k : ℕ) : Function.Injective (fiber4_dropLast k) := by
  intro a b h
  ext j
  have hv := congrFun (congrArg (fun f : JetExp5 => (f : Fin 5 → ℕ)) h) j.castSucc
  fin_cases j <;> simpa [fiber4_dropLast] using hv

private theorem fiber4_dropZero_injective (k : ℕ) : Function.Injective (fiber4_dropZero k) := by
  intro a b h
  ext j
  have hv := congrFun (congrArg (fun f : JetExp5 => (f : Fin 5 → ℕ)) h) j.succ
  fin_cases j <;> simpa [fiber4_dropZero] using hv

private theorem dropLast_weights (k : ℕ) (e : K1_13_2_2.JetExp) :
    (fiber4_dropLast k e).weight gradeWeight5 = e.weight K1_13_2_2.gradeWeight + k ∧
    (fiber4_dropLast k e).weight oldWeight5 = e.weight K1_13_2_2.oldWeight + 4 * k ∧
    fiber4_dropLast k e 4 = k := by
  refine ⟨?_, ?_, by simp [fiber4_dropLast]⟩
  · rw [weight_gradeWeight5, Finsupp.weight_eq_sum, Fin.sum_univ_four]
    simp [fiber4_dropLast, K1_13_2_2.gradeWeight]
  · rw [weight_oldWeight5, Finsupp.weight_eq_sum, Fin.sum_univ_four]
    simp [fiber4_dropLast, K1_13_2_2.oldWeight]; ring

private theorem dropZero_weights (k : ℕ) (e : K1_13_2_2.JetExp) :
    (fiber4_dropZero k e).weight gradeWeight5 = e.weight K1_13_2_2.gradeWeight + k ∧
    (fiber4_dropZero k e).weight contactWeight5 = e.weight K1_13_2_2.oldWeight + 4 * k ∧
    fiber4_dropZero k e 0 = k := by
  refine ⟨?_, ?_, by simp [fiber4_dropZero]⟩
  · rw [weight_gradeWeight5, Finsupp.weight_eq_sum, Fin.sum_univ_four]
    simp [fiber4_dropZero, K1_13_2_2.gradeWeight]; ring
  · rw [weight_contactWeight5, Finsupp.weight_eq_sum, Fin.sum_univ_four]
    simp [fiber4_dropZero, K1_13_2_2.oldWeight]; ring

/-- Exact count of 4-jet exponents with total degree `d` and weighted index `∈ [lo, hi]`. -/
private theorem card_cum4_band (d lo hi : ℤ) :
    ((K1_13_2_2.cumulativeColumns d hi).filter
      (fun e => lo ≤ (e.weight K1_13_2_2.oldWeight : ℤ))).card =
      (cumulative d hi - cumulative d (min hi (lo - 1))).toNat := by
  classical
  have hc := K1_13_2_2_2.proof
  let A := K1_13_2_2.cumulativeColumns d hi
  let B := K1_13_2_2.cumulativeColumns d (min hi (lo - 1))
  have hsub : B ⊆ A := by
    intro e he
    rw [K1_13_2_2.mem_cumulativeColumns] at he ⊢
    exact ⟨he.1, he.2.trans (min_le_left _ _)⟩
  have hsdiff : A.filter (fun e => lo ≤ (e.weight K1_13_2_2.oldWeight : ℤ)) = A \ B := by
    ext e
    simp only [A, B, Finset.mem_filter, Finset.mem_sdiff, K1_13_2_2.mem_cumulativeColumns,
      K1_13_2_2.cumulativeExponents, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨hd, hhi⟩, hlo⟩
      refine ⟨⟨hd, hhi⟩, fun h => ?_⟩
      have := h.2
      omega
    · rintro ⟨⟨hd, hhi⟩, hnot⟩
      refine ⟨⟨hd, hhi⟩, ?_⟩
      by_contra hlt
      exact hnot ⟨hd, by omega⟩
  rw [hsdiff, Finset.card_sdiff_of_subset hsub]
  have hA : (A.card : ℤ) = cumulative d hi := hc d hi
  have hB : (B.card : ℤ) = cumulative d (min hi (lo - 1)) := hc d (min hi (lo - 1))
  have hle : B.card ≤ A.card := Finset.card_le_card hsub
  omega

/-! ### Flags, `oldColumns5`, and `targetColumns5` -/

structure Flag5 where
  degree : ℤ
  lower : ℤ
  upper : ℤ
  cap : ℤ
  order : ℤ

def oldExponents5 (F : Flag5) : Set JetExp5 :=
  {e | (e.weight gradeWeight5 : ℤ) = F.degree ∧
    F.lower ≤ (e.weight oldWeight5 : ℤ) ∧
    (e.weight oldWeight5 : ℤ) ≤ F.upper ∧
    (e 4 : ℤ) ≤ F.cap}

def targetExponents5 (F : Flag5) : Set JetExp5 :=
  {e | (e.weight gradeWeight5 : ℤ) = F.degree ∧
    F.lower ≤ (e.weight oldWeight5 : ℤ) ∧
    (e.weight contactWeight5 : ℤ) < F.order}

theorem oldExponents5_finite (F : Flag5) : (oldExponents5 F).Finite :=
  finite_of_grade5 fun _ h => h.1

theorem targetExponents5_finite (F : Flag5) : (targetExponents5 F).Finite :=
  finite_of_grade5 fun _ h => h.1

def oldColumns5 (F : Flag5) : Finset JetExp5 := (oldExponents5_finite F).toFinset
def targetColumns5 (F : Flag5) : Finset JetExp5 := (targetExponents5_finite F).toFinset

@[simp] theorem mem_oldColumns5 {F : Flag5} {e : JetExp5} :
    e ∈ oldColumns5 F ↔ e ∈ oldExponents5 F :=
  (oldExponents5_finite F).mem_toFinset

@[simp] theorem mem_targetColumns5 {F : Flag5} {e : JetExp5} :
    e ∈ targetColumns5 F ↔ e ∈ targetExponents5 F :=
  (targetExponents5_finite F).mem_toFinset

def oldSpace5 (F : Flag5) : Submodule K1_13.Geom JetPoly5 :=
  restrictSupport K1_13.Geom (oldExponents5 F)

def targetSpace5 (F : Flag5) : Submodule K1_13.Geom JetPoly5 :=
  restrictSupport K1_13.Geom (targetExponents5 F)

instance (F : Flag5) : Module.Finite K1_13.Geom (oldSpace5 F) :=
  restrictSupport_finite (oldExponents5_finite F)

instance (F : Flag5) : Module.Finite K1_13.Geom (targetSpace5 F) :=
  restrictSupport_finite (targetExponents5_finite F)

theorem finrank_oldSpace5 (F : Flag5) :
    Module.finrank K1_13.Geom (oldSpace5 F) = (oldColumns5 F).card := by
  letI : Fintype (oldExponents5 F) := (oldExponents5_finite F).fintype
  unfold oldSpace5
  rw [Module.finrank_eq_card_basis (MvPolynomial.basisRestrictSupport K1_13.Geom (oldExponents5 F))]
  rw [← Set.toFinset_card (oldExponents5 F)]
  rfl

theorem finrank_targetSpace5 (F : Flag5) :
    Module.finrank K1_13.Geom (targetSpace5 F) = (targetColumns5 F).card := by
  letI : Fintype (targetExponents5 F) := (targetExponents5_finite F).fintype
  unfold targetSpace5
  rw [Module.finrank_eq_card_basis (MvPolynomial.basisRestrictSupport K1_13.Geom (targetExponents5 F))]
  rw [← Set.toFinset_card (targetExponents5 F)]
  rfl

/-- Closed `C₃`-sum formula for `(oldColumns5 F).card`. -/
def oldCount5 (d lo hi cap : ℤ) : ℤ :=
  if d < 0 || hi < lo || cap < 0 then 0
  else ∑ k ∈ Finset.range ((min d cap) + 1).toNat,
    (cumulative (d - k) (hi - 4 * k) - cumulative (d - k) (min hi (lo - 1) - 4 * k))

/-- Closed `C₃`-sum formula for `(targetColumns5 F).card`. -/
def targetCount5 (d lo ord : ℤ) : ℤ :=
  if d < 0 || ord ≤ 0 then 0
  else
    let bal := ord - 1 - lo + d
    if bal < 0 then 0
    else ∑ k ∈ Finset.range ((min d (bal / 5)) + 1).toNat,
      (cumulative (d - k) (ord - 1 - 4 * k) - cumulative (d - k) (lo + k - d - 1))

theorem oldColumns5_card (F : Flag5) :
    ((oldColumns5 F).card : ℤ) = oldCount5 F.degree F.lower F.upper F.cap := by
  classical
  unfold oldCount5
  by_cases hemp : F.degree < 0 ∨ F.upper < F.lower ∨ F.cap < 0
  · have hcond : (F.degree < 0 || F.upper < F.lower || F.cap < 0) = true := by
      rcases hemp with h | h | h <;> simp [h]
    rw [if_pos (by simpa using hcond)]
    have hz : oldColumns5 F = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      rw [mem_oldColumns5] at he
      rcases he with ⟨h1, h2, h3, h4⟩
      omega
    simp [hz]
  · push_neg at hemp
    have hcond : ¬ ((F.degree < 0 || F.upper < F.lower || F.cap < 0) = true) := by
      simp [not_lt.mpr hemp.1, not_lt.mpr hemp.2.1, not_lt.mpr hemp.2.2]
    rw [if_neg hcond]
    let K := (min F.degree F.cap + 1).toNat
    let slice (k : ℕ) : Finset JetExp5 :=
      ((K1_13_2_2.cumulativeColumns (F.degree - k) (F.upper - 4 * k)).filter
        (fun e => F.lower - 4 * k ≤ (e.weight K1_13_2_2.oldWeight : ℤ))).image (fiber4_dropLast k)
    have hEq : oldColumns5 F = (Finset.range K).biUnion slice := by
      ext e
      simp only [mem_oldColumns5, oldExponents5, Set.mem_ofPred_eq, Finset.mem_biUnion,
        Finset.mem_range, slice, Finset.mem_image, Finset.mem_filter,
        K1_13_2_2.mem_cumulativeColumns, K1_13_2_2.cumulativeExponents]
      constructor
      · rintro ⟨hd, hlo, hhi, hcap⟩
        refine ⟨e 4, ?_, Finsupp.equivFunOnFinite.symm ![e 0, e 1, e 2, e 3], ?_, ?_⟩
        · have he4 : e 4 ≤ e.weight gradeWeight5 := by rw [weight_gradeWeight5]; omega
          omega
        · refine ⟨⟨?_, ?_⟩, ?_⟩ <;>
          · simp [Finsupp.weight_eq_sum, Fin.sum_univ_four, K1_13_2_2.gradeWeight, K1_13_2_2.oldWeight]
            rw [weight_gradeWeight5] at hd
            rw [weight_oldWeight5] at hlo hhi
            omega
        · ext j
          fin_cases j <;> simp [fiber4_dropLast]
      · rintro ⟨k, hk, u, ⟨⟨hd, hhi⟩, hlo⟩, rfl⟩
        obtain ⟨hg, ho, h4⟩ := dropLast_weights k u
        refine ⟨by omega, by omega, by omega, by omega⟩
    have hdisj : Set.PairwiseDisjoint (↑(Finset.range K) : Set ℕ) slice := by
      intro k₁ _ k₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro e h1 h2
      obtain ⟨u₁, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨u₂, _, heq⟩ := Finset.mem_image.mp h2
      have h41 := (dropLast_weights k₁ u₁).2.2
      have h42 := (dropLast_weights k₂ u₂).2.2
      rw [heq] at h42
      exact hne (h41.symm.trans h42)
    rw [hEq, Finset.card_biUnion hdisj, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.card_image_of_injective _ (fiber4_dropLast_injective k), card_cum4_band]
    have hmin : min (F.upper - 4 * (k : ℤ)) (F.lower - 4 * (k : ℤ) - 1) =
        min F.upper (F.lower - 1) - 4 * (k : ℤ) := by omega
    rw [hmin]
    have hnn : 0 ≤ cumulative (F.degree - k) (F.upper - 4 * k) -
        cumulative (F.degree - k) (min F.upper (F.lower - 1) - 4 * k) := by
      have hc := K1_13_2_2_2.proof
      rw [← hc, ← hc]
      have hsub : K1_13_2_2.cumulativeColumns (F.degree - k) (min F.upper (F.lower - 1) - 4 * k) ⊆
          K1_13_2_2.cumulativeColumns (F.degree - k) (F.upper - 4 * k) := by
        intro u hu
        rw [K1_13_2_2.mem_cumulativeColumns] at hu ⊢
        exact ⟨hu.1, hu.2.trans (by omega)⟩
      have := Finset.card_le_card hsub
      omega
    exact Int.toNat_of_nonneg hnn

theorem targetColumns5_card (F : Flag5) :
    ((targetColumns5 F).card : ℤ) = targetCount5 F.degree F.lower F.order := by
  classical
  unfold targetCount5
  by_cases hemp1 : F.degree < 0 ∨ F.order ≤ 0
  · have hcond : (F.degree < 0 || F.order ≤ 0) = true := by
      rcases hemp1 with h | h <;> simp [h]
    rw [if_pos (by simpa using hcond)]
    have hz : targetColumns5 F = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      rw [mem_targetColumns5] at he
      rcases he with ⟨h1, _, h3⟩
      omega
    simp [hz]
  · push_neg at hemp1
    have hcond1 : ¬ ((F.degree < 0 || F.order ≤ 0) = true) := by
      simp [not_lt.mpr hemp1.1, not_le.mpr hemp1.2]
    rw [if_neg hcond1]
    dsimp only
    let bal := F.order - 1 - F.lower + F.degree
    by_cases hbal : bal < 0
    · rw [if_pos hbal]
      have hz : targetColumns5 F = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro e he
        rw [mem_targetColumns5] at he
        rcases he with ⟨h1, h2, h3⟩
        have hid := oldWeight5_add_five_zero e
        dsimp only [bal] at hbal
        omega
      simp [hz]
    · rw [if_neg hbal]
      let K := (min F.degree (bal / 5) + 1).toNat
      let slice (k : ℕ) : Finset JetExp5 :=
        ((K1_13_2_2.cumulativeColumns (F.degree - k) (F.order - 1 - 4 * k)).filter
          (fun e => F.lower + k - F.degree ≤ (e.weight K1_13_2_2.oldWeight : ℤ))).image (fiber4_dropZero k)
      have hEq : targetColumns5 F = (Finset.range K).biUnion slice := by
        ext e
        simp only [mem_targetColumns5, targetExponents5, Set.mem_ofPred_eq, Finset.mem_biUnion,
          Finset.mem_range, slice, Finset.mem_image, Finset.mem_filter,
          K1_13_2_2.mem_cumulativeColumns, K1_13_2_2.cumulativeExponents]
        constructor
        · rintro ⟨hd, hlo, hord⟩
          have hid := oldWeight5_add_five_zero e
          refine ⟨e 0, ?_, Finsupp.equivFunOnFinite.symm ![e 1, e 2, e 3, e 4], ?_, ?_⟩
          · have he0 : e 0 ≤ e.weight gradeWeight5 := by rw [weight_gradeWeight5]; omega
            dsimp only [K, bal]
            omega
          · refine ⟨⟨?_, ?_⟩, ?_⟩ <;>
            · simp [Finsupp.weight_eq_sum, Fin.sum_univ_four, K1_13_2_2.gradeWeight, K1_13_2_2.oldWeight]
              rw [weight_gradeWeight5] at hd
              rw [weight_contactWeight5] at hord
              rw [weight_oldWeight5] at hlo
              omega
          · ext j
            fin_cases j <;> simp [fiber4_dropZero]
        · rintro ⟨k, hk, u, ⟨⟨hd, hord⟩, hlo⟩, rfl⟩
          obtain ⟨hg, hc, h0⟩ := dropZero_weights k u
          have hid := oldWeight5_add_five_zero (fiber4_dropZero k u)
          refine ⟨by omega, by omega, by omega⟩
      have hdisj : Set.PairwiseDisjoint (↑(Finset.range K) : Set ℕ) slice := by
        intro k₁ _ k₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro e h1 h2
        obtain ⟨u₁, _, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨u₂, _, heq⟩ := Finset.mem_image.mp h2
        have h01 := (dropZero_weights k₁ u₁).2.2
        have h02 := (dropZero_weights k₂ u₂).2.2
        rw [heq] at h02
        exact hne (h01.symm.trans h02)
      rw [hEq, Finset.card_biUnion hdisj, Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.card_image_of_injective _ (fiber4_dropZero_injective k), card_cum4_band]
      have hk' : (k : ℤ) ≤ bal / 5 := by
        have := Finset.mem_range.mp hk
        dsimp only [K] at this
        omega
      have hmin : min (F.order - 1 - 4 * (k : ℤ)) (F.lower + (k : ℤ) - F.degree - 1) =
          F.lower + (k : ℤ) - F.degree - 1 := by
        dsimp only [bal] at hk'
        omega
      rw [hmin]
      have hnn : 0 ≤ cumulative (F.degree - k) (F.order - 1 - 4 * k) -
          cumulative (F.degree - k) (F.lower + k - F.degree - 1) := by
        have hc := K1_13_2_2_2.proof
        rw [← hc, ← hc]
        have hsub : K1_13_2_2.cumulativeColumns (F.degree - k) (F.lower + k - F.degree - 1) ⊆
            K1_13_2_2.cumulativeColumns (F.degree - k) (F.order - 1 - 4 * k) := by
          intro u hu
          rw [K1_13_2_2.mem_cumulativeColumns] at hu ⊢
          exact ⟨hu.1, hu.2.trans (by dsimp only [bal] at hk'; omega)⟩
        have := Finset.card_le_card hsub
        omega
      exact Int.toNat_of_nonneg hnn

/-! ### 5-Jet Shear, Contact Map, and 0-Pivot Block Rank Bound -/

def shearImage5 : Fin 5 → JetPoly5 := fun j =>
  if j = 0 then MvPolynomial.X 0 + MvPolynomial.X 1 - MvPolynomial.X 2 +
    MvPolynomial.X 3 - MvPolynomial.X 4
  else MvPolynomial.X j

def coordinateChange5 : JetPoly5 →ₐ[K1_13.Geom] JetPoly5 := bind₁ shearImage5

def flagContact5 (F : Flag5) : oldSpace5 F →ₗ[K1_13.Geom] JetPoly5 :=
  ((weightedTruncation contactWeight5 F.order.toNat).comp coordinateChange5.toLinearMap).domRestrict
    (oldSpace5 F)

private theorem shearImage5_grade (j : Fin 5) :
    (shearImage5 j).IsWeightedHomogeneous gradeWeight5 (gradeWeight5 j) := by
  have hX (k : Fin 5) := isWeightedHomogeneous_X K1_13.Geom gradeWeight5 k
  by_cases h : j = 0
  · subst j
    simp only [shearImage5, ite_true]
    exact ((((hX 0).add (hX 1)).sub (hX 2)).add (hX 3)).sub (hX 4)
  · simpa only [shearImage5, ite_eq_right h] using hX j

private theorem shearImage5_order (j : Fin 5) :
    shearImage5 j ∈ restrictWeightedOrder oldWeight5 (oldWeight5 j) := by
  by_cases h : j = 0
  · subst j
    change shearImage5 0 ∈ restrictWeightedOrder oldWeight5 0
    simp
  · simp only [shearImage5, ite_eq_right h]
    exact X_mem_restrictWeightedOrder oldWeight5 j le_rfl

theorem flagContact5_mem_target (F : Flag5) (p : oldSpace5 F) :
    flagContact5 F p ∈ targetSpace5 F := by
  intro e he
  by_cases hp : (p : JetPoly5) = 0
  · have hz : p = 0 := Subtype.ext hp
    simp [hz] at he
  have hd : 0 ≤ F.degree := by
    obtain ⟨u, hu⟩ := Finset.nonempty_iff_ne_empty.mpr (fun hs => hp (support_eq_empty.mp hs))
    have h := (p.2 hu).1
    omega
  have hgrade : (p : JetPoly5).IsWeightedHomogeneous gradeWeight5 F.degree.toNat := by
    intro u hu
    have h := (p.2 (MvPolynomial.mem_support_iff.mpr hu)).1
    omega
  have hmin : (p : JetPoly5) ∈ restrictWeightedOrder oldWeight5 F.lower.toNat := by
    intro u hu
    change F.lower.toNat ≤ u.weight oldWeight5
    have h := (p.2 hu).2.1
    omega
  have hgrade' := hgrade.bind₁ shearImage5_grade
  have hmin' := mem_restrictWeightedOrder.mp (bind₁_mem_restrictWeightedOrder shearImage5_order hmin)
  change e ∈ (weightedTruncation contactWeight5 F.order.toNat (bind₁ shearImage5 (p : JetPoly5))).support at he
  rw [MvPolynomial.mem_support_iff, coeff_weightedTruncation] at he
  split at he
  next hcut =>
    have hs := MvPolynomial.mem_support_iff.mpr he
    have hg := hgrade' he
    have hl := hmin' e hs
    exact ⟨by omega, by omega, by omega⟩
  next => exact (he rfl).elim

theorem flagContact5_rank_le_min (F : Flag5) :
    (Module.finrank K1_13.Geom (LinearMap.range (flagContact5 F)) : ℤ) ≤
      min (oldCount5 F.degree F.lower F.upper F.cap) (targetCount5 F.degree F.lower F.order) := by
  have h1 : Module.finrank K1_13.Geom (LinearMap.range (flagContact5 F)) ≤ (oldColumns5 F).card := by
    rw [← finrank_oldSpace5]
    exact LinearMap.finrank_range_le (flagContact5 F)
  have h2 : Module.finrank K1_13.Geom (LinearMap.range (flagContact5 F)) ≤ (targetColumns5 F).card := by
    rw [← finrank_targetSpace5]
    apply Submodule.finrank_mono
    rintro _ ⟨p, rfl⟩
    exact flagContact5_mem_target F p
  rw [← oldColumns5_card, ← targetColumns5_card]
  exact le_min (Int.ofNat_le.mpr h1) (Int.ofNat_le.mpr h2)

/-! ### Local Substitution at `(0, 0)` for `d = 4` and Block Decomposition -/

private def T5 : Local5 := MvPolynomial.X (localT 4)
private def E5 : Local5 := MvPolynomial.X (localE 4)
private def jetVar5 (j : Fin 4) : Local5 := MvPolynomial.X (localY j)
private def valueImage5 : Local5 := unscaledLocalImage 4 0 0 (some 0)
private def scaledImage5 : Fin 5 → Local5 :=
  ![T5 * E5, T5 * jetVar5 0, T5 ^ 2 * jetVar5 1, T5 ^ 3 * jetVar5 2, T5 ^ 4 * jetVar5 3]
private def originSubst5 : SourcePoly5 →ₐ[K1_13.Geom] Local5 := unscaledLocalSubstitution 4 0 0

private theorem scaled_shear_zero5 : bind₁ scaledImage5 (shearImage5 0) = valueImage5 := by
  simp [shearImage5, scaledImage5, valueImage5, unscaledLocalImage, localCorrection,
    Fin.sum_univ_four, jetVar5, T5, E5]
  ring

private theorem scaled_shear_succ5 (j : Fin 4) :
    bind₁ scaledImage5 (shearImage5 j.succ) = T5 ^ j.succ.val * jetVar5 j := by
  fin_cases j <;> simp [shearImage5, scaledImage5]

private theorem bind_monomial_one5 {σ τ : Type*} [Fintype σ]
    (f : σ → MvPolynomial τ K1_13.Geom) (e : σ →₀ ℕ) :
    bind₁ f (monomial e 1) = ∏ j, f j ^ e j := by
  rw [bind₁_monomial, MvPolynomial.C_1, one_mul]
  exact Finsupp.prod_fintype e (fun j n => f j ^ n) (fun _ => pow_zero _)

private theorem origin_monomial5 (e : SourceExp5) :
    originSubst5 (monomial e 1) = T5 ^ e none *
      (valueImage5 ^ e (some 0) * (jetVar5 0) ^ e (some 1) * (jetVar5 1) ^ e (some 2) *
        (jetVar5 2) ^ e (some 3) * (jetVar5 3) ^ e (some 4)) := by
  rw [originSubst5, unscaledLocalSubstitution, bind_monomial_one5, Fintype.prod_option, Fin.prod_univ_five]
  change (MvPolynomial.C (0 : K1_13.Geom) + T5) ^ e none *
    (valueImage5 ^ e (some 0) * (jetVar5 0) ^ e (some 1) * (jetVar5 1) ^ e (some 2) *
      (jetVar5 2) ^ e (some 3) * (jetVar5 3) ^ e (some 4)) = _
  simp [mul_assoc]

private theorem t5_power_order (n : ℕ) :
    T5 ^ n ∈ restrictWeightedOrder (localContactWeight 4) n := by
  simpa [T5] using pow_mem_restrictWeightedOrder
    (X_mem_restrictWeightedOrder (R := K1_13.Geom) (localContactWeight 4) (localT 4) (m := 1) le_rfl) n

private theorem scaled_image5_order (j : Fin 5) :
    scaledImage5 j ∈ restrictWeightedOrder (localContactWeight 4) (scaledWeight5 j) := by
  have hY (k : Fin 4) : jetVar5 k ∈ restrictWeightedOrder (localContactWeight 4) 0 := by simp [jetVar5]
  have hE : E5 ∈ restrictWeightedOrder (localContactWeight 4) 4 :=
    X_mem_restrictWeightedOrder _ _ le_rfl
  fin_cases j
  · simpa [scaledImage5, scaledWeight5, contactWeight5, gradeWeight5] using
      mul_mem_restrictWeightedOrder (t5_power_order 1) hE
  · simpa [scaledImage5, scaledWeight5, contactWeight5, gradeWeight5] using
      mul_mem_restrictWeightedOrder (t5_power_order 1) (hY 0)
  · simpa [scaledImage5, scaledWeight5, contactWeight5, gradeWeight5] using
      mul_mem_restrictWeightedOrder (t5_power_order 2) (hY 1)
  · simpa [scaledImage5, scaledWeight5, contactWeight5, gradeWeight5] using
      mul_mem_restrictWeightedOrder (t5_power_order 3) (hY 2)
  · simpa [scaledImage5, scaledWeight5, contactWeight5, gradeWeight5] using
      mul_mem_restrictWeightedOrder (t5_power_order 4) (hY 3)

private theorem value5_order :
    valueImage5 ∈ restrictWeightedOrder (localContactWeight 4) 1 := by
  have h (j : Fin 5) : scaledImage5 j ∈ restrictWeightedOrder (localContactWeight 4) 1 :=
    restrictWeightedOrder_anti _ (Nat.succ_le_succ (Nat.zero_le _)) (scaled_image5_order j)
  rw [← scaled_shear_zero5]
  simp only [shearImage5, ite_true, map_add, map_sub, bind₁_X_right]
  exact Submodule.sub_mem _
    (Submodule.add_mem _ (Submodule.sub_mem _ (Submodule.add_mem _ (h 0) (h 1)) (h 2)) (h 3)) (h 4)

private theorem order_of_t5_power_mul {n m : ℕ} {p : Local5}
    (h : T5 ^ n * p ∈ restrictWeightedOrder (localContactWeight 4) (m + n)) :
    p ∈ restrictWeightedOrder (localContactWeight 4) m := by
  rw [T5, MvPolynomial.X_pow_eq_monomial] at h
  intro e he
  have hh := mem_restrictWeightedOrder.mp h (Finsupp.single (localT 4) n + e) (by
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial_mul, one_mul]
    exact MvPolynomial.mem_support_iff.mp he)
  change m ≤ e.weight (localContactWeight 4)
  simp only [map_add, Finsupp.weight_single, localContactWeight_T, smul_eq_mul, mul_one] at hh
  omega

/-- Untapered 5-jet box eligibility for `(B, J, T)` (zero `K`-taper needed!). -/
def BoxEligible5 (B J T : ℕ) (e : SourceExp5) : Prop :=
  e.weight (jetDegreeWeight (d := 4)) ≤ B ∧
    e.weight (jetDerivativeWeight (d := 4)) ≤ J ∧
    e (some 4) ≤ T

def boxSpace5 (B J T : ℕ) : Submodule K1_13.Geom SourcePoly5 :=
  restrictSupport K1_13.Geom {e | BoxEligible5 B J T e}

theorem translate_box5 (B J T : ℕ) (x y : K1_13.Geom) (Q : SourcePoly5)
    (hQ : Q ∈ boxSpace5 B J T) : globalPointTranslation x y Q ∈ boxSpace5 B J T := by
  rw [congrArg (globalPointTranslation x y) Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun e he => ?_
  have hmem := hQ he
  have preserve {w : JetVariable 4 → ℕ} {n : ℕ} (hw : e.weight w ≤ n) :
      ∀ a ∈ (globalPointTranslation x y (monomial e (Q.coeff e))).support, a.weight w ≤ n :=
    mem_restrictWeightAtMost.mp
      (globalPointTranslation_mem_restrictWeightAtMost (Nat.zero_le _) (Nat.zero_le _)
        x y ((monomial_mem_restrictWeightAtMost _ _ _ _).mpr (Or.inl hw)))
  intro a ha
  refine ⟨preserve hmem.1 a ha, preserve hmem.2.1 a ha, ?_⟩
  have h4w (x : SourceExp5) : x.weight (Pi.single (some (4 : Fin 5)) 1) = x (some 4) := by
    simp [Finsupp.weight_eq_sum, Fintype.sum_option, Fin.sum_univ_five]
  have ht : e.weight (Pi.single (some (4 : Fin 5)) 1) ≤ T := by
    rw [h4w]; exact hmem.2.2
  rw [← h4w]; exact preserve ht a ha

private theorem high_monomial_vanishes5 (m : ℕ) (e : SourceExp5) (c : K1_13.Geom)
    (he : m ≤ e none) : localConstraintAt m 0 0 (monomial e c) = 0 := by
  have hm : (MvPolynomial.X none ^ e none * monomial (e.erase none) c : SourcePoly5) = monomial e c := by
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul,
      Finsupp.single_add_erase]
  rw [← hm]
  apply (satisfiesLocalConstraints_iff_coeff_eq_zero m 0 0 _).mpr
  intro u hu
  rw [map_mul, map_pow, unscaledLocalSubstitution, bind₁_X_right]
  simp only [unscaledLocalImage, MvPolynomial.C_0, zero_add, MvPolynomial.X_pow_eq_monomial]
  by_cases hle : Finsupp.single (localT 4) (e none) ≤ u
  · have hlt : u.weight (localContactWeight 4) < m := hu
    have hT : e none ≤ u (localT 4) := by
      have := hle (localT 4)
      simpa using this
    have hw : u (localT 4) ≤ u.weight (localContactWeight 4) := by
      have := Finsupp.apply_smul_le_weight (localContactWeight 4) u (localT 4)
      simpa [localContactWeight_T] using this
    omega
  · rw [MvPolynomial.coeff_mul]
    apply Finset.sum_eq_zero
    intro x hx
    rw [Finset.mem_antidiagonal] at hx
    rw [MvPolynomial.coeff_monomial]
    split_ifs with h1
    · exfalso
      apply hle
      rw [← hx, h1]
      exact le_self_add
    · simp

/-- Active block exponent set for degree `s` and offset `a - J` (`e none < m`). -/
def blockExponents5 (m B J T s a : ℕ) : Set SourceExp5 :=
  {e | BoxEligible5 B J T e ∧ e none < m ∧
    e.weight (jetDegreeWeight (d := 4)) = s ∧
    (e none : ℤ) - (e.weight (jetDerivativeWeight (d := 4)) : ℤ) = (a : ℤ) - (J : ℤ)}

theorem blockExponents5_finite (m B J T s a : ℕ) : (blockExponents5 m B J T s a).Finite := by
  let w : JetVariable 4 → ℕ := fun _ => 1
  refine (Finsupp.finite_of_nat_weight_le w (fun _ => by simp [w]) (m + B)).subset ?_
  intro e he
  change e.weight w ≤ m + B
  have hsum : e.weight w = e none + e.weight (jetDegreeWeight (d := 4)) := by
    simp [w, Finsupp.weight_eq_sum, Fintype.sum_option, Fin.sum_univ_five, jetDegreeWeight]
  have h1 := he.1.1
  have h2 := he.2.1
  omega

def BlockSpace5 (m B J T s a : ℕ) : Submodule K1_13.Geom SourcePoly5 :=
  restrictSupport K1_13.Geom (blockExponents5 m B J T s a)

instance (m B J T s a : ℕ) : Module.Finite K1_13.Geom (BlockSpace5 m B J T s a) :=
  restrictSupport_finite (blockExponents5_finite m B J T s a)

def originBlock5 (m B J T s a : ℕ) : BlockSpace5 m B J T s a →ₗ[K1_13.Geom] Local5 :=
  (localConstraintAt m 0 0).domRestrict (BlockSpace5 m B J T s a)

def activeFlag5 (m J T s a : ℕ) : Flag5 where
  degree := (min s J : ℤ)
  lower := max 0 ((J : ℤ) - (a : ℤ))
  upper := min (J : ℤ) ((m : ℤ) - 1 + (J : ℤ) - (a : ℤ))
  cap := (T : ℤ)
  order := (m : ℤ) - (s : ℤ) + (J : ℤ) - (a : ℤ)

private def stripped5 (J s : ℕ) (e : SourceExp5) : JetExp5 :=
  Finsupp.equivFunOnFinite.symm
    ![e (some 0) - (s - min s J), e (some 1), e (some 2), e (some 3), e (some 4)]

private theorem stripped5_mem (m B J T s a : ℕ) (e : blockExponents5 m B J T s a) :
    stripped5 J s e.val ∈ oldExponents5 (activeFlag5 m J T s a) := by
  have hd := e.property.2.2.1
  have hj := e.property.1.2.1
  have ht := e.property.1.2.2
  have hx := e.property.2.1
  have hoff := e.property.2.2.2
  rw [source_jetDegree5] at hd
  rw [source_jetDerivative5] at hj hoff
  have hrem : s - min s J ≤ e.val (some 0) := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [stripped5, weight_gradeWeight5, activeFlag5]; omega
  · simp [stripped5, weight_oldWeight5, activeFlag5]; omega
  · simp [stripped5, weight_oldWeight5, activeFlag5]; omega
  · simp [stripped5, activeFlag5]; omega

private def encode5 (m B J T s a : ℕ) :
    BlockSpace5 m B J T s a →ₗ[K1_13.Geom] oldSpace5 (activeFlag5 m J T s a) :=
  (MvPolynomial.basisRestrictSupport K1_13.Geom (blockExponents5 m B J T s a)).constr K1_13.Geom
    fun e => ⟨monomial (stripped5 J s e.val) 1,
      (monomial_mem_restrictSupport K1_13.Geom).mpr (Or.inl (stripped5_mem m B J T s a e))⟩

private theorem stripped_monomial5 (J s : ℕ) (e : SourceExp5) :
    bind₁ scaledImage5 (coordinateChange5 (monomial (stripped5 J s e) 1)) =
      valueImage5 ^ (e (some 0) - (s - min s J)) *
        (T5 * jetVar5 0) ^ e (some 1) * (T5 ^ 2 * jetVar5 1) ^ e (some 2) *
        (T5 ^ 3 * jetVar5 2) ^ e (some 3) * (T5 ^ 4 * jetVar5 3) ^ e (some 4) := by
  rw [coordinateChange5, bind₁_bind₁, bind_monomial_one5, Fin.prod_univ_five]
  have h1 := scaled_shear_succ5 (0 : Fin 4)
  have h2 := scaled_shear_succ5 (1 : Fin 4)
  have h3 := scaled_shear_succ5 (2 : Fin 4)
  have h4 := scaled_shear_succ5 (3 : Fin 4)
  change bind₁ scaledImage5 (shearImage5 1) = T5 ^ 1 * jetVar5 0 at h1
  change bind₁ scaledImage5 (shearImage5 2) = T5 ^ 2 * jetVar5 1 at h2
  change bind₁ scaledImage5 (shearImage5 3) = T5 ^ 3 * jetVar5 2 at h3
  change bind₁ scaledImage5 (shearImage5 4) = T5 ^ 4 * jetVar5 3 at h4
  simp [scaled_shear_zero5, h1, h2, h3, h4, stripped5, mul_assoc]

private theorem shifted_origin_monomial5 (m B J T s a : ℕ) (e : blockExponents5 m B J T s a) :
    T5 ^ (J - a) * originSubst5 (monomial e.val 1) =
      T5 ^ (a - J) * valueImage5 ^ (s - min s J) *
        bind₁ scaledImage5 (coordinateChange5 (monomial (stripped5 J s e.val) 1)) := by
  have hd := e.property.2.2.1
  have hj := e.property.1.2.1
  have hoff := e.property.2.2.2
  rw [source_jetDegree5] at hd
  rw [source_jetDerivative5] at hj hoff
  have hrem : s - min s J ≤ e.val (some 0) := by omega
  have ht : (J - a) + e.val none =
      (a - J) + e.val (some 1) + 2 * e.val (some 2) + 3 * e.val (some 3) + 4 * e.val (some 4) := by
    omega
  have ha : (s - min s J) + (e.val (some 0) - (s - min s J)) = e.val (some 0) := by omega
  have hT : T5 ^ (J - a) * T5 ^ e.val none =
      T5 ^ (a - J) * T5 ^ e.val (some 1) * T5 ^ (2 * e.val (some 2)) *
        T5 ^ (3 * e.val (some 3)) * T5 ^ (4 * e.val (some 4)) := by
    simpa only [pow_add] using congrArg (T5 ^ ·) ht
  have hA : valueImage5 ^ e.val (some 0) =
      valueImage5 ^ (s - min s J) * valueImage5 ^ (e.val (some 0) - (s - min s J)) := by
    rw [← pow_add, ha]
  rw [origin_monomial5, stripped_monomial5]
  simp only [mul_pow, ← pow_mul]
  calc
    _ = (T5 ^ (J - a) * T5 ^ e.val none) *
        (valueImage5 ^ e.val (some 0) * (jetVar5 0) ^ e.val (some 1) *
          (jetVar5 1) ^ e.val (some 2) * (jetVar5 2) ^ e.val (some 3) *
          (jetVar5 3) ^ e.val (some 4)) := by ring
    _ = _ := by rw [hT, hA]; ring

private theorem shifted_origin5 (m B J T s a : ℕ) (p : BlockSpace5 m B J T s a) :
    T5 ^ (J - a) * originSubst5 (p : SourcePoly5) =
      T5 ^ (a - J) * valueImage5 ^ (s - min s J) *
        bind₁ scaledImage5 (coordinateChange5 ((encode5 m B J T s a p : oldSpace5 (activeFlag5 m J T s a)) : JetPoly5)) := by
  let l := (LinearMap.mulLeft K1_13.Geom (T5 ^ (J - a))).comp
    (originSubst5.toLinearMap.comp (BlockSpace5 m B J T s a).subtype)
  let r := (LinearMap.mulLeft K1_13.Geom (T5 ^ (a - J) * valueImage5 ^ (s - min s J))).comp
    ((bind₁ scaledImage5).toLinearMap.comp
      (coordinateChange5.toLinearMap.comp
        ((oldSpace5 (activeFlag5 m J T s a)).subtype.comp (encode5 m B J T s a))))
  have h : l = r := by
    apply (basisRestrictSupport K1_13.Geom (blockExponents5 m B J T s a)).ext
    intro e
    have he1 : (basisRestrictSupport K1_13.Geom (blockExponents5 m B J T s a) e : SourcePoly5) =
        monomial e.val 1 := coe_basisRestrictSupport_apply _ _
    have he2 : (encode5 m B J T s a (basisRestrictSupport K1_13.Geom (blockExponents5 m B J T s a) e) : JetPoly5) =
        monomial (stripped5 J s e.val) 1 := by
      exact congrArg Subtype.val
        ((basisRestrictSupport K1_13.Geom (blockExponents5 m B J T s a)).constr_basis K1_13.Geom
          (fun e => (⟨monomial (stripped5 J s e.val) 1,
            (monomial_mem_restrictSupport K1_13.Geom).mpr (Or.inl (stripped5_mem m B J T s a e))⟩ :
            oldSpace5 (activeFlag5 m J T s a))) e)
    change T5 ^ (J - a) * originSubst5 (basisRestrictSupport K1_13.Geom (blockExponents5 m B J T s a) e : SourcePoly5) =
      T5 ^ (a - J) * valueImage5 ^ (s - min s J) *
        bind₁ scaledImage5 (coordinateChange5
          (encode5 m B J T s a (basisRestrictSupport K1_13.Geom (blockExponents5 m B J T s a) e) : JetPoly5))
    rw [he1, he2]
    exact shifted_origin_monomial5 m B J T s a e
  exact LinearMap.congr_fun h p

theorem origin_block_rank_5 (m B J T s a : ℕ) :
    (Module.finrank K1_13.Geom (LinearMap.range (originBlock5 m B J T s a)) : ℤ) ≤
      min (oldCount5 (min s J) (max 0 ((J : ℤ) - a)) (min J ((m : ℤ) - 1 + J - a)) T)
        (targetCount5 (min s J) (max 0 ((J : ℤ) - a)) ((m : ℤ) - s + J - a)) := by
  let F := activeFlag5 m J T s a
  let f := (flagContact5 F).comp (encode5 m B J T s a)
  have hker : LinearMap.ker f ≤ LinearMap.ker (originBlock5 m B J T s a) := by
    intro p hp
    let q : oldSpace5 F := encode5 m B J T s a p
    let shear : JetPoly5 := coordinateChange5 (q : JetPoly5)
    let cut := F.order.toNat
    have hz : weightedTruncation contactWeight5 cut shear = 0 := LinearMap.mem_ker.mp hp
    have hcontact := (weightedTruncation_eq_zero_iff _ _ _).mp hz
    have hgrade : (q : JetPoly5).IsWeightedHomogeneous gradeWeight5 (min s J) := by
      intro e he
      have hd := (q.property (MvPolynomial.mem_support_iff.mpr he)).1
      change (e.weight gradeWeight5 : ℤ) = (min s J : ℤ) at hd
      omega
    have hshear : shear.IsWeightedHomogeneous gradeWeight5 (min s J) :=
      hgrade.bind₁ shearImage5_grade
    have hscaled : shear ∈ restrictWeightedOrder scaledWeight5 (cut + min s J) := by
      intro e he
      have hg := hshear (MvPolynomial.mem_support_iff.mp he)
      have hc := mem_restrictWeightedOrder.mp hcontact e he
      change cut + min s J ≤ e.weight scaledWeight5
      rw [weight_scaledWeight5, hg]
      exact Nat.add_le_add_right hc _
    have hprod := mul_mem_restrictWeightedOrder
      (mul_mem_restrictWeightedOrder (t5_power_order (a - J))
        (by simpa using pow_mem_restrictWeightedOrder value5_order (s - min s J)))
      (bind₁_mem_restrictWeightedOrder scaled_image5_order hscaled)
    have hbound : m + (J - a) ≤ (a - J) + (s - min s J) + (cut + min s J) := by
      dsimp only [cut, F, activeFlag5]
      omega
    have hshift : T5 ^ (J - a) * originSubst5 (p : SourcePoly5) ∈
        restrictWeightedOrder (localContactWeight 4) (m + (J - a)) := by
      rw [shifted_origin5]
      exact restrictWeightedOrder_anti _ hbound hprod
    apply LinearMap.mem_ker.mpr
    change weightedTruncation (localContactWeight 4) m (originSubst5 (p : SourcePoly5)) = 0
    exact (weightedTruncation_eq_zero_iff _ _ _).mpr (order_of_t5_power_mul hshift)
  have h1 := f.finrank_range_add_finrank_ker
  have h2 := (originBlock5 m B J T s a).finrank_range_add_finrank_ker
  have hkm := Submodule.finrank_mono hker
  have hr : Module.finrank K1_13.Geom (LinearMap.range (originBlock5 m B J T s a)) ≤
      Module.finrank K1_13.Geom (LinearMap.range (flagContact5 F)) :=
    (show Module.finrank K1_13.Geom (LinearMap.range (originBlock5 m B J T s a)) ≤
      Module.finrank K1_13.Geom (LinearMap.range f) by omega).trans
      (Submodule.finrank_mono (LinearMap.range_comp_le_range _ _))
  exact (Int.ofNat_le.mpr hr).trans (flagContact5_rank_le_min F)

/-! ### `cumPrefix` Collapsed Row Sum (`O(T)` per `s`!) and Master Node Rank Theorem -/

/-- Exact `24 * ∑ u ∈ [lo, hi], cumulative d u` via `TaperMoments.cumPrefix`. -/
def sumCum3_24 (d lo hi : ℤ) : ℤ :=
  if d < 0 || hi < lo || hi < 0 then 0
  else TaperMoments.cumPrefix d.toNat (hi + 1).toNat - TaperMoments.cumPrefix d.toNat (max 0 lo).toNat

theorem sumCum3_24_eq (d : ℤ) (a b : ℕ) (f : ℕ → ℤ) (hstep : ∀ i, f i = f 0 + i)
    (hnonneg : 0 ≤ d) :
    24 * ∑ i ∈ Finset.Ico a b, cumulative d (f i) =
      if b ≤ a then 0 else sumCum3_24 d (f a) (f (b - 1)) := by
  by_cases hba : b ≤ a
  · rw [if_pos hba, Finset.Ico_eq_empty (not_lt.mpr hba), Finset.sum_empty, mul_zero]
  · rw [if_neg hba]
    have hab : a < b := Nat.lt_of_not_ge hba
    have hhi_ge : f a ≤ f (b - 1) := by have h1 := hstep a; have h2 := hstep (b - 1); omega
    by_cases hneg : f (b - 1) < 0
    · have hcond : (d < 0 || f (b - 1) < f a || f (b - 1) < 0) = true := by simp [hneg]
      unfold sumCum3_24
      rw [if_pos (by simpa using hcond)]
      have hzero : ∀ i ∈ Finset.Ico a b, cumulative d (f i) = 0 := by
        intro i hi
        have h1 := hstep i; have h2 := hstep (b - 1)
        have hi' := Finset.mem_Ico.mp hi
        have hlt : f i < 0 := by omega
        simp [cumulative, hlt]
      rw [Finset.sum_eq_zero hzero, mul_zero]
    · push_neg at hneg
      have hcond : ¬ ((d < 0 || f (b - 1) < f a || f (b - 1) < 0) = true) := by
        simp [not_lt.mpr hnonneg, not_lt.mpr hhi_ge, not_lt.mpr hneg]
      unfold sumCum3_24
      rw [if_neg hcond]
      have hd_eq : (d.toNat : ℤ) = d := Int.toNat_of_nonneg hnonneg
      let n1 := (f (b - 1) + 1).toNat
      let n0 := (max 0 (f a)).toNat
      have hn01 : n0 ≤ n1 := by dsimp only [n0, n1]; omega
      rw [← TaperMoments.cumulative_prefix d.toNat n1, ← TaperMoments.cumulative_prefix d.toNat n0,
        ← mul_sub]
      congr 1
      have hsub : (∑ u ∈ Finset.range n1, cumulative (d.toNat : ℤ) (u : ℤ)) -
          (∑ u ∈ Finset.range n0, cumulative (d.toNat : ℤ) (u : ℤ)) =
          ∑ u ∈ Finset.Ico n0 n1, cumulative d (u : ℤ) := by
        rw [hd_eq, ← Finset.sum_range_add_sum_Ico (f := fun u => cumulative d (u : ℤ)) hn01,
          add_sub_cancel_left]
      rw [hsub]
      -- Match Finset.Ico a b (dropping negative f i) with Finset.Ico n0 n1:
      let a0 := a + (n0 - f a).toNat
      have ha0_lo : a ≤ a0 := Nat.le_add_right _ _
      have ha0_hi : a0 ≤ b := by
        have h1 := hstep a; have h2 := hstep (b - 1)
        dsimp only [a0, n0]; omega
      have hsplit : ∑ i ∈ Finset.Ico a b, cumulative d (f i) =
          ∑ i ∈ Finset.Ico a0 b, cumulative d (f i) := by
        rw [← Finset.sum_Ico_consecutive (f := fun i => cumulative d (f i)) ha0_lo ha0_hi]
        have hz : ∑ i ∈ Finset.Ico a a0, cumulative d (f i) = 0 := by
          apply Finset.sum_eq_zero
          intro i hi
          have hi' := Finset.mem_Ico.mp hi
          have h1 := hstep i; have h2 := hstep a
          have hlt : f i < 0 := by dsimp only [a0, n0] at hi'; omega
          simp [cumulative, hlt]
        rw [hz, zero_add]
      rw [hsplit]
      refine Finset.sum_bij (fun i _ => (f i).toNat) ?_ ?_ ?_ ?_
      · intro i hi
        have hi' := Finset.mem_Ico.mp hi
        have h1 := hstep i; have h2 := hstep a; have h3 := hstep (b - 1)
        rw [Finset.mem_Ico]
        dsimp only [a0, n0, n1] at hi' ⊢
        omega
      · intro i₁ hi₁ i₂ hi₂ heq
        have h1 := Finset.mem_Ico.mp hi₁; have h2 := Finset.mem_Ico.mp hi₂
        have hs1 := hstep i₁; have hs2 := hstep i₂; have hsa := hstep a
        dsimp only [a0, n0] at h1 h2
        omega
      · intro u hu
        have hu' := Finset.mem_Ico.mp hu
        refine ⟨a + ((u : ℤ) - f a).toNat, ?_, ?_⟩
        · have h1 := hstep a; have h2 := hstep (b - 1)
          rw [Finset.mem_Ico]
          dsimp only [a0, n0, n1] at hu' ⊢
          omega
        · have h1 := hstep (a + ((u : ℤ) - f a).toNat); have h2 := hstep a
          dsimp only [n0, n1] at hu'
          omega
      · intro i hi
        have hi' := Finset.mem_Ico.mp hi
        have h1 := hstep i; have h2 := hstep a
        have hnn : 0 ≤ f i := by dsimp only [a0, n0] at hi'; omega
        rw [Int.toNat_of_nonneg hnn]

theorem sumCum3_24_eq_dec (d : ℤ) (a b : ℕ) (c : ℤ) (hnonneg : 0 ≤ d) :
    24 * ∑ i ∈ Finset.Ico a b, cumulative d (c - (i : ℤ)) =
      if b ≤ a then 0 else sumCum3_24 d (c - ((b - 1 : ℕ) : ℤ)) (c - (a : ℤ)) := by
  by_cases hba : b ≤ a
  · rw [if_pos hba, Finset.Ico_eq_empty (not_lt.mpr hba), Finset.sum_empty, mul_zero]
  · rw [if_neg hba]
    have hab : a < b := Nat.lt_of_not_ge hba
    have hrev : ∑ i ∈ Finset.Ico a b, cumulative d (c - (i : ℤ)) =
        ∑ j ∈ Finset.Ico 0 (b - a), cumulative d ((c - ((b - 1 : ℕ) : ℤ)) + (j : ℤ)) := by
      refine Finset.sum_bij (fun i _ => b - 1 - i) ?_ ?_ ?_ ?_
      · intro i hi; rw [Finset.mem_Ico] at hi ⊢; omega
      · intro i₁ h1 i₂ h2 heq; rw [Finset.mem_Ico] at h1 h2; omega
      · intro j hj; rw [Finset.mem_Ico] at hj
        exact ⟨b - 1 - j, Finset.mem_Ico.mpr (by omega), by omega⟩
      · intro i hi; rw [Finset.mem_Ico] at hi; congr 1; omega
    rw [hrev]
    have hstep := sumCum3_24_eq d 0 (b - a) (fun j => (c - ((b - 1 : ℕ) : ℤ)) + (j : ℤ))
      (fun j => by ring) hnonneg
    rw [if_neg (by omega)] at hstep
    simpa [show (b - a - 1 : ℕ) = b - 1 - a by omega, show c - ((b - 1 : ℕ) : ℤ) + ((b - 1 - a : ℕ) : ℤ) = c - (a : ℤ) by omega] using hstep

/-- Exact `O(T)` closed-form `cumPrefix` sum for `24 * ∑_{a=0}^{m+J-s-1} rank(s, a)` split at `a_cut`. -/
def rowSum24 (m J T d s a_cut : ℕ) : ℤ :=
  let a_end := m + J - s
  if a_end = 0 then 0
  else
    let ac := min a_cut a_end
    let part1 := ∑ k ∈ Finset.range (min d T + 1),
      (24 * (min ac m : ℤ) * cumulative (d - k : ℤ) (J - 4 * k : ℤ) +
        (if m < ac then
          sumCum3_24 (d - k : ℤ) ((m : ℤ) - 1 + J - (ac - 1 : ℕ) - 4 * k) ((J : ℤ) - 1 - 4 * k)
        else 0) -
        (if 0 < min ac J then
          sumCum3_24 (d - k : ℤ) ((J : ℤ) - (min ac J : ℕ) - 4 * k) ((J : ℤ) - 1 - 4 * k)
        else 0))
    let a_mid := min a_end J
    let part2a :=
      if ac < a_mid then
        let bal : ℤ := (m : ℤ) - s - 1 + d
        if bal < 0 then 0
        else ∑ k ∈ Finset.range ((min (d : ℤ) (bal / 5)) + 1).toNat,
          (sumCum3_24 (d - k : ℤ) ((m : ℤ) - s + J - 1 - 4 * k - (a_mid - 1 : ℕ))
            ((m : ℤ) - s + J - 1 - 4 * k - ac) -
           sumCum3_24 (d - k : ℤ) ((J : ℤ) - (a_mid - 1 : ℕ) + k - d - 1)
            ((J : ℤ) - ac + k - d - 1))
      else 0
    let a_st2 := max ac J
    let part2b :=
      if a_st2 < a_end then
        ∑ k ∈ Finset.range (d + 1),
          sumCum3_24 (d - k : ℤ) 0 ((m : ℤ) - s + J - 1 - 4 * k - a_st2)
      else 0
    part1 + part2a + part2b

private theorem cumulative_of_neg {d u : ℤ} (hu : u < 0) : cumulative d u = 0 := by
  unfold cumulative
  simp [hu]

private theorem sumCum3_24_lo_nonpos (d lo hi : ℤ) (hlo : lo ≤ 0) :
    sumCum3_24 d lo hi = sumCum3_24 d 0 hi := by
  unfold sumCum3_24
  by_cases hd : d < 0
  · simp [hd]
  · by_cases hhi : hi < 0
    · simp [hd, hhi]
    · have h1 : ¬ hi < lo := by omega
      have h2 : ¬ hi < 0 := hhi
      have h3 : max 0 lo = 0 := by omega
      simp [hd, h1, h2, h3]

private theorem rowSum24_part1_eq (m J T d s ac : ℕ) (hm : 0 < m) (hac : ac ≤ m + J) :
    24 * ∑ a ∈ Finset.range ac,
      oldCount5 d (max 0 ((J : ℤ) - a)) (min J ((m : ℤ) - 1 + J - a)) T =
    ∑ k ∈ Finset.range (min d T + 1),
      (24 * (min ac m : ℤ) * cumulative (d - k : ℤ) (J - 4 * k : ℤ) +
        (if m < ac then
          sumCum3_24 (d - k : ℤ) ((m : ℤ) - 1 + J - (ac - 1 : ℕ) - 4 * k) ((J : ℤ) - 1 - 4 * k)
        else 0) -
        (if 0 < min ac J then
          sumCum3_24 (d - k : ℤ) ((J : ℤ) - (min ac J : ℕ) - 4 * k) ((J : ℤ) - 1 - 4 * k)
        else 0)) := by
  have hold (a : ℕ) (ha : a ∈ Finset.range ac) :
      oldCount5 d (max 0 ((J : ℤ) - a)) (min (J : ℤ) ((m : ℤ) - 1 + J - a)) T =
        ∑ k ∈ Finset.range (min d T + 1),
          (cumulative (d - k : ℤ) (min (J : ℤ) ((m : ℤ) - 1 + J - a) - 4 * k) -
           cumulative (d - k : ℤ) (max 0 ((J : ℤ) - a) - 1 - 4 * k)) := by
    have ha' := Finset.mem_range.mp ha
    have hlo_le : max (0 : ℤ) ((J : ℤ) - a) ≤ min (J : ℤ) ((m : ℤ) - 1 + J - a) := by omega
    unfold oldCount5
    have hcond : ¬ (((d : ℤ) < 0 || min (J : ℤ) ((m : ℤ) - 1 + J - a) < max 0 ((J : ℤ) - a) || (T : ℤ) < 0) = true) := by
      simp [not_lt.mpr hlo_le]
    rw [if_neg hcond]
    have hk : ((min (d : ℤ) (T : ℤ)) + 1).toNat = min d T + 1 := by omega
    rw [hk]
    apply Finset.sum_congr rfl
    intro k _
    have hmin : min (min (J : ℤ) ((m : ℤ) - 1 + J - a)) (max 0 ((J : ℤ) - a) - 1) =
        max 0 ((J : ℤ) - a) - 1 := by omega
    rw [hmin]
  rw [Finset.sum_congr rfl hold, Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' := Finset.mem_range.mp hk
  have hdk : (0 : ℤ) ≤ (d : ℤ) - k := by omega
  rw [Finset.sum_sub_distrib, mul_sub]
  congr 1
  · -- Upper term: split `range ac` at `min ac m`
    have hsplit : ∑ a ∈ Finset.range ac, cumulative (d - k : ℤ) (min (J : ℤ) ((m : ℤ) - 1 + J - a) - 4 * k) =
        (∑ a ∈ Finset.range (min ac m), cumulative (d - k : ℤ) (min (J : ℤ) ((m : ℤ) - 1 + J - a) - 4 * k)) +
        (∑ a ∈ Finset.Ico (min ac m) ac, cumulative (d - k : ℤ) (min (J : ℤ) ((m : ℤ) - 1 + J - a) - 4 * k)) :=
      (Finset.sum_range_add_sum_Ico _ (Nat.min_le_left ac m)).symm
    rw [hsplit, mul_add]
    congr 1
    · have hconst : ∀ a ∈ Finset.range (min ac m),
          cumulative (d - k : ℤ) (min (J : ℤ) ((m : ℤ) - 1 + J - a) - 4 * k) =
          cumulative (d - k : ℤ) ((J : ℤ) - 4 * k) := by
        intro a ha
        have ha' := Finset.mem_range.mp ha
        congr 1; omega
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        Nat.cast_min]
      ring
    · by_cases hma : m < ac
      · rw [if_pos hma]
        have hmin_eq : min ac m = m := Nat.min_eq_right (Nat.le_of_lt hma)
        rw [hmin_eq]
        have hsub : ∀ a ∈ Finset.Ico m ac,
            cumulative (d - k : ℤ) (min (J : ℤ) ((m : ℤ) - 1 + J - a) - 4 * k) =
            cumulative (d - k : ℤ) (((m : ℤ) - 1 + J - 4 * k) - a) := by
          intro a ha
          have ha' := Finset.mem_Ico.mp ha
          congr 1; omega
        rw [Finset.sum_congr rfl hsub, sumCum3_24_eq_dec _ m ac _ hdk, if_neg (by omega)]
        congr 1 <;> ring
      · rw [if_neg hma]
        have hmin_eq : min ac m = ac := Nat.min_eq_left (Nat.le_of_not_gt hma)
        rw [hmin_eq, Finset.Ico_self, Finset.sum_empty, mul_zero]
  · -- Lower term: split `range ac` at `min ac J`
    have hsplit : ∑ a ∈ Finset.range ac, cumulative (d - k : ℤ) (max 0 ((J : ℤ) - a) - 1 - 4 * k) =
        (∑ a ∈ Finset.range (min ac J), cumulative (d - k : ℤ) (max 0 ((J : ℤ) - a) - 1 - 4 * k)) +
        (∑ a ∈ Finset.Ico (min ac J) ac, cumulative (d - k : ℤ) (max 0 ((J : ℤ) - a) - 1 - 4 * k)) :=
      (Finset.sum_range_add_sum_Ico _ (Nat.min_le_left ac J)).symm
    have htail : ∑ a ∈ Finset.Ico (min ac J) ac,
        cumulative (d - k : ℤ) (max 0 ((J : ℤ) - a) - 1 - 4 * k) = 0 := by
      apply Finset.sum_eq_zero
      intro a ha
      have ha' := Finset.mem_Ico.mp ha
      have hlt : max (0 : ℤ) ((J : ℤ) - a) - 1 - 4 * k < 0 := by omega
      simp [cumulative, hlt]
    rw [hsplit, htail, add_zero]
    by_cases hpos : 0 < min ac J
    · rw [if_pos hpos]
      have hico : Finset.range (min ac J) = Finset.Ico 0 (min ac J) := by
        ext x; simp
      rw [hico]
      have hsub : ∀ a ∈ Finset.Ico 0 (min ac J),
          cumulative (d - k : ℤ) (max 0 ((J : ℤ) - a) - 1 - 4 * k) =
          cumulative (d - k : ℤ) (((J : ℤ) - 1 - 4 * k) - a) := by
        intro a ha
        have ha' := Finset.mem_Ico.mp ha
        congr 1; omega
      rw [Finset.sum_congr rfl hsub, sumCum3_24_eq_dec _ 0 (min ac J) _ hdk, if_neg (by omega)]
      congr 1 <;> omega
    · rw [if_neg hpos]
      have hz : min ac J = 0 := by omega
      rw [hz, Finset.range_zero, Finset.sum_empty, mul_zero]

private theorem rowSum24_part2a_eq (m J d s ac : ℕ) (hmid : ac < min (m + J - s) J) :
    24 * ∑ a ∈ Finset.Ico ac (min (m + J - s) J),
      targetCount5 d (max 0 ((J : ℤ) - a)) ((m : ℤ) - s + J - a) =
    let a_mid := min (m + J - s) J
    let bal : ℤ := (m : ℤ) - s - 1 + d
    if bal < 0 then 0
    else ∑ k ∈ Finset.range ((min (d : ℤ) (bal / 5)) + 1).toNat,
      (sumCum3_24 (d - k : ℤ) ((m : ℤ) - s + J - 1 - 4 * k - (a_mid - 1 : ℕ))
        ((m : ℤ) - s + J - 1 - 4 * k - ac) -
       sumCum3_24 (d - k : ℤ) ((J : ℤ) - (a_mid - 1 : ℕ) + k - d - 1)
        ((J : ℤ) - ac + k - d - 1)) := by
  dsimp only
  set a_mid := min (m + J - s) J
  set bal : ℤ := (m : ℤ) - s - 1 + d
  by_cases hbal : bal < 0
  · rw [if_pos hbal]
    have hz : ∀ a ∈ Finset.Ico ac a_mid,
        targetCount5 d (max 0 ((J : ℤ) - a)) ((m : ℤ) - s + J - a) = 0 := by
      intro a ha
      have ha' := Finset.mem_Ico.mp ha
      have hlo : max (0 : ℤ) ((J : ℤ) - a) = (J : ℤ) - a := by omega
      have hord : 0 < (m : ℤ) - s + J - a := by omega
      unfold targetCount5
      have hcond : ¬ (((d : ℤ) < 0 || (m : ℤ) - s + J - a ≤ 0) = true) := by
        simp [not_le.mpr hord]
      rw [if_neg hcond, hlo]
      have hbal' : ((m : ℤ) - s + J - a) - 1 - ((J : ℤ) - a) + d = bal := by dsimp [bal]; ring
      rw [hbal', if_pos hbal]
    rw [Finset.sum_eq_zero hz, mul_zero]
  · rw [if_neg hbal]
    have hterm : ∀ a ∈ Finset.Ico ac a_mid,
        targetCount5 d (max 0 ((J : ℤ) - a)) ((m : ℤ) - s + J - a) =
        ∑ k ∈ Finset.range ((min (d : ℤ) (bal / 5)) + 1).toNat,
          (cumulative (d - k : ℤ) (((m : ℤ) - s + J - 1 - 4 * k) - a) -
           cumulative (d - k : ℤ) (((J : ℤ) + k - d - 1) - a)) := by
      intro a ha
      have ha' := Finset.mem_Ico.mp ha
      have hlo : max (0 : ℤ) ((J : ℤ) - a) = (J : ℤ) - a := by omega
      have hord : 0 < (m : ℤ) - s + J - a := by omega
      unfold targetCount5
      have hcond : ¬ (((d : ℤ) < 0 || (m : ℤ) - s + J - a ≤ 0) = true) := by
        simp [not_le.mpr hord]
      rw [if_neg hcond, hlo]
      have hbal' : ((m : ℤ) - s + J - a) - 1 - ((J : ℤ) - a) + d = bal := by dsimp [bal]; ring
      rw [hbal', if_neg hbal]
      apply Finset.sum_congr rfl
      intro k _
      congr 1 <;> congr 1 <;> ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have hk' := Finset.mem_range.mp hk
    have hdk : (0 : ℤ) ≤ (d : ℤ) - k := by omega
    rw [Finset.sum_sub_distrib, mul_sub,
      sumCum3_24_eq_dec _ ac a_mid _ hdk, sumCum3_24_eq_dec _ ac a_mid _ hdk,
      if_neg (by omega), if_neg (by omega)]
    congr 1 <;> congr 1 <;> ring

private theorem rowSum24_part2b_eq (m J d s ac : ℕ) (hst : max ac J < m + J - s) :
    24 * ∑ a ∈ Finset.Ico (max ac J) (m + J - s),
      targetCount5 d (max 0 ((J : ℤ) - a)) ((m : ℤ) - s + J - a) =
    ∑ k ∈ Finset.range (d + 1),
      sumCum3_24 (d - k : ℤ) 0 ((m : ℤ) - s + J - 1 - 4 * k - max ac J) := by
  set a_st2 := max ac J
  set a_end := m + J - s
  have hterm : ∀ a ∈ Finset.Ico a_st2 a_end,
      targetCount5 d (max 0 ((J : ℤ) - a)) ((m : ℤ) - s + J - a) =
      ∑ k ∈ Finset.range (d + 1),
        cumulative (d - k : ℤ) (((m : ℤ) - s + J - 1 - 4 * k) - a) := by
    intro a ha
    have ha' := Finset.mem_Ico.mp ha
    have hlo : max (0 : ℤ) ((J : ℤ) - a) = 0 := by omega
    have hord : 0 < (m : ℤ) - s + J - a := by omega
    unfold targetCount5
    have hcond : ¬ (((d : ℤ) < 0 || (m : ℤ) - s + J - a ≤ 0) = true) := by
      simp [not_le.mpr hord]
    rw [if_neg hcond, hlo]
    set bal : ℤ := ((m : ℤ) - s + J - a) - 1 - 0 + d
    have hbal : ¬ bal < 0 := by dsimp [bal]; omega
    rw [if_neg hbal]
    set K := ((min (d : ℤ) (bal / 5)) + 1).toNat
    have hKle : K ≤ d + 1 := by dsimp [K]; omega
    have hzero_sub : ∀ k ∈ Finset.range K,
        cumulative (d - k : ℤ) (((m : ℤ) - s + J - a) - 1 - 4 * k) -
          cumulative (d - k : ℤ) (0 + k - d - 1) =
        cumulative (d - k : ℤ) (((m : ℤ) - s + J - 1 - 4 * k) - a) := by
      intro k hk
      have hk' := Finset.mem_range.mp hk
      have hneg : (0 : ℤ) + k - d - 1 < 0 := by omega
      rw [cumulative_of_neg hneg, sub_zero]
      congr 1; ring
    rw [Finset.sum_congr rfl hzero_sub, ← Finset.sum_range_add_sum_Ico _ hKle]
    have htail : ∑ k ∈ Finset.Ico K (d + 1),
        cumulative (d - k : ℤ) (((m : ℤ) - s + J - 1 - 4 * k) - a) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      have hk' := Finset.mem_Ico.mp hk
      have hneg : ((m : ℤ) - s + J - 1 - 4 * k) - a < 0 := by
        dsimp [K, bal] at hk'
        omega
      simp [cumulative, hneg]
    rw [htail, add_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' := Finset.mem_range.mp hk
  have hdk : (0 : ℤ) ≤ (d : ℤ) - k := by omega
  rw [sumCum3_24_eq_dec _ a_st2 a_end _ hdk, if_neg (by omega)]
  have hlo_eq : ((m : ℤ) - s + J - 1 - 4 * k) - ((a_end - 1 : ℕ) : ℤ) ≤ 0 := by
    dsimp [a_end]; omega
  rw [sumCum3_24_lo_nonpos _ _ _ hlo_eq]

theorem rowSum24_ge (m J T s a_cut : ℕ) (hm : 0 < m) :
    24 * ∑ a ∈ Finset.range (m + J - s),
      min (oldCount5 (min s J) (max 0 ((J : ℤ) - a)) (min J ((m : ℤ) - 1 + J - a)) T)
        (targetCount5 (min s J) (max 0 ((J : ℤ) - a)) ((m : ℤ) - s + J - a)) ≤
      rowSum24 m J T (min s J) s a_cut := by
  set a_end := m + J - s
  unfold rowSum24
  dsimp only
  by_cases hend : a_end = 0
  · rw [if_pos hend, hend, Finset.range_zero, Finset.sum_empty, mul_zero]
  · rw [if_neg hend]
    set ac := min a_cut a_end
    set a_mid := min a_end J
    set a_st2 := max ac J
    set d := min s J
    have hac_le : ac ≤ a_end := Nat.min_le_right _ _
    have hac_mJ : ac ≤ m + J := hac_le.trans (Nat.sub_le _ _)
    rw [← Finset.sum_range_add_sum_Ico _ hac_le, mul_add]
    have hp1 : 24 * ∑ a ∈ Finset.range ac,
        min (oldCount5 d (max 0 ((J : ℤ) - a)) (min J ((m : ℤ) - 1 + J - a)) T)
          (targetCount5 d (max 0 ((J : ℤ) - a)) ((m : ℤ) - s + J - a)) ≤
        24 * ∑ a ∈ Finset.range ac,
          oldCount5 d (max 0 ((J : ℤ) - a)) (min J ((m : ℤ) - 1 + J - a)) T := by
      gcongr; exact min_le_left _ _
    have hp2 : 24 * ∑ a ∈ Finset.Ico ac a_end,
        min (oldCount5 d (max 0 ((J : ℤ) - a)) (min J ((m : ℤ) - 1 + J - a)) T)
          (targetCount5 d (max 0 ((J : ℤ) - a)) ((m : ℤ) - s + J - a)) ≤
        24 * ∑ a ∈ Finset.Ico ac a_end,
          targetCount5 d (max 0 ((J : ℤ) - a)) ((m : ℤ) - s + J - a) := by
      gcongr; exact min_le_right _ _
    have hsplit2 : ∑ a ∈ Finset.Ico ac a_end,
        targetCount5 d (max 0 ((J : ℤ) - a)) ((m : ℤ) - s + J - a) =
        (if ac < a_mid then ∑ a ∈ Finset.Ico ac a_mid,
          targetCount5 d (max 0 ((J : ℤ) - a)) ((m : ℤ) - s + J - a) else 0) +
        (if a_st2 < a_end then ∑ a ∈ Finset.Ico a_st2 a_end,
          targetCount5 d (max 0 ((J : ℤ) - a)) ((m : ℤ) - s + J - a) else 0) := by
      by_cases h1 : ac < a_mid
      · rw [if_pos h1]
        by_cases h2 : a_st2 < a_end
        · rw [if_pos h2]
          have hmid_eq : a_mid = a_st2 := by dsimp [a_mid, a_st2] at h1 h2 ⊢; omega
          rw [← hmid_eq, Finset.sum_Ico_consecutive _ (Nat.le_of_lt h1) (Nat.min_le_left _ _)]
        · rw [if_neg h2, add_zero]
          have hmid_eq : a_mid = a_end := by dsimp [a_mid, a_st2] at h1 h2 ⊢; omega
          rw [hmid_eq]
      · rw [if_neg h1, zero_add]
        by_cases h2 : a_st2 < a_end
        · rw [if_pos h2]
          have hst_eq : a_st2 = ac := by dsimp [a_mid, a_st2] at h1 h2 ⊢; omega
          rw [hst_eq]
        · rw [if_neg h2]
          have heq : ac = a_end := by dsimp [a_mid, a_st2, ac] at h1 h2 ⊢; omega
          rw [heq, Finset.Ico_self, Finset.sum_empty]
    have h2a : (if ac < a_mid then 24 * ∑ a ∈ Finset.Ico ac a_mid,
          targetCount5 d (max 0 ((J : ℤ) - a)) ((m : ℤ) - s + J - a) else 0) =
        (if ac < a_mid then
          let bal : ℤ := (m : ℤ) - s - 1 + d
          if bal < 0 then 0
          else ∑ k ∈ Finset.range ((min (d : ℤ) (bal / 5)) + 1).toNat,
            (sumCum3_24 (d - k : ℤ) ((m : ℤ) - s + J - 1 - 4 * k - (a_mid - 1 : ℕ))
              ((m : ℤ) - s + J - 1 - 4 * k - ac) -
             sumCum3_24 (d - k : ℤ) ((J : ℤ) - (a_mid - 1 : ℕ) + k - d - 1)
              ((J : ℤ) - ac + k - d - 1))
        else 0) := by
      split_ifs with h1
      · exact rowSum24_part2a_eq m J d s ac h1
      · rfl
    have h2b : (if a_st2 < a_end then 24 * ∑ a ∈ Finset.Ico a_st2 a_end,
          targetCount5 d (max 0 ((J : ℤ) - a)) ((m : ℤ) - s + J - a) else 0) =
        (if a_st2 < a_end then
          ∑ k ∈ Finset.range (d + 1),
            sumCum3_24 (d - k : ℤ) 0 ((m : ℤ) - s + J - 1 - 4 * k - a_st2)
        else 0) := by
      split_ifs with h2
      · exact rowSum24_part2b_eq m J d s ac h2
      · rfl
    rw [rowSum24_part1_eq m J T d s ac hm hac_mJ] at hp1
    rw [hsplit2, mul_add] at hp2
    have hm1 : 24 * (if ac < a_mid then ∑ a ∈ Finset.Ico ac a_mid,
          targetCount5 d (max 0 ((J : ℤ) - a)) ((m : ℤ) - s + J - a) else 0) =
        if ac < a_mid then 24 * ∑ a ∈ Finset.Ico ac a_mid,
          targetCount5 d (max 0 ((J : ℤ) - a)) ((m : ℤ) - s + J - a) else 0 := by
      split_ifs <;> simp
    have hm2 : 24 * (if a_st2 < a_end then ∑ a ∈ Finset.Ico a_st2 a_end,
          targetCount5 d (max 0 ((J : ℤ) - a)) ((m : ℤ) - s + J - a) else 0) =
        if a_st2 < a_end then 24 * ∑ a ∈ Finset.Ico a_st2 a_end,
          targetCount5 d (max 0 ((J : ℤ) - a)) ((m : ℤ) - s + J - a) else 0 := by
      split_ifs <;> simp
    rw [hm1, hm2, h2a, h2b] at hp2
    have hcast_d : (d : ℤ) = min (s : ℤ) (J : ℤ) := by dsimp [d]; omega
    rw [← hcast_d]
    exact (add_le_add hp1 hp2).trans_eq (add_assoc _ _ _).symm

private theorem finrank_of_column_cover5 {ι : Type*} [Fintype ι]
    (source : Set SourceExp5) (sub : Submodule K1_13.Geom SourcePoly5)
    (hsub : sub ≤ restrictSupport K1_13.Geom source)
    (f f' : SourcePoly5 →ₗ[K1_13.Geom] Local5)
    (shift : SourcePoly5 → SourcePoly5)
    (hshift : ∀ Q ∈ restrictSupport K1_13.Geom source, shift Q ∈ restrictSupport K1_13.Geom source)
    (heval : ∀ Q, f' Q = f (shift Q)) (p : ι → Submodule K1_13.Geom Local5)
    [∀ i, Module.Finite K1_13.Geom (p i)] (bound : ι → ℕ)
    (hcol : ∀ e ∈ source, ∀ c, f (MvPolynomial.monomial e c) = 0 ∨
      ∃ i, f (MvPolynomial.monomial e c) ∈ p i)
    (hbound : ∀ i, Module.finrank K1_13.Geom (p i) ≤ bound i) :
    Module.finrank K1_13.Geom (LinearMap.range (f'.domRestrict sub)) ≤
      ∑ i, bound i := by
  classical
  have cover : LinearMap.range (f'.domRestrict sub) ≤
      Finset.univ.sup p := by
    intro L hL
    obtain ⟨Q, hQ⟩ := LinearMap.mem_range.mp hL
    rw [← hQ]
    change f' Q.1 ∈ Finset.univ.sup p
    rw [heval]
    let R := shift Q.1
    have hR : R ∈ restrictSupport K1_13.Geom source := hshift _ (hsub Q.2)
    have expand := congrArg f R.as_sum
    rw [map_sum] at expand
    rw [expand]
    refine Submodule.sum_mem _ fun e he => ?_
    rcases hcol e (hR he) (R.coeff e) with hzero | ⟨i, hi⟩
    · rw [hzero]; exact Submodule.zero_mem _
    · exact (Finset.le_sup (f := p) (Finset.mem_univ i)) hi
  exact (Submodule.finrank_mono cover).trans
    ((K1_13_2.finrank_finset_sup_le p _).trans (Finset.sum_le_sum fun i _ => hbound i))

/-- Master node-rank theorem for any subspace of the untapered 5-jet box `(B, J, T)`. -/
theorem subspace_node_rank_le_5 (m B J T : ℕ) (hm : 0 < m) (a_cut : ℕ → ℕ)
    (sub : Submodule K1_13.Geom SourcePoly5) (hsub : sub ≤ boxSpace5 B J T) (x y : K1_13.Geom) :
    24 * (Module.finrank K1_13.Geom
      (LinearMap.range ((localConstraintAt m x y).domRestrict sub)) : ℤ) ≤
      ∑ s ∈ Finset.range (B + 1), rowSum24 m J T (min s J) s (a_cut s) := by
  let Idx := Fin (B + 1) × Fin (m + J)
  let ranges : Idx → Submodule K1_13.Geom Local5 :=
    fun i => LinearMap.range (originBlock5 m B J T i.1.val i.2.val)
  have (i : Idx) : Module.Finite K1_13.Geom (ranges i) := by dsimp only [ranges]; infer_instance
  let budget : Idx → ℕ := fun i =>
    (min (oldCount5 (min i.1.val J) (max 0 ((J : ℤ) - i.2.val))
            (min (J : ℤ) ((m : ℤ) - 1 + J - i.2.val)) T)
         (targetCount5 (min i.1.val J) (max 0 ((J : ℤ) - i.2.val))
            ((m : ℤ) - i.1.val + J - i.2.val))).toNat
  have hbudget (i : Idx) : Module.finrank K1_13.Geom (ranges i) ≤ budget i := by
    have h := origin_block_rank_5 m B J T i.1.val i.2.val
    dsimp only [ranges, budget]
    omega
  have hcov := finrank_of_column_cover5 {e | BoxEligible5 B J T e} sub hsub
    (localConstraintAt m 0 0) (localConstraintAt m x y) (globalPointTranslation x y)
    (fun Q hQ => translate_box5 B J T x y Q hQ)
    (fun Q => localConstraintAt_eq_zero_globalPointTranslation x y Q)
    ranges budget (by
      intro e he c
      by_cases hx : e none < m
      · let grade := e.weight (jetDegreeWeight (d := 4))
        let idx := e.weight (jetDerivativeWeight (d := 4))
        have hb : grade ≤ B := he.1
        have hj : idx ≤ J := he.2.1
        let i : Idx := (⟨grade, by omega⟩, ⟨e none + (J - idx), by omega⟩)
        have hi : e ∈ blockExponents5 m B J T i.1.val i.2.val := by
          refine ⟨he, hx, rfl, ?_⟩
          change (e none : ℤ) - idx = ((e none + (J - idx) : ℕ) : ℤ) - J
          omega
        have hmem : monomial e c ∈ BlockSpace5 m B J T i.1.val i.2.val :=
          (monomial_mem_restrictSupport K1_13.Geom).mpr (Or.inl hi)
        exact Or.inr ⟨i, ⟨⟨_, hmem⟩, rfl⟩⟩
      · exact Or.inl (high_monomial_vanishes5 m e c (Nat.le_of_not_gt hx))) hbudget
  have hsum_cast : (∑ i : Idx, (budget i : ℤ)) ≤
      ∑ s ∈ Finset.range (B + 1), ∑ a ∈ Finset.range (m + J - s),
        min (oldCount5 (min s J) (max 0 ((J : ℤ) - a)) (min (J : ℤ) ((m : ℤ) - 1 + J - a)) T)
          (targetCount5 (min s J) (max 0 ((J : ℤ) - a)) ((m : ℤ) - s + J - a)) := by
    rw [Fintype.sum_prod_type]
    dsimp only [budget]
    rw [Fin.sum_univ_eq_sum_range (fun s => ∑ y : Fin (m + J),
      ((min (oldCount5 (min s J) (max 0 ((J : ℤ) - y.val))
          (min (J : ℤ) ((m : ℤ) - 1 + J - y.val)) T)
        (targetCount5 (min s J) (max 0 ((J : ℤ) - y.val)) ((m : ℤ) - s + J - y.val))).toNat : ℤ)) (B + 1)]
    apply Finset.sum_le_sum
    intro s _
    rw [Fin.sum_univ_eq_sum_range (fun a => ((min (oldCount5 (min s J) (max 0 ((J : ℤ) - a))
        (min (J : ℤ) ((m : ℤ) - 1 + J - a)) T)
      (targetCount5 (min s J) (max 0 ((J : ℤ) - a)) ((m : ℤ) - s + J - a))).toNat : ℤ)) (m + J)]
    have hle : m + J - s ≤ m + J := Nat.sub_le _ _
    rw [← Finset.sum_range_add_sum_Ico _ hle]
    have htail : ∑ a ∈ Finset.Ico (m + J - s) (m + J),
        ((min (oldCount5 (min s J) (max 0 ((J : ℤ) - a)) (min (J : ℤ) ((m : ℤ) - 1 + J - a)) T)
          (targetCount5 (min s J) (max 0 ((J : ℤ) - a)) ((m : ℤ) - s + J - a))).toNat : ℤ) = 0 := by
      apply Finset.sum_eq_zero
      intro a ha
      have ha' := Finset.mem_Ico.mp ha
      have hord : (m : ℤ) - s + J - a ≤ 0 := by omega
      have ht : targetCount5 (min s J) (max 0 ((J : ℤ) - a)) ((m : ℤ) - s + J - a) = 0 := by
        unfold targetCount5
        have hcond : (((min s J : ℕ) : ℤ) < 0 || (m : ℤ) - s + J - a ≤ 0) = true := by simp [hord]
        rw [if_pos (by simpa using hcond)]
      rw [ht]
      have hmin : min (oldCount5 (min s J) (max 0 ((J : ℤ) - a)) (min (J : ℤ) ((m : ℤ) - 1 + J - a)) T) 0 ≤ 0 :=
        min_le_right _ _
      omega
    rw [htail, add_zero]
    apply Finset.sum_le_sum
    intro a _
    have hnn1 : 0 ≤ oldCount5 (min s J) (max 0 ((J : ℤ) - a)) (min (J : ℤ) ((m : ℤ) - 1 + J - a)) T := by
      have := oldColumns5_card (activeFlag5 m J T s a)
      dsimp only [activeFlag5] at this
      omega
    have hnn2 : 0 ≤ targetCount5 (min s J) (max 0 ((J : ℤ) - a)) ((m : ℤ) - s + J - a) := by
      have := targetColumns5_card (activeFlag5 m J T s a)
      dsimp only [activeFlag5] at this
      omega
    exact le_of_eq (Int.toNat_of_nonneg (le_min hnn1 hnn2))
  calc
    24 * (Module.finrank K1_13.Geom
        (LinearMap.range ((localConstraintAt m x y).domRestrict sub)) : ℤ)
      ≤ 24 * (∑ i : Idx, (budget i : ℤ)) := by
        have hcast : (Module.finrank K1_13.Geom
            (LinearMap.range ((localConstraintAt m x y).domRestrict sub)) : ℤ) ≤
            ∑ i : Idx, (budget i : ℤ) := by
          exact_mod_cast hcov
        linarith
    _ ≤ 24 * ∑ s ∈ Finset.range (B + 1), ∑ a ∈ Finset.range (m + J - s),
          min (oldCount5 (min s J) (max 0 ((J : ℤ) - a)) (min (J : ℤ) ((m : ℤ) - 1 + J - a)) T)
            (targetCount5 (min s J) (max 0 ((J : ℤ) - a)) ((m : ℤ) - s + J - a)) := by
        linarith
    _ = ∑ s ∈ Finset.range (B + 1), 24 * ∑ a ∈ Finset.range (m + J - s),
          min (oldCount5 (min s J) (max 0 ((J : ℤ) - a)) (min (J : ℤ) ((m : ℤ) - 1 + J - a)) T)
            (targetCount5 (min s J) (max 0 ((J : ℤ) - a)) ((m : ℤ) - s + J - a)) := by
        rw [Finset.mul_sum]
    _ ≤ ∑ s ∈ Finset.range (B + 1), rowSum24 m J T (min s J) s (a_cut s) :=
        Finset.sum_le_sum fun s _ => rowSum24_ge m J T s (a_cut s) hm

theorem node_rank_le_5 (m B J T : ℕ) (hm : 0 < m) (a_cut : ℕ → ℕ) (x y : K1_13.Geom) :
    24 * (Module.finrank K1_13.Geom
      (LinearMap.range ((localConstraintAt m x y).domRestrict (boxSpace5 B J T))) : ℤ) ≤
      ∑ s ∈ Finset.range (B + 1), rowSum24 m J T (min s J) s (a_cut s) :=
  subspace_node_rank_le_5 m B J T hm a_cut (boxSpace5 B J T) le_rfl x y

/-! ### Exact `Box5` Moments (`layerCard5`, `layerIdx24`) & Euler Space Dimension Lower Bound -/

/-- Exact number of 5-jet monomials of degree `s`, index `≤ J`, and `e 4 ≤ T`. -/
def layerCard5 (s J T : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (min s T + 1), cumulative (s - k : ℤ) (J - 4 * k : ℤ)

/-- Exact `24 * ∑ e.weight oldWeight5` over 5-jet monomials of degree `s`, index `≤ J`, `e 4 ≤ T`. -/
def layerIdx24 (s J T : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (min s T + 1),
    if J < 4 * k then 0
    else 24 * (J : ℤ) * cumulative (s - k : ℤ) (J - 4 * k : ℤ) -
      TaperMoments.cumPrefix (s - k) (J - 4 * k)

def layerColumns5 (s J T : ℕ) : Finset JetExp5 :=
  oldColumns5 ⟨(s : ℤ), 0, (J : ℤ), (T : ℤ), 0⟩

theorem mem_layerColumns5 (s J T : ℕ) (e : JetExp5) :
    e ∈ layerColumns5 s J T ↔
      e.weight gradeWeight5 = s ∧ e.weight oldWeight5 ≤ J ∧ e 4 ≤ T := by
  rw [layerColumns5, mem_oldColumns5]
  dsimp only [oldExponents5, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h1, _, h3, h4⟩; exact ⟨by omega, by omega, by omega⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨by omega, by omega, by omega, by omega⟩

theorem layerColumns5_card (s J T : ℕ) :
    ((layerColumns5 s J T).card : ℤ) = layerCard5 s J T := by
  rw [layerColumns5, oldColumns5_card]
  unfold oldCount5 layerCard5
  have hcond : ¬ (((s : ℤ) < 0 || (J : ℤ) < 0 || (T : ℤ) < 0) = true) := by simp
  rw [if_neg hcond]
  have hk : ((min (s : ℤ) (T : ℤ)) + 1).toNat = min s T + 1 := by omega
  rw [hk]
  apply Finset.sum_congr rfl
  intro k _
  have hmin : min (J : ℤ) (0 - 1) - 4 * (k : ℤ) < 0 := by omega
  rw [cumulative_of_neg hmin, sub_zero]

private theorem sum_oldWeight4_cum (d M : ℕ) :
    24 * (∑ u ∈ K1_13_2_2.cumulativeColumns (d : ℤ) (M : ℤ),
      (u.weight K1_13_2_2.oldWeight : ℤ)) =
      24 * (M : ℤ) * cumulative (d : ℤ) (M : ℤ) - TaperMoments.cumPrefix d M := by
  induction M with
  | zero =>
    have hpref0 : TaperMoments.cumPrefix d 0 = 0 := by
      rw [← TaperMoments.cumulative_prefix d 0]; simp
    have hz : ∑ u ∈ K1_13_2_2.cumulativeColumns (d : ℤ) 0,
        (u.weight K1_13_2_2.oldWeight : ℤ) = 0 := by
      apply Finset.sum_eq_zero
      intro u hu
      rw [K1_13_2_2.mem_cumulativeColumns, K1_13_2_2.cumulativeExponents, Set.mem_ofPred_eq] at hu
      have : u.weight K1_13_2_2.oldWeight = 0 := by omega
      simp [this]
    simp [hz, hpref0]
  | succ M ih =>
    have hsub : K1_13_2_2.cumulativeColumns (d : ℤ) (M : ℤ) ⊆
        K1_13_2_2.cumulativeColumns (d : ℤ) ((M + 1 : ℕ) : ℤ) := by
      intro u hu
      rw [K1_13_2_2.mem_cumulativeColumns, K1_13_2_2.cumulativeExponents, Set.mem_ofPred_eq] at hu ⊢
      exact ⟨hu.1, hu.2.trans (by omega)⟩
    have hdiff : ∑ u ∈ K1_13_2_2.cumulativeColumns (d : ℤ) ((M + 1 : ℕ) : ℤ),
        (u.weight K1_13_2_2.oldWeight : ℤ) =
        (∑ u ∈ K1_13_2_2.cumulativeColumns (d : ℤ) (M : ℤ), (u.weight K1_13_2_2.oldWeight : ℤ)) +
        (∑ u ∈ K1_13_2_2.cumulativeColumns (d : ℤ) ((M + 1 : ℕ) : ℤ) \
            K1_13_2_2.cumulativeColumns (d : ℤ) (M : ℤ),
          (u.weight K1_13_2_2.oldWeight : ℤ)) :=
      (Finset.sum_sdiff hsub).symm.trans (add_comm _ _)
    have hconst : ∑ u ∈ K1_13_2_2.cumulativeColumns (d : ℤ) ((M + 1 : ℕ) : ℤ) \
          K1_13_2_2.cumulativeColumns (d : ℤ) (M : ℤ),
        (u.weight K1_13_2_2.oldWeight : ℤ) =
        ((M + 1 : ℕ) : ℤ) * (cumulative (d : ℤ) ((M + 1 : ℕ) : ℤ) - cumulative (d : ℤ) (M : ℤ)) := by
      have heq : ∀ u ∈ K1_13_2_2.cumulativeColumns (d : ℤ) ((M + 1 : ℕ) : ℤ) \
            K1_13_2_2.cumulativeColumns (d : ℤ) (M : ℤ),
          (u.weight K1_13_2_2.oldWeight : ℤ) = ((M + 1 : ℕ) : ℤ) := by
        intro u hu
        rw [Finset.mem_sdiff, K1_13_2_2.mem_cumulativeColumns, K1_13_2_2.mem_cumulativeColumns,
          K1_13_2_2.cumulativeExponents, K1_13_2_2.cumulativeExponents,
          Set.mem_ofPred_eq, Set.mem_ofPred_eq] at hu
        omega
      rw [Finset.sum_congr rfl heq, Finset.sum_const, nsmul_eq_mul,
        Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]
      have hc := K1_13_2_2_2.proof
      have hcard_le := Finset.card_le_card hsub
      have h1 : ((K1_13_2_2.cumulativeColumns (d : ℤ) ((M + 1 : ℕ) : ℤ)).card : ℤ) =
          cumulative (d : ℤ) ((M + 1 : ℕ) : ℤ) := hc _ _
      have h2 : ((K1_13_2_2.cumulativeColumns (d : ℤ) (M : ℤ)).card : ℤ) =
          cumulative (d : ℤ) (M : ℤ) := hc _ _
      rw [Nat.cast_sub hcard_le, h1, h2]
      push_cast
      ring
    have hpref : TaperMoments.cumPrefix d (M + 1) =
        TaperMoments.cumPrefix d M + 24 * cumulative (d : ℤ) (M : ℤ) := by
      rw [← TaperMoments.cumulative_prefix d (M + 1), ← TaperMoments.cumulative_prefix d M,
        Finset.sum_range_succ, mul_add]
    rw [hdiff, mul_add, ih, hconst, hpref]
    push_cast
    ring

theorem layerColumns5_idx_sum (s J T : ℕ) :
    24 * (∑ e ∈ layerColumns5 s J T, (e.weight oldWeight5 : ℤ)) = layerIdx24 s J T := by
  classical
  let slice (k : ℕ) : Finset JetExp5 :=
    (K1_13_2_2.cumulativeColumns (s - k : ℤ) (J - 4 * k : ℤ)).image (fiber4_dropLast k)
  have hEq : layerColumns5 s J T = (Finset.range (min s T + 1)).biUnion slice := by
    ext e
    simp only [mem_layerColumns5, Finset.mem_biUnion, Finset.mem_range, slice, Finset.mem_image,
      K1_13_2_2.mem_cumulativeColumns, K1_13_2_2.cumulativeExponents, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hd, hj, ht⟩
      refine ⟨e 4, ?_, Finsupp.equivFunOnFinite.symm ![e 0, e 1, e 2, e 3], ?_, ?_⟩
      · have he4 : e 4 ≤ e.weight gradeWeight5 := by rw [weight_gradeWeight5]; omega
        omega
      · refine ⟨?_, ?_⟩ <;>
        · simp [Finsupp.weight_eq_sum, Fin.sum_univ_four, K1_13_2_2.gradeWeight, K1_13_2_2.oldWeight]
          rw [weight_gradeWeight5] at hd
          rw [weight_oldWeight5] at hj
          omega
      · ext j; fin_cases j <;> simp [fiber4_dropLast]
    · rintro ⟨k, hk, u, ⟨hd, hj⟩, rfl⟩
      obtain ⟨hg, ho, h4⟩ := dropLast_weights k u
      exact ⟨by omega, by omega, by omega⟩
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range (min s T + 1)) : Set ℕ) slice := by
    intro k₁ _ k₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro e h1 h2
    obtain ⟨u₁, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨u₂, _, heq⟩ := Finset.mem_image.mp h2
    have h41 := (dropLast_weights k₁ u₁).2.2
    have h42 := (dropLast_weights k₂ u₂).2.2
    rw [heq] at h42
    exact hne (h41.symm.trans h42)
  rw [hEq, Finset.sum_biUnion hdisj, Finset.mul_sum]
  unfold layerIdx24
  apply Finset.sum_congr rfl
  intro k hk
  have hk' := Finset.mem_range.mp hk
  rw [Finset.sum_image (fun u₁ _ u₂ _ h => fiber4_dropLast_injective k h)]
  by_cases hJ : J < 4 * k
  · rw [if_pos hJ]
    have hemp : K1_13_2_2.cumulativeColumns (s - k : ℤ) (J - 4 * k : ℤ) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro u hu
      rw [K1_13_2_2.mem_cumulativeColumns, K1_13_2_2.cumulativeExponents, Set.mem_ofPred_eq] at hu
      omega
    simp [hemp]
  · rw [if_neg hJ]
    have hdk : ((s - k : ℕ) : ℤ) = (s : ℤ) - k := by omega
    have hJk : ((J - 4 * k : ℕ) : ℤ) = (J : ℤ) - 4 * k := by omega
    have hrew : ∑ u ∈ K1_13_2_2.cumulativeColumns (s - k : ℤ) (J - 4 * k : ℤ),
        ((fiber4_dropLast k u).weight oldWeight5 : ℤ) =
        (∑ u ∈ K1_13_2_2.cumulativeColumns ((s - k : ℕ) : ℤ) ((J - 4 * k : ℕ) : ℤ),
          (u.weight K1_13_2_2.oldWeight : ℤ)) +
        4 * (k : ℤ) * cumulative ((s - k : ℕ) : ℤ) ((J - 4 * k : ℕ) : ℤ) := by
      rw [← hdk, ← hJk]
      have hterm : ∀ u ∈ K1_13_2_2.cumulativeColumns ((s - k : ℕ) : ℤ) ((J - 4 * k : ℕ) : ℤ),
          ((fiber4_dropLast k u).weight oldWeight5 : ℤ) =
            (u.weight K1_13_2_2.oldWeight : ℤ) + 4 * (k : ℤ) := by
        intro u _
        have ho := (dropLast_weights k u).2.1
        omega
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      have hc := K1_13_2_2_2.proof ((s - k : ℕ) : ℤ) ((J - 4 * k : ℕ) : ℤ)
      rw [hc]; ring
    rw [hrew, mul_add, sum_oldWeight4_cum (s - k) (J - 4 * k), hdk, hJk]
    ring

/-- The finite set of all 5-jet exponents in the untapered box `(B, J, T)`. -/
def box5SymFinset (B J T : ℕ) : Finset JetExp5 :=
  (Finset.range (B + 1)).biUnion fun s => layerColumns5 s J T

theorem mem_box5SymFinset (B J T : ℕ) (e : JetExp5) :
    e ∈ box5SymFinset B J T ↔
      e.weight gradeWeight5 ≤ B ∧ e.weight oldWeight5 ≤ J ∧ e 4 ≤ T := by
  simp only [box5SymFinset, Finset.mem_biUnion, Finset.mem_range, mem_layerColumns5]
  constructor
  · rintro ⟨s, hs, rfl, hj, ht⟩; exact ⟨by omega, hj, ht⟩
  · rintro ⟨hb, hj, ht⟩; exact ⟨e.weight gradeWeight5, by omega, rfl, hj, ht⟩

theorem box5SymFinset_card (B J T : ℕ) :
    ((box5SymFinset B J T).card : ℤ) = ∑ s ∈ Finset.range (B + 1), layerCard5 s J T := by
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range (B + 1)) : Set ℕ) (fun s => layerColumns5 s J T) := by
    intro s₁ _ s₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro e h1 h2
    rw [mem_layerColumns5] at h1 h2
    exact hne (h1.1.symm.trans h2.1)
  rw [box5SymFinset, Finset.card_biUnion hdisj, Nat.cast_sum]
  exact Finset.sum_congr rfl fun s _ => layerColumns5_card s J T

/-- Untapered Euler polynomial space: `BoxEligible5 B J T` and `differentialWeight D < m * A`. -/
def EulerEligible5 (m A D B J T : ℕ) (e : SourceExp5) : Prop :=
  BoxEligible5 B J T e ∧ e.weight (differentialWeight (d := 4) D) < m * A

def eulerSpace5 (m A D B J T : ℕ) : Submodule K1_13.Geom SourcePoly5 :=
  restrictSupport K1_13.Geom {e | EulerEligible5 m A D B J T e}

theorem eulerSpace5_le_boxSpace5 (m A D B J T : ℕ) :
    eulerSpace5 m A D B J T ≤ boxSpace5 B J T :=
  fun _ hQ e he => (hQ he).1

theorem eulerExponents5_finite (m A D B J T : ℕ) (hD : 5 ≤ D) :
    {e | EulerEligible5 m A D B J T e}.Finite := by
  have hpos : ∀ v : JetVariable 4, differentialWeight (d := 4) D v ≠ 0 := by
    intro v
    cases v with
    | none => simp [differentialWeight]
    | some j =>
      change D - j.val ≠ 0
      have hj := j.isLt
      omega
  refine (Finsupp.finite_of_nat_weight_le (differentialWeight (d := 4) D) hpos (m * A)).subset ?_
  intro _e he
  exact Nat.le_of_lt he.2

theorem eulerSpace5_finite (m A D B J T : ℕ) (hD : 5 ≤ D) :
    Module.Finite K1_13.Geom (eulerSpace5 m A D B J T) :=
  restrictSupport_finite (eulerExponents5_finite m A D B J T hD)

theorem atJet_unflatten5 (Q : SourcePoly5) (S : Polynomial K1_13.Geom) :
    K1_13.atJet (MvPolynomial.optionEquivRight K1_13.Geom (Fin 5) Q) S =
      differentialSpecialization Q S := by
  let x : Option (Fin 5) → Polynomial K1_13.Geom := fun
    | none => Polynomial.X
    | some i => K1_13.jet S i
  have h := MvPolynomial.aeval_map_optionEquivRight (R := K1_13.Geom) x Q
  have hx : x none = Polynomial.X := rfl
  have hj : (fun j => x (some j)) = K1_13.jet S := rfl
  rw [hx, hj, Polynomial.aeval_X_left] at h
  rw [show (AlgHom.id K1_13.Geom (Polynomial K1_13.Geom)).toRingHom =
      RingHom.id (Polynomial K1_13.Geom) from rfl, MvPolynomial.map_id] at h
  rw [MvPolynomial.aeval_eq_eval] at h
  unfold K1_13.atJet differentialSpecialization
  refine h.trans (AlgHom.congr_fun ?_ Q)
  apply MvPolynomial.algHom_ext
  intro v
  rw [differentialSpecializationHom, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
  cases v <;> rfl

theorem differentialWeight5_add_idx {D : ℕ} (hD : 4 ≤ D) (e : SourceExp5) :
    e.weight (differentialWeight (d := 4) D) + e.weight (jetDerivativeWeight (d := 4)) =
      e none + D * e.weight (jetDegreeWeight (d := 4)) := by
  have hdw : differentialWeight (d := 4) D = fun v => v.elim 1 (fun i => D - i.val) := by
    ext v; cases v <;> simp [differentialWeight]
  rw [hdw]
  simp only [Finsupp.weight_eq_sum, Fintype.sum_option,
    jetDerivativeWeight, jetDegreeWeight, Option.elim_none, Option.elim_some]
  rw [Fin.sum_univ_five, Fin.sum_univ_five, Fin.sum_univ_five]
  simp only [smul_eq_mul, mul_one, mul_zero, zero_add, Fin.val_zero, Fin.val_one, Fin.val_two]
  have h3 : (3 : Fin 5).val = 3 := rfl
  have h4 : (4 : Fin 5).val = 4 := rfl
  rw [h3, h4, Nat.sub_zero]
  have h1 : 1 ≤ D := by omega
  have h2 : 2 ≤ D := by omega
  have h3' : 3 ≤ D := by omega
  zify [h1, h2, h3', hD]
  ring

/-- Exact lower bound on `24 * finrank (eulerSpace5 m A D B J T)` (handles `B * D > m * A` via `max 0`). -/
theorem finrank_eulerSpace5_ge (m A D B J T : ℕ) (hD : 4 ≤ D) :
    ∑ s ∈ Finset.range (B + 1),
      (24 * ((m * A : ℤ) - D * s) * layerCard5 s J T + layerIdx24 s J T) ≤
      24 * (Module.finrank K1_13.Geom (eulerSpace5 m A D B J T) : ℤ) := by
  classical
  let lift (u : JetExp5) (x : ℕ) : SourceExp5 :=
    Finsupp.single none x + u.mapDomain some
  have hlift_apply (u : JetExp5) (x : ℕ) :
      lift u x none = x ∧ ∀ j : Fin 5, lift u x (some j) = u j := by
    constructor
    · simp [lift, Finsupp.mapDomain_of_notMem_range]
    · intro j
      simp only [lift, Finsupp.add_apply, Finsupp.single_apply, reduceCtorEq, ↓reduceIte, zero_add]
      rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
      simp [Finsupp.single_apply]
  have hlift_inj {u₁ u₂ : JetExp5} {x₁ x₂ : ℕ} (h : lift u₁ x₁ = lift u₂ x₂) :
      u₁ = u₂ ∧ x₁ = x₂ := by
    have hx := (hlift_apply u₁ x₁).1.symm.trans ((congrArg (fun f => f none) h).trans (hlift_apply u₂ x₂).1)
    have hu : u₁ = u₂ := by
      ext j
      exact (hlift_apply u₁ x₁).2 j |>.symm.trans
        ((congrArg (fun f => f (some j)) h).trans ((hlift_apply u₂ x₂).2 j))
    exact ⟨hu, hx⟩
  let xCap (u : JetExp5) : ℕ :=
    ((m * A : ℤ) + (u.weight oldWeight5 : ℤ) - (D : ℤ) * (u.weight gradeWeight5 : ℤ)).toNat
  let eulerFinset : Finset SourceExp5 :=
    (box5SymFinset B J T).biUnion fun u => (Finset.range (xCap u)).image (lift u)
  have hsub : (eulerFinset : Set SourceExp5) = {e | EulerEligible5 m A D B J T e} := by
    ext e
    simp only [Finset.mem_coe, eulerFinset, Finset.mem_biUnion, Finset.mem_image,
      Finset.mem_range, mem_box5SymFinset, Set.mem_ofPred_eq, EulerEligible5, BoxEligible5]
    constructor
    · rintro ⟨u, ⟨hb, hj, ht⟩, x, hx, rfl⟩
      have ha := hlift_apply u x
      have hdeg : (lift u x).weight (jetDegreeWeight (d := 4)) = u.weight gradeWeight5 := by
        rw [source_jetDegree5, weight_gradeWeight5]
        simp [ha.2]
      have hidx : (lift u x).weight (jetDerivativeWeight (d := 4)) = u.weight oldWeight5 := by
        rw [source_jetDerivative5, weight_oldWeight5]
        simp [ha.2]
      have hdw := differentialWeight5_add_idx hD (lift u x)
      rw [ha.1, hdeg, hidx] at hdw
      refine ⟨⟨by omega, by omega, by rw [ha.2 4]; exact ht⟩, ?_⟩
      dsimp only [xCap] at hx
      omega
    · rintro ⟨⟨hb, hj, ht⟩, hdw_lt⟩
      let u : JetExp5 := Finsupp.equivFunOnFinite.symm ![e (some 0), e (some 1), e (some 2), e (some 3), e (some 4)]
      have hu_val : ∀ j : Fin 5, u j = e (some j) := by
        intro j; fin_cases j <;> simp [u]
      have hdeg : u.weight gradeWeight5 = e.weight (jetDegreeWeight (d := 4)) := by
        rw [weight_gradeWeight5, source_jetDegree5]; simp [hu_val]
      have hidx : u.weight oldWeight5 = e.weight (jetDerivativeWeight (d := 4)) := by
        rw [weight_oldWeight5, source_jetDerivative5]; simp [hu_val]
      have hdw := differentialWeight5_add_idx hD e
      rw [← hdeg, ← hidx] at hdw
      refine ⟨u, ⟨by omega, by omega, by rw [hu_val 4]; exact ht⟩, e none, ?_, ?_⟩
      · dsimp only [xCap]; omega
      · ext v
        cases v with
        | none => exact (hlift_apply u (e none)).1
        | some j => exact ((hlift_apply u (e none)).2 j).trans (hu_val j)
  have hfin : {e | EulerEligible5 m A D B J T e}.Finite := by
    rw [← hsub]; exact eulerFinset.finite_toSet
  let _ : Fintype {e | EulerEligible5 m A D B J T e} := hfin.fintype
  have hfr : Module.finrank K1_13.Geom (eulerSpace5 m A D B J T) = eulerFinset.card := by
    rw [eulerSpace5, Module.finrank_eq_card_basis (MvPolynomial.basisRestrictSupport K1_13.Geom _)]
    have hcard : Fintype.card {e | EulerEligible5 m A D B J T e} =
        ({e | EulerEligible5 m A D B J T e} : Set SourceExp5).toFinset.card :=
      (Set.toFinset_card _).symm
    rw [hcard]
    congr 1
    ext e
    simp [← hsub]
  have hdisj : Set.PairwiseDisjoint (↑(box5SymFinset B J T) : Set JetExp5)
      (fun u => (Finset.range (xCap u)).image (lift u)) := by
    intro u₁ _ u₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro e h1 h2
    obtain ⟨x₁, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨x₂, _, heq⟩ := Finset.mem_image.mp h2
    exact hne (hlift_inj heq.symm).1
  have hcard_eq : (eulerFinset.card : ℤ) = ∑ u ∈ box5SymFinset B J T, (xCap u : ℤ) := by
    rw [Finset.card_biUnion hdisj, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro u _
    have hinj : Function.Injective (lift u) := fun _ _ h => (hlift_inj h).2
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
  have hdisj_s : Set.PairwiseDisjoint (↑(Finset.range (B + 1)) : Set ℕ)
      (fun s => layerColumns5 s J T) := by
    intro s₁ _ s₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro e h1 h2
    rw [mem_layerColumns5] at h1 h2
    exact hne (h1.1.symm.trans h2.1)
  rw [hfr, hcard_eq, box5SymFinset, Finset.sum_biUnion hdisj_s, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro s _
  have hle : ∑ u ∈ layerColumns5 s J T,
      ((m * A : ℤ) + (u.weight oldWeight5 : ℤ) - (D : ℤ) * (s : ℤ)) ≤
      ∑ u ∈ layerColumns5 s J T, (xCap u : ℤ) := by
    apply Finset.sum_le_sum
    intro u hu
    rw [mem_layerColumns5] at hu
    dsimp only [xCap]
    rw [hu.1]
    omega
  have hsum : 24 * ∑ u ∈ layerColumns5 s J T,
      ((m * A : ℤ) + (u.weight oldWeight5 : ℤ) - (D : ℤ) * (s : ℤ)) =
      24 * ((m * A : ℤ) - D * s) * layerCard5 s J T + layerIdx24 s J T := by
    have hsplit : ∑ u ∈ layerColumns5 s J T,
        ((m * A : ℤ) + (u.weight oldWeight5 : ℤ) - (D : ℤ) * (s : ℤ)) =
        (((m * A : ℤ) - D * s) * ((layerColumns5 s J T).card : ℤ)) +
        ∑ u ∈ layerColumns5 s J T, (u.weight oldWeight5 : ℤ) := by
      have hrew : ∀ u ∈ layerColumns5 s J T,
          ((m * A : ℤ) + (u.weight oldWeight5 : ℤ) - (D : ℤ) * (s : ℤ)) =
          ((m * A : ℤ) - D * s) + (u.weight oldWeight5 : ℤ) := fun _ _ => by ring
      rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      ring
    rw [hsplit, mul_add, layerColumns5_card, layerColumns5_idx_sum]
    ring
  linarith

/-- Immediate corollary: node rank on `eulerSpace5` is bounded by the same `rowSum24` sum. -/
theorem euler_node_rank_le_5 (m A D B J T : ℕ) (hm : 0 < m) (a_cut : ℕ → ℕ) (x y : K1_13.Geom) :
    24 * (Module.finrank K1_13.Geom
      (LinearMap.range ((localConstraintAt m x y).domRestrict (eulerSpace5 m A D B J T))) : ℤ) ≤
      ∑ s ∈ Finset.range (B + 1), rowSum24 m J T (min s J) s (a_cut s) :=
  subspace_node_rank_le_5 m B J T hm a_cut (eulerSpace5 m A D B J T)
    (eulerSpace5_le_boxSpace5 m A D B J T) x y

end

/-! ### Fast Pure-`Nat` Kernel Evaluators (Zero `Finset.sum`, Zero `Int.ediv` in `decide +kernel`!) -/

/-- Pure structural recursion sum over `[lo, lo + n)` for fast kernel reduction. -/
def fsum (f : ℕ → ℤ) (lo : ℕ) : ℕ → ℤ
  | 0 => 0
  | n + 1 => fsum f lo n + f (lo + n)

theorem fsum_eq_sum_Ico (f : ℕ → ℤ) (lo n : ℕ) :
    fsum f lo n = ∑ i ∈ Finset.Ico lo (lo + n), f i := by
  induction n with
  | zero => simp [fsum]
  | succ n ih =>
    rw [fsum, ih, ← Nat.add_assoc, Finset.sum_Ico_succ_top (Nat.le_add_right lo n)]

theorem fsum_zero_eq_sum_range (f : ℕ → ℤ) (n : ℕ) :
    fsum f 0 n = ∑ i ∈ Finset.range n, f i := by
  rw [fsum_eq_sum_Ico]
  congr 1
  ext x; simp

private def twiceDenN (n : ℕ) : ℕ :=
  let q := n / 6
  let r := n % 6
  2 + r * (r + 1) + q * (11 + r * (7 + r) + q * (21 + 6 * r + 12 * q))

private def denPrefixN (n : ℕ) : ℕ :=
  let q := n / 6
  let r := n % 6
  r * (20 + 4 * r * r) +
    q * (60 + r * (92 + r * (36 + 4 * r)) +
      q * (276 + r * (216 + 36 * r) + q * (432 + 144 * r + 216 * q)))

def fden : ℤ → ℤ
  | Int.ofNat n => Int.ofNat (twiceDenN n / 2)
  | Int.negSucc _ => 0

def fpre : ℤ → ℤ
  | Int.ofNat n => Int.ofNat (denPrefixN n)
  | Int.negSucc _ => 0

private theorem twice_pred_z (q : ℤ) : 2 * (q * (q - 1) / 2) = q * (q - 1) := by
  have h : (2 : ℤ) ∣ q * (q - 1) := by
    rcases Int.emod_two_eq_zero_or_one q with h | h
    · exact dvd_mul_of_dvd_left (by omega : (2 : ℤ) ∣ q) _
    · exact dvd_mul_of_dvd_right (by omega : (2 : ℤ) ∣ q - 1) _
  rw [mul_comm, Int.ediv_mul_cancel h]

private theorem twice_succ_z (q : ℤ) : 2 * (q * (q + 1) / 2) = q * (q + 1) := by
  have h : (2 : ℤ) ∣ q * (q + 1) := by
    rcases Int.emod_two_eq_zero_or_one q with h | h
    · exact dvd_mul_of_dvd_left (by omega : (2 : ℤ) ∣ q) _
    · exact dvd_mul_of_dvd_right (by omega : (2 : ℤ) ∣ q + 1) _
  rw [mul_comm, Int.ediv_mul_cancel h]

private theorem fden_eq (u : ℤ) : fden u = K1_13_2.denominator u := by
  rcases u with n | m
  · show ((twiceDenN n / 2 : ℕ) : ℤ) = K1_13_2.denominator (n : ℤ)
    have h2 : 2 * K1_13_2.denominator (n : ℤ) = (twiceDenN n : ℤ) := by
      have hn : ¬ (n : ℤ) < 0 := by omega
      have h1 := twice_succ_z ((n : ℤ) % 6)
      have h2' := twice_pred_z ((n : ℤ) % 6)
      have h3 := twice_pred_z ((n : ℤ) / 6)
      simp only [K1_13_2.denominator, hn, ite_false]
      unfold twiceDenN
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Int.natCast_ediv, Int.natCast_mod]
      linear_combination h1 + ((n : ℤ) / 6) * h2' + (57 + 6 * ((n : ℤ) % 6)) * h3
    omega
  · show (0 : ℤ) = K1_13_2.denominator (Int.negSucc m)
    simp [K1_13_2.denominator, Int.negSucc_lt_zero]

private theorem fpre_eq (u : ℤ) : fpre u = TaperMoments.denPrefix u := by
  rcases u with n | m
  · show ((denPrefixN n : ℕ) : ℤ) = TaperMoments.denPrefix (n : ℤ)
    have hn : ¬ (n : ℤ) < 0 := by omega
    simp only [TaperMoments.denPrefix, hn, ite_false]
    unfold denPrefixN
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Int.natCast_ediv, Int.natCast_mod]
    ring
  · show (0 : ℤ) = TaperMoments.denPrefix (Int.negSucc m)
    simp [TaperMoments.denPrefix, Int.negSucc_lt_zero]

def fcum (d u : ℤ) : ℤ :=
  if d < 0 || u < 0 then 0 else
    let v := min u (3 * d)
    fden v - fden (v - d - 1) - fden (v - d - 2) - fden (v - d - 3) +
      fden (v - 2 * d - 3) + fden (v - 2 * d - 4) + fden (v - 2 * d - 5) -
      fden (v - 3 * d - 6)

theorem fcum_eq (d u : ℤ) : fcum d u = K1_13_2.cumulative d u := by
  unfold fcum K1_13_2.cumulative
  rw [show fden = K1_13_2.denominator from funext fden_eq]

def fbase (d u : ℤ) : ℤ :=
  fpre u - fpre (u - (d + 1)) - fpre (u - (d + 2)) - fpre (u - (d + 3)) +
    fpre (u - (2 * d + 3)) + fpre (u - (2 * d + 4)) + fpre (u - (2 * d + 5)) -
    fpre (u - (3 * d + 6))

theorem fbase_eq (d u : ℤ) : fbase d u = TaperMoments.basePrefix d u := by
  unfold fbase TaperMoments.basePrefix
  rw [show fpre = TaperMoments.denPrefix from funext fpre_eq]

def fcumPrefix (d n : ℕ) : ℤ :=
  let u := min n (3 * d + 1)
  fbase d u + 24 * ((n - u : ℕ) : ℤ) * fcum d (3 * d)

theorem fcumPrefix_eq (d n : ℕ) : fcumPrefix d n = TaperMoments.cumPrefix d n := by
  unfold fcumPrefix TaperMoments.cumPrefix
  rw [show fbase = TaperMoments.basePrefix from funext₂ fbase_eq,
    show fcum = K1_13_2.cumulative from funext₂ fcum_eq]

def fsumCum3_24 (d lo hi : ℤ) : ℤ :=
  if d < 0 || hi < lo || hi < 0 then 0
  else fcumPrefix d.toNat (hi + 1).toNat - fcumPrefix d.toNat (max 0 lo).toNat

theorem fsumCum3_24_eq (d lo hi : ℤ) : fsumCum3_24 d lo hi = sumCum3_24 d lo hi := by
  unfold fsumCum3_24 sumCum3_24
  rw [show fcumPrefix = TaperMoments.cumPrefix from funext₂ fcumPrefix_eq]

/-- Fast kernel-computable version of `layerCard5`. -/
def flayerCard5 (s J T : ℕ) : ℤ :=
  fsum (fun k => fcum (s - k : ℤ) (J - 4 * k : ℤ)) 0 (min (min s T) (J / 4) + 1)

theorem flayerCard5_eq (s J T : ℕ) : flayerCard5 s J T = layerCard5 s J T := by
  unfold flayerCard5 layerCard5
  rw [fsum_zero_eq_sum_range]
  simp only [fcum_eq]
  have hle : min (min s T) (J / 4) + 1 ≤ min s T + 1 := Nat.add_le_add_right (Nat.min_le_left _ _) 1
  rw [← Finset.sum_range_add_sum_Ico _ hle]
  have htail : ∑ k ∈ Finset.Ico (min (min s T) (J / 4) + 1) (min s T + 1),
      K1_13_2.cumulative (s - k : ℤ) (J - 4 * k : ℤ) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    have hk' := Finset.mem_Ico.mp hk
    have hneg : (J : ℤ) - 4 * k < 0 := by omega
    exact cumulative_of_neg hneg
  rw [htail, add_zero]

/-- Fast kernel-computable version of `layerIdx24`. -/
def flayerIdx24 (s J T : ℕ) : ℤ :=
  fsum (fun k =>
    24 * (J : ℤ) * fcum (s - k : ℤ) (J - 4 * k : ℤ) - fcumPrefix (s - k) (J - 4 * k))
    0 (min (min s T) (J / 4) + 1)

theorem flayerIdx24_eq (s J T : ℕ) : flayerIdx24 s J T = layerIdx24 s J T := by
  unfold flayerIdx24 layerIdx24
  rw [fsum_zero_eq_sum_range]
  have hle : min (min s T) (J / 4) + 1 ≤ min s T + 1 := Nat.add_le_add_right (Nat.min_le_left _ _) 1
  rw [← Finset.sum_range_add_sum_Ico _ hle]
  have hhead : ∑ k ∈ Finset.range (min (min s T) (J / 4) + 1),
      (24 * (J : ℤ) * fcum (s - k : ℤ) (J - 4 * k : ℤ) - fcumPrefix (s - k) (J - 4 * k)) =
      ∑ k ∈ Finset.range (min (min s T) (J / 4) + 1),
        if J < 4 * k then 0
        else 24 * (J : ℤ) * K1_13_2.cumulative (s - k : ℤ) (J - 4 * k : ℤ) -
          TaperMoments.cumPrefix (s - k) (J - 4 * k) := by
    apply Finset.sum_congr rfl
    intro k hk
    have hk' := Finset.mem_range.mp hk
    have hnot : ¬ J < 4 * k := by omega
    rw [if_neg hnot, fcum_eq, fcumPrefix_eq]
  have htail : ∑ k ∈ Finset.Ico (min (min s T) (J / 4) + 1) (min s T + 1),
      (if J < 4 * k then 0
        else 24 * (J : ℤ) * K1_13_2.cumulative (s - k : ℤ) (J - 4 * k : ℤ) -
          TaperMoments.cumPrefix (s - k) (J - 4 * k)) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    have hk' := Finset.mem_Ico.mp hk
    have hlt : J < 4 * k := by omega
    rw [if_pos hlt]
  rw [hhead, htail, add_zero]

/-- Plateau constancy: for `s ≥ J` (and `T ≤ J`), `layerCard5 s J T` is independent of `s`. -/
theorem layerCard5_plateau {s J T : ℕ} (hs : J ≤ s) :
    layerCard5 s J T = layerCard5 J J T := by
  rw [← flayerCard5_eq, ← flayerCard5_eq]
  unfold flayerCard5
  have hmin : min (min s T) (J / 4) = min (min J T) (J / 4) := by omega
  rw [hmin, fsum_zero_eq_sum_range, fsum_zero_eq_sum_range]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' := Finset.mem_range.mp hk
  simp only [fcum]
  have h1 : ¬ ((s : ℤ) - k < 0 || (J : ℤ) - 4 * k < 0) = true := by simp; omega
  have h2 : ¬ ((J : ℤ) - k < 0 || (J : ℤ) - 4 * k < 0) = true := by simp; omega
  rw [if_neg h1, if_neg h2]
  have hv1 : min ((J : ℤ) - 4 * k) (3 * ((s : ℤ) - k)) = (J : ℤ) - 4 * k := by omega
  have hv2 : min ((J : ℤ) - 4 * k) (3 * ((J : ℤ) - k)) = (J : ℤ) - 4 * k := by omega
  rw [hv1, hv2]
  have hneg (z : ℤ) (hz : z < 0) : fden z = 0 := by
    rcases z with n | m
    · exact absurd hz (not_lt.mpr (Int.natCast_nonneg n))
    · rfl
  simp only [
    hneg _ (by omega : (J : ℤ) - 4 * k - ((s : ℤ) - k) - 1 < 0),
    hneg _ (by omega : (J : ℤ) - 4 * k - ((s : ℤ) - k) - 2 < 0),
    hneg _ (by omega : (J : ℤ) - 4 * k - ((s : ℤ) - k) - 3 < 0),
    hneg _ (by omega : (J : ℤ) - 4 * k - 2 * ((s : ℤ) - k) - 3 < 0),
    hneg _ (by omega : (J : ℤ) - 4 * k - 2 * ((s : ℤ) - k) - 4 < 0),
    hneg _ (by omega : (J : ℤ) - 4 * k - 2 * ((s : ℤ) - k) - 5 < 0),
    hneg _ (by omega : (J : ℤ) - 4 * k - 3 * ((s : ℤ) - k) - 6 < 0),
    hneg _ (by omega : (J : ℤ) - 4 * k - ((J : ℤ) - k) - 1 < 0),
    hneg _ (by omega : (J : ℤ) - 4 * k - ((J : ℤ) - k) - 2 < 0),
    hneg _ (by omega : (J : ℤ) - 4 * k - ((J : ℤ) - k) - 3 < 0),
    hneg _ (by omega : (J : ℤ) - 4 * k - 2 * ((J : ℤ) - k) - 3 < 0),
    hneg _ (by omega : (J : ℤ) - 4 * k - 2 * ((J : ℤ) - k) - 4 < 0),
    hneg _ (by omega : (J : ℤ) - 4 * k - 2 * ((J : ℤ) - k) - 5 < 0),
    hneg _ (by omega : (J : ℤ) - 4 * k - 3 * ((J : ℤ) - k) - 6 < 0)]

/-- Plateau constancy: for `s ≥ J`, `layerIdx24 s J T` is independent of `s`. -/
theorem layerIdx24_plateau {s J T : ℕ} (hs : J ≤ s) :
    layerIdx24 s J T = layerIdx24 J J T := by
  rw [← flayerIdx24_eq, ← flayerIdx24_eq]
  unfold flayerIdx24
  have hmin : min (min s T) (J / 4) = min (min J T) (J / 4) := by omega
  rw [hmin, fsum_zero_eq_sum_range, fsum_zero_eq_sum_range]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' := Finset.mem_range.mp hk
  have hneg_d (z : ℤ) (hz : z < 0) : fden z = 0 := by
    rcases z with n | m
    · exact absurd hz (not_lt.mpr (Int.natCast_nonneg n))
    · rfl
  have hneg_p (z : ℤ) (hz : z < 0) : fpre z = 0 := by
    rcases z with n | m
    · exact absurd hz (not_lt.mpr (Int.natCast_nonneg n))
    · rfl
  have hcum_eq : fcum (s - k : ℤ) (J - 4 * k : ℤ) = fcum (J - k : ℤ) (J - 4 * k : ℤ) := by
    simp only [fcum]
    have h1 : ¬ ((s : ℤ) - k < 0 || (J : ℤ) - 4 * k < 0) = true := by simp; omega
    have h2 : ¬ ((J : ℤ) - k < 0 || (J : ℤ) - 4 * k < 0) = true := by simp; omega
    rw [if_neg h1, if_neg h2]
    have hv1 : min ((J : ℤ) - 4 * k) (3 * ((s : ℤ) - k)) = (J : ℤ) - 4 * k := by omega
    have hv2 : min ((J : ℤ) - 4 * k) (3 * ((J : ℤ) - k)) = (J : ℤ) - 4 * k := by omega
    rw [hv1, hv2]
    simp only [
      hneg_d _ (by omega : (J : ℤ) - 4 * k - ((s : ℤ) - k) - 1 < 0),
      hneg_d _ (by omega : (J : ℤ) - 4 * k - ((s : ℤ) - k) - 2 < 0),
      hneg_d _ (by omega : (J : ℤ) - 4 * k - ((s : ℤ) - k) - 3 < 0),
      hneg_d _ (by omega : (J : ℤ) - 4 * k - 2 * ((s : ℤ) - k) - 3 < 0),
      hneg_d _ (by omega : (J : ℤ) - 4 * k - 2 * ((s : ℤ) - k) - 4 < 0),
      hneg_d _ (by omega : (J : ℤ) - 4 * k - 2 * ((s : ℤ) - k) - 5 < 0),
      hneg_d _ (by omega : (J : ℤ) - 4 * k - 3 * ((s : ℤ) - k) - 6 < 0),
      hneg_d _ (by omega : (J : ℤ) - 4 * k - ((J : ℤ) - k) - 1 < 0),
      hneg_d _ (by omega : (J : ℤ) - 4 * k - ((J : ℤ) - k) - 2 < 0),
      hneg_d _ (by omega : (J : ℤ) - 4 * k - ((J : ℤ) - k) - 3 < 0),
      hneg_d _ (by omega : (J : ℤ) - 4 * k - 2 * ((J : ℤ) - k) - 3 < 0),
      hneg_d _ (by omega : (J : ℤ) - 4 * k - 2 * ((J : ℤ) - k) - 4 < 0),
      hneg_d _ (by omega : (J : ℤ) - 4 * k - 2 * ((J : ℤ) - k) - 5 < 0),
      hneg_d _ (by omega : (J : ℤ) - 4 * k - 3 * ((J : ℤ) - k) - 6 < 0)]
  have hpre_eq : fcumPrefix (s - k) (J - 4 * k) = fcumPrefix (J - k) (J - 4 * k) := by
    unfold fcumPrefix fbase
    dsimp only
    have hu1 : min (J - 4 * k) (3 * (s - k) + 1) = J - 4 * k := by omega
    have hu2 : min (J - 4 * k) (3 * (J - k) + 1) = J - 4 * k := by omega
    simp only [hu1, hu2, Nat.sub_self, Nat.cast_zero, mul_zero, zero_mul, add_zero]
    simp only [
      hneg_p _ (by omega : ((J - 4 * k : ℕ) : ℤ) - (((s - k : ℕ) : ℤ) + 1) < 0),
      hneg_p _ (by omega : ((J - 4 * k : ℕ) : ℤ) - (((s - k : ℕ) : ℤ) + 2) < 0),
      hneg_p _ (by omega : ((J - 4 * k : ℕ) : ℤ) - (((s - k : ℕ) : ℤ) + 3) < 0),
      hneg_p _ (by omega : ((J - 4 * k : ℕ) : ℤ) - (2 * ((s - k : ℕ) : ℤ) + 3) < 0),
      hneg_p _ (by omega : ((J - 4 * k : ℕ) : ℤ) - (2 * ((s - k : ℕ) : ℤ) + 4) < 0),
      hneg_p _ (by omega : ((J - 4 * k : ℕ) : ℤ) - (2 * ((s - k : ℕ) : ℤ) + 5) < 0),
      hneg_p _ (by omega : ((J - 4 * k : ℕ) : ℤ) - (3 * ((s - k : ℕ) : ℤ) + 6) < 0),
      hneg_p _ (by omega : ((J - 4 * k : ℕ) : ℤ) - (((J - k : ℕ) : ℤ) + 1) < 0),
      hneg_p _ (by omega : ((J - 4 * k : ℕ) : ℤ) - (((J - k : ℕ) : ℤ) + 2) < 0),
      hneg_p _ (by omega : ((J - 4 * k : ℕ) : ℤ) - (((J - k : ℕ) : ℤ) + 3) < 0),
      hneg_p _ (by omega : ((J - 4 * k : ℕ) : ℤ) - (2 * ((J - k : ℕ) : ℤ) + 3) < 0),
      hneg_p _ (by omega : ((J - 4 * k : ℕ) : ℤ) - (2 * ((J - k : ℕ) : ℤ) + 4) < 0),
      hneg_p _ (by omega : ((J - 4 * k : ℕ) : ℤ) - (2 * ((J - k : ℕ) : ℤ) + 5) < 0),
      hneg_p _ (by omega : ((J - 4 * k : ℕ) : ℤ) - (3 * ((J - k : ℕ) : ℤ) + 6) < 0)]
  rw [hcum_eq, hpre_eq]

/-- Fast pure-`Nat`-backed kernel version of `rowSum24` (zero `Finset.sum`, truncated `part2b`). -/
def frowSum24 (m J T d s a_cut : ℕ) : ℤ :=
  let a_end := m + J - s
  if a_end = 0 then 0
  else
    let ac := min a_cut a_end
    let part1 := fsum (fun k =>
      24 * (min ac m : ℤ) * fcum (d - k : ℤ) (J - 4 * k : ℤ) +
        (if m < ac then
          fsumCum3_24 (d - k : ℤ) ((m : ℤ) - 1 + J - (ac - 1 : ℕ) - 4 * k) ((J : ℤ) - 1 - 4 * k)
        else 0) -
        (if 0 < min ac J then
          fsumCum3_24 (d - k : ℤ) ((J : ℤ) - (min ac J : ℕ) - 4 * k) ((J : ℤ) - 1 - 4 * k)
        else 0)) 0 (min (min d T) (J / 4) + 1)
    let a_mid := min a_end J
    let part2a :=
      if ac < a_mid then
        let bal : ℤ := (m : ℤ) - s - 1 + d
        if bal < 0 then 0
        else fsum (fun k =>
          fsumCum3_24 (d - k : ℤ) ((m : ℤ) - s + J - 1 - 4 * k - (a_mid - 1 : ℕ))
            ((m : ℤ) - s + J - 1 - 4 * k - ac) -
          fsumCum3_24 (d - k : ℤ) ((J : ℤ) - (a_mid - 1 : ℕ) + k - d - 1)
            ((J : ℤ) - ac + k - d - 1)) 0 ((min (d : ℤ) (bal / 5)) + 1).toNat
      else 0
    let a_st2 := max ac J
    let part2b :=
      if a_st2 < a_end then
        fsum (fun k =>
          fsumCum3_24 (d - k : ℤ) 0 ((m : ℤ) - s + J - 1 - 4 * k - a_st2))
          0 (min (d + 1) ((a_end - a_st2) / 4 + 1))
      else 0
    part1 + part2a + part2b

private theorem sumCum3_24_of_neg {d lo hi : ℤ} (hhi : hi < 0) :
    sumCum3_24 d lo hi = 0 := by
  unfold sumCum3_24
  simp [hhi]

theorem frowSum24_eq (m J T d s a_cut : ℕ) :
    frowSum24 m J T d s a_cut = rowSum24 m J T d s a_cut := by
  unfold frowSum24 rowSum24
  dsimp only
  by_cases hend : m + J - s = 0
  · rw [if_pos hend, if_pos hend]
  · rw [if_neg hend, if_neg hend]
    congr 1
    · congr 1
      · -- part1
        rw [fsum_zero_eq_sum_range]
        simp only [fcum_eq, fsumCum3_24_eq]
        have hle : min (min d T) (J / 4) + 1 ≤ min d T + 1 :=
          Nat.add_le_add_right (Nat.min_le_left _ _) 1
        symm
        rw [← Finset.sum_range_add_sum_Ico _ hle, add_eq_left]
        apply Finset.sum_eq_zero
        intro k hk
        have hk' := Finset.mem_Ico.mp hk
        have h1 : (J : ℤ) - 4 * k < 0 := by omega
        have h2 : (J : ℤ) - 1 - 4 * k < 0 := by omega
        have hz1 : K1_13_2.cumulative (d - k : ℤ) (J - 4 * k : ℤ) = 0 := cumulative_of_neg h1
        have hz2 (lo : ℤ) : sumCum3_24 (d - k : ℤ) lo ((J : ℤ) - 1 - 4 * k) = 0 :=
          sumCum3_24_of_neg h2
        simp [hz1, hz2]
      · -- part2a
        by_cases hmid : min a_cut (m + J - s) < min (m + J - s) J
        · rw [if_pos hmid, if_pos hmid]
          by_cases hbal : (m : ℤ) - s - 1 + d < 0
          · rw [if_pos hbal, if_pos hbal]
          · rw [if_neg hbal, if_neg hbal, fsum_zero_eq_sum_range]
            simp only [fsumCum3_24_eq]
        · rw [if_neg hmid, if_neg hmid]
    · -- part2b
      by_cases hst : max (min a_cut (m + J - s)) J < m + J - s
      · rw [if_pos hst, if_pos hst, fsum_zero_eq_sum_range]
        simp only [fsumCum3_24_eq]
        have hle : min (d + 1) ((m + J - s - max (min a_cut (m + J - s)) J) / 4 + 1) ≤ d + 1 :=
          Nat.min_le_left _ _
        symm
        rw [← Finset.sum_range_add_sum_Ico _ hle]
        have htail : ∑ k ∈ Finset.Ico
            (min (d + 1) ((m + J - s - max (min a_cut (m + J - s)) J) / 4 + 1)) (d + 1),
            sumCum3_24 (d - k : ℤ) 0 ((m : ℤ) - s + J - 1 - 4 * k - max (min a_cut (m + J - s)) J) = 0 := by
          apply Finset.sum_eq_zero
          intro k hk
          have hk' := Finset.mem_Ico.mp hk
          have hneg : (m : ℤ) - s + J - 1 - 4 * k - max (min a_cut (m + J - s)) J < 0 := by omega
          exact sumCum3_24_of_neg hneg
        rw [htail, add_zero]
      · rw [if_neg hst, if_neg hst]

end Koala6978.Jet4.NodeRank

end

-- merged module: Jet4_Anchor70
section
set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 4000000
set_option maxRecDepth 25000

/-!
# Order-4 (`JetVariable 4`) 0-Pivot Anchor for Operation Mog-6978 (`h ≤ 2387`)

Untapered `m_anc = 70` Euler anchor on `Box₅(93, 47, 10)` at `A = 179652`, `D = 133458`:
- `dim(anchorSpace70) ≥ 4,946,253,713,811`
- Per-node rank `≤ 18,840,929`, so `262144 * 18,840,929 = 4,939,036,491,776 < 4,946,253,713,811`
  (slack `= +7,217,222,035`, zero pivots, zero taper).
- Exports the frozen Module Group 1 theorem `Koala6978.Jet4.anchor70_exists`.
-/

namespace Koala6978.Jet4

section Anchor70Data

open NodeRank

/-- Optimal 1-cut split schedule `a_cut(s)` for `m = 70, B = 93, J = 47, T₄ = 10` (`diff = 0`). -/
private def aCut70List : List ℕ :=
  [ 0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0, 62, 60, 57, 56, 55,
   54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39,
   38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 25, 24,
   23, 22, 21, 20, 20, 19, 18, 17, 16, 16, 15, 14, 14, 13, 12, 12,
   11, 11, 10,  9,  9,  8,  8,  7,  7,  6,  6,  6,  5,  5,  4,  4,
    4,  3,  3,  3,  2,  2,  2,  2,  1,  1,  1,  1,  1,  1]

private def aCut70 (s : ℕ) : ℕ := aCut70List.getD s 0

private def anchorDimCheck24 : ℤ :=
  fsum (fun s =>
    24 * ((70 * 179652 : ℤ) - 133458 * (s : ℤ)) * flayerCard5 s 47 10 + flayerIdx24 s 47 10) 0 94

private def anchorRankCheck24 : ℤ :=
  fsum (fun s => frowSum24 70 47 10 (min s 47) s (aCut70 s)) 0 94

private theorem anchorDimCheck24_ge : (24 * 4946253713811 : ℤ) ≤ anchorDimCheck24 := by
  decide +kernel

private theorem anchorRankCheck24_le : anchorRankCheck24 ≤ 24 * 18840929 := by
  decide +kernel

private theorem anchorRoom : 262144 * 18840929 < 4946253713811 := by
  decide

end Anchor70Data

noncomputable section

open Polynomial MvPolynomial
open K1 K1_13 PolynomialDifferential ReedSolomon.HiddenDerivative
open NodeRank
open scoped BigOperators

private abbrev anchorSpace70 : Submodule K1_13.Geom SourcePoly5 :=
  eulerSpace5 70 179652 133458 93 47 10

private instance instFiniteAnchorSpace70 : Module.Finite K1_13.Geom anchorSpace70 :=
  eulerSpace5_finite 70 179652 133458 93 47 10 (by decide)

private theorem finrank_anchorSpace70_ge :
    4946253713811 ≤ Module.finrank K1_13.Geom anchorSpace70 := by
  have h1 := finrank_eulerSpace5_ge 70 179652 133458 93 47 10 (by decide)
  have heq : anchorDimCheck24 =
      ∑ s ∈ Finset.range 94,
        (24 * ((70 * 179652 : ℤ) - 133458 * (s : ℤ)) * layerCard5 s 47 10 + layerIdx24 s 47 10) := by
    unfold anchorDimCheck24
    rw [fsum_zero_eq_sum_range]
    simp only [flayerCard5_eq, flayerIdx24_eq]
  have h2 : (24 * 4946253713811 : ℤ) ≤
      ∑ s ∈ Finset.range 94,
        (24 * ((70 * 179652 : ℤ) - 133458 * (s : ℤ)) * layerCard5 s 47 10 + layerIdx24 s 47 10) :=
    heq ▸ anchorDimCheck24_ge
  have h3 : (24 * 4946253713811 : ℤ) ≤ 24 * (Module.finrank K1_13.Geom anchorSpace70 : ℤ) :=
    h2.trans h1
  omega

private def anchorRow70 (w : K1.I → K1.K) (i : K1.I) :
    anchorSpace70 →ₗ[K1_13.Geom] Local5 :=
  (localConstraintAt 70 (K1_13.embed (K1.node i)) (K1_13.embed (w i))).domRestrict anchorSpace70

private theorem anchorRow70_rank (w : K1.I → K1.K) (i : K1.I) :
    Module.finrank K1_13.Geom (LinearMap.range (anchorRow70 w i)) ≤ 18840929 := by
  have h1 := euler_node_rank_le_5 70 179652 133458 93 47 10 (by decide) aCut70
    (K1_13.embed (K1.node i)) (K1_13.embed (w i))
  have heq : anchorRankCheck24 =
      ∑ s ∈ Finset.range 94, rowSum24 70 47 10 (min s 47) s (aCut70 s) := by
    unfold anchorRankCheck24
    rw [fsum_zero_eq_sum_range]
    simp only [frowSum24_eq]
  have h2 : ∑ s ∈ Finset.range 94, rowSum24 70 47 10 (min s 47) s (aCut70 s) ≤ 24 * 18840929 :=
    heq ▸ anchorRankCheck24_le
  have h3 : 24 * (Module.finrank K1_13.Geom (LinearMap.range (anchorRow70 w i)) : ℤ) ≤ 24 * 18840929 :=
    h1.trans h2
  omega

private theorem exists_local70 (w : K1.I → K1.K) :
    ∃ Q : anchorSpace70, Q ≠ 0 ∧ ∀ i : K1.I, anchorRow70 w i Q = 0 := by
  have hr : (∑ i : K1.I, Module.finrank K1_13.Geom (LinearMap.range (anchorRow70 w i))) ≤
      262144 * 18840929 := calc
    _ ≤ ∑ _ : K1.I, (18840929 : ℕ) := Finset.sum_le_sum fun i _ => anchorRow70_rank w i
    _ = 262144 * 18840929 := by simp
  have hroom : 262144 * 18840929 < Module.finrank K1_13.Geom anchorSpace70 :=
    anchorRoom.trans_le finrank_anchorSpace70_ge
  exact LinearMap.exists_ne_zero_of_sum_finrank_range_lt (anchorRow70 w) (hr.trans_lt hroom)

private theorem coeff_flatten5 (P : Row5) (m : Fin 5 →₀ ℕ) (i : ℕ) :
    ((MvPolynomial.optionEquivRight K1_13.Geom (Fin 5)).symm P).coeff (m.optionElim i) =
      (P.coeff m).coeff i := by
  rw [← MvPolynomial.optionEquivRight_coeff_coeff, AlgEquiv.apply_symm_apply]

/-- Exact `m_anc = 70` (`B_f = 93, J_f = 47, T₄ = 10`) anchor existence for `h ≤ 2387`. -/
theorem anchor70_exists {w Γ s} (hm : Messages6978 w Γ s) :
    ∃ P : Row5, P ≠ 0 ∧ P.totalDegree ≤ 93 ∧ K1_13.indexDegree P ≤ 47 ∧
      P.degreeOf 4 ≤ 10 ∧ ∀ γ ∈ Γ, K1_13.atJet P (K1_13.extend (s γ)) = 0 := by
  classical
  obtain ⟨Q, hQ, hloc⟩ := exists_local70 w
  let P : Row5 := MvPolynomial.optionEquivRight K1_13.Geom (Fin 5) Q.val
  have hP : P ≠ 0 := by
    intro h
    exact hQ (Subtype.ext ((MvPolynomial.optionEquivRight K1_13.Geom (Fin 5)).injective
      (h.trans (map_zero _).symm)))
  have hmem_box : ∀ m ∈ P.support,
      m.sum (fun _ a => a) ≤ 93 ∧ m.sum (fun i a => i.val * a) ≤ 47 ∧ m 4 ≤ 10 := by
    intro m hm_supp
    have hne : P.coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm_supp
    let d := (P.coeff m).natDegree
    have hdc : (P.coeff m).coeff d ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hne
    let u : SourceExp5 := m.optionElim d
    have hu : u ∈ Q.val.support := by
      rw [MvPolynomial.mem_support_iff]
      have hcf := coeff_flatten5 P m d
      rw [show (MvPolynomial.optionEquivRight K1_13.Geom (Fin 5)).symm P = Q.val from
        AlgEquiv.symm_apply_apply _ _] at hcf
      rw [hcf]
      exact hdc
    have helig : BoxEligible5 93 47 10 u := (Q.property hu).1
    have hdeg_eq : m.sum (fun _ a => a) = u.weight (jetDegreeWeight (d := 4)) := by
      rw [source_jetDegree5]
      simp [u, Finsupp.sum_fintype, Fin.sum_univ_five]
    have hidx_eq : m.sum (fun i a => i.val * a) = u.weight (jetDerivativeWeight (d := 4)) := by
      rw [source_jetDerivative5]
      simp [u, Finsupp.sum_fintype, Fin.sum_univ_five]
    have h4_eq : m 4 = u (some 4) := by simp [u]
    exact ⟨hdeg_eq ▸ helig.1, hidx_eq ▸ helig.2.1, h4_eq ▸ helig.2.2⟩
  have htot : P.totalDegree ≤ 93 := by
    rw [MvPolynomial.totalDegree, Finset.sup_le_iff]
    intro m hm_supp
    exact (hmem_box m hm_supp).1
  have hidx : K1_13.indexDegree P ≤ 47 := by
    rw [K1_13.indexDegree, Finset.sup_le_iff]
    intro m hm_supp
    exact (hmem_box m hm_supp).2.1
  have hdeg4 : P.degreeOf 4 ≤ 10 := by
    rw [MvPolynomial.degreeOf_eq_sup, Finset.sup_le_iff]
    intro m hm_supp
    exact (hmem_box m hm_supp).2.2
  refine ⟨P, hP, htot, hidx, hdeg4, ?_⟩
  intro γ hγ
  rw [atJet_unflatten5]
  obtain ⟨T, hTcard, hThits⟩ := hm.hits γ hγ
  have hSdeg : (K1_13.extend (s γ)).natDegree ≤ 133458 :=
    Polynomial.natDegree_map_le.trans (hm.degree γ hγ)
  have hspec_deg : (differentialSpecialization Q.val (K1_13.extend (s γ))).natDegree < 70 * 179652 := by
    have h1 := natDegree_differentialSpecialization_le Q.val (K1_13.extend (s γ)) hSdeg
    have h2 : differentialWeightedDegree 133458 Q.val ≤ 70 * 179652 - 1 := by
      rw [differentialWeightedDegree, MvPolynomial.weightedTotalDegree, Finset.sup_le_iff]
      intro u hu
      have hlt : u.weight (differentialWeight (d := 4) 133458) < 70 * 179652 := (Q.property hu).2
      omega
    exact (h1.trans h2).trans_lt (by decide)
  have heval (i : K1.I) (hi : i ∈ T) :
      (K1_13.extend (s γ)).eval (K1_13.embed (K1.node i)) = K1_13.embed (w i) := by
    rw [K1_13.extend, Polynomial.eval_map, Polynomial.eval₂_hom, hThits i hi]
  exact eq_zero_of_natDegree_lt_mul_of_pow_X_sub_C_dvd_at_injOn
    (fun i => K1_13.embed (K1.node i)) T 70 179652
    ((RingHom.injective K1_13.embed).comp K1.node.injective).injOn hTcard
    (fun i hi => X_sub_C_pow_dvd_differentialSpecialization_of_contact
      Q.val (K1_13.extend (s γ)) (K1_13.embed (K1.node i)) (K1_13.embed (w i))
      (heval i hi) (hloc i))
    hspec_deg

end

end Koala6978.Jet4

end
