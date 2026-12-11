import ProximityPrize.SubmissionLower.Jet4_Step2Descent
import ProximityPrize.SubmissionLower.Jet4_Subcase2b5D
import ProximityPrize.SubmissionLower.Jet4_Subcase2bBudgets
import ProximityPrize.SubmissionLower.Jet4_Subcase2bSingA

set_option Elab.async true
-- merged module: Jet4_Subcase2bCase2aCut
section
set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 16000000
set_option maxRecDepth 50000

/-!
# `Case 2a` 5D BKK 4-Cut Bound (`Jet4_Subcase2bCase2aCut`)

Proves:
1. `mixedDegree6_le_of_le`: monotonicity `P ≤ J → DimLE P I.card → mixedDegree6 B J I ≤ mixedDegree6 B P I`.
2. `allowed3_valueCut5_gen`: exact weighted 3-cap support bound `Allowed3 (c4ValCut5 bf jf hf)` for
   `valueCut5 133442 f x a` for arbitrary `1 ≤ hf` (`Allowed3Row5 (bf, jf, hf) f`).
3. `leadRow4` (`Row 5 → Row 4`), `ht_comap_lt_of_leadRow4_not_mem`, `exists_iter_separant5_not_mem`.
4. `localize_I3_eq_span_four_relPrime`: `IsRelPrime`-generalized `localize_I3_eq_span_four`.
5. `bkk_case2a_4cut_77` & `case2a_factor_bound_77`: for irreducible `f : Row 5` (`1 ≤ hf ≤ 10`,
   `f.totalDegree ≤ b ≤ 93`, `indexDegree f ≤ j ≤ 47`, `4 * hf ≤ j`), marks with
   `atJet (leadRow4 f) ≠ 0` avoiding `Pers_PR22` and `T_PR22` satisfy `Γ.card ≤ case2aRegCost b j hf`.
-/

namespace Koala6978.Jet4.Subcase2bCase2aCut

noncomputable section

open Finset MvPolynomial Ideal
open K1 (I K node)
open K1_13 (Geom Row Shape InBox extend atJet OrderAt indexDegree)
open K1_13_6 (GenericField GeoField GeoJets toGeneric markIdeal)
open K1_13_6_2 (GeoJets5)
open K1_13_6_2_4 (DimLE OfDim LengthAt sectionIdeal pointIdeal oldEmbedding)
open Low48BentCycle (Family mixedDegree mixedDegree_eq mixedDegree_nonneg gradedIdeal
  gradedIdeal_homogeneous gradedIdeal_degree_le diagonal_hilbert)
open Koala6978.Jet4 (Row5 GeoJets5Alg toGenericField5 evalGeneric5)
open Koala6978.Jet4.AlgGeo (separant5 RegularAt5 partialFlow5 flowNumerator5 clearedStep5
  jetNumerator5 chartDenom5 chartNum5 valueCut5 eval_jetNumerator5 exists_value_cut_5
  cycleLength cycleWeight principalCut_cycleLength_ge hasseDeriv multiOrder)
open Koala6978.Jet4.Descent (Messages6977 errors6977 incidenceGap6977 nodeCapacity_count_77
  liftRow4To5 toAlg5 evalAlg5 jetPoint5Alg OrderAtAlg5
  row5ToAlg row4ToAlg5 liftGeo4Alg evalAlg5_row5ToAlg evalAlg5_row5ToAlg_eq_zero_iff
  orderAtAlg5_row4ToAlg5 orderAtAlg5_hasseDeriv evalAlg5_hasseDeriv_eq_zero
  exists_avoiding_alg5 filterMinimalPrimes le_filterMinimalPrimes colon_filterMinimalPrimes_eq_self
  localize_filterMinimalPrimes_eq local_length_4_5D unmixed_pair_atPrime unmixed_triple_atPrime
  prime_natDegree_add_height_toNat_eq_five jetPoint5Alg_injOn
  allowed3_mono Allowed3Row5 allowed3Row5_mono allowed3Row5_add allowed3Row5_sub
  allowed3Row5_mul allowed3Row5_C_mul allowed3Row5_pow allowed3Row5_pderiv allowed3Row5_partialFlow5
  allowed3_hasseDeriv hasseDeriv_comp_vanishesTo)
open Koala6978.Jet4.Case2C (BJHCap Chamber3 Allowed3 bjhAdd bjhMix capFamily6
  mixedDegree6 mixedDegree6_nonneg cycleComparison6 properCut6 divisorBound6 ambient_budget6)
open Koala6978.Jet4.Subcase2b (GenJets genToGeo toGen height_comap_genToGeo_eq)
open Koala6978.Jet4.Subcase2bRow4 (Bank4Data IsKeptFactor IsKeptSurface)
open Koala6978.Jet4.Subcase2bCase2a (bankPR_77 bank8000_77)
open Koala6978.Jet4.Subcase2b5D (point_bound6_cut_5d point_bound6_one_5d pow_support_cap6_5d
  evalAlg5_oldEmbedding_5d div_le_cdivNat_q)
open Koala6978.Jet4.Subcase2bBudgets (bjhMixFast bjhMixFast_eq cdivNat c4ValCut5 case2aRegCost case2aRegCost60)
open scoped BigOperators Pointwise

/-! ### Section 1: Antitonicity of `mixedDegree6` (`P ≤ J → mixedDegree6 J ≤ mixedDegree6 P`) -/

theorem mixedDegree_le_of_le (B : Family) [∀ i, Finite (B i)] (h0 : ∀ i, 0 ∈ B i)
    {P J : Ideal GeoJets5Alg} (hle : P ≤ J) (I : Finset (Fin 5)) (hdim : DimLE P I.card) :
    mixedDegree B J I ≤ mixedDegree B P I := by
  have hgle : gradedIdeal B P ≤ gradedIdeal B J := Low48BentCycle.gradedIdeal_mono B hle
  obtain ⟨p, q, hp, hq, hpos⟩ := K1_13_6_2_4_1.forms_of_counts K1_13_6_2_4_1_1.proof
    (Low48BentCycle.Generator B) (Low48BentCycle.slot B)
    (gradedIdeal B P) (gradedIdeal B J)
    (gradedIdeal_homogeneous B P) (gradedIdeal_homogeneous B J) hgle
  have hdiagP (t : K1_13_6_2_4_1.Grade) (_ : ∀ j, 0 < t j) (n : ℕ) := diagonal_hilbert B h0 P t n
  have hdiagJ (t : K1_13_6_2_4_1.Grade) (_ : ∀ j, 0 < t j) (n : ℕ) := diagonal_hilbert B h0 J t n
  have hdP := gradedIdeal_degree_le B P hdim hp hdiagP
  have hdJ := gradedIdeal_degree_le B J (K1_13_6_2_4_2.dim_mono hle hdim) hq hdiagJ
  have hdeg : (p - q).totalDegree ≤ I.card := (MvPolynomial.totalDegree_sub p q).trans (max_le hdP hdJ)
  rw [mixedDegree_eq B P I hp hdiagP, mixedDegree_eq B J I hq hdiagJ]
  have hnn : 0 ≤ (p - q).coeff (K1_13_6_2_4_1.squarefree I) :=
    hpos _ (hdeg.trans_eq (K1_13_6_2_4_1.squarefree_degree I).symm)
  rw [MvPolynomial.coeff_sub] at hnn
  have hfac : (0 : ℚ) < (2 : ℚ) ^ I.card := by positivity
  exact (div_le_div_iff_of_pos_right hfac).mpr (sub_nonneg.mp hnn)

theorem mixedDegree6_le_of_le (B : Family) [∀ i, Finite (B i)] (h0 : ∀ i, 0 ∈ B i)
    {P J : Ideal GeoJets5Alg} (hle : P ≤ J) (I : Finset (Fin 5)) (hdim : DimLE P I.card) :
    mixedDegree6 B J I ≤ mixedDegree6 B P I := by
  unfold mixedDegree6
  exact mul_le_mul_of_nonneg_left (mixedDegree_le_of_le B h0 hle I hdim) (pow_nonneg (by norm_num) _)

/-! ### Section 2: General `hf ≥ 1` Support Bound `allowed3_valueCut5_gen` -/

theorem allowed3Row5_flowNumerator5_gen {bf jf hf : ℕ} (hbf : 1 ≤ bf) (hjf : 4 ≤ jf) (hhf : 1 ≤ hf)
    {f : Row 5} (hff : Allowed3Row5 (bf, jf, hf) f)
    {bu ju hu : ℕ} {U : Row 5} (hU : Allowed3Row5 (bu, ju, hu) U) :
    Allowed3Row5 (bu + (bf - 1), ju + (jf - 3), hu + hf) (flowNumerator5 f U) := by
  unfold flowNumerator5
  refine allowed3Row5_sub ?_ ?_
  · have hsep : Allowed3Row5 (bf - 1, jf - 4, hf - 1) (separant5 f) := by
      have h := allowed3Row5_pderiv hff (4 : Fin 5)
      exact allowed3Row5_mono (by simp) (by simp) (by simp) h
    have hpf := allowed3Row5_partialFlow5 hU
    have hmul := allowed3Row5_mul hsep hpf
    refine allowed3Row5_mono ?_ ?_ ?_ hmul <;> simp [bjhAdd] <;> omega
  · by_cases hp4 : MvPolynomial.pderiv (4 : Fin 5) U = 0
    · rw [hp4, zero_mul]; intro m hm; simp at hm
    · have hpu : Allowed3Row5 (bu - 1, ju - 4, hu - 1) (MvPolynomial.pderiv (4 : Fin 5) U) := by
        have h := allowed3Row5_pderiv hU (4 : Fin 5)
        exact allowed3Row5_mono (by simp) (by simp) (by simp) h
      have hpf := allowed3Row5_partialFlow5 hff
      have hmul := allowed3Row5_mul hpu hpf
      obtain ⟨u0, hu0⟩ := MvPolynomial.support_nonempty.mpr hp4
      have hu0' : u0 + Finsupp.single (4 : Fin 5) 1 ∈ U.support := by
        rw [MvPolynomial.mem_support_iff] at hu0 ⊢
        rw [MvPolynomial.coeff_pderiv] at hu0
        intro hc; exact hu0 (by rw [hc, zero_mul])
      have hpos := hU _ hu0'
      simp only [Allowed3, Finsupp.add_apply, Finsupp.single_eq_same] at hpos
      have h1 : 1 ≤ bu := by omega
      have h2 : 4 ≤ ju := by omega
      have h3 : 1 ≤ hu := by omega
      refine allowed3Row5_mono ?_ ?_ ?_ hmul <;> simp [bjhAdd] <;> omega

theorem allowed3Row5_jetNumerator5_gen {bf jf hf : ℕ} (hbf : 1 ≤ bf) (hjf : 4 ≤ jf) (hhf : 1 ≤ hf)
    {f : Row 5} (hff : Allowed3Row5 (bf, jf, hf) f) (k : ℕ) :
    Allowed3Row5 (1 + 2 * k * (bf - 1), k * (2 * jf - 7), k * (2 * hf - 1)) (jetNumerator5 f k) := by
  induction k with
  | zero =>
    intro m hm; unfold jetNumerator5 at hm
    rw [MvPolynomial.support_X, Finset.mem_singleton] at hm; subst hm; simp [Allowed3]
  | succ k ih =>
    unfold jetNumerator5 clearedStep5
    have hsep : Allowed3Row5 (bf - 1, jf - 4, hf - 1) (separant5 f) := by
      have h := allowed3Row5_pderiv hff (4 : Fin 5)
      exact allowed3Row5_mono (by simp) (by simp) (by simp) h
    refine allowed3Row5_sub ?_ ?_
    · have hfn := allowed3Row5_flowNumerator5_gen hbf hjf hhf hff ih
      have hmul := allowed3Row5_mul hsep hfn
      refine allowed3Row5_mono ?_ ?_ ?_ hmul <;> simp [bjhAdd]
      · have : 2 * (k + 1) * (bf - 1) = 2 * k * (bf - 1) + (bf - 1) + (bf - 1) := by ring
        omega
      · have : (k + 1) * (2 * jf - 7) = k * (2 * jf - 7) + (jf - 4) + (jf - 3) := by
          rw [Nat.add_mul, one_mul]; omega
        omega
      · have : (k + 1) * (2 * hf - 1) = k * (2 * hf - 1) + (hf - 1) + hf := by
          rw [Nat.add_mul, one_mul]; omega
        omega
    · have hfn := allowed3Row5_flowNumerator5_gen hbf hjf hhf hff hsep
      have hc := allowed3Row5_C_mul ((2 * k : ℕ) : Polynomial Geom) hfn
      have hmul := allowed3Row5_mul hc ih
      refine allowed3Row5_mono ?_ ?_ ?_ hmul <;> simp [bjhAdd]
      · have : 2 * (k + 1) * (bf - 1) = 2 * k * (bf - 1) + (bf - 1) + (bf - 1) := by ring
        omega
      · have : (k + 1) * (2 * jf - 7) = k * (2 * jf - 7) + (jf - 4) + (jf - 3) := by
          rw [Nat.add_mul, one_mul]; omega
        omega
      · have : (k + 1) * (2 * hf - 1) = k * (2 * hf - 1) + (hf - 1) + hf := by
          rw [Nat.add_mul, one_mul]; omega
        omega

private theorem allowed3_valueCut5_gen_L {L bf jf hf : ℕ} (hL4 : 4 ≤ L)
    (hbf : 1 ≤ bf) (hjf : 4 ≤ jf) (hhf : 1 ≤ hf)
    {f : Row 5} (hff : Allowed3Row5 (bf, jf, hf) f) (x a : K) :
    ∀ m ∈ (toAlg5 (valueCut5 L f x a)).support,
      Allowed3 (max (1 + 2 * L * (bf - 1)) (max 4 (L * (2 * jf - 7))),
        max 4 (L * (2 * jf - 7)), min (L * (2 * hf - 1)) (max 4 (L * (2 * jf - 7)) / 4)) m := by
  have hmap_supp : ∀ P : Row 5, ∀ m ∈ (toAlg5 (toGenericField5 P)).support, m ∈ P.support := by
    intro P m hm; rw [MvPolynomial.mem_support_iff] at hm ⊢; intro hc; apply hm
    change (MvPolynomial.map (algebraMap GenericField GeoField)
      (MvPolynomial.map Koala6978.Jet4.polyToGeneric P)).coeff m = 0
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_map, hc, map_zero, map_zero]
  have hC_mul_supp : ∀ (c : GenericField) (P : Koala6978.Jet4.GeoJets5) (m : Fin 5 →₀ ℕ),
      m ∈ (toAlg5 (MvPolynomial.C c * P)).support → m ∈ (toAlg5 P).support := by
    intro c P m hm; rw [MvPolynomial.mem_support_iff] at hm ⊢; intro hc; apply hm
    change (MvPolynomial.map Koala6978.Jet4.Descent.genericToAlg (MvPolynomial.C c * P)).coeff m = 0
    rw [map_mul, MvPolynomial.map_C, MvPolynomial.coeff_C_mul]
    exact mul_eq_zero_of_right _ hc
  have hsep : Allowed3Row5 (bf - 1, jf - 4, hf - 1) (separant5 f) := by
    have h := allowed3Row5_pderiv hff (4 : Fin 5)
    exact allowed3Row5_mono (by simp) (by simp) (by simp) h
  have hden : Allowed3Row5 (2 * L * (bf - 1), 2 * L * (jf - 4), 2 * L * (hf - 1)) (chartDenom5 L f) := by
    unfold chartDenom5
    have hp := allowed3Row5_pow hsep (2 * L)
    exact allowed3Row5_mono (by simp [Koala6978.Jet4.Case2C.bjhScale])
      (by simp [Koala6978.Jet4.Case2C.bjhScale]) (by simp [Koala6978.Jet4.Case2C.bjhScale]) hp
  have hto_c4 : ∀ m : Fin 5 →₀ ℕ,
      Allowed3 (1 + 2 * L * (bf - 1), max 4 (L * (2 * jf - 7)), L * (2 * hf - 1)) m →
      Allowed3 (max (1 + 2 * L * (bf - 1)) (max 4 (L * (2 * jf - 7))),
        max 4 (L * (2 * jf - 7)), min (L * (2 * hf - 1)) (max 4 (L * (2 * jf - 7)) / 4)) m := fun m hm => by
    unfold Allowed3 at hm ⊢; dsimp only at hm ⊢
    refine ⟨hm.1.trans (le_max_left _ _), hm.2.1, le_min hm.2.2 ?_⟩
    omega
  intro m hm
  apply hto_c4
  unfold valueCut5 at hm
  rw [map_add, map_sum] at hm
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h1 | h2
  · have hd := hden m (hmap_supp _ m (hC_mul_supp _ _ m h1))
    refine allowed3_mono (a := (2 * L * (bf - 1), 2 * L * (jf - 4), 2 * L * (hf - 1)))
      (b := (1 + 2 * L * (bf - 1), max 4 (L * (2 * jf - 7)), L * (2 * hf - 1)))
      (by omega) ?_ ?_ hd
    · have : 2 * L * (jf - 4) = L * (2 * (jf - 4)) := by ring
      rw [this]; exact (Nat.mul_le_mul_left L (by omega)).trans (le_max_right _ _)
    · have : 2 * L * (hf - 1) = L * (2 * (hf - 1)) := by ring
      rw [this]; exact Nat.mul_le_mul_left L (by omega)
  · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum h2)
    have hmi : m ∈ (chartNum5 L f i).support := hmap_supp _ m (hC_mul_supp _ _ m hi)
    unfold chartNum5 at hmi
    split_ifs at hmi with hilt
    · have hX : Allowed3Row5 (1, i.val, if i.val = 4 then 1 else 0) (MvPolynomial.X ⟨i.val, hilt⟩ : Row 5) := by
        intro u hu; rw [MvPolynomial.support_X, Finset.mem_singleton] at hu; subst hu
        have hsum : ∀ k : Fin 5,
            Allowed3 (1, k.val, if k.val = 4 then 1 else 0) (Finsupp.single k 1) := by
          intro k; fin_cases k <;> simp [Allowed3, Finsupp.single_apply]
        exact hsum ⟨i.val, hilt⟩
      have hmul := allowed3Row5_mul hden hX m hmi
      refine allowed3_mono (b := (1 + 2 * L * (bf - 1), max 4 (L * (2 * jf - 7)), L * (2 * hf - 1)))
        ?_ ?_ ?_ hmul <;> simp only [bjhAdd]
      · omega
      · have : 2 * L * (jf - 4) + i.val ≤ L * (2 * jf - 7) := by
          have h1 : 2 * (jf - 4) + 1 = 2 * jf - 7 := by omega
          have h2 : L * (2 * jf - 7) = 2 * L * (jf - 4) + L := by
            calc L * (2 * jf - 7) = L * (2 * (jf - 4) + 1) := by rw [h1]
              _ = 2 * L * (jf - 4) + L := by ring
          omega
        exact this.trans (le_max_right _ _)
      · have h2 : L * (2 * hf - 1) = 2 * L * (hf - 1) + L := by
          have h1 : 2 * (hf - 1) + 1 = 2 * hf - 1 := by omega
          calc L * (2 * hf - 1) = L * (2 * (hf - 1) + 1) := by rw [h1]
            _ = 2 * L * (hf - 1) + L := by ring
        split_ifs <;> omega
    · have hp := allowed3Row5_pow hsep (2 * (L - i.val))
      have hjn := allowed3Row5_jetNumerator5_gen hbf hjf hhf hff i.val
      have hmul := allowed3Row5_C_mul _ (allowed3Row5_mul hp hjn) m hmi
      have hi_le : i.val ≤ L := i.isLt.le
      refine allowed3_mono (b := (1 + 2 * L * (bf - 1), max 4 (L * (2 * jf - 7)), L * (2 * hf - 1)))
        ?_ ?_ ?_ hmul <;> simp only [bjhAdd, Koala6978.Jet4.Case2C.bjhScale]
      · have : 2 * (L - i.val) * (bf - 1) + 2 * i.val * (bf - 1) = 2 * L * (bf - 1) := by
          calc _ = 2 * ((L - i.val) + i.val) * (bf - 1) := by ring
            _ = 2 * L * (bf - 1) := by rw [Nat.sub_add_cancel hi_le]
        omega
      · have : 2 * (L - i.val) * (jf - 4) + i.val * (2 * jf - 7) ≤ L * (2 * jf - 7) := by
          have h1 : 2 * (L - i.val) * (jf - 4) ≤ (L - i.val) * (2 * jf - 7) := by
            calc 2 * (L - i.val) * (jf - 4) = (L - i.val) * (2 * (jf - 4)) := by ring
              _ ≤ (L - i.val) * (2 * jf - 7) := Nat.mul_le_mul_left _ (by omega)
          calc _ ≤ (L - i.val) * (2 * jf - 7) + i.val * (2 * jf - 7) := Nat.add_le_add_right h1 _
            _ = ((L - i.val) + i.val) * (2 * jf - 7) := (Nat.add_mul _ _ _).symm
            _ = L * (2 * jf - 7) := by rw [Nat.sub_add_cancel hi_le]
        exact this.trans (le_max_right _ _)
      · have h1 : 2 * (L - i.val) * (hf - 1) ≤ (L - i.val) * (2 * hf - 1) := by
          calc 2 * (L - i.val) * (hf - 1) = (L - i.val) * (2 * (hf - 1)) := by ring
            _ ≤ (L - i.val) * (2 * hf - 1) := Nat.mul_le_mul_left _ (by omega)
        calc _ ≤ (L - i.val) * (2 * hf - 1) + i.val * (2 * hf - 1) := Nat.add_le_add_right h1 _
          _ = ((L - i.val) + i.val) * (2 * hf - 1) := (Nat.add_mul _ _ _).symm
          _ = L * (2 * hf - 1) := by rw [Nat.sub_add_cancel hi_le]

theorem allowed3_valueCut5_gen {bf jf hf : ℕ} (hbf : 1 ≤ bf) (hjf : 4 ≤ jf) (hhf : 1 ≤ hf)
    {f : Row 5} (hff : Allowed3Row5 (bf, jf, hf) f) (x a : K) :
    ∀ m ∈ (toAlg5 (valueCut5 133442 f x a)).support, Allowed3 (c4ValCut5 bf jf hf) m :=
  allowed3_valueCut5_gen_L (L := 133442) (by decide) hbf hjf hhf hff x a

/-! ### Section 3: `leadRow4` (`y₄`-Leading Coefficient), Non-Cylinder Projection, & Per-Curve `g_C` -/

/-- The `Row 4` leading coefficient of `f : Row 5` as a polynomial in `y₄` (coefficient of `y₄^(f.degreeOf 4)`). -/
def leadRow4 (f : Row 5) : Row 4 :=
  ((MvPolynomial.finSuccEquiv (Polynomial Geom) 4)
    (MvPolynomial.rename (finRotate 5) f)).coeff (f.degreeOf 4)

private theorem rot5_castSucc (i : Fin 4) : (finRotate 5) i.castSucc = i.succ := by
  fin_cases i <;> decide

private theorem rot5_four : (finRotate 5) (4 : Fin 5) = (0 : Fin 5) := by decide

private theorem equivLastRow5_X4 :
    (MvPolynomial.finSuccEquiv (Polynomial Geom) 4)
      (MvPolynomial.rename (finRotate 5) (MvPolynomial.X (4 : Fin 5) : Row 5)) = Polynomial.X := by
  rw [MvPolynomial.rename_X, rot5_four, MvPolynomial.finSuccEquiv_X_zero]

private theorem equivLastRow5_lift (q : Row 4) :
    (MvPolynomial.finSuccEquiv (Polynomial Geom) 4)
      (MvPolynomial.rename (finRotate 5) (liftRow4To5 q)) = Polynomial.C q := by
  unfold liftRow4To5
  rw [MvPolynomial.rename_rename]
  have hfun : ((finRotate 5) ∘ Fin.castSucc : Fin 4 → Fin 5) = Fin.succ := by
    funext i; exact rot5_castSucc i
  rw [hfun]
  induction q using MvPolynomial.induction_on with
  | C c => simp [MvPolynomial.finSuccEquiv_apply]
  | add p₁ p₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
  | mul_X p i ih =>
    rw [map_mul, MvPolynomial.rename_X, map_mul, ih, MvPolynomial.finSuccEquiv_X_succ, ← Polynomial.C_mul]

private theorem mapDomain_apply_inj {α β : Type*} [Fintype α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (m : α →₀ ℕ) (a : α) :
    Finsupp.mapDomain f m (f a) = m a := by
  rw [Finsupp.mapDomain_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Finset.sum_eq_single a]
  · simp
  · intro b _ hba; simp [Finsupp.single_apply, hf.ne hba]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- The `y₄`-degree of `f : Row 5` equals the `Polynomial.natDegree` of its `finSuccEquiv ∘ rename finRotate` image. -/
theorem natDegree_equivLastRow5 (f : Row 5) :
    ((MvPolynomial.finSuccEquiv (Polynomial Geom) 4)
      (MvPolynomial.rename (finRotate 5) f)).natDegree = f.degreeOf 4 := by
  rw [MvPolynomial.natDegree_finSuccEquiv]
  -- `degreeOf 0 (rename finRotate 5 f) = degreeOf 4 f`
  simp only [MvPolynomial.degreeOf_eq_sup]
  have hsupp : (MvPolynomial.rename (finRotate 5) f).support =
      f.support.image (Finsupp.mapDomain (finRotate 5)) := by
    ext m; simp only [MvPolynomial.mem_support_iff, Finset.mem_image]
    constructor
    · intro hm
      let m' := Finsupp.mapDomain (finRotate 5).symm m
      have hdom : Finsupp.mapDomain (finRotate 5) m' = m := by
        dsimp only [m']; rw [← Finsupp.mapDomain_comp, Equiv.self_comp_symm, Finsupp.mapDomain_id]
      refine ⟨m', ?_, hdom⟩
      rw [← hdom, MvPolynomial.coeff_rename_mapDomain _ (finRotate 5).injective] at hm
      exact hm
    · rintro ⟨m', hm', rfl⟩
      rw [MvPolynomial.coeff_rename_mapDomain _ (finRotate 5).injective]; exact hm'
  rw [hsupp, Finset.sup_image]
  refine Finset.sup_congr rfl fun m _ => ?_
  change (Finsupp.mapDomain (finRotate 5) m) (0 : Fin 5) = m 4
  rw [← rot5_four]
  exact mapDomain_apply_inj (finRotate 5).injective m 4

theorem leadRow4_ne_zero {f : Row 5} (hf : f ≠ 0) : leadRow4 f ≠ 0 := by
  unfold leadRow4
  rw [← natDegree_equivLastRow5 f]
  refine Polynomial.leadingCoeff_ne_zero.mpr ?_
  intro h0
  apply hf
  have he := (MvPolynomial.finSuccEquiv (Polynomial Geom) 4).injective (h0.trans (map_zero _).symm)
  exact MvPolynomial.rename_injective (finRotate 5) (finRotate 5).injective (he.trans (map_zero _).symm)

theorem leadRow4_bounds (f : Row 5) :
    (leadRow4 f).totalDegree ≤ f.totalDegree - f.degreeOf 4 ∧
    indexDegree (leadRow4 f) ≤ indexDegree f - 4 * f.degreeOf 4 := by
  set h := f.degreeOf 4
  have hmem (u : Fin 4 →₀ ℕ) (hu : u ∈ (leadRow4 f).support) :
      let m : Fin 5 →₀ ℕ := Finsupp.mapDomain Fin.castSucc u + Finsupp.single (4 : Fin 5) h
      m ∈ f.support := by
    intro m
    rw [MvPolynomial.mem_support_iff] at hu ⊢
    -- Relate `(leadRow4 f).coeff u` to `f.coeff m`!
    have hcoeff : (leadRow4 f).coeff u = f.coeff m := by
      unfold leadRow4
      rw [MvPolynomial.finSuccEquiv_coeff_coeff]
      change (MvPolynomial.rename (finRotate 5) f).coeff (Finsupp.cons h u) = f.coeff m
      have hdom : Finsupp.mapDomain (finRotate 5) m = Finsupp.cons h u := by
        ext i
        have hrot_eq : ∀ j : Fin 5, (Finsupp.mapDomain (finRotate 5) m) ((finRotate 5) j) = m j :=
          fun j => mapDomain_apply_inj (finRotate 5).injective m j
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
        · conv_lhs => rw [← rot5_four]
          rw [hrot_eq 4]
          simp only [m, Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.cons_zero]
          have h0 : (Finsupp.mapDomain Fin.castSucc u) 4 = 0 :=
            Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨k, hk⟩; exact Fin.castSucc_ne_last k hk)
          omega
        · conv_lhs => rw [← rot5_castSucc j]
          rw [hrot_eq j.castSucc]
          simp only [m, Finsupp.add_apply, Finsupp.cons_succ]
          rw [mapDomain_apply_inj (Fin.castSucc_injective 4)]
          have hne : j.castSucc ≠ (4 : Fin 5) := Fin.castSucc_ne_last j
          rw [Finsupp.single_eq_of_ne hne, add_zero]
      rw [← hdom, MvPolynomial.coeff_rename_mapDomain _ (finRotate 5).injective]
    rwa [hcoeff] at hu
  constructor
  · rw [MvPolynomial.totalDegree]; refine Finset.sup_le fun u hu => ?_
    have hm := hmem u hu
    have hle : (Finsupp.mapDomain Fin.castSucc u + Finsupp.single (4 : Fin 5) h).sum (fun _ e => e) ≤ f.totalDegree :=
      Finset.le_sup (f := fun s : Fin 5 →₀ ℕ => s.sum fun _ e => e) hm
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl] at hle
    omega
  · unfold indexDegree; refine Finset.sup_le fun u hu => ?_
    have hm := hmem u hu
    have hle : (Finsupp.mapDomain Fin.castSucc u + Finsupp.single (4 : Fin 5) h).sum (fun i e => i.val * e) ≤ indexDegree f :=
      Finset.le_sup (f := fun s : Fin 5 →₀ ℕ => s.sum fun i e => i.val * e) hm
    rw [Finsupp.sum_add_index' (fun _ => Nat.mul_zero _) (fun _ _ _ => Nat.mul_add _ _ _),
      Finsupp.sum_mapDomain_index (fun _ => Nat.mul_zero _) (fun _ _ _ => Nat.mul_add _ _ _),
      Finsupp.sum_single_index (by simp)] at hle
    have hcast : u.sum (fun a b => (a.castSucc : Fin 5).val * b) = u.sum (fun a b => a.val * b) := rfl
    rw [hcast] at hle; unfold indexDegree at hle; change u.sum (fun a b => a.val * b) + 4 * h ≤ _ at hle; omega

/-- `(pderiv 4)^[h] f = h! * liftRow4To5 (leadRow4 f)` when `h = f.degreeOf 4`! -/
theorem iter_separant5_eq_factorial_mul_leadRow4 (f : Row 5) :
    separant5^[f.degreeOf 4] f =
      MvPolynomial.C ((f.degreeOf 4).factorial : Polynomial Geom) * liftRow4To5 (leadRow4 f) := by
  -- Check coefficient-by-coefficient!
  have hiter (k : ℕ) (P : Row 5) (m : Fin 5 →₀ ℕ) :
      (separant5^[k] P).coeff m =
        ((m 4 + k).descFactorial k : Polynomial Geom) * P.coeff (m + Finsupp.single (4 : Fin 5) k) := by
    induction k generalizing P m with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply, ih (separant5 P) m]
      change ((m 4 + k).descFactorial k : Polynomial Geom) *
        (MvPolynomial.pderiv (4 : Fin 5) P).coeff (m + Finsupp.single 4 k) = _
      rw [MvPolynomial.coeff_pderiv, add_assoc, ← Finsupp.single_add]
      have hval : (m + Finsupp.single (4 : Fin 5) k) 4 = m 4 + k := by simp
      have hdf : (m 4 + (k + 1)).descFactorial (k + 1) = (m 4 + k + 1) * (m 4 + k).descFactorial k := by
        rw [show m 4 + (k + 1) = (m 4 + k) + 1 by omega, Nat.succ_descFactorial_succ]
      rw [hval, hdf]; push_cast; ring
  set h := f.degreeOf 4
  ext m
  rw [hiter h f m, MvPolynomial.coeff_C_mul]
  by_cases hm4 : m 4 = 0
  · rw [hm4, zero_add, Nat.descFactorial_self]
    congr 1
    -- Show `(liftRow4To5 (leadRow4 f)).coeff m = f.coeff (m + single 4 h)` when `m 4 = 0`!
    let u : Fin 4 →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i : Fin 4 => m i.castSucc
    have hm_eq : Finsupp.mapDomain Fin.castSucc u = m := by
      ext i
      by_cases hi : i = 4
      · subst hi
        rw [Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨j, hj⟩; exact Fin.castSucc_ne_last j hj)]
        exact hm4.symm
      · have hne4 : i.val ≠ 4 := fun hv => hi (Fin.ext hv)
        have hlt : i.val < 4 := by have := i.isLt; omega
        have hi_eq : i = (⟨i.val, hlt⟩ : Fin 4).castSucc := by ext; rfl
        rw [hi_eq, mapDomain_apply_inj (Fin.castSucc_injective 4)]
        rfl
    rw [← hm_eq]
    unfold liftRow4To5
    rw [MvPolynomial.coeff_rename_mapDomain _ (Fin.castSucc_injective 4)]
    unfold leadRow4
    rw [MvPolynomial.finSuccEquiv_coeff_coeff]
    have hdom : Finsupp.mapDomain (finRotate 5) (Finsupp.mapDomain Fin.castSucc u + Finsupp.single (4 : Fin 5) h) =
        Finsupp.cons h u := by
      ext i
      have hrot_eq : ∀ j : Fin 5,
          (Finsupp.mapDomain (finRotate 5) (Finsupp.mapDomain Fin.castSucc u + Finsupp.single (4 : Fin 5) h))
            ((finRotate 5) j) = (Finsupp.mapDomain Fin.castSucc u + Finsupp.single (4 : Fin 5) h) j :=
        fun j => mapDomain_apply_inj (finRotate 5).injective _ j
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
      · conv_lhs => rw [← rot5_four]
        rw [hrot_eq 4]
        simp only [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.cons_zero]
        have h0 : (Finsupp.mapDomain Fin.castSucc u) 4 = 0 :=
          Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨k, hk⟩; exact Fin.castSucc_ne_last k hk)
        omega
      · conv_lhs => rw [← rot5_castSucc j]
        rw [hrot_eq j.castSucc]
        simp only [Finsupp.add_apply, Finsupp.cons_succ]
        rw [mapDomain_apply_inj (Fin.castSucc_injective 4)]
        have hne : j.castSucc ≠ (4 : Fin 5) := Fin.castSucc_ne_last j
        rw [Finsupp.single_eq_of_ne hne, add_zero]
    rw [← hdom, MvPolynomial.coeff_rename_mapDomain _ (finRotate 5).injective]
  · -- `m 4 > 0`: BOTH sides are 0!
    have hgt : h < (m + Finsupp.single (4 : Fin 5) h) 4 := by simp; omega
    have hr0 : f.coeff (m + Finsupp.single (4 : Fin 5) h) = 0 := by
      by_contra hnz
      have hle : (m + Finsupp.single (4 : Fin 5) h) 4 ≤ f.degreeOf 4 := by
        rw [MvPolynomial.degreeOf_eq_sup]
        exact Finset.le_sup (f := fun s : Fin 5 →₀ ℕ => s 4) (MvPolynomial.mem_support_iff.mpr hnz)
      omega
    have hl0 : (liftRow4To5 (leadRow4 f)).coeff m = 0 := by
      unfold liftRow4To5
      apply MvPolynomial.coeff_rename_eq_zero
      intro u hu
      have h4 : (Finsupp.mapDomain Fin.castSucc u) 4 = 0 :=
        Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨j, hj⟩; exact Fin.castSucc_ne_last j hj)
      exact False.elim (hm4 (hu ▸ h4))
    rw [hr0, hl0, mul_zero, mul_zero]

/-- For ANY prime `P` in `GeoJets5Alg` with `row5ToAlg f ∈ P` and `row4ToAlg5 (leadRow4 f) ∉ P`
    (`1 ≤ f.degreeOf 4 < K1.p`), there exists `k < f.degreeOf 4` such that
    `g := separant5^[k] f` satisfies `row5ToAlg g ∈ P` and `row5ToAlg (separant5 g) ∉ P`! -/
theorem exists_iter_separant5_not_mem {f : Row 5} {P : Ideal GeoJets5Alg} (hP : P.IsPrime)
    (hh1 : 1 ≤ f.degreeOf 4) (hhp : f.degreeOf 4 < K1.p)
    (hfP : row5ToAlg f ∈ P) (hlead : row4ToAlg5 (leadRow4 f) ∉ P) :
    ∃ k < f.degreeOf 4, row5ToAlg (separant5^[k] f) ∈ P ∧
      row5ToAlg (separant5 (separant5^[k] f)) ∉ P := by
  set h := f.degreeOf 4
  have htop_not : row5ToAlg (separant5^[h] f) ∉ P := by
    rw [iter_separant5_eq_factorial_mul_leadRow4]
    intro hmem
    have heq : row5ToAlg (MvPolynomial.C ((h.factorial : ℕ) : Polynomial Geom) * liftRow4To5 (leadRow4 f)) =
        MvPolynomial.C (Koala6978.Jet4.Descent.genericToAlg
          (Koala6978.Jet4.polyToGeneric ((h.factorial : ℕ) : Polynomial Geom))) *
          row4ToAlg5 (leadRow4 f) := by
      unfold row5ToAlg toAlg5 toGenericField5
      rw [map_mul, RingHom.comp_apply, RingHom.comp_apply, MvPolynomial.map_C, MvPolynomial.map_C]
      congr 1
      exact (Koala6978.Jet4.Descent.row4ToAlg5_eq_row5ToAlg_liftRow (leadRow4 f)).symm
    rw [heq] at hmem
    rcases hP.mem_or_mem hmem with hC | hL
    · have hfac0 : ((h.factorial : ℕ) : Geom) ≠ 0 := by
        intro h0
        have hp : Nat.Prime K1.p := (CharP.char_is_prime_or_zero K1.K K1.p).resolve_right (by decide)
        have hdvd : K1.p ∣ h.factorial := (CharP.cast_eq_zero_iff Geom K1.p h.factorial).mp h0
        have := hp.dvd_factorial.mp hdvd; omega
      have hc0 : Koala6978.Jet4.Descent.genericToAlg
          (Koala6978.Jet4.polyToGeneric ((h.factorial : ℕ) : Polynomial Geom)) ≠ 0 := by
        intro hz
        have hz1 := Koala6978.Jet4.Descent.genericToAlg_injective (hz.trans (map_zero _).symm)
        have hz2 := Koala6978.Jet4.polyToGeneric_injective (hz1.trans (map_zero _).symm)
        exact hfac0 (by simpa using congrArg (fun p : Polynomial Geom => p.coeff 0) hz2)
      exact hP.ne_top (Ideal.eq_top_of_isUnit_mem P hC ((isUnit_iff_ne_zero.mpr hc0).map MvPolynomial.C))
    · exact hlead hL
  -- Strong induction / find first `k < h` with `separant5^[k+1] f ∉ P`!
  have hfind : ∀ n ≤ h, row5ToAlg (separant5^[n] f) ∉ P →
      ∃ k < n, row5ToAlg (separant5^[k] f) ∈ P ∧ row5ToAlg (separant5 (separant5^[k] f)) ∉ P := by
    intro n; induction n with
    | zero => intro _ h0; exact absurd hfP h0
    | succ m ih =>
      intro hle hnot
      by_cases hm : row5ToAlg (separant5^[m] f) ∈ P
      · exact ⟨m, Nat.lt_succ_self m, hm, by rwa [← Function.iterate_succ_apply' separant5 m f]⟩
      · obtain ⟨k, hk, h1, h2⟩ := ih (by omega) hm
        exact ⟨k, by omega, h1, h2⟩
  exact hfind h le_rfl htop_not

/-- If `P` is a prime in `GeoJets5Alg` with `row5ToAlg f ∈ P` and `row4ToAlg5 (leadRow4 f) ∉ P`
    (`1 ≤ f.degreeOf 4 < K1.p`), then `(P.comap oldEmbedding).height < P.height`! -/
theorem ht_comap_lt_of_leadRow4_not_mem {f : Row 5} {P : Ideal GeoJets5Alg} (hP : P.IsPrime)
    (hh1 : 1 ≤ f.degreeOf 4) (hhp : f.degreeOf 4 < K1.p)
    (hfP : row5ToAlg f ∈ P) (hlead : row4ToAlg5 (leadRow4 f) ∉ P) :
    (P.comap oldEmbedding).height < P.height := by
  let I₄ := P.comap oldEmbedding
  have hI4_prime : I₄.IsPrime := hP.comap oldEmbedding
  let equivLast : GeoJets5Alg ≃ₐ[GeoField] Polynomial GeoJets :=
    (MvPolynomial.renameEquiv GeoField (finRotate 5)).trans (MvPolynomial.finSuccEquiv GeoField 4)
  have hequiv_old (q : GeoJets) : equivLast (oldEmbedding q) = Polynomial.C q := by
    change MvPolynomial.finSuccEquiv GeoField 4
      (MvPolynomial.rename (finRotate 5) (MvPolynomial.rename Fin.castSucc q)) = Polynomial.C q
    rw [MvPolynomial.rename_rename]
    have hfun : ((finRotate 5) ∘ Fin.castSucc : Fin 4 → Fin 5) = Fin.succ := by
      funext i; exact rot5_castSucc i
    rw [hfun]
    induction q using MvPolynomial.induction_on with
    | C a => simp [MvPolynomial.finSuccEquiv_apply]
    | add p₁ p₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
    | mul_X p i ih =>
      rw [map_mul, MvPolynomial.rename_X, map_mul, ih, MvPolynomial.finSuccEquiv_X_succ, ← Polynomial.C_mul]
  let π : Polynomial GeoJets →+* Polynomial (GeoJets ⧸ I₄) := Polynomial.mapRingHom (Ideal.Quotient.mk I₄)
  let Φ : GeoJets5Alg →+* Polynomial (GeoJets ⧸ I₄) := π.comp equivLast.toRingHom
  have hker_prime : (RingHom.ker Φ).IsPrime := by
    haveI : IsDomain (GeoJets ⧸ I₄) := Ideal.Quotient.isDomain I₄
    exact RingHom.ker_isPrime Φ
  have hker_le_P : RingHom.ker Φ ≤ P := by
    intro g hg
    have h0 : Φ g = 0 := hg
    -- `g` has every `y₄`-coeff in `I₄`, so `g ∈ I₄.map oldEmbedding ≤ P`!
    have hmem_map : g ∈ I₄.map oldEmbedding := by
      let p := equivLast g
      have hp : p.map (Ideal.Quotient.mk I₄) = 0 := h0
      have hcoeff : ∀ k, p.coeff k ∈ I₄ := fun k => by
        have hk := congrArg (fun q : Polynomial (GeoJets ⧸ I₄) => q.coeff k) hp
        rw [Polynomial.coeff_map, Polynomial.coeff_zero] at hk
        exact Ideal.Quotient.eq_zero_iff_mem.mp hk
      have heq_g : g = ∑ k ∈ p.support, oldEmbedding (p.coeff k) * (MvPolynomial.X (4 : Fin 5)) ^ k := by
        apply equivLast.injective
        change p = _
        rw [map_sum]
        conv_lhs => rw [Polynomial.as_sum_support p]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hX4 : equivLast (MvPolynomial.X (4 : Fin 5)) = Polynomial.X := by
          change MvPolynomial.finSuccEquiv GeoField 4 (MvPolynomial.rename (finRotate 5) (MvPolynomial.X 4)) = Polynomial.X
          rw [MvPolynomial.rename_X, rot5_four, MvPolynomial.finSuccEquiv_X_zero]
        rw [map_mul, map_pow, hequiv_old, hX4, Polynomial.C_mul_X_pow_eq_monomial]
      rw [heq_g]
      exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem oldEmbedding (hcoeff k))
    exact (Ideal.map_le_iff_le_comap.mpr le_rfl) hmem_map
  -- Show `row5ToAlg f ∉ RingHom.ker Φ` (its `y₄^h` coeff is `toGeneric (leadRow4 f) ∉ I₄`!)
  have hf_not_ker : row5ToAlg f ∉ RingHom.ker Φ := by
    intro hmem
    have h0 : (equivLast (row5ToAlg f)).coeff (f.degreeOf 4) ∈ I₄ := by
      have hp : (equivLast (row5ToAlg f)).map (Ideal.Quotient.mk I₄) = 0 := hmem
      have hk := congrArg (fun q : Polynomial (GeoJets ⧸ I₄) => q.coeff (f.degreeOf 4)) hp
      rw [Polynomial.coeff_map, Polynomial.coeff_zero] at hk
      exact Ideal.Quotient.eq_zero_iff_mem.mp hk
    -- Identify `(equivLast (row5ToAlg f)).coeff (f.degreeOf 4) = toGeneric (leadRow4 f)`!
    have hlead_eq : (equivLast (row5ToAlg f)).coeff (f.degreeOf 4) = toGeneric (leadRow4 f) := by
      ext u
      change (((MvPolynomial.finSuccEquiv GeoField 4)
        (MvPolynomial.rename (finRotate 5) (row5ToAlg f))).coeff (f.degreeOf 4)).coeff u = _
      rw [MvPolynomial.finSuccEquiv_coeff_coeff]
      unfold leadRow4 toGeneric row5ToAlg toAlg5 toGenericField5
      change ((MvPolynomial.rename (finRotate 5)
        (MvPolynomial.map Koala6978.Jet4.Descent.genericToAlg
          (MvPolynomial.map Koala6978.Jet4.polyToGeneric f))).coeff (Finsupp.cons (f.degreeOf 4) u)) =
        (MvPolynomial.map K1_13_6.genericCoeffs
          (((MvPolynomial.finSuccEquiv (Polynomial Geom) 4) (MvPolynomial.rename (finRotate 5) f)).coeff (f.degreeOf 4))).coeff u
      rw [MvPolynomial.coeff_map, MvPolynomial.finSuccEquiv_coeff_coeff]
      have hren : MvPolynomial.rename (finRotate 5)
          (MvPolynomial.map Koala6978.Jet4.Descent.genericToAlg
            (MvPolynomial.map Koala6978.Jet4.polyToGeneric f)) =
          MvPolynomial.map Koala6978.Jet4.Descent.genericToAlg
            (MvPolynomial.map Koala6978.Jet4.polyToGeneric (MvPolynomial.rename (finRotate 5) f)) := by
        rw [MvPolynomial.map_rename, MvPolynomial.map_rename]
      rw [hren, MvPolynomial.coeff_map, MvPolynomial.coeff_map]; rfl
    rw [hlead_eq] at h0
    apply hlead
    have h4eq : row4ToAlg5 (leadRow4 f) = oldEmbedding (toGeneric (leadRow4 f)) := by
      rw [Koala6978.Jet4.Descent.row4ToAlg5_eq_row5ToAlg_liftRow]
      unfold row5ToAlg toAlg5 toGenericField5 Koala6978.Jet4.AlgGeo.liftRow oldEmbedding toGeneric
      change (MvPolynomial.map Koala6978.Jet4.Descent.genericToAlg
        (MvPolynomial.map Koala6978.Jet4.polyToGeneric (MvPolynomial.rename Fin.castSucc (leadRow4 f)))) =
        MvPolynomial.rename Fin.castSucc (MvPolynomial.map K1_13_6.genericCoeffs (leadRow4 f))
      rw [MvPolynomial.map_rename, MvPolynomial.map_rename, MvPolynomial.map_map]; rfl
    rw [h4eq]; exact h0
  have hlt_ker : RingHom.ker Φ < P := lt_of_le_of_ne hker_le_P fun heq => hf_not_ker (heq.symm ▸ hfP)
  have hht_le : I₄.height ≤ (RingHom.ker Φ).height := by
    have hmap_prime : ∀ Q : Ideal GeoJets, Q.IsPrime → (Q.map oldEmbedding).IsPrime ∧ (Q.map oldEmbedding).comap oldEmbedding = Q := by
      intro Q hQp
      let πQ : Polynomial GeoJets →+* Polynomial (GeoJets ⧸ Q) := Polynomial.mapRingHom (Ideal.Quotient.mk Q)
      let ΦQ : GeoJets5Alg →+* Polynomial (GeoJets ⧸ Q) := πQ.comp equivLast.toRingHom
      haveI : IsDomain (GeoJets ⧸ Q) := Ideal.Quotient.isDomain Q
      have hkp : (RingHom.ker ΦQ).IsPrime := RingHom.ker_isPrime ΦQ
      have hcom : (RingHom.ker ΦQ).comap oldEmbedding = Q := by
        ext q
        change (equivLast (oldEmbedding q)).map (Ideal.Quotient.mk Q) = 0 ↔ q ∈ Q
        rw [hequiv_old, Polynomial.map_C, Polynomial.C_eq_zero, Ideal.Quotient.eq_zero_iff_mem]
      have heqQ : Q.map oldEmbedding = RingHom.ker ΦQ := by
        refine le_antisymm (Ideal.map_le_iff_le_comap.mpr (hcom.symm ▸ le_rfl)) fun g hg => ?_
        let p := equivLast g
        have hp : p.map (Ideal.Quotient.mk Q) = 0 := hg
        have hcoeff : ∀ k, p.coeff k ∈ Q := fun k => by
          have hk := congrArg (fun q : Polynomial (GeoJets ⧸ Q) => q.coeff k) hp
          rw [Polynomial.coeff_map, Polynomial.coeff_zero] at hk
          exact Ideal.Quotient.eq_zero_iff_mem.mp hk
        have heq_g : g = ∑ k ∈ p.support, oldEmbedding (p.coeff k) * (MvPolynomial.X (4 : Fin 5)) ^ k := by
          apply equivLast.injective; change p = _; rw [map_sum]; conv_lhs => rw [Polynomial.as_sum_support p]
          refine Finset.sum_congr rfl fun k _ => ?_
          have hX4 : equivLast (MvPolynomial.X (4 : Fin 5)) = Polynomial.X := by
            change MvPolynomial.finSuccEquiv GeoField 4 (MvPolynomial.rename (finRotate 5) (MvPolynomial.X 4)) = Polynomial.X
            rw [MvPolynomial.rename_X, rot5_four, MvPolynomial.finSuccEquiv_X_zero]
          rw [map_mul, map_pow, hequiv_old, hX4, Polynomial.C_mul_X_pow_eq_monomial]
        rw [heq_g]
        exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem oldEmbedding (hcoeff k))
      exact ⟨heqQ ▸ hkp, heqQ ▸ hcom⟩
    have hI4_eq : I₄.map oldEmbedding = RingHom.ker Φ := by
      refine le_antisymm (Ideal.map_le_iff_le_comap.mpr fun q hq => by
        change (equivLast (oldEmbedding q)).map (Ideal.Quotient.mk I₄) = 0
        rw [hequiv_old, Polynomial.map_C, Polynomial.C_eq_zero, Ideal.Quotient.eq_zero_iff_mem]; exact hq) fun g hg => ?_
      let p := equivLast g
      have hp : p.map (Ideal.Quotient.mk I₄) = 0 := hg
      have hcoeff : ∀ k, p.coeff k ∈ I₄ := fun k => by
        have hk := congrArg (fun q : Polynomial (GeoJets ⧸ I₄) => q.coeff k) hp
        rw [Polynomial.coeff_map, Polynomial.coeff_zero] at hk
        exact Ideal.Quotient.eq_zero_iff_mem.mp hk
      have heq_g : g = ∑ k ∈ p.support, oldEmbedding (p.coeff k) * (MvPolynomial.X (4 : Fin 5)) ^ k := by
        apply equivLast.injective; change p = _; rw [map_sum]; conv_lhs => rw [Polynomial.as_sum_support p]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hX4 : equivLast (MvPolynomial.X (4 : Fin 5)) = Polynomial.X := by
          change MvPolynomial.finSuccEquiv GeoField 4 (MvPolynomial.rename (finRotate 5) (MvPolynomial.X 4)) = Polynomial.X
          rw [MvPolynomial.rename_X, rot5_four, MvPolynomial.finSuccEquiv_X_zero]
        rw [map_mul, map_pow, hequiv_old, hX4, Polynomial.C_mul_X_pow_eq_monomial]
      rw [heq_g]
      exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem oldEmbedding (hcoeff k))
    rw [← hI4_eq, PrimeSpectrum.height_eq_orderHeight ⟨I₄, hI4_prime⟩,
      PrimeSpectrum.height_eq_orderHeight ⟨I₄.map oldEmbedding, (hmap_prime I₄ hI4_prime).1⟩]
    rw [Order.height]
    refine iSup₂_le fun s hs_last => ?_
    let s' : LTSeries (PrimeSpectrum GeoJets5Alg) :=
      { length := s.length
        toFun := fun i => ⟨(s i).asIdeal.map oldEmbedding, (hmap_prime _ (s i).isPrime).1⟩
        step := fun i => by
          have hlt : s i.castSucc < s i.succ := s.step i
          refine lt_of_le_of_ne (Ideal.map_mono (show (s i.castSucc).asIdeal ≤ (s i.succ).asIdeal from hlt.le)) fun heq => hlt.ne ?_
          apply PrimeSpectrum.ext
          have h1 := congrArg (Ideal.comap oldEmbedding) heq
          dsimp only at h1
          rwa [(hmap_prime _ (s i.castSucc).isPrime).2, (hmap_prime _ (s i.succ).isPrime).2] at h1 }
    exact Order.length_le_height (p := s') (x := ⟨I₄.map oldEmbedding, (hmap_prime I₄ hI4_prime).1⟩)
      (by change (s (Fin.last _)).asIdeal.map oldEmbedding ≤ I₄.map oldEmbedding; exact Ideal.map_mono hs_last)
  have hfin : (RingHom.ker Φ).height ≠ ⊤ := Koala6978.Jet4.Descent.prime_height_ne_top_5D _
  have hstep := Ideal.height_add_one_le_of_lt_of_isPrime hlt_ker
  have hlt1 : (RingHom.ker Φ).height < (RingHom.ker Φ).height + 1 := by
    rw [← ENat.coe_toNat hfin]; exact_mod_cast Nat.lt_succ_self _
  exact lt_of_le_of_lt hht_le (lt_of_lt_of_le hlt1 hstep)

/-! ### Section 4: `IsRelPrime`-Generalized `localize_I3_eq_span_four` & `bkk_case2a_4cut_77` -/

theorem localize_I3_eq_span_four_relPrime {F Q₁ Q₂ Q₃ : GeoJets5Alg}
    (hF0 : F ≠ 0) (hrel : IsRelPrime F Q₁)
    (V_good : Finset (Ideal GeoJets5Alg))
    (hQ₂ : ∀ V ∈ V_good, Q₂ ∉ V)
    (S_good : Finset (Ideal GeoJets5Alg))
    {C : Ideal GeoJets5Alg} (hC : C.IsPrime) (hCht : C.height = 4)
    (hC_V : ∀ V ∈ (Ideal.span ({F} : Set GeoJets5Alg) ⊔ Ideal.span {Q₁}).minimalPrimes, V ≤ C → V ∈ V_good)
    (hC_S : ∀ S ∈ (filterMinimalPrimes (Ideal.span ({F} : Set GeoJets5Alg) ⊔ Ideal.span {Q₁}) V_good ⊔
      Ideal.span {Q₂}).minimalPrimes, S ≤ C → S ∈ S_good) :
    let I₁ := Ideal.span ({F} : Set GeoJets5Alg) ⊔ Ideal.span {Q₁}
    let J₁ := filterMinimalPrimes I₁ V_good
    let I₂ := J₁ ⊔ Ideal.span {Q₂}
    let J₂ := filterMinimalPrimes I₂ S_good
    let I₃ := J₂ ⊔ Ideal.span {Q₃}
    I₃.map (algebraMap GeoJets5Alg (Localization.AtPrime C)) =
      (Ideal.span (Set.range ![F, Q₁, Q₂, Q₃])).map (algebraMap GeoJets5Alg (Localization.AtPrime C)) := by
  intro I₁ J₁ I₂ J₂ I₃
  let R := Localization.AtPrime C
  let φ := algebraMap GeoJets5Alg R
  have hI₁_eq : I₁.map φ = Ideal.span ({φ F, φ Q₁} : Set R) := by
    rw [Ideal.map_sup, Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton,
      ← Ideal.span_union, Set.singleton_union]
  have hφF_reg : IsSMulRegular R (φ F) :=
    (IsLeftCancelMulZero.mul_left_cancel_of_ne_zero (by
      intro h0
      exact hF0 (IsLocalization.injective (M := C.primeCompl) R (fun _ hs =>
        mem_nonZeroDivisors_of_ne_zero fun h => hs (h ▸ C.zero_mem)) (h0.trans (map_zero φ).symm)))).isSMulRegular
  have hφQ₁_reg : IsSMulRegular (QuotSMulTop (φ F) R) (φ Q₁) := by
    have hpF : (φ F • (⊤ : Submodule R R) : Submodule R R) = Ideal.span ({φ F} : Set R) := by
      rw [← Submodule.ideal_span_singleton_smul, Ideal.smul_eq_mul, Ideal.mul_top]
    apply ((Submodule.quotEquivOfEq _ _ hpF).isSMulRegular_congr (φ Q₁)).mpr
    rw [isSMulRegular_quotient_iff_mem_of_smul_mem]
    intro y hy
    obtain ⟨⟨u, s⟩, hus⟩ := IsLocalization.surj C.primeCompl y
    dsimp only at hus; change y * φ s.1 = φ u at hus
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp hy
    obtain ⟨⟨v, t⟩, hvt⟩ := IsLocalization.surj C.primeCompl w
    dsimp only at hvt; change w * φ t.1 = φ v at hvt
    have hmul : φ (Q₁ * u * t.1) = φ (F * v * s.1) := by
      rw [map_mul, map_mul, map_mul, map_mul, ← hus, ← hvt]
      calc φ Q₁ * (y * φ s.1) * φ t.1 = (φ Q₁ • y) * φ s.1 * φ t.1 := by rw [smul_eq_mul]; ring
        _ = (φ F * w) * φ s.1 * φ t.1 := by rw [hw]
        _ = φ F * (w * φ t.1) * φ s.1 := by ring
    obtain ⟨⟨c, hc⟩, hceq⟩ := IsLocalization.exists_of_eq (M := C.primeCompl) hmul
    have hFdvd : F ∣ Q₁ * (c * u * t.1) := ⟨c * v * s.1, by linear_combination hceq⟩
    obtain ⟨q, hq⟩ := hrel.dvd_of_dvd_mul_left hFdvd
    have hunit_all := (IsLocalization.map_units R (⟨c, hc⟩ : C.primeCompl)).mul
      ((IsLocalization.map_units R s).mul (IsLocalization.map_units R t))
    refine Ideal.mem_span_singleton.mpr ⟨φ q * ↑hunit_all.unit⁻¹, ?_⟩
    have heq2 : φ c * (y * φ s.1) * φ t.1 = φ F * φ q := by
      rw [hus, ← map_mul, ← map_mul, ← map_mul]; exact congrArg φ hq
    apply hunit_all.mul_right_cancel
    calc y * (φ c * (φ s.1 * φ t.1)) = φ c * (y * φ s.1) * φ t.1 := by ring
      _ = φ F * φ q := heq2
      _ = φ F * (φ q * ↑hunit_all.unit⁻¹) * (φ c * (φ s.1 * φ t.1)) := by
          rw [mul_assoc, mul_assoc, hunit_all.val_inv_mul, mul_one]
  have hI₁_ht_ge2 : ∀ P_loc : Ideal R, P_loc.IsPrime → I₁.map φ ≤ P_loc → 2 ≤ P_loc.height := by
    intro P_loc hPp hle
    let V := P_loc.comap φ
    have hVprime : V.IsPrime := hPp.comap φ
    have hVleC : V ≤ C := fun g hg => by
      by_contra hgC
      exact hPp.ne_top (Ideal.eq_top_of_isUnit_mem P_loc hg
        (IsLocalization.map_units R (⟨g, hgC⟩ : C.primeCompl)))
    have hI₁V : I₁ ≤ V := Ideal.le_comap_map.trans (Ideal.comap_mono hle)
    have hFV : F ∈ V := hI₁V (Ideal.mem_sup_left (Ideal.subset_span (Set.mem_singleton F)))
    have hQ₁V : Q₁ ∈ V := hI₁V (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton Q₁)))
    obtain ⟨P0, hP0min, hP0V⟩ := Ideal.exists_minimalPrimes_le (I := Ideal.span ({F} : Set GeoJets5Alg))
      ((Ideal.span_singleton_le_iff_mem _).mpr hFV)
    haveI : P0.IsPrime := hP0min.1.1
    have hP0_ne_bot : (⊥ : Ideal GeoJets5Alg) < P0 :=
      bot_lt_iff_ne_bot.mpr fun h => hF0 (Ideal.mem_bot.mp (h ▸ hP0min.1.2 (Ideal.subset_span (Set.mem_singleton F))))
    -- Show `Q₁ ∉ P0`: `P0` is a minimal prime of `(F)` in a UFD, so `P0 = (F₀)` with `F₀ ∣ F` irreducible, hence `F₀ ∤ Q₁`!
    have hQ₁_not_P0 : Q₁ ∉ P0 := by
      intro hQ₁P0
      -- Factor `F` into irreducibles; since `P0` is prime and `F ∈ P0`, some irreducible `F₀ ∣ F` is in `P0`,
      -- and by minimality `P0 = span {F₀}`, so `F₀ ∣ Q₁`, contradicting `IsRelPrime F Q₁`!
      have hFu : ¬ IsUnit F := fun hu => hVprime.ne_top (Ideal.eq_top_of_isUnit_mem V hFV hu)
      obtain ⟨F₀, hF₀irr, hF₀dvd, hF₀P0⟩ : ∃ F₀, Irreducible F₀ ∧ F₀ ∣ F ∧ F₀ ∈ P0 := by
        obtain ⟨fs, hfs_irr, hfs_assoc⟩ := UniqueFactorizationMonoid.exists_prime_factors F hF0
        obtain ⟨u, hu⟩ := hfs_assoc
        have hprodP0 : fs.prod ∈ P0 := by
          have hmem : fs.prod * (u : GeoJets5Alg) ∈ P0 := hu.symm ▸ hP0min.1.2 (Ideal.subset_span (Set.mem_singleton F))
          exact (hP0min.1.1.mem_or_mem hmem).resolve_right fun h =>
            hP0min.1.1.ne_top (Ideal.eq_top_of_isUnit_mem P0 h u.isUnit)
        have hprod_prime : ∀ (s : Multiset GeoJets5Alg), s.prod ∈ P0 → ∃ p ∈ s, p ∈ P0 := by
          intro s; induction s using Multiset.induction_on with
          | empty => intro h1; exact absurd (Ideal.eq_top_of_isUnit_mem P0 h1 isUnit_one) hP0min.1.1.ne_top
          | cons a s ih =>
            intro h; rw [Multiset.prod_cons] at h
            rcases hP0min.1.1.mem_or_mem h with ha | hs
            · exact ⟨a, Multiset.mem_cons_self a s, ha⟩
            · obtain ⟨p, hp, hp0⟩ := ih hs; exact ⟨p, Multiset.mem_cons_of_mem hp, hp0⟩
        obtain ⟨p, hpfs, hpP0⟩ := hprod_prime fs hprodP0
        exact ⟨p, (hfs_irr p hpfs).irreducible, (Multiset.dvd_prod hpfs).trans ⟨u, hu.symm⟩, hpP0⟩
      have hsp_prime : (Ideal.span ({F₀} : Set GeoJets5Alg)).IsPrime :=
        (Ideal.span_singleton_prime hF₀irr.ne_zero).mpr (UniqueFactorizationMonoid.irreducible_iff_prime.mp hF₀irr)
      have hle_sp : Ideal.span ({F} : Set GeoJets5Alg) ≤ Ideal.span ({F₀} : Set GeoJets5Alg) :=
        (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_span_singleton.mpr hF₀dvd)
      have hP0_eq : P0 = Ideal.span ({F₀} : Set GeoJets5Alg) :=
        le_antisymm (hP0min.2 ⟨hsp_prime, hle_sp⟩ ((Ideal.span_singleton_le_iff_mem _).mpr hF₀P0))
          ((Ideal.span_singleton_le_iff_mem _).mpr hF₀P0)
      have hF₀Q₁ : F₀ ∣ Q₁ := Ideal.mem_span_singleton.mp (hP0_eq ▸ hQ₁P0)
      exact hF₀irr.not_isUnit (hrel hF₀dvd hF₀Q₁)
    have hP0_lt_V : P0 < V := lt_of_le_of_ne hP0V fun heq => hQ₁_not_P0 (heq.symm ▸ hQ₁V)
    have h1 : (1 : ℕ∞) ≤ P0.height := by simpa [Ideal.height_bot] using Ideal.height_add_one_le_of_lt_of_isPrime hP0_ne_bot
    have h2 : (2 : ℕ∞) ≤ V.height := (add_le_add_left h1 1).trans (Ideal.height_add_one_le_of_lt_of_isPrime hP0_lt_V)
    have hmap_comap : ∀ J : Ideal R, (J.comap φ).map φ = J := fun J => by
      refine le_antisymm Ideal.map_comap_le fun y hy => ?_
      obtain ⟨⟨u, s⟩, hus⟩ := IsLocalization.surj C.primeCompl y
      dsimp only at hus
      have hu : u ∈ J.comap φ := by
        change φ u ∈ J; rw [← hus]; exact J.mul_mem_right _ hy
      have hs := IsLocalization.map_units R s
      have hy_eq : y = φ u * ↑hs.unit⁻¹ := by
        apply hs.mul_right_cancel
        change y * φ s.1 = (φ u * ↑hs.unit⁻¹) * φ s.1
        rw [mul_assoc, hs.val_inv_mul, mul_one, hus]
      rw [hy_eq]; exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem φ hu)
    have hVP : V.height = P_loc.height := by
      rw [← hmap_comap P_loc]
      exact (IsLocalization.height_map_of_disjoint C.primeCompl V
        (Set.disjoint_left.mpr fun s hs hsV => hs (hVleC hsV))).symm
    exact hVP ▸ h2
  have hJ₁_loc : J₁.map φ = I₁.map φ := by
    refine localize_filterMinimalPrimes_eq hC_V fun P_loc hPass => ?_
    have hPprime : P_loc.IsPrime := hPass.1
    have hht2 : P_loc.height ≤ 2 := unmixed_pair_atPrime hC hCht hφF_reg hφQ₁_reg (by rwa [← hI₁_eq])
    obtain ⟨_, x0, hx0⟩ := isAssociatedPrime_iff.mp hPass
    have hI₁_le : I₁.map φ ≤ P_loc := fun z hz => by
      rw [hx0, Submodule.mem_colon_singleton]
      obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective x0
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_right u _ hz)
    refine ⟨⟨hPprime, hI₁_le⟩, fun Q hQ hQP => ?_⟩
    haveI : Q.IsPrime := hQ.1
    exact (Ideal.eq_of_le_of_height_le Q hQP (hht2.trans (hI₁_ht_ge2 Q hQ.1 hQ.2))).symm.le
  have hI₂_eq : I₂.map φ = Ideal.span ({φ F, φ Q₁, φ Q₂} : Set R) := by
    change (J₁ ⊔ Ideal.span {Q₂}).map φ = _
    rw [Ideal.map_sup, hJ₁_loc, hI₁_eq, Ideal.map_span, Set.image_singleton, ← Ideal.span_union]
    congr 1; ext z; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  have hφQ₂_quot : IsSMulRegular (R ⧸ Ideal.span ({φ F, φ Q₁} : Set R)) (φ Q₂) := by
    by_contra hnot
    have hmem_un : φ Q₂ ∈ ⋃ P_loc ∈ associatedPrimes R (R ⧸ Ideal.span ({φ F, φ Q₁} : Set R)), (P_loc : Set R) := by
      rw [biUnion_associatedPrimes_eq_compl_regular R (R ⧸ Ideal.span ({φ F, φ Q₁} : Set R))]; exact hnot
    simp only [Set.mem_iUnion, SetLike.mem_coe] at hmem_un
    obtain ⟨P_loc, hPass', hQ₂P⟩ := hmem_un
    have hPass : P_loc ∈ associatedPrimes R (R ⧸ I₁.map φ) := by rwa [hI₁_eq]
    have hPprime : P_loc.IsPrime := hPass.1
    have hht2 : P_loc.height ≤ 2 := unmixed_pair_atPrime hC hCht hφF_reg hφQ₁_reg hPass'
    obtain ⟨_, x0, hx0⟩ := isAssociatedPrime_iff.mp hPass
    have hI₁_le : I₁.map φ ≤ P_loc := fun z hz => by
      rw [hx0, Submodule.mem_colon_singleton]
      obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective x0
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_right u _ hz)
    have hPmin : P_loc ∈ (I₁.map φ).minimalPrimes :=
      ⟨⟨hPprime, hI₁_le⟩, fun Q hQ hQP => by
        haveI : Q.IsPrime := hQ.1
        exact (Ideal.eq_of_le_of_height_le Q hQP (hht2.trans (hI₁_ht_ge2 Q hQ.1 hQ.2))).symm.le⟩
    let V := P_loc.comap φ
    have hVleC : V ≤ C := fun g hg => by
      by_contra hgC; exact hPprime.ne_top (Ideal.eq_top_of_isUnit_mem P_loc hg
        (IsLocalization.map_units R (⟨g, hgC⟩ : C.primeCompl)))
    have hVmin : V ∈ I₁.minimalPrimes := by
      refine ⟨⟨hPprime.comap φ, Ideal.le_comap_map.trans (Ideal.comap_mono hI₁_le)⟩, fun Q hQ hQV => ?_⟩
      have hQleC : Q ≤ C := hQV.trans hVleC
      have hQdisj : Disjoint (C.primeCompl : Set GeoJets5Alg) (Q : Set GeoJets5Alg) :=
        Set.disjoint_left.mpr fun s hs hsQ => hs (hQleC hsQ)
      have hQp : (Q.map φ).IsPrime := IsLocalization.isPrime_of_isPrime_disjoint C.primeCompl R Q hQ.1 hQdisj
      have hmap_comap : (P_loc.comap φ).map φ = P_loc := by
        refine le_antisymm Ideal.map_comap_le fun y hy => ?_
        obtain ⟨⟨u, s⟩, hus⟩ := IsLocalization.surj C.primeCompl y
        dsimp only at hus
        have hu : u ∈ P_loc.comap φ := by change φ u ∈ P_loc; rw [← hus]; exact P_loc.mul_mem_right _ hy
        have hs := IsLocalization.map_units R s
        have hy_eq : y = φ u * ↑hs.unit⁻¹ := by
          apply hs.mul_right_cancel
          change y * φ s.1 = (φ u * ↑hs.unit⁻¹) * φ s.1
          rw [mul_assoc, hs.val_inv_mul, mul_one, hus]
        rw [hy_eq]; exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem φ hu)
      have hcomap_map_Q : (Q.map φ).comap φ = Q := by
        refine le_antisymm (fun x hx => ?_) Ideal.le_comap_map
        obtain ⟨s, hs, hsx⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff C.primeCompl R Q x).mp hx
        exact (hQ.1.mem_or_mem hsx).resolve_left fun hsQ => Set.disjoint_left.mp hQdisj hs hsQ
      have hle_loc := hPmin.2 ⟨hQp, Ideal.map_mono hQ.2⟩ ((Ideal.map_mono hQV).trans hmap_comap.le)
      exact (Ideal.comap_mono hle_loc).trans hcomap_map_Q.le
    exact hQ₂ V (hC_V V hVmin hVleC) hQ₂P
  have hI₂_ht_ge3 : ∀ P_loc : Ideal R, P_loc.IsPrime → I₂.map φ ≤ P_loc → 3 ≤ P_loc.height := by
    intro P_loc hPp hle
    have hI₁_le : I₁.map φ ≤ P_loc := (hJ₁_loc ▸ Ideal.map_mono (le_sup_left : J₁ ≤ I₂)).trans hle
    have hQ₂_mem : φ Q₂ ∈ P_loc := hle (Ideal.mem_map_of_mem φ (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton Q₂))))
    obtain ⟨P1, hP1min, hP1le⟩ := Ideal.exists_minimalPrimes_le hI₁_le
    haveI : P1.IsPrime := hP1min.1.1
    have hP1_ht : 2 ≤ P1.height := hI₁_ht_ge2 P1 hP1min.1.1 hP1min.1.2
    have hQ₂_not_P1 : φ Q₂ ∉ P1 := by
      intro hmem
      let V := P1.comap φ
      have hVleC : V ≤ C := fun g hg => by
        by_contra hgC; exact hP1min.1.1.ne_top (Ideal.eq_top_of_isUnit_mem P1 hg
          (IsLocalization.map_units R (⟨g, hgC⟩ : C.primeCompl)))
      have hVmin : V ∈ I₁.minimalPrimes := by
        refine ⟨⟨hP1min.1.1.comap φ, Ideal.le_comap_map.trans (Ideal.comap_mono hP1min.1.2)⟩, fun Q hQ hQV => ?_⟩
        have hQdisj : Disjoint (C.primeCompl : Set GeoJets5Alg) (Q : Set GeoJets5Alg) :=
          Set.disjoint_left.mpr fun s hs hsQ => hs ((hQV.trans hVleC) hsQ)
        have hQp : (Q.map φ).IsPrime := IsLocalization.isPrime_of_isPrime_disjoint C.primeCompl R Q hQ.1 hQdisj
        have hmap_comap1 : (P1.comap φ).map φ = P1 := by
          refine le_antisymm Ideal.map_comap_le fun y hy => ?_
          obtain ⟨⟨u, s⟩, hus⟩ := IsLocalization.surj C.primeCompl y
          dsimp only at hus
          have hu : u ∈ P1.comap φ := by change φ u ∈ P1; rw [← hus]; exact P1.mul_mem_right _ hy
          have hs := IsLocalization.map_units R s
          have hy_eq : y = φ u * ↑hs.unit⁻¹ := by
            apply hs.mul_right_cancel
            change y * φ s.1 = (φ u * ↑hs.unit⁻¹) * φ s.1
            rw [mul_assoc, hs.val_inv_mul, mul_one, hus]
          rw [hy_eq]; exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem φ hu)
        have hcomap_map_Q : (Q.map φ).comap φ = Q := by
          refine le_antisymm (fun x hx => ?_) Ideal.le_comap_map
          obtain ⟨s, hs, hsx⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff C.primeCompl R Q x).mp hx
          exact (hQ.1.mem_or_mem hsx).resolve_left fun hsQ => Set.disjoint_left.mp hQdisj hs hsQ
        have hle_loc := hP1min.2 ⟨hQp, Ideal.map_mono hQ.2⟩ ((Ideal.map_mono hQV).trans hmap_comap1.le)
        exact (Ideal.comap_mono hle_loc).trans hcomap_map_Q.le
      exact hQ₂ V (hC_V V hVmin hVleC) hmem
    have hP1_lt : P1 < P_loc := lt_of_le_of_ne hP1le fun heq => hQ₂_not_P1 (heq ▸ hQ₂_mem)
    exact (add_le_add hP1_ht le_rfl).trans (Ideal.height_add_one_le_of_lt_of_isPrime hP1_lt)
  have hJ₂_loc : J₂.map φ = I₂.map φ := by
    have e2 : (R ⧸ Ideal.span ({φ F, φ Q₁} : Set R)) ≃ₗ[R] QuotSMulTop (φ Q₁) (QuotSMulTop (φ F) R) := by
      have hfirst : (Ideal.ofList [φ F, φ Q₁] • (⊤ : Submodule R R)) = Ideal.span ({φ F, φ Q₁} : Set R) := by
        rw [Ideal.smul_eq_mul, Ideal.mul_top, Ideal.ofList_cons, Ideal.ofList_singleton, Ideal.span_insert]
      have hsecond : (Ideal.ofList [φ Q₁] • (⊤ : Submodule R (QuotSMulTop (φ F) R))) = φ Q₁ • ⊤ := by
        rw [Ideal.ofList_singleton, Submodule.ideal_span_singleton_smul]
      have e' := Submodule.quotOfListConsSMulTopEquivQuotSMulTopInner R (φ F) [φ Q₁]
      rwa [hfirst, hsecond] at e'
    have hφQ₂_reg : IsSMulRegular (QuotSMulTop (φ Q₁) (QuotSMulTop (φ F) R)) (φ Q₂) :=
      (e2.isSMulRegular_congr (φ Q₂)).mp hφQ₂_quot
    refine localize_filterMinimalPrimes_eq hC_S fun P_loc hPass => ?_
    have hPprime : P_loc.IsPrime := hPass.1
    have hht3 : P_loc.height ≤ 3 := unmixed_triple_atPrime hC hCht hφF_reg hφQ₁_reg hφQ₂_reg (by rwa [← hI₂_eq])
    obtain ⟨_, x0, hx0⟩ := isAssociatedPrime_iff.mp hPass
    have hI₂_le : I₂.map φ ≤ P_loc := fun z hz => by
      rw [hx0, Submodule.mem_colon_singleton]
      obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective x0
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_right u _ hz)
    refine ⟨⟨hPprime, hI₂_le⟩, fun Q hQ hQP => ?_⟩
    haveI : Q.IsPrime := hQ.1
    exact (Ideal.eq_of_le_of_height_le Q hQP (hht3.trans (hI₂_ht_ge3 Q hQ.1 hQ.2))).symm.le
  change (J₂ ⊔ Ideal.span {Q₃}).map φ = _
  rw [Ideal.map_sup, hJ₂_loc, hI₂_eq, Ideal.map_span, Set.image_singleton, ← Ideal.span_union,
    Ideal.map_span]
  congr 1; ext z
  simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_image, Set.mem_range]
  constructor
  · rintro ((rfl | rfl | rfl) | rfl)
    · exact ⟨F, ⟨0, rfl⟩, rfl⟩
    · exact ⟨Q₁, ⟨1, rfl⟩, rfl⟩
    · exact ⟨Q₂, ⟨2, rfl⟩, rfl⟩
    · exact ⟨Q₃, ⟨3, rfl⟩, rfl⟩
  · rintro ⟨x, ⟨i, rfl⟩, rfl⟩
    fin_cases i
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr (Or.inl rfl))
    · exact Or.inl (Or.inr (Or.inr rfl))
    · exact Or.inr rfl

private theorem comap_maximalIdeal_atPrime_5d (P : Ideal GeoJets5Alg) [P.IsPrime] :
    (IsLocalRing.maximalIdeal (Localization.AtPrime P)).comap
      (algebraMap GeoJets5Alg (Localization.AtPrime P)) = P := by
  ext x; simp only [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  rw [IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime P) P x]
  exact not_not

private theorem evalAlg5_eq_zero_of_orderAtAlg5_5d {Q : GeoJets5Alg} {S : Polynomial Geom} {L : ℕ}
    (hord : OrderAtAlg5 Q S L) (hL : 1 ≤ L) : evalAlg5 S Q = 0 := by
  have h0 : (0 : Fin 5 →₀ ℕ) ∉ (Koala6978.Jet4.AlgGeo.shiftPoly (jetPoint5Alg S) Q).support := fun hm => by
    have h1 : L ≤ 0 := by simpa [multiOrder] using hord 0 hm
    omega
  have hc0 : (Koala6978.Jet4.AlgGeo.shiftPoly (jetPoint5Alg S) Q).coeff 0 = 0 := MvPolynomial.notMem_support_iff.mp h0
  have heval : evalAlg5 S Q = (Koala6978.Jet4.AlgGeo.shiftPoly (jetPoint5Alg S) Q).coeff 0 := by
    rw [← MvPolynomial.constantCoeff_eq, ← MvPolynomial.eval_zero]
    have hc : (MvPolynomial.eval (0 : Fin 5 → GeoField)).comp
        (Koala6978.Jet4.AlgGeo.shiftPoly (jetPoint5Alg S)).toRingHom = evalAlg5 S := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [Koala6978.Jet4.AlgGeo.shiftPoly, evalAlg5]
      · intro i; simp [Koala6978.Jet4.AlgGeo.shiftPoly, evalAlg5]
    exact (RingHom.congr_fun hc Q).symm
  exact heval.trans hc0

private theorem point_degree6_5d_cut {caps : Fin 5 → BJHCap}
    (z : Fin 5 → GeoField) :
    mixedDegree6 (capFamily6 caps) (pointIdeal z) ∅ = 1 := by
  rw [Koala6978.Jet4.Case2C.mixedDegree6_empty]
  let A := Low48BentCycle.diagonalExponents (capFamily6 caps) (K1_13_6_2_4_1.positiveDiagonal ∅)
  let φ := (MvPolynomial.aeval z).comp (MvPolynomial.monomialMap GeoField A)
  have hφ : Function.Surjective φ := fun a => ⟨MvPolynomial.C a, φ.commutes a⟩
  have heq : (pointIdeal z).comap (MvPolynomial.monomialMap GeoField A) = RingHom.ker φ := rfl
  let e := Ideal.quotientKerAlgEquivOfSurjective hφ
  let _ := Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective
  unfold Low48BentCycle.mixedDegree
  simp only [Finset.powerset_empty, Finset.sum_singleton, Finset.card_empty, tsub_self,
    pow_zero, one_mul, div_one]
  change (MvPolynomial.affineHilbertPolynomial
    ((pointIdeal z).comap (MvPolynomial.monomialMap GeoField A))).coeff 0 = 1
  rw [heq, MvPolynomial.affineHilbertPolynomial_eq_C_finrank, Polynomial.coeff_C_zero,
    e.toLinearEquiv.finrank_eq, Module.finrank_self, Nat.cast_one]

private theorem evalGeneric5_valueCut5_iff_5d {L : ℕ} (hLp : L ≤ K1.p) (f : Row 5)
    (x a : K) (S : Polynomial K) (hS : S.natDegree < L)
    (hvan : atJet f (extend S) = 0) (hreg : RegularAt5 f (extend S)) :
    evalGeneric5 (extend S) (valueCut5 L f x a) = 0 ↔ S.eval x = a := by
  let constants5 : Geom →+* K1_13_6.GenericField := Koala6978.Jet4.polyToGeneric.comp Polynomial.C
  let center5 : K1_13_6.GenericField := Koala6978.Jet4.polyToGeneric Polynomial.X
  have hconst_inj : Function.Injective constants5 :=
    Koala6978.Jet4.polyToGeneric_injective.comp Polynomial.C_injective
  have heval_center (q : Polynomial Geom) : (q.map constants5).eval center5 = Koala6978.Jet4.polyToGeneric q := by
    induction q using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ => simp [Polynomial.map_add, ih₁, ih₂]
    | monomial n c =>
      rw [Polynomial.map_monomial, Polynomial.eval_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
        map_mul, map_pow]; rfl
  have hden : atJet (chartDenom5 L f) (extend S) = atJet (separant5 f) (extend S) ^ (2 * L) := by
    unfold chartDenom5 atJet; rw [map_pow]
  have hden_ne : evalGeneric5 (extend S) (toGenericField5 (chartDenom5 L f)) ≠ 0 := by
    rw [Koala6978.Jet4.evalGeneric5_toGenericField5, map_ne_zero_iff _ Koala6978.Jet4.polyToGeneric_injective, hden]
    exact pow_ne_zero _ hreg
  have hfact_ne : ∀ {k : ℕ}, k < K1.p → (k.factorial : Geom) ≠ 0 := by
    intro k hk h0
    have hp : Nat.Prime K1.p := (CharP.char_is_prime_or_zero K K1.p).resolve_right (by decide)
    have hdvd : K1.p ∣ k.factorial := (CharP.cast_eq_zero_iff Geom K1.p k.factorial).mp h0
    have hle : K1.p ≤ k := hp.dvd_factorial.mp hdvd
    omega
  have hord_hasse (n : ℕ) :
      Polynomial.derivative^[n] (extend S) =
        Polynomial.C (n.factorial : Geom) * Polynomial.hasseDeriv n (extend S) := by
    ext m
    rw [Polynomial.coeff_iterate_derivative, Polynomial.coeff_C_mul, Polynomial.hasseDeriv_coeff,
      Nat.descFactorial_eq_factorial_mul_choose]
    simp only [nsmul_eq_mul, Nat.cast_mul, mul_assoc]
  have hrec : ∀ i : Fin L,
      evalGeneric5 (extend S) (toGenericField5 (chartNum5 L f i)) =
        evalGeneric5 (extend S) (toGenericField5 (chartDenom5 L f)) *
          Koala6978.Jet4.polyToGeneric (Polynomial.hasseDeriv i.val (extend S)) := by
    intro i
    rw [Koala6978.Jet4.evalGeneric5_toGenericField5, Koala6978.Jet4.evalGeneric5_toGenericField5, ← map_mul]
    apply congrArg Koala6978.Jet4.polyToGeneric
    unfold chartNum5
    split_ifs with hlt
    · unfold atJet; rw [map_mul, MvPolynomial.eval_X]; rfl
    · unfold atJet; rw [map_mul, map_mul, map_pow, MvPolynomial.eval_C]
      change Polynomial.C (i.val.factorial : Geom)⁻¹ *
          (atJet (separant5 f) (extend S) ^ (2 * (L - i.val)) *
            atJet (jetNumerator5 f i.val) (extend S)) = _
      rw [Koala6978.Jet4.AlgGeo.eval_jetNumerator5 f (extend S) hvan i.val, hord_hasse]
      have hinv : Polynomial.C (i.val.factorial : Geom)⁻¹ * Polynomial.C (i.val.factorial : Geom) = 1 := by
        rw [← map_mul, inv_mul_cancel₀ (hfact_ne (i.isLt.trans_le hLp)), map_one]
      have hpow : 2 * (L - i.val) + 2 * i.val = 2 * L := by
        rw [← Nat.mul_add, Nat.sub_add_cancel i.isLt.le]
      calc Polynomial.C (i.val.factorial : Geom)⁻¹ *
              (atJet (separant5 f) (extend S) ^ (2 * (L - i.val)) *
                (atJet (separant5 f) (extend S) ^ (2 * i.val) *
                  (Polynomial.C (i.val.factorial : Geom) * Polynomial.hasseDeriv i.val (extend S))))
          = (Polynomial.C (i.val.factorial : Geom)⁻¹ * Polynomial.C (i.val.factorial : Geom)) *
              ((atJet (separant5 f) (extend S) ^ (2 * (L - i.val)) *
                atJet (separant5 f) (extend S) ^ (2 * i.val)) *
                Polynomial.hasseDeriv i.val (extend S)) := by ring
        _ = atJet (chartDenom5 L f) (extend S) * Polynomial.hasseDeriv i.val (extend S) := by
            rw [hinv, one_mul, ← pow_add, hpow, hden]
  have hdeg : (extend S).natDegree < L := Polynomial.natDegree_map_le.trans_lt hS
  have hval : (∑ i : Fin L, Koala6978.Jet4.polyToGeneric (Polynomial.hasseDeriv i.val (extend S)) *
      (constants5 (K1_13.embed x) - center5) ^ i.val) = constants5 (K1_13.embed (S.eval x)) := by
    let P := (extend S).map constants5
    have hdegP : (Polynomial.taylor center5 P).natDegree < L := by
      rw [Polynomial.natDegree_taylor]; exact Polynomial.natDegree_map_le.trans_lt hdeg
    have hcoeff (i : ℕ) : (Polynomial.taylor center5 P).coeff i =
        Koala6978.Jet4.polyToGeneric (Polynomial.hasseDeriv i (extend S)) := by
      rw [Polynomial.taylor_coeff]
      change (Polynomial.hasseDeriv i ((extend S).map constants5)).eval center5 = _
      rw [Polynomial.hasseDeriv_map, heval_center]
    have heval := (Polynomial.taylor center5 P).eval_eq_sum_range' hdegP (constants5 (K1_13.embed x) - center5)
    rw [← Fin.sum_univ_eq_sum_range] at heval
    simp only [hcoeff] at heval
    rw [Polynomial.taylor_eval_sub,
      show P.eval (constants5 (K1_13.embed x)) = constants5 ((extend S).eval (K1_13.embed x)) from
        Polynomial.eval_map_apply constants5 (K1_13.embed x),
      Polynomial.eval_map_apply] at heval
    exact heval.symm
  have hsum :
      (∑ i : Fin L, (constants5 (K1_13.embed x) - center5) ^ i.val *
        (evalGeneric5 (extend S) (toGenericField5 (chartDenom5 L f)) *
          Koala6978.Jet4.polyToGeneric (Polynomial.hasseDeriv i.val (extend S)))) =
      evalGeneric5 (extend S) (toGenericField5 (chartDenom5 L f)) * constants5 (K1_13.embed (S.eval x)) := by
    rw [← hval, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  unfold valueCut5
  simp only [map_add, map_sum, map_mul, evalGeneric5, MvPolynomial.eval_C]
  change (-constants5 (K1_13.embed a)) * evalGeneric5 (extend S) (toGenericField5 (chartDenom5 L f)) +
      (∑ i : Fin L, (constants5 (K1_13.embed x) - center5) ^ i.val *
        evalGeneric5 (extend S) (toGenericField5 (chartNum5 L f i))) = 0 ↔ _
  simp only [hrec, hsum]
  rw [show -constants5 (K1_13.embed a) * evalGeneric5 (extend S) (toGenericField5 (chartDenom5 L f)) +
        evalGeneric5 (extend S) (toGenericField5 (chartDenom5 L f)) * constants5 (K1_13.embed (S.eval x)) =
      evalGeneric5 (extend S) (toGenericField5 (chartDenom5 L f)) *
        (constants5 (K1_13.embed (S.eval x)) - constants5 (K1_13.embed a)) by ring,
    mul_eq_zero, or_iff_right hden_ne, sub_eq_zero, hconst_inj.eq_iff,
    (K1_13.embed : K →+* Geom).injective.eq_iff]

/-- **5D BKK 4-Cut Bound for `Case 2a` (`bkk_case2a_4cut_77`):**
    Given `f : Row 5` (`1 ≤ hf ≤ 10`, `b ≤ 93`, `j ≤ 47`, `4 * hf ≤ j`), `Q₁, Q₂, Q₃ : GeoJets5Alg`
    in `cPR = (4024, 1679, 0)` with orders `(43, 23, 23)` and `IsRelPrime (row5ToAlg f) Q₁`,
    avoiding bad 3-folds `V ∉ V_good` and bad surfaces `S ∉ S_good`, and `atJet (leadRow4 f) ≠ 0`,
    proves `Γ.card ≤ case2aRegCost b j hf`! -/
theorem bkk_case2a_4cut_77 {w : I → K} {Γ : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w Γ s)
    {b j : ℕ} (f : Row 5) (hf0 : f ≠ 0)
    (hh1 : 1 ≤ f.degreeOf 4) (hh10 : f.degreeOf 4 ≤ 10)
    (hfb : f.totalDegree ≤ b) (hfj : indexDegree f ≤ j) (h4h : 4 * f.degreeOf 4 ≤ j)
    (hon_f : ∀ γ ∈ Γ, atJet f (extend (s γ)) = 0)
    (hlead : ∀ γ ∈ Γ, atJet (leadRow4 f) (extend (s γ)) ≠ 0)
    (Q₁ Q₂ Q₃ : GeoJets5Alg)
    (hrel : IsRelPrime (row5ToAlg f) Q₁)
    (hQ₁all : ∀ m ∈ Q₁.support, Allowed3 (4024, 1679, 0) m)
    (hQ₂all : ∀ m ∈ Q₂.support, Allowed3 (10667, 4667, 0) m)
    (hQ₃all : ∀ m ∈ Q₃.support, Allowed3 (10667, 4667, 0) m)
    (hord₁ : ∀ γ ∈ Γ, OrderAtAlg5 Q₁ (extend (s γ)) 43)
    (hord₂ : ∀ γ ∈ Γ, OrderAtAlg5 Q₂ (extend (s γ)) 61)
    (hord₃ : ∀ γ ∈ Γ, OrderAtAlg5 Q₃ (extend (s γ)) 61)
    (V_good : Finset (Ideal GeoJets5Alg))
    (hQ₂ : ∀ V ∈ V_good, Q₂ ∉ V)
    (S_good : Finset (Ideal GeoJets5Alg))
    (hQ₃ : ∀ S ∈ S_good, Q₃ ∉ S)
    (havoidV : ∀ γ ∈ Γ, ∀ V ∈ (Ideal.span ({row5ToAlg f} : Set GeoJets5Alg) ⊔ Ideal.span {Q₁}).minimalPrimes,
      V ∉ V_good → ¬ V ≤ pointIdeal (jetPoint5Alg (extend (s γ))))
    (havoidS : ∀ γ ∈ Γ,
      ∀ S ∈ (filterMinimalPrimes (Ideal.span ({row5ToAlg f} : Set GeoJets5Alg) ⊔ Ideal.span {Q₁}) V_good ⊔
        Ideal.span {Q₂}).minimalPrimes,
      S ∉ S_good → ¬ S ≤ pointIdeal (jetPoint5Alg (extend (s γ)))) :
    Γ.card ≤ case2aRegCost60 b j (f.degreeOf 4) := by
  classical
  set hf := f.degreeOf 4
  set bf := max b (max j 5)
  set jf := max j 4
  let c0 : BJHCap := (bf, jf, min hf (jf / 4))
  let cPR : BJHCap := (4024, 1679, 0)
  let c8K : BJHCap := (10667, 4667, 0)
  let c4 := c4ValCut5 bf jf hf
  let c4pt : BJHCap := (4, 4, 1)
  have hch0 : Chamber3 c0 := ⟨by simp [c0]; omega, by simp [c0, bf, jf]; omega⟩
  have hchPR : Chamber3 cPR := ⟨by decide, by decide⟩
  have hch8K : Chamber3 c8K := ⟨by decide, by decide⟩
  have hch4 : Chamber3 c4 := by
    unfold c4 c4ValCut5 Chamber3; dsimp only
    exact ⟨by omega, le_max_right _ _⟩
  have hchpt : Chamber3 c4pt := ⟨by decide, by decide⟩
  have h0_of (caps : Fin 5 → BJHCap) : ∀ i, (0 : Fin 5 →₀ ℕ) ∈ capFamily6 caps i := fun i => by
    simp [capFamily6, Koala6978.Jet4.Case2C.latticePoints6, Allowed3]
  have hcoords_of (c_last : BJHCap) (hc_last : 4 ≤ c_last.2.1 ∧ 1 ≤ c_last.2.2 ∧ c_last.2.1 ≤ c_last.1) :
      ∀ v : Fin 5, ∃ i : Fin 5, Finsupp.single v 1 ∈ capFamily6 ![c0, cPR, c8K, c8K, c_last] i := fun v =>
    ⟨4, by fin_cases v <;> simp [capFamily6, Koala6978.Jet4.Case2C.latticePoints6, Allowed3,
      Koala6978.Jet4.Case2C.bjhScale] <;> omega⟩
  have hF0 : row5ToAlg f ≠ 0 := fun h => hf0 (Koala6978.Jet4.Descent.row5ToAlg_injective (h.trans (map_zero _).symm))
  have hF_all : ∀ m ∈ (row5ToAlg f).support, Allowed3 c0 m := fun m hm => by
    have hm' : m ∈ f.support := by
      unfold row5ToAlg toAlg5 toGenericField5 at hm
      change m ∈ (MvPolynomial.map Koala6978.Jet4.Descent.genericToAlg
        (MvPolynomial.map Koala6978.Jet4.polyToGeneric f)).support at hm
      exact MvPolynomial.support_map_subset _ _ (MvPolynomial.support_map_subset _ _ hm)
    have hb1 : m.sum (fun _ e => e) ≤ f.totalDegree := Finset.le_sup (f := fun s : Fin 5 →₀ ℕ => s.sum fun _ e => e) hm'
    have hj1 : m.sum (fun i e => i.val * e) ≤ indexDegree f := Finset.le_sup (f := fun s : Fin 5 →₀ ℕ => s.sum fun i e => i.val * e) hm'
    have hh1' : m 4 ≤ hf := by
      rw [show hf = f.degreeOf 4 from rfl, MvPolynomial.degreeOf_eq_sup]
      exact Finset.le_sup (f := fun s : Fin 5 →₀ ℕ => s 4) hm'
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_five] at hb1
    rw [Finsupp.sum_fintype _ _ (fun _ => Nat.mul_zero _), Fin.sum_univ_five] at hj1
    dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two] at hj1
    refine ⟨by dsimp only [c0, bf]; omega, by dsimp only [c0, jf]; omega, le_min hh1' (by dsimp only [c0, jf]; omega)⟩
  let F5 := row5ToAlg f
  let J₀ : Ideal GeoJets5Alg := Ideal.span ({F5} : Set GeoJets5Alg)
  let I₁ : Ideal GeoJets5Alg := J₀ ⊔ Ideal.span {Q₁}
  let J₁ : Ideal GeoJets5Alg := filterMinimalPrimes I₁ V_good
  let I₂ : Ideal GeoJets5Alg := J₁ ⊔ Ideal.span {Q₂}
  let J₂ : Ideal GeoJets5Alg := filterMinimalPrimes I₂ S_good
  let I₃ : Ideal GeoJets5Alg := J₂ ⊔ Ideal.span {Q₃}
  -- Regularity of the 4 cuts!
  have hreg0 : IsLeftRegular (Ideal.Quotient.mk (⊥ : Ideal GeoJets5Alg) F5) :=
    IsLeftCancelMulZero.mul_left_cancel_of_ne_zero (by rw [ne_eq, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_bot]; exact hF0)
  have hreg1 : IsLeftRegular (Ideal.Quotient.mk J₀ Q₁) := by
    intro a b hab
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
    change Ideal.Quotient.mk J₀ Q₁ * Ideal.Quotient.mk J₀ x = Ideal.Quotient.mk J₀ Q₁ * Ideal.Quotient.mk J₀ y at hab
    rw [← map_mul, ← map_mul, Ideal.Quotient.eq] at hab
    have hmul : Q₁ * (x - y) ∈ J₀ := by rw [mul_sub]; exact hab
    have hdvd : F5 ∣ Q₁ * (x - y) := Ideal.mem_span_singleton.mp hmul
    exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr (hrel.dvd_of_dvd_mul_left hdvd))
  have hreg2 : IsLeftRegular (Ideal.Quotient.mk J₁ Q₂) := by
    intro a b hab
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
    change Ideal.Quotient.mk J₁ Q₂ * Ideal.Quotient.mk J₁ x = Ideal.Quotient.mk J₁ Q₂ * Ideal.Quotient.mk J₁ y at hab
    rw [← map_mul, ← map_mul, Ideal.Quotient.eq] at hab
    have hmem : x - y ∈ J₁.colon {Q₂} := by
      rw [Submodule.mem_colon_singleton, smul_eq_mul, mul_comm, mul_sub]; exact hab
    rw [colon_filterMinimalPrimes_eq_self hQ₂] at hmem
    exact Ideal.Quotient.eq.mpr hmem
  have hreg3 : IsLeftRegular (Ideal.Quotient.mk J₂ Q₃) := by
    intro a b hab
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
    change Ideal.Quotient.mk J₂ Q₃ * Ideal.Quotient.mk J₂ x = Ideal.Quotient.mk J₂ Q₃ * Ideal.Quotient.mk J₂ y at hab
    rw [← map_mul, ← map_mul, Ideal.Quotient.eq] at hab
    have hmem : x - y ∈ J₂.colon {Q₃} := by
      rw [Submodule.mem_colon_singleton, smul_eq_mul, mul_comm, mul_sub]; exact hab
    rw [colon_filterMinimalPrimes_eq_self hQ₃] at hmem
    exact Ideal.Quotient.eq.mpr hmem
  have hJ₀_dim : DimLE J₀ 4 := by
    rw [← bot_sup_eq J₀]
    exact K1_13_6_2_4.dim_le_after_section hreg0 K1_13_6_2_4.ambient_dim
  have hI₁_dim : DimLE I₁ 3 := K1_13_6_2_4.dim_le_after_section hreg1 hJ₀_dim
  have hJ₁_dim : DimLE J₁ 3 := K1_13_6_2_4_2.dim_mono (le_filterMinimalPrimes I₁ V_good) hI₁_dim
  have hI₂_dim : DimLE I₂ 2 := K1_13_6_2_4.dim_le_after_section hreg2 hJ₁_dim
  have hJ₂_dim : DimLE J₂ 2 := K1_13_6_2_4_2.dim_mono (le_filterMinimalPrimes I₂ S_good) hI₂_dim
  have hI₃_dim : DimLE I₃ 1 := K1_13_6_2_4.dim_le_after_section hreg3 hJ₂_dim
  -- Master BKK 4-cut chain: for ANY chamber `c_last` with `1 ≤ c_last.2.2, 4 ≤ c_last.2.1 ≤ c_last.1`:
  have hBKK_I₃ (c_last : BJHCap) (hc_ch : Chamber3 c_last)
      (hc_co : 4 ≤ c_last.2.1 ∧ 1 ≤ c_last.2.2 ∧ c_last.2.1 ≤ c_last.1)
      (S : Finset (Ideal GeoJets5Alg)) (wC : Ideal GeoJets5Alg → ℕ)
      (hcomp : ∀ C ∈ S, ∃ hc : I₃.IsMinimalPrime C, (wC C : ℕ∞) ≤ LengthAt I₃ C hc.isPrime) :
      (∑ C ∈ S, (wC C : ℚ) * mixedDegree6 (capFamily6 ![c0, cPR, c8K, c8K, c_last]) C {4}) ≤
        (bjhMix ![c0, cPR, c8K, c8K, c_last] : ℚ) / 13824 := by
    let caps : Fin 5 → BJHCap := ![c0, cPR, c8K, c8K, c_last]
    let B := capFamily6 caps
    have hch : ∀ i, Chamber3 (caps i) := fun i => by
      fin_cases i; exact hch0; exact hchPR; exact hch8K; exact hch8K; exact hc_ch
    have hs := cycleComparison6 B (h0_of caps) (hcoords_of c_last hc_co) I₃ {4} hI₃_dim S id wC
      (Set.injOn_id _) hcomp
    have hcut3 := properCut6 B (h0_of caps) J₂ {4} 3 (by decide) hJ₂_dim Q₃
      (fun k _ hk => pow_support_cap6_5d hQ₃all k hk) hreg3
    have hle2 := mixedDegree6_le_of_le B (h0_of caps) (le_filterMinimalPrimes I₂ S_good) {3, 4} hI₂_dim
    have hcut2 := properCut6 B (h0_of caps) J₁ {3, 4} 2 (by decide) hJ₁_dim Q₂
      (fun k _ hk => pow_support_cap6_5d hQ₂all k hk) hreg2
    have hle1 := mixedDegree6_le_of_le B (h0_of caps) (le_filterMinimalPrimes I₁ V_good) {2, 3, 4} hI₁_dim
    have hcut1 := properCut6 B (h0_of caps) J₀ {2, 3, 4} 1 (by decide) hJ₀_dim Q₁
      (fun k _ hk => pow_support_cap6_5d hQ₁all k hk) hreg1
    have hcut0 := properCut6 B (h0_of caps) ⊥ {1, 2, 3, 4} 0 (by decide) K1_13_6_2_4.ambient_dim F5
      (fun k _ hk => pow_support_cap6_5d hF_all k hk) hreg0
    have hbotJ0 : K1_13_6_2_4.sectionIdeal (⊥ : Ideal GeoJets5Alg) F5 = J₀ := bot_sup_eq J₀
    rw [hbotJ0] at hcut0
    have hall : (insert (0 : Fin 5) {1, 2, 3, 4} : Finset (Fin 5)) = Finset.univ := by decide
    have h1234 : (insert (1 : Fin 5) {2, 3, 4} : Finset (Fin 5)) = {1, 2, 3, 4} := by decide
    have h234 : (insert (2 : Fin 5) {3, 4} : Finset (Fin 5)) = {2, 3, 4} := by decide
    have h34 : (insert (3 : Fin 5) {4} : Finset (Fin 5)) = {3, 4} := by decide
    rw [hall] at hcut0; rw [h1234] at hcut1; rw [h234] at hcut2; rw [h34] at hcut3
    have hab : mixedDegree6 B ⊥ Finset.univ ≤ (bjhMix caps : ℚ) / 13824 :=
      (le_div_iff₀ (by norm_num : (0 : ℚ) < 13824)).mpr (by linarith [ambient_budget6 caps hch])
    exact hs.trans (hcut3.trans (hle2.trans (hcut2.trans (hle1.trans (hcut1.trans (hcut0.trans hab))))))
  have hγ_on_I₃ (γ : K) (hγ : γ ∈ Γ) : I₃ ≤ pointIdeal (jetPoint5Alg (extend (s γ))) := by
    let M := pointIdeal (jetPoint5Alg (extend (s γ)))
    haveI : M.IsPrime := RingHom.ker_isPrime _
    have hF_M : F5 ∈ M := (evalAlg5_row5ToAlg_eq_zero_iff (extend (s γ)) f).mpr (hon_f γ hγ)
    have hQ₁_M : Q₁ ∈ M := evalAlg5_eq_zero_of_orderAtAlg5_5d (hord₁ γ hγ) (by decide)
    have hQ₂_M : Q₂ ∈ M := evalAlg5_eq_zero_of_orderAtAlg5_5d (hord₂ γ hγ) (by decide)
    have hQ₃_M : Q₃ ∈ M := evalAlg5_eq_zero_of_orderAtAlg5_5d (hord₃ γ hγ) (by decide)
    have hI₁M : I₁ ≤ M := sup_le ((Ideal.span_singleton_le_iff_mem _).mpr hF_M) ((Ideal.span_singleton_le_iff_mem _).mpr hQ₁_M)
    obtain ⟨V, hVmin, hVM⟩ := Ideal.exists_minimalPrimes_le hI₁M
    haveI : V.IsPrime := hVmin.1.1
    have hVgood : V ∈ V_good := by by_contra hnot; exact havoidV γ hγ V hVmin hnot hVM
    have hJ₁M : J₁ ≤ M := fun g hg => by
      simp only [J₁, filterMinimalPrimes, Ideal.mem_iInf] at hg
      have hgV := hg V hVgood hVmin.1.1
      have hle_m : I₁.map (algebraMap GeoJets5Alg (Localization.AtPrime V)) ≤
          IsLocalRing.maximalIdeal (Localization.AtPrime V) := by
        rw [← Localization.AtPrime.map_eq_maximalIdeal]; exact Ideal.map_mono hVmin.1.2
      exact hVM (((Ideal.comap_mono hle_m).trans (comap_maximalIdeal_atPrime_5d V).le) hgV)
    have hI₂M : I₂ ≤ M := sup_le hJ₁M ((Ideal.span_singleton_le_iff_mem _).mpr hQ₂_M)
    obtain ⟨S, hSmin, hSM⟩ := Ideal.exists_minimalPrimes_le hI₂M
    haveI : S.IsPrime := hSmin.1.1
    have hSgood : S ∈ S_good := by by_contra hnot; exact havoidS γ hγ S hSmin hnot hSM
    have hJ₂M : J₂ ≤ M := fun g hg => by
      simp only [J₂, filterMinimalPrimes, Ideal.mem_iInf] at hg
      have hgS := hg S hSgood hSmin.1.1
      have hle_m : I₂.map (algebraMap GeoJets5Alg (Localization.AtPrime S)) ≤
          IsLocalRing.maximalIdeal (Localization.AtPrime S) := by
        rw [← Localization.AtPrime.map_eq_maximalIdeal]; exact Ideal.map_mono hSmin.1.2
      exact hSM (((Ideal.comap_mono hle_m).trans (comap_maximalIdeal_atPrime_5d S).le) hgS)
    exact sup_le hJ₂M ((Ideal.span_singleton_le_iff_mem _).mpr hQ₃_M)
  let hit (C : Ideal GeoJets5Alg) : Finset K := Γ.filter fun γ => C ≤ pointIdeal (jetPoint5Alg (extend (s γ)))
  let C_all : Finset (Ideal GeoJets5Alg) := I₃.minimalPrimesFinset.filter fun C => (hit C).Nonempty
  have hcov_all : Γ ⊆ C_all.biUnion hit := fun γ hγ => by
    let M := pointIdeal (jetPoint5Alg (extend (s γ)))
    haveI : M.IsPrime := RingHom.ker_isPrime _
    obtain ⟨C, hCmin, hCM⟩ := Ideal.exists_minimalPrimes_le (hγ_on_I₃ γ hγ)
    have hγC : γ ∈ hit C := Finset.mem_filter.mpr ⟨hγ, hCM⟩
    exact Finset.mem_biUnion.mpr ⟨C, Finset.mem_filter.mpr ⟨Ideal.mem_minimalPrimesFinset.mpr hCmin, ⟨γ, hγC⟩⟩, hγC⟩
  -- Basic properties of every `C ∈ C_all`: `C.height = 4`, `OfDim C 1`, `(I₃)_C = (F5, Q₁, Q₂, Q₃)_C`!
  have hC_prime (C : Ideal GeoJets5Alg) (hC : C ∈ C_all) : C.IsPrime :=
    (Ideal.mem_minimalPrimesFinset.mp (Finset.mem_filter.mp hC).1).1.1
  have hC_loc (C : Ideal GeoJets5Alg) (hC : C ∈ C_all) :
      letI : C.IsPrime := hC_prime C hC
      C.IsPrime ∧ C.height = 4 ∧ OfDim C 1 ∧
      I₃.map (algebraMap GeoJets5Alg (Localization.AtPrime C)) =
        (Ideal.span (Set.range ![F5, Q₁, Q₂, Q₃])).map (algebraMap GeoJets5Alg (Localization.AtPrime C)) ∧
      C ∈ (Ideal.span (Set.range ![F5, Q₁, Q₂, Q₃])).minimalPrimes := by
    have hCf := Finset.mem_filter.mp hC
    have hCmin := Ideal.mem_minimalPrimesFinset.mp hCf.1
    haveI : C.IsPrime := hCmin.1.1
    obtain ⟨γ₀, hγ₀⟩ := hCf.2
    have hγ₀f := Finset.mem_filter.mp hγ₀
    have hC_V : ∀ V ∈ I₁.minimalPrimes, V ≤ C → V ∈ V_good := fun V hVm hVC => by
      by_contra hnot; exact havoidV γ₀ hγ₀f.1 V hVm hnot (hVC.trans hγ₀f.2)
    have hC_S : ∀ S ∈ I₂.minimalPrimes, S ≤ C → S ∈ S_good := fun S hSm hSC => by
      by_contra hnot; exact havoidS γ₀ hγ₀f.1 S hSm hnot (hSC.trans hγ₀f.2)
    obtain ⟨hCdim1, hCht4⟩ : OfDim C 1 ∧ C.height = 4 := by
      have hJ₂C : J₂ ≤ C := le_sup_left.trans hCmin.1.2
      have hI₂C : I₂ ≤ C := (le_filterMinimalPrimes I₂ S_good).trans hJ₂C
      obtain ⟨S, hSmin, hSC⟩ := Ideal.exists_minimalPrimes_le hI₂C
      haveI : S.IsPrime := hSmin.1.1
      have hSgood : S ∈ S_good := hC_S S hSmin hSC
      have hI₁S : I₁ ≤ S := (le_filterMinimalPrimes I₁ V_good).trans (le_sup_left.trans hSmin.1.2)
      obtain ⟨V, hVmin, hVS⟩ := Ideal.exists_minimalPrimes_le hI₁S
      haveI : V.IsPrime := hVmin.1.1
      have hVgood : V ∈ V_good := hC_V V hVmin (hVS.trans hSC)
      obtain ⟨P0, hP0min, hP0V⟩ := Ideal.exists_minimalPrimes_le (I := Ideal.span ({F5} : Set GeoJets5Alg))
        (le_sup_left.trans hVmin.1.2)
      haveI : P0.IsPrime := hP0min.1.1
      have hP0dim : (MvPolynomial.affineHilbertPolynomial P0).natDegree = 4 := by
        have h1 := MvPolynomial.natDegree_affineHilbertPolynomial_add_one_of_mem_minimalPrimes_span_singleton hF0 hP0min
        rw [Nat.card_fin] at h1; omega
      have hQ₁_not_P0 : Q₁ ∉ P0 := by
        intro hQ₁P0
        obtain ⟨fs, hfs_irr, u, hu⟩ := UniqueFactorizationMonoid.exists_prime_factors F5 hF0
        have hprodP0 : fs.prod ∈ P0 := by
          have hmem : fs.prod * (u : GeoJets5Alg) ∈ P0 := hu.symm ▸ hP0min.1.2 (Ideal.subset_span (Set.mem_singleton F5))
          exact (hP0min.1.1.mem_or_mem hmem).resolve_right fun h =>
            hP0min.1.1.ne_top (Ideal.eq_top_of_isUnit_mem P0 h u.isUnit)
        have hprod_prime : ∀ (s : Multiset GeoJets5Alg), s.prod ∈ P0 → ∃ p ∈ s, p ∈ P0 := by
          intro s; induction s using Multiset.induction_on with
          | empty => intro h1; exact absurd (Ideal.eq_top_of_isUnit_mem P0 h1 isUnit_one) hP0min.1.1.ne_top
          | cons a s ih =>
            intro h; rw [Multiset.prod_cons] at h
            rcases hP0min.1.1.mem_or_mem h with ha | hs
            · exact ⟨a, Multiset.mem_cons_self a s, ha⟩
            · obtain ⟨p, hp, hp0⟩ := ih hs; exact ⟨p, Multiset.mem_cons_of_mem hp, hp0⟩
        obtain ⟨F₀, hF₀fs, hF₀P0⟩ := hprod_prime fs hprodP0
        have hF₀irr : Irreducible F₀ := (hfs_irr F₀ hF₀fs).irreducible
        have hF₀dvd : F₀ ∣ F5 := (Multiset.dvd_prod hF₀fs).trans ⟨u, hu.symm⟩
        have hsp_prime : (Ideal.span ({F₀} : Set GeoJets5Alg)).IsPrime :=
          (Ideal.span_singleton_prime hF₀irr.ne_zero).mpr (hfs_irr F₀ hF₀fs)
        have hP0_eq : P0 = Ideal.span ({F₀} : Set GeoJets5Alg) :=
          le_antisymm (hP0min.2 ⟨hsp_prime, (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_span_singleton.mpr hF₀dvd)⟩
            ((Ideal.span_singleton_le_iff_mem _).mpr hF₀P0)) ((Ideal.span_singleton_le_iff_mem _).mpr hF₀P0)
        exact hF₀irr.not_isUnit (hrel hF₀dvd (Ideal.mem_span_singleton.mp (hP0_eq ▸ hQ₁P0)))
      have hVminP0 : V ∈ (P0 ⊔ Ideal.span {Q₁}).minimalPrimes :=
        ⟨⟨hVmin.1.1, sup_le hP0V (le_sup_right.trans hVmin.1.2)⟩, fun Q hQ hQV =>
          hVmin.2 ⟨hQ.1, sup_le (hP0min.1.2.trans (le_sup_left.trans hQ.2)) (le_sup_right.trans hQ.2)⟩ hQV⟩
      have hdrop1 := MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_add_one hQ₁_not_P0 hVminP0
      have hJ₁leV : J₁ ≤ V := fun g hg => by
        simp only [J₁, filterMinimalPrimes, Ideal.mem_iInf] at hg
        have hle_m : I₁.map (algebraMap GeoJets5Alg (Localization.AtPrime V)) ≤
            IsLocalRing.maximalIdeal (Localization.AtPrime V) := by
          rw [← Localization.AtPrime.map_eq_maximalIdeal]; exact Ideal.map_mono hVmin.1.2
        exact (comap_maximalIdeal_atPrime_5d V) ▸ (Ideal.comap_mono hle_m (hg V hVgood hVmin.1.1))
      have hSminVQ₂ : S ∈ (V ⊔ Ideal.span {Q₂}).minimalPrimes :=
        ⟨⟨hSmin.1.1, sup_le hVS (le_sup_right.trans hSmin.1.2)⟩, fun Q hQ hQS =>
          hSmin.2 ⟨hQ.1, sup_le (hJ₁leV.trans (le_sup_left.trans hQ.2)) (le_sup_right.trans hQ.2)⟩ hQS⟩
      have hdrop2 := MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_add_one (hQ₂ V hVgood) hSminVQ₂
      have hJ₂leS : J₂ ≤ S := fun g hg => by
        simp only [J₂, filterMinimalPrimes, Ideal.mem_iInf] at hg
        have hle_m : I₂.map (algebraMap GeoJets5Alg (Localization.AtPrime S)) ≤
            IsLocalRing.maximalIdeal (Localization.AtPrime S) := by
          rw [← Localization.AtPrime.map_eq_maximalIdeal]; exact Ideal.map_mono hSmin.1.2
        exact (comap_maximalIdeal_atPrime_5d S) ▸ (Ideal.comap_mono hle_m (hg S hSgood hSmin.1.1))
      have hCminSQ₃ : C ∈ (S ⊔ Ideal.span {Q₃}).minimalPrimes :=
        ⟨⟨hCmin.1.1, sup_le hSC (le_sup_right.trans hCmin.1.2)⟩, fun Q hQ hQC =>
          hCmin.2 ⟨hQ.1, sup_le (hJ₂leS.trans (le_sup_left.trans hQ.2)) (le_sup_right.trans hQ.2)⟩ hQC⟩
      have hdrop3 := MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_add_one (hQ₃ S hSgood) hCminSQ₃
      have hbot5 : OfDim (⊥ : Ideal GeoJets5Alg) 5 := by
        unfold OfDim
        rw [(RingEquiv.quotientBot GeoJets5Alg).ringKrullDim]
        change ringKrullDim (MvPolynomial (Fin 5) GeoField) = _
        rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
          zero_add, Nat.card_eq_fintype_card, Fintype.card_fin, WithBot.coe_natCast]
      have hP0dim4 : OfDim P0 4 := K1_13_6_2_4_5.dim_after_proper_cut (d := 4) Ideal.isPrime_bot hbot5
        (fun h => hF0 (Ideal.mem_bot.mp h)) (by simpa [sectionIdeal] using hP0min)
      have hVdim3 : OfDim V 3 := K1_13_6_2_4_5.dim_after_proper_cut (d := 3) hP0min.1.1 hP0dim4 hQ₁_not_P0 hVminP0
      have hSdim2 : OfDim S 2 := K1_13_6_2_4_5.dim_after_proper_cut (d := 2) hVmin.1.1 hVdim3 (hQ₂ V hVgood) hSminVQ₂
      have hCdim1' : OfDim C 1 := K1_13_6_2_4_5.dim_after_proper_cut (d := 1) hSmin.1.1 hSdim2 (hQ₃ S hSgood) hCminSQ₃
      have hsum := prime_natDegree_add_height_toNat_eq_five C
      have hfin := Koala6978.Jet4.Descent.prime_height_ne_top_5D C
      have heq4 : C.height.toNat = 4 := by omega
      exact ⟨hCdim1', by rw [← ENat.coe_toNat hfin, heq4]; rfl⟩
    have hloc := localize_I3_eq_span_four_relPrime (Q₃ := Q₃) hF0 hrel V_good hQ₂ S_good hCmin.1.1 hCht4 hC_V hC_S
    have hmin_four : C ∈ (Ideal.span (Set.range ![F5, Q₁, Q₂, Q₃])).minimalPrimes := by
      have hle4 : Ideal.span (Set.range ![F5, Q₁, Q₂, Q₃]) ≤ C := by
        rw [Ideal.span_le]; rintro _ ⟨i, rfl⟩
        have hI3C : I₃ ≤ C := hCmin.1.2
        have hF_C : F5 ∈ C := hI3C (Ideal.mem_sup_left ((le_filterMinimalPrimes I₂ S_good)
          (Ideal.mem_sup_left ((le_filterMinimalPrimes I₁ V_good)
            (Ideal.mem_sup_left (Ideal.subset_span (Set.mem_singleton F5)))))))
        have hQ₁_C : Q₁ ∈ C := hI3C (Ideal.mem_sup_left ((le_filterMinimalPrimes I₂ S_good)
          (Ideal.mem_sup_left ((le_filterMinimalPrimes I₁ V_good)
            (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton Q₁)))))))
        have hQ₂_C : Q₂ ∈ C := hI3C (Ideal.mem_sup_left ((le_filterMinimalPrimes I₂ S_good)
          (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton Q₂)))))
        have hQ₃_C : Q₃ ∈ C := hI3C (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton Q₃)))
        fin_cases i; exact hF_C; exact hQ₁_C; exact hQ₂_C; exact hQ₃_C
      refine ⟨⟨hCmin.1.1, hle4⟩, fun P hP hPC => ?_⟩
      have hPdisj : Disjoint (C.primeCompl : Set GeoJets5Alg) (P : Set GeoJets5Alg) :=
        Set.disjoint_left.mpr fun s hs hsP => hs (hPC hsP)
      have hcomap_map_P : (P.map (algebraMap GeoJets5Alg (Localization.AtPrime C))).comap
          (algebraMap GeoJets5Alg (Localization.AtPrime C)) = P := by
        refine le_antisymm (fun x hx => ?_) Ideal.le_comap_map
        obtain ⟨s, hs, hsx⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff C.primeCompl _ P x).mp hx
        exact (hP.1.mem_or_mem hsx).resolve_left fun hsP => Set.disjoint_left.mp hPdisj hs hsP
      have hI3P : I₃ ≤ P := by
        have h1 : I₃.map (algebraMap GeoJets5Alg (Localization.AtPrime C)) ≤
            P.map (algebraMap GeoJets5Alg (Localization.AtPrime C)) := by
          rw [hloc]; exact Ideal.map_mono hP.2
        exact Ideal.le_comap_map.trans ((Ideal.comap_mono h1).trans hcomap_map_P.le)
      exact hCmin.2 ⟨hP.1, hI3P⟩ hPC
    exact ⟨hCmin.1.1, hCht4, hCdim1, hloc, hmin_four⟩
  -- Helper: `cycleLength I₃ C = cycleLength (span (range ![F5, Q₁, Q₂, Q₃])) C`!
  have hlen_eq (C : Ideal GeoJets5Alg) (hC : C ∈ C_all) :
      LengthAt I₃ C (hC_loc C hC).1 =
        @cycleLength GeoJets5Alg _ (Ideal.span (Set.range ![F5, Q₁, Q₂, Q₃])) C (hC_loc C hC).1 := by
    haveI : C.IsPrime := (hC_loc C hC).1
    have hloc := (hC_loc C hC).2.2.2.1
    unfold LengthAt cycleLength
    exact congrArg (fun J : Ideal (Localization.AtPrime C) => Module.length (Localization.AtPrime C) (Localization.AtPrime C ⧸ J)) hloc
  -- Helper: `OrderAt C Q` → `∃ w : ℕ, w ≤ LengthAt I₃ C ∧ m_prev * (L - 1) * (hit C).card ≤ w * mixedDegree6(cQ) C {4}` for Set A!
  have hSetA_curve (C : Ideal GeoJets5Alg) (hC : C ∈ C_all)
      (idx : Fin 3) (Q : GeoJets5Alg) (cQ : BJHCap) (hcQ_co : 4 ≤ cQ.2.1 ∧ cQ.2.1 ≤ cQ.1)
      (L m1 m2 : ℕ) (hL2 : 2 ≤ L) (hm1_pos : 1 ≤ m1) (hm2_pos : 1 ≤ m2)
      (hQ_eq : Q = match idx with | 0 => Q₁ | 1 => Q₂ | 2 => Q₃)
      (hQ_all : ∀ m ∈ Q.support, Allowed3 cQ m)
      (hQ_ord : ∀ γ ∈ Γ, OrderAtAlg5 Q (extend (s γ)) L)
      (hnot_van : ¬ Koala6978.Jet4.AlgGeo.VanishesTo C Q L)
      (hvan1_prev : idx ≠ 0 → Koala6978.Jet4.AlgGeo.VanishesTo C Q₁ m1)
      (hvan2_prev : idx = 2 → Koala6978.Jet4.AlgGeo.VanishesTo C Q₂ m2)
      (hm1_eq : idx = 0 → m1 = 1) (hm2_eq : idx ≠ 2 → m2 = 1) :
      ∃ w : ℕ, (w : ℕ∞) ≤ LengthAt I₃ C (hC_loc C hC).1 ∧
        ((m1 * m2 * (L - 1) : ℕ) : ℚ) * ((hit C).card : ℚ) ≤
          (w : ℚ) * mixedDegree6 (capFamily6 ![c0, cPR, c8K, c8K, cQ]) C {4} := by
    have ⟨hCp, hCht, hCdim, hloc, hmin4⟩ := hC_loc C hC
    haveI : C.IsPrime := hCp
    -- Find exact `a ∈ [1, L - 1]` with `VanishesTo C Q a ∧ ¬ VanishesTo C Q (a + 1)`!
    have hvan1 : Koala6978.Jet4.AlgGeo.VanishesTo C Q 1 := by
      intro α hα
      have hα0 : α = 0 := by
        ext i; have hle : α i ≤ multiOrder α := by
          unfold multiOrder; rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
          exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        have hlt1 : multiOrder α < 1 := hα
        change α i = 0; omega
      subst hα0; rw [Koala6978.Jet4.AlgGeo.hasseDeriv_zero]
      have hI3C : I₃ ≤ C := (Ideal.mem_minimalPrimesFinset.mp (Finset.mem_filter.mp hC).1).1.2
      rw [hQ_eq]
      fin_cases idx
      · exact hI3C (Ideal.mem_sup_left ((le_filterMinimalPrimes I₂ S_good)
          (Ideal.mem_sup_left ((le_filterMinimalPrimes I₁ V_good)
            (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton Q₁)))))))
      · exact hI3C (Ideal.mem_sup_left ((le_filterMinimalPrimes I₂ S_good)
          (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton Q₂)))))
      · exact hI3C (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton Q₃)))
    have hex_a : ∃ a, 1 ≤ a ∧ a < L ∧ Koala6978.Jet4.AlgGeo.VanishesTo C Q a ∧ ¬ Koala6978.Jet4.AlgGeo.VanishesTo C Q (a + 1) := by
      have hfind : ∀ k, 2 ≤ k → k ≤ L → ¬ Koala6978.Jet4.AlgGeo.VanishesTo C Q k →
          ∃ a, 1 ≤ a ∧ a < k ∧ Koala6978.Jet4.AlgGeo.VanishesTo C Q a ∧ ¬ Koala6978.Jet4.AlgGeo.VanishesTo C Q (a + 1) := by
        intro k; induction k with
        | zero => intro h2; omega
        | succ m ih =>
          intro h2 hle hnv
          by_cases hm : Koala6978.Jet4.AlgGeo.VanishesTo C Q m
          · exact ⟨m, by omega, Nat.lt_succ_self m, hm, hnv⟩
          · by_cases hm1 : m = 1
            · subst hm1; exact absurd hvan1 hm
            · obtain ⟨a, ha1, hak, hv, hnv'⟩ := ih (by omega) (by omega) hm
              exact ⟨a, ha1, by omega, hv, hnv'⟩
      exact hfind L hL2 le_rfl hnot_van
    obtain ⟨a, ha1, haL, hvan_a, hnv_a⟩ := hex_a
    -- 1. `a ≤ cycleLength I₃ C` via `local_length_4_5D`!
    have hQ_pow : algebraMap GeoJets5Alg (Localization.AtPrime C) Q ∈
        IsLocalRing.maximalIdeal (Localization.AtPrime C) ^ a :=
      Koala6978.Jet4.AlgGeo.mem_maximalIdeal_pow_of_vanishesTo hvan_a
    have hF_pow : algebraMap GeoJets5Alg (Localization.AtPrime C) F5 ∈
        IsLocalRing.maximalIdeal (Localization.AtPrime C) ^ 1 := by
      rw [pow_one, ← Localization.AtPrime.map_eq_maximalIdeal]
      exact Ideal.mem_map_of_mem _ (hmin4.1.2 (Ideal.subset_span ⟨0, rfl⟩))
    have hQ1_pow : algebraMap GeoJets5Alg (Localization.AtPrime C) Q₁ ∈
        IsLocalRing.maximalIdeal (Localization.AtPrime C) ^ 1 := by
      rw [pow_one, ← Localization.AtPrime.map_eq_maximalIdeal]
      exact Ideal.mem_map_of_mem _ (hmin4.1.2 (Ideal.subset_span ⟨1, rfl⟩))
    have hQ2_pow : algebraMap GeoJets5Alg (Localization.AtPrime C) Q₂ ∈
        IsLocalRing.maximalIdeal (Localization.AtPrime C) ^ 1 := by
      rw [pow_one, ← Localization.AtPrime.map_eq_maximalIdeal]
      exact Ideal.mem_map_of_mem _ (hmin4.1.2 (Ideal.subset_span ⟨2, rfl⟩))
    have hQ3_pow : algebraMap GeoJets5Alg (Localization.AtPrime C) Q₃ ∈
        IsLocalRing.maximalIdeal (Localization.AtPrime C) ^ 1 := by
      rw [pow_one, ← Localization.AtPrime.map_eq_maximalIdeal]
      exact Ideal.mem_map_of_mem _ (hmin4.1.2 (Ideal.subset_span ⟨3, rfl⟩))
    let av : Fin 4 → ℕ :=
      match idx with
      | 0 => ![1, a, 1, 1]
      | 1 => ![1, m1, a, 1]
      | 2 => ![1, m1, m2, a]
    have ha_le_len : ((m1 * m2 * a : ℕ) : ℕ∞) ≤ LengthAt I₃ C hCp := by
      rw [hlen_eq C hC]
      have hprod : (∏ i : Fin 4, av i) = m1 * m2 * a := by
        fin_cases idx
        · have h1 := hm1_eq rfl; have h2 := hm2_eq (by decide); simp [av, Fin.prod_univ_four, h1, h2]
        · have h2 := hm2_eq (by decide); simp [av, Fin.prod_univ_four, h2]
        · simp [av, Fin.prod_univ_four]
      rw [← hprod]
      refine local_length_4_5D hCp hCht ![F5, Q₁, Q₂, Q₃] av hmin4
        (fun i => by fin_cases idx <;> fin_cases i <;> simp [av] <;> omega)
        (fun i => by
          fin_cases idx
          · fin_cases i <;> simp only [av, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
            · exact hF_pow
            · simpa [hQ_eq] using hQ_pow
            · exact hQ2_pow
            · exact hQ3_pow
          · fin_cases i <;> simp only [av, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
            · exact hF_pow
            · exact Koala6978.Jet4.AlgGeo.mem_maximalIdeal_pow_of_vanishesTo (hvan1_prev (by decide))
            · simpa [hQ_eq] using hQ_pow
            · exact hQ3_pow
          · fin_cases i <;> simp only [av, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
            · exact hF_pow
            · exact Koala6978.Jet4.AlgGeo.mem_maximalIdeal_pow_of_vanishesTo (hvan1_prev (by decide))
            · exact Koala6978.Jet4.AlgGeo.mem_maximalIdeal_pow_of_vanishesTo (hvan2_prev rfl)
            · simpa [hQ_eq] using hQ_pow)
    -- 2. Extract `α` (`multiOrder α = a`) with `D := hasseDeriv α Q ∉ C` and `OrderAtAlg5 D (s γ) (L - a)`!
    have hex_D : ∃ α : Fin 5 →₀ ℕ, multiOrder α = a ∧ hasseDeriv α Q ∉ C := by
      by_contra hnone; push_neg at hnone
      apply hnv_a; intro α hα
      by_cases hlt : multiOrder α < a
      · exact hvan_a α hlt
      · have heq : multiOrder α = a := by
          have hlt' : multiOrder α < a + 1 := hα
          omega
        exact hnone α heq
    obtain ⟨α, hα_eq, hD_not⟩ := hex_D
    let D := hasseDeriv α Q
    have hD_all : ∀ m ∈ D.support, Allowed3 cQ m := fun m hm => allowed3_hasseDeriv hQ_all α m hm
    -- Cut `C` by `D` (`slot 4 = cQ`), each `γ ∈ hit C` has `L - a ≤ cycleLength (C ⊔ span {D}) M_γ`!
    have hLa_card : ((L - a : ℕ) : ℚ) * ((hit C).card : ℚ) ≤
        mixedDegree6 (capFamily6 ![c0, cPR, c8K, c8K, cQ]) C {4} := by
      let pts : Finset (Ideal GeoJets5Alg) := (hit C).image fun γ => pointIdeal (jetPoint5Alg (extend (s γ)))
      have hinj_pt : Set.InjOn (fun γ => pointIdeal (jetPoint5Alg (extend (s γ)))) (hit C : Set K) := by
        intro γ₁ hγ₁ γ₂ hγ₂ heq
        apply (jetPoint5Alg_injOn hm.to6978) (Finset.mem_filter.mp hγ₁).1 (Finset.mem_filter.mp hγ₂).1
        ext i
        have hmem : MvPolynomial.X i - MvPolynomial.C (jetPoint5Alg (extend (s γ₁)) i) ∈
            pointIdeal (jetPoint5Alg (extend (s γ₂))) := by
          dsimp only at heq; rw [← heq]; simp [pointIdeal, RingHom.mem_ker]
        simp only [pointIdeal, RingHom.mem_ker, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, sub_eq_zero] at hmem
        exact hmem.symm
      have hcard_eq : pts.card = (hit C).card := Finset.card_image_of_injOn hinj_pt
      have hdiv := divisorBound6 (capFamily6 ![c0, cPR, c8K, c8K, cQ]) (h0_of _)
        (fun v => by
          fin_cases v
          · exact ⟨4, by simp [capFamily6, Koala6978.Jet4.Case2C.latticePoints6, Allowed3, Koala6978.Jet4.Case2C.bjhScale]; omega⟩
          · exact ⟨4, by simp [capFamily6, Koala6978.Jet4.Case2C.latticePoints6, Allowed3, Koala6978.Jet4.Case2C.bjhScale]; omega⟩
          · exact ⟨4, by simp [capFamily6, Koala6978.Jet4.Case2C.latticePoints6, Allowed3, Koala6978.Jet4.Case2C.bjhScale]; omega⟩
          · exact ⟨4, by simp [capFamily6, Koala6978.Jet4.Case2C.latticePoints6, Allowed3, Koala6978.Jet4.Case2C.bjhScale]; omega⟩
          · exact ⟨0, by simp [capFamily6, Koala6978.Jet4.Case2C.latticePoints6, Allowed3, c0, bf, jf,
              Koala6978.Jet4.Case2C.bjhScale]; omega⟩)
        C ∅ 4 hCp (by simp) hCdim D (fun k _ hk => pow_support_cap6_5d hD_all k hk) hD_not
        pts id (fun _ => L - a) (Set.injOn_id _) (fun M hM => by
          obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hM
          have hγf := Finset.mem_filter.mp hγ
          have hordD : OrderAtAlg5 D (extend (s γ)) (L - a) := by
            have := orderAtAlg5_hasseDeriv (hQ_ord γ hγf.1) α; rwa [hα_eq] at this
          have hD0 : evalAlg5 (extend (s γ)) D = 0 :=
            evalAlg5_eq_zero_of_orderAtAlg5_5d hordD (by omega)
          have hCD_le : sectionIdeal C D ≤ pointIdeal (jetPoint5Alg (extend (s γ))) :=
            sup_le hγf.2 ((Ideal.span_singleton_le_iff_mem _).mpr hD0)
          haveI : (pointIdeal (jetPoint5Alg (extend (s γ)))).IsPrime := RingHom.ker_isPrime _
          have hMmin : (sectionIdeal C D).IsMinimalPrime (pointIdeal (jetPoint5Alg (extend (s γ)))) := by
            refine ⟨⟨inferInstance, hCD_le⟩, fun P hP hPM => ?_⟩
            haveI : P.IsPrime := hP.1
            have hC_lt_P : C < P := lt_of_le_of_ne (le_sup_left.trans hP.2) fun heq =>
              hD_not (heq ▸ hP.2 (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton D))))
            have hPht : 5 ≤ P.height := by
              have h1 := Ideal.height_add_one_le_of_lt_of_isPrime hC_lt_P; rw [hCht] at h1; exact h1
            have hMht : (pointIdeal (jetPoint5Alg (extend (s γ)))).height ≤ 5 := by
              have := prime_natDegree_add_height_toNat_eq_five (pointIdeal (jetPoint5Alg (extend (s γ))))
              have hfin := Koala6978.Jet4.Descent.prime_height_ne_top_5D (pointIdeal (jetPoint5Alg (extend (s γ))))
              rw [← ENat.coe_toNat hfin]
              exact_mod_cast (by omega : (pointIdeal (jetPoint5Alg (extend (s γ)))).height.toNat ≤ 5)
            exact (Ideal.eq_of_le_of_height_le P hPM (hMht.trans hPht)).symm.le
          have hvanD : Koala6978.Jet4.AlgGeo.VanishesTo (pointIdeal (jetPoint5Alg (extend (s γ)))) D (L - a) :=
            fun β hβ => evalAlg5_eq_zero_of_orderAtAlg5_5d (orderAtAlg5_hasseDeriv hordD β) (by
              have hlt' : multiOrder β < L - a := hβ
              omega)
          have hlen_La : ((L - a : ℕ) : ℕ∞) ≤ LengthAt (sectionIdeal C D) (pointIdeal (jetPoint5Alg (extend (s γ)))) inferInstance :=
            principalCut_cycleLength_ge hD_not hMmin (Koala6978.Jet4.AlgGeo.mem_maximalIdeal_pow_of_vanishesTo hvanD)
          exact ⟨hMmin, hlen_La⟩)
      have hmd_pt : ∀ M ∈ pts, mixedDegree6 (capFamily6 ![c0, cPR, c8K, c8K, cQ]) M ∅ = 1 := fun M hM => by
        obtain ⟨γ, _, rfl⟩ := Finset.mem_image.mp hM
        exact point_degree6_5d_cut (jetPoint5Alg (extend (s γ)))
      have hsum_eq : (∑ M ∈ pts, ((L - a : ℕ) : ℚ) * mixedDegree6 (capFamily6 ![c0, cPR, c8K, c8K, cQ]) M ∅) =
          ((L - a : ℕ) : ℚ) * ((hit C).card : ℚ) := by
        calc _ = ∑ M ∈ pts, ((L - a : ℕ) : ℚ) * 1 := Finset.sum_congr rfl fun M hM => by rw [hmd_pt M hM]
          _ = ((L - a : ℕ) : ℚ) * (pts.card : ℚ) := by simp [mul_comm]
          _ = _ := by rw [hcard_eq]
      have h4eq : ({4} : Finset (Fin 5)) = insert (4 : Fin 5) ∅ := rfl
      rw [h4eq]; exact hsum_eq ▸ hdiv
    -- Multiply `m1 * m2 * a ≤ len` and `(L - a) * card ≤ md`, using `L - 1 ≤ a * (L - a)`!
    have hprod_le : m1 * m2 * (L - 1) ≤ (m1 * m2 * a) * (L - a) := by
      have h1 : L - 1 ≤ a * (L - a) := by
        cases a with
        | zero => omega
        | succ a' =>
          cases hb : L - (a' + 1) with
          | zero => omega
          | succ b' =>
            have hL1 : L - 1 = a' + 1 + b' := by omega
            rw [hL1]; nlinarith
      calc m1 * m2 * (L - 1) ≤ m1 * m2 * (a * (L - a)) := Nat.mul_le_mul_left _ h1
        _ = (m1 * m2 * a) * (L - a) := by ring
    refine ⟨m1 * m2 * a, ha_le_len, ?_⟩
    calc ((m1 * m2 * (L - 1) : ℕ) : ℚ) * ((hit C).card : ℚ)
        ≤ (((m1 * m2 * a) * (L - a) : ℕ) : ℚ) * ((hit C).card : ℚ) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hprod_le) (Nat.cast_nonneg _)
      _ = ((m1 * m2 * a : ℕ) : ℚ) * (((L - a : ℕ) : ℚ) * ((hit C).card : ℚ)) := by push_cast; ring
      _ ≤ ((m1 * m2 * a : ℕ) : ℚ) * mixedDegree6 (capFamily6 ![c0, cPR, c8K, c8K, cQ]) C {4} :=
          mul_le_mul_of_nonneg_left hLa_card (Nat.cast_nonneg _)
  -- Partition `C_all` into `SetA₁`, `SetA₂`, `SetA₃`, and `SetB`!
  let SetA₁ := C_all.filter fun C => ¬ Koala6978.Jet4.AlgGeo.VanishesTo C Q₁ 43
  let SetA₂ := C_all.filter fun C => Koala6978.Jet4.AlgGeo.VanishesTo C Q₁ 43 ∧ ¬ Koala6978.Jet4.AlgGeo.VanishesTo C Q₂ 61
  let SetA₃ := C_all.filter fun C => Koala6978.Jet4.AlgGeo.VanishesTo C Q₁ 43 ∧ Koala6978.Jet4.AlgGeo.VanishesTo C Q₂ 61 ∧
    ¬ Koala6978.Jet4.AlgGeo.VanishesTo C Q₃ 61
  let SetB := C_all.filter fun C => Koala6978.Jet4.AlgGeo.VanishesTo C Q₁ 43 ∧ Koala6978.Jet4.AlgGeo.VanishesTo C Q₂ 61 ∧
    Koala6978.Jet4.AlgGeo.VanishesTo C Q₃ 61
  -- Bound `SetA₁`, `SetA₂`, `SetA₃` via `hSetA_curve` + `hBKK_I₃`!
  have hBKK_last (cQ : BJHCap) (hcQ_ch : Chamber3 cQ) (hcQ_co : 4 ≤ cQ.2.1 ∧ cQ.2.1 ≤ cQ.1)
      (S : Finset (Ideal GeoJets5Alg)) (hS : S ⊆ C_all) (wC : Ideal GeoJets5Alg → ℕ)
      (hwC : ∀ C (hC : C ∈ S), (wC C : ℕ∞) ≤ LengthAt I₃ C (hC_loc C (hS hC)).1) :
      (∑ C ∈ S, (wC C : ℚ) * mixedDegree6 (capFamily6 ![c0, cPR, c8K, c8K, cQ]) C {4}) ≤
        (bjhMix ![c0, cPR, c8K, c8K, cQ] : ℚ) / 13824 := by
    have hcomp : ∀ C ∈ S, ∃ hc : I₃.IsMinimalPrime C, (wC C : ℕ∞) ≤ LengthAt I₃ C hc.isPrime := fun C hCS =>
      ⟨Ideal.mem_minimalPrimesFinset.mp (Finset.mem_filter.mp (hS hCS)).1, hwC C hCS⟩
    let caps : Fin 5 → BJHCap := ![c0, cPR, c8K, c8K, cQ]
    let B := capFamily6 caps
    have hch : ∀ i, Chamber3 (caps i) := fun i => by
      fin_cases i; exact hch0; exact hchPR; exact hch8K; exact hch8K; exact hcQ_ch
    have hcoords : ∀ v : Fin 5, ∃ i : Fin 5, Finsupp.single v 1 ∈ B i := fun v => by
      fin_cases v
      · exact ⟨4, by simp [B, caps, capFamily6, Koala6978.Jet4.Case2C.latticePoints6, Allowed3, Koala6978.Jet4.Case2C.bjhScale]; omega⟩
      · exact ⟨4, by simp [B, caps, capFamily6, Koala6978.Jet4.Case2C.latticePoints6, Allowed3, Koala6978.Jet4.Case2C.bjhScale]; omega⟩
      · exact ⟨4, by simp [B, caps, capFamily6, Koala6978.Jet4.Case2C.latticePoints6, Allowed3, Koala6978.Jet4.Case2C.bjhScale]; omega⟩
      · exact ⟨4, by simp [B, caps, capFamily6, Koala6978.Jet4.Case2C.latticePoints6, Allowed3, Koala6978.Jet4.Case2C.bjhScale]; omega⟩
      · exact ⟨0, by simp [B, caps, capFamily6, Koala6978.Jet4.Case2C.latticePoints6, Allowed3, c0, bf, jf, Koala6978.Jet4.Case2C.bjhScale]; omega⟩
    have hs := cycleComparison6 B (h0_of caps) hcoords I₃ {4} hI₃_dim S id wC (Set.injOn_id _) hcomp
    have hcut3 := properCut6 B (h0_of caps) J₂ {4} 3 (by decide) hJ₂_dim Q₃
      (fun k _ hk => pow_support_cap6_5d hQ₃all k hk) hreg3
    have hle2 := mixedDegree6_le_of_le B (h0_of caps) (le_filterMinimalPrimes I₂ S_good) {3, 4} hI₂_dim
    have hcut2 := properCut6 B (h0_of caps) J₁ {3, 4} 2 (by decide) hJ₁_dim Q₂
      (fun k _ hk => pow_support_cap6_5d hQ₂all k hk) hreg2
    have hle1 := mixedDegree6_le_of_le B (h0_of caps) (le_filterMinimalPrimes I₁ V_good) {2, 3, 4} hI₁_dim
    have hcut1 := properCut6 B (h0_of caps) J₀ {2, 3, 4} 1 (by decide) hJ₀_dim Q₁
      (fun k _ hk => pow_support_cap6_5d hQ₁all k hk) hreg1
    have hcut0 := properCut6 B (h0_of caps) ⊥ {1, 2, 3, 4} 0 (by decide) K1_13_6_2_4.ambient_dim F5
      (fun k _ hk => pow_support_cap6_5d hF_all k hk) hreg0
    have hbotJ0 : K1_13_6_2_4.sectionIdeal (⊥ : Ideal GeoJets5Alg) F5 = J₀ := bot_sup_eq J₀
    rw [hbotJ0] at hcut0
    have hall : (insert (0 : Fin 5) {1, 2, 3, 4} : Finset (Fin 5)) = Finset.univ := by decide
    have h1234 : (insert (1 : Fin 5) {2, 3, 4} : Finset (Fin 5)) = {1, 2, 3, 4} := by decide
    have h234 : (insert (2 : Fin 5) {3, 4} : Finset (Fin 5)) = {2, 3, 4} := by decide
    have h34 : (insert (3 : Fin 5) {4} : Finset (Fin 5)) = {3, 4} := by decide
    rw [hall] at hcut0; rw [h1234] at hcut1; rw [h234] at hcut2; rw [h34] at hcut3
    have hab : mixedDegree6 B ⊥ Finset.univ ≤ (bjhMix caps : ℚ) / 13824 :=
      (le_div_iff₀ (by norm_num : (0 : ℚ) < 13824)).mpr (by linarith [ambient_budget6 caps hch])
    exact hs.trans (hcut3.trans (hle2.trans (hcut2.trans (hle1.trans (hcut1.trans (hcut0.trans hab))))))
  have hcard_A1 : (∑ C ∈ SetA₁, (hit C).card) ≤ cdivNat (bjhMixFast c0 cPR c8K c8K cPR) (13824 * 42) := by
    have hex : ∀ C (hC : C ∈ SetA₁), ∃ w : ℕ, (w : ℕ∞) ≤ LengthAt I₃ C (hC_loc C (Finset.mem_filter.mp hC).1).1 ∧
        (42 : ℚ) * ((hit C).card : ℚ) ≤ (w : ℚ) * mixedDegree6 (capFamily6 ![c0, cPR, c8K, c8K, cPR]) C {4} := fun C hC => by
      have hCf := Finset.mem_filter.mp hC
      simpa using hSetA_curve C hCf.1 0 Q₁ cPR (by decide) 43 1 1 (by decide) le_rfl le_rfl rfl hQ₁all hord₁ hCf.2
        (fun h => absurd rfl h) (fun h => by cases h) (fun _ => rfl) (fun _ => rfl)
    let wC : Ideal GeoJets5Alg → ℕ := fun C => if h : C ∈ SetA₁ then Classical.choose (hex C h) else 0
    have hq : (42 : ℚ) * ((∑ C ∈ SetA₁, (hit C).card : ℕ) : ℚ) ≤ (bjhMix ![c0, cPR, c8K, c8K, cPR] : ℚ) / 13824 := by
      rw [Nat.cast_sum, Finset.mul_sum]
      refine (Finset.sum_le_sum fun C hC => ?_).trans
        (hBKK_last cPR hchPR (by decide) SetA₁ (Finset.filter_subset _ _) wC fun C hC => by
          dsimp only [wC]; rw [dif_pos hC]; exact (Classical.choose_spec (hex C hC)).1)
      dsimp only [wC]; rw [dif_pos hC]; exact (Classical.choose_spec (hex C hC)).2
    have h1 : ((∑ C ∈ SetA₁, (hit C).card : ℕ) : ℚ) ≤ (bjhMix ![c0, cPR, c8K, c8K, cPR] : ℚ) / ((13824 * 42 : ℕ) : ℚ) := by
      rw [le_div_iff₀ (by positivity : (0 : ℚ) < ((13824 * 42 : ℕ) : ℚ))]
      have hq' := (le_div_iff₀ (by positivity : (0 : ℚ) < 13824)).mp hq
      have hmul : ((13824 * 42 : ℕ) : ℚ) = (42 : ℚ) * 13824 := by norm_num
      rw [hmul]; linarith
    have h2 : ((∑ C ∈ SetA₁, (hit C).card : ℕ) : ℚ) ≤ (cdivNat (bjhMixFast c0 cPR c8K c8K cPR) (13824 * 42) : ℚ) := by
      rw [bjhMixFast_eq]; exact h1.trans (div_le_cdivNat_q (by norm_num))
    exact_mod_cast h2
  have hcard_A2 : (∑ C ∈ SetA₂, (hit C).card) ≤ cdivNat (bjhMixFast c0 cPR c8K c8K c8K) (13824 * 43 * 60) := by
    have hex : ∀ C (hC : C ∈ SetA₂), ∃ w : ℕ, (w : ℕ∞) ≤ LengthAt I₃ C (hC_loc C (Finset.mem_filter.mp hC).1).1 ∧
        ((43 * 60 : ℕ) : ℚ) * ((hit C).card : ℚ) ≤ (w : ℚ) * mixedDegree6 (capFamily6 ![c0, cPR, c8K, c8K, c8K]) C {4} := fun C hC => by
      have hCf := Finset.mem_filter.mp hC
      simpa using hSetA_curve C hCf.1 1 Q₂ c8K (by decide) 61 43 1 (by decide) (by decide) le_rfl rfl hQ₂all hord₂ hCf.2.2
        (fun _ => hCf.2.1) (fun h => by cases h) (fun h => by cases h) (fun _ => rfl)
    let wC : Ideal GeoJets5Alg → ℕ := fun C => if h : C ∈ SetA₂ then Classical.choose (hex C h) else 0
    have hq : ((43 * 60 : ℕ) : ℚ) * ((∑ C ∈ SetA₂, (hit C).card : ℕ) : ℚ) ≤ (bjhMix ![c0, cPR, c8K, c8K, c8K] : ℚ) / 13824 := by
      rw [Nat.cast_sum, Finset.mul_sum]
      refine (Finset.sum_le_sum fun C hC => ?_).trans
        (hBKK_last c8K hch8K (by decide) SetA₂ (Finset.filter_subset _ _) wC fun C hC => by
          dsimp only [wC]; rw [dif_pos hC]; exact (Classical.choose_spec (hex C hC)).1)
      dsimp only [wC]; rw [dif_pos hC]; exact (Classical.choose_spec (hex C hC)).2
    have h1 : ((∑ C ∈ SetA₂, (hit C).card : ℕ) : ℚ) ≤ (bjhMix ![c0, cPR, c8K, c8K, c8K] : ℚ) / ((13824 * 43 * 60 : ℕ) : ℚ) := by
      rw [le_div_iff₀ (by positivity : (0 : ℚ) < ((13824 * 43 * 60 : ℕ) : ℚ))]
      have hq' := (le_div_iff₀ (by positivity : (0 : ℚ) < 13824)).mp hq
      have hmul : ((13824 * 43 * 60 : ℕ) : ℚ) = ((43 * 60 : ℕ) : ℚ) * 13824 := by norm_num
      rw [hmul]; linarith
    have h2 : ((∑ C ∈ SetA₂, (hit C).card : ℕ) : ℚ) ≤ (cdivNat (bjhMixFast c0 cPR c8K c8K c8K) (13824 * 43 * 60) : ℚ) := by
      rw [bjhMixFast_eq]; exact h1.trans (div_le_cdivNat_q (by norm_num))
    exact_mod_cast h2
  have hcard_A3 : (∑ C ∈ SetA₃, (hit C).card) ≤ cdivNat (bjhMixFast c0 cPR c8K c8K c8K) (13824 * 43 * 61 * 60) := by
    have hex : ∀ C (hC : C ∈ SetA₃), ∃ w : ℕ, (w : ℕ∞) ≤ LengthAt I₃ C (hC_loc C (Finset.mem_filter.mp hC).1).1 ∧
        ((43 * 61 * 60 : ℕ) : ℚ) * ((hit C).card : ℚ) ≤ (w : ℚ) * mixedDegree6 (capFamily6 ![c0, cPR, c8K, c8K, c8K]) C {4} := fun C hC => by
      have hCf := Finset.mem_filter.mp hC
      simpa using hSetA_curve C hCf.1 2 Q₃ c8K (by decide) 61 43 61 (by decide) (by decide) (by decide) rfl hQ₃all hord₃ hCf.2.2.2
        (fun _ => hCf.2.1) (fun _ => hCf.2.2.1) (fun h => by cases h) (fun h => absurd rfl h)
    let wC : Ideal GeoJets5Alg → ℕ := fun C => if h : C ∈ SetA₃ then Classical.choose (hex C h) else 0
    have hq : ((43 * 61 * 60 : ℕ) : ℚ) * ((∑ C ∈ SetA₃, (hit C).card : ℕ) : ℚ) ≤ (bjhMix ![c0, cPR, c8K, c8K, c8K] : ℚ) / 13824 := by
      rw [Nat.cast_sum, Finset.mul_sum]
      refine (Finset.sum_le_sum fun C hC => ?_).trans
        (hBKK_last c8K hch8K (by decide) SetA₃ (Finset.filter_subset _ _) wC fun C hC => by
          dsimp only [wC]; rw [dif_pos hC]; exact (Classical.choose_spec (hex C hC)).1)
      dsimp only [wC]; rw [dif_pos hC]; exact (Classical.choose_spec (hex C hC)).2
    have h1 : ((∑ C ∈ SetA₃, (hit C).card : ℕ) : ℚ) ≤ (bjhMix ![c0, cPR, c8K, c8K, c8K] : ℚ) / ((13824 * 43 * 61 * 60 : ℕ) : ℚ) := by
      rw [le_div_iff₀ (by positivity : (0 : ℚ) < ((13824 * 43 * 61 * 60 : ℕ) : ℚ))]
      have hq' : ((43 * 61 * 60 : ℕ) : ℚ) * ((∑ C ∈ SetA₃, (hit C).card : ℕ) : ℚ) * 13824 ≤ (bjhMix ![c0, cPR, c8K, c8K, c8K] : ℚ) :=
        (le_div_iff₀ (by positivity : (0 : ℚ) < 13824)).mp hq
      have hmul : ((13824 * 43 * 61 * 60 : ℕ) : ℚ) = ((43 * 61 * 60 : ℕ) : ℚ) * 13824 := by norm_num
      rw [hmul]; linarith
    have h2 : ((∑ C ∈ SetA₃, (hit C).card : ℕ) : ℚ) ≤ (cdivNat (bjhMixFast c0 cPR c8K c8K c8K) (13824 * 43 * 61 * 60) : ℚ) := by
      rw [bjhMixFast_eq]; exact h1.trans (div_le_cdivNat_q (by norm_num))
    exact_mod_cast h2
  -- Now bound `SetB`: EVERY `C ∈ SetB` has `43 * 61 * 61 ≤ LengthAt I₃ C`, AND `g_C = separant5^[k] f` with `g_C ∈ C`, `separant5 g_C ∉ C`!
  have hlen_SetB (C : Ideal GeoJets5Alg) (hC : C ∈ SetB) :
      ((43 * 61 * 61 : ℕ) : ℕ∞) ≤ LengthAt I₃ C (hC_loc C (Finset.mem_filter.mp hC).1).1 := by
    have hCf := Finset.mem_filter.mp hC
    have ⟨hCp, hCht, _, _, hmin4⟩ := hC_loc C hCf.1
    haveI : C.IsPrime := hCp
    rw [hlen_eq C hCf.1]
    have hF_pow : algebraMap GeoJets5Alg (Localization.AtPrime C) F5 ∈
        IsLocalRing.maximalIdeal (Localization.AtPrime C) ^ 1 := by
      rw [pow_one, ← Localization.AtPrime.map_eq_maximalIdeal]
      exact Ideal.mem_map_of_mem _ (hmin4.1.2 (Ideal.subset_span ⟨0, rfl⟩))
    have h1 := Koala6978.Jet4.AlgGeo.mem_maximalIdeal_pow_of_vanishesTo hCf.2.1
    have h2 := Koala6978.Jet4.AlgGeo.mem_maximalIdeal_pow_of_vanishesTo hCf.2.2.1
    have h3 := Koala6978.Jet4.AlgGeo.mem_maximalIdeal_pow_of_vanishesTo hCf.2.2.2
    have hprod : (∏ i : Fin 4, (![1, 43, 61, 61] : Fin 4 → ℕ) i) = 43 * 61 * 61 := by decide
    rw [← hprod]
    exact local_length_4_5D hCp hCht ![F5, Q₁, Q₂, Q₃] ![1, 43, 61, 61] hmin4
      (fun i => by fin_cases i <;> decide)
      (fun i => by fin_cases i; exact hF_pow; exact h1; exact h2; exact h3)
  -- For each `C ∈ SetB`, split `hit C` into `hitReg C` (`RegularAt5 g_C`) and `hitSing C` (`atJet (separant5 g_C) = 0`)!
  have hC_gC (C : Ideal GeoJets5Alg) (hC : C ∈ SetB) :
      ∃ k < hf, row5ToAlg (separant5^[k] f) ∈ C ∧ row5ToAlg (separant5 (separant5^[k] f)) ∉ C := by
    have hCf := Finset.mem_filter.mp hC
    have hCall := Finset.mem_filter.mp hCf.1
    obtain ⟨γ₀, hγ₀⟩ := hCall.2
    have hγ₀f := Finset.mem_filter.mp hγ₀
    have hleadC : row4ToAlg5 (leadRow4 f) ∉ C := fun hm => by
      have h0 : evalAlg5 (extend (s γ₀)) (row4ToAlg5 (leadRow4 f)) = 0 := hγ₀f.2 hm
      have h4eq : row4ToAlg5 (leadRow4 f) = oldEmbedding (toGeneric (leadRow4 f)) := by
        rw [Koala6978.Jet4.Descent.row4ToAlg5_eq_row5ToAlg_liftRow]
        unfold row5ToAlg toAlg5 toGenericField5 Koala6978.Jet4.AlgGeo.liftRow oldEmbedding toGeneric
        change (MvPolynomial.map Koala6978.Jet4.Descent.genericToAlg
          (MvPolynomial.map Koala6978.Jet4.polyToGeneric (MvPolynomial.rename Fin.castSucc (leadRow4 f)))) =
          MvPolynomial.rename Fin.castSucc (MvPolynomial.map K1_13_6.genericCoeffs (leadRow4 f))
        rw [MvPolynomial.map_rename, MvPolynomial.map_rename, MvPolynomial.map_map]; rfl
      rw [h4eq, evalAlg5_oldEmbedding_5d] at h0
      exact hlead γ₀ hγ₀f.1 (K1_13_6_1.mem_markIdeal.mp h0)
    have hFC : F5 ∈ C := (hC_loc C hCf.1).2.2.2.2.1.2 (Ideal.subset_span ⟨0, rfl⟩)
    exact exists_iter_separant5_not_mem (hC_loc C hCf.1).1 hh1 (lt_of_le_of_lt hh10 (by decide : 10 < K1.p)) hFC hleadC
  have hSetB_split (C : Ideal GeoJets5Alg) (hC : C ∈ SetB) :
      ∃ nReg nSing : ℕ, (hit C).card ≤ nReg + nSing ∧
        (incidenceGap6977 : ℚ) * (nReg : ℚ) ≤
          (errors6977 : ℚ) * mixedDegree6 (capFamily6 ![c0, cPR, c8K, c8K, c4]) C {4} +
          (incidenceGap6977 : ℚ) * mixedDegree6 (capFamily6 ![c0, cPR, c8K, c8K, c4pt]) C {4} ∧
        (nSing : ℚ) ≤ mixedDegree6 (capFamily6 ![c0, cPR, c8K, c8K, c0]) C {4} := by
    obtain ⟨k, hk_lt, hgC_mem, hsep_not⟩ := hC_gC C hC
    let gC := separant5^[k] f
    have hCf := Finset.mem_filter.mp hC
    have ⟨hCp, _, hCdim, _, _⟩ := hC_loc C hCf.1
    have hCall := Finset.mem_filter.mp hCf.1
    obtain ⟨γ₀, hγ₀⟩ := hCall.2
    have hγ₀f := Finset.mem_filter.mp hγ₀
    -- Show `Allowed3Row5 (bf, jf, hf) gC`!
    have hgC_all : Allowed3Row5 (bf, jf, hf) gC := by
      have hf_all5 : Allowed3Row5 (bf, jf, hf) f := fun m hm => by
        have hb1 : m.sum (fun _ e => e) ≤ f.totalDegree := Finset.le_sup (f := fun s : Fin 5 →₀ ℕ => s.sum fun _ e => e) hm
        have hj1 : m.sum (fun i e => i.val * e) ≤ indexDegree f := Finset.le_sup (f := fun s : Fin 5 →₀ ℕ => s.sum fun i e => i.val * e) hm
        have hh1' : m 4 ≤ hf := by
          rw [show hf = f.degreeOf 4 from rfl, MvPolynomial.degreeOf_eq_sup]
          exact Finset.le_sup (f := fun s : Fin 5 →₀ ℕ => s 4) hm
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_five] at hb1
        rw [Finsupp.sum_fintype _ _ (fun _ => Nat.mul_zero _), Fin.sum_univ_five] at hj1
        dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two] at hj1
        exact ⟨by dsimp only [bf]; omega, by dsimp only [jf]; omega, hh1'⟩
      have hiter : ∀ n, Allowed3Row5 (bf, jf, hf) (separant5^[n] f) := fun n => by
        induction n with
        | zero => exact hf_all5
        | succ m ih =>
          rw [Function.iterate_succ_apply']
          have hpd := allowed3Row5_pderiv ih (4 : Fin 5)
          exact allowed3Row5_mono (Nat.sub_le bf 1) (Nat.sub_le jf 4) (Nat.sub_le hf 1) hpd
      exact hiter k
    have hsep_all : ∀ m ∈ (row5ToAlg (separant5 gC)).support, Allowed3 c0 m := fun m hm => by
      have hm' : m ∈ (separant5 gC).support := by
        unfold row5ToAlg toAlg5 toGenericField5 at hm
        change m ∈ (MvPolynomial.map Koala6978.Jet4.Descent.genericToAlg
          (MvPolynomial.map Koala6978.Jet4.polyToGeneric (separant5 gC))).support at hm
        exact MvPolynomial.support_map_subset _ _ (MvPolynomial.support_map_subset _ _ hm)
      have hpd := allowed3Row5_pderiv hgC_all (4 : Fin 5) m hm'
      simp only [Allowed3, ↓reduceIte] at hpd ⊢
      have hmin : min hf (jf / 4) = hf := min_eq_left (by dsimp only [jf]; omega)
      dsimp only [c0]; rw [hmin]
      exact ⟨by have := hpd.1; dsimp only [bf]; omega, by have := hpd.2.1; dsimp only [jf]; omega,
        by have := hpd.2.2; omega⟩
    let Γ_reg := (hit C).filter fun γ => RegularAt5 gC (extend (s γ))
    let Γ_sing := (hit C).filter fun γ => ¬ RegularAt5 gC (extend (s γ))
    refine ⟨Γ_reg.card, Γ_sing.card, ?_, ?_, ?_⟩
    · have hu : hit C ⊆ Γ_reg ∪ Γ_sing := fun γ hγ => by
        by_cases hr : RegularAt5 gC (extend (s γ))
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hγ, hr⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hγ, hr⟩)
      exact (Finset.card_le_card hu).trans (Finset.card_union_le _ _)
    · -- Bound `Γ_reg` via `valueCut5 133442 gC` (`c4`) + `nodeCapacity_count_77` + `point_bound6_one_5d`!
      have hpt1 := point_bound6_one_5d (caps := ![c0, cPR, c8K, c8K, c4pt])
        (hcoords_of c4pt (by decide)) (fun v => by fin_cases v <;> simp [Allowed3, c4pt])
        hCp hCdim (jetPoint5Alg (extend (s γ₀))) hγ₀f.2
      let md_b := mixedDegree6 (capFamily6 ![c0, cPR, c8K, c8K, c4]) C {4}
      have hmd_b_nn : 0 ≤ md_b := mixedDegree6_nonneg _ (h0_of _) C {4} (by rw [Finset.card_singleton]; exact hCdim.le)
      let d_nat : ℕ := Int.toNat ⌊md_b⌋
      have hd_le_md : (d_nat : ℚ) ≤ md_b := by
        have hfl_nn : 0 ≤ ⌊md_b⌋ := Int.floor_nonneg.mpr hmd_b_nn
        change ((Int.toNat ⌊md_b⌋ : ℕ) : ℚ) ≤ md_b
        rw [show ((Int.toNat ⌊md_b⌋ : ℕ) : ℚ) = ((Int.toNat ⌊md_b⌋ : ℤ) : ℚ) by norm_cast,
          Int.toNat_of_nonneg hfl_nn]
        exact Int.floor_le md_b
      have hgC_on : ∀ γ ∈ hit C, atJet gC (extend (s γ)) = 0 := fun γ hγ =>
        (evalAlg5_row5ToAlg_eq_zero_iff (extend (s γ)) gC).mp ((Finset.mem_filter.mp hγ).2 hgC_mem)
      let persistent : Finset I := Finset.univ.filter fun i => toAlg5 (valueCut5 133442 gC (node i) (w i)) ∈ C
      have hnc : K1_13_5.NodeCapacity w Γ_reg s d_nat := by
        refine ⟨persistent, fun i hi γ hγ => ?_, fun i hi => ?_⟩
        · have hmem : toAlg5 (valueCut5 133442 gC (node i) (w i)) ∈ C := (Finset.mem_filter.mp hi).2
          have hγf := Finset.mem_filter.mp hγ
          have hγc := Finset.mem_filter.mp hγf.1
          have h0 : evalAlg5 (extend (s γ)) (toAlg5 (valueCut5 133442 gC (node i) (w i))) = 0 := hγc.2 hmem
          have h0g : evalGeneric5 (extend (s γ)) (valueCut5 133442 gC (node i) (w i)) = 0 := by
            rw [Koala6978.Jet4.Descent.evalAlg5_toAlg5] at h0
            exact Koala6978.Jet4.Descent.genericToAlg_injective (h0.trans (map_zero _).symm)
          exact (evalGeneric5_valueCut5_iff_5d (by decide : 133442 ≤ K1.p) gC
            (node i) (w i) (s γ) ((hm.degree γ hγc.1).trans_lt (by decide)) (hgC_on γ hγf.1) hγf.2).mp h0g
        · have hnot : toAlg5 (valueCut5 133442 gC (node i) (w i)) ∉ C := fun hm' =>
            hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hm'⟩)
          let U := (Γ_reg.filter fun γ => (s γ).eval (node i) = w i).image fun γ => jetPoint5Alg (extend (s γ))
          have hUcard : U.card = (Γ_reg.filter fun γ => (s γ).eval (node i) = w i).card :=
            Finset.card_image_of_injOn ((jetPoint5Alg_injOn hm.to6978).mono
              (fun γ hγ => (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).1).1))
          have hpb := point_bound6_cut_5d (caps := ![c0, cPR, c8K, c8K, c4])
            (hcoords_of c4 (by unfold c4 c4ValCut5; dsimp only; exact ⟨le_max_left _ _, by omega, le_max_right _ _⟩))
            hCp hCdim U
            (fun z hz => by obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hz; exact (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).1).2)
            (toAlg5 (valueCut5 133442 gC (node i) (w i)))
            (allowed3_valueCut5_gen (by omega : 1 ≤ bf) (by omega : 4 ≤ jf) hh1 hgC_all (node i) (w i)) hnot
            (fun z hz => by
              obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hz
              have hγf := Finset.mem_filter.mp hγ
              have hγr := Finset.mem_filter.mp hγf.1
              have hγc := Finset.mem_filter.mp hγr.1
              change evalAlg5 (extend (s γ)) (toAlg5 (valueCut5 133442 gC (node i) (w i))) = 0
              rw [Koala6978.Jet4.Descent.evalAlg5_toAlg5]
              have h0g := (evalGeneric5_valueCut5_iff_5d (by decide : 133442 ≤ K1.p) gC
                (node i) (w i) (s γ) ((hm.degree γ hγc.1).trans_lt (by decide)) (hgC_on γ hγr.1) hγr.2).mpr hγf.2
              rw [h0g, map_zero])
          rw [hUcard] at hpb
          have hle_int : ((Γ_reg.filter fun γ => (s γ).eval (node i) = w i).card : ℤ) ≤ ⌊md_b⌋ :=
            Int.le_floor.mpr (by exact_mod_cast hpb)
          have hfl_nn : 0 ≤ ⌊md_b⌋ := Int.floor_nonneg.mpr hmd_b_nn
          omega
      have hcnt := nodeCapacity_count_77 (hm.mono ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))) hnc
      have hcntQ : (incidenceGap6977 : ℚ) * (Γ_reg.card : ℚ) ≤ (errors6977 : ℚ) * (d_nat : ℚ) + (incidenceGap6977 : ℚ) := by
        exact_mod_cast hcnt
      nlinarith [show (0 : ℚ) ≤ (errors6977 : ℚ) from Nat.cast_nonneg _,
                 show (0 : ℚ) ≤ (incidenceGap6977 : ℚ) from Nat.cast_nonneg _]
    · -- Bound `Γ_sing` via `row5ToAlg (separant5 gC) ∉ C` (`c0`) + `point_bound6_cut_5d`!
      let U := Γ_sing.image fun γ => jetPoint5Alg (extend (s γ))
      have hUcard : U.card = Γ_sing.card :=
        Finset.card_image_of_injOn ((jetPoint5Alg_injOn hm.to6978).mono
          (fun γ hγ => (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).1))
      have hpb := point_bound6_cut_5d (caps := ![c0, cPR, c8K, c8K, c0])
        (hcoords_of c0 (by simp [c0, bf, jf]; omega))
        hCp hCdim U
        (fun z hz => by obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hz; exact (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).2)
        (row5ToAlg (separant5 gC)) hsep_all hsep_not
        (fun z hz => by
          obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hz
          have hγs := (Finset.mem_filter.mp hγ).2
          unfold RegularAt5 at hγs; push Not at hγs
          exact (evalAlg5_row5ToAlg_eq_zero_iff (extend (s γ)) (separant5 gC)).mpr hγs)
      rwa [hUcard] at hpb
  choose nReg nSing hB_add hB_reg hB_sing using hSetB_split
  -- Sum `SetB` using `hBKK_I₃` with `wC = 43 * 61 * 61`!
  have hcard_B_reg : (∑ C ∈ SetB.attach, nReg C.1 C.2) ≤
      cdivNat (82482 * bjhMixFast c0 cPR c8K c8K c4 + 46221 * bjhMixFast c0 cPR c8K c8K c4pt)
        (13824 * 43 * 61 * 61 * 46221) := by
    have h1 := hBKK_I₃ c4 hch4 (by unfold c4 c4ValCut5; dsimp only; exact ⟨le_max_left _ _, by omega, le_max_right _ _⟩)
      SetB (fun _ => 43 * 61 * 61) (fun C hC => ⟨Ideal.mem_minimalPrimesFinset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hC).1).1, hlen_SetB C hC⟩)
    have h2 := hBKK_I₃ c4pt hchpt (by decide)
      SetB (fun _ => 43 * 61 * 61) (fun C hC => ⟨Ideal.mem_minimalPrimesFinset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hC).1).1, hlen_SetB C hC⟩)
    have hsumQ : (46221 : ℚ) * ((43 * 61 * 61 : ℕ) : ℚ) * ((∑ C ∈ SetB.attach, nReg C.1 C.2 : ℕ) : ℚ) ≤
        ((82482 * bjhMix ![c0, cPR, c8K, c8K, c4] + 46221 * bjhMix ![c0, cPR, c8K, c8K, c4pt] : ℕ) : ℚ) / 13824 := by
      have hstep : ∑ C ∈ SetB.attach, (43 * 61 * 61 : ℚ) * ((46221 : ℚ) * (nReg C.1 C.2 : ℚ)) ≤
          (82482 : ℚ) * (∑ C ∈ SetB, ((43 * 61 * 61 : ℕ) : ℚ) * mixedDegree6 (capFamily6 ![c0, cPR, c8K, c8K, c4]) C {4}) +
          (46221 : ℚ) * (∑ C ∈ SetB, ((43 * 61 * 61 : ℕ) : ℚ) * mixedDegree6 (capFamily6 ![c0, cPR, c8K, c8K, c4pt]) C {4}) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_attach SetB]
        refine Finset.sum_le_sum fun C _ => ?_
        have hr := hB_reg C.1 C.2
        change (46221 : ℚ) * (nReg C.1 C.2 : ℚ) ≤ (82482 : ℚ) * _ + (46221 : ℚ) * _ at hr
        push_cast; nlinarith
      rw [← Finset.mul_sum, ← Finset.mul_sum, ← Nat.cast_sum] at hstep
      push_cast at hstep ⊢; nlinarith
    have hq2 : ((∑ C ∈ SetB.attach, nReg C.1 C.2 : ℕ) : ℚ) ≤
        ((82482 * bjhMix ![c0, cPR, c8K, c8K, c4] + 46221 * bjhMix ![c0, cPR, c8K, c8K, c4pt] : ℕ) : ℚ) /
          ((13824 * 43 * 61 * 61 * 46221 : ℕ) : ℚ) := by
      rw [le_div_iff₀ (by positivity : (0 : ℚ) < ((13824 * 43 * 61 * 61 * 46221 : ℕ) : ℚ))]
      push_cast at hsumQ ⊢; linarith
    have hq3 : ((∑ C ∈ SetB.attach, nReg C.1 C.2 : ℕ) : ℚ) ≤
        (cdivNat (82482 * bjhMixFast c0 cPR c8K c8K c4 + 46221 * bjhMixFast c0 cPR c8K c8K c4pt)
          (13824 * 43 * 61 * 61 * 46221) : ℚ) := by
      rw [bjhMixFast_eq, bjhMixFast_eq]; exact hq2.trans (div_le_cdivNat_q (by norm_num))
    exact_mod_cast hq3
  have hcard_B_sing : (∑ C ∈ SetB.attach, nSing C.1 C.2) ≤
      cdivNat (bjhMixFast c0 cPR c8K c8K c0) (13824 * 43 * 61 * 61) := by
    have h1 := hBKK_I₃ c0 hch0 (by simp [c0, bf, jf]; omega)
      SetB (fun _ => 43 * 61 * 61) (fun C hC => ⟨Ideal.mem_minimalPrimesFinset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hC).1).1, hlen_SetB C hC⟩)
    have hsumQ : ((43 * 61 * 61 : ℕ) : ℚ) * ((∑ C ∈ SetB.attach, nSing C.1 C.2 : ℕ) : ℚ) ≤
        (bjhMix ![c0, cPR, c8K, c8K, c0] : ℚ) / 13824 := by
      rw [Nat.cast_sum, Finset.mul_sum]
      rw [← Finset.sum_attach SetB] at h1
      exact (Finset.sum_le_sum fun C _ => mul_le_mul_of_nonneg_left (hB_sing C.1 C.2) (Nat.cast_nonneg _)).trans h1
    have hq2 : ((∑ C ∈ SetB.attach, nSing C.1 C.2 : ℕ) : ℚ) ≤
        (bjhMix ![c0, cPR, c8K, c8K, c0] : ℚ) / ((13824 * 43 * 61 * 61 : ℕ) : ℚ) := by
      rw [le_div_iff₀ (by positivity : (0 : ℚ) < ((13824 * 43 * 61 * 61 : ℕ) : ℚ))]
      push_cast at hsumQ ⊢; linarith
    have hq3 : ((∑ C ∈ SetB.attach, nSing C.1 C.2 : ℕ) : ℚ) ≤
        (cdivNat (bjhMixFast c0 cPR c8K c8K c0) (13824 * 43 * 61 * 61) : ℚ) := by
      rw [bjhMixFast_eq]; exact hq2.trans (div_le_cdivNat_q (by norm_num))
    exact_mod_cast hq3
  -- Combine `C_all ⊆ SetA₁ ∪ SetA₂ ∪ SetA₃ ∪ SetB`!
  have hcov_parts : C_all ⊆ SetA₁ ∪ (SetA₂ ∪ (SetA₃ ∪ SetB)) := fun C hC => by
    by_cases h1 : Koala6978.Jet4.AlgGeo.VanishesTo C Q₁ 43
    · by_cases h2 : Koala6978.Jet4.AlgGeo.VanishesTo C Q₂ 61
      · by_cases h3 : Koala6978.Jet4.AlgGeo.VanishesTo C Q₃ 61
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hC, h1, h2, h3⟩)))
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hC, h1, h2, h3⟩)))
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hC, h1, h2⟩))
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hC, h1⟩)
  have hsum_all : (∑ C ∈ C_all, (hit C).card) ≤
      (∑ C ∈ SetA₁, (hit C).card) + (∑ C ∈ SetA₂, (hit C).card) + (∑ C ∈ SetA₃, (hit C).card) +
      (∑ C ∈ SetB.attach, nReg C.1 C.2) + (∑ C ∈ SetB.attach, nSing C.1 C.2) := by
    have hle1 : (∑ C ∈ C_all, (hit C).card) ≤ ∑ C ∈ SetA₁ ∪ (SetA₂ ∪ (SetA₃ ∪ SetB)), (hit C).card :=
      Finset.sum_le_sum_of_subset hcov_parts
    have hun {s t : Finset (Ideal GeoJets5Alg)} : (∑ C ∈ s ∪ t, (hit C).card) ≤ (∑ C ∈ s, (hit C).card) + ∑ C ∈ t, (hit C).card := by
      have := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := fun C => (hit C).card); omega
    have hB_tot : (∑ C ∈ SetB, (hit C).card) ≤ (∑ C ∈ SetB.attach, nReg C.1 C.2) + ∑ C ∈ SetB.attach, nSing C.1 C.2 := by
      rw [← Finset.sum_attach SetB, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun C _ => hB_add C.1 C.2
    calc (∑ C ∈ C_all, (hit C).card)
        ≤ ∑ C ∈ SetA₁ ∪ (SetA₂ ∪ (SetA₃ ∪ SetB)), (hit C).card := hle1
      _ ≤ (∑ C ∈ SetA₁, (hit C).card) + ∑ C ∈ SetA₂ ∪ (SetA₃ ∪ SetB), (hit C).card := hun
      _ ≤ (∑ C ∈ SetA₁, (hit C).card) + ((∑ C ∈ SetA₂, (hit C).card) + ∑ C ∈ SetA₃ ∪ SetB, (hit C).card) :=
          Nat.add_le_add_left hun _
      _ ≤ (∑ C ∈ SetA₁, (hit C).card) + ((∑ C ∈ SetA₂, (hit C).card) + ((∑ C ∈ SetA₃, (hit C).card) + ∑ C ∈ SetB, (hit C).card)) :=
          Nat.add_le_add_left (Nat.add_le_add_left hun _) _
      _ ≤ (∑ C ∈ SetA₁, (hit C).card) + ((∑ C ∈ SetA₂, (hit C).card) + ((∑ C ∈ SetA₃, (hit C).card) +
            ((∑ C ∈ SetB.attach, nReg C.1 C.2) + ∑ C ∈ SetB.attach, nSing C.1 C.2))) :=
          Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left hB_tot _) _) _
      _ = _ := by omega
  have hΓle : Γ.card ≤ ∑ C ∈ C_all, (hit C).card := (Finset.card_le_card hcov_all).trans Finset.card_biUnion_le
  have h5add {a b c d e A B C D E : ℕ} (h : Γ.card ≤ a + b + c + d + e)
      (ha : a ≤ A) (hb : b ≤ B) (hc : c ≤ C) (hd : d ≤ D) (he : e ≤ E) :
      Γ.card ≤ D + A + B + C + E := by omega
  exact h5add (hΓle.trans hsum_all) hcard_A1 hcard_A2 hcard_A3 hcard_B_reg hcard_B_sing

/-- Geometric-field symbolic-power persistence (`VanishesTo` over `GeoField`) for a height-2 prime `ZP`.
    Needs zero separability/`cycleLength < K1.p` hypothesis to extract a `Row 4` Hasse cut when `¬ IsGeoKeptSurface`,
    and still gives `MemSymbolicPower ZP (r - B.shift)` over `GeoField` via `mem_maximalIdeal_pow_of_vanishesTo`! -/
def IsGeoKeptSurface {Γ : Finset K} {s : K → Polynomial K}
    (B : Bank4Data Γ s) (ZP : Ideal GeoJets) : Prop :=
  ∀ r ∈ Finset.Icc (B.shift + 1) B.maxOrder,
    ∀ P ∈ B.U r, Koala6978.Jet4.AlgGeo.VanishesTo ZP (genToGeo P) (r - B.shift)

private theorem coeff_rename_castSucc_eq_zero_of_ne_zero {R : Type*} [CommSemiring R]
    (p : MvPolynomial (Fin 4) R) {m : Fin 5 →₀ ℕ} (hm4 : m 4 ≠ 0) :
    (MvPolynomial.rename Fin.castSucc p).coeff m = 0 := by
  apply MvPolynomial.coeff_rename_eq_zero
  intro u hu
  have h4 : (Finsupp.mapDomain Fin.castSucc u) 4 = 0 :=
    Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨j, hj⟩; exact Fin.castSucc_ne_last j hj)
  exact False.elim (hm4 (hu ▸ h4))

private theorem oldEmbedding_hasseDeriv (α : Fin 4 →₀ ℕ) (p : GeoJets) :
    oldEmbedding (hasseDeriv α p) = hasseDeriv (Finsupp.mapDomain Fin.castSucc α) (oldEmbedding p) := by
  let α5 : Fin 5 →₀ ℕ := Finsupp.mapDomain Fin.castSucc α
  ext m
  by_cases hm4 : m 4 = 0
  · let u : Fin 4 →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i : Fin 4 => m i.castSucc
    have hm_eq : Finsupp.mapDomain Fin.castSucc u = m := by
      ext i; refine Fin.lastCases ?_ (fun j => ?_) i
      · exact (Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨j, hj⟩; exact Fin.castSucc_ne_last j hj)).trans hm4.symm
      · rw [mapDomain_apply_inj (Fin.castSucc_injective 4)]; rfl
    rw [← hm_eq]
    change (MvPolynomial.rename Fin.castSucc (hasseDeriv α p)).coeff (Finsupp.mapDomain Fin.castSucc u) =
      (hasseDeriv α5 (MvPolynomial.rename Fin.castSucc p)).coeff (Finsupp.mapDomain Fin.castSucc u)
    rw [MvPolynomial.coeff_rename_mapDomain Fin.castSucc (Fin.castSucc_injective 4),
      Koala6978.Jet4.AlgGeo.coeff_hasseDeriv, Koala6978.Jet4.AlgGeo.coeff_hasseDeriv,
      ← Finsupp.mapDomain_add, MvPolynomial.coeff_rename_mapDomain Fin.castSucc (Fin.castSucc_injective 4)]
    congr 1
    apply congrArg (Nat.cast : ℕ → GeoField)
    symm
    rw [Fin.prod_univ_castSucc]
    have h4a : α5 (Fin.last 4) = 0 :=
      Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨j, hj⟩; exact Fin.castSucc_ne_last j hj)
    have h4u : (Finsupp.mapDomain Fin.castSucc u) (Fin.last 4) = 0 :=
      Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨j, hj⟩; exact Fin.castSucc_ne_last j hj)
    rw [h4u, h4a, add_zero, Nat.choose_zero_right, mul_one]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [mapDomain_apply_inj (Fin.castSucc_injective 4), show α5 j.castSucc = α j from mapDomain_apply_inj (Fin.castSucc_injective 4) α j]
  · have hl0 : (oldEmbedding (hasseDeriv α p)).coeff m = 0 :=
      coeff_rename_castSucc_eq_zero_of_ne_zero (hasseDeriv α p) hm4
    have hr0 : (hasseDeriv α5 (oldEmbedding p)).coeff m = 0 := by
      rw [Koala6978.Jet4.AlgGeo.coeff_hasseDeriv]
      have h4a : α5 4 = 0 := Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨j, hj⟩; exact Fin.castSucc_ne_last j hj)
      have hc0 : (oldEmbedding p).coeff (m + α5) = 0 :=
        coeff_rename_castSucc_eq_zero_of_ne_zero p (by simp [h4a, hm4])
      rw [hc0, mul_zero]
    rw [hl0, hr0]

private theorem pow_dvd_of_vanishesTo_span_irred_geo {q : GeoJets} (hq : Irreducible q)
    {g : GeoJets} {m : ℕ}
    (hvan : Koala6978.Jet4.AlgGeo.VanishesTo (Ideal.span ({q} : Set GeoJets)) g m) :
    q ^ m ∣ g := by
  let P : Ideal GeoJets := Ideal.span ({q} : Set GeoJets)
  have hqp : Prime q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq
  haveI hPp : P.IsPrime := (Ideal.span_singleton_prime hq.ne_zero).mpr hqp
  have hmem := Koala6978.Jet4.AlgGeo.mem_maximalIdeal_pow_of_vanishesTo hvan
  have hm_eq : IsLocalRing.maximalIdeal (Localization.AtPrime P) =
      Ideal.span ({algebraMap GeoJets (Localization.AtPrime P) q} : Set (Localization.AtPrime P)) := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_span, Set.image_singleton]
  rw [hm_eq, Ideal.span_singleton_pow, ← map_pow, Ideal.mem_span_singleton] at hmem
  obtain ⟨x, hx⟩ := hmem
  obtain ⟨⟨a, s⟩, hsx⟩ := IsLocalization.surj P.primeCompl x
  have heq_alg : algebraMap GeoJets (Localization.AtPrime P) ((s : GeoJets) * g) =
      algebraMap GeoJets (Localization.AtPrime P) (q ^ m * a) := by
    rw [map_mul, map_mul, mul_comm, hx, mul_assoc, hsx]
  obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists P.primeCompl (Localization.AtPrime P)).mp heq_alg
  have hdom : (s : GeoJets) * g = q ^ m * a := by
    have hc0 : (c : GeoJets) ≠ 0 := fun hz => c.2 (hz ▸ P.zero_mem)
    exact mul_left_cancel₀ hc0 hc
  have hndvd : ¬ q ∣ (s : GeoJets) := fun hd => s.2 (Ideal.mem_span_singleton.mpr hd)
  have hpow_dvd : ∀ k : ℕ, ∀ u v : GeoJets, (s : GeoJets) * u = q ^ k * v → q ^ k ∣ u := by
    intro k; induction k with
    | zero => intro u _ _; simp
    | succ k ih =>
      intro u v heq
      have hqu : q ∣ u := (hqp.dvd_or_dvd ⟨q ^ k * v, by rw [heq, pow_succ', mul_assoc]⟩).resolve_left hndvd
      obtain ⟨u', rfl⟩ := hqu
      have heq' : (s : GeoJets) * u' = q ^ k * v := by
        apply mul_left_cancel₀ hq.ne_zero
        calc q * ((s : GeoJets) * u') = (s : GeoJets) * (q * u') := mul_left_comm _ _ _
          _ = q ^ (k + 1) * v := heq
          _ = q * (q ^ k * v) := by rw [pow_succ', mul_assoc]
      obtain ⟨w, hw⟩ := ih u' v heq'
      exact ⟨w, by rw [hw, pow_succ', mul_assoc]⟩
  exact hpow_dvd m g a hdom

private theorem pow_dvd_gen_of_geo_pow_dvd {q : GeoJets} {F : GenJets}
    (hq : Irreducible q) (hF : Irreducible F) (hFdeg : F.totalDegree < K1.p)
    (hcomap : (Ideal.span ({q} : Set GeoJets)).comap genToGeo = Ideal.span ({F} : Set GenJets))
    {g : GenJets} {m : ℕ} (hdvd : q ^ m ∣ genToGeo g) :
    F ^ m ∣ g := by
  have hqp : Prime q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq
  have hFdeg_pos : 1 ≤ F.totalDegree := by
    by_contra h0; push_neg at h0
    have htd0 : F.totalDegree = 0 := by omega
    have hF_C : F = MvPolynomial.C (F.coeff 0) := by
      ext u; by_cases hu : u = 0
      · subst hu; simp
      · rw [MvPolynomial.coeff_C, if_neg (Ne.symm hu)]
        by_contra hnz
        have hle := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hnz)
        have hpos : 0 < u.sum (fun _ c => c) := by
          obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hu
          have h1 : u i ≤ u.sum (fun _ c => c) :=
            Finset.single_le_sum (f := fun j => u j) (fun _ _ => Nat.zero_le _) hi
          have h2 : 0 < u i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
          omega
        omega
    have hc0 : F.coeff 0 ≠ 0 := fun hc => hF.ne_zero (by rw [hF_C, hc, map_zero])
    exact hF.not_isUnit (hF_C ▸ (isUnit_iff_ne_zero.mpr hc0).map MvPolynomial.C)
  obtain ⟨u₀, hu₀, hsum_pos⟩ : ∃ u₀ ∈ F.support, 0 < u₀.sum (fun _ c => c) := by
    by_contra hnone; push_neg at hnone
    have hle : F.totalDegree ≤ 0 := Finset.sup_le fun u hu => Nat.le_zero.mpr (Nat.eq_zero_of_le_zero (hnone u hu))
    omega
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin 4, 0 < u₀ i₀ := by
    by_contra hnone; push_neg at hnone
    have hu0 : u₀ = 0 := by ext i; exact Nat.eq_zero_of_le_zero (hnone i)
    rw [hu0, Finsupp.sum_zero_index] at hsum_pos; omega
  have hpderiv_ne : MvPolynomial.pderiv i₀ F ≠ 0 := by
    intro h0
    have hc := congrArg (fun p : GenJets => p.coeff (u₀ - Finsupp.single i₀ 1)) h0
    rw [MvPolynomial.coeff_zero, MvPolynomial.coeff_pderiv] at hc
    have hadd : u₀ - Finsupp.single i₀ 1 + Finsupp.single i₀ 1 = u₀ := by
      ext i; by_cases hi : i = i₀
      · subst hi; simp; omega
      · simp [Finsupp.single_eq_of_ne hi]
    rw [hadd] at hc
    have hu_lt : u₀ i₀ < K1.p :=
      lt_of_le_of_lt ((Finset.single_le_sum (f := fun j => u₀ j) (fun _ _ => Nat.zero_le _)
        (Finsupp.mem_support_iff.mpr (by omega))).trans (MvPolynomial.le_totalDegree hu₀)) hFdeg
    have hcast_ne : ((u₀ i₀ : ℕ) : GenericField) ≠ 0 := by
      intro hz
      have hmap_eq : algebraMap (Polynomial Geom) GenericField (Polynomial.C ((u₀ i₀ : ℕ) : Geom)) = ((u₀ i₀ : ℕ) : GenericField) := by
        simp
      rw [← hmap_eq] at hz
      have hC0 : Polynomial.C ((u₀ i₀ : ℕ) : Geom) = 0 :=
        IsFractionRing.injective (Polynomial Geom) GenericField (hz.trans (map_zero _).symm)
      have hG0 : ((u₀ i₀ : ℕ) : Geom) = 0 := Polynomial.C_eq_zero.mp hC0
      have hdiv : K1.p ∣ u₀ i₀ := (CharP.cast_eq_zero_iff Geom K1.p (u₀ i₀)).mp hG0
      exact Nat.not_lt.mpr (Nat.le_of_dvd hi₀ hdiv) hu_lt
    have hcf_ne : F.coeff u₀ ≠ 0 := MvPolynomial.mem_support_iff.mp hu₀
    have hsub1 : ((((u₀ - Finsupp.single i₀ 1 : Fin 4 →₀ ℕ) i₀ + 1 : ℕ)) : GenericField) = ((u₀ i₀ : ℕ) : GenericField) := by
      congr 1; rw [Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
    have h1 : (F.coeff u₀) * ((u₀ i₀ : ℕ) : GenericField) = 0 := by
      rw [← hsub1, Nat.cast_add, Nat.cast_one]; exact hc
    exact mul_ne_zero hcf_ne hcast_ne h1
  have hpderiv_deg : (MvPolynomial.pderiv i₀ F).totalDegree < F.totalDegree := by
    have hle : (MvPolynomial.pderiv i₀ F).totalDegree ≤ F.totalDegree - 1 := by
      rw [MvPolynomial.totalDegree]; apply Finset.sup_le; intro m hm
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hm
      have hms : m + Finsupp.single i₀ 1 ∈ F.support := by
        rw [MvPolynomial.mem_support_iff]; intro h0; exact hm (by rw [h0, zero_mul])
      have hd := MvPolynomial.le_totalDegree hms
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl] at hd
      omega
    omega
  have hnot_q2 : ¬ q ^ 2 ∣ genToGeo F := by
    intro ⟨h, hh⟩
    have hpd_map : MvPolynomial.pderiv i₀ (genToGeo F) = genToGeo (MvPolynomial.pderiv i₀ F) := by
      unfold genToGeo; ext m; simp [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_map]
    have hpd_q : q ∣ MvPolynomial.pderiv i₀ (genToGeo F) := by
      rw [hh, pow_two, mul_assoc, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul]
      refine ⟨MvPolynomial.pderiv i₀ q * h + (MvPolynomial.pderiv i₀ q * h + q * MvPolynomial.pderiv i₀ h), ?_⟩
      rw [mul_left_comm (MvPolynomial.pderiv i₀ q) q h, ← mul_add]
    have hmem_gen : MvPolynomial.pderiv i₀ F ∈ Ideal.span ({F} : Set GenJets) := by
      rw [← hcomap, Ideal.mem_comap, ← hpd_map]; exact Ideal.mem_span_singleton.mpr hpd_q
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp hmem_gen
    have hw0 : w ≠ 0 := fun hz => hpderiv_ne (by rw [hw, hz, mul_zero])
    have hdeg_ge : F.totalDegree ≤ (MvPolynomial.pderiv i₀ F).totalDegree := by
      rw [hw, Koala6978.Jet4.Subcase2bCore.totalDegree_mul_eq hF.ne_zero hw0]; omega
    omega
  have hq_dvd_F : q ∣ genToGeo F := Ideal.mem_span_singleton.mp (by
    have h1 : F ∈ (Ideal.span ({q} : Set GeoJets)).comap genToGeo := by
      rw [hcomap]; exact Ideal.subset_span (Set.mem_singleton F)
    exact h1)
  obtain ⟨uF, huF⟩ := hq_dvd_F
  have hq_ndvd_uF : ¬ q ∣ uF := fun ⟨v, hv⟩ => hnot_q2 ⟨v, by rw [huF, hv, pow_two, mul_assoc]⟩
  induction m generalizing g with
  | zero => simp
  | succ m ih =>
    have hq_dvd_g : q ∣ genToGeo g := dvd_trans (dvd_pow_self q (Nat.succ_ne_zero m)) hdvd
    have hg_mem : g ∈ Ideal.span ({F} : Set GenJets) := by
      rw [← hcomap, Ideal.mem_comap]; exact Ideal.mem_span_singleton.mpr hq_dvd_g
    obtain ⟨g', rfl⟩ := Ideal.mem_span_singleton.mp hg_mem
    rw [map_mul, huF, pow_succ'] at hdvd
    obtain ⟨w, hw⟩ := hdvd
    have hq_dvd_ug' : q ^ m ∣ uF * genToGeo g' := ⟨w, by
      apply mul_left_cancel₀ hq.ne_zero
      calc q * (uF * genToGeo g') = (q * uF) * genToGeo g' := (mul_assoc _ _ _).symm
        _ = (q * q ^ m) * w := hw
        _ = q * (q ^ m * w) := mul_assoc _ _ _⟩
    have hq_dvd_g' : q ^ m ∣ genToGeo g' := by
      have haux : ∀ k : ℕ, ∀ x : GeoJets, q ^ k ∣ uF * x → q ^ k ∣ x := by
        intro k; induction k with
        | zero => intro _ _; simp
        | succ k ihk =>
          intro x ⟨y, hy⟩
          have hqx : q ∣ x := (hqp.dvd_or_dvd ⟨q ^ k * y, by rw [hy, pow_succ', mul_assoc]⟩).resolve_left hq_ndvd_uF
          obtain ⟨x', rfl⟩ := hqx
          have h1 : q ^ k ∣ uF * x' := ⟨y, by
            apply mul_left_cancel₀ hq.ne_zero
            calc q * (uF * x') = uF * (q * x') := mul_left_comm _ _ _
              _ = q ^ (k + 1) * y := hy
              _ = q * (q ^ k * y) := by rw [pow_succ', mul_assoc]⟩
          obtain ⟨z, hz⟩ := ihk x' h1
          exact ⟨z, by rw [hz, pow_succ', mul_assoc]⟩
      exact haux m (genToGeo g') hq_dvd_ug'
    obtain ⟨z, hz⟩ := ih hq_dvd_g'
    exact ⟨z, by rw [hz, pow_succ', mul_assoc]⟩

private theorem row4ToAlg5_eq_oldEmbedding (P : Row 4) :
    row4ToAlg5 P = oldEmbedding (toGeneric P) := by
  rw [Koala6978.Jet4.Descent.row4ToAlg5_eq_row5ToAlg_liftRow]
  unfold row5ToAlg toAlg5 toGenericField5 Koala6978.Jet4.AlgGeo.liftRow oldEmbedding toGeneric
  change (MvPolynomial.map Koala6978.Jet4.Descent.genericToAlg
    (MvPolynomial.map Koala6978.Jet4.polyToGeneric (MvPolynomial.rename Fin.castSucc P))) =
    MvPolynomial.rename Fin.castSucc (MvPolynomial.map K1_13_6.genericCoeffs P)
  rw [MvPolynomial.map_rename, MvPolynomial.map_rename, MvPolynomial.map_map]; rfl

private theorem row4_allowed3_castSucc {P : Row 4} {B J T : ℕ}
    (hP : InBox (K1_13.shape P) ⟨B, J, T⟩) :
    ∀ m ∈ (oldEmbedding (toGeneric P)).support, Allowed3 (B, J, 0) m := fun m hm => by
  have him : m ∈ Finset.image (Finsupp.mapDomain (Fin.castSucc : Fin 4 → Fin 5)) (toGeneric P).support := by
    rwa [← MvPolynomial.support_rename_of_injective (Fin.castSucc_injective 4)]
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp him
  have hu' : u ∈ P.support := MvPolynomial.support_map_subset _ _ hu
  have hb : u.sum (fun _ e => e) ≤ B := (Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s.sum fun _ e => e) hu').trans hP.1
  have hj : u.sum (fun i e => i.val * e) ≤ J := (Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s.sum fun i e => i.val * e) hu').trans hP.2.1
  have h4 : Finsupp.mapDomain Fin.castSucc u 4 = 0 :=
    Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨i, hi⟩; exact Fin.castSucc_ne_last i hi)
  have h0 : Finsupp.mapDomain Fin.castSucc u 0 = u 0 := mapDomain_apply_inj (Fin.castSucc_injective 4) u 0
  have h1 : Finsupp.mapDomain Fin.castSucc u 1 = u 1 := mapDomain_apply_inj (Fin.castSucc_injective 4) u 1
  have h2 : Finsupp.mapDomain Fin.castSucc u 2 = u 2 := mapDomain_apply_inj (Fin.castSucc_injective 4) u 2
  have h3 : Finsupp.mapDomain Fin.castSucc u 3 = u 3 := mapDomain_apply_inj (Fin.castSucc_injective 4) u 3
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_four] at hb
  rw [Finsupp.sum_fintype _ _ (fun _ => Nat.mul_zero _), Fin.sum_univ_four] at hj
  dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two] at hj
  simp only [Allowed3]; rw [h0, h1, h2, h3, h4]
  exact ⟨by omega, by omega, Nat.zero_le _⟩

/-- **Complete `Case 2a` Factor Handler (`case2a_factor_bound_77`):**
    Automatically builds `Q₂, Q₃` from `bank8000_77 hm 60` via `exists_avoiding_alg5` for any `f : Row 5`
    irreducible in `GeoJets5` (`1 ≤ f.degreeOf 4 ≤ 10`), avoiding `Pers_8K47` (`IsKeptFactor`)
    and `T_8K47_geo` (`IsGeoKeptSurface`)! -/
theorem case2a_factor_bound_77 {w : I → K} {Γ : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w Γ s)
    (B : Bank4Data Γ s) (hB_box : B.box = ⟨10667, 4667, 1390⟩) (hB_sh : B.shift = 60)
    (Q_PR43 : Row 4) (hQPR0 : Q_PR43 ≠ 0)
    (hQPRbox : InBox (K1_13.shape Q_PR43) ExpandedPrimary6970.primaryBox)
    (hQPRord : ∀ γ ∈ Γ, OrderAt Q_PR43 (extend (s γ)) 43)
    {b j : ℕ} (f : Row 5) (hf_irr : Irreducible (toGenericField5 f))
    (hh1 : 1 ≤ f.degreeOf 4) (hh10 : f.degreeOf 4 ≤ 10)
    (hfb : f.totalDegree ≤ b) (hfj : indexDegree f ≤ j) (h4h : 4 * f.degreeOf 4 ≤ j)
    (hon_f : ∀ γ ∈ Γ, atJet f (extend (s γ)) = 0)
    (hlead : ∀ γ ∈ Γ, atJet (leadRow4 f) (extend (s γ)) ≠ 0)
    (havoid_pers : ∀ (F_gen : GenJets), Irreducible F_gen → IsKeptFactor B F_gen →
      ∀ γ ∈ Γ, genToGeo F_gen ∉ markIdeal (extend (s γ)))
    (havoid_T47 : ∀ (ZP : Ideal GeoJets), ZP.IsPrime → ZP.height ≤ 2 →
      IsGeoKeptSurface B ZP →
      ∀ γ ∈ Γ, ¬ ZP ≤ markIdeal (extend (s γ))) :
    Γ.card ≤ case2aRegCost60 b j (f.degreeOf 4) := by
  classical
  have hf0 : f ≠ 0 := fun h => hf_irr.ne_zero (by rw [h, map_zero])
  let Q₁ : GeoJets5Alg := oldEmbedding (toGeneric Q_PR43)
  have hQ₁0 : Q₁ ≠ 0 := (MvPolynomial.rename_injective _ (Fin.castSucc_injective 4)).ne
    (K1_13_6_3_6.toGeneric_ne_zero hQPR0)
  have hQ₁_all : ∀ m ∈ Q₁.support, Allowed3 (4024, 1679, 0) m :=
    row4_allowed3_castSucc (B := 4024) (J := 1679) (T := 500) hQPRbox
  have hQ₁_ord : ∀ γ ∈ Γ, OrderAtAlg5 Q₁ (extend (s γ)) 43 := fun γ hγ => by
    change OrderAtAlg5 (oldEmbedding (toGeneric Q_PR43)) (extend (s γ)) 43
    rw [← row4ToAlg5_eq_oldEmbedding Q_PR43]
    exact orderAtAlg5_row4ToAlg5 (hQPRord γ hγ)
  have hdeg4_zero_old (q : GeoJets5Alg) (hq4 : q.degreeOf 4 = 0) :
      ∃ q₄ : GeoJets, oldEmbedding q₄ = q := by
    refine ⟨q.support.sum fun m => MvPolynomial.monomial
      (Finsupp.equivFunOnFinite.symm fun i : Fin 4 => m i.castSucc) (q.coeff m), ?_⟩
    rw [map_sum]
    conv_rhs => rw [q.as_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm4 : m 4 = 0 := by
      rw [MvPolynomial.degreeOf_eq_sup] at hq4
      exact Nat.eq_zero_of_le_zero ((Finset.le_sup (f := fun u : Fin 5 →₀ ℕ => u 4) hm).trans_eq hq4)
    unfold oldEmbedding
    change (MvPolynomial.rename Fin.castSucc) (MvPolynomial.monomial _ _) = _
    rw [MvPolynomial.rename_monomial]
    apply congrArg (fun u => MvPolynomial.monomial u (q.coeff m)); ext i; refine Fin.lastCases ?_ (fun j => ?_) i
    · exact (Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨j, hj⟩; exact Fin.castSucc_ne_last j hj)).trans hm4.symm
    · rw [mapDomain_apply_inj (Fin.castSucc_injective 4)]; rfl
  have hrel : IsRelPrime (row5ToAlg f) Q₁ := by
    intro d hdF hdQ
    by_contra hnu
    have hd0 : d ≠ 0 := fun h => hQ₁0 (by obtain ⟨c, hc⟩ := hdQ; rw [h, zero_mul] at hc; exact hc)
    have hd4 : d.degreeOf 4 = 0 := by
      obtain ⟨c, hc⟩ := hdQ
      have hc0 : c ≠ 0 := fun h => hQ₁0 (by rw [hc, h, mul_zero])
      have hdeg := MvPolynomial.degreeOf_mul_eq (n := (4 : Fin 5)) hd0 hc0
      have hq4 : Q₁.degreeOf 4 = 0 := by
        change (oldEmbedding (toGeneric Q_PR43)).degreeOf 4 = 0
        rw [← row4ToAlg5_eq_oldEmbedding Q_PR43]
        exact Koala6978.Jet4.Descent.degreeOf_four_row4ToAlg5 Q_PR43
      rw [← hc, hq4] at hdeg
      exact (Nat.add_eq_zero.mp hdeg.symm).1
    obtain ⟨q, hq_irr, hq_dvd_d⟩ := WfDvdMonoid.exists_irreducible_factor hnu hd0
    have hq4 : q.degreeOf 4 = 0 := by
      obtain ⟨c, hc⟩ := hq_dvd_d
      have hc0 : c ≠ 0 := fun h => hd0 (by rw [hc, h, mul_zero])
      have hdeg := MvPolynomial.degreeOf_mul_eq (n := (4 : Fin 5)) hq_irr.ne_zero hc0
      rw [← hc, hd4] at hdeg
      exact (Nat.add_eq_zero.mp hdeg.symm).1
    obtain ⟨q₄, hq₄_eq⟩ := hdeg4_zero_old q hq4
    have hisUnit_old : ∀ a : GeoJets, IsUnit (oldEmbedding a) → IsUnit a := fun a ha => by
      obtain ⟨u, hu⟩ := ha
      let uinv : GeoJets5Alg := ((u⁻¹ : GeoJets5Algˣ) : GeoJets5Alg)
      have hmul : oldEmbedding a * uinv = 1 := by rw [← hu]; exact u.mul_inv
      have ha0 : oldEmbedding a ≠ 0 := fun h => one_ne_zero (by rw [← hmul, h, zero_mul])
      have hb0 : uinv ≠ 0 := fun h => one_ne_zero (by rw [← hmul, h, mul_zero])
      have hdeg := MvPolynomial.degreeOf_mul_eq (n := (4 : Fin 5)) ha0 hb0
      have h1deg : (1 : GeoJets5Alg).degreeOf 4 = 0 := MvPolynomial.degreeOf_one _
      have hb4 : uinv.degreeOf 4 = 0 := by
        rw [hmul, h1deg] at hdeg
        exact (Nat.add_eq_zero.mp hdeg.symm).2
      obtain ⟨b₄, hb₄_eq⟩ := hdeg4_zero_old uinv hb4
      have heq1 : oldEmbedding (a * b₄) = oldEmbedding 1 := by rw [map_mul, hb₄_eq, hmul, map_one]
      have hab1 : a * b₄ = 1 := MvPolynomial.rename_injective _ (Fin.castSucc_injective 4) heq1
      exact isUnit_iff_exists_inv.mpr ⟨b₄, hab1⟩
    have hq₄_irr : Irreducible q₄ := by
      refine ⟨fun hu => hq_irr.not_isUnit (hq₄_eq ▸ hu.map oldEmbedding), fun a b hab => ?_⟩
      have hmul : q = oldEmbedding a * oldEmbedding b := by rw [← hq₄_eq, hab, map_mul]
      rcases hq_irr.isUnit_or_isUnit hmul with ha | hb
      · exact Or.inl (hisUnit_old a ha)
      · exact Or.inr (hisUnit_old b hb)
    let P_geo : Ideal GeoJets := Ideal.span ({q₄} : Set GeoJets)
    have hP_geo_prime : P_geo.IsPrime := (Ideal.span_singleton_prime hq₄_irr.ne_zero).mpr
      (UniqueFactorizationMonoid.irreducible_iff_prime.mp hq₄_irr)
    have hP_geo_ht : P_geo.height = 1 := by
      have hne : P_geo ≠ ⊥ := fun h => hq₄_irr.ne_zero (Ideal.mem_bot.mp (h ▸ Ideal.subset_span (Set.mem_singleton q₄)))
      have hge1 : (1 : ℕ∞) ≤ P_geo.height := by
        simpa [Ideal.height_bot] using Ideal.height_add_one_le_of_lt_of_isPrime (bot_lt_iff_ne_bot.mpr hne)
      have hle1 : P_geo.height ≤ 1 :=
        Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ P_geo
          ⟨⟨hP_geo_prime, le_rfl⟩, fun _ hQ _ => hQ.2⟩
      exact le_antisymm hle1 hge1
    let P_gen : Ideal GenJets := P_geo.comap genToGeo
    have hP_gen_prime : P_gen.IsPrime := hP_geo_prime.comap genToGeo
    have hP_gen_ht : P_gen.height = 1 := by
      rw [height_comap_genToGeo_eq hP_geo_prime]; exact hP_geo_ht
    have hP_gen_ne_bot : P_gen ≠ ⊥ := fun h => by rw [h, Ideal.height_bot] at hP_gen_ht; exact zero_ne_one hP_gen_ht
    obtain ⟨x_gen, hx_mem, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP_gen_ne_bot
    obtain ⟨g₄, hg₄_irr, hg₄_mem⟩ : ∃ g₄ : GenJets, Irreducible g₄ ∧ g₄ ∈ P_gen := by
      obtain ⟨fs, hfs_p, ⟨u, hu⟩⟩ := UniqueFactorizationMonoid.exists_prime_factors x_gen hx0
      have hprod : fs.prod ∈ P_gen := by
        have hm : fs.prod * (u : GenJets) ∈ P_gen := hu.symm ▸ hx_mem
        exact (hP_gen_prime.mem_or_mem hm).resolve_right fun h =>
          hP_gen_prime.ne_top (Ideal.eq_top_of_isUnit_mem P_gen h u.isUnit)
      have hex : ∀ s : Multiset GenJets, s.prod ∈ P_gen → ∃ p ∈ s, p ∈ P_gen := fun s =>
        Multiset.induction_on s (fun h => absurd (Ideal.eq_top_of_isUnit_mem P_gen h isUnit_one) hP_gen_prime.ne_top)
          (fun a t ih h => by
            rw [Multiset.prod_cons] at h
            rcases hP_gen_prime.mem_or_mem h with ha | ht
            · exact ⟨a, Multiset.mem_cons_self a t, ha⟩
            · obtain ⟨p, hpt, hp⟩ := ih ht; exact ⟨p, Multiset.mem_cons_of_mem hpt, hp⟩)
      obtain ⟨p, hpfs, hpP⟩ := hex fs hprod
      exact ⟨p, (hfs_p p hpfs).irreducible, hpP⟩
    have hP_gen_eq : P_gen = Ideal.span ({g₄} : Set GenJets) := by
      have hsp_p : (Ideal.span ({g₄} : Set GenJets)).IsPrime :=
        (Ideal.span_singleton_prime hg₄_irr.ne_zero).mpr (UniqueFactorizationMonoid.irreducible_iff_prime.mp hg₄_irr)
      have hle : Ideal.span ({g₄} : Set GenJets) ≤ P_gen := (Ideal.span_singleton_le_iff_mem _).mpr hg₄_mem
      have hne_bot : Ideal.span ({g₄} : Set GenJets) ≠ ⊥ := fun h =>
        hg₄_irr.ne_zero (Ideal.mem_bot.mp (h ▸ Ideal.subset_span (Set.mem_singleton g₄)))
      have hht1 : (1 : ℕ∞) ≤ (Ideal.span ({g₄} : Set GenJets)).height := by
        simpa [Ideal.height_bot] using Ideal.height_add_one_le_of_lt_of_isPrime (bot_lt_iff_ne_bot.mpr hne_bot)
      exact (Ideal.eq_of_le_of_height_le _ hle (hP_gen_ht.le.trans hht1)).symm
    let equivGen : Koala6978.Jet4.GeoJets5 ≃ₐ[GenericField] Polynomial GenJets :=
      (MvPolynomial.renameEquiv GenericField (finRotate 5)).trans (MvPolynomial.finSuccEquiv GenericField 4)
    let equivAlg : GeoJets5Alg ≃ₐ[GeoField] Polynomial GeoJets :=
      (MvPolynomial.renameEquiv GeoField (finRotate 5)).trans (MvPolynomial.finSuccEquiv GeoField 4)
    have hcoeff_comm (P : Koala6978.Jet4.GeoJets5) (k : ℕ) :
        (equivAlg (toAlg5 P)).coeff k = genToGeo ((equivGen P).coeff k) := by
      ext u
      change (((MvPolynomial.finSuccEquiv GeoField 4)
        (MvPolynomial.rename (finRotate 5) (toAlg5 P))).coeff k).coeff u = _
      rw [MvPolynomial.finSuccEquiv_coeff_coeff]
      unfold toAlg5 genToGeo
      rw [← MvPolynomial.map_rename, MvPolynomial.coeff_map, MvPolynomial.coeff_map]
      change _ = Koala6978.Jet4.Descent.genericToAlg
        ((((MvPolynomial.finSuccEquiv GenericField 4)
          (MvPolynomial.rename (finRotate 5) P)).coeff k).coeff u)
      rw [MvPolynomial.finSuccEquiv_coeff_coeff]
    have hcoeff_dvd (k : ℕ) : g₄ ∣ (equivGen (toGenericField5 f)).coeff k := by
      have hq_dvd_f : oldEmbedding q₄ ∣ row5ToAlg f := hq₄_eq.symm ▸ hq_dvd_d.trans hdF
      obtain ⟨r, hr⟩ := hq_dvd_f
      have heq_p := congrArg equivAlg hr
      rw [map_mul] at heq_p
      have heq_old_gen : ∀ r : GeoJets, equivAlg (oldEmbedding r) = Polynomial.C r := by
        intro r
        change MvPolynomial.finSuccEquiv GeoField 4
          (MvPolynomial.rename (finRotate 5) (MvPolynomial.rename Fin.castSucc r)) = Polynomial.C r
        rw [MvPolynomial.rename_rename]
        have hfun : ((finRotate 5) ∘ Fin.castSucc : Fin 4 → Fin 5) = Fin.succ := by funext i; exact rot5_castSucc i
        rw [hfun]
        induction r using MvPolynomial.induction_on with
        | C a => rw [MvPolynomial.rename_C]; exact AlgEquiv.commutes (MvPolynomial.finSuccEquiv GeoField 4) a
        | add p₁ p₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
        | mul_X p i ih => simp only [map_mul, MvPolynomial.rename_X, ih, MvPolynomial.finSuccEquiv_X_succ]
      have heq_old : equivAlg (oldEmbedding q₄) = Polynomial.C q₄ := heq_old_gen q₄
      rw [heq_old] at heq_p
      have hc := congrArg (fun p : Polynomial GeoJets => p.coeff k) heq_p
      rw [Polynomial.coeff_C_mul] at hc
      have hmem_geo : genToGeo ((equivGen (toGenericField5 f)).coeff k) ∈ P_geo := by
        rw [← hcoeff_comm (toGenericField5 f) k]; change (equivAlg (row5ToAlg f)).coeff k ∈ P_geo
        rw [hc]; exact Ideal.mem_span_singleton.mpr ⟨(equivAlg r).coeff k, rfl⟩
      have hmem_gen : (equivGen (toGenericField5 f)).coeff k ∈ Ideal.span ({g₄} : Set GenJets) :=
        hP_gen_eq ▸ hmem_geo
      exact Ideal.mem_span_singleton.mp hmem_gen
    choose ck hck using hcoeff_dvd
    let q_poly : Polynomial GenJets := ∑ k ∈ (equivGen (toGenericField5 f)).support, Polynomial.monomial k (ck k)
    have hpoly_eq : equivGen (toGenericField5 f) = Polynomial.C g₄ * q_poly := by
      apply Polynomial.ext; intro n
      rw [Polynomial.coeff_C_mul]
      change (equivGen (toGenericField5 f)).coeff n =
        g₄ * (∑ k ∈ (equivGen (toGenericField5 f)).support, Polynomial.monomial k (ck k)).coeff n
      rw [show (∑ k ∈ (equivGen (toGenericField5 f)).support, Polynomial.monomial k (ck k)).coeff n =
        ∑ k ∈ (equivGen (toGenericField5 f)).support, (Polynomial.monomial k (ck k)).coeff n from by
        change Polynomial.lcoeff GenJets n (∑ k ∈ (equivGen (toGenericField5 f)).support, Polynomial.monomial k (ck k)) = _
        rw [map_sum]; rfl]
      simp only [Polynomial.coeff_monomial, Finsupp.single_apply]
      rw [Finset.sum_ite_eq']
      split_ifs with hk
      · exact hck n
      · have h0 : (equivGen (toGenericField5 f)).coeff n = 0 := Polynomial.notMem_support_iff.mp hk
        rw [h0, mul_zero]
    have heq_gen_old_gen : ∀ r : GenJets, equivGen (MvPolynomial.rename Fin.castSucc r) = Polynomial.C r := by
      intro r
      change MvPolynomial.finSuccEquiv GenericField 4
        (MvPolynomial.rename (finRotate 5) (MvPolynomial.rename Fin.castSucc r)) = Polynomial.C r
      rw [MvPolynomial.rename_rename]
      have hfun : ((finRotate 5) ∘ Fin.castSucc : Fin 4 → Fin 5) = Fin.succ := by funext i; exact rot5_castSucc i
      rw [hfun]
      induction r using MvPolynomial.induction_on with
      | C a => rw [MvPolynomial.rename_C]; exact AlgEquiv.commutes (MvPolynomial.finSuccEquiv GenericField 4) a
      | add p₁ p₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
      | mul_X p i ih => simp only [map_mul, MvPolynomial.rename_X, ih, MvPolynomial.finSuccEquiv_X_succ]
    have heq_gen_old : equivGen (MvPolynomial.rename Fin.castSucc g₄) = Polynomial.C g₄ := heq_gen_old_gen g₄
    have hdvd_f : MvPolynomial.rename Fin.castSucc g₄ ∣ toGenericField5 f := by
      refine ⟨equivGen.symm q_poly, ?_⟩
      apply equivGen.injective; rw [map_mul, heq_gen_old, equivGen.apply_symm_apply]; exact hpoly_eq
    have hnu_g : ¬ IsUnit (MvPolynomial.rename Fin.castSucc g₄) := fun hu => by
      obtain ⟨u, hu'⟩ := hu
      let uinv : Koala6978.Jet4.GeoJets5 := ((u⁻¹ : (Koala6978.Jet4.GeoJets5)ˣ) : Koala6978.Jet4.GeoJets5)
      have h1 := congrArg equivGen (show MvPolynomial.rename Fin.castSucc g₄ * uinv = 1 by rw [← hu']; exact u.mul_inv)
      rw [map_mul, map_one, heq_gen_old] at h1
      have h0 := congrArg (fun p : Polynomial GenJets => p.coeff 0) h1
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_one_zero] at h0
      exact hg₄_irr.not_isUnit (isUnit_iff_exists_inv.mpr ⟨_, h0⟩)
    obtain ⟨w_rem, hw_rem⟩ := hdvd_f
    rcases hf_irr.isUnit_or_isUnit hw_rem with hgu | hwu
    · exact hnu_g hgu
    · have hwu_deg : w_rem.degreeOf 4 = 0 := by
        obtain ⟨u, hu'⟩ := hwu
        let uinv : Koala6978.Jet4.GeoJets5 := ((u⁻¹ : (Koala6978.Jet4.GeoJets5)ˣ) : Koala6978.Jet4.GeoJets5)
        have h1 : w_rem * uinv = 1 := by rw [← hu']; exact u.mul_inv
        have hw0 : w_rem ≠ 0 := fun h => one_ne_zero (by rw [← h1, h, zero_mul])
        have hi0 : uinv ≠ 0 := fun h => one_ne_zero (by rw [← h1, h, mul_zero])
        have hdeg := MvPolynomial.degreeOf_mul_eq (n := (4 : Fin 5)) hw0 hi0
        rw [h1, MvPolynomial.degreeOf_one] at hdeg
        exact (Nat.add_eq_zero.mp hdeg.symm).1
      have hg_deg : (MvPolynomial.rename Fin.castSucc g₄).degreeOf 4 = 0 := by
        rw [MvPolynomial.degreeOf_eq_sup]; apply Nat.eq_zero_of_le_zero; apply Finset.sup_le; intro m hm
        by_contra hpos; push_neg at hpos
        exact MvPolynomial.mem_support_iff.mp hm (coeff_rename_castSucc_eq_zero_of_ne_zero g₄ (Nat.ne_of_gt hpos))
      have hf_deg4 : (toGenericField5 f).degreeOf 4 = f.degreeOf 4 := by
        rw [← Koala6978.Jet4.Descent.degreeOf_toAlg5, ← Koala6978.Jet4.Descent.degreeOf_row5ToAlg]; rfl
      have hmul_deg := MvPolynomial.degreeOf_mul_eq (n := (4 : Fin 5))
        (p := MvPolynomial.rename Fin.castSucc g₄) (q := w_rem)
        (fun h => hf_irr.ne_zero (by rw [hw_rem, h, zero_mul]))
        (fun h => hf_irr.ne_zero (by rw [hw_rem, h, mul_zero]))
      rw [← hw_rem, hf_deg4, hg_deg, hwu_deg, add_zero] at hmul_deg
      exact absurd hmul_deg (Nat.ne_of_gt hh1)
  -- Now construct `V_good`, `Q₂`, `S_good`, `Q₃` using `B` (`Box(10667,4667,1390), shift=60`) and `exists_avoiding_alg5`!
  let I₁ := Ideal.span ({row5ToAlg f} : Set GeoJets5Alg) ⊔ Ideal.span {Q₁}
  let V_good : Finset (Ideal GeoJets5Alg) :=
    I₁.minimalPrimesFinset.filter fun V => ∃ γ ∈ Γ, V ≤ pointIdeal (jetPoint5Alg (extend (s γ)))
  have hQ₂_per (V : {x // x ∈ V_good}) :
      ∃ D : GeoJets5Alg, D ∉ V.1 ∧ (∀ m ∈ D.support, Allowed3 (10667, 4667, 0) m) ∧
        ∀ γ ∈ Γ, OrderAtAlg5 D (extend (s γ)) 61 := by
    have hVf := Finset.mem_filter.mp V.2
    have hVmin := Ideal.mem_minimalPrimesFinset.mp hVf.1
    have hVp : V.1.IsPrime := hVmin.1.1
    haveI : V.1.IsPrime := hVp
    obtain ⟨γ₀, hγ₀Γ, hVγ₀⟩ := hVf.2
    have hFV : row5ToAlg f ∈ V.1 := hVmin.1.2 (Ideal.mem_sup_left (Ideal.subset_span (Set.mem_singleton _)))
    have hQ₁V : Q₁ ∈ V.1 := hVmin.1.2 (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton _)))
    have hleadV : row4ToAlg5 (leadRow4 f) ∉ V.1 := fun hm => by
      have h0 : evalAlg5 (extend (s γ₀)) (row4ToAlg5 (leadRow4 f)) = 0 := hVγ₀ hm
      rw [row4ToAlg5_eq_oldEmbedding, evalAlg5_oldEmbedding_5d] at h0
      exact hlead γ₀ hγ₀Γ (K1_13_6_1.mem_markIdeal.mp h0)
    have hVht_le2 : V.1.height ≤ 2 := by
      have hsp : I₁ = Ideal.span ({row5ToAlg f, Q₁} : Set GeoJets5Alg) := by
        change Ideal.span ({row5ToAlg f} : Set GeoJets5Alg) ⊔ Ideal.span ({Q₁} : Set GeoJets5Alg) = _
        rw [← Ideal.span_union, Set.singleton_union]
      have hkr := Ideal.height_le_ncard_of_mem_minimalPrimes_span (by simp) (hsp ▸ hVmin)
      have hnc : ({row5ToAlg f, Q₁} : Set GeoJets5Alg).ncard ≤ 2 :=
        (Set.ncard_insert_le _ _).trans (by simp)
      exact hkr.trans (by exact_mod_cast hnc)
    have hcomap_lt := ht_comap_lt_of_leadRow4_not_mem hVp hh1 (lt_of_le_of_lt hh10 (by decide : 10 < K1.p)) hFV hleadV
    let ZP := V.1.comap oldEmbedding
    haveI : ZP.IsPrime := hVp.comap oldEmbedding
    have hZP_ne_bot : ZP ≠ ⊥ := fun h =>
      K1_13_6_3_6.toGeneric_ne_zero hQPR0 (Ideal.mem_bot.mp (h ▸ hQ₁V))
    have hZP_ht1 : ZP.height = 1 := by
      have hge1 : (1 : ℕ∞) ≤ ZP.height := by
        simpa [Ideal.height_bot] using Ideal.height_add_one_le_of_lt_of_isPrime (bot_lt_iff_ne_bot.mpr hZP_ne_bot)
      have hlt2 : ZP.height < 1 + 1 := lt_of_lt_of_le hcomap_lt hVht_le2
      exact le_antisymm (Order.le_of_lt_add_one hlt2) hge1
    obtain ⟨x_geo, hx_geo_mem, hx_geo0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hZP_ne_bot
    obtain ⟨q₄, hq₄_irr, hq₄_mem⟩ : ∃ q₄ : GeoJets, Irreducible q₄ ∧ q₄ ∈ ZP := by
      obtain ⟨fs, hfs_p, ⟨u, hu⟩⟩ := UniqueFactorizationMonoid.exists_prime_factors x_geo hx_geo0
      have hprod : fs.prod ∈ ZP := (Ideal.IsPrime.mem_or_mem inferInstance (hu.symm ▸ hx_geo_mem)).resolve_right fun h =>
        Ideal.IsPrime.ne_top inferInstance (Ideal.eq_top_of_isUnit_mem ZP h u.isUnit)
      have hex : ∀ s : Multiset GeoJets, s.prod ∈ ZP → ∃ p ∈ s, p ∈ ZP := fun s =>
        Multiset.induction_on s (fun h => absurd (Ideal.eq_top_of_isUnit_mem ZP h isUnit_one) (Ideal.IsPrime.ne_top inferInstance))
          (fun a t ih h => by
            rw [Multiset.prod_cons] at h
            rcases Ideal.IsPrime.mem_or_mem inferInstance h with ha | ht
            · exact ⟨a, Multiset.mem_cons_self a t, ha⟩
            · obtain ⟨p, hpt, hp⟩ := ih ht; exact ⟨p, Multiset.mem_cons_of_mem hpt, hp⟩)
      obtain ⟨p, hpfs, hpZ⟩ := hex fs hprod
      exact ⟨p, (hfs_p p hpfs).irreducible, hpZ⟩
    have hZP_eq : ZP = Ideal.span ({q₄} : Set GeoJets) := by
      have hsp_p : (Ideal.span ({q₄} : Set GeoJets)).IsPrime :=
        (Ideal.span_singleton_prime hq₄_irr.ne_zero).mpr (UniqueFactorizationMonoid.irreducible_iff_prime.mp hq₄_irr)
      have hle : Ideal.span ({q₄} : Set GeoJets) ≤ ZP := (Ideal.span_singleton_le_iff_mem _).mpr hq₄_mem
      have hne_bot : Ideal.span ({q₄} : Set GeoJets) ≠ ⊥ := fun h =>
        hq₄_irr.ne_zero (Ideal.mem_bot.mp (h ▸ Ideal.subset_span (Set.mem_singleton q₄)))
      have hht1 : (1 : ℕ∞) ≤ (Ideal.span ({q₄} : Set GeoJets)).height := by
        simpa [Ideal.height_bot] using Ideal.height_add_one_le_of_lt_of_isPrime (bot_lt_iff_ne_bot.mpr hne_bot)
      exact (Ideal.eq_of_le_of_height_le _ hle (hZP_ht1.le.trans hht1)).symm
    let P_gen := ZP.comap genToGeo
    haveI : P_gen.IsPrime := Ideal.IsPrime.comap genToGeo
    have hP_gen_ht : P_gen.height = 1 := by rw [height_comap_genToGeo_eq inferInstance]; exact hZP_ht1
    have hP_gen_ne_bot : P_gen ≠ ⊥ := fun h => by rw [h, Ideal.height_bot] at hP_gen_ht; exact zero_ne_one hP_gen_ht
    obtain ⟨x_gen, hx_mem, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP_gen_ne_bot
    obtain ⟨F_gen, hF_irr, hF_mem⟩ : ∃ F_gen : GenJets, Irreducible F_gen ∧ F_gen ∈ P_gen := by
      obtain ⟨fs, hfs_p, ⟨u, hu⟩⟩ := UniqueFactorizationMonoid.exists_prime_factors x_gen hx0
      have hprod : fs.prod ∈ P_gen := (Ideal.IsPrime.mem_or_mem inferInstance (hu.symm ▸ hx_mem)).resolve_right fun h =>
        Ideal.IsPrime.ne_top inferInstance (Ideal.eq_top_of_isUnit_mem P_gen h u.isUnit)
      have hex : ∀ s : Multiset GenJets, s.prod ∈ P_gen → ∃ p ∈ s, p ∈ P_gen := fun s =>
        Multiset.induction_on s (fun h => absurd (Ideal.eq_top_of_isUnit_mem P_gen h isUnit_one) (Ideal.IsPrime.ne_top inferInstance))
          (fun a t ih h => by
            rw [Multiset.prod_cons] at h
            rcases Ideal.IsPrime.mem_or_mem inferInstance h with ha | ht
            · exact ⟨a, Multiset.mem_cons_self a t, ha⟩
            · obtain ⟨p, hpt, hp⟩ := ih ht; exact ⟨p, Multiset.mem_cons_of_mem hpt, hp⟩)
      obtain ⟨p, hpfs, hpP⟩ := hex fs hprod
      exact ⟨p, (hfs_p p hpfs).irreducible, hpP⟩
    have hP_gen_eq : P_gen = Ideal.span ({F_gen} : Set GenJets) := by
      have hsp_p : (Ideal.span ({F_gen} : Set GenJets)).IsPrime :=
        (Ideal.span_singleton_prime hF_irr.ne_zero).mpr (UniqueFactorizationMonoid.irreducible_iff_prime.mp hF_irr)
      have hle : Ideal.span ({F_gen} : Set GenJets) ≤ P_gen := (Ideal.span_singleton_le_iff_mem _).mpr hF_mem
      have hne_bot : Ideal.span ({F_gen} : Set GenJets) ≠ ⊥ := fun h =>
        hF_irr.ne_zero (Ideal.mem_bot.mp (h ▸ Ideal.subset_span (Set.mem_singleton F_gen)))
      have hht1 : (1 : ℕ∞) ≤ (Ideal.span ({F_gen} : Set GenJets)).height := by
        simpa [Ideal.height_bot] using Ideal.height_add_one_le_of_lt_of_isPrime (bot_lt_iff_ne_bot.mpr hne_bot)
      exact (Ideal.eq_of_le_of_height_le _ hle (hP_gen_ht.le.trans hht1)).symm
    have hFdeg_lt : F_gen.totalDegree < K1.p := by
      have hQPR_mem : toGen Q_PR43 ∈ P_gen := by
        rw [Ideal.mem_comap, Koala6978.Jet4.Subcase2bRow4.genToGeo_toGen]; exact hQ₁V
      obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp (hP_gen_eq ▸ hQPR_mem)
      have hw0 : w ≠ 0 := fun hz => K1_13_6_3_6.toGeneric_ne_zero hQPR0 (by
        rw [← Koala6978.Jet4.Subcase2bRow4.genToGeo_toGen, hw, hz, mul_zero, map_zero])
      have hdeg_le : F_gen.totalDegree ≤ (toGen Q_PR43).totalDegree := by
        rw [hw, Koala6978.Jet4.Subcase2bCore.totalDegree_mul_eq hF_irr.ne_zero hw0]; exact Nat.le_add_right _ _
      have htoG_le : (toGen Q_PR43).totalDegree ≤ Q_PR43.totalDegree :=
        Finset.sup_le fun m hm => Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s.sum fun _ e => e)
          (MvPolynomial.support_map_subset _ _ hm)
      exact lt_of_le_of_lt (hdeg_le.trans (htoG_le.trans hQPRbox.1)) (by decide : 4024 < K1.p)
    have hF_not_kept : ¬ IsKeptFactor B F_gen := fun hk => by
      have hmemM : genToGeo F_gen ∈ markIdeal (extend (s γ₀)) := by
        have h1 : oldEmbedding (genToGeo F_gen) ∈ V.1 := hF_mem
        have h0 : evalAlg5 (extend (s γ₀)) (oldEmbedding (genToGeo F_gen)) = 0 := hVγ₀ h1
        rwa [evalAlg5_oldEmbedding_5d] at h0
      exact havoid_pers F_gen hF_irr hk γ₀ hγ₀Γ hmemM
    unfold IsKeptFactor at hF_not_kept; push_neg at hF_not_kept
    obtain ⟨r, hr, P_u, hPU, hnot_dvd⟩ := hF_not_kept
    have hPU0 : P_u ≠ 0 := fun h0 => hnot_dvd (h0 ▸ dvd_zero _)
    have hr1 : r ∈ Finset.Icc 1 B.maxOrder := Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hr).1; omega, (Finset.mem_Icc.mp hr).2⟩
    obtain ⟨R, _, hRsupp, ⟨c, hc0, hRgen⟩, hRord⟩ := B.hclear r hr1 P_u hPU hPU0
    have hRbox : InBox (K1_13.shape R) ⟨10667, 4667, 1390⟩ :=
      hB_box ▸ Koala6978.Jet4.Subcase2bRow4.inBox_of_support_subset_cols B (hRsupp ▸ B.hsupp r hr1 P_u hPU)
    have hnot_dvdR : ¬ F_gen ^ (r - 60) ∣ toGen R := fun hd => by
      rw [hRgen] at hd
      have hcu : IsUnit (MvPolynomial.C (algebraMap (Polynomial Geom) GenericField c) : GenJets) :=
        (isUnit_iff_ne_zero.mpr ((map_ne_zero_iff (algebraMap (Polynomial Geom) GenericField)
          (IsFractionRing.injective (Polynomial Geom) GenericField)).mpr hc0)).map MvPolynomial.C
      rw [← hB_sh] at hd
      exact hnot_dvd (hcu.dvd_mul_left.mp hd)
    have hnot_van : ¬ Koala6978.Jet4.AlgGeo.VanishesTo ZP (toGeneric R) (r - 60) := fun hvan => by
      have hq_dvd : q₄ ^ (r - 60) ∣ genToGeo (toGen R) := by
        rw [Koala6978.Jet4.Subcase2bRow4.genToGeo_toGen]
        exact pow_dvd_of_vanishesTo_span_irred_geo hq₄_irr (hZP_eq ▸ hvan)
      exact hnot_dvdR (pow_dvd_gen_of_geo_pow_dvd hq₄_irr hF_irr hFdeg_lt (hZP_eq ▸ hP_gen_eq) hq_dvd)
    unfold Koala6978.Jet4.AlgGeo.VanishesTo at hnot_van; push_neg at hnot_van
    obtain ⟨α, hα_lt, hα_not⟩ := hnot_van
    let α5 : Fin 5 →₀ ℕ := Finsupp.mapDomain Fin.castSucc α
    have hD_eq : oldEmbedding (hasseDeriv α (toGeneric R)) = hasseDeriv α5 (oldEmbedding (toGeneric R)) :=
      oldEmbedding_hasseDeriv α (toGeneric R)
    have hα5_ord : multiOrder α5 = multiOrder α := by
      unfold multiOrder α5; exact Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)
    refine ⟨hasseDeriv α5 (oldEmbedding (toGeneric R)), ?_, ?_, ?_⟩
    · rw [← hD_eq]; exact hα_not
    · have hRall : ∀ m ∈ (oldEmbedding (toGeneric R)).support, Allowed3 (10667, 4667, 0) m :=
        row4_allowed3_castSucc (B := 10667) (J := 4667) (T := 1390) hRbox
      exact fun m hm => allowed3_hasseDeriv hRall α5 m hm
    · intro γ hγ
      have ho := orderAtAlg5_hasseDeriv (orderAtAlg5_row4ToAlg5 (hRord γ hγ)) α5
      rw [row4ToAlg5_eq_oldEmbedding R, hα5_ord] at ho
      have hr48 : 61 ≤ r - multiOrder α := by
        have h1 : multiOrder α + 1 ≤ r - 60 := hα_lt
        have h2 : 60 ≤ r := by have := (Finset.mem_Icc.mp hr).1; omega
        exact Nat.le_sub_of_add_le (by omega)
      intro m hm; exact hr48.trans (ho m hm)
  choose D_V hDV_not hDV_all hDV_ord using hQ₂_per
  let W₂ : Submodule GeoField GeoJets5Alg := Submodule.span GeoField (Set.range D_V)
  obtain ⟨Q₂, hQ₂W, hQ₂_avoid⟩ := exists_avoiding_alg5 W₂ V_good fun V hV =>
    ⟨D_V ⟨V, hV⟩, Submodule.subset_span ⟨⟨V, hV⟩, rfl⟩, hDV_not ⟨V, hV⟩⟩
  have hQ₂_all : ∀ m ∈ Q₂.support, Allowed3 (10667, 4667, 0) m :=
    Submodule.span_induction (p := fun q _ => ∀ m ∈ q.support, Allowed3 (10667, 4667, 0) m)
      (fun _ hx => by obtain ⟨V, rfl⟩ := hx; exact hDV_all V)
      (fun m hm => by simp at hm)
      (fun _ _ _ _ ihx ihy m hm => by
        rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h1 | h2
        · exact ihx m h1
        · exact ihy m h2)
      (fun _ _ _ ihx m hm => ihx m (MvPolynomial.support_smul hm)) hQ₂W
  have hQ₂_ord : ∀ γ ∈ Γ, OrderAtAlg5 Q₂ (extend (s γ)) 61 := fun γ hγ =>
    Submodule.span_induction (p := fun q _ => OrderAtAlg5 q (extend (s γ)) 61)
      (fun _ hx => by obtain ⟨V, rfl⟩ := hx; exact hDV_ord V γ hγ)
      (fun m hm => by simp [Koala6978.Jet4.AlgGeo.shiftPoly] at hm)
      (fun _ _ _ _ ihx ihy m hm => by
        rw [map_add] at hm
        rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h1 | h2
        · exact ihx m h1
        · exact ihy m h2)
      (fun a x _ ihx m hm => by
        have hsh : Koala6978.Jet4.AlgGeo.shiftPoly (jetPoint5Alg (extend (s γ))) (a • x) =
            a • Koala6978.Jet4.AlgGeo.shiftPoly (jetPoint5Alg (extend (s γ))) x := map_smul _ a x
        rw [hsh] at hm; exact ihx m (MvPolynomial.support_smul hm)) hQ₂W
  -- Now construct `S_good` and `Q₃`!
  let J₁ := filterMinimalPrimes I₁ V_good
  let I₂ := J₁ ⊔ Ideal.span {Q₂}
  let S_good : Finset (Ideal GeoJets5Alg) :=
    I₂.minimalPrimesFinset.filter fun S => ∃ γ ∈ Γ, S ≤ pointIdeal (jetPoint5Alg (extend (s γ)))
  have hQ₃_per (S : {x // x ∈ S_good}) :
      ∃ D : GeoJets5Alg, D ∉ S.1 ∧ (∀ m ∈ D.support, Allowed3 (10667, 4667, 0) m) ∧
        ∀ γ ∈ Γ, OrderAtAlg5 D (extend (s γ)) 61 := by
    have hSf := Finset.mem_filter.mp S.2
    have hSmin := Ideal.mem_minimalPrimesFinset.mp hSf.1
    have hSp : S.1.IsPrime := hSmin.1.1
    haveI : S.1.IsPrime := hSp
    obtain ⟨γ₀, hγ₀Γ, hSγ₀⟩ := hSf.2
    have hFS : row5ToAlg f ∈ S.1 := hSmin.1.2 (Ideal.mem_sup_left ((le_filterMinimalPrimes I₁ V_good)
      (Ideal.mem_sup_left (Ideal.subset_span (Set.mem_singleton _)))))
    have hleadS : row4ToAlg5 (leadRow4 f) ∉ S.1 := fun hm => by
      have h0 : evalAlg5 (extend (s γ₀)) (row4ToAlg5 (leadRow4 f)) = 0 := hSγ₀ hm
      rw [row4ToAlg5_eq_oldEmbedding, evalAlg5_oldEmbedding_5d] at h0
      exact hlead γ₀ hγ₀Γ (K1_13_6_1.mem_markIdeal.mp h0)
    have hSht_le3 : S.1.height ≤ 3 := by
      obtain ⟨V, hVmin, hVS⟩ := Ideal.exists_minimalPrimes_le (I := J₁) (le_sup_left.trans hSmin.1.2)
      haveI : V.IsPrime := hVmin.1.1
      obtain ⟨V', hV'min, hV'V⟩ := Ideal.exists_minimalPrimes_le (I := I₁) ((le_filterMinimalPrimes I₁ V_good).trans hVmin.1.2)
      have hV'good : V' ∈ V_good := Finset.mem_filter.mpr ⟨Ideal.mem_minimalPrimesFinset.mpr hV'min, γ₀, hγ₀Γ, (hV'V.trans hVS).trans hSγ₀⟩
      have hJ₁V' : J₁ ≤ V' := fun g hg => by
        haveI : V'.IsPrime := hV'min.1.1
        simp only [J₁, filterMinimalPrimes, Ideal.mem_iInf] at hg
        have hle_m : I₁.map (algebraMap GeoJets5Alg (Localization.AtPrime V')) ≤
            IsLocalRing.maximalIdeal (Localization.AtPrime V') := by
          rw [← Localization.AtPrime.map_eq_maximalIdeal]; exact Ideal.map_mono hV'min.1.2
        have hcm : (I₁.map (algebraMap GeoJets5Alg (Localization.AtPrime V'))).comap
            (algebraMap GeoJets5Alg (Localization.AtPrime V')) ≤ V' := by
          have h1 := Ideal.comap_mono (f := algebraMap GeoJets5Alg (Localization.AtPrime V')) hle_m
          rwa [comap_maximalIdeal_atPrime_5d V'] at h1
        exact hcm (hg V' hV'good hV'min.1.1)
      have hV_I₁ : V ∈ I₁.minimalPrimes := (le_antisymm hV'V (hVmin.2 ⟨hV'min.1.1, hJ₁V'⟩ hV'V)) ▸ hV'min
      have hV_le2 : V.height ≤ 2 := by
        have hsp : I₁ = Ideal.span ({row5ToAlg f, Q₁} : Set GeoJets5Alg) := by
          change Ideal.span ({row5ToAlg f} : Set GeoJets5Alg) ⊔ Ideal.span ({Q₁} : Set GeoJets5Alg) = _
          rw [← Ideal.span_union, Set.singleton_union]
        have hkr := Ideal.height_le_ncard_of_mem_minimalPrimes_span (by simp) (hsp ▸ hV_I₁)
        have hnc : ({row5ToAlg f, Q₁} : Set GeoJets5Alg).ncard ≤ 2 :=
          (Set.ncard_insert_le _ _).trans (by simp)
        exact hkr.trans (by exact_mod_cast hnc)
      have hS_min_V : S.1 ∈ (V ⊔ Ideal.span {Q₂}).minimalPrimes :=
        ⟨⟨hSp, sup_le hVS (le_sup_right.trans hSmin.1.2)⟩, fun P hP hPS =>
          hSmin.2 ⟨hP.1, sup_le (hVmin.1.2.trans (le_sup_left.trans hP.2)) (le_sup_right.trans hP.2)⟩ hPS⟩
      have hS_le_V1 : S.1.height ≤ V.height + 1 := by
        by_cases hQ₂V : Q₂ ∈ V
        · have hsup : V ⊔ Ideal.span {Q₂} = V := sup_eq_left.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hQ₂V)
          have hSV : S.1 = V := le_antisymm (hS_min_V.2 ⟨hVmin.1.1, hsup.le⟩ hVS) hVS
          rw [hSV]; exact le_self_add
        · have hdrop := MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_add_one hQ₂V hS_min_V
          have hsumS := prime_natDegree_add_height_toNat_eq_five S.1
          have hsumV := prime_natDegree_add_height_toNat_eq_five V
          have hfinS := Koala6978.Jet4.Descent.prime_height_ne_top_5D S.1
          have hfinV := Koala6978.Jet4.Descent.prime_height_ne_top_5D V
          have htoNat : S.1.height.toNat = V.height.toNat + 1 := by omega
          rw [← ENat.coe_toNat hfinS, ← ENat.coe_toNat hfinV, htoNat]; norm_cast
      exact hS_le_V1.trans (add_le_add hV_le2 le_rfl)
    have hcomap_lt := ht_comap_lt_of_leadRow4_not_mem hSp hh1 (lt_of_le_of_lt hh10 (by decide : 10 < K1.p)) hFS hleadS
    let ZP := S.1.comap oldEmbedding
    haveI : ZP.IsPrime := hSp.comap oldEmbedding
    have hZP_ht2 : ZP.height ≤ 2 := Order.le_of_lt_add_one (show ZP.height < 2 + 1 from lt_of_lt_of_le hcomap_lt hSht_le3)
    have hZP_not_kept : ¬ IsGeoKeptSurface B ZP := fun hk => by
      have hleM : ZP ≤ markIdeal (extend (s γ₀)) := fun g hg => by
        have h0 : evalAlg5 (extend (s γ₀)) (oldEmbedding g) = 0 := hSγ₀ hg
        rwa [evalAlg5_oldEmbedding_5d] at h0
      exact havoid_T47 ZP inferInstance hZP_ht2 hk γ₀ hγ₀Γ hleM
    unfold IsGeoKeptSurface at hZP_not_kept; push_neg at hZP_not_kept
    obtain ⟨r, hr, P_u, hPU, hnot_vanP⟩ := hZP_not_kept
    have hPU0 : P_u ≠ 0 := fun h0 => hnot_vanP (by rw [h0, map_zero]; intro α _; rw [map_zero]; exact ZP.zero_mem)
    have hr1 : r ∈ Finset.Icc 1 B.maxOrder := Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hr).1; omega, (Finset.mem_Icc.mp hr).2⟩
    obtain ⟨R, _, hRsupp, ⟨c, hc0, hRgen⟩, hRord⟩ := B.hclear r hr1 P_u hPU hPU0
    have hRbox : InBox (K1_13.shape R) ⟨10667, 4667, 1390⟩ :=
      hB_box ▸ Koala6978.Jet4.Subcase2bRow4.inBox_of_support_subset_cols B (hRsupp ▸ B.hsupp r hr1 P_u hPU)
    have hnot_van : ¬ Koala6978.Jet4.AlgGeo.VanishesTo ZP (toGeneric R) (r - 60) := fun hvan => by
      apply hnot_vanP; rw [hB_sh]; intro α hα
      have hmap : toGeneric R = MvPolynomial.C (algebraMap GenericField GeoField (algebraMap (Polynomial Geom) GenericField c)) * genToGeo P_u := by
        rw [← Koala6978.Jet4.Subcase2bRow4.genToGeo_toGen, hRgen, map_mul, genToGeo, MvPolynomial.map_C]
      have hhd : hasseDeriv α (toGeneric R) =
          MvPolynomial.C (algebraMap GenericField GeoField (algebraMap (Polynomial Geom) GenericField c)) * hasseDeriv α (genToGeo P_u) := by
        rw [hmap]
        ext m; simp only [Koala6978.Jet4.AlgGeo.coeff_hasseDeriv, MvPolynomial.coeff_C_mul]; ring
      have hmem : MvPolynomial.C (algebraMap GenericField GeoField (algebraMap (Polynomial Geom) GenericField c)) *
          hasseDeriv α (genToGeo P_u) ∈ ZP := hhd ▸ hvan α hα
      have hc_ne : algebraMap GenericField GeoField (algebraMap (Polynomial Geom) GenericField c) ≠ 0 :=
        (map_ne_zero_iff (algebraMap GenericField GeoField) (algebraMap GenericField GeoField).injective).mpr
          ((map_ne_zero_iff (algebraMap (Polynomial Geom) GenericField)
            (IsFractionRing.injective (Polynomial Geom) GenericField)).mpr hc0)
      exact (Ideal.IsPrime.mem_or_mem inferInstance hmem).resolve_left fun hC =>
        Ideal.IsPrime.ne_top inferInstance (Ideal.eq_top_of_isUnit_mem ZP hC ((isUnit_iff_ne_zero.mpr hc_ne).map MvPolynomial.C))
    unfold Koala6978.Jet4.AlgGeo.VanishesTo at hnot_van; push_neg at hnot_van
    obtain ⟨α, hα_lt, hα_not⟩ := hnot_van
    let α5 : Fin 5 →₀ ℕ := Finsupp.mapDomain Fin.castSucc α
    have hD_eq : oldEmbedding (hasseDeriv α (toGeneric R)) = hasseDeriv α5 (oldEmbedding (toGeneric R)) :=
      oldEmbedding_hasseDeriv α (toGeneric R)
    have hα5_ord : multiOrder α5 = multiOrder α := by
      unfold multiOrder α5; exact Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)
    refine ⟨hasseDeriv α5 (oldEmbedding (toGeneric R)), ?_, ?_, ?_⟩
    · rw [← hD_eq]; exact hα_not
    · have hRall : ∀ m ∈ (oldEmbedding (toGeneric R)).support, Allowed3 (10667, 4667, 0) m :=
        row4_allowed3_castSucc (B := 10667) (J := 4667) (T := 1390) hRbox
      exact fun m hm => allowed3_hasseDeriv hRall α5 m hm
    · intro γ hγ
      have ho := orderAtAlg5_hasseDeriv (orderAtAlg5_row4ToAlg5 (hRord γ hγ)) α5
      rw [row4ToAlg5_eq_oldEmbedding R, hα5_ord] at ho
      have hr48 : 61 ≤ r - multiOrder α := by
        have h1 : multiOrder α + 1 ≤ r - 60 := hα_lt
        have h2 : 60 ≤ r := by have := (Finset.mem_Icc.mp hr).1; omega
        exact Nat.le_sub_of_add_le (by omega)
      intro m hm; exact hr48.trans (ho m hm)
  choose D_S hDS_not hDS_all hDS_ord using hQ₃_per
  let W₃ : Submodule GeoField GeoJets5Alg := Submodule.span GeoField (Set.range D_S)
  obtain ⟨Q₃, hQ₃W, hQ₃_avoid⟩ := exists_avoiding_alg5 W₃ S_good fun S hS =>
    ⟨D_S ⟨S, hS⟩, Submodule.subset_span ⟨⟨S, hS⟩, rfl⟩, hDS_not ⟨S, hS⟩⟩
  have hQ₃_all : ∀ m ∈ Q₃.support, Allowed3 (10667, 4667, 0) m :=
    Submodule.span_induction (p := fun q _ => ∀ m ∈ q.support, Allowed3 (10667, 4667, 0) m)
      (fun _ hx => by obtain ⟨S, rfl⟩ := hx; exact hDS_all S)
      (fun m hm => by simp at hm)
      (fun _ _ _ _ ihx ihy m hm => by
        rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h1 | h2
        · exact ihx m h1
        · exact ihy m h2)
      (fun _ _ _ ihx m hm => ihx m (MvPolynomial.support_smul hm)) hQ₃W
  have hQ₃_ord : ∀ γ ∈ Γ, OrderAtAlg5 Q₃ (extend (s γ)) 61 := fun γ hγ =>
    Submodule.span_induction (p := fun q _ => OrderAtAlg5 q (extend (s γ)) 61)
      (fun _ hx => by obtain ⟨S, rfl⟩ := hx; exact hDS_ord S γ hγ)
      (fun m hm => by simp [Koala6978.Jet4.AlgGeo.shiftPoly] at hm)
      (fun _ _ _ _ ihx ihy m hm => by
        rw [map_add] at hm
        rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h1 | h2
        · exact ihx m h1
        · exact ihy m h2)
      (fun a x _ ihx m hm => by
        have hsh : Koala6978.Jet4.AlgGeo.shiftPoly (jetPoint5Alg (extend (s γ))) (a • x) =
            a • Koala6978.Jet4.AlgGeo.shiftPoly (jetPoint5Alg (extend (s γ))) x := map_smul _ a x
        rw [hsh] at hm; exact ihx m (MvPolynomial.support_smul hm)) hQ₃W
  exact bkk_case2a_4cut_77 hm f hf0 hh1 hh10 hfb hfj h4h hon_f hlead Q₁ Q₂ Q₃
    hrel hQ₁_all hQ₂_all hQ₃_all hQ₁_ord hQ₂_ord hQ₃_ord V_good hQ₂_avoid S_good hQ₃_avoid
    (fun γ hγ V hVm hnot hle => hnot (Finset.mem_filter.mpr ⟨Ideal.mem_minimalPrimesFinset.mpr hVm, γ, hγ, hle⟩))
    (fun γ hγ S hSm hnot hle => hnot (Finset.mem_filter.mpr ⟨Ideal.mem_minimalPrimesFinset.mpr hSm, γ, hγ, hle⟩))

/-! ### Section 6: Exact `m = 66` Row-5 Anchor for `6977` (`anchor66_exists_xdeg`, `B ≤ 88, J ≤ 41, H ≤ 8`) -/

section Anchor66XDeg

open Koala6978.Jet4.NodeRank ReedSolomon.HiddenDerivative PolynomialDifferential Polynomial

private def aCut66List : List ℕ :=
  [ 0,  0,  0,  0,  0,  0,  0,  0,  0, 62, 60, 57, 55, 53, 52, 51,
   50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35,
   34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 21, 20,
   19, 18, 17, 17, 16, 15, 14, 14, 13, 12, 12, 11, 10, 10,  9,  8,
    8,  7,  7,  6,  6,  5,  5,  5,  4,  4,  3,  3,  3,  3,  2,  2,
    2,  1,  1,  1,  1,  1,  1,  0,  0]

private def aCut66 (s : ℕ) : ℕ := aCut66List.getD s 0

private def anchor66DimCheck24 : ℤ :=
  fsum (fun s =>
    24 * ((66 * 179662 : ℤ) - 133441 * (s : ℤ)) * flayerCard5 s 41 8 + flayerIdx24 s 41 8) 0 89

private def anchor66RankCheck24 : ℤ :=
  fsum (fun s => frowSum24 66 41 8 (min s 41) s (aCut66 s)) 0 89

private theorem anchor66DimCheck24_ge : (24 * 2801491233486 : ℤ) ≤ anchor66DimCheck24 := by
  decide +kernel

private theorem anchor66RankCheck24_le : anchor66RankCheck24 ≤ 24 * 10686634 := by
  decide +kernel

private theorem anchor66Room : 262144 * 10686634 < 2801491233486 := by
  decide

private abbrev anchorSpace66 : Submodule K1_13.Geom SourcePoly5 :=
  eulerSpace5 66 179662 133441 88 41 8

private instance instFiniteAnchorSpace66 : Module.Finite K1_13.Geom anchorSpace66 :=
  eulerSpace5_finite 66 179662 133441 88 41 8 (by decide)

private theorem finrank_anchorSpace66_ge :
    2801491233486 ≤ Module.finrank K1_13.Geom anchorSpace66 := by
  have h1 := finrank_eulerSpace5_ge 66 179662 133441 88 41 8 (by decide)
  have heq : anchor66DimCheck24 =
      ∑ s ∈ Finset.range 89,
        (24 * ((66 * 179662 : ℤ) - 133441 * (s : ℤ)) * layerCard5 s 41 8 + layerIdx24 s 41 8) := by
    unfold anchor66DimCheck24
    rw [fsum_zero_eq_sum_range]
    simp only [flayerCard5_eq, flayerIdx24_eq]
  have h2 : (24 * 2801491233486 : ℤ) ≤ 24 * (Module.finrank K1_13.Geom anchorSpace66 : ℤ) :=
    (heq ▸ anchor66DimCheck24_ge).trans h1
  omega

private def anchorRow66 (w : K1.I → K1.K) (i : K1.I) :
    anchorSpace66 →ₗ[K1_13.Geom] Local5 :=
  (localConstraintAt 66 (K1_13.embed (K1.node i)) (K1_13.embed (w i))).domRestrict anchorSpace66

private theorem anchorRow66_rank (w : K1.I → K1.K) (i : K1.I) :
    Module.finrank K1_13.Geom (LinearMap.range (anchorRow66 w i)) ≤ 10686634 := by
  have h1 := euler_node_rank_le_5 66 179662 133441 88 41 8 (by decide) aCut66
    (K1_13.embed (K1.node i)) (K1_13.embed (w i))
  have heq : anchor66RankCheck24 =
      ∑ s ∈ Finset.range 89, rowSum24 66 41 8 (min s 41) s (aCut66 s) := by
    unfold anchor66RankCheck24
    rw [fsum_zero_eq_sum_range]
    simp only [frowSum24_eq]
  have h2 : 24 * (Module.finrank K1_13.Geom (LinearMap.range (anchorRow66 w i)) : ℤ) ≤ 24 * 10686634 :=
    h1.trans (heq ▸ anchor66RankCheck24_le)
  omega

private theorem exists_local66 (w : K1.I → K1.K) :
    ∃ Q : anchorSpace66, Q ≠ 0 ∧ ∀ i : K1.I, anchorRow66 w i Q = 0 := by
  have hr : (∑ i : K1.I, Module.finrank K1_13.Geom (LinearMap.range (anchorRow66 w i))) ≤
      262144 * 10686634 := calc
    _ ≤ ∑ _ : K1.I, (10686634 : ℕ) := Finset.sum_le_sum fun i _ => anchorRow66_rank w i
    _ = 262144 * 10686634 := by simp
  have hroom : 262144 * 10686634 < Module.finrank K1_13.Geom anchorSpace66 :=
    anchor66Room.trans_le finrank_anchorSpace66_ge
  exact LinearMap.exists_ne_zero_of_sum_finrank_range_lt (anchorRow66 w) (hr.trans_lt hroom)

private theorem coeff_flatten5_66 (P : Row5) (m : Fin 5 →₀ ℕ) (i : ℕ) :
    ((MvPolynomial.optionEquivRight K1_13.Geom (Fin 5)).symm P).coeff (m.optionElim i) =
      (P.coeff m).coeff i := by
  rw [← MvPolynomial.optionEquivRight_coeff_coeff, AlgEquiv.apply_symm_apply]

/-- Exact `m_anc = 66` Row-5 anchor for `6977` (`A = 179,662`, `D = 133,441`):
    `B ≤ 88, J ≤ 41, H ≤ 8`, `(P.coeff m).natDegree ≤ 11,857,692`, vanishing on all `γ ∈ Γ`! -/
theorem anchor66_exists_xdeg {w Γ s} (hm : Messages6977 w Γ s) :
    ∃ P : Row5, P ≠ 0 ∧ P.totalDegree ≤ 88 ∧ K1_13.indexDegree P ≤ 41 ∧
      P.degreeOf 4 ≤ 8 ∧
      (∀ m ∈ P.support, (P.coeff m).natDegree ≤ 11857692) ∧
      ∀ γ ∈ Γ, K1_13.atJet P (K1_13.extend (s γ)) = 0 := by
  classical
  obtain ⟨Q, hQ, hloc⟩ := exists_local66 w
  let P : Row5 := MvPolynomial.optionEquivRight K1_13.Geom (Fin 5) Q.val
  have hP : P ≠ 0 := fun h => hQ (Subtype.ext ((MvPolynomial.optionEquivRight K1_13.Geom (Fin 5)).injective
    (h.trans (map_zero _).symm)))
  have hmem_box : ∀ m ∈ P.support,
      m.sum (fun _ a => a) ≤ 88 ∧ m.sum (fun i a => i.val * a) ≤ 41 ∧ m 4 ≤ 8 ∧
        (P.coeff m).natDegree ≤ 11857692 := by
    intro m hm_supp
    have hne : P.coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm_supp
    let d := (P.coeff m).natDegree
    have hdc : (P.coeff m).coeff d ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hne
    let u : SourceExp5 := m.optionElim d
    have hu : u ∈ Q.val.support := by
      rw [MvPolynomial.mem_support_iff]
      have hcf := coeff_flatten5_66 P m d
      rw [show (MvPolynomial.optionEquivRight K1_13.Geom (Fin 5)).symm P = Q.val from
        AlgEquiv.symm_apply_apply _ _] at hcf
      rw [hcf]; exact hdc
    have helig : BoxEligible5 88 41 8 u := (Q.property hu).1
    have hwt : u.weight (PolynomialDifferential.differentialWeight (d := 4) 133441) < 66 * 179662 := (Q.property hu).2
    have hdeg_eq : m.sum (fun _ a => a) = u.weight (jetDegreeWeight (d := 4)) := by
      rw [source_jetDegree5]; simp [u, Finsupp.sum_fintype, Fin.sum_univ_five]
    have hidx_eq : m.sum (fun i a => i.val * a) = u.weight (jetDerivativeWeight (d := 4)) := by
      rw [source_jetDerivative5]; simp [u, Finsupp.sum_fintype, Fin.sum_univ_five]
    have h4_eq : m 4 = u (some 4) := by simp [u]
    have hd_le : d ≤ u.weight (differentialWeight (d := 4) 133441) := by
      have hnone : u none = d := by simp [u]
      have hsingle : u none * differentialWeight (d := 4) 133441 none ≤
          u.weight (differentialWeight (d := 4) 133441) := by
        rw [Finsupp.weight_apply, Finsupp.sum_fintype]
        · exact Finset.single_le_sum (f := fun x => u x * differentialWeight (d := 4) 133441 x)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ none)
        · intro x; simp
      have hdw : differentialWeight (d := 4) 133441 none = 1 := rfl
      rw [hnone, hdw, mul_one] at hsingle; exact hsingle
    refine ⟨hdeg_eq ▸ helig.1, hidx_eq ▸ helig.2.1, h4_eq ▸ helig.2.2, ?_⟩
    exact (hd_le.trans hwt.le).trans (by decide)
  refine ⟨P, hP,
    by rw [MvPolynomial.totalDegree, Finset.sup_le_iff]; intro m hm; exact (hmem_box m hm).1,
    by rw [K1_13.indexDegree, Finset.sup_le_iff]; intro m hm; exact (hmem_box m hm).2.1,
    by rw [MvPolynomial.degreeOf_eq_sup, Finset.sup_le_iff]; intro m hm; exact (hmem_box m hm).2.2.1,
    fun m hm => (hmem_box m hm).2.2.2, ?_⟩
  intro γ hγ
  rw [atJet_unflatten5]
  obtain ⟨T, hTcard, hThits⟩ := hm.hits γ hγ
  have hSdeg : (K1_13.extend (s γ)).natDegree ≤ 133441 :=
    Polynomial.natDegree_map_le.trans (hm.degree γ hγ)
  have hspec_deg : (differentialSpecialization Q.val (K1_13.extend (s γ))).natDegree < 66 * 179662 := by
    have h1 := natDegree_differentialSpecialization_le Q.val (K1_13.extend (s γ)) hSdeg
    have h2 : differentialWeightedDegree 133441 Q.val ≤ 66 * 179662 - 1 := by
      rw [differentialWeightedDegree, MvPolynomial.weightedTotalDegree, Finset.sup_le_iff]
      intro u hu
      have hlt : u.weight (differentialWeight (d := 4) 133441) < 66 * 179662 := (Q.property hu).2
      omega
    exact (h1.trans h2).trans_lt (by decide)
  have heval (i : K1.I) (hi : i ∈ T) :
      (K1_13.extend (s γ)).eval (K1_13.embed (K1.node i)) = K1_13.embed (w i) := by
    rw [K1_13.extend, Polynomial.eval_map, Polynomial.eval₂_hom, hThits i hi]
  exact eq_zero_of_natDegree_lt_mul_of_pow_X_sub_C_dvd_at_injOn
    (fun i => K1_13.embed (K1.node i)) T 66 179662
    ((RingHom.injective K1_13.embed).comp K1.node.injective).injOn hTcard
    (fun i hi => X_sub_C_pow_dvd_differentialSpecialization_of_contact
      Q.val (K1_13.extend (s γ)) (K1_13.embed (K1.node i)) (K1_13.embed (w i))
      (heval i hi) (hloc i))
    hspec_deg

end Anchor66XDeg

end
end Koala6978.Jet4.Subcase2bCase2aCut

end

-- merged module: Jet4_Subcase2bSing
section
set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 400000
set_option maxRecDepth 50000

/-!
# Bank Cut Extraction, Singular Mark Bounds, & Single-Factor Rung/NonInv Handlers (`Jet4_Subcase2bSing`)

Proves with zero `sorry`:
1. `orderAt_div_pow_ge`: exact domain minimum-degree additivity (`OrderAt (F^k * Q') S r → ¬ OrderAt F S (M + 1) → OrderAt Q' S (r - M * k)`).
2. `not_orderAt_two_of_separant_ne_zero`: regular marks have `¬ OrderAt F S 2`.
3. `exists_bank_cut_M`, `exists_bank_cut_of_not_kept`, `exists_surface_cut_of_not_kept`:
   extracts coprime `Q' : Row 4` (`¬ toGen F ∣ toGen Q'`, `OrderAt Q' (s γ) l1`) from `checkFactorFailBox4M` / `¬ IsKeptFactor`,
   and `Q_Z : Row 4` (`toGeneric Q_Z ∉ ZP`, `OrderAt Q_Z ≥ lZ`) from `¬ IsKeptSurface`!
4. `pure_sing_bound_77`, `half_split_sing_bound_77`, `high_ord_sing_bound_77`:
   unified singular mark handlers via `bkk_4cut_bvp_5D_gen` + `cycleLength_ge_mul_orderAtPrime` + `orderAtPrime_pderiv_ge` + `subcase2c_row1_bound`.
5. `rung_factor_bound_77` & `noninv_factor_bound_77`:
   complete single-factor `Row 4` handlers matching `rungLeafCost` and `nonInvLeafCost` in `Jet4_Subcase2bBudgets`!
-/

namespace Koala6978.Jet4.Subcase2bSing

noncomputable section

open Finset MvPolynomial Ideal
open K1 (I K)
open K1_13 (Geom Row Shape InBox shape extend atJet OrderAt indexDegree)
open K1_13_7_2 (liftLower lowerFlow eval_liftLower eval_lowerFlow)
open K1_13_6 (GenericField GeoField GeoJets toGeneric markIdeal separant intersectionIdeal divisorIdeal Invariant cycleLength)
open K1_13_6_2 (GeoJets5)
open K1_13_6_2_4 (cylinder sectionIdeal pointIdeal oldEmbedding)
open Koala6978.Jet4 (Messages6978 GeoJets5Alg toGenericField5)
open Koala6978.Jet4.AlgGeo (principalCut_cycleLength_ge hasseDeriv multiOrder VanishesTo coeff_hasseDeriv shiftPoly_hasseDeriv hasseDeriv_leibniz)
open Koala6978.Jet4.Descent (Messages6977 errors6977 incidenceGap6977 pr714LayerNeed77
  toAlg5 evalAlg5 jetPoint5Alg liftRow4To5 flowRow4To5 allowed3_mono allowed3_hasseDeriv
  allowed3Row5_mono allowed3Row5_liftRow4To5 allowed3Row5_flowRow4To5
  cycleLength_intersection_ge_of_vanishesTo orderAtPrime orderAtPrime_pderiv_ge
  cycleLength_ge_mul_orderAtPrime subcase2c_row1_bound noncyl_comap3_height_le_one
  le_orderAtPrime_of_mem_maxPow)
open Koala6978.Jet4.Case2C (BJHCap Chamber3 Allowed3 bjhMix bjhLiftedCap)
open Koala6978.Jet4.Row4Bank8000 (maxOrder8000 symCount8000 layerNeed8000)
open Koala6978.Jet4.Subcase2bRow4 (Bank4Data IsKeptFactor IsKeptSurface genToGeo_toGen)
open Koala6978.Jet4.Subcase2bCore (shape4 shape4_mul_eq
  Box4Submodule mem_box4Submodule_iff MemSymbolicPower grassmann_inf_finrank)
open Koala6978.Jet4.Subcase2b (GenJets genToGeo toGen clearDenom_irred_genToRow4
  height_comap_genToGeo_eq)
open Koala6978.Jet4.Subcase2bRoute (mem_symPow_comap_of_vanishesTo mem_maxPow_span_irred_iff
  enextPoly enextPoly_mem_iff_membershipTest_mem enextPoly_allowed3 bvpPoly bvpPoly_allowed3)
open Koala6978.Jet4.Subcase2bBoxUb (box4Ub box4TailLoop box4TailLoop_sound checkFactorFailBox4
  finrank_box4Submodule_le_box4Ub box4Finset mem_box4Finset_of_mem_support
  rReq rReq_ge rReq_strictMono rReq_mono rReq_zero rReq_ge_add
  checkFactorFailBox4Weff exists_layer_avoid_rReq)
open Koala6978.Jet4.Subcase2bCase2a (bankPR_77 bank8000_77 bank24000_77 orderAt_mul_row orderAt_of_mul_not_vanish)
open Koala6978.Jet4.Subcase2bBank230 (bank230_77)
open Koala6978.Jet4.Subcase2b5D (HasTwPair trueWeight_of_dvd trueWeight_separant trueWeight_iter_separant
  invariant_iff_of_mul_not_mem membershipTest_mem_iff_of_mul_not_mem continued_marks_bound_no_g_tw_77
  integrate_no_g_tw_77
  bkk_4cut_gen_5D_bvp bkk_4cut_gen_5D_bvp_swap bkk_4cut_gen_5D_enext bkk_4cut_bvp_5D_gen
  evalAlg5_oldEmbedding_5d atJet_eq_zero_of_orderAt_5d div_le_cdivNat_q
  GlobalDim2Cont simpleCut_invariant_5d surface_degree_bound_5d)
open Koala6978.Jet4.Subcase2bBudgets (bjhMixFast bjhMixFast_eq cdivNat bvpTerm enxTerm
  mainSharedCostBvp mainSharedCostEnx pureSingCost singNiKTerm singNiKCost singNiKCost_eq_sum
  box4CardParity box4CardExact)
open scoped BigOperators

/-! ### Section 4: `y_3`-Cylinder Bound & Pure Singular Bound -/

theorem separant_ne_zero_of_t_pos {f : Row 4} (ht1 : 1 ≤ (shape f).t) (htp : (shape f).t < K1.p) :
    separant f ≠ 0 := by
  set d := (shape f).t
  have hf0 : f ≠ 0 := fun h0 => by dsimp only [d] at ht1; rw [h0] at ht1; simp [shape] at ht1
  have hsup : f.degreeOf 3 = d := rfl
  rw [MvPolynomial.degreeOf_eq_sup] at hsup
  obtain ⟨u, hu, hmax⟩ := Finset.exists_mem_eq_sup f.support (MvPolynomial.support_nonempty.mpr hf0) (fun s => s 3)
  have hu3 : u 3 = d := hmax.symm.trans hsup
  let u' : Fin 4 →₀ ℕ := u - Finsupp.single (3 : Fin 4) 1
  have hu_add : u' + Finsupp.single (3 : Fin 4) 1 = u := by
    ext i; fin_cases i <;> simp [u', Finsupp.tsub_apply] <;> omega
  intro hsep0
  have hc0 : (MvPolynomial.pderiv (3 : Fin 4) f).coeff u' = 0 := by
    change (separant f).coeff u' = 0; rw [hsep0, MvPolynomial.coeff_zero]; rfl
  rw [MvPolynomial.coeff_pderiv, hu_add] at hc0
  have hu'3 : u' 3 + 1 = d := by simp [u']; omega
  have hcast_d : ((u' 3 : Polynomial Geom) + 1) = ((d : ℕ) : Polynomial Geom) := by
    rw [← hu'3]; push_cast; rfl
  rw [hcast_d] at hc0
  have hd_ne : ((d : ℕ) : Polynomial Geom) ≠ 0 := by
    have hdK : (d : K) ≠ 0 := fun h0 =>
      Nat.not_dvd_of_pos_of_lt (by omega) htp ((CharP.cast_eq_zero_iff K K1.p d).mp h0)
    have h1 : (d : Geom) ≠ 0 := fun h0 => hdK (K1_13.embed.injective (by rw [map_natCast, map_zero]; exact h0))
    intro h0; apply h1
    have hc := congrArg (fun p : Polynomial Geom => p.coeff 0) h0
    simpa [Polynomial.C_eq_natCast] using hc
  exact MvPolynomial.mem_support_iff.mp hu ((mul_eq_zero.mp hc0).resolve_right hd_ne)

/-- If `W` is a prime of `GeoJets` containing all `X 3`-coefficients of an irreducible `f : Row 4`
    with `1 ≤ (shape f).t`, then `(W.comap incl3).height ≥ 2`! -/
theorem height_comap3_ge_two_of_coeff3 {W : Ideal GeoJets} (hWp : W.IsPrime)
    {f : Row 4} (hf : Irreducible f) (ht1 : 1 ≤ (shape f).t)
    (hcoeffW : ∀ m, toGeneric (liftLower (coeff3 f m)) ∈ W) :
    (2 : ℕ∞) ≤ (W.comap (MvPolynomial.rename (Fin.castSucc : Fin 3 → Fin 4)).toRingHom).height := by
  classical
  let incl3 : MvPolynomial (Fin 3) GeoField →+* GeoJets := (MvPolynomial.rename (Fin.castSucc : Fin 3 → Fin 4)).toRingHom
  let Q3 := W.comap incl3
  haveI : Q3.IsPrime := hWp.comap incl3
  by_contra hlt2
  have hQ3_ne : Q3 ≠ ⊥ := by
    intro hbot
    have hct0 : coeff3 f (shape f).t ≠ 0 := by
      intro h0
      have hlc := Polynomial.leadingCoeff_ne_zero.mpr (show mvFinSuccLast (Polynomial Geom) 3 f ≠ 0 by
        intro hz; exact hf.ne_zero ((mvFinSuccLast (Polynomial Geom) 3).injective (by simpa using hz)))
      rw [Polynomial.leadingCoeff, natDegree_mvFinSuccLast] at hlc; exact hlc h0
    have hmem : MvPolynomial.map K1_13_6.genericCoeffs (coeff3 f (shape f).t) ∈ Q3 := by
      change incl3 _ ∈ W
      have h1 := hcoeffW (shape f).t; convert h1 using 1
      unfold toGeneric liftLower; simp [incl3, MvPolynomial.map_rename]
    have hzero : MvPolynomial.map K1_13_6.genericCoeffs (coeff3 f (shape f).t) = 0 := Ideal.mem_bot.mp (hbot ▸ hmem)
    have hinj_gc : Function.Injective K1_13_6.genericCoeffs :=
      (algebraMap GenericField GeoField).injective.comp (IsFractionRing.injective (Polynomial Geom) GenericField)
    exact hct0 (MvPolynomial.map_injective K1_13_6.genericCoeffs hinj_gc (by rw [hzero, map_zero]))
  obtain ⟨g', hgQ, hg0⟩ : ∃ g' ∈ Q3, g' ≠ 0 := by
    by_contra hno; push_neg at hno; exact hQ3_ne (eq_bot_iff.mpr fun x hx => Ideal.mem_bot.mpr (hno x hx))
  obtain ⟨c, hc⟩ := UniqueFactorizationMonoid.factors_prod hg0
  have hmp : (UniqueFactorizationMonoid.factors g').prod ∈ Q3 := by
    have heq : (UniqueFactorizationMonoid.factors g').prod = (↑(c⁻¹) : MvPolynomial (Fin 3) GeoField) * g' := by
      have hhc : (UniqueFactorizationMonoid.factors g').prod * (↑c : MvPolynomial (Fin 3) GeoField) = g' := hc
      have hinv : (↑(c⁻¹) : MvPolynomial (Fin 3) GeoField) * (↑c : MvPolynomial (Fin 3) GeoField) = 1 :=
        Units.inv_mul c
      conv_rhs => rw [← hhc]
      rw [mul_comm _ (↑c : MvPolynomial (Fin 3) GeoField), ← mul_assoc, hinv, one_mul]
    rw [heq]; exact Ideal.mul_mem_left Q3 _ hgQ
  have hlist : ∀ s : Multiset (MvPolynomial (Fin 3) GeoField), s.prod ∈ Q3 → ∃ p ∈ s, p ∈ Q3 := by
    intro s; induction s using Multiset.induction_on with
    | empty => intro h1; exact absurd (Ideal.eq_top_of_isUnit_mem Q3 h1 isUnit_one) ‹Q3.IsPrime›.ne_top
    | cons a t ih =>
      intro hp; rw [Multiset.prod_cons] at hp
      rcases ‹Q3.IsPrime›.mem_or_mem hp with ha | ht
      · exact ⟨a, Multiset.mem_cons_self _ _, ha⟩
      · obtain ⟨p, hp', hpm⟩ := ih ht; exact ⟨p, Multiset.mem_cons_of_mem hp', hpm⟩
  obtain ⟨p3, hpm, hp3Q⟩ := hlist _ hmp
  have hp3_irr := UniqueFactorizationMonoid.irreducible_of_factor p3 hpm
  haveI : (Ideal.span {p3}).IsPrime := Ideal.isPrime_span_singleton_of_prime (UniqueFactorizationMonoid.irreducible_iff_prime.mp hp3_irr)
  have hQ3_eq : Q3 = Ideal.span {p3} := by
    by_contra hne
    have hlt : Ideal.span {p3} < Q3 := lt_of_le_of_ne ((Ideal.span_singleton_le_iff_mem Q3).mpr hp3Q) (Ne.symm hne)
    have hbot_lt : (⊥ : Ideal (MvPolynomial (Fin 3) GeoField)) < Ideal.span {p3} :=
      bot_lt_iff_ne_bot.mpr (by rw [ne_eq, Ideal.span_singleton_eq_bot]; exact hp3_irr.ne_zero)
    have h1 : (1 : ℕ∞) ≤ (Ideal.span {p3}).height :=
      Order.add_one_le_of_lt (lt_of_le_of_lt (bot_le : (0 : ℕ∞) ≤ _) (Ideal.height_strict_mono_of_isPrime hbot_lt))
    have hge2 : (2 : ℕ∞) ≤ Q3.height :=
      Order.add_one_le_of_lt (lt_of_le_of_lt h1 (Ideal.height_strict_mono_of_isPrime hlt))
    exact hlt2 hge2
  have hdvd_f : incl3 p3 ∣ toGeneric f := by
    have hf_dec : f = ∑ m ∈ Finset.range ((shape f).t + 1), liftLower (coeff3 f m) * MvPolynomial.X (3 : Fin 4) ^ m :=
      row4_eq_sum_coeff3 f
    rw [hf_dec]; unfold toGeneric; rw [map_sum]; refine Finset.dvd_sum fun m _ => ?_
    rw [map_mul]; refine dvd_mul_of_dvd_left ?_ _
    have hmem : MvPolynomial.map K1_13_6.genericCoeffs (coeff3 f m) ∈ Ideal.span {p3} := by
      rw [← hQ3_eq]; change incl3 _ ∈ W; have h1 := hcoeffW m; convert h1 using 1
      unfold toGeneric liftLower; simp [incl3, MvPolynomial.map_rename]
    have hd := map_dvd incl3 (Ideal.mem_span_singleton.mp hmem)
    convert hd using 1; unfold liftLower; simp [incl3, MvPolynomial.map_rename]
  let baseCh3 : MvPolynomial (Fin 3) GenericField →+* MvPolynomial (Fin 3) GeoField :=
    MvPolynomial.map (algebraMap GenericField GeoField)
  letI : Algebra (MvPolynomial (Fin 3) GenericField) (MvPolynomial (Fin 3) GeoField) := baseCh3.toAlgebra
  have hint3_all : ∀ q : MvPolynomial (Fin 3) GeoField, IsIntegral (MvPolynomial (Fin 3) GenericField) q := fun q => by
    induction q using MvPolynomial.induction_on with
    | C a =>
      obtain ⟨g', hgm, hge⟩ := ((AlgebraicClosure.isAlgebraic GenericField).isAlgebraic a).isIntegral
      refine ⟨g'.map (MvPolynomial.C : GenericField →+* MvPolynomial (Fin 3) GenericField), hgm.map _, ?_⟩
      have : Polynomial.aeval (MvPolynomial.C a : MvPolynomial (Fin 3) GeoField)
          (g'.map (MvPolynomial.C : GenericField →+* MvPolynomial (Fin 3) GenericField)) =
          MvPolynomial.C (Polynomial.aeval a g') := by
        rw [Polynomial.aeval_def, Polynomial.eval₂_map]
        change Polynomial.eval₂ (baseCh3.comp MvPolynomial.C) (MvPolynomial.C a) g' = _
        rw [show baseCh3.comp MvPolynomial.C = MvPolynomial.C.comp (algebraMap GenericField GeoField) by ext x; simp [baseCh3]]
        exact (Polynomial.hom_eval₂ g' (algebraMap GenericField GeoField) MvPolynomial.C a).symm
      rw [← Polynomial.aeval_def, this, Polynomial.aeval_def, hge, map_zero]
    | add a b iha ihb => exact iha.add ihb
    | mul_X a i iha =>
      refine iha.mul ⟨Polynomial.X - Polynomial.C (MvPolynomial.X i), Polynomial.monic_X_sub_C _, ?_⟩
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C]; change MvPolynomial.X i - baseCh3 (MvPolynomial.X i) = 0; unfold baseCh3; rw [MvPolynomial.map_X, sub_self]
  obtain ⟨P3, hP3m, hP3ev⟩ := hint3_all p3
  have hstrip3 : ∃ Q3' : Polynomial (MvPolynomial (Fin 3) GenericField),
      Q3'.coeff 0 ≠ 0 ∧ Polynomial.aeval p3 Q3' = 0 := by
    have hrec : ∀ n (P' : Polynomial (MvPolynomial (Fin 3) GenericField)),
        P' ≠ 0 → P'.natDegree ≤ n → Polynomial.aeval p3 P' = 0 →
        ∃ Q3' : Polynomial (MvPolynomial (Fin 3) GenericField), Q3'.coeff 0 ≠ 0 ∧ Polynomial.aeval p3 Q3' = 0 := by
      intro n; induction n with
      | zero =>
        intro P' hP'0 hdeg hP'ev
        exact ⟨P', fun hc0 => hP'0 (by rw [Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hdeg), hc0, map_zero]), hP'ev⟩
      | succ s ihs =>
        intro P' hP'0 hdeg hP'ev
        by_cases hc0 : P'.coeff 0 = 0
        · obtain ⟨R', hR'⟩ := Polynomial.X_dvd_iff.mpr hc0
          have hR'0 : R' ≠ 0 := fun h0 => hP'0 (by rw [hR', h0, mul_zero])
          have hR'ev : Polynomial.aeval p3 R' = 0 := by
            rw [hR', map_mul, Polynomial.aeval_X] at hP'ev
            exact (mul_eq_zero.mp hP'ev).resolve_left hp3_irr.ne_zero
          exact ihs R' hR'0 (by have := Polynomial.natDegree_X_mul hR'0; rw [← hR'] at this; omega) hR'ev
        · exact ⟨P', hc0, hP'ev⟩
    exact hrec P3.natDegree P3 hP3m.ne_zero le_rfl hP3ev
  obtain ⟨Q3', hQ3'0, hQ3'ev⟩ := hstrip3
  have hp3_dvd_g3 : p3 ∣ baseCh3 (Q3'.coeff 0) := by
    obtain ⟨R', hR'⟩ := Polynomial.X_dvd_iff.mpr (show (Q3' - Polynomial.C (Q3'.coeff 0)).coeff 0 = 0 by simp)
    have h0 := congrArg (Polynomial.aeval p3) (eq_add_of_sub_eq hR')
    rw [hQ3'ev, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X] at h0
    exact ⟨-Polynomial.aeval p3 R', by
      have h0' : (0 : MvPolynomial (Fin 3) GeoField) = p3 * Polynomial.aeval p3 R' + baseCh3 (Q3'.coeff 0) := h0
      linear_combination -h0'⟩
  have hincl3_irr : Irreducible (incl3 p3) := by
    have h1 : (mvFinSuccLast GeoField 3) (incl3 p3) = Polynomial.C p3 := by
      have hc := mvFinSuccLast_symm_C (R := GeoField) (n := 3) p3
      have h2 := congrArg (mvFinSuccLast GeoField 3) hc
      simpa [incl3] using h2.symm
    rw [← MulEquiv.irreducible_iff (mvFinSuccLast GeoField 3).toMulEquiv]
    change Irreducible ((mvFinSuccLast GeoField 3) (incl3 p3))
    rw [h1]
    refine ⟨fun hu => hp3_irr.not_isUnit (Polynomial.isUnit_C.mp hu), fun a b hab => ?_⟩
    have ha0 : a ≠ 0 := fun h0 => hp3_irr.ne_zero (Polynomial.C_eq_zero.mp (by rw [hab, h0, zero_mul]))
    have hb0 : b ≠ 0 := fun h0 => hp3_irr.ne_zero (Polynomial.C_eq_zero.mp (by rw [hab, h0, mul_zero]))
    have hd := Polynomial.natDegree_mul ha0 hb0
    rw [← hab, Polynomial.natDegree_C] at hd
    have ha_eq := Polynomial.eq_C_of_natDegree_eq_zero (by omega : a.natDegree = 0)
    have hb_eq := Polynomial.eq_C_of_natDegree_eq_zero (by omega : b.natDegree = 0)
    rw [ha_eq, hb_eq, ← map_mul] at hab
    rcases hp3_irr.isUnit_or_isUnit (Polynomial.C_injective hab) with hua | hub
    · exact Or.inl (by rw [ha_eq]; exact Polynomial.isUnit_C.mpr hua)
    · exact Or.inr (by rw [hb_eq]; exact Polynomial.isUnit_C.mpr hub)
  haveI : (Ideal.span {incl3 p3}).IsPrime := Ideal.isPrime_span_singleton_of_prime (UniqueFactorizationMonoid.irreducible_iff_prime.mp hincl3_irr)
  have hcomap_ht1 : ((Ideal.span {incl3 p3}).comap genToGeo).height = 1 := by
    rw [height_comap_genToGeo_eq (ZP := Ideal.span {incl3 p3}) inferInstance]
    have hle1 : (Ideal.span {incl3 p3}).height ≤ 1 :=
      Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ (Ideal.span {incl3 p3}) (by
        exact ⟨⟨inferInstance, le_rfl⟩, fun Q hQ hle => hQ.2⟩)
    have hbot_lt : (⊥ : Ideal GeoJets) < Ideal.span {incl3 p3} :=
      bot_lt_iff_ne_bot.mpr (by rw [ne_eq, Ideal.span_singleton_eq_bot]; exact hincl3_irr.ne_zero)
    have hge1 : (1 : ℕ∞) ≤ (Ideal.span {incl3 p3}).height :=
      Order.add_one_le_of_lt (lt_of_le_of_lt (bot_le : (0 : ℕ∞) ≤ _) (Ideal.height_strict_mono_of_isPrime hbot_lt))
    exact le_antisymm hle1 hge1
  have hgen_irr : Irreducible (toGen f) := toGen_irreducible_of_irred hf ht1
  haveI : (Ideal.span {toGen f}).IsPrime := Ideal.isPrime_span_singleton_of_prime (UniqueFactorizationMonoid.irreducible_iff_prime.mp hgen_irr)
  have heq_sp : Ideal.span {toGen f} = (Ideal.span {incl3 p3}).comap genToGeo := by
    by_contra hne
    have hlt : Ideal.span {toGen f} < (Ideal.span {incl3 p3}).comap genToGeo :=
      lt_of_le_of_ne ((Ideal.span_singleton_le_iff_mem _).mpr (by
        change genToGeo (toGen f) ∈ Ideal.span {incl3 p3}
        rw [genToGeo_toGen]; exact Ideal.mem_span_singleton.mpr hdvd_f)) hne
    have hbot_lt : (⊥ : Ideal GenJets) < Ideal.span {toGen f} :=
      bot_lt_iff_ne_bot.mpr (by rw [ne_eq, Ideal.span_singleton_eq_bot]; exact hgen_irr.ne_zero)
    have h1 : (1 : ℕ∞) ≤ (Ideal.span {toGen f}).height :=
      Order.add_one_le_of_lt (lt_of_le_of_lt (bot_le : (0 : ℕ∞) ≤ _) (Ideal.height_strict_mono_of_isPrime hbot_lt))
    haveI : ((Ideal.span {incl3 p3}).comap genToGeo).IsPrime := Ideal.IsPrime.comap _
    have hge2 : (2 : ℕ∞) ≤ ((Ideal.span {incl3 p3}).comap genToGeo).height :=
      Order.add_one_le_of_lt (lt_of_le_of_lt h1 (Ideal.height_strict_mono_of_isPrime hlt))
    rw [hcomap_ht1] at hge2; exact absurd hge2 (by decide)
  have hmem_g3 : MvPolynomial.rename Fin.castSucc (Q3'.coeff 0) ∈ Ideal.span {toGen f} := by
    rw [heq_sp]; change genToGeo (MvPolynomial.rename Fin.castSucc (Q3'.coeff 0)) ∈ Ideal.span {incl3 p3}
    rw [show genToGeo (MvPolynomial.rename Fin.castSucc (Q3'.coeff 0)) = incl3 (baseCh3 (Q3'.coeff 0)) by
      unfold genToGeo baseCh3; simp [incl3, MvPolynomial.map_rename]]
    exact Ideal.mem_span_singleton.mpr (map_dvd incl3 hp3_dvd_g3)
  obtain ⟨R, hR⟩ := Ideal.mem_span_singleton.mp hmem_g3
  have hg3_ne : MvPolynomial.rename (Fin.castSucc : Fin 3 → Fin 4) (Q3'.coeff 0) ≠ 0 :=
    (MvPolynomial.rename_injective _ (Fin.castSucc_injective 3)).ne hQ3'0
  have hR0 : R ≠ 0 := fun h0 => hg3_ne (by rw [hR, h0, mul_zero])
  have hdeg0 : (MvPolynomial.rename (Fin.castSucc : Fin 3 → Fin 4) (Q3'.coeff 0)).degreeOf 3 = 0 := by
    rw [MvPolynomial.degreeOf_eq_sup]; apply Nat.eq_zero_of_le_zero; refine Finset.sup_le fun u hu => ?_
    have him : u ∈ Finset.image (Finsupp.mapDomain (Fin.castSucc : Fin 3 → Fin 4)) (Q3'.coeff 0).support := by
      rwa [← MvPolynomial.support_rename_of_injective (Fin.castSucc_injective 3)]
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp him
    rw [Finsupp.mapDomain_of_notMem_range]; rintro ⟨i, hi⟩; exact Fin.castSucc_ne_last i hi
  have hdm := MvPolynomial.degreeOf_mul_eq (n := (3 : Fin 4)) hgen_irr.ne_zero hR0
  rw [← hR, hdeg0] at hdm
  have hft : (toGen f).degreeOf 3 = (shape f).t :=
    MvPolynomial.degreeOf_map_of_injective (IsFractionRing.injective (Polynomial Geom) GenericField) f 3
  omega

/-- If `W` is a height-2 prime containing irreducible `f` (`1 ≤ (shape f).t`) AND some `g : Row 4`
    with `toGeneric g ∈ W ∧ toGeneric (separant g) ∉ W`, then `W` is NOT a `y_3`-cylinder over `f`! -/
theorem not_cyl_of_separant_not_mem {W : Ideal GeoJets} (hWp : W.IsPrime) (hWht : W.height = 2)
    {f g : Row 4} (hf : Irreducible f) (ht1 : 1 ≤ (shape f).t)
    (hgW : toGeneric g ∈ W) (hsep_not : toGeneric (separant g) ∉ W) :
    ∃ m, toGeneric (liftLower (coeff3 f m)) ∉ W := by
  by_contra hall; push_neg at hall
  have hge2 := height_comap3_ge_two_of_coeff3 hWp hf ht1 hall
  have hle1 := noncyl_comap3_height_le_one hWp hWht hgW hsep_not
  exact absurd (hge2.trans hle1) (by decide)

private theorem atJet_lowerFlow_eq_zero {q : Row 3} {S : Polynomial Geom}
    (hq : atJet (liftLower q) S = 0) : atJet (lowerFlow q) S = 0 := by
  let f_aux : Row 4 := MvPolynomial.X 3 - MvPolynomial.C (Polynomial.hasseDeriv 3 S)
  have haux0 : atJet f_aux S = 0 := by simp [f_aux, atJet, K1_13.jet]
  have haux_reg : K1_13_7.RegularAt f_aux S := by
    unfold K1_13_7.RegularAt
    have hpd : MvPolynomial.pderiv (3 : Fin 4) f_aux = 1 := by simp [f_aux, MvPolynomial.pderiv_X]
    rw [hpd]; simp [atJet]
  exact eval_lowerFlow (f := f_aux) haux0 haux_reg ((eval_liftLower q S).symm.trans hq)

private theorem bvpPoly_allowed3_mono {p : Shape} {g : Row 4} {c : BJHCap}
    (hp : K1_13_7_1.Chamber p) (ht : 1 ≤ p.t) (hG : InBox (shape g) p)
    {M k : ℕ} (hk : M ≤ k + 5)
    (h1 : (bjhLiftedCap p k).1 ≤ c.1) (h2 : (bjhLiftedCap p k).2.1 ≤ c.2.1) (h3 : (bjhLiftedCap p k).2.2 ≤ c.2.2)
    (x a : K) : ∀ m ∈ (bvpPoly M g k x a).support, Allowed3 c m :=
  fun m hm => allowed3_mono h1 h2 h3 (bvpPoly_allowed3 hp ht hG hk x a m hm)

/-- **Cylinder Singular Bound (`cyl_not_bound_77`):**
    Bounds marks lying on `y_3`-cylinder surfaces `W ∈ MinPrimes(f, separant f)` (`w_p = 1`)
    matching `cyl_not` in `rungNoAncLeafCost` (`mode = 2`)! -/
theorem cyl_not_bound_77 {w_msg : I → K} {Γ Γ_cyl : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w_msg Γ s) (hsub : Γ_cyl ⊆ Γ)
    {f : Row 4} (hf : Irreducible f) {b1 j1 t1 : ℕ}
    (hf_box : InBox (shape f) ⟨b1, j1, t1⟩) (ht1 : 1 ≤ (shape f).t) (hj_lt : j1 < K1.p)
    (hb1 : 1 ≤ b1) (hj3 : 3 ≤ j1) (ht1_ge : 1 ≤ t1) (h3t : 3 * t1 ≤ j1)
    (hj3t1 : ¬ (j1 = 3 ∧ t1 = 1))
    (hcyl_on : ∀ γ ∈ Γ_cyl, ∃ W ∈ (intersectionIdeal f (separant f)).minimalPrimesFinset,
      W ≤ markIdeal (extend (s γ)) ∧ ∀ m, toGeneric (liftLower (coeff3 f m)) ∈ W) :
    let pb := max b1 j1
    let bf := max pb (max (j1 + 1) 5)
    let jf := max j1 4
    let c0 : BJHCap := (bf, jf, 0)
    let c0_sep : BJHCap := (max (pb - 1) (max (j1 - 3) 4), max (j1 - 3) 4, 0)
    let c2_s : BJHCap := (max bf (jf + 2), jf + 2, 1)
    let c4_s2 : BJHCap := bjhLiftedCap ⟨max pb (j1 + 1), j1 + 1, 1⟩ 133437
    Γ_cyl.card ≤ bvpTerm c0 c0_sep c2_s c2_s c4_s2 1 + cdivNat (bjhMixFast c0 c0_sep c2_s c2_s c0) 13824 := by
  classical
  dsimp only
  let pb := max b1 j1; let bf := max pb (max (j1 + 1) 5); let jf := max j1 4
  let c0 : BJHCap := (bf, jf, 0)
  let c0_sep : BJHCap := (max (pb - 1) (max (j1 - 3) 4), max (j1 - 3) 4, 0)
  let c2_s : BJHCap := (max bf (jf + 2), jf + 2, 1)
  let p_s2 : Shape := ⟨max pb (j1 + 1), j1 + 1, 1⟩
  let c4_s2_b : BJHCap := bjhLiftedCap p_s2 133437
  have hch0 : Chamber3 c0 := ⟨by dsimp only [c0, jf]; omega, by dsimp only [c0, bf, jf, pb]; omega⟩
  have hch_sep : Chamber3 c0_sep := ⟨by dsimp only [c0_sep]; omega, by dsimp only [c0_sep]; omega⟩
  have hch2 : Chamber3 c2_s := ⟨by dsimp only [c2_s, jf]; omega, by dsimp only [c2_s, bf, jf]; omega⟩
  have hp_s2 : K1_13_7_1.Chamber p_s2 := ⟨by dsimp only [p_s2]; omega, by dsimp only [p_s2]; omega⟩
  have hch4 : Chamber3 c4_s2_b := by
    unfold c4_s2_b bjhLiftedCap Chamber3; dsimp only
    have hmin := min_le_right (min (1 + 133437) ((2 + 133437 * p_s2.t) / 2)) ((4 + 133437 * (p_s2.j - 2)) / 4)
    exact ⟨by omega, le_max_right _ _⟩
  have hc2_coords : 4 ≤ c2_s.2.1 ∧ 1 ≤ c2_s.2.2 ∧ c2_s.2.1 ≤ c2_s.1 := by dsimp only [c2_s, bf, jf]; omega
  have hf_all : ∀ m ∈ (oldEmbedding (toGeneric f)).support, Allowed3 c0 m :=
    row4_allowed3_of_box ⟨hf_box.1.trans (by dsimp only [c0, bf, pb]; omega), hf_box.2.1.trans (by dsimp only [c0, jf]; omega), hf_box.2.2⟩
  have hsep_all : ∀ m ∈ (oldEmbedding (toGeneric (separant f))).support, Allowed3 c0_sep m := by
    have hs := shape_separant_le hf_box
    exact row4_allowed3_of_box ⟨hs.1.trans (by dsimp only [c0_sep, pb]; omega), hs.2.1.trans (by dsimp only [c0_sep]; omega), hs.2.2⟩
  have hproper_sep : ¬ f ∣ separant f := by
    intro hdvd; obtain ⟨R, hR⟩ := hdvd
    have hsep_ne : separant f ≠ 0 := separant_ne_zero_of_t_pos ht1 (lt_of_le_of_lt (hf_box.2.2.trans (by omega : t1 ≤ j1)) hj_lt)
    have hR0 : R ≠ 0 := fun h0 => hsep_ne (by rw [hR, h0, mul_zero])
    have hdeg := MvPolynomial.degreeOf_mul_eq (n := (3 : Fin 4)) hf.ne_zero hR0
    rw [← hR] at hdeg
    have h1 := (shape_separant_le (⟨le_rfl, le_rfl, le_rfl⟩ : InBox (shape f) (shape f))).2.2
    dsimp only [shape] at h1 hdeg ht1 ⊢; omega
  have hrel_sep : IsRelPrime (toGeneric f) (toGeneric (separant f)) := by
    apply (UniqueFactorizationMonoid.isRelPrime_iff_no_prime_factors (fun hz => hf.ne_zero
      (K1_13_7_2_1.geometric_injective 4 (by simpa [toGeneric] using hz)))).mpr
    intro r hrf hrq hr
    obtain ⟨a, ha, he⟩ := K1_13_7_2_1.comap_span_prime hr hf.ne_zero hrf
    have had {x : Row 4} (h : r ∣ toGeneric x) : a ∣ x := by
      apply Ideal.mem_span_singleton.mp; rw [← he]; exact Ideal.mem_span_singleton.mpr h
    rcases hf.dvd_iff.mp (had hrf) with hu | hass
    · exact ha.not_isUnit hu
    · exact hproper_sep (hass.dvd.trans (had hrq))
  let S_cyl_all := (intersectionIdeal f (separant f)).minimalPrimesFinset.filter fun W =>
    ∀ m, toGeneric (liftLower (coeff3 f m)) ∈ W
  have hmΔ : Messages6977 w_msg Γ_cyl s := hm.mono hsub
  have hb := bkk_4cut_bvp_5D_gen hmΔ f (separant f) hf ht1 hproper_sep hch0 hch_sep hch2 hch2 hch4 hch0 hch0
    hc2_coords hf_all hsep_all S_cyl_all (Finset.filter_subset _ _)
    (fun γ hγ => by obtain ⟨W, hWm, hWM, hWc⟩ := hcyl_on γ hγ; exact ⟨W, Finset.mem_filter.mpr ⟨hWm, hWc⟩, hWM⟩)
    true true false (w_min := 1) (w_zero := 1) le_rfl le_rfl
    (fun W hWin hWhit => by
      have hWf := Finset.mem_filter.mp hWin
      have hWm := hWf.1
      have hcoeffW := hWf.2
      have hwlen : (1 : ℕ∞) ≤ cycleLength (intersectionIdeal f (separant f)) W (Ideal.mem_minimalPrimesFinset.mp hWm).isPrime :=
        K1_13_6_3_6.length_pos (Ideal.mem_minimalPrimesFinset.mp hWm).isPrime (Ideal.mem_minimalPrimesFinset.mp hWm).le
      have hsepW : toGeneric (separant f) ∈ W := (Ideal.mem_minimalPrimesFinset.mp hWm).le (Ideal.subset_span (Or.inr rfl))
      have hWp := (Ideal.mem_minimalPrimesFinset.mp hWm).isPrime
      have hfW : toGeneric f ∈ W := (Ideal.mem_minimalPrimesFinset.mp hWm).le (Ideal.subset_span (Or.inl rfl))
      have hWht : W.height = 2 :=
        K1_13_6_1_2.pair_height
          (fun hz0 => hf.ne_zero (K1_13_7_2_1.geometric_injective 4 (by simpa [toGeneric] using hz0)))
          hrel_sep (Ideal.mem_minimalPrimesFinset.mp hWm)
      rcases sing_prime_dichotomy hmΔ hf hf_box ht1 (by omega) hj_lt hj3t1 W hWp hWhit hfW hsepW with
        ⟨γ₀, hγ₀, huniq⟩ | ⟨_, k, hk1, hk2, hskW, hsk1_not⟩ | ⟨_, q_C, hqb, hqj, hqW, hsep_lf_not, _⟩
      · let L0 : GeoJets := MvPolynomial.X (0 : Fin 4) - MvPolynomial.C (K1_13_6_2.actualPoint (extend (s γ₀)) 0)
        by_cases hL0 : L0 ∈ W
        · have hex_i : ∃ i : Fin 4, MvPolynomial.X i - MvPolynomial.C (K1_13_6_2.actualPoint (extend (s γ₀)) i) ∉ W := by
            by_contra hall; push_neg at hall
            let p := K1_13_6_2.actualPoint (extend (s γ₀))
            have hMle : markIdeal (extend (s γ₀)) ≤ W := by
              have hsubW : ∀ g : GeoJets, g - MvPolynomial.C (MvPolynomial.eval p g) ∈ W := fun g => by
                induction g using MvPolynomial.induction_on with
                | C a => simp [W.zero_mem]
                | add a b iha ihb =>
                  have heq : a + b - MvPolynomial.C (MvPolynomial.eval p (a + b)) =
                      (a - MvPolynomial.C (MvPolynomial.eval p a)) + (b - MvPolynomial.C (MvPolynomial.eval p b)) := by
                    simp [map_add]; ring
                  rw [heq]; exact W.add_mem iha ihb
                | mul_X a i iha =>
                  have heq : a * MvPolynomial.X i - MvPolynomial.C (MvPolynomial.eval p (a * MvPolynomial.X i)) =
                      (a - MvPolynomial.C (MvPolynomial.eval p a)) * MvPolynomial.X i +
                      MvPolynomial.C (MvPolynomial.eval p a) * (MvPolynomial.X i - MvPolynomial.C (p i)) := by
                    simp [map_mul]; ring
                  rw [heq]; exact W.add_mem (Ideal.mul_mem_right _ W iha) (Ideal.mul_mem_left W _ (hall i))
              intro g hg
              have h0 : MvPolynomial.eval p g = 0 := hg
              have h1 := hsubW g; rw [h0, map_zero, sub_zero] at h1; exact h1
            let I0 : Ideal GeoJets := ⊥
            let I1 : Ideal GeoJets := RingHom.ker (MvPolynomial.aeval (fun i : Fin 4 =>
              if i = 0 then MvPolynomial.C (p 0) else MvPolynomial.X i : Fin 4 → GeoJets))
            let I2 : Ideal GeoJets := RingHom.ker (MvPolynomial.aeval (fun i : Fin 4 =>
              if i = 0 then MvPolynomial.C (p 0) else if i = 1 then MvPolynomial.C (p 1) else MvPolynomial.X i : Fin 4 → GeoJets))
            let I3 : Ideal GeoJets := RingHom.ker (MvPolynomial.aeval (fun i : Fin 4 =>
              if i = 0 then MvPolynomial.C (p 0) else if i = 1 then MvPolynomial.C (p 1) else if i = 2 then MvPolynomial.C (p 2) else MvPolynomial.X i : Fin 4 → GeoJets))
            have hI1p : I1.IsPrime := RingHom.ker_isPrime _
            have hI2p : I2.IsPrime := RingHom.ker_isPrime _
            have hI3p : I3.IsPrime := RingHom.ker_isPrime _
            have h01 : I0 < I1 := lt_of_le_of_ne bot_le fun h => by
              have hm : MvPolynomial.X (0 : Fin 4) - MvPolynomial.C (p 0) ∈ I1 := by simp [I1]
              rw [← h] at hm; have h0 := Ideal.mem_bot.mp hm
              have h1 := congrArg (MvPolynomial.eval (fun _ : Fin 4 => p 0 + 1)) h0
              simp at h1
            have h12 : I1 < I2 := by
              refine lt_of_le_of_ne (fun g hg => ?_) fun h => by
                have hm : MvPolynomial.X (1 : Fin 4) - MvPolynomial.C (p 1) ∈ I2 := by simp [I2]
                rw [← h] at hm; simp [I1] at hm
                have h1 := congrArg (MvPolynomial.eval (fun _ : Fin 4 => p 1 + 1)) hm
                simp at h1
              change MvPolynomial.aeval _ g = 0 at hg ⊢
              let ψ : GeoJets →ₐ[GeoField] GeoJets := MvPolynomial.aeval (fun i : Fin 4 =>
                if i = 1 then MvPolynomial.C (p 1) else MvPolynomial.X i)
              have hcomp : ∀ q : GeoJets, ψ (MvPolynomial.aeval (fun i : Fin 4 =>
                  if i = 0 then MvPolynomial.C (p 0) else MvPolynomial.X i) q) =
                MvPolynomial.aeval (fun i : Fin 4 =>
                  if i = 0 then MvPolynomial.C (p 0) else if i = 1 then MvPolynomial.C (p 1) else MvPolynomial.X i) q := fun q => by
                induction q using MvPolynomial.induction_on with
                | C a => simp [ψ]
                | add a b iha ihb => rw [map_add, map_add, map_add, iha, ihb]
                | mul_X a i ih =>
                  rw [map_mul, map_mul, map_mul, ih]; congr 1
                  fin_cases i <;> simp [ψ]
              rw [← hcomp g, hg, map_zero]
            have h23 : I2 < I3 := by
              refine lt_of_le_of_ne (fun g hg => ?_) fun h => by
                have hm : MvPolynomial.X (2 : Fin 4) - MvPolynomial.C (p 2) ∈ I3 := by simp [I3]
                rw [← h] at hm; simp [I2] at hm
                have h1 := congrArg (MvPolynomial.eval (fun _ : Fin 4 => p 2 + 1)) hm
                simp at h1
              change MvPolynomial.aeval _ g = 0 at hg ⊢
              let ψ : GeoJets →ₐ[GeoField] GeoJets := MvPolynomial.aeval (fun i : Fin 4 =>
                if i = 2 then MvPolynomial.C (p 2) else MvPolynomial.X i)
              have hcomp : ∀ q : GeoJets, ψ (MvPolynomial.aeval (fun i : Fin 4 =>
                  if i = 0 then MvPolynomial.C (p 0) else if i = 1 then MvPolynomial.C (p 1) else MvPolynomial.X i) q) =
                MvPolynomial.aeval (fun i : Fin 4 =>
                  if i = 0 then MvPolynomial.C (p 0) else if i = 1 then MvPolynomial.C (p 1) else if i = 2 then MvPolynomial.C (p 2) else MvPolynomial.X i) q := fun q => by
                induction q using MvPolynomial.induction_on with
                | C a => simp [ψ]
                | add a b iha ihb => rw [map_add, map_add, map_add, iha, ihb]
                | mul_X a i ih =>
                  rw [map_mul, map_mul, map_mul, ih]; congr 1
                  fin_cases i <;> simp [ψ]
              rw [← hcomp g, hg, map_zero]
            have h3M : I3 ≤ markIdeal (extend (s γ₀)) := fun g hg => by
              change MvPolynomial.aeval _ g = 0 at hg
              change MvPolynomial.eval p g = 0
              have hcomp : ∀ q : GeoJets, MvPolynomial.eval p (MvPolynomial.aeval (fun i : Fin 4 =>
                  if i = 0 then MvPolynomial.C (p 0) else if i = 1 then MvPolynomial.C (p 1) else if i = 2 then MvPolynomial.C (p 2) else MvPolynomial.X i) q) =
                MvPolynomial.eval p q := fun q => by
                induction q using MvPolynomial.induction_on with
                | C a => simp
                | add a b iha ihb => rw [map_add, map_add, map_add, iha, ihb]
                | mul_X a i ih => rw [map_mul, map_mul, map_mul, ih]; congr 1; fin_cases i <;> simp
              rw [← hcomp g, hg, map_zero]
            have h3W : (3 : ℕ∞) ≤ I3.height := by
              haveI : I1.IsPrime := hI1p; haveI : I2.IsPrime := hI2p; haveI : I3.IsPrime := hI3p
              have h1 : (1 : ℕ∞) ≤ I1.height :=
                Order.add_one_le_of_lt (lt_of_le_of_lt (bot_le : (0 : ℕ∞) ≤ _) (Ideal.height_strict_mono_of_isPrime h01))
              have h2 : (2 : ℕ∞) ≤ I2.height :=
                Order.add_one_le_of_lt (lt_of_le_of_lt h1 (Ideal.height_strict_mono_of_isPrime h12))
              exact Order.add_one_le_of_lt (lt_of_le_of_lt h2 (Ideal.height_strict_mono_of_isPrime h23))
            have hle_W : I3.height ≤ W.height := Ideal.height_mono (h3M.trans hMle)
            rw [hWht] at hle_W
            exact absurd (h3W.trans hle_W) (by decide)
          obtain ⟨i, hi_not⟩ := hex_i
          let Li : GeoJets := MvPolynomial.X i - MvPolynomial.C (K1_13_6_2.actualPoint (extend (s γ₀)) i)
          refine ⟨1, Li, le_rfl, hwlen, hi_not, ?_, ?_, fun C4 hC4m hC4hit => ?_⟩
          · intro m hm
            have hLi : oldEmbedding Li = MvPolynomial.X i.castSucc - MvPolynomial.C (K1_13_6_2.actualPoint (extend (s γ₀)) i) := by
              simp [Li, oldEmbedding]
            rw [hLi] at hm
            have hsub_supp : m ∈ (MvPolynomial.X i.castSucc : GeoJets5Alg).support ∪
                (MvPolynomial.C (K1_13_6_2.actualPoint (extend (s γ₀)) i) : GeoJets5Alg).support := by
              by_contra h; rw [Finset.mem_union, not_or] at h
              exact (MvPolynomial.mem_support_iff.mp hm) (by
                rw [MvPolynomial.coeff_sub, MvPolynomial.notMem_support_iff.mp h.1,
                  MvPolynomial.notMem_support_iff.mp h.2, sub_self])
            rcases Finset.mem_union.mp hsub_supp with h1 | h2
            · rw [MvPolynomial.support_X, Finset.mem_singleton] at h1; subst h1
              fin_cases i <;> simp [Allowed3, c2_s, bf, jf] <;> omega
            · have h2' := MvPolynomial.support_C_subset h2; rw [Finset.mem_singleton] at h2'; subst h2'; simp [Allowed3]
          · intro γ hγ hWM; rw [huniq γ hγ hWM, evalAlg5_oldEmbedding_5d]
            change MvPolynomial.eval (K1_13_6_2.actualPoint (extend (s γ₀))) Li = 0; simp [Li]
          · refine ⟨1, le_rfl, K1_13_6_3_6.length_pos (Ideal.mem_minimalPrimesFinset.mp hC4m).isPrime (Ideal.mem_minimalPrimesFinset.mp hC4m).le,
              Or.inl ⟨by omega, Or.inl ⟨rfl, γ₀, hγ₀, fun γ hγ hC4M => huniq γ hγ (le_sup_left.trans (Ideal.mem_minimalPrimesFinset.mp hC4m).le |>.trans hC4M)⟩⟩⟩
        · refine ⟨1, L0, le_rfl, hwlen, hL0, ?_, ?_, fun C4 hC4m hC4hit => ?_⟩
          · intro m hm
            have hL0' : oldEmbedding L0 = MvPolynomial.X (0 : Fin 5) - MvPolynomial.C (K1_13_6_2.actualPoint (extend (s γ₀)) 0) := by
              simp [L0, oldEmbedding]
            rw [hL0'] at hm
            have hsub_supp : m ∈ (MvPolynomial.X (0 : Fin 5) : GeoJets5Alg).support ∪
                (MvPolynomial.C (K1_13_6_2.actualPoint (extend (s γ₀)) 0) : GeoJets5Alg).support := by
              by_contra h; rw [Finset.mem_union, not_or] at h
              exact (MvPolynomial.mem_support_iff.mp hm) (by
                rw [MvPolynomial.coeff_sub, MvPolynomial.notMem_support_iff.mp h.1,
                  MvPolynomial.notMem_support_iff.mp h.2, sub_self])
            rcases Finset.mem_union.mp hsub_supp with h1 | h2
            · rw [MvPolynomial.support_X, Finset.mem_singleton] at h1; subst h1; simp [Allowed3, c2_s, bf, jf]
            · have h2' := MvPolynomial.support_C_subset h2; rw [Finset.mem_singleton] at h2'; subst h2'; simp [Allowed3]
          · intro γ hγ hWM; rw [huniq γ hγ hWM, evalAlg5_oldEmbedding_5d]
            change MvPolynomial.eval (K1_13_6_2.actualPoint (extend (s γ₀))) L0 = 0; simp [L0]
          · refine ⟨1, le_rfl, K1_13_6_3_6.length_pos (Ideal.mem_minimalPrimesFinset.mp hC4m).isPrime (Ideal.mem_minimalPrimesFinset.mp hC4m).le,
              Or.inl ⟨by omega, Or.inl ⟨rfl, γ₀, hγ₀, fun γ hγ hC4M => huniq γ hγ (le_sup_left.trans (Ideal.mem_minimalPrimesFinset.mp hC4m).le |>.trans hC4M)⟩⟩⟩
      · exfalso
        obtain ⟨m, hm⟩ := not_cyl_of_separant_not_mem hWp hWht hf ht1 hskW hsk1_not
        exact hm (hcoeffW m)
      · have hlf_notW : toGeneric (lowerFlow q_C) ∉ W := fun hlfW => by
          obtain ⟨m, hm⟩ := not_cyl_of_separant_not_mem hWp hWht hf ht1 hlfW hsep_lf_not
          exact hm (hcoeffW m)
        have hlf_box : InBox (shape (lowerFlow q_C)) p_s2 := by
          have h1 := shape_lowerFlow_le hb1 (by omega : 2 ≤ j1) hqb hqj
          exact ⟨h1.1.trans (by simp [p_s2, pb]), h1.2.1, h1.2.2⟩
        have hlf_all : ∀ m ∈ (oldEmbedding (toGeneric (lowerFlow q_C))).support, Allowed3 c2_s m := fun m hm =>
          allowed3_mono (a := (max bf (jf + 2), jf + 2, 0)) (b := c2_s) le_rfl le_rfl (Nat.zero_le _)
            (row4_allowed3_of_box
              (⟨hlf_box.1.trans (by dsimp only [p_s2, bf, pb]; omega), hlf_box.2.1.trans (by dsimp only [p_s2, jf]; omega), hlf_box.2.2⟩ :
                InBox (shape (lowerFlow q_C)) ⟨max bf (jf + 2), jf + 2, 1⟩) m hm)
        refine ⟨1, toGeneric (lowerFlow q_C), le_rfl, hwlen, hlf_notW, hlf_all, fun γ hγ hWM => ?_, fun C4 hC4m hC4hit => ?_⟩
        · rw [evalAlg5_oldEmbedding_5d]
          exact K1_13_6_1.mem_markIdeal.mpr (atJet_lowerFlow_eq_zero (K1_13_6_1.mem_markIdeal.mp (hWM hqW)))
        · refine ⟨1, le_rfl, K1_13_6_3_6.length_pos (Ideal.mem_minimalPrimesFinset.mp hC4m).isPrime (Ideal.mem_minimalPrimesFinset.mp hC4m).le, Or.inl ⟨by omega, ?_⟩⟩
          by_cases hsepC : toGeneric (separant (lowerFlow q_C)) ∈ C4
          · left; refine ⟨rfl, ?_⟩
            obtain ⟨γ₀, hγ₀, hC4₀⟩ := hC4hit
            refine ⟨γ₀, hγ₀, fun γ hγ hC4γ => ?_⟩
            let incl3 : MvPolynomial (Fin 3) GeoField →+* GeoJets := (MvPolynomial.rename (Fin.castSucc : Fin 3 → Fin 4)).toRingHom
            have hC4p := (Ideal.mem_minimalPrimesFinset.mp hC4m).isPrime
            haveI : (W.comap incl3).IsPrime := hWp.comap incl3
            haveI : (C4.comap incl3).IsPrime := hC4p.comap incl3
            have hW_le_C4 : W ≤ C4 := le_sup_left.trans (Ideal.mem_minimalPrimesFinset.mp hC4m).le
            have hlt3 : W.comap incl3 < C4.comap incl3 := by
              refine lt_of_le_of_ne (Ideal.comap_mono hW_le_C4) fun heq => hsep_lf_not ?_
              have hsepC' : toGeneric (liftLower (MvPolynomial.pderiv (2 : Fin 3) q_C)) ∈ C4 :=
                (separant_lowerFlow_mem_iff hC4p q_C).mp hsepC
              have h1 : toGeneric (liftLower (MvPolynomial.pderiv (2 : Fin 3) q_C)) =
                  incl3 (MvPolynomial.map K1_13_6.genericCoeffs (MvPolynomial.pderiv (2 : Fin 3) q_C)) := by
                unfold toGeneric liftLower incl3; simp [MvPolynomial.map_rename]
              have hm : MvPolynomial.map K1_13_6.genericCoeffs (MvPolynomial.pderiv (2 : Fin 3) q_C) ∈ C4.comap incl3 := by
                change incl3 _ ∈ C4; rw [← h1]; exact hsepC'
              rw [← heq] at hm
              change incl3 _ ∈ W at hm; rw [← h1] at hm
              exact (separant_lowerFlow_mem_iff hWp q_C).mpr hm
            have hW3_ht : (2 : ℕ∞) ≤ (W.comap incl3).height :=
              height_comap3_ge_two_of_coeff3 hWp hf ht1 hcoeffW
            have hC4_max : (C4.comap incl3).IsMaximal := by
              rw [Ideal.isMaximal_iff]
              refine ⟨fun h1 => (hC4p.comap incl3).ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one), fun J x hle hx hxJ => ?_⟩
              by_contra h1J
              have hJtop : J ≠ ⊤ := fun ht => h1J (ht ▸ Submodule.mem_top)
              obtain ⟨M, hMmax, hJM⟩ := Ideal.exists_le_maximal J hJtop
              haveI : M.IsPrime := hMmax.isPrime
              have hltM : C4.comap incl3 < M := lt_of_le_of_ne (hle.trans hJM) fun heq => hx (heq ▸ hJM hxJ)
              have hge3 : (3 : ℕ∞) ≤ (C4.comap incl3).height :=
                Order.add_one_le_of_lt (lt_of_le_of_lt hW3_ht (Ideal.height_strict_mono_of_isPrime hlt3))
              have hge4 : (4 : ℕ∞) ≤ M.height := Order.add_one_le_of_lt (lt_of_le_of_lt hge3 (Ideal.height_strict_mono_of_isPrime hltM))
              have hMle := Ideal.height_le_ringKrullDim_of_isPrime (I := M)
              rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field] at hMle
              simp only [Nat.card_eq_fintype_card, Fintype.card_fin, zero_add] at hMle
              have hle3 : M.height ≤ 3 := WithBot.coe_le_coe.mp hMle
              exact absurd (hge4.trans hle3) (by decide)
            have heq3 (γ' : K) (hC4' : C4 ≤ markIdeal (extend (s γ'))) : C4.comap incl3 = (markIdeal (extend (s γ'))).comap incl3 :=
              hC4_max.eq_of_le ((RingHom.ker_isPrime _).comap incl3).ne_top (Ideal.comap_mono hC4')
            have heq := (heq3 γ hC4γ).symm.trans (heq3 γ₀ hC4₀)
            have h0 : MvPolynomial.X (0 : Fin 3) - MvPolynomial.C (K1_13_6_2.actualPoint (extend (s γ₀)) 0) ∈
                (markIdeal (extend (s γ))).comap incl3 := by
              rw [heq]; change MvPolynomial.eval (K1_13_6_2.actualPoint (extend (s γ₀)))
                (incl3 (MvPolynomial.X 0 - MvPolynomial.C (K1_13_6_2.actualPoint (extend (s γ₀)) 0))) = 0
              simp [incl3]
            have hval : K1_13_6_2.actualPoint (extend (s γ)) 0 = K1_13_6_2.actualPoint (extend (s γ₀)) 0 := by
              have : MvPolynomial.eval (K1_13_6_2.actualPoint (extend (s γ)))
                  (incl3 (MvPolynomial.X 0 - MvPolynomial.C (K1_13_6_2.actualPoint (extend (s γ₀)) 0))) = 0 := h0
              simp [incl3] at this; exact sub_eq_zero.mp this
            have hsg : extend (s γ) = extend (s γ₀) := by
              unfold K1_13_6_2.actualPoint K1_13.jet at hval
              simp only [Fin.val_zero, Polynomial.hasseDeriv_zero, LinearMap.id_apply] at hval
              exact ((algebraMap GenericField GeoField).injective.comp (IsFractionRing.injective (Polynomial Geom) GenericField)) hval
            have hs_eq : s γ = s γ₀ := Polynomial.map_injective K1_13.embed K1_13.embed.injective hsg
            exact hmΔ.distinct hγ hγ₀ hs_eq
          · right; left; refine ⟨rfl, lowerFlow q_C,
              (Ideal.mem_minimalPrimesFinset.mp hC4m).le (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)),
              hsepC,
              flow_allowed3_of_box hlf_box (by dsimp only [c2_s, bf, jf, p_s2, pb]; omega) (by dsimp only [c2_s, jf, p_s2]; omega),
              fun x y => bvpPoly_allowed3_mono hp_s2 le_rfl hlf_box (by omega : 133442 ≤ 133437 + 5) le_rfl le_rfl le_rfl x y,
              row4_allowed3_of_box (by
                have hs := shape_separant_le hlf_box
                exact ⟨hs.1.trans (by simp [c0, bf, p_s2, pb]; omega), hs.2.1.trans (by simp [c0, jf, p_s2]; omega), hs.2.2⟩),
              fun γ hγ hC4M => K1_13_6_1.mem_markIdeal.mp (hC4M ((Ideal.mem_minimalPrimesFinset.mp hC4m).le
                (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))),
              fun hfalse => absurd hfalse (by decide)⟩)
  unfold bvpTerm
  simp only [↓reduceIte, Bool.false_eq_true, add_zero, mul_one, errors6977, incidenceGap6977] at hb
  exact hb

/-- Helper: `cycleLength (W ⊔ span {Q}) C4 ≥ l` whenever `VanishesTo C4 Q l` (`Q ∉ W`, `C4` minimal prime). -/
theorem cycleLength_cut_ge_of_vanishesTo {W C4 : Ideal GeoJets} (hWp : W.IsPrime)
    {Q : GeoJets} (hQnot : Q ∉ W) (hC4m : (W ⊔ Ideal.span {Q}).IsMinimalPrime C4)
    {l : ℕ} (hvan : VanishesTo C4 Q l) :
    (l : ℕ∞) ≤ cycleLength (W ⊔ Ideal.span {Q}) C4 hC4m.isPrime := by
  haveI : W.IsPrime := hWp
  haveI : C4.IsPrime := hC4m.isPrime
  exact principalCut_cycleLength_ge hQnot hC4m (Koala6978.Jet4.AlgGeo.mem_maximalIdeal_pow_of_vanishesTo hvan)

/-- **Pure Singular Mark Bound (`pure_sing_bound_77`):**
    Bounds ALL singular marks `Γ_sing` covered by `Surfaces_in ⊆ MinPrimes(f, separant f)` where each
    `W ∈ Surfaces_in` has `cycleLength ≥ multW` and a cut `Q_W ∉ W` in `c_cut` with `OrderAt Q_W l_cut`! -/
theorem pure_sing_bound_77 {w_msg : I → K} {Γ Γ_sing : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w_msg Γ s) (hsub : Γ_sing ⊆ Γ)
    {f : Row 4} (hf : Irreducible f) {b1 j1 t1 : ℕ}
    (hf_box : InBox (shape f) ⟨b1, j1, t1⟩) (ht1 : 1 ≤ (shape f).t) (hj_lt : j1 < K1.p)
    (hb1 : 1 ≤ b1) (hj3 : 3 ≤ j1) (ht1_ge : 1 ≤ t1) (h3t : 3 * t1 ≤ j1)
    (hon : ∀ γ ∈ Γ_sing, atJet f (extend (s γ)) = 0)
    (hsep : ∀ γ ∈ Γ_sing, atJet (separant f) (extend (s γ)) = 0)
    {c_cut : BJHCap} (hch_cut : Chamber3 c_cut) (hc_cut_t0 : c_cut.2.2 = 0)
    {l_cut multW : ℕ} (hl_cut : 1 ≤ l_cut) (hmultW : 1 ≤ multW)
    (Surfaces_in : Finset (Ideal GeoJets))
    (hSurf_sub : Surfaces_in ⊆ (intersectionIdeal f (separant f)).minimalPrimesFinset)
    (hSurf_cov : ∀ γ ∈ Γ_sing, ∃ W ∈ Surfaces_in, W ≤ markIdeal (extend (s γ)))
    (hW_cut : ∀ W (hWin : W ∈ Surfaces_in), (∃ γ ∈ Γ_sing, W ≤ markIdeal (extend (s γ))) →
      (multW : ℕ∞) ≤ cycleLength (intersectionIdeal f (separant f)) W
        (Ideal.mem_minimalPrimesFinset.mp (hSurf_sub hWin)).isPrime ∧
      ∃ Q_W : Row 4, (shape Q_W).b ≤ c_cut.1 ∧ (shape Q_W).j ≤ c_cut.2.1 ∧ toGeneric Q_W ∉ W ∧
        ∀ γ ∈ Γ_sing, W ≤ markIdeal (extend (s γ)) → OrderAt Q_W (extend (s γ)) l_cut) :
    let pb := max b1 j1
    let bf := max pb (max (j1 + 1) 5)
    let jf := max j1 4
    let c0 : BJHCap := (bf, jf, 0)
    Γ_sing.card ≤ pureSingCost b1 j1 t1 c0 c_cut l_cut multW := by
  classical
  dsimp only
  let pb := max b1 j1; let bf := max pb (max (j1 + 1) 5); let jf := max j1 4
  let c0 : BJHCap := (bf, jf, 0)
  by_cases hj3t1 : j1 = 3 ∧ t1 = 1
  · have hsep_ne : separant f ≠ 0 := separant_ne_zero_of_t_pos ht1 (lt_of_le_of_lt (hf_box.2.2.trans (by omega : t1 ≤ j1)) hj_lt)
    have hsep_sh := shape_separant_le hf_box
    have hsep_j0 : (shape (separant f)).j = 0 := by have := hsep_sh.2.1; dsimp only at this; omega
    have hle := subcase2c_row1_bound hm (separant f) hsep_ne hsep_j0 Γ_sing hsub hsep
    unfold pureSingCost; simp only [hj3t1.1, hj3t1.2, beq_self_eq_true, Bool.and_self, ↓reduceIte]
    exact hle.trans (by have := hsep_sh.1; dsimp only at this; omega)
  · have hflag : (j1 == 3 && t1 == 1) = false := by
      rw [Bool.and_eq_false_iff, beq_eq_false_iff_ne, beq_eq_false_iff_ne]; tauto
    let c0_sep : BJHCap := (max (pb - 1) (max (j1 - 3) 4), max (j1 - 3) 4, 0)
    let c2_s : BJHCap := (max bf (jf + 2), jf + 2, 1)
    let p_s1 : Shape := ⟨max (pb - 1) (max (j1 - 3) 4), max (j1 - 3) 4, max 1 (t1 - 1)⟩
    let p_s2 : Shape := ⟨max pb (j1 + 1), j1 + 1, 1⟩
    let c4_s1 : BJHCap := if 2 ≤ t1 then bjhLiftedCap p_s1 133437 else (4, 4, 1)
    let c4_s2 : BJHCap := bjhLiftedCap p_s2 133437
    let c4_j : BJHCap := (max c4_s1.1 c4_s2.1, max c4_s1.2.1 c4_s2.2.1, max c4_s1.2.2 c4_s2.2.2)
    have hch0 : Chamber3 c0 := ⟨by dsimp only [c0, jf]; omega, by dsimp only [c0, bf, jf, pb]; omega⟩
    have hch_sep : Chamber3 c0_sep := ⟨by dsimp only [c0_sep]; omega, by dsimp only [c0_sep]; omega⟩
    have hch2 : Chamber3 c2_s := ⟨by dsimp only [c2_s, jf]; omega, by dsimp only [c2_s, bf, jf]; omega⟩
    have hp_s1 : K1_13_7_1.Chamber p_s1 := ⟨by dsimp only [p_s1]; omega, by dsimp only [p_s1]; omega⟩
    have hp_s2 : K1_13_7_1.Chamber p_s2 := ⟨by dsimp only [p_s2]; omega, by dsimp only [p_s2]; omega⟩
    have hch_s1 : Chamber3 c4_s1 := by
      unfold c4_s1; split_ifs
      · unfold bjhLiftedCap Chamber3; dsimp only
        have hmin := min_le_right (min (1 + 133437) ((2 + 133437 * p_s1.t) / 2)) ((4 + 133437 * (p_s1.j - 2)) / 4)
        exact ⟨by omega, le_max_right _ _⟩
      · exact ⟨by decide, by decide⟩
    have hch_s2 : Chamber3 c4_s2 := by
      unfold c4_s2 bjhLiftedCap Chamber3; dsimp only
      have hmin := min_le_right (min (1 + 133437) ((2 + 133437 * p_s2.t) / 2)) ((4 + 133437 * (p_s2.j - 2)) / 4)
      exact ⟨by omega, le_max_right _ _⟩
    have hch4 : Chamber3 c4_j := ⟨by
      have h1 := hch_s1.1; have h2 := hch_s2.1; dsimp only [c4_j]; omega, by
      have h1 := hch_s1.2; have h2 := hch_s2.2; dsimp only [c4_j]; omega⟩
    have hc2_coords : 4 ≤ c2_s.2.1 ∧ 1 ≤ c2_s.2.2 ∧ c2_s.2.1 ≤ c2_s.1 := by dsimp only [c2_s, bf, jf]; omega
    have hf_all : ∀ m ∈ (oldEmbedding (toGeneric f)).support, Allowed3 c0 m :=
      row4_allowed3_of_box ⟨hf_box.1.trans (by dsimp only [c0, bf, pb]; omega), hf_box.2.1.trans (by dsimp only [c0, jf]; omega), hf_box.2.2⟩
    have hsep_all : ∀ m ∈ (oldEmbedding (toGeneric (separant f))).support, Allowed3 c0_sep m := by
      have hs := shape_separant_le hf_box
      exact row4_allowed3_of_box ⟨hs.1.trans (by dsimp only [c0_sep, pb]; omega), hs.2.1.trans (by dsimp only [c0_sep]; omega), hs.2.2⟩
    have hproper_sep : ¬ f ∣ separant f := by
      intro hdvd; obtain ⟨R, hR⟩ := hdvd
      have hsep_ne : separant f ≠ 0 := separant_ne_zero_of_t_pos ht1 (lt_of_le_of_lt (hf_box.2.2.trans (by omega : t1 ≤ j1)) hj_lt)
      have hR0 : R ≠ 0 := fun h0 => hsep_ne (by rw [hR, h0, mul_zero])
      have hdeg := MvPolynomial.degreeOf_mul_eq (n := (3 : Fin 4)) hf.ne_zero hR0
      rw [← hR] at hdeg
      have h1 := (shape_separant_le (⟨le_rfl, le_rfl, le_rfl⟩ : InBox (shape f) (shape f))).2.2
      dsimp only [shape] at h1 hdeg ht1 ⊢; omega
    have hmS : Messages6977 w_msg Γ_sing s := hm.mono hsub
    have hb := bkk_4cut_bvp_5D_gen hmS f (separant f) hf ht1 hproper_sep hch0 hch_sep hch2 hch_cut hch4 hch0 hch_cut
      hc2_coords hf_all hsep_all Surfaces_in hSurf_sub hSurf_cov true true true (Nat.mul_pos hmultW hl_cut) hmultW
      (fun W hWin hWhit => by
        obtain ⟨hwlen, Q_W, hQb, hQj, hQnot, hQord⟩ := hW_cut W hWin hWhit
        have hWm := hSurf_sub hWin
        have hWp := (Ideal.mem_minimalPrimesFinset.mp hWm).isPrime
        have hc_eq : (c_cut.1, c_cut.2.1, 0) = c_cut := by
          rcases c_cut with ⟨a, b, c⟩; dsimp only at hc_cut_t0 ⊢; rw [hc_cut_t0]
        have hQ_all : ∀ m ∈ (oldEmbedding (toGeneric Q_W)).support, Allowed3 c_cut m := by
          have h0 := row4_allowed3_of_box (⟨hQb, hQj, le_rfl⟩ : InBox (shape Q_W) ⟨c_cut.1, c_cut.2.1, (shape Q_W).t⟩)
          intro m hm; rw [← hc_eq]; exact h0 m hm
        refine ⟨multW, toGeneric Q_W, hmultW, hwlen, hQnot, hQ_all, fun γ hγ hWM => ?_, fun C4 hC4m hC4hit => ?_⟩
        · rw [evalAlg5_oldEmbedding_5d]
          exact K1_13_6_1.mem_markIdeal.mpr (atJet_eq_zero_of_orderAt_5d (hQord γ hγ hWM) hl_cut)
        · by_cases hvan : VanishesTo C4 (toGeneric Q_W) l_cut
          · -- `VanishesTo C4 Q_W l_cut` ⇒ `wC := l_cut`! Apply `sing_prime_dichotomy` to `C4`!
            have hcl_C4 := cycleLength_cut_ge_of_vanishesTo hWp hQnot (Ideal.mem_minimalPrimesFinset.mp hC4m) hvan
            have hC4p := (Ideal.mem_minimalPrimesFinset.mp hC4m).isPrime
            have hWleC4 : W ≤ C4 := le_sup_left.trans (Ideal.mem_minimalPrimesFinset.mp hC4m).le
            have hfC4 : toGeneric f ∈ C4 := hWleC4 ((Ideal.mem_minimalPrimesFinset.mp hWm).le (Ideal.subset_span (Or.inl rfl)))
            have hsepC4 : toGeneric (separant f) ∈ C4 := hWleC4 ((Ideal.mem_minimalPrimesFinset.mp hWm).le (Ideal.subset_span (Or.inr rfl)))
            refine ⟨l_cut, hl_cut, hcl_C4, Or.inl ⟨le_rfl, ?_⟩⟩
            rcases sing_prime_dichotomy hmS hf hf_box ht1 (by omega) hj_lt hj3t1 C4 hC4p hC4hit hfC4 hsepC4 with
              ⟨γ₀, hγ₀, huniq⟩ | ⟨ht2, k, hk1, hk2, hskC, hsk1_not⟩ | ⟨_, q_C, hqb, hqj, hqC, hsep_lf_not, _⟩
            · exact Or.inl ⟨rfl, γ₀, hγ₀, huniq⟩
            · -- Non-cylindrical `gC := separant^[k] f ∈ C4`!
              have ht1_2 : 2 ≤ t1 := ht2.trans hf_box.2.2
              have hg_box : InBox (shape (separant^[k] f)) p_s1 := by
                have h1 := shape_iter_separant_le hf_box k
                exact ⟨h1.1.trans (by dsimp only [p_s1, pb]; omega), h1.2.1.trans (by dsimp only [p_s1]; omega),
                  h1.2.2.trans (by dsimp only [p_s1]; omega)⟩
              have hbvp_s1 : ∀ x y m, m ∈ (bvpPoly 133442 (separant^[k] f) 133437 x y).support → Allowed3 c4_j m := by
                have hc4_eq : c4_s1 = bjhLiftedCap p_s1 133437 := if_pos ht1_2
                exact fun x y => bvpPoly_allowed3_mono hp_s1 (by dsimp only [p_s1]; omega) hg_box (by omega : 133442 ≤ 133437 + 5)
                  (hc4_eq ▸ le_max_left _ _) (hc4_eq ▸ le_max_left _ _) (hc4_eq ▸ le_max_left _ _) x y
              have hsep_s1 : ∀ m ∈ (oldEmbedding (toGeneric (separant (separant^[k] f)))).support, Allowed3 c0 m := by
                have hs := shape_separant_le hg_box
                exact row4_allowed3_of_box ⟨hs.1.trans (by dsimp only [c0, bf, p_s1, pb]; omega),
                  hs.2.1.trans (by dsimp only [c0, jf, p_s1]; omega), hs.2.2⟩
              right; left; refine ⟨rfl, separant^[k] f, hskC, hsk1_not,
                flow_allowed3_of_box hg_box (by dsimp only [c2_s, bf, jf, p_s1, pb]; omega) (by dsimp only [c2_s, jf, p_s1]; omega),
                hbvp_s1, hsep_s1,
                fun γ hγ hC4M => K1_13_6_1.mem_markIdeal.mp (hC4M hskC),
                fun hfalse => absurd hfalse (by decide)⟩
            · -- `q_C : Row 3` with `liftLower q_C ∈ C4`, `separant (lowerFlow q_C) ∉ C4`!
              have hlf_box : InBox (shape (lowerFlow q_C)) p_s2 := by
                have h1 := shape_lowerFlow_le hb1 (by omega : 2 ≤ j1) hqb hqj
                exact ⟨h1.1.trans (by dsimp only [p_s2, pb]; omega), h1.2.1, h1.2.2⟩
              by_cases hlfC : toGeneric (lowerFlow q_C) ∈ C4
              · have hbvp_s2 : ∀ x y m, m ∈ (bvpPoly 133442 (lowerFlow q_C) 133437 x y).support → Allowed3 c4_j m :=
                  fun x y => bvpPoly_allowed3_mono hp_s2 le_rfl hlf_box (by omega : 133442 ≤ 133437 + 5)
                    (le_max_right _ _) (le_max_right _ _) (le_max_right _ _) x y
                have hsep_s2 : ∀ m ∈ (oldEmbedding (toGeneric (separant (lowerFlow q_C)))).support, Allowed3 c0 m := by
                  have hs := shape_separant_le hlf_box
                  exact row4_allowed3_of_box ⟨hs.1.trans (by dsimp only [c0, bf, p_s2, pb]; omega),
                    hs.2.1.trans (by dsimp only [c0, jf, p_s2]; omega), hs.2.2⟩
                right; left; refine ⟨rfl, lowerFlow q_C, hlfC, hsep_lf_not,
                  flow_allowed3_of_box hlf_box (by dsimp only [c2_s, bf, jf, p_s2, pb]; omega) (by dsimp only [c2_s, jf, p_s2]; omega),
                  hbvp_s2, hsep_s2,
                  fun γ hγ hC4M => K1_13_6_1.mem_markIdeal.mp (hC4M hlfC),
                  fun hfalse => absurd hfalse (by decide)⟩
              · -- `lowerFlow q_C ∉ C4`! Branch 3: 4D cut in `c4_j` (since `p_s2 ≤ c4_s2 ≤ c4_j`!)!
                right; right; left; refine ⟨toGeneric (lowerFlow q_C), hlfC, fun m hm => ?_, fun γ hγ hC4M =>
                  K1_13_6_1.mem_markIdeal.mpr (atJet_lowerFlow_eq_zero (K1_13_6_1.mem_markIdeal.mp (hC4M hqC)))⟩
                have h0 := row4_allowed3_of_box hlf_box m hm
                have hc4s2_ge : p_s2.b ≤ c4_s2.1 ∧ p_s2.j ≤ c4_s2.2.1 := by
                  unfold c4_s2 bjhLiftedCap; dsimp only
                  have hJ : p_s2.j ≤ 4 + 133437 * (p_s2.j - 2) := by dsimp only [p_s2]; omega
                  have hB : p_s2.b ≤ max (1 + 133437 * (p_s2.b - 1)) (4 + 133437 * (p_s2.j - 2)) :=
                    (by dsimp only [p_s2]; omega : p_s2.b ≤ 1 + 133437 * (p_s2.b - 1)).trans (le_max_left _ _)
                  exact ⟨hB, hJ⟩
                exact allowed3_mono (hc4s2_ge.1.trans (le_max_right _ _)) (hc4s2_ge.2.trans (le_max_right _ _)) (Nat.zero_le _) h0
          · -- `¬ VanishesTo C4 Q_W l_cut` ⇒ `∃ β, multiOrder β < l_cut ∧ hasseDeriv β (toGeneric Q_W) ∉ C4`! Branch 5 (`hasZero`)!
            unfold VanishesTo at hvan; push_neg at hvan
            obtain ⟨β, hβ_lt, hβ_not⟩ := hvan
            refine ⟨1, le_rfl, K1_13_6_3_6.length_pos (Ideal.mem_minimalPrimesFinset.mp hC4m).isPrime (Ideal.mem_minimalPrimesFinset.mp hC4m).le,
              Or.inr ⟨rfl, by omega, hasseDeriv β (toGeneric Q_W), hβ_not, ?_, fun γ hγ hC4M => ?_⟩⟩
            · -- `hasseDeriv β (toGeneric Q_W)` is in `c_cut`!
              have hQ_all_b : ∀ m ∈ (oldEmbedding (hasseDeriv β (toGeneric Q_W))).support, Allowed3 c_cut m := by
                have hhd : toGeneric (hasseDeriv β Q_W) = hasseDeriv β (toGeneric Q_W) := by
                  ext u; unfold toGeneric; rw [MvPolynomial.coeff_map, coeff_hasseDeriv,
                    coeff_hasseDeriv, MvPolynomial.coeff_map, map_mul]; congr 1; simp [Finsupp.prod]
                rw [← hhd]
                have hsupp : ∀ m ∈ (hasseDeriv β Q_W).support, m + β ∈ Q_W.support := fun m hm => by
                  rw [MvPolynomial.mem_support_iff, coeff_hasseDeriv] at hm
                  rw [MvPolynomial.mem_support_iff]; intro h0; exact hm (by rw [h0, mul_zero])
                have hbox : InBox (shape (hasseDeriv β Q_W)) ⟨c_cut.1, c_cut.2.1, (shape Q_W).t⟩ := by
                  refine ⟨Finset.sup_le fun m hm => ?_, Finset.sup_le fun m hm => ?_, ?_⟩
                  · have h1 := Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s.sum fun _ c => c) (hsupp m hm)
                    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)] at h1
                    exact (Nat.le_add_right _ _).trans (h1.trans hQb)
                  · have h1 := Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s.sum fun i c => i.val * c) (hsupp m hm)
                    rw [Finsupp.sum_add_index' (fun _ => Nat.mul_zero _) (fun _ _ _ => Nat.mul_add _ _ _)] at h1
                    exact (Nat.le_add_right _ _).trans (h1.trans hQj)
                  · change (hasseDeriv β Q_W).degreeOf 3 ≤ Q_W.degreeOf 3
                    rw [MvPolynomial.degreeOf_eq_sup, MvPolynomial.degreeOf_eq_sup]
                    refine Finset.sup_le fun m hm => ?_
                    exact (by simp : m 3 ≤ (m + β) 3).trans (Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s 3) (hsupp m hm))
                intro m hm; rw [← hc_eq]; exact row4_allowed3_of_box hbox m hm
              exact hQ_all_b
            · -- `OrderAt (hasseDeriv β Q_W) (extend (s γ)) (l_cut - multiOrder β) ≥ 1` ⇒ `atJet = 0`!
              have hWM : W ≤ markIdeal (extend (s γ)) := (le_sup_left.trans (Ideal.mem_minimalPrimesFinset.mp hC4m).le).trans hC4M
              have hhd : toGeneric (hasseDeriv β Q_W) = hasseDeriv β (toGeneric Q_W) := by
                ext u; unfold toGeneric; rw [MvPolynomial.coeff_map, coeff_hasseDeriv,
                  coeff_hasseDeriv, MvPolynomial.coeff_map, map_mul]; congr 1; simp [Finsupp.prod]
              rw [← hhd]; apply K1_13_6_1.mem_markIdeal.mpr
              apply atJet_eq_zero_of_orderAt_5d (r := l_cut - multiOrder β) _ (Nat.sub_pos_of_lt hβ_lt)
              intro m hm
              have hcomm : K1_13.shiftJet (hasseDeriv β Q_W) (extend (s γ)) = hasseDeriv β (K1_13.shiftJet Q_W (extend (s γ))) :=
                shiftPoly_hasseDeriv (K1_13.jet (extend (s γ))) β Q_W
              rw [hcomm] at hm
              have hma : m + β ∈ (K1_13.shiftJet Q_W (extend (s γ))).support := by
                rw [MvPolynomial.mem_support_iff, coeff_hasseDeriv] at hm
                rw [MvPolynomial.mem_support_iff]; intro h0; exact hm (by rw [h0, mul_zero])
              have hge := hQord γ hγ hWM (m + β) hma
              rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)] at hge
              unfold multiOrder; omega)
    unfold pureSingCost bvpTerm; rw [hflag, if_neg (by decide)]
    simp only [↓reduceIte, errors6977, incidenceGap6977] at hb ⊢
    rw [show 13824 * multW * l_cut = 13824 * (multW * l_cut) by ring]
    exact hb

/-- Canonical finite set of irreducible `Row 4` factors (`t ≥ 1`) of a nonzero `g : Row 4`,
    satisfying `∑ h ∈ canonFactors g, (shape h).b ≤ (shape g).b` and covering any prime `W`
    with `toGeneric g ∈ W ∧ toGeneric (separant g) ∉ W`! -/
noncomputable def canonFactors (g : Row 4) : Finset (Row 4) := by
  classical
  by_cases hg0 : g = 0
  · exact ∅
  · have hgk0 : toGen g ≠ 0 := fun h0 => hg0 (MvPolynomial.map_injective _ (IsFractionRing.injective _ _) (by simpa [toGen] using h0))
    let facs := (UniqueFactorizationMonoid.factors (toGen g)).toFinset.filter fun q => 1 ≤ (shape4 q).t
    exact facs.attach.image fun q =>
      Classical.choose (clearDenom_irred_genToRow4 (UniqueFactorizationMonoid.irreducible_of_factor q.1
        (Multiset.mem_toFinset.mp (Finset.mem_filter.mp q.2).1)))

theorem canonFactors_spec {g : Row 4} (hg0 : g ≠ 0) :
    (∀ h ∈ canonFactors g, Irreducible h ∧ 1 ≤ (shape h).t ∧ toGen h ∣ toGen g) ∧
    (∑ h ∈ canonFactors g, (shape h).b ≤ (shape g).b) ∧
    (∀ W : Ideal GeoJets, W.IsPrime → toGeneric g ∈ W → toGeneric (separant g) ∉ W →
      ∃ h ∈ canonFactors g, toGeneric h ∈ W ∧ toGeneric (separant h) ∉ W) := by
  classical
  have hgk0 : toGen g ≠ 0 := fun h0 => hg0 (MvPolynomial.map_injective _ (IsFractionRing.injective _ _) (by simpa [toGen] using h0))
  let facs := (UniqueFactorizationMonoid.factors (toGen g)).toFinset.filter fun q => 1 ≤ (shape4 q).t
  let hOf (q : {x // x ∈ facs}) : Row 4 :=
    Classical.choose (clearDenom_irred_genToRow4 (UniqueFactorizationMonoid.irreducible_of_factor q.1
      (Multiset.mem_toFinset.mp (Finset.mem_filter.mp q.2).1)))
  have hh_spec (q : {x // x ∈ facs}) : ∃ u : GenericField, Irreducible (hOf q) ∧ u ≠ 0 ∧
      toGen (hOf q) = MvPolynomial.C u * q.1 ∧ (hOf q).support = q.1.support ∧ shape (hOf q) = shape4 q.1 :=
    Classical.choose_spec (clearDenom_irred_genToRow4 (UniqueFactorizationMonoid.irreducible_of_factor q.1
      (Multiset.mem_toFinset.mp (Finset.mem_filter.mp q.2).1)))
  have hh_assoc (q : {x // x ∈ facs}) : Associated (toGen (hOf q)) q.1 := by
    obtain ⟨u, _, hu0, hqeq, _, _⟩ := hh_spec q
    have hu_u : IsUnit (MvPolynomial.C u : GenJets) := (isUnit_iff_ne_zero.mpr hu0).map MvPolynomial.C
    obtain ⟨uv, huv⟩ := hu_u
    exact ⟨uv⁻¹, by rw [hqeq, ← huv, mul_comm (↑uv : GenJets), mul_assoc, Units.mul_inv, mul_one]⟩
  have hcf_eq : canonFactors g = facs.attach.image hOf := by unfold canonFactors; simp [hg0, facs, hOf]
  have hh_sh (q : {x // x ∈ facs}) : (shape (hOf q)).b = (shape4 q.1).b ∧ (shape (hOf q)).t = (shape4 q.1).t := by
    obtain ⟨_, _, _, _, _, hsh⟩ := hh_spec q
    rw [hsh]; exact ⟨rfl, rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · intro h hh
    rw [hcf_eq] at hh; obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hh
    have hq_mem := Finset.mem_filter.mp q.2
    obtain ⟨_, hirr, _, _, _, _⟩ := hh_spec q
    refine ⟨hirr, by rw [(hh_sh q).2]; exact hq_mem.2, ?_⟩
    exact (hh_assoc q).dvd.trans (UniqueFactorizationMonoid.dvd_of_mem_factors (Multiset.mem_toFinset.mp hq_mem.1))
  · rw [hcf_eq]
    have hprod_b : ∀ (S : Finset GenJets), (∀ q ∈ S, q ≠ 0) → ∑ q ∈ S, (shape4 q).b = (shape4 (∏ q ∈ S, q)).b := by
      intro S; induction S using Finset.induction with
      | empty => intro _; simp [shape4]
      | @insert a s has ih =>
        intro hne
        rw [Finset.sum_insert has, Finset.prod_insert has, ih (fun q hq => hne q (Finset.mem_insert_of_mem hq))]
        have ha0 : a ≠ 0 := hne a (Finset.mem_insert_self a s)
        have hp0 : ∏ q ∈ s, q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q hq => hne q (Finset.mem_insert_of_mem hq)
        have hmul := shape4_mul_eq ha0 hp0
        rw [hmul.1]
    have hle_sum : ∑ h ∈ facs.attach.image hOf, (shape h).b ≤ ∑ q ∈ facs.attach, (shape (hOf q)).b :=
      Finset.sum_image_le_of_nonneg fun _ _ => Nat.zero_le _
    have hsum_eq : ∑ q ∈ facs.attach, (shape (hOf q)).b = ∑ q ∈ facs, (shape4 q).b := by
      rw [Finset.sum_congr rfl (fun q _ => (hh_sh q).1), Finset.sum_attach facs (fun q => (shape4 q).b)]
    have hfacs_ne : ∀ q ∈ facs, q ≠ 0 := fun q hq =>
      (UniqueFactorizationMonoid.irreducible_of_factor q (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hq).1)).ne_zero
    have hprod_dvd : (∏ q ∈ facs, q) ∣ toGen g := by
      have hle_m : facs.val ≤ UniqueFactorizationMonoid.factors (toGen g) := by
        rw [Multiset.le_iff_count]; intro a
        by_cases ha : a ∈ facs
        · rw [Multiset.nodup_iff_count_eq_one.mp facs.nodup a ha]
          exact Multiset.count_pos.mpr (Multiset.mem_toFinset.mp (Finset.mem_filter.mp ha).1)
        · rw [Multiset.count_eq_zero.mpr ha]; exact Nat.zero_le _
      rw [Finset.prod_eq_multiset_prod, Multiset.map_id']
      exact (Multiset.prod_dvd_prod_of_le hle_m).trans (UniqueFactorizationMonoid.factors_prod hgk0).dvd
    obtain ⟨R, hR⟩ := hprod_dvd
    have hp0 : ∏ q ∈ facs, q ≠ 0 := Finset.prod_ne_zero_iff.mpr hfacs_ne
    have hR0 : R ≠ 0 := fun h0 => hgk0 (by rw [hR, h0, mul_zero])
    have hsh_g : (shape4 (toGen g)).b = (shape g).b := by
      have hsupp : (toGen g).support = g.support :=
        MvPolynomial.support_map_of_injective _ (IsFractionRing.injective (Polynomial Geom) GenericField)
      simp only [shape4, shape, MvPolynomial.totalDegree, hsupp]
    have hsh_mul := shape4_mul_eq hp0 hR0
    rw [← hR] at hsh_mul
    calc ∑ h ∈ facs.attach.image hOf, (shape h).b
        ≤ ∑ q ∈ facs, (shape4 q).b := hsum_eq ▸ hle_sum
      _ = (shape4 (∏ q ∈ facs, q)).b := hprod_b facs hfacs_ne
      _ ≤ (shape4 (toGen g)).b := by rw [hsh_mul.1]; omega
      _ = (shape g).b := hsh_g
  · intro W hWp hgW hsepW
    have hpd_zero_of_deg0 : ∀ p : GeoJets, p.degreeOf 3 = 0 → MvPolynomial.pderiv (3 : Fin 4) p = 0 := fun p hd0 => by
      rw [MvPolynomial.pderiv_eq_zero_of_notMem_vars]; intro hv
      rw [MvPolynomial.vars_def, Multiset.mem_toFinset] at hv
      have hpos : 0 < p.degrees.count 3 := Multiset.count_pos.mpr hv
      rw [← MvPolynomial.degreeOf_def] at hpos; omega
    have hunit_pd : ∀ u : GenJetsˣ, MvPolynomial.pderiv (3 : Fin 4) (genToGeo (↑u : GenJets)) = 0 := fun u => by
      have hmul := shape4_mul_eq u.ne_zero u⁻¹.ne_zero
      have h1 : (↑u : GenJets) * (↑u⁻¹ : GenJets) = 1 := Units.mul_inv u
      have ht0 : (↑u : GenJets).degreeOf 3 = 0 := by
        have h1t : (shape4 (1 : GenJets)).t = 0 := by simp [shape4]
        have hmt := hmul.2.2; rw [h1, h1t] at hmt
        change (shape4 (↑u : GenJets)).t = 0; omega
      apply hpd_zero_of_deg0
      unfold genToGeo; rw [MvPolynomial.degreeOf_map_of_injective (algebraMap GenericField GeoField).injective]; exact ht0
    obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod hgk0
    have hprod_W : genToGeo (UniqueFactorizationMonoid.factors (toGen g)).prod ∈ W := by
      have heq : (UniqueFactorizationMonoid.factors (toGen g)).prod = (↑u⁻¹ : GenJets) * toGen g := by
        have hhu : (UniqueFactorizationMonoid.factors (toGen g)).prod * (↑u : GenJets) = toGen g := hu
        have hinv : (↑u⁻¹ : GenJets) * (↑u : GenJets) = 1 := Units.inv_mul u
        conv_rhs => rw [← hhu]
        rw [mul_comm _ (↑u : GenJets), ← mul_assoc, hinv, one_mul]
      rw [heq, map_mul, genToGeo_toGen]; exact Ideal.mul_mem_left W _ hgW
    have hsep_not_prod : MvPolynomial.pderiv (3 : Fin 4) (genToGeo (UniqueFactorizationMonoid.factors (toGen g)).prod) ∉ W := by
      intro hm
      have heq : toGeneric g = genToGeo (UniqueFactorizationMonoid.factors (toGen g)).prod * genToGeo (↑u : GenJets) := by
        have hhu : (UniqueFactorizationMonoid.factors (toGen g)).prod * (↑u : GenJets) = toGen g := hu
        conv_lhs => rw [← genToGeo_toGen g, ← hhu]
        rw [map_mul]
      have hu_pd := hunit_pd u
      apply hsepW
      have hsep_eq : toGeneric (separant g) = MvPolynomial.pderiv (3 : Fin 4) (toGeneric g) := by
        ext m; unfold toGeneric separant; simp [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_map]
      rw [hsep_eq, heq, Derivation.leibniz, hu_pd, smul_eq_mul, smul_eq_mul, mul_zero, zero_add]
      exact Ideal.mul_mem_left W _ hm
    have hpick : ∀ l : List GenJets, genToGeo l.prod ∈ W →
        MvPolynomial.pderiv (3 : Fin 4) (genToGeo l.prod) ∉ W →
        ∃ q ∈ l, genToGeo q ∈ W ∧ MvPolynomial.pderiv (3 : Fin 4) (genToGeo q) ∉ W := by
      intro l; induction l with
      | nil => intro _ hnot; exact absurd (by simp [W.zero_mem]) hnot
      | cons a t ih =>
        intro hmem hnot
        rw [List.prod_cons, map_mul] at hmem hnot
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at hnot
        by_cases haW : genToGeo a ∈ W
        · by_cases htW : genToGeo t.prod ∈ W
          · exfalso; exact hnot (W.add_mem (Ideal.mul_mem_right _ W haW) (Ideal.mul_mem_right _ W htW))
          · by_cases hapd : MvPolynomial.pderiv (3 : Fin 4) (genToGeo a) ∈ W
            · exfalso; exact hnot (W.add_mem (Ideal.mul_mem_right _ W haW) (Ideal.mul_mem_left W _ hapd))
            · exact ⟨a, List.mem_cons_self, haW, hapd⟩
        · have htW : genToGeo t.prod ∈ W := (hWp.mem_or_mem hmem).resolve_left haW
          have htpd : MvPolynomial.pderiv (3 : Fin 4) (genToGeo t.prod) ∉ W := fun h =>
            hnot (W.add_mem (Ideal.mul_mem_left W _ h) (Ideal.mul_mem_right _ W htW))
          obtain ⟨q, hqm, hqW, hqpd⟩ := ih htW htpd
          exact ⟨q, List.mem_cons_of_mem _ hqm, hqW, hqpd⟩
    obtain ⟨l, hl⟩ := Quotient.exists_rep (UniqueFactorizationMonoid.factors (toGen g))
    have hprod_l : l.prod = (UniqueFactorizationMonoid.factors (toGen g)).prod := by rw [← hl]; rfl
    obtain ⟨q, hql, hqW, hqpd⟩ := hpick l (hprod_l ▸ hprod_W) (hprod_l ▸ hsep_not_prod)
    have hq_in_m : q ∈ UniqueFactorizationMonoid.factors (toGen g) := by rw [← hl]; exact Multiset.mem_coe.mpr hql
    have hq_t1 : 1 ≤ (shape4 q).t := by
      by_contra h0; push_neg at h0
      have hdeg0 : (genToGeo q).degreeOf 3 = 0 := by
        unfold genToGeo; rw [MvPolynomial.degreeOf_map_of_injective (algebraMap GenericField GeoField).injective]
        change (shape4 q).t = 0; omega
      exact hqpd (hpd_zero_of_deg0 _ hdeg0 ▸ W.zero_mem)
    have hq_facs : q ∈ facs := Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hq_in_m, hq_t1⟩
    let q0 : {x // x ∈ facs} := ⟨q, hq_facs⟩
    refine ⟨hOf q0, by rw [hcf_eq]; exact Finset.mem_image_of_mem _ (Finset.mem_attach _ _), ?_, ?_⟩
    · obtain ⟨v, hv⟩ := hh_assoc q0
      have heq : toGeneric (hOf q0) = genToGeo q * genToGeo (↑v⁻¹ : GenJets) := by
        rw [← genToGeo_toGen (hOf q0)]
        have hhv : toGen (hOf q0) * (↑v : GenJets) = q := hv
        have hinv : (↑v : GenJets) * (↑v⁻¹ : GenJets) = 1 := Units.mul_inv v
        have : toGen (hOf q0) = q * ↑v⁻¹ := by rw [← hhv, mul_assoc, hinv, mul_one]
        rw [this, map_mul]
      rw [heq]; exact Ideal.mul_mem_right _ W hqW
    · obtain ⟨v, hv⟩ := hh_assoc q0
      have heq : genToGeo q = toGeneric (hOf q0) * genToGeo (↑v : GenJets) := by
        have hhv : toGen (hOf q0) * (↑v : GenJets) = q := hv
        rw [← genToGeo_toGen (hOf q0), ← map_mul, hhv]
      have hv_pd := hunit_pd v
      intro hmem; apply hqpd
      have hsep_eq : toGeneric (separant (hOf q0)) = MvPolynomial.pderiv (3 : Fin 4) (toGeneric (hOf q0)) := by
        ext m; unfold toGeneric separant; simp [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_map]
      rw [hsep_eq] at hmem
      rw [heq, Derivation.leibniz, hv_pd, smul_eq_mul, smul_eq_mul, mul_zero, zero_add]
      exact Ideal.mul_mem_left W _ hmem

/-! ### Section 5: Exact `box4CardExact` & 100%-Sound Single-Rectangle `W17` Grassmann Bound -/

private theorem sum_range_id_two (N : ℕ) :
    2 * (∑ q ∈ Finset.range N, q) = N * (N - 1) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    cases n with
    | zero => simp
    | succ m =>
      have : m + 1 - 1 = m := by omega
      have h2 : m + 2 - 1 = m + 1 := by omega
      rw [this, h2]; ring

private theorem sum_range_sq_six (N : ℕ) :
    6 * (∑ q ∈ Finset.range N, q ^ 2) = N * (N - 1) * (2 * N - 1) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    cases n with
    | zero => simp
    | succ m =>
      have h1 : m + 1 - 1 = m := by omega
      have h2 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
      have h3 : m + 2 - 1 = m + 1 := by omega
      have h4 : 2 * (m + 2) - 1 = 2 * m + 3 := by omega
      rw [h1, h2, h3, h4]; ring

private theorem sum_range_cube_four (N : ℕ) :
    4 * (∑ q ∈ Finset.range N, q ^ 3) = (N * (N - 1)) ^ 2 := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    cases n with
    | zero => simp
    | succ m =>
      have h1 : m + 1 - 1 = m := by omega
      have h2 : m + 2 - 1 = m + 1 := by omega
      rw [h1, h2]; ring

private theorem sum_range_id_div (N : ℕ) :
    ∑ q ∈ Finset.range N, q = N * (N - 1) / 2 := by
  have h := sum_range_id_two N; omega

private theorem sum_range_sq_div (N : ℕ) :
    ∑ q ∈ Finset.range N, q ^ 2 = N * (N - 1) * (2 * N - 1) / 6 := by
  have h := sum_range_sq_six N; omega

private theorem sum_range_cube_div (N : ℕ) :
    ∑ q ∈ Finset.range N, q ^ 3 = (N * (N - 1) / 2) ^ 2 := by
  have h1 := sum_range_id_two N
  have h3 := sum_range_cube_four N
  have hev : 2 ∣ N * (N - 1) := ⟨∑ q ∈ Finset.range N, q, h1.symm⟩
  obtain ⟨k, hk⟩ := hev
  rw [hk] at h3 ⊢
  have hd : 2 * k / 2 = k := by omega
  rw [hd]
  have : (2 * k) ^ 2 = 4 * k ^ 2 := by ring
  omega

/-- Exact fiber formula for `J ≤ B`: `2 * ∑_{m2=0}^{r/2} ∑_{m1=0}^{r-2m2} (B - m3 - m2 - m1 + 1) = (r/2+1)*(r+1-r/2)*(2*B-J+2+m3)`. -/
private theorem fiber_exact_two {B J m3 : ℕ} (hJB : J ≤ B) (hm3 : 3 * m3 ≤ J) :
    2 * (∑ m2 ∈ Finset.range ((J - 3 * m3) / 2 + 1),
      ∑ m1 ∈ Finset.range (J - 3 * m3 - 2 * m2 + 1), (B - m3 - m2 - m1 + 1)) =
    ((J - 3 * m3) / 2 + 1) * ((J - 3 * m3) + 1 - (J - 3 * m3) / 2) * (2 * B - J + 2 + m3) := by
  set r := J - 3 * m3
  have hinner (m2 : ℕ) (hm2 : m2 ≤ r / 2) :
      2 * (∑ m1 ∈ Finset.range (r - 2 * m2 + 1), (B - m3 - m2 - m1 + 1)) =
        (r - 2 * m2 + 1) * (2 * B - J + 2 + m3) := by
    set n := r - 2 * m2
    have hn_le : n ≤ B - m3 - m2 := by omega
    have hsum : ∑ m1 ∈ Finset.range (n + 1), (B - m3 - m2 - m1 + 1) =
        (n + 1) * (B - m3 - m2 + 1) - ∑ m1 ∈ Finset.range (n + 1), m1 := by
      have hadd : (∑ m1 ∈ Finset.range (n + 1), (B - m3 - m2 - m1 + 1)) +
          ∑ m1 ∈ Finset.range (n + 1), m1 = (n + 1) * (B - m3 - m2 + 1) := by
        rw [← Finset.sum_add_distrib]
        calc ∑ m1 ∈ Finset.range (n + 1), (B - m3 - m2 - m1 + 1 + m1)
            = ∑ _ ∈ Finset.range (n + 1), (B - m3 - m2 + 1) :=
              Finset.sum_congr rfl fun m1 hm1 => by have := Finset.mem_range.mp hm1; omega
          _ = (n + 1) * (B - m3 - m2 + 1) := by simp
      omega
    have hs1 := sum_range_id_two (n + 1)
    have hsub1 : n + 1 - 1 = n := by omega
    rw [hsub1] at hs1
    have hle_sum : ∑ m1 ∈ Finset.range (n + 1), m1 ≤ (n + 1) * (B - m3 - m2 + 1) := by
      have : 2 * ∑ m1 ∈ Finset.range (n + 1), m1 = (n + 1) * n := hs1
      have : (n + 1) * n ≤ 2 * ((n + 1) * (B - m3 - m2 + 1)) := by nlinarith
      omega
    have h2sub : 2 * ((n + 1) * (B - m3 - m2 + 1) - ∑ m1 ∈ Finset.range (n + 1), m1) =
        2 * ((n + 1) * (B - m3 - m2 + 1)) - 2 * ∑ m1 ∈ Finset.range (n + 1), m1 := by omega
    rw [hsum, h2sub, hs1]
    have heq : 2 * (B - m3 - m2 + 1) - n = 2 * B - J + 2 + m3 := by omega
    have hmul : 2 * ((n + 1) * (B - m3 - m2 + 1)) - (n + 1) * n = (n + 1) * (2 * (B - m3 - m2 + 1) - n) := by
      have h1 : n ≤ 2 * (B - m3 - m2 + 1) := by omega
      zify [h1, show (n + 1) * n ≤ 2 * ((n + 1) * (B - m3 - m2 + 1)) by nlinarith]; ring
    rw [hmul, heq]
  rw [Finset.mul_sum]
  calc ∑ m2 ∈ Finset.range (r / 2 + 1), 2 * ∑ m1 ∈ Finset.range (r - 2 * m2 + 1), (B - m3 - m2 - m1 + 1)
      = ∑ m2 ∈ Finset.range (r / 2 + 1), (r - 2 * m2 + 1) * (2 * B - J + 2 + m3) :=
        Finset.sum_congr rfl fun m2 hm2 => hinner m2 (by have := Finset.mem_range.mp hm2; omega)
    _ = (∑ m2 ∈ Finset.range (r / 2 + 1), (r - 2 * m2 + 1)) * (2 * B - J + 2 + m3) := (Finset.sum_mul ..).symm
    _ = (r / 2 + 1) * (r + 1 - r / 2) * (2 * B - J + 2 + m3) := by
        congr 1
        set m := r / 2
        have hsum2 : (∑ m2 ∈ Finset.range (m + 1), (r - 2 * m2 + 1)) +
            2 * ∑ m2 ∈ Finset.range (m + 1), m2 = (m + 1) * (r + 1) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          calc ∑ m2 ∈ Finset.range (m + 1), (r - 2 * m2 + 1 + 2 * m2)
              = ∑ _ ∈ Finset.range (m + 1), (r + 1) :=
                Finset.sum_congr rfl fun m2 hm2 => by have := Finset.mem_range.mp hm2; omega
            _ = (m + 1) * (r + 1) := by simp
        have hs1 := sum_range_id_two (m + 1)
        have hsub1 : m + 1 - 1 = m := by omega
        rw [hsub1] at hs1
        have h2 : (m + 1) * (r + 1 - m) + (m + 1) * m = (m + 1) * (r + 1) := by
          rw [← mul_add, Nat.sub_add_cancel (by omega : m ≤ r + 1)]
        omega

/-- Exact parity sum identity (`2 * ∑_{q < N} fiber(2q+p) = box4CardParity B J E p`). -/
private theorem sum_parity_eq_box4CardParity {B J E p : ℕ} (hJB : J ≤ B) (hE : 3 * E ≤ J) (hp : p ≤ 1) :
    (∑ m3 ∈ (Finset.range (E + 1)).filter (fun m3 => m3 % 2 = p),
      ((J - 3 * m3) / 2 + 1) * ((J - 3 * m3) + 1 - (J - 3 * m3) / 2) * (2 * B - J + 2 + m3)) =
    box4CardParity B J E p := by
  unfold box4CardParity
  split_ifs with hlt
  · refine Finset.sum_eq_zero fun m3 hm3 => ?_
    have hf := Finset.mem_filter.mp hm3; have hr := Finset.mem_range.mp hf.1; omega
  · push_neg at hlt
    set N := (E - p) / 2 + 1
    set r0 := J - 3 * p
    set m0 := r0 / 2
    set A1 := m0 + 1
    set A2 := r0 + 1 - m0
    set C0 := 2 * B - J + 2 + p
    have hbij : ∑ m3 ∈ (Finset.range (E + 1)).filter (fun m3 => m3 % 2 = p),
          ((J - 3 * m3) / 2 + 1) * ((J - 3 * m3) + 1 - (J - 3 * m3) / 2) * (2 * B - J + 2 + m3) =
        ∑ q ∈ Finset.range N, (A1 - 3 * q) * (A2 - 3 * q) * (C0 + 2 * q) := by
      refine Finset.sum_nbij (fun m3 => (m3 - p) / 2)
        (fun m3 hm3 => by
          have hf := Finset.mem_filter.mp hm3; have hr := Finset.mem_range.mp hf.1
          rw [Finset.mem_range]; omega)
        (fun a ha b hb h => by
          have ha' := Finset.mem_filter.mp ha; have hb' := Finset.mem_filter.mp hb
          dsimp only at h; omega)
        (fun q hq => by
          have hq' := Finset.mem_range.mp hq
          refine ⟨2 * q + p, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, by dsimp only; omega⟩)
        (fun m3 hm3 => by
          have hf := Finset.mem_filter.mp hm3; have hr := Finset.mem_range.mp hf.1
          set q := (m3 - p) / 2
          have hm3_eq : m3 = 2 * q + p := by omega
          have h1 : (J - 3 * m3) / 2 + 1 = A1 - 3 * q := by omega
          have h2 : (J - 3 * m3) + 1 - (J - 3 * m3) / 2 = A2 - 3 * q := by omega
          have h3 : 2 * B - J + 2 + m3 = C0 + 2 * q := by omega
          rw [h1, h2, h3])
    rw [hbij]
    have htermZ (q : ℕ) (hq : q ∈ Finset.range N) :
        (((A1 - 3 * q) * (A2 - 3 * q) * (C0 + 2 * q) : ℕ) : ℤ) =
          ((A1 * A2 * C0 : ℕ) : ℤ) + ((2 * A1 * A2 : ℕ) : ℤ) * (q : ℤ) +
          ((9 * C0 : ℕ) : ℤ) * ((q ^ 2 : ℕ) : ℤ) + ((18 : ℕ) : ℤ) * ((q ^ 3 : ℕ) : ℤ) -
          (((3 * (A1 + A2) * C0 : ℕ) : ℤ) * (q : ℤ) + ((6 * (A1 + A2) : ℕ) : ℤ) * ((q ^ 2 : ℕ) : ℤ)) := by
      have hq' := Finset.mem_range.mp hq
      have h3q1 : 3 * q ≤ A1 := by omega
      have h3q2 : 3 * q ≤ A2 := by omega
      push_cast [Nat.cast_sub h3q1, Nat.cast_sub h3q2]; ring
    have hsumZ : ((∑ q ∈ Finset.range N, (A1 - 3 * q) * (A2 - 3 * q) * (C0 + 2 * q) : ℕ) : ℤ) =
        ((A1 * A2 * C0 * N + 2 * A1 * A2 * (N * (N - 1) / 2) +
          9 * C0 * (N * (N - 1) * (2 * N - 1) / 6) + 18 * ((N * (N - 1) / 2) * (N * (N - 1) / 2)) : ℕ) : ℤ) -
        ((3 * (A1 + A2) * C0 * (N * (N - 1) / 2) + 6 * (A1 + A2) * (N * (N - 1) * (2 * N - 1) / 6) : ℕ) : ℤ) := by
      rw [Nat.cast_sum, Finset.sum_congr rfl htermZ, Finset.sum_sub_distrib,
        Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum]
      rw [← Nat.cast_sum, ← Nat.cast_sum, ← Nat.cast_sum, sum_range_id_div, sum_range_sq_div, sum_range_cube_div]
      push_cast; ring
    have hsumN : (∑ q ∈ Finset.range N, (A1 - 3 * q) * (A2 - 3 * q) * (C0 + 2 * q)) +
        (3 * (A1 + A2) * C0 * (N * (N - 1) / 2) + 6 * (A1 + A2) * (N * (N - 1) * (2 * N - 1) / 6)) =
        A1 * A2 * C0 * N + 2 * A1 * A2 * (N * (N - 1) / 2) +
          9 * C0 * (N * (N - 1) * (2 * N - 1) / 6) + 18 * ((N * (N - 1) / 2) * (N * (N - 1) / 2)) :=
      Int.ofNat.inj (by
        have h1 := eq_add_of_sub_eq hsumZ.symm
        simpa [Nat.cast_add] using h1.symm)
    exact Nat.eq_sub_of_add_eq hsumN

theorem mem_box4Finset_iff {B J T : ℕ} {m : K1_13_2_2.JetExp} :
    m ∈ box4Finset B J T ↔ m 0 + m 1 + m 2 + m 3 ≤ B ∧ m 1 + 2 * m 2 + 3 * m 3 ≤ J ∧ m 3 ≤ T := by
  constructor
  · intro hm
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hm
    rcases x with ⟨m3, ⟨m2, ⟨m1, m0⟩⟩⟩
    simp only [Finset.mem_sigma, Finset.mem_range] at hx
    simp [Finsupp.add_apply, Finsupp.single_apply]
    omega
  · rintro ⟨hb, hj, ht⟩
    refine mem_box4Finset_of_mem_support ⟨?_, ?_, ht⟩
    · rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_four]; exact hb
    · rw [Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_four]
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two]; omega

/-- **Exact `O(1)` Box Cardinality (`card_box4Finset_eq_box4CardExact`):**
    For any `J ≤ B`, `(box4Finset B J T).card = box4CardExact B J T`! -/
theorem card_box4Finset_eq_box4CardExact {B J T : ℕ} (hJB : J ≤ B) :
    (box4Finset B J T).card = box4CardExact B J T := by
  classical
  set E := min T (J / 3)
  have hE3 : 3 * E ≤ J := by omega
  let S3 := (Finset.range (E + 1)).sigma fun m3 =>
    (Finset.range ((J - 3 * m3) / 2 + 1)).sigma fun m2 =>
      (Finset.range (J - 3 * m3 - 2 * m2 + 1)).sigma fun m1 =>
        Finset.range (B - m3 - m2 - m1 + 1)
  have hcard_eq : (box4Finset B J T).card = S3.card := by
    refine Finset.card_nbij (fun m => ⟨m 3, ⟨m 2, ⟨m 1, m 0⟩⟩⟩)
      (fun m hm => by
        have h := mem_box4Finset_iff.mp hm
        simp only [Finset.mem_coe, S3, Finset.mem_sigma, Finset.mem_range]
        exact ⟨by omega, by omega, by omega, by omega⟩)
      (fun a _ b _ h => by
        simp only [Sigma.mk.injEq, heq_eq_eq] at h
        ext i; fin_cases i
        · exact h.2.2.2
        · exact h.2.2.1
        · exact h.2.1
        · exact h.1)
      (fun x hx => by
        rcases x with ⟨m3, ⟨m2, ⟨m1, m0⟩⟩⟩
        simp only [Finset.mem_coe, S3, Finset.mem_sigma, Finset.mem_range] at hx
        let u : Fin 4 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![m0, m1, m2, m3]
        have hu0 : u 0 = m0 := rfl
        have hu1 : u 1 = m1 := rfl
        have hu2 : u 2 = m2 := rfl
        have hu3 : u 3 = m3 := rfl
        refine ⟨u, mem_box4Finset_iff.mpr ⟨by omega, by omega, by omega⟩, by simp [hu0, hu1, hu2, hu3]⟩)
  have hS3 : S3.card = ∑ m3 ∈ Finset.range (E + 1),
      ∑ m2 ∈ Finset.range ((J - 3 * m3) / 2 + 1),
        ∑ m1 ∈ Finset.range (J - 3 * m3 - 2 * m2 + 1), (B - m3 - m2 - m1 + 1) := by
    simp only [S3, Finset.card_sigma, Finset.card_range]
  have h2 : 2 * (box4Finset B J T).card = box4CardParity B J E 0 + box4CardParity B J E 1 := by
    rw [hcard_eq, hS3, Finset.mul_sum]
    have hrew : ∑ m3 ∈ Finset.range (E + 1),
          2 * ∑ m2 ∈ Finset.range ((J - 3 * m3) / 2 + 1),
            ∑ m1 ∈ Finset.range (J - 3 * m3 - 2 * m2 + 1), (B - m3 - m2 - m1 + 1) =
        ∑ m3 ∈ Finset.range (E + 1),
          ((J - 3 * m3) / 2 + 1) * ((J - 3 * m3) + 1 - (J - 3 * m3) / 2) * (2 * B - J + 2 + m3) :=
      Finset.sum_congr rfl fun m3 hm3 => fiber_exact_two hJB (by have := Finset.mem_range.mp hm3; omega)
    rw [hrew]
    have hpart : Finset.range (E + 1) =
        (Finset.range (E + 1)).filter (fun m3 => m3 % 2 = 0) ∪
        (Finset.range (E + 1)).filter (fun m3 => m3 % 2 = 1) := by
      ext m3; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]; omega
    have hdisj : Disjoint ((Finset.range (E + 1)).filter (fun m3 => m3 % 2 = 0))
        ((Finset.range (E + 1)).filter (fun m3 => m3 % 2 = 1)) :=
      Finset.disjoint_left.mpr fun m3 h1 h2 => by simp only [Finset.mem_filter] at h1 h2; omega
    conv_lhs => rw [hpart]
    rw [Finset.sum_union hdisj,
      sum_parity_eq_box4CardParity hJB hE3 (by decide),
      sum_parity_eq_box4CardParity hJB hE3 le_rfl]
  unfold box4CardExact; change (box4Finset B J T).card = (box4CardParity B J E 0 + box4CardParity B J E 1) / 2
  omega

/-- **100%-Sound Single-Rectangle `linWeight` Grassmann Bound (`finrank_sub_le_box4_rect`):**
    If `V ≤ MvPolynomial.restrictSupport GenericField (cols : Set K1_13_2_2.JetExp)` has no nonzero element
    with `W_b * b + W_j * j + W_t * t < L`, and `box4Finset b0 j0 t0 ⊆ cols` with `j0 ≤ b0` and
    `W_b * b0 + W_j * j0 + W_t * t0 < L`, then `finrank V ≤ cols.card - box4CardExact b0 j0 t0`! -/
theorem finrank_sub_le_box4_rect {cols : Finset K1_13_2_2.JetExp}
    {V : Submodule GenericField GenJets}
    (hV_le : V ≤ MvPolynomial.restrictSupport GenericField (cols : Set K1_13_2_2.JetExp))
    {W_b W_j W_t L b0 j0 t0 : ℕ} (hj0b0 : j0 ≤ b0)
    (hsub : box4Finset b0 j0 t0 ⊆ cols)
    (hrect : W_b * b0 + W_j * j0 + W_t * t0 < L)
    (hno_small : ∀ f : GenJets, f ≠ 0 → f ∈ V →
      L ≤ Koala6978.Jet4.Subcase2bCore.linWeight W_b W_j W_t (shape4 f)) :
    Module.finrank GenericField ↥V ≤ cols.card - box4CardExact b0 j0 t0 := by
  classical
  let B0 := MvPolynomial.restrictSupport GenericField (cols : Set K1_13_2_2.JetExp)
  let B2 := MvPolynomial.restrictSupport GenericField (box4Finset b0 j0 t0 : Set K1_13_2_2.JetExp)
  haveI : Module.Finite GenericField B0 := MvPolynomial.restrictSupport_finite cols.finite_toSet
  have hB2_le : B2 ≤ B0 := MvPolynomial.restrictSupport_mono _ (Finset.coe_subset.mpr hsub)
  have hdisj : V ⊓ B2 = ⊥ := by
    rw [eq_bot_iff]; intro f ⟨hfV, hfB2⟩; by_contra hf0
    have hLf := hno_small f hf0 hfV
    change f ∈ MvPolynomial.restrictSupport GenericField (box4Finset b0 j0 t0 : Set K1_13_2_2.JetExp) at hfB2
    rw [MvPolynomial.mem_restrictSupport_iff] at hfB2
    have hfb : (shape4 f).b ≤ b0 := by
      simp only [shape4, MvPolynomial.totalDegree]
      refine Finset.sup_le fun m hm => ?_
      have h1 := mem_box4Finset_iff.mp (Finset.mem_coe.mp (hfB2 hm))
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_four]; omega
    have hfj : (shape4 f).j ≤ j0 := by
      simp only [shape4, MvPolynomial.weightedTotalDegree]
      refine Finset.sup_le fun m hm => ?_
      have h1 := mem_box4Finset_iff.mp (Finset.mem_coe.mp (hfB2 hm))
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_four]
      simp only [smul_eq_mul, Fin.val_zero, Fin.val_one, Fin.val_two]; omega
    have hft : (shape4 f).t ≤ t0 := by
      simp only [shape4, MvPolynomial.degreeOf_eq_sup]
      refine Finset.sup_le fun m hm => ?_
      exact (mem_box4Finset_iff.mp (Finset.mem_coe.mp (hfB2 hm))).2.2
    unfold Koala6978.Jet4.Subcase2bCore.linWeight at hLf
    have hmul : W_b * (shape4 f).b + W_j * (shape4 f).j + W_t * (shape4 f).t ≤
        W_b * b0 + W_j * j0 + W_t * t0 :=
      Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ hfb) (Nat.mul_le_mul_left _ hfj))
        (Nat.mul_le_mul_left _ hft)
    omega
  have hgr := grassmann_inf_finrank (B₀ := B0) (W := V) (B₂ := B2) hV_le hB2_le
  rw [hdisj, finrank_bot, add_zero, MvPolynomial.finrank_restrictSupport_finset,
    MvPolynomial.finrank_restrictSupport_finset, card_box4Finset_eq_box4CardExact hj0b0] at hgr
  exact Nat.le_sub_of_add_le hgr

/-! ### Section 6: Singular Non-Invariant `separant^[k] f` Bound (`sing_ni_k_step_77`, `sing_ni_k_bound_77`) -/

private theorem shape_iter_separant_t_eq {f : Row 4} {t1 : ℕ}
    (hft : (shape f).t ≤ t1) (ht_lt : t1 < K1.p) :
    ∀ n, n < (shape f).t → (shape (separant^[n] f)).t = (shape f).t - n := by
  intro n; induction n with
  | zero => intro _; simp
  | succ m ih =>
    intro hm_lt
    rw [Function.iterate_succ_apply']
    have hm_eq := ih (by omega)
    have hmt : 1 ≤ (shape (separant^[m] f)).t := by omega
    have hltp : (shape (separant^[m] f)).t < K1.p := by omega
    have hle := (shape_separant_le (⟨le_rfl, le_rfl, le_rfl⟩ : InBox (shape (separant^[m] f)) (shape (separant^[m] f)))).2.2
    have hge : (shape (separant^[m] f)).t - 1 ≤ (shape (separant (separant^[m] f))).t := by
      set gm := separant^[m] f
      set d := (shape gm).t
      have hne0 : gm ≠ 0 := by intro h0; dsimp only [d] at hmt; rw [h0] at hmt; simp [shape] at hmt
      have hsup : gm.degreeOf 3 = d := rfl
      rw [MvPolynomial.degreeOf_eq_sup] at hsup
      obtain ⟨u, hu, hmax⟩ := Finset.exists_mem_eq_sup gm.support (MvPolynomial.support_nonempty.mpr hne0) (fun s => s 3)
      have hu3 : u 3 = d := hmax.symm.trans hsup
      let u' : Fin 4 →₀ ℕ := u - Finsupp.single (3 : Fin 4) 1
      have hu_add : u' + Finsupp.single (3 : Fin 4) 1 = u := by
        ext i; fin_cases i <;> simp [u', Finsupp.tsub_apply] <;> omega
      have hmem_s : u' ∈ (separant gm).support := by
        rw [MvPolynomial.mem_support_iff]; change (MvPolynomial.pderiv 3 gm).coeff u' ≠ 0
        rw [MvPolynomial.coeff_pderiv, hu_add]
        have hu'3 : u' 3 + 1 = d := by simp [u']; omega
        have hcast_d : ((u' 3 : Polynomial Geom) + 1) = ((d : ℕ) : Polynomial Geom) := by
          rw [← hu'3]; push_cast; rfl
        rw [hcast_d]
        have hne_d : ((d : ℕ) : Polynomial Geom) ≠ 0 := by
          have hdK : (d : K) ≠ 0 := fun h0 =>
            Nat.not_dvd_of_pos_of_lt (by omega) hltp ((CharP.cast_eq_zero_iff K K1.p d).mp h0)
          have h1 : (d : Geom) ≠ 0 := fun h0 => hdK (K1_13.embed.injective (by rw [map_natCast, map_zero]; exact h0))
          intro h0; apply h1
          have hc := congrArg (fun p : Polynomial Geom => p.coeff 0) h0
          simpa [Polynomial.C_eq_natCast] using hc
        exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hu) hne_d
      have hle_deg : u' 3 ≤ (shape (separant gm)).t := by
        change u' 3 ≤ (separant gm).degreeOf 3; rw [MvPolynomial.degreeOf_eq_sup]
        exact Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s 3) hmem_s
      have : u' 3 = d - 1 := by simp [u']; omega
      omega
    change (shape (separant (separant^[m] f))).t ≤ (shape (separant^[m] f)).t - 1 at hle; omega

/-- Single-`k` singular non-invariant mark bound via `bkk_4cut_gen_5D_bvp_swap` against any irreducible `Q₁`
    (such as `f` itself, or an irreducible factor of `Q_anchor66`!). -/
theorem sing_ni_k_step_77 {w_msg : I → K} {Γ Γ_k : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w_msg Γ s) (hsub : Γ_k ⊆ Γ)
    {f : Row 4} {b1 j1 t1 : ℕ}
    (hf_box : InBox (shape f) ⟨b1, j1, t1⟩) (h3t : 3 * t1 ≤ j1) (ht_lt : t1 < K1.p)
    {k : ℕ} (hk1 : 1 ≤ k) (hk_lt : k < (shape f).t)
    (Q₁ : Row 4) (hQ₁ : Irreducible Q₁) (hQ₁t : 0 < (shape Q₁).t) (hndvd : ¬ Q₁ ∣ separant^[k] f)
    {q₁ : Shape} (hq₁_pos : 1 ≤ q₁.b ∧ 1 ≤ q₁.j) (hq₁_ch : q₁.j ≤ q₁.b) (hQ₁_box : InBox (shape Q₁) q₁)
    (hprod_lt_p : max (max 1 (b1 - k)) (max 3 (j1 - 3 * k)) * q₁.b < K1.p)
    (hQ₁on : ∀ γ ∈ Γ_k, atJet Q₁ (extend (s γ)) = 0)
    (hon : ∀ γ ∈ Γ_k, atJet (separant^[k] f) (extend (s γ)) = 0)
    (hsep_ne : ∀ γ ∈ Γ_k, atJet (separant (separant^[k] f)) (extend (s γ)) ≠ 0)
    (hnot_inv : ∀ γ ∈ Γ_k, ∀ W ∈ (intersectionIdeal (separant^[k] f) Q₁).minimalPrimesFinset,
      W ≤ markIdeal (extend (s γ)) → ¬ Invariant (separant^[k] f) W) :
    let bk := max 1 (b1 - k)
    let jk := max 3 (j1 - 3 * k)
    let tk := t1 - k
    let pbk := max bk jk
    let bfk := max pbk (max (jk + 1) 5)
    let jfk := max jk 4
    let c0k : BJHCap := (bfk, jfk, 0)
    let c1 : BJHCap := (q₁.b, q₁.j, 0)
    let c2k : BJHCap := (max bfk (jfk + 1), jfk + 1, 1)
    let c3pk : BJHCap := (max (bfk - 1) 4, max (jfk - 2) 4, 0)
    let c4bk : BJHCap := bjhLiftedCap ⟨pbk, jk, tk⟩ 133437
    Γ_k.card ≤ bvpTerm c0k c1 c2k c1 c4bk 1 + bvpTerm c0k c1 c2k c3pk c4bk 1 := by
  classical
  dsimp only
  let g := separant^[k] f
  have hgt : 1 ≤ (shape g).t := by
    have := shape_iter_separant_t_eq hf_box.2.2 ht_lt k hk_lt; dsimp only [g]; omega
  have hg0 : g ≠ 0 := fun h0 => by rw [h0] at hgt; simp [shape] at hgt
  let bk := max 1 (b1 - k); let jk := max 3 (j1 - 3 * k); let tk := t1 - k
  let pbk := max bk jk
  let p_g : Shape := ⟨pbk, jk, tk⟩
  have hp_g : K1_13_7_1.Chamber p_g := ⟨by dsimp only [p_g, pbk, bk, jk]; omega, by dsimp only [p_g, jk, tk]; omega⟩
  have hpt_g : 1 ≤ p_g.t := by have := hf_box.2.2; dsimp only [p_g, tk]; dsimp only at this; omega
  have hg_box : InBox (shape g) p_g := by
    have h1 := shape_iter_separant_le hf_box k
    exact ⟨h1.1.trans (by dsimp only [p_g, pbk, bk]; omega), h1.2.1.trans (by dsimp only [p_g, jk]; omega), h1.2.2⟩
  let S_keep := (intersectionIdeal g Q₁).minimalPrimesFinset.filter fun W =>
    ¬ ∃ γ ∈ Γ_k, W ≤ markIdeal (extend (s γ))
  have hm_k : Messages6977 w_msg Γ_k s := hm.mono hsub
  have hnot_keep : ∀ γ ∈ Γ_k, ∀ W ∈ S_keep, ¬ (W ≤ markIdeal (extend (s γ))) := fun γ hγ W hW hWM =>
    (Finset.mem_filter.mp hW).2 ⟨γ, hγ, hWM⟩
  exact bkk_4cut_gen_5D_bvp_swap hm_k g hg0 hp_g hpt_g hg_box hon Q₁ hQ₁ hQ₁t hndvd
    hq₁_pos hq₁_ch hQ₁_box hQ₁on hprod_lt_p S_keep hnot_keep
    (fun W hW _ hhit => by
      obtain ⟨γ₀, hγ₀, hWM₀⟩ := hhit
      refine ⟨fun hsepW => hsep_ne γ₀ hγ₀ (K1_13_6_1.mem_markIdeal.mp (hWM₀ hsepW)),
        hnot_inv γ₀ hγ₀ W hW hWM₀,
        fun γ hγ _ => hsep_ne γ hγ⟩)

/-- **Full Singular Non-Invariant Bound (`sing_ni_k_bound_77`):**
    Sums `sing_ni_k_step_77` over `k ∈ Icc 1 (t1 - 1)` against `Q₁ = f`, matching `singNiKCost`! -/
theorem sing_ni_k_bound_77 {w_msg : I → K} {Γ Γ_ni : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w_msg Γ s) (hsub : Γ_ni ⊆ Γ)
    {f : Row 4} (hf : Irreducible f) {b1 j1 t1 : ℕ}
    (hf_box : InBox (shape f) ⟨b1, j1, t1⟩) (h3t : 3 * t1 ≤ j1) (ht1 : 1 ≤ (shape f).t) (ht_lt : t1 < K1.p)
    (hprod_lt_p : max b1 j1 * max (max b1 j1) (max (j1 + 1) 5) < K1.p)
    (hon : ∀ γ ∈ Γ_ni, atJet f (extend (s γ)) = 0)
    (hcov : ∀ γ ∈ Γ_ni, ∃ k, 1 ≤ k ∧ k < (shape f).t ∧
      atJet (separant^[k] f) (extend (s γ)) = 0 ∧
      atJet (separant (separant^[k] f)) (extend (s γ)) ≠ 0 ∧
      ∀ W ∈ (intersectionIdeal (separant^[k] f) f).minimalPrimesFinset,
        W ≤ markIdeal (extend (s γ)) → ¬ Invariant (separant^[k] f) W) :
    let pb := max b1 j1
    let bf := max pb (max (j1 + 1) 5)
    let jf := max j1 4
    let c0 : BJHCap := (bf, jf, 0)
    Γ_ni.card ≤ singNiKCost b1 j1 t1 c0 := by
  classical
  dsimp only
  let pb := max b1 j1; let bf := max pb (max (j1 + 1) 5); let jf := max j1 4
  let c0 : BJHCap := (bf, jf, 0)
  rw [singNiKCost_eq_sum]
  let Γ_k (k : ℕ) : Finset K := Γ_ni.filter fun γ =>
    k < (shape f).t ∧
    atJet (separant^[k] f) (extend (s γ)) = 0 ∧
    atJet (separant (separant^[k] f)) (extend (s γ)) ≠ 0 ∧
    ∀ W ∈ (intersectionIdeal (separant^[k] f) f).minimalPrimesFinset,
      W ≤ markIdeal (extend (s γ)) → ¬ Invariant (separant^[k] f) W
  have hcov_u : Γ_ni ⊆ (Finset.Icc 1 (t1 - 1)).biUnion Γ_k := fun γ hγ => by
    obtain ⟨k, hk1, hk_lt, h1, h2, h3⟩ := hcov γ hγ
    exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk1, by have := hf_box.2.2; dsimp only at this; omega⟩,
      Finset.mem_filter.mpr ⟨hγ, hk_lt, h1, h2, h3⟩⟩
  refine ((Finset.card_le_card hcov_u).trans Finset.card_biUnion_le).trans (Finset.sum_le_sum fun k hk => ?_)
  have hk1 := (Finset.mem_Icc.mp hk).1
  by_cases hk_lt : k < (shape f).t
  · have hndvd : ¬ f ∣ separant^[k] f := by
      intro ⟨R, hR⟩
      have hgt : 1 ≤ (shape (separant^[k] f)).t := by
        have := shape_iter_separant_t_eq hf_box.2.2 ht_lt k hk_lt; omega
      have hg0 : separant^[k] f ≠ 0 := fun h0 => by rw [h0] at hgt; simp [shape] at hgt
      have hR0 : R ≠ 0 := fun h0 => hg0 (by rw [hR, h0, mul_zero])
      have hdm := MvPolynomial.degreeOf_mul_eq (n := (3 : Fin 4)) hf.ne_zero hR0
      rw [← hR] at hdm
      have ht_eq := shape_iter_separant_t_eq hf_box.2.2 ht_lt k hk_lt
      change (shape (separant^[k] f)).t = (shape f).t + R.degreeOf 3 at hdm
      omega
    have hq_box : InBox (shape f) ⟨bf, jf, t1⟩ := ⟨hf_box.1.trans (by dsimp only [bf, pb]; omega),
      hf_box.2.1.trans (by dsimp only [jf]; omega), hf_box.2.2⟩
    have hprod_k : max (max 1 (b1 - k)) (max 3 (j1 - 3 * k)) * bf < K1.p := by
      have hle : max (max 1 (b1 - k)) (max 3 (j1 - 3 * k)) ≤ pb := by
        have hj3 : 3 ≤ j1 := by
          have h3 := Koala6978.Jet4.Subcase2bSound.shape4_three_t_le_j (toGen f)
          have ht_eq : (shape4 (toGen f)).t = (shape f).t := MvPolynomial.degreeOf_map_of_injective (IsFractionRing.injective (Polynomial Geom) GenericField) f 3
          have hj_eq : (shape4 (toGen f)).j = (shape f).j := by
            have hsupp : (toGen f).support = f.support :=
              MvPolynomial.support_map_of_injective _ (IsFractionRing.injective (Polynomial Geom) GenericField)
            simp only [shape4, shape, MvPolynomial.weightedTotalDegree, K1_13.indexDegree, hsupp]
            refine Finset.sup_congr rfl fun m _ => ?_
            change (Finsupp.weight (fun i : Fin 4 => i.val) m : ℕ) = m.sum (fun i c => i.val * c)
            rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Finsupp.sum_fintype _ _ (fun _ => by simp)]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [smul_eq_mul, mul_comm]
          have hjb := hf_box.2.1; dsimp only at hjb; omega
        dsimp only [pb]; omega
      exact (Nat.mul_le_mul_right bf hle).trans_lt hprod_lt_p
    exact sing_ni_k_step_77 hm ((Finset.filter_subset _ _).trans hsub) hf_box h3t ht_lt hk1 hk_lt
      f hf ht1 hndvd (q₁ := ⟨bf, jf, t1⟩) ⟨by dsimp only [bf]; omega, by dsimp only [jf]; omega⟩
      (by dsimp only [bf, jf, pb]; omega) hq_box hprod_k
      (fun γ hγ => hon γ (Finset.mem_filter.mp hγ).1)
      (fun γ hγ => (Finset.mem_filter.mp hγ).2.2.1)
      (fun γ hγ => (Finset.mem_filter.mp hγ).2.2.2.1)
      (fun γ hγ => (Finset.mem_filter.mp hγ).2.2.2.2)
  · have hemp : Γ_k k = ∅ := Finset.eq_empty_of_forall_notMem fun γ hγ => hk_lt (Finset.mem_filter.mp hγ).2.1
    rw [hemp, Finset.card_empty]; exact Nat.zero_le _

/-- Existential-cover single-`k` singular non-invariant mark bound via `bkk_4cut_gen_5D_bvp_swap_cov`. -/
theorem sing_ni_k_step_77_cov {w_msg : I → K} {Γ Γ_k : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w_msg Γ s) (hsub : Γ_k ⊆ Γ)
    {f : Row 4} {b1 j1 t1 : ℕ}
    (hf_box : InBox (shape f) ⟨b1, j1, t1⟩) (h3t : 3 * t1 ≤ j1) (ht_lt : t1 < K1.p)
    {k : ℕ} (hk1 : 1 ≤ k) (hk_lt : k < (shape f).t)
    (Q₁ : Row 4) (hQ₁ : Irreducible Q₁) (hQ₁t : 0 < (shape Q₁).t) (hndvd : ¬ Q₁ ∣ separant^[k] f)
    {q₁ : Shape} (hq₁_pos : 1 ≤ q₁.b ∧ 1 ≤ q₁.j) (hq₁_ch : q₁.j ≤ q₁.b) (hQ₁_box : InBox (shape Q₁) q₁)
    (hprod_lt_p : max (max 1 (b1 - k)) (max 3 (j1 - 3 * k)) * q₁.b < K1.p)
    (hQ₁on : ∀ γ ∈ Γ_k, atJet Q₁ (extend (s γ)) = 0)
    (hon : ∀ γ ∈ Γ_k, atJet (separant^[k] f) (extend (s γ)) = 0)
    (hsep_ne : ∀ γ ∈ Γ_k, atJet (separant (separant^[k] f)) (extend (s γ)) ≠ 0)
    (hcov_ni : ∀ γ ∈ Γ_k, ∃ W ∈ (intersectionIdeal (separant^[k] f) Q₁).minimalPrimesFinset,
      W ≤ markIdeal (extend (s γ)) ∧ ¬ Invariant (separant^[k] f) W) :
    let bk := max 1 (b1 - k)
    let jk := max 3 (j1 - 3 * k)
    let tk := t1 - k
    let pbk := max bk jk
    let bfk := max pbk (max (jk + 1) 5)
    let jfk := max jk 4
    let c0k : BJHCap := (bfk, jfk, 0)
    let c1 : BJHCap := (q₁.b, q₁.j, 0)
    let c2k : BJHCap := (max bfk (jfk + 1), jfk + 1, 1)
    let c3pk : BJHCap := (max (bfk - 1) 4, max (jfk - 2) 4, 0)
    let c4bk : BJHCap := bjhLiftedCap ⟨pbk, jk, tk⟩ 133437
    Γ_k.card ≤ bvpTerm c0k c1 c2k c1 c4bk 1 + bvpTerm c0k c1 c2k c3pk c4bk 1 := by
  classical
  dsimp only
  let g := separant^[k] f
  have hgt : 1 ≤ (shape g).t := by
    have := shape_iter_separant_t_eq hf_box.2.2 ht_lt k hk_lt; dsimp only [g]; omega
  have hg0 : g ≠ 0 := fun h0 => by rw [h0] at hgt; simp [shape] at hgt
  let bk := max 1 (b1 - k); let jk := max 3 (j1 - 3 * k); let tk := t1 - k
  let pbk := max bk jk
  let p_g : Shape := ⟨pbk, jk, tk⟩
  have hp_g : K1_13_7_1.Chamber p_g := ⟨by dsimp only [p_g, pbk, bk, jk]; omega, by dsimp only [p_g, jk, tk]; omega⟩
  have hpt_g : 1 ≤ p_g.t := by have := hf_box.2.2; dsimp only [p_g, tk]; dsimp only at this; omega
  have hg_box : InBox (shape g) p_g := by
    have h1 := shape_iter_separant_le hf_box k
    exact ⟨h1.1.trans (by dsimp only [p_g, pbk, bk]; omega), h1.2.1.trans (by dsimp only [p_g, jk]; omega), h1.2.2⟩
  let S_keep := (intersectionIdeal g Q₁).minimalPrimesFinset.filter fun W => Invariant g W
  have hm_k : Messages6977 w_msg Γ_k s := hm.mono hsub
  exact Koala6978.Jet4.Subcase2b5D.bkk_4cut_gen_5D_bvp_swap_cov hm_k g hg0 hp_g hpt_g hg_box hon Q₁ hQ₁ hQ₁t hndvd
    hq₁_pos hq₁_ch hQ₁_box hQ₁on hprod_lt_p (w_min := 1) le_rfl S_keep
    (fun ZP hZ _ _ => by
      have hcomm : intersectionIdeal g Q₁ = intersectionIdeal Q₁ g := by
        unfold intersectionIdeal; congr 1; ext x; simp [or_comm]
      have hmin : (intersectionIdeal Q₁ g).IsMinimalPrime ZP := hcomm ▸ Ideal.mem_minimalPrimesFinset.mp hZ
      have h1 := ((Koala6978.Jet4.Descent.cutCycle_bounds_77 hQ₁ hQ₁t hndvd).1 ZP hmin).2.1
      simpa only [Nat.cast_one, hcomm] using h1)
    (fun γ hγ => by
      obtain ⟨W, hWm, hWM, hni⟩ := hcov_ni γ hγ
      exact ⟨W, hWm, fun hs => hni (Finset.mem_filter.mp hs).2, hWM⟩)
    (fun W hW hnot hhit => by
      obtain ⟨γ₀, hγ₀, hWM₀⟩ := hhit
      refine ⟨fun hsepW => hsep_ne γ₀ hγ₀ (K1_13_6_1.mem_markIdeal.mp (hWM₀ hsepW)),
        fun hinv => hnot (Finset.mem_filter.mpr ⟨hW, hinv⟩),
        fun γ hγ _ => hsep_ne γ hγ⟩)

/-- **Existential-Cover Full Singular Non-Invariant Bound (`sing_ni_k_bound_77_cov`):**
    Sums `sing_ni_k_step_77_cov` over `k ∈ Icc 1 (t1 - 1)` against `Q₁ = f`, matching `singNiKCost`! -/
theorem sing_ni_k_bound_77_cov {w_msg : I → K} {Γ Γ_ni : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w_msg Γ s) (hsub : Γ_ni ⊆ Γ)
    {f : Row 4} (hf : Irreducible f) {b1 j1 t1 : ℕ}
    (hf_box : InBox (shape f) ⟨b1, j1, t1⟩) (h3t : 3 * t1 ≤ j1) (ht1 : 1 ≤ (shape f).t) (ht_lt : t1 < K1.p)
    (hprod_lt_p : max b1 j1 * max (max b1 j1) (max (j1 + 1) 5) < K1.p)
    (hon : ∀ γ ∈ Γ_ni, atJet f (extend (s γ)) = 0)
    (hcov : ∀ γ ∈ Γ_ni, ∃ k, 1 ≤ k ∧ k < (shape f).t ∧
      atJet (separant^[k] f) (extend (s γ)) = 0 ∧
      atJet (separant (separant^[k] f)) (extend (s γ)) ≠ 0 ∧
      ∃ W ∈ (intersectionIdeal (separant^[k] f) f).minimalPrimesFinset,
        W ≤ markIdeal (extend (s γ)) ∧ ¬ Invariant (separant^[k] f) W) :
    let pb := max b1 j1
    let bf := max pb (max (j1 + 1) 5)
    let jf := max j1 4
    let c0 : BJHCap := (bf, jf, 0)
    Γ_ni.card ≤ singNiKCost b1 j1 t1 c0 := by
  classical
  dsimp only
  let pb := max b1 j1; let bf := max pb (max (j1 + 1) 5); let jf := max j1 4
  let c0 : BJHCap := (bf, jf, 0)
  rw [singNiKCost_eq_sum]
  let Γ_k (k : ℕ) : Finset K := Γ_ni.filter fun γ =>
    k < (shape f).t ∧
    atJet (separant^[k] f) (extend (s γ)) = 0 ∧
    atJet (separant (separant^[k] f)) (extend (s γ)) ≠ 0 ∧
    ∃ W ∈ (intersectionIdeal (separant^[k] f) f).minimalPrimesFinset,
      W ≤ markIdeal (extend (s γ)) ∧ ¬ Invariant (separant^[k] f) W
  have hcov_u : Γ_ni ⊆ (Finset.Icc 1 (t1 - 1)).biUnion Γ_k := fun γ hγ => by
    obtain ⟨k, hk1, hk_lt, h1, h2, h3⟩ := hcov γ hγ
    exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk1, by have := hf_box.2.2; dsimp only at this; omega⟩,
      Finset.mem_filter.mpr ⟨hγ, hk_lt, h1, h2, h3⟩⟩
  refine ((Finset.card_le_card hcov_u).trans Finset.card_biUnion_le).trans (Finset.sum_le_sum fun k hk => ?_)
  have hk1 := (Finset.mem_Icc.mp hk).1
  by_cases hk_lt : k < (shape f).t
  · have hndvd : ¬ f ∣ separant^[k] f := by
      intro ⟨R, hR⟩
      have hgt : 1 ≤ (shape (separant^[k] f)).t := by
        have := shape_iter_separant_t_eq hf_box.2.2 ht_lt k hk_lt; omega
      have hg0 : separant^[k] f ≠ 0 := fun h0 => by rw [h0] at hgt; simp [shape] at hgt
      have hR0 : R ≠ 0 := fun h0 => hg0 (by rw [hR, h0, mul_zero])
      have hdm := MvPolynomial.degreeOf_mul_eq (n := (3 : Fin 4)) hf.ne_zero hR0
      rw [← hR] at hdm
      have ht_eq := shape_iter_separant_t_eq hf_box.2.2 ht_lt k hk_lt
      change (shape (separant^[k] f)).t = (shape f).t + R.degreeOf 3 at hdm
      omega
    have hq_box : InBox (shape f) ⟨bf, jf, t1⟩ := ⟨hf_box.1.trans (by dsimp only [bf, pb]; omega),
      hf_box.2.1.trans (by dsimp only [jf]; omega), hf_box.2.2⟩
    have hprod_k : max (max 1 (b1 - k)) (max 3 (j1 - 3 * k)) * bf < K1.p := by
      have hle : max (max 1 (b1 - k)) (max 3 (j1 - 3 * k)) ≤ pb := by
        have hj3 : 3 ≤ j1 := by
          have h3 := Koala6978.Jet4.Subcase2bSound.shape4_three_t_le_j (toGen f)
          have ht_eq : (shape4 (toGen f)).t = (shape f).t := MvPolynomial.degreeOf_map_of_injective (IsFractionRing.injective (Polynomial Geom) GenericField) f 3
          have hj_eq : (shape4 (toGen f)).j = (shape f).j := by
            have hsupp : (toGen f).support = f.support :=
              MvPolynomial.support_map_of_injective _ (IsFractionRing.injective (Polynomial Geom) GenericField)
            simp only [shape4, shape, MvPolynomial.weightedTotalDegree, K1_13.indexDegree, hsupp]
            refine Finset.sup_congr rfl fun m _ => ?_
            change (Finsupp.weight (fun i : Fin 4 => i.val) m : ℕ) = m.sum (fun i c => i.val * c)
            rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Finsupp.sum_fintype _ _ (fun _ => by simp)]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [smul_eq_mul, mul_comm]
          have hjb := hf_box.2.1; dsimp only at hjb; omega
        dsimp only [pb]; omega
      exact (Nat.mul_le_mul_right bf hle).trans_lt hprod_lt_p
    exact sing_ni_k_step_77_cov hm ((Finset.filter_subset _ _).trans hsub) hf_box h3t ht_lt hk1 hk_lt
      f hf ht1 hndvd (q₁ := ⟨bf, jf, t1⟩) ⟨by dsimp only [bf]; omega, by dsimp only [jf]; omega⟩
      (by dsimp only [bf, jf, pb]; omega) hq_box hprod_k
      (fun γ hγ => hon γ (Finset.mem_filter.mp hγ).1)
      (fun γ hγ => (Finset.mem_filter.mp hγ).2.2.1)
      (fun γ hγ => (Finset.mem_filter.mp hγ).2.2.2.1)
      (fun γ hγ => (Finset.mem_filter.mp hγ).2.2.2.2)
  · have hemp : Γ_k k = ∅ := Finset.eq_empty_of_forall_notMem fun γ hγ => hk_lt (Finset.mem_filter.mp hγ).2.1
    rw [hemp, Finset.card_empty]; exact Nat.zero_le _

/-! ### Section 7: Zero-`TrueWeightLE F` Universal `10B` Integration & Continued-Marks Engine -/

private theorem one_le_affineDegree_of_dim_one (P : K1_13_6_3.JetIdeal) (hP : P ≠ ⊤)
    (hd : K1_13_6_3.dimension P = 1) : (1 : ℚ) ≤ MvPolynomial.affineDegree P := by
  let H := MvPolynomial.affineHilbertPolynomial P
  change H.natDegree = 1 at hd
  have he (x : ℚ) : H.eval x = H.coeff 0 + H.coeff 1 * x := by
    rw [Polynomial.eval_eq_sum_range, hd]; norm_num [Finset.sum_range_succ]
  obtain ⟨n, hn⟩ := MvPolynomial.exists_eval_affineHilbertPolynomial P
  have h (j : ℕ) : H.eval ((n + j : ℕ) : ℚ) = MvPolynomial.affineHilbertFunction P (n + j) :=
    hn _ (Nat.le_add_right ..)
  have hdiff : H.coeff 1 = (MvPolynomial.affineHilbertFunction P (n + 1) : ℚ) -
      (MvPolynomial.affineHilbertFunction P (n + 0) : ℚ) := by
    rw [← h 0, ← h 1, he, he]; push_cast; ring
  have hdeg : MvPolynomial.affineDegree P = H.coeff 1 := by
    change (H.natDegree.factorial : ℚ) * H.leadingCoeff = H.coeff 1
    rw [Polynomial.leadingCoeff, hd]; norm_num
  let z : ℤ := (MvPolynomial.affineHilbertFunction P (n + 1) : ℤ) -
    (MvPolynomial.affineHilbertFunction P (n + 0) : ℤ)
  have hz : (z : ℚ) = MvPolynomial.affineDegree P := by
    rw [hdeg, hdiff]; push_cast [z]; rfl
  have hp : (0 : ℤ) < z := by
    have hpos : (0 : ℚ) < (z : ℚ) := by rw [hz]; exact MvPolynomial.affineDegree_pos hP
    exact_mod_cast hpos
  rw [← hz]; exact_mod_cast (show (1 : ℤ) ≤ z by omega)

private theorem one_le_affineDegree_of_dim_two (P : K1_13_6_3.JetIdeal) (hP : P ≠ ⊤)
    (hd : K1_13_6_3.dimension P = 2) : (1 : ℚ) ≤ MvPolynomial.affineDegree P := by
  let H := MvPolynomial.affineHilbertPolynomial P
  change H.natDegree = 2 at hd
  have he (x : ℚ) : H.eval x = H.coeff 0 + H.coeff 1 * x + H.coeff 2 * x ^ 2 := by
    rw [Polynomial.eval_eq_sum_range, hd]; norm_num [Finset.sum_range_succ]
  obtain ⟨n, hn⟩ := MvPolynomial.exists_eval_affineHilbertPolynomial P
  have h (j : ℕ) : H.eval ((n + j : ℕ) : ℚ) = MvPolynomial.affineHilbertFunction P (n + j) :=
    hn _ (Nat.le_add_right ..)
  have hdiff : 2 * H.coeff 2 = (MvPolynomial.affineHilbertFunction P (n + 2) : ℚ) -
      2 * (MvPolynomial.affineHilbertFunction P (n + 1) : ℚ) +
      (MvPolynomial.affineHilbertFunction P (n + 0) : ℚ) := by
    rw [← h 0, ← h 1, ← h 2, he, he, he]; push_cast; ring
  have hdeg : MvPolynomial.affineDegree P = 2 * H.coeff 2 := by
    change (H.natDegree.factorial : ℚ) * H.leadingCoeff = 2 * H.coeff 2
    rw [Polynomial.leadingCoeff, hd]; norm_num
  let z : ℤ := (MvPolynomial.affineHilbertFunction P (n + 2) : ℤ) -
    2 * (MvPolynomial.affineHilbertFunction P (n + 1) : ℤ) +
    (MvPolynomial.affineHilbertFunction P (n + 0) : ℤ)
  have hz : (z : ℚ) = MvPolynomial.affineDegree P := by
    rw [hdeg, hdiff]; push_cast [z]; rfl
  have hp : (0 : ℤ) < z := by
    have hpos : (0 : ℚ) < (z : ℚ) := by rw [hz]; exact MvPolynomial.affineDegree_pos hP
    exact_mod_cast hpos
  rw [← hz]; exact_mod_cast (show (1 : ℤ) ≤ z by omega)

/-- `TrueWeightLE` preservation under `lowerFlow` (`weight` drops by `1` on every term!). -/
theorem trueWeight_lowerFlow {q : Row 3} {D : ℕ} (hTW : K1_13.TrueWeightLE (liftLower q) D) :
    K1_13.TrueWeightLE (lowerFlow q) D := by
  let P := liftLower q
  have hCD : K1_13.TrueWeightLE (K1_13_6.coefficientDerivative P) D := by
    intro u hu
    have hcoeff : (K1_13_6.coefficientDerivative P).coeff u = (P.coeff u).derivative := by
      unfold K1_13_6.coefficientDerivative; rw [MvPolynomial.coeff_sum]
      by_cases hup : u ∈ P.support
      · rw [Finset.sum_eq_single u]
        · simp
        · intro b _ hbu; rw [MvPolynomial.coeff_monomial, if_neg hbu]
        · intro h; exact (h hup).elim
      · rw [Finset.sum_eq_zero fun b hb => by rw [MvPolynomial.coeff_monomial, if_neg (fun (h : b = u) => hup (h ▸ hb))],
          MvPolynomial.notMem_support_iff.mp hup, Polynomial.derivative_zero]
    have hmemP : u ∈ P.support := by
      rw [MvPolynomial.mem_support_iff] at hu ⊢; rw [hcoeff] at hu
      intro h0; exact hu (by rw [h0, Polynomial.derivative_zero])
    have hle := hTW u hmemP
    rw [hcoeff]
    have hd : (P.coeff u).derivative.natDegree ≤ (P.coeff u).natDegree :=
      (Polynomial.natDegree_derivative_le _).trans (Nat.sub_le _ _)
    exact (Nat.add_le_add_right hd _).trans hle
  have hterm (i : Fin 3) : K1_13.TrueWeightLE
      (MvPolynomial.C (Polynomial.C ((i.val + 1 : ℕ) : Geom)) * MvPolynomial.X i.succ *
        MvPolynomial.pderiv i.castSucc P) D := by
    intro u hu
    have hne := MvPolynomial.mem_support_iff.mp hu
    have hsi : i.succ ∈ u.support := by
      by_contra hnot
      apply hne
      rw [mul_assoc, MvPolynomial.coeff_C_mul, mul_comm (MvPolynomial.X i.succ),
        MvPolynomial.coeff_mul_X', if_neg hnot, mul_zero]
    have hsi_le : Finsupp.single i.succ 1 ≤ u := by
      intro j; by_cases hj : j = i.succ
      · subst hj; rw [Finsupp.single_eq_same]; exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hsi)
      · rw [Finsupp.single_eq_of_ne hj]; exact Nat.zero_le _
    let v := u - Finsupp.single i.succ 1
    have hv_add : v + Finsupp.single i.succ 1 = u := tsub_add_cancel_of_le hsi_le
    have hcoeff : (MvPolynomial.C (Polynomial.C ((i.val + 1 : ℕ) : Geom)) * MvPolynomial.X i.succ *
        MvPolynomial.pderiv i.castSucc P).coeff u =
        Polynomial.C ((i.val + 1 : ℕ) : Geom) *
          (P.coeff (v + Finsupp.single i.castSucc 1) * ((v i.castSucc + 1 : ℕ) : Polynomial Geom)) := by
      rw [mul_assoc, MvPolynomial.coeff_C_mul, mul_comm (MvPolynomial.X i.succ),
        MvPolynomial.coeff_mul_X', if_pos hsi, MvPolynomial.coeff_pderiv]; simp [v]
    have hmemP : v + Finsupp.single i.castSucc 1 ∈ P.support := by
      rw [MvPolynomial.mem_support_iff] at hu ⊢; rw [hcoeff] at hu
      intro h0; exact hu (by rw [h0, zero_mul, mul_zero])
    have hle := hTW (v + Finsupp.single i.castSucc 1) hmemP
    have hdeg : ((MvPolynomial.C (Polynomial.C ((i.val + 1 : ℕ) : Geom)) * MvPolynomial.X i.succ *
        MvPolynomial.pderiv i.castSucc P).coeff u).natDegree ≤
        (P.coeff (v + Finsupp.single i.castSucc 1)).natDegree := by
      rw [hcoeff]
      calc (Polynomial.C ((i.val + 1 : ℕ) : Geom) *
            (P.coeff (v + Finsupp.single i.castSucc 1) * ((v i.castSucc + 1 : ℕ) : Polynomial Geom))).natDegree
          ≤ (Polynomial.C ((i.val + 1 : ℕ) : Geom)).natDegree +
            ((P.coeff (v + Finsupp.single i.castSucc 1)).natDegree +
              (((v i.castSucc + 1 : ℕ) : Polynomial Geom)).natDegree) :=
            Polynomial.natDegree_mul_le.trans (Nat.add_le_add_left Polynomial.natDegree_mul_le _)
        _ ≤ 0 + ((P.coeff (v + Finsupp.single i.castSucc 1)).natDegree + 0) := by
            gcongr
            · rw [Polynomial.natDegree_C]
            · rw [← Polynomial.C_eq_natCast]; rw [Polynomial.natDegree_C]
        _ = _ := by omega
    have hsum : u.sum (fun j a => (133671 - j.val) * a) ≤
        (v + Finsupp.single i.castSucc 1).sum (fun j a => (133671 - j.val) * a) := by
      rw [← hv_add, Finsupp.sum_add_index' (fun _ => Nat.mul_zero _) (fun _ _ _ => Nat.mul_add _ _ _),
        Finsupp.sum_add_index' (fun _ => Nat.mul_zero _) (fun _ _ _ => Nat.mul_add _ _ _),
        Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
      have hi : i.val < 3 := i.isLt
      simp only [Fin.val_succ, Fin.val_castSucc]; omega
    exact (Nat.add_le_add hdeg hsum).trans hle
  have hadd_tw {A B : Row 4} (hA : K1_13.TrueWeightLE A D) (hB : K1_13.TrueWeightLE B D) :
      K1_13.TrueWeightLE (A + B) D := fun u hu => by
    have hd : ((A + B).coeff u).natDegree ≤ max (A.coeff u).natDegree (B.coeff u).natDegree := by
      rw [MvPolynomial.coeff_add]; exact Polynomial.natDegree_add_le _ _
    rcases Finset.mem_union.mp (MvPolynomial.support_add hu) with h1 | h2
    · by_cases h2' : u ∈ B.support
      · have := hA u h1; have := hB u h2'; omega
      · rw [MvPolynomial.notMem_support_iff.mp h2', Polynomial.natDegree_zero] at hd
        have := hA u h1; omega
    · by_cases h1' : u ∈ A.support
      · have := hA u h1'; have := hB u h2; omega
      · rw [MvPolynomial.notMem_support_iff.mp h1', Polynomial.natDegree_zero] at hd
        have := hB u h2; omega
  have hsum_tw : K1_13.TrueWeightLE (∑ i : Fin 3, MvPolynomial.C (Polynomial.C ((i.val + 1 : ℕ) : Geom)) *
      MvPolynomial.X i.succ * MvPolynomial.pderiv i.castSucc P) D := by
    rw [Fin.sum_univ_three]
    exact hadd_tw (hadd_tw (hterm 0) (hterm 1)) (hterm 2)
  exact hadd_tw hCD hsum_tw

/-- **Universal `2B` `TrueWeightLE` Witness on Any `F`-Invariant Prime (`exists_tw_witness_of_inv`):**
    Given ANY `F`-invariant prime `P` (`toGeneric F ∈ P`, `toGeneric (separant F) ∉ P`) containing an
    irreducible `q_a` with `TrueWeightLE q_a 2000000000`, EITHER `P` hits `≤ 1` mark in `Γ`, OR there
    exists `H : Row 4` with `TrueWeightLE H 2000000000`, `toGeneric H ∈ P`, `toGeneric (separant H) ∉ P`!
    Requires ZERO `TrueWeightLE F`! -/
theorem exists_tw_witness_of_inv {w_msg : I → K} {Γ : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w_msg Γ s)
    {F q_a : Row 4} {b_a j_a t_a : ℕ}
    (hqa_irr : Irreducible q_a) (hqa_box : InBox (shape q_a) ⟨b_a, j_a, t_a⟩)
    (hqa_t : 1 ≤ (shape q_a).t) (hqa_tlt : t_a < K1.p) (hqa_jlt : j_a < K1.p)
    (hqa_j4 : ¬ (j_a = 3 ∧ t_a = 1))
    (hqa_tw : K1_13.TrueWeightLE q_a 2000000000)
    (P : Ideal GeoJets) (hPp : P.IsPrime)
    (hhit : ∃ γ₀ ∈ Γ, P ≤ markIdeal (extend (s γ₀)))
    (hqaP : toGeneric q_a ∈ P)
    (hFP : toGeneric F ∈ P) (hsepFP : toGeneric (separant F) ∉ P) (hinvP : Invariant F P) :
    (∃ γ₀ ∈ Γ, ∀ γ ∈ Γ, P ≤ markIdeal (extend (s γ)) → γ = γ₀) ∨
    (∃ H : Row 4, K1_13.TrueWeightLE H 2000000000 ∧ toGeneric H ∈ P ∧ toGeneric (separant H) ∉ P) := by
  by_cases hsep_qa : toGeneric (separant q_a) ∈ P
  · rcases sing_prime_dichotomy hm hqa_irr hqa_box hqa_t hqa_tlt hqa_jlt hqa_j4 P hPp hhit hqaP hsep_qa with
      huniq | ⟨_, k, _, _, hskP, hsk1_not⟩ | ⟨_, q_C, _, _, hqCP, hsep_lf_not, htw_qC⟩
    · exact Or.inl huniq
    · exact Or.inr ⟨separant^[k] q_a, trueWeight_iter_separant hqa_tw k, hskP, hsk1_not⟩
    · right; refine ⟨lowerFlow q_C, trueWeight_lowerFlow (htw_qC 2000000000 hqa_tw), ?_, hsep_lf_not⟩
      have hfn := hinvP (liftLower q_C) hqCP
      have hsep_lift : separant (liftLower q_C) = 0 := by
        unfold separant; rw [MvPolynomial.pderiv_eq_zero_of_notMem_vars]
        intro hv; obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (MvPolynomial.vars_rename _ _ hv)
        exact Fin.castSucc_ne_last i hi
      have hfn_eq : K1_13_6.flowNumerator F (liftLower q_C) = separant F * lowerFlow q_C := by
        unfold K1_13_6.flowNumerator; rw [hsep_lift, mul_zero, sub_zero]; rfl
      rw [hfn_eq] at hfn
      have hfn' : toGeneric (separant F) * toGeneric (lowerFlow q_C) ∈ P := by
        unfold toGeneric at hfn ⊢; rwa [map_mul] at hfn
      exact (hPp.mem_or_mem hfn').resolve_left hsepFP
  · exact Or.inr ⟨q_a, hqa_tw, hqaP, hsep_qa⟩

/-! ### Section 6.5: Symbolic-Power-3 (`TrueWeightLE ≤ 5,000,000,000 < 3p`) Trajectory Vanishing & Integration -/

private theorem natCast_ne_zero_sym3 {F : Type} [Field F] [Algebra Geom F]
    {n : ℕ} (hn : 0 < n) (hp : n < K1.p) : (n : F) ≠ 0 := by
  intro h
  have hf := K1_13_6_3_2.factorial_ne_zero (algebraMap Geom F) hp
  cases n with
  | zero => omega
  | succ n => exact hf (by rw [Nat.factorial_succ, Nat.cast_mul, h, zero_mul])

private def horizontal_sym3 {F : Type} [Field F] [Algebra Geom F]
    (D : Derivation Geom F F) : Subsemiring (Polynomial F) where
  carrier := {P | ∀ n, D (P.coeff n) = P.derivative.coeff n}
  zero_mem' n := by simp
  one_mem' n := by
    rw [Polynomial.derivative_one, Polynomial.coeff_zero, Polynomial.coeff_one]
    split_ifs <;> simp
  add_mem' {P Q} hP hQ n := by
    simp only [Polynomial.coeff_add, map_add, hP n, hQ n]
  mul_mem' {P Q} hP hQ n := by
    have hMul (a b : F) : D (a * b) = a * D b + D a * b := by
      rw [D.leibniz, smul_eq_mul, smul_eq_mul, mul_comm b (D a)]
    change D ((P * Q).coeff n) = (P * Q).derivative.coeff n
    simp only [Polynomial.coeff_mul, map_sum, hMul, hP _, hQ _, Polynomial.derivative_mul,
      Polynomial.coeff_add, Finset.sum_add_distrib]
    abel

private theorem hasse_comm_sym3 {F : Type} [Field F] (i j : ℕ) (P : Polynomial F) :
    Polynomial.hasseDeriv i (Polynomial.hasseDeriv j P) =
      Polynomial.hasseDeriv j (Polynomial.hasseDeriv i P) := by
  have hi := LinearMap.congr_fun (Polynomial.hasseDeriv_comp (R := F) i j) P
  have hj := LinearMap.congr_fun (Polynomial.hasseDeriv_comp (R := F) j i) P
  simp only [LinearMap.comp_apply, LinearMap.smul_apply] at hi hj
  rw [hi, hj, Nat.add_comm j i, Nat.choose_symm_add (a := i) (b := j)]

private theorem hasse_horizontal_sym3 {F : Type} [Field F] [Algebra Geom F]
    (D : Derivation Geom F F) {P : Polynomial F} (hP : P ∈ horizontal_sym3 D) (i : ℕ) :
    Polynomial.hasseDeriv i P ∈ horizontal_sym3 D := by
  intro n
  rw [← Polynomial.hasseDeriv_one', hasse_comm_sym3 1 i, Polynomial.hasseDeriv_one',
    Polynomial.hasseDeriv_coeff, Polynomial.hasseDeriv_coeff, D.leibniz, D.map_natCast,
    smul_eq_mul, smul_eq_mul, mul_zero, add_zero, hP (n + i)]

private theorem shifted_coefficients_sym3 {F : Type} [Field F] [Algebra Geom F]
    (D : Derivation Geom F F) (x : F) (hx : D x = 1) (b : Polynomial Geom) :
    Polynomial.taylor x (b.map (algebraMap Geom F)) ∈ horizontal_sym3 D := by
  have hX : ((Polynomial.X : Polynomial F) + Polynomial.C x) ∈ horizontal_sym3 D := by
    intro n
    simp only [Polynomial.coeff_add, Polynomial.derivative_X_add_C, Polynomial.coeff_X,
      Polynomial.coeff_C, Polynomial.coeff_one]
    split_ifs <;> simp_all
  induction b using Polynomial.induction_on' with
  | add a b ha hb =>
    simpa only [Polynomial.map_add, map_add] using (horizontal_sym3 D).add_mem ha hb
  | monomial n a =>
    rw [Polynomial.map_monomial, Polynomial.taylor_monomial]
    refine (horizontal_sym3 D).mul_mem (fun j => ?_) ((horizontal_sym3 D).pow_mem hX n)
    simp only [Polynomial.coeff_C, Polynomial.derivative_C, Polynomial.coeff_zero]
    split_ifs <;> simp

private theorem divided_step_sym3 {F : Type} [Field F] [Algebra Geom F]
    (D : Derivation Geom F F) (y : F) (n : ℕ) (hn : n + 1 < K1.p) :
    D (K1_13_6_3_2.dividedIterate D y n) = K1_13_6_3_2.dividedIterate D y (n + 1) * ((n : F) + 1) := by
  have hf : (n.factorial : F) ≠ 0 :=
    K1_13_6_3_2.factorial_ne_zero (algebraMap Geom F) (Nat.lt_of_succ_lt hn)
  have hs : (n : F) + 1 ≠ 0 := by
    rw [← Nat.cast_succ]; exact natCast_ne_zero_sym3 (Nat.succ_pos _) hn
  simp only [K1_13_6_3_2.dividedIterate]
  rw [D.leibniz_div_const _ _ (D.map_natCast _), smul_eq_mul, Function.iterate_succ_apply',
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  field_simp [hf, hs]

private theorem coeff_centered_sym3 {F : Type} [Field F] [Algebra Geom F]
    (D : Derivation Geom F F) {L : ℕ} (hL : 0 < L) (x y : F) (n : ℕ) :
    (Polynomial.taylor x (K1_13_6_3_2.fromTaylor (M := L) x (fun j => K1_13_6_3_2.dividedIterate D y j.val))).coeff n =
      if n < L then K1_13_6_3_2.dividedIterate D y n else 0 := by
  by_cases hn : n < L
  · rw [ite_eq_left hn, Polynomial.taylor_coeff]
    exact K1_13_6_3_2.fromTaylor_hasse x (fun j : Fin L => K1_13_6_3_2.dividedIterate D y j.val) ⟨n, hn⟩
  · rw [ite_eq_right hn]
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    rw [Polynomial.natDegree_taylor]
    exact (K1_13_6_3_2.fromTaylor_degree _ _ hL).trans_le (Nat.le_of_not_lt hn)

private theorem centered_horizontal_sym3 {F : Type} [Field F] [Algebra Geom F]
    (D : Derivation Geom F F) {L : ℕ} (hL : 0 < L) (hp : L < K1.p) (x y : F)
    (hcut : ((D : F → F)^[L]) y = 0) :
    Polynomial.taylor x (K1_13_6_3_2.fromTaylor (M := L) x (fun j => K1_13_6_3_2.dividedIterate D y j.val)) ∈
      horizontal_sym3 D := by
  intro n
  rw [Polynomial.coeff_derivative, coeff_centered_sym3 D hL, coeff_centered_sym3 D hL]
  by_cases hnext : n + 1 < L
  · rw [ite_eq_left hnext, ite_eq_left (show n < L by omega)]
    exact divided_step_sym3 D y n (hnext.trans hp)
  · rw [ite_eq_right hnext, zero_mul]
    by_cases hn : n < L
    · have he : n + 1 = L := by omega
      have hz : K1_13_6_3_2.dividedIterate D y L = 0 := by
        rw [K1_13_6_3_2.dividedIterate, hcut, zero_div]
      rw [ite_eq_left hn, divided_step_sym3 D y n (by rwa [he]), he, hz, zero_mul]
    · rw [ite_eq_right hn, map_zero]

private theorem trajectory_horizontal_sym3 {F : Type} [Field F] [Algebra Geom F]
    (D : Derivation Geom F F) (x : F) (hx : D x = 1) (H : Row 4) (U : Polynomial F)
    (hU : Polynomial.taylor x U ∈ horizontal_sym3 D) :
    Polynomial.taylor x (K1_13_6_3.trajectory (algebraMap Geom F) H U) ∈ horizontal_sym3 D := by
  let t := (Polynomial.taylorAlgHom x).toRingHom
  let g := t.comp (Polynomial.mapRingHom (algebraMap Geom F))
  let a : Fin 4 → Polynomial F := fun i => Polynomial.hasseDeriv i.val (Polynomial.taylor x U)
  have ha (i : Fin 4) : t (Polynomial.hasseDeriv i.val U) = a i :=
    (Polynomial.hasseDeriv_taylor U x i.val).symm
  have ht : t (K1_13_6_3.trajectory (algebraMap Geom F) H U) = MvPolynomial.eval₂ g a H := by
    rw [K1_13_6_3.trajectory, MvPolynomial.hom_eval₂]; simp only [ha]; rfl
  change t (K1_13_6_3.trajectory (algebraMap Geom F) H U) ∈ horizontal_sym3 D
  rw [ht]
  let g' : Polynomial Geom →+* horizontal_sym3 D := g.codRestrict _ (shifted_coefficients_sym3 D x hx)
  let a' : Fin 4 → horizontal_sym3 D := fun i => ⟨a i, hasse_horizontal_sym3 D hU i.val⟩
  let P : horizontal_sym3 D := MvPolynomial.eval₂ g' a' H
  have hm : (P : Polynomial F) = MvPolynomial.eval₂ g a H :=
    MvPolynomial.hom_eval₂ H g' (horizontal_sym3 D).subtype a'
  rw [← hm]; exact P.2

private theorem trajectory_degree_sym3 {F : Type} [Field F] [Algebra Geom F]
    (H : Row 4) {B : ℕ} (hH : K1_13.TrueWeightLE H B)
    {U : Polynomial F} (hU : U.natDegree ≤ 133671) :
    (K1_13_6_3.trajectory (algebraMap Geom F) H U).natDegree ≤ B := by
  classical
  rw [K1_13_6_3.trajectory, MvPolynomial.eval₂_eq]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro m hm
  have hprod : (∏ i ∈ m.support, Polynomial.hasseDeriv i.val U ^ m i).natDegree ≤
      m.sum (fun i e => (133671 - i.val) * e) := by
    unfold Finsupp.sum
    apply (Polynomial.natDegree_prod_le _ _).trans
    apply Finset.sum_le_sum
    intro i _
    change ((Polynomial.hasseDeriv i.val U) ^ m i).natDegree ≤ (133671 - i.val) * m i
    rw [Nat.mul_comm]
    exact Polynomial.natDegree_pow_le_of_le _ ((Polynomial.natDegree_hasseDeriv_le U i.val).trans
      (Nat.sub_le_sub_right hU _))
  exact (Polynomial.natDegree_mul_le_of_le Polynomial.natDegree_map_le hprod).trans (hH m hm)

private theorem X_pow_p_dvd_of_horizontal_coeff0 {F : Type} [Field F] [Algebra Geom F]
    (D : Derivation Geom F F) {H : Polynomial F} (hH : H ∈ horizontal_sym3 D)
    (h0 : H.coeff 0 = 0) : Polynomial.X ^ K1.p ∣ H := by
  rw [Polynomial.X_pow_dvd_iff]
  intro n hn
  induction n with
  | zero => exact h0
  | succ n ih =>
    have he := hH n
    rw [Polynomial.coeff_derivative, ih (Nat.lt_of_succ_lt hn), map_zero] at he
    have hs : (n : F) + 1 ≠ 0 := by
      rw [← Nat.cast_succ]; exact natCast_ne_zero_sym3 (Nat.succ_pos _) hn
    exact (mul_eq_zero.mp he.symm).resolve_right hs

private def toGenericHom_sing : Row 4 →+* GeoJets :=
  MvPolynomial.map K1_13_6.genericCoeffs

private theorem clearDenom_any_sing (f : GenJets) :
    ∃ (d : Polynomial Geom) (R : Row 4), d ≠ 0 ∧
      toGen R = MvPolynomial.C (algebraMap (Polynomial Geom) GenericField d) * f := by
  by_cases hf : f = 0
  · exact ⟨1, 0, one_ne_zero, by simp [hf]⟩
  · obtain ⟨R, d, _, hd0, hR⟩ := clearDenom_genJets f hf
    exact ⟨d, R, hd0, hR⟩

private theorem clearDenom_ideal_pow_sing {W : Ideal GeoJets} (n : ℕ) :
    ∀ f ∈ (W.comap genToGeo) ^ n,
      ∃ (d : Polynomial Geom) (R : Row 4), d ≠ 0 ∧
        toGen R = MvPolynomial.C (algebraMap (Polynomial Geom) GenericField d) * f ∧
        R ∈ (W.comap toGenericHom_sing) ^ n := by
  induction n with
  | zero =>
    intro f _
    obtain ⟨d, R, hd0, hR⟩ := clearDenom_any_sing f
    exact ⟨d, R, hd0, hR, by rw [pow_zero]; exact (Ideal.one_eq_top (R := Row 4)).symm ▸ Submodule.mem_top⟩
  | succ n ih =>
    intro f hf
    rw [pow_succ] at hf
    refine Submodule.mul_induction_on hf (fun a ha b hb => ?_) (fun x y hx hy => ?_)
    · obtain ⟨da, Ra, hda, hRa, hRa_mem⟩ := ih a ha
      obtain ⟨db, Rb, hdb, hRb⟩ := clearDenom_any_sing b
      have hRb_mem : Rb ∈ W.comap toGenericHom_sing := by
        change toGeneric Rb ∈ W
        rw [← genToGeo_toGen, hRb, map_mul]
        exact W.mul_mem_left _ hb
      refine ⟨da * db, Ra * Rb, mul_ne_zero hda hdb, ?_, ?_⟩
      · rw [map_mul, hRa, hRb, map_mul, MvPolynomial.C_mul]; ring
      · rw [pow_succ]; exact Ideal.mul_mem_mul hRa_mem hRb_mem
    · obtain ⟨dx, Rx, hdx, hRx, hRx_mem⟩ := hx
      obtain ⟨dy, Ry, hdy, hRy, hRy_mem⟩ := hy
      refine ⟨dx * dy, MvPolynomial.C dy * Rx + MvPolynomial.C dx * Ry, mul_ne_zero hdx hdy, ?_, ?_⟩
      · simp only [map_add, map_mul, toGen, MvPolynomial.map_C]
        change MvPolynomial.C (algebraMap (Polynomial Geom) GenericField dy) * toGen Rx +
            MvPolynomial.C (algebraMap (Polynomial Geom) GenericField dx) * toGen Ry = _
        rw [hRx, hRy]; ring
      · exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hRx_mem) (Ideal.mul_mem_left _ _ hRy_mem)

private theorem dvd_of_X_pow_dvd_mul_coeff0_ne {F : Type} [Field F]
    {a : Polynomial F} (ha0 : a.coeff 0 ≠ 0) :
    ∀ (k : ℕ) (b : Polynomial F), Polynomial.X ^ k ∣ a * b → Polynomial.X ^ k ∣ b := by
  intro k
  induction k with
  | zero => intro _ _; exact one_dvd _
  | succ k ih =>
    intro b h
    have hX_not : ¬ Polynomial.X ∣ a := fun ⟨q, hq⟩ => ha0 (by rw [hq, Polynomial.coeff_X_mul_zero])
    have hX_dvd_ab : Polynomial.X ∣ a * b := (dvd_pow_self Polynomial.X (Nat.succ_ne_zero k)).trans h
    have hX_dvd_b : Polynomial.X ∣ b := (Polynomial.prime_X.dvd_mul.mp hX_dvd_ab).resolve_left hX_not
    obtain ⟨b', rfl⟩ := hX_dvd_b
    rw [pow_succ', show a * (Polynomial.X * b') = Polynomial.X * (a * b') by ring] at h
    have h' : Polynomial.X ^ k ∣ a * b' := (mul_dvd_mul_iff_left Polynomial.X_ne_zero).mp h
    rw [pow_succ']
    exact mul_dvd_mul_left Polynomial.X (ih b' h')

private def universalPolynomial_sing : Polynomial K1_13_6_3.CoeffRing :=
  ∑ j : Fin K1_13.taylorLength, Polynomial.monomial j.val (MvPolynomial.X j)

private def universalTrajectory_sing (R : Row 4) : Polynomial K1_13_6_3.CoeffRing :=
  MvPolynomial.eval₂ (Polynomial.mapRingHom MvPolynomial.C)
    (fun i => Polynomial.hasseDeriv i.val universalPolynomial_sing) R

private def coeffEval_sing {F : Type*} [Field F] (k : Geom →+* F) (U : Polynomial F) :
    K1_13_6_3.CoeffRing →+* F :=
  MvPolynomial.eval₂Hom k (fun j => U.coeff j.val)

private theorem map_universalPolynomial_sing {F : Type*} [Field F]
    (k : Geom →+* F) {U : Polynomial F} (hd : U.natDegree < K1_13.taylorLength) :
    universalPolynomial_sing.map (coeffEval_sing k U) = U := by
  rw [← Polynomial.coe_mapRingHom]
  simp only [universalPolynomial_sing, map_sum, Polynomial.coe_mapRingHom, Polynomial.map_monomial,
    coeffEval_sing, MvPolynomial.eval₂Hom_X']
  rw [Fin.sum_univ_eq_sum_range (fun n : ℕ => Polynomial.monomial n (U.coeff n))]
  exact (U.as_sum_range' _ hd).symm

private theorem map_universalTrajectory_sing {F : Type*} [Field F]
    (k : Geom →+* F) {U : Polynomial F} (hd : U.natDegree < K1_13.taylorLength) (R : Row 4) :
    (universalTrajectory_sing R).map (coeffEval_sing k U) = K1_13_6_3.trajectory k R U := by
  rw [← Polynomial.coe_mapRingHom, universalTrajectory_sing, MvPolynomial.hom_eval₂, K1_13_6_3.trajectory]
  refine congrArg₂ (fun f g => MvPolynomial.eval₂ f g R) ?_ ?_
  · rw [Polynomial.mapRingHom_comp]; congr 1; ext a; simp [coeffEval_sing]
  · funext i
    rw [Polynomial.coe_mapRingHom, ← Polynomial.hasseDeriv_map, map_universalPolynomial_sing k hd]

private def evaluateFresh_sing : Polynomial K1_13_6_3.CoeffRing →+* K1_13_6_3.FreshCoeffRing :=
  Polynomial.eval₂RingHom (MvPolynomial.map K1_13_6_3.geomConstants) (MvPolynomial.C K1_13_6_3.genericArgument)

private theorem evaluateFresh_sing_hasse (i : ℕ) :
    evaluateFresh_sing (Polynomial.hasseDeriv i universalPolynomial_sing) =
      K1_13_6_3.jetLinear K1_13_6_3.genericArgument i := by
  classical
  simp only [universalPolynomial_sing, map_sum, K1_13_6_3.jetLinear]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.hasseDeriv_monomial]
  simp only [evaluateFresh_sing, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial,
    map_mul, map_natCast, MvPolynomial.map_X, map_pow]
  ac_rfl

private theorem evaluateFresh_sing_trajectory (R : Row 4) :
    evaluateFresh_sing (universalTrajectory_sing R) = K1_13_6_3.freshJetMap (toGeneric R) := by
  change (evaluateFresh_sing.comp
      (MvPolynomial.eval₂Hom (Polynomial.mapRingHom MvPolynomial.C)
        (fun i : Fin 4 => Polynomial.hasseDeriv i.val universalPolynomial_sing))) R =
    (K1_13_6_3.freshJetMap.comp (MvPolynomial.map K1_13_6.genericCoeffs)) R
  apply RingHom.congr_fun
  apply MvPolynomial.ringHom_ext
  · intro a
    simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_C, MvPolynomial.map_C, K1_13_6_3.freshJetMap]
    change Polynomial.eval₂ (MvPolynomial.map K1_13_6_3.geomConstants) (MvPolynomial.C K1_13_6_3.genericArgument)
        (a.map MvPolynomial.C) = MvPolynomial.C (K1_13_6.genericCoeffs a)
    have hm : (MvPolynomial.map K1_13_6_3.geomConstants).comp (MvPolynomial.C : Geom →+* K1_13_6_3.CoeffRing) =
        (MvPolynomial.C : GeoField →+* K1_13_6_3.FreshCoeffRing).comp K1_13_6_3.geomConstants := by
      apply RingHom.ext; simp
    rw [Polynomial.eval₂_map, hm, ← Polynomial.hom_eval₂]
    have hx : Polynomial.eval₂RingHom K1_13_6_3.geomConstants K1_13_6_3.genericArgument = K1_13_6.genericCoeffs := by
      apply Polynomial.ringHom_ext
      · intro b; exact Polynomial.eval₂_C _ _
      · exact Polynomial.eval₂_X _ _
    change MvPolynomial.C ((Polynomial.eval₂RingHom K1_13_6_3.geomConstants K1_13_6_3.genericArgument) a) = _
    rw [hx]
  · intro i
    simpa only [RingHom.comp_apply, MvPolynomial.eval₂Hom_X', MvPolynomial.map_X,
      K1_13_6_3.freshJetMap] using evaluateFresh_sing_hasse i.val

private theorem fresh_mem_of_trajectory_zero_sing {F : Type*} [Field F] (k : Geom →+* F)
    {U : Polynomial F} (hd : U.natDegree < K1_13.taylorLength) (R : Row 4)
    (hR : K1_13_6_3.trajectory k R U = 0) :
    toGeneric R ∈ K1_13_6_3.freshImage (K1_13_6_3.coefficientKernel k U) := by
  change K1_13_6_3.freshJetMap (toGeneric R) ∈ K1_13_6_3.extendIdeal (K1_13_6_3.coefficientKernel k U)
  rw [← evaluateFresh_sing_trajectory]
  let T := universalTrajectory_sing R
  have hz : T.map (coeffEval_sing k U) = 0 := (map_universalTrajectory_sing k hd R).trans hR
  have hc (n : ℕ) : T.coeff n ∈ K1_13_6_3.coefficientKernel k U := by
    change coeffEval_sing k U (T.coeff n) = 0
    simpa only [Polynomial.coeff_map, Polynomial.coeff_zero] using
      congrArg (fun V : Polynomial F => V.coeff n) hz
  change evaluateFresh_sing T ∈ _
  rw [congrArg evaluateFresh_sing T.as_sum_range, map_sum]
  apply Ideal.sum_mem; intro n _
  rw [evaluateFresh_sing, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (hc n))

private theorem fresh_le_source_sing {P : K1_13_6_3.JetIdeal} [P.IsPrime]
    {U : Polynomial (K1_13_6_3.JetField P)}
    (hdeg : U.natDegree < K1_13.taylorLength)
    (hjet : ∀ i : Fin 4,
      (Polynomial.hasseDeriv i.val U).eval
        (K1_13_6_3.onComponent P (MvPolynomial.C K1_13_6_3.genericArgument)) =
        K1_13_6_3.onComponent P (MvPolynomial.X i)) :
    K1_13_6_3.freshImage (K1_13_6_3.coefficientKernel (K1_13_6_3.componentConstants P) U) ≤ P := by
  let oldCoeffs : GeoField →+* K1_13_6_3.JetField P := (K1_13_6_3.onComponent P).comp MvPolynomial.C
  let oldEval : K1_13_6_3.FreshCoeffRing →+* K1_13_6_3.JetField P :=
    MvPolynomial.eval₂Hom oldCoeffs (fun j => U.coeff j.val)
  have hmap : oldEval.comp (MvPolynomial.map K1_13_6_3.geomConstants) =
      coeffEval_sing (K1_13_6_3.componentConstants P) U := by
    ext a <;> simp [oldEval, oldCoeffs, coeffEval_sing, K1_13_6_3.componentConstants]
  have hkill : K1_13_6_3.extendIdeal (K1_13_6_3.coefficientKernel (K1_13_6_3.componentConstants P) U) ≤
      RingHom.ker oldEval := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro a ha; exact (DFunLike.congr_fun hmap a).trans ha
  have holdJL (i : ℕ) : oldEval (K1_13_6_3.jetLinear K1_13_6_3.genericArgument i) =
      (Polynomial.hasseDeriv i U).eval (oldCoeffs K1_13_6_3.genericArgument) := by
    have hsum : U = ∑ j : Fin K1_13.taylorLength, Polynomial.monomial j.val (U.coeff j.val) := by
      rw [Fin.sum_univ_eq_sum_range (fun n : ℕ => Polynomial.monomial n (U.coeff n))]
      exact U.as_sum_range' _ hdeg
    rw [congrArg (fun V => (Polynomial.hasseDeriv i V).eval (oldCoeffs K1_13_6_3.genericArgument)) hsum]
    simp only [K1_13_6_3.jetLinear, map_sum, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Polynomial.hasseDeriv_monomial, Polynomial.eval_monomial, map_mul, oldEval,
      MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X', map_natCast, map_pow]
    ring
  have hcomp : oldEval.comp K1_13_6_3.freshJetMap = K1_13_6_3.onComponent P := by
    ext a
    · simp [oldEval, K1_13_6_3.freshJetMap, oldCoeffs]
    · rw [RingHom.comp_apply, K1_13_6_3.freshJetMap, MvPolynomial.eval₂Hom_X', holdJL]
      exact hjet a
  intro a ha
  have hz : K1_13_6_3.onComponent P a = 0 := (DFunLike.congr_fun hcomp a).symm.trans (hkill ha)
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply IsFractionRing.injective (GeoJets ⧸ P) (K1_13_6_3.JetField P)
  exact hz.trans (map_zero _).symm

set_option maxRecDepth 200000 in
/-- **Zero-`TrueWeightLE F` Integration Theorem with `TrueWeightLE q_b ≤ 5,000,000,000 < 3p` (`integrate_no_g_tw_sym3_76`):**
    Extends `integrate_no_g_tw_77` to allow `q_b` with `TrueWeightLE q_b 5000000000` whenever
    `toGen q_b ∈ (ZP.comap genToGeo) ^ 3` (e.g. from `symbolic_power_subset_power_local` on `B_24K`!)! -/
theorem integrate_no_g_tw_sym3_76 {F : Row 4} {ZP P : K1_13_6_3.JetIdeal} (hp : P.IsPrime)
    (hZP : ZP ≤ P)
    {q_a q_b H : Row 4}
    (hqa_tw : K1_13.TrueWeightLE q_a 2000000000)
    (hqb_tw : K1_13.TrueWeightLE q_b 2000000000 ∨
      (K1_13.TrueWeightLE q_b 5000000000 ∧ toGen q_b ∈ (ZP.comap genToGeo) ^ 3))
    (hH_tw : K1_13.TrueWeightLE H 2000000000)
    (hqaP : toGeneric q_a ∈ P) (hqbP : toGeneric q_b ∈ P)
    (hHP : toGeneric H ∈ P) (hsepH_P : toGeneric (separant H) ∉ P)
    (hFP : toGeneric F ∈ P) (hsepP : toGeneric (separant F) ∉ P)
    (hmemP : toGeneric (K1_13_6.membershipTest F) ∈ P) (hinvP : Invariant F P) :
    ∃ A : K1_13_6_3.CoeffIdeal,
      A.IsPrime ∧ (K1_13_6_3.extendIdeal A).IsPrime ∧ K1_13_6_3.FreshBirational A ∧
      K1_13_6_3.dimension (K1_13_6_3.freshImage A) = K1_13_6_3.dimension A ∧
      intersectionIdeal q_a q_b ≤ K1_13_6_3.freshImage A ∧ K1_13_6_3.freshImage A ≤ P ∧
      toGeneric H ∈ K1_13_6_3.freshImage A ∧ toGeneric (separant H) ∉ K1_13_6_3.freshImage A ∧
      ∀ S : Polynomial Geom, S.natDegree < K1_13.taylorLength → P ≤ markIdeal S →
        atJet (separant F) S ≠ 0 → K1_13_6_3.coeffPoint S ∈ MvPolynomial.zeroLocus Geom A := by
  rcases hqb_tw with hqb2 | ⟨hqb5, hqb_pow3⟩
  · exact integrate_no_g_tw_77 hp hZP hqa_tw hqb2 hH_tw hqaP hqbP hHP hsepH_P hFP hsepP hmemP hinvP
  · let _ : P.IsPrime := hp
    let e := K1_13_6_3_2.rowAt P
    let x := K1_13_6_3_2.abscissa e
    let y := K1_13_6_3_2.jetCoordinate e 0
    let k := K1_13_6_3_2.toComponent P
    obtain ⟨D, hx, hshift, haction⟩ := K1_13_6_3_2_1.proof F P hp hFP hsepP hinvP
    have hs : e (separant F) ≠ 0 := fun hz => hsepP ((K1_13_6_3_2.rowAt_eq_zero P _).mp hz)
    have hM : ((D : K1_13_6_3_2.ContractedField P → K1_13_6_3_2.ContractedField P)^[K1_13.taylorLength]) y = 0 := by
      have hz := (K1_13_6_3_2.rowAt_eq_zero P (K1_13_6.membershipTest F)).mpr hmemP
      change e (K1_13_6.jetNumerator F K1_13.taylorLength) = 0 at hz
      rw [K1_13_6_3_2.jetNumerator_eq_iterate e F D haction] at hz
      exact (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ hs)
    have hcanon : K1_13_6_3_2.chartTaylor e F = K1_13_6_3_2.differentialTaylor D x y := by
      unfold K1_13_6_3_2.chartTaylor K1_13_6_3_2.differentialTaylor
      apply congrArg (K1_13_6_3_2.fromTaylor (M := K1_13.taylorLength) x)
      funext i; unfold K1_13_6_3_2.dividedIterate
      rw [K1_13_6_3_2.jetNumerator_eq_iterate e F D haction, mul_div_cancel_left₀ _ (pow_ne_zero _ hs)]
    have hmap : (K1_13_6_3_2.differentialTaylor D x y).map k =
        K1_13_6_3_2.chartTaylor (K1_13_6_3_2.componentRow P) F := by
      rw [← hcanon]; exact P0_9_6_3_1.chartTaylor_toComponent P F
    have hdeg : (K1_13_6_3_2.chartTaylor (K1_13_6_3_2.componentRow P) F).natDegree < K1_13.taylorLength := by
      rw [← hmap]; exact Polynomial.natDegree_map_le.trans_lt (K1_13_6_3_2.fromTaylor_degree _ _ (by decide))
    have hinitial (i : Fin 4) : K1_13_6_3_2.dividedIterate D y i.val = K1_13_6_3_2.jetCoordinate e i :=
      P0_9_6_3_1.initial_dividedIterate e D hshift i
    have hconstants : k.comp (algebraMap Geom (K1_13_6_3_2.ContractedField P)) = K1_13_6_3.componentConstants P :=
      RingHom.ext fun a => K1_13_6_3_2.toComponent_constantsAt P a
    have htraj_of (R : Row 4) (hR_tw : K1_13.TrueWeightLE R 2000000000) (hRP : toGeneric R ∈ P) :
        K1_13_6_3.trajectory (K1_13_6_3.componentConstants P) R
          (K1_13_6_3_2.chartTaylor (K1_13_6_3_2.componentRow P) F) = 0 := by
      have hzero : MvPolynomial.eval₂ (Polynomial.aeval x).toRingHom
          (fun i => K1_13_6_3_2.dividedIterate D y i.val) R = 0 := by
        simp only [hinitial]
        exact (P0_9_6_3_1.rowAt_eval P R).trans ((K1_13_6_3_2.rowAt_eq_zero P R).mpr hRP)
      have hh := congrArg (fun U : Polynomial (K1_13_6_3_2.ContractedField P) => U.map k)
        (K1_13_6_3_2_2.proof (K1_13_6_3_2.ContractedField P) D x y hx hM R 2000000000
          hR_tw (by decide) hzero)
      rw [K1_13_6_3_2.map_trajectory, hconstants, hmap, Polynomial.map_zero] at hh
      exact hh
    -- Prove `trajectory q_b U = 0` via `toGen q_b ∈ (ZP.comap genToGeo) ^ 3` + `X ^ (3 * p) ∣ φ q_b`!
    have htraj_qb : K1_13_6_3.trajectory (K1_13_6_3.componentConstants P) q_b
        (K1_13_6_3_2.chartTaylor (K1_13_6_3_2.componentRow P) F) = 0 := by
      let U0 := K1_13_6_3_2.differentialTaylor D x y
      have hU0_deg : U0.natDegree ≤ 133671 := by
        have hlt : U0.natDegree < K1_13.taylorLength :=
          K1_13_6_3_2.fromTaylor_degree x (fun j : Fin K1_13.taylorLength =>
            K1_13_6_3_2.dividedIterate D y j.val) (by decide)
        have htl : K1_13.taylorLength = 133672 := by decide
        omega
      have hU0_horiz : Polynomial.taylor x U0 ∈ horizontal_sym3 D :=
        centered_horizontal_sym3 D (by decide) (by decide) x y hM
      let φ : Row 4 →+* Polynomial (K1_13_6_3_2.ContractedField P) :=
        (Polynomial.taylorAlgHom x).toRingHom.comp
          (MvPolynomial.eval₂Hom (Polynomial.mapRingHom (algebraMap Geom (K1_13_6_3_2.ContractedField P)))
            (fun i : Fin 4 => Polynomial.hasseDeriv i.val U0))
      have hφ_eq (R : Row 4) : φ R = Polynomial.taylor x (K1_13_6_3.trajectory (algebraMap Geom _) R U0) := rfl
      have hφ_coeff0 (R : Row 4) : (φ R).coeff 0 = e R := by
        rw [hφ_eq, Polynomial.taylor_coeff_zero]
        have hjet0 (i : Fin 4) : (Polynomial.hasseDeriv i.val U0).eval x = K1_13_6_3_2.dividedIterate D y i.val :=
          K1_13_6_3_2.fromTaylor_hasse x (fun j : Fin K1_13.taylorLength => K1_13_6_3_2.dividedIterate D y j.val)
            (i.castLE (by decide : 4 ≤ K1_13.taylorLength))
        have hev : (K1_13_6_3.trajectory (algebraMap Geom (K1_13_6_3_2.ContractedField P)) R U0).eval x =
            MvPolynomial.eval₂ (Polynomial.aeval x).toRingHom (fun i => (Polynomial.hasseDeriv i.val U0).eval x) R := by
          change Polynomial.evalRingHom x (MvPolynomial.eval₂ _ _ R) = _
          have hc : (Polynomial.evalRingHom x).comp (Polynomial.mapRingHom (algebraMap Geom (K1_13_6_3_2.ContractedField P))) =
              (Polynomial.aeval x).toRingHom := by
            apply Polynomial.ringHom_ext
            · intro a; simp
            · simp
          rw [MvPolynomial.hom_eval₂, hc]; rfl
        rw [hev]
        simp only [hjet0, hinitial]
        exact P0_9_6_3_1.rowAt_eval P R
      obtain ⟨d, R_pow, hd0, hR_eq, hR_mem⟩ := clearDenom_ideal_pow_sing 3 (toGen q_b) hqb_pow3
      have hCd_eq : MvPolynomial.C d * q_b = R_pow := by
        apply MvPolynomial.map_injective (algebraMap (Polynomial Geom) GenericField)
          (IsFractionRing.injective (Polynomial Geom) GenericField)
        change toGen (MvPolynomial.C d * q_b) = toGen R_pow
        rw [hR_eq, map_mul]; simp only [toGen, MvPolynomial.map_C]
      have hle_comap : ZP.comap toGenericHom_sing ≤ (Ideal.span {Polynomial.X ^ K1.p}).comap φ := by
        intro A hA
        change φ A ∈ Ideal.span {Polynomial.X ^ K1.p}
        rw [Ideal.mem_span_singleton]
        refine X_pow_p_dvd_of_horizontal_coeff0 D (trajectory_horizontal_sym3 D x hx A U0 hU0_horiz) ?_
        rw [hφ_coeff0]
        exact (K1_13_6_3_2.rowAt_eq_zero P A).mpr (hZP hA)
      have hpow_le : (ZP.comap toGenericHom_sing) ^ 3 ≤
          (Ideal.span {Polynomial.X ^ (3 * K1.p)}).comap φ := by
        have h1 := Ideal.pow_right_mono hle_comap 3
        refine h1.trans ?_
        intro A hA
        have h2 : φ A ∈ (Ideal.span {Polynomial.X ^ K1.p}) ^ 3 := by
          have hm : Ideal.map φ ((Ideal.comap φ (Ideal.span {Polynomial.X ^ K1.p})) ^ 3) ≤
              (Ideal.span {Polynomial.X ^ K1.p}) ^ 3 := by
            rw [Ideal.map_pow]; exact Ideal.pow_right_mono Ideal.map_comap_le 3
          exact hm (Ideal.mem_map_of_mem φ hA)
        rw [Ideal.span_singleton_pow, ← pow_mul, mul_comm] at h2
        exact h2
      have hdvd_prod : Polynomial.X ^ (3 * K1.p) ∣ φ (MvPolynomial.C d) * φ q_b := by
        rw [← map_mul, hCd_eq]
        exact Ideal.mem_span_singleton.mp (hpow_le hR_mem)
      have hCd_coeff0 : (φ (MvPolynomial.C d)).coeff 0 ≠ 0 := by
        rw [hφ_coeff0]
        intro hz
        have hmemP := (K1_13_6_3_2.rowAt_eq_zero P (MvPolynomial.C d)).mp hz
        have hcd_ne : K1_13_6.genericCoeffs d ≠ 0 := by
          have hinj : Function.Injective K1_13_6.genericCoeffs :=
            (algebraMap GenericField GeoField).injective.comp (IsFractionRing.injective (Polynomial Geom) GenericField)
          exact (map_ne_zero_iff _ hinj).mpr hd0
        have hu : IsUnit (toGeneric (MvPolynomial.C d)) := by
          unfold toGeneric; rw [MvPolynomial.map_C]
          exact (isUnit_iff_ne_zero.mpr hcd_ne).map MvPolynomial.C
        exact hp.ne_top (Ideal.eq_top_of_isUnit_mem P hmemP hu)
      have hdvd_qb : Polynomial.X ^ (3 * K1.p) ∣ φ q_b :=
        dvd_of_X_pow_dvd_mul_coeff0_ne hCd_coeff0 (3 * K1.p) (φ q_b) hdvd_prod
      have hqb_deg : (φ q_b).natDegree < 3 * K1.p := by
        rw [hφ_eq, Polynomial.natDegree_taylor]
        exact (trajectory_degree_sym3 q_b hqb5 hU0_deg).trans_lt (by decide)
      have hφ_zero : φ q_b = 0 := by
        by_contra hne
        have hle := Polynomial.natDegree_le_of_dvd hdvd_qb hne
        rw [Polynomial.natDegree_X_pow] at hle; omega
      have htraj0 : K1_13_6_3.trajectory (algebraMap Geom (K1_13_6_3_2.ContractedField P)) q_b U0 = 0 := by
        have hinv := congrArg (Polynomial.taylor (-x)) hφ_zero
        rw [hφ_eq, Polynomial.taylor_taylor, neg_add_cancel, Polynomial.taylor_zero, map_zero] at hinv
        exact hinv
      have hh := congrArg (fun V : Polynomial (K1_13_6_3_2.ContractedField P) => V.map k) htraj0
      rw [K1_13_6_3_2.map_trajectory, hconstants, hmap, Polynomial.map_zero] at hh
      exact hh
    have htraj_qa := htraj_of q_a hqa_tw hqaP
    have htraj_H := htraj_of H hH_tw hHP
    have hjet (i : Fin 4) :
        (Polynomial.hasseDeriv i.val (K1_13_6_3_2.chartTaylor (K1_13_6_3_2.componentRow P) F)).eval
          (K1_13_6_3.onComponent P (MvPolynomial.C K1_13_6_3.genericArgument)) =
          K1_13_6_3.onComponent P (MvPolynomial.X i) := by
      rw [← hmap]
      change (Polynomial.hasseDeriv i.val ((K1_13_6_3_2.differentialTaylor D x y).map k)).eval
        (K1_13_6_3.onComponent P (MvPolynomial.C K1_13_6_3.genericArgument)) = _
      rw [Polynomial.hasseDeriv_map, ← K1_13_6_3_2.toComponent_abscissa P]
      change ((Polynomial.hasseDeriv i.val (K1_13_6_3_2.differentialTaylor D x y)).map k).eval (k x) = _
      rw [Polynomial.eval_map_apply]
      have hT := K1_13_6_3_2.fromTaylor_hasse x
        (fun j : Fin K1_13.taylorLength => K1_13_6_3_2.dividedIterate D y j.val)
        (i.castLE (by decide : 4 ≤ K1_13.taylorLength))
      change (Polynomial.hasseDeriv i.val (K1_13_6_3_2.differentialTaylor D x y)).eval x =
        K1_13_6_3_2.dividedIterate D y i.val at hT
      rw [hT, hinitial]
      exact K1_13_6_3_2.toComponent_jetCoordinate P i
    let U := K1_13_6_3_2.chartTaylor (K1_13_6_3_2.componentRow P) F
    let A := K1_13_6_3.coefficientKernel (K1_13_6_3.componentConstants P) U
    have hspec := K1_13_6_3_2_3.proof F P hFP hsepP
    have hfresh_le : K1_13_6_3.freshImage A ≤ P := fresh_le_source_sing hdeg hjet
    have hqab_le : intersectionIdeal q_a q_b ≤ K1_13_6_3.freshImage A := by
      rw [intersectionIdeal, Ideal.span_le]
      rintro _ (hs | hs)
      · exact hs ▸ fresh_mem_of_trajectory_zero_sing _ hdeg _ htraj_qa
      · rcases hs with rfl; exact fresh_mem_of_trajectory_zero_sing _ hdeg _ htraj_qb
    have hHA : toGeneric H ∈ K1_13_6_3.freshImage A :=
      fresh_mem_of_trajectory_zero_sing _ hdeg _ htraj_H
    have hsepHA : toGeneric (separant H) ∉ K1_13_6_3.freshImage A :=
      fun hs => hsepH_P (hfresh_le hs)
    have hAprime : A.IsPrime := RingHom.ker_isPrime _
    obtain ⟨hAe, hAdim_ext, _⟩ := K1_13_6_3_3_1.proof A hAprime
    have hbir : K1_13_6_3.FreshBirational A :=
      P0_9_6_3.fresh_birational K1_13_6_3_3_2.proof hAprime hAe hHA hsepHA
    have hdim_eq : K1_13_6_3.dimension (K1_13_6_3.freshImage A) = K1_13_6_3.dimension A :=
      (P0_9_6_3.dim_fresh_of_recovery K1_13_6_3_3_2.proof hAprime hAe hHA hsepHA).trans hAdim_ext
    exact ⟨A, hAprime, hAe, hbir, hdim_eq, hqab_le, hfresh_le, hHA, hsepHA, hspec⟩

/-- **Zero-`TrueWeightLE F` Universal `10B` Continued-Marks Engine with `symPow3` support (`continued_marks_sing_bound_sym3_76`):**
    Allows `pq.2` to have `TrueWeightLE pq.2 5000000000` whenever `toGen pq.2 ∈ (ZP.comap genToGeo) ^ 3`! -/
theorem continued_marks_sing_bound_sym3_76 {w_msg : I → K} {Γ Γc : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w_msg Γ s) (hΓc_sub : Γc ⊆ Γ)
    (BadPairs : Finset (Row 4 × Row 4))
    (hBad : ∀ pq ∈ BadPairs, ∃ b_a j_a t_a : ℕ,
      Irreducible pq.1 ∧ InBox (shape pq.1) ⟨b_a, j_a, t_a⟩ ∧ 1 ≤ (shape pq.1).t ∧
      t_a < K1.p ∧ j_a < K1.p ∧ ¬ (j_a = 3 ∧ t_a = 1) ∧ ¬ pq.1 ∣ pq.2 ∧
      K1_13.TrueWeightLE pq.1 2000000000 ∧ K1_13.TrueWeightLE pq.2 5000000000)
    (hnot_g2 : ∀ γ ∈ Γc, γ ∉ GlobalDim2Cont Γ s BadPairs)
    (F0 Q1 : Row 4) (hF0 : Irreducible F0) (hF0t : 0 < (shape F0).t) (hndvd : ¬ F0 ∣ Q1)
    {bF bQ1 : ℕ} (hF0b : (shape F0).b ≤ bF) (hQ1b : (shape Q1).b ≤ bQ1)
    (hOf : K1_13_6_3.JetIdeal → Row 4)
    (hOf_b : ∀ ZP ∈ (intersectionIdeal F0 Q1).minimalPrimesFinset, (shape (hOf ZP)).b ≤ bF)
    (hΓc : ∀ γ ∈ Γc,
      ∃ (ZP : K1_13_6_3.JetIdeal) (hz : (intersectionIdeal F0 Q1).IsMinimalPrime ZP),
        toGeneric (hOf ZP) ∈ ZP ∧ toGeneric (separant (hOf ZP)) ∉ ZP ∧
        Invariant (hOf ZP) ZP ∧ ZP ≤ markIdeal (extend (s γ)) ∧
        atJet (separant (hOf ZP)) (extend (s γ)) ≠ 0 ∧
        (∃ pq ∈ BadPairs, intersectionIdeal pq.1 pq.2 ≤ ZP ∧
          (K1_13.TrueWeightLE pq.2 2000000000 ∨ toGen pq.2 ∈ (ZP.comap genToGeo) ^ 3)) ∧
        (toGeneric (K1_13_6.membershipTest (hOf ZP)) ∈ ZP ∨
          ∃ C : K1_13_6_3.JetIdeal,
            toGeneric (K1_13_6.membershipTest (hOf ZP)) ∉ ZP ∧
            (divisorIdeal ZP (K1_13_6.membershipTest (hOf ZP))).IsMinimalPrime C ∧
            Invariant (hOf ZP) C ∧ C ≤ markIdeal (extend (s γ)))) :
    Γc.card ≤ 2 * (1 + 2 * 133672 * (bF - 1)) * (bF * bQ1) + 2 * 133671 * (bF * bQ1) := by
  classical
  have hmc : Messages6977 w_msg Γc s := hm.mono hΓc_sub
  have hmc78 : Messages6978 w_msg Γc s := hmc.to6978
  obtain ⟨hloc, hwt_sum⟩ := Koala6978.Jet4.Descent.cutCycle_bounds_77 hF0 hF0t hndvd
  have hdegΓ : ∀ γ ∈ Γc, (s γ).natDegree < K1_13.taylorLength := fun γ hγ =>
    (hmc.degree γ hγ).trans_lt (by decide : Koala6978.Jet4.Descent.bankDegree6977 < K1_13.taylorLength)
  have hinjPt : Set.InjOn (K1_13_6_3.markPoint s) (Γc : Set K) :=
    P0_9_6_3.markPoint_inj hmc.distinct hdegΓ
  have hsum_min : ∑ ZP ∈ (intersectionIdeal F0 Q1).minimalPrimesFinset, MvPolynomial.affineDegree ZP ≤
      ((bF * bQ1 : ℕ) : ℚ) := by
    have hle_wt : ∑ ZP ∈ (intersectionIdeal F0 Q1).minimalPrimesFinset, MvPolynomial.affineDegree ZP ≤
        ∑ ZP ∈ (intersectionIdeal F0 Q1).minimalPrimesFinset,
          (K1_13_6_3.cycleWeight (intersectionIdeal F0 Q1) ZP : ℚ) * MvPolynomial.affineDegree ZP := by
      refine Finset.sum_le_sum fun ZP hZ => ?_
      have hz := Ideal.mem_minimalPrimesFinset.mp hZ
      have hne : cycleLength (intersectionIdeal F0 Q1) ZP hz.isPrime ≠ ⊤ :=
        ne_top_of_le_ne_top (ENat.natCast_ne_top _) (hloc ZP hz).2.2
      have h1w : 1 ≤ K1_13_6_3.cycleWeight (intersectionIdeal F0 Q1) ZP := by
        have hle := ENat.toNat_le_toNat (hloc ZP hz).2.1 hne
        simpa only [K1_13_6_3.cycleWeight, dite_eq_left hz.isPrime, ENat.toNat_one] using hle
      exact le_mul_of_one_le_left (MvPolynomial.affineDegree_nonneg _) (by exact_mod_cast h1w)
    have hsh : ((shape F0).b * (shape Q1).b : ℕ) ≤ bF * bQ1 := Nat.mul_le_mul hF0b hQ1b
    exact (hle_wt.trans hwt_sum).trans (by exact_mod_cast hsh)
  -- Split `Γc` into `Γ2u` (`≤ 1` mark on some `ZP ∈ MinPrimes(F0, Q1)`) and `Γ1 := Γc \ Γ2u`!
  let Γ2u := Γc.filter fun γ => ∃ ZP ∈ (intersectionIdeal F0 Q1).minimalPrimesFinset,
    ZP ≤ markIdeal (extend (s γ)) ∧ ∀ γ' ∈ Γc, ZP ≤ markIdeal (extend (s γ')) → γ' = γ
  let Γ1 := Γc \ Γ2u
  have hcard_split : Γc.card = Γ2u.card + Γ1.card := by
    rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.filter_subset _ _)]
  -- Part A: `Γ2u.card ≤ bF * bQ1 ≤ 2 * 133671 * (bF * bQ1)`!
  have hpart2 : Γ2u.card ≤ 2 * 133671 * (bF * bQ1) := by
    have hpick2u (γ : Γ2u) : ∃ ZP ∈ (intersectionIdeal F0 Q1).minimalPrimesFinset,
        ZP ≤ markIdeal (extend (s γ.val)) ∧ ∀ γ' ∈ Γc, ZP ≤ markIdeal (extend (s γ')) → γ' = γ.val :=
      (Finset.mem_filter.mp γ.property).2
    choose z2u hz2u_m hz2u_le hz2u_uniq using hpick2u
    have hinj2u : Function.Injective z2u := fun a b hab => Subtype.ext (
      hz2u_uniq b a.val (Finset.mem_filter.mp a.property).1 (hab ▸ hz2u_le a))
    have hcard_le : Γ2u.card ≤ (intersectionIdeal F0 Q1).minimalPrimesFinset.card := by
      have h1 : Γ2u.card = (Finset.univ.image z2u).card := by
        rw [Finset.card_image_of_injective _ hinj2u, Finset.card_univ, Fintype.card_coe]
      rw [h1]; exact Finset.card_le_card fun ZP hZ => by
        obtain ⟨γu, _, rfl⟩ := Finset.mem_image.mp hZ; exact hz2u_m γu
    have hmin_Q : ((intersectionIdeal F0 Q1).minimalPrimesFinset.card : ℚ) ≤ ((bF * bQ1 : ℕ) : ℚ) := by
      calc ((intersectionIdeal F0 Q1).minimalPrimesFinset.card : ℚ)
          = ∑ _ ∈ (intersectionIdeal F0 Q1).minimalPrimesFinset, (1 : ℚ) := by simp
        _ ≤ ∑ ZP ∈ (intersectionIdeal F0 Q1).minimalPrimesFinset, MvPolynomial.affineDegree ZP :=
            Finset.sum_le_sum fun ZP hZ =>
              one_le_affineDegree_of_dim_two ZP (Ideal.mem_minimalPrimesFinset.mp hZ).isPrime.ne_top
                (hloc ZP (Ideal.mem_minimalPrimesFinset.mp hZ)).1
        _ ≤ ((bF * bQ1 : ℕ) : ℚ) := hsum_min
    have hmin_N : (intersectionIdeal F0 Q1).minimalPrimesFinset.card ≤ bF * bQ1 := by exact_mod_cast hmin_Q
    omega
  -- Part B: `Γ1.card ≤ 2 * (1 + 2 * 133672 * (bF - 1)) * (bF * bQ1)`!
  have hpart1 : Γ1.card ≤ 2 * (1 + 2 * 133672 * (bF - 1)) * (bF * bQ1) := by
    have hΓ1_sub : Γ1 ⊆ Γc := Finset.sdiff_subset
    let allCurves := ((intersectionIdeal F0 Q1).minimalPrimesFinset.filter fun ZP =>
        toGeneric (K1_13_6.membershipTest (hOf ZP)) ∉ ZP).biUnion fun ZP =>
      (divisorIdeal ZP (K1_13_6.membershipTest (hOf ZP))).minimalPrimesFinset
    let Γ1u := Γ1.filter fun γ => ∃ C ∈ allCurves,
      C ≤ markIdeal (extend (s γ)) ∧ ∀ γ' ∈ Γ1, C ≤ markIdeal (extend (s γ')) → γ' = γ
    let Γ1i := Γ1 \ Γ1u
    have hcard1 : Γ1.card = Γ1u.card + Γ1i.card := by
      rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.filter_subset _ _)]
    have hpick1u (γ : Γ1u) : ∃ C ∈ allCurves,
        C ≤ markIdeal (extend (s γ.val)) ∧ ∀ γ' ∈ Γ1, C ≤ markIdeal (extend (s γ')) → γ' = γ.val :=
      (Finset.mem_filter.mp γ.property).2
    choose c1u hc1u_m hc1u_le hc1u_uniq using hpick1u
    have hinj1u : Function.Injective c1u := fun a b hab => Subtype.ext (
      hc1u_uniq b a.val (Finset.mem_filter.mp a.property).1 (hab ▸ hc1u_le a))
    let S1u := Finset.univ.image c1u
    have hcard1u : Γ1u.card = S1u.card := by
      rw [Finset.card_image_of_injective _ hinj1u, Finset.card_univ, Fintype.card_coe]
    have hpick1i (γ : Γ1i) : ∃ (A : K1_13_6_3.CoeffIdeal) (H : Row 4),
        A.IsPrime ∧ (K1_13_6_3.extendIdeal A).IsPrime ∧ K1_13_6_3.FreshBirational A ∧
        K1_13_6_3.dimension A = 1 ∧ K1_13_6_3.freshImage A ∈ allCurves ∧
        K1_13_6_3.freshImage A ≤ markIdeal (extend (s γ.val)) ∧
        toGeneric H ∈ K1_13_6_3.freshImage A ∧ toGeneric (separant H) ∉ K1_13_6_3.freshImage A ∧
        γ.val ∈ K1_13_6_3.marksOn Γ1i s A := by
      have hγ1 : γ.val ∈ Γ1 := (Finset.mem_sdiff.mp γ.property).1
      have hγc : γ.val ∈ Γc := hΓ1_sub hγ1
      have hnot2u : γ.val ∉ Γ2u := (Finset.mem_sdiff.mp hγ1).2
      have hnot1u : γ.val ∉ Γ1u := (Finset.mem_sdiff.mp γ.property).2
      obtain ⟨ZP, hz, hhZ, hsephZ, hinvZ, hZS, hsepS, ⟨pq, hpqM, hqab_le, hqb_ok⟩, hcase⟩ := hΓc γ.val hγc
      obtain ⟨b_a, j_a, t_a, hqa_irr, hqa_box, hqa_t, hqa_tlt, hqa_jlt, hqa_j4, hqa_ndvd, hqa_tw, hqb_tw5⟩ := hBad pq hpqM
      have hqb_cond : K1_13.TrueWeightLE pq.2 2000000000 ∨
          (K1_13.TrueWeightLE pq.2 5000000000 ∧ toGen pq.2 ∈ (ZP.comap genToGeo) ^ 3) :=
        hqb_ok.elim Or.inl (fun hp3 => Or.inr ⟨hqb_tw5, hp3⟩)
      have hZdim : K1_13_6_3.dimension ZP = 2 := (hloc ZP hz).1
      have hnot_dim2_A : ∀ (A : K1_13_6_3.CoeffIdeal) (H : Row 4),
          A.IsPrime → (K1_13_6_3.extendIdeal A).IsPrime → K1_13_6_3.FreshBirational A →
          K1_13_6_3.dimension (K1_13_6_3.freshImage A) = K1_13_6_3.dimension A →
          intersectionIdeal pq.1 pq.2 ≤ K1_13_6_3.freshImage A →
          toGeneric H ∈ K1_13_6_3.freshImage A → toGeneric (separant H) ∉ K1_13_6_3.freshImage A →
          K1_13_6_3.coeffPoint (extend (s γ.val)) ∈ MvPolynomial.zeroLocus Geom A →
          K1_13_6_3.dimension A ≠ 2 := fun A H hAp hAe hAbir hAdim_eq hqab_A hHA hsepHA hmemA hdim2 => by
        have hfp : (K1_13_6_3.freshImage A).IsPrime := P0_9_6_3.fresh_prime hAe
        obtain ⟨T, hT, hTA⟩ := Ideal.exists_minimalPrimes_le hqab_A
        have hTdim : K1_13_6_3.dimension T = 2 := ((Koala6978.Jet4.Descent.cutCycle_bounds_77 hqa_irr hqa_t hqa_ndvd).1 T hT).1
        have hTeq : T = K1_13_6_3.freshImage A := by
          by_contra hne
          have hlt := P0_9_6_3.dim_lt_of_prime_lt hT.isPrime hfp (lt_of_le_of_ne hTA hne)
          omega
        exact hnot_g2 γ.val hγc (Finset.mem_filter.mpr ⟨hΓc_sub hγc, A, hAp, hAe, hAbir, hdim2,
          ⟨pq, hpqM, hTeq ▸ hT⟩, ⟨H, hHA, hsepHA⟩,
          K1_13_6_3.mem_marksOn.mpr ⟨hΓc_sub hγc, hmemA⟩⟩)
      rcases hcase with hmemZ | ⟨C, hprop, hCmin, hinvC, hCS⟩
      · exfalso
        have hqaZ : toGeneric pq.1 ∈ ZP := hqab_le (Ideal.subset_span (Or.inl rfl))
        have hqbZ : toGeneric pq.2 ∈ ZP := hqab_le (Ideal.subset_span (Or.inr rfl))
        rcases exists_tw_witness_of_inv hmc hqa_irr hqa_box hqa_t hqa_tlt hqa_jlt hqa_j4 hqa_tw
            ZP hz.isPrime ⟨γ.val, hγc, hZS⟩ hqaZ hhZ hsephZ hinvZ with
          ⟨γ₀, hγ₀, huniq⟩ | ⟨H, hH_tw, hHZ, hsepHZ⟩
        · have hEq : γ.val = γ₀ := huniq γ.val hγc hZS
          exact hnot2u (Finset.mem_filter.mpr ⟨hγc, ZP, Ideal.mem_minimalPrimesFinset.mpr hz, hZS,
            fun γ' hγ' h' => (huniq γ' hγ' h').trans hEq.symm⟩)
        · obtain ⟨A, hAp, hAe, hAbir, hAdim_eq, hqab_A, hfresh_le, hHA, hsepHA, hAspec⟩ :=
            integrate_no_g_tw_sym3_76 hz.isPrime le_rfl hqa_tw hqb_cond hH_tw hqaZ hqbZ hHZ hsepHZ hhZ hsephZ hmemZ hinvZ
          haveI : (K1_13_6_3.freshImage A).IsPrime := P0_9_6_3.fresh_prime hAe
          obtain ⟨T, hT, hTA⟩ := Ideal.exists_minimalPrimes_le hqab_A
          have hTdim : K1_13_6_3.dimension T = 2 := ((Koala6978.Jet4.Descent.cutCycle_bounds_77 hqa_irr hqa_t hqa_ndvd).1 T hT).1
          have hAdim_le2 : K1_13_6_3.dimension A ≤ 2 := by
            rw [← hAdim_eq, ← hTdim]; exact MvPolynomial.natDegree_affineHilbertPolynomial_le_of_le hTA
          have hAdim_ge2 : 2 ≤ K1_13_6_3.dimension A := by
            rw [← hAdim_eq, ← hZdim]; exact MvPolynomial.natDegree_affineHilbertPolynomial_le_of_le hfresh_le
          exact hnot_dim2_A A H hAp hAe hAbir hAdim_eq hqab_A hHA hsepHA
            (hAspec (extend (s γ.val)) (by rw [Polynomial.natDegree_map]; exact hdegΓ γ.val hγc) hZS hsepS) (by omega)
      · have hCmem : C ∈ allCurves := Finset.mem_biUnion.mpr ⟨ZP,
          Finset.mem_filter.mpr ⟨Ideal.mem_minimalPrimesFinset.mpr hz, hprop⟩,
          Ideal.mem_minimalPrimesFinset.mpr hCmin⟩
        have hZC : ZP ≤ C := le_sup_left.trans hCmin.le
        have hhC : toGeneric (hOf ZP) ∈ C := hZC hhZ
        have hsepC : toGeneric (separant (hOf ZP)) ∉ C := fun h => hsepS (K1_13_6_1.mem_markIdeal.mp (hCS h))
        have hqaC : toGeneric pq.1 ∈ C := hZC (hqab_le (Ideal.subset_span (Or.inl rfl)))
        have hqbC : toGeneric pq.2 ∈ C := hZC (hqab_le (Ideal.subset_span (Or.inr rfl)))
        have hmemC : toGeneric (K1_13_6.membershipTest (hOf ZP)) ∈ C :=
          hCmin.le (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
        rcases exists_tw_witness_of_inv (hmc.mono hΓ1_sub) hqa_irr hqa_box hqa_t hqa_tlt hqa_jlt hqa_j4 hqa_tw
            C hCmin.isPrime ⟨γ.val, hγ1, hCS⟩ hqaC hhC hsepC hinvC with
          ⟨γ₀, hγ₀, huniq⟩ | ⟨H, hH_tw, hHC, hsepHC⟩
        · exfalso
          have hEq : γ.val = γ₀ := huniq γ.val hγ1 hCS
          exact hnot1u (Finset.mem_filter.mpr ⟨hγ1, C, hCmem, hCS,
            fun γ' hγ' h' => (huniq γ' hγ' h').trans hEq.symm⟩)
        · obtain ⟨A, hAp, hAe, hAbir, hAdim_eq, hqab_A, hfresh_le, hHA, hsepHA, hAspec⟩ :=
            integrate_no_g_tw_sym3_76 hCmin.isPrime hZC hqa_tw hqb_cond hH_tw hqaC hqbC hHC hsepHC hhC hsepC hmemC hinvC
          have hfp : (K1_13_6_3.freshImage A).IsPrime := P0_9_6_3.fresh_prime hAe
          haveI : (K1_13_6_3.freshImage A).IsPrime := hfp
          have hCdim : K1_13_6_3.dimension C = 1 := by
            let _ : ZP.IsPrime := hz.isPrime
            have hd := MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_add_one hprop hCmin
            change K1_13_6_3.dimension C + 1 = K1_13_6_3.dimension ZP at hd; omega
          obtain ⟨T, hT, hTA⟩ := Ideal.exists_minimalPrimes_le hqab_A
          have hTdim : K1_13_6_3.dimension T = 2 := ((Koala6978.Jet4.Descent.cutCycle_bounds_77 hqa_irr hqa_t hqa_ndvd).1 T hT).1
          have hAdim_le2 : K1_13_6_3.dimension A ≤ 2 := by
            rw [← hAdim_eq, ← hTdim]; exact MvPolynomial.natDegree_affineHilbertPolynomial_le_of_le hTA
          have hAdim_ge1 : 1 ≤ K1_13_6_3.dimension A := by
            rw [← hAdim_eq, ← hCdim]; exact MvPolynomial.natDegree_affineHilbertPolynomial_le_of_le hfresh_le
          have hmemA := hAspec (extend (s γ.val)) (by rw [Polynomial.natDegree_map]; exact hdegΓ γ.val hγc) hCS hsepS
          have hne2 := hnot_dim2_A A H hAp hAe hAbir hAdim_eq hqab_A hHA hsepHA hmemA
          have hdim1 : K1_13_6_3.dimension A = 1 := by omega
          have hCeq : K1_13_6_3.freshImage A = C := by
            by_contra hne
            have hlt := P0_9_6_3.dim_lt_of_prime_lt hfp hCmin.isPrime (lt_of_le_of_ne hfresh_le hne)
            omega
          exact ⟨A, H, hAp, hAe, hAbir, hdim1, hCeq.symm ▸ hCmem, hCeq.symm ▸ hCS, hHA, hsepHA,
            K1_13_6_3.mem_marksOn.mpr ⟨γ.property, hmemA⟩⟩
    choose fA1 fH1 hA1p hA1e hA1bir hA1d1 hA1mem hA1leM hH1A hsepH1A hγA1 using hpick1i
    let U₁ := Γ1i.attach.image fA1
    have hU1info (A : K1_13_6_3.CoeffIdeal) (hA : A ∈ U₁) :
        A.IsPrime ∧ (K1_13_6_3.extendIdeal A).IsPrime ∧ K1_13_6_3.FreshBirational A ∧
        K1_13_6_3.dimension A = 1 ∧ (K1_13_6_3.marksOn Γ1i s A).Nonempty ∧
        K1_13_6_3.freshImage A ∈ allCurves ∧
        ∃ H : Row 4, toGeneric H ∈ K1_13_6_3.freshImage A ∧ toGeneric (separant H) ∉ K1_13_6_3.freshImage A := by
      obtain ⟨γ, _, rfl⟩ := Finset.mem_image.mp hA
      exact ⟨hA1p γ, hA1e γ, hA1bir γ, hA1d1 γ, ⟨γ.val, hγA1 γ⟩, hA1mem γ, fH1 γ, hH1A γ, hsepH1A γ⟩
    have hinjU1 : Set.InjOn K1_13_6_3.freshImage (U₁ : Set K1_13_6_3.CoeffIdeal) := fun A hA B hB heq => by
      have hAi := hU1info A hA
      obtain ⟨H, hHA', hsepHA'⟩ := hAi.2.2.2.2.2.2
      exact P0_9_6_3.freshImage_injective H ⟨hAi.1, 0, hHA', hsepHA'⟩ ⟨(hU1info B hB).1, 0, heq ▸ hHA', heq ▸ hsepHA'⟩ heq
    let S1i := U₁.image K1_13_6_3.freshImage
    have hdisjS1 : Disjoint S1u S1i := by
      rw [Finset.disjoint_left]; intro C h1 h2
      obtain ⟨γu, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨A, hA, hAC⟩ := Finset.mem_image.mp h2
      obtain ⟨γi, _, rfl⟩ := Finset.mem_image.mp hA
      have hEq : γi.val = γu.val := hc1u_uniq γu γi.val
        (Finset.mem_sdiff.mp γi.property).1 (hAC ▸ hA1leM γi)
      exact (Finset.mem_sdiff.mp γi.property).2 (hEq ▸ γu.property)
    have hS1_sub : S1u ∪ S1i ⊆ allCurves := by
      intro C hC; rcases Finset.mem_union.mp hC with h1 | h2
      · obtain ⟨γu, _, rfl⟩ := Finset.mem_image.mp h1; exact hc1u_m γu
      · obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp h2; exact (hU1info A hA).2.2.2.2.2.1
    have hdeg1_ge1 (C : K1_13_6_3.JetIdeal) (hC : C ∈ allCurves) : (1 : ℚ) ≤ MvPolynomial.affineDegree C := by
      obtain ⟨ZP, hZf, hCm⟩ := Finset.mem_biUnion.mp hC
      have hZm := (Finset.mem_filter.mp hZf).1; have hprop := (Finset.mem_filter.mp hZf).2
      have hz := Ideal.mem_minimalPrimesFinset.mp hZm
      have hCmin := Ideal.mem_minimalPrimesFinset.mp hCm
      let _ : ZP.IsPrime := hz.isPrime
      have hd := MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_add_one hprop hCmin
      have hZdim : K1_13_6_3.dimension ZP = 2 := (hloc ZP hz).1
      change K1_13_6_3.dimension C + 1 = K1_13_6_3.dimension ZP at hd
      exact one_le_affineDegree_of_dim_one C hCmin.isPrime.ne_top (by omega)
    let C₁ := K1_13_6_3.piecesOf U₁ (K1_13_6_3.marksOn Γ1i s) (fun _ _ _ h => (K1_13_6_3.mem_marksOn.mp h).1)
    have hΓ1i_sub : Γ1i ⊆ Γc := Finset.sdiff_subset.trans hΓ1_sub
    have hcurves : C₁.curves s := fun i => by
      let A := U₁.equivFin.symm i; have hAi := hU1info A.val A.property
      exact K1_13_6_3.curveSections_of_prime hAi.1 hAi.2.2.2.1
        (fun γ hγ => hdegΓ γ (hΓ1i_sub (K1_13_6_3.mem_marksOn.mp hγ).1))
        (hinjPt.mono fun γ hγ => hΓ1i_sub (K1_13_6_3.mem_marksOn.mp hγ).1)
        (fun γ hγ => (K1_13_6_3.mem_marksOn.mp hγ).2)
    have hpos1 : ∀ i, 0 < C₁.degree i := fun i => by
      let A := U₁.equivFin.symm i; have hAi := hU1info A.val A.property
      exact K1_13_6_3.degreeAllowance_pos hAi.1 hAi.2.2.2.2.1
    have hcap1 := Koala6978.Jet4.Case2C.pieces_curve_capacity_integral_78 C₁ (hmc78.mono hΓ1i_sub) hcurves hpos1
    have hcov1 : Γ1i ⊆ C₁.union := fun γ hγ => by
      let γ' : Γ1i := ⟨γ, hγ⟩
      have hAmem : fA1 γ' ∈ U₁ := Finset.mem_image.mpr ⟨γ', Finset.mem_attach _ _, rfl⟩
      exact Finset.mem_biUnion.mpr ⟨U₁.equivFin ⟨fA1 γ', hAmem⟩, Finset.mem_univ _, by
        simpa [C₁, K1_13_6_3.piecesOf] using hγA1 γ'⟩
    have hbiUnion_le : ∀ T : Finset K1_13_6_3.JetIdeal,
        ∑ C ∈ T.biUnion (fun S => (divisorIdeal S (K1_13_6.membershipTest (hOf S))).minimalPrimesFinset),
          MvPolynomial.affineDegree C ≤
        ∑ S ∈ T, ∑ C ∈ (divisorIdeal S (K1_13_6.membershipTest (hOf S))).minimalPrimesFinset,
          MvPolynomial.affineDegree C := by
      intro T; refine Finset.induction_on T (by simp) fun S t hS ih => ?_
      rw [Finset.biUnion_insert, Finset.sum_insert hS]
      have hsu := Finset.sum_union_inter
        (s₁ := (divisorIdeal S (K1_13_6.membershipTest (hOf S))).minimalPrimesFinset)
        (s₂ := t.biUnion fun S' => (divisorIdeal S' (K1_13_6.membershipTest (hOf S'))).minimalPrimesFinset)
        (f := MvPolynomial.affineDegree)
      have hnn : 0 ≤ ∑ C ∈ (divisorIdeal S (K1_13_6.membershipTest (hOf S))).minimalPrimesFinset ∩
          t.biUnion (fun S' => (divisorIdeal S' (K1_13_6.membershipTest (hOf S'))).minimalPrimesFinset),
          MvPolynomial.affineDegree C := Finset.sum_nonneg fun _ _ => MvPolynomial.affineDegree_nonneg _
      linarith
    have hdeg_eq : ∑ A ∈ U₁, MvPolynomial.affineDegree A = ∑ A ∈ U₁, MvPolynomial.affineDegree (K1_13_6_3.freshImage A) :=
      Finset.sum_congr rfl fun A hA => by
        have hAi := hU1info A hA; exact P0_9_6_3.curve_degree A hAi.1 hAi.2.1 hAi.2.2.2.1 hAi.2.2.1
    have hsum_allCurves : ∑ C ∈ allCurves, MvPolynomial.affineDegree C ≤
        ((1 + 2 * 133672 * (bF - 1) : ℕ) : ℚ) * ((bF * bQ1 : ℕ) : ℚ) := by
      calc ∑ C ∈ allCurves, MvPolynomial.affineDegree C
          ≤ ∑ ZP ∈ (intersectionIdeal F0 Q1).minimalPrimesFinset.filter (fun ZP => toGeneric (K1_13_6.membershipTest (hOf ZP)) ∉ ZP),
              ∑ C ∈ (divisorIdeal ZP (K1_13_6.membershipTest (hOf ZP))).minimalPrimesFinset, MvPolynomial.affineDegree C :=
            hbiUnion_le _
        _ ≤ ∑ ZP ∈ (intersectionIdeal F0 Q1).minimalPrimesFinset.filter (fun ZP => toGeneric (K1_13_6.membershipTest (hOf ZP)) ∉ ZP),
              ((1 + 2 * 133672 * (bF - 1) : ℕ) : ℚ) * MvPolynomial.affineDegree ZP := by
            refine Finset.sum_le_sum fun ZP hZf => ?_
            have hZm := (Finset.mem_filter.mp hZf).1; have hprop := (Finset.mem_filter.mp hZf).2
            let _ := (Ideal.mem_minimalPrimesFinset.mp hZm).isPrime
            have hmemDeg : (toGeneric (K1_13_6.membershipTest (hOf ZP))).totalDegree ≤ 1 + 2 * 133672 * (bF - 1) := by
              have h1 := (K1_13_6_3_6.totalDegree_toGeneric _).le.trans
                (P0_9_6_3.jetNumerator_degree (hOf_b ZP hZm) K1_13.taylorLength)
              have htl : K1_13.taylorLength = 133672 := by decide
              rwa [htl] at h1
            exact MvPolynomial.principalCut_sum_affineDegree_minimalPrimes_le hprop hmemDeg
        _ = ((1 + 2 * 133672 * (bF - 1) : ℕ) : ℚ) *
              ∑ ZP ∈ (intersectionIdeal F0 Q1).minimalPrimesFinset.filter (fun ZP => toGeneric (K1_13_6.membershipTest (hOf ZP)) ∉ ZP),
                MvPolynomial.affineDegree ZP := (Finset.mul_sum ..).symm
        _ ≤ ((1 + 2 * 133672 * (bF - 1) : ℕ) : ℚ) *
              ∑ ZP ∈ (intersectionIdeal F0 Q1).minimalPrimesFinset, MvPolynomial.affineDegree ZP :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun _ _ _ => MvPolynomial.affineDegree_nonneg _) (by positivity)
        _ ≤ ((1 + 2 * 133672 * (bF - 1) : ℕ) : ℚ) * ((bF * bQ1 : ℕ) : ℚ) :=
            mul_le_mul_of_nonneg_left hsum_min (by positivity)
    have htotQ1 : (Γ1u.card : ℚ) + 2 * (C₁.total : ℚ) ≤
        2 * ((1 + 2 * 133672 * (bF - 1) : ℕ) : ℚ) * ((bF * bQ1 : ℕ) : ℚ) := by
      have h1 : (Γ1u.card : ℚ) ≤ 2 * ∑ C ∈ S1u, MvPolynomial.affineDegree C := by
        rw [hcard1u, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.mul_sum]
        refine Finset.sum_le_sum fun C hC => ?_
        have := hdeg1_ge1 C (hS1_sub (Finset.mem_union_left _ hC)); push_cast; linarith
      have h2 : 2 * (C₁.total : ℚ) ≤ 2 * ∑ C ∈ S1i, MvPolynomial.affineDegree C := by
        calc 2 * (C₁.total : ℚ) ≤ 2 * ∑ A ∈ U₁, MvPolynomial.affineDegree A :=
              mul_le_mul_of_nonneg_left K1_13_6_3.piecesOf_le_degree (by positivity)
          _ = 2 * ∑ A ∈ U₁, MvPolynomial.affineDegree (K1_13_6_3.freshImage A) := by rw [hdeg_eq]
          _ = 2 * ∑ C ∈ S1i, MvPolynomial.affineDegree C := by rw [Finset.sum_image hinjU1]
      calc (Γ1u.card : ℚ) + 2 * (C₁.total : ℚ)
          ≤ 2 * ∑ C ∈ S1u, MvPolynomial.affineDegree C + 2 * ∑ C ∈ S1i, MvPolynomial.affineDegree C := add_le_add h1 h2
        _ = 2 * ∑ C ∈ S1u ∪ S1i, MvPolynomial.affineDegree C := by rw [← mul_add, Finset.sum_union hdisjS1]
        _ ≤ 2 * ∑ C ∈ allCurves, MvPolynomial.affineDegree C :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hS1_sub
              fun _ _ _ => MvPolynomial.affineDegree_nonneg _) (by positivity)
        _ ≤ 2 * (((1 + 2 * 133672 * (bF - 1) : ℕ) : ℚ) * ((bF * bQ1 : ℕ) : ℚ)) :=
            mul_le_mul_of_nonneg_left hsum_allCurves (by positivity)
        _ = _ := by ring
    have htotN1 : Γ1u.card + 2 * C₁.total ≤ 2 * (1 + 2 * 133672 * (bF - 1)) * (bF * bQ1) := by exact_mod_cast htotQ1
    have hle1i : Γ1i.card ≤ 2 * C₁.total := (Finset.card_le_card hcov1).trans hcap1
    omega
  omega

/-- Backward-compatible `TrueWeightLE ≤ 2,000,000,000` specialization of `continued_marks_sing_bound_sym3_76`. -/
theorem continued_marks_sing_bound_77 {w_msg : I → K} {Γ Γc : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w_msg Γ s) (hΓc_sub : Γc ⊆ Γ)
    (BadPairs : Finset (Row 4 × Row 4))
    (hBad : ∀ pq ∈ BadPairs, ∃ b_a j_a t_a : ℕ,
      Irreducible pq.1 ∧ InBox (shape pq.1) ⟨b_a, j_a, t_a⟩ ∧ 1 ≤ (shape pq.1).t ∧
      t_a < K1.p ∧ j_a < K1.p ∧ ¬ (j_a = 3 ∧ t_a = 1) ∧ ¬ pq.1 ∣ pq.2 ∧
      K1_13.TrueWeightLE pq.1 2000000000 ∧ K1_13.TrueWeightLE pq.2 2000000000)
    (hnot_g2 : ∀ γ ∈ Γc, γ ∉ GlobalDim2Cont Γ s BadPairs)
    (F0 Q1 : Row 4) (hF0 : Irreducible F0) (hF0t : 0 < (shape F0).t) (hndvd : ¬ F0 ∣ Q1)
    {bF bQ1 : ℕ} (hF0b : (shape F0).b ≤ bF) (hQ1b : (shape Q1).b ≤ bQ1)
    (hOf : K1_13_6_3.JetIdeal → Row 4)
    (hOf_b : ∀ ZP ∈ (intersectionIdeal F0 Q1).minimalPrimesFinset, (shape (hOf ZP)).b ≤ bF)
    (hΓc : ∀ γ ∈ Γc,
      ∃ (ZP : K1_13_6_3.JetIdeal) (hz : (intersectionIdeal F0 Q1).IsMinimalPrime ZP),
        toGeneric (hOf ZP) ∈ ZP ∧ toGeneric (separant (hOf ZP)) ∉ ZP ∧
        Invariant (hOf ZP) ZP ∧ ZP ≤ markIdeal (extend (s γ)) ∧
        atJet (separant (hOf ZP)) (extend (s γ)) ≠ 0 ∧
        (∃ pq ∈ BadPairs, intersectionIdeal pq.1 pq.2 ≤ ZP) ∧
        (toGeneric (K1_13_6.membershipTest (hOf ZP)) ∈ ZP ∨
          ∃ C : K1_13_6_3.JetIdeal,
            toGeneric (K1_13_6.membershipTest (hOf ZP)) ∉ ZP ∧
            (divisorIdeal ZP (K1_13_6.membershipTest (hOf ZP))).IsMinimalPrime C ∧
            Invariant (hOf ZP) C ∧ C ≤ markIdeal (extend (s γ)))) :
    Γc.card ≤ 2 * (1 + 2 * 133672 * (bF - 1)) * (bF * bQ1) + 2 * 133671 * (bF * bQ1) :=
  continued_marks_sing_bound_sym3_76 hm hΓc_sub BadPairs
    (fun pq hpq => by
      obtain ⟨b_a, j_a, t_a, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hBad pq hpq
      exact ⟨b_a, j_a, t_a, h1, h2, h3, h4, h5, h6, h7, h8, fun m hm => (h9 m hm).trans (by norm_num)⟩)
    hnot_g2 F0 Q1 hF0 hF0t hndvd hF0b hQ1b hOf hOf_b
    (fun γ hγ => by
      obtain ⟨ZP, hz, h1, h2, h3, h4, h5, ⟨pq, hpq, hle⟩, hcase⟩ := hΓc γ hγ
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, htw2⟩ := hBad pq hpq
      exact ⟨ZP, hz, h1, h2, h3, h4, h5, ⟨pq, hpq, hle, Or.inl htw2⟩, hcase⟩)

/-- Smooth continued-marks specialization of `continued_marks_sing_bound_sym3_76` (`hOf := fun _ => F`). -/
theorem continued_marks_tw10b_sym3_76 {w_msg : I → K} {Γ Γc : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w_msg Γ s) (hΓc_sub : Γc ⊆ Γ)
    (BadPairs : Finset (Row 4 × Row 4))
    (hBad : ∀ pq ∈ BadPairs, ∃ b_a j_a t_a : ℕ,
      Irreducible pq.1 ∧ InBox (shape pq.1) ⟨b_a, j_a, t_a⟩ ∧ 1 ≤ (shape pq.1).t ∧
      t_a < K1.p ∧ j_a < K1.p ∧ ¬ (j_a = 3 ∧ t_a = 1) ∧ ¬ pq.1 ∣ pq.2 ∧
      K1_13.TrueWeightLE pq.1 2000000000 ∧ K1_13.TrueWeightLE pq.2 5000000000)
    (hnot_g2 : ∀ γ ∈ Γc, γ ∉ GlobalDim2Cont Γ s BadPairs)
    (F Q1 : Row 4) (hF : Irreducible F) (hFt : 0 < (shape F).t) (hndvd : ¬ F ∣ Q1)
    {bF bQ1 : ℕ} (hFb : (shape F).b ≤ bF) (hQ1b : (shape Q1).b ≤ bQ1)
    (hΓc : ∀ γ ∈ Γc,
      ∃ (ZP : K1_13_6_3.JetIdeal) (hz : (intersectionIdeal F Q1).IsMinimalPrime ZP),
        toGeneric (separant F) ∉ ZP ∧
        Invariant F ZP ∧ ZP ≤ markIdeal (extend (s γ)) ∧
        atJet (separant F) (extend (s γ)) ≠ 0 ∧
        (∃ pq ∈ BadPairs, intersectionIdeal pq.1 pq.2 ≤ ZP ∧
          (K1_13.TrueWeightLE pq.2 2000000000 ∨ toGen pq.2 ∈ (ZP.comap genToGeo) ^ 3)) ∧
        (toGeneric (K1_13_6.membershipTest F) ∈ ZP ∨
          ∃ C : K1_13_6_3.JetIdeal,
            toGeneric (K1_13_6.membershipTest F) ∉ ZP ∧
            (divisorIdeal ZP (K1_13_6.membershipTest F)).IsMinimalPrime C ∧
            Invariant F C ∧ C ≤ markIdeal (extend (s γ)))) :
    Γc.card ≤ 2 * (1 + 2 * 133672 * (bF - 1)) * (bF * bQ1) + 2 * 133671 * (bF * bQ1) :=
  continued_marks_sing_bound_sym3_76 hm hΓc_sub BadPairs hBad hnot_g2 F Q1 hF hFt hndvd hFb hQ1b
    (fun _ => F) (fun _ _ => hFb) (fun γ hγ => by
      obtain ⟨ZP, hz, hsepZ, hinvZ, hZS, hsepS, hpq, hcase⟩ := hΓc γ hγ
      exact ⟨ZP, hz, hz.le (Ideal.subset_span (Or.inl rfl)), hsepZ, hinvZ, hZS, hsepS, hpq, hcase⟩)

/-- Convenience specialization of `continued_marks_sing_bound_77` for smooth continued marks (`hOf := fun _ => F`). -/
theorem continued_marks_tw10b_77 {w_msg : I → K} {Γ Γc : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w_msg Γ s) (hΓc_sub : Γc ⊆ Γ)
    (BadPairs : Finset (Row 4 × Row 4))
    (hBad : ∀ pq ∈ BadPairs, ∃ b_a j_a t_a : ℕ,
      Irreducible pq.1 ∧ InBox (shape pq.1) ⟨b_a, j_a, t_a⟩ ∧ 1 ≤ (shape pq.1).t ∧
      t_a < K1.p ∧ j_a < K1.p ∧ ¬ (j_a = 3 ∧ t_a = 1) ∧ ¬ pq.1 ∣ pq.2 ∧
      K1_13.TrueWeightLE pq.1 2000000000 ∧ K1_13.TrueWeightLE pq.2 2000000000)
    (hnot_g2 : ∀ γ ∈ Γc, γ ∉ GlobalDim2Cont Γ s BadPairs)
    (F Q1 : Row 4) (hF : Irreducible F) (hFt : 0 < (shape F).t) (hndvd : ¬ F ∣ Q1)
    {bF bQ1 : ℕ} (hFb : (shape F).b ≤ bF) (hQ1b : (shape Q1).b ≤ bQ1)
    (hΓc : ∀ γ ∈ Γc,
      ∃ (ZP : K1_13_6_3.JetIdeal) (hz : (intersectionIdeal F Q1).IsMinimalPrime ZP),
        toGeneric (separant F) ∉ ZP ∧
        Invariant F ZP ∧ ZP ≤ markIdeal (extend (s γ)) ∧
        atJet (separant F) (extend (s γ)) ≠ 0 ∧
        (∃ pq ∈ BadPairs, intersectionIdeal pq.1 pq.2 ≤ ZP) ∧
        (toGeneric (K1_13_6.membershipTest F) ∈ ZP ∨
          ∃ C : K1_13_6_3.JetIdeal,
            toGeneric (K1_13_6.membershipTest F) ∉ ZP ∧
            (divisorIdeal ZP (K1_13_6.membershipTest F)).IsMinimalPrime C ∧
            Invariant F C ∧ C ≤ markIdeal (extend (s γ)))) :
    Γc.card ≤ 2 * (1 + 2 * 133672 * (bF - 1)) * (bF * bQ1) + 2 * 133671 * (bF * bQ1) :=
  continued_marks_sing_bound_77 hm hΓc_sub BadPairs hBad hnot_g2 F Q1 hF hFt hndvd hFb hQ1b
    (fun _ => F) (fun _ _ => hFb) (fun γ hγ => by
      obtain ⟨ZP, hz, hsepZ, hinvZ, hZS, hsepS, hpq, hcase⟩ := hΓc γ hγ
      exact ⟨ZP, hz, hz.le (Ideal.subset_span (Or.inl rfl)), hsepZ, hinvZ, hZS, hsepS, hpq, hcase⟩)

end
end Koala6978.Jet4.Subcase2bSing

end

-- merged module: Jet4_Subcase2bBudgetsW17
section
set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 16000000
set_option maxRecDepth 50000

namespace Koala6978.Jet4.Subcase2bBudgets

open Koala6978.Jet4.Row4Bank8000 (symCount8000 layerNeed8000)
open Koala6978.Jet4.Row4Bank24000 (symCount24000 layerNeed24000)

private theorem w17_rect_kill_8K60_s0 :
    w17RectKillStep 9199 10667 4667 1390 symCount8000 1144 25 2 23913097986534 = (27, 619750434666413, false) := by
  decide +kernel

private theorem w17_rect_kill_8K60_s1 :
    w17RectKillStep 9199 10667 4667 1390 symCount8000 1144 25 27 619750434666413 = (52, 1164582064488221, false) := by
  decide +kernel

private theorem w17_rect_kill_8K60_s2 :
    w17RectKillLoop 9199 10667 4667 1390 symCount8000 1144 1450 52 1164582064488221 = (1438539339133550, true) := by
  decide +kernel

theorem w17_rect_kill_8K60 :
    checkW17RectKill 9199 10667 4667 1390 symCount8000 layerNeed8000 60 1144 = true := by
  unfold checkW17RectKill
  have hloop : w17RectKillLoop 9199 10667 4667 1390 symCount8000 1144 1500 2 symCount8000 = (1438539339133550, true) := by
    rw [w17RectKillLoop_step_eq (n := 25) (by omega) w17_rect_kill_8K60_s0]
    rw [w17RectKillLoop_step_eq (n := 25) (by omega) w17_rect_kill_8K60_s1]
    exact w17_rect_kill_8K60_s2
  rw [hloop]; decide

private theorem w17_rect_kill_8K30_s0 :
    w17RectKillStep 9199 10667 4667 1390 symCount8000 767 25 2 23913097986534 = (27, 621336683663732, false) := by
  decide +kernel

private theorem w17_rect_kill_8K30_s1 :
    w17RectKillStep 9199 10667 4667 1390 symCount8000 767 25 27 621336683663732 = (52, 1208432758438437, false) := by
  decide +kernel

private theorem w17_rect_kill_8K30_s2 :
    w17RectKillStep 9199 10667 4667 1390 symCount8000 767 25 52 1208432758438437 = (77, 1737024472233932, false) := by
  decide +kernel

private theorem w17_rect_kill_8K30_s3 :
    w17RectKillStep 9199 10667 4667 1390 symCount8000 767 25 77 1737024472233932 = (102, 2089891752281785, false) := by
  decide +kernel

private theorem w17_rect_kill_8K30_s4 :
    w17RectKillLoop 9199 10667 4667 1390 symCount8000 767 1400 102 2089891752281785 = (2155004022550494, true) := by
  decide +kernel

theorem w17_rect_kill_8K30 :
    checkW17RectKill 9199 10667 4667 1390 symCount8000 layerNeed8000 30 767 = true := by
  unfold checkW17RectKill
  have hloop : w17RectKillLoop 9199 10667 4667 1390 symCount8000 767 1500 2 symCount8000 = (2155004022550494, true) := by
    rw [w17RectKillLoop_step_eq (n := 25) (by omega) w17_rect_kill_8K30_s0]
    rw [w17RectKillLoop_step_eq (n := 25) (by omega) w17_rect_kill_8K30_s1]
    rw [w17RectKillLoop_step_eq (n := 25) (by omega) w17_rect_kill_8K30_s2]
    rw [w17RectKillLoop_step_eq (n := 25) (by omega) w17_rect_kill_8K30_s3]
    exact w17_rect_kill_8K30_s4
  rw [hloop]; decide

private theorem w17_rect_kill_24K22_s0 :
    w17RectKillStep 28799 32160 13920 4320 symCount24000 601 25 2 1911342284634230 = (27, 49694746608245242, false) := by
  decide +kernel

private theorem w17_rect_kill_24K22_s1 :
    w17RectKillStep 28799 32160 13920 4320 symCount24000 601 25 27 49694746608245242 = (52, 97474251040501312, false) := by
  decide +kernel

private theorem w17_rect_kill_24K22_s2 :
    w17RectKillStep 28799 32160 13920 4320 symCount24000 601 25 52 97474251040501312 = (77, 145231678031323833, false) := by
  decide +kernel

private theorem w17_rect_kill_24K22_s3 :
    w17RectKillStep 28799 32160 13920 4320 symCount24000 601 25 77 145231678031323833 = (102, 192921006841915154, false) := by
  decide +kernel

private theorem w17_rect_kill_24K22_s4 :
    w17RectKillStep 28799 32160 13920 4320 symCount24000 601 25 102 192921006841915154 = (127, 240454882032383993, false) := by
  decide +kernel

private theorem w17_rect_kill_24K22_s5 :
    w17RectKillStep 28799 32160 13920 4320 symCount24000 601 25 127 240454882032383993 = (152, 287691118409548373, false) := by
  decide +kernel

private theorem w17_rect_kill_24K22_s6 :
    w17RectKillStep 28799 32160 13920 4320 symCount24000 601 25 152 287691118409548373 = (177, 334419213109514524, false) := by
  decide +kernel

private theorem w17_rect_kill_24K22_s7 :
    w17RectKillStep 28799 32160 13920 4320 symCount24000 601 25 177 334419213109514524 = (202, 380346840850631448, false) := by
  decide +kernel

private theorem w17_rect_kill_24K22_s8 :
    w17RectKillStep 28799 32160 13920 4320 symCount24000 601 25 202 380346840850631448 = (227, 425086379556447226, false) := by
  decide +kernel

private theorem w17_rect_kill_24K22_s9 :
    w17RectKillStep 28799 32160 13920 4320 symCount24000 601 25 227 425086379556447226 = (252, 468141397075122813, false) := by
  decide +kernel

private theorem w17_rect_kill_24K22_s10 :
    w17RectKillStep 28799 32160 13920 4320 symCount24000 601 25 252 468141397075122813 = (277, 508893185793228416, false) := by
  decide +kernel

private theorem w17_rect_kill_24K22_s11 :
    w17RectKillStep 28799 32160 13920 4320 symCount24000 601 25 277 508893185793228416 = (302, 546587218230472458, false) := by
  decide +kernel

private theorem w17_rect_kill_24K22_s12 :
    w17RectKillStep 28799 32160 13920 4320 symCount24000 601 25 302 546587218230472458 = (327, 580319987353236711, false) := by
  decide +kernel

private theorem w17_rect_kill_24K22_s13 :
    w17RectKillStep 28799 32160 13920 4320 symCount24000 601 25 327 580319987353236711 = (352, 609077307180990165, false) := by
  decide +kernel

private theorem w17_rect_kill_24K22_s14 :
    w17RectKillStep 28799 32160 13920 4320 symCount24000 601 25 352 609077307180990165 = (377, 631877448233098240, false) := by
  decide +kernel

private theorem w17_rect_kill_24K22_s15 :
    w17RectKillStep 28799 32160 13920 4320 symCount24000 601 25 377 631877448233098240 = (402, 647713893052938988, false) := by
  decide +kernel

private theorem w17_rect_kill_24K22_s16 :
    w17RectKillStep 28799 32160 13920 4320 symCount24000 601 25 402 647713893052938988 = (427, 655841151515675708, false) := by
  decide +kernel

private theorem w17_rect_kill_24K22_s17 :
    w17RectKillLoop 28799 32160 13920 4320 symCount24000 601 1075 427 655841151515675708 = (656995654678193658, true) := by
  decide +kernel

theorem w17_rect_kill_24K22 :
    checkW17RectKill 28799 32160 13920 4320 symCount24000 layerNeed24000 22 601 = true := by
  unfold checkW17RectKill
  have hloop : w17RectKillLoop 28799 32160 13920 4320 symCount24000 601 1500 2 symCount24000 = (656995654678193658, true) := by
    rw [w17RectKillLoop_step_eq (n := 25) (by omega) w17_rect_kill_24K22_s0]
    rw [w17RectKillLoop_step_eq (n := 25) (by omega) w17_rect_kill_24K22_s1]
    rw [w17RectKillLoop_step_eq (n := 25) (by omega) w17_rect_kill_24K22_s2]
    rw [w17RectKillLoop_step_eq (n := 25) (by omega) w17_rect_kill_24K22_s3]
    rw [w17RectKillLoop_step_eq (n := 25) (by omega) w17_rect_kill_24K22_s4]
    rw [w17RectKillLoop_step_eq (n := 25) (by omega) w17_rect_kill_24K22_s5]
    rw [w17RectKillLoop_step_eq (n := 25) (by omega) w17_rect_kill_24K22_s6]
    rw [w17RectKillLoop_step_eq (n := 25) (by omega) w17_rect_kill_24K22_s7]
    rw [w17RectKillLoop_step_eq (n := 25) (by omega) w17_rect_kill_24K22_s8]
    rw [w17RectKillLoop_step_eq (n := 25) (by omega) w17_rect_kill_24K22_s9]
    rw [w17RectKillLoop_step_eq (n := 25) (by omega) w17_rect_kill_24K22_s10]
    rw [w17RectKillLoop_step_eq (n := 25) (by omega) w17_rect_kill_24K22_s11]
    rw [w17RectKillLoop_step_eq (n := 25) (by omega) w17_rect_kill_24K22_s12]
    rw [w17RectKillLoop_step_eq (n := 25) (by omega) w17_rect_kill_24K22_s13]
    rw [w17RectKillLoop_step_eq (n := 25) (by omega) w17_rect_kill_24K22_s14]
    rw [w17RectKillLoop_step_eq (n := 25) (by omega) w17_rect_kill_24K22_s15]
    rw [w17RectKillLoop_step_eq (n := 25) (by omega) w17_rect_kill_24K22_s16]
    exact w17_rect_kill_24K22_s17
  rw [hloop]; decide

private def treeAnchorRow4_60_c0 : RungNoAncTree :=
  (.splitJ 12 (.splitB 44 (.splitJ 7 (.leaf 0 1 1 1) (.leaf 0 1 1 1)) (.leaf 0 1 1 1)) (.splitB 45 (.leaf 0 1 1 1) (.leaf 0 1 1 1)))

private theorem treeAnchorRow4_60_c0_ok :
    checkRungZeroAncTree 375 30000000000 1 60 (10667, 4667, 0) 61 true 1 88 3 22 1 13 treeAnchorRow4_60_c0 = true := by
  decide +kernel

private def treeAnchorRow4_60_c1 : RungNoAncTree :=
  (.splitT 5 (.splitB 48 (.leaf 0 1 1 1) (.splitJ 27 (.leaf 0 1 1 1) (.leaf 0 1 1 1))) (.splitB 47 (.leaf 0 1 1 1) (.splitJ 27 (.leaf 0 1 1 1) (.leaf 0 1 1 1))))

private theorem treeAnchorRow4_60_c1_ok :
    checkRungZeroAncTree 375 30000000000 1 60 (10667, 4667, 0) 61 true 5 88 23 32 1 13 treeAnchorRow4_60_c1 = true := by
  decide +kernel

private def treeAnchorRow4_60_c2 : RungNoAncTree :=
  (.splitB 50 (.leaf 0 1 1 1) (.splitT 4 (.splitJ 37 (.leaf 0 1 1 1) (.leaf 0 1 1 1)) (.splitJ 37 (.leaf 0 1 1 1) (.leaf 0 1 1 1))))

private theorem treeAnchorRow4_60_c2_ok :
    checkRungZeroAncTree 375 30000000000 1 60 (10667, 4667, 0) 61 true 10 88 33 41 1 7 treeAnchorRow4_60_c2 = true := by
  decide +kernel

private def treeAnchorRow4_60_c3 : RungNoAncTree :=
  (.splitB 49 (.leaf 0 1 1 1) (.splitJ 37 (.leaf 0 1 1 1) (.leaf 0 1 1 1)))

private theorem treeAnchorRow4_60_c3_ok :
    checkRungZeroAncTree 375 30000000000 1 60 (10667, 4667, 0) 61 true 10 88 33 41 8 13 treeAnchorRow4_60_c3 = true := by
  decide +kernel

private def treeAnchorRow4_60_n4 : RungNoAncTree :=
  .splitT 7 treeAnchorRow4_60_c2 treeAnchorRow4_60_c3

private theorem treeAnchorRow4_60_n4_ok :
    checkRungZeroAncTree 375 30000000000 1 60 (10667, 4667, 0) 61 true 5 88 33 41 1 13 treeAnchorRow4_60_n4 = true := by
  unfold checkRungZeroAncTree treeAnchorRow4_60_n4; dsimp only
  rw [show max 33 (3 * 1) = 33 by rfl, show min 88 (375 - 7 * 33) = 88 by rfl,
      show min 41 ((375 - max 5 1) / 7) = 41 by rfl, show min 13 (41 / 3) = 13 by rfl,
      show max 5 (max 1 ((33 - 13 + 1) / 2)) = 10 by rfl]
  rw [treeAnchorRow4_60_c2_ok, treeAnchorRow4_60_c3_ok]; rfl

private def treeAnchorRow4_60_n5 : RungNoAncTree :=
  .splitJ 32 treeAnchorRow4_60_c1 treeAnchorRow4_60_n4

private theorem treeAnchorRow4_60_n5_ok :
    checkRungZeroAncTree 375 30000000000 1 60 (10667, 4667, 0) 61 true 1 88 23 41 1 13 treeAnchorRow4_60_n5 = true := by
  unfold checkRungZeroAncTree treeAnchorRow4_60_n5; dsimp only
  rw [show max 23 (3 * 1) = 23 by rfl, show min 88 (375 - 7 * 23) = 88 by rfl,
      show min 41 ((375 - max 1 1) / 7) = 41 by rfl, show min 13 (41 / 3) = 13 by rfl,
      show max 1 (max 1 ((23 - 13 + 1) / 2)) = 5 by rfl]
  rw [treeAnchorRow4_60_c1_ok, treeAnchorRow4_60_n4_ok]; rfl

private def treeAnchorRow4_60_n6 : RungNoAncTree :=
  .splitJ 22 treeAnchorRow4_60_c0 treeAnchorRow4_60_n5

private theorem treeAnchorRow4_60_n6_ok :
    checkRungZeroAncTree 375 30000000000 1 60 (10667, 4667, 0) 61 true 1 88 3 41 1 13 treeAnchorRow4_60_n6 = true := by
  unfold checkRungZeroAncTree treeAnchorRow4_60_n6; dsimp only
  rw [show max 3 (3 * 1) = 3 by rfl, show min 88 (375 - 7 * 3) = 88 by rfl,
      show min 41 ((375 - max 1 1) / 7) = 41 by rfl, show min 13 (41 / 3) = 13 by rfl,
      show max 1 (max 1 ((3 - 13 + 1) / 2)) = 1 by rfl]
  rw [treeAnchorRow4_60_c0_ok, treeAnchorRow4_60_n5_ok]; rfl

def treeAnchorRow4_60 : RungNoAncTree := treeAnchorRow4_60_n6

theorem treeAnchorRow4_60_ok :
    checkRungZeroAncTree 375 30000000000 1 60 (10667, 4667, 0) 61 true 1 88 3 41 1 13 treeAnchorRow4_60 = true :=
  treeAnchorRow4_60_n6_ok

end Koala6978.Jet4.Subcase2bBudgets

end

-- merged module: Jet4_Subcase2bSingRung
section
set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 2400000
set_option maxRecDepth 50000

/-!
# Single-Rectangle `W17` Kills & Unified Single-Factor Rung / `G_230` Handlers (`Jet4_Subcase2bSingRung`)

Proves with zero `sorry`:
1. **Section 1 (`W17` Single-Rectangle Kill & Kept-Surface Extraction):**
   - `box4Finset_subset_jetColumns8000`, `box4Finset_subset_jetColumns24000`,
   - `w17_rect_kill_sound`, `w17_extract_kept_surfaces`,
   - `w17_extract_8K60` (`≤ 1143`), `w17_extract_8K30` (`≤ 766`), `w17_extract_24K22` (`≤ 600`),
   - `isKeptSurface_of_geoKept_of_pair`, `isGeoKeptSurface_of_keptFactor`, `not_isGeoKeptSurface_cut_rung`.
2. **Section 2 (Pair Surface Cut, `uniq_sing`, & 5D BKK Rung Cores):**
   - `exists_surface_cut_of_pair`, `uniq_sing_card_le`,
   - `rung_bvp_core_77`, `rung_zsep_77`, `row1_pad_bound_77`,
   - `rung_ni_c1_77`, `rung_ni_c2_nos2_77`, `rung_enx_main_77`.
3. **Section 3 (Unified 4-Mode Zero-`cAnc` Rung Handler & `G_230 \ T1 → 8K@60` Handler):**
   - `rung_zeroAnc_factor_bound_77`: matches `rungZeroAncLeafCost` for ALL 4 modes (`0, 1, 2, 3`),
   - `g230_to_8k60_factor_bound_77`: matches `g230To8k60LeafCost` for strict modes `0` (`PR714@0`) and `1` (`8K@60`).
-/

namespace Koala6978.Jet4.Subcase2bSingRung

noncomputable section

open Finset MvPolynomial
open K1 (I K)
open K1_13 (Geom Row Shape shape InBox extend atJet OrderAt indexDegree)
open K1_13_2_2 (JetExp gradeWeight oldWeight)
open K1_13_6 (GenericField GeoField GeoJets toGeneric markIdeal separant intersectionIdeal
  divisorIdeal Invariant cycleLength)
open K1_13_6_2_4 (cylinder sectionIdeal pointIdeal oldEmbedding)
open K1_13_7_2 (liftLower lowerFlow eval_liftLower eval_lowerFlow)
open Koala6978.Jet4 (GeoJets5Alg toGenericField5)
open Koala6978.Jet4.AlgGeo (hasseDeriv multiOrder VanishesTo coeff_hasseDeriv shiftPoly_hasseDeriv
  exists_minimal_proper_hasse_cut)
open Koala6978.Jet4.Case2C (BJHCap Chamber3 Allowed3 bjhLiftedCap)
open Koala6978.Jet4.Descent (Messages6977 errors6977 incidenceGap6977 evalAlg5 jetPoint5Alg
  toAlg5 liftRow4To5 flowRow4To5 allowed3_mono cutCycle_bounds_77 orderAtPrime
  orderAtPrime_pderiv_ge cycleLength_ge_mul_orderAtPrime subcase2c_row1_bound)
open Koala6978.Jet4.Subcase2bCore (shape4 shape4_mul_eq linWeight MemSymbolicPower
  r7_symbolic_power_weight_bound_K1p)
open Koala6978.Jet4.Subcase2b (GenJets genToGeo toGen clearDenom_irred_genToRow4
  height_comap_genToGeo_eq)
open Koala6978.Jet4.Subcase2bRoute (bvpPoly bvpPoly_allowed3 mem_symPow_comap_of_vanishesTo)
open Koala6978.Jet4.Subcase2bRow4 (Bank4Data IsKeptSurface IsKeptFactor
  genToGeo_toGen cycleLength_comap_map_lt_p not_isKeptSurface_cut)
open Koala6978.Jet4.Subcase2bBoxUb (box4Finset checkFactorFailBox4Weff)
open Koala6978.Jet4.Subcase2b5D (bkk_4cut_gen_5D_bvp bkk_4cut_gen_5D_bvp_cov
  bkk_4cut_gen_5D_enext bkk_4cut_gen_5D_enext_cov bkk_4cut_bvp_5D_gen bkk_4cut_bvp_5D_gen_sub
  evalAlg5_oldEmbedding_5d atJet_eq_zero_of_orderAt_5d GlobalDim2Cont)
open Koala6978.Jet4.Subcase2bBudgets (bjhMixFast cdivNat bvpTerm enxTerm mainSharedCostBvp
  mainSharedCostEnx pureSingCost box4CardExact w17RectCandJ w17RectLb w17RectKillLoop
  checkW17RectKill w17_rect_kill_8K60 w17_rect_kill_8K30 w17_rect_kill_24K22
  bankCap singNiKCost rungZeroAncLeafCost g230To8k60LeafCost RungNoAncTree
  checkRungZeroAncTree checkRungZeroAncLeaf_sound checkBankWeff
  WMAX_8K60_RECT WMAX_8K30_RECT WMAX_24K22_RECT)
open Koala6978.Jet4.Subcase2bCase2aCut (IsGeoKeptSurface)
open Koala6978.Jet4.Subcase2bSing (separant_ne_zero_of_t_pos cyl_not_bound_77
  cycleLength_cut_ge_of_vanishesTo pure_sing_bound_77 mem_box4Finset_iff
  card_box4Finset_eq_box4CardExact finrank_sub_le_box4_rect sing_ni_k_bound_77
  sing_ni_k_bound_77_cov continued_marks_sing_bound_77 continued_marks_tw10b_77
  continued_marks_sing_bound_sym3_76 continued_marks_tw10b_sym3_76
  shape_separant_le shape_iter_separant_le shape_lowerFlow_le row4_allowed3_of_box
  flow_allowed3_of_box sing_prime_dichotomy toGen_irreducible_of_irred
  not_orderAt_two_of_separant_ne_zero exists_bank_cut_Weff exists_bank_cut_of_not_kept coeff3)
open scoped BigOperators

/-! ### Section 1: 100%-Sound Single-Rectangle `W17` Kill Bounds -/

theorem box4Finset_subset_jetColumns8000 {b0 j0 t0 : ℕ}
    (hb : b0 ≤ 9199) (hj : j0 ≤ 4667) (ht : t0 ≤ 1390) :
    box4Finset b0 j0 t0 ⊆ Koala6978.Jet4.Row4Bank8000.jetColumns8000 := by
  intro m hm
  have h := mem_box4Finset_iff.mp hm
  unfold Koala6978.Jet4.Row4Bank8000.jetColumns8000
  rw [Set.Finite.mem_toFinset]
  have hwg : m.weight gradeWeight = m 0 + m 1 + m 2 + m 3 := by
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_four]
    simp [gradeWeight]
  have hwo : m.weight oldWeight = m 1 + 2 * m 2 + 3 * m 3 := by
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_four]
    simp [oldWeight, mul_comm]
  refine ⟨by rw [hwg]; omega, by rw [hwo]; omega, by omega, ?_⟩
  rw [hwg]; unfold Koala6978.Jet4.Row4Bank8000.cap8000
  rw [ite_eq_left (by omega : m 0 + m 1 + m 2 + m 3 < 9200)]; omega

theorem box4Finset_subset_jetColumns24000 {b0 j0 t0 : ℕ}
    (hb : b0 ≤ 28799) (hj : j0 ≤ 13920) (ht : t0 ≤ 4320) :
    box4Finset b0 j0 t0 ⊆ Koala6978.Jet4.Row4Bank24000.jetColumns24000 := by
  intro m hm
  have h := mem_box4Finset_iff.mp hm
  unfold Koala6978.Jet4.Row4Bank24000.jetColumns24000
  rw [Set.Finite.mem_toFinset]
  have hwg : m.weight gradeWeight = m 0 + m 1 + m 2 + m 3 := by
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_four]
    simp [gradeWeight]
  have hwo : m.weight oldWeight = m 1 + 2 * m 2 + 3 * m 3 := by
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_four]
    simp [oldWeight, mul_comm]
  refine ⟨by rw [hwg]; omega, by rw [hwo]; omega, by omega, ?_⟩
  rw [hwg]; unfold Koala6978.Jet4.Row4Bank24000.cap24000
  rw [ite_eq_left (by omega : m 0 + m 1 + m 2 + m 3 < 28800)]; omega

private theorem finrank_le_sub_w17RectCandJ {cols : Finset JetExp} {Q0 J T sym L j0 : ℕ}
    (hcard : cols.card = sym)
    (hsub_rect : ∀ b0 j0' t0, b0 ≤ Q0 → j0' ≤ J → t0 ≤ T → box4Finset b0 j0' t0 ⊆ cols)
    {V : Submodule GenericField GenJets}
    (hV_le : V ≤ MvPolynomial.restrictSupport GenericField (cols : Set JetExp))
    (hno_small : ∀ f : GenJets, f ≠ 0 → f ∈ V → L ≤ linWeight 1 7 0 (shape4 f)) :
    Module.finrank GenericField ↥V ≤ sym - w17RectCandJ Q0 J T L j0 := by
  have _ : Module.Finite GenericField (MvPolynomial.restrictSupport GenericField (cols : Set JetExp)) :=
    MvPolynomial.restrictSupport_finite cols.finite_toSet
  have htriv : Module.finrank GenericField ↥V ≤ sym := by
    calc Module.finrank GenericField ↥V
        ≤ Module.finrank GenericField (MvPolynomial.restrictSupport GenericField (cols : Set JetExp)) :=
          Submodule.finrank_mono hV_le
      _ = cols.card := MvPolynomial.finrank_restrictSupport_finset (K := GenericField) cols
      _ = sym := hcard
  unfold w17RectCandJ; dsimp only
  split_ifs with h1 h2
  · simpa using htriv
  · have hle := finrank_sub_le_box4_rect hV_le h2
      (hsub_rect (min Q0 (L - 1 - 7 * min J (min Q0 j0))) (min J (min Q0 j0))
        (min T (min J (min Q0 j0) / 3)) (min_le_left _ _) (min_le_left _ _) (min_le_left _ _))
      (by omega) hno_small
    rwa [hcard] at hle
  · simpa using htriv

private theorem finrank_le_sub_w17RectLb {cols : Finset JetExp} {Q0 J T sym L : ℕ}
    (hcard : cols.card = sym) (hJQ0 : J ≤ Q0)
    (hsub_rect : ∀ b0 j0' t0, b0 ≤ Q0 → j0' ≤ J → t0 ≤ T → box4Finset b0 j0' t0 ⊆ cols)
    {V : Submodule GenericField GenJets}
    (hV_le : V ≤ MvPolynomial.restrictSupport GenericField (cols : Set JetExp))
    (hno_small : ∀ f : GenJets, f ≠ 0 → f ∈ V → L ≤ linWeight 1 7 0 (shape4 f)) :
    Module.finrank GenericField ↥V ≤ sym - min sym (w17RectLb Q0 J T L) := by
  have _ : Module.Finite GenericField (MvPolynomial.restrictSupport GenericField (cols : Set JetExp)) :=
    MvPolynomial.restrictSupport_finite cols.finite_toSet
  have htriv : Module.finrank GenericField ↥V ≤ sym := by
    calc Module.finrank GenericField ↥V
        ≤ Module.finrank GenericField (MvPolynomial.restrictSupport GenericField (cols : Set JetExp)) :=
          Submodule.finrank_mono hV_le
      _ = cols.card := MvPolynomial.finrank_restrictSupport_finset (K := GenericField) cols
      _ = sym := hcard
  suffices hraw : Module.finrank GenericField ↥V ≤ sym - w17RectLb Q0 J T L by omega
  unfold w17RectLb; dsimp only
  by_cases h0 : (L == 0) = true
  · rw [ite_eq_left h0]; simpa using htriv
  · rw [ite_eq_right h0]
    by_cases hfull : Q0 + 7 * J < L
    · rw [ite_eq_left hfull]
      have hle := finrank_sub_le_box4_rect hV_le hJQ0 (hsub_rect Q0 J T le_rfl le_rfl le_rfl)
        (by omega) hno_small
      rwa [hcard] at hle
    · rw [ite_eq_right hfull]
      have hcand (j0 : ℕ) := finrank_le_sub_w17RectCandJ hcard hsub_rect hV_le hno_small (j0 := j0)
      have hmax : ∀ a b : ℕ, Module.finrank GenericField ↥V ≤ sym - a →
          Module.finrank GenericField ↥V ≤ sym - b → Module.finrank GenericField ↥V ≤ sym - max a b := by
        intro a b ha hb; by_cases h : a ≤ b
        · rwa [max_eq_right h]
        · rwa [max_eq_left (by omega)]
      refine hmax _ _
        (hmax _ _ (hmax _ _ (hmax _ _ (hcand _) (hcand _)) (hmax _ _ (hcand _) (hcand _)))
                  (hmax _ _ (hmax _ _ (hcand _) (hcand _)) (hmax _ _ (hcand _) (hcand _))))
        (hmax _ _ (hmax _ _ (hmax _ _ (hcand _) (hcand _)) (hmax _ _ (hcand _) (hcand _)))
                  (hmax _ _ (hcand _) ?_))
      split_ifs
      · exact hcand _
      · simpa using htriv

/-- **100%-Sound Single-Rectangle `W17` Kill Theorem (`w17_rect_kill_sound`):**
    If `checkW17RectKill Q0 B J T sym need sh W_kill = true`, then NO layer family `V` inside `cols`
    achieving `need ≤ ∑_{r=1}^R finrank (V r)` can have `L_k ≤ linWeight 1 7 0 (shape4 f)` for all
    `k ≥ 2` and nonzero `f ∈ V (sh + k)`! -/
theorem w17_rect_kill_sound {cols : Finset JetExp} {Q0 B J T sym need sh W_kill R : ℕ}
    (hcard : cols.card = sym) (hJQ0 : J ≤ Q0) (hcols_box : ∀ m ∈ cols,
      m.weight gradeWeight ≤ B ∧ m.weight oldWeight ≤ J ∧ m 3 ≤ T)
    (hsub_rect : ∀ b0 j0' t0, b0 ≤ Q0 → j0' ≤ J → t0 ≤ T → box4Finset b0 j0' t0 ⊆ cols)
    (V : ℕ → Submodule GenericField GenJets)
    (hV_le : ∀ r, V r ≤ MvPolynomial.restrictSupport GenericField (cols : Set JetExp))
    (hV_need : need ≤ ∑ r ∈ Finset.Icc 1 R, Module.finrank GenericField ↥(V r))
    (hno_small : ∀ k, 2 ≤ k → ∀ f : GenJets, f ≠ 0 → f ∈ V (sh + k) →
      (k * W_kill + 1) / 2 ≤ linWeight 1 7 0 (shape4 f))
    (hchk : checkW17RectKill Q0 B J T sym need sh W_kill = true) :
    False := by
  have _ : Module.Finite GenericField (MvPolynomial.restrictSupport GenericField (cols : Set JetExp)) :=
    MvPolynomial.restrictSupport_finite cols.finite_toSet
  have htriv (r : ℕ) : Module.finrank GenericField ↥(V r) ≤ sym := by
    calc Module.finrank GenericField ↥(V r)
        ≤ Module.finrank GenericField (MvPolynomial.restrictSupport GenericField (cols : Set JetExp)) :=
          Submodule.finrank_mono (hV_le r)
      _ = cols.card := MvPolynomial.finrank_restrictSupport_finset (K := GenericField) cols
      _ = sym := hcard
  have hzero_of_gt : ∀ k, 2 ≤ k → B + 7 * J < (k * W_kill + 1) / 2 →
      Module.finrank GenericField ↥(V (sh + k)) = 0 := fun k hk hgt => by
    have hbot : V (sh + k) = ⊥ := by
      rw [eq_bot_iff]; intro f hfV; by_contra hf0
      have hLf := hno_small k hk f hf0 hfV
      have hfj := hV_le (sh + k) hfV
      have hfb : (shape4 f).b ≤ B := by
        simp only [shape4, MvPolynomial.totalDegree]
        refine Finset.sup_le fun m hm => ?_
        have hm' := (hcols_box m (Finset.mem_coe.mp ((MvPolynomial.mem_restrictSupport_iff GenericField).mp hfj hm))).1
        have hwg : m.weight gradeWeight = m.sum fun _ e => e := by
          rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp),
            Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_four, Fin.sum_univ_four]
          simp [gradeWeight]
        omega
      have hfj' : (shape4 f).j ≤ J := by
        simp only [shape4, MvPolynomial.weightedTotalDegree]
        refine Finset.sup_le fun m hm => ?_
        have hm' := (hcols_box m (Finset.mem_coe.mp ((MvPolynomial.mem_restrictSupport_iff GenericField).mp hfj hm))).2.1
        have hwo : m.weight oldWeight = Finsupp.weight (fun i : Fin 4 => i.val) m := by
          rw [Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp),
            Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_four, Fin.sum_univ_four]
          simp [oldWeight]
        omega
      unfold linWeight at hLf; omega
    rw [hbot]; exact finrank_bot _ _
  have hloop_sound : ∀ fuel k0 acc acc_end, 2 ≤ k0 →
      w17RectKillLoop Q0 B J T sym W_kill fuel k0 acc = (acc_end, true) →
      ∀ K_hi, acc + ∑ k ∈ Finset.Icc k0 K_hi, Module.finrank GenericField ↥(V (sh + k)) ≤ acc_end := by
    intro fuel; induction fuel with
    | zero => intro k0 acc acc_end _ h; simp [w17RectKillLoop] at h
    | succ fuel ih =>
      intro k0 acc acc_end hk0 h K_hi
      unfold w17RectKillLoop at h; dsimp only at h
      split_ifs at h with hgt
      · simp only [Prod.mk.injEq, and_true] at h; subst h
        have hsum0 : ∑ k ∈ Finset.Icc k0 K_hi, Module.finrank GenericField ↥(V (sh + k)) = 0 :=
          Finset.sum_eq_zero fun k hk => by
            have hk' := Finset.mem_Icc.mp hk
            have hmono : (k0 * W_kill + 1) / 2 ≤ (k * W_kill + 1) / 2 :=
              Nat.div_le_div_right (Nat.add_le_add_right (Nat.mul_le_mul_right W_kill hk'.1) 1)
            exact hzero_of_gt k (by omega) (lt_of_lt_of_le hgt hmono)
        rw [hsum0, add_zero]
      · have hstep := finrank_le_sub_w17RectLb hcard hJQ0 hsub_rect (hV_le (sh + k0)) (hno_small k0 hk0)
        by_cases hle : k0 ≤ K_hi
        · have hIcc : Finset.Icc k0 K_hi = insert k0 (Finset.Icc (k0 + 1) K_hi) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIcc, Finset.sum_insert (by simp)]
          have hih := ih (k0 + 1) (acc + (sym - min sym (w17RectLb Q0 J T ((k0 * W_kill + 1) / 2)))) acc_end (by omega) h K_hi
          omega
        · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, add_zero]
          have hih := ih (k0 + 1) (acc + (sym - min sym (w17RectLb Q0 J T ((k0 * W_kill + 1) / 2)))) acc_end (by omega) h 0
          rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, add_zero] at hih
          omega
  unfold checkW17RectKill at hchk; dsimp only at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  set res := w17RectKillLoop Q0 B J T sym W_kill 1500 2 sym
  have hres_eq : w17RectKillLoop Q0 B J T sym W_kill 1500 2 sym = (res.1, true) := by
    rcases h : res with ⟨a, b⟩; simp only [h] at hchk; rw [hchk.1] at h; exact h
  have htail := hloop_sound 1500 2 sym res.1 le_rfl hres_eq R
  have hhead : ∑ r ∈ Finset.Icc 1 (min R sh), Module.finrank GenericField ↥(V r) ≤ sh * sym := by
    calc ∑ r ∈ Finset.Icc 1 (min R sh), Module.finrank GenericField ↥(V r)
        ≤ ∑ _ ∈ Finset.Icc 1 (min R sh), sym := Finset.sum_le_sum fun r _ => htriv r
      _ = (Finset.Icc 1 (min R sh)).card * sym := by simp
      _ ≤ sh * sym := Nat.mul_le_mul_right sym (by simp)
  have htotal : ∑ r ∈ Finset.Icc 1 R, Module.finrank GenericField ↥(V r) ≤ sh * sym + res.1 := by
    by_cases hR : R ≤ sh
    · have : min R sh = R := min_eq_left hR
      rw [this] at hhead; omega
    · by_cases hR1 : R = sh + 1
      · subst hR1
        have hIcc : Finset.Icc 1 (sh + 1) = insert (sh + 1) (Finset.Icc 1 sh) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp)]
        have : min (sh + 1) sh = sh := min_eq_right (by omega)
        rw [this] at hhead
        have h1 := htriv (sh + 1)
        have h2 : sym ≤ res.1 := by
          have := hloop_sound 1500 2 sym res.1 le_rfl hres_eq 0
          rw [Finset.Icc_eq_empty (by decide), Finset.sum_empty, add_zero] at this; exact this
        omega
      · have hsplit1 : Finset.Icc 1 R = Finset.Icc 1 sh ∪ insert (sh + 1) (Finset.Icc (sh + 2) R) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert]; omega
        have hdisj : Disjoint (Finset.Icc 1 sh) (insert (sh + 1) (Finset.Icc (sh + 2) R)) :=
          Finset.disjoint_left.mpr fun x h1 h2 => by
            simp only [Finset.mem_Icc, Finset.mem_insert] at h1 h2; omega
        rw [hsplit1, Finset.sum_union hdisj, Finset.sum_insert (by simp)]
        have hsh_min : min R sh = sh := min_eq_right (by omega)
        rw [hsh_min] at hhead
        have hshift : ∑ r ∈ Finset.Icc (sh + 2) R, Module.finrank GenericField ↥(V r) =
            ∑ k ∈ Finset.Icc 2 (R - sh), Module.finrank GenericField ↥(V (sh + k)) := by
          refine Finset.sum_nbij (fun r => r - sh)
            (fun r hr => by simp only [Finset.mem_Icc] at hr ⊢; omega)
            (fun a ha b hb h => by simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb; dsimp only at h; omega)
            (fun k hk => ⟨sh + k, by simp only [Finset.mem_coe, Finset.mem_Icc] at hk ⊢; omega, by dsimp only; omega⟩)
            (fun r hr => by simp only [Finset.mem_Icc] at hr; rw [Nat.add_sub_cancel' (by omega)])
        rw [hshift]
        have hsub_tail : ∑ k ∈ Finset.Icc 2 (R - sh), Module.finrank GenericField ↥(V (sh + k)) ≤
            ∑ k ∈ Finset.Icc 2 R, Module.finrank GenericField ↥(V (sh + k)) :=
          Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right (by omega))
        have h1 := htriv (sh + 1)
        omega
  omega

/-- Product of coprime powers `F^{e F}` divides `f` in UFD `GenJets` when each `F^{e F} ∣ f`. -/
private theorem prod_pow_dvd_of_pairwise_not_assoc {L : List GenJets} {e : GenJets → ℕ} {f : GenJets}
    (hirr : ∀ F ∈ L, Irreducible F)
    (hpw : L.Pairwise fun A B => ¬ Associated A B)
    (hdvd : ∀ F ∈ L, F ^ e F ∣ f) :
    (L.map fun F => F ^ e F).prod ∣ f := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [List.pairwise_cons] at hpw
    rw [List.map_cons, List.prod_cons]
    have ha_irr := hirr a List.mem_cons_self
    have ha_dvd := hdvd a List.mem_cons_self
    have ht_dvd := ih (fun F hF => hirr F (List.mem_cons_of_mem _ hF)) hpw.2
      (fun F hF => hdvd F (List.mem_cons_of_mem _ hF))
    have hcop : IsRelPrime (a ^ e a) (t.map fun F => F ^ e F).prod := by
      refine IsRelPrime.pow_left ?_
      have hprod : ∀ l : List GenJets, (∀ F ∈ l, Irreducible F) → (∀ F ∈ l, ¬ Associated a F) →
          IsRelPrime a (l.map fun F => F ^ e F).prod := by
        intro l; induction l with
        | nil => intro _ _; simp [isRelPrime_one_right]
        | cons b tl ihtl =>
          intro hi hna
          rw [List.map_cons, List.prod_cons]
          refine IsRelPrime.mul_right ?_ (ihtl (fun F hF => hi F (List.mem_cons_of_mem _ hF))
            (fun F hF => hna F (List.mem_cons_of_mem _ hF)))
          refine IsRelPrime.pow_right ?_
          have hb_irr := hi b List.mem_cons_self
          exact (UniqueFactorizationMonoid.isRelPrime_iff_no_prime_factors ha_irr.ne_zero).mpr fun p hpa hpb hp => by
            have h1 := (ha_irr.dvd_iff.mp hpa).resolve_left hp.not_isUnit
            have h2 := (hb_irr.dvd_iff.mp hpb).resolve_left hp.not_isUnit
            exact hna b List.mem_cons_self (h1.trans h2.symm)
      exact hprod t (fun F hF => hirr F (List.mem_cons_of_mem _ hF)) hpw.1
    exact hcop.mul_dvd ha_dvd ht_dvd

private theorem shape4_one : shape4 (1 : GenJets) = ⟨0, 0, 0⟩ := by
  unfold shape4
  have h1 : MvPolynomial.totalDegree (1 : GenJets) = 0 := MvPolynomial.totalDegree_one
  have h2 : MvPolynomial.weightedTotalDegree (fun i : Fin 4 => i.val) (1 : GenJets) = 0 := by
    rw [MvPolynomial.weightedTotalDegree, MvPolynomial.support_one]; simp
  have h3 : MvPolynomial.degreeOf 3 (1 : GenJets) = 0 := MvPolynomial.degreeOf_one 3
  rw [h1, h2, h3]

/-- Lower bound on `linWeight 1 7 0 (shape4 f)` from `1×` factors `T1` (`F^{(k+1)/2} ∣ f`) and
    `2×` factors `T2` (`F^k ∣ f`) that are jointly pairwise non-associated irreducibles! -/
theorem w17_div_lower_bound {T1 T2 : List GenJets} {k : ℕ} {f : GenJets} (hf0 : f ≠ 0)
    (hirr1 : ∀ F ∈ T1, Irreducible F) (hirr2 : ∀ F ∈ T2, Irreducible F)
    (hpw : (T1 ++ T2).Pairwise fun A B => ¬ Associated A B)
    (hdvd1 : ∀ F ∈ T1, F ^ ((k + 1) / 2) ∣ f)
    (hdvd2 : ∀ F ∈ T2, F ^ k ∣ f) :
    (k * ((T1.map fun F => linWeight 1 7 0 (shape4 F)).sum +
          2 * (T2.map fun F => linWeight 1 7 0 (shape4 F)).sum) + 1) / 2 ≤
      linWeight 1 7 0 (shape4 f) := by
  classical
  let e (F : GenJets) : ℕ := if F ∈ T2 then k else (k + 1) / 2
  have hT1_not_T2 : ∀ F ∈ T1, F ∉ T2 := fun F hF1 hF2 => by
    have hdisj := List.pairwise_append.mp hpw
    exact hdisj.2.2 F hF1 F hF2 (Associated.refl F)
  have hdvd_all : ∀ F ∈ T1 ++ T2, F ^ e F ∣ f := fun F hF => by
    rcases List.mem_append.mp hF with h1 | h2
    · simp only [e, hT1_not_T2 F h1, ↓reduceIte]; exact hdvd1 F h1
    · simp only [e, h2, ↓reduceIte]; exact hdvd2 F h2
  have hirr_all : ∀ F ∈ T1 ++ T2, Irreducible F := fun F hF => by
    rcases List.mem_append.mp hF with h1 | h2
    · exact hirr1 F h1
    · exact hirr2 F h2
  have hprod_dvd := prod_pow_dvd_of_pairwise_not_assoc hirr_all hpw hdvd_all
  obtain ⟨R, hR⟩ := hprod_dvd
  have hP_ne : ∀ l : List GenJets, (∀ F ∈ l, Irreducible F) →
      (l.map fun F => F ^ e F).prod ≠ 0 ∧
      linWeight 1 7 0 (shape4 (l.map fun F => F ^ e F).prod) =
        (l.map fun F => e F * linWeight 1 7 0 (shape4 F)).sum := by
    intro l; induction l with
    | nil =>
      intro _; refine ⟨one_ne_zero, ?_⟩
      simp [shape4_one, linWeight]
    | cons a tl ihtl =>
      intro hi
      have ha_irr := hi a List.mem_cons_self
      have ha_pow : ∀ n : ℕ, a ^ n ≠ 0 ∧ linWeight 1 7 0 (shape4 (a ^ n)) = n * linWeight 1 7 0 (shape4 a) := by
        intro n; induction n with
        | zero => simp [shape4_one, linWeight]
        | succ m ihm =>
          rw [pow_succ]
          have hne := mul_ne_zero ihm.1 ha_irr.ne_zero
          have hmul := shape4_mul_eq ihm.1 ha_irr.ne_zero
          refine ⟨hne, ?_⟩
          have h2 := ihm.2
          unfold linWeight at h2 ⊢
          rw [hmul.1, hmul.2.1, Nat.add_mul, one_mul]; omega
      have htl := ihtl (fun F hF => hi F (List.mem_cons_of_mem _ hF))
      rw [List.map_cons, List.prod_cons, List.map_cons, List.sum_cons]
      have hmul := shape4_mul_eq (ha_pow (e a)).1 htl.1
      refine ⟨mul_ne_zero (ha_pow (e a)).1 htl.1, ?_⟩
      unfold linWeight at ha_pow htl ⊢
      rw [hmul.1, hmul.2.1]; have h1 := (ha_pow (e a)).2; omega
  have hP := hP_ne (T1 ++ T2) hirr_all
  have hR0 : R ≠ 0 := fun h0 => hf0 (by rw [hR, h0, mul_zero])
  have hmul := shape4_mul_eq hP.1 hR0
  rw [← hR] at hmul
  have hf_ge : ((T1 ++ T2).map fun F => e F * linWeight 1 7 0 (shape4 F)).sum ≤ linWeight 1 7 0 (shape4 f) := by
    rw [← hP.2]; unfold linWeight; rw [hmul.1, hmul.2.1]; omega
  have hsum_mul : ∀ (c : ℕ) (l : List GenJets),
      (l.map fun F => c * linWeight 1 7 0 (shape4 F)).sum =
        c * (l.map fun F => linWeight 1 7 0 (shape4 F)).sum := by
    intro c l; induction l with
    | nil => simp
    | cons a tl ih => simp [ih, mul_add]
  have hsum_split : ((T1 ++ T2).map fun F => e F * linWeight 1 7 0 (shape4 F)).sum =
      ((k + 1) / 2) * (T1.map fun F => linWeight 1 7 0 (shape4 F)).sum +
      k * (T2.map fun F => linWeight 1 7 0 (shape4 F)).sum := by
    rw [List.map_append, List.sum_append]
    have h1 : (T1.map fun F => e F * linWeight 1 7 0 (shape4 F)).sum =
        ((k + 1) / 2) * (T1.map fun F => linWeight 1 7 0 (shape4 F)).sum := by
      have hm : T1.map (fun F => e F * linWeight 1 7 0 (shape4 F)) =
          T1.map (fun F => ((k + 1) / 2) * linWeight 1 7 0 (shape4 F)) :=
        List.map_congr_left fun F hF => by simp only [e, hT1_not_T2 F hF, ↓reduceIte]
      rw [hm]; exact hsum_mul _ _
    have h2 : (T2.map fun F => e F * linWeight 1 7 0 (shape4 F)).sum =
        k * (T2.map fun F => linWeight 1 7 0 (shape4 F)).sum := by
      have hm : T2.map (fun F => e F * linWeight 1 7 0 (shape4 F)) =
          T2.map (fun F => k * linWeight 1 7 0 (shape4 F)) :=
        List.map_congr_left fun F hF => by simp only [e, hF, ↓reduceIte]
      rw [hm]; exact hsum_mul _ _
    rw [h1, h2]
  rw [hsum_split] at hf_ge
  have hk2 : k ≤ 2 * ((k + 1) / 2) := by omega
  have hmul1 : k * (T1.map fun F => linWeight 1 7 0 (shape4 F)).sum ≤
      2 * (((k + 1) / 2) * (T1.map fun F => linWeight 1 7 0 (shape4 F)).sum) := by
    calc k * (T1.map fun F => linWeight 1 7 0 (shape4 F)).sum
        ≤ (2 * ((k + 1) / 2)) * (T1.map fun F => linWeight 1 7 0 (shape4 F)).sum :=
          Nat.mul_le_mul_right _ hk2
      _ = 2 * (((k + 1) / 2) * (T1.map fun F => linWeight 1 7 0 (shape4 F)).sum) := by ring
  have hmul2 : k * ((T1.map fun F => linWeight 1 7 0 (shape4 F)).sum +
      2 * (T2.map fun F => linWeight 1 7 0 (shape4 F)).sum) ≤
      2 * (((k + 1) / 2) * (T1.map fun F => linWeight 1 7 0 (shape4 F)).sum +
        k * (T2.map fun F => linWeight 1 7 0 (shape4 F)).sum) := by
    calc k * ((T1.map fun F => linWeight 1 7 0 (shape4 F)).sum +
          2 * (T2.map fun F => linWeight 1 7 0 (shape4 F)).sum)
        = k * (T1.map fun F => linWeight 1 7 0 (shape4 F)).sum +
          2 * (k * (T2.map fun F => linWeight 1 7 0 (shape4 F)).sum) := by ring
      _ ≤ 2 * (((k + 1) / 2) * (T1.map fun F => linWeight 1 7 0 (shape4 F)).sum) +
          2 * (k * (T2.map fun F => linWeight 1 7 0 (shape4 F)).sum) := Nat.add_le_add_right hmul1 _
      _ = 2 * (((k + 1) / 2) * (T1.map fun F => linWeight 1 7 0 (shape4 F)).sum +
          k * (T2.map fun F => linWeight 1 7 0 (shape4 F)).sum) := by ring
  omega

/-- **100%-Sound `W17` Kept-Surface Factor Extraction (`w17_extract_kept_surfaces`):**
    Given ANY finite set `T : Finset (Ideal GeoJets)` of height-2 primes that are `IsKeptSurface B ZP`,
    extracts a list `fs : List (Row 4)` of irreducible `Row 4` polynomials (`Irreducible F ∧ Irreducible (toGen F)`)
    with `∑_{F ∈ fs} linWeight 1 7 0 (shape F) ≤ W_kill - 1` such that EVERY `ZP ∈ T` contains `toGeneric F`
    for some `F ∈ fs`! Uses `w17_rect_kill_sound` + `r7_symbolic_power_weight_bound_K1p`! -/
theorem w17_extract_kept_surfaces {Γ : Finset K} {s : K → Polynomial K} (B : Bank4Data Γ s)
    {Q0 W_kill : ℕ} (hcard : B.cols.card = B.symCount) (hJQ0 : B.box.j ≤ Q0)
    (hsub_rect : ∀ b0 j0' t0, b0 ≤ Q0 → j0' ≤ B.box.j → t0 ≤ B.box.t → box4Finset b0 j0' t0 ⊆ B.cols)
    (hchk : checkW17RectKill Q0 B.box.b B.box.j B.box.t B.symCount B.layerNeed B.shift W_kill = true)
    (hW_pos : 1 ≤ W_kill)
    (T : Finset (Ideal GeoJets))
    (hT : ∀ ZP ∈ T, ZP.IsPrime ∧ ZP.height = 2 ∧ IsKeptSurface B ZP) :
    ∃ fs : List (Row 4),
      (∀ F ∈ fs, Irreducible F ∧ Irreducible (toGen F)) ∧
      (fs.map fun F => linWeight 1 7 0 (shape F)).sum ≤ W_kill - 1 ∧
      ∀ ZP ∈ T, ∃ F ∈ fs, toGeneric F ∈ ZP := by
  classical
  have _ : CharP Geom K1.p := charP_of_injective_ringHom K1_13.embed.injective K1.p
  have _ : CharP (Polynomial Geom) K1.p :=
    charP_of_injective_ringHom (Polynomial.C_injective (R := Geom)) K1.p
  have _ : CharP GenericField K1.p :=
    charP_of_injective_ringHom (IsFractionRing.injective (Polynomial Geom) GenericField) K1.p
  have hex_g : ∃ g : GenJets, g ≠ 0 ∧ g ∈ (⨅ ZP ∈ T, ZP.comap genToGeo) ∧
      linWeight 1 7 0 (shape4 g) ≤ W_kill - 1 := by
    by_contra hno; push Not at hno
    have hmin : ∀ g ∈ (⨅ ZP ∈ T, ZP.comap genToGeo), g ≠ 0 → W_kill ≤ linWeight 1 7 0 (shape4 g) := by
      intro g hg hg0; have := hno g hg0 hg; omega
    let V (r : ℕ) : Submodule GenericField GenJets :=
      if hr : r ∈ Finset.Icc 1 B.maxOrder then B.U r else ⊥
    have hV_le : ∀ r, V r ≤ MvPolynomial.restrictSupport GenericField (B.cols : Set JetExp) := fun r => by
      dsimp only [V]; split_ifs with hr
      · intro f hf; exact (MvPolynomial.mem_restrictSupport_iff GenericField).mpr fun m hm =>
          Finset.mem_coe.mpr (B.hsupp r hr f hf hm)
      · exact bot_le
    have hV_need : B.layerNeed ≤ ∑ r ∈ Finset.Icc 1 B.maxOrder, Module.finrank GenericField ↥(V r) := by
      calc B.layerNeed
          ≤ ∑ r ∈ Finset.Icc 1 B.maxOrder, B.d r := B.hsum
        _ ≤ ∑ r ∈ Finset.Icc 1 B.maxOrder, Module.finrank GenericField ↥(V r) :=
            Finset.sum_le_sum fun r hr => by
              have hV_eq : V r = B.U r := dite_eq_left hr
              rw [← B.hfin r hr]
              exact le_of_eq (congrArg (fun S : Submodule GenericField GenJets => Module.finrank GenericField ↥S) hV_eq).symm
    have hcols_box : ∀ m ∈ B.cols, m.weight gradeWeight ≤ B.box.b ∧ m.weight oldWeight ≤ B.box.j ∧ m 3 ≤ B.box.t := by
      intro m hm
      have h := B.hcols_box m hm
      have hwg : m.weight gradeWeight = m.sum fun _ e => e := by
        rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp),
          Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_four, Fin.sum_univ_four]; simp [gradeWeight]
      have hwo : m.weight oldWeight = m.sum fun i e => i.val * e := by
        rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp),
          Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_four, Fin.sum_univ_four]
        simp [oldWeight, mul_comm]
      exact ⟨hwg ▸ h.1, hwo ▸ h.2.1, h.2.2⟩
    exact w17_rect_kill_sound hcard hJQ0 hcols_box hsub_rect V hV_le hV_need
      (fun k hk f hf0 hfV => by
        dsimp only [V] at hfV; split_ifs at hfV with hr
        · have hr' : B.shift + k ∈ Finset.Icc (B.shift + 1) B.maxOrder :=
            Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp hr).2⟩
          have hr7 := r7_symbolic_power_weight_bound_K1p (k := GenericField) T
            (fun ZP => ZP.comap genToGeo)
            (fun ZP hZP => by have _ := (hT ZP hZP).1; exact Ideal.IsPrime.comap genToGeo)
            (fun ZP hZP => by
              have hht := height_comap_genToGeo_eq (hT ZP hZP).1
              rw [hht, (hT ZP hZP).2.1])
            (W_b := 1) (W_j := 7) (W_t := 0) (C_W := W_kill) (r := k)
            hmin hf0
            (fun ZP hZP => by
              have _ := (hT ZP hZP).1
              have hsp := (hT ZP hZP).2.2 (B.shift + k) hr' f hfV (Ideal.IsPrime.comap genToGeo)
              rwa [Nat.add_sub_cancel_left] at hsp)
          omega
        · exfalso; simp at hfV; exact hf0 hfV)
      hchk
  obtain ⟨g, hg0, hg_mem, hg_w⟩ := hex_g
  -- Factor `g` in UFD `GenJets` and clear denominators of each irreducible factor to `Row 4`!
  let fac_ms := UniqueFactorizationMonoid.factors g
  obtain ⟨u_fac, hu_fac⟩ := UniqueFactorizationMonoid.factors_prod hg0
  have hfac_irr : ∀ p ∈ fac_ms.toList, Irreducible p := fun p hp =>
    UniqueFactorizationMonoid.irreducible_of_factor p (Multiset.mem_toList.mp hp)
  have hclear_list : ∀ l : List GenJets, (∀ p ∈ l, Irreducible p) →
      ∃ fs : List (Row 4),
        (∀ F ∈ fs, Irreducible F ∧ Irreducible (toGen F)) ∧
        (fs.map fun F => linWeight 1 7 0 (shape F)).sum = linWeight 1 7 0 (shape4 l.prod) ∧
        Associated (fs.map toGen).prod l.prod := by
    intro l; induction l with
    | nil =>
      intro _
      refine ⟨[], fun _ h => (List.not_mem_nil h).elim, ?_, Associated.refl 1⟩
      simp [shape4_one, linWeight]
    | cons p tl ih =>
      intro hi
      have hp_irr := hi p List.mem_cons_self
      obtain ⟨F, u, hF_irr, hu0, hF_eq, _, hF_sh⟩ := clearDenom_irred_genToRow4 hp_irr
      obtain ⟨fs', hfs'_irr, hfs'_sum, hfs'_ass⟩ := ih (fun q hq => hi q (List.mem_cons_of_mem _ hq))
      have hu_unit : IsUnit (MvPolynomial.C u : GenJets) :=
        (isUnit_iff_ne_zero.mpr hu0).map MvPolynomial.C
      have hF_ass : Associated (toGen F) p := by
        rw [hF_eq, mul_comm]
        exact (associated_mul_unit_right p _ hu_unit).symm
      have htoGen_irr : Irreducible (toGen F) := hF_ass.symm.irreducible hp_irr
      have htl_ne : tl.prod ≠ 0 := by
        apply List.prod_ne_zero
        intro h0; exact (hi 0 (List.mem_cons_of_mem _ h0)).ne_zero rfl
      have hmul := shape4_mul_eq hp_irr.ne_zero htl_ne
      refine ⟨F :: fs', ?_, ?_, ?_⟩
      · intro G hG; rcases List.mem_cons.mp hG with rfl | hG'
        · exact ⟨hF_irr, htoGen_irr⟩
        · exact hfs'_irr G hG'
      · rw [List.map_cons, List.sum_cons, List.prod_cons, hF_sh, hfs'_sum]
        unfold linWeight; rw [hmul.1, hmul.2.1]; omega
      · rw [List.map_cons, List.prod_cons, List.prod_cons]
        exact hF_ass.mul_mul hfs'_ass
  obtain ⟨fs, hfs_irr, hfs_sum, hfs_ass⟩ := hclear_list fac_ms.toList hfac_irr
  have hprod_eq : fac_ms.toList.prod = fac_ms.prod := Multiset.prod_toList fac_ms
  have hass_g : Associated (fs.map toGen).prod g := by
    rw [hprod_eq] at hfs_ass
    exact hfs_ass.trans ⟨u_fac, hu_fac⟩
  have hshape_g : shape4 (fac_ms.toList.prod) = shape4 g := by
    rw [hprod_eq]
    have hfac_ne : fac_ms.prod ≠ 0 := fun h0 => hg0 (by rw [← hu_fac, h0, zero_mul])
    have hu_ne : (u_fac : GenJets) ≠ 0 := u_fac.isUnit.ne_zero
    have hmul := shape4_mul_eq hfac_ne hu_ne
    rw [hu_fac] at hmul
    have hu_sh : shape4 (u_fac : GenJets) = ⟨0, 0, 0⟩ := by
      obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp u_fac.isUnit
      have hv0 : v ≠ 0 := fun h0 => one_ne_zero (by rw [← hv, h0, mul_zero])
      have hm := shape4_mul_eq hu_ne hv0; rw [hv, shape4_one] at hm
      rcases hsu : shape4 (u_fac : GenJets) with ⟨bu, ju, tu⟩
      rw [hsu] at hm; simp only at hm; congr <;> omega
    rcases hs1 : shape4 fac_ms.prod with ⟨b1, j1, t1⟩
    rcases hs2 : shape4 g with ⟨b2, j2, t2⟩
    rw [hs1, hs2, hu_sh] at hmul; simp only at hmul; congr <;> omega
  refine ⟨fs, hfs_irr, by rw [hfs_sum, hshape_g]; exact hg_w, fun ZP hZP => ?_⟩
  have hZp : ZP.IsPrime := (hT ZP hZP).1
  have hg_in_comap : g ∈ ZP.comap genToGeo := by
    have hle : (⨅ ZP' ∈ T, ZP'.comap genToGeo) ≤ ZP.comap genToGeo :=
      iInf₂_le ZP hZP
    exact hle hg_mem
  have hg_in : genToGeo g ∈ ZP := hg_in_comap
  obtain ⟨u, hu⟩ := hass_g.symm
  have hprod_in : (fs.map toGeneric).prod ∈ ZP := by
    have hmap_prod : genToGeo (fs.map toGen).prod = (fs.map toGeneric).prod := by
      rw [map_list_prod, List.map_map]
      congr 1; exact List.map_congr_left fun F _ => genToGeo_toGen F
    rw [← hmap_prod, ← hu, map_mul]
    exact Ideal.mul_mem_right _ ZP hg_in
  have hmem_l : ∃ q ∈ fs.map toGeneric, q ∈ ZP := by
    by_contra hall; push Not at hall
    have : ∀ l : List GeoJets, (∀ q ∈ l, q ∉ ZP) → l.prod ∉ ZP := by
      intro l; induction l with
      | nil => intro _; exact hZp.one_notMem
      | cons a tl ihtl =>
        intro h; rw [List.prod_cons]
        intro hmem
        rcases hZp.mem_or_mem hmem with ha | htl
        · exact h a List.mem_cons_self ha
        · exact ihtl (fun q hq => h q (List.mem_cons_of_mem _ hq)) htl
    exact this (fs.map toGeneric) hall hprod_in
  obtain ⟨_, hq_mem, hq_in⟩ := hmem_l
  obtain ⟨F, hF_mem, rfl⟩ := List.mem_map.mp hq_mem
  exact ⟨F, hF_mem, hq_in⟩

/-- **100%-Sound Joint `W17` Extraction with Pre-Extracted Kept Factors (`w17_extract_kept_surfaces_with_factors`):**
    Given ANY finite set `T : Finset (Ideal GeoJets)` of height-2 primes with `IsKeptSurface B ZP`
    AND a pairwise non-associated list `K_fac : List (Row 4)` of irreducible kept factors (`IsKeptFactor B (toGen F)`),
    extracts a list `fs : List (Row 4)` of irreducible factors with
      `∑_{F ∈ fs} W17(F) + 2 * ∑_{F ∈ K_fac} W17(F) ≤ W_kill - 1`
    such that EVERY `ZP ∈ T` contains `toGeneric F` for some `F ∈ K_fac` OR some `F ∈ fs`! -/
theorem w17_extract_kept_surfaces_with_factors {Γ : Finset K} {s : K → Polynomial K} (B : Bank4Data Γ s)
    {Q0 W_kill : ℕ} (hcard : B.cols.card = B.symCount) (hJQ0 : B.box.j ≤ Q0)
    (hsub_rect : ∀ b0 j0' t0, b0 ≤ Q0 → j0' ≤ B.box.j → t0 ≤ B.box.t → box4Finset b0 j0' t0 ⊆ B.cols)
    (hchk : checkW17RectKill Q0 B.box.b B.box.j B.box.t B.symCount B.layerNeed B.shift W_kill = true)
    (hW_pos : 1 ≤ W_kill)
    (T : Finset (Ideal GeoJets))
    (hT : ∀ ZP ∈ T, ZP.IsPrime ∧ ZP.height = 2 ∧ IsKeptSurface B ZP)
    (K_fac : List (Row 4))
    (hK_irr : ∀ F ∈ K_fac, Irreducible F ∧ Irreducible (toGen F))
    (hK_pw : K_fac.Pairwise fun A B => ¬ Associated (toGen A) (toGen B))
    (hK_kept : ∀ F ∈ K_fac, IsKeptFactor B (toGen F)) :
    ∃ fs : List (Row 4),
      (∀ F ∈ fs, Irreducible F ∧ Irreducible (toGen F)) ∧
      (fs.map fun F => linWeight 1 7 0 (shape F)).sum +
        2 * (K_fac.map fun F => linWeight 1 7 0 (shape F)).sum ≤ W_kill - 1 ∧
      ∀ ZP ∈ T, (∃ F ∈ K_fac, toGeneric F ∈ ZP) ∨ (∃ F ∈ fs, toGeneric F ∈ ZP) := by
  classical
  have _ : CharP Geom K1.p := charP_of_injective_ringHom K1_13.embed.injective K1.p
  have _ : CharP (Polynomial Geom) K1.p :=
    charP_of_injective_ringHom (Polynomial.C_injective (R := Geom)) K1.p
  have _ : CharP GenericField K1.p :=
    charP_of_injective_ringHom (IsFractionRing.injective (Polynomial Geom) GenericField) K1.p
  let T' := T.filter fun ZP => ∀ F ∈ K_fac, toGeneric F ∉ ZP
  let W_K := (K_fac.map fun F => linWeight 1 7 0 (shape F)).sum
  let K_gen := K_fac.map toGen
  have hK_gen_irr : ∀ p ∈ K_gen, Irreducible p := fun p hp => by
    obtain ⟨F, hF, rfl⟩ := List.mem_map.mp hp; exact (hK_irr F hF).2
  have hK_gen_pw : K_gen.Pairwise fun A B => ¬ Associated A B := List.pairwise_map.mpr hK_pw
  have hK_prod_dvd : ∀ k, 1 ≤ k → ∀ f, (∀ F ∈ K_fac, (toGen F) ^ k ∣ f) →
      (K_gen.map (fun p => p ^ k)).prod ∣ f := fun k _ f hdvd =>
    prod_pow_dvd_of_pairwise_not_assoc hK_gen_irr hK_gen_pw
      (fun p hp => by obtain ⟨F, hF, rfl⟩ := List.mem_map.mp hp; exact hdvd F hF)
  have hK_prod_w : ∀ k, (K_gen.map (fun p => p ^ k)).prod ≠ 0 ∧
      linWeight 1 7 0 (shape4 (K_gen.map (fun p => p ^ k)).prod) = k * W_K := fun k => by
    have haux : ∀ l : List (Row 4), (∀ F ∈ l, Irreducible (toGen F)) →
        ((l.map toGen).map (fun p => p ^ k)).prod ≠ 0 ∧
        linWeight 1 7 0 (shape4 ((l.map toGen).map (fun p => p ^ k)).prod) =
          k * (l.map fun F => linWeight 1 7 0 (shape F)).sum := by
      intro l; induction l with
      | nil => intro _; simp [shape4_one, linWeight]
      | cons F tl ih =>
        intro hi
        have hF_irr := hi F List.mem_cons_self
        have hF_pow_ne : (toGen F) ^ k ≠ 0 := pow_ne_zero k hF_irr.ne_zero
        have htl := ih (fun G hG => hi G (List.mem_cons_of_mem _ hG))
        rw [List.map_cons, List.map_cons, List.prod_cons, List.map_cons, List.sum_cons]
        refine ⟨mul_ne_zero hF_pow_ne htl.1, ?_⟩
        have hmul := shape4_mul_eq hF_pow_ne htl.1
        have hpow : ∀ n, (shape4 ((toGen F) ^ n)).b = n * (shape4 (toGen F)).b ∧
            (shape4 ((toGen F) ^ n)).j = n * (shape4 (toGen F)).j := by
          intro n; induction n with
          | zero => simp [shape4_one]
          | succ m ihm =>
            rw [pow_succ]
            have hm := shape4_mul_eq (pow_ne_zero m hF_irr.ne_zero) hF_irr.ne_zero
            rw [hm.1, hm.2.1, ihm.1, ihm.2]; constructor <;> ring
        have hp := hpow k
        have hshF := Koala6978.Jet4.Subcase2b.shape4_toGen F
        unfold linWeight at htl ⊢
        rw [hmul.1, hmul.2.1, hp.1, hp.2, hshF]
        have htl2 := htl.2
        linarith
    exact haux K_fac (fun F hF => (hK_irr F hF).2)
  have hK_prod_notMem : ∀ k, ∀ ZP ∈ T', (K_gen.map (fun p => p ^ k)).prod ∉ ZP.comap genToGeo := fun k ZP hZP => by
    have hZf := Finset.mem_filter.mp hZP
    have hZp : ZP.IsPrime := (hT ZP hZf.1).1
    have hPc : (ZP.comap genToGeo).IsPrime := Ideal.IsPrime.comap genToGeo
    intro hmem
    have haux : ∀ l : List (Row 4), (∀ F ∈ l, toGeneric F ∉ ZP) →
        ((l.map toGen).map (fun p => p ^ k)).prod ∉ ZP.comap genToGeo := by
      intro l; induction l with
      | nil => intro _; simpa using hPc.one_notMem
      | cons F tl ih =>
        intro hall hprod
        rw [List.map_cons, List.map_cons, List.prod_cons] at hprod
        rcases hPc.mem_or_mem hprod with h1 | h2
        · have hF_in : toGen F ∈ ZP.comap genToGeo := hPc.mem_of_pow_mem k h1
          have hF_geo : toGeneric F ∈ ZP := by rwa [Ideal.mem_comap, genToGeo_toGen] at hF_in
          exact hall F List.mem_cons_self hF_geo
        · exact ih (fun G hG => hall G (List.mem_cons_of_mem _ hG)) h2
    exact haux K_fac hZf.2 hmem
  -- Setup `V` and `hcols_box` once to invoke `w17_rect_kill_sound`
  let V (r : ℕ) : Submodule GenericField GenJets :=
    if hr : r ∈ Finset.Icc 1 B.maxOrder then B.U r else ⊥
  have hV_le : ∀ r, V r ≤ MvPolynomial.restrictSupport GenericField (B.cols : Set JetExp) := fun r => by
    dsimp only [V]; split_ifs with hr
    · intro f hf; exact (MvPolynomial.mem_restrictSupport_iff GenericField).mpr fun m hm =>
        Finset.mem_coe.mpr (B.hsupp r hr f hf hm)
    · exact bot_le
  have hV_need : B.layerNeed ≤ ∑ r ∈ Finset.Icc 1 B.maxOrder, Module.finrank GenericField ↥(V r) := by
    calc B.layerNeed
        ≤ ∑ r ∈ Finset.Icc 1 B.maxOrder, B.d r := B.hsum
      _ ≤ ∑ r ∈ Finset.Icc 1 B.maxOrder, Module.finrank GenericField ↥(V r) :=
          Finset.sum_le_sum fun r hr => by
            have hV_eq : V r = B.U r := dite_eq_left hr
            rw [← B.hfin r hr]
            exact le_of_eq (congrArg (fun S : Submodule GenericField GenJets => Module.finrank GenericField ↥S) hV_eq).symm
  have hcols_box : ∀ m ∈ B.cols, m.weight gradeWeight ≤ B.box.b ∧ m.weight oldWeight ≤ B.box.j ∧ m 3 ≤ B.box.t := by
    intro m hm
    have h := B.hcols_box m hm
    have hwg : m.weight gradeWeight = m.sum fun _ e => e := by
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp),
        Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_four, Fin.sum_univ_four]; simp [gradeWeight]
    have hwo : m.weight oldWeight = m.sum fun i e => i.val * e := by
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp),
        Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_four, Fin.sum_univ_four]
      simp [oldWeight, mul_comm]
    exact ⟨hwg ▸ h.1, hwo ▸ h.2.1, h.2.2⟩
  -- Step 1: `2 * W_K < W_kill` is forced by `w17_rect_kill_sound`!
  have h2WK_lt : 2 * W_K < W_kill := by
    by_contra hge; push Not at hge
    exact w17_rect_kill_sound hcard hJQ0 hcols_box hsub_rect V hV_le hV_need
      (fun k hk f hf0 hfV => by
        dsimp only [V] at hfV; split_ifs at hfV with hr
        · have hr' : B.shift + k ∈ Finset.Icc (B.shift + 1) B.maxOrder :=
            Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp hr).2⟩
          obtain ⟨q, hq⟩ := hK_prod_dvd k (by omega) f (fun F hF => by
            have h := hK_kept F hF (B.shift + k) hr' f hfV; rwa [Nat.add_sub_cancel_left] at h)
          have hq0 : q ≠ 0 := fun h0 => hf0 (by rw [hq, h0, mul_zero])
          have hP := hK_prod_w k
          have hmul := shape4_mul_eq hP.1 hq0
          have hfw : k * W_K ≤ linWeight 1 7 0 (shape4 f) := by
            rw [hq, ← hP.2]; unfold linWeight; rw [hmul.1, hmul.2.1]; omega
          have hkw : k * W_kill ≤ 2 * (k * W_K) := by
            calc k * W_kill ≤ k * (2 * W_K) := Nat.mul_le_mul_left k hge
              _ = 2 * (k * W_K) := by ring
          omega
        · exfalso; simp at hfV; exact hf0 hfV)
      hchk
  -- Step 2: `∃ g ∈ ⋂_{ZP ∈ T'} ZP.comap genToGeo` with `g ≠ 0` and `W17(g) + 2 * W_K ≤ W_kill - 1`!
  have hex_g : ∃ g : GenJets, g ≠ 0 ∧ g ∈ (⨅ ZP ∈ T', ZP.comap genToGeo) ∧
      linWeight 1 7 0 (shape4 g) + 2 * W_K ≤ W_kill - 1 := by
    by_contra hno; push Not at hno
    let C_W := W_kill - 2 * W_K
    have hmin : ∀ g ∈ (⨅ ZP ∈ T', ZP.comap genToGeo), g ≠ 0 → C_W ≤ linWeight 1 7 0 (shape4 g) := by
      intro g hg hg0; have := hno g hg0 hg; omega
    exact w17_rect_kill_sound hcard hJQ0 hcols_box hsub_rect V hV_le hV_need
      (fun k hk f hf0 hfV => by
        dsimp only [V] at hfV; split_ifs at hfV with hr
        · have hr' : B.shift + k ∈ Finset.Icc (B.shift + 1) B.maxOrder :=
            Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp hr).2⟩
          obtain ⟨q, hq⟩ := hK_prod_dvd k (by omega) f (fun F hF => by
            have h := hK_kept F hF (B.shift + k) hr' f hfV; rwa [Nat.add_sub_cancel_left] at h)
          have hq0 : q ≠ 0 := fun h0 => hf0 (by rw [hq, h0, mul_zero])
          have hP := hK_prod_w k
          have hmul := shape4_mul_eq hP.1 hq0
          have hr7 := r7_symbolic_power_weight_bound_K1p (k := GenericField) T'
            (fun ZP => ZP.comap genToGeo)
            (fun ZP hZP => by have _ := (hT ZP (Finset.mem_filter.mp hZP).1).1; exact Ideal.IsPrime.comap genToGeo)
            (fun ZP hZP => by
              have hTi := hT ZP (Finset.mem_filter.mp hZP).1
              rw [height_comap_genToGeo_eq hTi.1, hTi.2.1])
            (W_b := 1) (W_j := 7) (W_t := 0) (C_W := C_W) (r := k)
            hmin hq0
            (fun ZP hZP => by
              have hZf := Finset.mem_filter.mp hZP
              have _ : ZP.IsPrime := (hT ZP hZf.1).1
              have _ : (ZP.comap genToGeo).IsPrime := Ideal.IsPrime.comap genToGeo
              have hsp := (hT ZP hZf.1).2.2 (B.shift + k) hr' f hfV (Ideal.IsPrime.comap genToGeo)
              rw [Nat.add_sub_cancel_left, hq] at hsp
              unfold MemSymbolicPower at hsp ⊢
              rw [map_mul] at hsp
              have hu : IsUnit (algebraMap GenJets (Localization.AtPrime (ZP.comap genToGeo))
                  (K_gen.map (fun p => p ^ k)).prod) :=
                IsLocalization.map_units (Localization.AtPrime (ZP.comap genToGeo))
                  (⟨(K_gen.map (fun p => p ^ k)).prod, hK_prod_notMem k ZP hZP⟩ : (ZP.comap genToGeo).primeCompl)
              obtain ⟨v, hv⟩ := isUnit_iff_exists_inv'.mp hu
              have hmul_m := Ideal.mul_mem_left _ v hsp
              rwa [← mul_assoc, hv, one_mul] at hmul_m)
          have hfw : linWeight 1 7 0 (shape4 f) = k * W_K + linWeight 1 7 0 (shape4 q) := by
            rw [hq, ← hP.2]; unfold linWeight; rw [hmul.1, hmul.2.1]; omega
          have hdecomp : k * W_kill = 2 * (k * W_K) + k * C_W := by
            have h1 : W_kill = 2 * W_K + C_W := by dsimp only [C_W]; omega
            calc k * W_kill = k * (2 * W_K + C_W) := by rw [h1]
              _ = 2 * (k * W_K) + k * C_W := by ring
          omega
        · exfalso; simp at hfV; exact hf0 hfV)
      hchk
  obtain ⟨g, hg0, hg_mem, hg_w⟩ := hex_g
  -- Factor `g` in UFD `GenJets` and clear denominators of each irreducible factor to `Row 4`!
  let fac_ms := UniqueFactorizationMonoid.factors g
  obtain ⟨u_fac, hu_fac⟩ := UniqueFactorizationMonoid.factors_prod hg0
  have hfac_irr : ∀ p ∈ fac_ms.toList, Irreducible p := fun p hp =>
    UniqueFactorizationMonoid.irreducible_of_factor p (Multiset.mem_toList.mp hp)
  have hclear_list : ∀ l : List GenJets, (∀ p ∈ l, Irreducible p) →
      ∃ fs : List (Row 4),
        (∀ F ∈ fs, Irreducible F ∧ Irreducible (toGen F)) ∧
        (fs.map fun F => linWeight 1 7 0 (shape F)).sum = linWeight 1 7 0 (shape4 l.prod) ∧
        Associated (fs.map toGen).prod l.prod := by
    intro l; induction l with
    | nil =>
      intro _
      refine ⟨[], fun _ h => (List.not_mem_nil h).elim, ?_, Associated.refl 1⟩
      simp [shape4_one, linWeight]
    | cons p tl ih =>
      intro hi
      have hp_irr := hi p List.mem_cons_self
      obtain ⟨F, u, hF_irr, hu0, hF_eq, _, hF_sh⟩ := clearDenom_irred_genToRow4 hp_irr
      obtain ⟨fs', hfs'_irr, hfs'_sum, hfs'_ass⟩ := ih (fun q hq => hi q (List.mem_cons_of_mem _ hq))
      have hu_unit : IsUnit (MvPolynomial.C u : GenJets) :=
        (isUnit_iff_ne_zero.mpr hu0).map MvPolynomial.C
      have hF_ass : Associated (toGen F) p := by
        rw [hF_eq, mul_comm]
        exact (associated_mul_unit_right p _ hu_unit).symm
      have htoGen_irr : Irreducible (toGen F) := hF_ass.symm.irreducible hp_irr
      have htl_ne : tl.prod ≠ 0 := by
        apply List.prod_ne_zero
        intro h0; exact (hi 0 (List.mem_cons_of_mem _ h0)).ne_zero rfl
      have hmul := shape4_mul_eq hp_irr.ne_zero htl_ne
      refine ⟨F :: fs', ?_, ?_, ?_⟩
      · intro G hG; rcases List.mem_cons.mp hG with rfl | hG'
        · exact ⟨hF_irr, htoGen_irr⟩
        · exact hfs'_irr G hG'
      · rw [List.map_cons, List.sum_cons, List.prod_cons, hF_sh, hfs'_sum]
        unfold linWeight; rw [hmul.1, hmul.2.1]; omega
      · rw [List.map_cons, List.prod_cons, List.prod_cons]
        exact hF_ass.mul_mul hfs'_ass
  obtain ⟨fs, hfs_irr, hfs_sum, hfs_ass⟩ := hclear_list fac_ms.toList hfac_irr
  have hprod_eq : fac_ms.toList.prod = fac_ms.prod := Multiset.prod_toList fac_ms
  have hass_g : Associated (fs.map toGen).prod g := by
    rw [hprod_eq] at hfs_ass
    exact hfs_ass.trans ⟨u_fac, hu_fac⟩
  have hshape_g : shape4 (fac_ms.toList.prod) = shape4 g := by
    rw [hprod_eq]
    have hfac_ne : fac_ms.prod ≠ 0 := fun h0 => hg0 (by rw [← hu_fac, h0, zero_mul])
    have hu_ne : (u_fac : GenJets) ≠ 0 := u_fac.isUnit.ne_zero
    have hmul := shape4_mul_eq hfac_ne hu_ne
    rw [hu_fac] at hmul
    have hu_sh : shape4 (u_fac : GenJets) = ⟨0, 0, 0⟩ := by
      obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp u_fac.isUnit
      have hv0 : v ≠ 0 := fun h0 => one_ne_zero (by rw [← hv, h0, mul_zero])
      have hm := shape4_mul_eq hu_ne hv0; rw [hv, shape4_one] at hm
      rcases hsu : shape4 (u_fac : GenJets) with ⟨bu, ju, tu⟩
      rw [hsu] at hm; simp only at hm; congr <;> omega
    rcases hs1 : shape4 fac_ms.prod with ⟨b1, j1, t1⟩
    rcases hs2 : shape4 g with ⟨b2, j2, t2⟩
    rw [hs1, hs2, hu_sh] at hmul; simp only at hmul; congr <;> omega
  refine ⟨fs, hfs_irr, by rw [hfs_sum, hshape_g]; exact hg_w, fun ZP hZP => ?_⟩
  by_cases hK_hit : ∃ F ∈ K_fac, toGeneric F ∈ ZP
  · exact Or.inl hK_hit
  · right
    push Not at hK_hit
    have hZP' : ZP ∈ T' := Finset.mem_filter.mpr ⟨hZP, hK_hit⟩
    have hZp : ZP.IsPrime := (hT ZP hZP).1
    have hle : (⨅ ZP' ∈ T', ZP'.comap genToGeo) ≤ ZP.comap genToGeo := iInf₂_le ZP hZP'
    have hg_in : genToGeo g ∈ ZP := hle hg_mem
    obtain ⟨u, hu⟩ := hass_g.symm
    have hprod_in : (fs.map toGeneric).prod ∈ ZP := by
      have hmap_prod : genToGeo (fs.map toGen).prod = (fs.map toGeneric).prod := by
        rw [map_list_prod, List.map_map]
        congr 1; exact List.map_congr_left fun F _ => genToGeo_toGen F
      rw [← hmap_prod, ← hu, map_mul]
      exact Ideal.mul_mem_right _ ZP hg_in
    have hmem_l : ∃ q ∈ fs.map toGeneric, q ∈ ZP := by
      by_contra hall; push Not at hall
      have : ∀ l : List GeoJets, (∀ q ∈ l, q ∉ ZP) → l.prod ∉ ZP := by
        intro l; induction l with
        | nil => intro _; exact hZp.one_notMem
        | cons a tl ihtl =>
          intro h; rw [List.prod_cons]
          intro hmem
          rcases hZp.mem_or_mem hmem with ha | htl
          · exact h a List.mem_cons_self ha
          · exact ihtl (fun q hq => h q (List.mem_cons_of_mem _ hq)) htl
      exact this (fs.map toGeneric) hall hprod_in
    obtain ⟨_, hq_mem, hq_in⟩ := hmem_l
    obtain ⟨F, hF_mem, rfl⟩ := List.mem_map.mp hq_mem
    exact ⟨F, hF_mem, hq_in⟩

/-- **`8K@60` Joint `W17` Extraction with Pre-Extracted Kept Factors (`∑ W17(fs) + 2*∑ W17(K_fac) ≤ 1143`)!** -/
theorem w17_extract_8K60_with_factors {Γ : Finset K} {s : K → Polynomial K} (B : Bank4Data Γ s)
    (hB_box : B.box = ⟨10667, 4667, 1390⟩) (hB_cols : B.cols = Koala6978.Jet4.Row4Bank8000.jetColumns8000)
    (hB_sym : B.symCount = Koala6978.Jet4.Row4Bank8000.symCount8000)
    (hB_need : B.layerNeed = Koala6978.Jet4.Row4Bank8000.layerNeed8000) (hB_sh : B.shift = 60)
    (T : Finset (Ideal GeoJets))
    (hT : ∀ ZP ∈ T, ZP.IsPrime ∧ ZP.height = 2 ∧ IsKeptSurface B ZP)
    (K_fac : List (Row 4))
    (hK_irr : ∀ F ∈ K_fac, Irreducible F ∧ Irreducible (toGen F))
    (hK_pw : K_fac.Pairwise fun A B => ¬ Associated (toGen A) (toGen B))
    (hK_kept : ∀ F ∈ K_fac, IsKeptFactor B (toGen F)) :
    ∃ fs : List (Row 4),
      (∀ F ∈ fs, Irreducible F ∧ Irreducible (toGen F)) ∧
      (fs.map fun F => linWeight 1 7 0 (shape F)).sum +
        2 * (K_fac.map fun F => linWeight 1 7 0 (shape F)).sum ≤ WMAX_8K60_RECT ∧
      ∀ ZP ∈ T, (∃ F ∈ K_fac, toGeneric F ∈ ZP) ∨ (∃ F ∈ fs, toGeneric F ∈ ZP) :=
  w17_extract_kept_surfaces_with_factors B (Q0 := 9199) (W_kill := 1144)
    (by rw [hB_cols, hB_sym]; exact Koala6978.Jet4.Row4Bank8000.jetColumns8000_card)
    (by rw [hB_box]; decide)
    (fun b0 j0' t0 hb hj ht => by
      rw [hB_cols]; rw [hB_box] at hj ht; exact box4Finset_subset_jetColumns8000 hb hj ht)
    (by rw [hB_box, hB_sym, hB_need, hB_sh]; exact w17_rect_kill_8K60)
    (by decide) T hT K_fac hK_irr hK_pw hK_kept

/-- **`8K@30` Joint `W17` Extraction with Pre-Extracted Kept Factors (`∑ W17(fs) + 2*∑ W17(K_fac) ≤ 766`)!** -/
theorem w17_extract_8K30_with_factors {Γ : Finset K} {s : K → Polynomial K} (B : Bank4Data Γ s)
    (hB_box : B.box = ⟨10667, 4667, 1390⟩) (hB_cols : B.cols = Koala6978.Jet4.Row4Bank8000.jetColumns8000)
    (hB_sym : B.symCount = Koala6978.Jet4.Row4Bank8000.symCount8000)
    (hB_need : B.layerNeed = Koala6978.Jet4.Row4Bank8000.layerNeed8000) (hB_sh : B.shift = 30)
    (T : Finset (Ideal GeoJets))
    (hT : ∀ ZP ∈ T, ZP.IsPrime ∧ ZP.height = 2 ∧ IsKeptSurface B ZP)
    (K_fac : List (Row 4))
    (hK_irr : ∀ F ∈ K_fac, Irreducible F ∧ Irreducible (toGen F))
    (hK_pw : K_fac.Pairwise fun A B => ¬ Associated (toGen A) (toGen B))
    (hK_kept : ∀ F ∈ K_fac, IsKeptFactor B (toGen F)) :
    ∃ fs : List (Row 4),
      (∀ F ∈ fs, Irreducible F ∧ Irreducible (toGen F)) ∧
      (fs.map fun F => linWeight 1 7 0 (shape F)).sum +
        2 * (K_fac.map fun F => linWeight 1 7 0 (shape F)).sum ≤ WMAX_8K30_RECT ∧
      ∀ ZP ∈ T, (∃ F ∈ K_fac, toGeneric F ∈ ZP) ∨ (∃ F ∈ fs, toGeneric F ∈ ZP) :=
  w17_extract_kept_surfaces_with_factors B (Q0 := 9199) (W_kill := 767)
    (by rw [hB_cols, hB_sym]; exact Koala6978.Jet4.Row4Bank8000.jetColumns8000_card)
    (by rw [hB_box]; decide)
    (fun b0 j0' t0 hb hj ht => by
      rw [hB_cols]; rw [hB_box] at hj ht; exact box4Finset_subset_jetColumns8000 hb hj ht)
    (by rw [hB_box, hB_sym, hB_need, hB_sh]; exact w17_rect_kill_8K30)
    (by decide) T hT K_fac hK_irr hK_pw hK_kept

/-- **`8K@60` `W17` Kept-Surface Extraction (`≤ 1143`)!** -/
theorem w17_extract_8K60 {Γ : Finset K} {s : K → Polynomial K} (B : Bank4Data Γ s)
    (hB_box : B.box = ⟨10667, 4667, 1390⟩) (hB_cols : B.cols = Koala6978.Jet4.Row4Bank8000.jetColumns8000)
    (hB_sym : B.symCount = Koala6978.Jet4.Row4Bank8000.symCount8000)
    (hB_need : B.layerNeed = Koala6978.Jet4.Row4Bank8000.layerNeed8000) (hB_sh : B.shift = 60)
    (T : Finset (Ideal GeoJets))
    (hT : ∀ ZP ∈ T, ZP.IsPrime ∧ ZP.height = 2 ∧ IsKeptSurface B ZP) :
    ∃ fs : List (Row 4),
      (∀ F ∈ fs, Irreducible F ∧ Irreducible (toGen F)) ∧
      (fs.map fun F => linWeight 1 7 0 (shape F)).sum ≤ WMAX_8K60_RECT ∧
      ∀ ZP ∈ T, ∃ F ∈ fs, toGeneric F ∈ ZP :=
  w17_extract_kept_surfaces B (Q0 := 9199) (W_kill := 1144)
    (by rw [hB_cols, hB_sym]; exact Koala6978.Jet4.Row4Bank8000.jetColumns8000_card)
    (by rw [hB_box]; decide)
    (fun b0 j0' t0 hb hj ht => by
      rw [hB_cols]; rw [hB_box] at hj ht; exact box4Finset_subset_jetColumns8000 hb hj ht)
    (by rw [hB_box, hB_sym, hB_need, hB_sh]; exact w17_rect_kill_8K60)
    (by decide) T hT

/-- **`8K@30` `W17` Kept-Surface Extraction (`≤ 766`)!** -/
theorem w17_extract_8K30 {Γ : Finset K} {s : K → Polynomial K} (B : Bank4Data Γ s)
    (hB_box : B.box = ⟨10667, 4667, 1390⟩) (hB_cols : B.cols = Koala6978.Jet4.Row4Bank8000.jetColumns8000)
    (hB_sym : B.symCount = Koala6978.Jet4.Row4Bank8000.symCount8000)
    (hB_need : B.layerNeed = Koala6978.Jet4.Row4Bank8000.layerNeed8000) (hB_sh : B.shift = 30)
    (T : Finset (Ideal GeoJets))
    (hT : ∀ ZP ∈ T, ZP.IsPrime ∧ ZP.height = 2 ∧ IsKeptSurface B ZP) :
    ∃ fs : List (Row 4),
      (∀ F ∈ fs, Irreducible F ∧ Irreducible (toGen F)) ∧
      (fs.map fun F => linWeight 1 7 0 (shape F)).sum ≤ WMAX_8K30_RECT ∧
      ∀ ZP ∈ T, ∃ F ∈ fs, toGeneric F ∈ ZP :=
  w17_extract_kept_surfaces B (Q0 := 9199) (W_kill := 767)
    (by rw [hB_cols, hB_sym]; exact Koala6978.Jet4.Row4Bank8000.jetColumns8000_card)
    (by rw [hB_box]; decide)
    (fun b0 j0' t0 hb hj ht => by
      rw [hB_cols]; rw [hB_box] at hj ht; exact box4Finset_subset_jetColumns8000 hb hj ht)
    (by rw [hB_box, hB_sym, hB_need, hB_sh]; exact w17_rect_kill_8K30)
    (by decide) T hT

/-- **`24K@22` `W17` Kept-Surface Extraction (`≤ 600`)!** -/
theorem w17_extract_24K22 {Γ : Finset K} {s : K → Polynomial K} (B : Bank4Data Γ s)
    (hB_box : B.box = ⟨32160, 13920, 4320⟩) (hB_cols : B.cols = Koala6978.Jet4.Row4Bank24000.jetColumns24000)
    (hB_sym : B.symCount = Koala6978.Jet4.Row4Bank24000.symCount24000)
    (hB_need : B.layerNeed = Koala6978.Jet4.Row4Bank24000.layerNeed24000) (hB_sh : B.shift = 22)
    (T : Finset (Ideal GeoJets))
    (hT : ∀ ZP ∈ T, ZP.IsPrime ∧ ZP.height = 2 ∧ IsKeptSurface B ZP) :
    ∃ fs : List (Row 4),
      (∀ F ∈ fs, Irreducible F ∧ Irreducible (toGen F)) ∧
      (fs.map fun F => linWeight 1 7 0 (shape F)).sum ≤ WMAX_24K22_RECT ∧
      ∀ ZP ∈ T, ∃ F ∈ fs, toGeneric F ∈ ZP :=
  w17_extract_kept_surfaces B (Q0 := 28799) (W_kill := 601)
    (by rw [hB_cols, hB_sym]; exact Koala6978.Jet4.Row4Bank24000.jetColumns24000_card)
    (by rw [hB_box]; decide)
    (fun b0 j0' t0 hb hj ht => by
      rw [hB_cols]; rw [hB_box] at hj ht; exact box4Finset_subset_jetColumns24000 hb hj ht)
    (by rw [hB_box, hB_sym, hB_need, hB_sh]; exact w17_rect_kill_24K22)
    (by decide) T hT

/-- Bridge from `IsGeoKeptSurface B W` to `IsKeptSurface B W` for any minimal prime `W` of `(F, Q)`
    with `(shape F).b * (shape Q).b < K1.p`! -/
theorem isKeptSurface_of_geoKept_of_pair {Γ : Finset K} {s : K → Polynomial K}
    (B : Bank4Data Γ s) {F Q : Row 4}
    (hF : Irreducible F) (htF : 0 < (shape F).t) (hndvd : ¬ F ∣ Q)
    (hprod_lt : (shape F).b * (shape Q).b < K1.p)
    {W : Ideal GeoJets} (hWm : (intersectionIdeal F Q).IsMinimalPrime W)
    (hgeo : IsGeoKeptSurface B W) :
    W.height = 2 ∧ IsKeptSurface B W := by
  have hrel : IsRelPrime (toGeneric F) (toGeneric Q) := by
    apply (UniqueFactorizationMonoid.isRelPrime_iff_no_prime_factors (fun hz => hF.ne_zero
      (K1_13_7_2_1.geometric_injective 4 (by simpa [toGeneric] using hz)))).mpr
    intro r hrf hrq hr
    obtain ⟨a, ha, he⟩ := K1_13_7_2_1.comap_span_prime hr hF.ne_zero hrf
    have had {x : Row 4} (h : r ∣ toGeneric x) : a ∣ x := by
      apply Ideal.mem_span_singleton.mp; rw [← he]; exact Ideal.mem_span_singleton.mpr h
    rcases hF.dvd_iff.mp (had hrf) with hu | hass
    · exact ha.not_isUnit hu
    · exact hndvd (hass.dvd.trans (had hrq))
  have hWht : W.height = 2 :=
    K1_13_6_1_2.pair_height
      (fun hz0 => hF.ne_zero (K1_13_7_2_1.geometric_injective 4 (by simpa [toGeneric] using hz0)))
      hrel hWm
  obtain ⟨hloc, _⟩ := cutCycle_bounds_77 hF htF hndvd
  have hlen_lt : cycleLength (intersectionIdeal F Q) W hWm.isPrime < (K1.p : ℕ∞) :=
    lt_of_le_of_lt (hloc W hWm).2.2 (ENat.natCast_lt_natCast.mpr hprod_lt)
  have hlen_cm := cycleLength_comap_map_lt_p hWm hlen_lt
  refine ⟨hWht, fun r hr P hPU _ => ?_⟩
  exact mem_symPow_comap_of_vanishesTo hWm.isPrime hWht hlen_cm (hgeo r hr P hPU)

/-- Helper: `hasseDeriv` of `f^k * R` lies in `W` for all `multiOrder α < k` when `f ∈ W`! -/
private theorem vanishesTo_pow_mul_of_mem {W : Ideal GeoJets} {f R : GeoJets} (hfW : f ∈ W) :
    ∀ k : ℕ, VanishesTo W (f ^ k * R) k := by
  intro k
  have hf1 : VanishesTo W f 1 := fun α hα => by
    have hα0 : α = 0 := by
      ext i; by_contra hi
      have h1 : 1 ≤ α.sum (fun _ c => c) := by
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
        exact (Nat.pos_of_ne_zero hi).trans_le (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
      omega
    subst hα0; rwa [Koala6978.Jet4.AlgGeo.hasseDeriv_zero]
  have hpow : VanishesTo W (f ^ k) k := by
    simpa [mul_one] using Koala6978.Jet4.AlgGeo.vanishesTo_pow hf1 k
  have hR0 : VanishesTo W R 0 := fun _ h => absurd h (Nat.not_lt_zero _)
  simpa [add_zero] using Koala6978.Jet4.AlgGeo.vanishesTo_mul hpow hR0

/-- If `IsKeptFactor B (toGen F)` and `toGeneric F ∈ W`, then `IsGeoKeptSurface B W`! -/
theorem isGeoKeptSurface_of_keptFactor {Γ : Finset K} {s : K → Polynomial K}
    (B : Bank4Data Γ s) {F : Row 4} (hk : IsKeptFactor B (toGen F))
    {W : Ideal GeoJets} (hFW : toGeneric F ∈ W) :
    IsGeoKeptSurface B W := by
  intro r hr P hPU
  obtain ⟨R, hR⟩ := hk r hr P hPU
  have hgeoP : genToGeo P = toGeneric F ^ (r - B.shift) * genToGeo R := by
    rw [hR, map_mul, map_pow, genToGeo_toGen]
  rw [hgeoP]
  exact vanishesTo_pow_mul_of_mem hFW (r - B.shift)

private theorem inBox_of_supp_eq_r {Γ : Finset K} {s : K → Polynomial K}
    (B : Bank4Data Γ s) {r : ℕ} (hr : r ∈ Finset.Icc 1 B.maxOrder)
    {P : GenJets} (hPU : P ∈ B.U r) {Q : Row 4} (hsupp : Q.support = P.support) :
    InBox (shape Q) B.box := by
  refine ⟨?_, ?_, ?_⟩
  · change Q.totalDegree ≤ B.box.b
    rw [MvPolynomial.totalDegree]
    exact Finset.sup_le fun m hm => (B.hcols_box m (B.hsupp r hr P hPU (hsupp ▸ hm))).1
  · change indexDegree Q ≤ B.box.j
    unfold indexDegree
    exact Finset.sup_le fun m hm => (B.hcols_box m (B.hsupp r hr P hPU (hsupp ▸ hm))).2.1
  · change Q.degreeOf 3 ≤ B.box.t
    rw [MvPolynomial.degreeOf_eq_sup]
    exact Finset.sup_le fun m hm => (B.hcols_box m (B.hsupp r hr P hPU (hsupp ▸ hm))).2.2

/-- Direct `¬ IsGeoKeptSurface B_out W` cut extraction (`ZERO` `cycleLength < K1.p` needed!). -/
theorem not_isGeoKeptSurface_cut_rung {Γ : Finset K} {s : K → Polynomial K}
    (B_out : Bank4Data Γ s) {W : Ideal GeoJets} (hnot : ¬ IsGeoKeptSurface B_out W) :
    ∃ Q_Z : Row 4, InBox (shape Q_Z) B_out.box ∧ toGeneric Q_Z ∉ W ∧
      ∀ γ ∈ Γ, OrderAt Q_Z (extend (s γ)) (B_out.shift + 1) := by
  unfold IsGeoKeptSurface at hnot; push Not at hnot
  obtain ⟨r, hr, P, hPU, hnotv⟩ := hnot
  have hr_lo := (Finset.mem_Icc.mp hr).1
  have hr_hi := (Finset.mem_Icc.mp hr).2
  have hP0 : P ≠ 0 := fun h0 => hnotv (by rw [h0, map_zero]; intro α _; rw [map_zero]; exact W.zero_mem)
  obtain ⟨Q_orig, hQ0, hQsupp, ⟨c, hc0, hQgen⟩, hQord⟩ := B_out.hclear r (Finset.mem_Icc.mpr ⟨by omega, hr_hi⟩) P hPU hP0
  have hQbox : InBox (shape Q_orig) B_out.box :=
    inBox_of_supp_eq_r B_out (Finset.mem_Icc.mpr ⟨by omega, hr_hi⟩) hPU hQsupp
  have hnotv_Q : ¬ VanishesTo W (toGeneric Q_orig) (r - B_out.shift) := by
    intro hv; apply hnotv
    have hqeq : toGeneric Q_orig = MvPolynomial.C (algebraMap (Polynomial Geom) GeoField c) * genToGeo P := by
      rw [← genToGeo_toGen, hQgen, map_mul]
      unfold genToGeo; rw [MvPolynomial.map_C]
      rfl
    have hc_ne : algebraMap (Polynomial Geom) GeoField c ≠ 0 := by
      have h1 : algebraMap (Polynomial Geom) GenericField c ≠ 0 :=
        fun h0 => hc0 (IsFractionRing.injective (Polynomial Geom) GenericField (by simpa using h0))
      have h2 : algebraMap GenericField GeoField (algebraMap (Polynomial Geom) GenericField c) ≠ 0 :=
        fun h0 => h1 ((algebraMap GenericField GeoField).injective (by simpa using h0))
      exact h2
    intro α hα
    have h1 := hv α hα
    have hC_hd : hasseDeriv α (MvPolynomial.C (algebraMap (Polynomial Geom) GeoField c) * genToGeo P) =
        MvPolynomial.C (algebraMap (Polynomial Geom) GeoField c) * hasseDeriv α (genToGeo P) := by
      ext u
      rw [coeff_hasseDeriv, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul, coeff_hasseDeriv, mul_left_comm]
    rw [hqeq, hC_hd] at h1
    have h2 := Ideal.mul_mem_left W (MvPolynomial.C (algebraMap (Polynomial Geom) GeoField c)⁻¹) h1
    rwa [← mul_assoc, ← MvPolynomial.C_mul, inv_mul_cancel₀ hc_ne, map_one, one_mul] at h2
  obtain ⟨α, hα_lt, hα_not, _, _⟩ := exists_minimal_proper_hasse_cut hnotv_Q
  let Q_Z := hasseDeriv α Q_orig
  have hhd_eq : toGeneric Q_Z = hasseDeriv α (toGeneric Q_orig) :=
    Koala6978.Jet4.AlgGeo.hasseDeriv_map (f := K1_13_6.genericCoeffs) α Q_orig
  have hsupp_Z : ∀ m ∈ Q_Z.support, m + α ∈ Q_orig.support := fun m hm => by
    rw [MvPolynomial.mem_support_iff, coeff_hasseDeriv] at hm
    rw [MvPolynomial.mem_support_iff]; intro h0; exact hm (by rw [h0, mul_zero])
  have hbox_Z : InBox (shape Q_Z) B_out.box := by
    refine ⟨Finset.sup_le fun m hm => ?_, Finset.sup_le fun m hm => ?_, ?_⟩
    · have h1 := Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s.sum fun _ c => c) (hsupp_Z m hm)
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)] at h1
      exact (Nat.le_add_right _ _).trans (h1.trans hQbox.1)
    · have h1 := Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s.sum fun i c => i.val * c) (hsupp_Z m hm)
      rw [Finsupp.sum_add_index' (fun _ => Nat.mul_zero _) (fun _ _ _ => Nat.mul_add _ _ _)] at h1
      exact (Nat.le_add_right _ _).trans (h1.trans hQbox.2.1)
    · change Q_Z.degreeOf 3 ≤ B_out.box.t
      rw [MvPolynomial.degreeOf_eq_sup]
      refine Finset.sup_le fun m hm => ?_
      exact (by simp : m 3 ≤ (m + α) 3).trans
        ((Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s 3) (hsupp_Z m hm)).trans
          (by rw [← MvPolynomial.degreeOf_eq_sup]; exact hQbox.2.2))
  refine ⟨Q_Z, hbox_Z, by rwa [hhd_eq], fun γ hγ m hm => ?_⟩
  have hcomm : K1_13.shiftJet Q_Z (extend (s γ)) = hasseDeriv α (K1_13.shiftJet Q_orig (extend (s γ))) :=
    shiftPoly_hasseDeriv (K1_13.jet (extend (s γ))) α Q_orig
  rw [hcomm] at hm
  have hma : m + α ∈ (K1_13.shiftJet Q_orig (extend (s γ))).support := by
    rw [MvPolynomial.mem_support_iff, coeff_hasseDeriv] at hm
    rw [MvPolynomial.mem_support_iff]; intro h0; exact hm (by rw [h0, mul_zero])
  have hge := hQord γ hγ (m + α) hma
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)] at hge
  unfold multiOrder at hα_lt; omega

/-! ### Section 2: Pair Surface Cut, `uniq_sing`, & 4-Mode Unified Rung Handler -/

/-- Helper: `atJet (lowerFlow q) S = 0` from `atJet (liftLower q) S = 0`. -/
private theorem atJet_lowerFlow_eq_zero_r {q : Row 3} {S : Polynomial Geom}
    (hq : atJet (liftLower q) S = 0) : atJet (lowerFlow q) S = 0 := by
  let f_aux : Row 4 := MvPolynomial.X 3 - MvPolynomial.C (Polynomial.hasseDeriv 3 S)
  have haux0 : atJet f_aux S = 0 := by simp [f_aux, atJet, K1_13.jet]
  have haux_reg : K1_13_7.RegularAt f_aux S := by
    unfold K1_13_7.RegularAt
    have hpd : MvPolynomial.pderiv (3 : Fin 4) f_aux = 1 := by simp [f_aux, MvPolynomial.pderiv_X]
    rw [hpd]; simp [atJet]
  exact eval_lowerFlow (f := f_aux) haux0 haux_reg ((eval_liftLower q S).symm.trans hq)

/-- Helper: monotonic `bvpPoly_allowed3` keeping `{M k}` opaque to prevent unfolding `Finset.range 133442`. -/
private theorem bvpPoly_allowed3_mono_r {p : Shape} {g : Row 4} {c : BJHCap}
    (hp : K1_13_7_1.Chamber p) (ht : 1 ≤ p.t) (hG : InBox (shape g) p)
    {M k : ℕ} (hk : M ≤ k + 5)
    (h1 : (bjhLiftedCap p k).1 ≤ c.1) (h2 : (bjhLiftedCap p k).2.1 ≤ c.2.1) (h3 : (bjhLiftedCap p k).2.2 ≤ c.2.2)
    (x a : K) : ∀ m ∈ (bvpPoly M g k x a).support, Allowed3 c m :=
  fun m hm => allowed3_mono h1 h2 h3 (bvpPoly_allowed3 hp ht hG hk x a m hm)

/-- Helper: for any minimal prime `W` of `intersectionIdeal F Q` (`Irreducible F`, `0 < (shape F).t`,
    `¬ F ∣ Q`, `(shape F).b * (shape Q).b < K1.p`), proves `W.height = 2` and extracts `Q_Z` in `B_out.box`
    from `¬ IsKeptSurface B_out W`! -/
theorem exists_surface_cut_of_pair {Γ : Finset K} {s : K → Polynomial K}
    (B_out : Bank4Data Γ s) {F Q : Row 4}
    (hF : Irreducible F) (htF : 0 < (shape F).t) (hndvd : ¬ F ∣ Q)
    (hprod_lt : (shape F).b * (shape Q).b < K1.p)
    {W : Ideal GeoJets} (hWm : (intersectionIdeal F Q).IsMinimalPrime W)
    (hnot_kept : ¬ IsKeptSurface B_out W) :
    W.height = 2 ∧
    ∃ Q_Z : Row 4, InBox (shape Q_Z) B_out.box ∧ toGeneric Q_Z ∉ W ∧
      ∀ γ ∈ Γ, OrderAt Q_Z (extend (s γ)) (B_out.shift + 1) := by
  have hrel : IsRelPrime (toGeneric F) (toGeneric Q) := by
    apply (UniqueFactorizationMonoid.isRelPrime_iff_no_prime_factors (fun hz => hF.ne_zero
      (K1_13_7_2_1.geometric_injective 4 (by simpa [toGeneric] using hz)))).mpr
    intro r hrf hrq hr
    obtain ⟨a, ha, he⟩ := K1_13_7_2_1.comap_span_prime hr hF.ne_zero hrf
    have had {x : Row 4} (h : r ∣ toGeneric x) : a ∣ x := by
      apply Ideal.mem_span_singleton.mp; rw [← he]; exact Ideal.mem_span_singleton.mpr h
    rcases hF.dvd_iff.mp (had hrf) with hu | hass
    · exact ha.not_isUnit hu
    · exact hndvd (hass.dvd.trans (had hrq))
  have hWht : W.height = 2 :=
    K1_13_6_1_2.pair_height
      (fun hz0 => hF.ne_zero (K1_13_7_2_1.geometric_injective 4 (by simpa [toGeneric] using hz0)))
      hrel hWm
  obtain ⟨hloc, _⟩ := cutCycle_bounds_77 hF htF hndvd
  have hlen_lt : cycleLength (intersectionIdeal F Q) W hWm.isPrime < (K1.p : ℕ∞) :=
    lt_of_le_of_lt (hloc W hWm).2.2 (ENat.natCast_lt_natCast.mpr hprod_lt)
  have hlen_cm := cycleLength_comap_map_lt_p hWm hlen_lt
  exact ⟨hWht, not_isKeptSurface_cut B_out hWm.isPrime hWht hlen_cm hnot_kept⟩

private theorem one_le_affineDegree_of_dim_two_r (P : K1_13_6_3.JetIdeal) (hP : P ≠ ⊤)
    (hd : K1_13_6_3.dimension P = 2) : (1 : ℚ) ≤ MvPolynomial.affineDegree P := by
  let H := MvPolynomial.affineHilbertPolynomial P
  change H.natDegree = 2 at hd
  have he (x : ℚ) : H.eval x = H.coeff 0 + H.coeff 1 * x + H.coeff 2 * x ^ 2 := by
    rw [Polynomial.eval_eq_sum_range, hd]; norm_num [Finset.sum_range_succ]
  obtain ⟨n, hn⟩ := MvPolynomial.exists_eval_affineHilbertPolynomial P
  have h (j : ℕ) : H.eval ((n + j : ℕ) : ℚ) = MvPolynomial.affineHilbertFunction P (n + j) :=
    hn _ (Nat.le_add_right ..)
  have hdiff : 2 * H.coeff 2 = (MvPolynomial.affineHilbertFunction P (n + 2) : ℚ) -
      2 * (MvPolynomial.affineHilbertFunction P (n + 1) : ℚ) +
      (MvPolynomial.affineHilbertFunction P (n + 0) : ℚ) := by
    rw [← h 0, ← h 1, ← h 2, he, he, he]; push_cast; ring
  have hdeg : MvPolynomial.affineDegree P = 2 * H.coeff 2 := by
    change (H.natDegree.factorial : ℚ) * H.leadingCoeff = 2 * H.coeff 2
    rw [Polynomial.leadingCoeff, hd]; norm_num
  let z : ℤ := (MvPolynomial.affineHilbertFunction P (n + 2) : ℤ) -
    2 * (MvPolynomial.affineHilbertFunction P (n + 1) : ℤ) +
    (MvPolynomial.affineHilbertFunction P (n + 0) : ℤ)
  have hz : (z : ℚ) = MvPolynomial.affineDegree P := by
    rw [hdeg, hdiff]; push_cast [z]; rfl
  have hp : (0 : ℤ) < z := by
    have hpos : (0 : ℚ) < (z : ℚ) := by rw [hz]; exact MvPolynomial.affineDegree_pos hP
    exact_mod_cast hpos
  rw [← hz]; exact_mod_cast (show (1 : ℤ) ≤ z by omega)

/-- **Unique-Mark Singular Component Bound (`uniq_sing_card_le`):**
    At most `bf * bf` marks can lie on components `W ∈ MinPrimes(F, separant F)` that each hit `≤ 1` mark! -/
theorem uniq_sing_card_le {Γ Γ_u : Finset K} {s : K → Polynomial K}
    {F : Row 4} (hF : Irreducible F) {b1 j1 t1 : ℕ}
    (hF_box : InBox (shape F) ⟨b1, j1, t1⟩) (ht1 : 1 ≤ (shape F).t) (ht_lt : t1 < K1.p)
    (huniq : ∀ γ ∈ Γ_u, ∃ W ∈ (intersectionIdeal F (separant F)).minimalPrimesFinset,
      W ≤ markIdeal (extend (s γ)) ∧ ∀ γ' ∈ Γ_u, W ≤ markIdeal (extend (s γ')) → γ' = γ) :
    let pb := max b1 j1; let bf := max pb (max (j1 + 1) 5)
    Γ_u.card ≤ bf * bf := by
  classical
  dsimp only
  let pb := max b1 j1; let bf := max pb (max (j1 + 1) 5)
  have hsep_ne : separant F ≠ 0 := separant_ne_zero_of_t_pos ht1 (lt_of_le_of_lt hF_box.2.2 ht_lt)
  have hproper_sep : ¬ F ∣ separant F := by
    intro hdvd; obtain ⟨R, hR⟩ := hdvd
    have hR0 : R ≠ 0 := fun h0 => hsep_ne (by rw [hR, h0, mul_zero])
    have hdeg := MvPolynomial.degreeOf_mul_eq (n := (3 : Fin 4)) hF.ne_zero hR0
    rw [← hR] at hdeg
    have h1 := (shape_separant_le (⟨le_rfl, le_rfl, le_rfl⟩ : InBox (shape F) (shape F))).2.2
    dsimp only [shape] at h1 hdeg ht1 ⊢; omega
  obtain ⟨hloc, hsum_le⟩ := cutCycle_bounds_77 hF ht1 hproper_sep
  let S := (intersectionIdeal F (separant F)).minimalPrimesFinset
  have hcard_le_S : Γ_u.card ≤ S.card := by
    choose W_of hW_in hW_le hW_u using huniq
    have hinj : Set.InjOn (fun γ => if h : γ ∈ Γ_u then W_of γ h else ⊥) (Γ_u : Set K) := by
      intro a ha b hb heq
      simp only [Finset.mem_coe] at ha hb
      simp only [dite_eq_left ha, dite_eq_left hb] at heq
      have hle_b : W_of a ha ≤ markIdeal (extend (s b)) := heq ▸ hW_le b hb
      exact (hW_u a ha b hb hle_b).symm
    have hsub : Γ_u.image (fun γ => if h : γ ∈ Γ_u then W_of γ h else ⊥) ⊆ S := by
      intro W hW; obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hW
      simp only [dite_eq_left hγ]; exact hW_in γ hγ
    calc Γ_u.card
        = (Γ_u.image (fun γ => if h : γ ∈ Γ_u then W_of γ h else ⊥)).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ S.card := Finset.card_le_card hsub
  have hS_le : S.card ≤ (shape F).b * (shape (separant F)).b := by
    have hQ : (S.card : ℚ) ≤ ((shape F).b * (shape (separant F)).b : ℕ) := by
      calc (S.card : ℚ)
          = ∑ _ ∈ S, (1 : ℚ) := by simp
        _ ≤ ∑ W ∈ S, (K1_13_6_3.cycleWeight (intersectionIdeal F (separant F)) W : ℚ) *
              MvPolynomial.affineDegree W := by
            refine Finset.sum_le_sum fun W hW => ?_
            have hWm := Ideal.mem_minimalPrimesFinset.mp hW
            have hfin : cycleLength (intersectionIdeal F (separant F)) W hWm.isPrime ≠ ⊤ :=
              ne_top_of_le_ne_top (ENat.natCast_ne_top _) (hloc W hWm).2.2
            have hl1 : (1 : ℕ) ≤ K1_13_6_3.cycleWeight (intersectionIdeal F (separant F)) W := by
              unfold K1_13_6_3.cycleWeight
              rw [dite_eq_left hWm.isPrime]
              have hpos := (hloc W hWm).2.1
              have h1 := ENat.toNat_le_toNat hpos hfin
              simpa using h1
            have hl1q : (1 : ℚ) ≤ (K1_13_6_3.cycleWeight (intersectionIdeal F (separant F)) W : ℚ) := by
              exact_mod_cast hl1
            have hd1 : (1 : ℚ) ≤ MvPolynomial.affineDegree W :=
              one_le_affineDegree_of_dim_two_r W hWm.isPrime.ne_top (hloc W hWm).1
            nlinarith
        _ ≤ ((shape F).b * (shape (separant F)).b : ℕ) := hsum_le
    exact_mod_cast hQ
  have hsh_s := shape_separant_le hF_box
  have hbF : (shape F).b ≤ bf := hF_box.1.trans (by dsimp only [bf, pb]; omega)
  have hbs : (shape (separant F)).b ≤ bf := hsh_s.1.trans (by dsimp only [bf, pb]; omega)
  exact hcard_le_S.trans (hS_le.trans (Nat.mul_le_mul hbF hbs))

/-- **Unified Rung BVP Core (`rung_bvp_core_77`):**
    Handles BOTH Mode 0 (`Q₁ = Q_sm, we_in = 1`) AND Mode 1 (`Q₁ = Q_in, we_in = we`) in ONE theorem! -/
theorem rung_bvp_core_77 {w_msg : I → K} {Γ Γ_lo : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w_msg Γ s) (hsub : Γ_lo ⊆ Γ)
    {F : Row 4} (hF : Irreducible F) {b1 j1 t1 : ℕ}
    (hF_box : InBox (shape F) ⟨b1, j1, t1⟩) (ht1 : 1 ≤ (shape F).t) (hj_lt : j1 < K1.p)
    (hb1 : 1 ≤ b1) (hj3 : 3 ≤ j1) (ht1_ge : 1 ≤ t1) (h3t : 3 * t1 ≤ j1)
    (hno_sing_r1 : (j1 = 3 ∧ t1 = 1) → ∀ γ ∈ Γ_lo, atJet (separant F) (extend (s γ)) ≠ 0)
    {Q₁ : Row 4} (hproper₁ : ¬ F ∣ Q₁) {c1 : BJHCap} (hch1 : Chamber3 c1) (hc1_t0 : c1.2.2 = 0)
    (hQ₁_box : (shape Q₁).b ≤ c1.1 ∧ (shape Q₁).j ≤ c1.2.1)
    {c_out : BJHCap} (hch_out : Chamber3 c_out) (hc_out_t0 : c_out.2.2 = 0)
    {we_in lZ_out : ℕ} (hwe : 1 ≤ we_in) (hlZ : 1 ≤ lZ_out)
    (Surfaces_in : Finset (Ideal GeoJets))
    (hSurf_sub : Surfaces_in ⊆ (intersectionIdeal F Q₁).minimalPrimesFinset)
    (hSurf_cov : ∀ γ ∈ Γ_lo, ∃ W ∈ Surfaces_in, W ≤ markIdeal (extend (s γ)))
    (hW_cut : ∀ W (hWin : W ∈ Surfaces_in), (∃ γ ∈ Γ_lo, W ≤ markIdeal (extend (s γ))) →
      (we_in : ℕ∞) ≤ cycleLength (intersectionIdeal F Q₁) W
        (Ideal.mem_minimalPrimesFinset.mp (hSurf_sub hWin)).isPrime ∧
      ∃ Q_W : Row 4, (shape Q_W).b ≤ c_out.1 ∧ (shape Q_W).j ≤ c_out.2.1 ∧ toGeneric Q_W ∉ W ∧
        ∀ γ ∈ Γ_lo, W ≤ markIdeal (extend (s γ)) → OrderAt Q_W (extend (s γ)) lZ_out) :
    let pb := max b1 j1; let bf := max pb (max (j1 + 1) 5); let jf := max j1 4
    let c0 : BJHCap := (bf, jf, 0)
    let c2_s : BJHCap := (max bf (jf + 2), jf + 2, 1)
    let c4b : BJHCap := bjhLiftedCap ⟨pb, j1, t1⟩ 133437
    let c4_s2 : BJHCap := bjhLiftedCap ⟨max pb (j1 + 1), j1 + 1, 1⟩ 133437
    let c4_u : BJHCap := (max c4b.1 c4_s2.1, max c4b.2.1 c4_s2.2.1, max c4b.2.2 c4_s2.2.2)
    Γ_lo.card ≤
      bvpTerm c0 c1 c2_s c_out c4_u (we_in * lZ_out) +
      cdivNat (bjhMixFast c0 c1 c2_s c_out c0) (13824 * we_in * lZ_out) +
      cdivNat (bjhMixFast c0 c1 c2_s c_out c_out) (13824 * we_in) := by
  classical
  dsimp only
  let pb := max b1 j1; let bf := max pb (max (j1 + 1) 5); let jf := max j1 4
  let c0 : BJHCap := (bf, jf, 0)
  let c2_s : BJHCap := (max bf (jf + 2), jf + 2, 1)
  let p_f : Shape := ⟨pb, j1, t1⟩
  let p_s2 : Shape := ⟨max pb (j1 + 1), j1 + 1, 1⟩
  let c4b : BJHCap := bjhLiftedCap p_f 133437
  let c4_s2 : BJHCap := bjhLiftedCap p_s2 133437
  let c4_u : BJHCap := (max c4b.1 c4_s2.1, max c4b.2.1 c4_s2.2.1, max c4b.2.2 c4_s2.2.2)
  have hch0 : Chamber3 c0 := ⟨by dsimp only [c0, jf]; omega, by dsimp only [c0, bf, jf, pb]; omega⟩
  have hch2 : Chamber3 c2_s := ⟨by dsimp only [c2_s, jf]; omega, by dsimp only [c2_s, bf, jf]; omega⟩
  have hp_f : K1_13_7_1.Chamber p_f := ⟨by dsimp only [p_f, pb]; omega, by dsimp only [p_f]; omega⟩
  have hp_s2 : K1_13_7_1.Chamber p_s2 := ⟨by dsimp only [p_s2]; omega, by dsimp only [p_s2]; omega⟩
  have hch_4b : Chamber3 c4b := by
    unfold c4b bjhLiftedCap Chamber3; dsimp only
    have hmin := min_le_right (min (1 + 133437) ((2 + 133437 * p_f.t) / 2)) ((4 + 133437 * (p_f.j - 2)) / 4)
    exact ⟨by omega, le_max_right _ _⟩
  have hch_4s2 : Chamber3 c4_s2 := by
    unfold c4_s2 bjhLiftedCap Chamber3; dsimp only
    have hmin := min_le_right (min (1 + 133437) ((2 + 133437 * p_s2.t) / 2)) ((4 + 133437 * (p_s2.j - 2)) / 4)
    exact ⟨by omega, le_max_right _ _⟩
  have hch4 : Chamber3 c4_u := ⟨by
    have h1 := hch_4b.1; have h2 := hch_4s2.1; dsimp only [c4_u]; omega, by
    have h1 := hch_4b.2; have h2 := hch_4s2.2; dsimp only [c4_u]; omega⟩
  have hc2_coords : 4 ≤ c2_s.2.1 ∧ 1 ≤ c2_s.2.2 ∧ c2_s.2.1 ≤ c2_s.1 := by dsimp only [c2_s, bf, jf]; omega
  have hF_all : ∀ m ∈ (oldEmbedding (toGeneric F)).support, Allowed3 c0 m :=
    row4_allowed3_of_box ⟨hF_box.1.trans (by dsimp only [c0, bf, pb]; omega), hF_box.2.1.trans (by dsimp only [c0, jf]; omega), hF_box.2.2⟩
  have hc1_eq : (c1.1, c1.2.1, 0) = c1 := by rcases c1 with ⟨a, b, c⟩; dsimp only at hc1_t0 ⊢; rw [hc1_t0]
  have hQ₁_all : ∀ m ∈ (oldEmbedding (toGeneric Q₁)).support, Allowed3 c1 m := fun m hm => by
    rw [← hc1_eq]
    exact row4_allowed3_of_box (⟨hQ₁_box.1, hQ₁_box.2, le_rfl⟩ : InBox (shape Q₁) ⟨c1.1, c1.2.1, (shape Q₁).t⟩) m hm
  have hc_out_eq : (c_out.1, c_out.2.1, 0) = c_out := by
    rcases c_out with ⟨a, b, c⟩; dsimp only at hc_out_t0 ⊢; rw [hc_out_t0]
  have hmL : Messages6977 w_msg Γ_lo s := hm.mono hsub
  have hb := bkk_4cut_bvp_5D_gen hmL F Q₁ hF ht1 hproper₁ hch0 hch1 hch2 hch_out hch4 hch0 hch_out
    hc2_coords hF_all hQ₁_all Surfaces_in hSurf_sub hSurf_cov true true true (Nat.mul_pos hwe hlZ) hwe
    (fun W hWin hWhit => by
      obtain ⟨hwlen, Q_W, hQb, hQj, hQnot, hQord⟩ := hW_cut W hWin hWhit
      have hWm := hSurf_sub hWin
      have hWp := (Ideal.mem_minimalPrimesFinset.mp hWm).isPrime
      have hQ_all : ∀ m ∈ (oldEmbedding (toGeneric Q_W)).support, Allowed3 c_out m := fun m hm => by
        rw [← hc_out_eq]
        exact row4_allowed3_of_box (⟨hQb, hQj, le_rfl⟩ : InBox (shape Q_W) ⟨c_out.1, c_out.2.1, (shape Q_W).t⟩) m hm
      refine ⟨we_in, toGeneric Q_W, hwe, hwlen, hQnot, hQ_all, fun γ hγ hWM => ?_, fun C4 hC4m hC4hit => ?_⟩
      · rw [evalAlg5_oldEmbedding_5d]
        exact K1_13_6_1.mem_markIdeal.mpr (atJet_eq_zero_of_orderAt_5d (hQord γ hγ hWM) hlZ)
      · by_cases hvan : VanishesTo C4 (toGeneric Q_W) lZ_out
        · have hcl_C4 := cycleLength_cut_ge_of_vanishesTo hWp hQnot (Ideal.mem_minimalPrimesFinset.mp hC4m) hvan
          have hC4p := (Ideal.mem_minimalPrimesFinset.mp hC4m).isPrime
          have hWleC4 : W ≤ C4 := le_sup_left.trans (Ideal.mem_minimalPrimesFinset.mp hC4m).le
          have hFC4 : toGeneric F ∈ C4 := hWleC4 ((Ideal.mem_minimalPrimesFinset.mp hWm).le (Ideal.subset_span (Or.inl rfl)))
          refine ⟨lZ_out, hlZ, hcl_C4, Or.inl ⟨le_rfl, ?_⟩⟩
          by_cases hsepC : toGeneric (separant F) ∈ C4
          · by_cases hj3t1 : j1 = 3 ∧ t1 = 1
            · obtain ⟨γ0, hγ0, hC4le⟩ := hC4hit
              exact absurd (K1_13_6_1.mem_markIdeal.mp (hC4le hsepC)) (hno_sing_r1 hj3t1 γ0 hγ0)
            · rcases sing_prime_dichotomy hmL hF hF_box ht1 (by omega) hj_lt hj3t1 C4 hC4p hC4hit hFC4 hsepC with
                ⟨γ₀, hγ₀, huniq⟩ | ⟨ht2, k, hk1, hk2, hskC, hsk1_not⟩ | ⟨_, q_C, hqb, hqj, hqC, hsep_lf_not, _⟩
              · exact Or.inl ⟨rfl, γ₀, hγ₀, huniq⟩
              · have hg_box : InBox (shape (separant^[k] F)) p_f := by
                  have h1 := shape_iter_separant_le hF_box k
                  exact ⟨h1.1.trans (by dsimp only [p_f, pb]; omega), h1.2.1.trans (by dsimp only [p_f]; omega),
                    h1.2.2.trans (by dsimp only [p_f]; omega)⟩
                have hsep_s1 : ∀ m ∈ (oldEmbedding (toGeneric (separant (separant^[k] F)))).support, Allowed3 c0 m := by
                  have hs := shape_separant_le hg_box
                  exact row4_allowed3_of_box ⟨hs.1.trans (by dsimp only [c0, bf, p_f, pb]; omega),
                    hs.2.1.trans (by dsimp only [c0, jf, p_f]; omega), hs.2.2⟩
                right; left; refine ⟨rfl, separant^[k] F, hskC, hsk1_not,
                  flow_allowed3_of_box hg_box (by dsimp only [c2_s, bf, jf, p_f, pb]; omega) (by dsimp only [c2_s, jf, p_f]; omega),
                  fun x y => bvpPoly_allowed3_mono_r hp_f ht1_ge hg_box (by omega : 133442 ≤ 133437 + 5)
                    (le_max_left _ _) (le_max_left _ _) (le_max_left _ _) x y,
                  hsep_s1,
                  fun γ _ hC4M => K1_13_6_1.mem_markIdeal.mp (hC4M hskC),
                  fun hfalse => absurd hfalse (by decide)⟩
              · have hlf_box : InBox (shape (lowerFlow q_C)) p_s2 := by
                  have h1 := shape_lowerFlow_le hb1 (by omega : 2 ≤ j1) hqb hqj
                  exact ⟨h1.1.trans (by dsimp only [p_s2, pb]; omega), h1.2.1, h1.2.2⟩
                by_cases hlfC : toGeneric (lowerFlow q_C) ∈ C4
                · have hsep_s2 : ∀ m ∈ (oldEmbedding (toGeneric (separant (lowerFlow q_C)))).support, Allowed3 c0 m := by
                    have hs := shape_separant_le hlf_box
                    exact row4_allowed3_of_box ⟨hs.1.trans (by dsimp only [c0, bf, p_s2, pb]; omega),
                      hs.2.1.trans (by dsimp only [c0, jf, p_s2]; omega), hs.2.2⟩
                  right; left; refine ⟨rfl, lowerFlow q_C, hlfC, hsep_lf_not,
                    flow_allowed3_of_box hlf_box (by dsimp only [c2_s, bf, jf, p_s2, pb]; omega) (by dsimp only [c2_s, jf, p_s2]; omega),
                    fun x y => bvpPoly_allowed3_mono_r hp_s2 le_rfl hlf_box (by omega : 133442 ≤ 133437 + 5)
                      (le_max_right _ _) (le_max_right _ _) (le_max_right _ _) x y,
                    hsep_s2,
                    fun γ _ hC4M => K1_13_6_1.mem_markIdeal.mp (hC4M hlfC),
                    fun hfalse => absurd hfalse (by decide)⟩
                · right; right; left; refine ⟨toGeneric (lowerFlow q_C), hlfC, fun m hm => ?_, fun γ _ hC4M =>
                    K1_13_6_1.mem_markIdeal.mpr (atJet_lowerFlow_eq_zero_r (K1_13_6_1.mem_markIdeal.mp (hC4M hqC)))⟩
                  have h0 := row4_allowed3_of_box hlf_box m hm
                  have hc4s2_ge : p_s2.b ≤ c4_s2.1 ∧ p_s2.j ≤ c4_s2.2.1 := by
                    unfold c4_s2 bjhLiftedCap; dsimp only
                    have hJ : p_s2.j ≤ 4 + 133437 * (p_s2.j - 2) := by dsimp only [p_s2]; omega
                    have hB : p_s2.b ≤ max (1 + 133437 * (p_s2.b - 1)) (4 + 133437 * (p_s2.j - 2)) :=
                      (by dsimp only [p_s2]; omega : p_s2.b ≤ 1 + 133437 * (p_s2.b - 1)).trans (le_max_left _ _)
                    exact ⟨hB, hJ⟩
                  exact allowed3_mono (hc4s2_ge.1.trans (le_max_right _ _)) (hc4s2_ge.2.trans (le_max_right _ _)) (Nat.zero_le _) h0
          · -- Regular `separant F ∉ C4` → `bvpPoly` on `F`!
            have hF_p : InBox (shape F) p_f := ⟨hF_box.1.trans (by dsimp only [p_f, pb]; omega), hF_box.2.1, hF_box.2.2⟩
            have hsep_F : ∀ m ∈ (oldEmbedding (toGeneric (separant F))).support, Allowed3 c0 m := by
              have hs := shape_separant_le hF_box
              exact row4_allowed3_of_box ⟨hs.1.trans (by dsimp only [c0, bf, pb]; omega),
                hs.2.1.trans (by dsimp only [c0, jf]; omega), hs.2.2⟩
            right; left; refine ⟨rfl, F, hFC4, hsepC,
              flow_allowed3_of_box hF_p (by dsimp only [c2_s, bf, jf, p_f, pb]; omega) (by dsimp only [c2_s, jf, p_f]; omega),
              fun x y => bvpPoly_allowed3_mono_r hp_f ht1_ge hF_p (by omega : 133442 ≤ 133437 + 5)
                (le_max_left _ _) (le_max_left _ _) (le_max_left _ _) x y,
              hsep_F,
              fun γ _ hC4M => K1_13_6_1.mem_markIdeal.mp (hC4M hFC4),
              fun hfalse => absurd hfalse (by decide)⟩
        · unfold VanishesTo at hvan; push Not at hvan
          obtain ⟨β, hβ_lt, hβ_not⟩ := hvan
          refine ⟨1, le_rfl, K1_13_6_3_6.length_pos (Ideal.mem_minimalPrimesFinset.mp hC4m).isPrime (Ideal.mem_minimalPrimesFinset.mp hC4m).le,
            Or.inr ⟨rfl, by omega, hasseDeriv β (toGeneric Q_W), hβ_not, ?_, fun γ hγ hC4M => ?_⟩⟩
          · have hhd : toGeneric (hasseDeriv β Q_W) = hasseDeriv β (toGeneric Q_W) :=
              Koala6978.Jet4.AlgGeo.hasseDeriv_map (f := K1_13_6.genericCoeffs) β Q_W
            rw [← hhd]
            have hsupp : ∀ m ∈ (hasseDeriv β Q_W).support, m + β ∈ Q_W.support := fun m hm => by
              rw [MvPolynomial.mem_support_iff, coeff_hasseDeriv] at hm
              rw [MvPolynomial.mem_support_iff]; intro h0; exact hm (by rw [h0, mul_zero])
            have hbox : InBox (shape (hasseDeriv β Q_W)) ⟨c_out.1, c_out.2.1, (shape Q_W).t⟩ := by
              refine ⟨Finset.sup_le fun m hm => ?_, Finset.sup_le fun m hm => ?_, ?_⟩
              · have h1 := Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s.sum fun _ c => c) (hsupp m hm)
                rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)] at h1
                exact (Nat.le_add_right _ _).trans (h1.trans hQb)
              · have h1 := Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s.sum fun i c => i.val * c) (hsupp m hm)
                rw [Finsupp.sum_add_index' (fun _ => Nat.mul_zero _) (fun _ _ _ => Nat.mul_add _ _ _)] at h1
                exact (Nat.le_add_right _ _).trans (h1.trans hQj)
              · change (hasseDeriv β Q_W).degreeOf 3 ≤ Q_W.degreeOf 3
                rw [MvPolynomial.degreeOf_eq_sup, MvPolynomial.degreeOf_eq_sup]
                refine Finset.sup_le fun m hm => ?_
                exact (by simp : m 3 ≤ (m + β) 3).trans (Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s 3) (hsupp m hm))
            intro m hm; rw [← hc_out_eq]; exact row4_allowed3_of_box hbox m hm
          · have hWM : W ≤ markIdeal (extend (s γ)) := (le_sup_left.trans (Ideal.mem_minimalPrimesFinset.mp hC4m).le).trans hC4M
            have hhd : toGeneric (hasseDeriv β Q_W) = hasseDeriv β (toGeneric Q_W) :=
              Koala6978.Jet4.AlgGeo.hasseDeriv_map (f := K1_13_6.genericCoeffs) β Q_W
            rw [← hhd]; apply K1_13_6_1.mem_markIdeal.mpr
            apply atJet_eq_zero_of_orderAt_5d (r := lZ_out - multiOrder β) _ (Nat.sub_pos_of_lt hβ_lt)
            intro m hm
            have hcomm : K1_13.shiftJet (hasseDeriv β Q_W) (extend (s γ)) = hasseDeriv β (K1_13.shiftJet Q_W (extend (s γ))) :=
              shiftPoly_hasseDeriv (K1_13.jet (extend (s γ))) β Q_W
            rw [hcomm] at hm
            have hma : m + β ∈ (K1_13.shiftJet Q_W (extend (s γ))).support := by
              rw [MvPolynomial.mem_support_iff, coeff_hasseDeriv] at hm
              rw [MvPolynomial.mem_support_iff]; intro h0; exact hm (by rw [h0, mul_zero])
            have hge := hQord γ hγ hWM (m + β) hma
            rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)] at hge
            unfold multiOrder; omega)
  unfold bvpTerm
  simp only [↓reduceIte, errors6977, incidenceGap6977] at hb ⊢
  rw [show 13824 * we_in * lZ_out = 13824 * (we_in * lZ_out) by ring]
  exact hb

/-- **Unified `z_sep` Bound (`rung_zsep_77`):**
    Bounds marks on `Surfaces_in ⊆ MinPrimes(F, Q₁)` where `toGeneric g_sep ∉ W` and `atJet g_sep (s γ) = 0`
    for some `g_sep` in `c0_sep` (`separant F` or `separant^[k+1] F`)!
    Matches `z_sep` in BOTH Mode 2 (`we_in = we`) AND Mode 3 (`we_in = 1`)! -/
theorem rung_zsep_77 {w_msg : I → K} {Γ Γ_sep : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w_msg Γ s) (hsub : Γ_sep ⊆ Γ)
    {F : Row 4} (hF : Irreducible F) {b1 j1 t1 : ℕ}
    (hF_box : InBox (shape F) ⟨b1, j1, t1⟩) (ht1 : 1 ≤ (shape F).t) (hj_lt : j1 < K1.p)
    (hb1 : 1 ≤ b1) (hj3 : 3 ≤ j1) (ht1_ge : 1 ≤ t1) (h3t : 3 * t1 ≤ j1)
    (hj3t1 : ¬ (j1 = 3 ∧ t1 = 1))
    {Q₁ : Row 4} (hproper₁ : ¬ F ∣ Q₁) {c1 : BJHCap} (hch1 : Chamber3 c1) (hc1_t0 : c1.2.2 = 0)
    (hQ₁_box : (shape Q₁).b ≤ c1.1 ∧ (shape Q₁).j ≤ c1.2.1)
    {we_in : ℕ} (hwe : 1 ≤ we_in)
    (Surfaces_in : Finset (Ideal GeoJets))
    (hSurf_sub : Surfaces_in ⊆ (intersectionIdeal F Q₁).minimalPrimesFinset)
    (Γ_W : Ideal GeoJets → Finset K)
    (hΓW_sub : ∀ W ∈ Surfaces_in, Γ_W W ⊆ Γ_sep)
    (hSurf_cov : ∀ γ ∈ Γ_sep, ∃ W ∈ Surfaces_in, γ ∈ Γ_W W ∧ W ≤ markIdeal (extend (s γ)))
    (hW_sep : ∀ W (hWin : W ∈ Surfaces_in), (∃ γ ∈ Γ_W W, W ≤ markIdeal (extend (s γ))) →
      (we_in : ℕ∞) ≤ cycleLength (intersectionIdeal F Q₁) W
        (Ideal.mem_minimalPrimesFinset.mp (hSurf_sub hWin)).isPrime ∧
      ∃ g_sep : Row 4, (shape g_sep).b ≤ max (max b1 j1 - 1) (max (j1 - 3) 4) ∧
        (shape g_sep).j ≤ max (j1 - 3) 4 ∧ toGeneric g_sep ∉ W ∧
        ∀ γ ∈ Γ_W W, W ≤ markIdeal (extend (s γ)) → atJet g_sep (extend (s γ)) = 0) :
    let pb := max b1 j1; let bf := max pb (max (j1 + 1) 5); let jf := max j1 4
    let c0 : BJHCap := (bf, jf, 0)
    let c0_sep : BJHCap := (max (pb - 1) (max (j1 - 3) 4), max (j1 - 3) 4, 0)
    let c2_s : BJHCap := (max bf (jf + 2), jf + 2, 1)
    let c4b : BJHCap := bjhLiftedCap ⟨pb, j1, t1⟩ 133437
    let c4_s2 : BJHCap := bjhLiftedCap ⟨max pb (j1 + 1), j1 + 1, 1⟩ 133437
    let c4_u : BJHCap := (max c4b.1 c4_s2.1, max c4b.2.1 c4_s2.2.1, max c4b.2.2 c4_s2.2.2)
    Γ_sep.card ≤
      bvpTerm c0 c1 c2_s c0_sep c4_u we_in +
      cdivNat (bjhMixFast c0 c1 c2_s c0_sep c0) (13824 * we_in) := by
  classical
  dsimp only
  let pb := max b1 j1; let bf := max pb (max (j1 + 1) 5); let jf := max j1 4
  let c0 : BJHCap := (bf, jf, 0)
  let c0_sep : BJHCap := (max (pb - 1) (max (j1 - 3) 4), max (j1 - 3) 4, 0)
  let c2_s : BJHCap := (max bf (jf + 2), jf + 2, 1)
  let p_f : Shape := ⟨pb, j1, t1⟩
  let p_s2 : Shape := ⟨max pb (j1 + 1), j1 + 1, 1⟩
  let c4b : BJHCap := bjhLiftedCap p_f 133437
  let c4_s2 : BJHCap := bjhLiftedCap p_s2 133437
  let c4_u : BJHCap := (max c4b.1 c4_s2.1, max c4b.2.1 c4_s2.2.1, max c4b.2.2 c4_s2.2.2)
  have hch0 : Chamber3 c0 := ⟨by dsimp only [c0, jf]; omega, by dsimp only [c0, bf, jf, pb]; omega⟩
  have hch_sep : Chamber3 c0_sep := ⟨by dsimp only [c0_sep]; omega, by dsimp only [c0_sep]; omega⟩
  have hch2 : Chamber3 c2_s := ⟨by dsimp only [c2_s, jf]; omega, by dsimp only [c2_s, bf, jf]; omega⟩
  have hp_f : K1_13_7_1.Chamber p_f := ⟨by dsimp only [p_f, pb]; omega, by dsimp only [p_f]; omega⟩
  have hp_s2 : K1_13_7_1.Chamber p_s2 := ⟨by dsimp only [p_s2]; omega, by dsimp only [p_s2]; omega⟩
  have hch_4b : Chamber3 c4b := by
    unfold c4b bjhLiftedCap Chamber3; dsimp only
    have hmin := min_le_right (min (1 + 133437) ((2 + 133437 * p_f.t) / 2)) ((4 + 133437 * (p_f.j - 2)) / 4)
    exact ⟨by omega, le_max_right _ _⟩
  have hch_4s2 : Chamber3 c4_s2 := by
    unfold c4_s2 bjhLiftedCap Chamber3; dsimp only
    have hmin := min_le_right (min (1 + 133437) ((2 + 133437 * p_s2.t) / 2)) ((4 + 133437 * (p_s2.j - 2)) / 4)
    exact ⟨by omega, le_max_right _ _⟩
  have hch4 : Chamber3 c4_u := ⟨by
    have h1 := hch_4b.1; have h2 := hch_4s2.1; dsimp only [c4_u]; omega, by
    have h1 := hch_4b.2; have h2 := hch_4s2.2; dsimp only [c4_u]; omega⟩
  have hc2_coords : 4 ≤ c2_s.2.1 ∧ 1 ≤ c2_s.2.2 ∧ c2_s.2.1 ≤ c2_s.1 := by dsimp only [c2_s, bf, jf]; omega
  have hF_all : ∀ m ∈ (oldEmbedding (toGeneric F)).support, Allowed3 c0 m :=
    row4_allowed3_of_box ⟨hF_box.1.trans (by dsimp only [c0, bf, pb]; omega), hF_box.2.1.trans (by dsimp only [c0, jf]; omega), hF_box.2.2⟩
  have hc1_eq : (c1.1, c1.2.1, 0) = c1 := by rcases c1 with ⟨a, b, c⟩; dsimp only at hc1_t0 ⊢; rw [hc1_t0]
  have hQ₁_all : ∀ m ∈ (oldEmbedding (toGeneric Q₁)).support, Allowed3 c1 m := fun m hm => by
    rw [← hc1_eq]
    exact row4_allowed3_of_box (⟨hQ₁_box.1, hQ₁_box.2, le_rfl⟩ : InBox (shape Q₁) ⟨c1.1, c1.2.1, (shape Q₁).t⟩) m hm
  have hmS : Messages6977 w_msg Γ_sep s := hm.mono hsub
  have hb := bkk_4cut_bvp_5D_gen_sub hmS F Q₁ hF ht1 hproper₁ hch0 hch1 hch2 hch_sep hch4 hch0 hch0
    hc2_coords hF_all hQ₁_all Surfaces_in hSurf_sub Γ_W hΓW_sub hSurf_cov true true false hwe le_rfl
    (fun W hWin hWhit => by
      obtain ⟨hwlen, g_sep, hgb, hgj, hgnot, hgon⟩ := hW_sep W hWin hWhit
      have hWm := hSurf_sub hWin
      have hg_all : ∀ m ∈ (oldEmbedding (toGeneric g_sep)).support, Allowed3 c0_sep m :=
        row4_allowed3_of_box (⟨hgb, hgj, le_rfl⟩ : InBox (shape g_sep) ⟨c0_sep.1, c0_sep.2.1, (shape g_sep).t⟩)
      refine ⟨we_in, toGeneric g_sep, hwe, hwlen, hgnot, hg_all, fun γ hγ hWM => ?_, fun C4 hC4m hC4hit => ?_⟩
      · rw [evalAlg5_oldEmbedding_5d]; exact K1_13_6_1.mem_markIdeal.mpr (hgon γ hγ hWM)
      · have hC4p := (Ideal.mem_minimalPrimesFinset.mp hC4m).isPrime
        have hcl_C4 : (1 : ℕ∞) ≤ cycleLength (W ⊔ Ideal.span {toGeneric g_sep}) C4 hC4p :=
          K1_13_6_3_6.length_pos hC4p (Ideal.mem_minimalPrimesFinset.mp hC4m).le
        have hWleC4 : W ≤ C4 := le_sup_left.trans (Ideal.mem_minimalPrimesFinset.mp hC4m).le
        have hFC4 : toGeneric F ∈ C4 := hWleC4 ((Ideal.mem_minimalPrimesFinset.mp hWm).le (Ideal.subset_span (Or.inl rfl)))
        refine ⟨1, le_rfl, hcl_C4, Or.inl ⟨by omega, ?_⟩⟩
        by_cases hsepC : toGeneric (separant F) ∈ C4
        · have hC4hit_sep : ∃ γ₀ ∈ Γ_sep, C4 ≤ markIdeal (extend (s γ₀)) := by
            obtain ⟨γ₀, hγ₀, hle⟩ := hC4hit
            exact ⟨γ₀, hΓW_sub W hWin hγ₀, hle⟩
          rcases sing_prime_dichotomy hmS hF hF_box ht1 (by omega) hj_lt hj3t1 C4 hC4p hC4hit_sep hFC4 hsepC with
            ⟨γ₀, hγ₀, huniq⟩ | ⟨_, k, hk1, hk2, hskC, hsk1_not⟩ | ⟨_, q_C, hqb, hqj, hqC, hsep_lf_not, _⟩
          · obtain ⟨γ₁, hγ₁, hle₁⟩ := hC4hit
            have hγeq : γ₁ = γ₀ := huniq γ₁ (hΓW_sub W hWin hγ₁) hle₁
            exact Or.inl ⟨rfl, γ₁, hγ₁, fun γ' hγ' hle' => (huniq γ' (hΓW_sub W hWin hγ') hle').trans hγeq.symm⟩
          · have hg_box : InBox (shape (separant^[k] F)) p_f := by
              have h1 := shape_iter_separant_le hF_box k
              exact ⟨h1.1.trans (by dsimp only [p_f, pb]; omega), h1.2.1.trans (by dsimp only [p_f]; omega),
                h1.2.2.trans (by dsimp only [p_f]; omega)⟩
            have hsep_s1 : ∀ m ∈ (oldEmbedding (toGeneric (separant (separant^[k] F)))).support, Allowed3 c0 m := by
              have hs := shape_separant_le hg_box
              exact row4_allowed3_of_box ⟨hs.1.trans (by dsimp only [c0, bf, p_f, pb]; omega),
                hs.2.1.trans (by dsimp only [c0, jf, p_f]; omega), hs.2.2⟩
            right; left; refine ⟨rfl, separant^[k] F, hskC, hsk1_not,
              flow_allowed3_of_box hg_box (by dsimp only [c2_s, bf, jf, p_f, pb]; omega) (by dsimp only [c2_s, jf, p_f]; omega),
              fun x y => bvpPoly_allowed3_mono_r hp_f ht1_ge hg_box (by omega : 133442 ≤ 133437 + 5)
                (le_max_left _ _) (le_max_left _ _) (le_max_left _ _) x y,
              hsep_s1,
              fun γ _ hC4M => K1_13_6_1.mem_markIdeal.mp (hC4M hskC),
              fun hfalse => absurd hfalse (by decide)⟩
          · have hlf_box : InBox (shape (lowerFlow q_C)) p_s2 := by
              have h1 := shape_lowerFlow_le hb1 (by omega : 2 ≤ j1) hqb hqj
              exact ⟨h1.1.trans (by dsimp only [p_s2, pb]; omega), h1.2.1, h1.2.2⟩
            by_cases hlfC : toGeneric (lowerFlow q_C) ∈ C4
            · have hsep_s2 : ∀ m ∈ (oldEmbedding (toGeneric (separant (lowerFlow q_C)))).support, Allowed3 c0 m := by
                have hs := shape_separant_le hlf_box
                exact row4_allowed3_of_box ⟨hs.1.trans (by dsimp only [c0, bf, p_s2, pb]; omega),
                  hs.2.1.trans (by dsimp only [c0, jf, p_s2]; omega), hs.2.2⟩
              right; left; refine ⟨rfl, lowerFlow q_C, hlfC, hsep_lf_not,
                flow_allowed3_of_box hlf_box (by dsimp only [c2_s, bf, jf, p_s2, pb]; omega) (by dsimp only [c2_s, jf, p_s2]; omega),
                fun x y => bvpPoly_allowed3_mono_r hp_s2 le_rfl hlf_box (by omega : 133442 ≤ 133437 + 5)
                  (le_max_right _ _) (le_max_right _ _) (le_max_right _ _) x y,
                hsep_s2,
                fun γ _ hC4M => K1_13_6_1.mem_markIdeal.mp (hC4M hlfC),
                fun hfalse => absurd hfalse (by decide)⟩
            · right; right; left; refine ⟨toGeneric (lowerFlow q_C), hlfC, fun m hm => ?_, fun γ _ hC4M =>
                K1_13_6_1.mem_markIdeal.mpr (atJet_lowerFlow_eq_zero_r (K1_13_6_1.mem_markIdeal.mp (hC4M hqC)))⟩
              have h0 := row4_allowed3_of_box hlf_box m hm
              have hc4s2_ge : p_s2.b ≤ c4_s2.1 ∧ p_s2.j ≤ c4_s2.2.1 := by
                unfold c4_s2 bjhLiftedCap; dsimp only
                have hJ : p_s2.j ≤ 4 + 133437 * (p_s2.j - 2) := by dsimp only [p_s2]; omega
                have hB : p_s2.b ≤ max (1 + 133437 * (p_s2.b - 1)) (4 + 133437 * (p_s2.j - 2)) :=
                  (by dsimp only [p_s2]; omega : p_s2.b ≤ 1 + 133437 * (p_s2.b - 1)).trans (le_max_left _ _)
                exact ⟨hB, hJ⟩
              exact allowed3_mono (hc4s2_ge.1.trans (le_max_right _ _)) (hc4s2_ge.2.trans (le_max_right _ _)) (Nat.zero_le _) h0
        · have hF_p : InBox (shape F) p_f := ⟨hF_box.1.trans (by dsimp only [p_f, pb]; omega), hF_box.2.1, hF_box.2.2⟩
          have hsep_F : ∀ m ∈ (oldEmbedding (toGeneric (separant F))).support, Allowed3 c0 m := by
            have hs := shape_separant_le hF_box
            exact row4_allowed3_of_box ⟨hs.1.trans (by dsimp only [c0, bf, pb]; omega),
              hs.2.1.trans (by dsimp only [c0, jf]; omega), hs.2.2⟩
          right; left; refine ⟨rfl, F, hFC4, hsepC,
            flow_allowed3_of_box hF_p (by dsimp only [c2_s, bf, jf, p_f, pb]; omega) (by dsimp only [c2_s, jf, p_f]; omega),
            fun x y => bvpPoly_allowed3_mono_r hp_f ht1_ge hF_p (by omega : 133442 ≤ 133437 + 5)
              (le_max_left _ _) (le_max_left _ _) (le_max_left _ _) x y,
            hsep_F,
            fun γ _ hC4M => K1_13_6_1.mem_markIdeal.mp (hC4M hFC4),
            fun hfalse => absurd hfalse (by decide)⟩)
  unfold bvpTerm
  simp only [↓reduceIte, Bool.false_eq_true, add_zero, errors6977, incidenceGap6977] at hb ⊢
  exact hb

/-- Helper: marks on `Γ_F` with `atJet (separant F) = 0` when `j1 = 3 ∧ t1 = 1` have card `≤ b1`. -/
theorem row1_pad_bound_77 {w_msg : I → K} {Γ Γ_r1 : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w_msg Γ s) (hsub : Γ_r1 ⊆ Γ)
    {F : Row 4} {b1 j1 t1 : ℕ}
    (hF_box : InBox (shape F) ⟨b1, j1, t1⟩) (ht1 : 1 ≤ (shape F).t) (hj_lt : j1 < K1.p)
    (hj3t1 : j1 = 3 ∧ t1 = 1)
    (hsep : ∀ γ ∈ Γ_r1, atJet (separant F) (extend (s γ)) = 0) :
    Γ_r1.card ≤ b1 := by
  have hsep_ne : separant F ≠ 0 := separant_ne_zero_of_t_pos ht1
    (lt_of_le_of_lt (hF_box.2.2.trans (by dsimp only; omega)) hj_lt)
  have hsep_sh := shape_separant_le hF_box
  have hsep_j0 : (shape (separant F)).j = 0 := by have := hsep_sh.2.1; dsimp only at this; omega
  exact (subcase2c_row1_bound hm (separant F) hsep_ne hsep_j0 Γ_r1 hsub hsep).trans
    (by have := hsep_sh.1; dsimp only at this; omega)

/-- Helper: `atJet P S = 0 → OrderAt P S 1`. -/
private theorem orderAt_one_of_atJet_zero {P : Row 4} {S : Polynomial Geom} (h0 : atJet P S = 0) :
    OrderAt P S 1 := fun m hm => by
  by_contra hlt
  have hm0 : m = 0 := by
    ext i; by_contra hi
    have : 1 ≤ m.sum fun _ c => c := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
      exact (Nat.pos_of_ne_zero hi).trans_le (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
    omega
  subst hm0
  have hev : atJet P S = (K1_13.shiftJet P S).coeff 0 := by
    rw [← MvPolynomial.constantCoeff_eq, ← MvPolynomial.eval_zero]
    clear h0 hm hlt
    induction P using MvPolynomial.induction_on with
    | C c => simp [K1_13.shiftJet, atJet]
    | add p q ihp ihq =>
      simp only [K1_13.shiftJet, atJet, MvPolynomial.eval₂_add, map_add] at ihp ihq ⊢
      rw [ihp, ihq]
    | mul_X p i ih =>
      simp only [K1_13.shiftJet, atJet, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X,
        map_mul, map_add, MvPolynomial.eval_X, MvPolynomial.eval_C, Pi.zero_apply, zero_add] at ih ⊢
      rw [ih]
  exact MvPolynomial.mem_support_iff.mp hm (hev ▸ h0)

/-- **Helper `rung_ni_c1_77`:** Bounds marks covered by non-invariant components `Surfaces_ni1 ⊆ MinPrimes(F, Q_sm)`
    with `atJet (separant F) ≠ 0`, matching `ni_c1 = bvpTerm c0 c_sm c2 c_sm c4b 1 + bvpTerm c0 c_sm c2 c3p c4b 1`! -/
theorem rung_ni_c1_77 {w_msg : I → K} {Γ Γ_ni1 : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w_msg Γ s) (hsub : Γ_ni1 ⊆ Γ)
    {F : Row 4} (hF : Irreducible F) {b1 j1 t1 : ℕ}
    (hF_box : InBox (shape F) ⟨b1, j1, t1⟩) (ht1 : 1 ≤ (shape F).t)
    (hb1 : 1 ≤ b1) (hj3 : 3 ≤ j1) (ht1_ge : 1 ≤ t1) (h3t : 3 * t1 ≤ j1)
    (hon : ∀ γ ∈ Γ_ni1, atJet F (extend (s γ)) = 0)
    (hsep_ne : ∀ γ ∈ Γ_ni1, atJet (separant F) (extend (s γ)) ≠ 0)
    {Q_sm : Row 4} (hproper_sm : ¬ F ∣ Q_sm) {q_sm : Shape}
    (hq_pos : 1 ≤ q_sm.b ∧ 1 ≤ q_sm.j) (hq_ch : q_sm.j ≤ q_sm.b) (hQ_box : InBox (shape Q_sm) q_sm)
    (hQ_on : ∀ γ ∈ Γ_ni1, atJet Q_sm (extend (s γ)) = 0)
    (hprod_lt : max b1 j1 * q_sm.b < K1.p)
    (Surfaces_ni1 : Finset (Ideal GeoJets))
    (hSurf_sub : Surfaces_ni1 ⊆ (intersectionIdeal F Q_sm).minimalPrimesFinset)
    (hSurf_cov : ∀ γ ∈ Γ_ni1, ∃ W ∈ Surfaces_ni1, W ≤ markIdeal (extend (s γ)))
    (hni : ∀ W ∈ Surfaces_ni1, ¬ Invariant F W) :
    let pb := max b1 j1; let bf := max pb (max (j1 + 1) 5); let jf := max j1 4
    let c0 : BJHCap := (bf, jf, 0)
    let c_sm : BJHCap := (q_sm.b, q_sm.j, 0)
    let c2 : BJHCap := (max bf (jf + 1), jf + 1, 1)
    let c3p : BJHCap := (max (bf - 1) 4, max (jf - 2) 4, 0)
    let c4b : BJHCap := bjhLiftedCap ⟨pb, j1, t1⟩ 133437
    Γ_ni1.card ≤ bvpTerm c0 c_sm c2 c_sm c4b 1 + bvpTerm c0 c_sm c2 c3p c4b 1 := by
  classical
  dsimp only
  let pb := max b1 j1; let p_f : Shape := ⟨pb, j1, t1⟩
  let S_keep := (intersectionIdeal F Q_sm).minimalPrimesFinset \ Surfaces_ni1
  have hF_p : InBox (shape F) p_f := ⟨hF_box.1.trans (by dsimp only [p_f, pb]; omega), hF_box.2.1, hF_box.2.2⟩
  have hmN : Messages6977 w_msg Γ_ni1 s := hm.mono hsub
  have hb := bkk_4cut_gen_5D_bvp_cov hmN F hF ht1 (p_f := p_f) (p_g := p_f)
    ⟨by dsimp only [p_f, pb]; omega, by dsimp only [p_f]; omega⟩ ht1_ge hF_p hon
    Q_sm hproper_sm hq_pos hq_ch hQ_box (l₁ := 1) le_rfl true false true
    (fun γ hγ => by simp only [↓reduceIte]; exact orderAt_one_of_atJet_zero (hQ_on γ hγ))
    (fun _ => hprod_lt) (q_sm.b, q_sm.j, 0) ⟨by dsimp only; omega, hq_ch⟩ rfl hq_pos (lZ := 1) le_rfl S_keep
    (fun _ => ⟨rfl, rfl, fun _ => rfl⟩)
    (fun _ => ⟨fun _ => rfl, fun W hW _ _ => by
      have h1 := ((cutCycle_bounds_77 hF ht1 hproper_sm).1 W (Ideal.mem_minimalPrimesFinset.mp hW)).2.1
      simpa only [Nat.cast_one] using h1⟩)
    (fun γ hγ => by
      obtain ⟨W, hWin, hWle⟩ := hSurf_cov γ hγ
      exact ⟨W, hSurf_sub hWin, fun hs => (Finset.mem_sdiff.mp hs).2 hWin, hWle⟩)
    (fun _ => F)
    (fun W hWm hnot hhit => by
      obtain ⟨γ0, hγ0, hWle0⟩ := hhit
      refine ⟨hF_p, (Ideal.mem_minimalPrimesFinset.mp hWm).le (Ideal.subset_span (Or.inl rfl)),
        fun hsepW => hsep_ne γ0 hγ0 (K1_13_6_1.mem_markIdeal.mp (hWle0 hsepW)),
        fun γ hγ _ => ⟨hon γ hγ, hsep_ne γ hγ⟩⟩)
    (fun W hWm hnot _ _ => by
      have hWin : W ∈ Surfaces_ni1 := by by_contra hno; exact hnot (Finset.mem_sdiff.mpr ⟨hWm, hno⟩)
      exact Or.inr ⟨rfl, rfl, hni W hWin⟩)
  simpa only [↓reduceIte, mul_one, Bool.not_true, Bool.false_and, Bool.false_eq_true, add_zero] using hb

/-- **Helper `rung_ni_c2_nos2_77`:** Bounds marks on `Surfaces_ni2 ⊆ MinPrimes(F, Q_in)` cut by `Q_sm ∉ W`
    (`cycleLength ≥ we`), matching `ni_c2 = bvpTerm c0 c_in c2 c_sm c4b we + cdivNat (bjhMixFast c0 c_in c2 c_sm c_sm) (13824 * we)`! -/
theorem rung_ni_c2_nos2_77 {w_msg : I → K} {Γ Γ_ni2 : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w_msg Γ s) (hsub : Γ_ni2 ⊆ Γ)
    {F : Row 4} (hF : Irreducible F) {b1 j1 t1 : ℕ}
    (hF_box : InBox (shape F) ⟨b1, j1, t1⟩) (ht1 : 1 ≤ (shape F).t)
    (hb1 : 1 ≤ b1) (hj3 : 3 ≤ j1) (ht1_ge : 1 ≤ t1) (h3t : 3 * t1 ≤ j1)
    (hon : ∀ γ ∈ Γ_ni2, atJet F (extend (s γ)) = 0)
    {Q_in Q_sm : Row 4} (hproper_in : ¬ F ∣ Q_in) {q_in : Shape}
    (hq_pos : 1 ≤ q_in.b ∧ 1 ≤ q_in.j) (hq_ch : q_in.j ≤ q_in.b) (hQ_box : InBox (shape Q_in) q_in)
    (hQ_in_on : ∀ γ ∈ Γ_ni2, atJet Q_in (extend (s γ)) = 0)
    {c_sm : BJHCap} (hch_sm : Chamber3 c_sm) (hc_sm_t0 : c_sm.2.2 = 0)
    (hc_sm_pos : 1 ≤ c_sm.1 ∧ 1 ≤ c_sm.2.1)
    (hQ_sm_box : (shape Q_sm).b ≤ c_sm.1 ∧ (shape Q_sm).j ≤ c_sm.2.1)
    (hQ_sm_on : ∀ γ ∈ Γ_ni2, atJet Q_sm (extend (s γ)) = 0)
    {we : ℕ} (hwe : 1 ≤ we)
    (Surfaces_ni2 : Finset (Ideal GeoJets))
    (hSurf_sub : Surfaces_ni2 ⊆ (intersectionIdeal F Q_in).minimalPrimesFinset)
    (hSurf_cov : ∀ γ ∈ Γ_ni2, ∃ W ∈ Surfaces_ni2, W ≤ markIdeal (extend (s γ)))
    (g_of : Ideal GeoJets → Row 4)
    (hg_spec : ∀ W ∈ Surfaces_ni2, (∃ γ ∈ Γ_ni2, W ≤ markIdeal (extend (s γ))) →
      InBox (shape (g_of W)) ⟨max b1 j1, j1, t1⟩ ∧
      toGeneric (g_of W) ∈ W ∧ toGeneric (separant (g_of W)) ∉ W ∧
      ∀ γ ∈ Γ_ni2, W ≤ markIdeal (extend (s γ)) →
        atJet (g_of W) (extend (s γ)) = 0 ∧ atJet (separant (g_of W)) (extend (s γ)) ≠ 0)
    (hW_spec : ∀ W (hWin : W ∈ Surfaces_ni2), (∃ γ ∈ Γ_ni2, W ≤ markIdeal (extend (s γ))) →
      (we : ℕ∞) ≤ cycleLength (intersectionIdeal F Q_in) W
        (Ideal.mem_minimalPrimesFinset.mp (hSurf_sub hWin)).isPrime ∧
      toGeneric Q_sm ∉ W) :
    let pb := max b1 j1; let bf := max pb (max (j1 + 1) 5); let jf := max j1 4
    let c0 : BJHCap := (bf, jf, 0)
    let c_in : BJHCap := (q_in.b, q_in.j, 0)
    let c2 : BJHCap := (max bf (jf + 1), jf + 1, 1)
    let c4b : BJHCap := bjhLiftedCap ⟨pb, j1, t1⟩ 133437
    Γ_ni2.card ≤
      bvpTerm c0 c_in c2 c_sm c4b we +
      cdivNat (bjhMixFast c0 c_in c2 c_sm c_sm) (13824 * we) := by
  classical
  dsimp only
  let pb := max b1 j1; let p_f : Shape := ⟨pb, j1, t1⟩
  let S_keep := (intersectionIdeal F Q_in).minimalPrimesFinset \ Surfaces_ni2
  have hF_p : InBox (shape F) p_f := ⟨hF_box.1.trans (by dsimp only [p_f, pb]; omega), hF_box.2.1, hF_box.2.2⟩
  have hmN : Messages6977 w_msg Γ_ni2 s := hm.mono hsub
  have hb := bkk_4cut_gen_5D_bvp_cov hmN F hF ht1 (p_f := p_f) (p_g := p_f)
    ⟨by dsimp only [p_f, pb]; omega, by dsimp only [p_f]; omega⟩ ht1_ge hF_p hon
    Q_in hproper_in hq_pos hq_ch hQ_box hwe false true true
    (fun γ hγ => by simp only [↓reduceIte]; exact orderAt_one_of_atJet_zero (hQ_in_on γ hγ))
    (fun h => absurd h (by decide)) c_sm hch_sm hc_sm_t0 hc_sm_pos
    (lZ := 1) le_rfl S_keep
    (fun h => absurd h (by decide))
    (fun _ => ⟨fun h => absurd h (by decide), fun W hWm hnot hhit => by
      have hWin : W ∈ Surfaces_ni2 := by by_contra hno; exact hnot (Finset.mem_sdiff.mpr ⟨hWm, hno⟩)
      exact (hW_spec W hWin hhit).1⟩)
    (fun γ hγ => by
      obtain ⟨W, hWin, hWle⟩ := hSurf_cov γ hγ
      exact ⟨W, hSurf_sub hWin, fun hs => (Finset.mem_sdiff.mp hs).2 hWin, hWle⟩)
    g_of
    (fun W hWm hnot hhit => by
      have hWin : W ∈ Surfaces_ni2 := by by_contra hno; exact hnot (Finset.mem_sdiff.mpr ⟨hWm, hno⟩)
      exact hg_spec W hWin hhit)
    (fun W hWm hnot hhit _ => by
      have hWin : W ∈ Surfaces_ni2 := by by_contra hno; exact hnot (Finset.mem_sdiff.mpr ⟨hWm, hno⟩)
      exact Or.inl ⟨rfl, Q_sm, hQ_sm_box.1, hQ_sm_box.2, (hW_spec W hWin hhit).2,
        fun γ hγ _ => orderAt_one_of_atJet_zero (hQ_sm_on γ hγ)⟩)
  simpa only [↓reduceIte, mul_one, Bool.false_eq_true, Bool.not_true, Bool.false_and, add_zero,
    Nat.sub_self, max_eq_left (Nat.zero_le 1)] using hb

private def bjhIE5 : List BJHCap → ℤ → BJHCap → ℤ
  | [], sgn, acc => sgn * Koala6978.Jet4.Case2C.bjhVolNumZ acc.1 acc.2.1 acc.2.2
  | c :: cs, sgn, acc => bjhIE5 cs (-sgn) acc + bjhIE5 cs sgn (Koala6978.Jet4.Case2C.bjhAdd acc c)

private instance : Std.Commutative Koala6978.Jet4.Case2C.bjhAdd :=
  ⟨fun ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩ => by simp [Koala6978.Jet4.Case2C.bjhAdd]; omega⟩

private instance : Std.Associative Koala6978.Jet4.Case2C.bjhAdd :=
  ⟨fun ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩ ⟨c1, c2, c3⟩ => by simp [Koala6978.Jet4.Case2C.bjhAdd]; omega⟩

private theorem bjhIE5_eq_sum (caps : Fin 5 → BJHCap) :
    ∀ (l : List (Fin 5)), l.Nodup → ∀ (sgn : ℤ) (acc : BJHCap),
      bjhIE5 (l.map caps) sgn acc =
        ∑ J ∈ l.toFinset.powerset,
          (if (l.toFinset.card - J.card) % 2 = 0 then sgn else -sgn) *
            let p := J.fold Koala6978.Jet4.Case2C.bjhAdd acc caps
            Koala6978.Jet4.Case2C.bjhVolNumZ p.1 p.2.1 p.2.2 := by
  intro l; induction l with
  | nil => intro _ sgn acc; simp [bjhIE5]
  | cons a l ih =>
    intro hnd sgn acc
    rw [List.nodup_cons] at hnd
    have ha_not : a ∉ l.toFinset := by simpa using hnd.1
    simp only [List.map_cons, bjhIE5, ih hnd.2 (-sgn) acc, ih hnd.2 sgn (Koala6978.Jet4.Case2C.bjhAdd acc (caps a))]
    have hpow : (insert a l.toFinset).powerset =
        l.toFinset.powerset ∪ l.toFinset.powerset.image (insert a) := Finset.powerset_insert _ _
    have hcard_ins : (insert a l.toFinset).card = l.toFinset.card + 1 := Finset.card_insert_of_notMem ha_not
    have hdisj : Disjoint l.toFinset.powerset (l.toFinset.powerset.image (insert a)) := by
      rw [Finset.disjoint_left]; intro S hS hIm
      obtain ⟨J, _, rfl⟩ := Finset.mem_image.mp hIm
      exact ha_not (Finset.mem_powerset.mp hS (Finset.mem_insert_self a J))
    have hinj : Set.InjOn (insert a) (l.toFinset.powerset : Set (Finset (Fin 5))) := by
      intro J1 hJ1 J2 hJ2 hEq
      have ha1 : a ∉ J1 := fun h => ha_not (Finset.mem_powerset.mp hJ1 h)
      have ha2 : a ∉ J2 := fun h => ha_not (Finset.mem_powerset.mp hJ2 h)
      rw [← Finset.erase_insert ha1, ← Finset.erase_insert ha2, hEq]
    simp only [List.toFinset_cons]
    rw [hpow, Finset.sum_union hdisj, Finset.sum_image hinj]
    congr 1
    · refine Finset.sum_congr rfl fun J hJ => ?_
      have hJle : J.card ≤ l.toFinset.card := Finset.card_le_card (Finset.mem_powerset.mp hJ)
      have hpar : ((insert a l.toFinset).card - J.card) % 2 = (l.toFinset.card - J.card + 1) % 2 := by
        rw [hcard_ins]; congr 1; omega
      rw [hpar]; split_ifs with h1 h2 <;> try omega
      · simp
    · refine Finset.sum_congr rfl fun J hJ => ?_
      have haJ : a ∉ J := fun h => ha_not (Finset.mem_powerset.mp hJ h)
      have hpar : ((insert a l.toFinset).card - (insert a J).card) % 2 = (l.toFinset.card - J.card) % 2 := by
        rw [hcard_ins, Finset.card_insert_of_notMem haJ]; congr 1; omega
      rw [hpar, Finset.fold_insert haJ]
      have hcomm : ∀ S : Finset (Fin 5),
          Koala6978.Jet4.Case2C.bjhAdd (caps a) (S.fold Koala6978.Jet4.Case2C.bjhAdd acc caps) =
          S.fold Koala6978.Jet4.Case2C.bjhAdd (Koala6978.Jet4.Case2C.bjhAdd acc (caps a)) caps := fun S => by
        induction S using Finset.induction_on with
        | empty => simp [Koala6978.Jet4.Case2C.bjhAdd]; omega
        | @insert b S' hbS ihS =>
          rw [Finset.fold_insert hbS, Finset.fold_insert hbS, ← ihS]
          simp [Koala6978.Jet4.Case2C.bjhAdd]; omega
      rw [hcomm J]

private theorem bjhMixZ_eq_bjhIE5 (c0 c1 c2 c3 c4 : BJHCap) :
    Koala6978.Jet4.Case2C.bjhMixZ ![c0, c1, c2, c3, c4] = bjhIE5 [c0, c1, c2, c3, c4] 1 (0, 0, 0) := by
  let caps : Fin 5 → BJHCap := ![c0, c1, c2, c3, c4]
  have h1 := bjhIE5_eq_sum caps [0, 1, 2, 3, 4] (by decide) 1 (0, 0, 0)
  have hmap : ([0, 1, 2, 3, 4] : List (Fin 5)).map caps = [c0, c1, c2, c3, c4] := rfl
  have hfin : ([0, 1, 2, 3, 4] : List (Fin 5)).toFinset = Finset.univ := by decide
  rw [hmap, hfin] at h1
  rw [h1]; unfold Koala6978.Jet4.Case2C.bjhMixZ
  refine Finset.sum_congr rfl fun J _ => ?_
  have hsum : ∀ S : Finset (Fin 5),
      S.fold Koala6978.Jet4.Case2C.bjhAdd (0, 0, 0) caps = Koala6978.Jet4.Case2C.bjhSum S caps := fun S => by
    induction S using Finset.induction_on with
    | empty => simp [Koala6978.Jet4.Case2C.bjhSum]
    | @insert a S' haS ihS =>
      rw [Finset.fold_insert haS, ihS]
      simp [Koala6978.Jet4.Case2C.bjhSum, Koala6978.Jet4.Case2C.bjhAdd, Finset.sum_insert haS]
  have hsgn : (-1 : ℤ) ^ (5 - J.card) = if (5 - J.card) % 2 = 0 then 1 else -1 := by
    rcases Nat.even_or_odd (5 - J.card) with ⟨k, hk⟩ | ⟨k, hk⟩
    · rw [hk, ite_eq_left (by omega), show k + k = 2 * k by omega, pow_mul]; norm_num
    · rw [hk, ite_eq_right (by omega), pow_add, pow_mul]; norm_num
  rw [hsum J, Finset.card_univ, Fintype.card_fin, ← hsgn]

/-- Exact algebraic monotonicity of `bjhMixFast` in slot 2 (`c2`) when `c0.2.2 = c1.2.2 = c3.2.2 = 0`! -/
theorem bjhMixFast_mono_slot2 {b0 j0 b1 j1 b2 j2 b2' j2' h2 b3 j3 b4 j4 h4 : ℕ}
    (hb0 : j0 ≤ b0) (hb1 : j1 ≤ b1) (hb3 : j3 ≤ b3)
    (hb2 : b2 ≤ b2') (hj2 : j2 ≤ j2') :
    bjhMixFast (b0, j0, 0) (b1, j1, 0) (b2, j2, h2) (b3, j3, 0) (b4, j4, h4) ≤
      bjhMixFast (b0, j0, 0) (b1, j1, 0) (b2', j2', h2) (b3, j3, 0) (b4, j4, h4) := by
  rw [Koala6978.Jet4.Subcase2bBudgets.bjhMixFast_eq, Koala6978.Jet4.Subcase2bBudgets.bjhMixFast_eq]
  unfold Koala6978.Jet4.Case2C.bjhMix
  apply Int.toNat_le_toNat
  have hdiff :
      Koala6978.Jet4.Case2C.bjhMixZ ![(b0, j0, 0), (b1, j1, 0), (b2', j2', h2), (b3, j3, 0), (b4, j4, h4)] -
      Koala6978.Jet4.Case2C.bjhMixZ ![(b0, j0, 0), (b1, j1, 0), (b2, j2, h2), (b3, j3, 0), (b4, j4, h4)] =
      2304 * (h4 : ℤ) * j0 * j1 * j3 * ((b2' : ℤ) - b2) +
      (2304 * ((b0 : ℤ) - j0) * h4 * j1 * j3 + 2304 * ((b1 : ℤ) - j1) * h4 * j0 * j3 +
       2304 * ((b3 : ℤ) - j3) * h4 * j0 * j1 + 2688 * h4 * j0 * j1 * j3) * ((j2' : ℤ) - j2) := by
    rw [bjhMixZ_eq_bjhIE5, bjhMixZ_eq_bjhIE5]
    dsimp only [bjhIE5, Koala6978.Jet4.Case2C.bjhAdd, Koala6978.Jet4.Case2C.bjhVolNumZ]
    push_cast; ring
  have hnn : 0 ≤
      2304 * (h4 : ℤ) * j0 * j1 * j3 * ((b2' : ℤ) - b2) +
      (2304 * ((b0 : ℤ) - j0) * h4 * j1 * j3 + 2304 * ((b1 : ℤ) - j1) * h4 * j0 * j3 +
       2304 * ((b3 : ℤ) - j3) * h4 * j0 * j1 + 2688 * h4 * j0 * j1 * j3) * ((j2' : ℤ) - j2) := by
    have hd0 : (0 : ℤ) ≤ (b0 : ℤ) - j0 := by omega
    have hd1 : (0 : ℤ) ≤ (b1 : ℤ) - j1 := by omega
    have hd3 : (0 : ℤ) ≤ (b3 : ℤ) - j3 := by omega
    have hdb : (0 : ℤ) ≤ (b2' : ℤ) - b2 := by omega
    have hdj : (0 : ℤ) ≤ (j2' : ℤ) - j2 := by omega
    positivity
  linarith

theorem enxTerm_mono_slot2 {b0 j0 b1 j1 b2 j2 b2' j2' h2 b3 j3 b4 j4 h4 d : ℕ}
    (hb0 : j0 ≤ b0) (hb1 : j1 ≤ b1) (hb3 : j3 ≤ b3)
    (hb2 : b2 ≤ b2') (hj2 : j2 ≤ j2') :
    enxTerm (b0, j0, 0) (b1, j1, 0) (b2, j2, h2) (b3, j3, 0) (b4, j4, h4) d ≤
      enxTerm (b0, j0, 0) (b1, j1, 0) (b2', j2', h2) (b3, j3, 0) (b4, j4, h4) d := by
  unfold enxTerm cdivNat
  have h1 := bjhMixFast_mono_slot2 hb0 hb1 hb3 hb2 hj2 (h2 := h2) (b4 := b4) (j4 := j4) (h4 := h4)
  exact Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_right h1 _) 1)

/-- **Helper `rung_enx_main_77`:** Unified ENX handler for Modes 2 & 3 (both regular `g_of W = F`
    and non-cylindrical singular `g_of W = separant^[k] F` invariant non-continued surfaces
    in ONE single `bkk_4cut_gen_5D_enext_cov` call!). -/
theorem rung_enx_main_77 {w_msg : I → K} {Γ Γ_main : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w_msg Γ s) (hsub : Γ_main ⊆ Γ)
    {F : Row 4} (hF : Irreducible F) {b1 j1 t1 : ℕ}
    (hF_box : InBox (shape F) ⟨b1, j1, t1⟩) (ht1 : 1 ≤ (shape F).t)
    (hb1 : 1 ≤ b1) (hj3 : 3 ≤ j1) (ht1_ge : 1 ≤ t1) (h3t : 3 * t1 ≤ j1)
    (hon : ∀ γ ∈ Γ_main, atJet F (extend (s γ)) = 0)
    {Q₁ : Row 4} (hproper₁ : ¬ F ∣ Q₁) {q₁ : Shape}
    (hq₁_pos : 1 ≤ q₁.b ∧ 1 ≤ q₁.j) (hq₁_ch : q₁.j ≤ q₁.b) (hQ₁_box : InBox (shape Q₁) q₁)
    (hq₁_b : q₁.b ≤ 35000) (hq₁_j : q₁.j ≤ 15000)
    {l₁ : ℕ} (hl₁ : 1 ≤ l₁)
    (hQ₁ord : ∀ γ ∈ Γ_main, OrderAt Q₁ (extend (s γ)) 1)
    (hprod_lt : max b1 j1 * q₁.b < K1.p)
    {c_out : BJHCap} (hch_out : Chamber3 c_out) (hc_out_t0 : c_out.2.2 = 0)
    (hc_out_pos : 1 ≤ c_out.1 ∧ 1 ≤ c_out.2.1)
    (hc_out_b : c_out.1 ≤ 35000) (hc_out_j : c_out.2.1 ≤ 15000)
    {lZ : ℕ} (hlZ : 1 ≤ lZ) (hw_cap : 2 * max l₁ lZ ≤ 1000)
    (Surfaces_main : Finset (Ideal GeoJets))
    (hSurf_sub : Surfaces_main ⊆ (intersectionIdeal F Q₁).minimalPrimesFinset)
    (hnoS2 : ∀ W (hWin : W ∈ Surfaces_main), (∃ γ ∈ Γ_main, W ≤ markIdeal (extend (s γ))) →
      (l₁ : ℕ∞) ≤ cycleLength (intersectionIdeal F Q₁) W
        (Ideal.mem_minimalPrimesFinset.mp (hSurf_sub hWin)).isPrime)
    (hSurf_cov : ∀ γ ∈ Γ_main, ∃ W ∈ Surfaces_main, W ≤ markIdeal (extend (s γ)))
    (g_of : Ideal GeoJets → Row 4)
    (hg_spec : ∀ W ∈ Surfaces_main, (∃ γ ∈ Γ_main, W ≤ markIdeal (extend (s γ))) →
      InBox (shape (g_of W)) ⟨max (max b1 j1) (j1 + 1), j1 + 1, t1⟩ ∧
      toGeneric (g_of W) ∈ W ∧ toGeneric (separant (g_of W)) ∉ W ∧
      Invariant (g_of W) W ∧ toGeneric (K1_13_6.membershipTest (g_of W)) ∉ W ∧
      (∀ γ ∈ Γ_main, W ≤ markIdeal (extend (s γ)) →
        atJet (g_of W) (extend (s γ)) = 0 ∧ atJet (separant (g_of W)) (extend (s γ)) ≠ 0) ∧
      (∀ C4 : Ideal GeoJets, (divisorIdeal W (K1_13_6.membershipTest (g_of W))).IsMinimalPrime C4 →
        Invariant (g_of W) C4 → ∀ γ ∈ Γ_main, ¬ C4 ≤ markIdeal (extend (s γ))))
    (hcut_bad : ∀ W ∈ Surfaces_main, (∃ γ ∈ Γ_main, W ≤ markIdeal (extend (s γ))) →
      ∃ Q_Z : Row 4, (shape Q_Z).b ≤ c_out.1 ∧ (shape Q_Z).j ≤ c_out.2.1 ∧ toGeneric Q_Z ∉ W ∧
        ∀ γ ∈ Γ_main, W ≤ markIdeal (extend (s γ)) → OrderAt Q_Z (extend (s γ)) lZ) :
    let pb := max b1 j1; let bf := max pb (max (j1 + 1) 5); let jf := max j1 4
    let c0 : BJHCap := (bf, jf, 0)
    let c1 : BJHCap := (q₁.b, q₁.j, 0)
    let c2_s : BJHCap := (max bf (jf + 2), jf + 2, 1)
    let c4e_g : BJHCap := bjhLiftedCap ⟨max pb (j1 + 1), j1 + 1, t1⟩ 133669
    Γ_main.card ≤
      enxTerm c0 c1 c2_s c_out c4e_g (l₁ * lZ) +
      cdivNat (bjhMixFast c0 c1 c2_s c_out c_out) (13824 * l₁ * max 1 (lZ - 1)) := by
  classical
  dsimp only
  let pb := max b1 j1; let bf := max pb (max (j1 + 1) 5); let jf := max j1 4
  let p_f : Shape := ⟨pb, j1, t1⟩
  let p_g : Shape := ⟨max pb (j1 + 1), j1 + 1, t1⟩
  let S_keep := (intersectionIdeal F Q₁).minimalPrimesFinset \ Surfaces_main
  have hF_p : InBox (shape F) p_f := ⟨hF_box.1.trans (by dsimp only [p_f, pb]; omega), hF_box.2.1, hF_box.2.2⟩
  have hmN : Messages6977 w_msg Γ_main s := hm.mono hsub
  have hb := bkk_4cut_gen_5D_enext_cov hmN F hF ht1 (p_f := p_f) (p_g := p_g)
    ⟨by dsimp only [p_g, pb]; omega, by dsimp only [p_g]; omega⟩ ht1_ge hF_p hon
    Q₁ hproper₁ hq₁_pos hq₁_ch hQ₁_box hq₁_b hq₁_j hl₁ true
    (fun γ hγ => by simp only [↓reduceIte]; exact hQ₁ord γ hγ)
    c_out hch_out hc_out_t0 hc_out_pos
    hc_out_b hc_out_j hlZ hw_cap S_keep
    (fun ZP hZm _ _ => by
      have hZmin := Ideal.mem_minimalPrimesFinset.mp hZm
      have hle1 := ((cutCycle_bounds_77 hF ht1 hproper₁).1 ZP hZmin).2.2
      have hle2 : (shape F).b * (shape Q₁).b < K1.p :=
        (Nat.mul_le_mul hF_p.1 hQ₁_box.1).trans_lt hprod_lt
      exact K1_13_6_3_1_1.proof F Q₁ ZP hZmin (hle1.trans_lt (by exact_mod_cast hle2)))
    (fun _ W hWm hnot hhit => by
      have hWin : W ∈ Surfaces_main := by by_contra hno; exact hnot (Finset.mem_sdiff.mpr ⟨hWm, hno⟩)
      exact hnoS2 W hWin hhit)
    (fun γ hγ => by
      obtain ⟨W, hWin, hWle⟩ := hSurf_cov γ hγ
      exact ⟨W, hSurf_sub hWin, fun hs => (Finset.mem_sdiff.mp hs).2 hWin, hWle⟩)
    g_of
    (fun W hWm hnot hhit => by
      have hWin : W ∈ Surfaces_main := by by_contra hno; exact hnot (Finset.mem_sdiff.mpr ⟨hWm, hno⟩)
      exact hg_spec W hWin hhit)
    (fun W hWm hnot hhit _ => by
      have hWin : W ∈ Surfaces_main := by by_contra hno; exact hnot (Finset.mem_sdiff.mpr ⟨hWm, hno⟩)
      exact hcut_bad W hWin hhit)
  dsimp only [p_f, p_g] at hb
  simp only [↓reduceIte, Bool.false_eq_true, Bool.not_true, Bool.false_and, add_zero] at hb
  have hc_out_eq : c_out = (c_out.1, c_out.2.1, 0) := by
    rcases c_out with ⟨a, b, c⟩; dsimp only at hc_out_t0; subst hc_out_t0; rfl
  let bg' := max (max pb (j1 + 1)) (max (j1 + 1 + 1) 5)
  let jg' := max (j1 + 1) 4
  have hb2_le : max bg' (jg' + 1) ≤ max bf (jf + 2) := by dsimp only [bg', jg', bf, jf, pb]; omega
  have hj2_le : jg' + 1 ≤ jf + 2 := by dsimp only [jg', jf]; omega
  have hbf_ge : jf ≤ bf := by dsimp only [bf, jf, pb]; omega
  have hcout_ge : c_out.2.1 ≤ c_out.1 := hch_out.2
  have h1 : enxTerm (bf, jf, 0) (q₁.b, q₁.j, 0) (max bg' (jg' + 1), jg' + 1, 1) c_out
        (bjhLiftedCap ⟨max pb (j1 + 1), j1 + 1, t1⟩ 133669) (l₁ * lZ) ≤
      enxTerm (bf, jf, 0) (q₁.b, q₁.j, 0) (max bf (jf + 2), jf + 2, 1) c_out
        (bjhLiftedCap ⟨max pb (j1 + 1), j1 + 1, t1⟩ 133669) (l₁ * lZ) := by
    rw [hc_out_eq]
    exact enxTerm_mono_slot2 hbf_ge hq₁_ch hcout_ge hb2_le hj2_le
  have h2 : cdivNat (bjhMixFast (bf, jf, 0) (q₁.b, q₁.j, 0) (max bg' (jg' + 1), jg' + 1, 1) c_out c_out)
        (13824 * l₁ * max 1 (lZ - 1)) ≤
      cdivNat (bjhMixFast (bf, jf, 0) (q₁.b, q₁.j, 0) (max bf (jf + 2), jf + 2, 1) c_out c_out)
        (13824 * l₁ * max 1 (lZ - 1)) := by
    rw [hc_out_eq]; unfold cdivNat
    exact Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_right
      (bjhMixFast_mono_slot2 hbf_ge hq₁_ch hcout_ge hb2_le hj2_le) _) 1)
  exact hb.trans (Nat.add_le_add h1 h2)

/-! ### Section 3: Unified 4-Mode Zero-`cAnc` Rung Handler & `G_230 \ T1 → 8K@60` Handler -/

/-- Helper: `checkFactorFailBox4Weff ... = true` implies `(we - 1) * symCount < layerNeed`. -/
private theorem mul_pred_lt_of_checkFactorFailBox4Weff {B J T b j t sym need M we : ℕ}
    (h : checkFactorFailBox4Weff B J T b j t sym need M we = true) :
    (we - 1) * sym < need := by
  unfold checkFactorFailBox4Weff at h
  dsimp only at h
  split_ifs at h with h0
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  omega

/-- Helper: if `ZP` is a height-2 prime containing `intersectionIdeal F Q` (`Irreducible F`, `¬ F ∣ Q`),
    then `ZP` is a minimal prime of `intersectionIdeal F Q`! -/
private theorem isMinimalPrime_intersection_of_height_two {F Q : Row 4}
    (hF : Irreducible F) (hndvd : ¬ F ∣ Q)
    {ZP : Ideal GeoJets} (hZp : ZP.IsPrime) (hZht : ZP.height = 2)
    (hFZ : toGeneric F ∈ ZP) (hQZ : toGeneric Q ∈ ZP) :
    (intersectionIdeal F Q).IsMinimalPrime ZP := by
  have _ : ZP.IsPrime := hZp
  have hle : intersectionIdeal F Q ≤ ZP := by
    rw [intersectionIdeal, Ideal.span_le]; intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hx'
    · exact hFZ
    · rw [Set.mem_singleton_iff.mp hx']; exact hQZ
  obtain ⟨P, hPmin, hPle⟩ := Ideal.exists_minimalPrimes_le hle
  have hrel : IsRelPrime (toGeneric F) (toGeneric Q) := by
    apply (UniqueFactorizationMonoid.isRelPrime_iff_no_prime_factors (fun hz => hF.ne_zero
      (K1_13_7_2_1.geometric_injective 4 (by simpa [toGeneric] using hz)))).mpr
    intro r hrf hrq hr
    obtain ⟨a, ha, he⟩ := K1_13_7_2_1.comap_span_prime hr hF.ne_zero hrf
    have had {x : Row 4} (h : r ∣ toGeneric x) : a ∣ x := by
      apply Ideal.mem_span_singleton.mp; rw [← he]; exact Ideal.mem_span_singleton.mpr h
    rcases hF.dvd_iff.mp (had hrf) with hu | hass
    · exact ha.not_isUnit hu
    · exact hndvd (hass.dvd.trans (had hrq))
  have hPht : P.height = 2 :=
    K1_13_6_1_2.pair_height
      (fun hz0 => hF.ne_zero (K1_13_7_2_1.geometric_injective 4 (by simpa [toGeneric] using hz0)))
      hrel hPmin
  have hPeq : P = ZP := by
    by_contra hne
    have _ : P.IsPrime := hPmin.isPrime
    have hlt : P.height < ZP.height := Ideal.height_strict_mono_of_isPrime (lt_of_le_of_ne hPle hne)
    rw [hPht, hZht] at hlt; exact lt_irrefl _ hlt
  rwa [← hPeq]

/-- Helper: `¬ F ∣ separant F` when `Irreducible F`, `1 ≤ (shape F).t`, `(shape F).t < K1.p`. -/
private theorem not_dvd_separant_of_irred {F : Row 4} (hF : Irreducible F)
    (ht1 : 1 ≤ (shape F).t) (ht_lt : (shape F).t < K1.p) : ¬ F ∣ separant F := by
  have hsep_ne : separant F ≠ 0 := separant_ne_zero_of_t_pos ht1 ht_lt
  intro hdvd; obtain ⟨R, hR⟩ := hdvd
  have hR0 : R ≠ 0 := fun h0 => hsep_ne (by rw [hR, h0, mul_zero])
  have hdeg := MvPolynomial.degreeOf_mul_eq (n := (3 : Fin 4)) hF.ne_zero hR0
  rw [← hR] at hdeg
  have h1 := (shape_separant_le (⟨le_rfl, le_rfl, le_rfl⟩ : InBox (shape F) (shape F))).2.2
  dsimp only [shape] at h1 hdeg ht1 ⊢; omega

/-- Helper: `¬ F ∣ separant^[k] F` for `1 ≤ k < (shape F).t` when `Irreducible F` and `(shape F).t < K1.p`. -/
private theorem not_dvd_iter_separant_of_irred {F : Row 4} (hF : Irreducible F)
    {k : ℕ} (hk1 : 1 ≤ k) (hk_lt : k < (shape F).t) (ht_lt : (shape F).t < K1.p) :
    ¬ F ∣ separant^[k] F := by
  have hne : separant^[k] F ≠ 0 := by
    have hdeg_pos : ∀ m, m ≤ (shape F).t → (separant^[m] F) ≠ 0 ∧ (shape (separant^[m] F)).t = (shape F).t - m := by
      intro m; induction m with
      | zero => intro _; exact ⟨hF.ne_zero, by simp⟩
      | succ n ih =>
        intro hn
        obtain ⟨hn0, hnt⟩ := ih (by omega)
        rw [Function.iterate_succ_apply']
        have htpos : 1 ≤ (shape (separant^[n] F)).t := by omega
        have htlt : (shape (separant^[n] F)).t < K1.p := by omega
        refine ⟨separant_ne_zero_of_t_pos htpos htlt, ?_⟩
        have hle := (shape_separant_le (⟨le_rfl, le_rfl, le_rfl⟩ : InBox (shape (separant^[n] F)) (shape (separant^[n] F)))).2.2
        have hge : (shape (separant^[n] F)).t - 1 ≤ (shape (separant (separant^[n] F))).t := by
          -- Leading `X 3`-monomial survives `pderiv 3` because `t < K1.p`!
          set G := separant^[n] F
          have hG_deg : G.degreeOf 3 = (shape G).t := rfl
          have hG_pos : 0 < G.degreeOf 3 := by omega
          obtain ⟨m0, hm0_supp, hm0_3⟩ : ∃ m0 ∈ G.support, m0 3 = G.degreeOf 3 := by
            rw [MvPolynomial.degreeOf_eq_sup]
            have hne_s : G.support.Nonempty := MvPolynomial.support_nonempty.mpr hn0
            obtain ⟨m0, hm0, hmax⟩ := Finset.exists_max_image G.support (fun s => s 3) hne_s
            exact ⟨m0, hm0, le_antisymm (Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s 3) hm0)
              (Finset.sup_le fun s hs => hmax s hs)⟩
          let m' : Fin 4 →₀ ℕ := m0 - Finsupp.single 3 1
          have hm'_add : m' + Finsupp.single 3 1 = m0 := by
            ext i; by_cases hi : i = 3
            · subst hi; simp [m']; omega
            · simp [m', Ne.symm hi]
          have hm'_supp : m' ∈ (separant G).support := by
            rw [MvPolynomial.mem_support_iff, separant, MvPolynomial.coeff_pderiv, hm'_add]
            have h3eq : m' 3 + 1 = m0 3 := by
              have := congrArg (fun f : Fin 4 →₀ ℕ => f 3) hm'_add; simpa using this
            have hmul_ne : (G.coeff m0) * ((m0 3 : ℕ) : Polynomial Geom) ≠ 0 := by
              refine mul_ne_zero (MvPolynomial.mem_support_iff.mp hm0_supp) ?_
              have _ : CharP Geom K1.p := charP_of_injective_ringHom K1_13.embed.injective K1.p
              have _ : CharP (Polynomial Geom) K1.p :=
                charP_of_injective_ringHom (Polynomial.C_injective (R := Geom)) K1.p
              intro h0
              have hdvd := (CharP.cast_eq_zero_iff (Polynomial Geom) K1.p (m0 3)).mp h0
              have hlt' : m0 3 < K1.p := by omega
              exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
            rw [← h3eq] at hmul_ne
            simpa [mul_comm, Nat.cast_add, Nat.cast_one] using hmul_ne
          have h3 : m' 3 = (shape G).t - 1 := by simp [m', hm0_3, hG_deg]
          change (shape G).t - 1 ≤ (separant G).degreeOf 3
          rw [← h3, MvPolynomial.degreeOf_eq_sup]
          exact Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s 3) hm'_supp
        have hle' : (shape (separant (separant^[n] F))).t ≤ (shape (separant^[n] F)).t - 1 := hle
        omega
    exact (hdeg_pos k (by omega)).1
  intro hdvd; obtain ⟨R, hR⟩ := hdvd
  have hR0 : R ≠ 0 := fun h0 => hne (by rw [hR, h0, mul_zero])
  have hdeg := MvPolynomial.degreeOf_mul_eq (n := (3 : Fin 4)) hF.ne_zero hR0
  rw [← hR] at hdeg
  have h1 := (shape_iter_separant_le (⟨le_rfl, le_rfl, le_rfl⟩ : InBox (shape F) (shape F)) k).2.2
  dsimp only [shape] at h1 hdeg hk1 hk_lt ⊢; omega

/-- **Unified ENX-Mode Core (`rung_enx_mode_core_77`):**
    Handles the exact 9-way mark partition for BOTH Mode 2 (`useNi2 = true, Q₁ = Q_in, we_in = we`)
    and Mode 3 (`useNi2 = false, Q₁ = Q_230, we_in = 1`)! -/
private theorem rung_enx_mode_core_77 {w_msg : I → K} {Γ Γ_lo : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w_msg Γ s) (hsub : Γ_lo ⊆ Γ)
    (B_out : Bank4Data Γ s)
    {c_out : BJHCap} (hBout_b : B_out.box.b = c_out.1) (hBout_j : B_out.box.j = c_out.2.1)
    (hch_out : Chamber3 c_out) (hc_out_t0 : c_out.2.2 = 0)
    (hc_out_pos : 1 ≤ c_out.1 ∧ 1 ≤ c_out.2.1)
    (hc_out_b : c_out.1 ≤ 35000) (hc_out_j : c_out.2.1 ≤ 15000) (hBout_sh : B_out.shift ≤ 100)
    {Q_230 : Row 4} (hQ230_box : InBox (shape Q_230) ⟨308, 129, 43⟩)
    (regOnly : Bool)
    (BadPairs : Finset (Row 4 × Row 4))
    (hBad : ∀ pq ∈ BadPairs, ∃ b_a j_a t_a : ℕ,
      Irreducible pq.1 ∧ InBox (shape pq.1) ⟨b_a, j_a, t_a⟩ ∧ 1 ≤ (shape pq.1).t ∧
      t_a < K1.p ∧ j_a < K1.p ∧ ¬ (j_a = 3 ∧ t_a = 1) ∧ ¬ pq.1 ∣ pq.2 ∧
      K1_13.TrueWeightLE pq.1 2000000000 ∧ K1_13.TrueWeightLE pq.2 5000000000)
    (hnot_g2 : ∀ γ ∈ Γ_lo, γ ∉ GlobalDim2Cont Γ s BadPairs)
    {F : Row 4} (hF : Irreducible F) (hF_ndvd230 : ¬ F ∣ Q_230)
    (hQ230_on : if regOnly then (F, separant F) ∈ BadPairs ∧ K1_13.TrueWeightLE (separant F) 2000000000 ∧
        ∀ γ ∈ Γ_lo, atJet (separant F) (extend (s γ)) ≠ 0 → atJet Q_230 (extend (s γ)) = 0
      else ∀ γ ∈ Γ_lo, atJet Q_230 (extend (s γ)) = 0)
    {b1 j1 t1 : ℕ} (hF_box : InBox (shape F) ⟨b1, j1, t1⟩) (ht1 : 1 ≤ (shape F).t)
    (hb1 : 1 ≤ b1) (hj3 : 3 ≤ j1) (ht1_ge : 1 ≤ t1) (h3t : 3 * t1 ≤ j1)
    (hb_cap : b1 ≤ 1143) (hj_cap : j1 ≤ 163)
    {Q₁ : Row 4} (hproper₁ : ¬ F ∣ Q₁) {q₁ : Shape}
    (hq₁_pos : 1 ≤ q₁.b ∧ 1 ≤ q₁.j) (hq₁_ch : q₁.j ≤ q₁.b) (hQ₁_box : InBox (shape Q₁) q₁)
    (hq₁_b : q₁.b ≤ 35000) (hq₁_j : q₁.j ≤ 15000)
    {we_in : ℕ} (hwe : 1 ≤ we_in) (hwe_le : we_in ≤ 400)
    (useNi2 : Bool) (hno_ni2 : useNi2 = false → Q₁ = Q_230)
    (skipMain : Bool)
    (Surfaces_lo : Finset (Ideal GeoJets))
    (hSurf_sub : Surfaces_lo ⊆ (intersectionIdeal F Q₁).minimalPrimesFinset)
    (S_hi_rem : Finset (Ideal GeoJets))
    (hShi_sub : S_hi_rem ⊆ (intersectionIdeal F (separant F)).minimalPrimesFinset)
    (hShi_spec : ∀ W ∈ S_hi_rem, IsKeptSurface B_out W ∧
      (toGeneric Q_230 ∈ W ∨ (regOnly = true ∧ (F, separant F) ∈ BadPairs ∧ toGeneric (separant F) ∈ W)) ∧
      (∀ g : Row 4, toGeneric g ∈ W → toGeneric (separant g) ∉ W → Invariant g W →
        ∃ pq ∈ BadPairs, intersectionIdeal pq.1 pq.2 ≤ W ∧
          (K1_13.TrueWeightLE pq.2 2000000000 ∨ toGen pq.2 ∈ (W.comap genToGeo) ^ 3)))
    (hSurf_cov : ∀ γ ∈ Γ_lo,
      (∃ W ∈ Surfaces_lo, W ≤ markIdeal (extend (s γ))) ∨
      (∃ W ∈ S_hi_rem, W ≤ markIdeal (extend (s γ)) ∧
        ∀ h : (∃ k, 1 ≤ k ∧ k < (shape F).t ∧ toGeneric (separant^[k] F) ∈ W ∧
          toGeneric (separant (separant^[k] F)) ∉ W),
          atJet (separant (separant^[Classical.choose h] F)) (extend (s γ)) ≠ 0))
    (hskip : skipMain = true → ∀ W ∈ Surfaces_lo, IsKeptSurface B_out W)
    (hW_spec : ∀ W (hWin : W ∈ Surfaces_lo),
      (we_in : ℕ∞) ≤ cycleLength (intersectionIdeal F Q₁) W
        (Ideal.mem_minimalPrimesFinset.mp (hSurf_sub hWin)).isPrime ∧
      (toGeneric Q_230 ∈ W → ∀ g : Row 4, toGeneric g ∈ W → toGeneric (separant g) ∉ W → Invariant g W →
        ∃ pq ∈ BadPairs, intersectionIdeal pq.1 pq.2 ≤ W ∧
          (K1_13.TrueWeightLE pq.2 2000000000 ∨ toGen pq.2 ∈ (W.comap genToGeo) ^ 3))) :
    let pb := max b1 j1; let bf := max pb (max (j1 + 1) 5); let jf := max j1 4
    let c0 : BJHCap := (bf, jf, 0)
    let c1 : BJHCap := (q₁.b, q₁.j, 0)
    let c0_sep : BJHCap := (max (pb - 1) (max (j1 - 3) 4), max (j1 - 3) 4, 0)
    let c2 : BJHCap := (max bf (jf + 1), jf + 1, 1)
    let c2_s : BJHCap := (max bf (jf + 2), jf + 2, 1)
    let c3p : BJHCap := (max (bf - 1) 4, max (jf - 2) 4, 0)
    let c230 : BJHCap := (308, 129, 0)
    let c4b : BJHCap := bjhLiftedCap ⟨pb, j1, t1⟩ 133437
    let c4_s2 : BJHCap := bjhLiftedCap ⟨max pb (j1 + 1), j1 + 1, 1⟩ 133437
    let c4_u : BJHCap := (max c4b.1 c4_s2.1, max c4b.2.1 c4_s2.2.1, max c4b.2.2 c4_s2.2.2)
    let c4e_g : BJHCap := bjhLiftedCap ⟨max pb (j1 + 1), j1 + 1, t1⟩ 133669
    let lZ_out := B_out.shift + 1
    ∃ (Γ_keep : Finset K) (S_keep : Finset (Ideal GeoJets)) (gOf : Ideal GeoJets → Row 4),
      Γ_keep ⊆ Γ_lo ∧ S_keep ⊆ Surfaces_lo ∪ S_hi_rem ∧
      (Γ_lo \ Γ_keep).card ≤
        (if skipMain then 0 else
          enxTerm c0 c1 c2_s c_out c4e_g (we_in * lZ_out) +
          cdivNat (bjhMixFast c0 c1 c2_s c_out c_out) (13824 * we_in * max 1 (lZ_out - 1))) +
        (bvpTerm c0 c230 c2 c230 c4b 1 + bvpTerm c0 c230 c2 c3p c4b 1) +
        (if useNi2 then bvpTerm c0 c1 c2 c230 c4b we_in + cdivNat (bjhMixFast c0 c1 c2 c230 c230) (13824 * we_in) else 0) +
        (2 * (1 + 2 * 133672 * (bf - 1)) * (bf * 308) + 2 * 133671 * (bf * 308)) +
        (bvpTerm c0 c0_sep c2_s c2_s c4_s2 1 + cdivNat (bjhMixFast c0 c0_sep c2_s c2_s c0) 13824) +
        (bvpTerm c0 c1 c2_s c0_sep c4_u we_in + cdivNat (bjhMixFast c0 c1 c2_s c0_sep c0) (13824 * we_in)) +
        singNiKCost b1 j1 t1 c0 +
        (2 * (1 + 2 * 133672 * (bf - 1)) * (bf * bf) + 2 * 133671 * (bf * bf)) +
        bf * bf + b1 ∧
      (∀ W ∈ S_keep, IsKeptSurface B_out W ∧
        (toGeneric Q_230 ∈ W ∨ (regOnly = true ∧ (F, separant F) ∈ BadPairs ∧ toGeneric (separant F) ∈ W)) ∧
        InBox (shape (gOf W)) ⟨b1, j1, t1⟩ ∧ toGeneric (gOf W) ∈ W ∧ toGeneric (separant (gOf W)) ∉ W ∧
        Invariant (gOf W) W ∧ toGeneric (K1_13_6.membershipTest (gOf W)) ∉ W) ∧
      ∀ γ ∈ Γ_keep, ∃ W ∈ S_keep, W ≤ markIdeal (extend (s γ)) ∧
        atJet (separant (gOf W)) (extend (s γ)) ≠ 0 ∧
        ∀ C : K1_13_6_3.JetIdeal,
          (divisorIdeal W (K1_13_6.membershipTest (gOf W))).IsMinimalPrime C → Invariant (gOf W) C → ¬ C ≤ markIdeal (extend (s γ)) := by
  classical
  dsimp only
  let pb := max b1 j1; let bf := max pb (max (j1 + 1) 5); let jf := max j1 4
  let lZ_out := B_out.shift + 1
  have hK1p_big : 2000000000 < K1.p := by decide
  have hj_lt : j1 < K1.p := by omega
  have ht_lt : t1 < K1.p := by omega
  have hprod_lt1 : max b1 j1 * q₁.b < K1.p := by
    have h1 : max b1 j1 ≤ 1143 := by omega
    have h2 : 1143 * 35000 < K1.p := by decide
    exact lt_of_le_of_lt (Nat.mul_le_mul h1 hq₁_b) h2
  have hprod_lt230 : max b1 j1 * 308 < K1.p := by
    have h1 : max b1 j1 ≤ 1143 := by omega
    have h2 : 1143 * 308 < K1.p := by decide
    exact lt_of_le_of_lt (Nat.mul_le_mul_right 308 h1) h2
  have hprod_lt_sing : max b1 j1 * max (max b1 j1) (max (j1 + 1) 5) < K1.p := by
    have h1 : max b1 j1 ≤ 1143 := by omega
    have h2 : max (max b1 j1) (max (j1 + 1) 5) ≤ 1143 := by omega
    have h3 : 1143 * 1143 < K1.p := by decide
    exact lt_of_le_of_lt (Nat.mul_le_mul h1 h2) h3
  have hon_all : ∀ γ ∈ Γ_lo, atJet F (extend (s γ)) = 0 := fun γ hγ => by
    rcases hSurf_cov γ hγ with ⟨W, hWin, hWle⟩ | ⟨W, hWin, hWle, _⟩
    · exact K1_13_6_1.mem_markIdeal.mp (hWle ((Ideal.mem_minimalPrimesFinset.mp (hSurf_sub hWin)).le
        (Ideal.subset_span (Or.inl rfl))))
    · exact K1_13_6_1.mem_markIdeal.mp (hWle ((Ideal.mem_minimalPrimesFinset.mp (hShi_sub hWin)).le
        (Ideal.subset_span (Or.inl rfl))))
  have hQ₁_of_surf : ∀ {γ : K} {W : Ideal GeoJets}, W ∈ Surfaces_lo → W ≤ markIdeal (extend (s γ)) →
      atJet Q₁ (extend (s γ)) = 0 := fun hWin hWle =>
    K1_13_6_1.mem_markIdeal.mp (hWle ((Ideal.mem_minimalPrimesFinset.mp (hSurf_sub hWin)).le
      (Ideal.subset_span (Or.inr (Set.mem_singleton _)))))
  have hproper_sep : ¬ F ∣ separant F := not_dvd_separant_of_irred hF ht1 (lt_of_le_of_lt hF_box.2.2 ht_lt)
  have hheight_inter : ∀ {Q : Row 4}, ¬ F ∣ Q → ∀ {W : Ideal GeoJets},
      (intersectionIdeal F Q).IsMinimalPrime W → W.height = 2 := fun {Q} hndvd {W} hWm => by
    have hrel : IsRelPrime (toGeneric F) (toGeneric Q) := by
      apply (UniqueFactorizationMonoid.isRelPrime_iff_no_prime_factors (fun hz => hF.ne_zero
        (K1_13_7_2_1.geometric_injective 4 (by simpa [toGeneric] using hz)))).mpr
      intro r hrf hrq hr
      obtain ⟨a, ha, he⟩ := K1_13_7_2_1.comap_span_prime hr hF.ne_zero hrf
      have had {x : Row 4} (h : r ∣ toGeneric x) : a ∣ x := by
        apply Ideal.mem_span_singleton.mp; rw [← he]; exact Ideal.mem_span_singleton.mpr h
      rcases hF.dvd_iff.mp (had hrf) with hu | hass
      · exact ha.not_isUnit hu
      · exact hndvd (hass.dvd.trans (had hrq))
    exact K1_13_6_1_2.pair_height
      (fun hz0 => hF.ne_zero (K1_13_7_2_1.geometric_injective 4 (by simpa [toGeneric] using hz0)))
      hrel hWm
  have hW_ht (W : Ideal GeoJets) (hWin : W ∈ Surfaces_lo) : W.height = 2 :=
    hheight_inter hproper₁ (Ideal.mem_minimalPrimesFinset.mp (hSurf_sub hWin))
  have hW_cut (W : Ideal GeoJets) (hWin : W ∈ Surfaces_lo) (hnk : ¬ IsKeptSurface B_out W) :
      ∃ Q_Z : Row 4, (shape Q_Z).b ≤ c_out.1 ∧ (shape Q_Z).j ≤ c_out.2.1 ∧ toGeneric Q_Z ∉ W ∧
        ∀ γ ∈ Γ, OrderAt Q_Z (extend (s γ)) lZ_out := by
    obtain ⟨_, Q_Z, hQb, hQnot, hQord⟩ :=
      exists_surface_cut_of_pair B_out hF ht1 hproper₁
        ((Nat.mul_le_mul (hF_box.1.trans (le_max_left _ _)) hQ₁_box.1).trans_lt hprod_lt1)
        (Ideal.mem_minimalPrimesFinset.mp (hSurf_sub hWin)) hnk
    exact ⟨Q_Z, hBout_b ▸ hQb.1, hBout_j ▸ hQb.2.1, hQnot, hQord⟩
  -- Step 1: Split off `Γ_r1` when `j1 = 3 ∧ t1 = 1`!
  let Γ_r1 := if j1 = 3 ∧ t1 = 1 then Γ_lo.filter fun γ => atJet (separant F) (extend (s γ)) = 0 else ∅
  let Γ' := Γ_lo \ Γ_r1
  have hΓ_r1_card : Γ_r1.card ≤ b1 := by
    dsimp only [Γ_r1]; split_ifs with hj3t1
    · exact row1_pad_bound_77 hm ((Finset.filter_subset _ _).trans hsub) hF_box ht1 hj_lt hj3t1
        (fun γ hγ => (Finset.mem_filter.mp hγ).2)
    · simp
  have hΓ'_sub : Γ' ⊆ Γ := Finset.sdiff_subset.trans hsub
  have hΓ'_lo : Γ' ⊆ Γ_lo := Finset.sdiff_subset
  have hlo_le : Γ_lo.card ≤ Γ'.card + Γ_r1.card := by
    have h1 : Γ_lo ⊆ Γ' ∪ Γ_r1 := fun γ hγ => by
      by_cases hr : γ ∈ Γ_r1
      · exact Finset.mem_union_right _ hr
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hγ, hr⟩)
    exact (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
  -- Helper predicate: `IsCont H W γ` (`H` continued on `W` at `γ`)
  let IsCont (H : Row 4) (W : Ideal GeoJets) (γ : K) : Prop :=
    toGeneric (K1_13_6.membershipTest H) ∈ W ∨
      ∃ C : K1_13_6_3.JetIdeal,
        toGeneric (K1_13_6.membershipTest H) ∉ W ∧
        (divisorIdeal W (K1_13_6.membershipTest H)).IsMinimalPrime C ∧
        Invariant H C ∧ C ≤ markIdeal (extend (s γ))
  -- Helper: canonical `g_of W` for each `W ∈ Surfaces_lo`
  -- Regular `W` (`separant F ∉ W`): `g_of W = F`.
  -- Non-cylindrical singular `W`: `g_of W = separant^[k] F` for chosen `1 ≤ k < t(F)` with `separant^[k] F ∈ W, separant^[k+1] F ∉ W`.
  let IsNonCylSing (W : Ideal GeoJets) : Prop :=
    toGeneric (separant F) ∈ W ∧
    ∃ k, 1 ≤ k ∧ k < (shape F).t ∧
      toGeneric (separant^[k] F) ∈ W ∧ toGeneric (separant (separant^[k] F)) ∉ W
  let kOf (W : Ideal GeoJets) : ℕ :=
    if h : IsNonCylSing W then Classical.choose h.2 else 0
  let gOf (W : Ideal GeoJets) : Row 4 :=
    if toGeneric (separant F) ∉ W then F
    else if IsNonCylSing W then separant^[kOf W] F
    else F
  -- Define the 8 subsets of `Γ'`!
  let Γ_u := Γ'.filter fun γ =>
    ∃ W ∈ (intersectionIdeal F (separant F)).minimalPrimesFinset,
      W ≤ markIdeal (extend (s γ)) ∧ ∀ γ' ∈ Γ', W ≤ markIdeal (extend (s γ')) → γ' = γ
  let Γ_cyl := Γ'.filter fun γ =>
    ∃ W ∈ (intersectionIdeal F (separant F)).minimalPrimesFinset,
      W ≤ markIdeal (extend (s γ)) ∧ ∀ m, toGeneric (liftLower (coeff3 F m)) ∈ W
  let Γ_zsep := Γ'.filter fun γ =>
    ∃ W ∈ Surfaces_lo, W ≤ markIdeal (extend (s γ)) ∧
      ((toGeneric (separant F) ∉ W ∧ atJet (separant F) (extend (s γ)) = 0) ∨
       (IsNonCylSing W ∧ atJet (separant (separant^[kOf W] F)) (extend (s γ)) = 0))
  let Γ_nik := Γ'.filter fun γ =>
    ∃ k, 1 ≤ k ∧ k < (shape F).t ∧
      atJet (separant^[k] F) (extend (s γ)) = 0 ∧
      atJet (separant (separant^[k] F)) (extend (s γ)) ≠ 0 ∧
      ∃ W ∈ (intersectionIdeal (separant^[k] F) F).minimalPrimesFinset,
        W ≤ markIdeal (extend (s γ)) ∧ ¬ Invariant (separant^[k] F) W
  let Q230OrSep (W : Ideal GeoJets) : Prop :=
    toGeneric Q_230 ∈ W ∨ (regOnly = true ∧ (F, separant F) ∈ BadPairs ∧ toGeneric (separant F) ∈ W)
  let Γ_cont_sing := Γ'.filter fun γ =>
    ∃ W ∈ Surfaces_lo ∪ S_hi_rem, IsNonCylSing W ∧ Q230OrSep W ∧ Invariant (separant^[kOf W] F) W ∧
      W ≤ markIdeal (extend (s γ)) ∧
      atJet (separant (separant^[kOf W] F)) (extend (s γ)) ≠ 0 ∧
      IsCont (separant^[kOf W] F) W γ
  let Γ_ni2 := if useNi2 then (Γ' \ Γ_zsep).filter fun γ =>
    ∃ W ∈ Surfaces_lo, W ≤ markIdeal (extend (s γ)) ∧ ¬ Q230OrSep W ∧
      (toGeneric (separant F) ∉ W ∨ IsNonCylSing W)
    else ∅
  let Γ_ni1 := Γ'.filter fun γ =>
    atJet (separant F) (extend (s γ)) ≠ 0 ∧
    ∃ W ∈ (intersectionIdeal F Q_230).minimalPrimesFinset,
      W ≤ markIdeal (extend (s γ)) ∧ ¬ Invariant F W
  let Γ_cont_sm := Γ'.filter fun γ =>
    atJet (separant F) (extend (s γ)) ≠ 0 ∧
    ∃ W ∈ Surfaces_lo, toGeneric (separant F) ∉ W ∧ toGeneric Q_230 ∈ W ∧
      Invariant F W ∧ W ≤ markIdeal (extend (s γ)) ∧ IsCont F W γ
  let Γ_main := Γ' \ (Γ_u ∪ Γ_cyl ∪ Γ_zsep ∪ Γ_nik ∪ Γ_cont_sing ∪ Γ_ni2 ∪ Γ_ni1 ∪ Γ_cont_sm)
  -- Bound each of the 9 pieces!
  have h_u : Γ_u.card ≤ bf * bf := by
    refine uniq_sing_card_le (Γ := Γ) (s := s) hF hF_box ht1 ht_lt fun γ hγ => ?_
    obtain ⟨W, hWm, hWle, hu⟩ := (Finset.mem_filter.mp hγ).2
    exact ⟨W, hWm, hWle, fun γ' hγ' hle => hu γ' (Finset.mem_filter.mp hγ').1 hle⟩
  have h_cyl : Γ_cyl.card ≤
      bvpTerm (bf, jf, 0) (max (pb - 1) (max (j1 - 3) 4), max (j1 - 3) 4, 0)
        (max bf (jf + 2), jf + 2, 1) (max bf (jf + 2), jf + 2, 1)
        (bjhLiftedCap ⟨max pb (j1 + 1), j1 + 1, 1⟩ 133437) 1 +
      cdivNat (bjhMixFast (bf, jf, 0) (max (pb - 1) (max (j1 - 3) 4), max (j1 - 3) 4, 0)
        (max bf (jf + 2), jf + 2, 1) (max bf (jf + 2), jf + 2, 1) (bf, jf, 0)) 13824 := by
    by_cases hj3t1 : j1 = 3 ∧ t1 = 1
    · have hemp : Γ_cyl = ∅ := Finset.eq_empty_of_forall_notMem fun γ hγ => by
        have hγ' := (Finset.mem_filter.mp hγ).1
        obtain ⟨W, hWm, hWle, _⟩ := (Finset.mem_filter.mp hγ).2
        have hsep0 : atJet (separant F) (extend (s γ)) = 0 :=
          K1_13_6_1.mem_markIdeal.mp (hWle ((Ideal.mem_minimalPrimesFinset.mp hWm).le
            (Ideal.subset_span (Or.inr (Set.mem_singleton _)))))
        have hnotr1 := (Finset.mem_sdiff.mp hγ').2
        dsimp only [Γ_r1] at hnotr1; rw [if_pos hj3t1] at hnotr1
        exact hnotr1 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hγ').1, hsep0⟩)
      rw [hemp, Finset.card_empty]; exact Nat.zero_le _
    · exact cyl_not_bound_77 hm ((Finset.filter_subset _ _).trans hΓ'_sub) hF hF_box ht1 hj_lt
        hb1 hj3 ht1_ge h3t hj3t1 (fun γ hγ => (Finset.mem_filter.mp hγ).2)
  have h_zsep : Γ_zsep.card ≤
      bvpTerm (bf, jf, 0) (q₁.b, q₁.j, 0) (max bf (jf + 2), jf + 2, 1)
        (max (pb - 1) (max (j1 - 3) 4), max (j1 - 3) 4, 0)
        (max (bjhLiftedCap ⟨pb, j1, t1⟩ 133437).1 (bjhLiftedCap ⟨max pb (j1 + 1), j1 + 1, 1⟩ 133437).1,
         max (bjhLiftedCap ⟨pb, j1, t1⟩ 133437).2.1 (bjhLiftedCap ⟨max pb (j1 + 1), j1 + 1, 1⟩ 133437).2.1,
         max (bjhLiftedCap ⟨pb, j1, t1⟩ 133437).2.2 (bjhLiftedCap ⟨max pb (j1 + 1), j1 + 1, 1⟩ 133437).2.2) we_in +
      cdivNat (bjhMixFast (bf, jf, 0) (q₁.b, q₁.j, 0) (max bf (jf + 2), jf + 2, 1)
        (max (pb - 1) (max (j1 - 3) 4), max (j1 - 3) 4, 0) (bf, jf, 0)) (13824 * we_in) := by
    by_cases hj3t1 : j1 = 3 ∧ t1 = 1
    · have hemp : Γ_zsep = ∅ := Finset.eq_empty_of_forall_notMem fun γ hγ => by
        have hγ' := (Finset.mem_filter.mp hγ).1
        obtain ⟨W, _, hWle, hcase⟩ := (Finset.mem_filter.mp hγ).2
        have hsep0 : atJet (separant F) (extend (s γ)) = 0 := by
          rcases hcase with ⟨_, h0⟩ | ⟨⟨hsepW, _⟩, _⟩
          · exact h0
          · exact K1_13_6_1.mem_markIdeal.mp (hWle hsepW)
        have hnotr1 := (Finset.mem_sdiff.mp hγ').2
        dsimp only [Γ_r1] at hnotr1; rw [if_pos hj3t1] at hnotr1
        exact hnotr1 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hγ').1, hsep0⟩)
      rw [hemp, Finset.card_empty]; exact Nat.zero_le _
    · let S_zsep := Surfaces_lo.filter fun W => toGeneric (separant F) ∉ W ∨ IsNonCylSing W
      let Γ_W (W : Ideal GeoJets) : Finset K :=
        Γ_zsep.filter fun γ =>
          if toGeneric (separant F) ∉ W then atJet (separant F) (extend (s γ)) = 0
          else atJet (separant (separant^[kOf W] F)) (extend (s γ)) = 0
      refine rung_zsep_77 hm ((Finset.filter_subset _ _).trans hΓ'_sub) hF hF_box ht1 hj_lt
        hb1 hj3 ht1_ge h3t hj3t1 hproper₁ ⟨by dsimp only; omega, hq₁_ch⟩ rfl ⟨hQ₁_box.1, hQ₁_box.2.1⟩ hwe
        S_zsep ((Finset.filter_subset _ _).trans hSurf_sub) Γ_W (fun _ _ => Finset.filter_subset _ _)
        (fun γ hγ => by
          obtain ⟨W, hWin, hWle, hcase⟩ := (Finset.mem_filter.mp hγ).2
          rcases hcase with ⟨hnot, h0⟩ | ⟨hnc, h0⟩
          · exact ⟨W, Finset.mem_filter.mpr ⟨hWin, Or.inl hnot⟩,
              Finset.mem_filter.mpr ⟨hγ, by rw [ite_eq_left hnot]; exact h0⟩, hWle⟩
          · exact ⟨W, Finset.mem_filter.mpr ⟨hWin, Or.inr hnc⟩,
              Finset.mem_filter.mpr ⟨hγ, by rw [ite_eq_right (not_not.mpr hnc.1)]; exact h0⟩, hWle⟩)
        (fun W hWin _ => by
          have hWlo := (Finset.mem_filter.mp hWin).1
          refine ⟨(hW_spec W hWlo).1, ?_⟩
          by_cases hnot : toGeneric (separant F) ∉ W
          · have hs := shape_separant_le hF_box
            have hsb : (shape (separant F)).b ≤ max (pb - 1) (max (j1 - 3) 4) := by
              have h1 := hs.1; dsimp only [pb] at h1 ⊢; omega
            have hsj : (shape (separant F)).j ≤ max (j1 - 3) 4 := by
              have h1 := hs.2.1; dsimp only at h1 ⊢; omega
            exact ⟨separant F, hsb, hsj, hnot,
              fun γ hγ _ => by have h1 := (Finset.mem_filter.mp hγ).2; rwa [ite_eq_left hnot] at h1⟩
          · have hnc : IsNonCylSing W := ((Finset.mem_filter.mp hWin).2).resolve_left hnot
            have hk_spec := Classical.choose_spec hnc.2
            have hkeq : kOf W = Classical.choose hnc.2 := by dsimp only [kOf]; rw [dite_eq_left hnc]
            have hs := shape_separant_le (shape_iter_separant_le hF_box (kOf W))
            have hkb : (shape (separant (separant^[kOf W] F))).b ≤ max (pb - 1) (max (j1 - 3) 4) := by
              have h1 := hs.1; dsimp only [pb] at h1 ⊢; omega
            have hkj : (shape (separant (separant^[kOf W] F))).j ≤ max (j1 - 3) 4 := by
              have h1 := hs.2.1; dsimp only at h1 ⊢; omega
            refine ⟨separant (separant^[kOf W] F), hkb, hkj, hkeq ▸ hk_spec.2.2.2, fun γ hγ _ => ?_⟩
            have h1 := (Finset.mem_filter.mp hγ).2; rwa [ite_eq_right hnot] at h1)
  have h_nik : Γ_nik.card ≤ singNiKCost b1 j1 t1 (bf, jf, 0) :=
    sing_ni_k_bound_77_cov hm ((Finset.filter_subset _ _).trans hΓ'_sub) hF hF_box h3t ht1 ht_lt
      hprod_lt_sing (fun γ hγ => hon_all γ (hΓ'_lo (Finset.mem_filter.mp hγ).1))
      (fun γ hγ => (Finset.mem_filter.mp hγ).2)
  have h_cont_sing : Γ_cont_sing.card ≤
      2 * (1 + 2 * 133672 * (bf - 1)) * (bf * bf) + 2 * 133671 * (bf * bf) := by
    have hFb : (shape F).b ≤ bf := hF_box.1.trans (by dsimp only [bf, pb]; omega)
    have hsb : (shape (separant F)).b ≤ bf := (shape_separant_le hF_box).1.trans (by dsimp only [bf, pb]; omega)
    refine continued_marks_sing_bound_sym3_76 hm ((Finset.filter_subset _ _).trans hΓ'_sub) BadPairs hBad
      (fun γ hγ => hnot_g2 γ (hΓ'_lo (Finset.mem_filter.mp hγ).1))
      F (separant F) hF ht1 hproper_sep hFb hsb
      (fun W => separant^[kOf W] F)
      (fun W _ => (shape_iter_separant_le hF_box (kOf W)).1.trans (by dsimp only [bf, pb]; omega))
      (fun γ hγ => by
        obtain ⟨W, hWu, hnc, hQ230W, hinv, hWle, hsepne, hcont⟩ := (Finset.mem_filter.mp hγ).2
        have hk_spec := Classical.choose_spec hnc.2
        have hkeq : kOf W = Classical.choose hnc.2 := by dsimp only [kOf]; rw [dite_eq_left hnc]
        rcases Finset.mem_union.mp hWu with hWlo | hWhi
        · have hWm_sep : (intersectionIdeal F (separant F)).IsMinimalPrime W :=
            isMinimalPrime_intersection_of_height_two hF hproper_sep
              (Ideal.mem_minimalPrimesFinset.mp (hSurf_sub hWlo)).isPrime (hW_ht W hWlo)
              ((Ideal.mem_minimalPrimesFinset.mp (hSurf_sub hWlo)).le (Ideal.subset_span (Or.inl rfl)))
              hnc.1
          have hbad_pair : ∃ pq ∈ BadPairs, intersectionIdeal pq.1 pq.2 ≤ W ∧
              (K1_13.TrueWeightLE pq.2 2000000000 ∨ toGen pq.2 ∈ (W.comap genToGeo) ^ 3) := by
            rcases hQ230W with hq | ⟨hr, hbp, _⟩
            · exact (hW_spec W hWlo).2 hq (separant^[kOf W] F) (hkeq ▸ hk_spec.2.2.1) (hkeq ▸ hk_spec.2.2.2) hinv
            · have htw_sep : K1_13.TrueWeightLE (separant F) 2000000000 := by
                have h := hQ230_on; simp only [hr, ↓reduceIte] at h; exact h.2.1
              exact ⟨(F, separant F), hbp, hWm_sep.le, Or.inl htw_sep⟩
          exact ⟨W, hWm_sep, hkeq ▸ hk_spec.2.2.1, hkeq ▸ hk_spec.2.2.2, hinv, hWle, hsepne, hbad_pair, hcont⟩
        · exact ⟨W, Ideal.mem_minimalPrimesFinset.mp (hShi_sub hWhi), hkeq ▸ hk_spec.2.2.1, hkeq ▸ hk_spec.2.2.2,
            hinv, hWle, hsepne,
            (hShi_spec W hWhi).2.2 (separant^[kOf W] F) (hkeq ▸ hk_spec.2.2.1) (hkeq ▸ hk_spec.2.2.2) hinv, hcont⟩)
  have h_ni2 : Γ_ni2.card ≤
      (if useNi2 then bvpTerm (bf, jf, 0) (q₁.b, q₁.j, 0) (max bf (jf + 1), jf + 1, 1) (308, 129, 0)
        (bjhLiftedCap ⟨pb, j1, t1⟩ 133437) we_in +
        cdivNat (bjhMixFast (bf, jf, 0) (q₁.b, q₁.j, 0) (max bf (jf + 1), jf + 1, 1) (308, 129, 0) (308, 129, 0))
          (13824 * we_in) else 0) := by
    dsimp only [Γ_ni2]; split_ifs with hu
    · let S_ni2 := Surfaces_lo.filter fun W => ¬ Q230OrSep W ∧ (toGeneric (separant F) ∉ W ∨ IsNonCylSing W)
      exact rung_ni_c2_nos2_77 hm (((Finset.filter_subset _ _).trans Finset.sdiff_subset).trans hΓ'_sub) hF hF_box ht1
        hb1 hj3 ht1_ge h3t
        (fun γ hγ => hon_all γ (hΓ'_lo (Finset.mem_sdiff.mp (Finset.mem_filter.mp hγ).1).1))
        hproper₁ hq₁_pos hq₁_ch hQ₁_box
        (fun γ hγ => by
          obtain ⟨W, hWin, hWle, _, _⟩ := (Finset.mem_filter.mp hγ).2
          exact hQ₁_of_surf hWin hWle)
        (c_sm := (308, 129, 0)) ⟨by decide, by decide⟩ rfl ⟨by decide, by decide⟩ ⟨hQ230_box.1, hQ230_box.2.1⟩
        (fun γ hγ => by
          cases hr : regOnly
          · simp only [hr, Bool.false_eq_true, ↓reduceIte] at hQ230_on
            exact hQ230_on γ (hΓ'_lo (Finset.mem_sdiff.mp (Finset.mem_filter.mp hγ).1).1)
          · simp only [hr, ↓reduceIte] at hQ230_on
            obtain ⟨W, hWin, hWle, hnotQ, hor⟩ := (Finset.mem_filter.mp hγ).2
            have hsepW : toGeneric (separant F) ∉ W := fun hsep => hnotQ (Or.inr ⟨hr, hQ230_on.1, hsep⟩)
            have hsep_ne : atJet (separant F) (extend (s γ)) ≠ 0 := fun h0 =>
              (Finset.mem_sdiff.mp (Finset.mem_filter.mp hγ).1).2
                (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_filter.mp hγ).1).1, W, hWin, hWle, Or.inl ⟨hsepW, h0⟩⟩)
            exact hQ230_on.2.2 γ (hΓ'_lo (Finset.mem_sdiff.mp (Finset.mem_filter.mp hγ).1).1) hsep_ne)
        hwe S_ni2 ((Finset.filter_subset _ _).trans hSurf_sub)
        (fun γ hγ => by
          obtain ⟨W, hWin, hWle, hnot, hor⟩ := (Finset.mem_filter.mp hγ).2
          exact ⟨W, Finset.mem_filter.mpr ⟨hWin, hnot, hor⟩, hWle⟩)
        gOf
        (fun W hWin _ => by
          have hWf := Finset.mem_filter.mp hWin
          rcases hWf.2.2 with hsepW | hnc
          · have hgeq : gOf W = F := by dsimp only [gOf]; rw [ite_eq_left hsepW]
            rw [hgeq]
            refine ⟨⟨hF_box.1.trans (by dsimp only; omega), hF_box.2.1, hF_box.2.2⟩,
              (Ideal.mem_minimalPrimesFinset.mp (hSurf_sub hWf.1)).le (Ideal.subset_span (Or.inl rfl)),
              hsepW, fun γ hγ hWle => ⟨hon_all γ (hΓ'_lo (Finset.mem_sdiff.mp (Finset.mem_filter.mp hγ).1).1),
                fun h0 => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hγ).1).2
                  (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_filter.mp hγ).1).1,
                    W, hWf.1, hWle, Or.inl ⟨hsepW, h0⟩⟩)⟩⟩
          · have hgeq : gOf W = separant^[kOf W] F := by
              dsimp only [gOf]; rw [ite_eq_right (not_not.mpr hnc.1), ite_eq_left hnc]
            rw [hgeq]
            have hk_spec := Classical.choose_spec hnc.2
            have hkeq : kOf W = Classical.choose hnc.2 := by dsimp only [kOf]; rw [dite_eq_left hnc]
            have hsb := shape_iter_separant_le hF_box (kOf W)
            refine ⟨⟨hsb.1.trans (by dsimp only; omega), hsb.2.1.trans (Nat.sub_le _ _), hsb.2.2.trans (Nat.sub_le _ _)⟩,
              hkeq ▸ hk_spec.2.2.1, hkeq ▸ hk_spec.2.2.2, fun γ hγ hWle =>
                ⟨K1_13_6_1.mem_markIdeal.mp (hWle (hkeq ▸ hk_spec.2.2.1)),
                 fun h0 => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hγ).1).2
                   (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_filter.mp hγ).1).1,
                     W, hWf.1, hWle, Or.inr ⟨hnc, h0⟩⟩)⟩⟩)
        (fun W hWin _ => ⟨(hW_spec W (Finset.mem_filter.mp hWin).1).1, fun hq => (Finset.mem_filter.mp hWin).2.1 (Or.inl hq)⟩)
    · simp
  have h_ni1 : Γ_ni1.card ≤
      bvpTerm (bf, jf, 0) (308, 129, 0) (max bf (jf + 1), jf + 1, 1) (308, 129, 0)
        (bjhLiftedCap ⟨pb, j1, t1⟩ 133437) 1 +
      bvpTerm (bf, jf, 0) (308, 129, 0) (max bf (jf + 1), jf + 1, 1) (max (bf - 1) 4, max (jf - 2) 4, 0)
        (bjhLiftedCap ⟨pb, j1, t1⟩ 133437) 1 := by
    let S_ni1 := (intersectionIdeal F Q_230).minimalPrimesFinset.filter fun W => ¬ Invariant F W
    exact rung_ni_c1_77 hm ((Finset.filter_subset _ _).trans hΓ'_sub) hF hF_box ht1
      hb1 hj3 ht1_ge h3t
      (fun γ hγ => hon_all γ (hΓ'_lo (Finset.mem_filter.mp hγ).1))
      (fun γ hγ => (Finset.mem_filter.mp hγ).2.1)
      hF_ndvd230 (q_sm := ⟨308, 129, 43⟩) ⟨by decide, by decide⟩ (by decide) hQ230_box
      (fun γ hγ => by
        cases hr : regOnly
        · simp only [hr, Bool.false_eq_true, ↓reduceIte] at hQ230_on
          exact hQ230_on γ (hΓ'_lo (Finset.mem_filter.mp hγ).1)
        · simp only [hr, ↓reduceIte] at hQ230_on
          exact hQ230_on.2.2 γ (hΓ'_lo (Finset.mem_filter.mp hγ).1) (Finset.mem_filter.mp hγ).2.1)
      hprod_lt230 S_ni1 (Finset.filter_subset _ _)
      (fun γ hγ => by
        obtain ⟨W, hWm, hWle, hni⟩ := (Finset.mem_filter.mp hγ).2.2
        exact ⟨W, Finset.mem_filter.mpr ⟨hWm, hni⟩, hWle⟩)
      (fun W hWin => (Finset.mem_filter.mp hWin).2)
  have h_cont_sm : Γ_cont_sm.card ≤
      2 * (1 + 2 * 133672 * (bf - 1)) * (bf * 308) + 2 * 133671 * (bf * 308) := by
    have hFb : (shape F).b ≤ bf := hF_box.1.trans (by dsimp only [bf, pb]; omega)
    refine continued_marks_tw10b_sym3_76 hm ((Finset.filter_subset _ _).trans hΓ'_sub) BadPairs hBad
      (fun γ hγ => hnot_g2 γ (hΓ'_lo (Finset.mem_filter.mp hγ).1))
      F Q_230 hF ht1 hF_ndvd230 hFb hQ230_box.1 fun γ hγ => ?_
    obtain ⟨hsepne, W, hWlo, hsepW, hQ230W, hinv, hWle, hcont⟩ := (Finset.mem_filter.mp hγ).2
    have hWm230 : (intersectionIdeal F Q_230).IsMinimalPrime W :=
      isMinimalPrime_intersection_of_height_two hF hF_ndvd230
        (Ideal.mem_minimalPrimesFinset.mp (hSurf_sub hWlo)).isPrime (hW_ht W hWlo)
        ((Ideal.mem_minimalPrimesFinset.mp (hSurf_sub hWlo)).le (Ideal.subset_span (Or.inl rfl)))
        hQ230W
    exact ⟨W, hWm230, hsepW, hinv, hWle, hsepne,
      (hW_spec W hWlo).2 hQ230W F ((Ideal.mem_minimalPrimesFinset.mp (hSurf_sub hWlo)).le (Ideal.subset_span (Or.inl rfl)))
        hsepW hinv, hcont⟩
  -- Finally split `Γ_main` into `Γ_keep` (on `IsKeptSurface B_out`) and `Γ_main_out`, bounding `Γ_main_out` via `rung_enx_main_77`!
  let S_main := Surfaces_lo.filter fun W =>
    (∃ γ ∈ Γ_main, W ≤ markIdeal (extend (s γ))) ∧
    Q230OrSep W ∧
    ((toGeneric (separant F) ∉ W ∧ Invariant F W ∧ toGeneric (K1_13_6.membershipTest F) ∉ W) ∨
     (IsNonCylSing W ∧ Invariant (separant^[kOf W] F) W ∧
      toGeneric (K1_13_6.membershipTest (separant^[kOf W] F)) ∉ W))
  have hΓm_sub' : Γ_main ⊆ Γ' := Finset.sdiff_subset
  have hΓm_lo : Γ_main ⊆ Γ_lo := hΓm_sub'.trans hΓ'_lo
  have hΓm_sub : Γ_main ⊆ Γ := hΓm_sub'.trans hΓ'_sub
  have hnot_mem_u (γ : K) (hγ : γ ∈ Γ_main) : γ ∉ Γ_u := fun h =>
    (Finset.mem_sdiff.mp hγ).2 (by simp [h])
  have hnot_mem_cyl (γ : K) (hγ : γ ∈ Γ_main) : γ ∉ Γ_cyl := fun h =>
    (Finset.mem_sdiff.mp hγ).2 (by simp [h])
  have hnot_mem_zsep (γ : K) (hγ : γ ∈ Γ_main) : γ ∉ Γ_zsep := fun h =>
    (Finset.mem_sdiff.mp hγ).2 (by simp [h])
  have hnot_mem_nik (γ : K) (hγ : γ ∈ Γ_main) : γ ∉ Γ_nik := fun h =>
    (Finset.mem_sdiff.mp hγ).2 (by simp [h])
  have hnot_mem_cs (γ : K) (hγ : γ ∈ Γ_main) : γ ∉ Γ_cont_sing := fun h =>
    (Finset.mem_sdiff.mp hγ).2 (by simp [h])
  have hnot_mem_ni2 (γ : K) (hγ : γ ∈ Γ_main) : γ ∉ Γ_ni2 := fun h =>
    (Finset.mem_sdiff.mp hγ).2 (by simp [h])
  have hnot_mem_ni1 (γ : K) (hγ : γ ∈ Γ_main) : γ ∉ Γ_ni1 := fun h =>
    (Finset.mem_sdiff.mp hγ).2 (by simp [h])
  have hnot_mem_csm (γ : K) (hγ : γ ∈ Γ_main) : γ ∉ Γ_cont_sm := fun h =>
    (Finset.mem_sdiff.mp hγ).2 (by simp [h])
  let S_hi_main := S_hi_rem.filter fun W =>
    IsNonCylSing W ∧ Invariant (separant^[kOf W] F) W ∧
      toGeneric (K1_13_6.membershipTest (separant^[kOf W] F)) ∉ W
  have hW_main_of : ∀ γ ∈ Γ_main,
      (∃ W ∈ S_main, W ≤ markIdeal (extend (s γ))) ∨
      (∃ W ∈ S_hi_main, W ≤ markIdeal (extend (s γ)) ∧
        atJet (separant (separant^[kOf W] F)) (extend (s γ)) ≠ 0) := fun γ hγ => by
    have hγ' := hΓm_sub' hγ
    rcases hSurf_cov γ (hΓ'_lo hγ') with ⟨W, hWlo, hWle⟩ | ⟨W, hWhi, hWle, hsep_hi⟩
    · left
      by_cases hsepW : toGeneric (separant F) ∉ W
      · have hsep_ne : atJet (separant F) (extend (s γ)) ≠ 0 := fun h0 =>
          hnot_mem_zsep γ hγ (Finset.mem_filter.mpr ⟨hγ', W, hWlo, hWle, Or.inl ⟨hsepW, h0⟩⟩)
        have hQ230W : toGeneric Q_230 ∈ W := by
          by_cases hu : useNi2 = true
          · by_contra hnot230
            apply hnot_mem_ni2 γ hγ
            dsimp only [Γ_ni2]; rw [ite_eq_left hu]
            exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hγ', hnot_mem_zsep γ hγ⟩, W, hWlo, hWle,
              fun h => h.elim hnot230 (fun h' => hsepW h'.2.2), Or.inl hsepW⟩
          · have huf : useNi2 = false := Bool.eq_false_iff.mpr hu
            rw [← hno_ni2 huf]
            exact (Ideal.mem_minimalPrimesFinset.mp (hSurf_sub hWlo)).le
              (Ideal.subset_span (Or.inr (Set.mem_singleton _)))
        have hWm230 : (intersectionIdeal F Q_230).IsMinimalPrime W :=
          isMinimalPrime_intersection_of_height_two hF hF_ndvd230
            (Ideal.mem_minimalPrimesFinset.mp (hSurf_sub hWlo)).isPrime (hW_ht W hWlo)
            ((Ideal.mem_minimalPrimesFinset.mp (hSurf_sub hWlo)).le (Ideal.subset_span (Or.inl rfl)))
            hQ230W
        have hinv : Invariant F W := by
          by_contra hni
          exact hnot_mem_ni1 γ hγ (Finset.mem_filter.mpr ⟨hγ', hsep_ne, W,
            Ideal.mem_minimalPrimesFinset.mpr hWm230, hWle, hni⟩)
        have hmt : toGeneric (K1_13_6.membershipTest F) ∉ W := fun hmem =>
          hnot_mem_csm γ hγ (Finset.mem_filter.mpr ⟨hγ', hsep_ne, W, hWlo, hsepW, hQ230W, hinv, hWle, Or.inl hmem⟩)
        exact ⟨W, Finset.mem_filter.mpr ⟨hWlo, ⟨γ, hγ, hWle⟩, Or.inl hQ230W, Or.inl ⟨hsepW, hinv, hmt⟩⟩, hWle⟩
      · push Not at hsepW
        have hnotr1 : ¬ (j1 = 3 ∧ t1 = 1) := fun hj3t1 => by
          have hsep0 : atJet (separant F) (extend (s γ)) = 0 := K1_13_6_1.mem_markIdeal.mp (hWle hsepW)
          have hnr := (Finset.mem_sdiff.mp hγ').2
          dsimp only [Γ_r1] at hnr; rw [if_pos hj3t1] at hnr
          exact hnr (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hγ').1, hsep0⟩)
        have hWm_sep : (intersectionIdeal F (separant F)).IsMinimalPrime W :=
          isMinimalPrime_intersection_of_height_two hF hproper_sep
            (Ideal.mem_minimalPrimesFinset.mp (hSurf_sub hWlo)).isPrime (hW_ht W hWlo)
            ((Ideal.mem_minimalPrimesFinset.mp (hSurf_sub hWlo)).le (Ideal.subset_span (Or.inl rfl)))
            hsepW
        rcases sing_prime_dichotomy (hm.mono hΓ'_sub) hF hF_box ht1 ht_lt hj_lt hnotr1 W hWm_sep.isPrime
            ⟨γ, hγ', hWle⟩ ((Ideal.mem_minimalPrimesFinset.mp (hSurf_sub hWlo)).le (Ideal.subset_span (Or.inl rfl))) hsepW with
          ⟨γ0, hγ0, hu⟩ | ⟨_, k, hk1, hk2, hskW, hsk1W⟩ | ⟨hcylW, _⟩
        · exfalso; apply hnot_mem_u γ hγ
          have hγeq : γ = γ0 := hu γ hγ' hWle
          exact Finset.mem_filter.mpr ⟨hγ', W, Ideal.mem_minimalPrimesFinset.mpr hWm_sep, hWle,
            fun γ' hγ'' hle => (hu γ' hγ'' hle).trans hγeq.symm⟩
        · have hnc : IsNonCylSing W := ⟨hsepW, k, hk1, hk2, hskW, hsk1W⟩
          have hk_spec := Classical.choose_spec hnc.2
          have hkeq : kOf W = Classical.choose hnc.2 := by dsimp only [kOf]; rw [dif_pos hnc]
          have hsep_ne : atJet (separant (separant^[kOf W] F)) (extend (s γ)) ≠ 0 := fun h0 =>
            hnot_mem_zsep γ hγ (Finset.mem_filter.mpr ⟨hγ', W, hWlo, hWle, Or.inr ⟨hnc, h0⟩⟩)
          have hinv : Invariant (separant^[kOf W] F) W := by
            by_contra hni
            have hndvd_k : ¬ F ∣ separant^[kOf W] F :=
              not_dvd_iter_separant_of_irred hF (hkeq ▸ hk_spec.1) (hkeq ▸ hk_spec.2.1) (lt_of_le_of_lt hF_box.2.2 ht_lt)
            have hcomm : intersectionIdeal (separant^[kOf W] F) F = intersectionIdeal F (separant^[kOf W] F) := by
              unfold intersectionIdeal; congr 1; ext x; simp [or_comm]
            have hWm_k : (intersectionIdeal (separant^[kOf W] F) F).IsMinimalPrime W := by
              rw [hcomm]
              exact isMinimalPrime_intersection_of_height_two hF hndvd_k
                hWm_sep.isPrime (hW_ht W hWlo)
                ((Ideal.mem_minimalPrimesFinset.mp (hSurf_sub hWlo)).le (Ideal.subset_span (Or.inl rfl)))
                (hkeq ▸ hk_spec.2.2.1)
            exact hnot_mem_nik γ hγ (Finset.mem_filter.mpr ⟨hγ', kOf W, hkeq ▸ hk_spec.1, hkeq ▸ hk_spec.2.1,
              K1_13_6_1.mem_markIdeal.mp (hWle (hkeq ▸ hk_spec.2.2.1)), hsep_ne,
              W, Ideal.mem_minimalPrimesFinset.mpr hWm_k, hWle, hni⟩)
          have hQ230W : Q230OrSep W := by
            by_cases hu : useNi2 = true
            · by_contra hnot230
              apply hnot_mem_ni2 γ hγ
              dsimp only [Γ_ni2]; rw [ite_eq_left hu]
              exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hγ', hnot_mem_zsep γ hγ⟩, W, hWlo, hWle, hnot230, Or.inr hnc⟩
            · left
              rw [← hno_ni2 (Bool.eq_false_iff.mpr hu)]
              exact (Ideal.mem_minimalPrimesFinset.mp (hSurf_sub hWlo)).le
                (Ideal.subset_span (Or.inr (Set.mem_singleton _)))
          have hmt : toGeneric (K1_13_6.membershipTest (separant^[kOf W] F)) ∉ W := fun hmem =>
            hnot_mem_cs γ hγ (Finset.mem_filter.mpr ⟨hγ', W, Finset.mem_union_left _ hWlo, hnc, hQ230W, hinv, hWle, hsep_ne, Or.inl hmem⟩)
          exact ⟨W, Finset.mem_filter.mpr ⟨hWlo, ⟨γ, hγ, hWle⟩, hQ230W, Or.inr ⟨hnc, hinv, hmt⟩⟩, hWle⟩
        · exfalso; exact hnot_mem_cyl γ hγ (Finset.mem_filter.mpr ⟨hγ', W, Ideal.mem_minimalPrimesFinset.mpr hWm_sep, hWle, hcylW⟩)
    · right
      have hWm_sep := Ideal.mem_minimalPrimesFinset.mp (hShi_sub hWhi)
      have hFW : toGeneric F ∈ W := hWm_sep.le (Ideal.subset_span (Or.inl rfl))
      have hsepW : toGeneric (separant F) ∈ W := hWm_sep.le (Ideal.subset_span (Or.inr (Set.mem_singleton _)))
      have hnotr1 : ¬ (j1 = 3 ∧ t1 = 1) := fun hj3t1 => by
        have hsep0 : atJet (separant F) (extend (s γ)) = 0 := K1_13_6_1.mem_markIdeal.mp (hWle hsepW)
        have hnr := (Finset.mem_sdiff.mp hγ').2
        dsimp only [Γ_r1] at hnr; rw [if_pos hj3t1] at hnr
        exact hnr (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hγ').1, hsep0⟩)
      rcases sing_prime_dichotomy (hm.mono hΓ'_sub) hF hF_box ht1 ht_lt hj_lt hnotr1 W hWm_sep.isPrime
          ⟨γ, hγ', hWle⟩ hFW hsepW with
        ⟨γ0, _, hu⟩ | ⟨_, k, hk1, hk2, hskW, hsk1W⟩ | ⟨hcylW, _⟩
      · exfalso; apply hnot_mem_u γ hγ
        have hγeq : γ = γ0 := hu γ hγ' hWle
        exact Finset.mem_filter.mpr ⟨hγ', W, hShi_sub hWhi, hWle,
          fun γ' hγ'' hle => (hu γ' hγ'' hle).trans hγeq.symm⟩
      · have hnc : IsNonCylSing W := ⟨hsepW, k, hk1, hk2, hskW, hsk1W⟩
        have hk_spec := Classical.choose_spec hnc.2
        have hkeq : kOf W = Classical.choose hnc.2 := by dsimp only [kOf]; rw [dif_pos hnc]
        have hsep_ne : atJet (separant (separant^[kOf W] F)) (extend (s γ)) ≠ 0 := by
          rw [hkeq]; exact hsep_hi hnc.2
        have hWht_hi : W.height = 2 := hheight_inter hproper_sep hWm_sep
        have hinv : Invariant (separant^[kOf W] F) W := by
          by_contra hni
          have hndvd_k : ¬ F ∣ separant^[kOf W] F :=
            not_dvd_iter_separant_of_irred hF (hkeq ▸ hk_spec.1) (hkeq ▸ hk_spec.2.1) (lt_of_le_of_lt hF_box.2.2 ht_lt)
          have hcomm : intersectionIdeal (separant^[kOf W] F) F = intersectionIdeal F (separant^[kOf W] F) := by
            unfold intersectionIdeal; congr 1; ext x; simp [or_comm]
          have hWm_k : (intersectionIdeal (separant^[kOf W] F) F).IsMinimalPrime W := by
            rw [hcomm]
            exact isMinimalPrime_intersection_of_height_two hF hndvd_k hWm_sep.isPrime hWht_hi hFW (hkeq ▸ hk_spec.2.2.1)
          exact hnot_mem_nik γ hγ (Finset.mem_filter.mpr ⟨hγ', kOf W, hkeq ▸ hk_spec.1, hkeq ▸ hk_spec.2.1,
            K1_13_6_1.mem_markIdeal.mp (hWle (hkeq ▸ hk_spec.2.2.1)), hsep_ne,
            W, Ideal.mem_minimalPrimesFinset.mpr hWm_k, hWle, hni⟩)
        have hQ230W : Q230OrSep W := (hShi_spec W hWhi).2.1
        have hmt : toGeneric (K1_13_6.membershipTest (separant^[kOf W] F)) ∉ W := fun hmem =>
          hnot_mem_cs γ hγ (Finset.mem_filter.mpr ⟨hγ', W, Finset.mem_union_right _ hWhi, hnc, hQ230W, hinv, hWle, hsep_ne, Or.inl hmem⟩)
        exact ⟨W, Finset.mem_filter.mpr ⟨hWhi, hnc, hinv, hmt⟩, hWle, hsep_ne⟩
      · exfalso; exact hnot_mem_cyl γ hγ (Finset.mem_filter.mpr ⟨hγ', W, hShi_sub hWhi, hWle, hcylW⟩)
  let Γ_keep := Γ_main.filter fun γ =>
    (∃ W ∈ S_main, IsKeptSurface B_out W ∧ W ≤ markIdeal (extend (s γ))) ∨
    (∃ W ∈ S_hi_main, W ≤ markIdeal (extend (s γ)) ∧ atJet (separant (separant^[kOf W] F)) (extend (s γ)) ≠ 0)
  let Γ_main_out := Γ_main \ Γ_keep
  let S_main_out := S_main.filter fun W => ¬ IsKeptSurface B_out W
  have h_main_out : Γ_main_out.card ≤
      if skipMain then 0 else
        enxTerm (bf, jf, 0) (q₁.b, q₁.j, 0) (max bf (jf + 2), jf + 2, 1) c_out
          (bjhLiftedCap ⟨max pb (j1 + 1), j1 + 1, t1⟩ 133669) (we_in * lZ_out) +
        cdivNat (bjhMixFast (bf, jf, 0) (q₁.b, q₁.j, 0) (max bf (jf + 2), jf + 2, 1) c_out c_out)
          (13824 * we_in * max 1 (lZ_out - 1)) := by
    split_ifs with hsk
    · have hemp : Γ_main_out = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun γ hγ => by
        have hγm := (Finset.mem_sdiff.mp hγ).1
        rcases hW_main_of γ hγm with ⟨W, hWin, hWle⟩ | ⟨W, hWin, hWle, hsep⟩
        · exact (Finset.mem_sdiff.mp hγ).2 (Finset.mem_filter.mpr ⟨hγm, Or.inl ⟨W, hWin,
            hskip hsk W (Finset.mem_filter.mp hWin).1, hWle⟩⟩)
        · exact (Finset.mem_sdiff.mp hγ).2 (Finset.mem_filter.mpr ⟨hγm, Or.inr ⟨W, hWin, hWle, hsep⟩⟩)
      rw [hemp, Finset.card_empty]
    · have hΓmo_m : Γ_main_out ⊆ Γ_main := Finset.sdiff_subset
      have hΓmo_lo : Γ_main_out ⊆ Γ_lo := hΓmo_m.trans hΓm_lo
      have hΓmo_sub : Γ_main_out ⊆ Γ := hΓmo_m.trans hΓm_sub
      have hW_mo_of : ∀ γ ∈ Γ_main_out, ∃ W ∈ S_main_out, W ≤ markIdeal (extend (s γ)) := fun γ hγ => by
        have hγf := Finset.mem_sdiff.mp hγ
        rcases hW_main_of γ hγf.1 with ⟨W, hWin, hWle⟩ | ⟨W, hWin, hWle, hsep⟩
        · have hnk : ¬ IsKeptSurface B_out W := fun hk =>
            hγf.2 (Finset.mem_filter.mpr ⟨hγf.1, Or.inl ⟨W, hWin, hk, hWle⟩⟩)
          exact ⟨W, Finset.mem_filter.mpr ⟨hWin, hnk⟩, hWle⟩
        · exact absurd (Finset.mem_filter.mpr ⟨hγf.1, Or.inr ⟨W, hWin, hWle, hsep⟩⟩) hγf.2
      refine rung_enx_main_77 hm hΓmo_sub hF hF_box ht1 hb1 hj3 ht1_ge h3t
        (fun γ hγ => hon_all γ (hΓmo_lo hγ)) hproper₁ hq₁_pos hq₁_ch hQ₁_box hq₁_b hq₁_j
        hwe (fun γ hγ => by
          obtain ⟨W, hWin, hWle⟩ := hW_mo_of γ hγ
          exact orderAt_one_of_atJet_zero (hQ₁_of_surf (Finset.mem_filter.mp (Finset.mem_filter.mp hWin).1).1 hWle))
        hprod_lt1 hch_out hc_out_t0 hc_out_pos hc_out_b hc_out_j (lZ := lZ_out) (by omega)
        (by dsimp only [lZ_out]; omega) S_main_out ((Finset.filter_subset _ _).trans ((Finset.filter_subset _ _).trans hSurf_sub))
        (fun W hWin _ => (hW_spec W (Finset.mem_filter.mp (Finset.mem_filter.mp hWin).1).1).1)
        hW_mo_of gOf
        (fun W hWin _ => by
          have hWmf := Finset.mem_filter.mp (Finset.mem_filter.mp hWin).1
          have hWlo := hWmf.1
          have hQ230W := hWmf.2.2.1
          rcases hWmf.2.2.2 with ⟨hsepW, hinv, hmt⟩ | ⟨hnc, hinv, hmt⟩
          · have hgeq : gOf W = F := by dsimp only [gOf]; rw [if_pos hsepW]
            rw [hgeq]
            have hFb_g : InBox (shape F) ⟨max (max b1 j1) (j1 + 1), j1 + 1, t1⟩ :=
              ⟨hF_box.1.trans (by dsimp only; omega), hF_box.2.1.trans (by dsimp only; omega), hF_box.2.2⟩
            refine ⟨hFb_g, (Ideal.mem_minimalPrimesFinset.mp (hSurf_sub hWlo)).le (Ideal.subset_span (Or.inl rfl)),
              hsepW, hinv, hmt, fun γ hγ hWle => ⟨hon_all γ (hΓmo_lo hγ), fun h0 =>
                hnot_mem_zsep γ (hΓmo_m hγ) (Finset.mem_filter.mpr ⟨hΓm_sub' (hΓmo_m hγ), W, hWlo, hWle, Or.inl ⟨hsepW, h0⟩⟩)⟩,
              fun C4 hC4m hC4inv γ hγ hC4le => ?_⟩
            have hWle : W ≤ markIdeal (extend (s γ)) := (le_sup_left.trans hC4m.le).trans hC4le
            have hsep_ne : atJet (separant F) (extend (s γ)) ≠ 0 := fun h0 =>
              hnot_mem_zsep γ (hΓmo_m hγ) (Finset.mem_filter.mpr ⟨hΓm_sub' (hΓmo_m hγ), W, hWlo, hWle, Or.inl ⟨hsepW, h0⟩⟩)
            exact hnot_mem_csm γ (hΓmo_m hγ) (Finset.mem_filter.mpr ⟨hΓm_sub' (hΓmo_m hγ), hsep_ne, W, hWlo, hsepW,
              hQ230W.resolve_right (fun h => hsepW h.2.2), hinv, hWle,
              Or.inr ⟨C4, hmt, hC4m, hC4inv, hC4le⟩⟩)
          · have hgeq : gOf W = separant^[kOf W] F := by
              dsimp only [gOf]; rw [if_neg (not_not.mpr hnc.1), if_pos hnc]
            rw [hgeq]
            have hk_spec := Classical.choose_spec hnc.2
            have hkeq : kOf W = Classical.choose hnc.2 := by dsimp only [kOf]; rw [dif_pos hnc]
            have hg_box : InBox (shape (separant^[kOf W] F)) ⟨max (max b1 j1) (j1 + 1), j1 + 1, t1⟩ := by
              have h1 := shape_iter_separant_le hF_box (kOf W)
              exact ⟨h1.1.trans (by dsimp only; omega), h1.2.1.trans (by dsimp only; omega), h1.2.2.trans (by dsimp only; omega)⟩
            refine ⟨hg_box, hkeq ▸ hk_spec.2.2.1, hkeq ▸ hk_spec.2.2.2, hinv, hmt,
              fun γ hγ hWle => ⟨K1_13_6_1.mem_markIdeal.mp (hWle (hkeq ▸ hk_spec.2.2.1)), fun h0 =>
                hnot_mem_zsep γ (hΓmo_m hγ) (Finset.mem_filter.mpr ⟨hΓm_sub' (hΓmo_m hγ), W, hWlo, hWle, Or.inr ⟨hnc, h0⟩⟩)⟩,
              fun C4 hC4m hC4inv γ hγ hC4le => ?_⟩
            have hWle : W ≤ markIdeal (extend (s γ)) := (le_sup_left.trans hC4m.le).trans hC4le
            have hsep_ne : atJet (separant (separant^[kOf W] F)) (extend (s γ)) ≠ 0 := fun h0 =>
              hnot_mem_zsep γ (hΓmo_m hγ) (Finset.mem_filter.mpr ⟨hΓm_sub' (hΓmo_m hγ), W, hWlo, hWle, Or.inr ⟨hnc, h0⟩⟩)
            exact hnot_mem_cs γ (hΓmo_m hγ) (Finset.mem_filter.mpr ⟨hΓm_sub' (hΓmo_m hγ), W, Finset.mem_union_left _ hWlo, hnc, hQ230W, hinv, hWle, hsep_ne,
              Or.inr ⟨C4, hmt, hC4m, hC4inv, hC4le⟩⟩))
        (fun W hWin _ => by
          have hWf := Finset.mem_filter.mp hWin
          obtain ⟨Q_Z, hQb, hQj, hQnot, hQord⟩ := hW_cut W (Finset.mem_filter.mp hWf.1).1 hWf.2
          exact ⟨Q_Z, hQb, hQj, hQnot, fun γ hγ _ => hQord γ (hΓmo_sub hγ)⟩)
  -- Sum all 9 bounds for `Γ_lo \ Γ_keep`!
  have hΓ_bad_le : (Γ_lo \ Γ_keep).card ≤ Γ_main_out.card + Γ_ni1.card + Γ_ni2.card + Γ_cont_sm.card +
      Γ_cyl.card + Γ_zsep.card + Γ_nik.card + Γ_cont_sing.card + Γ_u.card + Γ_r1.card := by
    let Γ_bad8 := Γ_u ∪ Γ_cyl ∪ Γ_zsep ∪ Γ_nik ∪ Γ_cont_sing ∪ Γ_ni2 ∪ Γ_ni1 ∪ Γ_cont_sm
    have hcov' : Γ_lo \ Γ_keep ⊆ Γ_main_out ∪ Γ_bad8 ∪ Γ_r1 := by
      intro γ hγ
      have hγf := Finset.mem_sdiff.mp hγ
      by_cases hr1 : γ ∈ Γ_r1
      · exact Finset.mem_union_right _ hr1
      · have hγ' : γ ∈ Γ' := Finset.mem_sdiff.mpr ⟨hγf.1, hr1⟩
        by_cases hm' : γ ∈ Γ_main
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hm', hγf.2⟩))
        · have hmem : γ ∈ Γ_bad8 := by
            by_contra hno; exact hm' (Finset.mem_sdiff.mpr ⟨hγ', hno⟩)
          exact Finset.mem_union_left _ (Finset.mem_union_right _ hmem)
    have hu := Finset.card_le_card hcov'
    have h0 := Finset.card_union_le (Γ_main_out ∪ Γ_bad8) Γ_r1
    have h1 := Finset.card_union_le Γ_main_out Γ_bad8
    have h2 := Finset.card_union_le (Γ_u ∪ Γ_cyl ∪ Γ_zsep ∪ Γ_nik ∪ Γ_cont_sing ∪ Γ_ni2 ∪ Γ_ni1) Γ_cont_sm
    have h3 := Finset.card_union_le (Γ_u ∪ Γ_cyl ∪ Γ_zsep ∪ Γ_nik ∪ Γ_cont_sing ∪ Γ_ni2) Γ_ni1
    have h4 := Finset.card_union_le (Γ_u ∪ Γ_cyl ∪ Γ_zsep ∪ Γ_nik ∪ Γ_cont_sing) Γ_ni2
    have h5 := Finset.card_union_le (Γ_u ∪ Γ_cyl ∪ Γ_zsep ∪ Γ_nik) Γ_cont_sing
    have h6 := Finset.card_union_le (Γ_u ∪ Γ_cyl ∪ Γ_zsep) Γ_nik
    have h7 := Finset.card_union_le (Γ_u ∪ Γ_cyl) Γ_zsep
    have h8 := Finset.card_union_le Γ_u Γ_cyl
    have hbad8 : Γ_bad8.card ≤ Γ_u.card + Γ_cyl.card + Γ_zsep.card + Γ_nik.card +
        Γ_cont_sing.card + Γ_ni2.card + Γ_ni1.card + Γ_cont_sm.card := by
      dsimp only [Γ_bad8]; omega
    omega
  let S_keep := (S_main.filter fun W => IsKeptSurface B_out W) ∪ S_hi_main
  refine ⟨Γ_keep, S_keep, gOf, (Finset.filter_subset _ _).trans hΓm_lo, ?_, ?_, ?_, ?_⟩
  · exact Finset.union_subset
      ((Finset.filter_subset _ _).trans ((Finset.filter_subset _ _).trans Finset.subset_union_left))
      ((Finset.filter_subset _ _).trans Finset.subset_union_right)
  · dsimp only [bf, jf, pb, lZ_out] at h_main_out h_ni1 h_ni2 h_cont_sm h_cyl h_zsep h_nik h_cont_sing h_u hΓ_r1_card
    have hsum :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
        (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
          h_main_out h_ni1) h_ni2) h_cont_sm) h_cyl) h_zsep) h_nik) h_cont_sing) h_u) hΓ_r1_card
    exact hΓ_bad_le.trans hsum
  · intro W hW
    rcases Finset.mem_union.mp hW with hWm_k | hWhi_m
    · have hWmk := Finset.mem_filter.mp hWm_k
      have hWmf := Finset.mem_filter.mp hWmk.1
      have hWlo := hWmf.1
      have hQ230W := hWmf.2.2.1
      refine ⟨hWmk.2, hQ230W, ?_⟩
      rcases hWmf.2.2.2 with ⟨hsepW, hinv, hmt⟩ | ⟨hnc, hinv, hmt⟩
      · have hgeq : gOf W = F := by dsimp only [gOf]; rw [ite_eq_left hsepW]
        rw [hgeq]
        exact ⟨hF_box, (Ideal.mem_minimalPrimesFinset.mp (hSurf_sub hWlo)).le (Ideal.subset_span (Or.inl rfl)),
          hsepW, hinv, hmt⟩
      · have hgeq : gOf W = separant^[kOf W] F := by
          dsimp only [gOf]; rw [ite_eq_right (not_not.mpr hnc.1), ite_eq_left hnc]
        rw [hgeq]
        have hk_spec := Classical.choose_spec hnc.2
        have hkeq : kOf W = Classical.choose hnc.2 := by dsimp only [kOf]; rw [dite_eq_left hnc]
        have hsb := shape_iter_separant_le hF_box (kOf W)
        exact ⟨⟨hsb.1.trans (Nat.sub_le _ _), hsb.2.1.trans (Nat.sub_le _ _), hsb.2.2.trans (Nat.sub_le _ _)⟩,
          hkeq ▸ hk_spec.2.2.1, hkeq ▸ hk_spec.2.2.2, hinv, hmt⟩
    · have hWmf := Finset.mem_filter.mp hWhi_m
      have hWhi := hWmf.1
      obtain ⟨hnc, hinv, hmt⟩ := hWmf.2
      have hgeq : gOf W = separant^[kOf W] F := by
        dsimp only [gOf]; rw [ite_eq_right (not_not.mpr hnc.1), ite_eq_left hnc]
      rw [hgeq]
      have hk_spec := Classical.choose_spec hnc.2
      have hkeq : kOf W = Classical.choose hnc.2 := by dsimp only [kOf]; rw [dite_eq_left hnc]
      have hsb := shape_iter_separant_le hF_box (kOf W)
      exact ⟨(hShi_spec W hWhi).1, (hShi_spec W hWhi).2.1,
        ⟨hsb.1.trans (Nat.sub_le _ _), hsb.2.1.trans (Nat.sub_le _ _), hsb.2.2.trans (Nat.sub_le _ _)⟩,
        hkeq ▸ hk_spec.2.2.1, hkeq ▸ hk_spec.2.2.2, hinv, hmt⟩
  · intro γ hγ
    have hγf := Finset.mem_filter.mp hγ
    rcases hγf.2 with ⟨W, hWin, hWk, hWle⟩ | ⟨W, hWin, hWle, hsep_ne⟩
    · have hWmf := Finset.mem_filter.mp hWin
      have hWlo := hWmf.1
      have hQ230W := hWmf.2.2.1
      refine ⟨W, Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hWin, hWk⟩), hWle, ?_⟩
      rcases hWmf.2.2.2 with ⟨hsepW, hinv, hmt⟩ | ⟨hnc, hinv, hmt⟩
      · have hgeq : gOf W = F := by dsimp only [gOf]; rw [ite_eq_left hsepW]
        rw [hgeq]
        have hsep_ne : atJet (separant F) (extend (s γ)) ≠ 0 := fun h0 =>
          hnot_mem_zsep γ hγf.1 (Finset.mem_filter.mpr ⟨hΓm_sub' hγf.1, W, hWlo, hWle, Or.inl ⟨hsepW, h0⟩⟩)
        exact ⟨hsep_ne, fun C hCm hCinv hCle =>
          hnot_mem_csm γ hγf.1 (Finset.mem_filter.mpr ⟨hΓm_sub' hγf.1, hsep_ne, W, hWlo, hsepW,
            hQ230W.resolve_right (fun h => hsepW h.2.2), hinv, hWle,
            Or.inr ⟨C, hmt, hCm, hCinv, hCle⟩⟩)⟩
      · have hgeq : gOf W = separant^[kOf W] F := by
          dsimp only [gOf]; rw [ite_eq_right (not_not.mpr hnc.1), ite_eq_left hnc]
        rw [hgeq]
        have hsep_ne : atJet (separant (separant^[kOf W] F)) (extend (s γ)) ≠ 0 := fun h0 =>
          hnot_mem_zsep γ hγf.1 (Finset.mem_filter.mpr ⟨hΓm_sub' hγf.1, W, hWlo, hWle, Or.inr ⟨hnc, h0⟩⟩)
        exact ⟨hsep_ne, fun C hCm hCinv hCle =>
          hnot_mem_cs γ hγf.1 (Finset.mem_filter.mpr ⟨hΓm_sub' hγf.1, W, Finset.mem_union_left _ hWlo, hnc, hQ230W, hinv, hWle, hsep_ne,
            Or.inr ⟨C, hmt, hCm, hCinv, hCle⟩⟩)⟩
    · have hWmf := Finset.mem_filter.mp hWin
      have hWhi := hWmf.1
      obtain ⟨hnc, hinv, hmt⟩ := hWmf.2
      have hgeq : gOf W = separant^[kOf W] F := by
        dsimp only [gOf]; rw [ite_eq_right (not_not.mpr hnc.1), ite_eq_left hnc]
      refine ⟨W, Finset.mem_union_right _ hWin, hWle, hgeq ▸ hsep_ne, fun C hCm hCinv hCle => by
        rw [hgeq] at hCm hCinv
        exact hnot_mem_cs γ hγf.1 (Finset.mem_filter.mpr ⟨hΓm_sub' hγf.1, W, Finset.mem_union_right _ hWhi, hnc,
          (hShi_spec W hWhi).2.1, hinv, hWle, hsep_ne, Or.inr ⟨C, hmt, hCm, hCinv, hCle⟩⟩)⟩

/-- **Unified Zero-`cAnc` Single-Factor Rung Handler (`rung_zeroAnc_factor_bound_77`):**
    Matches `rungZeroAncLeafCost b1 j1 t1 mode bk_in M we c_out (B_out.shift + 1)` across modes `0, 1, 2`
    (`0`: BVP on `Q_230`, `1`: BVP on `Q_in` + `pureSingCost`, `2`: ENX on `Q_in` + `pureSingCost`)! -/
theorem rung_zeroAnc_factor_bound_77 {w_msg : I → K} {Γ Γ_F : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w_msg Γ s) (hsub : Γ_F ⊆ Γ)
    (B_in B_out : Bank4Data Γ s) (bk_in : ℕ)
    (hBin_b : B_in.box.b = (bankCap bk_in).1) (hBin_j : B_in.box.j = (bankCap bk_in).2.1)
    (hBin_ch : B_in.box.j ≤ B_in.box.b) (hBin_pos : 1 ≤ B_in.box.b ∧ 1 ≤ B_in.box.j)
    (hBin_cap : B_in.box.b ≤ 35000 ∧ B_in.box.j ≤ 15000)
    (hBin_sym_pos : 0 < B_in.symCount)
    (hBin_need_lt : B_in.layerNeed - B_in.shift * B_in.symCount ≤ 400 * B_in.symCount)
    {c_out : BJHCap} (hBout_b : B_out.box.b = c_out.1) (hBout_j : B_out.box.j = c_out.2.1)
    (hch_out : Chamber3 c_out) (hc_out_t0 : c_out.2.2 = 0)
    (hc_out_pos : 1 ≤ c_out.1 ∧ 1 ≤ c_out.2.1)
    (hc_out_b : c_out.1 ≤ 35000) (hc_out_j : c_out.2.1 ≤ 15000) (hBout_sh : B_out.shift ≤ 100)
    {Q_230 : Row 4} (hQ230_box : InBox (shape Q_230) ⟨308, 129, 43⟩)
    (BadPairs : Finset (Row 4 × Row 4))
    (hBad : ∀ pq ∈ BadPairs, ∃ b_a j_a t_a : ℕ,
      Irreducible pq.1 ∧ InBox (shape pq.1) ⟨b_a, j_a, t_a⟩ ∧ 1 ≤ (shape pq.1).t ∧
      t_a < K1.p ∧ j_a < K1.p ∧ ¬ (j_a = 3 ∧ t_a = 1) ∧ ¬ pq.1 ∣ pq.2 ∧
      K1_13.TrueWeightLE pq.1 2000000000 ∧ K1_13.TrueWeightLE pq.2 2000000000)
    (hnot_g2 : ∀ γ ∈ Γ_F, γ ∉ GlobalDim2Cont Γ s BadPairs)
    {F : Row 4} (hF : Irreducible F) (hF_gen : Irreducible (toGen F)) (hF_ndvd230 : ¬ F ∣ Q_230)
    {b0 b1 j0 j1 t0 t1 : ℕ}
    (hF_box : InBox (shape F) ⟨b1, j1, t1⟩) (hF_lo : b0 ≤ (shape F).b ∧ j0 ≤ (shape F).j ∧ t0 ≤ (shape F).t)
    (ht1 : 1 ≤ (shape F).t)
    (hb1 : 1 ≤ b1) (hj3 : 3 ≤ j1) (ht1_ge : 1 ≤ t1) (h3t : 3 * t1 ≤ j1)
    (hb_cap : b1 ≤ 1143) (hj_cap : j1 ≤ 163)
    (T_in : Finset (Ideal GeoJets))
    (hT_in : ∀ ZP ∈ T_in, ZP.IsPrime ∧ ZP.height = 2 ∧ IsKeptSurface B_in ZP ∧ ¬ IsKeptSurface B_out ZP ∧
      (toGeneric Q_230 ∈ ZP → ∀ g : Row 4, toGeneric g ∈ ZP → toGeneric (separant g) ∉ ZP → Invariant g ZP →
        ∃ pq ∈ BadPairs, intersectionIdeal pq.1 pq.2 ≤ ZP))
    (hcov : ∀ γ ∈ Γ_F, ∃ ZP ∈ T_in, toGeneric F ∈ ZP ∧ ZP ≤ markIdeal (extend (s γ)))
    (hnot_out : ∀ γ ∈ Γ_F, ∀ W : Ideal GeoJets, W.IsPrime → W.height = 2 →
      IsKeptSurface B_out W → ¬ (W ≤ markIdeal (extend (s γ))))
    {mode M we : ℕ} (hmode : mode ≤ 2)
    (hQ230_on : (mode = 0 → ∀ γ ∈ Γ, atJet Q_230 (extend (s γ)) = 0) ∧
      (mode = 2 → (∀ γ ∈ Γ, atJet Q_230 (extend (s γ)) = 0) ∨
        ((F, separant F) ∈ BadPairs ∧ ∀ γ ∈ Γ, atJet (separant F) (extend (s γ)) ≠ 0 → atJet Q_230 (extend (s γ)) = 0)))
    (hfail : mode ≠ 0 → 1 ≤ M ∧ 1 ≤ we ∧
      checkFactorFailBox4Weff B_in.box.b B_in.box.j B_in.box.t b0 j0 t0 B_in.symCount
        (B_in.layerNeed - B_in.shift * B_in.symCount) M we = true) :
    Γ_F.card ≤ rungZeroAncLeafCost b1 j1 t1 mode bk_in M we c_out (B_out.shift + 1) := by
  classical
  have hK1p_big : 2000000000 < K1.p := by decide
  have hj_lt : j1 < K1.p := by omega
  have ht_lt : t1 < K1.p := by omega
  have hprod_lt230 : (shape F).b * (shape Q_230).b < K1.p := by
    have h1 : (shape F).b ≤ 1143 := hF_box.1.trans hb_cap
    have h2 : (shape Q_230).b ≤ 308 := hQ230_box.1
    have h3 : 1143 * 308 < K1.p := by decide
    exact lt_of_le_of_lt (Nat.mul_le_mul h1 h2) h3
  have hprod_lt_in : ∀ Q_in : Row 4, InBox (shape Q_in) B_in.box → (shape F).b * (shape Q_in).b < K1.p := fun Q_in hQ => by
    have h1 : (shape F).b ≤ 1143 := hF_box.1.trans hb_cap
    have h2 : (shape Q_in).b ≤ 35000 := hQ.1.trans hBin_cap.1
    have h3 : 1143 * 35000 < K1.p := by decide
    exact lt_of_le_of_lt (Nat.mul_le_mul h1 h2) h3
  have hprod_lt_sep : (shape F).b * (shape (separant F)).b < K1.p := by
    have h1 : (shape F).b ≤ 1143 := hF_box.1.trans hb_cap
    have h2 : (shape (separant F)).b ≤ 1143 := by
      have hs := (shape_separant_le hF_box).1; dsimp only at hs; omega
    have h3 : 1143 * 1143 < K1.p := by decide
    exact lt_of_le_of_lt (Nat.mul_le_mul h1 h2) h3
  have hproper_sep : ¬ F ∣ separant F := not_dvd_separant_of_irred hF ht1 (lt_of_le_of_lt hF_box.2.2 ht_lt)
  have hF_on : ∀ γ ∈ Γ_F, atJet F (extend (s γ)) = 0 := fun γ hγ => by
    obtain ⟨ZP, _, hFZ, hZle⟩ := hcov γ hγ
    exact K1_13_6_1.mem_markIdeal.mp (hZle hFZ)
  have hmode_cases : mode = 0 ∨ mode = 1 ∨ mode = 2 := by omega
  rcases hmode_cases with rfl | rfl | rfl
  · -- **MODE 0:** Pure BVP on `(F, Q_230)` (`we_in = 1`)!
    unfold rungZeroAncLeafCost; dsimp only; simp only [beq_self_eq_true, ↓reduceIte]
    let Γ_r1 := if j1 = 3 ∧ t1 = 1 then Γ_F.filter fun γ => atJet (separant F) (extend (s γ)) = 0 else ∅
    let Γ_lo := Γ_F \ Γ_r1
    have hΓ_r1 : Γ_r1.card ≤ b1 := by
      dsimp only [Γ_r1]; split_ifs with hj3t1
      · exact row1_pad_bound_77 hm ((Finset.filter_subset _ _).trans hsub) hF_box ht1 hj_lt hj3t1
          (fun γ hγ => (Finset.mem_filter.mp hγ).2)
      · simp
    let S_230 := (intersectionIdeal F Q_230).minimalPrimesFinset.filter fun W => ¬ IsKeptSurface B_out W
    have hrel230 : IsRelPrime (toGeneric F) (toGeneric Q_230) := by
      apply (UniqueFactorizationMonoid.isRelPrime_iff_no_prime_factors (fun hz => hF.ne_zero
        (K1_13_7_2_1.geometric_injective 4 (by simpa [toGeneric] using hz)))).mpr
      intro r hrf hrq hr
      obtain ⟨a, ha, he⟩ := K1_13_7_2_1.comap_span_prime hr hF.ne_zero hrf
      have had {x : Row 4} (h : r ∣ toGeneric x) : a ∣ x := by
        apply Ideal.mem_span_singleton.mp; rw [← he]; exact Ideal.mem_span_singleton.mpr h
      rcases hF.dvd_iff.mp (had hrf) with hu | hass
      · exact ha.not_isUnit hu
      · exact hF_ndvd230 (hass.dvd.trans (had hrq))
    have hlo := rung_bvp_core_77 (Γ_lo := Γ_lo) hm (Finset.sdiff_subset.trans hsub) hF hF_box ht1 hj_lt
      hb1 hj3 ht1_ge h3t
      (fun hj3t1 γ hγ hsep0 => by
        have hnr := (Finset.mem_sdiff.mp hγ).2
        dsimp only [Γ_r1] at hnr
        rw [ite_eq_left hj3t1] at hnr
        exact hnr (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hγ).1, hsep0⟩))
      hF_ndvd230 (c1 := (308, 129, 0)) ⟨by decide, by decide⟩ rfl ⟨hQ230_box.1, hQ230_box.2.1⟩
      hch_out hc_out_t0 (we_in := 1) le_rfl (lZ_out := B_out.shift + 1) (by omega)
      S_230 (Finset.filter_subset _ _)
      (fun γ hγ => by
        have hγF := (Finset.mem_sdiff.mp hγ).1
        have _ : (markIdeal (extend (s γ))).IsPrime := RingHom.ker_isPrime _
        have hIJ : intersectionIdeal F Q_230 ≤ markIdeal (extend (s γ)) := by
          rw [intersectionIdeal, Ideal.span_le]; intro x hx
          rcases Set.mem_insert_iff.mp hx with rfl | hx'
          · exact K1_13_6_1.mem_markIdeal.mpr (hF_on γ hγF)
          · rw [Set.mem_singleton_iff.mp hx']; exact K1_13_6_1.mem_markIdeal.mpr (hQ230_on.1 rfl γ (hsub hγF))
        obtain ⟨W, hWm, hWle⟩ := Ideal.exists_minimalPrimes_le hIJ
        have hWht : W.height = 2 :=
          K1_13_6_1_2.pair_height
            (fun hz0 => hF.ne_zero (K1_13_7_2_1.geometric_injective 4 (by simpa [toGeneric] using hz0)))
            hrel230 hWm
        have hnotK : ¬ IsKeptSurface B_out W := fun hk => hnot_out γ hγF W hWm.isPrime hWht hk hWle
        exact ⟨W, Finset.mem_filter.mpr ⟨Ideal.mem_minimalPrimesFinset.mpr hWm, hnotK⟩, hWle⟩)
      (fun W hWin _ => by
        have hWf := Finset.mem_filter.mp hWin
        have hWm := Ideal.mem_minimalPrimesFinset.mp hWf.1
        obtain ⟨_, Q_Z, hQb, hQnot, hQord⟩ :=
          exists_surface_cut_of_pair B_out hF ht1 hF_ndvd230 hprod_lt230 hWm hWf.2
        refine ⟨((cutCycle_bounds_77 hF ht1 hF_ndvd230).1 W hWm).2.1,
          Q_Z, hBout_b ▸ hQb.1, hBout_j ▸ hQb.2.1, hQnot, fun γ hγ _ => hQord γ (hsub (Finset.mem_sdiff.mp hγ).1)⟩)
    simp only [one_mul, mul_one] at hlo
    have hsplit : Γ_F.card ≤ Γ_lo.card + Γ_r1.card := by
      have h1 : Γ_F ⊆ Γ_lo ∪ Γ_r1 := fun γ hγ => by
        by_cases hr : γ ∈ Γ_r1
        · exact Finset.mem_union_right _ hr
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hγ, hr⟩)
      exact (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
    omega
  · -- **MODE 1 & MODE 2 SHARED SETUP (`Q_in` from `exists_bank_cut_Weff` + `Γ_hi` via `pure_sing_bound_77`):**
    obtain ⟨hM, hwe, hchk⟩ := hfail (by decide)
    have hF_sh4 : b0 ≤ (shape4 (toGen F)).b ∧ j0 ≤ (shape4 (toGen F)).j ∧ t0 ≤ (shape4 (toGen F)).t := by
      rw [Koala6978.Jet4.Subcase2b.shape4_toGen F]; exact hF_lo
    obtain ⟨r, k, Q_in, hr, _, hQ0, hQbox, hF_not_Q_gen, hF_not_Q, _, _, _, hQ_kept⟩ :=
      exists_bank_cut_Weff B_in F hF_gen hM hwe hF_sh4.1 hF_sh4.2.1 hF_sh4.2.2 hchk
    let ordF (ZP : Ideal GeoJets) : ℕ := if h : ZP.IsPrime then @orderAtPrime ZP h (toGeneric F) else 0
    have hordF_eq (ZP : Ideal GeoJets) (hZp : ZP.IsPrime) : ordF ZP = @orderAtPrime ZP hZp (toGeneric F) :=
      dite_eq_left hZp
    have hsep_ne0 : separant F ≠ 0 := separant_ne_zero_of_t_pos ht1 (lt_of_le_of_lt hF_box.2.2 ht_lt)
    let Γ_hi := Γ_F.filter fun γ =>
      ∃ ZP ∈ T_in, toGeneric F ∈ ZP ∧ ZP ≤ markIdeal (extend (s γ)) ∧ M + 1 ≤ ordF ZP
    let Γ_lo0 := Γ_F \ Γ_hi
    -- Bound `Γ_hi` via `pure_sing_bound_77`!
    let S_hi := T_in.filter fun ZP => toGeneric F ∈ ZP ∧ M + 1 ≤ ordF ZP
    have hS_hi_sub : S_hi ⊆ (intersectionIdeal F (separant F)).minimalPrimesFinset := by
      intro ZP hZP
      have hZf := Finset.mem_filter.mp hZP
      have hTi := hT_in ZP hZf.1
      have _ : ZP.IsPrime := hTi.1
      have hord_hi : M + 1 ≤ orderAtPrime ZP (toGeneric F) := by have h := hZf.2.2; rwa [hordF_eq ZP hTi.1] at h
      have hsep_ord : M ≤ orderAtPrime ZP (toGeneric (separant F)) := by
        have h2 : MvPolynomial.pderiv (3 : Fin 4) (toGeneric F) = toGeneric (separant F) := by
          unfold toGeneric separant
          ext m; rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_map, MvPolynomial.coeff_map, MvPolynomial.coeff_pderiv]
          simp
        have h1 := orderAtPrime_pderiv_ge ZP (3 : Fin 4) (K1_13_6_3_6.toGeneric_ne_zero hF.ne_zero)
          (by rw [h2]; exact K1_13_6_3_6.toGeneric_ne_zero hsep_ne0)
        rw [h2] at h1; omega
      have hsepZ : toGeneric (separant F) ∈ ZP :=
        (Koala6978.Jet4.Descent.orderAtPrime_ge_one_iff ZP
          (K1_13_6_3_6.toGeneric_ne_zero hsep_ne0)).mp (by omega)
      exact Ideal.mem_minimalPrimesFinset.mpr
        (isMinimalPrime_intersection_of_height_two hF hproper_sep hTi.1 hTi.2.1 hZf.2.1 hsepZ)
    have hΓ_hi_card : Γ_hi.card ≤ pureSingCost b1 j1 t1 (max (max b1 j1) (max (j1 + 1) 5), max j1 4, 0) c_out (B_out.shift + 1) (M * (M + 1)) := by
      refine pure_sing_bound_77 hm ((Finset.filter_subset _ _).trans hsub) hF hF_box ht1 hj_lt
        hb1 hj3 ht1_ge h3t
        (fun γ hγ => hF_on γ (Finset.mem_filter.mp hγ).1)
        (fun γ hγ => by
          obtain ⟨ZP, hZin, hFZ, hZle, hord⟩ := (Finset.mem_filter.mp hγ).2
          have hS : ZP ∈ S_hi := Finset.mem_filter.mpr ⟨hZin, hFZ, hord⟩
          exact K1_13_6_1.mem_markIdeal.mp (hZle ((Ideal.mem_minimalPrimesFinset.mp (hS_hi_sub hS)).le
            (Ideal.subset_span (Or.inr (Set.mem_singleton _))))))
        hch_out hc_out_t0 (by omega) (Nat.mul_pos hM (by omega))
        S_hi hS_hi_sub
        (fun γ hγ => by
          obtain ⟨ZP, hZin, hFZ, hZle, hord⟩ := (Finset.mem_filter.mp hγ).2
          exact ⟨ZP, Finset.mem_filter.mpr ⟨hZin, hFZ, hord⟩, hZle⟩)
        (fun ZP hZin _ => by
          have hZf := Finset.mem_filter.mp hZin
          have hTi := hT_in ZP hZf.1
          have _ : ZP.IsPrime := hTi.1
          have hWm := Ideal.mem_minimalPrimesFinset.mp (hS_hi_sub hZin)
          have hord_hi : M + 1 ≤ orderAtPrime ZP (toGeneric F) := by have h := hZf.2.2; rwa [hordF_eq ZP hTi.1] at h
          have hsep_ord : M ≤ orderAtPrime ZP (toGeneric (separant F)) := by
            have h2 : MvPolynomial.pderiv (3 : Fin 4) (toGeneric F) = toGeneric (separant F) := by
              unfold toGeneric separant
              ext m; rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_map, MvPolynomial.coeff_map, MvPolynomial.coeff_pderiv]
              simp
            have h1 := orderAtPrime_pderiv_ge ZP (3 : Fin 4) (K1_13_6_3_6.toGeneric_ne_zero hF.ne_zero)
              (by rw [h2]; exact K1_13_6_3_6.toGeneric_ne_zero hsep_ne0)
            rw [h2] at h1; omega
          have hcl : ((M * (M + 1) : ℕ) : ℕ∞) ≤ cycleLength (intersectionIdeal F (separant F)) ZP hWm.isPrime := by
            have hmul := cycleLength_ge_mul_orderAtPrime ZP hWm.isPrime hTi.2.1 F (separant F)
              (K1_13_6_3_6.toGeneric_ne_zero hF.ne_zero) (K1_13_6_3_6.toGeneric_ne_zero hsep_ne0)
            have hle : M * (M + 1) ≤ orderAtPrime ZP (toGeneric F) * orderAtPrime ZP (toGeneric (separant F)) := by
              calc M * (M + 1) = (M + 1) * M := Nat.mul_comm _ _
                _ ≤ orderAtPrime ZP (toGeneric F) * orderAtPrime ZP (toGeneric (separant F)) :=
                    Nat.mul_le_mul hord_hi hsep_ord
            exact (ENat.natCast_le_natCast.mpr hle).trans hmul
          obtain ⟨_, Q_Z, hQb, hQnot, hQord⟩ :=
            exists_surface_cut_of_pair B_out hF ht1 hproper_sep hprod_lt_sep hWm hTi.2.2.2.1
          exact ⟨hcl, Q_Z, hBout_b ▸ hQb.1, hBout_j ▸ hQb.2.1, hQnot,
            fun γ hγ _ => hQord γ (hsub (Finset.mem_filter.mp hγ).1)⟩)
    -- Now every `γ ∈ Γ_lo0` hits some `ZP ∈ S_lo ⊆ MinPrimes(F, Q_in)` with `cycleLength ≥ we`!
    let S_lo := T_in.filter fun ZP => toGeneric F ∈ ZP ∧ ordF ZP ≤ M
    have hS_lo_sub : S_lo ⊆ (intersectionIdeal F Q_in).minimalPrimesFinset := fun ZP hZP => by
      have hZf := Finset.mem_filter.mp hZP
      have hTi := hT_in ZP hZf.1
      have _ : ZP.IsPrime := hTi.1
      have hord_le : orderAtPrime ZP (toGeneric F) ≤ M := by have h := hZf.2.2; rwa [hordF_eq ZP hTi.1] at h
      have hord1 : 1 ≤ orderAtPrime ZP (toGeneric F) :=
        (Koala6978.Jet4.Descent.orderAtPrime_ge_one_iff ZP (K1_13_6_3_6.toGeneric_ne_zero hF.ne_zero)).mpr hZf.2.1
      have hQ_inZ := (hQ_kept ZP hTi.2.1 hTi.2.2.1 hord1 hord_le).1
      exact Ideal.mem_minimalPrimesFinset.mpr
        (isMinimalPrime_intersection_of_height_two hF hF_not_Q hTi.1 hTi.2.1 hZf.2.1 hQ_inZ)
    have hS_lo_cl : ∀ ZP (hZin : ZP ∈ S_lo),
        (we : ℕ∞) ≤ cycleLength (intersectionIdeal F Q_in) ZP
          (Ideal.mem_minimalPrimesFinset.mp (hS_lo_sub hZin)).isPrime := fun ZP hZin => by
      have hZf := Finset.mem_filter.mp hZin
      have hTi := hT_in ZP hZf.1
      have _ : ZP.IsPrime := hTi.1
      have hord_le : orderAtPrime ZP (toGeneric F) ≤ M := by have h := hZf.2.2; rwa [hordF_eq ZP hTi.1] at h
      have hord1 : 1 ≤ orderAtPrime ZP (toGeneric F) :=
        (Koala6978.Jet4.Descent.orderAtPrime_ge_one_iff ZP (K1_13_6_3_6.toGeneric_ne_zero hF.ne_zero)).mpr hZf.2.1
      have hwe_le := (hQ_kept ZP hTi.2.1 hTi.2.2.1 hord1 hord_le).2
      have hmul := cycleLength_ge_mul_orderAtPrime ZP (Ideal.mem_minimalPrimesFinset.mp (hS_lo_sub hZin)).isPrime
        hTi.2.1 F Q_in (K1_13_6_3_6.toGeneric_ne_zero hF.ne_zero) (K1_13_6_3_6.toGeneric_ne_zero hQ0)
      exact (ENat.natCast_le_natCast.mpr hwe_le).trans hmul
    have hlo0_cov : ∀ γ ∈ Γ_lo0, ∃ ZP ∈ S_lo, ZP ≤ markIdeal (extend (s γ)) := fun γ hγ => by
      have hγf := Finset.mem_sdiff.mp hγ
      obtain ⟨ZP, hZin, hFZ, hZle⟩ := hcov γ hγf.1
      have hord_le : ordF ZP ≤ M := by
        by_contra hgt; push Not at hgt
        exact hγf.2 (Finset.mem_filter.mpr ⟨hγf.1, ZP, hZin, hFZ, hZle, hgt⟩)
      exact ⟨ZP, Finset.mem_filter.mpr ⟨hZin, hFZ, hord_le⟩, hZle⟩
    -- **MODE 1:** BVP on `(F, Q_in)`!
    unfold rungZeroAncLeafCost; dsimp only; simp only [show (1 == 0) = false by decide,
      show (1 == 3) = false by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
    let Γ_r1 := if j1 = 3 ∧ t1 = 1 then Γ_lo0.filter fun γ => atJet (separant F) (extend (s γ)) = 0 else ∅
    let Γ_lo := Γ_lo0 \ Γ_r1
    have hΓ_r1 : Γ_r1.card ≤ b1 := by
      dsimp only [Γ_r1]; split_ifs with hj3t1
      · exact row1_pad_bound_77 hm (((Finset.filter_subset _ _).trans Finset.sdiff_subset).trans hsub)
          hF_box ht1 hj_lt hj3t1 (fun γ hγ => (Finset.mem_filter.mp hγ).2)
      · simp
    have hcbk_t0 : (bankCap bk_in).2.2 = 0 := by unfold bankCap; split_ifs <;> rfl
    have hch_in : Chamber3 (bankCap bk_in) :=
      ⟨by rw [hcbk_t0, mul_zero]; exact Nat.zero_le _, by rw [← hBin_b, ← hBin_j]; exact hBin_ch⟩
    have hlo := rung_bvp_core_77 (Γ_lo := Γ_lo) hm ((Finset.sdiff_subset.trans Finset.sdiff_subset).trans hsub) hF hF_box ht1 hj_lt
      hb1 hj3 ht1_ge h3t
      (fun hj3t1 γ hγ hsep0 => by
        have hnr := (Finset.mem_sdiff.mp hγ).2
        dsimp only [Γ_r1] at hnr
        rw [ite_eq_left hj3t1] at hnr
        exact hnr (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hγ).1, hsep0⟩))
      hF_not_Q hch_in hcbk_t0 ⟨hBin_b ▸ hQbox.1, hBin_j ▸ hQbox.2.1⟩
      hch_out hc_out_t0 hwe (lZ_out := B_out.shift + 1) (by omega)
      S_lo hS_lo_sub
      (fun γ hγ => hlo0_cov γ (Finset.mem_sdiff.mp hγ).1)
      (fun ZP hZin _ => by
        have hZf := Finset.mem_filter.mp hZin
        have hTi := hT_in ZP hZf.1
        have hWm := Ideal.mem_minimalPrimesFinset.mp (hS_lo_sub hZin)
        obtain ⟨_, Q_Z, hQb, hQnot, hQord⟩ :=
          exists_surface_cut_of_pair B_out hF ht1 hF_not_Q (hprod_lt_in Q_in hQbox) hWm hTi.2.2.2.1
        exact ⟨hS_lo_cl ZP hZin, Q_Z, hBout_b ▸ hQb.1, hBout_j ▸ hQb.2.1, hQnot,
          fun γ hγ _ => hQord γ (hsub (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hγ).1).1)⟩)
    have hsplit : Γ_F.card ≤ Γ_lo.card + Γ_hi.card + Γ_r1.card := by
      have h1 : Γ_F ⊆ Γ_lo ∪ Γ_hi ∪ Γ_r1 := fun γ hγ => by
        by_cases hh : γ ∈ Γ_hi
        · simp [hh]
        · have hlo0 : γ ∈ Γ_lo0 := Finset.mem_sdiff.mpr ⟨hγ, hh⟩
          by_cases hr : γ ∈ Γ_r1
          · simp [hr]
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hlo0, hr⟩))
      exact ((Finset.card_le_card h1).trans (Finset.card_union_le _ _)).trans
        (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    omega
  · -- **MODE 2:** ENX on `(F, Q_in)` + `pureSingCost`!
    obtain ⟨hM, hwe, hchk⟩ := hfail (by decide)
    have hwe_le : we ≤ 400 := by
      have h1 := mul_pred_lt_of_checkFactorFailBox4Weff hchk
      have h2 : (we - 1) * B_in.symCount < 400 * B_in.symCount := lt_of_lt_of_le h1 hBin_need_lt
      have h3 : we - 1 < 400 := (Nat.mul_lt_mul_right hBin_sym_pos).mp h2
      omega
    have hF_sh4 : b0 ≤ (shape4 (toGen F)).b ∧ j0 ≤ (shape4 (toGen F)).j ∧ t0 ≤ (shape4 (toGen F)).t := by
      rw [Koala6978.Jet4.Subcase2b.shape4_toGen F]; exact hF_lo
    obtain ⟨r, k, Q_in, hr, _, hQ0, hQbox, hF_not_Q_gen, hF_not_Q, _, _, _, hQ_kept⟩ :=
      exists_bank_cut_Weff B_in F hF_gen hM hwe hF_sh4.1 hF_sh4.2.1 hF_sh4.2.2 hchk
    let ordF (ZP : Ideal GeoJets) : ℕ := if h : ZP.IsPrime then @orderAtPrime ZP h (toGeneric F) else 0
    have hordF_eq (ZP : Ideal GeoJets) (hZp : ZP.IsPrime) : ordF ZP = @orderAtPrime ZP hZp (toGeneric F) :=
      dite_eq_left hZp
    have hsep_ne0 : separant F ≠ 0 := separant_ne_zero_of_t_pos ht1 (lt_of_le_of_lt hF_box.2.2 ht_lt)
    let Γ_hi := Γ_F.filter fun γ =>
      ∃ ZP ∈ T_in, toGeneric F ∈ ZP ∧ ZP ≤ markIdeal (extend (s γ)) ∧ M + 1 ≤ ordF ZP
    let Γ_lo0 := Γ_F \ Γ_hi
    let S_hi := T_in.filter fun ZP => toGeneric F ∈ ZP ∧ M + 1 ≤ ordF ZP
    have hS_hi_sub : S_hi ⊆ (intersectionIdeal F (separant F)).minimalPrimesFinset := by
      intro ZP hZP
      have hZf := Finset.mem_filter.mp hZP
      have hTi := hT_in ZP hZf.1
      have _ : ZP.IsPrime := hTi.1
      have hord_hi : M + 1 ≤ orderAtPrime ZP (toGeneric F) := by have h := hZf.2.2; rwa [hordF_eq ZP hTi.1] at h
      have hsep_ord : M ≤ orderAtPrime ZP (toGeneric (separant F)) := by
        have h2 : MvPolynomial.pderiv (3 : Fin 4) (toGeneric F) = toGeneric (separant F) := by
          unfold toGeneric separant
          ext m; rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_map, MvPolynomial.coeff_map, MvPolynomial.coeff_pderiv]
          simp
        have h1 := orderAtPrime_pderiv_ge ZP (3 : Fin 4) (K1_13_6_3_6.toGeneric_ne_zero hF.ne_zero)
          (by rw [h2]; exact K1_13_6_3_6.toGeneric_ne_zero hsep_ne0)
        rw [h2] at h1; omega
      have hsepZ : toGeneric (separant F) ∈ ZP :=
        (Koala6978.Jet4.Descent.orderAtPrime_ge_one_iff ZP
          (K1_13_6_3_6.toGeneric_ne_zero hsep_ne0)).mp (by omega)
      exact Ideal.mem_minimalPrimesFinset.mpr
        (isMinimalPrime_intersection_of_height_two hF hproper_sep hTi.1 hTi.2.1 hZf.2.1 hsepZ)
    have hΓ_hi_card : Γ_hi.card ≤ pureSingCost b1 j1 t1 (max (max b1 j1) (max (j1 + 1) 5), max j1 4, 0) c_out (B_out.shift + 1) (M * (M + 1)) := by
      refine pure_sing_bound_77 hm ((Finset.filter_subset _ _).trans hsub) hF hF_box ht1 hj_lt
        hb1 hj3 ht1_ge h3t
        (fun γ hγ => hF_on γ (Finset.mem_filter.mp hγ).1)
        (fun γ hγ => by
          obtain ⟨ZP, hZin, hFZ, hZle, hord⟩ := (Finset.mem_filter.mp hγ).2
          have hS : ZP ∈ S_hi := Finset.mem_filter.mpr ⟨hZin, hFZ, hord⟩
          exact K1_13_6_1.mem_markIdeal.mp (hZle ((Ideal.mem_minimalPrimesFinset.mp (hS_hi_sub hS)).le
            (Ideal.subset_span (Or.inr (Set.mem_singleton _))))))
        hch_out hc_out_t0 (by omega) (Nat.mul_pos hM (by omega))
        S_hi hS_hi_sub
        (fun γ hγ => by
          obtain ⟨ZP, hZin, hFZ, hZle, hord⟩ := (Finset.mem_filter.mp hγ).2
          exact ⟨ZP, Finset.mem_filter.mpr ⟨hZin, hFZ, hord⟩, hZle⟩)
        (fun ZP hZin _ => by
          have hZf := Finset.mem_filter.mp hZin
          have hTi := hT_in ZP hZf.1
          have _ : ZP.IsPrime := hTi.1
          have hWm := Ideal.mem_minimalPrimesFinset.mp (hS_hi_sub hZin)
          have hord_hi : M + 1 ≤ orderAtPrime ZP (toGeneric F) := by have h := hZf.2.2; rwa [hordF_eq ZP hTi.1] at h
          have hsep_ord : M ≤ orderAtPrime ZP (toGeneric (separant F)) := by
            have h2 : MvPolynomial.pderiv (3 : Fin 4) (toGeneric F) = toGeneric (separant F) := by
              unfold toGeneric separant
              ext m; rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_map, MvPolynomial.coeff_map, MvPolynomial.coeff_pderiv]
              simp
            have h1 := orderAtPrime_pderiv_ge ZP (3 : Fin 4) (K1_13_6_3_6.toGeneric_ne_zero hF.ne_zero)
              (by rw [h2]; exact K1_13_6_3_6.toGeneric_ne_zero hsep_ne0)
            rw [h2] at h1; omega
          have hcl : ((M * (M + 1) : ℕ) : ℕ∞) ≤ cycleLength (intersectionIdeal F (separant F)) ZP hWm.isPrime := by
            have hmul := cycleLength_ge_mul_orderAtPrime ZP hWm.isPrime hTi.2.1 F (separant F)
              (K1_13_6_3_6.toGeneric_ne_zero hF.ne_zero) (K1_13_6_3_6.toGeneric_ne_zero hsep_ne0)
            have hle : M * (M + 1) ≤ orderAtPrime ZP (toGeneric F) * orderAtPrime ZP (toGeneric (separant F)) := by
              calc M * (M + 1) = (M + 1) * M := Nat.mul_comm _ _
                _ ≤ orderAtPrime ZP (toGeneric F) * orderAtPrime ZP (toGeneric (separant F)) :=
                    Nat.mul_le_mul hord_hi hsep_ord
            exact (ENat.natCast_le_natCast.mpr hle).trans hmul
          obtain ⟨_, Q_Z, hQb, hQnot, hQord⟩ :=
            exists_surface_cut_of_pair B_out hF ht1 hproper_sep hprod_lt_sep hWm hTi.2.2.2.1
          exact ⟨hcl, Q_Z, hBout_b ▸ hQb.1, hBout_j ▸ hQb.2.1, hQnot,
            fun γ hγ _ => hQord γ (hsub (Finset.mem_filter.mp hγ).1)⟩)
    let S_lo := T_in.filter fun ZP => toGeneric F ∈ ZP ∧ ordF ZP ≤ M
    have hS_lo_sub : S_lo ⊆ (intersectionIdeal F Q_in).minimalPrimesFinset := fun ZP hZP => by
      have hZf := Finset.mem_filter.mp hZP
      have hTi := hT_in ZP hZf.1
      have _ : ZP.IsPrime := hTi.1
      have hord_le : orderAtPrime ZP (toGeneric F) ≤ M := by have h := hZf.2.2; rwa [hordF_eq ZP hTi.1] at h
      have hord1 : 1 ≤ orderAtPrime ZP (toGeneric F) :=
        (Koala6978.Jet4.Descent.orderAtPrime_ge_one_iff ZP (K1_13_6_3_6.toGeneric_ne_zero hF.ne_zero)).mpr hZf.2.1
      have hQ_inZ := (hQ_kept ZP hTi.2.1 hTi.2.2.1 hord1 hord_le).1
      exact Ideal.mem_minimalPrimesFinset.mpr
        (isMinimalPrime_intersection_of_height_two hF hF_not_Q hTi.1 hTi.2.1 hZf.2.1 hQ_inZ)
    have hlo_enx_res : ∃ Γ_keep : Finset K, Γ_keep ⊆ Γ_lo0 ∧
        (Γ_lo0 \ Γ_keep).card ≤
          (enxTerm (max (max b1 j1) (max (j1 + 1) 5), max j1 4, 0) (B_in.box.b, B_in.box.j, 0)
            (max (max (max b1 j1) (max (j1 + 1) 5)) (max j1 4 + 2), max j1 4 + 2, 1) c_out
            (bjhLiftedCap ⟨max (max b1 j1) (j1 + 1), j1 + 1, t1⟩ 133669) (we * (B_out.shift + 1)) +
           cdivNat (bjhMixFast (max (max b1 j1) (max (j1 + 1) 5), max j1 4, 0) (B_in.box.b, B_in.box.j, 0)
            (max (max (max b1 j1) (max (j1 + 1) 5)) (max j1 4 + 2), max j1 4 + 2, 1) c_out c_out)
            (13824 * we * max 1 (B_out.shift + 1 - 1))) +
          (bvpTerm (max (max b1 j1) (max (j1 + 1) 5), max j1 4, 0) (308, 129, 0)
            (max (max (max b1 j1) (max (j1 + 1) 5)) (max j1 4 + 1), max j1 4 + 1, 1) (308, 129, 0)
            (bjhLiftedCap ⟨max b1 j1, j1, t1⟩ 133437) 1 +
           bvpTerm (max (max b1 j1) (max (j1 + 1) 5), max j1 4, 0) (308, 129, 0)
            (max (max (max b1 j1) (max (j1 + 1) 5)) (max j1 4 + 1), max j1 4 + 1, 1)
            (max (max (max b1 j1) (max (j1 + 1) 5) - 1) 4, max (max j1 4 - 2) 4, 0)
            (bjhLiftedCap ⟨max b1 j1, j1, t1⟩ 133437) 1) +
          (bvpTerm (max (max b1 j1) (max (j1 + 1) 5), max j1 4, 0) (B_in.box.b, B_in.box.j, 0)
            (max (max (max b1 j1) (max (j1 + 1) 5)) (max j1 4 + 1), max j1 4 + 1, 1) (308, 129, 0)
            (bjhLiftedCap ⟨max b1 j1, j1, t1⟩ 133437) we +
           cdivNat (bjhMixFast (max (max b1 j1) (max (j1 + 1) 5), max j1 4, 0) (B_in.box.b, B_in.box.j, 0)
            (max (max (max b1 j1) (max (j1 + 1) 5)) (max j1 4 + 1), max j1 4 + 1, 1) (308, 129, 0) (308, 129, 0))
            (13824 * we)) +
          (2 * (1 + 2 * 133672 * (max (max b1 j1) (max (j1 + 1) 5) - 1)) * (max (max b1 j1) (max (j1 + 1) 5) * 308) +
           2 * 133671 * (max (max b1 j1) (max (j1 + 1) 5) * 308)) +
          (bvpTerm (max (max b1 j1) (max (j1 + 1) 5), max j1 4, 0) (max (max b1 j1 - 1) (max (j1 - 3) 4), max (j1 - 3) 4, 0)
            (max (max (max b1 j1) (max (j1 + 1) 5)) (max j1 4 + 2), max j1 4 + 2, 1)
            (max (max (max b1 j1) (max (j1 + 1) 5)) (max j1 4 + 2), max j1 4 + 2, 1)
            (bjhLiftedCap ⟨max (max b1 j1) (j1 + 1), j1 + 1, 1⟩ 133437) 1 +
           cdivNat (bjhMixFast (max (max b1 j1) (max (j1 + 1) 5), max j1 4, 0)
            (max (max b1 j1 - 1) (max (j1 - 3) 4), max (j1 - 3) 4, 0)
            (max (max (max b1 j1) (max (j1 + 1) 5)) (max j1 4 + 2), max j1 4 + 2, 1)
            (max (max (max b1 j1) (max (j1 + 1) 5)) (max j1 4 + 2), max j1 4 + 2, 1)
            (max (max b1 j1) (max (j1 + 1) 5), max j1 4, 0)) 13824) +
          (bvpTerm (max (max b1 j1) (max (j1 + 1) 5), max j1 4, 0) (B_in.box.b, B_in.box.j, 0)
            (max (max (max b1 j1) (max (j1 + 1) 5)) (max j1 4 + 2), max j1 4 + 2, 1)
            (max (max b1 j1 - 1) (max (j1 - 3) 4), max (j1 - 3) 4, 0)
            (max (bjhLiftedCap ⟨max b1 j1, j1, t1⟩ 133437).1 (bjhLiftedCap ⟨max (max b1 j1) (j1 + 1), j1 + 1, 1⟩ 133437).1,
             max (bjhLiftedCap ⟨max b1 j1, j1, t1⟩ 133437).2.1 (bjhLiftedCap ⟨max (max b1 j1) (j1 + 1), j1 + 1, 1⟩ 133437).2.1,
             max (bjhLiftedCap ⟨max b1 j1, j1, t1⟩ 133437).2.2 (bjhLiftedCap ⟨max (max b1 j1) (j1 + 1), j1 + 1, 1⟩ 133437).2.2) we +
           cdivNat (bjhMixFast (max (max b1 j1) (max (j1 + 1) 5), max j1 4, 0) (B_in.box.b, B_in.box.j, 0)
            (max (max (max b1 j1) (max (j1 + 1) 5)) (max j1 4 + 2), max j1 4 + 2, 1)
            (max (max b1 j1 - 1) (max (j1 - 3) 4), max (j1 - 3) 4, 0)
            (max (max b1 j1) (max (j1 + 1) 5), max j1 4, 0)) (13824 * we)) +
          singNiKCost b1 j1 t1 (max (max b1 j1) (max (j1 + 1) 5), max j1 4, 0) +
          (2 * (1 + 2 * 133672 * (max (max b1 j1) (max (j1 + 1) 5) - 1)) * (max (max b1 j1) (max (j1 + 1) 5) * max (max b1 j1) (max (j1 + 1) 5)) +
           2 * 133671 * (max (max b1 j1) (max (j1 + 1) 5) * max (max b1 j1) (max (j1 + 1) 5))) +
          max (max b1 j1) (max (j1 + 1) 5) * max (max b1 j1) (max (j1 + 1) 5) + b1 ∧
        ∀ γ ∈ Γ_keep, ∃ W ∈ S_lo, IsKeptSurface B_out W := by
      rcases hQ230_on.2 rfl with hall | ⟨hbp, hreg⟩
      · obtain ⟨Γ_keep, S_keep, _, hks, hSsub, hcard, hSsp, hsp⟩ := rung_enx_mode_core_77 (Γ_lo := Γ_lo0) hm (Finset.sdiff_subset.trans hsub) B_out
          hBout_b hBout_j hch_out hc_out_t0 hc_out_pos hc_out_b hc_out_j hBout_sh
          hQ230_box false BadPairs
          (fun pq hpq => by
            obtain ⟨b_a, j_a, t_a, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hBad pq hpq
            exact ⟨b_a, j_a, t_a, h1, h2, h3, h4, h5, h6, h7, h8, fun m hm => (h9 m hm).trans (by norm_num)⟩)
          (fun γ hγ => hnot_g2 γ (Finset.mem_sdiff.mp hγ).1)
          hF hF_ndvd230 (fun γ hγ => hall γ (hsub (Finset.mem_sdiff.mp hγ).1))
          hF_box ht1 hb1 hj3 ht1_ge h3t hb_cap hj_cap
          hF_not_Q hBin_pos hBin_ch hQbox hBin_cap.1 hBin_cap.2 hwe hwe_le true (fun h => absurd h (by decide))
          false S_lo hS_lo_sub ∅ (Finset.empty_subset _) (fun _ h => absurd h (Finset.notMem_empty _))
          (fun γ hγ => Or.inl (by
            have hγf := Finset.mem_sdiff.mp hγ
            obtain ⟨ZP, hZin, hFZ, hZle⟩ := hcov γ hγf.1
            have hord_le : ordF ZP ≤ M := by
              by_contra hgt; push Not at hgt
              exact hγf.2 (Finset.mem_filter.mpr ⟨hγf.1, ZP, hZin, hFZ, hZle, hgt⟩)
            exact ⟨ZP, Finset.mem_filter.mpr ⟨hZin, hFZ, hord_le⟩, hZle⟩))
          (fun h => absurd h (by decide))
          (fun ZP hZin => by
            have hZf := Finset.mem_filter.mp hZin
            have hTi := hT_in ZP hZf.1
            have _ : ZP.IsPrime := hTi.1
            have hord_le : orderAtPrime ZP (toGeneric F) ≤ M := by have h := hZf.2.2; rwa [hordF_eq ZP hTi.1] at h
            have hord1 : 1 ≤ orderAtPrime ZP (toGeneric F) :=
              (Koala6978.Jet4.Descent.orderAtPrime_ge_one_iff ZP (K1_13_6_3_6.toGeneric_ne_zero hF.ne_zero)).mpr hZf.2.1
            have hwe_le' := (hQ_kept ZP hTi.2.1 hTi.2.2.1 hord1 hord_le).2
            have hmul := cycleLength_ge_mul_orderAtPrime ZP (Ideal.mem_minimalPrimesFinset.mp (hS_lo_sub hZin)).isPrime
              hTi.2.1 F Q_in (K1_13_6_3_6.toGeneric_ne_zero hF.ne_zero) (K1_13_6_3_6.toGeneric_ne_zero hQ0)
            exact ⟨(ENat.natCast_le_natCast.mpr hwe_le').trans hmul, fun hq g hg hsep hinv => by
              obtain ⟨pq, hpq, hle⟩ := hTi.2.2.2.2 hq g hg hsep hinv
              obtain ⟨_, _, _, _, _, _, _, _, _, _, _, htw2⟩ := hBad pq hpq
              exact ⟨pq, hpq, hle, Or.inl htw2⟩⟩)
        simp only [Bool.false_eq_true, ↓reduceIte] at hcard
        exact ⟨Γ_keep, hks, hcard, fun γ hγ => let ⟨W, hW, _⟩ := hsp γ hγ; ⟨W, (Finset.mem_union.mp (hSsub hW)).resolve_right (Finset.notMem_empty _), (hSsp W hW).1⟩⟩
      · have htw_sep : K1_13.TrueWeightLE (separant F) 2000000000 := by
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, htw2⟩ := hBad (F, separant F) hbp; exact htw2
        obtain ⟨Γ_keep, S_keep, _, hks, hSsub, hcard, hSsp, hsp⟩ := rung_enx_mode_core_77 (Γ_lo := Γ_lo0) hm (Finset.sdiff_subset.trans hsub) B_out
          hBout_b hBout_j hch_out hc_out_t0 hc_out_pos hc_out_b hc_out_j hBout_sh
          hQ230_box true BadPairs
          (fun pq hpq => by
            obtain ⟨b_a, j_a, t_a, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hBad pq hpq
            exact ⟨b_a, j_a, t_a, h1, h2, h3, h4, h5, h6, h7, h8, fun m hm => (h9 m hm).trans (by norm_num)⟩)
          (fun γ hγ => hnot_g2 γ (Finset.mem_sdiff.mp hγ).1)
          hF hF_ndvd230 ⟨hbp, htw_sep, fun γ hγ hs => hreg γ (hsub (Finset.mem_sdiff.mp hγ).1) hs⟩
          hF_box ht1 hb1 hj3 ht1_ge h3t hb_cap hj_cap
          hF_not_Q hBin_pos hBin_ch hQbox hBin_cap.1 hBin_cap.2 hwe hwe_le true (fun h => absurd h (by decide))
          false S_lo hS_lo_sub ∅ (Finset.empty_subset _) (fun _ h => absurd h (Finset.notMem_empty _))
          (fun γ hγ => Or.inl (by
            have hγf := Finset.mem_sdiff.mp hγ
            obtain ⟨ZP, hZin, hFZ, hZle⟩ := hcov γ hγf.1
            have hord_le : ordF ZP ≤ M := by
              by_contra hgt; push Not at hgt
              exact hγf.2 (Finset.mem_filter.mpr ⟨hγf.1, ZP, hZin, hFZ, hZle, hgt⟩)
            exact ⟨ZP, Finset.mem_filter.mpr ⟨hZin, hFZ, hord_le⟩, hZle⟩))
          (fun h => absurd h (by decide))
          (fun ZP hZin => by
            have hZf := Finset.mem_filter.mp hZin
            have hTi := hT_in ZP hZf.1
            have _ : ZP.IsPrime := hTi.1
            have hord_le : orderAtPrime ZP (toGeneric F) ≤ M := by have h := hZf.2.2; rwa [hordF_eq ZP hTi.1] at h
            have hord1 : 1 ≤ orderAtPrime ZP (toGeneric F) :=
              (Koala6978.Jet4.Descent.orderAtPrime_ge_one_iff ZP (K1_13_6_3_6.toGeneric_ne_zero hF.ne_zero)).mpr hZf.2.1
            have hwe_le' := (hQ_kept ZP hTi.2.1 hTi.2.2.1 hord1 hord_le).2
            have hmul := cycleLength_ge_mul_orderAtPrime ZP (Ideal.mem_minimalPrimesFinset.mp (hS_lo_sub hZin)).isPrime
              hTi.2.1 F Q_in (K1_13_6_3_6.toGeneric_ne_zero hF.ne_zero) (K1_13_6_3_6.toGeneric_ne_zero hQ0)
            exact ⟨(ENat.natCast_le_natCast.mpr hwe_le').trans hmul, fun hq g hg hsep hinv => by
              obtain ⟨pq, hpq, hle⟩ := hTi.2.2.2.2 hq g hg hsep hinv
              obtain ⟨_, _, _, _, _, _, _, _, _, _, _, htw2⟩ := hBad pq hpq
              exact ⟨pq, hpq, hle, Or.inl htw2⟩⟩)
        simp only [Bool.false_eq_true, ↓reduceIte] at hcard
        exact ⟨Γ_keep, hks, hcard, fun γ hγ => let ⟨W, hW, _⟩ := hsp γ hγ; ⟨W, (Finset.mem_union.mp (hSsub hW)).resolve_right (Finset.notMem_empty _), (hSsp W hW).1⟩⟩
    obtain ⟨Γ_keep, _, hlo_enx, hkeep_spec⟩ := hlo_enx_res
    have hkeep_emp : Γ_keep = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun γ hγ => by
      obtain ⟨W, hWlo, hWk⟩ := hkeep_spec γ hγ
      have hTi := hT_in W (Finset.mem_filter.mp hWlo).1
      exact hTi.2.2.2.1 hWk
    rw [hkeep_emp, Finset.sdiff_empty] at hlo_enx
    have hcbk_eq : (B_in.box.b, B_in.box.j, 0) = bankCap bk_in := by
      rcases hbc : bankCap bk_in with ⟨a, b, c⟩
      have hc0 : c = 0 := by
        have : (bankCap bk_in).2.2 = 0 := by unfold bankCap; split_ifs <;> rfl
        rw [hbc] at this; exact this
      rw [hBin_b, hBin_j, hbc, hc0]
    rw [hcbk_eq] at hlo_enx
    unfold rungZeroAncLeafCost; dsimp only
    simp only [show (2 == 0) = false by decide, show (2 == 3) = false by decide,
      show (2 == 1) = false by decide, Bool.false_eq_true, ↓reduceIte]
    have hsplit : Γ_F.card ≤ Γ_lo0.card + Γ_hi.card := by
      have h1 : Γ_F ⊆ Γ_lo0 ∪ Γ_hi := fun γ hγ => by
        by_cases hh : γ ∈ Γ_hi
        · exact Finset.mem_union_right _ hh
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hγ, hh⟩)
      exact (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
    omega

/-- **100%-Strict `G_230 \ T1 → 8K@60` Single-Factor Handler (`g230_to_8k60_factor_bound_77`):**
    Matches `g230To8k60LeafCost b1 j1 t1 mode` for BOTH `mode = 0` (`PR714@0` cut) and `mode = 1` (`8K@60` cut),
    using ONLY `rung_bvp_core_77` + `pure_sing_bound_77` (ZERO `Weff`, ZERO `IsKeptSurface` on `G_230`)! -/
theorem g230_to_8k60_factor_bound_77 {w_msg : I → K} {Γ Γ_F : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w_msg Γ s) (hsub : Γ_F ⊆ Γ)
    (B_PR0 B_8K60 : Bank4Data Γ s)
    (hPR_box : B_PR0.box = ⟨4024, 1679, 500⟩) (hPR_sym : B_PR0.symCount = 427286700047)
    (hPR_need : B_PR0.layerNeed = Koala6978.Jet4.Descent.pr714LayerNeed77) (hPR_sh : B_PR0.shift = 0)
    (h8K_box : B_8K60.box = ⟨10667, 4667, 1390⟩) (h8K_sh : B_8K60.shift = 60)
    {F : Row 4} (hF : Irreducible F) (hF_gen : Irreducible (toGen F))
    (hnot_8k : ¬ IsKeptFactor B_8K60 (toGen F))
    {b0 b1 j0 j1 t0 t1 : ℕ}
    (hF_box : InBox (shape F) ⟨b1, j1, t1⟩) (hF_lo : b0 ≤ (shape F).b ∧ j0 ≤ (shape F).j ∧ t0 ≤ (shape F).t)
    (ht1 : 1 ≤ (shape F).t)
    (hb1 : 1 ≤ b1) (hj3 : 3 ≤ j1) (ht1_ge : 1 ≤ t1) (h3t : 3 * t1 ≤ j1)
    (hb_cap : b1 ≤ 86) (hj_cap : j1 ≤ 18)
    (hon : ∀ γ ∈ Γ_F, atJet F (extend (s γ)) = 0)
    (hnot_out : ∀ γ ∈ Γ_F, ∀ W : Ideal GeoJets, W.IsPrime → W.height = 2 →
      IsGeoKeptSurface B_8K60 W → ¬ (W ≤ markIdeal (extend (s γ))))
    {mode : ℕ} (hmode : mode ≤ 1)
    (hfail : mode = 0 → Koala6978.Jet4.Subcase2bBudgets.checkBankWeff 0 0 1 1 b0 j0 t0 = true) :
    Γ_F.card ≤ g230To8k60LeafCost b1 j1 t1 mode := by
  classical
  have hK1p_big : 2000000000 < K1.p := by decide
  have hj_lt : j1 < K1.p := by omega
  have ht_lt : t1 < K1.p := by omega
  have hproper_sep : ¬ F ∣ separant F := not_dvd_separant_of_irred hF ht1 (lt_of_le_of_lt hF_box.2.2 ht_lt)
  let Γ_sing := Γ_F.filter fun γ => atJet (separant F) (extend (s γ)) = 0
  let Γ_reg := Γ_F.filter fun γ => atJet (separant F) (extend (s γ)) ≠ 0
  -- 1. Bound singular marks `Γ_sing` via `pure_sing_bound_77` (with `c_cut = c8K, l_cut = 61, multW = 1`)!
  let S_sing := (intersectionIdeal F (separant F)).minimalPrimesFinset.filter fun W => ¬ IsGeoKeptSurface B_8K60 W
  have hrel_sep : IsRelPrime (toGeneric F) (toGeneric (separant F)) := by
    apply (UniqueFactorizationMonoid.isRelPrime_iff_no_prime_factors (fun hz => hF.ne_zero
      (K1_13_7_2_1.geometric_injective 4 (by simpa [toGeneric] using hz)))).mpr
    intro r hrf hrq hr
    obtain ⟨a, ha, he⟩ := K1_13_7_2_1.comap_span_prime hr hF.ne_zero hrf
    have had {x : Row 4} (h : r ∣ toGeneric x) : a ∣ x := by
      apply Ideal.mem_span_singleton.mp; rw [← he]; exact Ideal.mem_span_singleton.mpr h
    rcases hF.dvd_iff.mp (had hrf) with hu | hass
    · exact ha.not_isUnit hu
    · exact hproper_sep (hass.dvd.trans (had hrq))
  have hsing_card : Γ_sing.card ≤
      pureSingCost b1 j1 t1 (max (max b1 j1) (max (j1 + 1) 5), max j1 4, 0) (10667, 4667, 0) 61 1 := by
    refine pure_sing_bound_77 hm ((Finset.filter_subset _ _).trans hsub) hF hF_box ht1 hj_lt
      hb1 hj3 ht1_ge h3t
      (fun γ hγ => hon γ (Finset.mem_filter.mp hγ).1)
      (fun γ hγ => (Finset.mem_filter.mp hγ).2)
      (c_cut := (10667, 4667, 0)) ⟨by decide, by decide⟩ rfl (by decide) le_rfl
      S_sing (Finset.filter_subset _ _)
      (fun γ hγ => by
        have hγF := (Finset.mem_filter.mp hγ).1
        have _ : (markIdeal (extend (s γ))).IsPrime := RingHom.ker_isPrime _
        have hIJ : intersectionIdeal F (separant F) ≤ markIdeal (extend (s γ)) := by
          rw [intersectionIdeal, Ideal.span_le]; intro x hx
          rcases Set.mem_insert_iff.mp hx with rfl | hx'
          · exact K1_13_6_1.mem_markIdeal.mpr (hon γ hγF)
          · rw [Set.mem_singleton_iff.mp hx']; exact K1_13_6_1.mem_markIdeal.mpr (Finset.mem_filter.mp hγ).2
        obtain ⟨W, hWm, hWle⟩ := Ideal.exists_minimalPrimes_le hIJ
        have hWht : W.height = 2 :=
          K1_13_6_1_2.pair_height
            (fun hz0 => hF.ne_zero (K1_13_7_2_1.geometric_injective 4 (by simpa [toGeneric] using hz0)))
            hrel_sep hWm
        exact ⟨W, Finset.mem_filter.mpr ⟨Ideal.mem_minimalPrimesFinset.mpr hWm,
          fun hk => hnot_out γ hγF W hWm.isPrime hWht hk hWle⟩, hWle⟩)
      (fun W hWin _ => by
        have hWf := Finset.mem_filter.mp hWin
        have hWm := Ideal.mem_minimalPrimesFinset.mp hWf.1
        obtain ⟨Q_Z, hQb, hQnot, hQord⟩ := not_isGeoKeptSurface_cut_rung B_8K60 hWf.2
        rw [h8K_box] at hQb; rw [h8K_sh] at hQord
        exact ⟨((cutCycle_bounds_77 hF ht1 hproper_sep).1 W hWm).2.1,
          Q_Z, hQb.1, hQb.2.1, hQnot, fun γ hγ _ => hQord γ (hsub (Finset.mem_filter.mp hγ).1)⟩)
  -- 2. Extract coprime `Q₁` (`PR714@0` if `mode = 0`, `8K@60` if `mode = 1`) vanishing on ALL `γ ∈ Γ_reg`!
  have hQ₁_ex : ∃ Q₁ : Row 4, ¬ F ∣ Q₁ ∧
      (shape Q₁).b ≤ (if mode == 0 then (4024, 1679, 0) else (10667, 4667, 0)).1 ∧
      (shape Q₁).j ≤ (if mode == 0 then (4024, 1679, 0) else (10667, 4667, 0)).2.1 ∧
      ∀ γ ∈ Γ_reg, atJet Q₁ (extend (s γ)) = 0 := by
    have hcases : mode = 0 ∨ mode = 1 := by omega
    rcases hcases with rfl | rfl
    · have hchk_pr : checkFactorFailBox4Weff B_PR0.box.b B_PR0.box.j B_PR0.box.t b0 j0 t0
          B_PR0.symCount (B_PR0.layerNeed - B_PR0.shift * B_PR0.symCount) 1 1 = true := by
        have h1 := hfail rfl
        unfold Koala6978.Jet4.Subcase2bBudgets.checkBankWeff at h1
        simp only [show (0 == 2) = false by decide, show (0 == 1) = false by decide] at h1
        rw [hPR_box, hPR_sym, hPR_need, hPR_sh]; exact h1
      have hF_sh4 : b0 ≤ (shape4 (toGen F)).b ∧ j0 ≤ (shape4 (toGen F)).j ∧ t0 ≤ (shape4 (toGen F)).t := by
        rw [Koala6978.Jet4.Subcase2b.shape4_toGen F]; exact hF_lo
      obtain ⟨_, _, Q₁, _, _, _, hQbox, _, hndvd, hQord, _, _, _⟩ :=
        exists_bank_cut_Weff B_PR0 F hF_gen le_rfl le_rfl hF_sh4.1 hF_sh4.2.1 hF_sh4.2.2 hchk_pr
      rw [hPR_box] at hQbox; rw [hPR_sh] at hQord
      refine ⟨Q₁, hndvd, by simp [hQbox.1], by simp [hQbox.2.1], fun γ hγ => ?_⟩
      have hγf := Finset.mem_filter.mp hγ
      have hnot2 : ¬ OrderAt F (extend (s γ)) 2 := not_orderAt_two_of_separant_ne_zero hγf.2
      exact atJet_eq_zero_of_orderAt_5d (hQord γ (hsub hγf.1) hnot2) (by omega)
    · obtain ⟨_, _, Q₁, _, _, _, hQbox, hndvd_gen, hQord, _, _⟩ :=
        exists_bank_cut_of_not_kept B_8K60 F hF_gen hnot_8k
      rw [h8K_box] at hQbox; rw [h8K_sh] at hQord
      have hndvd : ¬ F ∣ Q₁ := fun ⟨R, hR⟩ => hndvd_gen ⟨toGen R, by rw [hR, map_mul]⟩
      refine ⟨Q₁, hndvd, by simp [hQbox.1], by simp [hQbox.2.1], fun γ hγ => ?_⟩
      have hγf := Finset.mem_filter.mp hγ
      exact atJet_eq_zero_of_orderAt_5d (hQord γ (hsub hγf.1) hγf.2) (by omega)
  obtain ⟨Q₁, hproper₁, hQ₁b, hQ₁j, hQ₁on⟩ := hQ₁_ex
  have hrel₁ : IsRelPrime (toGeneric F) (toGeneric Q₁) := by
    apply (UniqueFactorizationMonoid.isRelPrime_iff_no_prime_factors (fun hz => hF.ne_zero
      (K1_13_7_2_1.geometric_injective 4 (by simpa [toGeneric] using hz)))).mpr
    intro r hrf hrq hr
    obtain ⟨a, ha, he⟩ := K1_13_7_2_1.comap_span_prime hr hF.ne_zero hrf
    have had {x : Row 4} (h : r ∣ toGeneric x) : a ∣ x := by
      apply Ideal.mem_span_singleton.mp; rw [← he]; exact Ideal.mem_span_singleton.mpr h
    rcases hF.dvd_iff.mp (had hrf) with hu | hass
    · exact ha.not_isUnit hu
    · exact hproper₁ (hass.dvd.trans (had hrq))
  let c1 : BJHCap := if mode == 0 then (4024, 1679, 0) else (10667, 4667, 0)
  have hch1 : Chamber3 c1 := by dsimp only [c1]; split_ifs <;> exact ⟨by decide, by decide⟩
  have hc1_t0 : c1.2.2 = 0 := by dsimp only [c1]; split_ifs <;> rfl
  let S_reg := (intersectionIdeal F Q₁).minimalPrimesFinset.filter fun W => ¬ IsGeoKeptSurface B_8K60 W
  have hreg_card := rung_bvp_core_77 hm ((Finset.filter_subset _ _).trans hsub) hF hF_box ht1 hj_lt
    hb1 hj3 ht1_ge h3t (fun _ γ hγ => (Finset.mem_filter.mp hγ).2)
    hproper₁ hch1 hc1_t0 ⟨hQ₁b, hQ₁j⟩ (c_out := (10667, 4667, 0)) ⟨by decide, by decide⟩ rfl
    (we_in := 1) le_rfl (lZ_out := 61) (by decide) S_reg (Finset.filter_subset _ _)
    (fun γ hγ => by
      have hγF := (Finset.mem_filter.mp hγ).1
      have _ : (markIdeal (extend (s γ))).IsPrime := RingHom.ker_isPrime _
      have hIJ : intersectionIdeal F Q₁ ≤ markIdeal (extend (s γ)) := by
        rw [intersectionIdeal, Ideal.span_le]; intro x hx
        rcases Set.mem_insert_iff.mp hx with rfl | hx'
        · exact K1_13_6_1.mem_markIdeal.mpr (hon γ hγF)
        · rw [Set.mem_singleton_iff.mp hx']; exact K1_13_6_1.mem_markIdeal.mpr (hQ₁on γ hγ)
      obtain ⟨W, hWm, hWle⟩ := Ideal.exists_minimalPrimes_le hIJ
      have hWht : W.height = 2 :=
        K1_13_6_1_2.pair_height
          (fun hz0 => hF.ne_zero (K1_13_7_2_1.geometric_injective 4 (by simpa [toGeneric] using hz0)))
          hrel₁ hWm
      exact ⟨W, Finset.mem_filter.mpr ⟨Ideal.mem_minimalPrimesFinset.mpr hWm,
        fun hk => hnot_out γ hγF W hWm.isPrime hWht hk hWle⟩, hWle⟩)
    (fun W hWin _ => by
      have hWf := Finset.mem_filter.mp hWin
      have hWm := Ideal.mem_minimalPrimesFinset.mp hWf.1
      obtain ⟨Q_Z, hQb, hQnot, hQord⟩ := not_isGeoKeptSurface_cut_rung B_8K60 hWf.2
      rw [h8K_box] at hQb; rw [h8K_sh] at hQord
      exact ⟨((cutCycle_bounds_77 hF ht1 hproper₁).1 W hWm).2.1,
        Q_Z, hQb.1, hQb.2.1, hQnot, fun γ hγ _ => hQord γ (hsub (Finset.mem_filter.mp hγ).1)⟩)
  simp only [one_mul, mul_one] at hreg_card
  have hsplit : Γ_F.card ≤ Γ_reg.card + Γ_sing.card := by
    have h1 : Γ_F ⊆ Γ_reg ∪ Γ_sing := fun γ hγ => by
      by_cases hs : atJet (separant F) (extend (s γ)) = 0
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hγ, hs⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hγ, hs⟩)
    exact (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
  unfold g230To8k60LeafCost; dsimp only
  dsimp only [c1, Γ_reg, Γ_sing] at hreg_card hsing_card hsplit
  omega

/-- Decidable check that a `RungNoAncTree` uses ONLY modes `0, 1, 2` (ZERO mode-3 leaves). -/
def treeNoMode3 : RungNoAncTree → Bool
  | .empty => true
  | .leaf mode _ _ _ => decide (mode ≤ 2)
  | .splitB _ lo hi => treeNoMode3 lo && treeNoMode3 hi
  | .splitJ _ lo hi => treeNoMode3 lo && treeNoMode3 hi
  | .splitT _ lo hi => treeNoMode3 lo && treeNoMode3 hi

/-- Soundness of `checkRungZeroAncTree` refined with `treeNoMode3 tr = true` (`mode ≤ 2` directly!). -/
theorem checkRungZeroAncTree_sound_noMode3 {Wmax rate bk_in sh_in : ℕ} {c_out : BJHCap}
    {lZ_out : ℕ} {mode0Only : Bool} (tr : RungNoAncTree) (hnm3 : treeNoMode3 tr = true) :
    ∀ b0 b1 j0 j1 t0 t1,
      checkRungZeroAncTree Wmax rate bk_in sh_in c_out lZ_out mode0Only b0 b1 j0 j1 t0 t1 tr = true →
      ∀ b j t, 1 ≤ t → 3 * t ≤ j → j - t ≤ 2 * b → b + 7 * j ≤ Wmax →
        b0 ≤ b → b ≤ b1 → j0 ≤ j → j ≤ j1 → t0 ≤ t → t ≤ t1 →
        ∃ (tb0 tb1 tj0 tj1 tt0 tt1 mode bk M we : ℕ),
          tb0 ≤ b ∧ b ≤ tb1 ∧ tj0 ≤ j ∧ j ≤ tj1 ∧ tt0 ≤ t ∧ t ≤ tt1 ∧
          mode ≤ 2 ∧
          (mode0Only = true → mode = 0) ∧
          (mode ≠ 0 → bk = bk_in ∧ 1 ≤ M ∧ 1 ≤ we ∧ checkBankWeff bk_in sh_in M we tb0 tj0 tt0 = true) ∧
          rungZeroAncLeafCost tb1 tj1 tt1 mode bk M we c_out lZ_out ≤ rate * (b + 7 * j) := by
  induction tr with
  | empty =>
    intro b0 b1 j0 j1 t0 t1 hchk b j t ht1 h3t h2b hW hb0 hb1 hj0 hj1 ht0 ht1'
    unfold checkRungZeroAncTree at hchk; simp only [Bool.or_eq_true, decide_eq_true_eq] at hchk; omega
  | leaf mode bk M we =>
    intro b0 b1 j0 j1 t0 t1 hchk b j t ht1 h3t h2b hW hb0 hb1 hj0 hj1 ht0 ht1'
    unfold checkRungZeroAncTree at hchk
    have hm2 : mode ≤ 2 := by simpa [treeNoMode3] using hnm3
    set tj0 := max j0 (3 * t0)
    set tb1 := min b1 (Wmax - 7 * tj0)
    set tj1 := min j1 ((Wmax - max b0 1) / 7)
    set tt1 := min t1 (tj1 / 3)
    set tb0 := max b0 (max 1 ((tj0 - tt1 + 1) / 2))
    have hbox : tb0 ≤ b ∧ b ≤ tb1 ∧ tj0 ≤ j ∧ j ≤ tj1 ∧ t0 ≤ t ∧ t ≤ tt1 :=
      ⟨by omega, by omega, by omega, by omega, ht0, by omega⟩
    have hl := checkRungZeroAncLeaf_sound hchk hbox.1 hbox.2.2.1
    exact ⟨tb0, tb1, tj0, tj1, t0, tt1, mode, bk, M, we,
      hbox.1, hbox.2.1, hbox.2.2.1, hbox.2.2.2.1, ht0, hbox.2.2.2.2.2,
      hm2, hl.2.1, fun h0 => hl.2.2.1 h0 (by omega), hl.2.2.2⟩
  | splitB mid lo hi ihlo ihhi =>
    intro b0 b1 j0 j1 t0 t1 hchk b j t ht1 h3t h2b hW hb0 hb1 hj0 hj1 ht0 ht1'
    unfold treeNoMode3 at hnm3; simp only [Bool.and_eq_true] at hnm3
    unfold checkRungZeroAncTree at hchk; simp only [Bool.and_eq_true] at hchk
    by_cases hle : b ≤ mid
    · exact ihlo hnm3.1 _ _ _ _ _ _ hchk.1 b j t ht1 h3t h2b hW (by omega) hle (by omega) (by omega) ht0 (by omega)
    · exact ihhi hnm3.2 _ _ _ _ _ _ hchk.2 b j t ht1 h3t h2b hW (by omega) (by omega) (by omega) (by omega) ht0 (by omega)
  | splitJ mid lo hi ihlo ihhi =>
    intro b0 b1 j0 j1 t0 t1 hchk b j t ht1 h3t h2b hW hb0 hb1 hj0 hj1 ht0 ht1'
    unfold treeNoMode3 at hnm3; simp only [Bool.and_eq_true] at hnm3
    unfold checkRungZeroAncTree at hchk; simp only [Bool.and_eq_true] at hchk
    by_cases hle : j ≤ mid
    · exact ihlo hnm3.1 _ _ _ _ _ _ hchk.1 b j t ht1 h3t h2b hW (by omega) (by omega) (by omega) hle ht0 (by omega)
    · exact ihhi hnm3.2 _ _ _ _ _ _ hchk.2 b j t ht1 h3t h2b hW (by omega) (by omega) (by omega) (by omega) ht0 (by omega)
  | splitT mid lo hi ihlo ihhi =>
    intro b0 b1 j0 j1 t0 t1 hchk b j t ht1 h3t h2b hW hb0 hb1 hj0 hj1 ht0 ht1'
    unfold treeNoMode3 at hnm3; simp only [Bool.and_eq_true] at hnm3
    unfold checkRungZeroAncTree at hchk; simp only [Bool.and_eq_true] at hchk
    by_cases hle : t ≤ mid
    · exact ihlo hnm3.1 _ _ _ _ _ _ hchk.1 b j t ht1 h3t h2b hW (by omega) (by omega) (by omega) (by omega) ht0 hle
    · exact ihhi hnm3.2 _ _ _ _ _ _ hchk.2 b j t ht1 h3t h2b hW (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

/-- Helper: `InBox (shape (P ^ 2)) ⟨2 * b, 2 * j, 2 * t⟩` when `InBox (shape P) ⟨b, j, t⟩`. -/
private theorem shape_sq_le_rung {P : Row 4} {b j t : ℕ} (hP : InBox (shape P) ⟨b, j, t⟩) :
    (shape (P ^ 2)).b ≤ 2 * b ∧ (shape (P ^ 2)).j ≤ 2 * j := by
  by_cases h0 : P = 0
  · subst h0; simp [shape, indexDegree]
  · have hPgen : toGen P ≠ 0 := fun hz => h0 (Koala6978.Jet4.Subcase2b.toGen_injective (hz.trans (map_zero _).symm))
    have hmul := shape4_mul_eq (k := GenericField) hPgen hPgen
    rw [← map_mul, ← sq, Koala6978.Jet4.Subcase2b.shape4_toGen, Koala6978.Jet4.Subcase2b.shape4_toGen] at hmul
    have h1 := hP.1; have h2 := hP.2.1; dsimp only at h1 h2
    exact ⟨by omega, by omega⟩

/-- Helper: `pure_sing_bound_77` with per-surface mark subsets `Γ_W` (via `bkk_4cut_bvp_5D_gen_sub`). -/
private theorem pure_sing_bound_77_sub {w_msg : I → K} {Γ Γ_sing : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w_msg Γ s) (hsub : Γ_sing ⊆ Γ)
    {f : Row 4} (hf : Irreducible f) {b1 j1 t1 : ℕ}
    (hf_box : InBox (shape f) ⟨b1, j1, t1⟩) (ht1 : 1 ≤ (shape f).t) (hj_lt : j1 < K1.p)
    (hb1 : 1 ≤ b1) (hj3 : 3 ≤ j1) (ht1_ge : 1 ≤ t1) (h3t : 3 * t1 ≤ j1)
    (hon : ∀ γ ∈ Γ_sing, atJet f (extend (s γ)) = 0)
    (hsep : ∀ γ ∈ Γ_sing, atJet (separant f) (extend (s γ)) = 0)
    {c_cut : BJHCap} (hch_cut : Chamber3 c_cut) (hc_cut_t0 : c_cut.2.2 = 0)
    {l_cut multW : ℕ} (hl_cut : 1 ≤ l_cut) (hmultW : 1 ≤ multW)
    (Surfaces_in : Finset (Ideal GeoJets))
    (hSurf_sub : Surfaces_in ⊆ (intersectionIdeal f (separant f)).minimalPrimesFinset)
    (Γ_W : Ideal GeoJets → Finset K)
    (hΓW_sub : ∀ W ∈ Surfaces_in, Γ_W W ⊆ Γ_sing)
    (hSurf_cov : ∀ γ ∈ Γ_sing, ∃ W ∈ Surfaces_in, γ ∈ Γ_W W ∧ W ≤ markIdeal (extend (s γ)))
    (hW_cut : ∀ W (hWin : W ∈ Surfaces_in), (∃ γ ∈ Γ_W W, W ≤ markIdeal (extend (s γ))) →
      (multW : ℕ∞) ≤ cycleLength (intersectionIdeal f (separant f)) W
        (Ideal.mem_minimalPrimesFinset.mp (hSurf_sub hWin)).isPrime ∧
      ∃ Q_W : Row 4, (shape Q_W).b ≤ c_cut.1 ∧ (shape Q_W).j ≤ c_cut.2.1 ∧ toGeneric Q_W ∉ W ∧
        ∀ γ ∈ Γ_W W, W ≤ markIdeal (extend (s γ)) → OrderAt Q_W (extend (s γ)) l_cut) :
    let pb := max b1 j1
    let bf := max pb (max (j1 + 1) 5)
    let jf := max j1 4
    let c0 : BJHCap := (bf, jf, 0)
    Γ_sing.card ≤ pureSingCost b1 j1 t1 c0 c_cut l_cut multW := by
  classical
  dsimp only
  let pb := max b1 j1; let bf := max pb (max (j1 + 1) 5); let jf := max j1 4
  let c0 : BJHCap := (bf, jf, 0)
  by_cases hj3t1 : j1 = 3 ∧ t1 = 1
  · have hsep_ne : separant f ≠ 0 := separant_ne_zero_of_t_pos ht1 (lt_of_le_of_lt (hf_box.2.2.trans (by omega : t1 ≤ j1)) hj_lt)
    have hsep_sh := shape_separant_le hf_box
    have hsep_j0 : (shape (separant f)).j = 0 := by have := hsep_sh.2.1; dsimp only at this; omega
    have hle := subcase2c_row1_bound hm (separant f) hsep_ne hsep_j0 Γ_sing hsub hsep
    unfold pureSingCost; simp only [hj3t1.1, hj3t1.2, beq_self_eq_true, Bool.and_self, ↓reduceIte]
    exact hle.trans (by have := hsep_sh.1; dsimp only at this; omega)
  · have hflag : (j1 == 3 && t1 == 1) = false := by
      rw [Bool.and_eq_false_iff, beq_eq_false_iff_ne, beq_eq_false_iff_ne]; tauto
    let c0_sep : BJHCap := (max (pb - 1) (max (j1 - 3) 4), max (j1 - 3) 4, 0)
    let c2_s : BJHCap := (max bf (jf + 2), jf + 2, 1)
    let p_s1 : Shape := ⟨max (pb - 1) (max (j1 - 3) 4), max (j1 - 3) 4, max 1 (t1 - 1)⟩
    let p_s2 : Shape := ⟨max pb (j1 + 1), j1 + 1, 1⟩
    let c4_s1 : BJHCap := if 2 ≤ t1 then bjhLiftedCap p_s1 133437 else (4, 4, 1)
    let c4_s2 : BJHCap := bjhLiftedCap p_s2 133437
    let c4_j : BJHCap := (max c4_s1.1 c4_s2.1, max c4_s1.2.1 c4_s2.2.1, max c4_s1.2.2 c4_s2.2.2)
    have hch0 : Chamber3 c0 := ⟨by dsimp only [c0, jf]; omega, by dsimp only [c0, bf, jf, pb]; omega⟩
    have hch_sep : Chamber3 c0_sep := ⟨by dsimp only [c0_sep]; omega, by dsimp only [c0_sep]; omega⟩
    have hch2 : Chamber3 c2_s := ⟨by dsimp only [c2_s, jf]; omega, by dsimp only [c2_s, bf, jf]; omega⟩
    have hp_s1 : K1_13_7_1.Chamber p_s1 := ⟨by dsimp only [p_s1]; omega, by dsimp only [p_s1]; omega⟩
    have hp_s2 : K1_13_7_1.Chamber p_s2 := ⟨by dsimp only [p_s2]; omega, by dsimp only [p_s2]; omega⟩
    have hch_s1 : Chamber3 c4_s1 := by
      unfold c4_s1; split_ifs
      · unfold bjhLiftedCap Chamber3; dsimp only
        have hmin := min_le_right (min (1 + 133437) ((2 + 133437 * p_s1.t) / 2)) ((4 + 133437 * (p_s1.j - 2)) / 4)
        exact ⟨by omega, le_max_right _ _⟩
      · exact ⟨by decide, by decide⟩
    have hch_s2 : Chamber3 c4_s2 := by
      unfold c4_s2 bjhLiftedCap Chamber3; dsimp only
      have hmin := min_le_right (min (1 + 133437) ((2 + 133437 * p_s2.t) / 2)) ((4 + 133437 * (p_s2.j - 2)) / 4)
      exact ⟨by omega, le_max_right _ _⟩
    have hch4 : Chamber3 c4_j := ⟨by
      have h1 := hch_s1.1; have h2 := hch_s2.1; dsimp only [c4_j]; omega, by
      have h1 := hch_s1.2; have h2 := hch_s2.2; dsimp only [c4_j]; omega⟩
    have hc2_coords : 4 ≤ c2_s.2.1 ∧ 1 ≤ c2_s.2.2 ∧ c2_s.2.1 ≤ c2_s.1 := by dsimp only [c2_s, bf, jf]; omega
    have hf_all : ∀ m ∈ (oldEmbedding (toGeneric f)).support, Allowed3 c0 m :=
      row4_allowed3_of_box ⟨hf_box.1.trans (by dsimp only [c0, bf, pb]; omega), hf_box.2.1.trans (by dsimp only [c0, jf]; omega), hf_box.2.2⟩
    have hsep_all : ∀ m ∈ (oldEmbedding (toGeneric (separant f))).support, Allowed3 c0_sep m := by
      have hs := shape_separant_le hf_box
      exact row4_allowed3_of_box ⟨hs.1.trans (by dsimp only [c0_sep, pb]; omega), hs.2.1.trans (by dsimp only [c0_sep]; omega), hs.2.2⟩
    have hproper_sep : ¬ f ∣ separant f := not_dvd_separant_of_irred hf ht1 (lt_of_le_of_lt (hf_box.2.2.trans (by omega : t1 ≤ j1)) hj_lt)
    have hmS : Messages6977 w_msg Γ_sing s := hm.mono hsub
    have hb := bkk_4cut_bvp_5D_gen_sub hmS f (separant f) hf ht1 hproper_sep hch0 hch_sep hch2 hch_cut hch4 hch0 hch_cut
      hc2_coords hf_all hsep_all Surfaces_in hSurf_sub Γ_W hΓW_sub hSurf_cov true true true (Nat.mul_pos hmultW hl_cut) hmultW
      (fun W hWin hWhit => by
        obtain ⟨hwlen, Q_W, hQb, hQj, hQnot, hQord⟩ := hW_cut W hWin hWhit
        have hWm := hSurf_sub hWin
        have hWp := (Ideal.mem_minimalPrimesFinset.mp hWm).isPrime
        have hc_eq : (c_cut.1, c_cut.2.1, 0) = c_cut := by
          rcases c_cut with ⟨a, b, c⟩; dsimp only at hc_cut_t0 ⊢; rw [hc_cut_t0]
        have hQ_all : ∀ m ∈ (oldEmbedding (toGeneric Q_W)).support, Allowed3 c_cut m := by
          have h0 := row4_allowed3_of_box (⟨hQb, hQj, le_rfl⟩ : InBox (shape Q_W) ⟨c_cut.1, c_cut.2.1, (shape Q_W).t⟩)
          intro m hm; rw [← hc_eq]; exact h0 m hm
        refine ⟨multW, toGeneric Q_W, hmultW, hwlen, hQnot, hQ_all, fun γ hγ hWM => ?_, fun C4 hC4m hC4hit => ?_⟩
        · rw [evalAlg5_oldEmbedding_5d]
          exact K1_13_6_1.mem_markIdeal.mpr (atJet_eq_zero_of_orderAt_5d (hQord γ hγ hWM) hl_cut)
        · by_cases hvan : VanishesTo C4 (toGeneric Q_W) l_cut
          · have hcl_C4 := cycleLength_cut_ge_of_vanishesTo hWp hQnot (Ideal.mem_minimalPrimesFinset.mp hC4m) hvan
            have hC4p := (Ideal.mem_minimalPrimesFinset.mp hC4m).isPrime
            have hWleC4 : W ≤ C4 := le_sup_left.trans (Ideal.mem_minimalPrimesFinset.mp hC4m).le
            have hfC4 : toGeneric f ∈ C4 := hWleC4 ((Ideal.mem_minimalPrimesFinset.mp hWm).le (Ideal.subset_span (Or.inl rfl)))
            have hsepC4 : toGeneric (separant f) ∈ C4 := hWleC4 ((Ideal.mem_minimalPrimesFinset.mp hWm).le (Ideal.subset_span (Or.inr rfl)))
            refine ⟨l_cut, hl_cut, hcl_C4, Or.inl ⟨le_rfl, ?_⟩⟩
            have hC4hit_W : ∃ γ ∈ Γ_W W, C4 ≤ markIdeal (extend (s γ)) := hC4hit
            rcases sing_prime_dichotomy (hmS.mono (hΓW_sub W hWin)) hf hf_box ht1 (by omega) hj_lt hj3t1 C4 hC4p hC4hit_W hfC4 hsepC4 with
              ⟨γ₀, hγ₀, huniq⟩ | ⟨ht2, k, hk1, hk2, hskC, hsk1_not⟩ | ⟨_, q_C, hqb, hqj, hqC, hsep_lf_not, _⟩
            · exact Or.inl ⟨rfl, γ₀, hγ₀, huniq⟩
            · have ht1_2 : 2 ≤ t1 := ht2.trans hf_box.2.2
              have hg_box : InBox (shape (separant^[k] f)) p_s1 := by
                have h1 := shape_iter_separant_le hf_box k
                exact ⟨h1.1.trans (by dsimp only [p_s1, pb]; omega), h1.2.1.trans (by dsimp only [p_s1]; omega),
                  h1.2.2.trans (by dsimp only [p_s1]; omega)⟩
              have hbvp_s1 : ∀ x y m, m ∈ (bvpPoly 133442 (separant^[k] f) 133437 x y).support → Allowed3 c4_j m := by
                have hc4_eq : c4_s1 = bjhLiftedCap p_s1 133437 := if_pos ht1_2
                exact fun x y => bvpPoly_allowed3_mono_r hp_s1 (by dsimp only [p_s1]; omega) hg_box (by omega : 133442 ≤ 133437 + 5)
                  (hc4_eq ▸ le_max_left _ _) (hc4_eq ▸ le_max_left _ _) (hc4_eq ▸ le_max_left _ _) x y
              have hsep_s1 : ∀ m ∈ (oldEmbedding (toGeneric (separant (separant^[k] f)))).support, Allowed3 c0 m := by
                have hs := shape_separant_le hg_box
                exact row4_allowed3_of_box ⟨hs.1.trans (by dsimp only [c0, bf, p_s1, pb]; omega),
                  hs.2.1.trans (by dsimp only [c0, jf, p_s1]; omega), hs.2.2⟩
              right; left; refine ⟨rfl, separant^[k] f, hskC, hsk1_not,
                flow_allowed3_of_box hg_box (by dsimp only [c2_s, bf, jf, p_s1, pb]; omega) (by dsimp only [c2_s, jf, p_s1]; omega),
                hbvp_s1, hsep_s1,
                fun γ hγ hC4M => K1_13_6_1.mem_markIdeal.mp (hC4M hskC),
                fun hfalse => absurd hfalse (by decide)⟩
            · have hlf_box : InBox (shape (lowerFlow q_C)) p_s2 := by
                have h1 := shape_lowerFlow_le hb1 (by omega : 2 ≤ j1) hqb hqj
                exact ⟨h1.1.trans (by dsimp only [p_s2, pb]; omega), h1.2.1, h1.2.2⟩
              by_cases hlfC : toGeneric (lowerFlow q_C) ∈ C4
              · have hbvp_s2 : ∀ x y m, m ∈ (bvpPoly 133442 (lowerFlow q_C) 133437 x y).support → Allowed3 c4_j m :=
                  fun x y => bvpPoly_allowed3_mono_r hp_s2 le_rfl hlf_box (by omega : 133442 ≤ 133437 + 5)
                    (le_max_right _ _) (le_max_right _ _) (le_max_right _ _) x y
                have hsep_s2 : ∀ m ∈ (oldEmbedding (toGeneric (separant (lowerFlow q_C)))).support, Allowed3 c0 m := by
                  have hs := shape_separant_le hlf_box
                  exact row4_allowed3_of_box ⟨hs.1.trans (by dsimp only [c0, bf, p_s2, pb]; omega),
                    hs.2.1.trans (by dsimp only [c0, jf, p_s2]; omega), hs.2.2⟩
                right; left; refine ⟨rfl, lowerFlow q_C, hlfC, hsep_lf_not,
                  flow_allowed3_of_box hlf_box (by dsimp only [c2_s, bf, jf, p_s2, pb]; omega) (by dsimp only [c2_s, jf, p_s2]; omega),
                  hbvp_s2, hsep_s2,
                  fun γ hγ hC4M => K1_13_6_1.mem_markIdeal.mp (hC4M hlfC),
                  fun hfalse => absurd hfalse (by decide)⟩
              · right; right; left; refine ⟨toGeneric (lowerFlow q_C), hlfC, fun m hm => ?_, fun γ hγ hC4M =>
                  K1_13_6_1.mem_markIdeal.mpr (atJet_lowerFlow_eq_zero_r (K1_13_6_1.mem_markIdeal.mp (hC4M hqC)))⟩
                have h0 := row4_allowed3_of_box hlf_box m hm
                have hc4s2_ge : p_s2.b ≤ c4_s2.1 ∧ p_s2.j ≤ c4_s2.2.1 := by
                  unfold c4_s2 bjhLiftedCap; dsimp only
                  have hJ : p_s2.j ≤ 4 + 133437 * (p_s2.j - 2) := by dsimp only [p_s2]; omega
                  have hB : p_s2.b ≤ max (1 + 133437 * (p_s2.b - 1)) (4 + 133437 * (p_s2.j - 2)) :=
                    (by dsimp only [p_s2]; omega : p_s2.b ≤ 1 + 133437 * (p_s2.b - 1)).trans (le_max_left _ _)
                  exact ⟨hB, hJ⟩
                exact allowed3_mono (hc4s2_ge.1.trans (le_max_right _ _)) (hc4s2_ge.2.trans (le_max_right _ _)) (Nat.zero_le _) h0
          · unfold VanishesTo at hvan; push Not at hvan
            obtain ⟨β, hβ_lt, hβ_not⟩ := hvan
            refine ⟨1, le_rfl, K1_13_6_3_6.length_pos (Ideal.mem_minimalPrimesFinset.mp hC4m).isPrime (Ideal.mem_minimalPrimesFinset.mp hC4m).le,
              Or.inr ⟨rfl, by omega, hasseDeriv β (toGeneric Q_W), hβ_not, ?_, fun γ hγ hC4M => ?_⟩⟩
            · have hhd : toGeneric (hasseDeriv β Q_W) = hasseDeriv β (toGeneric Q_W) := by
                ext u; unfold toGeneric; rw [MvPolynomial.coeff_map, coeff_hasseDeriv,
                  coeff_hasseDeriv, MvPolynomial.coeff_map, map_mul]; congr 1; simp [Finsupp.prod]
              rw [← hhd]
              have hsupp : ∀ m ∈ (hasseDeriv β Q_W).support, m + β ∈ Q_W.support := fun m hm => by
                rw [MvPolynomial.mem_support_iff, coeff_hasseDeriv] at hm
                rw [MvPolynomial.mem_support_iff]; intro h0; exact hm (by rw [h0, mul_zero])
              have hbox : InBox (shape (hasseDeriv β Q_W)) ⟨c_cut.1, c_cut.2.1, (shape Q_W).t⟩ := by
                refine ⟨Finset.sup_le fun m hm => ?_, Finset.sup_le fun m hm => ?_, ?_⟩
                · have h1 := Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s.sum fun _ c => c) (hsupp m hm)
                  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)] at h1
                  exact (Nat.le_add_right _ _).trans (h1.trans hQb)
                · have h1 := Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s.sum fun i c => i.val * c) (hsupp m hm)
                  rw [Finsupp.sum_add_index' (fun _ => Nat.mul_zero _) (fun _ _ _ => Nat.mul_add _ _ _)] at h1
                  exact (Nat.le_add_right _ _).trans (h1.trans hQj)
                · change (hasseDeriv β Q_W).degreeOf 3 ≤ Q_W.degreeOf 3
                  rw [MvPolynomial.degreeOf_eq_sup, MvPolynomial.degreeOf_eq_sup]
                  exact Finset.sup_le fun m hm =>
                    (by simp : m 3 ≤ (m + β) 3).trans (Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s 3) (hsupp m hm))
              intro m hm; rw [← hc_eq]; exact row4_allowed3_of_box hbox m hm
            · have hWM : W ≤ markIdeal (extend (s γ)) := (le_sup_left.trans (Ideal.mem_minimalPrimesFinset.mp hC4m).le).trans hC4M
              have hhd : toGeneric (hasseDeriv β Q_W) = hasseDeriv β (toGeneric Q_W) := by
                ext u; unfold toGeneric; rw [MvPolynomial.coeff_map, coeff_hasseDeriv,
                  coeff_hasseDeriv, MvPolynomial.coeff_map, map_mul]; congr 1; simp [Finsupp.prod]
              rw [← hhd]; apply K1_13_6_1.mem_markIdeal.mpr
              apply atJet_eq_zero_of_orderAt_5d (r := l_cut - multiOrder β) _ (Nat.sub_pos_of_lt hβ_lt)
              intro m hm
              have hcomm : K1_13.shiftJet (hasseDeriv β Q_W) (extend (s γ)) = hasseDeriv β (K1_13.shiftJet Q_W (extend (s γ))) :=
                shiftPoly_hasseDeriv (K1_13.jet (extend (s γ))) β Q_W
              rw [hcomm, MvPolynomial.mem_support_iff, coeff_hasseDeriv] at hm
              have hmb : m + β ∈ (K1_13.shiftJet Q_W (extend (s γ))).support :=
                MvPolynomial.mem_support_iff.mpr fun h0 => hm (by rw [h0, mul_zero])
              have hord := hQord γ hγ hWM (m + β) hmb
              unfold multiOrder at hord ⊢
              rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)] at hord; omega)
    unfold pureSingCost bvpTerm; dsimp only; rw [hflag, ite_eq_right Bool.false_ne_true]
    simp only [↓reduceIte, errors6977, incidenceGap6977] at hb ⊢
    rw [show 13824 * multW * l_cut = 13824 * (multW * l_cut) by ring]
    exact hb

/-- **Mode-2 Kept-Surface Split (`rung_mode2_split_77`):**
    Runs Mode 2 on `T_in` WITHOUT requiring `¬ IsKeptSurface B_out ZP` (`B_out.shift = 1, c_out = (32160, 13920, 0)`),
    charging the EXACT SAME `rungZeroAncLeafCost b1 j1 t1 2 bk_in M we c_out 2` budget (`0` extra cost!)
    and returning `Γ_keep ⊆ Γ_F` where EVERY `γ ∈ Γ_keep` lies on a `W ∈ T_in` with `IsKeptSurface B_out W`,
    `toGeneric Q_230 ∈ W`, and a regular-invariant-noncontinued witness `g : Row 4` (`InBox ⟨b1, j1, t1⟩`)! -/
theorem rung_mode2_split_77 {w_msg : I → K} {Γ Γ_F : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w_msg Γ s) (hsub : Γ_F ⊆ Γ)
    (B_in B_out : Bank4Data Γ s) (bk_in : ℕ)
    (hBin_b : B_in.box.b = (bankCap bk_in).1) (hBin_j : B_in.box.j = (bankCap bk_in).2.1)
    (hBin_ch : B_in.box.j ≤ B_in.box.b) (hBin_pos : 1 ≤ B_in.box.b ∧ 1 ≤ B_in.box.j)
    (hBin_cap : B_in.box.b ≤ 35000 ∧ B_in.box.j ≤ 15000)
    (hBin_sym_pos : 0 < B_in.symCount)
    (hBin_need_lt : B_in.layerNeed - B_in.shift * B_in.symCount ≤ 400 * B_in.symCount)
    {c_out : BJHCap} (hBout_b : B_out.box.b = c_out.1) (hBout_j : B_out.box.j = c_out.2.1)
    (hch_out : Chamber3 c_out) (hc_out_t0 : c_out.2.2 = 0)
    (hc_out_lo : 2300 ≤ c_out.1 ∧ 400 ≤ c_out.2.1)
    (hc_out_b : c_out.1 ≤ 35000) (hc_out_j : c_out.2.1 ≤ 15000) (hBout_sh : B_out.shift = 1)
    {Q_230 : Row 4} (hQ230_box : InBox (shape Q_230) ⟨308, 129, 43⟩)
    (regOnly : Bool)
    (BadPairs : Finset (Row 4 × Row 4))
    (hBad : ∀ pq ∈ BadPairs, ∃ b_a j_a t_a : ℕ,
      Irreducible pq.1 ∧ InBox (shape pq.1) ⟨b_a, j_a, t_a⟩ ∧ 1 ≤ (shape pq.1).t ∧
      t_a < K1.p ∧ j_a < K1.p ∧ ¬ (j_a = 3 ∧ t_a = 1) ∧ ¬ pq.1 ∣ pq.2 ∧
      K1_13.TrueWeightLE pq.1 2000000000 ∧ K1_13.TrueWeightLE pq.2 5000000000)
    (hnot_g2 : ∀ γ ∈ Γ_F, γ ∉ GlobalDim2Cont Γ s BadPairs)
    {F : Row 4} (hF : Irreducible F) (hF_gen : Irreducible (toGen F)) (hF_ndvd230 : ¬ F ∣ Q_230)
    (hQ230_on : if regOnly then (F, separant F) ∈ BadPairs ∧ K1_13.TrueWeightLE (separant F) 2000000000 ∧
        ∀ γ ∈ Γ, atJet (separant F) (extend (s γ)) ≠ 0 → atJet Q_230 (extend (s γ)) = 0
      else ∀ γ ∈ Γ, atJet Q_230 (extend (s γ)) = 0)
    {b0 b1 j0 j1 t0 t1 : ℕ}
    (hF_box : InBox (shape F) ⟨b1, j1, t1⟩) (hF_lo : b0 ≤ (shape F).b ∧ j0 ≤ (shape F).j ∧ t0 ≤ (shape F).t)
    (ht1 : 1 ≤ (shape F).t)
    (hb1 : 1 ≤ b1) (hj3 : 3 ≤ j1) (ht1_ge : 1 ≤ t1) (h3t : 3 * t1 ≤ j1)
    (hb_cap : b1 ≤ 1143) (hj_cap : j1 ≤ 163)
    (T_in : Finset (Ideal GeoJets))
    (hT_in : ∀ ZP ∈ T_in, ZP.IsPrime ∧ ZP.height = 2 ∧ IsKeptSurface B_in ZP ∧
      (toGeneric Q_230 ∈ ZP → ∀ g : Row 4, toGeneric g ∈ ZP → toGeneric (separant g) ∉ ZP → Invariant g ZP →
        ∃ pq ∈ BadPairs, intersectionIdeal pq.1 pq.2 ≤ ZP ∧
          (K1_13.TrueWeightLE pq.2 2000000000 ∨ toGen pq.2 ∈ (ZP.comap genToGeo) ^ 3)))
    (hcov : ∀ γ ∈ Γ_F, ∃ ZP ∈ T_in, toGeneric F ∈ ZP ∧ ZP ≤ markIdeal (extend (s γ)))
    {M we : ℕ} (hM : 1 ≤ M) (hwe : 1 ≤ we)
    (hchk : checkFactorFailBox4Weff B_in.box.b B_in.box.j B_in.box.t b0 j0 t0 B_in.symCount
      (B_in.layerNeed - B_in.shift * B_in.symCount) M we = true) :
    ∃ (Γ_keep : Finset K) (S_keep : Finset (Ideal GeoJets)) (gOf : Ideal GeoJets → Row 4),
      Γ_keep ⊆ Γ_F ∧ S_keep ⊆ T_in ∧
      (Γ_F \ Γ_keep).card ≤ rungZeroAncLeafCost b1 j1 t1 2 bk_in M we c_out (B_out.shift + 1) ∧
      (∀ W ∈ S_keep, toGeneric F ∈ W ∧ IsKeptSurface B_out W ∧
        (∃ Q_d : Row 4, ¬ F ∣ Q_d ∧ (shape F).b * (shape Q_d).b < K1.p ∧ (intersectionIdeal F Q_d).IsMinimalPrime W) ∧
        InBox (shape (gOf W)) ⟨b1, j1, t1⟩ ∧ toGeneric (gOf W) ∈ W ∧ toGeneric (separant (gOf W)) ∉ W ∧
        Invariant (gOf W) W ∧ toGeneric (K1_13_6.membershipTest (gOf W)) ∉ W) ∧
      ∀ γ ∈ Γ_keep, ∃ W ∈ S_keep, W ≤ markIdeal (extend (s γ)) ∧
        atJet (separant (gOf W)) (extend (s γ)) ≠ 0 ∧
        ∀ C : K1_13_6_3.JetIdeal,
          (divisorIdeal W (K1_13_6.membershipTest (gOf W))).IsMinimalPrime C → Invariant (gOf W) C → ¬ C ≤ markIdeal (extend (s γ)) := by
  classical
  have hK1p_big : 2000000000 < K1.p := by decide
  have hj_lt : j1 < K1.p := by omega
  have ht_lt : t1 < K1.p := by omega
  have hprod_lt_sep : (shape F).b * (shape (separant F)).b < K1.p := by
    have h1 : (shape F).b ≤ 1143 := hF_box.1.trans hb_cap
    have h2 : (shape (separant F)).b ≤ 1143 := by have hs := (shape_separant_le hF_box).1; dsimp only at hs; omega
    exact lt_of_le_of_lt (Nat.mul_le_mul h1 h2) (by decide)
  have hproper_sep : ¬ F ∣ separant F := not_dvd_separant_of_irred hF ht1 (lt_of_le_of_lt hF_box.2.2 ht_lt)
  have hF_on : ∀ γ ∈ Γ_F, atJet F (extend (s γ)) = 0 := fun γ hγ => by
    obtain ⟨ZP, _, hFZ, hZle⟩ := hcov γ hγ; exact K1_13_6_1.mem_markIdeal.mp (hZle hFZ)
  have hwe_le : we ≤ 400 := by
    have h1 := mul_pred_lt_of_checkFactorFailBox4Weff hchk
    have h2 : (we - 1) * B_in.symCount < 400 * B_in.symCount := lt_of_lt_of_le h1 hBin_need_lt
    have h3 : we - 1 < 400 := (Nat.mul_lt_mul_right hBin_sym_pos).mp h2
    omega
  have hF_sh4 : b0 ≤ (shape4 (toGen F)).b ∧ j0 ≤ (shape4 (toGen F)).j ∧ t0 ≤ (shape4 (toGen F)).t := by
    rw [Koala6978.Jet4.Subcase2b.shape4_toGen F]; exact hF_lo
  obtain ⟨r, k, Q_in, hr, _, hQ0, hQbox, hF_not_Q_gen, hF_not_Q, _, _, _, hQ_kept⟩ :=
    exists_bank_cut_Weff B_in F hF_gen hM hwe hF_sh4.1 hF_sh4.2.1 hF_sh4.2.2 hchk
  let ordF (ZP : Ideal GeoJets) : ℕ := if h : ZP.IsPrime then @orderAtPrime ZP h (toGeneric F) else 0
  have hordF_eq (ZP : Ideal GeoJets) (hZp : ZP.IsPrime) : ordF ZP = @orderAtPrime ZP hZp (toGeneric F) :=
    dite_eq_left hZp
  have hsep_ne0 : separant F ≠ 0 := separant_ne_zero_of_t_pos ht1 (lt_of_le_of_lt hF_box.2.2 ht_lt)
  let S_hi := T_in.filter fun ZP => toGeneric F ∈ ZP ∧ M + 1 ≤ ordF ZP
  have hS_hi_sub : S_hi ⊆ (intersectionIdeal F (separant F)).minimalPrimesFinset := fun ZP hZP => by
    have hZf := Finset.mem_filter.mp hZP
    have hTi := hT_in ZP hZf.1
    have _ : ZP.IsPrime := hTi.1
    have hord_hi : M + 1 ≤ orderAtPrime ZP (toGeneric F) := by have h := hZf.2.2; rwa [hordF_eq ZP hTi.1] at h
    have hsep_ord : M ≤ orderAtPrime ZP (toGeneric (separant F)) := by
      have h2 : MvPolynomial.pderiv (3 : Fin 4) (toGeneric F) = toGeneric (separant F) := by
        unfold toGeneric separant; ext m
        rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_map, MvPolynomial.coeff_map, MvPolynomial.coeff_pderiv]; simp
      have h1 := orderAtPrime_pderiv_ge ZP (3 : Fin 4) (K1_13_6_3_6.toGeneric_ne_zero hF.ne_zero)
        (by rw [h2]; exact K1_13_6_3_6.toGeneric_ne_zero hsep_ne0)
      rw [h2] at h1; omega
    have hsepZ : toGeneric (separant F) ∈ ZP :=
      (Koala6978.Jet4.Descent.orderAtPrime_ge_one_iff ZP (K1_13_6_3_6.toGeneric_ne_zero hsep_ne0)).mp (by omega)
    exact Ideal.mem_minimalPrimesFinset.mpr
      (isMinimalPrime_intersection_of_height_two hF hproper_sep hTi.1 hTi.2.1 hZf.2.1 hsepZ)
  let HasK (ZP : Ideal GeoJets) : Prop :=
    ∃ k, 1 ≤ k ∧ k < (shape F).t ∧ toGeneric (separant^[k] F) ∈ ZP ∧ toGeneric (separant (separant^[k] F)) ∉ ZP
  let kHi (ZP : Ideal GeoJets) : ℕ := if h : HasK ZP then Classical.choose h else 0
  let IsHiCut (ZP : Ideal GeoJets) (γ : K) : Prop :=
    ¬ IsKeptSurface B_out ZP ∨ (regOnly = false ∧ toGeneric Q_230 ∉ ZP) ∨
    (HasK ZP ∧ atJet (separant (separant^[kHi ZP] F)) (extend (s γ)) = 0)
  let Γ_hi_cut := Γ_F.filter fun γ => ∃ ZP ∈ S_hi, ZP ≤ markIdeal (extend (s γ)) ∧ IsHiCut ZP γ
  let Γ_rest := Γ_F \ Γ_hi_cut
  let Γ_W_hi (ZP : Ideal GeoJets) : Finset K := Γ_hi_cut.filter fun γ => IsHiCut ZP γ
  have hΓ_hi_card : Γ_hi_cut.card ≤
      pureSingCost b1 j1 t1 (max (max b1 j1) (max (j1 + 1) 5), max j1 4, 0) c_out (B_out.shift + 1) (M * (M + 1)) := by
    refine pure_sing_bound_77_sub hm ((Finset.filter_subset _ _).trans hsub) hF hF_box ht1 hj_lt
      hb1 hj3 ht1_ge h3t (fun γ hγ => hF_on γ (Finset.mem_filter.mp hγ).1)
      (fun γ hγ => by
        obtain ⟨ZP, hZhi, hZle, _⟩ := (Finset.mem_filter.mp hγ).2
        exact K1_13_6_1.mem_markIdeal.mp (hZle ((Ideal.mem_minimalPrimesFinset.mp (hS_hi_sub hZhi)).le
          (Ideal.subset_span (Or.inr (Set.mem_singleton _))))))
      hch_out hc_out_t0 (by omega) (Nat.mul_pos hM (by omega))
      S_hi hS_hi_sub Γ_W_hi (fun _ _ => Finset.filter_subset _ _)
      (fun γ hγ => by
        obtain ⟨ZP, hZhi, hZle, hcut⟩ := (Finset.mem_filter.mp hγ).2
        exact ⟨ZP, hZhi, Finset.mem_filter.mpr ⟨hγ, hcut⟩, hZle⟩)
      (fun ZP hZin hWhit => by
        have hZf := Finset.mem_filter.mp hZin
        have hTi := hT_in ZP hZf.1
        have _ : ZP.IsPrime := hTi.1
        have hWm := Ideal.mem_minimalPrimesFinset.mp (hS_hi_sub hZin)
        have hord_hi : M + 1 ≤ orderAtPrime ZP (toGeneric F) := by have h := hZf.2.2; rwa [hordF_eq ZP hTi.1] at h
        have hsep_ord : M ≤ orderAtPrime ZP (toGeneric (separant F)) := by
          have h2 : MvPolynomial.pderiv (3 : Fin 4) (toGeneric F) = toGeneric (separant F) := by
            unfold toGeneric separant; ext m
            rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_map, MvPolynomial.coeff_map, MvPolynomial.coeff_pderiv]; simp
          have h1 := orderAtPrime_pderiv_ge ZP (3 : Fin 4) (K1_13_6_3_6.toGeneric_ne_zero hF.ne_zero)
            (by rw [h2]; exact K1_13_6_3_6.toGeneric_ne_zero hsep_ne0)
          rw [h2] at h1; omega
        have hcl : ((M * (M + 1) : ℕ) : ℕ∞) ≤ cycleLength (intersectionIdeal F (separant F)) ZP hWm.isPrime := by
          have hmul := cycleLength_ge_mul_orderAtPrime ZP hWm.isPrime hTi.2.1 F (separant F)
            (K1_13_6_3_6.toGeneric_ne_zero hF.ne_zero) (K1_13_6_3_6.toGeneric_ne_zero hsep_ne0)
          have hle : M * (M + 1) ≤ orderAtPrime ZP (toGeneric F) * orderAtPrime ZP (toGeneric (separant F)) := by
            calc M * (M + 1) = (M + 1) * M := Nat.mul_comm _ _
              _ ≤ _ := Nat.mul_le_mul hord_hi hsep_ord
          exact (ENat.natCast_le_natCast.mpr hle).trans hmul
        refine ⟨hcl, ?_⟩
        by_cases hnk : ¬ IsKeptSurface B_out ZP
        · obtain ⟨_, Q_Z, hQb, hQnot, hQord⟩ :=
            exists_surface_cut_of_pair B_out hF ht1 hproper_sep hprod_lt_sep hWm hnk
          exact ⟨Q_Z, hBout_b ▸ hQb.1, hBout_j ▸ hQb.2.1, hQnot,
            fun γ hγ _ => hQord γ (hsub (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).1)⟩
        · by_cases h230 : regOnly = false ∧ toGeneric Q_230 ∉ ZP
          · have hsq := shape_sq_le_rung hQ230_box
            have hQall : ∀ γ ∈ Γ, atJet Q_230 (extend (s γ)) = 0 := by
              have h := hQ230_on; simp only [h230.1, Bool.false_eq_true, ↓reduceIte] at h; exact h
            refine ⟨Q_230 ^ 2, hsq.1.trans (by omega), hsq.2.trans (by omega),
              fun hm => h230.2 (hTi.1.mem_of_pow_mem 2 (by unfold toGeneric at hm; rwa [map_pow] at hm)),
              fun γ hγ _ => ?_⟩
            rw [hBout_sh, sq]
            exact Koala6978.Jet4.Subcase2bCase2a.orderAt_mul_row
              (orderAt_one_of_atJet_zero (hQall γ (hsub (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).1)))
              (orderAt_one_of_atJet_zero (hQall γ (hsub (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).1)))
          · push Not at hnk
            obtain ⟨γ₀, hγ₀, _⟩ := hWhit
            have hcut₀ : HasK ZP ∧ atJet (separant (separant^[kHi ZP] F)) (extend (s γ₀)) = 0 := by
              rcases (Finset.mem_filter.mp hγ₀).2 with h1 | h2 | h3
              · exact absurd hnk h1
              · exact absurd h2 h230
              · exact h3
            have hk_spec := Classical.choose_spec hcut₀.1
            have hkeq : kHi ZP = Classical.choose hcut₀.1 := dite_eq_left hcut₀.1
            have hsh_k := shape_separant_le (shape_iter_separant_le hF_box (kHi ZP))
            have hsq := shape_sq_le_rung hsh_k
            have hnot_k : toGeneric (separant (separant^[kHi ZP] F)) ∉ ZP := by rw [hkeq]; exact hk_spec.2.2.2
            refine ⟨(separant (separant^[kHi ZP] F)) ^ 2, hsq.1.trans (by omega), hsq.2.trans (by omega),
              fun hm => hnot_k (hTi.1.mem_of_pow_mem 2 (by unfold toGeneric at hm; rwa [map_pow] at hm)),
              fun γ hγ _ => ?_⟩
            have hsep0 : atJet (separant (separant^[kHi ZP] F)) (extend (s γ)) = 0 := by
              rcases (Finset.mem_filter.mp hγ).2 with h1 | h2 | h3
              · exact absurd hnk h1
              · exact absurd h2 h230
              · exact h3.2
            rw [hBout_sh, sq]
            exact Koala6978.Jet4.Subcase2bCase2a.orderAt_mul_row
              (orderAt_one_of_atJet_zero hsep0) (orderAt_one_of_atJet_zero hsep0))
  -- Now run `rung_enx_mode_core_77` on `Γ_rest` with `S_lo` AND `S_hi_rem`!
  let S_lo := T_in.filter fun ZP => toGeneric F ∈ ZP ∧ ordF ZP ≤ M
  let S_hi_rem := S_hi.filter fun ZP => IsKeptSurface B_out ZP ∧ (regOnly = true ∨ toGeneric Q_230 ∈ ZP)
  have hS_lo_sub : S_lo ⊆ (intersectionIdeal F Q_in).minimalPrimesFinset := fun ZP hZP => by
    have hZf := Finset.mem_filter.mp hZP
    have hTi := hT_in ZP hZf.1
    have _ : ZP.IsPrime := hTi.1
    have hord_le : orderAtPrime ZP (toGeneric F) ≤ M := by have h := hZf.2.2; rwa [hordF_eq ZP hTi.1] at h
    have hord1 : 1 ≤ orderAtPrime ZP (toGeneric F) :=
      (Koala6978.Jet4.Descent.orderAtPrime_ge_one_iff ZP (K1_13_6_3_6.toGeneric_ne_zero hF.ne_zero)).mpr hZf.2.1
    have hQ_inZ := (hQ_kept ZP hTi.2.1 hTi.2.2.1 hord1 hord_le).1
    exact Ideal.mem_minimalPrimesFinset.mpr
      (isMinimalPrime_intersection_of_height_two hF hF_not_Q hTi.1 hTi.2.1 hZf.2.1 hQ_inZ)
  have hS_hi_rem_sub : S_hi_rem ⊆ (intersectionIdeal F (separant F)).minimalPrimesFinset :=
    (Finset.filter_subset _ _).trans hS_hi_sub
  obtain ⟨Γ_keep, S_keep, gOf, hkeep_sub, hSsub, hrest_card, hSsp, hkeep_spec⟩ := rung_enx_mode_core_77 (Γ_lo := Γ_rest)
    (c_out := c_out) hm
    (Finset.sdiff_subset.trans hsub) B_out
    hBout_b hBout_j hch_out hc_out_t0 ⟨by omega, by omega⟩ hc_out_b hc_out_j (by omega)
    hQ230_box regOnly BadPairs hBad (fun γ hγ => hnot_g2 γ (Finset.mem_sdiff.mp hγ).1)
    hF hF_ndvd230 (by
      cases hr : regOnly
      · simp only [hr, Bool.false_eq_true, ↓reduceIte] at hQ230_on ⊢
        exact fun γ hγ => hQ230_on γ (hsub (Finset.mem_sdiff.mp hγ).1)
      · simp only [hr, ↓reduceIte] at hQ230_on ⊢
        exact ⟨hQ230_on.1, hQ230_on.2.1, fun γ hγ hs => hQ230_on.2.2 γ (hsub (Finset.mem_sdiff.mp hγ).1) hs⟩)
    hF_box ht1 hb1 hj3 ht1_ge h3t hb_cap hj_cap
    hF_not_Q hBin_pos hBin_ch hQbox hBin_cap.1 hBin_cap.2 hwe hwe_le true (fun h => absurd h (by decide))
    false S_lo hS_lo_sub S_hi_rem hS_hi_rem_sub
    (fun W hW => by
      have hWf := Finset.mem_filter.mp hW
      have hWhi := Finset.mem_filter.mp hWf.1
      have hWm_sep := Ideal.mem_minimalPrimesFinset.mp (hS_hi_rem_sub hW)
      refine ⟨hWf.2.1, ?_, ?_⟩
      · rcases hWf.2.2 with hr | hq
        · have hbp : (F, separant F) ∈ BadPairs := by have h := hQ230_on; simp only [hr, ↓reduceIte] at h; exact h.1
          exact Or.inr ⟨hr, hbp, hWm_sep.le (Ideal.subset_span (Or.inr (Set.mem_singleton _)))⟩
        · exact Or.inl hq
      · intro g hg hsep hinv
        rcases hWf.2.2 with hr | hq
        · have h := hQ230_on; simp only [hr, ↓reduceIte] at h
          exact ⟨(F, separant F), h.1, hWm_sep.le, Or.inl h.2.1⟩
        · exact (hT_in W hWhi.1).2.2.2 hq g hg hsep hinv)
    (fun γ hγ => by
      have hγf := Finset.mem_sdiff.mp hγ
      obtain ⟨ZP, hZin, hFZ, hZle⟩ := hcov γ hγf.1
      by_cases hord_le : ordF ZP ≤ M
      · exact Or.inl ⟨ZP, Finset.mem_filter.mpr ⟨hZin, hFZ, hord_le⟩, hZle⟩
      · have hZhi : ZP ∈ S_hi := Finset.mem_filter.mpr ⟨hZin, hFZ, by omega⟩
        have hncut : ¬ IsHiCut ZP γ := fun hc =>
          hγf.2 (Finset.mem_filter.mpr ⟨hγf.1, ZP, hZhi, hZle, hc⟩)
        have hkeep : IsKeptSurface B_out ZP := by_contra fun h => hncut (Or.inl h)
        have h230 : regOnly = true ∨ toGeneric Q_230 ∈ ZP := by
          cases hr : regOnly
          · right; by_contra h; exact hncut (Or.inr (Or.inl ⟨hr, h⟩))
          · left; rfl
        refine Or.inr ⟨ZP, Finset.mem_filter.mpr ⟨hZhi, hkeep, h230⟩, hZle, fun hk h0 => ?_⟩
        apply hncut; right; right
        have hkeq : kHi ZP = Classical.choose hk := dite_eq_left hk
        exact ⟨hk, hkeq ▸ h0⟩)
    (fun h => absurd h (by decide))
    (fun ZP hZin => by
      have hZf := Finset.mem_filter.mp hZin
      have hTi := hT_in ZP hZf.1
      have _ : ZP.IsPrime := hTi.1
      have hord_le : orderAtPrime ZP (toGeneric F) ≤ M := by have h := hZf.2.2; rwa [hordF_eq ZP hTi.1] at h
      have hord1 : 1 ≤ orderAtPrime ZP (toGeneric F) :=
        (Koala6978.Jet4.Descent.orderAtPrime_ge_one_iff ZP (K1_13_6_3_6.toGeneric_ne_zero hF.ne_zero)).mpr hZf.2.1
      have hwe_le' := (hQ_kept ZP hTi.2.1 hTi.2.2.1 hord1 hord_le).2
      have hmul := cycleLength_ge_mul_orderAtPrime ZP (Ideal.mem_minimalPrimesFinset.mp (hS_lo_sub hZin)).isPrime
        hTi.2.1 F Q_in (K1_13_6_3_6.toGeneric_ne_zero hF.ne_zero) (K1_13_6_3_6.toGeneric_ne_zero hQ0)
      exact ⟨(ENat.natCast_le_natCast.mpr hwe_le').trans hmul, hTi.2.2.2⟩)
  have hcbk_eq : (B_in.box.b, B_in.box.j, 0) = bankCap bk_in := by
    rcases hbc : bankCap bk_in with ⟨a, b, c⟩
    have hc0 : c = 0 := by
      have : (bankCap bk_in).2.2 = 0 := by unfold bankCap; split_ifs <;> rfl
      rw [hbc] at this; exact this
    rw [hBin_b, hBin_j, hbc, hc0]
  rw [hcbk_eq] at hrest_card
  simp only [Bool.false_eq_true, ↓reduceIte] at hrest_card
  refine ⟨Γ_keep, S_keep, gOf, hkeep_sub.trans Finset.sdiff_subset, ?_, ?_, ?_, hkeep_spec⟩
  · intro W hW
    rcases Finset.mem_union.mp (hSsub hW) with hWlo | hWhi
    · exact (Finset.mem_filter.mp hWlo).1
    · exact (Finset.mem_filter.mp (Finset.mem_filter.mp hWhi).1).1
  · have hcov_bad : Γ_F \ Γ_keep ⊆ (Γ_rest \ Γ_keep) ∪ Γ_hi_cut := fun γ hγ => by
      have hγf := Finset.mem_sdiff.mp hγ
      by_cases hh : γ ∈ Γ_hi_cut
      · exact Finset.mem_union_right _ hh
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hγf.1, hh⟩, hγf.2⟩)
    have hsplit := (Finset.card_le_card hcov_bad).trans (Finset.card_union_le _ _)
    unfold rungZeroAncLeafCost; dsimp only
    simp only [show (2 == 0) = false by decide, show (2 == 3) = false by decide,
      show (2 == 1) = false by decide, Bool.false_eq_true, ↓reduceIte]
    omega
  · intro W hW
    obtain ⟨hWk, _, hg_box, hgW, hsepgW, hinvg, hmtg⟩ := hSsp W hW
    rcases Finset.mem_union.mp (hSsub hW) with hWlo | hWhi
    · have hWf := Finset.mem_filter.mp hWlo
      have hprod_in : (shape F).b * (shape Q_in).b < K1.p :=
        (Nat.mul_le_mul (hF_box.1.trans hb_cap) (hQbox.1.trans hBin_cap.1)).trans_lt (by decide)
      exact ⟨hWf.2.1, hWk, ⟨Q_in, hF_not_Q, hprod_in, Ideal.mem_minimalPrimesFinset.mp (hS_lo_sub hWlo)⟩,
        hg_box, hgW, hsepgW, hinvg, hmtg⟩
    · have hWf := Finset.mem_filter.mp (Finset.mem_filter.mp hWhi).1
      exact ⟨hWf.2.1, hWk, ⟨separant F, hproper_sep, hprod_lt_sep, Ideal.mem_minimalPrimesFinset.mp (hS_hi_rem_sub hWhi)⟩,
        hg_box, hgW, hsepgW, hinvg, hmtg⟩

/-- **Pure Non-Main Kept-Surface Split (`rung_nonmain_keep_split_77`):**
    For the 7 tiny `mode = 0` boxes (`b1 ≤ 73, j1 ≤ 13, t1 ≤ 4`) on `T_24K1` (`B_in = B_out = B_24K1, M = 1, we = 337`),
    splits `Γ_F` (marks on `T_24K1`) into `Γ_keep` (regular-invariant-noncontinued with `Q_230 ∈ W`) and `Γ_F \ Γ_keep`
    with ZERO `enx + z_out` cost (`skipMain = true`) and tiny `pureSingCost(..., c230, 1, 2)` on `S_hi`! -/
theorem rung_nonmain_keep_split_77 {w_msg : I → K} {Γ Γ_F : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w_msg Γ s) (hsub : Γ_F ⊆ Γ)
    (B_24K1 : Bank4Data Γ s)
    (hB_b : B_24K1.box.b = 32160) (hB_j : B_24K1.box.j = 13920) (hB_sh : B_24K1.shift = 1)
    (hB_sym_pos : 0 < B_24K1.symCount)
    (hB_need_lt : B_24K1.layerNeed - B_24K1.shift * B_24K1.symCount ≤ 400 * B_24K1.symCount)
    {Q_230 : Row 4} (hQ230_box : InBox (shape Q_230) ⟨308, 129, 43⟩)
    (hQ230_on : ∀ γ ∈ Γ, atJet Q_230 (extend (s γ)) = 0)
    (BadPairs : Finset (Row 4 × Row 4))
    (hBad : ∀ pq ∈ BadPairs, ∃ b_a j_a t_a : ℕ,
      Irreducible pq.1 ∧ InBox (shape pq.1) ⟨b_a, j_a, t_a⟩ ∧ 1 ≤ (shape pq.1).t ∧
      t_a < K1.p ∧ j_a < K1.p ∧ ¬ (j_a = 3 ∧ t_a = 1) ∧ ¬ pq.1 ∣ pq.2 ∧
      K1_13.TrueWeightLE pq.1 2000000000 ∧ K1_13.TrueWeightLE pq.2 2000000000)
    (hnot_g2 : ∀ γ ∈ Γ_F, γ ∉ GlobalDim2Cont Γ s BadPairs)
    {F : Row 4} (hF : Irreducible F) (hF_gen : Irreducible (toGen F)) (hF_ndvd230 : ¬ F ∣ Q_230)
    {b0 b1 j0 j1 t0 t1 : ℕ}
    (hF_box : InBox (shape F) ⟨b1, j1, t1⟩) (hF_lo : b0 ≤ (shape F).b ∧ j0 ≤ (shape F).j ∧ t0 ≤ (shape F).t)
    (ht1 : 1 ≤ (shape F).t)
    (hb1 : 1 ≤ b1) (hj3 : 3 ≤ j1) (ht1_ge : 1 ≤ t1) (h3t : 3 * t1 ≤ j1)
    (hb_cap : b1 ≤ 308) (hj_cap : j1 ≤ 129)
    (T_24K1 : Finset (Ideal GeoJets))
    (hT_in : ∀ ZP ∈ T_24K1, ZP.IsPrime ∧ ZP.height = 2 ∧ IsKeptSurface B_24K1 ZP ∧
      (toGeneric Q_230 ∈ ZP → ∀ g : Row 4, toGeneric g ∈ ZP → toGeneric (separant g) ∉ ZP → Invariant g ZP →
        ∃ pq ∈ BadPairs, intersectionIdeal pq.1 pq.2 ≤ ZP))
    (hcov : ∀ γ ∈ Γ_F, ∃ ZP ∈ T_24K1, toGeneric F ∈ ZP ∧ ZP ≤ markIdeal (extend (s γ)))
    {we : ℕ} (hwe : 1 ≤ we)
    (hchk : checkFactorFailBox4Weff B_24K1.box.b B_24K1.box.j B_24K1.box.t b0 j0 t0 B_24K1.symCount
      (B_24K1.layerNeed - B_24K1.shift * B_24K1.symCount) 1 we = true) :
    let pb := max b1 j1; let bf := max pb (max (j1 + 1) 5); let jf := max j1 4
    let c0 : BJHCap := (bf, jf, 0)
    let c1 : BJHCap := (32160, 13920, 0)
    let c0_sep : BJHCap := (max (pb - 1) (max (j1 - 3) 4), max (j1 - 3) 4, 0)
    let c2 : BJHCap := (max bf (jf + 1), jf + 1, 1)
    let c2_s : BJHCap := (max bf (jf + 2), jf + 2, 1)
    let c3p : BJHCap := (max (bf - 1) 4, max (jf - 2) 4, 0)
    let c230 : BJHCap := (308, 129, 0)
    let c4b : BJHCap := bjhLiftedCap ⟨pb, j1, t1⟩ 133437
    let c4_s2 : BJHCap := bjhLiftedCap ⟨max pb (j1 + 1), j1 + 1, 1⟩ 133437
    let c4_u : BJHCap := (max c4b.1 c4_s2.1, max c4b.2.1 c4_s2.2.1, max c4b.2.2 c4_s2.2.2)
    ∃ Γ_keep : Finset K, Γ_keep ⊆ Γ_F ∧
      (Γ_F \ Γ_keep).card ≤
        (bvpTerm c0 c230 c2 c230 c4b 1 + bvpTerm c0 c230 c2 c3p c4b 1) +
        (bvpTerm c0 c1 c2 c230 c4b we + cdivNat (bjhMixFast c0 c1 c2 c230 c230) (13824 * we)) +
        (2 * (1 + 2 * 133672 * (bf - 1)) * (bf * 308) + 2 * 133671 * (bf * 308)) +
        (bvpTerm c0 c0_sep c2_s c2_s c4_s2 1 + cdivNat (bjhMixFast c0 c0_sep c2_s c2_s c0) 13824) +
        (bvpTerm c0 c1 c2_s c0_sep c4_u we + cdivNat (bjhMixFast c0 c1 c2_s c0_sep c0) (13824 * we)) +
        singNiKCost b1 j1 t1 c0 +
        (2 * (1 + 2 * 133672 * (bf - 1)) * (bf * bf) + 2 * 133671 * (bf * bf)) +
        bf * bf + b1 + pureSingCost b1 j1 t1 c0 c230 1 2 ∧
      ∀ γ ∈ Γ_keep, ∃ W ∈ T_24K1, toGeneric F ∈ W ∧ IsKeptSurface B_24K1 W ∧ toGeneric Q_230 ∈ W ∧
        W ≤ markIdeal (extend (s γ)) ∧
        ∃ g : Row 4, InBox (shape g) ⟨b1, j1, t1⟩ ∧ toGeneric g ∈ W ∧ toGeneric (separant g) ∉ W ∧
          Invariant g W ∧ toGeneric (K1_13_6.membershipTest g) ∉ W ∧ atJet (separant g) (extend (s γ)) ≠ 0 ∧
          ∀ C : K1_13_6_3.JetIdeal,
            (divisorIdeal W (K1_13_6.membershipTest g)).IsMinimalPrime C → Invariant g C → ¬ C ≤ markIdeal (extend (s γ)) := by
  classical
  dsimp only
  have hK1p_big : 2000000000 < K1.p := by decide
  have hj_lt : j1 < K1.p := by omega
  have ht_lt : t1 < K1.p := by omega
  have hproper_sep : ¬ F ∣ separant F := not_dvd_separant_of_irred hF ht1 (lt_of_le_of_lt hF_box.2.2 ht_lt)
  have hF_on : ∀ γ ∈ Γ_F, atJet F (extend (s γ)) = 0 := fun γ hγ => by
    obtain ⟨ZP, _, hFZ, hZle⟩ := hcov γ hγ; exact K1_13_6_1.mem_markIdeal.mp (hZle hFZ)
  have hwe_le : we ≤ 400 := by
    have h1 := mul_pred_lt_of_checkFactorFailBox4Weff hchk
    have h2 : (we - 1) * B_24K1.symCount < 400 * B_24K1.symCount := lt_of_lt_of_le h1 hB_need_lt
    have h3 : we - 1 < 400 := (Nat.mul_lt_mul_right hB_sym_pos).mp h2
    omega
  have hF_sh4 : b0 ≤ (shape4 (toGen F)).b ∧ j0 ≤ (shape4 (toGen F)).j ∧ t0 ≤ (shape4 (toGen F)).t := by
    rw [Koala6978.Jet4.Subcase2b.shape4_toGen F]; exact hF_lo
  obtain ⟨r, k, Q_in, hr, _, hQ0, hQbox, hF_not_Q_gen, hF_not_Q, _, _, _, hQ_kept⟩ :=
    exists_bank_cut_Weff B_24K1 F hF_gen le_rfl hwe hF_sh4.1 hF_sh4.2.1 hF_sh4.2.2 hchk
  let ordF (ZP : Ideal GeoJets) : ℕ := if h : ZP.IsPrime then @orderAtPrime ZP h (toGeneric F) else 0
  have hordF_eq (ZP : Ideal GeoJets) (hZp : ZP.IsPrime) : ordF ZP = @orderAtPrime ZP hZp (toGeneric F) :=
    dite_eq_left hZp
  have hsep_ne0 : separant F ≠ 0 := separant_ne_zero_of_t_pos ht1 (lt_of_le_of_lt hF_box.2.2 ht_lt)
  let S_hi := T_24K1.filter fun ZP => toGeneric F ∈ ZP ∧ 2 ≤ ordF ZP
  have hS_hi_sub : S_hi ⊆ (intersectionIdeal F (separant F)).minimalPrimesFinset := fun ZP hZP => by
    have hZf := Finset.mem_filter.mp hZP
    have hTi := hT_in ZP hZf.1
    have _ : ZP.IsPrime := hTi.1
    have hord_hi : 2 ≤ orderAtPrime ZP (toGeneric F) := by have h := hZf.2.2; rwa [hordF_eq ZP hTi.1] at h
    have hsep_ord : 1 ≤ orderAtPrime ZP (toGeneric (separant F)) := by
      have h2 : MvPolynomial.pderiv (3 : Fin 4) (toGeneric F) = toGeneric (separant F) := by
        unfold toGeneric separant; ext m
        rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_map, MvPolynomial.coeff_map, MvPolynomial.coeff_pderiv]; simp
      have h1 := orderAtPrime_pderiv_ge ZP (3 : Fin 4) (K1_13_6_3_6.toGeneric_ne_zero hF.ne_zero)
        (by rw [h2]; exact K1_13_6_3_6.toGeneric_ne_zero hsep_ne0)
      rw [h2] at h1; omega
    have hsepZ : toGeneric (separant F) ∈ ZP :=
      (Koala6978.Jet4.Descent.orderAtPrime_ge_one_iff ZP (K1_13_6_3_6.toGeneric_ne_zero hsep_ne0)).mp hsep_ord
    exact Ideal.mem_minimalPrimesFinset.mpr
      (isMinimalPrime_intersection_of_height_two hF hproper_sep hTi.1 hTi.2.1 hZf.2.1 hsepZ)
  let HasK (ZP : Ideal GeoJets) : Prop :=
    ∃ k, 1 ≤ k ∧ k < (shape F).t ∧ toGeneric (separant^[k] F) ∈ ZP ∧ toGeneric (separant (separant^[k] F)) ∉ ZP
  let kHi (ZP : Ideal GeoJets) : ℕ := if h : HasK ZP then Classical.choose h else 0
  let IsHiCut (ZP : Ideal GeoJets) (γ : K) : Prop :=
    toGeneric Q_230 ∉ ZP ∨ (HasK ZP ∧ atJet (separant (separant^[kHi ZP] F)) (extend (s γ)) = 0)
  let Γ_hi_cut := Γ_F.filter fun γ => ∃ ZP ∈ S_hi, ZP ≤ markIdeal (extend (s γ)) ∧ IsHiCut ZP γ
  let Γ_rest := Γ_F \ Γ_hi_cut
  let Γ_W_hi (ZP : Ideal GeoJets) : Finset K := Γ_hi_cut.filter fun γ => IsHiCut ZP γ
  have hΓ_hi_card : Γ_hi_cut.card ≤
      pureSingCost b1 j1 t1 (max (max b1 j1) (max (j1 + 1) 5), max j1 4, 0) (308, 129, 0) 1 2 := by
    refine pure_sing_bound_77_sub hm ((Finset.filter_subset _ _).trans hsub) hF hF_box ht1 hj_lt
      hb1 hj3 ht1_ge h3t (fun γ hγ => hF_on γ (Finset.mem_filter.mp hγ).1)
      (fun γ hγ => by
        obtain ⟨ZP, hZhi, hZle, _⟩ := (Finset.mem_filter.mp hγ).2
        exact K1_13_6_1.mem_markIdeal.mp (hZle ((Ideal.mem_minimalPrimesFinset.mp (hS_hi_sub hZhi)).le
          (Ideal.subset_span (Or.inr (Set.mem_singleton _))))))
      ⟨by decide, by decide⟩ rfl le_rfl (by decide)
      S_hi hS_hi_sub Γ_W_hi (fun _ _ => Finset.filter_subset _ _)
      (fun γ hγ => by
        obtain ⟨ZP, hZhi, hZle, hcut⟩ := (Finset.mem_filter.mp hγ).2
        exact ⟨ZP, hZhi, Finset.mem_filter.mpr ⟨hγ, hcut⟩, hZle⟩)
      (fun ZP hZin hWhit => by
        have hZf := Finset.mem_filter.mp hZin
        have hTi := hT_in ZP hZf.1
        have _ : ZP.IsPrime := hTi.1
        have hWm := Ideal.mem_minimalPrimesFinset.mp (hS_hi_sub hZin)
        have hord_hi : 2 ≤ orderAtPrime ZP (toGeneric F) := by have h := hZf.2.2; rwa [hordF_eq ZP hTi.1] at h
        have hsep_ord : 1 ≤ orderAtPrime ZP (toGeneric (separant F)) := by
          have h2 : MvPolynomial.pderiv (3 : Fin 4) (toGeneric F) = toGeneric (separant F) := by
            unfold toGeneric separant; ext m
            rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_map, MvPolynomial.coeff_map, MvPolynomial.coeff_pderiv]; simp
          have h1 := orderAtPrime_pderiv_ge ZP (3 : Fin 4) (K1_13_6_3_6.toGeneric_ne_zero hF.ne_zero)
            (by rw [h2]; exact K1_13_6_3_6.toGeneric_ne_zero hsep_ne0)
          rw [h2] at h1; omega
        have hcl : ((2 : ℕ) : ℕ∞) ≤ cycleLength (intersectionIdeal F (separant F)) ZP hWm.isPrime := by
          have hmul := cycleLength_ge_mul_orderAtPrime ZP hWm.isPrime hTi.2.1 F (separant F)
            (K1_13_6_3_6.toGeneric_ne_zero hF.ne_zero) (K1_13_6_3_6.toGeneric_ne_zero hsep_ne0)
          exact (ENat.natCast_le_natCast.mpr (by calc 2 = 2 * 1 := rfl
            _ ≤ _ := Nat.mul_le_mul hord_hi hsep_ord)).trans hmul
        refine ⟨hcl, ?_⟩
        by_cases h230 : toGeneric Q_230 ∉ ZP
        · exact ⟨Q_230, hQ230_box.1, hQ230_box.2.1, h230,
            fun γ hγ _ => orderAt_one_of_atJet_zero (hQ230_on γ (hsub (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).1))⟩
        · push Not at h230
          obtain ⟨γ₀, hγ₀, _⟩ := hWhit
          have hcut₀ : HasK ZP ∧ atJet (separant (separant^[kHi ZP] F)) (extend (s γ₀)) = 0 :=
            (Finset.mem_filter.mp hγ₀).2.resolve_left (not_not.mpr h230)
          have hk_spec := Classical.choose_spec hcut₀.1
          have hkeq : kHi ZP = Classical.choose hcut₀.1 := dite_eq_left hcut₀.1
          have hsh_k := shape_separant_le (shape_iter_separant_le hF_box (kHi ZP))
          have hnot_k : toGeneric (separant (separant^[kHi ZP] F)) ∉ ZP := by rw [hkeq]; exact hk_spec.2.2.2
          have hkb : (shape (separant (separant^[kHi ZP] F))).b ≤ 308 := by
            have h1 := hsh_k.1; dsimp only at h1; omega
          have hkj : (shape (separant (separant^[kHi ZP] F))).j ≤ 129 := by
            have h1 := hsh_k.2.1; dsimp only at h1; omega
          refine ⟨separant (separant^[kHi ZP] F), hkb, hkj,
            hnot_k, fun γ hγ _ =>
              orderAt_one_of_atJet_zero ((Finset.mem_filter.mp hγ).2.resolve_left (not_not.mpr h230)).2⟩)
  let S_lo := T_24K1.filter fun ZP => toGeneric F ∈ ZP ∧ ordF ZP ≤ 1
  let S_hi_rem := S_hi.filter fun ZP => toGeneric Q_230 ∈ ZP
  have hS_lo_sub : S_lo ⊆ (intersectionIdeal F Q_in).minimalPrimesFinset := fun ZP hZP => by
    have hZf := Finset.mem_filter.mp hZP
    have hTi := hT_in ZP hZf.1
    have _ : ZP.IsPrime := hTi.1
    have hord_le : orderAtPrime ZP (toGeneric F) ≤ 1 := by have h := hZf.2.2; rwa [hordF_eq ZP hTi.1] at h
    have hord1 : 1 ≤ orderAtPrime ZP (toGeneric F) :=
      (Koala6978.Jet4.Descent.orderAtPrime_ge_one_iff ZP (K1_13_6_3_6.toGeneric_ne_zero hF.ne_zero)).mpr hZf.2.1
    have hQ_inZ := (hQ_kept ZP hTi.2.1 hTi.2.2.1 hord1 hord_le).1
    exact Ideal.mem_minimalPrimesFinset.mpr
      (isMinimalPrime_intersection_of_height_two hF hF_not_Q hTi.1 hTi.2.1 hZf.2.1 hQ_inZ)
  obtain ⟨Γ_keep, S_keep, gOf, hkeep_sub, hSsub, hrest_card, hSsp, hkeep_spec⟩ := rung_enx_mode_core_77 (Γ_lo := Γ_rest)
    (c_out := (32160, 13920, 0)) hm
    (Finset.sdiff_subset.trans hsub) B_24K1
    hB_b hB_j ⟨by decide, by decide⟩ rfl ⟨by decide, by decide⟩ (by decide) (by decide) (by omega)
    hQ230_box false BadPairs
    (fun pq hpq => by
      obtain ⟨b_a, j_a, t_a, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hBad pq hpq
      exact ⟨b_a, j_a, t_a, h1, h2, h3, h4, h5, h6, h7, h8, fun m hm => (h9 m hm).trans (by norm_num)⟩)
    (fun γ hγ => hnot_g2 γ (Finset.mem_sdiff.mp hγ).1)
    hF hF_ndvd230 (fun γ hγ => hQ230_on γ (hsub (Finset.mem_sdiff.mp hγ).1))
    hF_box ht1 hb1 hj3 ht1_ge h3t (by omega) (by omega)
    hF_not_Q ⟨by omega, by omega⟩ (by omega) hQbox (by omega) (by omega) hwe hwe_le true (fun h => absurd h (by decide))
    true S_lo hS_lo_sub S_hi_rem ((Finset.filter_subset _ _).trans hS_hi_sub)
    (fun W hW => by
      have hWf := Finset.mem_filter.mp hW
      have hWhi := Finset.mem_filter.mp hWf.1
      have hTi := hT_in W hWhi.1
      exact ⟨hTi.2.2.1, Or.inl hWf.2, fun g hg hsep hinv => by
        obtain ⟨pq, hpq, hle⟩ := hTi.2.2.2 hWf.2 g hg hsep hinv
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, htw2⟩ := hBad pq hpq
        exact ⟨pq, hpq, hle, Or.inl htw2⟩⟩)
    (fun γ hγ => by
      have hγf := Finset.mem_sdiff.mp hγ
      obtain ⟨ZP, hZin, hFZ, hZle⟩ := hcov γ hγf.1
      by_cases hord_le : ordF ZP ≤ 1
      · exact Or.inl ⟨ZP, Finset.mem_filter.mpr ⟨hZin, hFZ, hord_le⟩, hZle⟩
      · have hZhi : ZP ∈ S_hi := Finset.mem_filter.mpr ⟨hZin, hFZ, by omega⟩
        have hncut : ¬ IsHiCut ZP γ := fun hc =>
          hγf.2 (Finset.mem_filter.mpr ⟨hγf.1, ZP, hZhi, hZle, hc⟩)
        have h230 : toGeneric Q_230 ∈ ZP := by_contra fun h => hncut (Or.inl h)
        refine Or.inr ⟨ZP, Finset.mem_filter.mpr ⟨hZhi, h230⟩, hZle, fun hk h0 => ?_⟩
        apply hncut; right
        have hkeq : kHi ZP = Classical.choose hk := dite_eq_left hk
        exact ⟨hk, hkeq ▸ h0⟩)
    (fun _ W hW => (hT_in W (Finset.mem_filter.mp hW).1).2.2.1)
    (fun ZP hZin => by
      have hZf := Finset.mem_filter.mp hZin
      have hTi := hT_in ZP hZf.1
      have _ : ZP.IsPrime := hTi.1
      have hord_le : orderAtPrime ZP (toGeneric F) ≤ 1 := by have h := hZf.2.2; rwa [hordF_eq ZP hTi.1] at h
      have hord1 : 1 ≤ orderAtPrime ZP (toGeneric F) :=
        (Koala6978.Jet4.Descent.orderAtPrime_ge_one_iff ZP (K1_13_6_3_6.toGeneric_ne_zero hF.ne_zero)).mpr hZf.2.1
      have hwe_le' := (hQ_kept ZP hTi.2.1 hTi.2.2.1 hord1 hord_le).2
      have hmul := cycleLength_ge_mul_orderAtPrime ZP (Ideal.mem_minimalPrimesFinset.mp (hS_lo_sub hZin)).isPrime
        hTi.2.1 F Q_in (K1_13_6_3_6.toGeneric_ne_zero hF.ne_zero) (K1_13_6_3_6.toGeneric_ne_zero hQ0)
      exact ⟨(ENat.natCast_le_natCast.mpr hwe_le').trans hmul, fun hq g hg hsep hinv => by
        obtain ⟨pq, hpq, hle⟩ := hTi.2.2.2 hq g hg hsep hinv
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, htw2⟩ := hBad pq hpq
        exact ⟨pq, hpq, hle, Or.inl htw2⟩⟩)
  rw [hB_b, hB_j] at hrest_card
  simp only [↓reduceIte, zero_add] at hrest_card
  refine ⟨Γ_keep, hkeep_sub.trans Finset.sdiff_subset, ?_, ?_⟩
  · have hcov_bad : Γ_F \ Γ_keep ⊆ (Γ_rest \ Γ_keep) ∪ Γ_hi_cut := fun γ hγ => by
      have hγf := Finset.mem_sdiff.mp hγ
      by_cases hh : γ ∈ Γ_hi_cut
      · exact Finset.mem_union_right _ hh
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hγf.1, hh⟩, hγf.2⟩)
    have hsplit := (Finset.card_le_card hcov_bad).trans (Finset.card_union_le _ _)
    omega
  · intro γ hγ
    obtain ⟨W, hWs, hWle, hsep, hnos⟩ := hkeep_spec γ hγ
    obtain ⟨hWk, hW230, hg_box, hgW, hsepgW, hinvg, hmtg⟩ := hSsp W hWs
    have hW230' : toGeneric Q_230 ∈ W := hW230.resolve_right (by simp)
    rcases Finset.mem_union.mp (hSsub hWs) with hWlo | hWhi
    · have hWf := Finset.mem_filter.mp hWlo
      exact ⟨W, hWf.1, hWf.2.1, hWk, hW230', hWle, gOf W, hg_box, hgW, hsepgW, hinvg, hmtg, hsep, hnos⟩
    · have hWf := Finset.mem_filter.mp (Finset.mem_filter.mp hWhi).1
      exact ⟨W, hWf.1, hWf.2.1, hWk, hW230', hWle, gOf W, hg_box, hgW, hsepgW, hinvg, hmtg, hsep, hnos⟩

end
end Koala6978.Jet4.Subcase2bSingRung

end
