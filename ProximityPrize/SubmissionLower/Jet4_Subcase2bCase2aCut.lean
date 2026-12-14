import ProximityPrize.SubmissionLower.PrimeFactorial68
import ProximityPrize.SubmissionLower.Rank92
import ProximityPrize.SubmissionLower.Jet4_Subcase2b5D
import ProximityPrize.SubmissionLower.Jet4_Subcase2bBudgets
import ProximityPrize.SubmissionLower.Jet4_Step2Descent

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 50000

/-!
# `Case 2a` 5D BKK 4-Cut Bound (`Jet4_Subcase2bCase2aCut`)

Proves:
1. `mixedDegree6_le_of_le`: monotonicity `P ≤ J → DimLE P I.card → mixedDegree6 B J I ≤ mixedDegree6 B P I`.
2. `allowed3_valueCut5_gen`: exact weighted 3-cap support bound `Allowed3 (c4ValCut5 bf jf hf)` for
   `valueCut5 133439 f x a` for arbitrary `1 ≤ hf` (`Allowed3Row5 (bf, jf, hf) f`).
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
    ∀ m ∈ (toAlg5 (valueCut5 133439 f x a)).support, Allowed3 (c4ValCut5 bf jf hf) m :=
  allowed3_valueCut5_gen_L (L := 133439) (by decide) hbf hjf hhf hff x a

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
    in `cPR = (4024, 1679, 0)` with orders `(40, 23, 23)` and `IsRelPrime (row5ToAlg f) Q₁`,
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
    (hord₁ : ∀ γ ∈ Γ, OrderAtAlg5 Q₁ (extend (s γ)) 40)
    (hord₂ : ∀ γ ∈ Γ, OrderAtAlg5 Q₂ (extend (s γ)) 56)
    (hord₃ : ∀ γ ∈ Γ, OrderAtAlg5 Q₃ (extend (s γ)) 56)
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
  let SetA₁ := C_all.filter fun C => ¬ Koala6978.Jet4.AlgGeo.VanishesTo C Q₁ 40
  let SetA₂ := C_all.filter fun C => Koala6978.Jet4.AlgGeo.VanishesTo C Q₁ 40 ∧ ¬ Koala6978.Jet4.AlgGeo.VanishesTo C Q₂ 56
  let SetA₃ := C_all.filter fun C => Koala6978.Jet4.AlgGeo.VanishesTo C Q₁ 40 ∧ Koala6978.Jet4.AlgGeo.VanishesTo C Q₂ 56 ∧
    ¬ Koala6978.Jet4.AlgGeo.VanishesTo C Q₃ 56
  let SetB := C_all.filter fun C => Koala6978.Jet4.AlgGeo.VanishesTo C Q₁ 40 ∧ Koala6978.Jet4.AlgGeo.VanishesTo C Q₂ 56 ∧
    Koala6978.Jet4.AlgGeo.VanishesTo C Q₃ 56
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
  have hcard_A1 : (∑ C ∈ SetA₁, (hit C).card) ≤ cdivNat (bjhMixFast c0 cPR c8K c8K cPR) (13824 * 39) := by
    have hex : ∀ C (hC : C ∈ SetA₁), ∃ w : ℕ, (w : ℕ∞) ≤ LengthAt I₃ C (hC_loc C (Finset.mem_filter.mp hC).1).1 ∧
        (39 : ℚ) * ((hit C).card : ℚ) ≤ (w : ℚ) * mixedDegree6 (capFamily6 ![c0, cPR, c8K, c8K, cPR]) C {4} := fun C hC => by
      have hCf := Finset.mem_filter.mp hC
      simpa using hSetA_curve C hCf.1 0 Q₁ cPR (by decide) 40 1 1 (by decide) le_rfl le_rfl rfl hQ₁all hord₁ hCf.2
        (fun h => absurd rfl h) (fun h => by cases h) (fun _ => rfl) (fun _ => rfl)
    let wC : Ideal GeoJets5Alg → ℕ := fun C => if h : C ∈ SetA₁ then Classical.choose (hex C h) else 0
    have hq : (39 : ℚ) * ((∑ C ∈ SetA₁, (hit C).card : ℕ) : ℚ) ≤ (bjhMix ![c0, cPR, c8K, c8K, cPR] : ℚ) / 13824 := by
      rw [Nat.cast_sum, Finset.mul_sum]
      refine (Finset.sum_le_sum fun C hC => ?_).trans
        (hBKK_last cPR hchPR (by decide) SetA₁ (Finset.filter_subset _ _) wC fun C hC => by
          dsimp only [wC]; rw [dif_pos hC]; exact (Classical.choose_spec (hex C hC)).1)
      dsimp only [wC]; rw [dif_pos hC]; exact (Classical.choose_spec (hex C hC)).2
    have h1 : ((∑ C ∈ SetA₁, (hit C).card : ℕ) : ℚ) ≤ (bjhMix ![c0, cPR, c8K, c8K, cPR] : ℚ) / ((13824 * 39 : ℕ) : ℚ) := by
      rw [le_div_iff₀ (by positivity : (0 : ℚ) < ((13824 * 39 : ℕ) : ℚ))]
      have hq' := (le_div_iff₀ (by positivity : (0 : ℚ) < 13824)).mp hq
      have hmul : ((13824 * 39 : ℕ) : ℚ) = (39 : ℚ) * 13824 := by norm_num
      rw [hmul]; linarith
    have h2 : ((∑ C ∈ SetA₁, (hit C).card : ℕ) : ℚ) ≤ (cdivNat (bjhMixFast c0 cPR c8K c8K cPR) (13824 * 39) : ℚ) := by
      rw [bjhMixFast_eq]; exact h1.trans (div_le_cdivNat_q (by norm_num))
    exact_mod_cast h2
  have hcard_A2 : (∑ C ∈ SetA₂, (hit C).card) ≤ cdivNat (bjhMixFast c0 cPR c8K c8K c8K) (13824 * 40 * 55) := by
    have hex : ∀ C (hC : C ∈ SetA₂), ∃ w : ℕ, (w : ℕ∞) ≤ LengthAt I₃ C (hC_loc C (Finset.mem_filter.mp hC).1).1 ∧
        ((40 * 55 : ℕ) : ℚ) * ((hit C).card : ℚ) ≤ (w : ℚ) * mixedDegree6 (capFamily6 ![c0, cPR, c8K, c8K, c8K]) C {4} := fun C hC => by
      have hCf := Finset.mem_filter.mp hC
      simpa using hSetA_curve C hCf.1 1 Q₂ c8K (by decide) 56 40 1 (by decide) (by decide) le_rfl rfl hQ₂all hord₂ hCf.2.2
        (fun _ => hCf.2.1) (fun h => by cases h) (fun h => by cases h) (fun _ => rfl)
    let wC : Ideal GeoJets5Alg → ℕ := fun C => if h : C ∈ SetA₂ then Classical.choose (hex C h) else 0
    have hq : ((40 * 55 : ℕ) : ℚ) * ((∑ C ∈ SetA₂, (hit C).card : ℕ) : ℚ) ≤ (bjhMix ![c0, cPR, c8K, c8K, c8K] : ℚ) / 13824 := by
      rw [Nat.cast_sum, Finset.mul_sum]
      refine (Finset.sum_le_sum fun C hC => ?_).trans
        (hBKK_last c8K hch8K (by decide) SetA₂ (Finset.filter_subset _ _) wC fun C hC => by
          dsimp only [wC]; rw [dif_pos hC]; exact (Classical.choose_spec (hex C hC)).1)
      dsimp only [wC]; rw [dif_pos hC]; exact (Classical.choose_spec (hex C hC)).2
    have h1 : ((∑ C ∈ SetA₂, (hit C).card : ℕ) : ℚ) ≤ (bjhMix ![c0, cPR, c8K, c8K, c8K] : ℚ) / ((13824 * 40 * 55 : ℕ) : ℚ) := by
      rw [le_div_iff₀ (by positivity : (0 : ℚ) < ((13824 * 40 * 55 : ℕ) : ℚ))]
      have hq' := (le_div_iff₀ (by positivity : (0 : ℚ) < 13824)).mp hq
      have hmul : ((13824 * 40 * 55 : ℕ) : ℚ) = ((40 * 55 : ℕ) : ℚ) * 13824 := by norm_num
      rw [hmul]; linarith
    have h2 : ((∑ C ∈ SetA₂, (hit C).card : ℕ) : ℚ) ≤ (cdivNat (bjhMixFast c0 cPR c8K c8K c8K) (13824 * 40 * 55) : ℚ) := by
      rw [bjhMixFast_eq]; exact h1.trans (div_le_cdivNat_q (by norm_num))
    exact_mod_cast h2
  have hcard_A3 : (∑ C ∈ SetA₃, (hit C).card) ≤ cdivNat (bjhMixFast c0 cPR c8K c8K c8K) (13824 * 40 * 56 * 55) := by
    have hex : ∀ C (hC : C ∈ SetA₃), ∃ w : ℕ, (w : ℕ∞) ≤ LengthAt I₃ C (hC_loc C (Finset.mem_filter.mp hC).1).1 ∧
        ((40 * 56 * 55 : ℕ) : ℚ) * ((hit C).card : ℚ) ≤ (w : ℚ) * mixedDegree6 (capFamily6 ![c0, cPR, c8K, c8K, c8K]) C {4} := fun C hC => by
      have hCf := Finset.mem_filter.mp hC
      simpa using hSetA_curve C hCf.1 2 Q₃ c8K (by decide) 56 40 56 (by decide) (by decide) (by decide) rfl hQ₃all hord₃ hCf.2.2.2
        (fun _ => hCf.2.1) (fun _ => hCf.2.2.1) (fun h => by cases h) (fun h => absurd rfl h)
    let wC : Ideal GeoJets5Alg → ℕ := fun C => if h : C ∈ SetA₃ then Classical.choose (hex C h) else 0
    have hq : ((40 * 56 * 55 : ℕ) : ℚ) * ((∑ C ∈ SetA₃, (hit C).card : ℕ) : ℚ) ≤ (bjhMix ![c0, cPR, c8K, c8K, c8K] : ℚ) / 13824 := by
      rw [Nat.cast_sum, Finset.mul_sum]
      refine (Finset.sum_le_sum fun C hC => ?_).trans
        (hBKK_last c8K hch8K (by decide) SetA₃ (Finset.filter_subset _ _) wC fun C hC => by
          dsimp only [wC]; rw [dif_pos hC]; exact (Classical.choose_spec (hex C hC)).1)
      dsimp only [wC]; rw [dif_pos hC]; exact (Classical.choose_spec (hex C hC)).2
    have h1 : ((∑ C ∈ SetA₃, (hit C).card : ℕ) : ℚ) ≤ (bjhMix ![c0, cPR, c8K, c8K, c8K] : ℚ) / ((13824 * 40 * 56 * 55 : ℕ) : ℚ) := by
      rw [le_div_iff₀ (by positivity : (0 : ℚ) < ((13824 * 40 * 56 * 55 : ℕ) : ℚ))]
      have hq' : ((40 * 56 * 55 : ℕ) : ℚ) * ((∑ C ∈ SetA₃, (hit C).card : ℕ) : ℚ) * 13824 ≤ (bjhMix ![c0, cPR, c8K, c8K, c8K] : ℚ) :=
        (le_div_iff₀ (by positivity : (0 : ℚ) < 13824)).mp hq
      have hmul : ((13824 * 40 * 56 * 55 : ℕ) : ℚ) = ((40 * 56 * 55 : ℕ) : ℚ) * 13824 := by norm_num
      rw [hmul]; linarith
    have h2 : ((∑ C ∈ SetA₃, (hit C).card : ℕ) : ℚ) ≤ (cdivNat (bjhMixFast c0 cPR c8K c8K c8K) (13824 * 40 * 56 * 55) : ℚ) := by
      rw [bjhMixFast_eq]; exact h1.trans (div_le_cdivNat_q (by norm_num))
    exact_mod_cast h2
  -- Now bound `SetB`: EVERY `C ∈ SetB` has `40 * 56 * 56 ≤ LengthAt I₃ C`, AND `g_C = separant5^[k] f` with `g_C ∈ C`, `separant5 g_C ∉ C`!
  have hlen_SetB (C : Ideal GeoJets5Alg) (hC : C ∈ SetB) :
      ((40 * 56 * 56 : ℕ) : ℕ∞) ≤ LengthAt I₃ C (hC_loc C (Finset.mem_filter.mp hC).1).1 := by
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
    have hprod : (∏ i : Fin 4, (![1, 40, 56, 56] : Fin 4 → ℕ) i) = 40 * 56 * 56 := by decide
    rw [← hprod]
    exact local_length_4_5D hCp hCht ![F5, Q₁, Q₂, Q₃] ![1, 40, 56, 56] hmin4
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
    · -- Bound `Γ_reg` via `valueCut5 133439 gC` (`c4`) + `nodeCapacity_count_77` + `point_bound6_one_5d`!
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
      let persistent : Finset I := Finset.univ.filter fun i => toAlg5 (valueCut5 133439 gC (node i) (w i)) ∈ C
      have hnc : K1_13_5.NodeCapacity w Γ_reg s d_nat := by
        refine ⟨persistent, fun i hi γ hγ => ?_, fun i hi => ?_⟩
        · have hmem : toAlg5 (valueCut5 133439 gC (node i) (w i)) ∈ C := (Finset.mem_filter.mp hi).2
          have hγf := Finset.mem_filter.mp hγ
          have hγc := Finset.mem_filter.mp hγf.1
          have h0 : evalAlg5 (extend (s γ)) (toAlg5 (valueCut5 133439 gC (node i) (w i))) = 0 := hγc.2 hmem
          have h0g : evalGeneric5 (extend (s γ)) (valueCut5 133439 gC (node i) (w i)) = 0 := by
            rw [Koala6978.Jet4.Descent.evalAlg5_toAlg5] at h0
            exact Koala6978.Jet4.Descent.genericToAlg_injective (h0.trans (map_zero _).symm)
          exact (evalGeneric5_valueCut5_iff_5d (by decide : 133439 ≤ K1.p) gC
            (node i) (w i) (s γ) ((hm.degree γ hγc.1).trans_lt (by decide)) (hgC_on γ hγf.1) hγf.2).mp h0g
        · have hnot : toAlg5 (valueCut5 133439 gC (node i) (w i)) ∉ C := fun hm' =>
            hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hm'⟩)
          let U := (Γ_reg.filter fun γ => (s γ).eval (node i) = w i).image fun γ => jetPoint5Alg (extend (s γ))
          have hUcard : U.card = (Γ_reg.filter fun γ => (s γ).eval (node i) = w i).card :=
            Finset.card_image_of_injOn ((jetPoint5Alg_injOn hm.to6978).mono
              (fun γ hγ => (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).1).1))
          have hpb := point_bound6_cut_5d (caps := ![c0, cPR, c8K, c8K, c4])
            (hcoords_of c4 (by unfold c4 c4ValCut5; dsimp only; exact ⟨le_max_left _ _, by omega, le_max_right _ _⟩))
            hCp hCdim U
            (fun z hz => by obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hz; exact (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).1).2)
            (toAlg5 (valueCut5 133439 gC (node i) (w i)))
            (allowed3_valueCut5_gen (by omega : 1 ≤ bf) (by omega : 4 ≤ jf) hh1 hgC_all (node i) (w i)) hnot
            (fun z hz => by
              obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hz
              have hγf := Finset.mem_filter.mp hγ
              have hγr := Finset.mem_filter.mp hγf.1
              have hγc := Finset.mem_filter.mp hγr.1
              change evalAlg5 (extend (s γ)) (toAlg5 (valueCut5 133439 gC (node i) (w i))) = 0
              rw [Koala6978.Jet4.Descent.evalAlg5_toAlg5]
              have h0g := (evalGeneric5_valueCut5_iff_5d (by decide : 133439 ≤ K1.p) gC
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
  -- Sum `SetB` using `hBKK_I₃` with `wC = 40 * 56 * 56`!
  have hcard_B_reg : (∑ C ∈ SetB.attach, nReg C.1 C.2) ≤
      cdivNat (82531 * bjhMixFast c0 cPR c8K c8K c4 + 46175 * bjhMixFast c0 cPR c8K c8K c4pt)
        (13824 * 40 * 56 * 56 * 46175) := by
    have h1 := hBKK_I₃ c4 hch4 (by unfold c4 c4ValCut5; dsimp only; exact ⟨le_max_left _ _, by omega, le_max_right _ _⟩)
      SetB (fun _ => 40 * 56 * 56) (fun C hC => ⟨Ideal.mem_minimalPrimesFinset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hC).1).1, hlen_SetB C hC⟩)
    have h2 := hBKK_I₃ c4pt hchpt (by decide)
      SetB (fun _ => 40 * 56 * 56) (fun C hC => ⟨Ideal.mem_minimalPrimesFinset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hC).1).1, hlen_SetB C hC⟩)
    have hsumQ : (46175 : ℚ) * ((40 * 56 * 56 : ℕ) : ℚ) * ((∑ C ∈ SetB.attach, nReg C.1 C.2 : ℕ) : ℚ) ≤
        ((82531 * bjhMix ![c0, cPR, c8K, c8K, c4] + 46175 * bjhMix ![c0, cPR, c8K, c8K, c4pt] : ℕ) : ℚ) / 13824 := by
      have hstep : ∑ C ∈ SetB.attach, (40 * 56 * 56 : ℚ) * ((46175 : ℚ) * (nReg C.1 C.2 : ℚ)) ≤
          (82531 : ℚ) * (∑ C ∈ SetB, ((40 * 56 * 56 : ℕ) : ℚ) * mixedDegree6 (capFamily6 ![c0, cPR, c8K, c8K, c4]) C {4}) +
          (46175 : ℚ) * (∑ C ∈ SetB, ((40 * 56 * 56 : ℕ) : ℚ) * mixedDegree6 (capFamily6 ![c0, cPR, c8K, c8K, c4pt]) C {4}) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_attach SetB]
        refine Finset.sum_le_sum fun C _ => ?_
        have hr := hB_reg C.1 C.2
        change (46175 : ℚ) * (nReg C.1 C.2 : ℚ) ≤ (82531 : ℚ) * _ + (46175 : ℚ) * _ at hr
        push_cast; nlinarith
      rw [← Finset.mul_sum, ← Finset.mul_sum, ← Nat.cast_sum] at hstep
      push_cast at hstep ⊢; nlinarith
    have hq2 : ((∑ C ∈ SetB.attach, nReg C.1 C.2 : ℕ) : ℚ) ≤
        ((82531 * bjhMix ![c0, cPR, c8K, c8K, c4] + 46175 * bjhMix ![c0, cPR, c8K, c8K, c4pt] : ℕ) : ℚ) /
          ((13824 * 40 * 56 * 56 * 46175 : ℕ) : ℚ) := by
      rw [le_div_iff₀ (by positivity : (0 : ℚ) < ((13824 * 40 * 56 * 56 * 46175 : ℕ) : ℚ))]
      push_cast at hsumQ ⊢; linarith
    have hq3 : ((∑ C ∈ SetB.attach, nReg C.1 C.2 : ℕ) : ℚ) ≤
        (cdivNat (82531 * bjhMixFast c0 cPR c8K c8K c4 + 46175 * bjhMixFast c0 cPR c8K c8K c4pt)
          (13824 * 40 * 56 * 56 * 46175) : ℚ) := by
      rw [bjhMixFast_eq, bjhMixFast_eq]; exact hq2.trans (div_le_cdivNat_q (by norm_num))
    exact_mod_cast hq3
  have hcard_B_sing : (∑ C ∈ SetB.attach, nSing C.1 C.2) ≤
      cdivNat (bjhMixFast c0 cPR c8K c8K c0) (13824 * 40 * 56 * 56) := by
    have h1 := hBKK_I₃ c0 hch0 (by simp [c0, bf, jf]; omega)
      SetB (fun _ => 40 * 56 * 56) (fun C hC => ⟨Ideal.mem_minimalPrimesFinset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hC).1).1, hlen_SetB C hC⟩)
    have hsumQ : ((40 * 56 * 56 : ℕ) : ℚ) * ((∑ C ∈ SetB.attach, nSing C.1 C.2 : ℕ) : ℚ) ≤
        (bjhMix ![c0, cPR, c8K, c8K, c0] : ℚ) / 13824 := by
      rw [Nat.cast_sum, Finset.mul_sum]
      rw [← Finset.sum_attach SetB] at h1
      exact (Finset.sum_le_sum fun C _ => mul_le_mul_of_nonneg_left (hB_sing C.1 C.2) (Nat.cast_nonneg _)).trans h1
    have hq2 : ((∑ C ∈ SetB.attach, nSing C.1 C.2 : ℕ) : ℚ) ≤
        (bjhMix ![c0, cPR, c8K, c8K, c0] : ℚ) / ((13824 * 40 * 56 * 56 : ℕ) : ℚ) := by
      rw [le_div_iff₀ (by positivity : (0 : ℚ) < ((13824 * 40 * 56 * 56 : ℕ) : ℚ))]
      push_cast at hsumQ ⊢; linarith
    have hq3 : ((∑ C ∈ SetB.attach, nSing C.1 C.2 : ℕ) : ℚ) ≤
        (cdivNat (bjhMixFast c0 cPR c8K c8K c0) (13824 * 40 * 56 * 56) : ℚ) := by
      rw [bjhMixFast_eq]; exact hq2.trans (div_le_cdivNat_q (by norm_num))
    exact_mod_cast hq3
  -- Combine `C_all ⊆ SetA₁ ∪ SetA₂ ∪ SetA₃ ∪ SetB`!
  have hcov_parts : C_all ⊆ SetA₁ ∪ (SetA₂ ∪ (SetA₃ ∪ SetB)) := fun C hC => by
    by_cases h1 : Koala6978.Jet4.AlgGeo.VanishesTo C Q₁ 40
    · by_cases h2 : Koala6978.Jet4.AlgGeo.VanishesTo C Q₂ 56
      · by_cases h3 : Koala6978.Jet4.AlgGeo.VanishesTo C Q₃ 56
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
    Automatically builds `Q₂, Q₃` from `bank8000_77 hm 55` via `exists_avoiding_alg5` for any `f : Row 5`
    irreducible in `GeoJets5` (`1 ≤ f.degreeOf 4 ≤ 10`), avoiding `Pers_8K47` (`IsKeptFactor`)
    and `T_8K47_geo` (`IsGeoKeptSurface`)! -/
theorem case2a_factor_bound_77 {w : I → K} {Γ : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w Γ s)
    (B : Bank4Data Γ s) (hB_box : B.box = ⟨10667, 4667, 1390⟩) (hB_sh : B.shift = 55)
    (Q_PR41 : Row 4) (hQPR0 : Q_PR41 ≠ 0)
    (hQPRbox : InBox (K1_13.shape Q_PR41) ExpandedPrimary6970.primaryBox)
    (hQPRord : ∀ γ ∈ Γ, OrderAt Q_PR41 (extend (s γ)) 40)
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
  let Q₁ : GeoJets5Alg := oldEmbedding (toGeneric Q_PR41)
  have hQ₁0 : Q₁ ≠ 0 := (MvPolynomial.rename_injective _ (Fin.castSucc_injective 4)).ne
    (K1_13_6_3_6.toGeneric_ne_zero hQPR0)
  have hQ₁_all : ∀ m ∈ Q₁.support, Allowed3 (4024, 1679, 0) m :=
    row4_allowed3_castSucc (B := 4024) (J := 1679) (T := 500) hQPRbox
  have hQ₁_ord : ∀ γ ∈ Γ, OrderAtAlg5 Q₁ (extend (s γ)) 40 := fun γ hγ => by
    change OrderAtAlg5 (oldEmbedding (toGeneric Q_PR41)) (extend (s γ)) 40
    rw [← row4ToAlg5_eq_oldEmbedding Q_PR41]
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
        change (oldEmbedding (toGeneric Q_PR41)).degreeOf 4 = 0
        rw [← row4ToAlg5_eq_oldEmbedding Q_PR41]
        exact Koala6978.Jet4.Descent.degreeOf_four_row4ToAlg5 Q_PR41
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
  -- Now construct `V_good`, `Q₂`, `S_good`, `Q₃` using `B` (`Box(10667,4667,1390), shift=55`) and `exists_avoiding_alg5`!
  let I₁ := Ideal.span ({row5ToAlg f} : Set GeoJets5Alg) ⊔ Ideal.span {Q₁}
  let V_good : Finset (Ideal GeoJets5Alg) :=
    I₁.minimalPrimesFinset.filter fun V => ∃ γ ∈ Γ, V ≤ pointIdeal (jetPoint5Alg (extend (s γ)))
  have hQ₂_per (V : {x // x ∈ V_good}) :
      ∃ D : GeoJets5Alg, D ∉ V.1 ∧ (∀ m ∈ D.support, Allowed3 (10667, 4667, 0) m) ∧
        ∀ γ ∈ Γ, OrderAtAlg5 D (extend (s γ)) 56 := by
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
      have hQPR_mem : toGen Q_PR41 ∈ P_gen := by
        rw [Ideal.mem_comap, Koala6978.Jet4.Subcase2bRow4.genToGeo_toGen]; exact hQ₁V
      obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp (hP_gen_eq ▸ hQPR_mem)
      have hw0 : w ≠ 0 := fun hz => K1_13_6_3_6.toGeneric_ne_zero hQPR0 (by
        rw [← Koala6978.Jet4.Subcase2bRow4.genToGeo_toGen, hw, hz, mul_zero, map_zero])
      have hdeg_le : F_gen.totalDegree ≤ (toGen Q_PR41).totalDegree := by
        rw [hw, Koala6978.Jet4.Subcase2bCore.totalDegree_mul_eq hF_irr.ne_zero hw0]; exact Nat.le_add_right _ _
      have htoG_le : (toGen Q_PR41).totalDegree ≤ Q_PR41.totalDegree :=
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
    have hnot_dvdR : ¬ F_gen ^ (r - 55) ∣ toGen R := fun hd => by
      rw [hRgen] at hd
      have hcu : IsUnit (MvPolynomial.C (algebraMap (Polynomial Geom) GenericField c) : GenJets) :=
        (isUnit_iff_ne_zero.mpr ((map_ne_zero_iff (algebraMap (Polynomial Geom) GenericField)
          (IsFractionRing.injective (Polynomial Geom) GenericField)).mpr hc0)).map MvPolynomial.C
      rw [← hB_sh] at hd
      exact hnot_dvd (hcu.dvd_mul_left.mp hd)
    have hnot_van : ¬ Koala6978.Jet4.AlgGeo.VanishesTo ZP (toGeneric R) (r - 55) := fun hvan => by
      have hq_dvd : q₄ ^ (r - 55) ∣ genToGeo (toGen R) := by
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
      have hr48 : 56 ≤ r - multiOrder α := by
        have h1 : multiOrder α + 1 ≤ r - 55 := hα_lt
        have h2 : 55 ≤ r := by have := (Finset.mem_Icc.mp hr).1; omega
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
  have hQ₂_ord : ∀ γ ∈ Γ, OrderAtAlg5 Q₂ (extend (s γ)) 56 := fun γ hγ =>
    Submodule.span_induction (p := fun q _ => OrderAtAlg5 q (extend (s γ)) 56)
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
        ∀ γ ∈ Γ, OrderAtAlg5 D (extend (s γ)) 56 := by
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
    have hnot_van : ¬ Koala6978.Jet4.AlgGeo.VanishesTo ZP (toGeneric R) (r - 55) := fun hvan => by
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
      have hr48 : 56 ≤ r - multiOrder α := by
        have h1 : multiOrder α + 1 ≤ r - 55 := hα_lt
        have h2 : 55 ≤ r := by have := (Finset.mem_Icc.mp hr).1; omega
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
  have hQ₃_ord : ∀ γ ∈ Γ, OrderAtAlg5 Q₃ (extend (s γ)) 56 := fun γ hγ =>
    Submodule.span_induction (p := fun q _ => OrderAtAlg5 q (extend (s γ)) 56)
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

/-! ### Section 6: Exact `m = 68` Row-5 Anchor for `6977` (`anchor66_exists_xdeg`, `B ≤ 90, J ≤ 43, H ≤ 8`) -/

section Anchor66XDeg

open Koala6978.Jet4.NodeRank ReedSolomon.HiddenDerivative PolynomialDifferential Polynomial

private def aCut66List : List ℕ :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 66, 64, 61, 58, 56, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 22, 21, 20, 19, 18, 18, 17, 16, 15, 15, 14, 13, 12, 12, 11, 11, 10, 9, 9, 8, 8, 7, 7, 6, 6, 5, 5, 5, 4, 4, 3, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 0]

private def aCut66 (s : ℕ) : ℕ := aCut66List.getD s 0

private def anchor66DimCheck24 : ℤ :=
  fsum (fun s =>
    24 * ((68 * 179613 : ℤ) - 133438 * (s : ℤ)) * flayerCard5 s 43 8 + flayerIdx24 s 43 8) 0 91

private def anchor66RankCheck24 : ℤ :=
  fsum (fun s => frowSum24 68 43 8 (min s 43) s (aCut66 s)) 0 91

private theorem anchor66DimCheck24_ge : (24 * 3481923565056 : ℤ) ≤ anchor66DimCheck24 := by
  decide +kernel

private theorem anchor66RankCheck24_le : anchor66RankCheck24 ≤ 24 * 13280941 := by
  decide +kernel

private theorem anchor66Room : 262144 * 13280941 < 3481923565056 := by
  decide

private abbrev anchorSpace66 : Submodule K1_13.Geom SourcePoly5 :=
  eulerSpace5 68 179613 133438 90 43 8

private instance instFiniteAnchorSpace66 : Module.Finite K1_13.Geom anchorSpace66 :=
  eulerSpace5_finite 68 179613 133438 90 43 8 (by decide)

private theorem finrank_anchorSpace66_ge :
    3481923565056 ≤ Module.finrank K1_13.Geom anchorSpace66 := by
  have h1 := finrank_eulerSpace5_ge 68 179613 133438 90 43 8 (by decide)
  have heq : anchor66DimCheck24 =
      ∑ s ∈ Finset.range 91,
        (24 * ((68 * 179613 : ℤ) - 133438 * (s : ℤ)) * layerCard5 s 43 8 + layerIdx24 s 43 8) := by
    unfold anchor66DimCheck24
    rw [fsum_zero_eq_sum_range]
    simp only [flayerCard5_eq, flayerIdx24_eq]
  have h2 : (24 * 3481923565056 : ℤ) ≤ 24 * (Module.finrank K1_13.Geom anchorSpace66 : ℤ) :=
    (heq ▸ anchor66DimCheck24_ge).trans h1
  omega

private def anchorRow66 (w : K1.I → K1.K) (i : K1.I) :
    anchorSpace66 →ₗ[K1_13.Geom] Local5 :=
  (localConstraintAt 68 (K1_13.embed (K1.node i)) (K1_13.embed (w i))).domRestrict anchorSpace66

private theorem anchorRow66_rank (w : K1.I → K1.K) (i : K1.I) :
    Module.finrank K1_13.Geom (LinearMap.range (anchorRow66 w i)) ≤ 13280941 := by
  have h1 := euler_node_rank_le_5 68 179613 133438 90 43 8 (by decide) aCut66
    (K1_13.embed (K1.node i)) (K1_13.embed (w i))
  have heq : anchor66RankCheck24 =
      ∑ s ∈ Finset.range 91, rowSum24 68 43 8 (min s 43) s (aCut66 s) := by
    unfold anchor66RankCheck24
    rw [fsum_zero_eq_sum_range]
    simp only [frowSum24_eq]
  have h2 : 24 * (Module.finrank K1_13.Geom (LinearMap.range (anchorRow66 w i)) : ℤ) ≤ 24 * 13280941 :=
    h1.trans (heq ▸ anchor66RankCheck24_le)
  omega

private theorem exists_local66 (w : K1.I → K1.K) :
    ∃ Q : anchorSpace66, Q ≠ 0 ∧ ∀ i : K1.I, anchorRow66 w i Q = 0 := by
  have hr : (∑ i : K1.I, Module.finrank K1_13.Geom (LinearMap.range (anchorRow66 w i))) ≤
      262144 * 13280941 := calc
    _ ≤ ∑ _ : K1.I, (13280941 : ℕ) := Finset.sum_le_sum fun i _ => anchorRow66_rank w i
    _ = 262144 * 13280941 := by simp
  have hroom : 262144 * 13280941 < Module.finrank K1_13.Geom anchorSpace66 :=
    anchor66Room.trans_le finrank_anchorSpace66_ge
  exact LinearMap.exists_ne_zero_of_sum_finrank_range_lt (anchorRow66 w) (hr.trans_lt hroom)

private theorem coeff_flatten5_66 (P : Row5) (m : Fin 5 →₀ ℕ) (i : ℕ) :
    ((MvPolynomial.optionEquivRight K1_13.Geom (Fin 5)).symm P).coeff (m.optionElim i) =
      (P.coeff m).coeff i := by
  rw [← MvPolynomial.optionEquivRight_coeff_coeff, AlgEquiv.apply_symm_apply]

/-- Exact `m_anc = 68` Row-5 anchor for `6977` (`A = 179,623`, `D = 133,451`):
    `B ≤ 90, J ≤ 43, H ≤ 8`, `(P.coeff m).natDegree ≤ 12,214,364`, vanishing on all `γ ∈ Γ`! -/
theorem anchor66_exists_xdeg {w Γ s} (hm : Messages6977 w Γ s) :
    ∃ P : Row5, P ≠ 0 ∧ P.totalDegree ≤ 90 ∧ K1_13.indexDegree P ≤ 43 ∧
      P.degreeOf 4 ≤ 8 ∧
      (∀ m ∈ P.support, (P.coeff m).natDegree ≤ 12214364) ∧
      ∀ γ ∈ Γ, K1_13.atJet P (K1_13.extend (s γ)) = 0 := by
  classical
  obtain ⟨Q, hQ, hloc⟩ := exists_local66 w
  let P : Row5 := MvPolynomial.optionEquivRight K1_13.Geom (Fin 5) Q.val
  have hP : P ≠ 0 := fun h => hQ (Subtype.ext ((MvPolynomial.optionEquivRight K1_13.Geom (Fin 5)).injective
    (h.trans (map_zero _).symm)))
  have hmem_box : ∀ m ∈ P.support,
      m.sum (fun _ a => a) ≤ 90 ∧ m.sum (fun i a => i.val * a) ≤ 43 ∧ m 4 ≤ 8 ∧
        (P.coeff m).natDegree ≤ 12214364 := by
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
    have helig : BoxEligible5 90 43 8 u := (Q.property hu).1
    have hwt : u.weight (PolynomialDifferential.differentialWeight (d := 4) 133438) < 68 * 179613 := (Q.property hu).2
    have hdeg_eq : m.sum (fun _ a => a) = u.weight (jetDegreeWeight (d := 4)) := by
      rw [source_jetDegree5]; simp [u, Finsupp.sum_fintype, Fin.sum_univ_five]
    have hidx_eq : m.sum (fun i a => i.val * a) = u.weight (jetDerivativeWeight (d := 4)) := by
      rw [source_jetDerivative5]; simp [u, Finsupp.sum_fintype, Fin.sum_univ_five]
    have h4_eq : m 4 = u (some 4) := by simp [u]
    have hd_le : d ≤ u.weight (differentialWeight (d := 4) 133438) := by
      have hnone : u none = d := by simp [u]
      have hsingle : u none * differentialWeight (d := 4) 133438 none ≤
          u.weight (differentialWeight (d := 4) 133438) := by
        rw [Finsupp.weight_apply, Finsupp.sum_fintype]
        · exact Finset.single_le_sum (f := fun x => u x * differentialWeight (d := 4) 133438 x)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ none)
        · intro x; simp
      have hdw : differentialWeight (d := 4) 133438 none = 1 := rfl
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
  have hSdeg : (K1_13.extend (s γ)).natDegree ≤ 133438 :=
    Polynomial.natDegree_map_le.trans (hm.degree γ hγ)
  have hspec_deg : (differentialSpecialization Q.val (K1_13.extend (s γ))).natDegree < 68 * 179613 := by
    have h1 := natDegree_differentialSpecialization_le Q.val (K1_13.extend (s γ)) hSdeg
    have h2 : differentialWeightedDegree 133438 Q.val ≤ 68 * 179613 - 1 := by
      rw [differentialWeightedDegree, MvPolynomial.weightedTotalDegree, Finset.sup_le_iff]
      intro u hu
      have hlt : u.weight (differentialWeight (d := 4) 133438) < 68 * 179613 := (Q.property hu).2
      omega
    exact (h1.trans h2).trans_lt (by decide)
  have heval (i : K1.I) (hi : i ∈ T) :
      (K1_13.extend (s γ)).eval (K1_13.embed (K1.node i)) = K1_13.embed (w i) := by
    rw [K1_13.extend, Polynomial.eval_map, Polynomial.eval₂_hom, hThits i hi]
  exact eq_zero_of_natDegree_lt_mul_of_pow_X_sub_C_dvd_at_injOn
    (fun i => K1_13.embed (K1.node i)) T 68 179613
    ((RingHom.injective K1_13.embed).comp K1.node.injective).injOn hTcard
    (fun i hi => X_sub_C_pow_dvd_differentialSpecialization_of_contact
      Q.val (K1_13.extend (s γ)) (K1_13.embed (K1.node i)) (K1_13.embed (w i))
      (heval i hi) (hloc i))
    hspec_deg

end Anchor66XDeg

end
end Koala6978.Jet4.Subcase2bCase2aCut
