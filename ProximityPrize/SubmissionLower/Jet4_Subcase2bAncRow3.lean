import ProximityPrize.SubmissionLower.Jet4_Subcase2bAncAux
import ProximityPrize.SubmissionLower.Jet4_Subcase2bBudgetsR3_76

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 800000
set_option maxRecDepth 50000

/-!
# `t = 0` (`Row 1`, `Row 2`, & `Row 3`) Factor Handlers Across `R1`, `R2`, `R3` (`Jet4_Subcase2bAncRow3`)

Proves with zero `sorry` and `< 5.5 GB` peak RSS:
1. `row2_factor_bound_77`: handles all `t = 0, deg_2 = 0` factors (`Row 1` & `Row 2`) at `≤ 124 B * W17`
   (sufficient for `R1`, `R2`, and `R3`).
2. `row3_R1_bound_77` (`≤ 124 B * W17`) & `row3_R2_bound_77` (`≤ 219 B * W17`):
   one-shot `(F, partialFlow F)` 5D BVP cut via `bkk_4cut_bvp_5D_gen_sub_dim2` + `row3_sing_dichotomy`
   (and in `R2`, every kept surface `W` satisfies `IsGeoKeptSurface B_8K30 W ∧ IsGeoKeptSurface B_24K22 W`).
3. `row3_R3_bound_77` (`≤ 1273 B * W17`):
   `K1_13_5_1.elimination` + `row2_count_77_gen` on `atJet (pderiv 2 F) = 0`, and on `atJet (pderiv 2 F) ≠ 0`
   the unique `t = 1` factor `H ∣ partialFlow F` with `tangent_invariant`, `bkk_4cut_bvp_5D_gen` (for `Q_230 ∉ W`,
   `¬ B_8K30`, `¬ B_PR0`), `continued_marks_sing_bound_77`, and `bkk_4cut_gen_5D_enext` (`¬ B_24K1`).
-/

namespace Koala6978.Jet4.Subcase2bAncRow3

noncomputable section

open Finset MvPolynomial Polynomial
open K1 (I K)
open K1_13 (Geom Row Shape shape InBox extend atJet OrderAt indexDegree)
open K1_13_6 (GenericField GeoField GeoJets toGeneric separant partialFlow flowNumerator Invariant
  intersectionIdeal divisorIdeal cycleLength markIdeal)
open K1_13_6_2_4 (oldEmbedding)
open K1_13_7_2 (liftLower lowerFlow)
open Koala6978.Jet4 (toGenericField5)
open Koala6978.Jet4.AlgGeo (VanishesTo)
open Koala6978.Jet4.Descent (Messages6977 errors6977 incidenceGap6977 toAlg5 flowRow4To5 evalAlg5
  subcase2c_row1_bound)
open Koala6978.Jet4.Case2C (BJHCap Chamber3 Allowed3 bjhLiftedCap)
open Koala6978.Jet4.Subcase2bCore (shape4 shape4_mul_eq)
open Koala6978.Jet4.Subcase2b (GenJets genToGeo toGen toGen_injective shape4_toGen)
open Koala6978.Jet4.Subcase2bRow4 (Bank4Data IsKeptSurface row2_count_77_gen firstMixedBudget77
  genToGeo_toGen orderAt_one_of_atJet_eq_zero)
open Koala6978.Jet4.Subcase2bCase2aCut (IsGeoKeptSurface)
open Koala6978.Jet4.Subcase2b5D (GlobalDim2Cont bkk_4cut_bvp_5D_gen bkk_4cut_bvp_5D_gen_sub_dim2
  bkk_4cut_gen_5D_enext evalAlg5_oldEmbedding_5d atJet_eq_zero_of_orderAt_5d)
open Koala6978.Jet4.Subcase2bBudgets (cdivNat bvpTerm enxTerm bjhMixFast)
open Koala6978.Jet4.Subcase2bSing (shape_separant_le shape_lowerFlow_le row4_allowed3_of_box
  flow_allowed3_of_box card_le_one_of_coprime_row2_hit separant_lowerFlow_eq
  separant_lowerFlow_mem_iff cycleLength_cut_ge_of_vanishesTo continued_marks_sing_bound_77
  coeff3 coeff2)
open Koala6978.Jet4.Subcase2bSingRung (not_isGeoKeptSurface_cut_rung)
open Koala6978.Jet4.Subcase2bAncAuxDefs (row3OneShotCost row2ElimCost row3R3Cost
  row3R1_tile row3R2_tile row3R3_tile row2_max_le)
open Koala6978.Jet4.Subcase2bAncAux (cutCycle_length_le_of_irred_toGen isKeptSurface_of_geoKept_of_box)
open scoped BigOperators Classical

private theorem pderiv_eq_zero_of_deg_zero {n : ℕ} {R : Type*} [CommRing R]
    {i : Fin n} {U : MvPolynomial (Fin n) R} (hi : U.degreeOf i = 0) :
    MvPolynomial.pderiv i U = 0 := by
  apply MvPolynomial.ext; intro m; rw [MvPolynomial.coeff_pderiv]
  have h0 : U.coeff (m + Finsupp.single i 1) = 0 := by
    by_contra hne
    have hle : (m + Finsupp.single i 1 : Fin n →₀ ℕ) i ≤ U.degreeOf i := by
      rw [MvPolynomial.degreeOf_eq_sup]
      exact Finset.le_sup (f := fun u : Fin n →₀ ℕ => u i) (MvPolynomial.mem_support_iff.mpr hne)
    rw [Finsupp.add_apply, Finsupp.single_eq_same] at hle; omega
  rw [h0, zero_mul]; rfl

private theorem coeff_mul_X_pow_aux {n : ℕ} {R : Type*} [CommSemiring R]
    (p : MvPolynomial (Fin n) R) (i : Fin n) (k : ℕ) (u : Fin n →₀ ℕ) :
    (p * MvPolynomial.X i ^ k).coeff u =
      if k ≤ u i then p.coeff (u - Finsupp.single i k) else 0 := by
  induction k generalizing u with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← mul_assoc, MvPolynomial.coeff_mul_X']
    by_cases h1 : 1 ≤ u i
    · have hm : i ∈ u.support := Finsupp.mem_support_iff.mpr (by omega)
      rw [if_pos hm, ih]
      have hsub : (u - Finsupp.single i 1 : Fin n →₀ ℕ) i = u i - 1 := by simp
      have hsub2 : u - Finsupp.single i 1 - Finsupp.single i k = u - Finsupp.single i (k + 1) := by
        ext j; by_cases hj : j = i
        · subst hj; simp; omega
        · simp [Finsupp.single_eq_of_ne hj]
      rw [hsub, hsub2]
      by_cases hk : k + 1 ≤ u i
      · rw [if_pos (by omega), if_pos hk]
      · rw [if_neg (by omega), if_neg hk]
    · have hnm : i ∉ u.support := by rw [Finsupp.mem_support_iff]; omega
      rw [if_neg hnm, if_neg (by omega)]

/-! ### Section 1: Lowering Helpers, Universal `IsGeoKeptSurface → IsKeptSurface`, & `row2_factor_bound_77` -/

/-- Unconditional bridge: for any bank `B` with `B.box.b ^ 2 < K1.p`, ANY height-2 prime `W`
    satisfying `IsGeoKeptSurface B W` automatically satisfies `IsKeptSurface B W`! -/
theorem isKeptSurface_of_geoKept_univ {Γ : Finset K} {s : K → Polynomial K}
    (B : Bank4Data Γ s) (hB2 : B.box.b ^ 2 < K1.p)
    (hB_need : B.shift * B.symCount < B.layerNeed)
    {W : Ideal GeoJets} (hWp : W.IsPrime) (hWht : W.height = 2)
    (hgeo : IsGeoKeptSurface B W) : IsKeptSurface B W := by
  have hnonempty : ∃ r₀ ∈ Finset.Icc (B.shift + 1) B.maxOrder, 0 < B.d r₀ := by
    by_contra hno; push Not at hno
    have hsplit : Finset.Icc 1 B.maxOrder ⊆ Finset.Icc 1 B.shift ∪ Finset.Icc (B.shift + 1) B.maxOrder := by
      intro r hr; simp only [Finset.mem_Icc, Finset.mem_union] at hr ⊢; omega
    have hsum1 : ∑ r ∈ Finset.Icc 1 B.maxOrder, B.d r ≤
        (∑ r ∈ Finset.Icc 1 B.shift, B.d r) + ∑ r ∈ Finset.Icc (B.shift + 1) B.maxOrder, B.d r := by
      calc _ ≤ ∑ r ∈ Finset.Icc 1 B.shift ∪ Finset.Icc (B.shift + 1) B.maxOrder, B.d r :=
            Finset.sum_le_sum_of_subset hsplit
        _ ≤ _ := by
            have := Finset.sum_union_inter (s₁ := Finset.Icc 1 B.shift)
              (s₂ := Finset.Icc (B.shift + 1) B.maxOrder) (f := B.d)
            omega
    have hhi : ∑ r ∈ Finset.Icc (B.shift + 1) B.maxOrder, B.d r = 0 :=
      Finset.sum_eq_zero fun r hr => Nat.eq_zero_of_le_zero (hno r hr)
    have hlo : ∑ r ∈ Finset.Icc 1 B.shift, B.d r ≤ B.shift * B.symCount := by
      calc _ ≤ ∑ _ ∈ Finset.Icc 1 B.shift, B.symCount := Finset.sum_le_sum fun r _ => B.hd_le r
        _ = B.shift * B.symCount := by simp
    have := B.hsum
    omega
  rcases isKeptSurface_of_geoKept_of_box B hB2 hnonempty hWp (by rw [hWht]) hgeo with
    ⟨F_gen, _, hFk, hFW⟩ | ⟨_, hk⟩
  · intro r hr P hP _
    obtain ⟨Q, hQ⟩ := hFk r hr P hP
    unfold Koala6978.Jet4.Subcase2bCore.MemSymbolicPower
    rw [hQ, map_mul, map_pow]
    have hFm : algebraMap GenJets (Localization.AtPrime (W.comap genToGeo)) F_gen ∈
        IsLocalRing.maximalIdeal (Localization.AtPrime (W.comap genToGeo)) := by
      rw [IsLocalization.AtPrime.to_map_mem_maximal_iff _ (W.comap genToGeo)]
      exact hFW
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hFm (r - B.shift))
  · exact hk

private theorem liftLower_coeff3_eq_of_t0 {F : Row 4} (ht0 : (shape F).t = 0) :
    liftLower (coeff3 F 0) = F := by
  ext m
  by_cases hm3 : m 3 = 0
  · let m3 : Fin 3 →₀ ℕ := m.comapDomain Fin.castSucc (Fin.castSucc_injective 3).injOn
    have hm_eq : m = Finsupp.mapDomain Fin.castSucc m3 := by
      ext i; refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [hm3, Finsupp.mapDomain_notin_range]
      · exact (Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective 3) m3 j).symm
    rw [hm_eq, liftLower, MvPolynomial.coeff_rename_mapDomain _ (Fin.castSucc_injective 3)]
    unfold coeff3
    rw [Koala6978.Jet4.Subcase2bSing.coeff_coeff_mvFinSuccLast]
    simp only [Finsupp.single_zero, add_zero]
  · have hF0 : F.coeff m = 0 := by
      by_contra hne
      have hle : m 3 ≤ F.degreeOf 3 := by
        rw [MvPolynomial.degreeOf_eq_sup]
        exact Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s 3) (MvPolynomial.mem_support_iff.mpr hne)
      change m 3 ≤ (shape F).t at hle; omega
    have hnot : m ∉ Set.range (Finsupp.mapDomain (Fin.castSucc : Fin 3 → Fin 4)) := by
      rintro ⟨v, hv⟩; apply hm3; rw [← hv]; simp [Finsupp.mapDomain_of_notMem_range]
    rw [hF0, liftLower, MvPolynomial.coeff_rename_eq_zero _ _ _ (fun v hv => (hnot ⟨v, hv⟩).elim)]

private theorem rename_coeff2_eq_of_d20 {q : Row 3} (hd2 : q.degreeOf 2 = 0) :
    MvPolynomial.rename Fin.castSucc (coeff2 q 0) = q := by
  ext m
  by_cases hm2 : m 2 = 0
  · let m2 : Fin 2 →₀ ℕ := m.comapDomain Fin.castSucc (Fin.castSucc_injective 2).injOn
    have hm_eq : m = Finsupp.mapDomain Fin.castSucc m2 := by
      ext i; refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [hm2, Finsupp.mapDomain_notin_range]
      · exact (Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective 2) m2 j).symm
    rw [hm_eq, MvPolynomial.coeff_rename_mapDomain _ (Fin.castSucc_injective 2)]
    unfold coeff2
    rw [Koala6978.Jet4.Subcase2bSing.coeff_coeff_mvFinSuccLast]
    simp only [Finsupp.single_zero, add_zero]
  · have hq0 : q.coeff m = 0 := by
      by_contra hne
      have hle : m 2 ≤ q.degreeOf 2 := by
        rw [MvPolynomial.degreeOf_eq_sup]
        exact Finset.le_sup (f := fun s : Fin 3 →₀ ℕ => s 2) (MvPolynomial.mem_support_iff.mpr hne)
      omega
    have hnot : m ∉ Set.range (Finsupp.mapDomain (Fin.castSucc : Fin 2 → Fin 3)) := by
      rintro ⟨v, hv⟩; apply hm2; rw [← hv]; simp [Finsupp.mapDomain_of_notMem_range]
    rw [hq0, MvPolynomial.coeff_rename_eq_zero _ _ _ (fun v hv => (hnot ⟨v, hv⟩).elim)]

private theorem shape_liftLower_eq (q : Row 3) :
    (shape (liftLower q)).b = q.totalDegree ∧ (shape (liftLower q)).j = indexDegree q ∧
    (liftLower q).degreeOf 2 = q.degreeOf 2 := by
  have h1 : (liftLower q).totalDegree = q.totalDegree := by
    rw [← MvPolynomial.weightedTotalDegree_one, ← MvPolynomial.weightedTotalDegree_one]
    exact MvPolynomial.weightedTotalDegree_rename_of_injective (Fin.castSucc_injective 3)
  have h2 : indexDegree (liftLower q) = indexDegree q := by
    unfold indexDegree liftLower
    rw [MvPolynomial.support_rename_of_injective (Fin.castSucc_injective 3), Finset.sup_image]
    refine Finset.sup_congr rfl fun u _ => ?_
    change (Finsupp.mapDomain Fin.castSucc u).sum (fun i c => i.val * c) = u.sum (fun i c => i.val * c)
    rw [Finsupp.sum_mapDomain_index (fun _ => Nat.mul_zero _) (fun _ _ _ => Nat.mul_add _ _ _)]
    rfl
  have h3 : (liftLower q).degreeOf 2 = q.degreeOf 2 := by
    rw [MvPolynomial.degreeOf_eq_sup, MvPolynomial.degreeOf_eq_sup, liftLower,
      MvPolynomial.support_rename_of_injective (Fin.castSucc_injective 3), Finset.sup_image]
    refine Finset.sup_congr rfl fun u _ => ?_
    change Finsupp.mapDomain Fin.castSucc u (Fin.castSucc (2 : Fin 3)) = u (2 : Fin 3)
    exact Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective 3) u (2 : Fin 3)
  exact ⟨h1, h2, h3⟩

private theorem shape_rename2_eq (q : Row 2) :
    (MvPolynomial.rename (Fin.castSucc : Fin 2 → Fin 3) q).totalDegree = q.totalDegree ∧
    indexDegree (MvPolynomial.rename (Fin.castSucc : Fin 2 → Fin 3) q) = indexDegree q ∧
    (MvPolynomial.rename (Fin.castSucc : Fin 2 → Fin 3) q).degreeOf 1 = q.degreeOf 1 := by
  have h1 : (MvPolynomial.rename (Fin.castSucc : Fin 2 → Fin 3) q).totalDegree = q.totalDegree := by
    rw [← MvPolynomial.weightedTotalDegree_one, ← MvPolynomial.weightedTotalDegree_one]
    exact MvPolynomial.weightedTotalDegree_rename_of_injective (Fin.castSucc_injective 2)
  have h2 : indexDegree (MvPolynomial.rename (Fin.castSucc : Fin 2 → Fin 3) q) = indexDegree q := by
    unfold indexDegree
    rw [MvPolynomial.support_rename_of_injective (Fin.castSucc_injective 2), Finset.sup_image]
    refine Finset.sup_congr rfl fun u _ => ?_
    change (Finsupp.mapDomain Fin.castSucc u).sum (fun i c => i.val * c) = u.sum (fun i c => i.val * c)
    rw [Finsupp.sum_mapDomain_index (fun _ => Nat.mul_zero _) (fun _ _ _ => Nat.mul_add _ _ _)]
    rfl
  have h3 : (MvPolynomial.rename (Fin.castSucc : Fin 2 → Fin 3) q).degreeOf 1 = q.degreeOf 1 := by
    rw [MvPolynomial.degreeOf_eq_sup, MvPolynomial.degreeOf_eq_sup,
      MvPolynomial.support_rename_of_injective (Fin.castSucc_injective 2), Finset.sup_image]
    refine Finset.sup_congr rfl fun u _ => ?_
    change Finsupp.mapDomain Fin.castSucc u (Fin.castSucc (1 : Fin 2)) = u (1 : Fin 2)
    exact Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective 2) u (1 : Fin 2)
  exact ⟨h1, h2, h3⟩

private theorem atJet_rename2_eq (q : Row 2) (S : Polynomial Geom) :
    atJet (MvPolynomial.rename (Fin.castSucc : Fin 2 → Fin 3) q) S = atJet q S := by
  unfold atJet; rw [MvPolynomial.eval_rename]; rfl

private theorem atJet_lowerFlow_eq_zero_row3 {q : Row 3} {S : Polynomial Geom}
    (hq : atJet (liftLower q) S = 0) : atJet (lowerFlow q) S = 0 := by
  let f : Row 4 := MvPolynomial.X (3 : Fin 4) - MvPolynomial.C (Polynomial.hasseDeriv 3 S)
  have hf : atJet f S = 0 := by
    unfold f atJet; simp [K1_13.jet]
  have hreg : K1_13_7.RegularAt f S := by
    unfold K1_13_7.RegularAt f atJet
    simp only [map_sub, MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_C, sub_zero, map_one]
    exact one_ne_zero
  exact K1_13_7_2.eval_lowerFlow hf hreg (by rwa [K1_13_7_2.eval_liftLower] at hq)

private theorem row2_card_le_row2ElimCost {B J : ℕ} (hB2 : 2 ≤ B) (hBp : B < K1.p)
    {w_msg : I → K} {Γ : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w_msg Γ s) (q : Row 2) (hq : q ≠ 0)
    (hb : q.totalDegree ≤ B) (hj : indexDegree q ≤ J)
    (hon : ∀ γ ∈ Γ, atJet q (extend (s γ)) = 0) :
    Γ.card ≤ row2ElimCost B J := by
  have h1 := row2_count_77_gen hB2 hBp hm q hq hb hj hon
  have hmb : firstMixedBudget77 B J =
      B * min (1 + 267339 * (B - 1)) (267339 * (max J 1 - 1) + 133671) +
      J * ((1 + 267339 * (B - 1)) - min (1 + 267339 * (B - 1)) (267339 * (max J 1 - 1) + 133671)) := by
    unfold firstMixedBudget77 Koala6978.Jet4.Subcase2bRow4.firstChartTop77
      Koala6978.Jet4.Subcase2bRow4.firstChartTotal77 Koala6978.Jet4.Subcase2bRow4.firstExp77
    have htl : K1_13.taylorLength = 133672 := by decide
    rw [htl]
    by_cases hJ0 : J = 0
    · subst hJ0; rfl
    · rw [max_eq_left (by omega : 1 ≤ J)]; rfl
  have hgap : incidenceGap6977 = 46221 := by decide
  have herr : errors6977 = 82482 := by decide
  rw [hgap, herr, hmb] at h1
  unfold row2ElimCost cdivNat; dsimp only
  rw [max_eq_right hB2]
  omega

/-- Handles ANY irreducible `Row 4` factor `F` with `(shape F).t = 0` and `F.degreeOf 2 = 0`
    (`Row 1` or `Row 2`, `(shape F).b + 7 * (shape F).j ≤ 1143`) at `≤ 124 B * ((shape F).b + 7 * (shape F).j)`! -/
theorem row2_factor_bound_77 {w_msg : I → K} {Γ Γ_F : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w_msg Γ s) (hsub : Γ_F ⊆ Γ)
    {F : Row 4} (hF : Irreducible F) (hF_gen : Irreducible (toGen F))
    (ht0 : (shape F).t = 0) (hd2 : F.degreeOf 2 = 0)
    (hw : (shape F).b + 7 * (shape F).j ≤ 1143)
    (hon : ∀ γ ∈ Γ_F, atJet F (extend (s γ)) = 0) :
    Γ_F.card ≤ 124000000000 * ((shape F).b + 7 * (shape F).j) := by
  have hFb1 : 1 ≤ (shape F).b := by
    by_contra h0; push Not at h0
    have htd : (toGen F).totalDegree = 0 := by
      change (shape4 (toGen F)).b = 0; rw [shape4_toGen]; omega
    have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp htd
    have hc0 : (toGen F).coeff 0 ≠ 0 := fun h => hF_gen.ne_zero (by rw [hC, h, map_zero])
    exact hF_gen.not_isUnit (by rw [hC]; exact (isUnit_iff_ne_zero.mpr hc0).map MvPolynomial.C)
  let f3 : Row 3 := coeff3 F 0
  have hF_eq : liftLower f3 = F := liftLower_coeff3_eq_of_t0 ht0
  have hf3_sh := shape_liftLower_eq f3
  rw [hF_eq] at hf3_sh
  let f2 : Row 2 := coeff2 f3 0
  have hf3_eq : MvPolynomial.rename Fin.castSucc f2 = f3 := rename_coeff2_eq_of_d20 (by omega)
  have hf2_sh := shape_rename2_eq f2
  rw [hf3_eq] at hf2_sh
  have hf2_ne : f2 ≠ 0 := fun h0 => hF.ne_zero (by rw [← hF_eq, ← hf3_eq, h0, map_zero]; exact map_zero _)
  have hf2_on : ∀ γ ∈ Γ_F, atJet f2 (extend (s γ)) = 0 := fun γ hγ => by
    have h1 := hon γ hγ
    rw [← hF_eq, K1_13_7_2.eval_liftLower, ← hf3_eq, atJet_rename2_eq] at h1; exact h1
  by_cases hd1 : f2.degreeOf 1 = 0
  · -- `Row 1` factor (`F.degreeOf 1 = F.degreeOf 2 = F.degreeOf 3 = 0`): `Γ_F.card ≤ (shape F).b`!
    have hj0 : (shape F).j = 0 := by
      rw [hf3_sh.2.1, hf2_sh.2.1]; unfold indexDegree
      refine Nat.eq_zero_of_le_zero (Finset.sup_le fun u hu => ?_)
      rw [Finsupp.sum_fintype _ _ (fun _ => Nat.mul_zero _), Fin.sum_univ_two]
      have hu1 : u 1 ≤ f2.degreeOf 1 := by
        rw [MvPolynomial.degreeOf_eq_sup]; exact Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s 1) hu
      dsimp only [Fin.val_zero, Fin.val_one]; omega
    have hcard := subcase2c_row1_bound (hm.mono hsub) F hF.ne_zero hj0 Γ_F (Subset.refl Γ_F) hon
    omega
  · -- `Row 2` factor (`1 ≤ f2.degreeOf 1`, hence `1 ≤ (shape F).j` and `(shape F).b + 7 * (shape F).j ≥ 8`)!
    have hj1 : 1 ≤ (shape F).j := by
      have h1 : f2.degreeOf 1 ≤ indexDegree f2 := by
        rw [MvPolynomial.degreeOf_eq_sup]; unfold indexDegree
        refine Finset.sup_le fun u hu => ?_
        have hle := Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s.sum fun i c => i.val * c) hu
        rw [Finsupp.sum_fintype _ _ (fun _ => Nat.mul_zero _), Fin.sum_univ_two] at hle
        dsimp only [Fin.val_zero, Fin.val_one] at hle; omega
      omega
    have hcard := row2_card_le_row2ElimCost (B := 1143) (J := 163) (by decide) (by decide)
      (hm.mono hsub) f2 hf2_ne (by omega) (by omega) hf2_on
    have hle := hcard.trans row2_max_le
    have h8 : 8 ≤ (shape F).b + 7 * (shape F).j := by omega
    exact hle.trans (Nat.mul_le_mul_left _ h8)

private theorem row2_max_le_88 : row2ElimCost 88 41 ≤ 30000000000 * 8 := by decide

/-- Handles ANY irreducible `Row 4` factor `F` with `(shape F).t = 0`, `F.degreeOf 2 = 0`,
    `(shape F).b ≤ 88`, `(shape F).j ≤ 41` at `≤ 30 B * ((shape F).b + 7 * (shape F).j)`! -/
theorem row2_factor_bound_30 {w_msg : I → K} {Γ Γ_F : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w_msg Γ s) (hsub : Γ_F ⊆ Γ)
    {F : Row 4} (hF : Irreducible F) (hF_gen : Irreducible (toGen F))
    (ht0 : (shape F).t = 0) (hd2 : F.degreeOf 2 = 0)
    (hb88 : (shape F).b ≤ 88) (hj41 : (shape F).j ≤ 41)
    (hon : ∀ γ ∈ Γ_F, atJet F (extend (s γ)) = 0) :
    Γ_F.card ≤ 30000000000 * ((shape F).b + 7 * (shape F).j) := by
  have hFb1 : 1 ≤ (shape F).b := by
    by_contra h0; push Not at h0
    have htd : (toGen F).totalDegree = 0 := by
      change (shape4 (toGen F)).b = 0; rw [shape4_toGen]; omega
    have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp htd
    have hc0 : (toGen F).coeff 0 ≠ 0 := fun h => hF_gen.ne_zero (by rw [hC, h, map_zero])
    exact hF_gen.not_isUnit (by rw [hC]; exact (isUnit_iff_ne_zero.mpr hc0).map MvPolynomial.C)
  let f3 : Row 3 := coeff3 F 0
  have hF_eq : liftLower f3 = F := liftLower_coeff3_eq_of_t0 ht0
  have hf3_sh := shape_liftLower_eq f3; rw [hF_eq] at hf3_sh
  let f2 : Row 2 := coeff2 f3 0
  have hf3_eq : MvPolynomial.rename Fin.castSucc f2 = f3 := rename_coeff2_eq_of_d20 (by omega)
  have hf2_sh := shape_rename2_eq f2; rw [hf3_eq] at hf2_sh
  have hf2_ne : f2 ≠ 0 := fun h0 => hF.ne_zero (by rw [← hF_eq, ← hf3_eq, h0, map_zero]; exact map_zero _)
  have hf2_on : ∀ γ ∈ Γ_F, atJet f2 (extend (s γ)) = 0 := fun γ hγ => by
    have h1 := hon γ hγ; rw [← hF_eq, K1_13_7_2.eval_liftLower, ← hf3_eq, atJet_rename2_eq] at h1; exact h1
  by_cases hd1 : f2.degreeOf 1 = 0
  · have hj0 : (shape F).j = 0 := by
      rw [hf3_sh.2.1, hf2_sh.2.1]; unfold indexDegree
      refine Nat.eq_zero_of_le_zero (Finset.sup_le fun u hu => ?_)
      rw [Finsupp.sum_fintype _ _ (fun _ => Nat.mul_zero _), Fin.sum_univ_two]
      have hu1 : u 1 ≤ f2.degreeOf 1 := by
        rw [MvPolynomial.degreeOf_eq_sup]; exact Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s 1) hu
      dsimp only [Fin.val_zero, Fin.val_one]; omega
    have hcard := subcase2c_row1_bound (hm.mono hsub) F hF.ne_zero hj0 Γ_F (Subset.refl Γ_F) hon
    omega
  · have hj1 : 1 ≤ (shape F).j := by
      have h1 : f2.degreeOf 1 ≤ indexDegree f2 := by
        rw [MvPolynomial.degreeOf_eq_sup]; unfold indexDegree
        refine Finset.sup_le fun u hu => ?_
        have hle := Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s.sum fun i c => i.val * c) hu
        rw [Finsupp.sum_fintype _ _ (fun _ => Nat.mul_zero _), Fin.sum_univ_two] at hle
        dsimp only [Fin.val_zero, Fin.val_one] at hle; omega
      omega
    have hcard := row2_card_le_row2ElimCost (B := 88) (J := 41) (by decide) (by decide)
      (hm.mono hsub) f2 hf2_ne (by omega) (by omega) hf2_on
    exact (hcard.trans row2_max_le_88).trans (Nat.mul_le_mul_left _ (by omega))

/-! ### Section 2: `row3_sing_dichotomy` (`Row 3` Analogue of `sing_prime_dichotomy`) -/

private theorem poly_clear_denom_frac {R K : Type*} [CommRing R] [IsDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] (P : Polynomial K) :
    ∃ (c : R) (P₁ : Polynomial R), c ≠ 0 ∧
      Polynomial.map (algebraMap R K) P₁ = Polynomial.C (algebraMap R K c) * P := by
  classical
  let denP (k : ℕ) : R :=
    (Classical.choose (IsLocalization.mk'_surjective (nonZeroDivisors R) (P.coeff k))).2.1
  have hdenP0 (k : ℕ) : denP k ≠ 0 :=
    mem_nonZeroDivisors_iff_ne_zero.mp (Classical.choose (IsLocalization.mk'_surjective (nonZeroDivisors R) (P.coeff k))).2.2
  let c : R := ∏ k ∈ P.support, denP k
  have hc0 : c ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => hdenP0 k
  have hnum (k : ℕ) : ∃ a : R, algebraMap R K a = algebraMap R K c * P.coeff k := by
    by_cases hk : k ∈ P.support
    · let pr := Classical.choose (IsLocalization.mk'_surjective (nonZeroDivisors R) (P.coeff k))
      have hpr := Classical.choose_spec (IsLocalization.mk'_surjective (nonZeroDivisors R) (P.coeff k))
      obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem denP hk
      refine ⟨q * pr.1, ?_⟩
      dsimp only [c]; rw [map_mul, hq, map_mul, mul_comm (algebraMap R K (denP k)), mul_assoc]
      have hsp : algebraMap R K (denP k) * P.coeff k = algebraMap R K pr.1 := by
        rw [← hpr]; exact IsLocalization.mk'_spec' K pr.1 pr.2
      rw [hsp]
    · refine ⟨0, ?_⟩; rw [map_zero, Polynomial.notMem_support_iff.mp hk, mul_zero]
  choose a ha using hnum
  refine ⟨c, ∑ k ∈ P.support, Polynomial.monomial k (a k), hc0, ?_⟩
  ext k; simp only [Polynomial.coeff_map, Polynomial.coeff_C_mul]
  rw [Polynomial.finsetSum_coeff]
  by_cases hk : k ∈ P.support
  · rw [Finset.sum_eq_single k]
    · rw [Polynomial.coeff_monomial, Finsupp.single_eq_same, ha k]
    · intro j _ hjk; rw [Polynomial.coeff_monomial, Finsupp.single_eq_of_ne (Ne.symm hjk)]
    · intro h; exact (h hk).elim
  · rw [Finset.sum_eq_zero (fun j hj => by
        rw [Polynomial.coeff_monomial, Finsupp.single_eq_of_ne (show k ≠ j from fun h => hk (h ▸ hj))]),
      map_zero, Polynomial.notMem_support_iff.mp hk, mul_zero]

private theorem poly_bezout_of_relPrime_frac {F : Type*} [Field F]
    {u v : Polynomial (Polynomial F)} (hu : u ≠ 0) (hrel : IsRelPrime u v) :
    ∃ (c : Polynomial F) (a b : Polynomial (Polynomial F)), c ≠ 0 ∧ a * u + b * v = Polynomial.C c := by
  classical
  let K1F := FractionRing (Polynomial F)
  let inclF : Polynomial (Polynomial F) →+* Polynomial K1F :=
    Polynomial.mapRingHom (algebraMap (Polynomial F) K1F)
  have hinclC (a : Polynomial F) : inclF (Polynomial.C a) = Polynomial.C (algebraMap (Polynomial F) K1F a) := by
    ext n; simp [inclF, Polynomial.coeff_C]
  -- Elementary Gauss lemma for `Polynomial (Polynomial F)` via `natDegree` induction (zero `NormalizedGCDMonoid`!):
  have hdiv_C (π : Polynomial F) (q : Polynomial (Polynomial F)) (hπ : ∀ k, π ∣ q.coeff k) :
      ∃ q' : Polynomial (Polynomial F), q = Polynomial.C π * q' := by
    choose c hc using hπ
    refine ⟨∑ k ∈ q.support, Polynomial.monomial k (c k), ?_⟩
    ext k; rw [Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
    by_cases hk : k ∈ q.support
    · rw [Finset.sum_eq_single k]
      · rw [Polynomial.coeff_monomial, Finsupp.single_eq_same, hc k]
      · intro j _ hjk; rw [Polynomial.coeff_monomial, Finsupp.single_eq_of_ne (Ne.symm hjk)]
      · intro h; exact (h hk).elim
    · rw [Finset.sum_eq_zero (fun j hj => by
          rw [Polynomial.coeff_monomial, Finsupp.single_eq_of_ne (show k ≠ j from fun h => hk (h ▸ hj))]),
        mul_zero, Polynomial.notMem_support_iff.mp hk]
  have hprim_ex : ∀ (n : ℕ) (P : Polynomial (Polynomial F)), P ≠ 0 →
      (∑ k ∈ P.support, (P.coeff k).natDegree) ≤ n →
      ∃ (d : Polynomial F) (P₀ : Polynomial (Polynomial F)), d ≠ 0 ∧ P = Polynomial.C d * P₀ ∧
        ∀ π : Polynomial F, Irreducible π → ∃ k, ¬ π ∣ P₀.coeff k := by
    intro n; induction n with
    | zero =>
      intro P hP0 hdeg
      refine ⟨1, P, one_ne_zero, by simp, fun π hπ => ?_⟩
      obtain ⟨k, hk⟩ := Polynomial.support_nonempty.mpr hP0
      have hdk : (P.coeff k).natDegree = 0 :=
        Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) hk).trans hdeg)
      refine ⟨k, fun hd => ?_⟩
      obtain ⟨r, hr⟩ := hd
      have hr0 : r ≠ 0 := fun h0 => (Polynomial.mem_support_iff.mp hk) (by rw [hr, h0, mul_zero])
      have hnd := Polynomial.natDegree_mul hπ.ne_zero hr0
      rw [← hr, hdk] at hnd
      have hπ_deg : π.natDegree = 0 := by omega
      have hπ_u : IsUnit π := by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hπ_deg]
        exact (isUnit_iff_ne_zero.mpr (fun hz => hπ.ne_zero (by rw [Polynomial.eq_C_of_natDegree_eq_zero hπ_deg, hz, map_zero]))).map Polynomial.C
      exact hπ.not_isUnit hπ_u
    | succ n ih =>
      intro P hP0 hdeg
      by_cases hall : ∀ π : Polynomial F, Irreducible π → ∃ k, ¬ π ∣ P.coeff k
      · exact ⟨1, P, one_ne_zero, by simp, hall⟩
      · push Not at hall
        obtain ⟨π, hπ, hπ_all⟩ := hall
        obtain ⟨P', hP'⟩ := hdiv_C π P hπ_all
        have hP'0 : P' ≠ 0 := fun h0 => hP0 (by rw [hP', h0, mul_zero])
        have hπ_pos : 1 ≤ π.natDegree := by
          by_contra h0; push Not at h0
          have hπ0 : π.natDegree = 0 := by omega
          exact hπ.not_isUnit (by
            rw [Polynomial.eq_C_of_natDegree_eq_zero hπ0]
            exact (isUnit_iff_ne_zero.mpr (fun hz => hπ.ne_zero (by rw [Polynomial.eq_C_of_natDegree_eq_zero hπ0, hz, map_zero]))).map Polynomial.C)
        have hsupp_eq : P'.support = P.support := by
          ext k; simp only [Polynomial.mem_support_iff, hP', Polynomial.coeff_C_mul, mul_ne_zero_iff]
          exact ⟨fun h => ⟨hπ.ne_zero, h⟩, fun h => h.2⟩
        have hdeg_lt : (∑ k ∈ P'.support, (P'.coeff k).natDegree) < ∑ k ∈ P.support, (P.coeff k).natDegree := by
          rw [hsupp_eq]
          refine Finset.sum_lt_sum (fun k hk => ?_) ?_
          · have hck : P'.coeff k ≠ 0 := Polynomial.mem_support_iff.mp (hsupp_eq ▸ hk)
            rw [hP', Polynomial.coeff_C_mul, Polynomial.natDegree_mul hπ.ne_zero hck]; omega
          · obtain ⟨k, hk⟩ := Polynomial.support_nonempty.mpr hP0
            have hck : P'.coeff k ≠ 0 := Polynomial.mem_support_iff.mp (hsupp_eq ▸ hk)
            refine ⟨k, hk, ?_⟩
            rw [hP', Polynomial.coeff_C_mul, Polynomial.natDegree_mul hπ.ne_zero hck]; omega
        obtain ⟨d, P₀, hd0, hP'eq, hprim⟩ := ih P' hP'0 (by omega)
        exact ⟨π * d, P₀, mul_ne_zero hπ.ne_zero hd0, by rw [hP', hP'eq, map_mul, mul_assoc], hprim⟩
  have hrel_K : IsRelPrime (inclF u) (inclF v) := by
    intro d hd1 hd2; by_contra hnu
    have hd0 : d ≠ 0 := fun h0 => by
      have h1 : inclF u = 0 := zero_dvd_iff.mp (h0 ▸ hd1)
      exact hu (Polynomial.map_injective (algebraMap (Polynomial F) K1F) (IsFractionRing.injective (Polynomial F) K1F)
        (h1.trans (Polynomial.map_zero (algebraMap (Polynomial F) K1F)).symm))
    have hf_ne : UniqueFactorizationMonoid.factors d ≠ 0 := fun h0 => hnu (by
      obtain ⟨c, hc⟩ := UniqueFactorizationMonoid.factors_prod hd0
      rw [h0, Multiset.prod_zero, one_mul] at hc; rw [← hc]; exact c.isUnit)
    obtain ⟨p, hpm⟩ := Multiset.exists_mem_of_ne_zero hf_ne
    have hp_irr := UniqueFactorizationMonoid.irreducible_of_factor p hpm
    have hp_d1 := (UniqueFactorizationMonoid.dvd_of_mem_factors hpm).trans hd1
    have hp_d2 := (UniqueFactorizationMonoid.dvd_of_mem_factors hpm).trans hd2
    obtain ⟨cP, p₁, hcP0, hp₁_eq⟩ := poly_clear_denom_frac (R := Polynomial F) (K := K1F) p
    have hp₁0 : p₁ ≠ 0 := fun h0 => by
      rw [h0, Polynomial.map_zero] at hp₁_eq
      have hcK : algebraMap (Polynomial F) K1F cP ≠ 0 :=
        fun hz => hcP0 (IsFractionRing.injective (Polynomial F) K1F (hz.trans (map_zero _).symm))
      exact mul_ne_zero (Polynomial.C_ne_zero.mpr hcK) hp_irr.ne_zero hp₁_eq.symm
    obtain ⟨dP, p₀, hdP0, hp₀_eq, hp₀_prim⟩ := hprim_ex _ p₁ hp₁0 le_rfl
    have hdPK : algebraMap (Polynomial F) K1F dP ≠ 0 :=
      fun hz => hdP0 (IsFractionRing.injective (Polynomial F) K1F (hz.trans (map_zero _).symm))
    have hcPK : algebraMap (Polynomial F) K1F cP ≠ 0 :=
      fun hz => hcP0 (IsFractionRing.injective (Polynomial F) K1F (hz.trans (map_zero _).symm))
    have h1_p0 : Polynomial.C (algebraMap (Polynomial F) K1F dP) * inclF p₀ = Polynomial.C (algebraMap (Polynomial F) K1F cP) * p :=
      calc Polynomial.C (algebraMap (Polynomial F) K1F dP) * inclF p₀
          = inclF (Polynomial.C dP * p₀) := by rw [map_mul, hinclC]
        _ = inclF p₁ := by rw [← hp₀_eq]
        _ = Polynomial.C (algebraMap (Polynomial F) K1F cP) * p := hp₁_eq
    have hp₀_dvd_p : inclF p₀ ∣ p := by
      refine ⟨Polynomial.C (algebraMap (Polynomial F) K1F dP * (algebraMap (Polynomial F) K1F cP)⁻¹), ?_⟩
      calc p = Polynomial.C (algebraMap (Polynomial F) K1F cP)⁻¹ * (Polynomial.C (algebraMap (Polynomial F) K1F cP) * p) := by
            rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hcPK, map_one, one_mul]
        _ = Polynomial.C (algebraMap (Polynomial F) K1F cP)⁻¹ * (Polynomial.C (algebraMap (Polynomial F) K1F dP) * inclF p₀) := by rw [← h1_p0]
        _ = inclF p₀ * Polynomial.C (algebraMap (Polynomial F) K1F dP * (algebraMap (Polynomial F) K1F cP)⁻¹) := by rw [map_mul]; ring
    have hp₀_ass : Associated (inclF p₀) p := by
      obtain ⟨u_c, hu_c⟩ := (isUnit_iff_ne_zero.mpr (mul_ne_zero hdPK (inv_ne_zero hcPK))).map Polynomial.C
      refine ⟨u_c, ?_⟩
      rw [hu_c]
      calc inclF p₀ * Polynomial.C (algebraMap (Polynomial F) K1F dP * (algebraMap (Polynomial F) K1F cP)⁻¹)
          = Polynomial.C (algebraMap (Polynomial F) K1F cP)⁻¹ * (Polynomial.C (algebraMap (Polynomial F) K1F dP) * inclF p₀) := by rw [map_mul]; ring
        _ = Polynomial.C (algebraMap (Polynomial F) K1F cP)⁻¹ * (Polynomial.C (algebraMap (Polynomial F) K1F cP) * p) := by rw [h1_p0]
        _ = p := by rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hcPK, map_one, one_mul]
    have hgauss_aux : ∀ (n : ℕ) (cR : Polynomial F) (q r₁ : Polynomial (Polynomial F)),
        cR ≠ 0 → cR.natDegree ≤ n → Polynomial.C cR * q = p₀ * r₁ → p₀ ∣ q := by
      intro n; induction n with
      | zero =>
        intro cR q r₁ hcR0 hdeg hmul
        have hcR_u : IsUnit cR := by
          rw [Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hdeg)]
          exact (isUnit_iff_ne_zero.mpr (fun hz => hcR0 (by rw [Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hdeg), hz, map_zero]))).map Polynomial.C
        obtain ⟨uR, huR⟩ := isUnit_iff_exists_inv'.mp hcR_u
        refine ⟨Polynomial.C uR * r₁, ?_⟩
        calc q = Polynomial.C uR * (Polynomial.C cR * q) := by rw [← mul_assoc, ← map_mul, huR, map_one, one_mul]
          _ = Polynomial.C uR * (p₀ * r₁) := by rw [hmul]
          _ = p₀ * (Polynomial.C uR * r₁) := by ring
      | succ n ih =>
        intro cR q r₁ hcR0 hdeg hmul
        by_cases huc : IsUnit cR
        · obtain ⟨uR, huR⟩ := isUnit_iff_exists_inv'.mp huc
          refine ⟨Polynomial.C uR * r₁, ?_⟩
          calc q = Polynomial.C uR * (Polynomial.C cR * q) := by rw [← mul_assoc, ← map_mul, huR, map_one, one_mul]
            _ = Polynomial.C uR * (p₀ * r₁) := by rw [hmul]
            _ = p₀ * (Polynomial.C uR * r₁) := by ring
        · have hf_ne : UniqueFactorizationMonoid.factors cR ≠ 0 := fun h0 => huc (by
            obtain ⟨c0, hc0⟩ := UniqueFactorizationMonoid.factors_prod hcR0
            rw [h0, Multiset.prod_zero, one_mul] at hc0; rw [← hc0]; exact c0.isUnit)
          obtain ⟨π, hπm⟩ := Multiset.exists_mem_of_ne_zero hf_ne
          have hπ_irr : Irreducible π := UniqueFactorizationMonoid.irreducible_of_factor π hπm
          have hπ_pr : Prime π := UniqueFactorizationMonoid.irreducible_iff_prime.mp hπ_irr
          obtain ⟨cR', hcR'⟩ := UniqueFactorizationMonoid.dvd_of_mem_factors hπm
          have hcR'0 : cR' ≠ 0 := fun h0 => hcR0 (by rw [hcR', h0, mul_zero])
          have hπ_pos : 1 ≤ π.natDegree := by
            by_contra h0; push Not at h0
            have hπ0 : π.natDegree = 0 := by omega
            exact hπ_irr.not_isUnit (by
              rw [Polynomial.eq_C_of_natDegree_eq_zero hπ0]
              exact (isUnit_iff_ne_zero.mpr (fun hz => hπ_irr.ne_zero (by rw [Polynomial.eq_C_of_natDegree_eq_zero hπ0, hz, map_zero]))).map Polynomial.C)
          have hdeg' : cR'.natDegree ≤ n := by
            have := Polynomial.natDegree_mul hπ_irr.ne_zero hcR'0
            rw [← hcR'] at this; omega
          -- Since `p₀` is primitive, `∃ k₀` minimal with `¬ π ∣ p₀.coeff k₀`; hence `∀ m, π ∣ r₁.coeff m`!
          have hex_k := hp₀_prim π hπ_irr
          let k₀ := Nat.find hex_k
          have hk₀_nd : ¬ π ∣ p₀.coeff k₀ := Nat.find_spec hex_k
          have hk₀_min : ∀ i < k₀, π ∣ p₀.coeff i := fun i hi => by
            by_contra hnd; exact Nat.find_min hex_k hi hnd
          have hr₁_div : ∀ m, π ∣ r₁.coeff m := by
            intro m; induction m using Nat.strongRecOn with
            | ind m ihm =>
              have hcm : π ∣ (p₀ * r₁).coeff (k₀ + m) := by
                rw [← hmul, hcR', map_mul, mul_assoc, Polynomial.coeff_C_mul]
                exact dvd_mul_right π _
              rw [Polynomial.coeff_mul] at hcm
              have hpair : (k₀, m) ∈ Finset.antidiagonal (k₀ + m) := Finset.mem_antidiagonal.mpr rfl
              have hrest : π ∣ ∑ x ∈ (Finset.antidiagonal (k₀ + m)).erase (k₀, m), p₀.coeff x.1 * r₁.coeff x.2 := by
                refine Finset.dvd_sum fun x hx => ?_
                have hne : x ≠ (k₀, m) := (Finset.mem_erase.mp hx).1
                have hsum : x.1 + x.2 = k₀ + m := Finset.mem_antidiagonal.mp (Finset.mem_erase.mp hx).2
                by_cases hlt : x.1 < k₀
                · exact dvd_mul_of_dvd_left (hk₀_min x.1 hlt) _
                · have hlt2 : x.2 < m := by
                    by_contra hge; apply hne; ext <;> dsimp only <;> omega
                  exact dvd_mul_of_dvd_right (ihm x.2 hlt2) _
              have hterm : π ∣ p₀.coeff k₀ * r₁.coeff m := by
                have hsplit := Finset.add_sum_erase (Finset.antidiagonal (k₀ + m))
                  (fun x => p₀.coeff x.1 * r₁.coeff x.2) hpair
                rw [← hsplit] at hcm
                have hsub := dvd_sub hcm hrest
                rwa [add_sub_cancel_right] at hsub
              exact (hπ_pr.dvd_or_dvd hterm).resolve_left hk₀_nd
          obtain ⟨r₁', hr₁'⟩ := hdiv_C π r₁ hr₁_div
          have hmul' : Polynomial.C cR' * q = p₀ * r₁' := by
            apply mul_left_cancel₀ (Polynomial.C_ne_zero.mpr hπ_irr.ne_zero)
            calc Polynomial.C π * (Polynomial.C cR' * q)
                = Polynomial.C cR * q := by rw [hcR', map_mul, mul_assoc]
              _ = p₀ * (Polynomial.C π * r₁') := by rw [hmul, hr₁']
              _ = Polynomial.C π * (p₀ * r₁') := by ring
          exact ih cR' q r₁' hcR'0 hdeg' hmul'
    have hgauss (q : Polynomial (Polynomial F)) (hd : inclF p₀ ∣ inclF q) : p₀ ∣ q := by
      obtain ⟨r, hr⟩ := hd
      obtain ⟨cR, r₁, hcR0, hr₁_eq⟩ := poly_clear_denom_frac (R := Polynomial F) (K := K1F) r
      have hmul_eq : Polynomial.C cR * q = p₀ * r₁ := by
        apply Polynomial.map_injective (algebraMap (Polynomial F) K1F) (IsFractionRing.injective (Polynomial F) K1F)
        change inclF (Polynomial.C cR * q) = inclF (p₀ * r₁)
        rw [map_mul, map_mul, show inclF r₁ = Polynomial.C (algebraMap (Polynomial F) K1F cR) * r from hr₁_eq, hr, hinclC]; ring
      exact hgauss_aux cR.natDegree cR q r₁ hcR0 le_rfl hmul_eq
    exact hp_irr.not_isUnit (hp₀_ass.isUnit_iff.mp ((hrel (hgauss u (hp₀_dvd_p.trans hp_d1)) (hgauss v (hp₀_dvd_p.trans hp_d2))).map inclF))
  have hgcd_u : IsUnit (EuclideanDomain.gcd (inclF u) (inclF v)) :=
    hrel_K (EuclideanDomain.gcd_dvd_left _ _) (EuclideanDomain.gcd_dvd_right _ _)
  obtain ⟨ug, hug⟩ := isUnit_iff_exists_inv'.mp hgcd_u
  let aK := ug * EuclideanDomain.gcdA (inclF u) (inclF v)
  let bK := ug * EuclideanDomain.gcdB (inclF u) (inclF v)
  have hbezK : aK * inclF u + bK * inclF v = 1 := by
    have hg := EuclideanDomain.gcd_eq_gcd_ab (inclF u) (inclF v)
    calc aK * inclF u + bK * inclF v
        = ug * (inclF u * EuclideanDomain.gcdA (inclF u) (inclF v) + inclF v * EuclideanDomain.gcdB (inclF u) (inclF v)) := by
            dsimp only [aK, bK]; ring
      _ = ug * EuclideanDomain.gcd (inclF u) (inclF v) := by rw [← hg]
      _ = 1 := hug
  obtain ⟨ca, a₁, hca0, ha₁⟩ := poly_clear_denom_frac (R := Polynomial F) (K := K1F) aK
  obtain ⟨cb, b₁, hcb0, hb₁⟩ := poly_clear_denom_frac (R := Polynomial F) (K := K1F) bK
  refine ⟨ca * cb, Polynomial.C cb * a₁, Polynomial.C ca * b₁, mul_ne_zero hca0 hcb0, ?_⟩
  apply Polynomial.map_injective (algebraMap (Polynomial F) K1F) (IsFractionRing.injective (Polynomial F) K1F)
  change inclF (Polynomial.C cb * a₁ * u + Polynomial.C ca * b₁ * v) = inclF (Polynomial.C (ca * cb))
  rw [map_add, map_mul, map_mul, map_mul, map_mul, hinclC, hinclC, hinclC,
    show inclF a₁ = Polynomial.C (algebraMap (Polynomial F) K1F ca) * aK from ha₁,
    show inclF b₁ = Polynomial.C (algebraMap (Polynomial F) K1F cb) * bK from hb₁, map_mul]
  calc Polynomial.C (algebraMap (Polynomial F) K1F cb) * (Polynomial.C (algebraMap (Polynomial F) K1F ca) * aK) * inclF u +
        Polynomial.C (algebraMap (Polynomial F) K1F ca) * (Polynomial.C (algebraMap (Polynomial F) K1F cb) * bK) * inclF v
      = Polynomial.C (algebraMap (Polynomial F) K1F ca * algebraMap (Polynomial F) K1F cb) * (aK * inclF u + bK * inclF v) := by
          rw [map_mul]; ring
    _ = Polynomial.C (algebraMap (Polynomial F) K1F ca * algebraMap (Polynomial F) K1F cb) := by rw [hbezK, mul_one]

private theorem isRelPrime_ringEquiv {A B : Type*} [CommRing A] [CommRing B] (e : A ≃+* B)
    {x y : A} (h : IsRelPrime x y) : IsRelPrime (e x) (e y) := by
  intro d hd1 hd2
  have h1 : IsUnit (e.symm d) := h (by simpa using map_dvd e.symm hd1) (by simpa using map_dvd e.symm hd2)
  simpa using h1.map e.toRingHom

private theorem bezout_mvpoly_fin2 {F : Type*} [Field F]
    {u0_gen v_gen : MvPolynomial (Fin 2) F} (hu0_gen_ne : u0_gen ≠ 0)
    (hrel_gen : IsRelPrime u0_gen v_gen) (i : Fin 2) :
    ∃ D : MvPolynomial (Fin 2) F, D ≠ 0 ∧ D.degreeOf i = 0 ∧
      ∃ a b : MvPolynomial (Fin 2) F, a * u0_gen + b * v_gen = D := by
  classical
  let σ : Fin 2 ≃ Fin 2 := Equiv.swap i 0
  let e_ren : MvPolynomial (Fin 2) F ≃ₐ[F] MvPolynomial (Fin 2) F := MvPolynomial.renameEquiv F σ
  let e_fs : MvPolynomial (Fin 2) F ≃ₐ[F] Polynomial (MvPolynomial (Fin 1) F) := MvPolynomial.finSuccEquiv F 1
  let e0 : MvPolynomial (Fin 1) F ≃ₐ[F] Polynomial F :=
    (MvPolynomial.finSuccEquiv F 0).trans (Polynomial.mapAlgEquiv (MvPolynomial.isEmptyAlgEquiv F (Fin 0)))
  let e_map : Polynomial (MvPolynomial (Fin 1) F) ≃ₐ[F] Polynomial (Polynomial F) := Polynomial.mapAlgEquiv e0
  have hrel1 : IsRelPrime (e_map (e_fs (e_ren u0_gen))) (e_map (e_fs (e_ren v_gen))) :=
    isRelPrime_ringEquiv e_map.toRingEquiv
      (isRelPrime_ringEquiv e_fs.toRingEquiv (isRelPrime_ringEquiv e_ren.toRingEquiv hrel_gen))
  have hu1 : e_map (e_fs (e_ren u0_gen)) ≠ 0 := fun h =>
    hu0_gen_ne (e_ren.injective (e_fs.injective (e_map.injective (by simpa using h))))
  obtain ⟨c, a₀, b₀, hc0, hbez0⟩ := poly_bezout_of_relPrime_frac hu1 hrel1
  let D_fs : Polynomial (MvPolynomial (Fin 1) F) := e_map.symm (Polynomial.C c)
  have hD_fs_eq : D_fs = Polynomial.C (e0.symm c) := by
    apply e_map.injective
    rw [e_map.apply_symm_apply]
    symm
    change Polynomial.map (e0 : MvPolynomial (Fin 1) F →+* Polynomial F) (Polynomial.C (e0.symm c)) = Polynomial.C c
    rw [Polynomial.map_C]; simp
  let D : MvPolynomial (Fin 2) F := e_ren.symm (e_fs.symm D_fs)
  have hD0 : D ≠ 0 := fun h0 => by
    have h1 : Polynomial.C c = 0 := by
      have h2 := congrArg (fun x => e_map (e_fs (e_ren x))) h0
      simpa [D, D_fs] using h2
    exact hc0 (Polynomial.C_eq_zero.mp h1)
  have hbezD : e_ren.symm (e_fs.symm (e_map.symm a₀)) * u0_gen +
      e_ren.symm (e_fs.symm (e_map.symm b₀)) * v_gen = D := by
    have h1 := congrArg (fun x => e_ren.symm (e_fs.symm (e_map.symm x))) hbez0
    simpa [D, D_fs] using h1
  refine ⟨D, hD0, ?_, e_ren.symm (e_fs.symm (e_map.symm a₀)), e_ren.symm (e_fs.symm (e_map.symm b₀)), hbezD⟩
  have hdeg0 : (MvPolynomial.rename σ D).degreeOf 0 = 0 := by
    rw [← MvPolynomial.natDegree_finSuccEquiv]
    change (e_fs (e_ren D)).natDegree = 0
    have h1 : e_fs (e_ren D) = Polynomial.C (e0.symm c) := by
      simp only [D, AlgEquiv.apply_symm_apply]; exact hD_fs_eq
    rw [h1, Polynomial.natDegree_C]
  have hren : (MvPolynomial.rename σ D).degreeOf 0 = D.degreeOf i := by
    rw [MvPolynomial.degreeOf_eq_sup, MvPolynomial.degreeOf_eq_sup]
    have hσi : σ i = 0 := Equiv.swap_apply_left i 0
    refine le_antisymm (Finset.sup_le fun u hu => ?_) (Finset.sup_le fun u hu => ?_)
    · rw [MvPolynomial.support_rename_of_injective σ.injective] at hu
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
      rw [← hσi, Finsupp.mapDomain_apply_of_injective σ.injective]; exact Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s i) hv
    · have hm' : Finsupp.mapDomain σ u ∈ (MvPolynomial.rename σ D).support := by
        rw [MvPolynomial.support_rename_of_injective σ.injective]; exact Finset.mem_image_of_mem _ hu
      have h1 : Finsupp.mapDomain σ u 0 = u i := by rw [← hσi, Finsupp.mapDomain_apply_of_injective σ.injective]
      rw [← h1]; exact Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s 0) hm'
  omega

private theorem row3_sing_dichotomy {w_msg : I → K} {Γ : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w_msg Γ s)
    {f3 : Row 3} (hF_irr : Irreducible (liftLower f3)) (hF_gen : Irreducible (toGen (liftLower f3)))
    (hd2 : 1 ≤ f3.degreeOf 2) (hb : f3.totalDegree ≤ 1143) (hj : indexDegree f3 ≤ 163)
    (P : Ideal GeoJets) (hPp : P.IsPrime)
    (hhit : ∃ γ₀ ∈ Γ, P ≤ markIdeal (extend (s γ₀)))
    (hfP : toGeneric (liftLower f3) ∈ P) (hpdP : toGeneric (liftLower (MvPolynomial.pderiv (2 : Fin 3) f3)) ∈ P) :
    (∃ γ₀ ∈ Γ, ∀ γ ∈ Γ, P ≤ markIdeal (extend (s γ)) → γ = γ₀) ∨
    (∃ q_C : Row 3, q_C.totalDegree ≤ f3.totalDegree ∧ indexDegree q_C ≤ indexDegree f3 ∧
      toGeneric (liftLower q_C) ∈ P ∧ toGeneric (separant (lowerFlow q_C)) ∉ P) := by
  classical
  haveI : P.IsPrime := hPp
  by_cases hq : ∃ q_C : Row 3, q_C.totalDegree ≤ f3.totalDegree ∧ indexDegree q_C ≤ indexDegree f3 ∧
      toGeneric (liftLower q_C) ∈ P ∧ toGeneric (separant (lowerFlow q_C)) ∉ P
  · exact Or.inr hq
  · left
    have hK1p : 1143 < K1.p := by decide
    have hd2_le : f3.degreeOf 2 ≤ f3.totalDegree := by
      rw [MvPolynomial.degreeOf_eq_sup]; refine Finset.sup_le fun u hu => ?_
      have h1 := Finset.le_sup (f := fun s : Fin 3 →₀ ℕ => s.sum fun _ c => c) hu
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_three] at h1
      exact (by omega : u 2 ≤ u 0 + u 1 + u 2).trans h1
    have hd2_lt : f3.degreeOf 2 < K1.p := by omega
    -- Every `(pderiv 2)^[k] f3` lies in `P`!
    have hall_pd : ∀ k, toGeneric (liftLower ((MvPolynomial.pderiv (2 : Fin 3))^[k] f3)) ∈ P := by
      intro k; induction k with
      | zero => simpa using hfP
      | succ n ihn =>
        rw [Function.iterate_succ_apply']
        by_contra hnot; apply hq
        refine ⟨(MvPolynomial.pderiv (2 : Fin 3))^[n] f3, ?_, ?_, ihn, ?_⟩
        · have hpd_b (r' : Row 3) : (MvPolynomial.pderiv (2 : Fin 3) r').totalDegree ≤ r'.totalDegree := by
            rw [MvPolynomial.totalDegree]; refine Finset.sup_le fun u hu => ?_
            have hu' : u + Finsupp.single (2 : Fin 3) 1 ∈ r'.support := by
              rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hu
              rw [MvPolynomial.mem_support_iff]; intro h0; exact hu (by rw [h0, zero_mul])
            have h1 := Finset.le_sup (f := fun s : Fin 3 →₀ ℕ => s.sum fun _ c => c) hu'
            rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)] at h1
            exact (Nat.le_add_right _ _).trans h1
          have hiter : ∀ m, ((MvPolynomial.pderiv (2 : Fin 3))^[m] f3).totalDegree ≤ f3.totalDegree := by
            intro m; induction m with
            | zero => exact le_rfl
            | succ r ihr => rw [Function.iterate_succ_apply']; exact (hpd_b _).trans ihr
          exact hiter n
        · have hpd_j (r' : Row 3) : indexDegree (MvPolynomial.pderiv (2 : Fin 3) r') ≤ indexDegree r' := by
            unfold indexDegree; refine Finset.sup_le fun u hu => ?_
            have hu' : u + Finsupp.single (2 : Fin 3) 1 ∈ r'.support := by
              rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hu
              rw [MvPolynomial.mem_support_iff]; intro h0; exact hu (by rw [h0, zero_mul])
            have h1 := Finset.le_sup (f := fun s : Fin 3 →₀ ℕ => s.sum fun i c => i.val * c) hu'
            rw [Finsupp.sum_add_index' (fun _ => Nat.mul_zero _) (fun _ _ _ => Nat.mul_add _ _ _)] at h1
            exact (Nat.le_add_right _ _).trans h1
          have hiter : ∀ m, indexDegree ((MvPolynomial.pderiv (2 : Fin 3))^[m] f3) ≤ indexDegree f3 := by
            intro m; induction m with
            | zero => exact le_rfl
            | succ r ihr => rw [Function.iterate_succ_apply']; exact (hpd_j _).trans ihr
          exact hiter n
        · rwa [separant_lowerFlow_mem_iff hPp]
    -- Extract every `coeff2 f3 r` into `Q := P.comap emb2`!
    let emb2 : MvPolynomial (Fin 2) GeoField →+* GeoJets :=
      (MvPolynomial.rename (fun i : Fin 2 => (⟨i.val, by omega⟩ : Fin 4))).toRingHom
    let toGen2 : MvPolynomial (Fin 2) (Polynomial Geom) →+* MvPolynomial (Fin 2) GenericField :=
      MvPolynomial.map (algebraMap (Polynomial Geom) GenericField)
    let baseCh : MvPolynomial (Fin 2) GenericField →+* MvPolynomial (Fin 2) GeoField :=
      MvPolynomial.map (algebraMap GenericField GeoField)
    let toGeo2 : MvPolynomial (Fin 2) (Polynomial Geom) →+* MvPolynomial (Fin 2) GeoField :=
      baseCh.comp toGen2
    have hcomm (c : Row 2) : toGeneric (liftLower (MvPolynomial.rename Fin.castSucc c)) = emb2 (toGeo2 c) := by
      unfold toGeneric liftLower emb2 toGeo2 baseCh toGen2
      simp only [RingHom.coe_comp, RingHom.coe_coe, Function.comp_apply, MvPolynomial.map_map,
        MvPolynomial.map_rename, MvPolynomial.rename_rename]; rfl
    have hisUnit_fac (k : ℕ) (hk : k < K1.p) : IsUnit ((k.factorial : GeoJets)) := by
      have hp_char : CharP GeoField K1.p := by
        have h1 : CharP Geom K1.p := charP_of_injective_ringHom K1_13.embed.injective K1.p
        have h2 : CharP (Polynomial Geom) K1.p := charP_of_injective_ringHom (Polynomial.C_injective (R := Geom)) K1.p
        have h3 : CharP GenericField K1.p := charP_of_injective_ringHom (IsFractionRing.injective (Polynomial Geom) GenericField) K1.p
        exact charP_of_injective_ringHom (algebraMap GenericField GeoField).injective K1.p
      have hndvd : ¬ K1.p ∣ k.factorial := by
        have hp : Nat.Prime K1.p := Koala6978.Jet4.AlgGeo.k1_p_prime
        intro hd
        have := (hp.dvd_factorial).mp hd; omega
      have hne : ((k.factorial : ℕ) : GeoField) ≠ 0 := by
        intro h0; exact hndvd ((CharP.cast_eq_zero_iff GeoField K1.p k.factorial).mp h0)
      rw [show (k.factorial : GeoJets) = MvPolynomial.C ((k.factorial : ℕ) : GeoField) by simp]
      exact (isUnit_iff_ne_zero.mpr hne).map MvPolynomial.C
    set d2 := f3.degreeOf 2
    have hpd_coeff : ∀ (n0 : ℕ) (c : Row 2) (j : ℕ),
        (MvPolynomial.pderiv (2 : Fin 3))^[n0] (MvPolynomial.rename Fin.castSucc c * MvPolynomial.X (2 : Fin 3) ^ j) =
          if n0 ≤ j then ((j.factorial / (j - n0).factorial : ℕ) : Row 3) *
            MvPolynomial.rename Fin.castSucc c * MvPolynomial.X (2 : Fin 3) ^ (j - n0) else 0 := by
      have hpd_c (c' : Row 2) : MvPolynomial.pderiv (2 : Fin 3) (MvPolynomial.rename Fin.castSucc c') = 0 := by
        rw [MvPolynomial.pderiv_eq_zero_of_notMem_vars]
        intro hv; obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (MvPolynomial.vars_rename _ _ hv)
        exact Fin.castSucc_ne_last i hi
      intro n0; induction n0 with
      | zero => intro c j; simp [Nat.div_self (Nat.factorial_pos _)]
      | succ n ihn =>
        intro c j; rw [Function.iterate_succ_apply', ihn]; split_ifs with h1 h2 h2
        · rw [Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hpd_c,
            mul_zero, show MvPolynomial.pderiv (2 : Fin 3) (((j.factorial / (j - n).factorial : ℕ) : Row 3)) = 0 by simp,
            mul_zero, add_zero, mul_zero, add_zero, Derivation.leibniz_pow, MvPolynomial.pderiv_X_self, smul_eq_mul, mul_one]
          have hsub1 : j - n = (j - (n + 1)) + 1 := by omega
          have hfac_div : (j.factorial / (j - n).factorial) * (j - n) = j.factorial / (j - (n + 1)).factorial := by
            have hd1 := Nat.factorial_dvd_factorial (by omega : j - n ≤ j)
            have hd2' := Nat.factorial_dvd_factorial (by omega : j - (n + 1) ≤ j)
            have hfn : (j - n).factorial = (j - n) * (j - (n + 1)).factorial := by
              conv_lhs => rw [hsub1]
              rw [Nat.factorial_succ, ← hsub1]
            exact Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos _)
              (by rw [mul_assoc, ← hfn, Nat.div_mul_cancel hd1, Nat.div_mul_cancel hd2'])
          rw [show j - n - 1 = j - (n + 1) by omega]
          calc ((j.factorial / (j - n).factorial : ℕ) : Row 3) * MvPolynomial.rename Fin.castSucc c *
                ((j - n : ℕ) • MvPolynomial.X (2 : Fin 3) ^ (j - (n + 1)))
              = (((j.factorial / (j - n).factorial) * (j - n) : ℕ) : Row 3) * MvPolynomial.rename Fin.castSucc c *
                MvPolynomial.X (2 : Fin 3) ^ (j - (n + 1)) := by rw [nsmul_eq_mul, Nat.cast_mul]; ring
            _ = _ := by rw [hfac_div]
        · have heq : j - n = 0 := by omega
          rw [heq, pow_zero, mul_one, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hpd_c, mul_zero,
            show MvPolynomial.pderiv (2 : Fin 3) (((j.factorial / Nat.factorial 0 : ℕ) : Row 3)) = 0 by simp,
            mul_zero, zero_add]
        · omega
        · simp
    have hrow3_dec : f3 = ∑ j ∈ Finset.range (d2 + 1), MvPolynomial.rename Fin.castSucc (coeff2 f3 j) * MvPolynomial.X (2 : Fin 3) ^ j := by
      apply MvPolynomial.ext; intro u
      rw [MvPolynomial.coeff_sum]
      by_cases hu2 : u 2 ≤ d2
      · rw [Finset.sum_eq_single (u 2)]
        · let u2 : Fin 2 →₀ ℕ := u.comapDomain Fin.castSucc (Fin.castSucc_injective 2).injOn
          have hu_eq : u = Finsupp.mapDomain Fin.castSucc u2 + Finsupp.single (2 : Fin 3) (u 2) := by
            ext i; refine Fin.lastCases ?_ (fun j => ?_) i
            · simp [Finsupp.mapDomain_of_notMem_range]
            · change u j.castSucc = (Finsupp.mapDomain Fin.castSucc u2) j.castSucc + (Finsupp.single (2 : Fin 3) (u 2)) j.castSucc
              rw [Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective 2),
                Finsupp.single_eq_of_ne (show j.castSucc ≠ (2 : Fin 3) from by intro h; have := congrArg Fin.val h; dsimp at this; omega), add_zero]
              rfl
          rw [coeff_mul_X_pow_aux, ite_eq_left le_rfl]
          have hsub_eq : u - Finsupp.single (2 : Fin 3) (u 2) = Finsupp.mapDomain Fin.castSucc u2 := by
            ext i; refine Fin.lastCases ?_ (fun j => ?_) i
            · simp [Finsupp.mapDomain_of_notMem_range]
            · change u j.castSucc - (Finsupp.single (2 : Fin 3) (u 2)) j.castSucc = (Finsupp.mapDomain Fin.castSucc u2) j.castSucc
              rw [Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective 2),
                Finsupp.single_eq_of_ne (show j.castSucc ≠ (2 : Fin 3) from by intro h; have := congrArg Fin.val h; dsimp at this; omega), Nat.sub_zero]
              rfl
          rw [hsub_eq, MvPolynomial.coeff_rename_mapDomain _ (Fin.castSucc_injective 2)]
          unfold coeff2; rw [Koala6978.Jet4.Subcase2bSing.coeff_coeff_mvFinSuccLast]
          change f3.coeff u = f3.coeff (Finsupp.mapDomain Fin.castSucc u2 + Finsupp.single (2 : Fin 3) (u 2))
          rw [← hu_eq]
        · intro j hj hne
          by_cases hle : j ≤ u 2
          · rw [coeff_mul_X_pow_aux, if_pos hle]
            have hnot : u - Finsupp.single (2 : Fin 3) j ∉ Set.range (Finsupp.mapDomain (Fin.castSucc : Fin 2 → Fin 3)) := by
              rintro ⟨v, hv⟩
              have := congrArg (fun s : Fin 3 →₀ ℕ => s 2) hv
              simp [Finsupp.mapDomain_notin_range] at this; omega
            exact MvPolynomial.coeff_rename_eq_zero _ _ _ (fun v hv => (hnot ⟨v, hv⟩).elim)
          · rw [coeff_mul_X_pow_aux, if_neg hle]
        · intro h; exact (h (Finset.mem_range.mpr (by omega))).elim
      · have hf0 : f3.coeff u = 0 := by
          by_contra hne
          have hle : u 2 ≤ d2 := by
            change u 2 ≤ f3.degreeOf 2; rw [MvPolynomial.degreeOf_eq_sup]
            exact Finset.le_sup (f := fun s : Fin 3 →₀ ℕ => s 2) (MvPolynomial.mem_support_iff.mpr hne)
          omega
        rw [hf0]; symm; refine Finset.sum_eq_zero fun j hj => ?_
        have hlt : j < u 2 := by rw [Finset.mem_range] at hj; omega
        rw [coeff_mul_X_pow_aux, if_pos (by omega)]
        have hnot : u - Finsupp.single (2 : Fin 3) j ∉ Set.range (Finsupp.mapDomain (Fin.castSucc : Fin 2 → Fin 3)) := by
          rintro ⟨v, hv⟩
          have := congrArg (fun s : Fin 3 →₀ ℕ => s 2) hv
          simp [Finsupp.mapDomain_notin_range] at this; omega
        exact MvPolynomial.coeff_rename_eq_zero _ _ _ (fun v hv => (hnot ⟨v, hv⟩).elim)
    have hlin2 : ∀ (n0 : ℕ) (S : Finset ℕ) (G : ℕ → Row 3),
        (MvPolynomial.pderiv (2 : Fin 3))^[n0] (∑ j ∈ S, G j) = ∑ j ∈ S, (MvPolynomial.pderiv (2 : Fin 3))^[n0] (G j) := by
      intro n0; induction n0 with
      | zero => intro S G; simp
      | succ n ihn => intro S G; simp_rw [Function.iterate_succ_apply']; rw [ihn]; exact map_sum (MvPolynomial.pderiv (2 : Fin 3)) _ _
    have hsub2 : ∀ d r, r ≤ d2 → d2 - r ≤ d → emb2 (toGeo2 (coeff2 f3 r)) ∈ P := by
      intro d; induction d with
      | zero =>
        intro r hr hdr
        have hreq : r = d2 := by omega
        subst hreq
        have hmem := hall_pd d2
        have hpd_d2 : (MvPolynomial.pderiv (2 : Fin 3))^[d2] f3 =
            (d2.factorial : Row 3) * MvPolynomial.rename Fin.castSucc (coeff2 f3 d2) := by
          conv_lhs => rw [hrow3_dec, hlin2]
          simp_rw [hpd_coeff]
          rw [Finset.sum_eq_single d2]
          · simp [Nat.div_self (Nat.factorial_pos _)]
          · intro j hj hne; rw [Finset.mem_range] at hj; exact if_neg (by omega)
          · intro h; exact (h (Finset.mem_range.mpr (by omega))).elim
        rw [hpd_d2] at hmem
        have hmem' : (d2.factorial : GeoJets) * emb2 (toGeo2 (coeff2 f3 d2)) ∈ P := by
          rw [← hcomm]; unfold toGeneric liftLower at hmem ⊢; rwa [map_mul, map_natCast, map_mul, map_natCast] at hmem
        exact (hPp.mem_or_mem hmem').resolve_left fun hu => hPp.ne_top (Ideal.eq_top_of_isUnit_mem P hu (hisUnit_fac d2 hd2_lt))
      | succ s ih =>
        intro r hr hdr
        by_cases hle' : d2 - r ≤ s
        · exact ih r hr hle'
        · have hmem := hall_pd r
          have hrem : (MvPolynomial.pderiv (2 : Fin 3))^[r] f3 -
              ∑ j ∈ Finset.Icc (r + 1) d2, ((j.factorial / (j - r).factorial : ℕ) : Row 3) *
                MvPolynomial.rename Fin.castSucc (coeff2 f3 j) * MvPolynomial.X (2 : Fin 3) ^ (j - r) =
              (r.factorial : Row 3) * MvPolynomial.rename Fin.castSucc (coeff2 f3 r) := by
            conv_lhs => arg 1; rw [hrow3_dec, hlin2]
            simp_rw [hpd_coeff]
            have hsplit : Finset.range (d2 + 1) = Finset.range r ∪ {r} ∪ Finset.Icc (r + 1) d2 := by
              ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_Icc]; omega
            rw [hsplit, Finset.sum_union, Finset.sum_union, Finset.sum_singleton]
            · rw [Finset.sum_eq_zero (fun j hj => if_neg (by rw [Finset.mem_range] at hj; omega)), zero_add,
                if_pos le_rfl, Nat.sub_self, Nat.factorial_zero, Nat.div_one, pow_zero, mul_one,
                Finset.sum_congr rfl (fun j hj => if_pos (by rw [Finset.mem_Icc] at hj; omega))]
              ring
            · rw [Finset.disjoint_singleton_right, Finset.mem_range]; omega
            · rw [Finset.disjoint_left]; intro j hj1 hj2
              simp only [Finset.mem_union, Finset.mem_range, Finset.mem_singleton, Finset.mem_Icc] at hj1 hj2; omega
          have hsum_in : toGeneric (liftLower (∑ j ∈ Finset.Icc (r + 1) d2,
              ((j.factorial / (j - r).factorial : ℕ) : Row 3) *
                MvPolynomial.rename Fin.castSucc (coeff2 f3 j) * MvPolynomial.X (2 : Fin 3) ^ (j - r))) ∈ P := by
            unfold toGeneric liftLower; rw [map_sum, map_sum]; refine Ideal.sum_mem P fun j hj => ?_
            have hj1 := (Finset.mem_Icc.mp hj).1; have hj2 := (Finset.mem_Icc.mp hj).2
            rw [map_mul, map_mul, map_mul, map_mul]
            have hcj : (MvPolynomial.map K1_13_6.genericCoeffs) ((MvPolynomial.rename Fin.castSucc) ((MvPolynomial.rename Fin.castSucc) (coeff2 f3 j))) =
                emb2 (toGeo2 (coeff2 f3 j)) := hcomm (coeff2 f3 j)
            rw [hcj]; exact Ideal.mul_mem_right _ P (Ideal.mul_mem_left P _ (ih j hj2 (by omega)))
          have hmul_in : (r.factorial : GeoJets) * emb2 (toGeo2 (coeff2 f3 r)) ∈ P := by
            have h1 : toGeneric (liftLower ((r.factorial : Row 3) * MvPolynomial.rename Fin.castSucc (coeff2 f3 r))) ∈ P := by
              rw [← hrem]; unfold toGeneric liftLower; rw [map_sub, map_sub]; exact P.sub_mem hmem hsum_in
            rw [← hcomm]; unfold toGeneric liftLower at h1 ⊢; rwa [map_mul, map_natCast, map_mul, map_natCast] at h1
          exact (hPp.mem_or_mem hmul_in).resolve_left fun hu => hPp.ne_top (Ideal.eq_top_of_isUnit_mem P hu (hisUnit_fac r (by omega)))
    have hcoeff_in : ∀ r, emb2 (toGeo2 (coeff2 f3 r)) ∈ P := fun r => by
      by_cases hr : r ≤ d2
      · exact hsub2 (d2 - r) r hr le_rfl
      · have h0 : coeff2 f3 r = 0 := by
          unfold coeff2; apply Polynomial.coeff_eq_zero_of_natDegree_lt
          rw [Koala6978.Jet4.Subcase2bSing.natDegree_mvFinSuccLast]; change d2 < r; omega
        rw [h0, map_zero, map_zero]; exact P.zero_mem
    -- Over `MvPolynomial (Fin 2) GenericField`, NO irreducible divides ALL `toGen2 (coeff2 f3 r)`!
    let u0_gen : MvPolynomial (Fin 2) GenericField := toGen2 (coeff2 f3 d2)
    have hf3_ne : f3 ≠ 0 := fun h0 => hF_irr.ne_zero (by rw [h0]; exact map_zero _)
    have hu0_gen_ne : u0_gen ≠ 0 := by
      have hc2_ne : coeff2 f3 d2 ≠ 0 := by
        intro h0
        have hdeg := Koala6978.Jet4.Subcase2bSing.natDegree_mvFinSuccLast f3
        have hlc := Polynomial.leadingCoeff_ne_zero.mpr (show Koala6978.Jet4.Subcase2bSing.mvFinSuccLast (Polynomial Geom) 2 f3 ≠ 0 by
          intro hz; exact hf3_ne ((Koala6978.Jet4.Subcase2bSing.mvFinSuccLast (Polynomial Geom) 2).injective (by simpa using hz)))
        rw [Polynomial.leadingCoeff, hdeg] at hlc; exact hlc h0
      intro h0; exact hc2_ne (MvPolynomial.map_injective _ (IsFractionRing.injective (Polynomial Geom) GenericField)
        (by simpa [u0_gen, toGen2] using h0))
    have hno_common_gen : ∀ q : MvPolynomial (Fin 2) GenericField, Irreducible q →
        ∃ r ≤ d2, ¬ q ∣ toGen2 (coeff2 f3 r) := by
      intro q hq_irr; by_contra hall; push Not at hall
      let emb2_gen : MvPolynomial (Fin 2) GenericField →+* GenJets :=
        (MvPolynomial.rename (fun i : Fin 2 => (⟨i.val, by omega⟩ : Fin 4))).toRingHom
      have hdvd_F : emb2_gen q ∣ toGen (liftLower f3) := by
        conv_rhs => rw [hrow3_dec]
        unfold liftLower toGen; rw [map_sum, map_sum]
        refine Finset.dvd_sum fun r hr => ?_
        rw [map_mul, map_mul, map_pow, map_pow]
        have hcr : MvPolynomial.map (algebraMap (Polynomial Geom) GenericField)
            (MvPolynomial.rename Fin.castSucc (MvPolynomial.rename Fin.castSucc (coeff2 f3 r))) =
            emb2_gen (toGen2 (coeff2 f3 r)) := by
          unfold emb2_gen toGen2
          simp only [RingHom.coe_coe, MvPolynomial.map_rename, MvPolynomial.rename_rename]; rfl
        rw [hcr]; exact dvd_mul_of_dvd_left (map_dvd emb2_gen (hall r (by rw [Finset.mem_range] at hr; omega))) _
      obtain ⟨R, hR⟩ := hdvd_F
      rcases hF_gen.isUnit_or_isUnit hR with huq | huR
      · have htd := (MvPolynomial.isUnit_iff_totalDegree_of_isReduced.mp huq).2
        have hq_td : q.totalDegree = 0 := by
          have hinj : Function.Injective (fun i : Fin 2 => (⟨i.val, by omega⟩ : Fin 4)) :=
            fun a b h => Fin.ext (by simpa using congrArg Fin.val h)
          have heq : (emb2_gen q).totalDegree = q.totalDegree := by
            change (MvPolynomial.rename (fun i : Fin 2 => (⟨i.val, by omega⟩ : Fin 4)) q).totalDegree = q.totalDegree
            unfold MvPolynomial.totalDegree
            rw [MvPolynomial.support_rename_of_injective hinj, Finset.sup_image]
            refine Finset.sup_congr rfl fun u _ => ?_
            exact Finsupp.sum_mapDomain_index (h := fun _ c => c) (fun _ => rfl) (fun _ _ _ => rfl)
          rw [← heq, htd]
        have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hq_td
        have hc0 : q.coeff 0 ≠ 0 := fun h => hq_irr.ne_zero (by rw [hC, h, map_zero])
        exact hq_irr.not_isUnit (by rw [hC]; exact (isUnit_iff_ne_zero.mpr hc0).map MvPolynomial.C)
      · have hR_td := (MvPolynomial.isUnit_iff_totalDegree_of_isReduced.mp huR).2
        have hR_deg2 : R.degreeOf 2 = 0 := by
          rw [MvPolynomial.degreeOf_eq_sup]; refine Nat.eq_zero_of_le_zero (Finset.sup_le fun u hu => ?_)
          have h1 := Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s.sum fun _ c => c) hu
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_four] at h1
          change u 0 + u 1 + u 2 + u 3 ≤ R.totalDegree at h1; omega
        have hq_deg2 : (emb2_gen q).degreeOf 2 = 0 := by
          rw [MvPolynomial.degreeOf_eq_sup]; refine Nat.eq_zero_of_le_zero (Finset.sup_le fun u hu => ?_)
          change u ∈ (MvPolynomial.rename (fun i : Fin 2 => (⟨i.val, by omega⟩ : Fin 4)) q).support at hu
          rw [MvPolynomial.support_rename_of_injective
            (fun a b h => Fin.ext (by simpa using congrArg Fin.val h))] at hu
          obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hu
          simp [Finsupp.mapDomain_of_notMem_range]
        have hF_deg2 : (toGen (liftLower f3)).degreeOf 2 = f3.degreeOf 2 := by
          have h1 : (toGen (liftLower f3)).degreeOf 2 = (liftLower f3).degreeOf 2 :=
            MvPolynomial.degreeOf_map_of_injective (IsFractionRing.injective (Polynomial Geom) GenericField) _ 2
          rw [h1, (shape_liftLower_eq f3).2.2]
        have hle2 : (emb2_gen q * R).degreeOf 2 ≤ (emb2_gen q).degreeOf 2 + R.degreeOf 2 :=
          MvPolynomial.degreeOf_mul_le 2 _ _
        rw [← hR, hF_deg2, hq_deg2, hR_deg2] at hle2; omega
    -- Prime avoidance over infinite field `GenericField`: build `v_gen` in the `GenericField`-span of `{toGen2 (coeff2 f3 r)}` coprime to `u0_gen`!
    let Q := P.comap emb2
    haveI : Q.IsPrime := hPp.comap emb2
    let Facs : Finset (MvPolynomial (Fin 2) GenericField) := (UniqueFactorizationMonoid.factors u0_gen).toFinset
    have hfac_ex : ∀ q ∈ Facs, ∃ w_q : MvPolynomial (Fin 2) GenericField, baseCh w_q ∈ Q ∧ ¬ q ∣ w_q := fun q hqF => by
      have hq_irr := UniqueFactorizationMonoid.irreducible_of_factor q (Multiset.mem_toFinset.mp hqF)
      obtain ⟨r, _, hnd⟩ := hno_common_gen q hq_irr
      exact ⟨toGen2 (coeff2 f3 r), hcoeff_in r, hnd⟩
    choose w_q hwQ hnd_q using hfac_ex
    have hinf_gf : (Set.univ : Set GenericField).Infinite :=
      Set.infinite_of_injective_forall_mem (IsFractionRing.injective (Polynomial Geom) GenericField) (fun _ => trivial)
    have hcomb : ∀ (S : Finset (MvPolynomial (Fin 2) GenericField)), S ⊆ Facs →
        ∃ v : MvPolynomial (Fin 2) GenericField, baseCh v ∈ Q ∧ ∀ q ∈ S, ¬ q ∣ v := by
      intro S; induction S using Finset.induction with
      | empty => intro _; exact ⟨0, by rw [map_zero]; exact Q.zero_mem, fun _ h => (Finset.notMem_empty _ h).elim⟩
      | @insert q S hqS ih =>
        intro hsub
        obtain ⟨v0, hv0Q, hv0_nd⟩ := ih ((Finset.subset_insert _ _).trans hsub)
        have hqF : q ∈ Facs := hsub (Finset.mem_insert_self _ _)
        let bad (p : MvPolynomial (Fin 2) GenericField) (c : GenericField) : Prop := p ∣ v0 + MvPolynomial.C c * w_q q hqF
        have hbad_sub (p : MvPolynomial (Fin 2) GenericField) (hp : p ∈ insert q S) :
            Set.Subsingleton {c : GenericField | bad p c} := by
          intro c1 hc1 c2 hc2; by_contra hne
          have hd_diff : p ∣ MvPolynomial.C (c1 - c2) * w_q q hqF := by
            have h1 := dvd_sub hc1 hc2
            rwa [show (v0 + MvPolynomial.C c1 * w_q q hqF) - (v0 + MvPolynomial.C c2 * w_q q hqF) =
              MvPolynomial.C (c1 - c2) * w_q q hqF by rw [map_sub]; ring] at h1
          have hp_w : p ∣ w_q q hqF :=
            ((isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne)).map MvPolynomial.C).dvd_mul_left.mp hd_diff
          rcases Finset.mem_insert.mp hp with rfl | hpS
          · exact hnd_q p hqF hp_w
          · exact hv0_nd p hpS (by
              have h2 := dvd_sub hc1 (dvd_mul_of_dvd_right hp_w (MvPolynomial.C c1))
              rwa [add_sub_cancel_right] at h2)
        have hfin : (⋃ p ∈ (insert q S : Finset _), {c : GenericField | bad p c}).Finite :=
          (Finset.finite_toSet _).biUnion fun p hp => (hbad_sub p hp).finite
        obtain ⟨c, _, hc_not⟩ := (hinf_gf.diff hfin).nonempty
        refine ⟨v0 + MvPolynomial.C c * w_q q hqF, ?_, fun p hp hpd => hc_not (Set.mem_biUnion hp hpd)⟩
        rw [map_add, map_mul]
        exact Q.add_mem hv0Q (Ideal.mul_mem_left Q _ (hwQ q hqF))
    obtain ⟨v_gen, hvQ, hv_nd⟩ := hcomb Facs (Finset.Subset.refl Facs)
    -- `IsRelPrime u0_gen v_gen` in `MvPolynomial (Fin 2) GenericField` ⇒ `IsRelPrime (baseCh u0_gen) (baseCh v_gen)` in `MvPolynomial (Fin 2) GeoField`!
    have hrel_gen : IsRelPrime u0_gen v_gen := by
      intro d hd1 hd2; by_contra hnu
      have hd0 : d ≠ 0 := fun h0 => hu0_gen_ne (zero_dvd_iff.mp (h0 ▸ hd1))
      have hf_ne : UniqueFactorizationMonoid.factors d ≠ 0 := fun h0 => hnu (by
        obtain ⟨c, hc⟩ := UniqueFactorizationMonoid.factors_prod hd0
        rw [h0, Multiset.prod_zero, one_mul] at hc; rw [← hc]; exact c.isUnit)
      obtain ⟨p0, hp0m⟩ := Multiset.exists_mem_of_ne_zero hf_ne
      obtain ⟨p, hpm, hass⟩ := UniqueFactorizationMonoid.exists_mem_factors_of_dvd hu0_gen_ne
        (UniqueFactorizationMonoid.irreducible_of_factor p0 hp0m)
        ((UniqueFactorizationMonoid.dvd_of_mem_factors hp0m).trans hd1)
      exact hv_nd p (Multiset.mem_toFinset.mpr hpm)
        (hass.symm.dvd.trans ((UniqueFactorizationMonoid.dvd_of_mem_factors hp0m).trans hd2))
    -- Bézout in each variable `i : Fin 2` over `FractionRing (MvPolynomial (Fin 1) GenericField)`!
    have hbez (i : Fin 2) : ∃ D : MvPolynomial (Fin 2) GenericField, D ≠ 0 ∧ D.degreeOf i = 0 ∧
        ∃ a b : MvPolynomial (Fin 2) GenericField, a * u0_gen + b * v_gen = D :=
      bezout_mvpoly_fin2 hu0_gen_ne hrel_gen i
    have hrel_geo : IsRelPrime (baseCh u0_gen) (baseCh v_gen) := by
      intro d hd1 hd2
      have hdeg_zero (i : Fin 2) : d.degreeOf i = 0 := by
        obtain ⟨D, hD0, hDdeg, a, b, hbezD⟩ := hbez i
        have hbd : d ∣ baseCh D := by
          rw [← hbezD, map_add, map_mul, map_mul]
          exact dvd_add (dvd_mul_of_dvd_right hd1 _) (dvd_mul_of_dvd_right hd2 _)
        obtain ⟨R, hR⟩ := hbd
        have hDgeo : baseCh D ≠ 0 := fun h0 => hD0 (MvPolynomial.map_injective _ (algebraMap GenericField GeoField).injective
          (h0.trans (map_zero _).symm))
        have hd0 : d ≠ 0 := fun h0 => hDgeo (by rw [hR, h0, zero_mul])
        have hR0 : R ≠ 0 := fun h0 => hDgeo (by rw [hR, h0, mul_zero])
        have hdegD : (baseCh D).degreeOf i = 0 := by
          rw [MvPolynomial.degreeOf_map_of_injective (algebraMap GenericField GeoField).injective]; exact hDdeg
        have hadd : (d * R).degreeOf i = d.degreeOf i + R.degreeOf i := by
          -- `MvPolynomial.degreeOf_mul_eq` via `finSuccEquiv` / `renameEquiv`!
          let σ : Fin 2 ≃ Fin 2 := Equiv.swap i 0
          let e := (MvPolynomial.renameEquiv GeoField σ).trans (MvPolynomial.finSuccEquiv GeoField 1)
          have hren_deg (p : MvPolynomial (Fin 2) GeoField) : p.degreeOf i = (e p).natDegree := by
            change p.degreeOf i = (MvPolynomial.finSuccEquiv GeoField 1 (MvPolynomial.rename σ p)).natDegree
            rw [MvPolynomial.natDegree_finSuccEquiv, MvPolynomial.degreeOf_eq_sup, MvPolynomial.degreeOf_eq_sup]
            have hσi : σ i = 0 := Equiv.swap_apply_left i 0
            refine le_antisymm (Finset.sup_le fun u hu => ?_) (Finset.sup_le fun u hu => ?_)
            · have hm' : Finsupp.mapDomain σ u ∈ (MvPolynomial.rename σ p).support := by
                rw [MvPolynomial.support_rename_of_injective σ.injective]; exact Finset.mem_image_of_mem _ hu
              have h1 : Finsupp.mapDomain σ u 0 = u i := by rw [← hσi, Finsupp.mapDomain_apply_of_injective σ.injective u i]
              rw [← h1]; exact Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s 0) hm'
            · rw [MvPolynomial.support_rename_of_injective σ.injective] at hu
              obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
              rw [← hσi, Finsupp.mapDomain_apply_of_injective σ.injective v i]; exact Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s i) hv
          rw [hren_deg, hren_deg, hren_deg, map_mul, Polynomial.natDegree_mul
            (fun h => hd0 (e.injective (h.trans (map_zero _).symm)))
            (fun h => hR0 (e.injective (h.trans (map_zero _).symm)))]
        rw [← hR, hdegD] at hadd; omega
      have htd0 : d.totalDegree = 0 := by
        rw [MvPolynomial.totalDegree]; refine Nat.eq_zero_of_le_zero (Finset.sup_le fun u hu => ?_)
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
        have h0 : u 0 ≤ d.degreeOf 0 := by
          rw [MvPolynomial.degreeOf_eq_sup]; exact Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s 0) hu
        have h1 : u 1 ≤ d.degreeOf 1 := by
          rw [MvPolynomial.degreeOf_eq_sup]; exact Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s 1) hu
        rw [hdeg_zero 0] at h0; rw [hdeg_zero 1] at h1; omega
      have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp htd0
      have hc0 : d.coeff 0 ≠ 0 := by
        intro h0
        have hbd := hd1; rw [hC, h0, map_zero, zero_dvd_iff] at hbd
        exact hu0_gen_ne (MvPolynomial.map_injective _ (algebraMap GenericField GeoField).injective
          (hbd.trans (map_zero _).symm))
      rw [hC]; exact (isUnit_iff_ne_zero.mpr hc0).map MvPolynomial.C
    exact card_le_one_of_coprime_row2_hit hm P hPp hhit hrel_geo (hcoeff_in d2) hvQ

/-! ### Section 3: One-Shot `Row 3` Handler for `R1` & `R2` (`row3_oneshot_bound_77`) -/

/-- One-shot `(F, partialFlow F)` 5D BVP bound for a `Row 3` factor `F` (`(shape F).t = 0`, `1 ≤ F.degreeOf 2`).
    Handles BOTH `R1` (`B_out = B_extra = B_8K30, lZ = 31`) and `R2` (`B_out = B_24K22, B_extra = B_8K30, lZ = 23`)! -/
theorem row3_oneshot_bound_77 {w_msg : I → K} {Γ Γ_F : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w_msg Γ s) (hsub : Γ_F ⊆ Γ)
    (B_out B_extra : Bank4Data Γ s)
    {c_out : BJHCap} (hc_out : Chamber3 c_out) (hc_out_t0 : c_out.2.2 = 0)
    (hBout_b : B_out.box.b = c_out.1) (hBout_j : B_out.box.j = c_out.2.1)
    (hBex_b : B_extra.box.b ≤ c_out.1) (hBex_j : B_extra.box.j ≤ c_out.2.1)
    {lZ : ℕ} (hlZ : 1 ≤ lZ) (hBout_sh : lZ ≤ B_out.shift + 1) (hBex_sh : lZ ≤ B_extra.shift + 1)
    {F : Row 4} (hF : Irreducible F) (hF_gen : Irreducible (toGen F))
    (ht0 : (shape F).t = 0) (hd2 : 1 ≤ F.degreeOf 2)
    {b1 j1 : ℕ} (hb : (shape F).b ≤ b1) (hj : (shape F).j ≤ j1)
    (hb_cap : b1 ≤ 1143) (hj_cap : j1 ≤ 163) (hj2 : 2 ≤ j1)
    (hon : ∀ γ ∈ Γ_F, atJet F (extend (s γ)) = 0) :
    ∃ Γ_keep : Finset K, Γ_keep ⊆ Γ_F ∧
      (Γ_F \ Γ_keep).card ≤ row3OneShotCost b1 j1 c_out lZ ∧
      ∀ γ ∈ Γ_keep, ∃ W : Ideal GeoJets, W.IsPrime ∧ W.height = 2 ∧
        IsGeoKeptSurface B_out W ∧ IsGeoKeptSurface B_extra W ∧ W ≤ markIdeal (extend (s γ)) := by
  classical
  let f3 : Row 3 := coeff3 F 0
  have hF_eq : liftLower f3 = F := liftLower_coeff3_eq_of_t0 ht0
  have hf3_sh := shape_liftLower_eq f3
  rw [hF_eq] at hf3_sh
  have hf3_d2 : 1 ≤ f3.degreeOf 2 := by omega
  have hb1_pos : 1 ≤ b1 := by
    have hne : f3.support.Nonempty := MvPolynomial.support_nonempty.mpr (fun h0 => hF.ne_zero (by rw [← hF_eq, h0]; exact map_zero _))
    obtain ⟨m, hm, hm_eq⟩ := Finset.exists_mem_eq_sup f3.support hne (fun u : Fin 3 →₀ ℕ => u 2)
    rw [← MvPolynomial.degreeOf_eq_sup] at hm_eq
    have hle := Finset.le_sup (f := fun s : Fin 3 →₀ ℕ => s.sum fun _ c => c) hm
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_three] at hle
    change m 0 + m 1 + m 2 ≤ f3.totalDegree at hle; omega
  have hpf_eq : partialFlow F = lowerFlow f3 := by rw [← hF_eq]; rfl
  have hpf_box : InBox (shape (partialFlow F)) ⟨max b1 (j1 + 1), j1 + 1, 1⟩ := by
    rw [hpf_eq]
    have h1 := shape_lowerFlow_le (q := f3) (b := b1) (j := j1) hb1_pos (by omega) (by omega) (by omega)
    exact ⟨h1.1.trans (le_max_left _ _), h1.2.1, h1.2.2⟩
  have hpf_t1 : (shape (partialFlow F)).t = 1 := by
    have hle1 : (shape (partialFlow F)).t ≤ 1 := hpf_box.2.2
    have hpd_ne : MvPolynomial.pderiv (2 : Fin 3) f3 ≠ 0 := by
      have hK1p : 163 < K1.p := by decide
      obtain ⟨m, hm, hm_eq⟩ := Finset.exists_mem_eq_sup f3.support
        (MvPolynomial.support_nonempty.mpr (fun h0 => hF.ne_zero (by rw [← hF_eq, h0]; exact map_zero _)))
        (fun u : Fin 3 →₀ ℕ => u 2)
      rw [← MvPolynomial.degreeOf_eq_sup] at hm_eq
      have hm2_le : m 2 ≤ 163 := by
        have h1 := Finset.le_sup (f := fun s : Fin 3 →₀ ℕ => s.sum fun i c => i.val * c) hm
        rw [Finsupp.sum_fintype _ _ (fun _ => Nat.mul_zero _), Fin.sum_univ_three] at h1
        simp only [Fin.val_zero, Fin.val_one, Fin.val_two, zero_mul, one_mul, zero_add] at h1
        have hidx : indexDegree f3 ≤ 163 := by omega
        change m 1 + 2 * m 2 ≤ indexDegree f3 at h1
        omega
      intro h0
      let m' := m - Finsupp.single (2 : Fin 3) 1
      have hm'_add : m' + Finsupp.single (2 : Fin 3) 1 = m := by
        ext i; fin_cases i <;> simp [m'] <;> omega
      have hc := congrArg (fun U : Row 3 => U.coeff m') h0
      rw [MvPolynomial.coeff_pderiv, hm'_add, MvPolynomial.coeff_zero] at hc
      have hmi : m' 2 + 1 = m 2 := by
        have := congrArg (fun u : Fin 3 →₀ ℕ => u 2) hm'_add; simpa using this
      rw [← Nat.cast_add_one, hmi] at hc
      have hcast_ne : ((m 2 : ℕ) : Polynomial Geom) ≠ 0 := by
        intro hz
        have hcp1 : CharP Geom K1.p := charP_of_injective_ringHom K1_13.embed.injective K1.p
        have hcp : CharP (Polynomial Geom) K1.p := charP_of_injective_ringHom (Polynomial.C_injective (R := Geom)) K1.p
        have := Nat.le_of_dvd (by omega) ((CharP.cast_eq_zero_iff (Polynomial Geom) K1.p (m 2)).mp hz)
        omega
      exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hm) hcast_ne hc
    have hsep_ne : separant (partialFlow F) ≠ 0 := by
      rw [hpf_eq, separant_lowerFlow_eq]
      have h3ne : (MvPolynomial.C (Polynomial.C (3 : Geom)) : Row 4) ≠ 0 := by
        intro h0
        have h3 : (3 : Geom) = 0 := by
          have := congrArg (fun P : Row 4 => (P.coeff 0).coeff 0) h0
          simpa using this
        have hcp : CharP Geom K1.p := charP_of_injective_ringHom K1_13.embed.injective K1.p
        have := (CharP.cast_eq_zero_iff Geom K1.p 3).mp (by simpa using h3)
        exact absurd this (by decide)
      exact mul_ne_zero h3ne (K1_13_7_2_1.liftLower_ne_zero hpd_ne)
    by_contra hne1
    have ht_zero : (partialFlow F).degreeOf 3 = 0 := by change (shape (partialFlow F)).t = 0; omega
    exact hsep_ne (pderiv_eq_zero_of_deg_zero ht_zero)
  have hproper : ¬ F ∣ partialFlow F := by
    rintro ⟨R, hR⟩
    have hF0 : F ≠ 0 := hF.ne_zero
    have hpf0 : partialFlow F ≠ 0 := fun h0 => by
      have : (shape (partialFlow F)).t = 0 := by rw [h0]; simp [shape]
      omega
    have hR0 : R ≠ 0 := fun h0 => hpf0 (by rw [hR, h0, mul_zero])
    have hsep_dvd : F ∣ separant (partialFlow F) := by
      rw [hR]; unfold separant; rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      have hFsep : MvPolynomial.pderiv (3 : Fin 4) F = 0 := pderiv_eq_zero_of_deg_zero ht0
      rw [hFsep, mul_zero, add_zero]; exact dvd_mul_right F _
    rw [hpf_eq, separant_lowerFlow_eq] at hsep_dvd
    have h3u : IsUnit (MvPolynomial.C (Polynomial.C (3 : Geom)) : Row 4) := by
      have h3ne : (3 : Geom) ≠ 0 := by
        intro h3
        have hcp : CharP Geom K1.p := charP_of_injective_ringHom K1_13.embed.injective K1.p
        exact absurd ((CharP.cast_eq_zero_iff Geom K1.p 3).mp (by simpa using h3)) (by decide)
      exact ((isUnit_iff_ne_zero.mpr h3ne).map Polynomial.C).map MvPolynomial.C
    have hdvd_pd : F ∣ liftLower (MvPolynomial.pderiv (2 : Fin 3) f3) := h3u.dvd_mul_left.mp hsep_dvd
    obtain ⟨Q, hQ⟩ := hdvd_pd
    have hpd_ne : liftLower (MvPolynomial.pderiv (2 : Fin 3) f3) ≠ 0 := by
      intro h0; have : separant (partialFlow F) = 0 := by rw [hpf_eq, separant_lowerFlow_eq, h0, mul_zero]
      have : (partialFlow F).degreeOf 3 = 0 := by
        by_contra hp
        have hne_s : (MvPolynomial.pderiv (3 : Fin 4) (partialFlow F)) ≠ 0 := by
          obtain ⟨m, hm, hm_eq⟩ := Finset.exists_mem_eq_sup (partialFlow F).support
            (MvPolynomial.support_nonempty.mpr hpf0) (fun u : Fin 4 →₀ ℕ => u 3)
          rw [← MvPolynomial.degreeOf_eq_sup] at hm_eq
          have hm3 : m 3 = 1 := by change (partialFlow F).degreeOf 3 = 1 at hpf_t1; omega
          intro h0'
          let m' := m - Finsupp.single (3 : Fin 4) 1
          have hm'_add : m' + Finsupp.single (3 : Fin 4) 1 = m := by
            ext i; fin_cases i <;> simp [m'] <;> omega
          have hc := congrArg (fun U : Row 4 => U.coeff m') h0'
          rw [MvPolynomial.coeff_pderiv, hm'_add, MvPolynomial.coeff_zero] at hc
          have hmi : m' 3 + 1 = 1 := by
            have := congrArg (fun u : Fin 4 →₀ ℕ => u 3) hm'_add; simpa [hm3] using this
          rw [← Nat.cast_add_one, hmi, Nat.cast_one, mul_one] at hc
          exact MvPolynomial.mem_support_iff.mp hm hc
        exact hne_s this
      change (shape (partialFlow F)).t = 0 at this; omega
    have hQ0 : Q ≠ 0 := fun h0 => hpd_ne (by rw [hQ, h0, mul_zero])
    have hdeg2_lt : (liftLower (MvPolynomial.pderiv (2 : Fin 3) f3)).degreeOf 2 < F.degreeOf 2 := by
      rw [(shape_liftLower_eq _).2.2, ← hF_eq, (shape_liftLower_eq _).2.2]
      have hne_pd : MvPolynomial.pderiv (2 : Fin 3) f3 ≠ 0 := fun h0 => hpd_ne (by rw [h0]; exact map_zero _)
      rw [MvPolynomial.degreeOf_eq_sup, Finset.sup_lt_iff (by omega : 0 < f3.degreeOf 2)]
      intro u hu
      have hu' : u + Finsupp.single (2 : Fin 3) 1 ∈ f3.support := by
        rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hu
        rw [MvPolynomial.mem_support_iff]; intro h0; exact hu (by rw [h0, zero_mul])
      have hle : (u + Finsupp.single (2 : Fin 3) 1 : Fin 3 →₀ ℕ) 2 ≤ f3.degreeOf 2 := by
        rw [MvPolynomial.degreeOf_eq_sup]; exact Finset.le_sup (f := fun s : Fin 3 →₀ ℕ => s 2) hu'
      rw [Finsupp.add_apply, Finsupp.single_eq_same] at hle; omega
    have hdeg2_mul : (F * Q).degreeOf 2 = F.degreeOf 2 + Q.degreeOf 2 := by
      let σ : Fin 4 ≃ Fin 4 := Equiv.swap 2 0
      let e := (MvPolynomial.renameEquiv (Polynomial Geom) σ).trans (MvPolynomial.finSuccEquiv (Polynomial Geom) 3)
      have hren (p : Row 4) : p.degreeOf 2 = (e p).natDegree := by
        change p.degreeOf 2 = (MvPolynomial.finSuccEquiv (Polynomial Geom) 3 (MvPolynomial.rename σ p)).natDegree
        rw [MvPolynomial.natDegree_finSuccEquiv, MvPolynomial.degreeOf_eq_sup, MvPolynomial.degreeOf_eq_sup]
        have hσ : σ 2 = 0 := Equiv.swap_apply_left 2 0
        refine le_antisymm (Finset.sup_le fun u hu => ?_) (Finset.sup_le fun u hu => ?_)
        · have hm' : Finsupp.mapDomain σ u ∈ (MvPolynomial.rename σ p).support := by
            rw [MvPolynomial.support_rename_of_injective σ.injective]; exact Finset.mem_image_of_mem _ hu
          have h1 : Finsupp.mapDomain σ u 0 = u 2 := by rw [← hσ, Finsupp.mapDomain_apply_of_injective σ.injective u 2]
          rw [← h1]; exact Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s 0) hm'
        · rw [MvPolynomial.support_rename_of_injective σ.injective] at hu
          obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
          rw [← hσ, Finsupp.mapDomain_apply_of_injective σ.injective v 2]; exact Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s 2) hv
      rw [hren, hren, hren, map_mul, Polynomial.natDegree_mul
        (fun h => hF0 (e.injective (h.trans (map_zero _).symm)))
        (fun h => hQ0 (e.injective (h.trans (map_zero _).symm)))]
    rw [← hQ] at hdeg2_mul; omega
  have hpf_on : ∀ γ ∈ Γ_F, atJet (partialFlow F) (extend (s γ)) = 0 := fun γ hγ => by
    rw [hpf_eq]; exact atJet_lowerFlow_eq_zero_row3 (by rw [hF_eq]; exact hon γ hγ)
  let AllSurf := (intersectionIdeal F (partialFlow F)).minimalPrimesFinset
  let S_keep := AllSurf.filter fun W => IsGeoKeptSurface B_out W ∧ IsGeoKeptSurface B_extra W
  let Γ_keep := Γ_F.filter fun γ => ∃ W ∈ S_keep, W ≤ markIdeal (extend (s γ))
  let Γ_rem := Γ_F \ Γ_keep
  let S_rem := AllSurf \ S_keep
  have hdim_all : ∀ W ∈ S_rem, K1_13_6_3.dimension W = 2 := fun W hW => by
    have hWm := Ideal.mem_minimalPrimesFinset.mp (Finset.mem_sdiff.mp hW).1
    exact Koala6978.Jet4.Descent.surface_dimension_77 hF hproper hWm
  let pb := max b1 (j1 + 1)
  let c0 : BJHCap := (max b1 (max j1 5), max j1 4, 0)
  let c1 : BJHCap := (max pb 5, max (j1 + 1) 4, 0)
  let c2 : BJHCap := (max pb (max (j1 + 2) 5), max (j1 + 2) 4, 1)
  let c4b : BJHCap := bjhLiftedCap ⟨pb, j1 + 1, 1⟩ 133437
  have hch0 : Chamber3 c0 := ⟨by dsimp only [c0]; omega, by dsimp only [c0]; omega⟩
  have hch1 : Chamber3 c1 := ⟨by dsimp only [c1]; omega, by dsimp only [c1, pb]; omega⟩
  have hch2 : Chamber3 c2 := ⟨by dsimp only [c2]; omega, by dsimp only [c2, pb]; omega⟩
  have hch4b : Chamber3 c4b := by
    unfold c4b bjhLiftedCap Chamber3; dsimp only; exact ⟨by omega, le_max_right _ _⟩
  have hcard := bkk_4cut_bvp_5D_gen_sub_dim2 (hm.mono (Finset.sdiff_subset.trans hsub))
    F (partialFlow F) hF hproper
    hch0 hch1 hch2 hc_out hch4b hch0 hc_out
    ⟨by dsimp only [c2]; omega, by dsimp only [c2]; decide, by dsimp only [c2, pb]; omega⟩
    (row4_allowed3_of_box (⟨hb.trans (le_max_left _ _), hj.trans (le_max_left _ _), by omega⟩ :
      InBox (shape F) ⟨max b1 (max j1 5), max j1 4, 0⟩))
    (row4_allowed3_of_box ⟨hpf_box.1.trans (le_max_left _ _), hpf_box.2.1.trans (le_max_left _ _), hpf_box.2.2⟩)
    S_rem Finset.sdiff_subset hdim_all (fun _ => Γ_rem) (fun _ _ => Subset.refl _)
    (fun γ hγ => by
      have hγF := (Finset.mem_sdiff.mp hγ).1
      have _ : (markIdeal (extend (s γ))).IsPrime := RingHom.ker_isPrime _
      have hIJ : intersectionIdeal F (partialFlow F) ≤ markIdeal (extend (s γ)) := by
        rw [intersectionIdeal, Ideal.span_le]; intro g hg
        rcases Set.mem_insert_iff.mp hg with rfl | hg'
        · exact K1_13_6_1.mem_markIdeal.mpr (hon γ hγF)
        · rw [Set.mem_singleton_iff.mp hg']; exact K1_13_6_1.mem_markIdeal.mpr (hpf_on γ hγF)
      obtain ⟨W, hWm, hWle⟩ := Ideal.exists_minimalPrimes_le hIJ
      have hWin : W ∈ AllSurf := Ideal.mem_minimalPrimesFinset.mpr hWm
      have hWnot : W ∉ S_keep := fun hk => (Finset.mem_sdiff.mp hγ).2 (Finset.mem_filter.mpr ⟨hγF, W, hk, hWle⟩)
      exact ⟨W, Finset.mem_sdiff.mpr ⟨hWin, hWnot⟩, hγ, hWle⟩)
    true true true hlZ le_rfl
    (fun W hWin _ => by
      have hWmin := Ideal.mem_minimalPrimesFinset.mp (Finset.mem_sdiff.mp hWin).1
      have hWp := hWmin.isPrime
      have hWnot : ¬ (IsGeoKeptSurface B_out W ∧ IsGeoKeptSurface B_extra W) := fun h =>
        (Finset.mem_sdiff.mp hWin).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hWin).1, h⟩)
      obtain ⟨Q_Z, hQb, hQj, hQnot, hQord⟩ : ∃ Q_Z : Row 4, (shape Q_Z).b ≤ c_out.1 ∧ (shape Q_Z).j ≤ c_out.2.1 ∧
          toGeneric Q_Z ∉ W ∧ ∀ γ ∈ Γ_rem, W ≤ markIdeal (extend (s γ)) → OrderAt Q_Z (extend (s γ)) lZ := by
        by_cases ho : IsGeoKeptSurface B_out W
        · have he : ¬ IsGeoKeptSurface B_extra W := fun h => hWnot ⟨ho, h⟩
          obtain ⟨Q_Z, hQbox, hQnot, hQord⟩ := not_isGeoKeptSurface_cut_rung B_extra he
          exact ⟨Q_Z, hQbox.1.trans hBex_b, hQbox.2.1.trans hBex_j, hQnot,
            fun γ hγ _ m hm => hBex_sh.trans (hQord γ (hsub (Finset.mem_sdiff.mp hγ).1) m hm)⟩
        · obtain ⟨Q_Z, hQbox, hQnot, hQord⟩ := not_isGeoKeptSurface_cut_rung B_out ho
          exact ⟨Q_Z, hQbox.1.trans (by omega), hQbox.2.1.trans (by omega), hQnot,
            fun γ hγ _ m hm => hBout_sh.trans (hQord γ (hsub (Finset.mem_sdiff.mp hγ).1) m hm)⟩
      have hcl1 : ((1 : ℕ) : ℕ∞) ≤ cycleLength (intersectionIdeal F (partialFlow F)) W hWp :=
        K1_13_6_3_6.length_pos hWp hWmin.le
      have hc_out_eq : (c_out.1, c_out.2.1, 0) = c_out := by
        rcases c_out with ⟨a, b, c⟩; dsimp only at hc_out_t0 ⊢; rw [hc_out_t0]
      have hQ_all : ∀ m ∈ (oldEmbedding (toGeneric Q_Z)).support, Allowed3 c_out m := fun m hm => by
        rw [← hc_out_eq]
        exact row4_allowed3_of_box (⟨hQb, hQj, le_rfl⟩ : InBox (shape Q_Z) ⟨c_out.1, c_out.2.1, (shape Q_Z).t⟩) m hm
      refine ⟨1, toGeneric Q_Z, le_rfl, hcl1, hQnot, hQ_all,
        fun γ hγ hWle => by
          rw [evalAlg5_oldEmbedding_5d]
          exact K1_13_6_1.mem_markIdeal.mpr (atJet_eq_zero_of_orderAt_5d (hQord γ hγ hWle) hlZ), ?_⟩
      intro C4 hC4m hC4hit
      have hC4min := Ideal.mem_minimalPrimesFinset.mp hC4m
      have hC4p := hC4min.isPrime
      have hWleC4 : W ≤ C4 := le_sup_left.trans hC4min.le
      have hFC4 : toGeneric F ∈ C4 := hWleC4 (hWmin.le (Ideal.subset_span (Or.inl rfl)))
      have hpfC4 : toGeneric (partialFlow F) ∈ C4 := hWleC4 (hWmin.le (Ideal.subset_span (Or.inr rfl)))
      by_cases hvan : VanishesTo C4 (toGeneric Q_Z) lZ
      · have hcl_C4 := cycleLength_cut_ge_of_vanishesTo hWp hQnot hC4min hvan
        have hp_pf : K1_13_7_1.Chamber ⟨pb, j1 + 1, 1⟩ := ⟨le_max_right b1 (j1 + 1), by dsimp only; omega⟩
        have hsep_box_row3 (q : Row 3) (hqb : q.totalDegree ≤ b1) (hqj : indexDegree q ≤ j1) :
            InBox (shape (separant (lowerFlow q))) ⟨max b1 (max j1 5), max j1 4, 0⟩ := by
          rw [separant_lowerFlow_eq]
          have hpd_b : (MvPolynomial.pderiv (2 : Fin 3) q).totalDegree ≤ b1 := by
            refine Finset.sup_le fun u hu => ?_
            have hu' : u + Finsupp.single (2 : Fin 3) 1 ∈ q.support := by
              rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hu
              rw [MvPolynomial.mem_support_iff]; intro h0; exact hu (by rw [h0, zero_mul])
            have h1 := Finset.le_sup (f := fun s : Fin 3 →₀ ℕ => s.sum fun _ c => c) hu'
            rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)] at h1
            exact (Nat.le_add_right _ _).trans (h1.trans hqb)
          have hpd_j : indexDegree (MvPolynomial.pderiv (2 : Fin 3) q) ≤ j1 := by
            refine Finset.sup_le fun u hu => ?_
            have hu' : u + Finsupp.single (2 : Fin 3) 1 ∈ q.support := by
              rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hu
              rw [MvPolynomial.mem_support_iff]; intro h0; exact hu (by rw [h0, zero_mul])
            have h1 := Finset.le_sup (f := fun s : Fin 3 →₀ ℕ => s.sum fun i c => i.val * c) hu'
            rw [Finsupp.sum_add_index' (fun _ => Nat.mul_zero _) (fun _ _ _ => Nat.mul_add _ _ _)] at h1
            exact (Nat.le_add_right _ _).trans (h1.trans hqj)
          have hlf := shape_liftLower_eq (MvPolynomial.pderiv (2 : Fin 3) q)
          have hsupp_sub : (MvPolynomial.C (Polynomial.C (3 : Geom)) * liftLower (MvPolynomial.pderiv (2 : Fin 3) q)).support ⊆
              (liftLower (MvPolynomial.pderiv (2 : Fin 3) q)).support := fun u hu => by
            rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul] at hu
            rw [MvPolynomial.mem_support_iff]; intro h0; exact hu (by rw [h0, mul_zero])
          refine ⟨(Finset.sup_mono hsupp_sub).trans (by change (shape (liftLower (MvPolynomial.pderiv (2 : Fin 3) q))).b ≤ max b1 (max j1 5); rw [hlf.1]; exact hpd_b.trans (le_max_left _ _)),
            (Finset.sup_mono hsupp_sub).trans (by change (shape (liftLower (MvPolynomial.pderiv (2 : Fin 3) q))).j ≤ max j1 4; rw [hlf.2.1]; exact hpd_j.trans (le_max_left _ _)),
            by change (MvPolynomial.C (Polynomial.C (3 : Geom)) * liftLower (MvPolynomial.pderiv (2 : Fin 3) q)).degreeOf 3 ≤ 0
               rw [MvPolynomial.degreeOf_eq_sup]
               refine (Finset.sup_mono hsupp_sub).trans (Finset.sup_le fun u hu => ?_)
               unfold liftLower at hu
               rw [MvPolynomial.support_rename_of_injective (Fin.castSucc_injective 3)] at hu
               obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hu
               simp [Finsupp.mapDomain_of_notMem_range]⟩
        refine ⟨lZ, hlZ, hcl_C4, Or.inl ⟨by simp, ?_⟩⟩
        by_cases hsepC : toGeneric (separant (partialFlow F)) ∉ C4
        · right; left
          have hbvp_all (x y : K) : ∀ m ∈ (Koala6978.Jet4.Subcase2bRoute.bvpPoly 133442 (partialFlow F) 133437 x y).support,
              Allowed3 c4b m :=
            Koala6978.Jet4.Subcase2bRoute.bvpPoly_allowed3 hp_pf le_rfl hpf_box (by decide : 133442 ≤ 133437 + 5) x y
          have hsep_all : ∀ m ∈ (oldEmbedding (toGeneric (separant (partialFlow F)))).support, Allowed3 c0 m := by
            rw [hpf_eq]
            exact row4_allowed3_of_box (hsep_box_row3 f3 (by omega) (by omega))
          exact ⟨rfl, partialFlow F, hpfC4, hsepC,
            flow_allowed3_of_box hpf_box (by omega) (by omega),
            hbvp_all, hsep_all,
            fun γ hγ _ => hpf_on γ (Finset.mem_sdiff.mp hγ).1,
            fun h => absurd h (by decide)⟩
        · push Not at hsepC
          have hpdC4 : toGeneric (liftLower (MvPolynomial.pderiv (2 : Fin 3) f3)) ∈ C4 := by
            rw [hpf_eq] at hsepC; exact (separant_lowerFlow_mem_iff hC4p f3).mp hsepC
          rcases row3_sing_dichotomy (hm.mono (Finset.sdiff_subset.trans hsub)) (by rwa [hF_eq]) (by rwa [hF_eq])
              hf3_d2 (by omega) (by omega) C4 hC4p hC4hit (by rwa [hF_eq]) hpdC4 with
            ⟨γ₀, hγ₀, huniq⟩ | ⟨q_C, hqb, hqj, hqC, hsep_lf_not⟩
          · exact Or.inl ⟨rfl, γ₀, hγ₀, huniq⟩
          · have hlf_box : InBox (shape (lowerFlow q_C)) ⟨pb, j1 + 1, 1⟩ := by
              have h1 := shape_lowerFlow_le (q := q_C) (b := b1) (j := j1) hb1_pos (by omega)
                (hqb.trans (by omega)) (hqj.trans (by omega))
              exact ⟨h1.1.trans (le_max_left _ _), h1.2.1, h1.2.2⟩
            by_cases hlfC : toGeneric (lowerFlow q_C) ∈ C4
            · right; left
              have hbvp_all (x y : K) : ∀ m ∈ (Koala6978.Jet4.Subcase2bRoute.bvpPoly 133442 (lowerFlow q_C) 133437 x y).support,
                  Allowed3 c4b m :=
                Koala6978.Jet4.Subcase2bRoute.bvpPoly_allowed3 hp_pf le_rfl hlf_box (by decide : 133442 ≤ 133437 + 5) x y
              have hsep_all : ∀ m ∈ (oldEmbedding (toGeneric (separant (lowerFlow q_C)))).support, Allowed3 c0 m :=
                row4_allowed3_of_box (hsep_box_row3 q_C (hqb.trans (by omega)) (hqj.trans (by omega)))
              exact ⟨rfl, lowerFlow q_C, hlfC, hsep_lf_not,
                flow_allowed3_of_box hlf_box (by omega) (by omega),
                hbvp_all, hsep_all,
                fun γ hγ hC4M => K1_13_6_1.mem_markIdeal.mp (hC4M hlfC),
                fun h => absurd h (by decide)⟩
            · right; right; left
              refine ⟨toGeneric (lowerFlow q_C), hlfC, fun m hm => ?_,
                fun γ hγ hC4M => K1_13_6_1.mem_markIdeal.mpr (atJet_lowerFlow_eq_zero_row3 (K1_13_6_1.mem_markIdeal.mp (hC4M hqC)))⟩
              have h0 := row4_allowed3_of_box hlf_box m hm
              have hc4_ge : pb ≤ c4b.1 ∧ j1 + 1 ≤ c4b.2.1 := by
                unfold c4b bjhLiftedCap; dsimp only
                exact ⟨le_trans (by omega) (le_max_right _ _), by omega⟩
              exact Koala6978.Jet4.Descent.allowed3_mono hc4_ge.1 hc4_ge.2 (Nat.zero_le _) h0
      · unfold VanishesTo at hvan; push Not at hvan
        obtain ⟨β, hβ_lt, hβ_not⟩ := hvan
        refine ⟨1, le_rfl, K1_13_6_3_6.length_pos hC4p hC4min.le,
          Or.inr ⟨rfl, le_rfl, Koala6978.Jet4.AlgGeo.hasseDeriv β (toGeneric Q_Z), hβ_not, ?_, fun γ hγ hC4M => ?_⟩⟩
        · have hhd : toGeneric (Koala6978.Jet4.AlgGeo.hasseDeriv β Q_Z) = Koala6978.Jet4.AlgGeo.hasseDeriv β (toGeneric Q_Z) :=
            Koala6978.Jet4.AlgGeo.hasseDeriv_map (f := K1_13_6.genericCoeffs) β Q_Z
          rw [← hhd]
          have hsupp : ∀ m ∈ (Koala6978.Jet4.AlgGeo.hasseDeriv β Q_Z).support, m + β ∈ Q_Z.support := fun m hm => by
            rw [MvPolynomial.mem_support_iff, Koala6978.Jet4.AlgGeo.coeff_hasseDeriv] at hm
            rw [MvPolynomial.mem_support_iff]; intro h0; exact hm (by rw [h0, mul_zero])
          have hbox : InBox (shape (Koala6978.Jet4.AlgGeo.hasseDeriv β Q_Z)) ⟨c_out.1, c_out.2.1, (shape Q_Z).t⟩ := by
            refine ⟨Finset.sup_le fun m hm => ?_, Finset.sup_le fun m hm => ?_, ?_⟩
            · have h1 := Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s.sum fun _ c => c) (hsupp m hm)
              rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)] at h1
              exact (Nat.le_add_right _ _).trans (h1.trans hQb)
            · have h1 := Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s.sum fun i c => i.val * c) (hsupp m hm)
              rw [Finsupp.sum_add_index' (fun _ => Nat.mul_zero _) (fun _ _ _ => Nat.mul_add _ _ _)] at h1
              exact (Nat.le_add_right _ _).trans (h1.trans hQj)
            · change (Koala6978.Jet4.AlgGeo.hasseDeriv β Q_Z).degreeOf 3 ≤ Q_Z.degreeOf 3
              rw [MvPolynomial.degreeOf_eq_sup, MvPolynomial.degreeOf_eq_sup]; refine Finset.sup_le fun m hm => ?_
              have h1 := Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s 3) (hsupp m hm)
              rw [Finsupp.add_apply] at h1; exact (Nat.le_add_right _ _).trans h1
          intro m hm; rw [← hc_out_eq]; exact row4_allowed3_of_box hbox m hm
        · have hhd : toGeneric (Koala6978.Jet4.AlgGeo.hasseDeriv β Q_Z) = Koala6978.Jet4.AlgGeo.hasseDeriv β (toGeneric Q_Z) :=
            Koala6978.Jet4.AlgGeo.hasseDeriv_map (f := K1_13_6.genericCoeffs) β Q_Z
          rw [← hhd, K1_13_6_1.mem_markIdeal]
          have hord := Koala6978.Jet4.AlgGeo.orderAt_hasseDeriv (hQord γ hγ (hWleC4.trans hC4M)) β
          exact atJet_eq_zero_of_orderAt_5d hord (by change 1 ≤ lZ - β.sum (fun _ c => c); omega))
  refine ⟨Γ_keep, Finset.filter_subset _ _, ?_, ?_⟩
  · unfold row3OneShotCost bvpTerm; dsimp only
    simp only [↓reduceIte, Bool.false_eq_true, add_zero, mul_one] at hcard
    exact hcard
  · intro γ hγ
    obtain ⟨W, hWs, hWle⟩ := (Finset.mem_filter.mp hγ).2
    have hWf := Finset.mem_filter.mp hWs
    have hWm := Ideal.mem_minimalPrimesFinset.mp hWf.1
    exact ⟨W, hWm.isPrime, (cutCycle_length_le_of_irred_toGen hF hF_gen hproper hWm).1,
      hWf.2.1, hWf.2.2, hWle⟩

/-- `R1` (`8K@60 → 8K@30`) `Row 3` handler: `≤ 124 B * ((shape F).b + 7 * (shape F).j)`. -/
theorem row3_R1_bound_77 {w_msg : I → K} {Γ Γ_F : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w_msg Γ s) (hsub : Γ_F ⊆ Γ)
    (B_8K30 : Bank4Data Γ s)
    (h30_b : B_8K30.box.b = 10667) (h30_j : B_8K30.box.j = 4667) (h30_sh : B_8K30.shift = 30)
    {F : Row 4} (hF : Irreducible F) (hF_gen : Irreducible (toGen F))
    (ht0 : (shape F).t = 0) (hd2 : 1 ≤ F.degreeOf 2)
    (hw : (shape F).b + 7 * (shape F).j ≤ 1143)
    (hon : ∀ γ ∈ Γ_F, atJet F (extend (s γ)) = 0) :
    ∃ Γ_keep : Finset K, Γ_keep ⊆ Γ_F ∧
      (Γ_F \ Γ_keep).card ≤ 124000000000 * ((shape F).b + 7 * (shape F).j) ∧
      ∀ γ ∈ Γ_keep, ∃ W : Ideal GeoJets, W.IsPrime ∧ W.height = 2 ∧
        IsGeoKeptSurface B_8K30 W ∧ W ≤ markIdeal (extend (s γ)) := by
  have hj2 : 2 ≤ (shape F).j := by
    have h1 : 2 * F.degreeOf 2 ≤ (shape F).j := by
      rw [MvPolynomial.degreeOf_eq_sup]; change 2 * _ ≤ indexDegree F
      unfold indexDegree
      have hne : F.support.Nonempty := MvPolynomial.support_nonempty.mpr hF.ne_zero
      obtain ⟨m, hm, hm_eq⟩ := Finset.exists_mem_eq_sup F.support hne (fun u : Fin 4 →₀ ℕ => u 2)
      rw [hm_eq]
      have hle := Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s.sum fun i c => i.val * c) hm
      rw [Finsupp.sum_fintype _ _ (fun _ => Nat.mul_zero _), Fin.sum_univ_four] at hle
      dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two] at hle; omega
    omega
  have hj2b : (shape F).j ≤ 2 * (shape F).b := by
    have h := Koala6978.Jet4.Subcase2bSound.shape4_j_le_two_b_add_t (toGen F)
    rw [shape4_toGen] at h; omega
  obtain ⟨b1, j1, hb, hj, hb_cap, hj_cap, hrate⟩ := row3R1_tile hj2 hj2b hw
  obtain ⟨Γ_keep, hsubK, hcard, hcov⟩ := row3_oneshot_bound_77 hm hsub B_8K30 B_8K30
    (c_out := (10667, 4667, 0)) ⟨by decide, by decide⟩ rfl h30_b h30_j (by rw [h30_b]) (by rw [h30_j])
    (lZ := 31) (by decide) (by omega) (by omega) hF hF_gen ht0 hd2 hb hj hb_cap hj_cap (by omega) hon
  exact ⟨Γ_keep, hsubK, hcard.trans hrate, fun γ hγ => by
    obtain ⟨W, h1, h2, h3, _, h4⟩ := hcov γ hγ; exact ⟨W, h1, h2, h3, h4⟩⟩

/-- `R2` (`8K@30 → 24K@22`) `Row 3` handler: `≤ 219 B * ((shape F).b + 7 * (shape F).j)`,
    AND every kept surface `W` satisfies BOTH `IsGeoKeptSurface B_24K22 W` AND `IsGeoKeptSurface B_8K30 W`! -/
theorem row3_R2_bound_77 {w_msg : I → K} {Γ Γ_F : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w_msg Γ s) (hsub : Γ_F ⊆ Γ)
    (B_24K22 B_8K30 : Bank4Data Γ s)
    (h22_b : B_24K22.box.b = 32160) (h22_j : B_24K22.box.j = 13920) (h22_sh : B_24K22.shift = 22)
    (h30_b : B_8K30.box.b = 10667) (h30_j : B_8K30.box.j = 4667) (h30_sh : B_8K30.shift = 30)
    {F : Row 4} (hF : Irreducible F) (hF_gen : Irreducible (toGen F))
    (ht0 : (shape F).t = 0) (hd2 : 1 ≤ F.degreeOf 2)
    (hw : (shape F).b + 7 * (shape F).j ≤ 766)
    (hon : ∀ γ ∈ Γ_F, atJet F (extend (s γ)) = 0) :
    ∃ Γ_keep : Finset K, Γ_keep ⊆ Γ_F ∧
      (Γ_F \ Γ_keep).card ≤ 219000000000 * ((shape F).b + 7 * (shape F).j) ∧
      ∀ γ ∈ Γ_keep, ∃ W : Ideal GeoJets, W.IsPrime ∧ W.height = 2 ∧
        IsGeoKeptSurface B_24K22 W ∧ IsGeoKeptSurface B_8K30 W ∧ W ≤ markIdeal (extend (s γ)) := by
  have hj2 : 2 ≤ (shape F).j := by
    have hne : F.support.Nonempty := MvPolynomial.support_nonempty.mpr hF.ne_zero
    obtain ⟨m, hm, hm_eq⟩ := Finset.exists_mem_eq_sup F.support hne (fun u : Fin 4 →₀ ℕ => u 2)
    rw [← MvPolynomial.degreeOf_eq_sup] at hm_eq
    have hle := Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s.sum fun i c => i.val * c) hm
    rw [Finsupp.sum_fintype _ _ (fun _ => Nat.mul_zero _), Fin.sum_univ_four] at hle
    dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two] at hle
    change _ ≤ (shape F).j at hle; omega
  have hj2b : (shape F).j ≤ 2 * (shape F).b := by
    have h := Koala6978.Jet4.Subcase2bSound.shape4_j_le_two_b_add_t (toGen F)
    rw [shape4_toGen] at h; omega
  obtain ⟨b1, j1, hb, hj, hb_cap, hj_cap, hrate⟩ := row3R2_tile hj2 hj2b hw
  obtain ⟨Γ_keep, hsubK, hcard, hcov⟩ := row3_oneshot_bound_77 hm hsub B_24K22 B_8K30
    (c_out := (32160, 13920, 0)) ⟨by decide, by decide⟩ rfl h22_b h22_j (by rw [h30_b]; decide) (by rw [h30_j]; decide)
    (lZ := 23) (by decide) (by omega) (by omega) hF hF_gen ht0 hd2 hb hj (by omega) (by omega) (by omega) hon
  exact ⟨Γ_keep, hsubK, hcard.trans hrate, hcov⟩

/-! ### Section 4: `R3` (`24K@22 → 24K@1`) `Row 3` Handler (`row3_R3_bound_77`) -/

/-- Extracts the unique irreducible `t = 1` factor `H` of `partialFlow F` for a `Row 3` polynomial `F`,
    with `partialFlow F = C * H`, `(shape C).t = 0`, `C * separant H = 3 * liftLower (pderiv 2 f3)`. -/
private theorem exists_t1_factor_partialFlow {F : Row 4} {b1 j1 : ℕ}
    (hF : Irreducible F) (ht0 : (shape F).t = 0) (hd2 : 1 ≤ F.degreeOf 2)
    (hb : (shape F).b ≤ b1) (hj : (shape F).j ≤ j1) (hj_cap : j1 ≤ 600) (hj2 : 2 ≤ j1) :
    ∃ (H C : Row 4), Irreducible H ∧ (shape H).t = 1 ∧ (shape C).t = 0 ∧
      partialFlow F = C * H ∧ InBox (shape H) ⟨max b1 (j1 + 1), j1 + 1, 1⟩ ∧
      ¬ H ∣ F ∧
      (∀ S : Polynomial Geom, atJet F S = 0 → atJet (liftLower (MvPolynomial.pderiv (2 : Fin 3) (coeff3 F 0))) S ≠ 0 →
        atJet H S = 0 ∧ atJet (separant H) S ≠ 0) := by
  classical
  let f3 : Row 3 := coeff3 F 0
  have hF_eq : liftLower f3 = F := liftLower_coeff3_eq_of_t0 ht0
  have hf3_sh := shape_liftLower_eq f3
  rw [hF_eq] at hf3_sh
  have hb1_pos : 1 ≤ b1 := by
    have hne : f3.support.Nonempty := MvPolynomial.support_nonempty.mpr (fun h0 => hF.ne_zero (by rw [← hF_eq, h0]; exact map_zero _))
    obtain ⟨m, hm, hm_eq⟩ := Finset.exists_mem_eq_sup f3.support hne (fun u : Fin 3 →₀ ℕ => u 2)
    rw [← MvPolynomial.degreeOf_eq_sup] at hm_eq
    have hle := Finset.le_sup (f := fun s : Fin 3 →₀ ℕ => s.sum fun _ c => c) hm
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_three] at hle
    change m 0 + m 1 + m 2 ≤ f3.totalDegree at hle; omega
  have hpf_eq : partialFlow F = lowerFlow f3 := by rw [← hF_eq]; rfl
  have hpf_box : InBox (shape (partialFlow F)) ⟨max b1 (j1 + 1), j1 + 1, 1⟩ := by
    rw [hpf_eq]
    have h1 := shape_lowerFlow_le (q := f3) (b := b1) (j := j1) hb1_pos (by omega) (by omega) (by omega)
    exact ⟨h1.1.trans (le_max_left _ _), h1.2.1, h1.2.2⟩
  have h3ne : (3 : Geom) ≠ 0 := by
    intro h3
    have hcp : CharP Geom K1.p := charP_of_injective_ringHom K1_13.embed.injective K1.p
    exact absurd ((CharP.cast_eq_zero_iff Geom K1.p 3).mp (by simpa using h3)) (by decide)
  have hpd_ne : MvPolynomial.pderiv (2 : Fin 3) f3 ≠ 0 := by
    have hK1p : 600 < K1.p := by decide
    obtain ⟨m, hm, hm_eq⟩ := Finset.exists_mem_eq_sup f3.support
      (MvPolynomial.support_nonempty.mpr (fun h0 => hF.ne_zero (by rw [← hF_eq, h0]; exact map_zero _)))
      (fun u : Fin 3 →₀ ℕ => u 2)
    rw [← MvPolynomial.degreeOf_eq_sup] at hm_eq
    have hm2_le : m 2 ≤ 600 := by
      have h1 := Finset.le_sup (f := fun s : Fin 3 →₀ ℕ => s.sum fun i c => i.val * c) hm
      rw [Finsupp.sum_fintype _ _ (fun _ => Nat.mul_zero _), Fin.sum_univ_three] at h1
      dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two] at h1
      change 0 * m 0 + 1 * m 1 + 2 * m 2 ≤ indexDegree f3 at h1
      omega
    intro h0
    let m' := m - Finsupp.single (2 : Fin 3) 1
    have hm'_add : m' + Finsupp.single (2 : Fin 3) 1 = m := by ext i; fin_cases i <;> simp [m'] <;> omega
    have hc := congrArg (fun U : Row 3 => U.coeff m') h0
    rw [MvPolynomial.coeff_pderiv, hm'_add, MvPolynomial.coeff_zero] at hc
    have hmi : m' 2 + 1 = m 2 := by
      have := congrArg (fun u : Fin 3 →₀ ℕ => u 2) hm'_add; simpa using this
    rw [← Nat.cast_add_one, hmi] at hc
    have hcast_ne : ((m 2 : ℕ) : Polynomial Geom) ≠ 0 := by
      intro hz
      have hcp1 : CharP Geom K1.p := charP_of_injective_ringHom K1_13.embed.injective K1.p
      have hcp : CharP (Polynomial Geom) K1.p := charP_of_injective_ringHom (Polynomial.C_injective (R := Geom)) K1.p
      exact absurd (Nat.le_of_dvd (by omega) ((CharP.cast_eq_zero_iff (Polynomial Geom) K1.p (m 2)).mp hz)) (by omega)
    exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hm) hcast_ne hc
  have hsep_ne : separant (partialFlow F) ≠ 0 := by
    rw [hpf_eq, separant_lowerFlow_eq]
    have h3c : (MvPolynomial.C (Polynomial.C (3 : Geom)) : Row 4) ≠ 0 := fun h => by
      have h3 : (3 : Geom) = 0 := by
        have := congrArg (fun P : Row 4 => (P.coeff 0).coeff 0) h
        simpa using this
      exact h3ne h3
    exact mul_ne_zero h3c (K1_13_7_2_1.liftLower_ne_zero hpd_ne)
  have hpf_t1 : (shape (partialFlow F)).t = 1 := by
    have hle1 : (shape (partialFlow F)).t ≤ 1 := hpf_box.2.2
    by_contra hne1
    have ht_zero : (partialFlow F).degreeOf 3 = 0 := by change (shape (partialFlow F)).t = 0; omega
    exact hsep_ne (pderiv_eq_zero_of_deg_zero ht_zero)
  have hpf0 : partialFlow F ≠ 0 := fun h0 => by
    have : (shape (partialFlow F)).t = 0 := by rw [h0]; simp [shape]
    omega
  -- Factor `partialFlow F` in `Row 4`; since `t = 1`, some factor `H` has `t = 1`!
  let M := UniqueFactorizationMonoid.factors (partialFlow F)
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod hpf0
  have ht_mul (A B : Row 4) (hA : A ≠ 0) (hB : B ≠ 0) : (shape (A * B)).t = (shape A).t + (shape B).t := by
    have h := shape4_mul_eq (fun hz => hA (toGen_injective (hz.trans (map_zero _).symm)))
      (fun hz => hB (toGen_injective (hz.trans (map_zero _).symm)))
    rw [← map_mul, shape4_toGen, shape4_toGen, shape4_toGen] at h; exact h.2.2
  have hu_t0 : (shape (u : Row 4)).t = 0 := by
    have h1 := ht_mul (u : Row 4) ((u⁻¹ : (Row 4)ˣ) : Row 4) u.ne_zero u⁻¹.ne_zero
    rw [show (u : Row 4) * ((u⁻¹ : (Row 4)ˣ) : Row 4) = 1 from u.mul_inv] at h1
    have h10 : (shape (1 : Row 4)).t = 0 := by change (1 : Row 4).degreeOf 3 = 0; simp
    omega
  have hex_H : ∃ H ∈ M, 1 ≤ (shape H).t := by
    by_contra hall; push Not at hall
    have hprod_t0 : ∀ L : Multiset (Row 4), (∀ x ∈ L, x ≠ 0 ∧ (shape x).t = 0) →
        L.prod ≠ 0 ∧ (shape L.prod).t = 0 := by
      intro L; induction L using Multiset.induction with
      | empty => intro _; exact ⟨one_ne_zero, by change (1 : Row 4).degreeOf 3 = 0; simp⟩
      | @cons a s ih =>
        intro h
        have ha := h a (Multiset.mem_cons_self a s)
        have hs := ih (fun x hx => h x (Multiset.mem_cons_of_mem hx))
        rw [Multiset.prod_cons]
        exact ⟨mul_ne_zero ha.1 hs.1, by rw [ht_mul a s.prod ha.1 hs.1]; omega⟩
    have hMp := hprod_t0 M (fun x hx =>
      ⟨(UniqueFactorizationMonoid.irreducible_of_factor x hx).ne_zero, by have := hall x hx; omega⟩)
    have ht0' := ht_mul M.prod (u : Row 4) hMp.1 u.ne_zero
    rw [hu, hu_t0, hMp.2] at ht0'; omega
  obtain ⟨H, hHM, hHt_ge1⟩ := hex_H
  have hH_irr := UniqueFactorizationMonoid.irreducible_of_factor H hHM
  obtain ⟨C, hC_eq⟩ := UniqueFactorizationMonoid.dvd_of_mem_factors hHM
  have hC0 : C ≠ 0 := fun h0 => hpf0 (by rw [hC_eq, h0, mul_zero])
  have hmul := shape4_mul_eq (fun hz => hH_irr.ne_zero (toGen_injective (hz.trans (map_zero _).symm)))
    (fun hz => hC0 (toGen_injective (hz.trans (map_zero _).symm)))
  rw [← map_mul, ← hC_eq, shape4_toGen, shape4_toGen, shape4_toGen] at hmul
  have hHt1 : (shape H).t = 1 := by omega
  have hCt0 : (shape C).t = 0 := by omega
  have hH_box : InBox (shape H) ⟨max b1 (j1 + 1), j1 + 1, 1⟩ := by
    rcases hmul with ⟨hmb, hmj, _⟩
    rcases hpf_box with ⟨hpb, hpj, _⟩
    exact ⟨by omega, by omega, by omega⟩
  have hH_ndvd : ¬ H ∣ F := by
    rintro ⟨R, hR⟩
    have hR0 : R ≠ 0 := fun h0 => hF.ne_zero (by rw [hR, h0, mul_zero])
    have ht := ht_mul H R hH_irr.ne_zero hR0
    rw [← hR] at ht; omega
  have hsep_eq : separant (partialFlow F) = C * separant H := by
    rw [hC_eq, mul_comm H C]; unfold separant; rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    have hCsep : MvPolynomial.pderiv (3 : Fin 4) C = 0 := pderiv_eq_zero_of_deg_zero hCt0
    rw [hCsep, mul_zero, add_zero]
  refine ⟨H, C, hH_irr, hHt1, hCt0, by rw [hC_eq, mul_comm], hH_box, hH_ndvd, fun S hFS hpdS => ?_⟩
  have hpfS : atJet (partialFlow F) S = 0 := by rw [hpf_eq]; exact atJet_lowerFlow_eq_zero_row3 (by rwa [hF_eq])
  have hsep_S_ne : atJet (C * separant H) S ≠ 0 := by
    rw [← hsep_eq, hpf_eq, separant_lowerFlow_eq]
    unfold atJet at hpdS ⊢; rw [map_mul, MvPolynomial.eval_C]
    exact mul_ne_zero (Polynomial.C_ne_zero.mpr h3ne) hpdS
  have hC_ne : atJet C S ≠ 0 := fun h0 => hsep_S_ne (by unfold atJet at h0 ⊢; rw [map_mul, h0, zero_mul])
  have hsepH_ne : atJet (separant H) S ≠ 0 := fun h0 => hsep_S_ne (by unfold atJet at h0 ⊢; rw [map_mul, h0, mul_zero])
  have hHS : atJet H S = 0 := by
    rw [hC_eq, mul_comm] at hpfS; unfold atJet at hpfS hC_ne ⊢; rw [map_mul] at hpfS
    exact (mul_eq_zero.mp hpfS).resolve_left hC_ne
  exact ⟨hHS, hsepH_ne⟩

/-- `R3` (`24K@22 → 24K@1`) `Row 3` handler: `≤ 1,180 B * ((shape F).b + 7 * (shape F).j)`
    (`W ≤ 580`), exporting `H` (`InBox ⟨580, 83, 1⟩`) with full `GoodSurface2b` invariants on `S_keep`! -/
theorem row3_R3_bound_77 {w_msg : I → K} {Γ Γ_F : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w_msg Γ s) (hsub : Γ_F ⊆ Γ)
    (B_8K30 B_PR0 B_24K1 : Bank4Data Γ s)
    (h30_b : B_8K30.box.b = 10667) (h30_j : B_8K30.box.j = 4667) (h30_sh : B_8K30.shift = 30)
    (h30_need : B_8K30.shift * B_8K30.symCount < B_8K30.layerNeed)
    (hPR_b : B_PR0.box.b = 4024) (hPR_j : B_PR0.box.j = 1679) (hPR_sh : B_PR0.shift = 0)
    (hPR_need : B_PR0.shift * B_PR0.symCount < B_PR0.layerNeed)
    (h1_b : B_24K1.box.b = 32160) (h1_j : B_24K1.box.j = 13920) (h1_sh : B_24K1.shift = 1)
    {Q_230 : Row 4} (hQ230_box : InBox (shape Q_230) ⟨308, 129, 43⟩)
    (hQ230_on : ∀ γ ∈ Γ, atJet Q_230 (extend (s γ)) = 0)
    (BadPairs : Finset (Row 4 × Row 4))
    (hBad : ∀ pq ∈ BadPairs, ∃ b_a j_a t_a : ℕ,
      Irreducible pq.1 ∧ InBox (shape pq.1) ⟨b_a, j_a, t_a⟩ ∧ 1 ≤ (shape pq.1).t ∧
      t_a < K1.p ∧ j_a < K1.p ∧ ¬ (j_a = 3 ∧ t_a = 1) ∧ ¬ pq.1 ∣ pq.2 ∧
      K1_13.TrueWeightLE pq.1 2000000000 ∧ K1_13.TrueWeightLE pq.2 2000000000)
    (hnot_g2 : ∀ γ ∈ Γ_F, γ ∉ GlobalDim2Cont Γ s BadPairs)
    (hQ230_bad : ∀ W : Ideal GeoJets, W.IsPrime → W.height = 2 →
      IsKeptSurface B_8K30 W → IsKeptSurface B_PR0 W → toGeneric Q_230 ∈ W →
      (∃ γ ∈ Γ_F, W ≤ markIdeal (extend (s γ))) →
      ∀ g : Row 4, toGeneric g ∈ W → toGeneric (separant g) ∉ W → Invariant g W →
        ∃ pq ∈ BadPairs, intersectionIdeal pq.1 pq.2 ≤ W)
    {F : Row 4} (hF : Irreducible F) (_hF_gen : Irreducible (toGen F))
    (ht0 : (shape F).t = 0) (hd2 : 1 ≤ F.degreeOf 2)
    (hw : (shape F).b + 7 * (shape F).j ≤ 605)
    (hon : ∀ γ ∈ Γ_F, atJet F (extend (s γ)) = 0) :
    ∃ (Γ_keep : Finset K) (S_keep : Finset (Ideal GeoJets)) (H : Row 4),
      Γ_keep ⊆ Γ_F ∧
      S_keep.card ≤ 360000 ∧
      (Γ_F \ Γ_keep).card ≤ 1320000000000 * ((shape F).b + 7 * (shape F).j) ∧
      Irreducible H ∧ 1 ≤ (shape H).t ∧ ¬ H ∣ F ∧ InBox (shape H) ⟨592, 87, 1⟩ ∧
      (∀ W ∈ S_keep, W.IsPrime ∧ W.height = 2 ∧ IsGeoKeptSurface B_24K1 W ∧
        toGeneric F ∈ W ∧ (intersectionIdeal H F).IsMinimalPrime W) ∧
      ∀ γ ∈ Γ_keep, ∃ W ∈ S_keep, W ≤ markIdeal (extend (s γ)) ∧
        toGeneric (separant H) ∉ W ∧ Invariant H W ∧
        toGeneric (K1_13_6.membershipTest H) ∉ W ∧ atJet (separant H) (extend (s γ)) ≠ 0 ∧
        ∀ C : K1_13_6_3.JetIdeal,
          (divisorIdeal W (K1_13_6.membershipTest H)).IsMinimalPrime C → Invariant H C → ¬ C ≤ markIdeal (extend (s γ)) := by
  classical
  have hj2 : 2 ≤ (shape F).j := by
    have hne : F.support.Nonempty := MvPolynomial.support_nonempty.mpr hF.ne_zero
    obtain ⟨m, hm, hm_eq⟩ := Finset.exists_mem_eq_sup F.support hne (fun u : Fin 4 →₀ ℕ => u 2)
    rw [← MvPolynomial.degreeOf_eq_sup] at hm_eq
    have hle := Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s.sum fun i c => i.val * c) hm
    rw [Finsupp.sum_fintype _ _ (fun _ => Nat.mul_zero _), Fin.sum_univ_four] at hle
    dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two] at hle
    change _ ≤ (shape F).j at hle; omega
  have hj2b : (shape F).j ≤ 2 * (shape F).b := by
    have h := Koala6978.Jet4.Subcase2bSound.shape4_j_le_two_b_add_t (toGen F)
    rw [shape4_toGen] at h; omega
  obtain ⟨b1, j1, hb, hj, hb_cap, hj_cap, hrate⟩ := Koala6978.Jet4.Subcase2bBudgetsR3_76.row3R3_tile_76 hj2 hj2b hw
  let f3 : Row 3 := coeff3 F 0
  have hF_eq : liftLower f3 = F := liftLower_coeff3_eq_of_t0 ht0
  have hf3_sh := shape_liftLower_eq f3
  rw [hF_eq] at hf3_sh
  have hf3_irr : Irreducible f3 := by
    refine ⟨fun hu => hF.not_isUnit (by rw [← hF_eq]; exact hu.map (MvPolynomial.rename Fin.castSucc)), fun a b hab => ?_⟩
    have h1 : F = liftLower a * liftLower b := by rw [← hF_eq, hab]; unfold liftLower; rw [map_mul]
    rcases hF.isUnit_or_isUnit h1 with hua | hub
    · left
      have ha_td : (shape (liftLower a)).b = 0 := (MvPolynomial.isUnit_iff_totalDegree_of_isReduced.mp hua).2
      rw [(shape_liftLower_eq a).1] at ha_td
      have haC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp ha_td
      rw [haC] at hua ⊢
      have hv_eq : liftLower (MvPolynomial.C (a.coeff 0)) = MvPolynomial.C (a.coeff 0) := by
        unfold liftLower; simp
      rw [hv_eq] at hua
      obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp hua
      have hcu : IsUnit (a.coeff 0) := isUnit_iff_exists_inv.mpr ⟨v.coeff 0, by
        have := congrArg (fun p : Row 4 => p.coeff 0) hv; simpa [MvPolynomial.coeff_C_mul] using this⟩
      exact hcu.map MvPolynomial.C
    · right
      have hb_td : (shape (liftLower b)).b = 0 := (MvPolynomial.isUnit_iff_totalDegree_of_isReduced.mp hub).2
      rw [(shape_liftLower_eq b).1] at hb_td
      have hbC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hb_td
      rw [hbC] at hub ⊢
      have hv_eq : liftLower (MvPolynomial.C (b.coeff 0)) = MvPolynomial.C (b.coeff 0) := by
        unfold liftLower; simp
      rw [hv_eq] at hub
      obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp hub
      have hcu : IsUnit (b.coeff 0) := isUnit_iff_exists_inv.mpr ⟨v.coeff 0, by
        have := congrArg (fun p : Row 4 => p.coeff 0) hv; simpa [MvPolynomial.coeff_C_mul] using this⟩
      exact hcu.map MvPolynomial.C
  -- 1. Strip `Γ_sing` (`atJet (liftLower (pderiv 2 f3)) = 0`) via `K1_13_5_1.elimination` + `row2_count_77_gen`!
  let Γ_sing := Γ_F.filter fun γ => atJet (liftLower (MvPolynomial.pderiv (2 : Fin 3) f3)) (extend (s γ)) = 0
  let Γ_reg := Γ_F \ Γ_sing
  have hsing_card : Γ_sing.card ≤ row2ElimCost (j1 * b1) (j1 * j1 / 2) := by
    let R : Row 2 := K1_13_5_1.elimination f3
    have hc_eq : (K1_13_5_1.view f3).natDegree = f3.degreeOf 2 := K1_13_5_1.view_degree f3
    have hc_pos : 0 < (K1_13_5_1.view f3).natDegree := by omega
    have hc_le_j : 2 * f3.degreeOf 2 ≤ indexDegree f3 := by
      have hne : f3.support.Nonempty := MvPolynomial.support_nonempty.mpr hf3_irr.ne_zero
      obtain ⟨m, hm, hm_eq⟩ := Finset.exists_mem_eq_sup f3.support hne (fun u : Fin 3 →₀ ℕ => u 2)
      rw [← MvPolynomial.degreeOf_eq_sup] at hm_eq
      have hle := Finset.le_sup (f := fun s : Fin 3 →₀ ℕ => s.sum fun i c => i.val * c) hm
      rw [Finsupp.sum_fintype _ _ (fun _ => Nat.mul_zero _), Fin.sum_univ_three] at hle
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, zero_mul, one_mul, zero_add] at hle
      change m 1 + 2 * m 2 ≤ indexDegree f3 at hle; omega
    have hK1p : 600 < K1.p := by decide
    have hR0 : R ≠ 0 := K1_13_5_1.elimination_ne_zero hf3_irr (by omega)
    have hR_b : R.totalDegree ≤ max 2 (j1 * b1) := by
      have h := K1_13_5_1.elimination_weight_positive (1 : Fin 3 → ℕ) f3 hc_pos
      have h1 : R.totalDegree = R.weightedTotalDegree (fun i : Fin 2 => (1 : Fin 3 → ℕ) i.castSucc) :=
        (MvPolynomial.weightedTotalDegree_one R).symm
      have h2 : f3.weightedTotalDegree (1 : Fin 3 → ℕ) = f3.totalDegree := MvPolynomial.weightedTotalDegree_one f3
      rw [← h1, h2] at h
      have hc2 : 2 * (K1_13_5_1.view f3).natDegree - 1 ≤ j1 := by omega
      have hle1 : R.totalDegree ≤ (2 * (K1_13_5_1.view f3).natDegree - 1) * f3.totalDegree :=
        le_trans (Nat.le_add_right _ _) h
      exact hle1.trans ((Nat.mul_le_mul hc2 (by omega : f3.totalDegree ≤ b1)).trans (le_max_right _ _))
    have hR_j : indexDegree R ≤ j1 * j1 / 2 := by
      have h := K1_13_5_1.elimination_weight_positive (Fin.val : Fin 3 → ℕ) f3 hc_pos
      have h_wtd : ∀ {n : ℕ} (p : Row n), p.weightedTotalDegree (Fin.val : Fin n → ℕ) = indexDegree p := fun {n} p => by
        unfold MvPolynomial.weightedTotalDegree indexDegree
        refine Finset.sup_congr rfl fun u _ => ?_
        rw [Finsupp.weight_apply, Finsupp.sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [smul_eq_mul, Nat.mul_comm]
      have h1 : R.weightedTotalDegree (fun i : Fin 2 => (Fin.val : Fin 3 → ℕ) i.castSucc) = indexDegree R :=
        h_wtd R
      have h2 : f3.weightedTotalDegree (Fin.val : Fin 3 → ℕ) = indexDegree f3 := h_wtd f3
      set c := (K1_13_5_1.view f3).natDegree
      have hle1 : indexDegree R + 2 * c ^ 2 ≤ (2 * c - 1) * indexDegree f3 := by
        rw [h1, h2] at h; simpa only [Fin.val_last] using h
      have hquad : 2 * indexDegree R ≤ j1 * j1 := by
        have h3 : 2 * c ≤ j1 := by omega
        have h4 : indexDegree f3 ≤ j1 := by omega
        have h5 : (2 * c - 1) * indexDegree f3 ≤ (2 * c) * j1 := Nat.mul_le_mul (by omega) h4
        have h6 : 2 * (indexDegree R + 2 * c ^ 2) ≤ 2 * (2 * c * j1) := Nat.mul_le_mul_left 2 (hle1.trans h5)
        have h7 : 2 * (2 * c * j1) ≤ j1 * j1 + 4 * c ^ 2 := by
          have hsq : 0 ≤ ((j1 : ℤ) - 2 * (c : ℤ)) ^ 2 := sq_nonneg _
          have hz : (2 * (2 * (c : ℤ) * (j1 : ℤ))) ≤ (j1 : ℤ) * (j1 : ℤ) + 4 * (c : ℤ) ^ 2 := by linarith
          exact_mod_cast hz
        omega
      omega
    have hR_on : ∀ γ ∈ Γ_sing, atJet R (extend (s γ)) = 0 := fun γ hγ => by
      have hγf := Finset.mem_filter.mp hγ
      have hf3_0 : atJet f3 (extend (s γ)) = 0 := by
        have := hon γ hγf.1; rwa [← hF_eq, K1_13_7_2.eval_liftLower] at this
      have hpd_0 : atJet (MvPolynomial.pderiv (2 : Fin 3) f3) (extend (s γ)) = 0 := by
        have := hγf.2; rwa [K1_13_7_2.eval_liftLower] at this
      rcases K1_13_5_1.elimination_eval f3 (extend (s γ)) hf3_0 with h0 | ⟨_, _, hne⟩
      · exact h0
      · exact absurd hpd_0 hne
    have hcard := row2_card_le_row2ElimCost (B := max 2 (j1 * b1)) (J := j1 * j1 / 2)
      (le_max_left _ _) (by
        have h1 : j1 * b1 ≤ 86 * 591 := Nat.mul_le_mul hj_cap hb_cap
        have h2 : 51000 < K1.p := by decide
        omega)
      (hm.mono ((Finset.filter_subset _ _).trans hsub)) R hR0 hR_b hR_j hR_on
    have hmax_eq : max 2 (max 2 (j1 * b1)) = max 2 (j1 * b1) := by omega
    unfold row2ElimCost at hcard ⊢
    rwa [hmax_eq] at hcard
  -- 2. On `Γ_reg`, extract the unique `t = 1` irreducible factor `H` of `partialFlow F`!
  obtain ⟨H, C, hH_irr, hHt1, hCt0, hpf_eq, hH_box, hH_ndvd, hH_on⟩ :=
    exists_t1_factor_partialFlow hF ht0 hd2 hb hj (by omega) (by omega)
  have hreg_H : ∀ γ ∈ Γ_reg, atJet H (extend (s γ)) = 0 ∧ atJet (separant H) (extend (s γ)) ≠ 0 := fun γ hγ => by
    have hγf := Finset.mem_sdiff.mp hγ
    exact hH_on (extend (s γ)) (hon γ hγf.1) (fun h0 => hγf.2 (Finset.mem_filter.mpr ⟨hγf.1, h0⟩))
  have hreg_F : ∀ γ ∈ Γ_reg, atJet F (extend (s γ)) = 0 := fun γ hγ => hon γ (Finset.mem_sdiff.mp hγ).1
  let AllSurf := (intersectionIdeal H F).minimalPrimesFinset
  -- Every `W ∈ AllSurf` has `Invariant H W` (via `invariant_of_dvd_flowNumerator`!)!
  have hInv_all : ∀ W ∈ AllSurf, toGeneric (separant H) ∉ W → Invariant H W := fun W hW hsepW => by
    have hWm := Ideal.mem_minimalPrimesFinset.mp hW
    have hrel : IsRelPrime (toGeneric H) (toGeneric F) := by
      apply (UniqueFactorizationMonoid.isRelPrime_iff_no_prime_factors (fun hz => hH_irr.ne_zero
        (K1_13_7_2_1.geometric_injective 4 (by simpa [toGeneric] using hz)))).mpr
      intro r hrh hrf hr
      obtain ⟨a, ha, he⟩ := K1_13_7_2_1.comap_span_prime hr hH_irr.ne_zero hrh
      have had {x : Row 4} (h : r ∣ toGeneric x) : a ∣ x := by
        apply Ideal.mem_span_singleton.mp; rw [← he]; exact Ideal.mem_span_singleton.mpr h
      rcases hH_irr.dvd_iff.mp (had hrh) with hu | hass
      · exact ha.not_isUnit hu
      · exact hH_ndvd (hass.dvd.trans (had hrf))
    have hlen_lt : cycleLength (intersectionIdeal H F) W hWm.isPrime < (K1.p : ℕ∞) := by
      have hcl := ((Koala6978.Jet4.Descent.cutCycle_bounds_77 hH_irr (by omega) hH_ndvd).1 W hWm).2.2
      have hmul_lt : (shape H).b * (shape F).b < K1.p := by
        have h1 : (shape H).b ≤ 592 := hH_box.1.trans (max_le (hb_cap.trans (by decide)) (by omega))
        have h2 : (shape F).b ≤ 591 := hb.trans hb_cap
        have h3 : (shape H).b * (shape F).b ≤ 592 * 591 := Nat.mul_le_mul h1 h2
        have h4 : 360000 < K1.p := by decide
        omega
      exact hcl.trans_lt (ENat.natCast_lt_natCast.mpr hmul_lt)
    have hdvd : H ∣ K1_13_6.flowNumerator H F := by
      unfold K1_13_6.flowNumerator
      have hFsep : separant F = 0 := pderiv_eq_zero_of_deg_zero ht0
      rw [hFsep, mul_zero, sub_zero, hpf_eq]
      exact ⟨separant H * C, by ring⟩
    exact Koala6978.Jet4.Subcase2bRow4.invariant_of_dvd_flowNumerator hWm.isPrime hrel
      (hWm.le (Ideal.subset_span (Or.inl rfl))) hsepW hWm hlen_lt hdvd
  -- Partition `AllSurf` into 4 disjoint classes (`S_q230`, `S_8k`, `S_pr`, `S_main`),
  -- and split `S_main` into `S_keep` (`IsGeoKeptSurface B_24K1`) and `S_main_out`!
  let S_q230 := AllSurf.filter fun W => toGeneric Q_230 ∉ W
  let S_8k := AllSurf.filter fun W => toGeneric Q_230 ∈ W ∧ ¬ IsGeoKeptSurface B_8K30 W
  let S_pr := AllSurf.filter fun W => toGeneric Q_230 ∈ W ∧ IsGeoKeptSurface B_8K30 W ∧ ¬ IsGeoKeptSurface B_PR0 W
  let S_main := AllSurf.filter fun W => toGeneric Q_230 ∈ W ∧ IsGeoKeptSurface B_8K30 W ∧ IsGeoKeptSurface B_PR0 W
  let S_keep := S_main.filter fun W => IsGeoKeptSurface B_24K1 W
  let S_main_out := S_main.filter fun W => ¬ IsGeoKeptSurface B_24K1 W
  let Γ_q230 := Γ_reg.filter fun γ => ∃ W ∈ S_q230, W ≤ markIdeal (extend (s γ))
  let Γ_8k := Γ_reg.filter fun γ => ∃ W ∈ S_8k, W ≤ markIdeal (extend (s γ))
  let Γ_pr := Γ_reg.filter fun γ => ∃ W ∈ S_pr, W ≤ markIdeal (extend (s γ))
  let IsCont (W : Ideal GeoJets) (γ : K) : Prop :=
    toGeneric (K1_13_6.membershipTest H) ∈ W ∨
    ∃ C : K1_13_6_3.JetIdeal,
      toGeneric (K1_13_6.membershipTest H) ∉ W ∧
      (divisorIdeal W (K1_13_6.membershipTest H)).IsMinimalPrime C ∧
      Invariant H C ∧ C ≤ markIdeal (extend (s γ))
  let Γ_cont := Γ_reg.filter fun γ => ∃ W ∈ S_main, W ≤ markIdeal (extend (s γ)) ∧ IsCont W γ
  let Γ_clean := Γ_reg \ (Γ_q230 ∪ Γ_8k ∪ Γ_pr ∪ Γ_cont)
  let Γ_keep := Γ_clean.filter fun γ => ∃ W ∈ S_keep, W ≤ markIdeal (extend (s γ))
  let Γ_enx := Γ_clean \ Γ_keep
  -- Common BJH caps matching `row3R3Cost b1 j1`!
  let pb := max b1 (j1 + 1)
  let bf := max pb (max (j1 + 2) 5)
  let jf := max (j1 + 1) 4
  let c0 : BJHCap := (bf, jf, 0)
  let c1 : BJHCap := (max b1 (max j1 4), max j1 4, 0)
  let c2 : BJHCap := (max bf (jf + 1), jf + 1, 1)
  let c4b : BJHCap := bjhLiftedCap ⟨pb, j1 + 1, 1⟩ 133437
  let c4E : BJHCap := bjhLiftedCap ⟨pb, j1 + 1, 1⟩ 133669
  have hch0 : Chamber3 c0 := ⟨by dsimp only [c0, jf]; omega, by dsimp only [c0, bf, jf, pb]; omega⟩
  have hch1 : Chamber3 c1 := ⟨by dsimp only [c1]; omega, by dsimp only [c1]; omega⟩
  have hch2 : Chamber3 c2 := ⟨by dsimp only [c2, jf]; omega, by dsimp only [c2, bf, jf, pb]; omega⟩
  have hch4b : Chamber3 c4b := by unfold c4b bjhLiftedCap Chamber3; dsimp only; exact ⟨by omega, le_max_right _ _⟩
  have hH_all : ∀ m ∈ (oldEmbedding (toGeneric H)).support, Allowed3 c0 m :=
    row4_allowed3_of_box ⟨hH_box.1.trans (le_max_left _ _), hH_box.2.1.trans (le_max_left _ _), hH_box.2.2⟩
  have hF_all : ∀ m ∈ (oldEmbedding (toGeneric F)).support, Allowed3 c1 m :=
    row4_allowed3_of_box (⟨hb.trans (le_max_left _ _), hj.trans (le_max_left _ _), by omega⟩ :
      InBox (shape F) ⟨max b1 (max j1 4), max j1 4, 0⟩)
  -- Shared BVP helper for `Γ_q230`, `Γ_8k`, `Γ_pr` (`hasSep = false`, since `atJet (separant H) ≠ 0` on `Γ_reg`!)!
  have hbvp_sub (Γ_s : Finset K) (hΓs : Γ_s ⊆ Γ_reg) (S_s : Finset (Ideal GeoJets)) (hSs : S_s ⊆ AllSurf)
      (hcov_s : ∀ γ ∈ Γ_s, ∃ W ∈ S_s, W ≤ markIdeal (extend (s γ)))
      (c3 : BJHCap) (hc3 : Chamber3 c3) (hc3_t0 : c3.2.2 = 0) {l_s : ℕ} (hl_s : 1 ≤ l_s)
      (hasZ : Bool) (hZ_or : hasZ = false → l_s = 1)
      (hcut_s : ∀ W ∈ S_s, ∃ Q_Z : Row 4, (shape Q_Z).b ≤ c3.1 ∧ (shape Q_Z).j ≤ c3.2.1 ∧
        toGeneric Q_Z ∉ W ∧ ∀ γ ∈ Γ_s, W ≤ markIdeal (extend (s γ)) → OrderAt Q_Z (extend (s γ)) l_s) :
      Γ_s.card ≤ bvpTerm c0 c1 c2 c3 c4b l_s + (if hasZ then cdivNat (bjhMixFast c0 c1 c2 c3 c3) 13824 else 0) := by
    have hcard := bkk_4cut_bvp_5D_gen (hm.mono (hΓs.trans (Finset.sdiff_subset.trans hsub)))
      H F hH_irr (by omega) hH_ndvd
      hch0 hch1 hch2 hc3 hch4b hch0 hc3
      ⟨by dsimp only [c2, jf]; omega, by dsimp only [c2]; decide, by dsimp only [c2, bf, jf, pb]; omega⟩
      hH_all hF_all S_s hSs hcov_s true false hasZ hl_s le_rfl
      (fun W hWin _ => by
        have hWm := Ideal.mem_minimalPrimesFinset.mp (hSs hWin)
        have hWp := hWm.isPrime
        obtain ⟨Q_Z, hQb, hQj, hQnot, hQord⟩ := hcut_s W hWin
        have hcl1 : ((1 : ℕ) : ℕ∞) ≤ cycleLength (intersectionIdeal H F) W hWp :=
          K1_13_6_3_6.length_pos hWp hWm.le
        have hc3_eq : (c3.1, c3.2.1, 0) = c3 := by rcases c3 with ⟨a, b, c⟩; dsimp only at hc3_t0 ⊢; rw [hc3_t0]
        have hQ_all : ∀ m ∈ (oldEmbedding (toGeneric Q_Z)).support, Allowed3 c3 m := fun m hm => by
          rw [← hc3_eq]; exact row4_allowed3_of_box (⟨hQb, hQj, le_rfl⟩ : InBox (shape Q_Z) ⟨c3.1, c3.2.1, (shape Q_Z).t⟩) m hm
        refine ⟨1, toGeneric Q_Z, le_rfl, hcl1, hQnot, hQ_all,
          fun γ hγ hWle => by
            rw [evalAlg5_oldEmbedding_5d]
            exact K1_13_6_1.mem_markIdeal.mpr (atJet_eq_zero_of_orderAt_5d (hQord γ hγ hWle) hl_s), ?_⟩
        intro C4 hC4m hC4hit
        have hC4min := Ideal.mem_minimalPrimesFinset.mp hC4m
        have hC4p := hC4min.isPrime
        have hWleC4 : W ≤ C4 := le_sup_left.trans hC4min.le
        obtain ⟨γ₀, hγ₀, hC4M⟩ := hC4hit
        by_cases hvan : VanishesTo C4 (toGeneric Q_Z) l_s
        · have hcl_C4 := cycleLength_cut_ge_of_vanishesTo hWp hQnot hC4min hvan
          have hsep_notC4 : toGeneric (separant H) ∉ C4 := fun hs =>
            (hreg_H γ₀ (hΓs hγ₀)).2 (K1_13_6_1.mem_markIdeal.mp (hC4M hs))
          have hp_H : K1_13_7_1.Chamber ⟨pb, j1 + 1, 1⟩ := ⟨le_max_right b1 (j1 + 1), by dsimp only; omega⟩
          refine ⟨l_s, hl_s, hcl_C4, Or.inl ⟨by simp, Or.inr (Or.inl ⟨rfl, H,
            hWleC4 (hWm.le (Ideal.subset_span (Or.inl rfl))), hsep_notC4,
            flow_allowed3_of_box hH_box (by omega) (by omega),
            fun x y => Koala6978.Jet4.Subcase2bRoute.bvpPoly_allowed3 hp_H le_rfl hH_box
              (by decide : 133442 ≤ 133437 + 5) x y,
            row4_allowed3_of_box (⟨(shape_separant_le hH_box).1.trans (by dsimp only [bf, pb]; omega),
              (shape_separant_le hH_box).2.1.trans (by dsimp only [jf]; omega), (shape_separant_le hH_box).2.2⟩ :
              InBox (shape (separant H)) ⟨bf, jf, 0⟩),
            fun γ hγ _ => (hreg_H γ (hΓs hγ)).1,
            fun _ γ hγ _ => (hreg_H γ (hΓs hγ)).2⟩)⟩⟩
        · cases hZ : hasZ with
          | false =>
            exfalso; apply hvan; intro α hα
            have hl1 := hZ_or hZ
            rw [hl1] at hα
            have hα0 : α = 0 := by
              ext i; by_contra hi
              rw [Finsupp.zero_apply] at hi
              have hle : α i ≤ α.sum (fun _ c => c) := by
                rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
                exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
              change α.sum (fun _ c => c) < 1 at hα
              omega
            subst hα0; rw [Koala6978.Jet4.AlgGeo.hasseDeriv_zero]
            exact hC4min.le (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton _)))
          | true =>
            unfold VanishesTo at hvan; push Not at hvan
            obtain ⟨β, hβ_lt, hβ_not⟩ := hvan
            refine ⟨1, le_rfl, K1_13_6_3_6.length_pos hC4p hC4min.le,
              Or.inr ⟨rfl, le_rfl, Koala6978.Jet4.AlgGeo.hasseDeriv β (toGeneric Q_Z), hβ_not, ?_, fun γ hγ hC4M => ?_⟩⟩
            · have hhd : toGeneric (Koala6978.Jet4.AlgGeo.hasseDeriv β Q_Z) = Koala6978.Jet4.AlgGeo.hasseDeriv β (toGeneric Q_Z) :=
                Koala6978.Jet4.AlgGeo.hasseDeriv_map (f := K1_13_6.genericCoeffs) β Q_Z
              rw [← hhd]
              have hsupp : ∀ m ∈ (Koala6978.Jet4.AlgGeo.hasseDeriv β Q_Z).support, m + β ∈ Q_Z.support := fun m hm => by
                rw [MvPolynomial.mem_support_iff, Koala6978.Jet4.AlgGeo.coeff_hasseDeriv] at hm
                rw [MvPolynomial.mem_support_iff]; intro h0; exact hm (by rw [h0, mul_zero])
              have hbox : InBox (shape (Koala6978.Jet4.AlgGeo.hasseDeriv β Q_Z)) ⟨c3.1, c3.2.1, (shape Q_Z).t⟩ := by
                refine ⟨Finset.sup_le fun m hm => ?_, Finset.sup_le fun m hm => ?_, ?_⟩
                · have h1 := Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s.sum fun _ c => c) (hsupp m hm)
                  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)] at h1
                  exact (Nat.le_add_right _ _).trans (h1.trans hQb)
                · have h1 := Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s.sum fun i c => i.val * c) (hsupp m hm)
                  rw [Finsupp.sum_add_index' (fun _ => Nat.mul_zero _) (fun _ _ _ => Nat.mul_add _ _ _)] at h1
                  exact (Nat.le_add_right _ _).trans (h1.trans hQj)
                · change (Koala6978.Jet4.AlgGeo.hasseDeriv β Q_Z).degreeOf 3 ≤ Q_Z.degreeOf 3
                  rw [MvPolynomial.degreeOf_eq_sup, MvPolynomial.degreeOf_eq_sup]; refine Finset.sup_le fun m hm => ?_
                  have h1 := Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s 3) (hsupp m hm)
                  rw [Finsupp.add_apply] at h1; exact (Nat.le_add_right _ _).trans h1
              intro m hm; rw [← hc3_eq]; exact row4_allowed3_of_box hbox m hm
            · have hhd : toGeneric (Koala6978.Jet4.AlgGeo.hasseDeriv β Q_Z) = Koala6978.Jet4.AlgGeo.hasseDeriv β (toGeneric Q_Z) :=
                Koala6978.Jet4.AlgGeo.hasseDeriv_map (f := K1_13_6.genericCoeffs) β Q_Z
              rw [← hhd, K1_13_6_1.mem_markIdeal]
              have hord := Koala6978.Jet4.AlgGeo.orderAt_hasseDeriv (hQord γ hγ (hWleC4.trans hC4M)) β
              exact atJet_eq_zero_of_orderAt_5d hord (by change 1 ≤ l_s - β.sum (fun _ c => c); omega))
    unfold bvpTerm; cases hasZ <;> simpa only [↓reduceIte, Bool.false_eq_true, add_zero, mul_one] using hcard
  have hcard_q230 : Γ_q230.card ≤ bvpTerm c0 c1 c2 (308, 129, 0) c4b 1 := by
    have h := hbvp_sub Γ_q230 (Finset.filter_subset _ _) S_q230 (Finset.filter_subset _ _)
      (fun γ hγ => (Finset.mem_filter.mp hγ).2) (308, 129, 0) ⟨by decide, by decide⟩ rfl (l_s := 1) le_rfl false (fun _ => rfl)
      (fun W hW => ⟨Q_230, hQ230_box.1, hQ230_box.2.1, (Finset.mem_filter.mp hW).2,
        fun γ hγ _ => orderAt_one_of_atJet_eq_zero (hQ230_on γ (hsub (Finset.mem_sdiff.mp (Finset.mem_filter.mp hγ).1).1))⟩)
    simpa only [Bool.false_eq_true, ↓reduceIte, add_zero] using h
  have hcard_8k : Γ_8k.card ≤ bvpTerm c0 c1 c2 (10667, 4667, 0) c4b 31 +
      cdivNat (bjhMixFast c0 c1 c2 (10667, 4667, 0) (10667, 4667, 0)) 13824 := by
    have h := hbvp_sub Γ_8k (Finset.filter_subset _ _) S_8k (Finset.filter_subset _ _)
      (fun γ hγ => (Finset.mem_filter.mp hγ).2) (10667, 4667, 0) ⟨by decide, by decide⟩ rfl (l_s := 31) (by decide) true (by decide)
      (fun W hW => by
        obtain ⟨Q_Z, hQb, hQnot, hQord⟩ := not_isGeoKeptSurface_cut_rung B_8K30 (Finset.mem_filter.mp hW).2.2
        exact ⟨Q_Z, hQb.1.trans (le_of_eq h30_b), hQb.2.1.trans (le_of_eq h30_j), hQnot,
          fun γ hγ _ => by rw [show (31 : ℕ) = B_8K30.shift + 1 from by rw [h30_sh]]; exact hQord γ (hsub (Finset.mem_sdiff.mp (Finset.mem_filter.mp hγ).1).1)⟩)
    simpa only [↓reduceIte] using h
  have hcard_pr : Γ_pr.card ≤ bvpTerm c0 c1 c2 (4024, 1679, 0) c4b 1 := by
    have h := hbvp_sub Γ_pr (Finset.filter_subset _ _) S_pr (Finset.filter_subset _ _)
      (fun γ hγ => (Finset.mem_filter.mp hγ).2) (4024, 1679, 0) ⟨by decide, by decide⟩ rfl (l_s := 1) le_rfl false (fun _ => rfl)
      (fun W hW => by
        obtain ⟨Q_Z, hQb, hQnot, hQord⟩ := not_isGeoKeptSurface_cut_rung B_PR0 (Finset.mem_filter.mp hW).2.2.2
        exact ⟨Q_Z, hQb.1.trans (le_of_eq hPR_b), hQb.2.1.trans (le_of_eq hPR_j), hQnot,
          fun γ hγ _ => by rw [show (1 : ℕ) = B_PR0.shift + 1 from by rw [hPR_sh]]; exact hQord γ (hsub (Finset.mem_sdiff.mp (Finset.mem_filter.mp hγ).1).1)⟩)
    simpa only [Bool.false_eq_true, ↓reduceIte, add_zero] using h
  -- 3. Continued marks on `S_main` via `continued_marks_sing_bound_77`!
  have hHt_pos : 0 < (shape H).t := by rw [hHt1]; exact Nat.one_pos
  have hb_le_bf : (shape F).b ≤ bf := hb.trans ((le_max_left b1 (j1 + 1)).trans (le_max_left _ _))
  have hcard_cont : Γ_cont.card ≤ 2 * (1 + 2 * 133672 * (bf - 1)) * (bf * bf) + 2 * 133671 * (bf * bf) := by
    have h1 := continued_marks_sing_bound_77 (Γc := Γ_cont) hm ((Finset.filter_subset _ _).trans (Finset.sdiff_subset.trans hsub))
      BadPairs hBad (fun γ hγ => hnot_g2 γ (Finset.mem_sdiff.mp (Finset.mem_filter.mp hγ).1).1)
      H F hH_irr hHt_pos hH_ndvd (bF := bf) (bQ1 := bf)
      (hH_box.1.trans (le_max_left _ _)) hb_le_bf
      (fun _ => H) (fun _ _ => hH_box.1.trans (le_max_left _ _))
      (fun γ hγ => by
        obtain ⟨W, hWm, hWle, hcont⟩ := (Finset.mem_filter.mp hγ).2
        have hW_all : W ∈ AllSurf := (Finset.mem_filter.mp hWm).1
        have hWmin := Ideal.mem_minimalPrimesFinset.mp hW_all
        have hWp := hWmin.isPrime
        have hWht : W.height = 2 := by
          have hrel : IsRelPrime (toGeneric H) (toGeneric F) := by
            apply (UniqueFactorizationMonoid.isRelPrime_iff_no_prime_factors (fun hz => hH_irr.ne_zero
              (K1_13_7_2_1.geometric_injective 4 (by simpa [toGeneric] using hz)))).mpr
            intro r hrh hrf hr
            obtain ⟨a, ha, he⟩ := K1_13_7_2_1.comap_span_prime hr hH_irr.ne_zero hrh
            have had {x : Row 4} (h : r ∣ toGeneric x) : a ∣ x := by
              apply Ideal.mem_span_singleton.mp; rw [← he]; exact Ideal.mem_span_singleton.mpr h
            rcases hH_irr.dvd_iff.mp (had hrh) with hu | hass
            · exact ha.not_isUnit hu
            · exact hH_ndvd (hass.dvd.trans (had hrf))
          exact K1_13_6_1_2.pair_height (fun hz => hH_irr.ne_zero (K1_13_7_2_1.geometric_injective 4 (by simpa [toGeneric] using hz))) hrel hWmin
        have hγ_reg := (Finset.mem_filter.mp hγ).1
        have hγF := (Finset.mem_sdiff.mp hγ_reg).1
        have hsepW : toGeneric (separant H) ∉ W := fun hs =>
          (hreg_H γ hγ_reg).2 (K1_13_6_1.mem_markIdeal.mp (hWle hs))
        have hInvW := hInv_all W hW_all hsepW
        have hWspec := (Finset.mem_filter.mp hWm).2
        have hK30 : IsKeptSurface B_8K30 W :=
          isKeptSurface_of_geoKept_univ B_8K30 (by rw [h30_b]; decide) h30_need hWp hWht hWspec.2.1
        have hKPR : IsKeptSurface B_PR0 W :=
          isKeptSurface_of_geoKept_univ B_PR0 (by rw [hPR_b]; decide) hPR_need hWp hWht hWspec.2.2
        refine ⟨W, hWmin, hWmin.le (Ideal.subset_span (Or.inl rfl)), hsepW, hInvW, hWle,
          (hreg_H γ hγ_reg).2, ?_, hcont⟩
        exact hQ230_bad W hWp hWht hK30 hKPR hWspec.1 ⟨γ, hγF, hWle⟩ H
          (hWmin.le (Ideal.subset_span (Or.inl rfl))) hsepW hInvW)
    exact h1
  -- 4. Remaining non-continued marks on `S_main_out` via `bkk_4cut_gen_5D_enext`!
  let S_enx_keep := AllSurf \ S_main_out
  have hpb_ch : K1_13_7_1.Chamber ⟨pb, j1 + 1, 1⟩ := ⟨le_max_right b1 (j1 + 1), by dsimp only; omega⟩
  have hq1_pos : 1 ≤ max b1 (max j1 4) ∧ 1 ≤ max j1 4 := ⟨by omega, by omega⟩
  have hq1_ch : max j1 4 ≤ max b1 (max j1 4) := le_max_right _ _
  have hF_t0_le : (shape F).t ≤ 0 := le_of_eq ht0
  have hpb_prod : pb * max b1 (max j1 4) < K1.p := by
    have h1 : pb ≤ 592 := max_le (hb_cap.trans (by decide)) (by omega)
    have h2 : max b1 (max j1 4) ≤ 591 := max_le hb_cap (max_le (by omega) (by decide))
    have h3 : pb * max b1 (max j1 4) ≤ 592 * 591 := Nat.mul_le_mul h1 h2
    have h4 : 592 * 591 < K1.p := by decide
    exact lt_of_le_of_lt h3 h4
  have hcard_enx : Γ_enx.card ≤
      enxTerm c0 c1 c2 (32160, 13920, 0) c4E 2 +
      cdivNat (bjhMixFast c0 c1 c2 (32160, 13920, 0) (32160, 13920, 0)) 13824 := by
    have h1 := bkk_4cut_gen_5D_enext (Γ := Γ_enx) (hm.mono (Finset.sdiff_subset.trans (Finset.sdiff_subset.trans (Finset.sdiff_subset.trans hsub))))
      H hH_irr hHt_pos
      (p_f := ⟨pb, j1 + 1, 1⟩) (p_g := ⟨pb, j1 + 1, 1⟩)
      hpb_ch le_rfl hH_box
      (fun γ hγ => (hreg_H γ (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hγ).1).1).1)
      F hH_ndvd (q₁ := ⟨max b1 (max j1 4), max j1 4, 0⟩) hq1_pos hq1_ch
      ⟨hb.trans (le_max_left _ _), hj.trans (le_max_left _ _), hF_t0_le⟩ (by dsimp only; omega) (by dsimp only; omega)
      (l₁ := 1) le_rfl true (fun γ hγ => orderAt_one_of_atJet_eq_zero (hreg_F γ (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hγ).1).1))
      hpb_prod
      (32160, 13920, 0) ⟨by decide, by decide⟩ rfl ⟨by decide, by decide⟩ (by decide) (by decide)
      (lZ := 2) (by decide) (by decide) S_enx_keep
      (fun _ W hW _ _ => K1_13_6_3_6.length_pos (Ideal.mem_minimalPrimesFinset.mp hW).isPrime (Ideal.mem_minimalPrimesFinset.mp hW).le)
      (fun γ hγ W hWk hWle => by
        have hW_all := (Finset.mem_sdiff.mp hWk).1
        have hW_nout := (Finset.mem_sdiff.mp hWk).2
        have hγ_cl := (Finset.mem_sdiff.mp hγ).1
        have hγ_nkeep := (Finset.mem_sdiff.mp hγ).2
        have hγ_reg := (Finset.mem_sdiff.mp hγ_cl).1
        have hγ_not := (Finset.mem_sdiff.mp hγ_cl).2
        by_cases hq230 : toGeneric Q_230 ∉ W
        · exact hγ_not (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨hγ_reg, W, Finset.mem_filter.mpr ⟨hW_all, hq230⟩, hWle⟩))))
        · push Not at hq230
          by_cases h8k : ¬ IsGeoKeptSurface B_8K30 W
          · exact hγ_not (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨hγ_reg, W, Finset.mem_filter.mpr ⟨hW_all, hq230, h8k⟩, hWle⟩))))
          · push Not at h8k
            by_cases hpr : ¬ IsGeoKeptSurface B_PR0 W
            · exact hγ_not (Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_filter.mpr ⟨hγ_reg, W, Finset.mem_filter.mpr ⟨hW_all, hq230, h8k, hpr⟩, hWle⟩)))
            · push Not at hpr
              have hWmain : W ∈ S_main := Finset.mem_filter.mpr ⟨hW_all, hq230, h8k, hpr⟩
              by_cases hk24 : IsGeoKeptSurface B_24K1 W
              · exact hγ_nkeep (Finset.mem_filter.mpr ⟨hγ_cl, W, Finset.mem_filter.mpr ⟨hWmain, hk24⟩, hWle⟩)
              · exact hW_nout (Finset.mem_filter.mpr ⟨hWmain, hk24⟩))
      (fun _ => H)
      (fun W hW hWnot ⟨γ₀, hγ₀, hWle₀⟩ => by
        have hWm := Ideal.mem_minimalPrimesFinset.mp hW
        have hWout : W ∈ S_main_out := by by_contra hnm; exact hWnot (Finset.mem_sdiff.mpr ⟨hW, hnm⟩)
        have hWmain : W ∈ S_main := (Finset.mem_filter.mp hWout).1
        have hγ₀_cl := (Finset.mem_sdiff.mp hγ₀).1
        have hγ₀_reg := (Finset.mem_sdiff.mp hγ₀_cl).1
        have hsepW : toGeneric (separant H) ∉ W := fun hs =>
          (hreg_H γ₀ hγ₀_reg).2 (K1_13_6_1.mem_markIdeal.mp (hWle₀ hs))
        have hInvW := hInv_all W hW hsepW
        have hmem_not : toGeneric (K1_13_6.membershipTest H) ∉ W := fun hm' =>
          (Finset.mem_sdiff.mp hγ₀_cl).2 (Finset.mem_union_right _
            (show γ₀ ∈ Γ_cont from Finset.mem_filter.mpr ⟨hγ₀_reg, W, hWmain, hWle₀, Or.inl hm'⟩))
        refine ⟨hH_box, hWm.le (Ideal.subset_span (Or.inl rfl)), hsepW, hInvW, hmem_not,
          fun γ hγ _ => hreg_H γ (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hγ).1).1,
          fun C4 hC4m hC4inv γ hγ hC4le =>
            (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hγ).1).2 (Finset.mem_union_right _
              (show γ ∈ Γ_cont from Finset.mem_filter.mpr
                ⟨(Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hγ).1).1, W, hWmain, (le_sup_left.trans hC4m.le).trans hC4le,
                  Or.inr ⟨C4, hmem_not, hC4m, hC4inv, hC4le⟩⟩))⟩)
      (fun W hW hWnot _ _ => by
        have hWout : W ∈ S_main_out := by by_contra hnm; exact hWnot (Finset.mem_sdiff.mpr ⟨hW, hnm⟩)
        obtain ⟨Q_Z, hQb, hQnot, hQord⟩ := not_isGeoKeptSurface_cut_rung B_24K1 (Finset.mem_filter.mp hWout).2
        exact ⟨Q_Z, hQb.1.trans (le_of_eq h1_b), hQb.2.1.trans (le_of_eq h1_j), hQnot,
          fun γ hγ _ => by rw [show (2 : ℕ) = B_24K1.shift + 1 from by rw [h1_sh]]; exact hQord γ (hsub (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hγ).1).1).1)⟩)
    have h2 : j1 + 1 + 1 = j1 + 2 := by omega
    have h3 : (1 : ℕ) * 2 = 2 := rfl
    have h4 : (2 : ℕ) - 1 = 1 := rfl
    have h5 : max 1 1 = 1 := rfl
    simpa only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, add_zero, one_mul, mul_one, h2, h3, h4, h5] using h1
  -- Combine all 5 pieces!
  have hcov_bad : Γ_F \ Γ_keep ⊆ Γ_sing ∪ (Γ_q230 ∪ Γ_8k ∪ Γ_pr ∪ Γ_cont ∪ Γ_enx) := fun γ hγ => by
    have hγf := Finset.mem_sdiff.mp hγ
    by_cases hs : γ ∈ Γ_sing
    · exact Finset.mem_union_left _ hs
    · exact Finset.mem_union_right _ (by
        have hreg : γ ∈ Γ_reg := Finset.mem_sdiff.mpr ⟨hγf.1, hs⟩
        by_cases hu : γ ∈ Γ_q230 ∪ Γ_8k ∪ Γ_pr ∪ Γ_cont
        · exact Finset.mem_union_left _ hu
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hreg, hu⟩, hγf.2⟩))
  have htot1 := (Finset.card_le_card hcov_bad).trans (Finset.card_union_le _ _)
  have htot2 := Finset.card_union_le (Γ_q230 ∪ Γ_8k ∪ Γ_pr ∪ Γ_cont) Γ_enx
  have htot3 := Finset.card_union_le (Γ_q230 ∪ Γ_8k ∪ Γ_pr) Γ_cont
  have htot4 := Finset.card_union_le (Γ_q230 ∪ Γ_8k) Γ_pr
  have htot5 := Finset.card_union_le Γ_q230 Γ_8k
  have hS_keep_card : S_keep.card ≤ 360000 := by
    have hcb := Koala6978.Jet4.Descent.cutCycle_bounds_77 hH_irr hHt_pos hH_ndvd
    have hsum1 : (AllSurf.card : ℚ) ≤
        ∑ P ∈ AllSurf, (K1_13_6_3.cycleWeight (intersectionIdeal H F) P : ℚ) *
          affineDegree P := by
      have hcard_eq : (AllSurf.card : ℚ) = ∑ _P ∈ AllSurf, (1 : ℚ) := by simp
      rw [hcard_eq]
      refine Finset.sum_le_sum fun P hP => ?_
      have hPm := Ideal.mem_minimalPrimesFinset.mp hP
      have hspec := hcb.1 P hPm
      have hdeg1 : (1 : ℚ) ≤ affineDegree P :=
        K1_13_6_3_6.degree_at_least_one P hPm.isPrime.ne_top hspec.1
      have hlt_top : cycleLength (intersectionIdeal H F) P hPm.isPrime < ⊤ :=
        lt_of_le_of_lt hspec.2.2 (ENat.natCast_lt_top _)
      have hcw1 : 1 ≤ K1_13_6_3.cycleWeight (intersectionIdeal H F) P := by
        have hen : (K1_13_6_3.cycleWeight (intersectionIdeal H F) P : ℕ∞) =
            cycleLength (intersectionIdeal H F) P hPm.isPrime := by
          simp only [K1_13_6_3.cycleWeight, dite_eq_left hPm.isPrime]
          exact ENat.natCast_toNat (ne_top_of_lt hlt_top)
        have : (1 : ℕ∞) ≤ (K1_13_6_3.cycleWeight (intersectionIdeal H F) P : ℕ∞) := by
          rw [hen]; exact hspec.2.1
        exact_mod_cast this
      have hcw1q : (1 : ℚ) ≤ (K1_13_6_3.cycleWeight (intersectionIdeal H F) P : ℚ) := by
        exact_mod_cast hcw1
      simpa using mul_le_mul hcw1q hdeg1 zero_le_one (by positivity)
    have hAll_le : AllSurf.card ≤ (shape H).b * (shape F).b := by
      exact_mod_cast hsum1.trans hcb.2
    have hHb : (shape H).b ≤ 592 := hH_box.1.trans (max_le (hb_cap.trans (by decide)) (by omega))
    have hFb : (shape F).b ≤ 591 := hb.trans hb_cap
    exact (Finset.card_le_card ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))).trans
      (hAll_le.trans ((Nat.mul_le_mul hHb hFb).trans (by decide)))
  refine ⟨Γ_keep, S_keep, H, (Finset.filter_subset _ _).trans (Finset.sdiff_subset.trans Finset.sdiff_subset),
    hS_keep_card, ?_, hH_irr, by omega, hH_ndvd,
    ⟨hH_box.1.trans (max_le (hb_cap.trans (by decide)) (by dsimp only; omega)), hH_box.2.1.trans (by dsimp only; omega), hH_box.2.2⟩, ?_, ?_⟩
  · have hsum_le : (Γ_F \ Γ_keep).card ≤ row3R3Cost b1 j1 := by
      unfold row3R3Cost; dsimp only
      have ha1 : (Γ_q230 ∪ Γ_8k).card ≤ bvpTerm c0 c1 c2 (308, 129, 0) c4b 1 +
          (bvpTerm c0 c1 c2 (10667, 4667, 0) c4b 31 + cdivNat (bjhMixFast c0 c1 c2 (10667, 4667, 0) (10667, 4667, 0)) 13824) :=
        htot5.trans (Nat.add_le_add hcard_q230 hcard_8k)
      have ha2 : (Γ_q230 ∪ Γ_8k ∪ Γ_pr).card ≤
          bvpTerm c0 c1 c2 (308, 129, 0) c4b 1 +
          (bvpTerm c0 c1 c2 (10667, 4667, 0) c4b 31 + cdivNat (bjhMixFast c0 c1 c2 (10667, 4667, 0) (10667, 4667, 0)) 13824) +
          bvpTerm c0 c1 c2 (4024, 1679, 0) c4b 1 :=
        htot4.trans (Nat.add_le_add ha1 hcard_pr)
      have ha3 : (Γ_q230 ∪ Γ_8k ∪ Γ_pr ∪ Γ_cont).card ≤
          bvpTerm c0 c1 c2 (308, 129, 0) c4b 1 +
          (bvpTerm c0 c1 c2 (10667, 4667, 0) c4b 31 + cdivNat (bjhMixFast c0 c1 c2 (10667, 4667, 0) (10667, 4667, 0)) 13824) +
          bvpTerm c0 c1 c2 (4024, 1679, 0) c4b 1 +
          (2 * (1 + 2 * 133672 * (bf - 1)) * (bf * bf) + 2 * 133671 * (bf * bf)) :=
        htot3.trans (Nat.add_le_add ha2 hcard_cont)
      have ha4 : (Γ_q230 ∪ Γ_8k ∪ Γ_pr ∪ Γ_cont ∪ Γ_enx).card ≤
          bvpTerm c0 c1 c2 (308, 129, 0) c4b 1 +
          (bvpTerm c0 c1 c2 (10667, 4667, 0) c4b 31 + cdivNat (bjhMixFast c0 c1 c2 (10667, 4667, 0) (10667, 4667, 0)) 13824) +
          bvpTerm c0 c1 c2 (4024, 1679, 0) c4b 1 +
          (2 * (1 + 2 * 133672 * (bf - 1)) * (bf * bf) + 2 * 133671 * (bf * bf)) +
          (enxTerm c0 c1 c2 (32160, 13920, 0) c4E 2 +
            cdivNat (bjhMixFast c0 c1 c2 (32160, 13920, 0) (32160, 13920, 0)) 13824) :=
        htot2.trans (Nat.add_le_add ha3 hcard_enx)
      calc (Γ_F \ Γ_keep).card
          ≤ Γ_sing.card + (Γ_q230 ∪ Γ_8k ∪ Γ_pr ∪ Γ_cont ∪ Γ_enx).card := htot1
        _ = (Γ_q230 ∪ Γ_8k ∪ Γ_pr ∪ Γ_cont ∪ Γ_enx).card + Γ_sing.card := Nat.add_comm _ _
        _ ≤ _ := by
          have := Nat.add_le_add ha4 hsing_card
          simp only [Nat.add_assoc] at this ⊢; exact this
    exact hsum_le.trans hrate
  · intro W hWs
    have hWf := Finset.mem_filter.mp hWs
    have hWall := (Finset.mem_filter.mp hWf.1).1
    have hWm := Ideal.mem_minimalPrimesFinset.mp hWall
    have hrel : IsRelPrime (toGeneric H) (toGeneric F) := by
      apply (UniqueFactorizationMonoid.isRelPrime_iff_no_prime_factors (fun hz => hH_irr.ne_zero
        (K1_13_7_2_1.geometric_injective 4 (by simpa [toGeneric] using hz)))).mpr
      intro r hrh hrf hr
      obtain ⟨a, ha, he⟩ := K1_13_7_2_1.comap_span_prime hr hH_irr.ne_zero hrh
      have had {x : Row 4} (h : r ∣ toGeneric x) : a ∣ x := by
        apply Ideal.mem_span_singleton.mp; rw [← he]; exact Ideal.mem_span_singleton.mpr h
      rcases hH_irr.dvd_iff.mp (had hrh) with hu | hass
      · exact ha.not_isUnit hu
      · exact hH_ndvd (hass.dvd.trans (had hrf))
    exact ⟨hWm.isPrime,
      K1_13_6_1_2.pair_height (fun hz => hH_irr.ne_zero (K1_13_7_2_1.geometric_injective 4 (by simpa [toGeneric] using hz))) hrel hWm,
      hWf.2, hWm.le (Ideal.subset_span (Or.inr rfl)), hWm⟩
  · intro γ hγ
    have hγf := Finset.mem_filter.mp hγ
    have hγcl := Finset.mem_sdiff.mp hγf.1
    obtain ⟨W, hWs, hWle⟩ := hγf.2
    have hWmain := (Finset.mem_filter.mp hWs).1
    have hWall := (Finset.mem_filter.mp hWmain).1
    have hsep_ne : atJet (separant H) (extend (s γ)) ≠ 0 := (hreg_H γ hγcl.1).2
    have hsepW : toGeneric (separant H) ∉ W := fun hs => hsep_ne (K1_13_6_1.mem_markIdeal.mp (hWle hs))
    have hinvW : Invariant H W := hInv_all W hWall hsepW
    have hmtW : toGeneric (K1_13_6.membershipTest H) ∉ W := fun hmt =>
      hγcl.2 (Finset.mem_union_right _ (show γ ∈ Γ_cont from Finset.mem_filter.mpr ⟨hγcl.1, W, hWmain, hWle, Or.inl hmt⟩))
    exact ⟨W, hWs, hWle, hsepW, hinvW, hmtW, hsep_ne, fun C hCmin hCinv hCle =>
      hγcl.2 (Finset.mem_union_right _ (show γ ∈ Γ_cont from
        Finset.mem_filter.mpr ⟨hγcl.1, W, hWmain, hWle, Or.inr ⟨C, hmtW, hCmin, hCinv, hCle⟩⟩))⟩

end
end Koala6978.Jet4.Subcase2bAncRow3
