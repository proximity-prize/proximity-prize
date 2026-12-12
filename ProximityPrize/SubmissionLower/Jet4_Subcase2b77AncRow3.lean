import ProximityPrize.SubmissionLower.Jet4_Subcase2bAncRow3
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 800000
set_option maxRecDepth 50000

namespace Koala6978.Jet4.Subcase2b77AncRow3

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

open Koala6978.Jet4.Subcase2bAncRow3 (isKeptSurface_of_geoKept_univ)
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

/-- `R3` (`24K@22 → 24K@1`) `Row 3` handler: `≤ 1,273 B * ((shape F).b + 7 * (shape F).j)`
    (`W ≤ 600`), exporting `H` (`InBox ⟨600, 86, 1⟩`) with full `GoodSurface2b` invariants on `S_keep`! -/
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
    (hw : (shape F).b + 7 * (shape F).j ≤ 600)
    (hon : ∀ γ ∈ Γ_F, atJet F (extend (s γ)) = 0) :
    ∃ (Γ_keep : Finset K) (S_keep : Finset (Ideal GeoJets)) (H : Row 4),
      Γ_keep ⊆ Γ_F ∧
      S_keep.card ≤ 360000 ∧
      (Γ_F \ Γ_keep).card ≤ 1273000000000 * ((shape F).b + 7 * (shape F).j) ∧
      Irreducible H ∧ 1 ≤ (shape H).t ∧ ¬ H ∣ F ∧ InBox (shape H) ⟨600, 86, 1⟩ ∧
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
  obtain ⟨b1, j1, hb, hj, hb_cap, hj_cap, hrate⟩ := Koala6978.Jet4.Subcase2bAncAuxDefs.row3R3_tile hj2 hj2b hw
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
        have h1 : j1 * b1 ≤ 85 * 600 := Nat.mul_le_mul hj_cap hb_cap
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
        have h1 : (shape H).b ≤ 600 := hH_box.1.trans (max_le hb_cap (by omega))
        have h2 : (shape F).b ≤ 600 := hb.trans hb_cap
        have h3 : (shape H).b * (shape F).b ≤ 600 * 600 := Nat.mul_le_mul h1 h2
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
    have h1 : pb ≤ 600 := max_le hb_cap (by omega)
    have h2 : max b1 (max j1 4) ≤ 600 := max_le hb_cap (max_le (by omega) (by decide))
    have h3 : pb * max b1 (max j1 4) ≤ 600 * 600 := Nat.mul_le_mul h1 h2
    have h4 : 600 * 600 < K1.p := by decide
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
    have hHb : (shape H).b ≤ 600 := hH_box.1.trans (max_le hb_cap (by omega))
    have hFb : (shape F).b ≤ 600 := hb.trans hb_cap
    exact (Finset.card_le_card ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))).trans
      (hAll_le.trans ((Nat.mul_le_mul hHb hFb).trans (by decide)))
  refine ⟨Γ_keep, S_keep, H, (Finset.filter_subset _ _).trans (Finset.sdiff_subset.trans Finset.sdiff_subset),
    hS_keep_card, ?_, hH_irr, by omega, hH_ndvd,
    ⟨hH_box.1.trans (max_le hb_cap (by dsimp only; omega)), hH_box.2.1.trans (by dsimp only; omega), hH_box.2.2⟩, ?_, ?_⟩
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
end Koala6978.Jet4.Subcase2b77AncRow3
