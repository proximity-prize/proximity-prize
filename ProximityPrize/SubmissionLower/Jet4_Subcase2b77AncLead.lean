import ProximityPrize.SubmissionLower.Jet4_Subcase2bAncLead
import ProximityPrize.SubmissionLower.Jet4_Subcase2b77AncLeadDefs
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 200000

namespace Koala6978.Jet4.Subcase2b77AncLead

noncomputable section

open Polynomial Finset MvPolynomial
open P3 (K I node)
open K1_13 (Geom Row Shape shape InBox embed extend atJet jet OnFactor OrderAt indexDegree
  chart ceilDiv taylorLength topLead TrueWeightLE)
open K1_13_2_2 (JetExp gradeWeight oldWeight)
open K1_13_6 (GeoJets GeoField GenericField toGeneric genericCoeffs evalGeneric separant partialFlow
  flowNumerator intersectionIdeal divisorIdeal cycleLength CanonicalChart Invariant markIdeal)
open K1_13_7_2 (LiftedSurface liftLower lowerFlow eval_liftLower eval_lowerFlow)
open K1_13_7_2_1 (liftLower_ne_zero degreeOf_liftLower)
open Koala6978.Jet4.Descent (agreement6977 bankDegree6977 Messages6977 errors6977 incidenceGap6977)
open Koala6978.Jet4.Row4Bank24000 (cutoff24000 layerWidth24000
  maxOrder24000 layerNeed24000 symCount24000 primaryBox24000 sourceRank24000
  TrueWeightLE24000 JetsBounded24000 Contact24000 BankRow24000
  jetExponents24000 jetExponents24000_finite jetColumns24000 jetColumns24000_card
  row4_24000_primary_rank_77)
open Koala6978.Jet4.Subcase2bCore (linWeight shape4 shape4_mul_eq
  Box4Submodule quotientSubmodule quotientSubmodule_le_box4_sub)
open Koala6978.Jet4.Subcase2bCertBase (CAP_UNIT capW8000 chShape g0Box)
open Koala6978.Jet4.Subcase2bPers24Base (S4_24000 ambCount24000_ub_shift
  jetSubmodule24000 jetSubmodule24000_finite jetSubmodule24000_finrank
  jetSubmoduleShift24 jetSubmoduleShift24_finite jetSubmoduleShift24_finrank_le
  quotientSubmodule_le_jetSubmoduleShift24)
open Koala6978.Jet4.Subcase2bPers24BDefs (maxPersistentB24B)
open Koala6978.Jet4.Subcase2bAncLeadDefs (isPers24BShape2b needL24K pow24K pers_ba_24k_le
  boxKillBlock24K boxKillBlock_68_chk boxKillBlock_160_chk
  t2qCostFormula t2qCostFormula_mono_b21 t2qCostFormula_mono_j21 t2qCostFormula_superadd21
  t2qCostFormula_top_le t2qCostFormula_p382_pair)

open Koala6978.Jet4.Case2C (maxPersistentB liftLower_box_78)
open Koala6978.Jet4.Subcase2b (GenJets toGen genToGeo toGen_injective genToGeo_injective
  genToGeo_comp_toGen support_toGen support_genToGeo shape4_toGen
  GoodSurface2b isPersPR714Shape2b
  orderAtPrimeGen orderAtPrimeGen0 orderAtPrimeGen0_of_isPrime
  orderAtPrimeGen_zero_of_not_mem orderAtPrimeGen_pos_of_mem
  orderAtPrimeGen_ge_of_mem_symPow orderAtPrimeGen_mul orderAtPrimeGen_pderiv_ge
  bent_mixed_weighted_77 finset_sum_union_le_nat height_comap_genToGeo_eq)
open Koala6978.Jet4.Subcase2bRoute (exists_pow_mul_not_dvd_row4)
open Koala6978.Jet4.Subcase2bRow4 (firstMixedBudget77 row2_count_77_gen
  invariant_of_dvd_flowNumerator
  leadRow3 leadRow3_ne_zero leadRow3_totalDegree_le leadRow3_indexDegree_le
  atJet_leadRow3_eq_topLead topLead_eq_zero_of_associated
  resRow3 resRow3_ne_zero resRow3_eval resRow3_totalDegree_le resRow3_indexDegree_le
  t2qCost lowerFlow_box_77 continued_marks_bound_gen_77)
open scoped BigOperators Polynomial WithZero Classical

open Koala6978.Jet4.Subcase2bAncLead (trueWeight_of_pow76_24k dvd_row4_of_toGen_dvd pow_dvd_row4_of_toGen_pow_dvd t2_lead_reg_bound_24b)
open Koala6978.Jet4.Subcase2b77AncLeadDefs
open Koala6978.Jet4.Subcase2b77AncSupply (shiftOneSupply77)

theorem bad_pers_pow_24k_dvd
    {w : K1.I → K1.K} {Γ : Finset K1.K} {s : K1.K → Polynomial K1.K}
    (hm : Messages6977 w Γ s)
    (T2 : Finset (Ideal GeoJets)) (Γ₂ : Ideal GeoJets → Finset K1.K)
    (hgood : ∀ ZP ∈ T2, GoodSurface2b hm ZP (Γ₂ ZP))
    {r : ℕ}
    (Q : Row 4) (hQ0 : Q ≠ 0) (hQbox : InBox (shape Q) primaryBox24000)
    (hQ_T2 : ∀ ZP (hZP : ZP ∈ T2),
      letI : (ZP.comap genToGeo).IsPrime := by haveI := (hgood ZP hZP).hZ_prime; exact Ideal.comap_isPrime genToGeo ZP
      Koala6978.Jet4.Subcase2bCore.MemSymbolicPower (ZP.comap genToGeo) r (toGen Q))
    {R_row : Row 4} (hR_irr : Irreducible R_row) (hR_gen_irr : Irreducible (toGen R_row))
    (hpers : isPersPR714Shape2b (shape R_row).b (shape R_row).j (shape R_row).t = true)
    (hgt : capW8000 (linWeight 1 5 9 (shape R_row)) * CAP_UNIT <
      ∑ ZP ∈ T2.filter (fun ZP => toGen R_row ∈ ZP.comap genToGeo), (Γ₂ ZP).card) :
    R_row ^ (r - needL77 (shape R_row).b (shape R_row).j (shape R_row).t) ∣ Q := by
  classical
  set L := needL77 (shape R_row).b (shape R_row).j (shape R_row).t
  by_cases hrL : r ≤ L
  · have h0 : r - L = 0 := by omega
    rw [h0, pow_zero]; exact one_dvd Q
  · have hp_parts : 1 ≤ (shape R_row).t ∧ (shape R_row).t ≤ 3 ∧
        3 * (shape R_row).t ≤ (shape R_row).j ∧ (shape R_row).j ≤ 10 ∧
        (shape R_row).b ≤ maxPersistentB (shape R_row).j := by
      unfold isPersPR714Shape2b at hpers
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hpers
      exact ⟨hpers.1.1.1.1, hpers.1.1.1.2, hpers.1.1.2, hpers.1.2, hpers.2⟩
    obtain ⟨m, H, hQeq, hndvd⟩ := exists_pow_mul_not_dvd_row4 hR_irr hp_parts.1 hQ0
    by_cases hmk : r - L ≤ m
    · exact ⟨R_row ^ (m - (r - L)) * H, by rw [hQeq, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hmk]⟩
    · exfalso
      have hH0 : H ≠ 0 := fun h0 => hQ0 (by rw [hQeq, h0, mul_zero])
      have hRgen0 : toGen R_row ≠ 0 := hR_gen_irr.ne_zero
      have hHgen0 : toGen H ≠ 0 := fun h0 => hH0 (toGen_injective (h0.trans (map_zero _).symm))
      have hndvd_gen : ¬ (toGen R_row ∣ toGen H) := fun hd => hndvd (dvd_row4_of_toGen_dvd hR_irr hp_parts.1 hd)
      have hrel_RH : IsRelPrime (toGen R_row) (toGen H) :=
        hR_gen_irr.isRelPrime_iff_not_dvd.mpr hndvd_gen
      let S2 : Finset (Ideal GeoJets) := T2.filter fun ZP => toGen R_row ∈ ZP.comap genToGeo
      let S2_1 := S2.filter fun ZP => orderAtPrimeGen0 (ZP.comap genToGeo) (toGen R_row) = 1
      let S2_ge2 := S2.filter fun ZP => 2 ≤ orderAtPrimeGen0 (ZP.comap genToGeo) (toGen R_row)
      have hS2_cov : S2 ⊆ S2_1 ∪ S2_ge2 := by
        intro ZP hZP
        have hZf := Finset.mem_filter.mp hZP
        haveI : (ZP.comap genToGeo).IsPrime := by haveI := (hgood ZP hZf.1).hZ_prime; exact Ideal.comap_isPrime genToGeo ZP
        have hpos : 1 ≤ orderAtPrimeGen0 (ZP.comap genToGeo) (toGen R_row) := by
          rw [orderAtPrimeGen0_of_isPrime]; exact orderAtPrimeGen_pos_of_mem _ hZf.2 hRgen0
        by_cases h1 : orderAtPrimeGen0 (ZP.comap genToGeo) (toGen R_row) = 1
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hZP, h1⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hZP, by omega⟩)
      have hshR : shape4 (toGen R_row) = shape R_row := shape4_toGen R_row
      have hR_b1 : 1 ≤ (shape R_row).b := by
        have := Koala6978.Jet4.Subcase2bSound.shape4_three_t_le_j (toGen R_row)
        have hjt := Koala6978.Jet4.Subcase2bSound.shape4_j_le_two_b_add_t (toGen R_row)
        rw [hshR] at this hjt; omega
      have hR_jt : (shape R_row).j - (shape R_row).t ≤ 2 * (shape R_row).b := by
        have := Koala6978.Jet4.Subcase2bSound.shape4_j_le_two_b_add_t (toGen R_row); rw [hshR] at this; omega
      let g0B : Shape := g0Box (shape R_row).b (shape R_row).j (shape R_row).t
      have hbox_g0 : InBox (shape4 (toGen R_row)) g0B := by
        rw [hshR]; unfold g0B g0Box InBox; exact ⟨le_max_left _ _, le_max_left _ _, le_rfl⟩
      have hg0_jb : g0B.j ≤ g0B.b := le_max_right _ _
      have hg0_t1 : 1 ≤ g0B.t := hp_parts.1
      have hg0_3t : 3 * g0B.t + 3 ≤ g0B.j := le_max_right _ _
      have hS2_1_le : 1920 * (L + 1) * (∑ ZP ∈ S2_1, (Γ₂ ZP).card) ≤
          Koala6978.Jet4.Subcase2bCore.B_A g0B (chShape (shape R_row)) primaryBox24000 := by
        have hbent := bent_mixed_weighted_77 hm S2_1 Γ₂
          (fun ZP hZ => hgood ZP (Finset.filter_subset _ _ (Finset.filter_subset _ _ hZ)))
          g0B (toGen R_row) hR_gen_irr (by rw [hshR]; exact hp_parts.1)
          (by rw [hshR]; exact hp_parts.2.1.trans_lt (by decide))
          (fun ZP hZ => (Finset.mem_filter.mp (Finset.filter_subset _ _ hZ)).2)
          hbox_g0 hg0_jb hg0_t1 hg0_3t (toGen R_row) (toGen H) hRgen0 hHgen0 hrel_RH
        have hH_box : InBox (chShape (shape4 (toGen H))) primaryBox24000 := by
          have hHb : (shape4 (toGen H)).b ≤ (shape4 (toGen Q)).b := by
            by_cases hm0 : m = 0
            · subst hm0; rw [pow_zero, one_mul] at hQeq; rw [hQeq]
            · have hm_ne : (toGen R_row) ^ m ≠ 0 := pow_ne_zero m hRgen0
              have hmul := Koala6978.Jet4.Subcase2bCore.shape4_mul_eq (k := GenericField) hm_ne hHgen0
              rw [hQeq, map_mul, map_pow]; omega
          have hHj : (shape4 (toGen H)).j ≤ (shape4 (toGen Q)).j := by
            by_cases hm0 : m = 0
            · subst hm0; rw [pow_zero, one_mul] at hQeq; rw [hQeq]
            · have hm_ne : (toGen R_row) ^ m ≠ 0 := pow_ne_zero m hRgen0
              have hmul := Koala6978.Jet4.Subcase2bCore.shape4_mul_eq (k := GenericField) hm_ne hHgen0
              rw [hQeq, map_mul, map_pow]; omega
          have hHt : (shape4 (toGen H)).t ≤ (shape4 (toGen Q)).t := by
            by_cases hm0 : m = 0
            · subst hm0; rw [pow_zero, one_mul] at hQeq; rw [hQeq]
            · have hm_ne : (toGen R_row) ^ m ≠ 0 := pow_ne_zero m hRgen0
              have hmul := Koala6978.Jet4.Subcase2bCore.shape4_mul_eq (k := GenericField) hm_ne hHgen0
              rw [hQeq, map_mul, map_pow]; omega
          have hHb' : (shape4 (toGen H)).b ≤ 32160 := by rw [shape4_toGen Q] at hHb; exact hHb.trans hQbox.1
          have hHj' : (shape4 (toGen H)).j ≤ 13920 := by rw [shape4_toGen Q] at hHj; exact hHj.trans hQbox.2.1
          have hHt' : (shape4 (toGen H)).t ≤ 4320 := by rw [shape4_toGen Q] at hHt; exact hHt.trans hQbox.2.2
          unfold chShape primaryBox24000 InBox
          exact ⟨max_le hHb' (hHj'.trans (by decide)), hHj', hHt'⟩
        have hchR_ok : (chShape (shape4 (toGen R_row))).j ≤ (chShape (shape4 (toGen R_row))).b ∧
            3 * (chShape (shape4 (toGen R_row))).t ≤ (chShape (shape4 (toGen R_row))).j := by
          unfold chShape; exact ⟨le_max_right _ _, by rw [hshR]; exact hp_parts.2.2.1⟩
        have hba_mono := Koala6978.Jet4.Subcase2bCore.B_A_mono_right hg0_jb hg0_t1 hg0_3t hchR_ok hH_box
        rw [hshR] at hba_mono
        have hsum_ge : (L + 1) * (∑ ZP ∈ S2_1, (Γ₂ ZP).card) ≤
            ∑ ZP ∈ S2_1, orderAtPrimeGen0 (ZP.comap genToGeo) (toGen R_row) *
              orderAtPrimeGen0 (ZP.comap genToGeo) (toGen H) * (Γ₂ ZP).card := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun ZP hZP => ?_
          have hZ1 := Finset.mem_filter.mp hZP
          have hZ2 := Finset.mem_filter.mp hZ1.1
          haveI : (ZP.comap genToGeo).IsPrime := by haveI := (hgood ZP hZ2.1).hZ_prime; exact Ideal.comap_isPrime genToGeo ZP
          have hht2 : (ZP.comap genToGeo).height = 2 :=
            (height_comap_genToGeo_eq (hgood ZP hZ2.1).hZ_prime).trans (hgood ZP hZ2.1).hZ_ht
          have hr_ord : r ≤ orderAtPrimeGen (ZP.comap genToGeo) (toGen Q) :=
            orderAtPrimeGen_ge_of_mem_symPow _ r (toGen Q)
              (fun h0 => hQ0 (toGen_injective (h0.trans (map_zero _).symm))) (hQ_T2 ZP hZ2.1)
          have hmul_pow : ∀ k : ℕ, orderAtPrimeGen (ZP.comap genToGeo) ((toGen R_row) ^ k) =
              k * orderAtPrimeGen (ZP.comap genToGeo) (toGen R_row) := by
            intro k; induction k with
            | zero => simp [orderAtPrimeGen_zero_of_not_mem _ (Ideal.IsPrime.one_notMem _)]
            | succ k ih =>
              rw [pow_succ, orderAtPrimeGen_mul _ hht2 (pow_ne_zero k hRgen0) hRgen0, ih, Nat.succ_mul]
          have hvQ : orderAtPrimeGen (ZP.comap genToGeo) (toGen Q) =
              m * orderAtPrimeGen (ZP.comap genToGeo) (toGen R_row) + orderAtPrimeGen (ZP.comap genToGeo) (toGen H) := by
            rw [hQeq, map_mul, map_pow, orderAtPrimeGen_mul _ hht2 (pow_ne_zero m hRgen0) hHgen0, hmul_pow]
          have hvR1 : orderAtPrimeGen (ZP.comap genToGeo) (toGen R_row) = 1 := by
            have := hZ1.2; rwa [orderAtPrimeGen0_of_isPrime] at this
          rw [hvR1, mul_one] at hvQ
          have hvH : L + 1 ≤ orderAtPrimeGen (ZP.comap genToGeo) (toGen H) := by omega
          rw [hZ1.2, one_mul, orderAtPrimeGen0_of_isPrime]
          exact Nat.mul_le_mul_right _ hvH
        calc 1920 * (L + 1) * (∑ ZP ∈ S2_1, (Γ₂ ZP).card)
            = 1920 * ((L + 1) * (∑ ZP ∈ S2_1, (Γ₂ ZP).card)) := by ring
          _ ≤ 1920 * (∑ ZP ∈ S2_1, orderAtPrimeGen0 (ZP.comap genToGeo) (toGen R_row) *
                orderAtPrimeGen0 (ZP.comap genToGeo) (toGen H) * (Γ₂ ZP).card) := Nat.mul_le_mul_left 1920 hsum_ge
          _ ≤ Koala6978.Jet4.Subcase2bCore.B_A g0B (chShape (shape4 (toGen R_row)))
                (chShape (shape4 (toGen H))) := hbent
          _ ≤ _ := by rw [hshR]; exact hba_mono
      have hpd_shape : InBox (shape4 (MvPolynomial.pderiv (3 : Fin 4) (toGen R_row)))
          ⟨(shape R_row).b - 1, (shape R_row).j - 3, (shape R_row).t - 1⟩ := by
        have hsupp : ∀ m ∈ (MvPolynomial.pderiv (3 : Fin 4) (toGen R_row)).support,
            m + Finsupp.single (3 : Fin 4) 1 ∈ (toGen R_row).support := by
          intro m hm
          rw [MvPolynomial.mem_support_iff] at hm ⊢
          rw [MvPolynomial.coeff_pderiv] at hm
          intro h0; apply hm; rw [h0, zero_mul]
        have hsub_le (m : Fin 4 →₀ ℕ) (hm : m ∈ (MvPolynomial.pderiv (3 : Fin 4) (toGen R_row)).support) :
            m.sum (fun _ a => a) ≤ (shape4 (toGen R_row)).b - 1 ∧
            (Finsupp.weight (fun i : Fin 4 => i.val)) m ≤ (shape4 (toGen R_row)).j - 3 ∧
            m 3 ≤ (shape4 (toGen R_row)).t - 1 := by
          have hm' := hsupp m hm
          have hb' : (m + Finsupp.single (3 : Fin 4) 1).sum (fun _ a => a) ≤ (shape4 (toGen R_row)).b :=
            Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s.sum fun _ a => a) hm'
          have hj' : (Finsupp.weight (fun i : Fin 4 => i.val)) (m + Finsupp.single (3 : Fin 4) 1) ≤ (shape4 (toGen R_row)).j := by
            unfold shape4 MvPolynomial.weightedTotalDegree
            exact Finset.le_sup (f := Finsupp.weight (fun i : Fin 4 => i.val)) hm'
          have ht' : (m + Finsupp.single (3 : Fin 4) 1 : Fin 4 →₀ ℕ) (3 : Fin 4) ≤ (shape4 (toGen R_row)).t := by
            change (m + Finsupp.single (3 : Fin 4) 1 : Fin 4 →₀ ℕ) (3 : Fin 4) ≤ (toGen R_row).degreeOf 3
            rw [MvPolynomial.degreeOf_eq_sup]
            exact Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s 3) hm'
          rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl] at hb'
          rw [map_add] at hj'
          have hsing3 : (Finsupp.weight (fun i : Fin 4 => i.val)) (Finsupp.single (3 : Fin 4) 1) = 3 := by
            rw [Finsupp.weight_apply, Finsupp.sum_single_index (zero_mul _)]; decide
          rw [hsing3] at hj'
          rw [Finsupp.add_apply, Finsupp.single_eq_same] at ht'
          omega
        refine ⟨?_, ?_, ?_⟩
        · change (MvPolynomial.pderiv (3 : Fin 4) (toGen R_row)).totalDegree ≤ (shape R_row).b - 1
          rw [MvPolynomial.totalDegree, ← hshR]
          exact Finset.sup_le fun m hm => (hsub_le m hm).1
        · change (shape4 (MvPolynomial.pderiv (3 : Fin 4) (toGen R_row))).j ≤ (shape R_row).j - 3
          rw [← hshR]; unfold shape4 MvPolynomial.weightedTotalDegree
          exact Finset.sup_le fun m hm => (hsub_le m hm).2.1
        · change (MvPolynomial.pderiv (3 : Fin 4) (toGen R_row)).degreeOf 3 ≤ (shape R_row).t - 1
          rw [← hshR, MvPolynomial.degreeOf_eq_sup]
          exact Finset.sup_le fun m hm => (hsub_le m hm).2.2
      have hpd_ne : MvPolynomial.pderiv (3 : Fin 4) (toGen R_row) ≠ 0 := by
        have ht_pos : 1 ≤ (toGen R_row).degreeOf 3 := by
          have := hp_parts.1; rw [← hshR] at this; exact this
        have ht_lt : (toGen R_row).degreeOf 3 < K1.p := by
          have := hp_parts.2.1; rw [← hshR] at this; exact this.trans_lt (by decide)
        have hne_supp : (toGen R_row).support.Nonempty := MvPolynomial.support_nonempty.mpr hRgen0
        obtain ⟨m₀, hm₀, hm₀_eq⟩ := Finset.exists_mem_eq_sup (toGen R_row).support hne_supp (fun s : Fin 4 →₀ ℕ => s 3)
        rw [← MvPolynomial.degreeOf_eq_sup] at hm₀_eq
        let m₁ : Fin 4 →₀ ℕ := m₀ - Finsupp.single 3 1
        have hm₁_add : m₁ + Finsupp.single 3 1 = m₀ := by
          ext i; simp only [m₁, Finsupp.add_apply, Finsupp.tsub_apply]
          by_cases hi : i = 3
          · subst hi; simp only [Finsupp.single_eq_same]; omega
          · simp [Finsupp.single_eq_of_ne hi]
        intro h0
        have hc : (MvPolynomial.pderiv (3 : Fin 4) (toGen R_row)).coeff m₁ = 0 := by rw [h0]; rfl
        rw [MvPolynomial.coeff_pderiv, hm₁_add] at hc
        have hm1_val : m₁ 3 + 1 = m₀ 3 := by
          have := congrArg (fun f : Fin 4 →₀ ℕ => f 3) hm₁_add
          simpa only [Finsupp.add_apply, Finsupp.single_eq_same] using this
        have hcast_eq : ((m₁ 3 : ℕ) : GenericField) + 1 = ((m₀ 3 : ℕ) : GenericField) := by
          rw [← Nat.cast_add_one, hm1_val]
        rw [hcast_eq] at hc
        have hcast_ne : ((m₀ 3 : ℕ) : GenericField) ≠ 0 := by
          intro hz
          have hgeom : ((m₀ 3 : ℕ) : Geom) = 0 := by
            have hinj : Function.Injective (algebraMap Geom GenericField) :=
              (IsFractionRing.injective (Polynomial Geom) GenericField).comp Polynomial.C_injective
            exact hinj (by simpa only [map_natCast, map_zero] using hz)
          have hdvd : K1.p ∣ m₀ 3 := (CharP.cast_eq_zero_iff Geom K1.p (m₀ 3)).mp hgeom
          have hle := Nat.le_of_dvd (by omega) hdvd
          omega
        exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hm₀) hcast_ne hc
      have hrel_sep : IsRelPrime (toGen R_row) (MvPolynomial.pderiv (3 : Fin 4) (toGen R_row)) := by
        refine hR_gen_irr.isRelPrime_iff_not_dvd.mpr fun ⟨U, hU⟩ => ?_
        have hU0 : U ≠ 0 := fun h0 => hpd_ne (by rw [hU, h0, mul_zero])
        have hmul := Koala6978.Jet4.Subcase2bCore.shape4_mul_eq (k := GenericField) hRgen0 hU0
        have hpd_t : (shape4 (MvPolynomial.pderiv (3 : Fin 4) (toGen R_row))).t ≤ (shape R_row).t - 1 :=
          hpd_shape.2.2
        rw [hU, hmul.2.2, hshR] at hpd_t
        have ht1 : 1 ≤ (shape R_row).t := hp_parts.1
        omega
      have hS2_ge2_le : 1920 * 2 * (∑ ZP ∈ S2_ge2, (Γ₂ ZP).card) ≤
          Koala6978.Jet4.Subcase2bCore.B_A g0B (chShape (shape R_row))
            (chShape ⟨(shape R_row).b - 1, (shape R_row).j - 3, (shape R_row).t - 1⟩) := by
        have hbent := bent_mixed_weighted_77 hm S2_ge2 Γ₂
          (fun ZP hZ => hgood ZP (Finset.filter_subset _ _ (Finset.filter_subset _ _ hZ)))
          g0B (toGen R_row) hR_gen_irr (by rw [hshR]; exact hp_parts.1)
          (by rw [hshR]; exact hp_parts.2.1.trans_lt (by decide))
          (fun ZP hZ => (Finset.mem_filter.mp (Finset.filter_subset _ _ hZ)).2)
          hbox_g0 hg0_jb hg0_t1 hg0_3t (toGen R_row) (MvPolynomial.pderiv (3 : Fin 4) (toGen R_row))
          hRgen0 hpd_ne hrel_sep
        have hpd_box : InBox (chShape (shape4 (MvPolynomial.pderiv (3 : Fin 4) (toGen R_row))))
            (chShape ⟨(shape R_row).b - 1, (shape R_row).j - 3, (shape R_row).t - 1⟩) := by
          unfold chShape InBox
          exact ⟨max_le (hpd_shape.1.trans (le_max_left _ _)) (hpd_shape.2.1.trans (le_max_right _ _)),
            hpd_shape.2.1, hpd_shape.2.2⟩
        have hchR_ok : (chShape (shape4 (toGen R_row))).j ≤ (chShape (shape4 (toGen R_row))).b ∧
            3 * (chShape (shape4 (toGen R_row))).t ≤ (chShape (shape4 (toGen R_row))).j := by
          unfold chShape; exact ⟨le_max_right _ _, by rw [hshR]; exact hp_parts.2.2.1⟩
        have hba_mono := Koala6978.Jet4.Subcase2bCore.B_A_mono_right hg0_jb hg0_t1 hg0_3t hchR_ok hpd_box
        rw [hshR] at hba_mono
        have hsum_ge : 2 * (∑ ZP ∈ S2_ge2, (Γ₂ ZP).card) ≤
            ∑ ZP ∈ S2_ge2, orderAtPrimeGen0 (ZP.comap genToGeo) (toGen R_row) *
              orderAtPrimeGen0 (ZP.comap genToGeo) (MvPolynomial.pderiv (3 : Fin 4) (toGen R_row)) * (Γ₂ ZP).card := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun ZP hZP => ?_
          have hZ1 := Finset.mem_filter.mp hZP
          have hZ2 := Finset.mem_filter.mp hZ1.1
          haveI : (ZP.comap genToGeo).IsPrime := by haveI := (hgood ZP hZ2.1).hZ_prime; exact Ideal.comap_isPrime genToGeo ZP
          have hv2 : 2 ≤ orderAtPrimeGen (ZP.comap genToGeo) (toGen R_row) := by
            have := hZ1.2; rwa [orderAtPrimeGen0_of_isPrime] at this
          have hvpd : orderAtPrimeGen (ZP.comap genToGeo) (toGen R_row) - 1 ≤
              orderAtPrimeGen (ZP.comap genToGeo) (MvPolynomial.pderiv (3 : Fin 4) (toGen R_row)) :=
            orderAtPrimeGen_pderiv_ge _ 3 hRgen0 hpd_ne
          rw [orderAtPrimeGen0_of_isPrime, orderAtPrimeGen0_of_isPrime]
          have hm2 : 2 ≤ orderAtPrimeGen (ZP.comap genToGeo) (toGen R_row) *
              orderAtPrimeGen (ZP.comap genToGeo) (MvPolynomial.pderiv (3 : Fin 4) (toGen R_row)) := by
            calc 2 = 2 * 1 := (mul_one 2).symm
              _ ≤ orderAtPrimeGen (ZP.comap genToGeo) (toGen R_row) *
                  orderAtPrimeGen (ZP.comap genToGeo) (MvPolynomial.pderiv (3 : Fin 4) (toGen R_row)) :=
                  Nat.mul_le_mul hv2 (by omega)
          exact Nat.mul_le_mul_right _ hm2
        calc 1920 * 2 * (∑ ZP ∈ S2_ge2, (Γ₂ ZP).card)
            = 1920 * (2 * (∑ ZP ∈ S2_ge2, (Γ₂ ZP).card)) := by ring
          _ ≤ 1920 * (∑ ZP ∈ S2_ge2, orderAtPrimeGen0 (ZP.comap genToGeo) (toGen R_row) *
                orderAtPrimeGen0 (ZP.comap genToGeo) (MvPolynomial.pderiv (3 : Fin 4) (toGen R_row)) * (Γ₂ ZP).card) :=
              Nat.mul_le_mul_left 1920 hsum_ge
          _ ≤ _ := hbent.trans (by rw [hshR]; exact hba_mono)
      have hsplit : (∑ ZP ∈ S2, (Γ₂ ZP).card) ≤ (∑ ZP ∈ S2_1, (Γ₂ ZP).card) + ∑ ZP ∈ S2_ge2, (Γ₂ ZP).card :=
        (Finset.sum_le_sum_of_subset hS2_cov).trans (finset_sum_union_le_nat _ _ _)
      have hcomb : 1920 * (2 * (L + 1)) * (∑ ZP ∈ S2, (Γ₂ ZP).card) ≤
          1920 * (2 * (L + 1)) * capW8000 (linWeight 1 5 9 (shape R_row)) * CAP_UNIT := by
        have hba := pers_ba_24k_le77 hp_parts.1 hp_parts.2.1 hp_parts.2.2.1 hp_parts.2.2.2.1
          hR_b1 hp_parts.2.2.2.2 hR_jt
        have h1 : 2 * (1920 * (L + 1) * (∑ ZP ∈ S2_1, (Γ₂ ZP).card)) +
            (L + 1) * (1920 * 2 * (∑ ZP ∈ S2_ge2, (Γ₂ ZP).card)) =
            1920 * (2 * (L + 1)) * ((∑ ZP ∈ S2_1, (Γ₂ ZP).card) + ∑ ZP ∈ S2_ge2, (Γ₂ ZP).card) := by ring
        have h2 := Nat.add_le_add (Nat.mul_le_mul_left 2 hS2_1_le) (Nat.mul_le_mul_left (L + 1) hS2_ge2_le)
        rw [h1] at h2
        exact ((Nat.mul_le_mul_left (1920 * (2 * (L + 1))) hsplit).trans h2).trans hba
      have hfin : (∑ ZP ∈ S2, (Γ₂ ZP).card) ≤ capW8000 (linWeight 1 5 9 (shape R_row)) * CAP_UNIT := by
        have hpos : 0 < 1920 * (2 * (L + 1)) := by omega
        rw [Nat.mul_assoc (1920 * (2 * (L + 1)))] at hcomb
        exact Nat.le_of_mul_le_mul_left hcomb hpos
      have hgt' : capW8000 (linWeight 1 5 9 (shape R_row)) * CAP_UNIT < ∑ ZP ∈ S2, (Γ₂ ZP).card := by
        convert hgt using 2
      omega

/-! ## Section 4: Box-Shrink Kills on `U_24K` (`≤ 1` of `t=2,j≥8,b≥4` and `≤ 2` of `(3,8,2)`) -/

private theorem foldl_range_add (f : ℕ → ℕ) (init n : ℕ) :
    (List.range n).foldl (fun acc i => acc + f i) init = init + ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
      Finset.sum_range_succ, Nat.add_assoc]

private theorem box_shrink_kill_24k
    (d : ℕ → ℕ) (U : ℕ → Submodule GenericField (MvPolynomial (Fin 4) GenericField))
    (hsum_d : shiftOneSupply77 ≤ ∑ r ∈ Finset.Icc 1 maxOrder24000, d r)
    (hd_le : ∀ r, d r ≤ symCount24000)
    (hU_dim : ∀ r ∈ Finset.Icc 1 maxOrder24000, Module.finrank GenericField (U r) = d r)
    (hU_supp : ∀ r ∈ Finset.Icc 1 maxOrder24000, ∀ P ∈ U r, P.support ⊆ jetColumns24000)
    (sh db dj dt K_max : ℕ)
    (hK_le : sh + K_max ≤ maxOrder24000)
    (hK_hi : 32160 < (K_max + 1) * db ∨ 13920 < (K_max + 1) * dj ∨ 4320 < (K_max + 1) * dt)
    (hkill : boxKillBlock24K sh db dj dt K_max < shiftOneSupply77)
    (H : GenJets) (hH0 : H ≠ 0)
    (hHb : db ≤ (shape4 H).b) (hHj : dj ≤ (shape4 H).j) (hHt : dt ≤ (shape4 H).t)
    (hH_dvd : ∀ r ∈ Finset.Icc 1 maxOrder24000, ∀ P ∈ U r, H ^ (r - sh) ∣ P) :
    False := by
  have hU_jet (r : ℕ) (hr : r ∈ Finset.Icc 1 maxOrder24000) : U r ≤ jetSubmodule24000 GenericField := by
    intro P hP
    rw [jetSubmodule24000, MvPolynomial.mem_restrictSupport_iff]
    intro m hm
    exact jetExponents24000_finite.mem_toFinset.mp (hU_supp r hr P hP hm)
  have hU_box (r : ℕ) (hr : r ∈ Finset.Icc 1 maxOrder24000) : U r ≤ Box4Submodule GenericField 32160 13920 4320 := by
    intro P hP
    rw [Box4Submodule, MvPolynomial.mem_restrictSupport_iff]
    intro m hm
    obtain ⟨h1, h2, h3, _⟩ := jetExponents24000_finite.mem_toFinset.mp (hU_supp r hr P hP hm)
    have hg : m.sum (fun _ c => c) = m.weight gradeWeight := by
      simp [Finsupp.weight_apply, Finsupp.sum_fintype, gradeWeight, Fin.sum_univ_four]
    have ho : m.sum (fun i c => i.val * c) = m.weight oldWeight := by
      simp [Finsupp.weight_apply, Finsupp.sum_fintype, oldWeight, Fin.sum_univ_four]; omega
    exact ⟨hg ▸ h1, ho ▸ h2, h3⟩
  have hshape_pow (k : ℕ) :
      k * (shape4 H).b ≤ (shape4 (H ^ k)).b ∧
      k * (shape4 H).j ≤ (shape4 (H ^ k)).j ∧
      k * (shape4 H).t ≤ (shape4 (H ^ k)).t := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hm := Koala6978.Jet4.Subcase2bCore.shape4_mul_eq (k := GenericField) (pow_ne_zero k hH0) hH0
      rw [← pow_succ] at hm
      exact ⟨by rw [hm.1, Nat.succ_mul]; omega, by rw [hm.2.1, Nat.succ_mul]; omega,
        by rw [hm.2.2, Nat.succ_mul]; omega⟩
  have hd_zero_of_gt (r : ℕ) (hr : r ∈ Finset.Icc 1 maxOrder24000) (hgt : sh + K_max < r) : d r = 0 := by
    have hk : K_max + 1 ≤ r - sh := by omega
    have hbot : U r = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro P hP
      by_contra hP0
      obtain ⟨Q, hQ⟩ := hH_dvd r hr P hP
      have hQ0 : Q ≠ 0 := fun h0 => hP0 (by rw [hQ, h0, mul_zero])
      have hm := Koala6978.Jet4.Subcase2bCore.shape4_mul_eq (k := GenericField) (pow_ne_zero (r - sh) hH0) hQ0
      have hsp := hshape_pow (r - sh)
      have hPbox : (shape4 P).b ≤ 32160 ∧ (shape4 P).j ≤ 13920 ∧ (shape4 P).t ≤ 4320 := by
        have hPb := hU_box r hr hP
        rw [Box4Submodule, MvPolynomial.mem_restrictSupport_iff] at hPb
        refine ⟨Finset.sup_le fun m hm => (hPb hm).1, ?_, ?_⟩
        · unfold shape4 MvPolynomial.weightedTotalDegree
          refine Finset.sup_le fun m hm => ?_
          have h2 := (hPb hm).2.1
          simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_four, mul_comm] using h2
        · change P.degreeOf 3 ≤ 4320; rw [MvPolynomial.degreeOf_eq_sup]
          exact Finset.sup_le fun m hm => (hPb hm).2.2
      rw [← hQ] at hm
      have hb_le : (K_max + 1) * db ≤ (shape4 P).b := by
        calc (K_max + 1) * db ≤ (r - sh) * db := Nat.mul_le_mul_right db hk
          _ ≤ (r - sh) * (shape4 H).b := Nat.mul_le_mul_left _ hHb
          _ ≤ (shape4 (H ^ (r - sh))).b := hsp.1
          _ ≤ (shape4 P).b := by omega
      have hj_le : (K_max + 1) * dj ≤ (shape4 P).j := by
        calc (K_max + 1) * dj ≤ (r - sh) * dj := Nat.mul_le_mul_right dj hk
          _ ≤ (r - sh) * (shape4 H).j := Nat.mul_le_mul_left _ hHj
          _ ≤ (shape4 (H ^ (r - sh))).j := hsp.2.1
          _ ≤ (shape4 P).j := by omega
      have ht_le : (K_max + 1) * dt ≤ (shape4 P).t := by
        calc (K_max + 1) * dt ≤ (r - sh) * dt := Nat.mul_le_mul_right dt hk
          _ ≤ (r - sh) * (shape4 H).t := Nat.mul_le_mul_left _ hHt
          _ ≤ (shape4 (H ^ (r - sh))).t := hsp.2.2
          _ ≤ (shape4 P).t := by omega
      omega
    rw [← hU_dim r hr, hbot, finrank_bot]
  have hd_mid_lo (r k_lo : ℕ) (hr : r ∈ Finset.Icc 1 maxOrder24000) (hkle : k_lo ≤ r - sh) :
      d r ≤ ambCount24000_ub_shift (32160 - k_lo * db) (13920 - k_lo * dj)
        (4320 - k_lo * dt) (k_lo * db) := by
    let k := r - sh
    have hHk0 : H ^ k ≠ 0 := pow_ne_zero k hH0
    have hsp := hshape_pow k
    have hq_le := quotientSubmodule_le_jetSubmoduleShift24 (hU_jet r hr) (hU_box r hr) hHk0
      ((Nat.mul_le_mul_right db hkle).trans ((Nat.mul_le_mul_left k hHb).trans hsp.1))
      ((Nat.mul_le_mul_right dj hkle).trans ((Nat.mul_le_mul_left k hHj).trans hsp.2.1))
      ((Nat.mul_le_mul_right dt hkle).trans ((Nat.mul_le_mul_left k hHt).trans hsp.2.2))
    have hfin_sh := jetSubmoduleShift24_finite (k := GenericField)
      (32160 - k_lo * db) (13920 - k_lo * dj) (4320 - k_lo * dt) (k_lo * db)
    have hmul_eq : U r ≤ (quotientSubmodule (U r) (H ^ k)).map
        (LinearMap.mulLeft GenericField (H ^ k)) := by
      intro f hf
      obtain ⟨q, hq⟩ := hH_dvd r hr f hf
      refine ⟨q, ?_, by simp [LinearMap.mulLeft_apply]; exact hq.symm⟩
      change H ^ k * q ∈ U r; rwa [← hq]
    have hfin_q : Module.Finite GenericField (quotientSubmodule (U r) (H ^ k)) :=
      Module.Finite.of_injective (Submodule.inclusion hq_le) (Submodule.inclusion_injective hq_le)
    have hfin_map : Module.Finite GenericField
        ((quotientSubmodule (U r) (H ^ k)).map (LinearMap.mulLeft GenericField (H ^ k))) :=
      Module.Finite.map _ _
    have hfr_le : Module.finrank GenericField (U r) ≤
        Module.finrank GenericField (quotientSubmodule (U r) (H ^ k)) :=
      (Submodule.finrank_mono hmul_eq).trans (Submodule.finrank_map_le _ _)
    rw [← hU_dim r hr]
    exact hfr_le.trans ((Submodule.finrank_mono hq_le).trans
      (jetSubmoduleShift24_finrank_le (k := GenericField) _ _ _ _))
  have hsum_le : ∑ r ∈ Finset.Icc 1 maxOrder24000, d r ≤ boxKillBlock24K sh db dj dt K_max := by
    have hsub1 : Finset.Icc 1 maxOrder24000 ⊆
        Finset.Icc 1 sh ∪ Finset.Icc (sh + 1) (sh + K_max) ∪ Finset.Icc (sh + K_max + 1) maxOrder24000 := by
      intro r hr; simp only [Finset.mem_Icc, Finset.mem_union] at hr ⊢; omega
    have h1 := Finset.sum_le_sum_of_subset (f := d) hsub1
    have h2 := (finset_sum_union_le_nat (Finset.Icc 1 sh ∪ Finset.Icc (sh + 1) (sh + K_max))
      (Finset.Icc (sh + K_max + 1) maxOrder24000) d).trans
      (Nat.add_le_add_right (finset_sum_union_le_nat (Finset.Icc 1 sh) (Finset.Icc (sh + 1) (sh + K_max)) d) _)
    have hlo : ∑ r ∈ Finset.Icc 1 sh, d r ≤ sh * S4_24000 := by
      calc _ ≤ ∑ _ ∈ Finset.Icc 1 sh, S4_24000 := Finset.sum_le_sum fun r _ => hd_le r
        _ = sh * S4_24000 := by simp
    have hhi : ∑ r ∈ Finset.Icc (sh + K_max + 1) maxOrder24000, d r = 0 := by
      refine Finset.sum_eq_zero fun r hr => ?_
      have hrf := Finset.mem_Icc.mp hr
      exact hd_zero_of_gt r (Finset.mem_Icc.mpr ⟨by omega, hrf.2⟩) (by omega)
    let blkTerm (i : ℕ) : ℕ :=
      let lo := (K_max * i) / 32
      let hi := (K_max * (i + 1)) / 32
      if lo < hi then
        let k := lo + 1
        (hi - lo) * ambCount24000_ub_shift (32160 - k * db) (13920 - k * dj) (4320 - k * dt) (k * db)
      else 0
    have hblk_cov : ∀ n ≤ 32,
        ∑ r ∈ Finset.Icc (sh + 1) (sh + (K_max * n) / 32), d r ≤ ∑ i ∈ Finset.range n, blkTerm i := by
      intro n
      induction n with
      | zero => intro _; simp
      | succ n ih =>
        intro hn
        rw [Finset.sum_range_succ]
        set lo := (K_max * n) / 32
        set hi := (K_max * (n + 1)) / 32
        have hle_lh : lo ≤ hi := Nat.div_le_div_right (Nat.mul_le_mul_left K_max (Nat.le_succ n))
        have hhi_le : hi ≤ K_max := by
          have : K_max * (n + 1) ≤ K_max * 32 := Nat.mul_le_mul_left K_max hn
          exact (Nat.div_le_div_right this).trans (by rw [Nat.mul_div_cancel _ (by decide : 0 < 32)])
        have hsub_n : Finset.Icc (sh + 1) (sh + hi) ⊆
            Finset.Icc (sh + 1) (sh + lo) ∪ Finset.Icc (sh + lo + 1) (sh + hi) := by
          intro r hr; simp only [Finset.mem_Icc, Finset.mem_union] at hr ⊢; omega
        have hsp := (Finset.sum_le_sum_of_subset (f := d) hsub_n).trans
          (finset_sum_union_le_nat (Finset.Icc (sh + 1) (sh + lo)) (Finset.Icc (sh + lo + 1) (sh + hi)) d)
        have hpiece : ∑ r ∈ Finset.Icc (sh + lo + 1) (sh + hi), d r ≤ blkTerm n := by
          dsimp only [blkTerm]
          change ∑ r ∈ Finset.Icc (sh + lo + 1) (sh + hi), d r ≤
            if lo < hi then (hi - lo) * ambCount24000_ub_shift (32160 - (lo + 1) * db)
              (13920 - (lo + 1) * dj) (4320 - (lo + 1) * dt) ((lo + 1) * db) else 0
          split_ifs with hlt
          · calc ∑ r ∈ Finset.Icc (sh + lo + 1) (sh + hi), d r
                ≤ ∑ _ ∈ Finset.Icc (sh + lo + 1) (sh + hi),
                    ambCount24000_ub_shift (32160 - (lo + 1) * db) (13920 - (lo + 1) * dj)
                      (4320 - (lo + 1) * dt) ((lo + 1) * db) := by
                  refine Finset.sum_le_sum fun r hr => ?_
                  have hrf := Finset.mem_Icc.mp hr
                  exact hd_mid_lo r (lo + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (by omega)
              _ = (Finset.Icc (sh + lo + 1) (sh + hi)).card *
                    ambCount24000_ub_shift (32160 - (lo + 1) * db) (13920 - (lo + 1) * dj)
                      (4320 - (lo + 1) * dt) ((lo + 1) * db) := by rw [Finset.sum_const, smul_eq_mul]
              _ = (hi - lo) *
                    ambCount24000_ub_shift (32160 - (lo + 1) * db) (13920 - (lo + 1) * dj)
                      (4320 - (lo + 1) * dt) ((lo + 1) * db) := by rw [Nat.card_Icc]; congr 1; omega
          · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
        have hih := ih (by omega)
        omega
    have hmid := hblk_cov 32 le_rfl
    rw [Nat.mul_div_cancel _ (by decide : 0 < 32)] at hmid
    have hfold : boxKillBlock24K sh db dj dt K_max = sh * S4_24000 + ∑ i ∈ Finset.range 32, blkTerm i := by
      unfold boxKillBlock24K
      have hfn : (fun acc i =>
        let lo := (K_max * i) / 32
        let hi := (K_max * (i + 1)) / 32
        if lo < hi then
          let k := lo + 1
          acc + (hi - lo) * ambCount24000_ub_shift (32160 - k * db) (13920 - k * dj) (4320 - k * dt) (k * db)
        else acc) = (fun acc i => acc + blkTerm i) := by
        funext acc i; dsimp only [blkTerm]; split_ifs <;> omega
      rw [hfn, foldl_range_add]
    omega
  omega

private theorem coprime_pow_prod_dvd {R : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    {a b f : R} {k : ℕ} (ha : Irreducible a) (hb : Irreducible b) (hna : ¬ Associated a b)
    (hda : a ^ k ∣ f) (hdb : b ^ k ∣ f) : (a * b) ^ k ∣ f := by
  rw [mul_pow]
  have hcop : IsRelPrime (a ^ k) (b ^ k) :=
    IsRelPrime.pow_left (IsRelPrime.pow_right (ha.isRelPrime_iff_not_dvd.mpr fun hd =>
      hna (associated_of_dvd_dvd hd (ha.dvd_symm hb hd))))
  exact hcop.mul_dvd hda hdb

private theorem dvd_of_C_mul_dvd {H P : GenJets} {c : Polynomial Geom} (hc0 : c ≠ 0)
    (hd : H ∣ MvPolynomial.C (algebraMap (Polynomial Geom) GenericField c) * P) : H ∣ P := by
  obtain ⟨U, hU⟩ := hd
  have hcG : algebraMap (Polynomial Geom) GenericField c ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial Geom) GenericField)).mpr hc0
  refine ⟨MvPolynomial.C (algebraMap (Polynomial Geom) GenericField c)⁻¹ * U, ?_⟩
  calc P = MvPolynomial.C (algebraMap (Polynomial Geom) GenericField c)⁻¹ *
            (MvPolynomial.C (algebraMap (Polynomial Geom) GenericField c) * P) := by
          rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hcG, map_one, one_mul]
    _ = MvPolynomial.C (algebraMap (Polynomial Geom) GenericField c)⁻¹ * (H * U) := by rw [hU]
    _ = H * (MvPolynomial.C (algebraMap (Polynomial Geom) GenericField c)⁻¹ * U) := by ring

private theorem card_row4_t2_ge4_le_one
    (d : ℕ → ℕ) (U : ℕ → Submodule GenericField (MvPolynomial (Fin 4) GenericField))
    (hsum_d : shiftOneSupply77 ≤ ∑ r ∈ Finset.Icc 1 maxOrder24000, d r)
    (hd_le : ∀ r, d r ≤ symCount24000)
    (hU_dim : ∀ r ∈ Finset.Icc 1 maxOrder24000, Module.finrank GenericField (U r) = d r)
    (hU_supp : ∀ r ∈ Finset.Icc 1 maxOrder24000, ∀ P ∈ U r, P.support ⊆ jetColumns24000)
    (hU_clear : ∀ r ∈ Finset.Icc 1 maxOrder24000, ∀ P ∈ U r, P ≠ 0 →
      ∃ Q : Row 4, ∃ c : Polynomial Geom, c ≠ 0 ∧
        toGen Q = MvPolynomial.C (algebraMap (Polynomial Geom) GenericField c) * P)
    (S : Finset (Row 4))
    (hS_irr : ∀ R ∈ S, Irreducible R)
    (hS_pw : ∀ R₁ ∈ S, ∀ R₂ ∈ S, R₁ ≠ R₂ → ¬ Associated R₁ R₂)
    (hS_sh : ∀ R ∈ S, 4 ≤ (shape R).b ∧ 8 ≤ (shape R).j ∧ 2 ≤ (shape R).t)
    (hS_dvd : ∀ R ∈ S, ∀ r ∈ Finset.Icc 1 maxOrder24000, ∀ P ∈ U r, (toGen R) ^ (r - 68) ∣ P) :
    S.card ≤ 1 := by
  by_contra hgt
  obtain ⟨R₁, hR₁, R₂, hR₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  have h10 : toGen R₁ ≠ 0 := fun h => (hS_irr R₁ hR₁).ne_zero (toGen_injective (h.trans (map_zero _).symm))
  have h20 : toGen R₂ ≠ 0 := fun h => (hS_irr R₂ hR₂).ne_zero (toGen_injective (h.trans (map_zero _).symm))
  have hm := Koala6978.Jet4.Subcase2bCore.shape4_mul_eq (k := GenericField) h10 h20
  rw [shape4_toGen, shape4_toGen] at hm
  have hs1 := hS_sh R₁ hR₁
  have hs2 := hS_sh R₂ hR₂
  refine box_shrink_kill_24k d U hsum_d hd_le hU_dim hU_supp 68 8 16 4 870 (by decide) (by decide)
    boxKillBlock_68_chk77 (toGen (R₁ * R₂)) (by rw [map_mul]; exact mul_ne_zero h10 h20)
    (by rw [map_mul]; omega) (by rw [map_mul]; omega) (by rw [map_mul]; omega) (fun r hr P hP => ?_)
  by_cases hP0 : P = 0
  · subst hP0; exact dvd_zero _
  · obtain ⟨Q, c, hc0, hQc⟩ := hU_clear r hr P hP hP0
    have hd1 : R₁ ^ (r - 68) ∣ Q :=
      pow_dvd_row4_of_toGen_pow_dvd (hS_irr R₁ hR₁) (by omega)
        ((hS_dvd R₁ hR₁ r hr P hP).trans ⟨MvPolynomial.C (algebraMap (Polynomial Geom) GenericField c), by rw [hQc, mul_comm]⟩)
    have hd2 : R₂ ^ (r - 68) ∣ Q :=
      pow_dvd_row4_of_toGen_pow_dvd (hS_irr R₂ hR₂) (by omega)
        ((hS_dvd R₂ hR₂ r hr P hP).trans ⟨MvPolynomial.C (algebraMap (Polynomial Geom) GenericField c), by rw [hQc, mul_comm]⟩)
    have hd12 : (R₁ * R₂) ^ (r - 68) ∣ Q :=
      coprime_pow_prod_dvd (hS_irr R₁ hR₁) (hS_irr R₂ hR₂) (hS_pw R₁ hR₁ R₂ hR₂ hne) hd1 hd2
    have hdg : (toGen (R₁ * R₂)) ^ (r - 68) ∣ toGen Q := by
      rw [← map_pow]; exact map_dvd toGen hd12
    rw [hQc] at hdg
    exact dvd_of_C_mul_dvd hc0 hdg

private theorem card_row4_p382_le_two
    (d : ℕ → ℕ) (U : ℕ → Submodule GenericField (MvPolynomial (Fin 4) GenericField))
    (hsum_d : shiftOneSupply77 ≤ ∑ r ∈ Finset.Icc 1 maxOrder24000, d r)
    (hd_le : ∀ r, d r ≤ symCount24000)
    (hU_dim : ∀ r ∈ Finset.Icc 1 maxOrder24000, Module.finrank GenericField (U r) = d r)
    (hU_supp : ∀ r ∈ Finset.Icc 1 maxOrder24000, ∀ P ∈ U r, P.support ⊆ jetColumns24000)
    (hU_clear : ∀ r ∈ Finset.Icc 1 maxOrder24000, ∀ P ∈ U r, P ≠ 0 →
      ∃ Q : Row 4, ∃ c : Polynomial Geom, c ≠ 0 ∧
        toGen Q = MvPolynomial.C (algebraMap (Polynomial Geom) GenericField c) * P)
    (S : Finset (Row 4))
    (hS_irr : ∀ R ∈ S, Irreducible R)
    (hS_pw : ∀ R₁ ∈ S, ∀ R₂ ∈ S, R₁ ≠ R₂ → ¬ Associated R₁ R₂)
    (hS_sh : ∀ R ∈ S, 3 ≤ (shape R).b ∧ 8 ≤ (shape R).j ∧ 2 ≤ (shape R).t)
    (hS_dvd : ∀ R ∈ S, ∀ r ∈ Finset.Icc 1 maxOrder24000, ∀ P ∈ U r, (toGen R) ^ (r - 160) ∣ P) :
    S.card ≤ 2 := by
  by_contra hgt
  obtain ⟨R₁, hR₁, R₂, hR₂, hne12⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  have hne3 : (S.erase R₁ |>.erase R₂).Nonempty := by
    rw [← Finset.card_pos]
    have h1 := Finset.card_erase_of_mem hR₁
    have h2 : R₂ ∈ S.erase R₁ := Finset.mem_erase.mpr ⟨hne12.symm, hR₂⟩
    have h2c := Finset.card_erase_of_mem h2
    omega
  obtain ⟨R₃, hR₃e⟩ := hne3
  have hne32 : R₃ ≠ R₂ := (Finset.mem_erase.mp hR₃e).1
  have hR₃1 := Finset.mem_erase.mp (Finset.mem_erase.mp hR₃e).2
  have hne31 : R₃ ≠ R₁ := hR₃1.1
  have hR₃ : R₃ ∈ S := hR₃1.2
  have h10 : toGen R₁ ≠ 0 := fun h => (hS_irr R₁ hR₁).ne_zero (toGen_injective (h.trans (map_zero _).symm))
  have h20 : toGen R₂ ≠ 0 := fun h => (hS_irr R₂ hR₂).ne_zero (toGen_injective (h.trans (map_zero _).symm))
  have h30 : toGen R₃ ≠ 0 := fun h => (hS_irr R₃ hR₃).ne_zero (toGen_injective (h.trans (map_zero _).symm))
  have hm12 := Koala6978.Jet4.Subcase2bCore.shape4_mul_eq (k := GenericField) h10 h20
  have hm123 := Koala6978.Jet4.Subcase2bCore.shape4_mul_eq (k := GenericField) (mul_ne_zero h10 h20) h30
  rw [shape4_toGen, shape4_toGen] at hm12
  rw [shape4_toGen] at hm123
  have hs1 := hS_sh R₁ hR₁
  have hs2 := hS_sh R₂ hR₂
  have hs3 := hS_sh R₃ hR₃
  refine box_shrink_kill_24k d U hsum_d hd_le hU_dim hU_supp 160 9 24 6 580 (by decide) (by decide)
    boxKillBlock_160_chk77 (toGen (R₁ * R₂ * R₃))
    (by rw [map_mul, map_mul]; exact mul_ne_zero (mul_ne_zero h10 h20) h30)
    (by rw [map_mul, map_mul]; omega) (by rw [map_mul, map_mul]; omega) (by rw [map_mul, map_mul]; omega)
    (fun r hr P hP => ?_)
  by_cases hP0 : P = 0
  · subst hP0; exact dvd_zero _
  · obtain ⟨Q, c, hc0, hQc⟩ := hU_clear r hr P hP hP0
    have hd1 : R₁ ^ (r - 160) ∣ Q :=
      pow_dvd_row4_of_toGen_pow_dvd (hS_irr R₁ hR₁) (by omega)
        ((hS_dvd R₁ hR₁ r hr P hP).trans ⟨MvPolynomial.C (algebraMap (Polynomial Geom) GenericField c), by rw [hQc, mul_comm]⟩)
    have hd2 : R₂ ^ (r - 160) ∣ Q :=
      pow_dvd_row4_of_toGen_pow_dvd (hS_irr R₂ hR₂) (by omega)
        ((hS_dvd R₂ hR₂ r hr P hP).trans ⟨MvPolynomial.C (algebraMap (Polynomial Geom) GenericField c), by rw [hQc, mul_comm]⟩)
    have hd3 : R₃ ^ (r - 160) ∣ Q :=
      pow_dvd_row4_of_toGen_pow_dvd (hS_irr R₃ hR₃) (by omega)
        ((hS_dvd R₃ hR₃ r hr P hP).trans ⟨MvPolynomial.C (algebraMap (Polynomial Geom) GenericField c), by rw [hQc, mul_comm]⟩)
    have hd12 : (R₁ * R₂) ^ (r - 160) ∣ Q :=
      coprime_pow_prod_dvd (hS_irr R₁ hR₁) (hS_irr R₂ hR₂) (hS_pw R₁ hR₁ R₂ hR₂ hne12) hd1 hd2
    have hcop3 : IsRelPrime ((R₁ * R₂) ^ (r - 160)) (R₃ ^ (r - 160)) := by
      refine IsRelPrime.pow_left (IsRelPrime.pow_right (IsRelPrime.mul_left ?_ ?_))
      · exact (hS_irr R₁ hR₁).isRelPrime_iff_not_dvd.mpr fun hd =>
          hS_pw R₁ hR₁ R₃ hR₃ hne31.symm (associated_of_dvd_dvd hd ((hS_irr R₁ hR₁).dvd_symm (hS_irr R₃ hR₃) hd))
      · exact (hS_irr R₂ hR₂).isRelPrime_iff_not_dvd.mpr fun hd =>
          hS_pw R₂ hR₂ R₃ hR₃ hne32.symm (associated_of_dvd_dvd hd ((hS_irr R₂ hR₂).dvd_symm (hS_irr R₃ hR₃) hd))
    have hd123 : (R₁ * R₂ * R₃) ^ (r - 160) ∣ Q := by
      rw [mul_pow]; exact hcop3.mul_dvd hd12 hd3
    have hdg : (toGen (R₁ * R₂ * R₃)) ^ (r - 160) ∣ toGen Q := by
      rw [← map_pow]; exact map_dvd toGen hd123
    rw [hQc] at hdg
    exact dvd_of_C_mul_dvd hc0 hdg

private theorem coeff_optionEquivLeft_eq {r : ℕ} (P : MvPolynomial (Option (Fin r)) (Polynomial Geom))
    (k : ℕ) (e : Fin r →₀ ℕ) :
    ((MvPolynomial.optionEquivLeft (Polynomial Geom) (Fin r) P).coeff k).coeff e =
      P.coeff (Finsupp.optionElim k e) := by
  induction P using MvPolynomial.induction_on' with
  | monomial m c =>
    rw [MvPolynomial.optionEquivLeft_monomial, Polynomial.coeff_monomial]
    by_cases hk : m none = k
    · rw [hk, Finsupp.single_eq_same, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
      have hiff : Finsupp.some m = e ↔ m = Finsupp.optionElim k e := by
        constructor
        · intro h; ext o; cases o with
          | none => simp [Finsupp.optionElim, hk]
          | some i => simpa [Finsupp.optionElim] using congrArg (fun f : Fin r →₀ ℕ => f i) h
        · intro h; ext i; simpa [Finsupp.optionElim] using congrArg (fun f : Option (Fin r) →₀ ℕ => f (some i)) h
      by_cases he : Finsupp.some m = e
      · rw [ite_eq_left he, ite_eq_left (hiff.mp he)]
      · rw [ite_eq_right he, ite_eq_right (fun h => he (hiff.mpr h))]
    · rw [Finsupp.single_eq_of_ne (Ne.symm hk), MvPolynomial.coeff_monomial]
      have hne : m ≠ Finsupp.optionElim k e := fun h => hk (by
        have := congrArg (fun f : Option (Fin r) →₀ ℕ => f none) h; simpa [Finsupp.optionElim] using this)
      rw [ite_eq_right hne]; rfl
  | add p q ihp ihq =>
    rw [map_add, Polynomial.coeff_add]
    change ((MvPolynomial.optionEquivLeft (Polynomial Geom) (Fin r) p).coeff k).coeff e +
        ((MvPolynomial.optionEquivLeft (Polynomial Geom) (Fin r) q).coeff k).coeff e =
      p.coeff (Finsupp.optionElim k e) + q.coeff (Finsupp.optionElim k e)
    rw [ihp, ihq]

private theorem natDegree_coeff_view_le {r : ℕ} {R : Row (r + 1)} {D_x : ℕ}
    (hdeg : ∀ e ∈ R.support, (R.coeff e).natDegree ≤ D_x) (k : ℕ) :
    ∀ e ∈ ((K1_13_5_1.view (r := r) R).coeff k).support,
      (((K1_13_5_1.view (r := r) R).coeff k).coeff e).natDegree ≤ D_x := by
  intro e he
  have hs := (MvPolynomial.mem_support_coeff_optionEquivLeft _).mp he
  have hcoeff : ((K1_13_5_1.view (r := r) R).coeff k).coeff e =
      (MvPolynomial.rename finSuccEquivLast R).coeff (Finsupp.optionElim k e) :=
    coeff_optionEquivLeft_eq (MvPolynomial.rename finSuccEquivLast R) k e
  rw [hcoeff]
  have hr_supp : Finsupp.optionElim k e ∈ (MvPolynomial.rename finSuccEquivLast R).support := hs
  rw [MvPolynomial.support_rename_of_injective finSuccEquivLast.injective, Finset.mem_image] at hr_supp
  obtain ⟨m, hm, hm_eq⟩ := hr_supp
  rw [← hm_eq, MvPolynomial.coeff_rename_mapDomain _ finSuccEquivLast.injective]
  exact hdeg m hm

private theorem natDegree_coeff_dvd_row3 {q P : Row 3} {D_x : ℕ}
    (hP0 : P ≠ 0) (hdvd : q ∣ P)
    (hPdeg : ∀ e ∈ P.support, (P.coeff e).natDegree ≤ D_x) :
    ∀ e ∈ q.support, (q.coeff e).natDegree ≤ D_x := by
  have hdvd4 : liftLower q ∣ liftLower P := by
    obtain ⟨u, rfl⟩ := hdvd; exact ⟨liftLower u, by simp [liftLower]⟩
  have hP40 : liftLower P ≠ 0 := liftLower_ne_zero hP0
  have hP4deg : ∀ e ∈ (liftLower P).support, ((liftLower P).coeff e).natDegree ≤ D_x := by
    intro e he
    rw [liftLower, MvPolynomial.support_rename_of_injective (Fin.castSucc_injective 3), Finset.mem_image] at he
    obtain ⟨m, hm, rfl⟩ := he
    rw [liftLower, MvPolynomial.coeff_rename_mapDomain _ (Fin.castSucc_injective 3)]
    exact hPdeg m hm
  have hq4 := Koala6978.Jet4.Subcase2bRoute.natDegree_le_of_dvd_row4 hP40 hdvd4 hP4deg
  intro e he
  have he4 : Finsupp.mapDomain Fin.castSucc e ∈ (liftLower q).support := by
    rw [liftLower, MvPolynomial.support_rename_of_injective (Fin.castSucc_injective 3)]
    exact Finset.mem_image_of_mem _ he
  have h := hq4 _ he4
  rwa [liftLower, MvPolynomial.coeff_rename_mapDomain _ (Fin.castSucc_injective 3)] at h

private theorem totalDegree_finset_prod_le {σ R : Type*} [CommSemiring R] {ι : Type*}
    (s : Finset ι) (f : ι → MvPolynomial σ R) :
    (∏ i ∈ s, f i).totalDegree ≤ ∑ i ∈ s, (f i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.prod_insert has, Finset.sum_insert has]
    exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add_left ih _)

private theorem weightedTotalDegree_one_zero {σ R : Type*} [CommSemiring R] (w : σ → ℕ) :
    (1 : MvPolynomial σ R).weightedTotalDegree w = 0 := by
  classical
  rw [MvPolynomial.weightedTotalDegree, ← Nat.bot_eq_zero, Finset.sup_eq_bot_iff]
  intro m hm
  have hm0 : m = 0 := by
    by_contra hne
    have hc : (1 : MvPolynomial σ R).coeff m = 0 := by
      rw [MvPolynomial.coeff_one, if_neg (Ne.symm hne)]
    exact MvPolynomial.mem_support_iff.mp hm hc
  subst hm0; simp

private theorem weightedTotalDegree_finset_prod_le {σ R : Type*} [CommSemiring R] {ι : Type*}
    (w : σ → ℕ) (s : Finset ι) (f : ι → MvPolynomial σ R) :
    (∏ i ∈ s, f i).weightedTotalDegree w ≤ ∑ i ∈ s, (f i).weightedTotalDegree w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [weightedTotalDegree_one_zero]
  | insert a s has ih =>
    rw [Finset.prod_insert has, Finset.sum_insert has]
    exact (MvPolynomial.weightedTotalDegree_mul_le w _ _).trans (Nat.add_le_add_left ih _)

private theorem normalizedFactors_toFinset_prod_dvd {R : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] [NormalizationMonoid R] [DecidableEq R]
    {L : R} (hL0 : L ≠ 0) :
    (UniqueFactorizationMonoid.normalizedFactors L).toFinset.prod id ∣ L := by
  let MF := UniqueFactorizationMonoid.normalizedFactors L
  have hsub : MF.toFinset.val ≤ MF := Multiset.dedup_le MF
  have h1 := (Multiset.prod_dvd_prod_of_le hsub).trans (UniqueFactorizationMonoid.prod_normalizedFactors hL0).dvd
  change (MF.toFinset.val.map id).prod ∣ L
  rwa [Multiset.map_id]

private theorem indexDegree_mul_row3 {a b : Row 3} (ha : a ≠ 0) (hb : b ≠ 0) :
    indexDegree (a * b) = indexDegree a + indexDegree b := by
  let f : Row 3 →+* MvPolynomial (Fin 3) GenericField :=
    MvPolynomial.map (algebraMap (Polynomial Geom) GenericField)
  have hinj : Function.Injective f := MvPolynomial.map_injective _ (IsFractionRing.injective _ _)
  have hsupp (p : Row 3) : (f p).support = p.support := by
    ext m
    simp only [MvPolynomial.mem_support_iff, ne_eq, f, MvPolynomial.coeff_map]
    exact (map_ne_zero_iff _ (IsFractionRing.injective _ _))
  have hw (p : Row 3) : (f p).weightedTotalDegree (fun i : Fin 3 => i.val) = indexDegree p := by
    rw [K1_13_1.indexDegree_eq, MvPolynomial.weightedTotalDegree, MvPolynomial.weightedTotalDegree, hsupp]
  rw [← hw (a * b), ← hw a, ← hw b, map_mul]
  exact Koala6978.Jet4.Subcase2bCore.weightedTotalDegree_mul_eq (fun i : Fin 3 => i.val)
    (fun h => ha (hinj (h.trans (map_zero _).symm)))
    (fun h => hb (hinj (h.trans (map_zero _).symm)))

open scoped Classical in
private noncomputable def leadElimOf (inst : StrongNormalizationMonoid (Row 3)) (R : Row 4) : Row 2 :=
  letI := inst
  let L := leadRow3 R
  let t := (shape R).t
  let j := (shape R).j
  if t = 1 ∧ 5 ≤ j then
    let r₀ := (K1_13_5_1.view (r := 3) R).coeff 0
    if r₀ = 0 then 1
    else ∏ q₀ ∈ (UniqueFactorizationMonoid.normalizedFactors L).toFinset,
      if q₀.degreeOf 2 = 0 then (K1_13_5_1.view (r := 2) q₀).coeff 0 else resRow3 q₀ r₀
  else if t = 2 ∧ 8 ≤ j then
    ∏ q₀ ∈ (UniqueFactorizationMonoid.normalizedFactors L).toFinset, K1_13_5_1.elimination q₀
  else
    (K1_13_5_1.view (r := 2) L).coeff 0

open scoped Classical in
private theorem normalizedFactors_sum_deg_row3 (inst : StrongNormalizationMonoid (Row 3))
    {L : Row 3} (hL0 : L ≠ 0) :
    letI := inst
    (∑ q₀ ∈ (UniqueFactorizationMonoid.normalizedFactors L).toFinset, q₀.totalDegree) ≤ L.totalDegree ∧
    (∑ q₀ ∈ (UniqueFactorizationMonoid.normalizedFactors L).toFinset, indexDegree q₀) ≤ indexDegree L := by
  letI := inst
  let MF := UniqueFactorizationMonoid.normalizedFactors L
  obtain ⟨V, hV⟩ := normalizedFactors_toFinset_prod_dvd hL0
  have hfp0 : MF.toFinset.prod id ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun q hq =>
      (UniqueFactorizationMonoid.irreducible_of_normalized_factor q (Multiset.mem_toFinset.mp hq)).ne_zero
  have hV0 : V ≠ 0 := fun h0 => hL0 (by rw [hV, h0, mul_zero])
  have htd_mul : (MF.toFinset.prod id).totalDegree + V.totalDegree = L.totalDegree := by
    rw [hV, MvPolynomial.totalDegree_mul_of_isDomain hfp0 hV0]
  have hjd_mul : indexDegree (MF.toFinset.prod id) + indexDegree V = indexDegree L := by
    rw [hV, indexDegree_mul_row3 hfp0 hV0]
  have hsum_fin : ∀ S : Finset (Row 3), (∀ q ∈ S, q ≠ 0) →
      (S.prod id).totalDegree = ∑ q ∈ S, q.totalDegree ∧
      indexDegree (S.prod id) = ∑ q ∈ S, indexDegree q := by
    intro S; refine Finset.induction_on S (fun _ => by simp [indexDegree]) ?_
    intro a s has ih hne
    have ha0 := hne a (Finset.mem_insert_self a s)
    have hs0 : s.prod id ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q hq => hne q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert has, Finset.sum_insert has, Finset.sum_insert has, id_eq,
      MvPolynomial.totalDegree_mul_of_isDomain ha0 hs0,
      indexDegree_mul_row3 ha0 hs0,
      (ih (fun q hq => hne q (Finset.mem_insert_of_mem hq))).1,
      (ih (fun q hq => hne q (Finset.mem_insert_of_mem hq))).2]
    exact ⟨rfl, rfl⟩
  have hsf := hsum_fin MF.toFinset (fun q hq =>
    (UniqueFactorizationMonoid.irreducible_of_normalized_factor q (Multiset.mem_toFinset.mp hq)).ne_zero)
  rw [hsf.1] at htd_mul
  rw [hsf.2] at hjd_mul
  change (∑ q₀ ∈ MF.toFinset, q₀.totalDegree) ≤ L.totalDegree ∧
    (∑ q₀ ∈ MF.toFinset, indexDegree q₀) ≤ indexDegree L
  exact ⟨by omega, by omega⟩



private theorem t2qCost_mono_b21 {b₁ b₂ j : ℕ} (hb1 : 1 ≤ b₁) (hb : b₁ ≤ b₂) (hb2 : b₂ ≤ 21)
    (hj2 : 2 ≤ j) (hj4 : j ≤ 4) : t2qCost b₁ j ≤ t2qCost b₂ j :=
  t2qCostFormula_mono_b21 hb1 hb hb2 hj2 hj4

private theorem t2qCost_mono_j21 {b j₁ j₂ : ℕ} (hb1 : 1 ≤ b) (hb21 : b ≤ 21)
    (hj1 : 2 ≤ j₁) (hj : j₁ ≤ j₂) (hj2 : j₂ ≤ 4) : t2qCost b j₁ ≤ t2qCost b j₂ :=
  t2qCostFormula_mono_j21 hb1 hb21 hj1 hj hj2

private theorem t2qCost_superadd21 {b₁ b₂ : ℕ} (hb1 : 1 ≤ b₁) (hb2 : 1 ≤ b₂) (hsum : b₁ + b₂ ≤ 21) :
    t2qCost b₁ 2 + t2qCost b₂ 2 ≤ t2qCost (b₁ + b₂) 4 :=
  t2qCostFormula_superadd21 hb1 hb2 hsum

private theorem t2qCost_top_le {bR jR : ℕ} (hj8 : 8 ≤ jR) (hj10 : jR ≤ 10)
    (hb3 : 3 ≤ bR) (hbM : bR ≤ maxPersistentB24B jR) :
    t2qCost (bR - 2) (jR - 6) ≤ 12600000000000 :=
  t2qCostFormula_top_le hj8 hj10 hb3 hbM

private theorem t2qCost_p382_pair : 2 * t2qCost 1 2 ≤ 2600000000000 :=
  t2qCostFormula_p382_pair

open scoped Classical in
private theorem leadElimOf_props_24k (inst : StrongNormalizationMonoid (Row 3))
    {R : Row 4} (hRi : Irreducible R)
    (hp : 1 ≤ (shape R).t ∧ (shape R).t ≤ 3 ∧ 3 * (shape R).t ≤ (shape R).j ∧
      (shape R).j ≤ 10 ∧ (shape R).b ≤ maxPersistentB24B (shape R).j ∧
      1 ≤ (shape R).b ∧ (shape R).j - (shape R).t ≤ 2 * (shape R).b) :
    leadElimOf inst R ≠ 0 ∧
    5 * (leadElimOf inst R).totalDegree ≤ pow24K (shape R).b (shape R).j (shape R).t * (shape R).b ∧
    20 * indexDegree (leadElimOf inst R) ≤ pow24K (shape R).b (shape R).j (shape R).t * (shape R).j := by
  letI := inst
  have hL0 := leadRow3_ne_zero hRi.ne_zero
  have hLb := leadRow3_totalDegree_le R
  have hLj := leadRow3_indexDegree_le R
  have hfs := normalizedFactors_sum_deg_row3 inst hL0
  unfold leadElimOf; dsimp only
  split_ifs with h1 h2 h3
  · exact ⟨one_ne_zero, by simp, by simp [indexDegree]⟩
  · set r₀ := (K1_13_5_1.view (r := 3) R).coeff 0
    have hr0_b : r₀.totalDegree ≤ (shape R).b := by
      have h := K1_13_5_1.view_coeff_weight (r := 3) (fun _ : Fin 4 => 1) R 0 (Nat.zero_le _)
      rwa [show (fun _ : Fin 3 => (1 : ℕ)) = 1 from rfl, show (fun _ : Fin 4 => (1 : ℕ)) = 1 from rfl,
        MvPolynomial.weightedTotalDegree_one, MvPolynomial.weightedTotalDegree_one, mul_zero, add_zero] at h
    have hr0_j : indexDegree r₀ ≤ (shape R).j := by
      have h := K1_13_5_1.view_coeff_weight (r := 3) (fun i : Fin 4 => i.val) R 0 (Nat.zero_le _)
      have h1' : (r₀.weightedTotalDegree (fun i : Fin 3 => (i.castSucc : Fin 4).val)) = indexDegree r₀ := by
        rw [K1_13_1.indexDegree_eq]; rfl
      rw [h1', ← K1_13_1.indexDegree_eq, mul_zero, add_zero] at h; exact h
    have hq_ndvd (q₀ : Row 3) (hqM : q₀ ∈ (UniqueFactorizationMonoid.normalizedFactors (leadRow3 R)).toFinset) :
        ¬ (q₀ ∣ r₀) := by
      intro hqr
      have hq_irr := UniqueFactorizationMonoid.irreducible_of_normalized_factor q₀ (Multiset.mem_toFinset.mp hqM)
      have hq_dvd_L : q₀ ∣ leadRow3 R :=
        (Multiset.dvd_prod (Multiset.mem_toFinset.mp hqM)).trans (UniqueFactorizationMonoid.prod_normalizedFactors hL0).dvd
      have hR_eq : K1_13_5_1.view (r := 3) R = Polynomial.C (leadRow3 R) * Polynomial.X + Polynomial.C r₀ := by
        apply Polynomial.ext; intro k
        have hdeg1 : (K1_13_5_1.view (r := 3) R).natDegree = 1 := by rw [K1_13_5_1.view_degree]; exact h1.1
        match k with
        | 0 => simp [r₀]
        | 1 => simp [leadRow3, Polynomial.leadingCoeff, hdeg1]
        | k + 2 =>
          rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
          simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : (K1_13_5_1.view (r := 3) R).natDegree < k + 2)]
      obtain ⟨uL, huL⟩ := hq_dvd_L; obtain ⟨ur, hur⟩ := hqr
      have hW : K1_13_5_1.view (r := 3) R = Polynomial.C q₀ * (Polynomial.C uL * Polynomial.X + Polynomial.C ur) := by
        rw [hR_eq, huL, hur, map_mul, map_mul]; ring
      have hR_v_irr : Irreducible (K1_13_5_1.view (r := 3) R) :=
        (MulEquiv.irreducible_iff (K1_13_5_1.view (r := 3)).toMulEquiv).mpr hRi
      rcases hR_v_irr.isUnit_or_isUnit hW with hu | hu
      · exact hq_irr.not_isUnit (Polynomial.isUnit_C.mp hu)
      · have hWu : (Polynomial.C uL * Polynomial.X + Polynomial.C ur).natDegree = 0 :=
          Polynomial.natDegree_eq_zero_of_isUnit hu
        have hW0 : (K1_13_5_1.view (r := 3) R).natDegree = 0 := by
          rw [hW, Polynomial.natDegree_mul (Polynomial.C_ne_zero.mpr hq_irr.ne_zero) hu.ne_zero,
            Polynomial.natDegree_C, hWu]
        rw [K1_13_5_1.view_degree] at hW0; change (shape R).t = 0 at hW0; omega
    have hterm_ok (q₀ : Row 3) (hqM : q₀ ∈ (UniqueFactorizationMonoid.normalizedFactors (leadRow3 R)).toFinset) :
        let f := if q₀.degreeOf 2 = 0 then (K1_13_5_1.view (r := 2) q₀).coeff 0 else resRow3 q₀ r₀
        f ≠ 0 ∧ f.totalDegree ≤ q₀.totalDegree * (shape R).b ∧ indexDegree f ≤ indexDegree q₀ * (shape R).j := by
      have hq_irr := UniqueFactorizationMonoid.irreducible_of_normalized_factor q₀ (Multiset.mem_toFinset.mp hqM)
      dsimp only
      split_ifs with hd0
      · have hvd0 : (K1_13_5_1.view (r := 2) q₀).natDegree = 0 := by rw [K1_13_5_1.view_degree]; exact hd0
        have hnz : (K1_13_5_1.view (r := 2) q₀).coeff 0 ≠ 0 := by
          have := Polynomial.leadingCoeff_ne_zero.mpr (fun h => hq_irr.ne_zero (K1_13_5_1.view.injective (h.trans (map_zero _).symm)))
          rwa [Polynomial.leadingCoeff, hvd0] at this
        have htb : ((K1_13_5_1.view (r := 2) q₀).coeff 0).totalDegree ≤ q₀.totalDegree := by
          have h := K1_13_5_1.view_coeff_weight (r := 2) (fun _ : Fin 3 => 1) q₀ 0 (Nat.zero_le _)
          rwa [show (fun _ : Fin 2 => (1 : ℕ)) = 1 from rfl, show (fun _ : Fin 3 => (1 : ℕ)) = 1 from rfl,
            MvPolynomial.weightedTotalDegree_one, MvPolynomial.weightedTotalDegree_one, mul_zero, add_zero] at h
        have htj : indexDegree ((K1_13_5_1.view (r := 2) q₀).coeff 0) ≤ indexDegree q₀ := by
          have h := K1_13_5_1.view_coeff_weight (r := 2) (fun i : Fin 3 => i.val) q₀ 0 (Nat.zero_le _)
          have h1' : (((K1_13_5_1.view (r := 2) q₀).coeff 0).weightedTotalDegree
              (fun i : Fin 2 => (i.castSucc : Fin 3).val)) = indexDegree ((K1_13_5_1.view (r := 2) q₀).coeff 0) := by
            rw [K1_13_1.indexDegree_eq]; rfl
          rw [h1', ← K1_13_1.indexDegree_eq, mul_zero, add_zero] at h; exact h
        exact ⟨hnz, htb.trans (Nat.le_mul_of_pos_right _ (by omega)),
          htj.trans (Nat.le_mul_of_pos_right _ (by omega))⟩
      · exact ⟨resRow3_ne_zero hq_irr (Nat.pos_of_ne_zero hd0) h2 (hq_ndvd q₀ hqM),
          (resRow3_totalDegree_le q₀ r₀).trans (Nat.mul_le_mul_left _ hr0_b),
          (resRow3_indexDegree_le q₀ r₀).trans (Nat.mul_le_mul_left _ hr0_j)⟩
    have hne : (∏ q₀ ∈ (UniqueFactorizationMonoid.normalizedFactors (leadRow3 R)).toFinset,
        if q₀.degreeOf 2 = 0 then (K1_13_5_1.view (r := 2) q₀).coeff 0 else resRow3 q₀ r₀) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun q hq => (hterm_ok q hq).1
    have htd : (∏ q₀ ∈ (UniqueFactorizationMonoid.normalizedFactors (leadRow3 R)).toFinset,
        if q₀.degreeOf 2 = 0 then (K1_13_5_1.view (r := 2) q₀).coeff 0 else resRow3 q₀ r₀).totalDegree ≤
        (shape R).b * ((shape R).b - 1) := by
      calc _ ≤ ∑ q₀ ∈ (UniqueFactorizationMonoid.normalizedFactors (leadRow3 R)).toFinset,
            (if q₀.degreeOf 2 = 0 then (K1_13_5_1.view (r := 2) q₀).coeff 0 else resRow3 q₀ r₀).totalDegree :=
            totalDegree_finset_prod_le _ _
        _ ≤ ∑ q₀ ∈ (UniqueFactorizationMonoid.normalizedFactors (leadRow3 R)).toFinset, q₀.totalDegree * (shape R).b :=
            Finset.sum_le_sum fun q hq => (hterm_ok q hq).2.1
        _ = (∑ q₀ ∈ (UniqueFactorizationMonoid.normalizedFactors (leadRow3 R)).toFinset, q₀.totalDegree) * (shape R).b :=
            (Finset.sum_mul ..).symm
        _ ≤ ((shape R).b - 1) * (shape R).b := Nat.mul_le_mul_right _ (by omega)
        _ = (shape R).b * ((shape R).b - 1) := mul_comm _ _
    have hjd : indexDegree (∏ q₀ ∈ (UniqueFactorizationMonoid.normalizedFactors (leadRow3 R)).toFinset,
        if q₀.degreeOf 2 = 0 then (K1_13_5_1.view (r := 2) q₀).coeff 0 else resRow3 q₀ r₀) ≤
        (shape R).j * ((shape R).j - 3) := by
      rw [K1_13_1.indexDegree_eq]
      calc _ ≤ ∑ q₀ ∈ (UniqueFactorizationMonoid.normalizedFactors (leadRow3 R)).toFinset,
            indexDegree (if q₀.degreeOf 2 = 0 then (K1_13_5_1.view (r := 2) q₀).coeff 0 else resRow3 q₀ r₀) := by
            simpa only [K1_13_1.indexDegree_eq] using weightedTotalDegree_finset_prod_le _ _ _
        _ ≤ ∑ q₀ ∈ (UniqueFactorizationMonoid.normalizedFactors (leadRow3 R)).toFinset, indexDegree q₀ * (shape R).j :=
            Finset.sum_le_sum fun q hq => (hterm_ok q hq).2.2
        _ = (∑ q₀ ∈ (UniqueFactorizationMonoid.normalizedFactors (leadRow3 R)).toFinset, indexDegree q₀) * (shape R).j :=
            (Finset.sum_mul ..).symm
        _ ≤ ((shape R).j - 3) * (shape R).j := Nat.mul_le_mul_right _ (by omega)
        _ = (shape R).j * ((shape R).j - 3) := mul_comm _ _
    have hpow183 : 183 ≤ pow24K (shape R).b (shape R).j (shape R).t := by
      unfold pow24K needL24K; split_ifs <;> omega
    have hb_le31 : (shape R).b - 1 ≤ 31 := by
      have hM : ∀ j, 5 ≤ j → j ≤ 10 → maxPersistentB24B j ≤ 32 := by decide
      have := hM (shape R).j h1.2 hp.2.2.2.1; omega
    have hj_le7 : (shape R).j - 3 ≤ 7 := by omega
    refine ⟨hne, ?_, ?_⟩
    · calc 5 * _ ≤ 5 * ((shape R).b * ((shape R).b - 1)) := Nat.mul_le_mul_left 5 htd
        _ ≤ 5 * ((shape R).b * 31) := Nat.mul_le_mul_left 5 (Nat.mul_le_mul_left _ hb_le31)
        _ ≤ 183 * (shape R).b := by omega
        _ ≤ _ := Nat.mul_le_mul_right _ hpow183
    · calc 20 * _ ≤ 20 * ((shape R).j * ((shape R).j - 3)) := Nat.mul_le_mul_left 20 hjd
        _ ≤ 20 * ((shape R).j * 7) := Nat.mul_le_mul_left 20 (Nat.mul_le_mul_left _ hj_le7)
        _ ≤ 183 * (shape R).j := by omega
        _ ≤ _ := Nat.mul_le_mul_right _ hpow183
  · have hterm_ok (q₀ : Row 3) (hqM : q₀ ∈ (UniqueFactorizationMonoid.normalizedFactors (leadRow3 R)).toFinset) :
        K1_13_5_1.elimination q₀ ≠ 0 ∧
        (K1_13_5_1.elimination q₀).totalDegree ≤ q₀.totalDegree * ((shape R).b - 2) ∧
        indexDegree (K1_13_5_1.elimination q₀) ≤ indexDegree q₀ * ((shape R).j - 6) := by
      have hq_irr := UniqueFactorizationMonoid.irreducible_of_normalized_factor q₀ (Multiset.mem_toFinset.mp hqM)
      have hqb_le : q₀.totalDegree ≤ (shape R).b - 2 := by
        have := Finset.single_le_sum (f := fun q : Row 3 => q.totalDegree) (fun _ _ => Nat.zero_le _) hqM
        omega
      have hqj_le : indexDegree q₀ ≤ (shape R).j - 6 := by
        have := Finset.single_le_sum (f := fun q : Row 3 => indexDegree q) (fun _ _ => Nat.zero_le _) hqM
        omega
      have hdeg_lt : (K1_13_5_1.view (r := 2) q₀).natDegree < K1.p := by
        rw [K1_13_5_1.view_degree]
        have hM : ∀ j, 8 ≤ j → j ≤ 10 → maxPersistentB24B j ≤ 23 := by decide
        have := hM (shape R).j h3.2 hp.2.2.2.1
        have h23 : 23 < K1.p := by decide
        exact (q₀.degreeOf_le_totalDegree 2).trans_lt (by omega)
      refine ⟨K1_13_5_1.elimination_ne_zero hq_irr hdeg_lt, ?_, ?_⟩
      · by_cases h0 : (K1_13_5_1.view (r := 2) q₀).natDegree = 0
        · have h := K1_13_5_1.elimination_weight_zero (r := 2) (fun _ : Fin 3 => 1) q₀ h0
          rw [show (fun _ : Fin 2 => (1 : ℕ)) = 1 from rfl, show (fun _ : Fin 3 => (1 : ℕ)) = 1 from rfl,
            MvPolynomial.weightedTotalDegree_one, MvPolynomial.weightedTotalDegree_one] at h
          by_cases hbq0 : q₀.totalDegree = 0
          · omega
          · exact h.trans (Nat.le_mul_of_pos_right _ (by omega))
        · have h := K1_13_5_1.elimination_weight_positive (r := 2) (fun _ : Fin 3 => 1) q₀ (Nat.pos_of_ne_zero h0)
          rw [show (fun _ : Fin 2 => (1 : ℕ)) = 1 from rfl, show (fun _ : Fin 3 => (1 : ℕ)) = 1 from rfl,
            MvPolynomial.weightedTotalDegree_one, MvPolynomial.weightedTotalDegree_one] at h
          dsimp only at h
          have hc_le : (K1_13_5_1.view (r := 2) q₀).natDegree ≤ q₀.totalDegree := by
            rw [K1_13_5_1.view_degree]; exact q₀.degreeOf_le_totalDegree 2
          have hd2 : 1 ≤ 2 * (K1_13_5_1.view (r := 2) q₀).natDegree := by
            have := Nat.pos_of_ne_zero h0; omega
          have h1 : (K1_13_5_1.elimination q₀).totalDegree ≤ q₀.totalDegree * q₀.totalDegree := by
            zify [hd2] at h hc_le ⊢; nlinarith
          exact h1.trans (Nat.mul_le_mul_left _ hqb_le)
      · by_cases h0 : (K1_13_5_1.view (r := 2) q₀).natDegree = 0
        · have h := K1_13_5_1.elimination_weight_zero (r := 2) (fun i : Fin 3 => i.val) q₀ h0
          have h1' : ((K1_13_5_1.elimination q₀).weightedTotalDegree
              (fun i : Fin 2 => (i.castSucc : Fin 3).val)) = indexDegree (K1_13_5_1.elimination q₀) := by
            rw [K1_13_1.indexDegree_eq]; rfl
          rw [h1', ← K1_13_1.indexDegree_eq] at h
          exact h.trans (Nat.le_mul_of_pos_right _ (by omega))
        · have h := K1_13_5_1.elimination_weight_positive (r := 2) (fun i : Fin 3 => i.val) q₀ (Nat.pos_of_ne_zero h0)
          have h1' : ((K1_13_5_1.elimination q₀).weightedTotalDegree
              (fun i : Fin 2 => (i.castSucc : Fin 3).val)) = indexDegree (K1_13_5_1.elimination q₀) := by
            rw [K1_13_1.indexDegree_eq]; rfl
          rw [h1', ← K1_13_1.indexDegree_eq] at h
          have hc_le : 2 * (K1_13_5_1.view (r := 2) q₀).natDegree ≤ indexDegree q₀ := by
            have hw := K1_13_5_1.view_coeff_weight (r := 2) (fun i : Fin 3 => i.val) q₀ _ le_rfl
            rw [← K1_13_1.indexDegree_eq] at hw; exact (Nat.le_add_left _ _).trans hw
          have h1 : indexDegree (K1_13_5_1.elimination q₀) ≤ indexDegree q₀ * indexDegree q₀ :=
            ((Nat.le_add_right _ _).trans h).trans (Nat.mul_le_mul_right _ (by omega))
          exact h1.trans (Nat.mul_le_mul_left _ hqj_le)
    have hne : (∏ q₀ ∈ (UniqueFactorizationMonoid.normalizedFactors (leadRow3 R)).toFinset,
        K1_13_5_1.elimination q₀) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun q hq => (hterm_ok q hq).1
    have htd : (∏ q₀ ∈ (UniqueFactorizationMonoid.normalizedFactors (leadRow3 R)).toFinset,
        K1_13_5_1.elimination q₀).totalDegree ≤ ((shape R).b - 2) * ((shape R).b - 2) := by
      calc _ ≤ ∑ q₀ ∈ (UniqueFactorizationMonoid.normalizedFactors (leadRow3 R)).toFinset,
            (K1_13_5_1.elimination q₀).totalDegree := totalDegree_finset_prod_le _ _
        _ ≤ ∑ q₀ ∈ (UniqueFactorizationMonoid.normalizedFactors (leadRow3 R)).toFinset,
            q₀.totalDegree * ((shape R).b - 2) := Finset.sum_le_sum fun q hq => (hterm_ok q hq).2.1
        _ = (∑ q₀ ∈ (UniqueFactorizationMonoid.normalizedFactors (leadRow3 R)).toFinset, q₀.totalDegree) *
            ((shape R).b - 2) := (Finset.sum_mul ..).symm
        _ ≤ ((shape R).b - 2) * ((shape R).b - 2) := Nat.mul_le_mul_right _ (by omega)
    have hjd : indexDegree (∏ q₀ ∈ (UniqueFactorizationMonoid.normalizedFactors (leadRow3 R)).toFinset,
        K1_13_5_1.elimination q₀) ≤ ((shape R).j - 6) * ((shape R).j - 6) := by
      rw [K1_13_1.indexDegree_eq]
      calc _ ≤ ∑ q₀ ∈ (UniqueFactorizationMonoid.normalizedFactors (leadRow3 R)).toFinset,
            indexDegree (K1_13_5_1.elimination q₀) := by
            simpa only [K1_13_1.indexDegree_eq] using weightedTotalDegree_finset_prod_le _ _ _
        _ ≤ ∑ q₀ ∈ (UniqueFactorizationMonoid.normalizedFactors (leadRow3 R)).toFinset,
            indexDegree q₀ * ((shape R).j - 6) := Finset.sum_le_sum fun q hq => (hterm_ok q hq).2.2
        _ = (∑ q₀ ∈ (UniqueFactorizationMonoid.normalizedFactors (leadRow3 R)).toFinset, indexDegree q₀) *
            ((shape R).j - 6) := (Finset.sum_mul ..).symm
        _ ≤ ((shape R).j - 6) * ((shape R).j - 6) := Nat.mul_le_mul_right _ (by omega)
    have hpow206 : 206 ≤ pow24K (shape R).b (shape R).j (shape R).t := by
      have hb3 : 3 ≤ (shape R).b := by omega
      unfold pow24K needL24K
      by_cases hb4 : 4 ≤ (shape R).b
      · rw [ite_eq_left ⟨h3.1, h3.2, hb4⟩]; omega
      · have hbe3 : (shape R).b = 3 := by omega
        have hje8 : (shape R).j = 8 := by omega
        rw [ite_eq_right (by omega), ite_eq_left ⟨hbe3, hje8, h3.1⟩]
    have hb_le23 : (shape R).b ≤ 23 := by
      have hM : ∀ j, 8 ≤ j → j ≤ 10 → maxPersistentB24B j ≤ 23 := by decide
      have := hM (shape R).j h3.2 hp.2.2.2.1; omega
    have hb21 : (shape R).b - 2 ≤ 21 := by omega
    have hj4 : (shape R).j - 6 ≤ 4 := by omega
    refine ⟨hne, ?_, ?_⟩
    · calc 5 * _ ≤ 5 * (((shape R).b - 2) * ((shape R).b - 2)) := Nat.mul_le_mul_left 5 htd
        _ ≤ 5 * (21 * (shape R).b) := Nat.mul_le_mul_left 5 (Nat.mul_le_mul hb21 (Nat.sub_le _ _))
        _ ≤ 206 * (shape R).b := by omega
        _ ≤ _ := Nat.mul_le_mul_right _ hpow206
    · calc 20 * _ ≤ 20 * (((shape R).j - 6) * ((shape R).j - 6)) := Nat.mul_le_mul_left 20 hjd
        _ ≤ 20 * (4 * (shape R).j) := Nat.mul_le_mul_left 20 (Nat.mul_le_mul hj4 (Nat.sub_le _ _))
        _ ≤ 206 * (shape R).j := by omega
        _ ≤ _ := Nat.mul_le_mul_right _ hpow206
  · have hj_le1 : indexDegree (leadRow3 R) ≤ 1 := by omega
    have hd0 : (K1_13_5_1.view (r := 2) (leadRow3 R)).natDegree = 0 := by
      have hw := K1_13_5_1.view_coeff_weight (r := 2) (fun i : Fin 3 => i.val) (leadRow3 R) _ le_rfl
      rw [← K1_13_1.indexDegree_eq] at hw
      have hlast2 : (Fin.last 2 : Fin 3).val = 2 := rfl
      rw [hlast2] at hw; omega
    have hnz : (K1_13_5_1.view (r := 2) (leadRow3 R)).coeff 0 ≠ 0 := by
      have := Polynomial.leadingCoeff_ne_zero.mpr (fun h => hL0 (K1_13_5_1.view.injective (h.trans (map_zero _).symm)))
      rwa [Polynomial.leadingCoeff, hd0] at this
    have htb : ((K1_13_5_1.view (r := 2) (leadRow3 R)).coeff 0).totalDegree ≤ (shape R).b := by
      have h := K1_13_5_1.view_coeff_weight (r := 2) (fun _ : Fin 3 => 1) (leadRow3 R) 0 (Nat.zero_le _)
      rw [show (fun _ : Fin 2 => (1 : ℕ)) = 1 from rfl, show (fun _ : Fin 3 => (1 : ℕ)) = 1 from rfl,
        MvPolynomial.weightedTotalDegree_one, MvPolynomial.weightedTotalDegree_one, mul_zero, add_zero] at h
      omega
    have htj : indexDegree ((K1_13_5_1.view (r := 2) (leadRow3 R)).coeff 0) ≤ 1 := by
      have h := K1_13_5_1.view_coeff_weight (r := 2) (fun i : Fin 3 => i.val) (leadRow3 R) 0 (Nat.zero_le _)
      have h1' : (((K1_13_5_1.view (r := 2) (leadRow3 R)).coeff 0).weightedTotalDegree
          (fun i : Fin 2 => (i.castSucc : Fin 3).val)) = indexDegree ((K1_13_5_1.view (r := 2) (leadRow3 R)).coeff 0) := by
        rw [K1_13_1.indexDegree_eq]; rfl
      rw [h1', ← K1_13_1.indexDegree_eq, mul_zero, add_zero] at h; omega
    have hpow76 : 76 ≤ pow24K (shape R).b (shape R).j (shape R).t := by
      unfold pow24K needL24K; split_ifs <;> omega
    refine ⟨hnz, ?_, ?_⟩
    · calc 5 * _ ≤ 5 * (shape R).b := Nat.mul_le_mul_left 5 htb
        _ ≤ 76 * (shape R).b := by omega
        _ ≤ _ := Nat.mul_le_mul_right _ hpow76
    · calc 20 * _ ≤ 20 * 1 := Nat.mul_le_mul_left 20 htj
        _ ≤ 76 * (shape R).j := by omega
        _ ≤ _ := Nat.mul_le_mul_right _ hpow76

/-- **Unconditional `m = 24000` Leading-Coefficient Strip (`gamma_lead_24k_bound_77`, `≤ 20.000 T`):**
    Strips `Γ_lead ⊆ Γ` with `Γ_lead.card ≤ 20,000,000,000,000` (`4.8 T + 12.6 T + 2.6 T`)
    using ONLY `(d, U, r₀, Q_24K)` from `row4_24000_basis_layers_77`!
    Covers EVERY irreducible `R_row : Row 4` with `isPers24BShape2b` (all 316 shapes!) that
    divides every `P ∈ U r` to power `r - needL24K` (in particular EVERY `F ∈ T1` AND EVERY `R ∈ badR2`!),
    giving `x`-deg `≤ 56,735,368`, `TrueWeightLE R_row 544035498`, AND `OnFactor R_row (extend (s γ))`
    on `Γ \ Γ_lead`! -/
theorem gamma_lead_24k_bound_77 {w : I → K} {Γ : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w Γ s)
    (d : ℕ → ℕ) (U : ℕ → Submodule GenericField (MvPolynomial (Fin 4) GenericField))
    (r₀ : ℕ) (Q_24K : Row 4)
    (hsum_d : shiftOneSupply77 ≤ ∑ r ∈ Finset.Icc 1 maxOrder24000, d r)
    (hd_le : ∀ r, d r ≤ symCount24000)
    (hU_dim : ∀ r ∈ Finset.Icc 1 maxOrder24000, Module.finrank GenericField (U r) = d r)
    (hU_supp : ∀ r ∈ Finset.Icc 1 maxOrder24000, ∀ P ∈ U r, P.support ⊆ jetColumns24000)
    (hU_clear : ∀ r ∈ Finset.Icc 1 maxOrder24000, ∀ P ∈ U r, P ≠ 0 →
      ∃ Q : Row 4, ∃ c : Polynomial Geom, c ≠ 0 ∧
        toGen Q = MvPolynomial.C (algebraMap (Polynomial Geom) GenericField c) * P)
    (hr₀_ge : 365 ≤ r₀) (hr₀_le : r₀ ≤ maxOrder24000)
    (hQ0 : Q_24K ≠ 0) (hQbank : BankRow24000 w cutoff24000 Q_24K)
    (hQmem : toGen Q_24K ∈ U r₀) :
    ∃ Γ_lead : Finset K, Γ_lead ⊆ Γ ∧ Γ_lead.card ≤ 20000000000000 ∧
      ∀ R_row : Row 4, Irreducible R_row →
        isPers24BShape2b (shape R_row).b (shape R_row).j (shape R_row).t = true →
        (∀ r ∈ Finset.Icc 1 maxOrder24000, ∀ P ∈ U r,
          (toGen R_row) ^ (r - needL77 (shape R_row).b (shape R_row).j (shape R_row).t) ∣ P) →
        (∀ e ∈ R_row.support, (R_row.coeff e).natDegree ≤ 56735368) ∧
        K1_13.TrueWeightLE R_row 544035498 ∧
        ∀ γ ∈ Γ \ Γ_lead, atJet R_row (extend (s γ)) = 0 → OnFactor R_row (extend (s γ)) := by
  classical
  letI inst4 : StrongNormalizationMonoid (Row 4) := UniqueFactorizationMonoid.strongNormalizationMonoid
  letI inst3 : StrongNormalizationMonoid (Row 3) := UniqueFactorizationMonoid.strongNormalizationMonoid
  have hQbox : InBox (shape Q_24K) primaryBox24000 := hQbank.1
  have hQxdeg : ∀ m ∈ Q_24K.support, (Q_24K.coeff m).natDegree ≤ cutoff24000 := fun m hm =>
    (Nat.le_add_right _ _).trans (hQbank.2.1 m hm)
  let M4 := UniqueFactorizationMonoid.normalizedFactors Q_24K
  let P_div : Finset (Row 4) := M4.toFinset.filter fun R =>
    isPers24BShape2b (shape R).b (shape R).j (shape R).t = true ∧
    ∀ r ∈ Finset.Icc 1 maxOrder24000, ∀ P ∈ U r,
      (toGen R) ^ (r - needL77 (shape R).b (shape R).j (shape R).t) ∣ P
  have hP_irr (R : Row 4) (hR : R ∈ P_div) : Irreducible R :=
    UniqueFactorizationMonoid.irreducible_of_normalized_factor R (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hR).1)
  have hP_pers (R : Row 4) (hR : R ∈ P_div) :
      1 ≤ (shape R).t ∧ (shape R).t ≤ 3 ∧ 3 * (shape R).t ≤ (shape R).j ∧
      (shape R).j ≤ 10 ∧ (shape R).b ≤ maxPersistentB24B (shape R).j ∧
      1 ≤ (shape R).b ∧ (shape R).j - (shape R).t ≤ 2 * (shape R).b := by
    have hp := (Finset.mem_filter.mp hR).2.1
    unfold isPers24BShape2b at hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    have hjt := Koala6978.Jet4.Subcase2bSound.shape4_j_le_two_b_add_t (toGen R)
    rw [shape4_toGen] at hjt
    exact ⟨hp.1.1.1.1, hp.1.1.1.2, hp.1.1.2, hp.1.2, hp.2, by omega, by omega⟩
  have hP_dvdU (R : Row 4) (hR : R ∈ P_div) :
      ∀ r ∈ Finset.Icc 1 maxOrder24000, ∀ P ∈ U r,
        (toGen R) ^ (r - needL77 (shape R).b (shape R).j (shape R).t) ∣ P :=
    (Finset.mem_filter.mp hR).2.2
  have hP_pow (R : Row 4) (hR : R ∈ P_div) :
      R ^ pow24K (shape R).b (shape R).j (shape R).t ∣ Q_24K := by
    have h1 := hP_dvdU R hR r₀ (Finset.mem_Icc.mpr ⟨by omega, hr₀_le⟩) (toGen Q_24K) hQmem
    have hle : pow24K (shape R).b (shape R).j (shape R).t ≤ r₀ - needL77 (shape R).b (shape R).j (shape R).t := by
      rw [pow24K_eq]; omega
    exact pow_dvd_row4_of_toGen_pow_dvd (hP_irr R hR) (hP_pers R hR).1 ((pow_dvd_pow _ hle).trans h1)
  have hP_xdeg (R : Row 4) (hR : R ∈ P_div) : ∀ e ∈ R.support, (R.coeff e).natDegree ≤ 538956000 := by
    have h76 : 76 ≤ pow24K (shape R).b (shape R).j (shape R).t := by
      unfold pow24K needL24K; split_ifs <;> omega
    have htw := trueWeight_of_pow76_24k hQ0 ((pow_dvd_pow R h76).trans (hP_pow R hR)) hQxdeg (by
      have hM : ∀ j, j ≤ 10 → maxPersistentB24B j ≤ 38 := by decide
      exact (hP_pers R hR).2.2.2.2.1.trans (hM _ (hP_pers R hR).2.2.2.1))
    intro e he; exact (htw.1 e he).trans (by decide)
  have hP_pw (R₁ R₂ : Row 4) (h1 : R₁ ∈ P_div) (h2 : R₂ ∈ P_div) (hne : R₁ ≠ R₂) : ¬ Associated R₁ R₂ := by
    intro hass
    have hn1 := UniqueFactorizationMonoid.normalize_normalized_factor R₁ (Multiset.mem_toFinset.mp (Finset.mem_filter.mp h1).1)
    have hn2 := UniqueFactorizationMonoid.normalize_normalized_factor R₂ (Multiset.mem_toFinset.mp (Finset.mem_filter.mp h2).1)
    exact hne (by rw [← hn1, ← hn2]; exact normalize_eq_normalize_iff.mpr hass.dvd_dvd)
  -- Pairwise non-associated normalized factors ⇒ `∏ R ∈ P_div, R ^ pow24K ∣ Q_24K`!
  have hprod_dvd : (∏ R ∈ P_div, R ^ pow24K (shape R).b (shape R).j (shape R).t) ∣ Q_24K := by
    have hpair : ∀ S : Finset (Row 4), S ⊆ P_div →
        (∏ R ∈ S, R ^ pow24K (shape R).b (shape R).j (shape R).t) ∣ Q_24K := by
      intro S; refine Finset.induction_on S (fun _ => by simp) ?_
      intro a s has ih hsub
      rw [Finset.prod_insert has]
      have haP : a ∈ P_div := hsub (Finset.mem_insert_self a s)
      have hsP : s ⊆ P_div := fun x hx => hsub (Finset.mem_insert_of_mem hx)
      have hcop : IsRelPrime (a ^ pow24K (shape a).b (shape a).j (shape a).t)
          (∏ R ∈ s, R ^ pow24K (shape R).b (shape R).j (shape R).t) := by
        refine IsRelPrime.pow_left (IsRelPrime.prod_right fun R hR => IsRelPrime.pow_right ?_)
        refine (hP_irr a haP).isRelPrime_iff_not_dvd.mpr fun hdvd => has ?_
        have hEq : a = R := by
          have hdvd2 : R ∣ a := (hP_irr a haP).dvd_symm (hP_irr R (hsP hR)) hdvd
          have hna := UniqueFactorizationMonoid.normalize_normalized_factor a (Multiset.mem_toFinset.mp (Finset.mem_filter.mp haP).1)
          have hnr := UniqueFactorizationMonoid.normalize_normalized_factor R (Multiset.mem_toFinset.mp (Finset.mem_filter.mp (hsP hR)).1)
          rw [← hna, ← hnr]; exact normalize_eq_normalize_iff.mpr ⟨hdvd, hdvd2⟩
        rwa [hEq]
      exact hcop.mul_dvd (hP_pow a haP) (ih hsP)
    exact hpair P_div (Finset.Subset.refl _)
  -- Hence `∑ pow24K * b ≤ 32160` and `∑ pow24K * j ≤ 13920`!
  have hsum_bj : (∑ R ∈ P_div, pow24K (shape R).b (shape R).j (shape R).t * (shape R).b) ≤ 32160 ∧
      (∑ R ∈ P_div, pow24K (shape R).b (shape R).j (shape R).t * (shape R).j) ≤ 13920 := by
    obtain ⟨V, hV⟩ := hprod_dvd
    have hPprod_ne : (∏ R ∈ P_div, R ^ pow24K (shape R).b (shape R).j (shape R).t) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun R hR => pow_ne_zero _ (hP_irr R hR).ne_zero
    have hV0 : V ≠ 0 := fun h0 => hQ0 (by rw [hV, h0, mul_zero])
    have hmul_Q := Koala6978.Jet4.Subcase2bCore.shape4_mul_eq (k := GenericField)
      (fun h0 => hPprod_ne (toGen_injective (h0.trans (map_zero _).symm)))
      (fun h0 => hV0 (toGen_injective (h0.trans (map_zero _).symm)))
    rw [← map_mul, ← hV, shape4_toGen, shape4_toGen] at hmul_Q
    have hshape_prod : ∀ S : Finset (Row 4), (∀ R ∈ S, R ≠ 0) →
        (shape (∏ R ∈ S, R ^ pow24K (shape R).b (shape R).j (shape R).t)).b =
          ∑ R ∈ S, pow24K (shape R).b (shape R).j (shape R).t * (shape R).b ∧
        (shape (∏ R ∈ S, R ^ pow24K (shape R).b (shape R).j (shape R).t)).j =
          ∑ R ∈ S, pow24K (shape R).b (shape R).j (shape R).t * (shape R).j := by
      intro S; refine Finset.induction_on S (fun _ => by simp [shape, indexDegree]) ?_
      intro a s has ih hne
      have ha0 := hne a (Finset.mem_insert_self a s)
      have hs0 : (∏ R ∈ s, R ^ pow24K (shape R).b (shape R).j (shape R).t) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun R hR => pow_ne_zero _ (hne R (Finset.mem_insert_of_mem hR))
      have hpow_sh : ∀ k : ℕ, (shape (a ^ k)).b = k * (shape a).b ∧ (shape (a ^ k)).j = k * (shape a).j := by
        intro k; induction k with
        | zero => simp [shape, indexDegree]
        | succ k ihk =>
          have hm := Koala6978.Jet4.Subcase2bCore.shape4_mul_eq (k := GenericField)
            (fun h0 => pow_ne_zero k ha0 (toGen_injective (h0.trans (map_zero _).symm)))
            (fun h0 => ha0 (toGen_injective (h0.trans (map_zero _).symm)))
          rw [← map_mul, ← pow_succ, shape4_toGen, shape4_toGen, shape4_toGen] at hm
          exact ⟨by rw [hm.1, ihk.1, Nat.succ_mul], by rw [hm.2.1, ihk.2, Nat.succ_mul]⟩
      have hm := Koala6978.Jet4.Subcase2bCore.shape4_mul_eq (k := GenericField)
        (fun h0 => pow_ne_zero (pow24K (shape a).b (shape a).j (shape a).t) ha0 (toGen_injective (h0.trans (map_zero _).symm)))
        (fun h0 => hs0 (toGen_injective (h0.trans (map_zero _).symm)))
      rw [← map_mul, shape4_toGen, shape4_toGen, shape4_toGen] at hm
      rw [Finset.prod_insert has, Finset.sum_insert has, Finset.sum_insert has, hm.1, hm.2.1,
        (hpow_sh _).1, (hpow_sh _).2, (ih (fun R hR => hne R (Finset.mem_insert_of_mem hR))).1,
        (ih (fun R hR => hne R (Finset.mem_insert_of_mem hR))).2]
      exact ⟨rfl, rfl⟩
    have hsp := hshape_prod P_div (fun R hR => (hP_irr R hR).ne_zero)
    have hbQ : (shape Q_24K).b ≤ 32160 := hQbox.1
    have hjQ : (shape Q_24K).j ≤ 13920 := hQbox.2.1
    exact ⟨by omega, by omega⟩
  -- Define `Γ_lead` directly over `P_div`!
  let Γ_lead := Γ.filter fun γ => ∃ R ∈ P_div, atJet R (extend (s γ)) = 0 ∧ topLead R (extend (s γ)) = 0
  let eOf : Row 4 → Row 2 := leadElimOf inst3
  have heOf_props (R : Row 4) (hR : R ∈ P_div) :
      eOf R ≠ 0 ∧
      5 * (eOf R).totalDegree ≤ pow24K (shape R).b (shape R).j (shape R).t * (shape R).b ∧
      20 * indexDegree (eOf R) ≤ pow24K (shape R).b (shape R).j (shape R).t * (shape R).j :=
    leadElimOf_props_24k inst3 (hP_irr R hR) (hP_pers R hR)
  let E_lead : Row 2 := ∏ R ∈ P_div, eOf R
  have hE0 : E_lead ≠ 0 := Finset.prod_ne_zero_iff.mpr fun R hR => (heOf_props R hR).1
  have hEb : E_lead.totalDegree ≤ 6432 := by
    have h5 : 5 * E_lead.totalDegree ≤ 32160 := by
      calc 5 * E_lead.totalDegree ≤ 5 * ∑ R ∈ P_div, (eOf R).totalDegree :=
            Nat.mul_le_mul_left 5 (totalDegree_finset_prod_le _ _)
        _ = ∑ R ∈ P_div, 5 * (eOf R).totalDegree := Finset.mul_sum ..
        _ ≤ ∑ R ∈ P_div, pow24K (shape R).b (shape R).j (shape R).t * (shape R).b :=
            Finset.sum_le_sum fun R hR => (heOf_props R hR).2.1
        _ ≤ 32160 := hsum_bj.1
    omega
  have hEj : indexDegree E_lead ≤ 696 := by
    have h20 : 20 * indexDegree E_lead ≤ 13920 := by
      rw [K1_13_1.indexDegree_eq]
      calc 20 * MvPolynomial.weightedTotalDegree (fun i : Fin 2 => i.val) E_lead
          ≤ 20 * ∑ R ∈ P_div, indexDegree (eOf R) := Nat.mul_le_mul_left 20 (by
              simpa only [K1_13_1.indexDegree_eq] using weightedTotalDegree_finset_prod_le _ _ _)
        _ = ∑ R ∈ P_div, 20 * indexDegree (eOf R) := Finset.mul_sum ..
        _ ≤ ∑ R ∈ P_div, pow24K (shape R).b (shape R).j (shape R).t * (shape R).j :=
            Finset.sum_le_sum fun R hR => (heOf_props R hR).2.2
        _ ≤ 13920 := hsum_bj.2
    omega
  let Γ_E := Γ_lead.filter fun γ => atJet E_lead (extend (s γ)) = 0
  let P_t2_ge4 := P_div.filter fun R => (shape R).t = 2 ∧ 8 ≤ (shape R).j ∧ 4 ≤ (shape R).b
  let P_t2_382 := P_div.filter fun R => (shape R).t = 2 ∧ 8 ≤ (shape R).j ∧ (shape R).b = 3
  let Γ_t2 (R : Row 4) := Γ_lead.filter fun γ =>
    ∃ q₀ ∈ (UniqueFactorizationMonoid.normalizedFactors (leadRow3 R)).toFinset,
      0 < q₀.degreeOf 2 ∧ atJet q₀ (extend (s γ)) = 0 ∧ atJet (MvPolynomial.pderiv 2 q₀) (extend (s γ)) ≠ 0
  have hcov : Γ_lead ⊆ Γ_E ∪ (P_t2_ge4.biUnion Γ_t2 ∪ P_t2_382.biUnion Γ_t2) := by
    intro γ hγ
    by_cases hEγ : atJet E_lead (extend (s γ)) = 0
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hγ, hEγ⟩)
    · apply Finset.mem_union_right
      obtain ⟨R, hRP, hR0, htl0⟩ := (Finset.mem_filter.mp hγ).2
      have hL0γ : atJet (leadRow3 R) (extend (s γ)) = 0 := by rw [atJet_leadRow3_eq_topLead]; exact htl0
      have heγ_ne : atJet (eOf R) (extend (s γ)) ≠ 0 := by
        intro h0; apply hEγ
        change MvPolynomial.eval (K1_13.jet (extend (s γ))) (∏ R' ∈ P_div, eOf R') = 0
        rw [map_prod]; exact Finset.prod_eq_zero hRP h0
      have hp := hP_pers R hRP
      have hRi := hP_irr R hRP
      have hLne : leadRow3 R ≠ 0 := leadRow3_ne_zero hRi.ne_zero
      by_cases h1 : (shape R).t = 1 ∧ 5 ≤ (shape R).j
      · exfalso; apply heγ_ne
        dsimp only [eOf]; unfold leadElimOf; dsimp only; rw [ite_eq_left h1]
        set r0 := (K1_13_5_1.view (r := 3) R).coeff 0
        have hr0_val : atJet r0 (extend (s γ)) = 0 := by
          have hR_eq : K1_13_5_1.view (r := 3) R = Polynomial.C (leadRow3 R) * Polynomial.X + Polynomial.C r0 := by
            apply Polynomial.ext; intro k
            have hdeg1 : (K1_13_5_1.view (r := 3) R).natDegree = 1 := by rw [K1_13_5_1.view_degree]; exact h1.1
            match k with
            | 0 => simp [r0]
            | 1 => simp [leadRow3, Polynomial.leadingCoeff, hdeg1]
            | k + 2 =>
              rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
              simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : (K1_13_5_1.view (r := 3) R).natDegree < k + 2)]
          rw [K1_13_5_1.view_eval, hR_eq, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C,
            Polynomial.map_X, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_C] at hR0
          change atJet (leadRow3 R) (extend (s γ)) * _ + atJet r0 (extend (s γ)) = 0 at hR0
          rw [hL0γ, zero_mul, zero_add] at hR0; exact hR0
        split_ifs with hr0z
        · have hR_eq : K1_13_5_1.view (r := 3) R = Polynomial.C (leadRow3 R) * Polynomial.X := by
            apply Polynomial.ext; intro k
            have hdeg1 : (K1_13_5_1.view (r := 3) R).natDegree = 1 := by rw [K1_13_5_1.view_degree]; exact h1.1
            match k with
            | 0 => simp [r0] at hr0z; simp [hr0z]
            | 1 => simp [leadRow3, Polynomial.leadingCoeff, hdeg1]
            | k + 2 =>
              rw [Polynomial.coeff_C_mul, Polynomial.coeff_X]
              simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : (K1_13_5_1.view (r := 3) R).natDegree < k + 2)]
          have hR_v_irr : Irreducible (K1_13_5_1.view (r := 3) R) :=
            (MulEquiv.irreducible_iff (K1_13_5_1.view (r := 3)).toMulEquiv).mpr hRi
          rcases hR_v_irr.isUnit_or_isUnit hR_eq with hu | hu
          · have huL : IsUnit (leadRow3 R) := Polynomial.isUnit_C.mp hu
            have h1u : IsUnit (atJet (leadRow3 R) (extend (s γ))) := huL.map (MvPolynomial.eval (K1_13.jet (extend (s γ))))
            exact absurd hL0γ h1u.ne_zero
          · exact absurd (Polynomial.natDegree_eq_zero_of_isUnit hu) (by simp)
        · have hprod_z : atJet (UniqueFactorizationMonoid.normalizedFactors (leadRow3 R)).prod (extend (s γ)) = 0 := by
            have hd := (UniqueFactorizationMonoid.prod_normalizedFactors hLne).symm.dvd
            exact zero_dvd_iff.mp (hL0γ ▸ map_dvd (MvPolynomial.eval (K1_13.jet (extend (s γ)))) hd)
          rw [atJet, map_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.mem_map] at hprod_z
          obtain ⟨q₀, hqM, hq0⟩ := hprod_z
          change atJet q₀ (extend (s γ)) = 0 at hq0
          rw [atJet, map_prod]
          refine Finset.prod_eq_zero (Multiset.mem_toFinset.mpr hqM) ?_
          split_ifs with hd0
          · have hvd0 : (K1_13_5_1.view (r := 2) q₀).natDegree = 0 := by rw [K1_13_5_1.view_degree]; exact hd0
            rw [K1_13_5_1.view_eval, Polynomial.eq_C_of_natDegree_eq_zero hvd0, Polynomial.map_C, Polynomial.eval_C] at hq0
            exact hq0
          · exact resRow3_eval (Nat.pos_of_ne_zero hd0) (extend (s γ)) hq0 hr0_val
      · by_cases h2 : (shape R).t = 2 ∧ 8 ≤ (shape R).j
        · have hγ_t2 : γ ∈ Γ_t2 R := by
            refine Finset.mem_filter.mpr ⟨hγ, ?_⟩
            have hprod_z : atJet (UniqueFactorizationMonoid.normalizedFactors (leadRow3 R)).prod (extend (s γ)) = 0 := by
              have hd := (UniqueFactorizationMonoid.prod_normalizedFactors hLne).symm.dvd
              exact zero_dvd_iff.mp (hL0γ ▸ map_dvd (MvPolynomial.eval (K1_13.jet (extend (s γ)))) hd)
            rw [atJet, map_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.mem_map] at hprod_z
            obtain ⟨q₀, hqM, hq0⟩ := hprod_z
            change atJet q₀ (extend (s γ)) = 0 at hq0
            rcases K1_13_5_1.elimination_eval q₀ (extend (s γ)) hq0 with helim | ⟨hpos, hreg⟩
            · exfalso; apply heγ_ne
              dsimp only [eOf]; unfold leadElimOf; dsimp only; rw [ite_eq_right h1, ite_eq_left h2, atJet, map_prod]
              exact Finset.prod_eq_zero (Multiset.mem_toFinset.mpr hqM) helim
            · rw [K1_13_5_1.view_degree] at hpos
              exact ⟨q₀, Multiset.mem_toFinset.mpr hqM, hpos, hq0, hreg.2⟩
          by_cases hb4 : 4 ≤ (shape R).b
          · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨R, Finset.mem_filter.mpr ⟨hRP, h2.1, h2.2, hb4⟩, hγ_t2⟩)
          · have hb3 : (shape R).b = 3 := by omega
            exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨R, Finset.mem_filter.mpr ⟨hRP, h2.1, h2.2, hb3⟩, hγ_t2⟩)
        · exfalso; apply heγ_ne
          dsimp only [eOf]; unfold leadElimOf; dsimp only; rw [ite_eq_right h1, ite_eq_right h2]
          have hLj := leadRow3_indexDegree_le R
          have hj_le1 : indexDegree (leadRow3 R) ≤ 1 := by omega
          have hd0 : (K1_13_5_1.view (r := 2) (leadRow3 R)).natDegree = 0 := by
            have hw := K1_13_5_1.view_coeff_weight (r := 2) (fun i : Fin 3 => i.val) (leadRow3 R) _ le_rfl
            rw [← K1_13_1.indexDegree_eq] at hw
            have hlast2 : (Fin.last 2 : Fin 3).val = 2 := rfl
            rw [hlast2] at hw; omega
          rw [K1_13_5_1.view_eval, Polynomial.eq_C_of_natDegree_eq_zero hd0, Polynomial.map_C, Polynomial.eval_C] at hL0γ
          exact hL0γ
  -- Bound 1: `Γ_E.card ≤ 4,800,000,000,000` (`4.8 T`) via `row2_count_77_gen` at `(6432, 696)`!
  have hΓE_le : Γ_E.card ≤ 4800000000000 := by
    have hΓE_sub : Γ_E ⊆ Γ := (Finset.filter_subset _ Γ_lead).trans (Finset.filter_subset _ Γ)
    have hE_cnt := row2_count_77_gen (B := 6432) (J := 696) (by decide) (by decide)
      (hm.mono hΓE_sub) E_lead hE0 hEb hEj (fun γ hγ => (Finset.mem_filter.mp hγ).2)
    have hnum : errors6977 * firstMixedBudget77 6432 696 + incidenceGap6977 * (6432 * 6432) ≤
        incidenceGap6977 * 4800000000000 := by decide
    exact Nat.le_of_mul_le_mul_left (hE_cnt.trans hnum) (by decide : 0 < incidenceGap6977)
  -- Per-factor bound on `Γ_t2 R` (`t = 2, 8 ≤ j ≤ 10, 3 ≤ b ≤ maxPersistentB24B j`)!
  have hR_t2_cost (R : Row 4) (hRP : R ∈ P_div) (ht2 : (shape R).t = 2) (hj8 : 8 ≤ (shape R).j) :
      (Γ_t2 R).card ≤ t2qCost ((shape R).b - 2) ((shape R).j - 6) := by
    have hp := hP_pers R hRP
    have hL0 := leadRow3_ne_zero (hP_irr R hRP).ne_zero
    have hLb := leadRow3_totalDegree_le R
    have hLj := leadRow3_indexDegree_le R
    let Qs := (UniqueFactorizationMonoid.normalizedFactors (leadRow3 R)).toFinset.filter fun q₀ => 0 < q₀.degreeOf 2
    have hsum_q : (∑ q₀ ∈ Qs, q₀.totalDegree) ≤ (shape R).b - 2 ∧
        (∑ q₀ ∈ Qs, indexDegree q₀) ≤ (shape R).j - 6 := by
      have hfs := normalizedFactors_sum_deg_row3 inst3 hL0
      have h1 : (∑ q₀ ∈ Qs, q₀.totalDegree) ≤
          ∑ q₀ ∈ (UniqueFactorizationMonoid.normalizedFactors (leadRow3 R)).toFinset, q₀.totalDegree :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      have h2 : (∑ q₀ ∈ Qs, indexDegree q₀) ≤
          ∑ q₀ ∈ (UniqueFactorizationMonoid.normalizedFactors (leadRow3 R)).toFinset, indexDegree q₀ :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      exact ⟨by omega, by omega⟩
    have hq_info (q₀ : Row 3) (hq : q₀ ∈ Qs) :
        Irreducible q₀ ∧ 0 < q₀.degreeOf 2 ∧ 1 ≤ q₀.totalDegree ∧ q₀.totalDegree ≤ (shape R).b - 2 ∧
        2 ≤ indexDegree q₀ ∧ indexDegree q₀ ≤ (shape R).j - 6 ∧
        (∀ e ∈ q₀.support, (q₀.coeff e).natDegree ≤ 538956000) := by
      have hqf := Finset.mem_filter.mp hq
      have hqi := UniqueFactorizationMonoid.irreducible_of_normalized_factor q₀ (Multiset.mem_toFinset.mp hqf.1)
      have hq_j2 : 2 ≤ indexDegree q₀ := by
        have hw := K1_13_5_1.view_coeff_weight (r := 2) (fun i : Fin 3 => i.val) q₀ _ le_rfl
        rw [← K1_13_1.indexDegree_eq, K1_13_5_1.view_degree] at hw
        have hlast2 : (Fin.last 2 : Fin 3).val = 2 := rfl
        have h2eq : (Fin.last 2 : Fin 3) = 2 := rfl
        rw [hlast2, h2eq] at hw; omega
      have hq_b1 : 1 ≤ q₀.totalDegree := (hqf.2).trans_le (q₀.degreeOf_le_totalDegree 2)
      have hq_ble : q₀.totalDegree ≤ (shape R).b - 2 :=
        (Finset.single_le_sum (f := fun q : Row 3 => q.totalDegree) (fun _ _ => Nat.zero_le _) hq).trans hsum_q.1
      have hq_jle : indexDegree q₀ ≤ (shape R).j - 6 :=
        (Finset.single_le_sum (f := fun q : Row 3 => indexDegree q) (fun _ _ => Nat.zero_le _) hq).trans hsum_q.2
      have hq_dvd : q₀ ∣ leadRow3 R :=
        (Multiset.dvd_prod (Multiset.mem_toFinset.mp hqf.1)).trans (UniqueFactorizationMonoid.prod_normalizedFactors hL0).dvd
      have hLxdeg := natDegree_coeff_view_le (hP_xdeg R hRP) (K1_13_5_1.view (r := 3) R).natDegree
      exact ⟨hqi, hqf.2, hq_b1, hq_ble, hq_j2, hq_jle, natDegree_coeff_dvd_row3 hL0 hq_dvd hLxdeg⟩
    have hbM23 : (shape R).b ≤ 23 := by
      have hM : ∀ j, 8 ≤ j → j ≤ 10 → maxPersistentB24B j ≤ 23 := by decide
      have := hM (shape R).j hj8 hp.2.2.2.1; omega
    have hcard_le : (Γ_t2 R).card ≤ ∑ q₀ ∈ Qs, t2qCost q₀.totalDegree (indexDegree q₀) := by
      have hsub : Γ_t2 R ⊆ Qs.biUnion fun q₀ =>
          Γ.filter fun γ => atJet q₀ (extend (s γ)) = 0 ∧ atJet (MvPolynomial.pderiv 2 q₀) (extend (s γ)) ≠ 0 := by
        intro γ hγ
        have hγf := Finset.mem_filter.mp hγ
        obtain ⟨q₀, hqM, hpos, hq0, hsep⟩ := hγf.2
        exact Finset.mem_biUnion.mpr ⟨q₀, Finset.mem_filter.mpr ⟨hqM, hpos⟩,
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hγf.1).1, hq0, hsep⟩⟩
      refine (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le).trans (Finset.sum_le_sum fun q₀ hq => ?_))
      have hi := hq_info q₀ hq
      exact t2_lead_reg_bound_24b (hm.mono (Finset.filter_subset _ _)) q₀ hi.1 hi.2.1
        hi.2.2.1 (by omega) hi.2.2.2.2.1 (by omega) hi.2.2.2.2.2.2
        (fun γ hγ => (Finset.mem_filter.mp hγ).2)
    have hQs_card : Qs.card ≤ 2 := by
      have h2c : 2 * Qs.card ≤ ∑ q₀ ∈ Qs, indexDegree q₀ := by
        calc 2 * Qs.card = ∑ _ ∈ Qs, 2 := by simp [mul_comm]
          _ ≤ ∑ q₀ ∈ Qs, indexDegree q₀ := Finset.sum_le_sum fun q hq => (hq_info q hq).2.2.2.2.1
      omega
    have hcost_le : (∑ q₀ ∈ Qs, t2qCost q₀.totalDegree (indexDegree q₀)) ≤
        t2qCost ((shape R).b - 2) ((shape R).j - 6) := by
      match hQc : Qs.card with
      | 0 => rw [Finset.card_eq_zero.mp hQc, Finset.sum_empty]; exact Nat.zero_le _
      | 1 =>
        obtain ⟨q₀, hqeq⟩ := Finset.card_eq_one.mp hQc
        rw [hqeq, Finset.sum_singleton]
        have hi := hq_info q₀ (hqeq ▸ Finset.mem_singleton_self q₀)
        exact (t2qCost_mono_b21 hi.2.2.1 hi.2.2.2.1 (by omega) hi.2.2.2.2.1 (by omega)).trans
          (t2qCost_mono_j21 (by omega) (by omega) hi.2.2.2.2.1 hi.2.2.2.2.2.1 (by omega))
      | 2 =>
        obtain ⟨q₁, q₂, hne, hqeq⟩ := Finset.card_eq_two.mp hQc
        rw [hqeq, Finset.sum_pair hne]
        have h1 := hq_info q₁ (hqeq ▸ Finset.mem_insert_self _ _)
        have h2 := hq_info q₂ (hqeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        have hsum_j2 : indexDegree q₁ + indexDegree q₂ ≤ (shape R).j - 6 := by
          simpa only [hqeq, Finset.sum_pair hne] using hsum_q.2
        have hsum_b2 : q₁.totalDegree + q₂.totalDegree ≤ (shape R).b - 2 := by
          simpa only [hqeq, Finset.sum_pair hne] using hsum_q.1
        have hj1 : indexDegree q₁ = 2 := by omega
        have hj2 : indexDegree q₂ = 2 := by omega
        have hjR10 : (shape R).j - 6 = 4 := by omega
        rw [hj1, hj2, hjR10]
        exact (t2qCost_superadd21 h1.2.2.1 h2.2.2.1 (by omega)).trans
          (t2qCost_mono_b21 (by omega) hsum_b2 (by omega) (by decide) le_rfl)
      | k + 3 => omega
    exact hcard_le.trans hcost_le
  -- Bound 2: `P_t2_ge4.card ≤ 1` ⇒ `(P_t2_ge4.biUnion Γ_t2).card ≤ 12.6 T`!
  have hge4_card : P_t2_ge4.card ≤ 1 := by
    refine card_row4_t2_ge4_le_one d U hsum_d hd_le hU_dim hU_supp hU_clear P_t2_ge4
      (fun R hR => hP_irr R (Finset.filter_subset _ _ hR))
      (fun R₁ h1 R₂ h2 hne => hP_pw R₁ R₂ (Finset.filter_subset _ _ h1) (Finset.filter_subset _ _ h2) hne)
      (fun R hR => let hf := (Finset.mem_filter.mp hR).2; ⟨hf.2.2, hf.2.1, by omega⟩)
      (fun R hR r hr P hP => ?_)
    have hRf := Finset.mem_filter.mp hR
    have hnd : needL77 (shape R).b (shape R).j (shape R).t = 67 := by
      unfold needL77; rw [ite_eq_left hRf.2]
    have h1 := hP_dvdU R hRf.1 r hr P hP
    rw [hnd] at h1
    exact (pow_dvd_pow _ (by omega : r - 68 ≤ r - 67)).trans h1
  have hΓge4_le : (P_t2_ge4.biUnion Γ_t2).card ≤ 12600000000000 := by
    calc (P_t2_ge4.biUnion Γ_t2).card ≤ ∑ R ∈ P_t2_ge4, (Γ_t2 R).card := Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ P_t2_ge4, 12600000000000 := by
          refine Finset.sum_le_sum fun R hR => ?_
          have hRf := Finset.mem_filter.mp hR
          have hp := hP_pers R hRf.1
          exact (hR_t2_cost R hRf.1 hRf.2.1 hRf.2.2.1).trans
            (t2qCost_top_le hRf.2.2.1 hp.2.2.2.1 (by omega) hp.2.2.2.2.1)
      _ = P_t2_ge4.card * 12600000000000 := by simp
      _ ≤ 1 * 12600000000000 := Nat.mul_le_mul_right _ hge4_card
      _ = 12600000000000 := one_mul _
  -- Bound 3: `P_t2_382.card ≤ 2` ⇒ `(P_t2_382.biUnion Γ_t2).card ≤ 2.6 T`!
  have h382_card : P_t2_382.card ≤ 2 := by
    refine card_row4_p382_le_two d U hsum_d hd_le hU_dim hU_supp hU_clear P_t2_382
      (fun R hR => hP_irr R (Finset.filter_subset _ _ hR))
      (fun R₁ h1 R₂ h2 hne => hP_pw R₁ R₂ (Finset.filter_subset _ _ h1) (Finset.filter_subset _ _ h2) hne)
      (fun R hR => let hf := (Finset.mem_filter.mp hR).2; ⟨by omega, hf.2.1, by omega⟩)
      (fun R hR r hr P hP => ?_)
    have hRf := Finset.mem_filter.mp hR
    have hp := hP_pers R hRf.1
    have hj8eq : (shape R).j = 8 := by omega
    have hnd : needL77 (shape R).b (shape R).j (shape R).t = 159 := by
      unfold needL77
      rw [ite_eq_right (by omega), ite_eq_left ⟨hRf.2.2.2, hj8eq, hRf.2.1⟩]
    have h1 := hP_dvdU R hRf.1 r hr P hP
    rw [hnd] at h1
    exact (pow_dvd_pow _ (by omega : r - 160 ≤ r - 159)).trans h1
  have hΓ382_le : (P_t2_382.biUnion Γ_t2).card ≤ 2600000000000 := by
    calc (P_t2_382.biUnion Γ_t2).card ≤ ∑ R ∈ P_t2_382, (Γ_t2 R).card := Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ P_t2_382, t2qCost 1 2 := by
          refine Finset.sum_le_sum fun R hR => ?_
          have hRf := Finset.mem_filter.mp hR
          have hp := hP_pers R hRf.1
          have hj8eq : (shape R).j = 8 := by omega
          have h1 := hR_t2_cost R hRf.1 hRf.2.1 hRf.2.2.1
          rwa [hRf.2.2.2, hj8eq] at h1
      _ = P_t2_382.card * t2qCost 1 2 := by simp
      _ ≤ 2 * t2qCost 1 2 := Nat.mul_le_mul_right _ h382_card
      _ ≤ 2600000000000 := t2qCost_p382_pair
  -- Assemble final `Γ_lead.card ≤ 4.8T + 12.6T + 2.6T = 20.0T`!
  refine ⟨Γ_lead, Finset.filter_subset _ _, ?_, ?_⟩
  · have h1 := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
    have h2 := Finset.card_union_le (P_t2_ge4.biUnion Γ_t2) (P_t2_382.biUnion Γ_t2)
    omega
  · intro R_row hR_irr hR_pers hR_dvdU
    have hpR : 1 ≤ (shape R_row).t ∧ (shape R_row).t ≤ 3 ∧ 3 * (shape R_row).t ≤ (shape R_row).j ∧
        (shape R_row).j ≤ 10 ∧ (shape R_row).b ≤ maxPersistentB24B (shape R_row).j := by
      unfold isPers24BShape2b at hR_pers
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hR_pers
      exact ⟨hR_pers.1.1.1.1, hR_pers.1.1.1.2, hR_pers.1.1.2, hR_pers.1.2, hR_pers.2⟩
    have hR_pow_Q : R_row ^ pow24K (shape R_row).b (shape R_row).j (shape R_row).t ∣ Q_24K := by
      have h1 := hR_dvdU r₀ (Finset.mem_Icc.mpr ⟨by omega, hr₀_le⟩) (toGen Q_24K) hQmem
      have hle : pow24K (shape R_row).b (shape R_row).j (shape R_row).t ≤
          r₀ - needL77 (shape R_row).b (shape R_row).j (shape R_row).t := by
        rw [pow24K_eq]; omega
      exact pow_dvd_row4_of_toGen_pow_dvd hR_irr hpR.1 ((pow_dvd_pow _ hle).trans h1)
    have h76 : 76 ≤ pow24K (shape R_row).b (shape R_row).j (shape R_row).t := by
      unfold pow24K needL24K; split_ifs <;> omega
    have htw := trueWeight_of_pow76_24k hQ0 ((pow_dvd_pow R_row h76).trans hR_pow_Q) hQxdeg (by
      have hM : ∀ j, j ≤ 10 → maxPersistentB24B j ≤ 38 := by decide
      exact hpR.2.2.2.2.trans (hM _ hpR.2.2.2.1))
    refine ⟨htw.1, htw.2, fun γ hγ hR0 => ⟨hR0, fun htl0 => ?_⟩⟩
    have hγm := Finset.mem_sdiff.mp hγ
    apply hγm.2
    refine Finset.mem_filter.mpr ⟨hγm.1, ?_⟩
    have hR_dvd_Q : R_row ∣ Q_24K := (dvd_pow_self R_row (by omega)).trans ((pow_dvd_pow R_row h76).trans hR_pow_Q)
    obtain ⟨R, hRM, hR_assoc⟩ := UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hQ0 hR_irr hR_dvd_Q
    have hsh_eq : shape R = shape R_row := by
      obtain ⟨u, hu⟩ := hR_assoc
      have hu0 : (u : Row 4) ≠ 0 := u.ne_zero
      have h1 := Koala6978.Jet4.Subcase2bCore.shape4_mul_eq (k := GenericField)
        (fun h0 => hR_irr.ne_zero (toGen_injective (h0.trans (map_zero _).symm)))
        (fun h0 => hu0 (toGen_injective (h0.trans (map_zero _).symm)))
      have hu_sh : shape4 (toGen (u : Row 4)) = ⟨0, 0, 0⟩ := by
        have hinv := Koala6978.Jet4.Subcase2bCore.shape4_mul_eq (k := GenericField)
          (fun h0 => hu0 (toGen_injective (h0.trans (map_zero _).symm)))
          (fun h0 => u⁻¹.ne_zero (toGen_injective (h0.trans (map_zero _).symm)))
        have h1u : (u : Row 4) * (u⁻¹ : (Row 4)ˣ) = 1 := Units.mul_inv u
        rw [← map_mul, h1u, map_one] at hinv
        have h1sh : shape4 (1 : GenJets) = ⟨0, 0, 0⟩ := by
          simp only [shape4, MvPolynomial.totalDegree_one, MvPolynomial.degreeOf_one, weightedTotalDegree_one_zero]
        rw [h1sh] at hinv
        rcases ha : shape4 (toGen (u : Row 4)) with ⟨ub, uj, ut⟩
        rw [ha] at hinv; dsimp only at hinv
        have hb0 : ub = 0 := by omega
        have hj0 : uj = 0 := by omega
        have ht0 : ut = 0 := by omega
        subst hb0 hj0 ht0; rfl
      rw [← map_mul, hu, shape4_toGen, shape4_toGen, hu_sh] at h1
      rcases ha : shape R with ⟨rb, rj, rt⟩
      rcases hb : shape R_row with ⟨r2b, r2j, r2t⟩
      rw [ha, hb] at h1; dsimp only at h1
      have : rb = r2b := by omega
      have : rj = r2j := by omega
      have : rt = r2t := by omega
      subst_vars; rfl
    have hRP : R ∈ P_div := by
      refine Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hRM, hsh_eq ▸ hR_pers, fun r hr P hP => ?_⟩
      rw [hsh_eq]
      exact (pow_dvd_pow_of_dvd (map_dvd toGen hR_assoc.symm.dvd) _).trans (hR_dvdU r hr P hP)
    refine ⟨R, hRP, ?_, ?_⟩
    · exact zero_dvd_iff.mp (hR0 ▸ map_dvd (MvPolynomial.eval (K1_13.jet (extend (s γ)))) hR_assoc.dvd)
    · exact (topLead_eq_zero_of_associated hR_assoc (extend (s γ))).mp htl0

end
end Koala6978.Jet4.Subcase2b77AncLead
