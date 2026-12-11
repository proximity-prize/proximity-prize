import ProximityPrize.SubmissionLower.Jet4_Subcase2bAncLead
import ProximityPrize.SubmissionLower.Jet4_Subcase2bBank230
import ProximityPrize.SubmissionLower.Jet4_Subcase2bBudgetsR3_76
import ProximityPrize.SubmissionLower.Jet4_Subcase2bSingRung

set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 600000
set_option maxRecDepth 25000

/-!
# Ancillary Algebraic Bridges, `BadPairs`, `G_230` Pure-BVP, & `Row 3` Handlers (`Jet4_Subcase2bAncAux`)

Module Group 4 helper for `Jet4_Subcase2bAncillary`:
1. `isKeptSurface_of_geoKept_of_box`: universal bridge `IsGeoKeptSurface B ZP → IsKeptSurface B ZP`
   (modulo `IsKeptFactor B`) for any bank with `B.box.b ^ 2 < K1.p` via `hasseDeriv (single i k)` Leibniz.
2. `exists_geom_comb_avoid_row4` & `badPairs_of_Q230`: `Geom`-linear `Q_230_univ` avoiding any finite
   list of non-`G_230` factors, `partialFlow` lift to `t = 1` preserving `TrueWeightLE` and `totalDegree`,
   and `BadPairs` with `(GlobalDim2Cont Γ s BadPairs).card ≤ 2,000,000,000,000` (`0.025 T ≤ 2.000 T`).
3. `g230_nonpers_not_kept_8k60`, `g230_pers_case2_bound_77` (`≤ 423B * W17`),
   `g230_pers_case3a_bound_77` (`≤ 861B * W17`), `g230_pers_case3b_bound_77` (`≤ 2134B * W17`),
   and `w17_extract_24K22_with_shift100` (`∑ W17(fs) + ∑ W17(K_100) ≤ 600`).
4. `row2_factor_bound_77` & `row3_factor_bvp_bound_77`: handlers for `t = 0` factors across all rungs.
-/

namespace Koala6978.Jet4.Subcase2bAncAux

noncomputable section

open Finset MvPolynomial Polynomial
open K1 (I K)
open K1_13 (Geom Row Shape shape InBox extend atJet OrderAt indexDegree)
open K1_13_2_2 (JetExp gradeWeight oldWeight)
open K1_13_6 (GenericField GeoField GeoJets toGeneric separant partialFlow flowNumerator Invariant
  intersectionIdeal divisorIdeal cycleLength markIdeal)
open K1_13_7_2 (liftLower lowerFlow)
open Koala6978.Jet4.AlgGeo (hasseDeriv multiOrder VanishesTo)
open Koala6978.Jet4.Descent (Messages6977 bankDegree6977 errors6977 incidenceGap6977)
open Koala6978.Jet4.Case2C (BJHCap Chamber3 maxPersistentB bjhLiftedCap)
open Koala6978.Jet4.Subcase2bCore (shape4 shape4_mul_eq linWeight MemSymbolicPower
  r7_symbolic_power_weight_bound_K1p)
open Koala6978.Jet4.Subcase2bSound (shape4_three_t_le_j shape4_j_le_two_b_add_t)
open Koala6978.Jet4.Subcase2b (GenJets genToGeo toGen toGen_injective
  shape4_toGen height_comap_genToGeo_eq clearDenom_irred_genToRow4 isPersPR714Shape2b
  orderAtPrimeGen orderAtPrimeGen_zero_of_not_mem orderAtPrimeGen_ge_of_mem_symPow
  orderAtPrimeGen_mul orderAtPrimeGen_pderiv_ge)
open Koala6978.Jet4.Subcase2bRoute (mem_symPow_comap_of_vanishesTo exists_pow_mul_not_dvd_row4)
open Koala6978.Jet4.Subcase2bRow4 (Bank4Data IsKeptFactor IsKeptSurface GenBankRow77
  row2_count_77_gen firstMixedBudget77 cycleLength_comap_map_lt_p genToGeo_toGen)
open Koala6978.Jet4.Subcase2bBoxUb (box4Finset g230MaxB)
open Koala6978.Jet4.Subcase2bCase2a (orderAt_add_row orderAt_C_mul_row orderAt_finset_sum_row)
open Koala6978.Jet4.Subcase2bCase2aCut (IsGeoKeptSurface)
open Koala6978.Jet4.Subcase2b5D (GlobalDim2Cont globalDim2Cont_card_le bkk_4cut_gen_5D_bvp_cov)
open Koala6978.Jet4.Subcase2bSing (shape_separant_le pure_sing_bound_77 finrank_sub_le_box4_rect
  exists_bank_cut_Weff exists_bank_cut_of_not_kept not_orderAt_two_of_separant_ne_zero
  toGen_irreducible_of_irred)
open Koala6978.Jet4.Subcase2bBudgets (cdivNat bvpTerm bjhMixFast pureSingCost
  mainSharedCostBvp checkBankWeff w17RectLb w17RectCandJ WMAX_24K22_RECT)
open Koala6978.Jet4.Subcase2bSingRung (w17_rect_kill_sound box4Finset_subset_jetColumns24000
  exists_surface_cut_of_pair rung_bvp_core_77
  w17_div_lower_bound not_isGeoKeptSurface_cut_rung)
open Koala6978.Jet4.Subcase2bAncLeadDefs (isPers24BShape2b)
open Koala6978.Jet4.Subcase2bAncLead (natDegree_pow_dvd_row4 dvd_row4_of_toGen_dvd)
open Koala6978.Jet4.Subcase2bAncAuxDefs (pr0_kill_t4 pr0_kill_j11 pr0_kill_j3 pr0_kill_j4
  pr0_kill_j5 pr0_kill_j6 pr0_kill_j7 pr0_kill_j8 pr0_kill_j9 pr0_kill_j10
  w17L24K22With150 w17Kill24K22With150Block checkW17Kill24K22With150 checkW17Kill24K22With150_ok
  g230PureBvpCost g230PureBvp_2a_tile g230PureBvp_2b_tile g230PureBvp_3a_tile
  g230PureBvp_3b_tile g230PureBvp_3c_tile)
open scoped BigOperators Classical

/-! ### Section 1: Universal `IsGeoKeptSurface B ZP → IsKeptSurface B ZP` Bridge -/

private theorem orderAt_one_of_atJet_zero {P : Row 4} {S : Polynomial Geom} (h0 : atJet P S = 0) :
    OrderAt P S 1 := by
  intro m hm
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

private theorem one_le_affineDegree_of_dim_two (P : K1_13_6_3.JetIdeal) (hP : P ≠ ⊤)
    (hdim : K1_13_6_3.dimension P = 2) : (1 : ℚ) ≤ MvPolynomial.affineDegree P :=
  K1_13_6_3_6.degree_at_least_one P hP hdim

private theorem not_dvd_separant_of_irred_aux {F : Row 4} (hF : Irreducible F)
    (ht1 : 1 ≤ (shape F).t) (ht_lt : (shape F).t < K1.p) : ¬ F ∣ separant F := by
  have hsep_ne : separant F ≠ 0 := Koala6978.Jet4.Subcase2bSing.separant_ne_zero_of_t_pos ht1 ht_lt
  intro hdvd; obtain ⟨R, hR⟩ := hdvd
  have hR0 : R ≠ 0 := fun h0 => hsep_ne (by rw [hR, h0, mul_zero])
  have hdeg := MvPolynomial.degreeOf_mul_eq (n := (3 : Fin 4)) hF.ne_zero hR0
  rw [← hR] at hdeg
  have h1 := (shape_separant_le (⟨le_rfl, le_rfl, le_rfl⟩ : InBox (shape F) (shape F))).2.2
  dsimp only [shape] at h1 hdeg ht1 ⊢; omega

private theorem finset_sum_biUnion_le_nat {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : α → Finset β) (f : β → ℕ) :
    (∑ x ∈ s.biUnion t, f x) ≤ ∑ a ∈ s, ∑ x ∈ t a, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact (Koala6978.Jet4.Subcase2b.finset_sum_union_le_nat _ _ _).trans (Nat.add_le_add_left ih _)

private theorem orderAt_mono_aux {P : Row 4} {S : Polynomial Geom} {a b : ℕ}
    (h : OrderAt P S b) (hab : a ≤ b) : OrderAt P S a :=
  fun m hm => hab.trans (h m hm)

private theorem hasseDeriv_single_one {n : ℕ} {R : Type*} [CommRing R]
    (i : Fin n) (f : MvPolynomial (Fin n) R) :
    hasseDeriv (Finsupp.single i 1) f = MvPolynomial.pderiv i f := by
  ext m
  rw [Koala6978.Jet4.AlgGeo.coeff_hasseDeriv, MvPolynomial.coeff_pderiv]
  have hprod : (∏ j : Fin n, (m j + (Finsupp.single i 1) j).choose ((Finsupp.single i 1) j)) =
      m i + 1 := by
    rw [Finset.prod_eq_single i]
    · simp only [Finsupp.single_eq_same, Nat.choose_one_right]
    · intro j _ hji; simp [Finsupp.single_eq_of_ne hji]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  rw [hprod, Nat.cast_add, Nat.cast_one, mul_comm]

/-- Key algebraic identity: `D^{k e_i}(f^k) - (∂_i f)^k ∈ Ideal.span {f}` for all `k`. -/
private theorem hasseDeriv_single_pow_sub_pderiv_pow {n : ℕ} {R : Type*} [CommRing R]
    (i : Fin n) (f : MvPolynomial (Fin n) R) :
    ∀ k : ℕ, hasseDeriv (Finsupp.single i k) (f ^ k) - (MvPolynomial.pderiv i f) ^ k ∈
      Ideal.span ({f} : Set (MvPolynomial (Fin n) R)) := by
  intro k
  induction k with
  | zero =>
    simp only [Finsupp.single_zero, pow_zero, Koala6978.Jet4.AlgGeo.hasseDeriv_zero, sub_self]
    exact Ideal.zero_mem _
  | succ k ih =>
    rw [pow_succ', Koala6978.Jet4.AlgGeo.hasseDeriv_leibniz]
    let I : Ideal (MvPolynomial (Fin n) R) := Ideal.span ({f} : Set (MvPolynomial (Fin n) R))
    have hfI : f ∈ I := Ideal.subset_span (Set.mem_singleton f)
    have hvan_f : VanishesTo I f 1 := fun α hα => by
      have hα0 : α = 0 := by
        ext j; by_contra hj
        have h1 : 1 ≤ α.sum (fun _ c => c) := by
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
          exact (Nat.pos_of_ne_zero hj).trans_le
            (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
        omega
      subst hα0; rwa [Koala6978.Jet4.AlgGeo.hasseDeriv_zero]
    have hvan_fk : VanishesTo I (f ^ k) k := by
      simpa only [mul_one] using Koala6978.Jet4.AlgGeo.vanishesTo_pow hvan_f k
    let p1 : (Fin n →₀ ℕ) × (Fin n →₀ ℕ) := (Finsupp.single i 1, Finsupp.single i k)
    have hp1_mem : p1 ∈ Finset.antidiagonal (Finsupp.single i (k + 1)) := by
      rw [Finset.mem_antidiagonal]
      dsimp only [p1]; rw [← Finsupp.single_add, Nat.add_comm]
    have hsplit : (∑ xy ∈ Finset.antidiagonal (Finsupp.single i (k + 1)),
        hasseDeriv xy.1 f * hasseDeriv xy.2 (f ^ k)) -
        hasseDeriv p1.1 f * hasseDeriv p1.2 (f ^ k) ∈ I := by
      rw [← Finset.sum_erase_eq_sub hp1_mem]
      refine I.sum_mem fun xy hxy => ?_
      have hmem := Finset.mem_erase.mp hxy
      have hadd := Finset.mem_antidiagonal.mp hmem.2
      by_cases h10 : xy.1 = 0
      · rw [h10, Koala6978.Jet4.AlgGeo.hasseDeriv_zero]
        exact I.mul_mem_right _ hfI
      · have hord_sum : multiOrder xy.1 + multiOrder xy.2 = k + 1 := by
          rw [← Koala6978.Jet4.AlgGeo.multiOrder_add, hadd]
          change (Finsupp.single i (k + 1)).sum (fun _ c => c) = k + 1
          rw [Finsupp.sum_single_index rfl]
        have hord1_ge1 : 1 ≤ multiOrder xy.1 := by
          by_contra hlt; push Not at hlt
          apply h10; ext j
          have hj : xy.1 j ≤ multiOrder xy.1 := by
            change xy.1 j ≤ xy.1.sum (fun _ c => c)
            rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
            exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
          change xy.1 j = 0; omega
        have hord1_ne1 : multiOrder xy.1 ≠ 1 := by
          intro h1
          apply hmem.1
          have hxy1_eq : xy.1 = Finsupp.single i 1 := by
            ext j
            by_cases hji : j = i
            · subst hji
              have hother : ∀ j' ≠ j, xy.1 j' = 0 := fun j' hj' => by
                have hle : xy.1 j' + xy.2 j' = (Finsupp.single j (k + 1)) j' := by
                  rw [← Finsupp.add_apply, hadd]
                rw [Finsupp.single_eq_of_ne hj'] at hle; omega
              have hsum1 : xy.1 j = multiOrder xy.1 := by
                change xy.1 j = xy.1.sum (fun _ c => c)
                rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finset.sum_eq_single j]
                · intro j' _ hj'; exact hother j' hj'
                · intro h; exact (h (Finset.mem_univ j)).elim
              rw [Finsupp.single_eq_same]; omega
            · have hle : xy.1 j + xy.2 j = (Finsupp.single i (k + 1)) j := by
                rw [← Finsupp.add_apply, hadd]
              rw [Finsupp.single_eq_of_ne hji] at hle; rw [Finsupp.single_eq_of_ne hji]; omega
          have hxy2_eq : xy.2 = Finsupp.single i k := by
            ext j
            have hle : xy.1 j + xy.2 j = (Finsupp.single i (k + 1)) j := by
              rw [← Finsupp.add_apply, hadd]
            rw [hxy1_eq] at hle
            by_cases hji : j = i
            · subst hji; simp only [Finsupp.single_eq_same] at hle ⊢; omega
            · simp only [Finsupp.single_eq_of_ne hji] at hle ⊢; omega
          exact Prod.ext hxy1_eq hxy2_eq
        have hord2_lt : xy.2.sum (fun _ c => c) < k := by
          change multiOrder xy.2 < k; omega
        exact I.mul_mem_left _ (hvan_fk xy.2 hord2_lt)
    have hterm : hasseDeriv p1.1 f * hasseDeriv p1.2 (f ^ k) - (MvPolynomial.pderiv i f) ^ (k + 1) ∈ I := by
      dsimp only [p1]
      rw [hasseDeriv_single_one, pow_succ', ← mul_sub]
      exact I.mul_mem_left _ ih
    have heq : (∑ xy ∈ Finset.antidiagonal (Finsupp.single i (k + 1)),
        hasseDeriv xy.1 f * hasseDeriv xy.2 (f ^ k)) - (MvPolynomial.pderiv i f) ^ (k + 1) =
        ((∑ xy ∈ Finset.antidiagonal (Finsupp.single i (k + 1)),
          hasseDeriv xy.1 f * hasseDeriv xy.2 (f ^ k)) - hasseDeriv p1.1 f * hasseDeriv p1.2 (f ^ k)) +
        (hasseDeriv p1.1 f * hasseDeriv p1.2 (f ^ k) - (MvPolynomial.pderiv i f) ^ (k + 1)) := by ring
    rw [heq]; exact I.add_mem hsplit hterm

/-- If `ZP` is prime, `f ∈ ZP`, `g ∉ ZP`, and `VanishesTo ZP (f^k * g) (k + 1)`,
    then `pderiv i f ∈ ZP` for every coordinate `i`. -/
private theorem pderiv_mem_of_vanishesTo_pow_mul {n : ℕ} {R : Type*} [CommRing R]
    {ZP : Ideal (MvPolynomial (Fin n) R)} (hZp : ZP.IsPrime)
    {f g : MvPolynomial (Fin n) R} {k : ℕ}
    (hfZ : f ∈ ZP) (hgZ : g ∉ ZP) (hvan : VanishesTo ZP (f ^ k * g) (k + 1)) :
    ∀ i : Fin n, MvPolynomial.pderiv i f ∈ ZP := by
  intro i
  have hmem := hvan (Finsupp.single i k) (by rw [Finsupp.sum_single_index rfl]; omega)
  rw [Koala6978.Jet4.AlgGeo.hasseDeriv_leibniz] at hmem
  have hf_van : VanishesTo ZP f 1 := fun α hα => by
    have hα0 : α = 0 := by
      ext j; by_contra hj
      have h1 : 1 ≤ α.sum (fun _ c => c) := by
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
        exact (Nat.pos_of_ne_zero hj).trans_le
          (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
      omega
    subst hα0; rwa [Koala6978.Jet4.AlgGeo.hasseDeriv_zero]
  have hfk_van : VanishesTo ZP (f ^ k) k := by
    simpa only [mul_one] using Koala6978.Jet4.AlgGeo.vanishesTo_pow hf_van k
  let p0 : (Fin n →₀ ℕ) × (Fin n →₀ ℕ) := (Finsupp.single i k, 0)
  have hp0_mem : p0 ∈ Finset.antidiagonal (Finsupp.single i k) := by
    rw [Finset.mem_antidiagonal]; simp [p0]
  have hrest : (∑ xy ∈ (Finset.antidiagonal (Finsupp.single i k)).erase p0,
      hasseDeriv xy.1 (f ^ k) * hasseDeriv xy.2 g) ∈ ZP := by
    refine ZP.sum_mem fun xy hxy => ?_
    have hmem' := Finset.mem_erase.mp hxy
    have hadd := Finset.mem_antidiagonal.mp hmem'.2
    have hord_sum : multiOrder xy.1 + multiOrder xy.2 = k := by
      rw [← Koala6978.Jet4.AlgGeo.multiOrder_add, hadd]
      change (Finsupp.single i k).sum (fun _ c => c) = k
      rw [Finsupp.sum_single_index rfl]
    have h2ne : xy.2 ≠ 0 := fun h20 => hmem'.1 (Prod.ext (by simpa [h20] using hadd) h20)
    have hord2_ge1 : 1 ≤ multiOrder xy.2 := by
      by_contra hlt; push Not at hlt
      apply h2ne; ext j
      have hj : xy.2 j ≤ multiOrder xy.2 := by
        change xy.2 j ≤ xy.2.sum (fun _ c => c)
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
        exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      change xy.2 j = 0; omega
    have hord1_lt : xy.1.sum (fun _ c => c) < k := by change multiOrder xy.1 < k; omega
    exact ZP.mul_mem_right _ (hfk_van xy.1 hord1_lt)
  have hmain : hasseDeriv (Finsupp.single i k) (f ^ k) * g ∈ ZP := by
    have hsum_eq := Finset.add_sum_erase _ (fun xy => hasseDeriv xy.1 (f ^ k) * hasseDeriv xy.2 g) hp0_mem
    have hsub := ZP.sub_mem hmem hrest
    rw [← hsum_eq, add_sub_cancel_right] at hsub
    simpa only [p0, Koala6978.Jet4.AlgGeo.hasseDeriv_zero] using hsub
  have hsub_span : hasseDeriv (Finsupp.single i k) (f ^ k) - (MvPolynomial.pderiv i f) ^ k ∈ ZP :=
    (Ideal.span_singleton_le_iff_mem ZP).mpr hfZ (hasseDeriv_single_pow_sub_pderiv_pow i f k)
  have hpow_g : (MvPolynomial.pderiv i f) ^ k * g ∈ ZP := by
    have h1 := ZP.sub_mem hmain (ZP.mul_mem_right g hsub_span)
    have heq : hasseDeriv (Finsupp.single i k) (f ^ k) * g -
        (hasseDeriv (Finsupp.single i k) (f ^ k) - (MvPolynomial.pderiv i f) ^ k) * g =
        (MvPolynomial.pderiv i f) ^ k * g := by ring
    rwa [heq] at h1
  exact hZp.mem_of_pow_mem k ((hZp.mem_or_mem hpow_g).resolve_right hgZ)

/-- Generalization of `cutCycle_bounds_77`'s cycle length bound to ANY `F, Q : Row 4` with
    `Irreducible F`, `Irreducible (toGen F)` (allowing `(shape F).t = 0`!), and `¬ F ∣ Q`! -/
theorem cutCycle_length_le_of_irred_toGen {F Q : Row 4}
    (hF : Irreducible F) (hF_gen : Irreducible (toGen F)) (hndvd : ¬ F ∣ Q)
    {W : Ideal GeoJets} (hWm : (intersectionIdeal F Q).IsMinimalPrime W) :
    W.height = 2 ∧ cycleLength (intersectionIdeal F Q) W hWm.isPrime ≤ ((shape F).b * (shape Q).b : ℕ) := by
  classical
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
  refine ⟨hWht, ?_⟩
  let J := intersectionIdeal F Q
  let FI : Ideal GeoJets := Ideal.span {toGeneric F}
  have heq : J = FI ⊔ Ideal.span {toGeneric Q} := by
    simp only [J, intersectionIdeal, FI, ← Ideal.span_union, Set.singleton_union]
  have hFb_pos : 0 < (shape F).b := by
    by_contra h0; push Not at h0
    have hb0 : (toGen F).totalDegree = 0 := by
      change (shape4 (toGen F)).b = 0; rw [shape4_toGen]; omega
    have hconst : toGen F = MvPolynomial.C ((toGen F).coeff 0) :=
      MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hb0
    have hc0 : (toGen F).coeff 0 ≠ 0 := fun h => hF_gen.ne_zero (by rw [hconst, h, map_zero])
    exact hF_gen.not_isUnit (by rw [hconst]; exact (isUnit_iff_ne_zero.mpr hc0).map MvPolynomial.C)
  have hFI : FI ≠ ⊤ := by
    intro ht
    have hg : IsUnit (toGeneric F) := Ideal.span_singleton_eq_top.mp ht
    have hdeg := (MvPolynomial.isUnit_iff_totalDegree_of_isReduced.mp hg).2
    rw [K1_13_6_3_6.totalDegree_toGeneric] at hdeg
    exact absurd hdeg (by change (shape F).b ≠ 0; omega)
  have hdeg := MvPolynomial.natDegree_affineHilbertPolynomial_span_singleton_add_one
    (K1_13_6_3_6.toGeneric_ne_zero hF.ne_zero) hFI
  rw [Nat.card_fin] at hdeg
  have hthree : (MvPolynomial.affineHilbertPolynomial FI).natDegree = 3 := by
    have : (MvPolynomial.affineHilbertPolynomial FI).natDegree + 1 = 4 := hdeg
    omega
  have hcoeff : 6 * (MvPolynomial.affineHilbertPolynomial FI).leadingCoeff = (shape F).b := by
    have hd := MvPolynomial.affineDegree_span_singleton (K1_13_6_3_6.toGeneric_ne_zero hF.ne_zero)
    rw [MvPolynomial.affineDegree, hthree, K1_13_6_3_6.totalDegree_toGeneric] at hd
    norm_num at hd; exact hd
  have hc := MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_le_and_coeff_le
    (P0_9_6_2_3.geometric_regular hF hndvd) (K1_13_6_3_6.totalDegree_toGeneric Q).le
  have hc1 : (MvPolynomial.affineHilbertPolynomial J).natDegree ≤ 2 := by
    have h := hc.1; rw [← heq, hthree] at h; omega
  have hJdim : K1_13_6_3.dimension J ≤ 2 := hc1
  have hJcoeff : 2 * (MvPolynomial.affineHilbertPolynomial J).coeff 2 ≤
      ((shape F).b : ℚ) * ((shape Q).b : ℚ) := by
    have h2 := hc.2
    rw [← heq, hthree] at h2
    norm_num at h2
    change 2 * (MvPolynomial.affineHilbertPolynomial J).coeff 2 ≤ (F.totalDegree : ℚ) * (Q.totalDegree : ℚ)
    change 6 * (MvPolynomial.affineHilbertPolynomial (Ideal.span {toGeneric F})).leadingCoeff = (F.totalDegree : ℚ) at hcoeff
    nlinarith only [h2, congrArg (fun x : ℚ => x * (Q.totalDegree : ℚ)) hcoeff]
  obtain ⟨hfin, hcb⟩ := P0_9_6_3.coefficient_budget J hJdim
  have hWdim : K1_13_6_3.dimension W = 2 :=
    Koala6978.Jet4.Descent.surface_dimension_77 hF hndvd hWm
  have hW_mem : W ∈ J.minimalPrimesFinset := Ideal.mem_minimalPrimesFinset.mpr hWm
  have hfinW : cycleLength J W hWm.isPrime ≠ ⊤ := hfin W hWm
  have hcw_le : (K1_13_6_3.cycleWeight J W : ℚ) ≤ ((shape F).b * (shape Q).b : ℕ) := by
    have hdeg1 : (1 : ℚ) ≤ MvPolynomial.affineDegree W :=
      one_le_affineDegree_of_dim_two W hWm.isPrime.ne_top hWdim
    have hterm_le : (K1_13_6_3.cycleWeight J W : ℚ) * (MvPolynomial.affineHilbertPolynomial W).coeff 2 ≤
        ∑ P ∈ J.minimalPrimesFinset, (K1_13_6_3.cycleWeight J P : ℚ) * (MvPolynomial.affineHilbertPolynomial P).coeff 2 := by
      refine Finset.single_le_sum (f := fun P => (K1_13_6_3.cycleWeight J P : ℚ) * (MvPolynomial.affineHilbertPolynomial P).coeff 2) (fun P hP => ?_) hW_mem
      have hPm := Ideal.mem_minimalPrimesFinset.mp hP
      have hnn : (0 : ℚ) ≤ (MvPolynomial.affineHilbertPolynomial P).coeff 2 := by
        have hPdim : K1_13_6_3.dimension P ≤ 2 :=
          (MvPolynomial.natDegree_affineHilbertPolynomial_le_of_le hPm.le).trans hJdim
        by_cases h2 : K1_13_6_3.dimension P = 2
        · have hd := MvPolynomial.affineDegree_nonneg P
          rw [MvPolynomial.affineDegree, Polynomial.leadingCoeff, show (MvPolynomial.affineHilbertPolynomial P).natDegree = 2 from h2] at hd
          norm_num at hd; linarith
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by change K1_13_6_3.dimension P < 2; omega)]
      exact mul_nonneg (Nat.cast_nonneg _) hnn
    have h2W : 2 * (MvPolynomial.affineHilbertPolynomial W).coeff 2 = MvPolynomial.affineDegree W := by
      rw [MvPolynomial.affineDegree, Polynomial.leadingCoeff, show (MvPolynomial.affineHilbertPolynomial W).natDegree = 2 from hWdim]; norm_num
    have hmul : (K1_13_6_3.cycleWeight J W : ℚ) * MvPolynomial.affineDegree W ≤
        2 * (MvPolynomial.affineHilbertPolynomial J).coeff 2 := by
      calc (K1_13_6_3.cycleWeight J W : ℚ) * MvPolynomial.affineDegree W
          = 2 * ((K1_13_6_3.cycleWeight J W : ℚ) * (MvPolynomial.affineHilbertPolynomial W).coeff 2) := by
              rw [← h2W]; ring
        _ ≤ 2 * ∑ P ∈ J.minimalPrimesFinset,
              (K1_13_6_3.cycleWeight J P : ℚ) * (MvPolynomial.affineHilbertPolynomial P).coeff 2 :=
              mul_le_mul_of_nonneg_left hterm_le (by positivity)
        _ ≤ 2 * (MvPolynomial.affineHilbertPolynomial J).coeff 2 :=
              mul_le_mul_of_nonneg_left hcb (by positivity)
    have hle1 : (K1_13_6_3.cycleWeight J W : ℚ) ≤ (K1_13_6_3.cycleWeight J W : ℚ) * MvPolynomial.affineDegree W :=
      le_mul_of_one_le_right (Nat.cast_nonneg _) hdeg1
    have hfinQ : (K1_13_6_3.cycleWeight J W : ℚ) ≤ ((shape F).b : ℚ) * ((shape Q).b : ℚ) :=
      (hle1.trans hmul).trans hJcoeff
    simpa only [Nat.cast_mul] using hfinQ
  have hcw_nat : K1_13_6_3.cycleWeight J W ≤ (shape F).b * (shape Q).b := by exact_mod_cast hcw_le
  have heq_len : cycleLength J W hWm.isPrime = (K1_13_6_3.cycleWeight J W : ℕ∞) := by
    rw [K1_13_6_3.cycleWeight, dite_eq_left hWm.isPrime, ENat.coe_toNat hfinW]
  rw [heq_len]; exact ENat.natCast_le_natCast.mpr hcw_nat

/-- **Universal `IsGeoKeptSurface → IsKeptSurface` Bridge (`isKeptSurface_of_geoKept_of_box`):**
    For ANY `Bank4Data Γ s` with `B.box.b ^ 2 < K1.p` and a nonzero layer above `B.shift`:
    EVERY prime `ZP : Ideal GeoJets` with `ZP.height ≤ 2` and `IsGeoKeptSurface B ZP` EITHER
    contains a kept irreducible factor (`IsKeptFactor B F_gen`), OR has `ZP.height = 2 ∧ IsKeptSurface B ZP`! -/
theorem isKeptSurface_of_geoKept_of_box {Γ : Finset K} {s : K → Polynomial K}
    (B : Bank4Data Γ s) (hB2 : B.box.b ^ 2 < K1.p)
    (hnonempty : ∃ r₀ ∈ Finset.Icc (B.shift + 1) B.maxOrder, 0 < B.d r₀)
    {ZP : Ideal GeoJets} (hZp : ZP.IsPrime) (hZht : ZP.height ≤ 2)
    (hgeo : IsGeoKeptSurface B ZP) :
    (∃ F_gen : GenJets, Irreducible F_gen ∧ IsKeptFactor B F_gen ∧ genToGeo F_gen ∈ ZP) ∨
    (ZP.height = 2 ∧ IsKeptSurface B ZP) := by
  classical
  have _ : CharP Geom K1.p := charP_of_injective_ringHom K1_13.embed.injective K1.p
  have _ : CharP (Polynomial Geom) K1.p :=
    charP_of_injective_ringHom (Polynomial.C_injective (R := Geom)) K1.p
  have _ : CharP GenericField K1.p :=
    charP_of_injective_ringHom (IsFractionRing.injective (Polynomial Geom) GenericField) K1.p
  have _ : ZP.IsPrime := hZp
  obtain ⟨r₀, hr₀, hd₀⟩ := hnonempty
  have hr₀' : r₀ ∈ Finset.Icc 1 B.maxOrder := by
    have h := Finset.mem_Icc.mp hr₀; exact Finset.mem_Icc.mpr ⟨by omega, h.2⟩
  have hne_bot : B.U r₀ ≠ ⊥ := fun hb => by
    have h0 := B.hfin r₀ hr₀'; rw [hb, finrank_bot] at h0; omega
  obtain ⟨P₀, hP₀U, hP₀_ne⟩ : ∃ P₀ ∈ B.U r₀, P₀ ≠ 0 := by
    by_contra hall; push Not at hall
    exact hne_bot (eq_bot_iff.mpr fun x hx => hall x hx)
  have hP₀Z : genToGeo P₀ ∈ ZP := by
    have h := hgeo r₀ hr₀ P₀ hP₀U 0 (by rw [Finsupp.sum_zero_index]; have := (Finset.mem_Icc.mp hr₀).1; omega)
    rwa [Koala6978.Jet4.AlgGeo.hasseDeriv_zero] at h
  have hP₀_b : (shape4 P₀).b ≤ B.box.b := by
    change P₀.totalDegree ≤ B.box.b
    rw [MvPolynomial.totalDegree]; refine Finset.sup_le fun m hm => ?_
    have hb := (B.hcols_box m (B.hsupp r₀ hr₀' P₀ hP₀U hm)).1
    exact hb
  -- Factor `P₀` in UFD `GenJets` and pick an irreducible factor `F_gen` in `ZP`!
  obtain ⟨u₀, hu₀⟩ := UniqueFactorizationMonoid.factors_prod hP₀_ne
  have hex_fac : ∃ F_gen ∈ UniqueFactorizationMonoid.factors P₀, genToGeo F_gen ∈ ZP := by
    by_contra hno; push Not at hno
    have hprod_not : genToGeo (UniqueFactorizationMonoid.factors P₀).prod ∉ ZP := by
      have haux : ∀ ms : Multiset GenJets, (∀ q ∈ ms, genToGeo q ∉ ZP) → genToGeo ms.prod ∉ ZP := by
        intro ms; induction ms using Multiset.induction_on with
        | empty => intro _; simpa using hZp.one_notMem
        | cons a s ih =>
          intro h hmem; rw [Multiset.prod_cons, map_mul] at hmem
          rcases hZp.mem_or_mem hmem with ha | hs
          · exact h a (Multiset.mem_cons_self a s) ha
          · exact ih (fun q hq => h q (Multiset.mem_cons_of_mem hq)) hs
      exact haux _ hno
    rw [← hu₀, map_mul] at hP₀Z
    rcases hZp.mem_or_mem hP₀Z with h1 | h2
    · exact hprod_not h1
    · exact hZp.ne_top (ZP.eq_top_of_isUnit_mem h2 (u₀.isUnit.map genToGeo))
  obtain ⟨F_gen, hF_mem, hF_inZ⟩ := hex_fac
  have hF_irr : Irreducible F_gen := UniqueFactorizationMonoid.irreducible_of_factor F_gen hF_mem
  by_cases hkf : IsKeptFactor B F_gen
  · exact Or.inl ⟨F_gen, hF_irr, hkf, hF_inZ⟩
  · right
    -- `¬ IsKeptFactor B F_gen`: pick `r, P ∈ B.U r` with `¬ F_gen ^ (r - B.shift) ∣ P`!
    unfold IsKeptFactor at hkf; push Not at hkf
    obtain ⟨r, hr, P, hPU, hndvd_P⟩ := hkf
    have hP0 : P ≠ 0 := fun h0 => hndvd_P (h0 ▸ dvd_zero _)
    have hr' : r ∈ Finset.Icc 1 B.maxOrder := by
      have h := Finset.mem_Icc.mp hr; exact Finset.mem_Icc.mpr ⟨by omega, h.2⟩
    have hP_b : (shape4 P).b ≤ B.box.b := by
      change P.totalDegree ≤ B.box.b
      rw [MvPolynomial.totalDegree]; refine Finset.sup_le fun m hm => (B.hcols_box m (B.hsupp r hr' P hPU hm)).1
    obtain ⟨F, uF, hF_row_irr, huF0, hF_eq, _, hF_sh⟩ := clearDenom_irred_genToRow4 hF_irr
    have hF_gen_irr : Irreducible (toGen F) := by
      have hu : IsUnit (MvPolynomial.C uF : GenJets) := (isUnit_iff_ne_zero.mpr huF0).map MvPolynomial.C
      rw [hF_eq, mul_comm]; exact (associated_mul_unit_right F_gen _ hu).irreducible hF_irr
    have hF_inZ' : toGeneric F ∈ ZP := by
      rw [← genToGeo_toGen, hF_eq, map_mul]; exact ZP.mul_mem_left _ hF_inZ
    have hF_b : (shape F).b ≤ B.box.b := by
      have hdvd : F_gen ∣ P₀ := (Multiset.dvd_prod hF_mem).trans ⟨u₀, hu₀.symm⟩
      obtain ⟨D, hD⟩ := hdvd
      have hD0 : D ≠ 0 := fun h0 => hP₀_ne (by rw [hD, h0, mul_zero])
      have hmul := shape4_mul_eq hF_irr.ne_zero hD0
      rw [← hD] at hmul; rw [hF_sh]; omega
    -- Pull out exact multiplicity `k < r - B.shift` of `toGen F` in `P`: `P = (toGen F)^k * Q`, `¬ toGen F ∣ Q`!
    have hpow_ex : ∀ n : ℕ, ∀ f : GenJets, f ≠ 0 → (shape4 f).b ≤ n →
        ∃ (k : ℕ) (Q : GenJets), f = (toGen F) ^ k * Q ∧ ¬ (toGen F ∣ Q) := by
      have hFb_pos : 1 ≤ (shape4 (toGen F)).b := by
        by_contra h0; push Not at h0
        have hb0 : (toGen F).totalDegree = 0 := by change (shape4 (toGen F)).b = 0; omega
        have hconst := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hb0
        have hc0 : (toGen F).coeff 0 ≠ 0 := fun h => hF_gen_irr.ne_zero (by rw [hconst, h, map_zero])
        exact hF_gen_irr.not_isUnit (by rw [hconst]; exact (isUnit_iff_ne_zero.mpr hc0).map MvPolynomial.C)
      intro n; induction n with
      | zero =>
        intro f hf0 hfb
        refine ⟨0, f, by simp, fun ⟨D, hD⟩ => ?_⟩
        have hD0 : D ≠ 0 := fun h0 => hf0 (by rw [hD, h0, mul_zero])
        have hmul := shape4_mul_eq hF_gen_irr.ne_zero hD0; rw [← hD] at hmul; omega
      | succ n ih =>
        intro f hf0 hfb
        by_cases hd : toGen F ∣ f
        · obtain ⟨f', rfl⟩ := hd
          have hf'0 : f' ≠ 0 := right_ne_zero_of_mul hf0
          have hmul := shape4_mul_eq hF_gen_irr.ne_zero hf'0
          obtain ⟨k, Q, hQeq, hnd⟩ := ih f' hf'0 (by omega)
          exact ⟨k + 1, Q, by rw [hQeq, pow_succ', mul_assoc], hnd⟩
        · exact ⟨0, f, by simp, hd⟩
    obtain ⟨k, Q, hP_eq, hF_ndvd_Q⟩ := hpow_ex (shape4 P).b P hP0 le_rfl
    have hQ0 : Q ≠ 0 := fun h0 => hP0 (by rw [hP_eq, h0, mul_zero])
    have hk_lt : k < r - B.shift := by
      by_contra hge; push Not at hge
      apply hndvd_P
      have hF_dvd : F_gen ∣ toGen F := ⟨MvPolynomial.C uF, by rw [hF_eq, mul_comm]⟩
      have hd1 : F_gen ^ (r - B.shift) ∣ (toGen F) ^ k :=
        (pow_dvd_pow_of_dvd hF_dvd (r - B.shift)).trans (pow_dvd_pow (toGen F) (by omega))
      exact hd1.trans ⟨Q, hP_eq⟩
    have hQ_b : (shape4 Q).b ≤ B.box.b := by
      have hmul := shape4_mul_eq (pow_ne_zero k hF_gen_irr.ne_zero) hQ0
      rw [← hP_eq] at hmul; omega
    -- Show `∃ i : Fin 4, pderiv i F ≠ 0` (since `0 < (shape F).b ≤ B.box.b < K1.p`)!
    have hex_pd : ∃ i : Fin 4, MvPolynomial.pderiv i F ≠ 0 := by
      have hFb_pos : 1 ≤ F.totalDegree := by
        by_contra h0; push Not at h0
        have hb0 : (toGen F).totalDegree = 0 := by
          change (shape4 (toGen F)).b = 0; rw [shape4_toGen]; change F.totalDegree = 0; omega
        have hconst := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hb0
        have hc0 : (toGen F).coeff 0 ≠ 0 := fun h => hF_gen_irr.ne_zero (by rw [hconst, h, map_zero])
        exact hF_gen_irr.not_isUnit (by rw [hconst]; exact (isUnit_iff_ne_zero.mpr hc0).map MvPolynomial.C)
      obtain ⟨m, hm, hm_eq⟩ := Finset.exists_mem_eq_sup F.support (MvPolynomial.support_nonempty.mpr hF_row_irr.ne_zero)
        (fun u : Fin 4 →₀ ℕ => u.sum fun _ c => c)
      rw [← MvPolynomial.totalDegree] at hm_eq
      have hex_i : ∃ i : Fin 4, 1 ≤ m i := by
        by_contra hall; push Not at hall
        have h0 : m.sum (fun _ c => c) = 0 := by
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
          exact Finset.sum_eq_zero fun i _ => by have := hall i; omega
        omega
      obtain ⟨i, hi1⟩ := hex_i
      have hi_lt : m i < K1.p := by
        have hle : m i ≤ F.totalDegree := by
          rw [hm_eq, Finsupp.sum_fintype _ _ (fun _ => rfl)]
          exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        have hBp : B.box.b < K1.p := by
          by_cases hB0 : B.box.b = 0
          · rw [hB0]; decide
          · exact lt_of_le_of_lt (Nat.le_mul_self B.box.b) (by simpa only [sq] using hB2)
        change F.totalDegree ≤ B.box.b at hF_b; omega
      refine ⟨i, fun h0 => ?_⟩
      let m' := m - Finsupp.single i 1
      have hm'_add : m' + Finsupp.single i 1 = m := by
        ext j; by_cases hji : j = i
        · subst hji; simp [m']; omega
        · simp [m', Finsupp.single_eq_of_ne hji]
      have hc := congrArg (fun U : Row 4 => U.coeff m') h0
      rw [MvPolynomial.coeff_pderiv, hm'_add, MvPolynomial.coeff_zero] at hc
      have hmi : m' i + 1 = m i := by
        have := congrArg (fun u : Fin 4 →₀ ℕ => u i) hm'_add
        simpa only [Finsupp.add_apply, Finsupp.single_eq_same] using this
      rw [← Nat.cast_add_one, hmi] at hc
      have hcast_ne : ((m i : ℕ) : Polynomial Geom) ≠ 0 := by
        intro hz
        have hdvd := (CharP.cast_eq_zero_iff (Polynomial Geom) K1.p (m i)).mp hz
        have := Nat.le_of_dvd (by omega) hdvd; omega
      exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hm) hcast_ne hc
    -- First show `ZP.height = 2`!
    have hZht2 : ZP.height = 2 := by
      have hZ_ne_bot : ZP ≠ ⊥ := fun hb => by
        rw [hb, Ideal.mem_bot] at hF_inZ'
        exact hF_row_irr.ne_zero (K1_13_7_2_1.geometric_injective 4 (by simpa [toGeneric] using hF_inZ'))
      have hZ_ge1 : 1 ≤ ZP.height := by
        have h0lt : (⊥ : Ideal GeoJets) < ZP := bot_lt_iff_ne_bot.mpr hZ_ne_bot
        have hlt := Ideal.height_strict_mono_of_isPrime h0lt
        have hbot0 : (⊥ : Ideal GeoJets).height = 0 := Ideal.height_bot
        rw [hbot0] at hlt
        exact Order.succ_le_of_lt hlt
      by_contra hne2
      have hZht1 : ZP.height = 1 := by
        have hle2 : ZP.height ≤ 2 := hZht
        rcases eq_or_lt_of_le hle2 with h2 | hlt2
        · exact absurd h2 hne2
        · exact le_antisymm (Order.le_of_lt_succ hlt2) hZ_ge1
      have hcomap_ht1 : (ZP.comap genToGeo).height = 1 := by
        rw [height_comap_genToGeo_eq hZp, hZht1]
      have hspan_p : (Ideal.span ({toGen F} : Set GenJets)).IsPrime :=
        (Ideal.span_singleton_prime hF_gen_irr.ne_zero).mpr
          (UniqueFactorizationMonoid.irreducible_iff_prime.mp hF_gen_irr)
      have hspan_le : Ideal.span ({toGen F} : Set GenJets) ≤ ZP.comap genToGeo :=
        (Ideal.span_singleton_le_iff_mem _).mpr (by rwa [Ideal.mem_comap, genToGeo_toGen])
      have hspan_eq : Ideal.span ({toGen F} : Set GenJets) = ZP.comap genToGeo := by
        by_contra hne
        have hlt := Ideal.height_strict_mono_of_isPrime (lt_of_le_of_ne hspan_le hne)
        have hbot_lt : (⊥ : Ideal GenJets) < Ideal.span ({toGen F} : Set GenJets) :=
          bot_lt_iff_ne_bot.mpr (by simp [hF_gen_irr.ne_zero])
        have hgt0 := Ideal.height_strict_mono_of_isPrime hbot_lt
        rw [Ideal.height_bot] at hgt0
        have h1 : (1 : ℕ∞) ≤ (Ideal.span ({toGen F} : Set GenJets)).height := Order.succ_le_of_lt hgt0
        rw [hcomap_ht1] at hlt
        exact absurd (lt_of_le_of_lt h1 hlt) (lt_irrefl _)
      have hQ_notZ : genToGeo Q ∉ ZP := fun hQZ => by
        have hQc : Q ∈ ZP.comap genToGeo := hQZ
        rw [← hspan_eq, Ideal.mem_span_singleton] at hQc
        exact hF_ndvd_Q hQc
      have hvan_P : VanishesTo ZP ((toGeneric F) ^ k * genToGeo Q) (k + 1) := by
        have hv := Koala6978.Jet4.AlgGeo.vanishesTo_mono (by omega : k + 1 ≤ r - B.shift) (hgeo r hr P hPU)
        rwa [hP_eq, map_mul, map_pow, genToGeo_toGen] at hv
      obtain ⟨i, hi_ne⟩ := hex_pd
      have hpd_in : MvPolynomial.pderiv i (toGeneric F) ∈ ZP :=
        pderiv_mem_of_vanishesTo_pow_mul hZp hF_inZ' hQ_notZ hvan_P i
      have hpd_eq : MvPolynomial.pderiv i (toGeneric F) = toGeneric (MvPolynomial.pderiv i F) := by
        unfold toGeneric; ext m
        rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_map, MvPolynomial.coeff_map, MvPolynomial.coeff_pderiv]; simp
      rw [hpd_eq, ← genToGeo_toGen] at hpd_in
      have hpd_c : toGen (MvPolynomial.pderiv i F) ∈ ZP.comap genToGeo := hpd_in
      rw [← hspan_eq, Ideal.mem_span_singleton] at hpd_c
      obtain ⟨D, hD⟩ := hpd_c
      have hpd_gen_ne : toGen (MvPolynomial.pderiv i F) ≠ 0 :=
        fun h0 => hi_ne (toGen_injective (h0.trans (map_zero _).symm))
      have hD0 : D ≠ 0 := fun h0 => hpd_gen_ne (by rw [hD, h0, mul_zero])
      have hmul := shape4_mul_eq hF_gen_irr.ne_zero hD0
      rw [← hD, shape4_toGen, shape4_toGen] at hmul
      have hlt_b : (shape (MvPolynomial.pderiv i F)).b < (shape F).b := by
        change (MvPolynomial.pderiv i F).totalDegree < F.totalDegree
        have hne_s : (MvPolynomial.pderiv i F).support.Nonempty := MvPolynomial.support_nonempty.mpr hi_ne
        rw [MvPolynomial.totalDegree, Finset.sup_lt_iff (by
          have := MvPolynomial.support_nonempty.mpr hi_ne
          obtain ⟨m, hm⟩ := this
          have hm' : m + Finsupp.single i 1 ∈ F.support := by
            rw [MvPolynomial.mem_support_iff] at hm ⊢
            rw [MvPolynomial.coeff_pderiv] at hm; intro h0; apply hm; rw [h0, zero_mul]
          have hle : (m + Finsupp.single i 1).sum (fun _ c => c) ≤ F.totalDegree :=
            Finset.le_sup (f := fun u : Fin 4 →₀ ℕ => u.sum fun _ c => c) hm'
          rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl] at hle
          change 0 < F.totalDegree; omega)]
        intro m hm
        have hm' : m + Finsupp.single i 1 ∈ F.support := by
          rw [MvPolynomial.mem_support_iff] at hm ⊢
          rw [MvPolynomial.coeff_pderiv] at hm; intro h0; apply hm; rw [h0, zero_mul]
        have hle : (m + Finsupp.single i 1).sum (fun _ c => c) ≤ F.totalDegree :=
          Finset.le_sup (f := fun u : Fin 4 →₀ ℕ => u.sum fun _ c => c) hm'
        rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl] at hle
        omega
      omega
    -- Now `ZP.height = 2`; find `Q_r : Row 4` with `¬ F ∣ Q_r`, `toGeneric Q_r ∈ ZP`, `(shape Q_r).b ≤ B.box.b`!
    have hex_Qr : ∃ Q_r : Row 4, ¬ F ∣ Q_r ∧ toGeneric Q_r ∈ ZP ∧ (shape Q_r).b ≤ B.box.b := by
      by_cases hQZ : genToGeo Q ∈ ZP
      · -- Clear finite denominators of `Q` to `Q_r : Row 4`!
        let denOf (u : Fin 4 →₀ ℕ) : Polynomial Geom :=
          (Classical.choose (IsLocalization.mk'_surjective (nonZeroDivisors (Polynomial Geom)) (Q.coeff u))).2.1
        have hden0 (u : Fin 4 →₀ ℕ) : denOf u ≠ 0 :=
          mem_nonZeroDivisors_iff_ne_zero.mp (Classical.choose (IsLocalization.mk'_surjective
            (nonZeroDivisors (Polynomial Geom)) (Q.coeff u))).2.2
        let c : Polynomial Geom := ∏ u ∈ Q.support, denOf u
        have hc0 : c ≠ 0 := Finset.prod_ne_zero_iff.mpr fun u _ => hden0 u
        have hnum (u : Fin 4 →₀ ℕ) (hu : u ∈ Q.support) :
            ∃ a : Polynomial Geom, algebraMap (Polynomial Geom) GenericField a =
              algebraMap (Polynomial Geom) GenericField c * Q.coeff u := by
          let pr := Classical.choose (IsLocalization.mk'_surjective (nonZeroDivisors (Polynomial Geom)) (Q.coeff u))
          have hpr := Classical.choose_spec (IsLocalization.mk'_surjective (nonZeroDivisors (Polynomial Geom)) (Q.coeff u))
          have hd_spec : algebraMap (Polynomial Geom) GenericField (denOf u) * Q.coeff u =
              algebraMap (Polynomial Geom) GenericField pr.1 := by
            rw [← hpr]; exact IsLocalization.mk'_spec' GenericField pr.1 pr.2
          obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem denOf hu
          refine ⟨q * pr.1, ?_⟩
          dsimp only [c]
          rw [map_mul, hq, map_mul, mul_comm (algebraMap (Polynomial Geom) GenericField (denOf u)), mul_assoc, hd_spec]
        choose a ha using hnum
        let Q_r : Row 4 := ∑ u ∈ Q.support, MvPolynomial.monomial u (if h : u ∈ Q.support then a u h else 0)
        have hQr_eq : toGen Q_r = MvPolynomial.C (algebraMap (Polynomial Geom) GenericField c) * Q := by
          apply MvPolynomial.ext; intro u
          rw [MvPolynomial.coeff_C_mul]
          change algebraMap (Polynomial Geom) GenericField (Q_r.coeff u) =
            algebraMap (Polynomial Geom) GenericField c * Q.coeff u
          by_cases hu : u ∈ Q.support
          · have hQu : Q_r.coeff u = a u hu := by
              dsimp only [Q_r]; rw [MvPolynomial.coeff_sum, Finset.sum_eq_single u]
              · rw [MvPolynomial.coeff_monomial, ite_eq_left rfl, dif_pos hu]
              · intro b _ hbu; rw [MvPolynomial.coeff_monomial, ite_eq_right hbu]
              · intro h; exact (h hu).elim
            rw [hQu, ha u hu]
          · have hQu : Q_r.coeff u = 0 := by
              dsimp only [Q_r]; rw [MvPolynomial.coeff_sum]
              refine Finset.sum_eq_zero fun b hb => ?_
              rw [MvPolynomial.coeff_monomial, ite_eq_right (fun (h : b = u) => hu (h ▸ hb))]
            rw [hQu, map_zero, MvPolynomial.notMem_support_iff.mp hu, mul_zero]
        have hc_gen_ne : algebraMap (Polynomial Geom) GenericField c ≠ 0 :=
          fun h => hc0 (IsFractionRing.injective (Polynomial Geom) GenericField (h.trans (map_zero _).symm))
        refine ⟨Q_r, fun ⟨D, hD⟩ => hF_ndvd_Q ?_, ?_, ?_⟩
        · refine ⟨MvPolynomial.C (algebraMap (Polynomial Geom) GenericField c)⁻¹ * toGen D, ?_⟩
          have h1 : MvPolynomial.C (algebraMap (Polynomial Geom) GenericField c) * Q = toGen F * toGen D := by
            rw [← hQr_eq, hD, map_mul]
          calc Q = MvPolynomial.C (algebraMap (Polynomial Geom) GenericField c)⁻¹ *
                (MvPolynomial.C (algebraMap (Polynomial Geom) GenericField c) * Q) := by
                rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc_gen_ne, map_one, one_mul]
            _ = MvPolynomial.C (algebraMap (Polynomial Geom) GenericField c)⁻¹ * (toGen F * toGen D) := by rw [h1]
            _ = toGen F * (MvPolynomial.C (algebraMap (Polynomial Geom) GenericField c)⁻¹ * toGen D) := by ring
        · rw [← genToGeo_toGen, hQr_eq, map_mul]; exact ZP.mul_mem_left _ hQZ
        · have hsupp_eq : Q_r.support = Q.support := by
            ext u; simp only [MvPolynomial.mem_support_iff]
            have h1 := congrArg (fun U : GenJets => U.coeff u) hQr_eq
            rw [MvPolynomial.coeff_C_mul] at h1
            change algebraMap (Polynomial Geom) GenericField (Q_r.coeff u) =
              algebraMap (Polynomial Geom) GenericField c * Q.coeff u at h1
            constructor
            · intro hq0 h0; apply hq0
              rw [h0, mul_zero] at h1
              exact IsFractionRing.injective (Polynomial Geom) GenericField (h1.trans (map_zero _).symm)
            · intro hq0 h0; apply hq0
              rw [h0, map_zero] at h1
              exact (mul_eq_zero.mp h1.symm).resolve_left hc_gen_ne
          change Q_r.totalDegree ≤ B.box.b
          rw [MvPolynomial.totalDegree, hsupp_eq]; exact hQ_b
      · -- `genToGeo Q ∉ ZP`: `pderiv i F ∈ ZP` via `pderiv_mem_of_vanishesTo_pow_mul`!
        have hvan_P : VanishesTo ZP ((toGeneric F) ^ k * genToGeo Q) (k + 1) := by
          have hv := Koala6978.Jet4.AlgGeo.vanishesTo_mono (by omega : k + 1 ≤ r - B.shift) (hgeo r hr P hPU)
          rwa [hP_eq, map_mul, map_pow, genToGeo_toGen] at hv
        obtain ⟨i, hi_ne⟩ := hex_pd
        have hpd_in : toGeneric (MvPolynomial.pderiv i F) ∈ ZP := by
          have h := pderiv_mem_of_vanishesTo_pow_mul hZp hF_inZ' hQZ hvan_P i
          have hpd_eq : MvPolynomial.pderiv i (toGeneric F) = toGeneric (MvPolynomial.pderiv i F) := by
            unfold toGeneric; ext m
            rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_map, MvPolynomial.coeff_map, MvPolynomial.coeff_pderiv]; simp
          rwa [← hpd_eq]
        have hlt_b : (shape (MvPolynomial.pderiv i F)).b < (shape F).b := by
          change (MvPolynomial.pderiv i F).totalDegree < F.totalDegree
          rw [MvPolynomial.totalDegree, Finset.sup_lt_iff (by
            obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hi_ne
            have hm' : m + Finsupp.single i 1 ∈ F.support := by
              rw [MvPolynomial.mem_support_iff] at hm ⊢
              rw [MvPolynomial.coeff_pderiv] at hm; intro h0; apply hm; rw [h0, zero_mul]
            have hle : (m + Finsupp.single i 1).sum (fun _ c => c) ≤ F.totalDegree :=
              Finset.le_sup (f := fun u : Fin 4 →₀ ℕ => u.sum fun _ c => c) hm'
            rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl] at hle
            change 0 < F.totalDegree; omega)]
          intro m hm
          have hm' : m + Finsupp.single i 1 ∈ F.support := by
            rw [MvPolynomial.mem_support_iff] at hm ⊢
            rw [MvPolynomial.coeff_pderiv] at hm; intro h0; apply hm; rw [h0, zero_mul]
          have hle : (m + Finsupp.single i 1).sum (fun _ c => c) ≤ F.totalDegree :=
            Finset.le_sup (f := fun u : Fin 4 →₀ ℕ => u.sum fun _ c => c) hm'
          rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl] at hle
          omega
        refine ⟨MvPolynomial.pderiv i F, fun ⟨D, hD⟩ => ?_, hpd_in, hlt_b.le.trans hF_b⟩
        have hD0 : D ≠ 0 := fun h0 => hi_ne (by rw [hD, h0, mul_zero])
        have hmul := shape4_mul_eq hF_gen_irr.ne_zero
          (fun h0 => hD0 (toGen_injective (h0.trans (map_zero _).symm)))
        rw [← map_mul, ← hD, shape4_toGen, shape4_toGen] at hmul; omega
    obtain ⟨Q_r, hndvd_Qr, hQr_inZ, hQr_b⟩ := hex_Qr
    have hIJ_le : intersectionIdeal F Q_r ≤ ZP := by
      rw [intersectionIdeal, Ideal.span_le]; intro x hx
      rcases Set.mem_insert_iff.mp hx with rfl | hx'
      · exact hF_inZ'
      · rw [Set.mem_singleton_iff.mp hx']; exact hQr_inZ
    obtain ⟨W, hWm, hWle⟩ := Ideal.exists_minimalPrimes_le hIJ_le
    have hW_props := cutCycle_length_le_of_irred_toGen hF_row_irr hF_gen_irr hndvd_Qr hWm
    have hWeq : W = ZP := by
      have : W.IsPrime := hWm.isPrime
      by_contra hne
      have hlt := Ideal.height_strict_mono_of_isPrime (lt_of_le_of_ne hWle hne)
      rw [hW_props.1, hZht2] at hlt; exact lt_irrefl _ hlt
    subst hWeq
    have hprod_lt : (shape F).b * (shape Q_r).b < K1.p :=
      (Nat.mul_le_mul hF_b hQr_b).trans_lt (by simpa only [sq] using hB2)
    have hlen_lt : cycleLength (intersectionIdeal F Q_r) W hWm.isPrime < (K1.p : ℕ∞) :=
      lt_of_le_of_lt hW_props.2 (ENat.natCast_lt_natCast.mpr hprod_lt)
    have hlen_cm := cycleLength_comap_map_lt_p hWm hlen_lt
    exact ⟨hZht2, fun r' hr' P' hP'U _ => mem_symPow_comap_of_vanishesTo hWm.isPrime hZht2 hlen_cm (hgeo r' hr' P' hP'U)⟩

/-! ### Section 2: `Geom`-Linear `Q_230_univ`, `partialFlow` Lift to `t = 1`, & `BadPairs` (`≤ 0.025 T`) -/

/-- Infinite-field avoidance over `Geom`: given basis vectors `rg : Fin d → Row 4` and a finite list `fs`
    of irreducible `Row 4` polynomials such that no `F ∈ fs` divides ALL `rg i`, produces a `Geom`-linear
    combination `Q = ∑ C (C (a i)) * rg i` avoiding EVERY `F ∈ fs`, preserving `InBox`, `TrueWeightLE`,
    and `OrderAt`! -/
theorem exists_geom_comb_avoid_row4 {d : ℕ} (rg : Fin d → Row 4)
    {box : Shape} {T_tw : ℕ} {Γ : Finset K} {s : K → Polynomial K} {r : ℕ}
    (h_box : ∀ i, InBox (shape (rg i)) box)
    (h_tw : ∀ i, K1_13.TrueWeightLE (rg i) T_tw)
    (h_ord : ∀ i, ∀ γ ∈ Γ, OrderAt (rg i) (extend (s γ)) r)
    (fs : List (Row 4)) (hfs_irr : ∀ F ∈ fs, Irreducible F)
    (hfs_avoid : ∀ F ∈ fs, ∃ i : Fin d, ¬ F ∣ rg i)
    (hd_pos : 0 < d) (h_ne0 : ∃ i : Fin d, rg i ≠ 0) :
    ∃ Q : Row 4, Q ≠ 0 ∧ InBox (shape Q) box ∧ K1_13.TrueWeightLE Q T_tw ∧
      (∀ γ ∈ Γ, OrderAt Q (extend (s γ)) r) ∧
      ∀ F ∈ fs, ¬ F ∣ Q := by
  classical
  let comb (a : Fin d → Geom) : Row 4 :=
    ∑ i : Fin d, MvPolynomial.C (Polynomial.C (a i)) * rg i
  let badSub (F : Row 4) : Submodule Geom (Fin d → Geom) :=
    { carrier := { a | F ∣ comb a }
      add_mem' := fun {a b} ha hb => by
        have h : comb (a + b) = comb a + comb b := by
          simp only [comb, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
        change F ∣ comb (a + b); rw [h]; exact dvd_add ha hb
      zero_mem' := by simp [comb]
      smul_mem' := fun c a ha => by
        have h : comb (c • a) = MvPolynomial.C (Polynomial.C c) * comb a := by
          simp only [comb, Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, Finset.mul_sum]
        change F ∣ comb (c • a); rw [h]; exact dvd_mul_of_dvd_right ha _ }
  have hprop : ∀ F ∈ fs.toFinset, badSub F ≠ ⊤ := fun F hF htop => by
    obtain ⟨i₀, hi₀⟩ := hfs_avoid F (List.mem_toFinset.mp hF)
    let e : Fin d → Geom := fun i => if i = i₀ then 1 else 0
    have he : F ∣ comb e := by
      have hm : e ∈ badSub F := by rw [htop]; exact Submodule.mem_top
      exact hm
    have hce : comb e = rg i₀ := by
      dsimp only [comb]; rw [Finset.sum_eq_single i₀]
      · simp [e]
      · intro i _ hi; simp [e, hi]
      · intro h; exact (h (Finset.mem_univ i₀)).elim
    exact hi₀ (hce ▸ he)
  -- Also avoid `comb a = 0` by adding a non-zero check via `rg ⟨0, hd_pos⟩` if `fs = []`!
  let zeroSub : Submodule Geom (Fin d → Geom) :=
    { carrier := { a | comb a = 0 }
      add_mem' := fun {a b} ha hb => by
        have h : comb (a + b) = comb a + comb b := by
          simp only [comb, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
        change comb (a + b) = 0; rw [h, ha, hb, add_zero]
      zero_mem' := by simp [comb]
      smul_mem' := fun c a ha => by
        have h : comb (c • a) = MvPolynomial.C (Polynomial.C c) * comb a := by
          simp only [comb, Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, Finset.mul_sum]
        change comb (c • a) = 0; rw [h, ha, mul_zero] }
  -- Use `Geom` is infinite (`Geom = AlgebraicClosure K`) to avoid all `badSub F` and `zeroSub`!
  have hzero_prop : zeroSub ≠ ⊤ := fun htop => by
    obtain ⟨i₀, hi₀⟩ := h_ne0
    let e : Fin d → Geom := fun i => if i = i₀ then 1 else 0
    have he : comb e = 0 := by
      have hm : e ∈ zeroSub := by rw [htop]; exact Submodule.mem_top
      exact hm
    have hce : comb e = rg i₀ := by
      dsimp only [comb]; rw [Finset.sum_eq_single i₀]
      · simp [e]
      · intro i _ hi; simp [e, hi]
      · intro h; exact (h (Finset.mem_univ i₀)).elim
    exact hi₀ (hce ▸ he)
  let S : Finset (Option (Row 4)) := insert none (fs.toFinset.image some)
  let U : Option (Row 4) → Submodule Geom (Fin d → Geom) :=
    Option.elim' zeroSub badSub
  have hU_prop : ∀ o ∈ S, U o ≠ ⊤ := fun o ho => by
    rcases Finset.mem_insert.mp ho with rfl | h1
    · exact hzero_prop
    · obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp h1; exact hprop F hF
  obtain ⟨a, ha⟩ := Koala6978.Jet4.Subcase2bCore.exists_notMem_biUnion_proper_submodules_infinite S U hU_prop
  refine ⟨comb a, ha none (Finset.mem_insert_self _ _), ?_, ?_, ?_, ?_⟩
  · -- `InBox (shape (comb a)) box`
    have hsupp_sub : (comb a).support ⊆ Finset.univ.biUnion fun i : Fin d => (rg i).support := by
      intro m hm
      have h1 := MvPolynomial.support_sum hm
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp h1
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul] at hi
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
        MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hi)⟩
    refine ⟨?_, ?_, ?_⟩
    · change (comb a).totalDegree ≤ box.b
      rw [MvPolynomial.totalDegree]; refine Finset.sup_le fun m hm => ?_
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp (hsupp_sub hm)
      exact (MvPolynomial.le_totalDegree hi).trans (h_box i).1
    · change indexDegree (comb a) ≤ box.j
      rw [indexDegree]; refine Finset.sup_le fun m hm => ?_
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp (hsupp_sub hm)
      exact (Finset.le_sup (f := fun u : Fin 4 →₀ ℕ => u.sum fun k e => k.val * e) hi).trans (h_box i).2.1
    · change (comb a).degreeOf 3 ≤ box.t
      rw [MvPolynomial.degreeOf_eq_sup]; refine Finset.sup_le fun m hm => ?_
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp (hsupp_sub hm)
      exact ((Finset.le_sup (f := fun u : Fin 4 →₀ ℕ => u 3) hi).trans_eq (MvPolynomial.degreeOf_eq_sup 3 (rg i)).symm).trans (h_box i).2.2
  · -- `TrueWeightLE (comb a) T_tw`
    intro m hm
    have hdeg_le : ((comb a).coeff m).natDegree ≤
        Finset.univ.sup (fun i : Fin d => ((MvPolynomial.C (Polynomial.C (a i)) * rg i).coeff m).natDegree) := by
      dsimp only [comb]; rw [MvPolynomial.coeff_sum]
      exact Polynomial.natDegree_sum_le _ _
    by_cases h0 : ((comb a).coeff m).natDegree = 0
    · rw [h0, zero_add]
      have h1 := MvPolynomial.support_sum hm
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp h1
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul] at hi
      have hmi : m ∈ (rg i).support := MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hi)
      have htw := h_tw i m hmi; omega
    · obtain ⟨i, _, hi_eq⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin d))
        ⟨⟨0, hd_pos⟩, Finset.mem_univ _⟩
        (fun i : Fin d => ((MvPolynomial.C (Polynomial.C (a i)) * rg i).coeff m).natDegree)
      have hi_pos : 0 < ((MvPolynomial.C (Polynomial.C (a i)) * rg i).coeff m).natDegree := by omega
      have hmi : m ∈ (rg i).support := by
        rw [MvPolynomial.mem_support_iff]; intro hz
        rw [MvPolynomial.coeff_C_mul, hz, mul_zero, Polynomial.natDegree_zero] at hi_pos; omega
      have hle_i : ((MvPolynomial.C (Polynomial.C (a i)) * rg i).coeff m).natDegree ≤ ((rg i).coeff m).natDegree := by
        rw [MvPolynomial.coeff_C_mul]; exact Polynomial.natDegree_C_mul_le _ _
      have htw := h_tw i m hmi; omega
  · -- `OrderAt (comb a) (extend (s γ)) r`
    intro γ hγ
    exact orderAt_finset_sum_row Finset.univ _ fun i _ => orderAt_C_mul_row (Polynomial.C (a i)) (h_ord i γ hγ)
  · -- `∀ F ∈ fs, ¬ F ∣ comb a`
    intro F hF
    exact ha (some F) (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨F, List.mem_toFinset.mpr hF, rfl⟩))

/-- `K1_13_6.partialFlow` preserves `totalDegree ≤ B`, increases `indexDegree` by at most `1`,
    and preserves `TrueWeightLE P T` with `+0`! -/
theorem partialFlow_xdeg_props {P : Row 4} {B J D_x : ℕ}
    (hB : P.totalDegree ≤ B) (hJ : indexDegree P ≤ J)
    (hDx : ∀ m ∈ P.support, (P.coeff m).natDegree ≤ D_x) :
    (partialFlow P).totalDegree ≤ B ∧ indexDegree (partialFlow P) ≤ J + 1 ∧
      (∀ m ∈ (partialFlow P).support, ((partialFlow P).coeff m).natDegree ≤ D_x) := by
  classical
  have hcd_supp : ∀ m ∈ (K1_13_6.coefficientDerivative P).support, m ∈ P.support ∧
      ((K1_13_6.coefficientDerivative P).coeff m).natDegree ≤ (P.coeff m).natDegree := fun m hm => by
    unfold K1_13_6.coefficientDerivative at hm
    obtain ⟨u, hu, hmu⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hm)
    have hmeq : m = u := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hmu)
    subst hmeq
    refine ⟨hu, ?_⟩
    have hc : (K1_13_6.coefficientDerivative P).coeff m = Polynomial.derivative (P.coeff m) := by
      unfold K1_13_6.coefficientDerivative
      rw [MvPolynomial.coeff_sum, Finset.sum_eq_single m]
      · rw [MvPolynomial.coeff_monomial, ite_eq_left rfl]
      · intro v _ hvm; rw [MvPolynomial.coeff_monomial, ite_eq_right hvm]
      · intro h; exact (h hu).elim
    rw [hc]; exact (Polynomial.natDegree_derivative_le (P.coeff m)).trans (Nat.sub_le _ _)
  have hterm_supp (k : Fin 3) :
      ∀ m ∈ (MvPolynomial.C (Polynomial.C ((k.val + 1 : ℕ) : Geom)) * MvPolynomial.X k.succ *
          MvPolynomial.pderiv k.castSucc P : Row 4).support,
        ∃ u ∈ P.support, m + Finsupp.single k.castSucc 1 = u + Finsupp.single k.succ 1 ∧
          ((MvPolynomial.C (Polynomial.C ((k.val + 1 : ℕ) : Geom)) * MvPolynomial.X k.succ *
            MvPolynomial.pderiv k.castSucc P : Row 4).coeff m).natDegree ≤ (P.coeff u).natDegree := by
    intro m hm
    rw [mul_assoc, MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul] at hm
    have hm1 : (MvPolynomial.X k.succ * MvPolynomial.pderiv k.castSucc P).coeff m ≠ 0 := right_ne_zero_of_mul hm
    have hm_ge : 1 ≤ m k.succ := by
      by_contra h0; push Not at h0
      have h0' : m k.succ = 0 := by omega
      apply hm1
      rw [MvPolynomial.coeff_X_mul']
      simp [Finsupp.single_le_iff, h0']
    let m' := m - Finsupp.single k.succ 1
    have hm'_add : m' + Finsupp.single k.succ 1 = m := by
      ext i; by_cases hi : i = k.succ
      · subst hi; simp [m']; omega
      · simp [m', Finsupp.single_eq_of_ne hi]
    have hXcoeff : (MvPolynomial.X k.succ * MvPolynomial.pderiv k.castSucc P).coeff m =
        (MvPolynomial.pderiv k.castSucc P).coeff m' := by
      rw [← hm'_add, MvPolynomial.coeff_X_mul']
      have hk_mem : k.succ ∈ (m' + Finsupp.single k.succ 1).support := by
        rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_same]; omega
      rw [if_pos hk_mem, add_tsub_cancel_right]
    rw [hXcoeff, MvPolynomial.coeff_pderiv] at hm1
    let u := m' + Finsupp.single k.castSucc 1
    have hu : u ∈ P.support := MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hm1)
    refine ⟨u, hu, ?_, ?_⟩
    · calc m + Finsupp.single k.castSucc 1
          = (m' + Finsupp.single k.succ 1) + Finsupp.single k.castSucc 1 := by rw [hm'_add]
        _ = (m' + Finsupp.single k.castSucc 1) + Finsupp.single k.succ 1 := by ac_rfl
    · rw [mul_assoc, MvPolynomial.coeff_C_mul, hXcoeff, MvPolynomial.coeff_pderiv]
      refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      refine Polynomial.natDegree_mul_le.trans ?_
      have hnd0 : ((m' k.castSucc : Polynomial Geom) + 1).natDegree = 0 := by
        rw [← Nat.cast_add_one, ← Polynomial.C_eq_natCast]; exact Polynomial.natDegree_C _
      rw [hnd0, add_zero]
  have hsum_deg : ∀ m ∈ (partialFlow P).support,
      m.sum (fun _ c => c) ≤ B ∧ m.sum (fun i c => i.val * c) ≤ J + 1 ∧
      ((partialFlow P).coeff m).natDegree ≤ D_x := by
    intro m hm
    have hcoeff_le (Q₁ Q₂ : Row 4) : ((Q₁ + Q₂).coeff m).natDegree ≤ max (Q₁.coeff m).natDegree (Q₂.coeff m).natDegree := by
      rw [MvPolynomial.coeff_add]; exact Polynomial.natDegree_add_le _ _
    have hmem_case : m ∈ (K1_13_6.coefficientDerivative P).support ∨
        ∃ k : Fin 3, m ∈ (MvPolynomial.C (Polynomial.C ((k.val + 1 : ℕ) : Geom)) * MvPolynomial.X k.succ *
          MvPolynomial.pderiv k.castSucc P : Row 4).support := by
      unfold partialFlow at hm
      rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h1 | h2
      · exact Or.inl h1
      · obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum h2)
        exact Or.inr ⟨k, hk⟩
    have hdeg_of (h : m ∈ (K1_13_6.coefficientDerivative P).support ∨
        ∃ k : Fin 3, m ∈ (MvPolynomial.C (Polynomial.C ((k.val + 1 : ℕ) : Geom)) * MvPolynomial.X k.succ *
          MvPolynomial.pderiv k.castSucc P : Row 4).support) :
        m.sum (fun _ c => c) ≤ B ∧ m.sum (fun i c => i.val * c) ≤ J + 1 := by
      rcases h with hcd | ⟨k, hk⟩
      · obtain ⟨hu, _⟩ := hcd_supp m hcd
        exact ⟨(MvPolynomial.le_totalDegree hu).trans hB,
          ((Finset.le_sup (f := fun u : Fin 4 →₀ ℕ => u.sum fun i c => i.val * c) hu).trans hJ).trans (Nat.le_succ _)⟩
      · obtain ⟨u, hu, heq, _⟩ := hterm_supp k m hk
        have hb1 := congrArg (fun e : Fin 4 →₀ ℕ => e.sum fun _ c => c) heq
        rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl,
          Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl] at hb1
        have hj1 := congrArg (fun e : Fin 4 →₀ ℕ => e.sum fun i c => i.val * c) heq
        rw [Finsupp.sum_add_index' (fun _ => mul_zero _) (fun _ _ _ => mul_add _ _ _),
          Finsupp.sum_single_index (mul_zero _),
          Finsupp.sum_add_index' (fun _ => mul_zero _) (fun _ _ _ => mul_add _ _ _),
          Finsupp.sum_single_index (mul_zero _)] at hj1
        have hub : u.sum (fun _ c => c) ≤ B := (MvPolynomial.le_totalDegree hu).trans hB
        have huj : u.sum (fun i c => i.val * c) ≤ J :=
          (Finset.le_sup (f := fun e : Fin 4 →₀ ℕ => e.sum fun i c => i.val * c) hu).trans hJ
        have hkv : k.succ.val = k.castSucc.val + 1 := by simp
        simp only [mul_one] at hj1
        have hsum_j : m.sum (fun i c => i.val * c) + k.castSucc.val =
            u.sum (fun i c => i.val * c) + k.succ.val := hj1
        exact ⟨by omega, by omega⟩
    refine ⟨(hdeg_of hmem_case).1, (hdeg_of hmem_case).2, ?_⟩
    let t0 := K1_13_6.coefficientDerivative P
    let tk (k : Fin 3) : Row 4 := MvPolynomial.C (Polynomial.C ((k.val + 1 : ℕ) : Geom)) * MvPolynomial.X k.succ *
      MvPolynomial.pderiv k.castSucc P
    have hdx_t0 : (t0.coeff m).natDegree ≤ D_x := by
      by_cases hm0 : m ∈ t0.support
      · obtain ⟨hu, hd⟩ := hcd_supp m hm0; exact hd.trans (hDx m hu)
      · rw [MvPolynomial.notMem_support_iff.mp hm0, Polynomial.natDegree_zero]; exact Nat.zero_le _
    have hdx_tk (k : Fin 3) : ((tk k).coeff m).natDegree ≤ D_x := by
      by_cases hmk : m ∈ (tk k).support
      · obtain ⟨u, hu, _, hd⟩ := hterm_supp k m hmk; exact hd.trans (hDx u hu)
      · rw [MvPolynomial.notMem_support_iff.mp hmk, Polynomial.natDegree_zero]; exact Nat.zero_le _
    have hpf_eq : partialFlow P = t0 + tk 0 + tk 1 + tk 2 := by
      unfold partialFlow; rw [Fin.sum_univ_three]; dsimp only [t0, tk]; ring
    rw [hpf_eq]
    have h1 := hcoeff_le (t0 + tk 0 + tk 1) (tk 2)
    have h2 := hcoeff_le (t0 + tk 0) (tk 1)
    have h3 := hcoeff_le t0 (tk 0)
    have ht0 := hdx_t0; have ht1 := hdx_tk 0; have ht2 := hdx_tk 1; have ht3 := hdx_tk 2
    omega
  refine ⟨?_, ?_, fun m hm => (hsum_deg m hm).2.2⟩
  · rw [MvPolynomial.totalDegree]; exact Finset.sup_le fun m hm => (hsum_deg m hm).1
  · rw [indexDegree]; exact Finset.sup_le fun m hm => (hsum_deg m hm).2.1

/-- `partialFlow` raises the top active variable of a `t = 0` polynomial:
    if `P.degreeOf 3 = 0` and `0 < P.degreeOf 2 < K1.p`, then `(partialFlow P).degreeOf 3 = 1`
    and its `X 3`-leading coefficient is `3 * pderiv 2 P` (so `b(pderiv 2 P) < b(P)`!). -/
private theorem partialFlow_deg3_of_deg2 {P : Row 4} (h3 : P.degreeOf 3 = 0)
    (h2pos : 0 < P.degreeOf 2) (h2lt : P.degreeOf 2 < K1.p) :
    (partialFlow P).degreeOf 3 = 1 ∧
      ∀ H : Row 4, H ∣ partialFlow P → H.degreeOf 3 = 0 → H ∣ MvPolynomial.pderiv 2 P := by
  classical
  have _ : CharP Geom K1.p := charP_of_injective_ringHom K1_13.embed.injective K1.p
  have _ : CharP (Polynomial Geom) K1.p := charP_of_injective_ringHom (Polynomial.C_injective (R := Geom)) K1.p
  have hpd_zero : ∀ {i : Fin 4} {U : Row 4}, U.degreeOf i = 0 → MvPolynomial.pderiv i U = 0 := fun {i} {U} hi => by
    apply MvPolynomial.ext; intro m; rw [MvPolynomial.coeff_pderiv]
    have h0 : U.coeff (m + Finsupp.single i 1) = 0 := by
      by_contra hne
      have hm := MvPolynomial.mem_support_iff.mpr hne
      have hle : (m + Finsupp.single i 1 : Fin 4 →₀ ℕ) i ≤ U.degreeOf i := by
        rw [MvPolynomial.degreeOf_eq_sup]; exact Finset.le_sup (f := fun u : Fin 4 →₀ ℕ => u i) hm
      rw [Finsupp.add_apply, Finsupp.single_eq_same] at hle; omega
    rw [h0, zero_mul]; rfl
  let R : Row 4 := K1_13_6.coefficientDerivative P +
    MvPolynomial.C (Polynomial.C (1 : Geom)) * MvPolynomial.X 1 * MvPolynomial.pderiv 0 P +
    MvPolynomial.C (Polynomial.C (2 : Geom)) * MvPolynomial.X 2 * MvPolynomial.pderiv 1 P
  have hpf_eq : partialFlow P = R + MvPolynomial.C (Polynomial.C (3 : Geom)) * MvPolynomial.X 3 * MvPolynomial.pderiv 2 P := by
    unfold partialFlow; rw [Fin.sum_univ_three]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.castSucc_zero, Fin.castSucc_one,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Nat.zero_add, Nat.reduceAdd, Nat.cast_one, Nat.cast_ofNat]
    have hc2 : ((2 : Fin 3).castSucc : Fin 4) = 2 := rfl
    have hs2 : ((2 : Fin 3).succ : Fin 4) = 3 := rfl
    rw [hc2, hs2]; dsimp only [R]; ring
  have hR3 : R.degreeOf 3 = 0 := by
    have hcd3 : (K1_13_6.coefficientDerivative P).degreeOf 3 = 0 := by
      rw [MvPolynomial.degreeOf_eq_sup]; refine Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm => ?_)
      unfold K1_13_6.coefficientDerivative at hm
      obtain ⟨u, hu, hmu⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hm)
      have hmeq : m = u := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hmu)
      subst hmeq
      have hle := Finset.le_sup (f := fun v : Fin 4 →₀ ℕ => v 3) hu
      rw [← MvPolynomial.degreeOf_eq_sup] at hle; omega
    have h03 : (MvPolynomial.pderiv (0 : Fin 4) P).degreeOf 3 = 0 :=
      Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_pderiv_le _ _ _).trans h3.le)
    have h13 : (MvPolynomial.pderiv (1 : Fin 4) P).degreeOf 3 = 0 :=
      Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_pderiv_le _ _ _).trans h3.le)
    have hX1 : (MvPolynomial.C (Polynomial.C (1 : Geom)) * MvPolynomial.X (1 : Fin 4) : Row 4).degreeOf 3 = 0 :=
      Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_mul_le 3 _ _).trans (by rw [MvPolynomial.degreeOf_C, MvPolynomial.degreeOf_X]; decide))
    have hX2 : (MvPolynomial.C (Polynomial.C (2 : Geom)) * MvPolynomial.X (2 : Fin 4) : Row 4).degreeOf 3 = 0 :=
      Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_mul_le 3 _ _).trans (by rw [MvPolynomial.degreeOf_C, MvPolynomial.degreeOf_X]; decide))
    dsimp only [R]
    refine Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_add_le 3 _ _).trans (max_le ((MvPolynomial.degreeOf_add_le 3 _ _).trans (max_le hcd3.le ?_)) ?_))
    · exact (MvPolynomial.degreeOf_mul_le 3 _ _).trans (by omega)
    · exact (MvPolynomial.degreeOf_mul_le 3 _ _).trans (by omega)
  have hpd2_3 : (MvPolynomial.pderiv (2 : Fin 4) P).degreeOf 3 = 0 :=
    Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_pderiv_le _ _ _).trans h3.le)
  have hpd2_ne : MvPolynomial.pderiv (2 : Fin 4) P ≠ 0 := by
    have hP0 : P ≠ 0 := fun h0 => by rw [h0, MvPolynomial.degreeOf_zero] at h2pos; omega
    obtain ⟨m, hm, hm_eq⟩ := Finset.exists_mem_eq_sup P.support (MvPolynomial.support_nonempty.mpr hP0) (fun u : Fin 4 →₀ ℕ => u 2)
    rw [← MvPolynomial.degreeOf_eq_sup] at hm_eq
    let m' := m - Finsupp.single 2 1
    have hm'_add : m' + Finsupp.single 2 1 = m := by
      ext i; by_cases hi : i = 2
      · subst hi; simp [m']; omega
      · simp [m', Finsupp.single_eq_of_ne hi]
    intro h0
    have hc := congrArg (fun U : Row 4 => U.coeff m') h0
    rw [MvPolynomial.coeff_pderiv, hm'_add, MvPolynomial.coeff_zero] at hc
    have hmi : m' 2 + 1 = m 2 := by
      have := congrArg (fun u : Fin 4 →₀ ℕ => u 2) hm'_add; simpa using this
    rw [← Nat.cast_add_one, hmi] at hc
    have hcast : ((m 2 : ℕ) : Polynomial Geom) ≠ 0 := fun hz => by
      have hdvd := (CharP.cast_eq_zero_iff (Polynomial Geom) K1.p (m 2)).mp hz
      have := Nat.le_of_dvd (by omega) hdvd; omega
    exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hm) hcast hc
  have h3ne : ((3 : Geom) : Geom) ≠ 0 := fun h => by
    have hdvd := (CharP.cast_eq_zero_iff Geom K1.p 3).mp (by simpa using h)
    have : K1.p ≤ 3 := Nat.le_of_dvd (by decide) hdvd; revert this; decide
  have hsep_pf : separant (partialFlow P) = MvPolynomial.C (Polynomial.C (3 : Geom)) * MvPolynomial.pderiv 2 P := by
    rw [hpf_eq, separant, map_add, hpd_zero hR3, zero_add, mul_assoc, MvPolynomial.pderiv_C_mul,
      MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_self, one_mul, hpd_zero hpd2_3, mul_zero, add_zero]
  have hdeg3_eq : (partialFlow P).degreeOf 3 = 1 := by
    have hle1 : (partialFlow P).degreeOf 3 ≤ 1 := by
      rw [hpf_eq]; refine (MvPolynomial.degreeOf_add_le 3 _ _).trans (max_le (by omega) ?_)
      refine (MvPolynomial.degreeOf_mul_le 3 _ _).trans ?_
      have h1 : (MvPolynomial.C (Polynomial.C (3 : Geom)) * MvPolynomial.X (3 : Fin 4) : Row 4).degreeOf 3 ≤ 1 :=
        (MvPolynomial.degreeOf_mul_le 3 _ _).trans (by rw [MvPolynomial.degreeOf_C, MvPolynomial.degreeOf_X]; decide)
      omega
    have hge1 : 1 ≤ (partialFlow P).degreeOf 3 := by
      by_contra h0; push Not at h0
      have hpf0 : separant (partialFlow P) = 0 := hpd_zero (by omega)
      rw [hsep_pf] at hpf0
      obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hpd2_ne
      have hc := congrArg (fun U : Row 4 => U.coeff m) hpf0
      rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_zero] at hc
      exact mul_ne_zero (Polynomial.C_ne_zero.mpr h3ne) (MvPolynomial.mem_support_iff.mp hm) hc
    omega
  refine ⟨hdeg3_eq, fun H ⟨D, hD⟩ hH3 => ?_⟩
  have hsep_D : separant (partialFlow P) = H * separant D := by
    rw [hD, separant, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hpd_zero hH3, mul_zero, add_zero]
    rfl
  rw [hsep_pf] at hsep_D
  refine ⟨MvPolynomial.C (Polynomial.C (3 : Geom)⁻¹) * separant D, ?_⟩
  calc MvPolynomial.pderiv 2 P
      = MvPolynomial.C (Polynomial.C (3 : Geom)⁻¹) * (MvPolynomial.C (Polynomial.C (3 : Geom)) * MvPolynomial.pderiv 2 P) := by
          rw [← mul_assoc, ← map_mul, ← map_mul, inv_mul_cancel₀ h3ne, map_one, map_one, one_mul]
    _ = MvPolynomial.C (Polynomial.C (3 : Geom)⁻¹) * (H * separant D) := by rw [hsep_D]
    _ = H * (MvPolynomial.C (Polynomial.C (3 : Geom)⁻¹) * separant D) := by ring

/-- Recursive `liftChain`: given ANY irreducible `P : Row 4` (`1 ≤ P.totalDegree ≤ 308`,
    `indexDegree P ≤ 129`, `TrueWeightLE P 41393099`), returns a finite set of irreducible `Row 4`
    polynomials `H` with `1 ≤ (shape H).t`, `∑ H.totalDegree ≤ P.totalDegree`,
    `TrueWeightLE H 2000000000`, and for EVERY invariant prime `ZP` containing `toGeneric P`
    (with `∃ g, toGeneric g ∈ ZP ∧ toGeneric (separant g) ∉ ZP ∧ Invariant g ZP`),
    SOME `H ∈ S` satisfies `toGeneric H ∈ ZP`! -/
theorem exists_liftChain_t1 :
    ∀ (n : ℕ) (P : Row 4), Irreducible P → 1 ≤ P.totalDegree → P.totalDegree ≤ n → n ≤ 308 →
      (∀ m ∈ P.support, (P.coeff m).natDegree ≤ 41393099) →
      ∃ S : Finset (Row 4),
        (∀ H ∈ S, Irreducible H ∧ 1 ≤ (shape H).t ∧ (shape H).b ≤ P.totalDegree ∧
          (shape H).j ≤ 3 * (shape H).b ∧ K1_13.TrueWeightLE H 2000000000) ∧
        (∑ H ∈ S, H.totalDegree) ≤ P.totalDegree ∧
        (∀ ZP : Ideal GeoJets, ZP.IsPrime → toGeneric P ∈ ZP →
          (∀ g : Row 4, toGeneric g ∈ ZP → toGeneric (separant g) ∉ ZP → Invariant g ZP →
            ∃ H ∈ S, toGeneric H ∈ ZP)) := by
  classical
  intro n
  induction n with
  | zero => intro P _ h1 h0 _ _; omega
  | succ n ih =>
    intro P hP hP1 hPn hns hDx
    have hK1p : 308 < K1.p := by decide
    have htw_of_dx (H : Row 4) (hHx : ∀ m ∈ H.support, (H.coeff m).natDegree ≤ 41393099)
        (hHb : H.totalDegree ≤ 308) : K1_13.TrueWeightLE H 2000000000 := by
      intro m hm
      have h1 := hHx m hm
      have h2 : m.sum (fun i c => (133671 - i.val) * c) ≤ 133671 * 308 := by
        have htot : m.sum (fun _ c => c) ≤ 308 := (MvPolynomial.le_totalDegree hm).trans hHb
        calc m.sum (fun i c => (133671 - i.val) * c)
            ≤ m.sum (fun _ c => 133671 * c) := Finsupp.sum_le_sum fun i _ => Nat.mul_le_mul_right _ (Nat.sub_le _ _)
          _ = 133671 * m.sum (fun _ c => c) := by
              rw [Finsupp.sum_fintype _ _ (fun _ => by simp), Finsupp.sum_fintype _ _ (fun _ => by simp), Finset.mul_sum]
          _ ≤ 133671 * 308 := Nat.mul_le_mul_left _ htot
      omega
    have hj_le_3b (H : Row 4) : (shape H).j ≤ 3 * (shape H).b := by
      change indexDegree H ≤ 3 * H.totalDegree
      rw [indexDegree]; refine Finset.sup_le fun m hm => ?_
      have htot : m.sum (fun _ c => c) ≤ H.totalDegree := MvPolynomial.le_totalDegree hm
      calc m.sum (fun i c => i.val * c)
          ≤ m.sum (fun _ c => 3 * c) := Finsupp.sum_le_sum fun i _ => Nat.mul_le_mul_right _ (by omega)
        _ = 3 * m.sum (fun _ c => c) := by
            rw [Finsupp.sum_fintype _ _ (fun _ => by simp), Finsupp.sum_fintype _ _ (fun _ => by simp), Finset.mul_sum]
        _ ≤ 3 * H.totalDegree := Nat.mul_le_mul_left 3 htot
    by_cases htpos : 1 ≤ (shape P).t
    · refine ⟨{P}, fun H hH => ?_, by simp, fun ZP _ hPZ _ _ _ _ => ⟨P, Finset.mem_singleton_self P, hPZ⟩⟩
      have hHP : H = P := Finset.mem_singleton.mp hH
      rw [hHP]
      exact ⟨hP, htpos, le_rfl, hj_le_3b P, htw_of_dx P hDx (by omega)⟩
    · have hP3 : P.degreeOf 3 = 0 := by change (shape P).t = 0; omega
      -- Step to a `deg_3 = 1` lift `L` via 1, 2, or 3 applications of `partialFlow`!
      have hex_L : ∃ L : Row 4, L ≠ 0 ∧ L.degreeOf 3 = 1 ∧ L.totalDegree ≤ P.totalDegree ∧
          (∀ m ∈ L.support, (L.coeff m).natDegree ≤ 41393099) ∧
          (∀ H : Row 4, H ∣ L → H.degreeOf 3 = 0 → H.totalDegree < P.totalDegree) ∧
          (∀ ZP : Ideal GeoJets, ZP.IsPrime → toGeneric P ∈ ZP →
            ∀ g : Row 4, toGeneric g ∈ ZP → toGeneric (separant g) ∉ ZP → Invariant g ZP → toGeneric L ∈ ZP) := by
        -- Helper: `pderiv i U` has `totalDegree < U.totalDegree` when `pderiv i U ≠ 0`
        have hpd_b_lt {U : Row 4} {i : Fin 4} (h0 : MvPolynomial.pderiv i U ≠ 0) :
            (MvPolynomial.pderiv i U).totalDegree < U.totalDegree := by
          rw [MvPolynomial.totalDegree, Finset.sup_lt_iff (by
            obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr h0
            have hm' : m + Finsupp.single i 1 ∈ U.support := by
              rw [MvPolynomial.mem_support_iff] at hm ⊢; rw [MvPolynomial.coeff_pderiv] at hm
              intro hz; apply hm; rw [hz, zero_mul]
            have hle := MvPolynomial.le_totalDegree hm'
            rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl] at hle
            change 0 < U.totalDegree; omega)]
          intro m hm
          have hm' : m + Finsupp.single i 1 ∈ U.support := by
            rw [MvPolynomial.mem_support_iff] at hm ⊢; rw [MvPolynomial.coeff_pderiv] at hm
            intro hz; apply hm; rw [hz, zero_mul]
          have hle := MvPolynomial.le_totalDegree hm'
          rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl] at hle
          omega
        have hdeg_dvd_le {A B : Row 4} (hB0 : B ≠ 0) (hd : A ∣ B) : A.totalDegree ≤ B.totalDegree := by
          obtain ⟨C, rfl⟩ := hd
          have hA0 : A ≠ 0 := left_ne_zero_of_mul hB0
          have hC0 : C ≠ 0 := right_ne_zero_of_mul hB0
          have hmul := shape4_mul_eq (k := GenericField)
            (fun h => hA0 (toGen_injective (h.trans (map_zero _).symm)))
            (fun h => hC0 (toGen_injective (h.trans (map_zero _).symm)))
          rw [← map_mul, shape4_toGen, shape4_toGen, shape4_toGen] at hmul
          change (shape A).b ≤ (shape (A * C)).b; omega
        by_cases h2 : 0 < P.degreeOf 2
        · have hpf := partialFlow_xdeg_props (B := P.totalDegree) (J := indexDegree P) le_rfl le_rfl hDx
          have hd3 := partialFlow_deg3_of_deg2 hP3 h2 ((P.degreeOf_le_totalDegree 2).trans_lt (by omega))
          have hL0 : partialFlow P ≠ 0 := fun h0 => by rw [h0, MvPolynomial.degreeOf_zero] at hd3; omega
          refine ⟨partialFlow P, hL0, hd3.1, hpf.1, hpf.2.2, fun H hHL hH3 => ?_,
            fun ZP hZp hPZ g _ hsep hinv => by
              haveI := hZp; exact Koala6978.Jet4.Subcase2b.partialFlow_mem_of_invariant hsep hinv hPZ hP3⟩
          have hH_dvd : H ∣ MvPolynomial.pderiv 2 P := hd3.2 H hHL hH3
          have hpd2_ne : MvPolynomial.pderiv (2 : Fin 4) P ≠ 0 := fun h0 => by
            have hd := partialFlow_deg3_of_deg2 hP3 h2 ((P.degreeOf_le_totalDegree 2).trans_lt (by omega))
            have hH0 : H ≠ 0 := by rcases hHL with ⟨D, hD⟩; exact left_ne_zero_of_mul (hD ▸ hL0)
            -- `pderiv 2 P ≠ 0` directly from `0 < P.degreeOf 2 < K1.p`:
            have _ : CharP Geom K1.p := charP_of_injective_ringHom K1_13.embed.injective K1.p
            have _ : CharP (Polynomial Geom) K1.p := charP_of_injective_ringHom (Polynomial.C_injective (R := Geom)) K1.p
            obtain ⟨m, hm, hm_eq⟩ := Finset.exists_mem_eq_sup P.support (MvPolynomial.support_nonempty.mpr hP.ne_zero) (fun u : Fin 4 →₀ ℕ => u 2)
            rw [← MvPolynomial.degreeOf_eq_sup] at hm_eq
            let m' := m - Finsupp.single 2 1
            have hm'_add : m' + Finsupp.single 2 1 = m := by
              ext i; by_cases hi : i = 2
              · subst hi; simp [m']; omega
              · simp [m', Finsupp.single_eq_of_ne hi]
            have hc := congrArg (fun U : Row 4 => U.coeff m') h0
            rw [MvPolynomial.coeff_pderiv, hm'_add, MvPolynomial.coeff_zero] at hc
            have hmi : m' 2 + 1 = m 2 := by have := congrArg (fun u : Fin 4 →₀ ℕ => u 2) hm'_add; simpa using this
            rw [← Nat.cast_add_one, hmi] at hc
            have hcast : ((m 2 : ℕ) : Polynomial Geom) ≠ 0 := fun hz => by
              have hdvd := (CharP.cast_eq_zero_iff (Polynomial Geom) K1.p (m 2)).mp hz
              have hlt : m 2 < K1.p := by
                have := P.degreeOf_le_totalDegree 2; omega
              have := Nat.le_of_dvd (by omega) hdvd; omega
            exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hm) hcast hc
          exact (hdeg_dvd_le hpd2_ne hH_dvd).trans_lt (hpd_b_lt hpd2_ne)
        · have hP2 : P.degreeOf 2 = 0 := by omega
          have hpf1 := partialFlow_xdeg_props (B := P.totalDegree) (J := indexDegree P) le_rfl le_rfl hDx
          have hpf2 := partialFlow_xdeg_props hpf1.1 hpf1.2.1 hpf1.2.2
          have hpf3 := partialFlow_xdeg_props hpf2.1 hpf2.2.1 hpf2.2.2
          have hpd_zero : ∀ {i : Fin 4} {U : Row 4}, U.degreeOf i = 0 → MvPolynomial.pderiv i U = 0 := fun {i} {U} hi => by
            apply MvPolynomial.ext; intro m; rw [MvPolynomial.coeff_pderiv]
            have h0 : U.coeff (m + Finsupp.single i 1) = 0 := by
              by_contra hne
              have hle : (m + Finsupp.single i 1 : Fin 4 →₀ ℕ) i ≤ U.degreeOf i := by
                rw [MvPolynomial.degreeOf_eq_sup]; exact Finset.le_sup (f := fun u : Fin 4 →₀ ℕ => u i) (MvPolynomial.mem_support_iff.mpr hne)
              rw [Finsupp.add_apply, Finsupp.single_eq_same] at hle; omega
            rw [h0, zero_mul]; rfl
          have hcd_deg : ∀ {i : Fin 4} {U : Row 4}, U.degreeOf i = 0 → (K1_13_6.coefficientDerivative U).degreeOf i = 0 := fun {i} {U} hi => by
            rw [MvPolynomial.degreeOf_eq_sup]; refine Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm => ?_)
            unfold K1_13_6.coefficientDerivative at hm
            obtain ⟨u, hu, hmu⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hm)
            have hmeq : m = u := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hmu)
            subst hmeq
            have hle := Finset.le_sup (f := fun v : Fin 4 →₀ ℕ => v i) hu
            rw [← MvPolynomial.degreeOf_eq_sup] at hle; omega
          have hpf1_3 : (partialFlow P).degreeOf 3 = 0 := by
            unfold partialFlow; rw [Fin.sum_univ_three]
            have hc2 : ((2 : Fin 3).castSucc : Fin 4) = 2 := rfl
            simp only [hc2, hpd_zero hP2, mul_zero, add_zero]
            refine Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_add_le 3 _ _).trans (max_le (hcd_deg hP3).le ?_))
            refine (MvPolynomial.degreeOf_add_le 3 _ _).trans (max_le ?_ ?_)
            · refine (MvPolynomial.degreeOf_mul_le 3 _ _).trans ?_
              have h1 : (MvPolynomial.C (Polynomial.C ((0 + 1 : ℕ) : Geom)) * MvPolynomial.X (1 : Fin 4) : Row 4).degreeOf 3 = 0 :=
                Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_mul_le 3 _ _).trans (by rw [MvPolynomial.degreeOf_C, MvPolynomial.degreeOf_X]; decide))
              have h2' : (MvPolynomial.pderiv (0 : Fin 4) P).degreeOf 3 = 0 :=
                Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_pderiv_le _ _ _).trans hP3.le)
              simp only [Fin.val_zero, Fin.castSucc_zero, Fin.succ_zero_eq_one]; rw [h1, h2']
            · refine (MvPolynomial.degreeOf_mul_le 3 _ _).trans ?_
              have h1 : (MvPolynomial.C (Polynomial.C ((1 + 1 : ℕ) : Geom)) * MvPolynomial.X (2 : Fin 4) : Row 4).degreeOf 3 = 0 :=
                Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_mul_le 3 _ _).trans (by rw [MvPolynomial.degreeOf_C, MvPolynomial.degreeOf_X]; decide))
              have h2' : (MvPolynomial.pderiv (1 : Fin 4) P).degreeOf 3 = 0 :=
                Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_pderiv_le _ _ _).trans hP3.le)
              simp only [Fin.val_one, Fin.castSucc_one, Fin.succ_one_eq_two]; rw [h1, h2']
          have hpd2_pf1 : MvPolynomial.pderiv 2 (partialFlow P) = MvPolynomial.C (Polynomial.C (2 : Geom)) * MvPolynomial.pderiv 1 P := by
            unfold partialFlow; rw [Fin.sum_univ_three]
            have hc2 : ((2 : Fin 3).castSucc : Fin 4) = 2 := rfl
            simp only [hc2, hpd_zero hP2, mul_zero, add_zero, map_add, hpd_zero (hcd_deg hP2), zero_add,
              Fin.val_zero, Fin.val_one, Fin.castSucc_zero, Fin.castSucc_one, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
            have h02 : (MvPolynomial.pderiv (0 : Fin 4) P).degreeOf 2 = 0 :=
              Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_pderiv_le _ _ _).trans hP2.le)
            have h12 : (MvPolynomial.pderiv (1 : Fin 4) P).degreeOf 2 = 0 :=
              Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_pderiv_le _ _ _).trans hP2.le)
            have ht0 : MvPolynomial.pderiv (2 : Fin 4) (MvPolynomial.C (Polynomial.C ((0 + 1 : ℕ) : Geom)) * MvPolynomial.X (1 : Fin 4) * MvPolynomial.pderiv 0 P) = 0 := by
              rw [mul_assoc, MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_mul, hpd_zero h02, mul_zero, add_zero,
                MvPolynomial.pderiv_X_of_ne (by decide), zero_mul, mul_zero]
            have ht1 : MvPolynomial.pderiv (2 : Fin 4) (MvPolynomial.C (Polynomial.C ((1 + 1 : ℕ) : Geom)) * MvPolynomial.X (2 : Fin 4) * MvPolynomial.pderiv 1 P) =
                MvPolynomial.C (Polynomial.C (2 : Geom)) * MvPolynomial.pderiv 1 P := by
              rw [mul_assoc, MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_mul, hpd_zero h12, mul_zero, add_zero,
                MvPolynomial.pderiv_X_self, one_mul]; norm_num
            rw [ht0, zero_add, ht1]
          have h2ne : (2 : Geom) ≠ 0 := fun h => by
            have _ : CharP Geom K1.p := charP_of_injective_ringHom K1_13.embed.injective K1.p
            have hdvd := (CharP.cast_eq_zero_iff Geom K1.p 2).mp (by simpa using h)
            have : K1.p ≤ 2 := Nat.le_of_dvd (by decide) hdvd; revert this; decide
          by_cases h1 : 0 < P.degreeOf 1
          · have hpd1_ne : MvPolynomial.pderiv (1 : Fin 4) P ≠ 0 := by
              have _ : CharP Geom K1.p := charP_of_injective_ringHom K1_13.embed.injective K1.p
              have _ : CharP (Polynomial Geom) K1.p := charP_of_injective_ringHom (Polynomial.C_injective (R := Geom)) K1.p
              obtain ⟨m, hm, hm_eq⟩ := Finset.exists_mem_eq_sup P.support (MvPolynomial.support_nonempty.mpr hP.ne_zero) (fun u : Fin 4 →₀ ℕ => u 1)
              rw [← MvPolynomial.degreeOf_eq_sup] at hm_eq
              let m' := m - Finsupp.single 1 1
              have hm'_add : m' + Finsupp.single 1 1 = m := by
                ext i; by_cases hi : i = 1
                · subst hi; simp [m']; omega
                · simp [m', Finsupp.single_eq_of_ne hi]
              intro h0
              have hc := congrArg (fun U : Row 4 => U.coeff m') h0
              rw [MvPolynomial.coeff_pderiv, hm'_add, MvPolynomial.coeff_zero] at hc
              have hmi : m' 1 + 1 = m 1 := by have := congrArg (fun u : Fin 4 →₀ ℕ => u 1) hm'_add; simpa using this
              rw [← Nat.cast_add_one, hmi] at hc
              have hcast : ((m 1 : ℕ) : Polynomial Geom) ≠ 0 := fun hz => by
                have hdvd := (CharP.cast_eq_zero_iff (Polynomial Geom) K1.p (m 1)).mp hz
                have hlt : m 1 < K1.p := by have := P.degreeOf_le_totalDegree 1; omega
                have := Nat.le_of_dvd (by omega) hdvd; omega
              exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hm) hcast hc
            have hpf1_deg2 : 0 < (partialFlow P).degreeOf 2 := by
              by_contra h0; push Not at h0
              have h0' := hpd_zero (i := 2) (by omega : (partialFlow P).degreeOf 2 = 0)
              rw [hpd2_pf1] at h0'
              obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hpd1_ne
              have hc := congrArg (fun U : Row 4 => U.coeff m) h0'
              rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_zero] at hc
              exact mul_ne_zero (Polynomial.C_ne_zero.mpr h2ne) (MvPolynomial.mem_support_iff.mp hm) hc
            have hd3 := partialFlow_deg3_of_deg2 hpf1_3 hpf1_deg2 (((partialFlow P).degreeOf_le_totalDegree 2).trans_lt (by omega))
            have hL0 : partialFlow (partialFlow P) ≠ 0 := fun h0 => by rw [h0, MvPolynomial.degreeOf_zero] at hd3; omega
            refine ⟨partialFlow (partialFlow P), hL0, hd3.1, hpf2.1, hpf2.2.2, fun H hHL hH3 => ?_,
              fun ZP hZp hPZ g _ hsep hinv => by
                haveI := hZp
                have h1Z := Koala6978.Jet4.Subcase2b.partialFlow_mem_of_invariant hsep hinv hPZ hP3
                exact Koala6978.Jet4.Subcase2b.partialFlow_mem_of_invariant hsep hinv h1Z hpf1_3⟩
            have hH_dvd2 := hd3.2 H hHL hH3
            rw [hpd2_pf1] at hH_dvd2
            have hH_dvd1 : H ∣ MvPolynomial.pderiv 1 P := by
              obtain ⟨D, hD⟩ := hH_dvd2
              refine ⟨MvPolynomial.C (Polynomial.C (2 : Geom)⁻¹) * D, ?_⟩
              calc MvPolynomial.pderiv 1 P
                  = MvPolynomial.C (Polynomial.C (2 : Geom)⁻¹) * (MvPolynomial.C (Polynomial.C (2 : Geom)) * MvPolynomial.pderiv 1 P) := by
                      rw [← mul_assoc, ← map_mul, ← map_mul, inv_mul_cancel₀ h2ne, map_one, map_one, one_mul]
                _ = MvPolynomial.C (Polynomial.C (2 : Geom)⁻¹) * (H * D) := by rw [hD]
                _ = H * (MvPolynomial.C (Polynomial.C (2 : Geom)⁻¹) * D) := by ring
            exact (hdeg_dvd_le hpd1_ne hH_dvd1).trans_lt (hpd_b_lt hpd1_ne)
          · have hP1' : P.degreeOf 1 = 0 := by omega
            have h0 : 0 < P.degreeOf 0 := by
              obtain ⟨m, hm, hm_eq⟩ := Finset.exists_mem_eq_sup P.support (MvPolynomial.support_nonempty.mpr hP.ne_zero)
                (fun u : Fin 4 →₀ ℕ => u.sum fun _ c => c)
              rw [← MvPolynomial.totalDegree] at hm_eq
              have hm1 : m 1 = 0 := Nat.eq_zero_of_le_zero ((Finset.le_sup (f := fun u : Fin 4 →₀ ℕ => u 1) hm).trans (by rw [← MvPolynomial.degreeOf_eq_sup]; exact hP1'.le))
              have hm2 : m 2 = 0 := Nat.eq_zero_of_le_zero ((Finset.le_sup (f := fun u : Fin 4 →₀ ℕ => u 2) hm).trans (by rw [← MvPolynomial.degreeOf_eq_sup]; exact hP2.le))
              have hm3 : m 3 = 0 := Nat.eq_zero_of_le_zero ((Finset.le_sup (f := fun u : Fin 4 →₀ ℕ => u 3) hm).trans (by rw [← MvPolynomial.degreeOf_eq_sup]; exact hP3.le))
              have hsum : m.sum (fun _ c => c) = m 0 := by
                rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_four, hm1, hm2, hm3]; omega
              have hle : m 0 ≤ P.degreeOf 0 := by rw [MvPolynomial.degreeOf_eq_sup]; exact Finset.le_sup (f := fun u : Fin 4 →₀ ℕ => u 0) hm
              omega
            have hpd0_ne : MvPolynomial.pderiv (0 : Fin 4) P ≠ 0 := by
              have _ : CharP Geom K1.p := charP_of_injective_ringHom K1_13.embed.injective K1.p
              have _ : CharP (Polynomial Geom) K1.p := charP_of_injective_ringHom (Polynomial.C_injective (R := Geom)) K1.p
              obtain ⟨m, hm, hm_eq⟩ := Finset.exists_mem_eq_sup P.support (MvPolynomial.support_nonempty.mpr hP.ne_zero) (fun u : Fin 4 →₀ ℕ => u 0)
              rw [← MvPolynomial.degreeOf_eq_sup] at hm_eq
              let m' := m - Finsupp.single 0 1
              have hm'_add : m' + Finsupp.single 0 1 = m := by
                ext i; by_cases hi : i = 0
                · subst hi; simp [m']; omega
                · simp [m', Finsupp.single_eq_of_ne hi]
              intro hz0
              have hc := congrArg (fun U : Row 4 => U.coeff m') hz0
              rw [MvPolynomial.coeff_pderiv, hm'_add, MvPolynomial.coeff_zero] at hc
              have hmi : m' 0 + 1 = m 0 := by have := congrArg (fun u : Fin 4 →₀ ℕ => u 0) hm'_add; simpa using this
              rw [← Nat.cast_add_one, hmi] at hc
              have hcast : ((m 0 : ℕ) : Polynomial Geom) ≠ 0 := fun hz => by
                have hdvd := (CharP.cast_eq_zero_iff (Polynomial Geom) K1.p (m 0)).mp hz
                have hlt : m 0 < K1.p := by have := P.degreeOf_le_totalDegree 0; omega
                have := Nat.le_of_dvd (by omega) hdvd; omega
              exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hm) hcast hc
            -- `partialFlow P = coeffDeriv P + X 1 * pderiv 0 P` has `deg_2 = 0, deg_3 = 0, pderiv 1 = pderiv 0 P`!
            have hpf1_2 : (partialFlow P).degreeOf 2 = 0 := by
              unfold partialFlow; rw [Fin.sum_univ_three]
              have hc2 : ((2 : Fin 3).castSucc : Fin 4) = 2 := rfl
              have hc1 : ((1 : Fin 3).castSucc : Fin 4) = 1 := rfl
              simp only [hc2, hc1, hpd_zero hP2, hpd_zero hP1', mul_zero, add_zero]
              refine Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_add_le 2 _ _).trans (max_le (hcd_deg hP2).le ?_))
              refine (MvPolynomial.degreeOf_mul_le 2 _ _).trans ?_
              have h1' : (MvPolynomial.C (Polynomial.C ((0 + 1 : ℕ) : Geom)) * MvPolynomial.X (1 : Fin 4) : Row 4).degreeOf 2 = 0 :=
                Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_mul_le 2 _ _).trans (by rw [MvPolynomial.degreeOf_C, MvPolynomial.degreeOf_X]; decide))
              have h2' : (MvPolynomial.pderiv (0 : Fin 4) P).degreeOf 2 = 0 :=
                Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_pderiv_le _ _ _).trans hP2.le)
              simp only [Fin.val_zero, Fin.castSucc_zero, Fin.succ_zero_eq_one]; rw [h1', h2']
            have hpd1_pf1 : MvPolynomial.pderiv 1 (partialFlow P) = MvPolynomial.pderiv 0 P := by
              unfold partialFlow; rw [Fin.sum_univ_three]
              have hc2 : ((2 : Fin 3).castSucc : Fin 4) = 2 := rfl
              have hc1 : ((1 : Fin 3).castSucc : Fin 4) = 1 := rfl
              simp only [hc2, hc1, hpd_zero hP2, hpd_zero hP1', mul_zero, add_zero, map_add, hpd_zero (hcd_deg hP1'), zero_add,
                Fin.val_zero, Fin.castSucc_zero, Fin.succ_zero_eq_one]
              have h01 : (MvPolynomial.pderiv (0 : Fin 4) P).degreeOf 1 = 0 :=
                Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_pderiv_le _ _ _).trans hP1'.le)
              rw [mul_assoc, MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_mul, hpd_zero h01, mul_zero, add_zero,
                MvPolynomial.pderiv_X_self, one_mul]; simp
            have hpf_step : ∀ Q : Row 4, Q.degreeOf 3 = 0 → Q.degreeOf 2 = 0 →
                (partialFlow Q).degreeOf 3 = 0 ∧
                MvPolynomial.pderiv 2 (partialFlow Q) = MvPolynomial.C (Polynomial.C (2 : Geom)) * MvPolynomial.pderiv 1 Q := by
              intro Q hQ3 hQ2
              constructor
              · unfold partialFlow; rw [Fin.sum_univ_three]
                have hc2 : ((2 : Fin 3).castSucc : Fin 4) = 2 := rfl
                simp only [hc2, hpd_zero hQ2, mul_zero, add_zero]
                refine Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_add_le 3 _ _).trans (max_le (hcd_deg hQ3).le ?_))
                refine (MvPolynomial.degreeOf_add_le 3 _ _).trans (max_le ?_ ?_)
                · refine (MvPolynomial.degreeOf_mul_le 3 _ _).trans ?_
                  have h1' : (MvPolynomial.C (Polynomial.C ((0 + 1 : ℕ) : Geom)) * MvPolynomial.X (1 : Fin 4) : Row 4).degreeOf 3 = 0 :=
                    Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_mul_le 3 _ _).trans (by rw [MvPolynomial.degreeOf_C, MvPolynomial.degreeOf_X]; decide))
                  have h2' : (MvPolynomial.pderiv (0 : Fin 4) Q).degreeOf 3 = 0 :=
                    Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_pderiv_le _ _ _).trans hQ3.le)
                  simp only [Fin.val_zero, Fin.castSucc_zero, Fin.succ_zero_eq_one]; rw [h1', h2']
                · refine (MvPolynomial.degreeOf_mul_le 3 _ _).trans ?_
                  have h1' : (MvPolynomial.C (Polynomial.C ((1 + 1 : ℕ) : Geom)) * MvPolynomial.X (2 : Fin 4) : Row 4).degreeOf 3 = 0 :=
                    Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_mul_le 3 _ _).trans (by rw [MvPolynomial.degreeOf_C, MvPolynomial.degreeOf_X]; decide))
                  have h2' : (MvPolynomial.pderiv (1 : Fin 4) Q).degreeOf 3 = 0 :=
                    Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_pderiv_le _ _ _).trans hQ3.le)
                  simp only [Fin.val_one, Fin.castSucc_one, Fin.succ_one_eq_two]; rw [h1', h2']
              · unfold partialFlow; rw [Fin.sum_univ_three]
                have hc2 : ((2 : Fin 3).castSucc : Fin 4) = 2 := rfl
                simp only [hc2, hpd_zero hQ2, mul_zero, add_zero, map_add, hpd_zero (hcd_deg hQ2), zero_add,
                  Fin.val_zero, Fin.val_one, Fin.castSucc_zero, Fin.castSucc_one, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
                have h02 : (MvPolynomial.pderiv (0 : Fin 4) Q).degreeOf 2 = 0 :=
                  Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_pderiv_le _ _ _).trans hQ2.le)
                have h12 : (MvPolynomial.pderiv (1 : Fin 4) Q).degreeOf 2 = 0 :=
                  Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_pderiv_le _ _ _).trans hQ2.le)
                have ht0 : MvPolynomial.pderiv (2 : Fin 4) (MvPolynomial.C (Polynomial.C ((0 + 1 : ℕ) : Geom)) * MvPolynomial.X (1 : Fin 4) * MvPolynomial.pderiv 0 Q) = 0 := by
                  rw [mul_assoc, MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_mul, hpd_zero h02, mul_zero, add_zero,
                    MvPolynomial.pderiv_X_of_ne (by decide), zero_mul, mul_zero]
                have ht1 : MvPolynomial.pderiv (2 : Fin 4) (MvPolynomial.C (Polynomial.C ((1 + 1 : ℕ) : Geom)) * MvPolynomial.X (2 : Fin 4) * MvPolynomial.pderiv 1 Q) =
                    MvPolynomial.C (Polynomial.C (2 : Geom)) * MvPolynomial.pderiv 1 Q := by
                  rw [mul_assoc, MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_mul, hpd_zero h12, mul_zero, add_zero,
                    MvPolynomial.pderiv_X_self, one_mul]; norm_num
                rw [ht0, zero_add, ht1]
            have hpf2_3 : (partialFlow (partialFlow P)).degreeOf 3 = 0 := (hpf_step (partialFlow P) hpf1_3 hpf1_2).1
            have hpd2_pf2 : MvPolynomial.pderiv 2 (partialFlow (partialFlow P)) = MvPolynomial.C (Polynomial.C (2 : Geom)) * MvPolynomial.pderiv 0 P := by
              rw [(hpf_step (partialFlow P) hpf1_3 hpf1_2).2, hpd1_pf1]
            have hpf2_deg2 : 0 < (partialFlow (partialFlow P)).degreeOf 2 := by
              by_contra h0'; push Not at h0'
              have hz := hpd_zero (i := 2) (by omega : (partialFlow (partialFlow P)).degreeOf 2 = 0)
              rw [hpd2_pf2] at hz
              obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hpd0_ne
              have hc := congrArg (fun U : Row 4 => U.coeff m) hz
              rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_zero] at hc
              exact mul_ne_zero (Polynomial.C_ne_zero.mpr h2ne) (MvPolynomial.mem_support_iff.mp hm) hc
            have hd3 := partialFlow_deg3_of_deg2 hpf2_3 hpf2_deg2
              (((partialFlow (partialFlow P)).degreeOf_le_totalDegree 2).trans_lt (by omega))
            have hL0 : partialFlow (partialFlow (partialFlow P)) ≠ 0 := fun hz => by rw [hz, MvPolynomial.degreeOf_zero] at hd3; omega
            refine ⟨partialFlow (partialFlow (partialFlow P)), hL0, hd3.1, hpf3.1, hpf3.2.2, fun H hHL hH3 => ?_,
              fun ZP hZp hPZ g _ hsep hinv => by
                haveI := hZp
                have h1Z := Koala6978.Jet4.Subcase2b.partialFlow_mem_of_invariant hsep hinv hPZ hP3
                have h2Z := Koala6978.Jet4.Subcase2b.partialFlow_mem_of_invariant hsep hinv h1Z hpf1_3
                exact Koala6978.Jet4.Subcase2b.partialFlow_mem_of_invariant hsep hinv h2Z hpf2_3⟩
            have hH_dvd2 := hd3.2 H hHL hH3
            rw [hpd2_pf2] at hH_dvd2
            have hH_dvd0 : H ∣ MvPolynomial.pderiv 0 P := by
              obtain ⟨D, hD⟩ := hH_dvd2
              refine ⟨MvPolynomial.C (Polynomial.C (2 : Geom)⁻¹) * D, ?_⟩
              calc MvPolynomial.pderiv 0 P
                  = MvPolynomial.C (Polynomial.C (2 : Geom)⁻¹) * (MvPolynomial.C (Polynomial.C (2 : Geom)) * MvPolynomial.pderiv 0 P) := by
                      rw [← mul_assoc, ← map_mul, ← map_mul, inv_mul_cancel₀ h2ne, map_one, map_one, one_mul]
                _ = MvPolynomial.C (Polynomial.C (2 : Geom)⁻¹) * (H * D) := by rw [hD]
                _ = H * (MvPolynomial.C (Polynomial.C (2 : Geom)⁻¹) * D) := by ring
            exact (hdeg_dvd_le hpd0_ne hH_dvd0).trans_lt (hpd_b_lt hpd0_ne)
      obtain ⟨L, hL0, hL3, hLb, hLtw, hHlt, hLZ⟩ := hex_L
      -- Factor `L` in UFD `Row 4`: split factors into `F_t1` (`deg_3 ≥ 1`) and `F_t0` (`deg_3 = 0`, `1 ≤ b < P.totalDegree`)!
      let _ : StrongNormalizationMonoid (Row 4) := UniqueFactorizationMonoid.strongNormalizationMonoid
      let A := (UniqueFactorizationMonoid.normalizedFactors L).toFinset
      let A1 := A.filter fun H => 1 ≤ H.degreeOf 3
      let A0 := A.filter fun H => H.degreeOf 3 = 0 ∧ 1 ≤ H.totalDegree
      have hA_dvd : (∏ H ∈ A, H) ∣ L :=
        (Multiset.toFinset_prod_dvd_prod _).trans (UniqueFactorizationMonoid.prod_normalizedFactors hL0).dvd
      have hA_irr (H : Row 4) (hH : H ∈ A) : Irreducible H :=
        UniqueFactorizationMonoid.irreducible_of_normalized_factor H (Multiset.mem_toFinset.mp hH)
      have hA_sum_b : (∑ H ∈ A, H.totalDegree) ≤ L.totalDegree := by
        obtain ⟨D, hD⟩ := hA_dvd
        have hD0 : D ≠ 0 := right_ne_zero_of_mul (hD ▸ hL0)
        have hprod_deg : ∀ s : Finset (Row 4), (∀ H ∈ s, H ≠ 0) →
            (∏ H ∈ s, H).totalDegree = ∑ H ∈ s, H.totalDegree := by
          intro s; induction s using Finset.induction_on with
          | empty => intro _; simp
          | insert a s ha ihs =>
            intro hne
            rw [Finset.prod_insert ha, Finset.sum_insert ha]
            have ha0 : a ≠ 0 := hne a (Finset.mem_insert_self _ _)
            have hs0 : (∏ H ∈ s, H) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun x hx => hne x (Finset.mem_insert_of_mem hx)
            have hmul := shape4_mul_eq (k := GenericField)
              (fun h => ha0 (toGen_injective (h.trans (map_zero _).symm)))
              (fun h => hs0 (toGen_injective (h.trans (map_zero _).symm)))
            rw [← map_mul, shape4_toGen, shape4_toGen, shape4_toGen] at hmul
            change (shape (a * ∏ H ∈ s, H)).b = a.totalDegree + _
            rw [hmul.1]
            change a.totalDegree + (∏ H ∈ s, H).totalDegree = a.totalDegree + ∑ x ∈ s, x.totalDegree
            rw [ihs (fun x hx => hne x (Finset.mem_insert_of_mem hx))]
        have hPne : (∏ H ∈ A, H) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun H hH => (hA_irr H hH).ne_zero
        have hmul := shape4_mul_eq (k := GenericField)
          (fun h => hPne (toGen_injective (h.trans (map_zero _).symm)))
          (fun h => hD0 (toGen_injective (h.trans (map_zero _).symm)))
        rw [← map_mul, ← hD, shape4_toGen, shape4_toGen, shape4_toGen] at hmul
        rw [← hprod_deg A (fun H hH => (hA_irr H hH).ne_zero)]
        change (shape (∏ H ∈ A, H)).b ≤ (shape L).b; omega
      -- For each `H ∈ A0`, apply IH (`H.totalDegree < P.totalDegree ≤ n + 1`, so `H.totalDegree ≤ n`)!
      have hA0_rec (H : {x // x ∈ A0}) :
          ∃ S_H : Finset (Row 4),
            (∀ G ∈ S_H, Irreducible G ∧ 1 ≤ (shape G).t ∧ (shape G).b ≤ H.1.totalDegree ∧
              (shape G).j ≤ 3 * (shape G).b ∧ K1_13.TrueWeightLE G 2000000000) ∧
            (∑ G ∈ S_H, G.totalDegree) ≤ H.1.totalDegree ∧
            (∀ ZP : Ideal GeoJets, ZP.IsPrime → toGeneric H.1 ∈ ZP →
              ∀ g : Row 4, toGeneric g ∈ ZP → toGeneric (separant g) ∉ ZP → Invariant g ZP →
                ∃ G ∈ S_H, toGeneric G ∈ ZP) := by
        have hHf := Finset.mem_filter.mp H.2
        have hH_dvd_L : H.1 ∣ L := (Finset.dvd_prod_of_mem (fun x : Row 4 => x) hHf.1).trans hA_dvd
        have hH_lt : H.1.totalDegree < P.totalDegree := hHlt H.1 hH_dvd_L hHf.2.1
        have hH_dx : ∀ m ∈ H.1.support, (H.1.coeff m).natDegree ≤ 41393099 := by
          simpa using natDegree_pow_dvd_row4 (by decide : 0 < 1) hL0 (by simpa using hH_dvd_L) hLtw
        exact ih H.1 (hA_irr H.1 hHf.1) hHf.2.2 (by omega) (by omega) hH_dx
      choose S_H hSH_spec hSH_sum hSH_hit using hA0_rec
      let S : Finset (Row 4) := A1 ∪ A0.attach.biUnion S_H
      refine ⟨S, fun G hG => ?_, ?_, fun ZP hZp hPZ g hg hsep hinv => ?_⟩
      · rcases Finset.mem_union.mp hG with hG1 | hG0
        · have hGf := Finset.mem_filter.mp hG1
          have hGdvd : G ∣ L := (Finset.dvd_prod_of_mem (fun x : Row 4 => x) hGf.1).trans hA_dvd
          have hGb : G.totalDegree ≤ P.totalDegree :=
            ((Finset.single_le_sum (f := fun H : Row 4 => H.totalDegree) (fun _ _ => Nat.zero_le _) hGf.1).trans hA_sum_b).trans hLb
          have hGdx : ∀ m ∈ G.support, (G.coeff m).natDegree ≤ 41393099 := by
            simpa using natDegree_pow_dvd_row4 (by decide : 0 < 1) hL0 (by simpa using hGdvd) hLtw
          exact ⟨hA_irr G hGf.1, hGf.2, hGb, hj_le_3b G, htw_of_dx G hGdx (by omega)⟩
        · obtain ⟨H, _, hGH⟩ := Finset.mem_biUnion.mp hG0
          have hspec := hSH_spec H G hGH
          have hHf := Finset.mem_filter.mp H.2
          have hHlt' : H.1.totalDegree < P.totalDegree := hHlt H.1 ((Finset.dvd_prod_of_mem (fun x : Row 4 => x) hHf.1).trans hA_dvd) hHf.2.1
          exact ⟨hspec.1, hspec.2.1, hspec.2.2.1.trans hHlt'.le, hspec.2.2.2.1, hspec.2.2.2.2⟩
      · have hdisj_A : Disjoint A1 A0 := Finset.disjoint_filter.mpr fun _ _ h1 h0 => by omega
        have hsub_A : A1 ∪ A0 ⊆ A := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        calc (∑ G ∈ S, G.totalDegree)
            ≤ (∑ G ∈ A1, G.totalDegree) + (∑ G ∈ A0.attach.biUnion S_H, G.totalDegree) :=
              Koala6978.Jet4.Subcase2b.finset_sum_union_le_nat _ _ _
          _ ≤ (∑ G ∈ A1, G.totalDegree) + ∑ H ∈ A0.attach, ∑ G ∈ S_H H, G.totalDegree :=
              Nat.add_le_add_left (finset_sum_biUnion_le_nat _ _ _) _
          _ ≤ (∑ G ∈ A1, G.totalDegree) + ∑ H ∈ A0.attach, H.1.totalDegree :=
              Nat.add_le_add_left (Finset.sum_le_sum fun H _ => hSH_sum H) _
          _ = (∑ G ∈ A1, G.totalDegree) + ∑ H ∈ A0, H.totalDegree := by
              congr 1; exact Finset.sum_attach A0 (fun H => H.totalDegree)
          _ = ∑ G ∈ A1 ∪ A0, G.totalDegree := (Finset.sum_union hdisj_A).symm
          _ ≤ ∑ G ∈ A, G.totalDegree := Finset.sum_le_sum_of_subset hsub_A
          _ ≤ L.totalDegree := hA_sum_b
          _ ≤ P.totalDegree := hLb
      · have hLZ' : toGeneric L ∈ ZP := hLZ ZP hZp hPZ g hg hsep hinv
        have hprod_assoc : Associated (UniqueFactorizationMonoid.normalizedFactors L).prod L :=
          UniqueFactorizationMonoid.prod_normalizedFactors hL0
        obtain ⟨u, hu⟩ := hprod_assoc.symm
        have hu_ne : (u : Row 4) ≠ 0 := Units.ne_zero u
        have hL_eq : L * (u : Row 4) = (UniqueFactorizationMonoid.normalizedFactors L).prod := hu
        have hprod_mem : toGeneric (UniqueFactorizationMonoid.normalizedFactors L).prod ∈ ZP := by
          rw [← hL_eq]; change toGeneric (L * (u : Row 4)) ∈ ZP
          unfold toGeneric; rw [map_mul]; exact ZP.mul_mem_right _ hLZ'
        have hex_fac : ∃ H ∈ UniqueFactorizationMonoid.normalizedFactors L, toGeneric H ∈ ZP := by
          have : ∀ (M : Multiset (Row 4)), toGeneric M.prod ∈ ZP → ∃ H ∈ M, toGeneric H ∈ ZP := by
            intro M; induction M using Multiset.induction_on with
            | empty =>
              intro h1; exfalso
              have h1' : (1 : GeoJets) ∈ ZP := by simpa [toGeneric] using h1
              exact hZp.ne_top ((Ideal.eq_top_iff_one ZP).mpr h1')
            | cons a s ihM =>
              intro hm; rw [Multiset.prod_cons] at hm
              have hm' : toGeneric a * toGeneric s.prod ∈ ZP := by unfold toGeneric at hm ⊢; rwa [map_mul] at hm
              rcases hZp.mem_or_mem hm' with ha | hs
              · exact ⟨a, Multiset.mem_cons_self a s, ha⟩
              · obtain ⟨H, hH, hHZ⟩ := ihM hs; exact ⟨H, Multiset.mem_cons_of_mem hH, hHZ⟩
          exact this _ hprod_mem
        obtain ⟨H, hHM, hHZ⟩ := hex_fac
        have hHA : H ∈ A := Multiset.mem_toFinset.mpr hHM
        by_cases hH3 : 1 ≤ H.degreeOf 3
        · exact ⟨H, Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hHA, hH3⟩), hHZ⟩
        · have hHdeg1 : 1 ≤ H.totalDegree := by
            by_contra h0; push Not at h0
            have hH0deg : H.totalDegree = 0 := by omega
            have hHc : H = MvPolynomial.C (H.coeff 0) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hH0deg
            have hc0 : H.coeff 0 ≠ 0 := fun hz => (hA_irr H hHA).ne_zero (by rw [hHc, hz, map_zero])
            have hgu : IsUnit (toGeneric H) := by
              rw [hHc]; unfold toGeneric
              rw [MvPolynomial.map_C]
              exact (isUnit_iff_ne_zero.mpr (by
                have h1 : algebraMap (Polynomial Geom) GeoField (H.coeff 0) ≠ 0 := by
                  have hinj := (algebraMap GenericField GeoField).injective.comp (IsFractionRing.injective (Polynomial Geom) GenericField)
                  exact (map_ne_zero_iff _ hinj).mpr hc0
                exact h1)).map MvPolynomial.C
            exact hZp.ne_top ((Ideal.eq_top_iff_one ZP).mpr (by
              obtain ⟨v, hv⟩ := hgu
              have h1 : (1 : GeoJets) = toGeneric H * (v⁻¹ : GeoJetsˣ) := by rw [← hv, Units.mul_inv]
              rw [h1]; exact ZP.mul_mem_right _ hHZ))
          have hHA0 : H ∈ A0 := Finset.mem_filter.mpr ⟨hHA, by omega, hHdeg1⟩
          obtain ⟨G, hGS, hGZ⟩ := hSH_hit ⟨H, hHA0⟩ ZP hZp hHZ g hg hsep hinv
          exact ⟨G, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨⟨H, hHA0⟩, Finset.mem_attach _ _, hGS⟩), hGZ⟩

/-! ### Section 3: `IsKeptFactor B_PR0 (toGen F) → isPers24BShape2b` -/

private theorem not_kept_of_pr0_weff {Γ : Finset K} {s : K → Polynomial K}
    (B_PR0 : Bank4Data Γ s)
    (hPR_box : B_PR0.box = ⟨4024, 1679, 500⟩) (hPR_sym : B_PR0.symCount = 427286700047)
    (hPR_need : B_PR0.layerNeed = Koala6978.Jet4.Descent.pr714LayerNeed77) (hPR_sh : B_PR0.shift = 0)
    {F : Row 4} (hF_gen : Irreducible (toGen F))
    {b0 j0 t0 : ℕ} (hb : b0 ≤ (shape F).b) (hj : j0 ≤ (shape F).j) (ht : t0 ≤ (shape F).t)
    (hchk : checkBankWeff 0 0 1 1 b0 j0 t0 = true) :
    ¬ IsKeptFactor B_PR0 (toGen F) := by
  intro hkept
  have hchk' : Koala6978.Jet4.Subcase2bBoxUb.checkFactorFailBox4Weff B_PR0.box.b B_PR0.box.j B_PR0.box.t b0 j0 t0
      B_PR0.symCount (B_PR0.layerNeed - B_PR0.shift * B_PR0.symCount) 1 1 = true := by
    unfold checkBankWeff at hchk
    simp only [show (0 == 2) = false by decide, show (0 == 1) = false by decide] at hchk
    rw [hPR_box, hPR_sym, hPR_need, hPR_sh]; exact hchk
  have hsh := shape4_toGen F
  obtain ⟨r, k, Q', hr, hk_le, _, _, hndvd, _, _, _, ⟨u, hu0, hu_mem⟩, _⟩ :=
    exists_bank_cut_Weff B_PR0 F hF_gen le_rfl le_rfl (hsh ▸ hb) (hsh ▸ hj) (hsh ▸ ht) hchk'
  have hk1 : k + 1 ≤ r - B_PR0.shift := by
    rw [hPR_sh] at hk_le ⊢
    unfold Koala6978.Jet4.Subcase2bBoxUb.rReq Koala6978.Jet4.Subcase2bBoxUb.rReqAux at hk_le
    simp only [Nat.zero_add, Nat.add_zero, Nat.one_mul, Nat.div_one, Nat.sub_zero] at hk_le ⊢
    omega
  have hdvd_u := hkept r hr _ hu_mem
  have hdvd_k1 : (toGen F) ^ (k + 1) ∣ toGen (F ^ k * Q') := by
    obtain ⟨V, hV⟩ := (pow_dvd_pow (toGen F) hk1).trans hdvd_u
    refine ⟨u⁻¹ • V, ?_⟩
    have h1 := congrArg (u⁻¹ • ·) hV
    rw [inv_smul_smul₀ hu0, ← mul_smul_comm] at h1
    exact h1
  rw [map_mul, map_pow, pow_succ] at hdvd_k1
  obtain ⟨W, hW⟩ := hdvd_k1
  apply hndvd
  refine ⟨W, mul_left_cancel₀ (pow_ne_zero k hF_gen.ne_zero) ?_⟩
  rw [hW, mul_assoc]

/-- Every `PR@0`-kept `Row 4` factor (`1 ≤ t`) is AUTOMATICALLY `isPers24BShape2b` (all 316 shapes)! -/
theorem isPers24B_of_kept_PR0 {Γ : Finset K} {s : K → Polynomial K}
    (B_PR0 : Bank4Data Γ s)
    (hPR_box : B_PR0.box = ⟨4024, 1679, 500⟩) (hPR_sym : B_PR0.symCount = 427286700047)
    (hPR_need : B_PR0.layerNeed = Koala6978.Jet4.Descent.pr714LayerNeed77) (hPR_sh : B_PR0.shift = 0)
    {F : Row 4} (hF_gen : Irreducible (toGen F)) (hFt : 1 ≤ (shape F).t)
    (hkept : IsKeptFactor B_PR0 (toGen F)) :
    isPers24BShape2b (shape F).b (shape F).j (shape F).t = true := by
  have hsh := shape4_toGen F
  have h3t : 3 * (shape F).t ≤ (shape F).j := by
    have := shape4_three_t_le_j (toGen F); rwa [hsh] at this
  have hjt : (shape F).j - (shape F).t ≤ 2 * (shape F).b := by
    have := shape4_j_le_two_b_add_t (toGen F); rw [hsh] at this; omega
  by_contra hnot
  unfold isPers24BShape2b at hnot
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hnot
  by_cases ht4 : 4 ≤ (shape F).t
  · exact not_kept_of_pr0_weff B_PR0 hPR_box hPR_sym hPR_need hPR_sh hF_gen (by omega) (by omega) ht4 pr0_kill_t4 hkept
  · by_cases hj11 : 11 ≤ (shape F).j
    · exact not_kept_of_pr0_weff B_PR0 hPR_box hPR_sym hPR_need hPR_sh hF_gen (by omega) hj11 hFt pr0_kill_j11 hkept
    · have hbgt : Koala6978.Jet4.Subcase2bPers24BDefs.maxPersistentB24B (shape F).j < (shape F).b := by omega
      have hj_cases : (shape F).j = 3 ∨ (shape F).j = 4 ∨ (shape F).j = 5 ∨ (shape F).j = 6 ∨
          (shape F).j = 7 ∨ (shape F).j = 8 ∨ (shape F).j = 9 ∨ (shape F).j = 10 := by omega
      rcases hj_cases with h | h | h | h | h | h | h | h <;> rw [h] at hbgt
      · have : Koala6978.Jet4.Subcase2bPers24BDefs.maxPersistentB24B 3 = 38 := by decide
        exact not_kept_of_pr0_weff B_PR0 hPR_box hPR_sym hPR_need hPR_sh hF_gen (by omega) (by omega) hFt pr0_kill_j3 hkept
      · have : Koala6978.Jet4.Subcase2bPers24BDefs.maxPersistentB24B 4 = 35 := by decide
        exact not_kept_of_pr0_weff B_PR0 hPR_box hPR_sym hPR_need hPR_sh hF_gen (by omega) (by omega) hFt pr0_kill_j4 hkept
      · have : Koala6978.Jet4.Subcase2bPers24BDefs.maxPersistentB24B 5 = 32 := by decide
        exact not_kept_of_pr0_weff B_PR0 hPR_box hPR_sym hPR_need hPR_sh hF_gen (by omega) (by omega) hFt pr0_kill_j5 hkept
      · have : Koala6978.Jet4.Subcase2bPers24BDefs.maxPersistentB24B 6 = 29 := by decide
        exact not_kept_of_pr0_weff B_PR0 hPR_box hPR_sym hPR_need hPR_sh hF_gen (by omega) (by omega) hFt pr0_kill_j6 hkept
      · have : Koala6978.Jet4.Subcase2bPers24BDefs.maxPersistentB24B 7 = 26 := by decide
        exact not_kept_of_pr0_weff B_PR0 hPR_box hPR_sym hPR_need hPR_sh hF_gen (by omega) (by omega) hFt pr0_kill_j7 hkept
      · have : Koala6978.Jet4.Subcase2bPers24BDefs.maxPersistentB24B 8 = 23 := by decide
        exact not_kept_of_pr0_weff B_PR0 hPR_box hPR_sym hPR_need hPR_sh hF_gen (by omega) (by omega) hFt pr0_kill_j8 hkept
      · have : Koala6978.Jet4.Subcase2bPers24BDefs.maxPersistentB24B 9 = 18 := by decide
        exact not_kept_of_pr0_weff B_PR0 hPR_box hPR_sym hPR_need hPR_sh hF_gen (by omega) (by omega) hFt pr0_kill_j9 hkept
      · have : Koala6978.Jet4.Subcase2bPers24BDefs.maxPersistentB24B 10 = 11 := by decide
        exact not_kept_of_pr0_weff B_PR0 hPR_box hPR_sym hPR_need hPR_sh hF_gen (by omega) (by omega) hFt pr0_kill_j10 hkept

/-! ### Section 4: `w17_extract_24K22_with_150` (`W_r3 + W_150 ≤ 609` when `20 ≤ W_150 ≤ 130`) -/

private theorem finrank_le_sub_w17RectCandJ_aux {cols : Finset JetExp} {Q0 J T sym L j0 : ℕ}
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

private theorem finrank_le_sub_w17RectLb_aux {cols : Finset JetExp} {Q0 J T sym L : ℕ}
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
      have hcand (j0 : ℕ) := finrank_le_sub_w17RectCandJ_aux hcard hsub_rect hV_le hno_small (j0 := j0)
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

private theorem foldl_range_add_aux (f : ℕ → ℕ) (init n : ℕ) :
    (List.range n).foldl (fun acc i => acc + f i) init = init + ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
      Finset.sum_range_succ, Nat.add_assoc]

private theorem w17_kill_24K22_with_150_sound
    {R wr3 w150 : ℕ}
    (h150_lo : 20 ≤ w150) (h150_hi : w150 ≤ 139) (hsum_ge : 610 ≤ wr3 + w150)
    (V : ℕ → Submodule GenericField GenJets)
    (hV_le : ∀ r, V r ≤ MvPolynomial.restrictSupport GenericField (Koala6978.Jet4.Row4Bank24000.jetColumns24000 : Set JetExp))
    (hV_need : Koala6978.Jet4.Row4Bank24000.layerNeed24000 ≤ ∑ r ∈ Finset.Icc 1 R, Module.finrank GenericField ↥(V r))
    (hno_small : ∀ r, 24 ≤ r → ∀ f : GenJets, f ≠ 0 → f ∈ V r →
      w17L24K22With150 wr3 w150 r ≤ linWeight 1 7 0 (shape4 f)) :
    False := by
  let cols := Koala6978.Jet4.Row4Bank24000.jetColumns24000
  let sym := Koala6978.Jet4.Subcase2bPers24Base.S4_24000
  have hcard : cols.card = sym := Koala6978.Jet4.Row4Bank24000.jetColumns24000_card
  have hsub_rect : ∀ b0 j0' t0, b0 ≤ 28799 → j0' ≤ 13920 → t0 ≤ 4320 → box4Finset b0 j0' t0 ⊆ cols :=
    fun b0 j0' t0 hb hj ht => box4Finset_subset_jetColumns24000 hb hj ht
  have _ : Module.Finite GenericField (MvPolynomial.restrictSupport GenericField (cols : Set JetExp)) :=
    MvPolynomial.restrictSupport_finite cols.finite_toSet
  have htriv (r : ℕ) : Module.finrank GenericField ↥(V r) ≤ sym := by
    calc Module.finrank GenericField ↥(V r)
        ≤ Module.finrank GenericField (MvPolynomial.restrictSupport GenericField (cols : Set JetExp)) :=
          Submodule.finrank_mono (hV_le r)
      _ = cols.card := MvPolynomial.finrank_restrictSupport_finset (K := GenericField) cols
      _ = sym := hcard
  let m := w150 / 10
  have hm2 : 2 ≤ m := by omega
  have hm13 : m ≤ 13 := by omega
  have hw150_le : 10 * m ≤ w150 := by omega
  have hwr3_le : 601 - 10 * m ≤ wr3 := by omega
  have hchk := checkW17Kill24K22With150_ok hm2 hm13
  unfold checkW17Kill24K22With150 at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  have hchk_cut : 32160 + 7 * 13920 < w17L24K22With150 (601 - 10 * m) (10 * m) 451 := hchk.1
  have hchk_blk : w17Kill24K22With150Block (601 - 10 * m) (10 * m) 450 < Koala6978.Jet4.Row4Bank24000.layerNeed24000 := hchk.2
  clear hchk
  set w150' := 10 * m
  set wr3' := 601 - 10 * m
  have hL_mono : ∀ r₁ r₂, r₁ ≤ r₂ → w17L24K22With150 wr3' w150' r₁ ≤ w17L24K22With150 wr3 w150 r₂ := by
    intro r₁ r₂ hr
    unfold w17L24K22With150
    have h1 : ((r₁ - 22) * wr3' + 1) / 2 ≤ ((r₂ - 22) * wr3 + 1) / 2 :=
      Nat.div_le_div_right (Nat.add_le_add_right (Nat.mul_le_mul (by omega) hwr3_le) 1)
    have h2 : (r₁ - 150) * w150' ≤ (r₂ - 150) * w150 := Nat.mul_le_mul (by omega) hw150_le
    exact Nat.add_le_add h1 h2
  have hzero_gt : ∀ r, 450 < r → Module.finrank GenericField ↥(V r) = 0 := fun r hr => by
    have hbot : V r = ⊥ := by
      rw [eq_bot_iff]; intro f hfV; by_contra hf0
      have hLf := (hL_mono 451 r (by omega)).trans (hno_small r (by omega) f hf0 hfV)
      have hfj := hV_le r hfV
      have hcols_box : ∀ u ∈ cols, u.weight gradeWeight ≤ 32160 ∧ u.weight oldWeight ≤ 13920 := fun u hu => by
        have hx := Koala6978.Jet4.Row4Bank24000.jetExponents24000_finite.mem_toFinset.mp hu
        exact ⟨hx.1, hx.2.1⟩
      have hfb : (shape4 f).b ≤ 32160 := by
        simp only [shape4, MvPolynomial.totalDegree]
        refine Finset.sup_le fun u hu => ?_
        have h1 := (hcols_box u (Finset.mem_coe.mp ((MvPolynomial.mem_restrictSupport_iff GenericField).mp hfj hu))).1
        have hwg : u.weight gradeWeight = u.sum fun _ e => e := by
          rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp),
            Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_four, Fin.sum_univ_four]; simp [gradeWeight]
        exact hwg ▸ h1
      have hfj' : (shape4 f).j ≤ 13920 := by
        simp only [shape4, MvPolynomial.weightedTotalDegree]
        refine Finset.sup_le fun u hu => ?_
        have h1 := (hcols_box u (Finset.mem_coe.mp ((MvPolynomial.mem_restrictSupport_iff GenericField).mp hfj hu))).2
        have hwo : u.weight oldWeight = Finsupp.weight (fun i : Fin 4 => i.val) u := by
          rw [Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp),
            Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_four, Fin.sum_univ_four]; simp [oldWeight]
        exact hwo ▸ h1
      have hlw : linWeight 1 7 0 (shape4 f) ≤ 32160 + 7 * 13920 := by
        unfold linWeight; simp only [one_mul, zero_mul, add_zero]
        exact Nat.add_le_add hfb (Nat.mul_le_mul_left 7 hfj')
      exact absurd (lt_of_lt_of_le hchk_cut hLf) (not_lt.mpr hlw)
    rw [hbot]; exact finrank_bot _ _
  have hsub1 : Finset.Icc 1 R ⊆ Finset.Icc 1 23 ∪ Finset.Icc 24 450 ∪ Finset.Icc 451 R := by
    intro r hr; simp only [Finset.mem_Icc, Finset.mem_union] at hr ⊢; omega
  have hsum1 := (Finset.sum_le_sum_of_subset (f := fun r => Module.finrank GenericField ↥(V r)) hsub1).trans
    ((Koala6978.Jet4.Subcase2b.finset_sum_union_le_nat _ _ _).trans
      (Nat.add_le_add_right (Koala6978.Jet4.Subcase2b.finset_sum_union_le_nat _ _ _) _))
  have hlo : ∑ r ∈ Finset.Icc 1 23, Module.finrank GenericField ↥(V r) ≤ 23 * sym := by
    calc _ ≤ ∑ _ ∈ Finset.Icc 1 23, sym := Finset.sum_le_sum fun r _ => htriv r
      _ = 23 * sym := by simp
  have hhi : ∑ r ∈ Finset.Icc 451 R, Module.finrank GenericField ↥(V r) = 0 :=
    Finset.sum_eq_zero fun r hr => hzero_gt r (by have := (Finset.mem_Icc.mp hr).1; omega)
  let span := 450 - 23
  let blkTerm (i : ℕ) : ℕ :=
    let lo := (span * i) / 64
    let hi := (span * (i + 1)) / 64
    if lo < hi then
      let r_lo := 23 + lo + 1
      let L_lo := w17L24K22With150 wr3' w150' r_lo
      let lb := w17RectLb 28799 13920 4320 L_lo
      (hi - lo) * (sym - min sym lb)
    else 0
  have hblk_cov : ∀ n ≤ 64,
      ∑ r ∈ Finset.Icc 24 (23 + (span * n) / 64), Module.finrank GenericField ↥(V r) ≤
        ∑ i ∈ Finset.range n, blkTerm i := by
    intro n; induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      rw [Finset.sum_range_succ]
      set lo := (span * n) / 64
      set hi := (span * (n + 1)) / 64
      have hsub_n : Finset.Icc 24 (23 + hi) ⊆ Finset.Icc 24 (23 + lo) ∪ Finset.Icc (23 + lo + 1) (23 + hi) := by
        intro r hr; simp only [Finset.mem_Icc, Finset.mem_union] at hr ⊢; omega
      have hsp := (Finset.sum_le_sum_of_subset (f := fun r => Module.finrank GenericField ↥(V r)) hsub_n).trans
        (Koala6978.Jet4.Subcase2b.finset_sum_union_le_nat _ _ _)
      have hpiece : ∑ r ∈ Finset.Icc (23 + lo + 1) (23 + hi), Module.finrank GenericField ↥(V r) ≤ blkTerm n := by
        dsimp only [blkTerm]
        change ∑ r ∈ Finset.Icc (23 + lo + 1) (23 + hi), Module.finrank GenericField ↥(V r) ≤
          if lo < hi then (hi - lo) * (sym - min sym (w17RectLb 28799 13920 4320
            (w17L24K22With150 wr3' w150' (23 + lo + 1)))) else 0
        split_ifs with hlt
        · calc _ ≤ ∑ _ ∈ Finset.Icc (23 + lo + 1) (23 + hi),
                  (sym - min sym (w17RectLb 28799 13920 4320 (w17L24K22With150 wr3' w150' (23 + lo + 1)))) := by
                refine Finset.sum_le_sum fun r hr => ?_
                have hrf := Finset.mem_Icc.mp hr
                exact finrank_le_sub_w17RectLb_aux hcard (by decide) hsub_rect (hV_le r)
                  (fun f hf0 hfV => (hL_mono (23 + lo + 1) r hrf.1).trans (hno_small r (by omega) f hf0 hfV))
            _ = (Finset.Icc (23 + lo + 1) (23 + hi)).card *
                  (sym - min sym (w17RectLb 28799 13920 4320 (w17L24K22With150 wr3' w150' (23 + lo + 1)))) := by
                rw [Finset.sum_const, smul_eq_mul]
            _ = (hi - lo) *
                  (sym - min sym (w17RectLb 28799 13920 4320 (w17L24K22With150 wr3' w150' (23 + lo + 1)))) := by
                rw [Nat.card_Icc]; congr 1; omega
        · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
      have hih := ih (by omega)
      exact hsp.trans (Nat.add_le_add hih hpiece)
  have hmid := hblk_cov 64 le_rfl
  rw [Nat.mul_div_cancel _ (by decide : 0 < 64)] at hmid
  have hmid' : ∑ r ∈ Finset.Icc 24 450, Module.finrank GenericField ↥(V r) ≤ ∑ i ∈ Finset.range 64, blkTerm i := hmid
  have hfold : w17Kill24K22With150Block wr3' w150' 450 = 23 * sym + ∑ i ∈ Finset.range 64, blkTerm i := by
    unfold w17Kill24K22With150Block
    have hfn : (fun acc i =>
      let lo := (span * i) / 64
      let hi := (span * (i + 1)) / 64
      if lo < hi then
        let r_lo := 23 + lo + 1
        let L_lo := w17L24K22With150 wr3' w150' r_lo
        let lb := w17RectLb 28799 13920 4320 L_lo
        acc + (hi - lo) * (sym - min sym lb)
      else acc) = (fun acc i => acc + blkTerm i) := by
      funext acc i; dsimp only [blkTerm]; split_ifs <;> simp
    exact (congrArg (fun fn => (List.range 64).foldl fn (23 * sym)) hfn).trans (foldl_range_add_aux blkTerm (23 * sym) 64)
  have htot_le : ∑ r ∈ Finset.Icc 1 R, Module.finrank GenericField ↥(V r) ≤
      w17Kill24K22With150Block wr3' w150' 450 := by
    rw [hfold]
    calc ∑ r ∈ Finset.Icc 1 R, Module.finrank GenericField ↥(V r)
        ≤ (∑ r ∈ Finset.Icc 1 23, Module.finrank GenericField ↥(V r)) +
          (∑ r ∈ Finset.Icc 24 450, Module.finrank GenericField ↥(V r)) +
          (∑ r ∈ Finset.Icc 451 R, Module.finrank GenericField ↥(V r)) := hsum1
      _ = (∑ r ∈ Finset.Icc 1 23, Module.finrank GenericField ↥(V r)) +
          (∑ r ∈ Finset.Icc 24 450, Module.finrank GenericField ↥(V r)) := by rw [hhi, add_zero]
      _ ≤ 23 * sym + ∑ i ∈ Finset.range 64, blkTerm i := Nat.add_le_add hlo hmid'
  exact absurd (lt_of_le_of_lt (hV_need.trans htot_le) hchk_blk) (lt_irrefl _)

/-- Extract irreducible `Row 4` cover `fs` of `24K@22`-kept surfaces `T` disjoint from `K_150`
    (`24K@150`-kept `G_230` factors with `20 ≤ W_150 ≤ 130`), proving **`W_r3 + W_150 ≤ 609`**! -/
theorem w17_extract_24K22_with_150 {Γ : Finset K} {s : K → Polynomial K}
    (B_24K22 B_24K150 : Bank4Data Γ s)
    (h22_cols : B_24K22.cols = Koala6978.Jet4.Row4Bank24000.jetColumns24000)
    (h22_need : B_24K22.layerNeed = Koala6978.Jet4.Row4Bank24000.layerNeed24000)
    (h22_sh : B_24K22.shift = 22)
    (h150_sh : B_24K150.shift = 150)
    (h_same_U : ∀ r, B_24K22.U r = B_24K150.U r)
    (h_same_max : B_24K22.maxOrder = B_24K150.maxOrder)
    (T : Finset (Ideal GeoJets))
    (hT : ∀ ZP ∈ T, ZP.IsPrime ∧ ZP.height = 2 ∧ IsKeptSurface B_24K22 ZP)
    (K_150 : List (Row 4))
    (hK_irr : ∀ F ∈ K_150, Irreducible F ∧ Irreducible (toGen F))
    (hK_pw : K_150.Pairwise fun A B => ¬ Associated (toGen A) (toGen B))
    (hK_kept : ∀ F ∈ K_150, IsKeptFactor B_24K150 (toGen F))
    (hK_disj : ∀ F ∈ K_150, ∀ ZP ∈ T, toGeneric F ∉ ZP)
    (hW150_lo : 20 ≤ (K_150.map fun F => linWeight 1 7 0 (shape F)).sum)
    (hW150_hi : (K_150.map fun F => linWeight 1 7 0 (shape F)).sum ≤ 139) :
    ∃ fs : List (Row 4),
      (∀ F ∈ fs, Irreducible F ∧ Irreducible (toGen F)) ∧
      (fs.map fun F => linWeight 1 7 0 (shape F)).sum +
        (K_150.map fun F => linWeight 1 7 0 (shape F)).sum ≤ 609 ∧
      ∀ ZP ∈ T, ∃ F ∈ fs, toGeneric F ∈ ZP := by
  classical
  have _ : CharP Geom K1.p := charP_of_injective_ringHom K1_13.embed.injective K1.p
  have _ : CharP (Polynomial Geom) K1.p :=
    charP_of_injective_ringHom (Polynomial.C_injective (R := Geom)) K1.p
  have _ : CharP GenericField K1.p :=
    charP_of_injective_ringHom (IsFractionRing.injective (Polynomial Geom) GenericField) K1.p
  let W_150 := (K_150.map fun F => linWeight 1 7 0 (shape F)).sum
  let K_gen := K_150.map toGen
  have hK_gen_irr : ∀ p ∈ K_gen, Irreducible p := fun p hp => by
    obtain ⟨F, hF, rfl⟩ := List.mem_map.mp hp; exact (hK_irr F hF).2
  have hK_gen_pw : K_gen.Pairwise fun A B => ¬ Associated A B := List.pairwise_map.mpr hK_pw
  have hK_prod_dvd : ∀ k, ∀ f, (∀ F ∈ K_150, (toGen F) ^ k ∣ f) → (K_gen.map (fun p => p ^ k)).prod ∣ f := by
    intro k f hdvd
    have haux : ∀ l : List GenJets, (∀ p ∈ l, Irreducible p) → l.Pairwise (fun A B => ¬ Associated A B) →
        (∀ p ∈ l, p ^ k ∣ f) → (l.map (fun p => p ^ k)).prod ∣ f := by
      intro l; induction l with
      | nil => intro _ _ _; simp
      | cons a tl ih =>
        intro hi hpw hd
        rw [List.pairwise_cons] at hpw
        rw [List.map_cons, List.prod_cons]
        have ha : Irreducible a := hi a List.mem_cons_self
        have hda : a ^ k ∣ f := hd a List.mem_cons_self
        have hdtl : (tl.map (fun p => p ^ k)).prod ∣ f :=
          ih (fun p hp => hi p (List.mem_cons_of_mem _ hp)) hpw.2 (fun p hp => hd p (List.mem_cons_of_mem _ hp))
        have hcop : IsRelPrime (a ^ k) (tl.map (fun p => p ^ k)).prod := by
          have hrel_list : ∀ ls : List GenJets, (∀ q ∈ ls, IsRelPrime a q) → IsRelPrime a ls.prod := by
            intro ls; induction ls with
            | nil => intro _; exact isRelPrime_one_right
            | cons x xs ihx =>
              intro h
              rw [List.prod_cons]
              exact (h x List.mem_cons_self).mul_right (ihx fun y hy => h y (List.mem_cons_of_mem _ hy))
          refine IsRelPrime.pow_left (hrel_list _ fun q hq => ?_)
          obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hq
          exact IsRelPrime.pow_right (ha.isRelPrime_iff_not_dvd.mpr fun hab =>
            hpw.1 b hb (associated_of_dvd_dvd hab (ha.dvd_symm (hi b (List.mem_cons_of_mem _ hb)) hab)))
        exact hcop.mul_dvd hda hdtl
    exact haux K_gen hK_gen_irr hK_gen_pw (fun p hp => by obtain ⟨F, hF, rfl⟩ := List.mem_map.mp hp; exact hdvd F hF)
  have hshape4_one : shape4 (1 : GenJets) = ⟨0, 0, 0⟩ := by
    have h1 : (1 : GenJets) = toGen (1 : Row 4) := (map_one toGen).symm
    rw [h1, shape4_toGen]; simp [shape, indexDegree]
  have hK_prod_w : ∀ k, (K_gen.map (fun p => p ^ k)).prod ≠ 0 ∧
      linWeight 1 7 0 (shape4 (K_gen.map (fun p => p ^ k)).prod) = k * W_150 := fun k => by
    have haux : ∀ l : List (Row 4), (∀ F ∈ l, Irreducible (toGen F)) →
        ((l.map toGen).map (fun p => p ^ k)).prod ≠ 0 ∧
        linWeight 1 7 0 (shape4 ((l.map toGen).map (fun p => p ^ k)).prod) =
          k * (l.map fun F => linWeight 1 7 0 (shape F)).sum := by
      intro l; induction l with
      | nil => intro _; simp [hshape4_one, linWeight]
      | cons F tl ih =>
        intro hi
        have hF_irr := hi F List.mem_cons_self
        have htl := ih (fun G hG => hi G (List.mem_cons_of_mem _ hG))
        rw [List.map_cons, List.map_cons, List.prod_cons, List.map_cons, List.sum_cons]
        refine ⟨mul_ne_zero (pow_ne_zero k hF_irr.ne_zero) htl.1, ?_⟩
        have hmul := shape4_mul_eq (pow_ne_zero k hF_irr.ne_zero) htl.1
        have hpow : ∀ n, (shape4 ((toGen F) ^ n)).b = n * (shape4 (toGen F)).b ∧
            (shape4 ((toGen F) ^ n)).j = n * (shape4 (toGen F)).j := by
          intro n; induction n with
          | zero => simp [hshape4_one]
          | succ m ihm =>
            rw [pow_succ]; have hm := shape4_mul_eq (pow_ne_zero m hF_irr.ne_zero) hF_irr.ne_zero
            rw [hm.1, hm.2.1, ihm.1, ihm.2]; constructor <;> ring
        have hp := hpow k; have hshF := shape4_toGen F
        unfold linWeight at htl ⊢; rw [hmul.1, hmul.2.1, hp.1, hp.2, hshF]; linarith
    exact haux K_150 (fun F hF => (hK_irr F hF).2)
  have hK_prod_notMem : ∀ k, ∀ ZP ∈ T, (K_gen.map (fun p => p ^ k)).prod ∉ ZP.comap genToGeo := by
    intro k ZP hZP hmem
    have hZp : (ZP.comap genToGeo).IsPrime := by have _ := (hT ZP hZP).1; exact Ideal.IsPrime.comap genToGeo
    have haux : ∀ l : List (Row 4), (∀ F ∈ l, toGeneric F ∉ ZP) →
        ((l.map toGen).map (fun p => p ^ k)).prod ∉ ZP.comap genToGeo := by
      intro l; induction l with
      | nil => intro _; simp only [List.map_nil, List.prod_nil]; exact hZp.one_notMem
      | cons F tl ih =>
        intro hnot hm
        rw [List.map_cons, List.map_cons, List.prod_cons] at hm
        rcases hZp.mem_or_mem hm with hF | htl
        · exact hnot F List.mem_cons_self (by simpa [genToGeo_toGen] using hZp.mem_of_pow_mem k hF)
        · exact ih (fun G hG => hnot G (List.mem_cons_of_mem _ hG)) htl
    exact haux K_150 (fun F hF => hK_disj F hF ZP hZP) hmem
  let V : ℕ → Submodule GenericField GenJets := fun r =>
    if r ∈ Finset.Icc 1 B_24K22.maxOrder then B_24K22.U r else ⊥
  have hV_le : ∀ r, V r ≤ MvPolynomial.restrictSupport GenericField
      (Koala6978.Jet4.Row4Bank24000.jetColumns24000 : Set JetExp) := fun r f hf => by
    dsimp only [V] at hf; split_ifs at hf with hr
    · rw [MvPolynomial.mem_restrictSupport_iff, ← h22_cols]; exact B_24K22.hsupp r hr f hf
    · simp only [Submodule.mem_bot] at hf; subst hf; exact Submodule.zero_mem _
  have hV_need : Koala6978.Jet4.Row4Bank24000.layerNeed24000 ≤
      ∑ r ∈ Finset.Icc 1 B_24K22.maxOrder, Module.finrank GenericField ↥(V r) := by
    rw [← h22_need]
    refine B_24K22.hsum.trans (le_of_eq (Finset.sum_congr rfl fun r hr => ?_))
    have hVr : V r = B_24K22.U r := ite_eq_left hr
    rw [hVr, B_24K22.hfin r hr]
  have hex_g : ∃ g : GenJets, g ≠ 0 ∧ g ∈ (⨅ ZP ∈ T, ZP.comap genToGeo) ∧
      linWeight 1 7 0 (shape4 g) + W_150 ≤ 609 := by
    by_contra hno; push Not at hno
    let C_W := 610 - W_150
    have hmin : ∀ g ∈ (⨅ ZP ∈ T, ZP.comap genToGeo), g ≠ 0 → C_W ≤ linWeight 1 7 0 (shape4 g) := by
      intro g hg hg0; have := hno g hg0 hg; omega
    refine w17_kill_24K22_with_150_sound hW150_lo hW150_hi (show 610 ≤ C_W + W_150 by dsimp only [C_W]; omega) V hV_le hV_need ?_
    intro r hr24 f hf0 hfV
    dsimp only [V] at hfV; split_ifs at hfV with hr
    · have hr22 : r ∈ Finset.Icc (B_24K22.shift + 1) B_24K22.maxOrder :=
        Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp hr).2⟩
      let k150 := r - 150
      obtain ⟨q, hq⟩ := hK_prod_dvd k150 f (fun F hF => by
        by_cases hr150 : 151 ≤ r
        · have hr150_mem : r ∈ Finset.Icc (B_24K150.shift + 1) B_24K150.maxOrder :=
            Finset.mem_Icc.mpr ⟨by omega, h_same_max ▸ (Finset.mem_Icc.mp hr).2⟩
          have h := hK_kept F hF r hr150_mem f (h_same_U r ▸ hfV)
          rwa [h150_sh] at h
        · have h0 : k150 = 0 := by omega
          rw [h0, pow_zero]; exact one_dvd f)
      have hq0 : q ≠ 0 := fun h0 => hf0 (by rw [hq, h0, mul_zero])
      have hP := hK_prod_w k150
      have hmul := shape4_mul_eq hP.1 hq0
      have hr7 := r7_symbolic_power_weight_bound_K1p (k := GenericField) T
        (fun ZP => ZP.comap genToGeo)
        (fun ZP hZP => by have _ := (hT ZP hZP).1; exact Ideal.IsPrime.comap genToGeo)
        (fun ZP hZP => by rw [height_comap_genToGeo_eq (hT ZP hZP).1, (hT ZP hZP).2.1])
        (W_b := 1) (W_j := 7) (W_t := 0) (C_W := C_W) (r := r - 22)
        hmin hq0
        (fun ZP hZP => by
          have _ : ZP.IsPrime := (hT ZP hZP).1
          have _ : (ZP.comap genToGeo).IsPrime := Ideal.IsPrime.comap genToGeo
          have hsp := (hT ZP hZP).2.2 r hr22 f hfV (Ideal.IsPrime.comap genToGeo)
          rw [h22_sh, hq] at hsp
          unfold MemSymbolicPower at hsp ⊢; rw [map_mul] at hsp
          have hu : IsUnit (algebraMap GenJets (Localization.AtPrime (ZP.comap genToGeo))
              (K_gen.map (fun p => p ^ k150)).prod) :=
            IsLocalization.map_units (Localization.AtPrime (ZP.comap genToGeo))
              (⟨(K_gen.map (fun p => p ^ k150)).prod, hK_prod_notMem k150 ZP hZP⟩ : (ZP.comap genToGeo).primeCompl)
          obtain ⟨v, hv⟩ := isUnit_iff_exists_inv'.mp hu
          have hmul_m := Ideal.mul_mem_left _ v hsp
          rwa [← mul_assoc, hv, one_mul] at hmul_m)
      have hfw : linWeight 1 7 0 (shape4 f) = k150 * W_150 + linWeight 1 7 0 (shape4 q) := by
        rw [hq, ← hP.2]; unfold linWeight; rw [hmul.1, hmul.2.1]; omega
      have hr7' : ((r - 22) * C_W + 1) / 2 ≤ linWeight 1 7 0 (shape4 q) := by omega
      calc w17L24K22With150 C_W W_150 r
          = ((r - 22) * C_W + 1) / 2 + k150 * W_150 := rfl
        _ ≤ linWeight 1 7 0 (shape4 q) + k150 * W_150 := Nat.add_le_add_right hr7' _
        _ = linWeight 1 7 0 (shape4 f) := by omega
    · exfalso; simp at hfV; exact hf0 hfV
  obtain ⟨g, hg0, hg_mem, hg_w⟩ := hex_g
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
      intro _; refine ⟨[], fun _ h => (List.not_mem_nil h).elim, ?_, Associated.refl 1⟩
      simp [hshape4_one, linWeight]
    | cons p tl ih =>
      intro hpi
      have hp_irr := hpi p List.mem_cons_self
      obtain ⟨F, u, hF_irr, hu0, hF_eq, _, hF_sh⟩ := clearDenom_irred_genToRow4 hp_irr
      have hCu_unit : IsUnit (MvPolynomial.C u : GenJets) := (isUnit_iff_ne_zero.mpr hu0).map MvPolynomial.C
      have hF_ass : Associated (toGen F) p := by
        obtain ⟨u', hu'⟩ := hCu_unit
        have h1 : Associated p (toGen F) := ⟨u', by rw [hu', mul_comm, ← hF_eq]⟩
        exact h1.symm
      have hF_gen_irr : Irreducible (toGen F) := hF_ass.symm.irreducible hp_irr
      obtain ⟨fs_tl, htl_irr, htl_sum, htl_ass⟩ := ih (fun q hq => hpi q (List.mem_cons_of_mem _ hq))
      have htl_ne : tl.prod ≠ 0 := List.prod_ne_zero fun h0 => (hpi 0 (List.mem_cons_of_mem _ h0)).ne_zero rfl
      refine ⟨F :: fs_tl, fun G hG => ?_, ?_, ?_⟩
      · rcases List.mem_cons.mp hG with rfl | hG'
        · exact ⟨hF_irr, hF_gen_irr⟩
        · exact htl_irr G hG'
      · rw [List.map_cons, List.sum_cons, htl_sum, List.prod_cons]
        have hmul := shape4_mul_eq hp_irr.ne_zero htl_ne
        rw [hF_sh]; unfold linWeight; rw [hmul.1, hmul.2.1]; omega
      · rw [List.map_cons, List.prod_cons, List.prod_cons]; exact Associated.mul_mul hF_ass htl_ass
  obtain ⟨fs, hfs_irr, hfs_sum, hfs_ass⟩ := hclear_list fac_ms.toList hfac_irr
  have hprod_eq : fac_ms.toList.prod = fac_ms.prod := Multiset.prod_toList fac_ms
  have hsh_g : shape4 fac_ms.toList.prod = shape4 g := by
    rw [hprod_eq]; exact Koala6978.Jet4.Subcase2bRoute.shape4_of_associated ⟨u_fac, hu_fac⟩
  refine ⟨fs, hfs_irr, by rw [hfs_sum, hsh_g]; exact hg_w, fun ZP hZP => ?_⟩
  have hZp : (ZP.comap genToGeo).IsPrime := by have _ := (hT ZP hZP).1; exact Ideal.IsPrime.comap genToGeo
  have hgZ : g ∈ ZP.comap genToGeo := by
    have := Ideal.mem_iInf.mp hg_mem ZP; exact Ideal.mem_iInf.mp this hZP
  have hprodZ : (fs.map toGen).prod ∈ ZP.comap genToGeo := by
    have hass_g : Associated fac_ms.prod g := ⟨u_fac, hu_fac⟩
    have hd : g ∣ (fs.map toGen).prod := (hass_g.symm.trans (hprod_eq ▸ hfs_ass.symm)).dvd
    exact (ZP.comap genToGeo).mem_of_dvd hd hgZ
  have hex_mem : ∀ l : List (Row 4), (l.map toGen).prod ∈ ZP.comap genToGeo → ∃ F ∈ l, toGeneric F ∈ ZP := by
    intro l; induction l with
    | nil => intro h1; exfalso; exact hZp.one_notMem (by simpa using h1)
    | cons F tl ih =>
      intro hmem; rw [List.map_cons, List.prod_cons] at hmem
      rcases hZp.mem_or_mem hmem with hF | htl
      · exact ⟨F, List.mem_cons_self, by simpa [genToGeo_toGen] using hF⟩
      · obtain ⟨G, hG, hGZ⟩ := ih htl; exact ⟨G, List.mem_cons_of_mem _ hG, hGZ⟩
  exact hex_mem fs hprodZ

/-! ### Section 5: Exact `TrueWeightLE` under Divisibility, Basis Cuts, & Symbolic-Power Stripping -/

private def twWeight (m : Fin 4 →₀ ℕ) : ℕ :=
  m.sum (fun i a => (133671 - i.val) * a)

private def row4ToWeightedPoly : Row 4 →+* Polynomial (MvPolynomial (Fin 4) Geom) :=
  MvPolynomial.eval₂Hom (Polynomial.mapRingHom MvPolynomial.C)
    (fun i => Polynomial.C (MvPolynomial.X i) * Polynomial.X ^ (133671 - i.val))

private theorem coeff_coeff_row4ToWeightedPoly (P : Row 4) (d : ℕ) (m : Fin 4 →₀ ℕ) :
    ((row4ToWeightedPoly P).coeff d).coeff m =
      if twWeight m ≤ d then (P.coeff m).coeff (d - twWeight m) else 0 := by
  induction P using MvPolynomial.induction_on' with
  | monomial u a =>
    rw [row4ToWeightedPoly, MvPolynomial.eval₂Hom_monomial]
    have hprod : (u.prod fun i e =>
        (Polynomial.C (MvPolynomial.X i) * Polynomial.X ^ (133671 - i.val) :
          Polynomial (MvPolynomial (Fin 4) Geom)) ^ e) =
        Polynomial.C (MvPolynomial.monomial u (1 : Geom)) * Polynomial.X ^ twWeight u := by
      rw [MvPolynomial.monomial_eq, map_one, one_mul, twWeight, Finsupp.sum, Finsupp.prod, Finsupp.prod,
        map_prod, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [mul_pow, map_pow, ← pow_mul]
    rw [hprod, ← mul_assoc, mul_comm (Polynomial.mapRingHom MvPolynomial.C a), mul_assoc,
      Polynomial.coeff_C_mul, Polynomial.coeff_mul_X_pow']
    by_cases hle : twWeight u ≤ d
    · rw [ite_eq_left hle]
      change ((MvPolynomial.monomial u (1 : Geom)) *
        ((Polynomial.map MvPolynomial.C a).coeff (d - twWeight u))).coeff m = _
      rw [Polynomial.coeff_map, mul_comm, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial,
        MvPolynomial.coeff_monomial]
      by_cases hum : u = m
      · subst hum; simp [hle]
      · simp [hum]
    · rw [ite_eq_right hle, mul_zero, MvPolynomial.coeff_zero]
      by_cases hum : u = m
      · subst hum; simp [hle]
      · simp [hum]
  | add p q ihp ihq =>
    simp only [map_add, Polynomial.coeff_add, MvPolynomial.coeff_add, ihp, ihq]
    split_ifs <;> simp

private theorem row4ToWeightedPoly_injective : Function.Injective row4ToWeightedPoly := by
  intro p q h
  apply MvPolynomial.ext; intro m
  apply Polynomial.ext; intro d
  have h1 := congrArg (fun R => (R.coeff (d + twWeight m)).coeff m) h
  rw [coeff_coeff_row4ToWeightedPoly, coeff_coeff_row4ToWeightedPoly] at h1
  simpa [Nat.le_add_left, Nat.add_sub_cancel] using h1

private theorem natDegree_row4ToWeightedPoly_le_iff (P : Row 4) (D : ℕ) :
    (row4ToWeightedPoly P).natDegree ≤ D ↔ K1_13.TrueWeightLE P D := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  constructor
  · intro h m hm
    by_contra hgt
    have hgt' : D < (P.coeff m).natDegree + twWeight m := by unfold twWeight; omega
    have h0 := congrArg (fun R => R.coeff m) (h ((P.coeff m).natDegree + twWeight m) hgt')
    rw [coeff_coeff_row4ToWeightedPoly, ite_eq_left (Nat.le_add_left _ _), Nat.add_sub_cancel,
      MvPolynomial.coeff_zero] at h0
    exact Polynomial.leadingCoeff_ne_zero.mpr (MvPolynomial.mem_support_iff.mp hm) h0
  · intro h d hd
    apply MvPolynomial.ext; intro m
    rw [coeff_coeff_row4ToWeightedPoly, MvPolynomial.coeff_zero]
    split_ifs with hle
    · by_cases hm : m ∈ P.support
      · have htw : (P.coeff m).natDegree + twWeight m ≤ D := h m hm
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      · rw [MvPolynomial.notMem_support_iff.mp hm]; exact Polynomial.coeff_zero _
    · rfl

/-- Exact downward closure of `K1_13.TrueWeightLE` under divisibility in `Row 4` (`+0` loss!). -/
theorem trueWeight_of_dvd_row4 {R Q : Row 4} {D : ℕ}
    (hQ0 : Q ≠ 0) (hdvd : R ∣ Q) (hTW : K1_13.TrueWeightLE Q D) :
    K1_13.TrueWeightLE R D := by
  obtain ⟨H, rfl⟩ := hdvd
  have hR0 : R ≠ 0 := left_ne_zero_of_mul hQ0
  have hH0 : H ≠ 0 := right_ne_zero_of_mul hQ0
  have hR' : row4ToWeightedPoly R ≠ 0 := fun h => hR0 (row4ToWeightedPoly_injective (h.trans (map_zero _).symm))
  have hH' : row4ToWeightedPoly H ≠ 0 := fun h => hH0 (row4ToWeightedPoly_injective (h.trans (map_zero _).symm))
  have hQdeg : (row4ToWeightedPoly (R * H)).natDegree ≤ D := (natDegree_row4ToWeightedPoly_le_iff _ D).mpr hTW
  rw [map_mul, Polynomial.natDegree_mul hR' hH'] at hQdeg
  exact (natDegree_row4ToWeightedPoly_le_iff R D).mp (by omega)

/-- Exact `TrueWeightLE` bound on `separant F` (`TrueWeightLE F D → TrueWeightLE (separant F) D`). -/
theorem trueWeight_separant_of_le {F : Row 4} {D : ℕ} (hTW : K1_13.TrueWeightLE F D) :
    K1_13.TrueWeightLE (separant F) D := by
  intro m hm
  have hne : (separant F).coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
  have hcoef : (separant F).coeff m = (m 3 + 1 : Polynomial Geom) * F.coeff (m + Finsupp.single 3 1) := by
    change (MvPolynomial.pderiv (3 : Fin 4) F).coeff m = _
    rw [MvPolynomial.coeff_pderiv, mul_comm]
  have hm' : m + Finsupp.single (3 : Fin 4) 1 ∈ F.support := by
    rw [MvPolynomial.mem_support_iff]; intro h0; rw [h0, mul_zero] at hcoef; exact hne hcoef
  have hdeg : ((separant F).coeff m).natDegree ≤ (F.coeff (m + Finsupp.single 3 1)).natDegree := by
    rw [hcoef]
    have hnat : ((m 3 : Polynomial Geom) + 1) = Polynomial.C (((m 3 : ℕ) + 1 : ℕ) : Geom) := by simp
    rw [hnat]
    exact Polynomial.natDegree_C_mul_le _ _
  have hwt : m.sum (fun i a => (133671 - i.val) * a) ≤
      (m + Finsupp.single (3 : Fin 4) 1).sum (fun i a => (133671 - i.val) * a) := by
    rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by ring)]
    exact Nat.le_add_right _ _
  exact (Nat.add_le_add hdeg hwt).trans (hTW _ hm')

/-- Extract a coprime cut polynomial `Q₁` directly from a `Row 4` basis of `B`, preserving `TrueWeightLE`! -/
theorem exists_basis_cut_of_not_kept_tw {Γ : Finset K} {s : K → Polynomial K}
    (B : Bank4Data Γ s)
    (rg : ∀ r ∈ Finset.Icc 1 B.maxOrder, Fin (B.d r) → Row 4)
    (hspan : ∀ r (hr : r ∈ Finset.Icc 1 B.maxOrder),
      Submodule.span GenericField (Set.range (fun i => toGen (rg r hr i))) = B.U r)
    {T_tw : ℕ}
    (hrg_props : ∀ r (hr : r ∈ Finset.Icc 1 B.maxOrder) (i : Fin (B.d r)),
      rg r hr i ≠ 0 ∧ InBox (shape (rg r hr i)) B.box ∧ K1_13.TrueWeightLE (rg r hr i) T_tw ∧
      ∀ γ ∈ Γ, OrderAt (rg r hr i) (extend (s γ)) r)
    {F : Row 4} (hF : Irreducible F) (hFt : 1 ≤ (shape F).t) (hF_gen : Irreducible (toGen F))
    (hnot_kept : ¬ IsKeptFactor B (toGen F)) :
    ∃ (r k : ℕ) (Q₁ : Row 4),
      r ∈ Finset.Icc (B.shift + 1) B.maxOrder ∧ k < r - B.shift ∧
      Q₁ ≠ 0 ∧ ¬ F ∣ Q₁ ∧ InBox (shape Q₁) B.box ∧ K1_13.TrueWeightLE Q₁ T_tw ∧
      (∀ γ ∈ Γ, atJet (separant F) (extend (s γ)) ≠ 0 → OrderAt Q₁ (extend (s γ)) (B.shift + 1)) ∧
      toGen (F ^ k * Q₁) ∈ B.U r := by
  unfold IsKeptFactor at hnot_kept; push_neg at hnot_kept
  obtain ⟨r, hr, P, hPU, hnot_dvd⟩ := hnot_kept
  have hr1 : r ∈ Finset.Icc 1 B.maxOrder := Finset.mem_Icc.mpr
    ⟨by have := (Finset.mem_Icc.mp hr).1; omega, (Finset.mem_Icc.mp hr).2⟩
  have hex_i : ∃ i : Fin (B.d r), ¬ (toGen F) ^ (r - B.shift) ∣ toGen (rg r hr1 i) := by
    by_contra hall; push_neg at hall
    rw [← hspan r hr1] at hPU
    have hdiv : ∀ Q ∈ Submodule.span GenericField (Set.range (fun i => toGen (rg r hr1 i))),
        (toGen F) ^ (r - B.shift) ∣ Q := by
      intro Q hQ
      refine Submodule.span_induction (fun x hx => ?_) (dvd_zero _) (fun _ _ _ _ h1 h2 => dvd_add h1 h2)
        (fun a _ _ h1 => by rw [MvPolynomial.smul_eq_C_mul]; exact dvd_mul_of_dvd_right h1 _) hQ
      rcases hx with ⟨i, rfl⟩; exact hall i
    exact hnot_dvd (hdiv P hPU)
  obtain ⟨i, hi_ndvd⟩ := hex_i
  obtain ⟨h0, hbox, htw, hord⟩ := hrg_props r hr1 i
  obtain ⟨k, Q₁, heq, hndvd⟩ := exists_pow_mul_not_dvd_row4 hF hFt h0
  have hQ₁0 : Q₁ ≠ 0 := fun hq => h0 (by rw [heq, hq, mul_zero])
  have hk_lt : k < r - B.shift := by
    by_contra hge
    have hle : r - B.shift ≤ k := by omega
    apply hi_ndvd
    have hd : F ^ (r - B.shift) ∣ rg r hr1 i := by
      rw [heq]; exact (pow_dvd_pow F hle).trans (dvd_mul_right _ _)
    rw [← map_pow]; exact map_dvd toGen hd
  have hQ₁_dvd : Q₁ ∣ rg r hr1 i := ⟨F ^ k, by rw [heq, mul_comm]⟩
  have hQ₁_box : InBox (shape Q₁) B.box := by
    have hmul := shape4_mul_eq (k := GenericField) (pow_ne_zero k hF_gen.ne_zero)
      (fun hq => hQ₁0 (toGen_injective (hq.trans (map_zero _).symm)))
    rw [← map_pow, ← map_mul, ← heq, shape4_toGen, shape4_toGen, shape4_toGen] at hmul
    rcases hbox with ⟨hbb, hbj, hbt⟩
    rcases hmul with ⟨hmb, hmj, hmt⟩
    exact ⟨by omega, by omega, by omega⟩
  have hQ₁_tw : K1_13.TrueWeightLE Q₁ T_tw := trueWeight_of_dvd_row4 h0 hQ₁_dvd htw
  have hQ₁_ord : ∀ γ ∈ Γ, atJet (separant F) (extend (s γ)) ≠ 0 → OrderAt Q₁ (extend (s γ)) (B.shift + 1) := by
    intro γ hγ hsep
    have h1 := hord γ hγ; rw [heq] at h1
    have ho := Koala6978.Jet4.Subcase2bSing.orderAt_div_pow_ge (M := 1) h1 (not_orderAt_two_of_separant_ne_zero hsep)
    exact orderAt_mono_aux ho (by omega)
  have hmemU : toGen (F ^ k * Q₁) ∈ B.U r := by
    rw [← heq, ← hspan r hr1]; exact Submodule.subset_span ⟨i, rfl⟩
  exact ⟨r, k, Q₁, hr, hk_lt, hQ₁0, hndvd, hQ₁_box, hQ₁_tw, hQ₁_ord, hmemU⟩

/-- **5-Line Symbolic-Power Stripping via `orderAtPrimeGen`:**
    if `IsKeptSurface B W`, `toGeneric F ∈ W`, `toGeneric (separant F) ∉ W`, and
    `toGen (F ^ k * Q₁) ∈ B.U r` (`k < r - B.shift`), then `toGeneric Q₁ ∈ W`! -/
theorem mem_of_pow_mul_mem_U_of_kept {Γ : Finset K} {s : K → Polynomial K}
    {B : Bank4Data Γ s} {W : Ideal GeoJets} (hWp : W.IsPrime) (hWht : W.height = 2)
    (hkept : IsKeptSurface B W)
    {F Q₁ : Row 4} (hF0 : F ≠ 0) (hQ₁0 : Q₁ ≠ 0)
    (hFW : toGeneric F ∈ W) (hsepW : toGeneric (separant F) ∉ W)
    {r k : ℕ} (hr : r ∈ Finset.Icc (B.shift + 1) B.maxOrder) (hk : k < r - B.shift)
    (hU : toGen (F ^ k * Q₁) ∈ B.U r) :
    toGeneric Q₁ ∈ W := by
  let P := W.comap genToGeo
  haveI : W.IsPrime := hWp
  haveI : P.IsPrime := Ideal.comap_isPrime genToGeo W
  have hPht : P.height = 2 := by rw [height_comap_genToGeo_eq hWp, hWht]
  have hFg0 : toGen F ≠ 0 := fun h => hF0 (toGen_injective (h.trans (map_zero _).symm))
  have hQg0 : toGen Q₁ ≠ 0 := fun h => hQ₁0 (toGen_injective (h.trans (map_zero _).symm))
  have hmem_sym := hkept r hr (toGen (F ^ k * Q₁)) hU ‹P.IsPrime›
  have hord_ge : r - B.shift ≤ orderAtPrimeGen P (toGen (F ^ k * Q₁)) :=
    orderAtPrimeGen_ge_of_mem_symPow P (r - B.shift) _
      (by rw [map_mul, map_pow]; exact mul_ne_zero (pow_ne_zero k hFg0) hQg0) hmem_sym
  have hsep_notP : toGen (separant F) ∉ P := fun h => hsepW (by simpa [P, genToGeo_toGen] using h)
  have hsep_eq : MvPolynomial.pderiv (3 : Fin 4) (toGen F) = toGen (separant F) := by
    change MvPolynomial.pderiv (3 : Fin 4) (MvPolynomial.map (algebraMap (Polynomial Geom) GenericField) F) =
      MvPolynomial.map (algebraMap (Polynomial Geom) GenericField) (MvPolynomial.pderiv (3 : Fin 4) F)
    rw [MvPolynomial.pderiv_map]
  have hsep_ne0 : MvPolynomial.pderiv (3 : Fin 4) (toGen F) ≠ 0 := fun h =>
    hsep_notP (by rw [← hsep_eq, h]; exact P.zero_mem)
  have hordF_le : orderAtPrimeGen P (toGen F) ≤ 1 := by
    have hp := orderAtPrimeGen_pderiv_ge P (3 : Fin 4) hFg0 hsep_ne0
    rw [hsep_eq, orderAtPrimeGen_zero_of_not_mem P hsep_notP] at hp; omega
  have hord_pow : ∀ m, orderAtPrimeGen P ((toGen F) ^ m) = m * orderAtPrimeGen P (toGen F) := by
    intro m; induction m with
    | zero =>
      simp only [pow_zero, zero_mul]
      exact orderAtPrimeGen_zero_of_not_mem P (Ideal.IsPrime.one_notMem ‹P.IsPrime›)
    | succ m ih =>
      rw [pow_succ, orderAtPrimeGen_mul P hPht (pow_ne_zero m hFg0) hFg0, ih, Nat.succ_mul]
  rw [map_mul, map_pow, orderAtPrimeGen_mul P hPht (pow_ne_zero k hFg0) hQg0, hord_pow] at hord_ge
  have hordQ_pos : 1 ≤ orderAtPrimeGen P (toGen Q₁) := by
    have : k * orderAtPrimeGen P (toGen F) ≤ k := by nlinarith
    omega
  by_contra hnotW
  have hnotP : toGen Q₁ ∉ P := fun h => hnotW (by simpa [P, genToGeo_toGen] using h)
  rw [orderAtPrimeGen_zero_of_not_mem P hnotP] at hordQ_pos; omega

/-! ### Section 6: Pure-BVP `G_230 \ T1` Single-Factor Handler & 5 Subcase Corollaries -/

theorem g230_pure_bvp_factor_bound_77 {w_msg : I → K} {Γ Γ_F : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w_msg Γ s) (hsub : Γ_F ⊆ Γ)
    (B_cut B_out : Bank4Data Γ s)
    {c1 c_out : BJHCap} {l1 lZ : ℕ}
    (hBcut_b : B_cut.box.b = c1.1) (hBcut_j : B_cut.box.j = c1.2.1) (hc1_t0 : c1.2.2 = 0)
    (hBcut_ch : B_cut.box.j ≤ B_cut.box.b) (hBcut_pos : 1 ≤ B_cut.box.b ∧ 1 ≤ B_cut.box.j)
    (hBcut_bcap : B_cut.box.b ≤ 35000) (hBcut_sh : B_cut.shift + 1 = l1)
    (hBout_b : B_out.box.b = c_out.1) (hBout_j : B_out.box.j = c_out.2.1)
    (hch_out : Chamber3 c_out) (hc_out_t0 : c_out.2.2 = 0)
    (hc_out_pos : 1 ≤ c_out.1 ∧ 1 ≤ c_out.2.1) (hBout_sh : B_out.shift + 1 = lZ)
    {F : Row 4} (hF : Irreducible F) (hF_gen : Irreducible (toGen F))
    {Q₁ : Row 4} (hproper₁ : ¬ F ∣ Q₁) (hQ₁box : InBox (shape Q₁) B_cut.box)
    (hQ₁ord : ∀ γ ∈ Γ_F, atJet (separant F) (extend (s γ)) ≠ 0 → OrderAt Q₁ (extend (s γ)) l1)
    {b1 j1 t1 : ℕ} (hF_box : InBox (shape F) ⟨b1, j1, t1⟩)
    (ht1 : 1 ≤ (shape F).t) (hb1_cap : b1 ≤ 109) (hj1_cap : j1 ≤ 18) (ht1_ge : 1 ≤ t1) (h3t1 : 3 * t1 ≤ j1)
    (hon : ∀ γ ∈ Γ_F, atJet F (extend (s γ)) = 0) :
    ∃ Γ_keep : Finset K, Γ_keep ⊆ Γ_F ∧
      (Γ_F \ Γ_keep).card ≤ g230PureBvpCost b1 j1 t1 c1 l1 c_out lZ ∧
      ∀ γ ∈ Γ_keep, ∃ W : Ideal GeoJets, W.IsPrime ∧ W.height = 2 ∧
        IsGeoKeptSurface B_out W ∧ W ≤ markIdeal (extend (s γ)) ∧
        (intersectionIdeal F (separant F) ≤ W ∨ intersectionIdeal F Q₁ ≤ W) := by
  classical
  have hshF := shape4_toGen F
  have h3tF : 3 * (shape F).t ≤ (shape F).j := by have := shape4_three_t_le_j (toGen F); rwa [hshF] at this
  have hjtF : (shape F).j - (shape F).t ≤ 2 * (shape F).b := by
    have := shape4_j_le_two_b_add_t (toGen F); rw [hshF] at this; omega
  have hb1 : 1 ≤ b1 := by
    have hFb1 : 1 ≤ (shape F).b := by omega
    exact hFb1.trans hF_box.1
  have hj3 : 3 ≤ j1 := by omega
  have hK1p : 2000000000 < K1.p := by decide
  have hj_lt : j1 < K1.p := by omega
  have ht_lt : t1 < K1.p := by omega
  have hproper_sep : ¬ F ∣ separant F :=
    not_dvd_separant_of_irred_aux hF ht1 (lt_of_le_of_lt hF_box.2.2 ht_lt)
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
  let S_keep_sep := (intersectionIdeal F (separant F)).minimalPrimesFinset.filter fun W => IsGeoKeptSurface B_out W
  let S_keep_Q₁ := (intersectionIdeal F Q₁).minimalPrimesFinset.filter fun W => IsGeoKeptSurface B_out W
  let Γ_keep := Γ_F.filter fun γ => ∃ W ∈ S_keep_sep ∪ S_keep_Q₁, W ≤ markIdeal (extend (s γ))
  let Γ_rem := Γ_F \ Γ_keep
  have hrem_sub : Γ_rem ⊆ Γ_F := Finset.sdiff_subset
  let Γ_sing := Γ_rem.filter fun γ => atJet (separant F) (extend (s γ)) = 0
  let Γ_reg := Γ_rem.filter fun γ => atJet (separant F) (extend (s γ)) ≠ 0
  let S_sing := (intersectionIdeal F (separant F)).minimalPrimesFinset.filter fun W => ¬ IsGeoKeptSurface B_out W
  have hsing_card : Γ_sing.card ≤
      pureSingCost b1 j1 t1 (max (max b1 j1) (max (j1 + 1) 5), max j1 4, 0) c_out lZ 1 := by
    refine pure_sing_bound_77 hm ((Finset.filter_subset _ _).trans (hrem_sub.trans hsub)) hF hF_box
      ht1 hj_lt hb1 hj3 ht1_ge h3t1
      (fun γ hγ => hon γ (hrem_sub (Finset.mem_filter.mp hγ).1))
      (fun γ hγ => (Finset.mem_filter.mp hγ).2)
      hch_out hc_out_t0 (by omega) le_rfl S_sing (Finset.filter_subset _ _)
      (fun γ hγ => by
        have hγR := (Finset.mem_filter.mp hγ).1
        have hγF := hrem_sub hγR
        have hnotK : γ ∉ Γ_keep := (Finset.mem_sdiff.mp hγR).2
        have _ : (markIdeal (extend (s γ))).IsPrime := RingHom.ker_isPrime _
        have hIJ : intersectionIdeal F (separant F) ≤ markIdeal (extend (s γ)) := by
          rw [intersectionIdeal, Ideal.span_le]; intro x hx
          rcases Set.mem_insert_iff.mp hx with rfl | hx'
          · exact K1_13_6_1.mem_markIdeal.mpr (hon γ hγF)
          · rw [Set.mem_singleton_iff.mp hx']; exact K1_13_6_1.mem_markIdeal.mpr (Finset.mem_filter.mp hγ).2
        obtain ⟨W, hWm, hWle⟩ := Ideal.exists_minimalPrimes_le hIJ
        exact ⟨W, Finset.mem_filter.mpr ⟨Ideal.mem_minimalPrimesFinset.mpr hWm, fun hk =>
          hnotK (Finset.mem_filter.mpr ⟨hγF, W, Finset.mem_union_left _ (Finset.mem_filter.mpr
            ⟨Ideal.mem_minimalPrimesFinset.mpr hWm, hk⟩), hWle⟩)⟩, hWle⟩)
      (fun W hWin _ => by
        have hWf := Finset.mem_filter.mp hWin
        have hWm := Ideal.mem_minimalPrimesFinset.mp hWf.1
        obtain ⟨Q_Z, hQb, hQnot, hQord⟩ := not_isGeoKeptSurface_cut_rung B_out hWf.2
        have hQb1 : (shape Q_Z).b ≤ c_out.1 := hBout_b ▸ hQb.1
        have hQb2 : (shape Q_Z).j ≤ c_out.2.1 := hBout_j ▸ hQb.2.1
        rw [hBout_sh] at hQord
        exact ⟨((Koala6978.Jet4.Descent.cutCycle_bounds_77 hF ht1 hproper_sep).1 W hWm).2.1,
          Q_Z, hQb1, hQb2, hQnot, fun γ hγ _ => hQord γ (hsub (hrem_sub (Finset.mem_filter.mp hγ).1))⟩)
  let p_f : Shape := ⟨max b1 j1, j1, t1⟩
  have hp_f : K1_13_7_1.Chamber p_f := ⟨le_max_right _ _, h3t1⟩
  have hreg_card := Koala6978.Jet4.Subcase2b5D.bkk_4cut_gen_5D_bvp
    (hm.mono ((Finset.filter_subset _ _).trans (hrem_sub.trans hsub)))
    F hF ht1 (p_f := p_f) (p_g := p_f) hp_f ht1_ge ⟨hF_box.1.trans (le_max_left _ _), hF_box.2.1, hF_box.2.2⟩
    (fun γ hγ => hon γ (hrem_sub (Finset.mem_filter.mp hγ).1))
    Q₁ hproper₁ (q₁ := B_cut.box) hBcut_pos hBcut_ch hQ₁box (l₁ := l1) (by omega)
    false true false
    (fun γ hγ => hQ₁ord γ (hrem_sub (Finset.mem_filter.mp hγ).1) (Finset.mem_filter.mp hγ).2)
    (by dsimp [p_f]; have h1 : max b1 j1 ≤ 109 := by omega
        have h2 : 109 * 35000 < K1.p := by decide
        exact lt_of_le_of_lt (Nat.mul_le_mul h1 hBcut_bcap) h2)
    c_out hch_out hc_out_t0 hc_out_pos (lZ := lZ) (by omega)
    S_keep_Q₁ (by simp) (by simp)
    (fun γ hγ W hW hWle => by
      have hγR := (Finset.mem_filter.mp hγ).1
      exact (Finset.mem_sdiff.mp hγR).2 (Finset.mem_filter.mpr ⟨hrem_sub hγR, W, Finset.mem_union_right _ hW, hWle⟩))
    (fun _ => F)
    (fun W hWm _ ⟨γ, hγ, hWle⟩ => by
      have hγf := Finset.mem_filter.mp hγ
      refine ⟨⟨hF_box.1.trans (le_max_left _ _), hF_box.2.1, hF_box.2.2⟩,
        (Ideal.mem_minimalPrimesFinset.mp hWm).1.2 (Ideal.subset_span (Set.mem_insert _ _)),
        fun hsepW => hγf.2 (K1_13_6_1.mem_markIdeal.mp (hWle hsepW)),
        fun γ' hγ' _ => ⟨hon γ' (hrem_sub (Finset.mem_filter.mp hγ').1), (Finset.mem_filter.mp hγ').2⟩⟩)
    (fun W hWm hWnot _ _ => by
      have hnot_geo : ¬ IsGeoKeptSurface B_out W := fun hk => hWnot (Finset.mem_filter.mpr ⟨hWm, hk⟩)
      obtain ⟨Q_Z, hQb, hQnot, hQord⟩ := not_isGeoKeptSurface_cut_rung B_out hnot_geo
      have hQb1 : (shape Q_Z).b ≤ c_out.1 := hBout_b ▸ hQb.1
      have hQb2 : (shape Q_Z).j ≤ c_out.2.1 := hBout_j ▸ hQb.2.1
      rw [hBout_sh] at hQord
      exact Or.inl ⟨rfl, Q_Z, hQb1, hQb2, hQnot, fun γ hγ _ => hQord γ (hsub (hrem_sub (Finset.mem_filter.mp hγ).1))⟩)
  dsimp only [p_f] at hreg_card
  rw [hBcut_b, hBcut_j] at hreg_card
  have hc1_eq : (c1.1, c1.2.1, 0) = c1 := by
    rcases c1 with ⟨a, b, c⟩; dsimp only at hc1_t0; subst hc1_t0; rfl
  have hcov_rem : Γ_rem ⊆ Γ_sing ∪ Γ_reg := fun γ hγ => by
    by_cases hs : atJet (separant F) (extend (s γ)) = 0
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hγ, hs⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hγ, hs⟩)
  have htot := (Finset.card_le_card hcov_rem).trans (Finset.card_union_le _ _)
  refine ⟨Γ_keep, Finset.filter_subset _ _, ?_, ?_⟩
  · unfold g230PureBvpCost
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and, add_zero, decide_eq_true_eq] at hreg_card ⊢
    rw [hc1_eq] at hreg_card
    rw [add_comm]
    exact htot.trans (Nat.add_le_add hsing_card hreg_card)
  · intro γ hγ
    obtain ⟨W, hWm, hWle⟩ := (Finset.mem_filter.mp hγ).2
    rcases Finset.mem_union.mp hWm with hWs | hWq
    · have hWf := Finset.mem_filter.mp hWs
      have hmin := Ideal.mem_minimalPrimesFinset.mp hWf.1
      exact ⟨W, hmin.isPrime, K1_13_6_1_2.pair_height
        (fun hz => hF.ne_zero (K1_13_7_2_1.geometric_injective 4 (by simpa [toGeneric] using hz))) hrel_sep hmin,
        hWf.2, hWle, Or.inl hmin.1.2⟩
    · have hWf := Finset.mem_filter.mp hWq
      have hmin := Ideal.mem_minimalPrimesFinset.mp hWf.1
      exact ⟨W, hmin.isPrime, K1_13_6_1_2.pair_height
        (fun hz => hF.ne_zero (K1_13_7_2_1.geometric_injective 4 (by simpa [toGeneric] using hz))) hrel₁ hmin,
        hWf.2, hWle, Or.inr hmin.1.2⟩

/-- Case 2a (`¬PR0, 8K@60 ∧ ¬8K@30`, `cPR, 1 → c8K, 31`): `≤ 248 B * W17`. -/
theorem g230_2a_bound_77 {w_msg : I → K} {Γ Γ_F : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w_msg Γ s) (hsub : Γ_F ⊆ Γ)
    (B_PR0 B_8K30 : Bank4Data Γ s)
    (hPR_b : B_PR0.box.b = 4024) (hPR_j : B_PR0.box.j = 1679) (hPR_sh : B_PR0.shift = 0)
    (h8K_b : B_8K30.box.b = 10667) (h8K_j : B_8K30.box.j = 4667) (h8K_sh : B_8K30.shift = 30)
    {F : Row 4} (hF : Irreducible F) (hF_gen : Irreducible (toGen F))
    {Q₁ : Row 4} (hproper₁ : ¬ F ∣ Q₁) (hQ₁box : InBox (shape Q₁) B_PR0.box)
    (hQ₁ord : ∀ γ ∈ Γ_F, atJet (separant F) (extend (s γ)) ≠ 0 → OrderAt Q₁ (extend (s γ)) 1)
    (ht1 : 1 ≤ (shape F).t) (hw : (shape F).b + 7 * (shape F).j ≤ 130)
    (hon : ∀ γ ∈ Γ_F, atJet F (extend (s γ)) = 0) :
    ∃ Γ_keep : Finset K, Γ_keep ⊆ Γ_F ∧
      (Γ_F \ Γ_keep).card ≤ 248000000000 * ((shape F).b + 7 * (shape F).j) ∧
      ∀ γ ∈ Γ_keep, ∃ W : Ideal GeoJets, W.IsPrime ∧ W.height = 2 ∧
        IsGeoKeptSurface B_8K30 W ∧ W ≤ markIdeal (extend (s γ)) ∧
        (intersectionIdeal F (separant F) ≤ W ∨ intersectionIdeal F Q₁ ≤ W) := by
  have hshF := shape4_toGen F
  have h3t : 3 * (shape F).t ≤ (shape F).j := by have := shape4_three_t_le_j (toGen F); rwa [hshF] at this
  have hjt : (shape F).j - (shape F).t ≤ 2 * (shape F).b := by
    have := shape4_j_le_two_b_add_t (toGen F); rw [hshF] at this; omega
  obtain ⟨b1, j1, t1, hb, hj, ht, hb109, hj18, h3t1, ht1_ge, hrate⟩ :=
    g230PureBvp_2a_tile ht1 h3t (by omega) hjt hw
  obtain ⟨Γ_keep, hsubK, hcard, hcov⟩ := g230_pure_bvp_factor_bound_77 hm hsub B_PR0 B_8K30
    (c1 := (4024, 1679, 0)) (c_out := (10667, 4667, 0)) (l1 := 1) (lZ := 31)
    hPR_b hPR_j rfl (by omega) (by omega) (by omega) (by omega)
    h8K_b h8K_j ⟨by decide, by decide⟩ rfl (by decide) (by omega)
    hF hF_gen hproper₁ hQ₁box hQ₁ord ⟨hb, hj, ht⟩ ht1 hb109 hj18 ht1_ge h3t1 hon
  exact ⟨Γ_keep, hsubK, hcard.trans hrate, hcov⟩

/-- Case 2b (`¬PR0, 8K@30`, `cPR, 1 → c24K, 23`): `≤ 913 B * W17`. -/
theorem g230_2b_bound_77 {w_msg : I → K} {Γ Γ_F : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w_msg Γ s) (hsub : Γ_F ⊆ Γ)
    (B_PR0 B_24K22 : Bank4Data Γ s)
    (hPR_b : B_PR0.box.b = 4024) (hPR_j : B_PR0.box.j = 1679) (hPR_sh : B_PR0.shift = 0)
    (h24_b : B_24K22.box.b = 32160) (h24_j : B_24K22.box.j = 13920) (h24_sh : B_24K22.shift = 22)
    {F : Row 4} (hF : Irreducible F) (hF_gen : Irreducible (toGen F))
    {Q₁ : Row 4} (hproper₁ : ¬ F ∣ Q₁) (hQ₁box : InBox (shape Q₁) B_PR0.box)
    (hQ₁ord : ∀ γ ∈ Γ_F, atJet (separant F) (extend (s γ)) ≠ 0 → OrderAt Q₁ (extend (s γ)) 1)
    (ht1 : 1 ≤ (shape F).t) (hw : (shape F).b + 7 * (shape F).j ≤ 130)
    (hon : ∀ γ ∈ Γ_F, atJet F (extend (s γ)) = 0) :
    ∃ Γ_keep : Finset K, Γ_keep ⊆ Γ_F ∧
      (Γ_F \ Γ_keep).card ≤ 913000000000 * ((shape F).b + 7 * (shape F).j) ∧
      ∀ γ ∈ Γ_keep, ∃ W : Ideal GeoJets, W.IsPrime ∧ W.height = 2 ∧
        IsGeoKeptSurface B_24K22 W ∧ W ≤ markIdeal (extend (s γ)) ∧
        (intersectionIdeal F (separant F) ≤ W ∨ intersectionIdeal F Q₁ ≤ W) := by
  have hshF := shape4_toGen F
  have h3t : 3 * (shape F).t ≤ (shape F).j := by have := shape4_three_t_le_j (toGen F); rwa [hshF] at this
  have hjt : (shape F).j - (shape F).t ≤ 2 * (shape F).b := by
    have := shape4_j_le_two_b_add_t (toGen F); rw [hshF] at this; omega
  obtain ⟨b1, j1, t1, hb, hj, ht, hb109, hj18, h3t1, ht1_ge, hrate⟩ :=
    g230PureBvp_2b_tile ht1 h3t (by omega) hjt hw
  obtain ⟨Γ_keep, hsubK, hcard, hcov⟩ := g230_pure_bvp_factor_bound_77 hm hsub B_PR0 B_24K22
    (c1 := (4024, 1679, 0)) (c_out := (32160, 13920, 0)) (l1 := 1) (lZ := 23)
    hPR_b hPR_j rfl (by omega) (by omega) (by omega) (by omega)
    h24_b h24_j ⟨by decide, by decide⟩ rfl (by decide) (by omega)
    hF hF_gen hproper₁ hQ₁box hQ₁ord ⟨hb, hj, ht⟩ ht1 hb109 hj18 ht1_ge h3t1 hon
  exact ⟨Γ_keep, hsubK, hcard.trans hrate, hcov⟩

/-- Case 3a (`isPers24BShape2b`, `8K@60 ∧ ¬8K@30`, `c8K, 31 → c8K, 31`): `≤ 343 B * W17`. -/
theorem g230_3a_bound_77 {w_msg : I → K} {Γ Γ_F : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w_msg Γ s) (hsub : Γ_F ⊆ Γ)
    (B_8K30 : Bank4Data Γ s)
    (h8K_b : B_8K30.box.b = 10667) (h8K_j : B_8K30.box.j = 4667) (h8K_sh : B_8K30.shift = 30)
    {F : Row 4} (hF : Irreducible F) (hF_gen : Irreducible (toGen F))
    {Q₁ : Row 4} (hproper₁ : ¬ F ∣ Q₁) (hQ₁box : InBox (shape Q₁) B_8K30.box)
    (hQ₁ord : ∀ γ ∈ Γ_F, atJet (separant F) (extend (s γ)) ≠ 0 → OrderAt Q₁ (extend (s γ)) 31)
    (hp : isPers24BShape2b (shape F).b (shape F).j (shape F).t = true)
    (hon : ∀ γ ∈ Γ_F, atJet F (extend (s γ)) = 0) :
    ∃ Γ_keep : Finset K, Γ_keep ⊆ Γ_F ∧
      (Γ_F \ Γ_keep).card ≤ 343000000000 * ((shape F).b + 7 * (shape F).j) ∧
      ∀ γ ∈ Γ_keep, ∃ W : Ideal GeoJets, W.IsPrime ∧ W.height = 2 ∧
        IsGeoKeptSurface B_8K30 W ∧ W ≤ markIdeal (extend (s γ)) ∧
        (intersectionIdeal F (separant F) ≤ W ∨ intersectionIdeal F Q₁ ≤ W) := by
  have hshF := shape4_toGen F
  have h3t : 3 * (shape F).t ≤ (shape F).j := by have := shape4_three_t_le_j (toGen F); rwa [hshF] at this
  have hjt : (shape F).j - (shape F).t ≤ 2 * (shape F).b := by
    have := shape4_j_le_two_b_add_t (toGen F); rw [hshF] at this; omega
  have ht1 : 1 ≤ (shape F).t := by
    unfold isPers24BShape2b at hp; simp only [Bool.and_eq_true, decide_eq_true_eq] at hp; exact hp.1.1.1.1
  obtain ⟨b1, j1, t1, hb, hj, ht, hb109, hj18, h3t1, ht1_ge, hrate⟩ :=
    g230PureBvp_3a_tile hp (by omega) hjt
  obtain ⟨Γ_keep, hsubK, hcard, hcov⟩ := g230_pure_bvp_factor_bound_77 hm hsub B_8K30 B_8K30
    (c1 := (10667, 4667, 0)) (c_out := (10667, 4667, 0)) (l1 := 31) (lZ := 31)
    h8K_b h8K_j rfl (by omega) (by omega) (by omega) (by omega)
    h8K_b h8K_j ⟨by decide, by decide⟩ rfl (by decide) (by omega)
    hF hF_gen hproper₁ hQ₁box hQ₁ord ⟨hb, hj, ht⟩ ht1 hb109 hj18 ht1_ge h3t1 hon
  exact ⟨Γ_keep, hsubK, hcard.trans hrate, hcov⟩

/-- Case 3b (`isPers24BShape2b`, `8K@30 ∧ ¬24K@150`, `c24K, 151 → c24K, 2`): `≤ 686 B * W17`. -/
theorem g230_3b_bound_77 {w_msg : I → K} {Γ Γ_F : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w_msg Γ s) (hsub : Γ_F ⊆ Γ)
    (B_24K150 B_24K1 : Bank4Data Γ s)
    (h150_b : B_24K150.box.b = 32160) (h150_j : B_24K150.box.j = 13920) (h150_sh : B_24K150.shift = 150)
    (h1_b : B_24K1.box.b = 32160) (h1_j : B_24K1.box.j = 13920) (h1_sh : B_24K1.shift = 1)
    {F : Row 4} (hF : Irreducible F) (hF_gen : Irreducible (toGen F))
    (hnot_150 : ¬ IsKeptFactor B_24K150 (toGen F))
    (hp : isPers24BShape2b (shape F).b (shape F).j (shape F).t = true)
    (hon : ∀ γ ∈ Γ_F, atJet F (extend (s γ)) = 0) :
    ∃ Γ_keep : Finset K, Γ_keep ⊆ Γ_F ∧
      (Γ_F \ Γ_keep).card ≤ 686000000000 * ((shape F).b + 7 * (shape F).j) ∧
      ∀ γ ∈ Γ_keep, ∃ W : Ideal GeoJets, W.IsPrime ∧ W.height = 2 ∧
        IsGeoKeptSurface B_24K1 W ∧ W ≤ markIdeal (extend (s γ)) := by
  obtain ⟨_, _, Q₁, _, _, _, hQ₁box, hndvd_gen, hQ₁ord, _, _⟩ :=
    exists_bank_cut_of_not_kept B_24K150 F hF_gen hnot_150
  have hproper₁ : ¬ F ∣ Q₁ := fun ⟨R, hR⟩ => hndvd_gen ⟨toGen R, by rw [hR, map_mul]⟩
  have hshF := shape4_toGen F
  have h3t : 3 * (shape F).t ≤ (shape F).j := by have := shape4_three_t_le_j (toGen F); rwa [hshF] at this
  have hjt : (shape F).j - (shape F).t ≤ 2 * (shape F).b := by
    have := shape4_j_le_two_b_add_t (toGen F); rw [hshF] at this; omega
  have ht1 : 1 ≤ (shape F).t := by
    unfold isPers24BShape2b at hp; simp only [Bool.and_eq_true, decide_eq_true_eq] at hp; exact hp.1.1.1.1
  obtain ⟨b1, j1, t1, hb, hj, ht, hb109, hj18, h3t1, ht1_ge, hrate⟩ :=
    g230PureBvp_3b_tile hp (by omega) hjt
  obtain ⟨Γ_keep, hsubK, hcard, hcov⟩ := g230_pure_bvp_factor_bound_77 hm hsub B_24K150 B_24K1
    (c1 := (32160, 13920, 0)) (c_out := (32160, 13920, 0)) (l1 := 151) (lZ := 2)
    h150_b h150_j rfl (by omega) (by omega) (by omega) (by omega)
    h1_b h1_j ⟨by decide, by decide⟩ rfl (by decide) (by omega)
    hF hF_gen hproper₁ hQ₁box (fun γ hγ hs => by rw [show (151 : ℕ) = B_24K150.shift + 1 by omega]; exact hQ₁ord γ (hsub hγ) hs)
    ⟨hb, hj, ht⟩ ht1 hb109 hj18 ht1_ge h3t1 hon
  exact ⟨Γ_keep, hsubK, hcard.trans hrate, fun γ hγ => by
    obtain ⟨W, hpW, hhW, hgW, hleW, _⟩ := hcov γ hγ; exact ⟨W, hpW, hhW, hgW, hleW⟩⟩

/-- Case 3c (`isPers24BShape2b`, `8K@30 ∧ 24K@150 ∧ ¬24K@60`, `c24K, 61 → c24K, 2`): `≤ 1959 B * W17`. -/
theorem g230_3c_bound_77 {w_msg : I → K} {Γ Γ_F : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w_msg Γ s) (hsub : Γ_F ⊆ Γ)
    (B_24K60 B_24K1 : Bank4Data Γ s)
    (h60_b : B_24K60.box.b = 32160) (h60_j : B_24K60.box.j = 13920) (h60_sh : B_24K60.shift = 60)
    (h1_b : B_24K1.box.b = 32160) (h1_j : B_24K1.box.j = 13920) (h1_sh : B_24K1.shift = 1)
    {F : Row 4} (hF : Irreducible F) (hF_gen : Irreducible (toGen F))
    (hnot_60 : ¬ IsKeptFactor B_24K60 (toGen F))
    (hp : isPers24BShape2b (shape F).b (shape F).j (shape F).t = true)
    (hon : ∀ γ ∈ Γ_F, atJet F (extend (s γ)) = 0) :
    ∃ Γ_keep : Finset K, Γ_keep ⊆ Γ_F ∧
      (Γ_F \ Γ_keep).card ≤ 1959000000000 * ((shape F).b + 7 * (shape F).j) ∧
      ∀ γ ∈ Γ_keep, ∃ W : Ideal GeoJets, W.IsPrime ∧ W.height = 2 ∧
        IsGeoKeptSurface B_24K1 W ∧ W ≤ markIdeal (extend (s γ)) := by
  obtain ⟨_, _, Q₁, _, _, _, hQ₁box, hndvd_gen, hQ₁ord, _, _⟩ :=
    exists_bank_cut_of_not_kept B_24K60 F hF_gen hnot_60
  have hproper₁ : ¬ F ∣ Q₁ := fun ⟨R, hR⟩ => hndvd_gen ⟨toGen R, by rw [hR, map_mul]⟩
  have hshF := shape4_toGen F
  have h3t : 3 * (shape F).t ≤ (shape F).j := by have := shape4_three_t_le_j (toGen F); rwa [hshF] at this
  have hjt : (shape F).j - (shape F).t ≤ 2 * (shape F).b := by
    have := shape4_j_le_two_b_add_t (toGen F); rw [hshF] at this; omega
  have ht1 : 1 ≤ (shape F).t := by
    unfold isPers24BShape2b at hp; simp only [Bool.and_eq_true, decide_eq_true_eq] at hp; exact hp.1.1.1.1
  obtain ⟨b1, j1, t1, hb, hj, ht, hb109, hj18, h3t1, ht1_ge, hrate⟩ :=
    g230PureBvp_3c_tile hp (by omega) hjt
  obtain ⟨Γ_keep, hsubK, hcard, hcov⟩ := g230_pure_bvp_factor_bound_77 hm hsub B_24K60 B_24K1
    (c1 := (32160, 13920, 0)) (c_out := (32160, 13920, 0)) (l1 := 61) (lZ := 2)
    h60_b h60_j rfl (by omega) (by omega) (by omega) (by omega)
    h1_b h1_j ⟨by decide, by decide⟩ rfl (by decide) (by omega)
    hF hF_gen hproper₁ hQ₁box (fun γ hγ hs => by rw [show (61 : ℕ) = B_24K60.shift + 1 by omega]; exact hQ₁ord γ (hsub hγ) hs)
    ⟨hb, hj, ht⟩ ht1 hb109 hj18 ht1_ge h3t1 hon
  exact ⟨Γ_keep, hsubK, hcard.trans hrate, fun γ hγ => by
    obtain ⟨W, hpW, hhW, hgW, hleW, _⟩ := hcov γ hγ; exact ⟨W, hpW, hhW, hgW, hleW⟩⟩

/-! ### Section 6: `badPairs_of_Q230` (Global `≤ 1.300 T` `BadPairs` & Universal `hT_in`) -/

/-- Builds the universal `BadPairs` finset from `Q_230 ∈ U_230(1)` (`≤ 1.300 T`) covering:
    - All `t = 0` factors `P ∣ Q_230` via `exists_liftChain_t1`,
    - All `t ≥ 1` factors `F ∣ Q_230` with `(F, separant F)`, plus `Q_{8K60}` (`¬ 8K@60`),
      `Q_{8K30}` (`8K@60 ∧ ¬ 8K@30`), and `Q_{PR0}` (`¬ PR@0`),
    AND exports `Q_8K30_of` / `Q_PR0_of` so `Case 2a/3a/2b` use the EXACT same `Q_F`! -/
theorem badPairs_of_Q230 {w_msg : I → K} {Γ : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w_msg Γ s)
    (Q_230 : Row 4) (hQ0 : Q_230 ≠ 0) (hQbox : InBox (shape Q_230) ⟨308, 129, 43⟩)
    (hQxdeg : ∀ m ∈ Q_230.support, (Q_230.coeff m).natDegree ≤ 41393099)
    (B_8K60 B_8K30 B_PR0 : Bank4Data Γ s)
    (h8K60_b : B_8K60.box.b = 10667) (h8K60_sh : B_8K60.shift = 60)
    (h8K30_b : B_8K30.box.b = 10667) (h8K30_sh : B_8K30.shift = 30)
    (h8K_same_U : ∀ r, B_8K30.U r = B_8K60.U r)
    (h8K_same_max : B_8K30.maxOrder = B_8K60.maxOrder)
    (rg8 : ∀ r ∈ Finset.Icc 1 B_8K60.maxOrder, Fin (B_8K60.d r) → Row 4)
    (hspan8 : ∀ r (hr : r ∈ Finset.Icc 1 B_8K60.maxOrder),
      Submodule.span GenericField (Set.range (fun i => toGen (rg8 r hr i))) = B_8K60.U r)
    (hrg8_props : ∀ r (hr : r ∈ Finset.Icc 1 B_8K60.maxOrder) (i : Fin (B_8K60.d r)),
      rg8 r hr i ≠ 0 ∧ InBox (shape (rg8 r hr i)) B_8K60.box ∧ K1_13.TrueWeightLE (rg8 r hr i) 2000000000 ∧
      ∀ γ ∈ Γ, OrderAt (rg8 r hr i) (extend (s γ)) r)
    (h8K_same_box : B_8K30.box = B_8K60.box)
    (h8K_same_d : ∀ r, B_8K30.d r = B_8K60.d r)
    (hPR0_b : B_PR0.box.b = 4024) (hPR0_sh : B_PR0.shift = 0)
    (rgPR : ∀ r ∈ Finset.Icc 1 B_PR0.maxOrder, Fin (B_PR0.d r) → Row 4)
    (hspanPR : ∀ r (hr : r ∈ Finset.Icc 1 B_PR0.maxOrder),
      Submodule.span GenericField (Set.range (fun i => toGen (rgPR r hr i))) = B_PR0.U r)
    (hrgPR_props : ∀ r (hr : r ∈ Finset.Icc 1 B_PR0.maxOrder) (i : Fin (B_PR0.d r)),
      rgPR r hr i ≠ 0 ∧ InBox (shape (rgPR r hr i)) B_PR0.box ∧ K1_13.TrueWeightLE (rgPR r hr i) 2000000000 ∧
      ∀ γ ∈ Γ, OrderAt (rgPR r hr i) (extend (s γ)) r) :
    ∃ (BadPairs : Finset (Row 4 × Row 4)) (facs : Finset (Row 4)),
      (∀ F ∈ facs, Irreducible F ∧ 1 ≤ (shape F).b ∧ F ∣ Q_230) ∧
      (∀ ZP : Ideal GeoJets, ZP.IsPrime → toGeneric Q_230 ∈ ZP → ∃ F ∈ facs, toGeneric F ∈ ZP) ∧
      (∀ pq ∈ BadPairs, ∃ b_a j_a t_a : ℕ,
        Irreducible pq.1 ∧ InBox (shape pq.1) ⟨b_a, j_a, t_a⟩ ∧ 1 ≤ (shape pq.1).t ∧
        t_a < K1.p ∧ j_a < K1.p ∧ ¬ (j_a = 3 ∧ t_a = 1) ∧ ¬ pq.1 ∣ pq.2 ∧
        K1_13.TrueWeightLE pq.1 2000000000 ∧ K1_13.TrueWeightLE pq.2 2000000000) ∧
      (GlobalDim2Cont Γ s BadPairs).card ≤ 1300000000000 ∧
      (∀ F ∈ facs, 1 ≤ (shape F).t → ¬ IsKeptFactor B_8K30 (toGen F) →
        (F, separant F) ∈ BadPairs ∧
        ∃ Q₁ : Row 4, ¬ F ∣ Q₁ ∧ InBox (shape Q₁) B_8K30.box ∧ (F, Q₁) ∈ BadPairs ∧
          ∀ γ ∈ Γ, atJet (separant F) (extend (s γ)) ≠ 0 → OrderAt Q₁ (extend (s γ)) 31) ∧
      (∀ F ∈ facs, 1 ≤ (shape F).t → ¬ IsKeptFactor B_PR0 (toGen F) →
        (F, separant F) ∈ BadPairs ∧
        ∃ Q₁ : Row 4, ¬ F ∣ Q₁ ∧ InBox (shape Q₁) B_PR0.box ∧ (F, Q₁) ∈ BadPairs ∧
          ∀ γ ∈ Γ, atJet (separant F) (extend (s γ)) ≠ 0 → OrderAt Q₁ (extend (s γ)) 1) ∧
      (∀ ZP : Ideal GeoJets, ZP.IsPrime → ZP.height = 2 → toGeneric Q_230 ∈ ZP →
        (∀ g : Row 4, toGeneric g ∈ ZP → toGeneric (separant g) ∉ ZP → Invariant g ZP →
          (IsKeptSurface B_8K60 ZP → (∀ F ∈ facs, 1 ≤ (shape F).t → IsKeptFactor B_8K60 (toGen F) → toGeneric F ∉ ZP) →
            ∃ pq ∈ BadPairs, intersectionIdeal pq.1 pq.2 ≤ ZP) ∧
          (IsKeptSurface B_8K30 ZP → (∀ F ∈ facs, 1 ≤ (shape F).t → IsKeptFactor B_8K30 (toGen F) → toGeneric F ∉ ZP) →
            ∃ pq ∈ BadPairs, intersectionIdeal pq.1 pq.2 ≤ ZP) ∧
          (IsKeptSurface B_8K30 ZP → IsKeptSurface B_PR0 ZP →
            (∀ F ∈ facs, 1 ≤ (shape F).t → IsKeptFactor B_8K30 (toGen F) → IsKeptFactor B_PR0 (toGen F) → toGeneric F ∉ ZP) →
            ∃ pq ∈ BadPairs, intersectionIdeal pq.1 pq.2 ≤ ZP))) := by
  classical
  have hK1p_big : 10000 < K1.p := by decide
  have hQ_tw : K1_13.TrueWeightLE Q_230 2000000000 := by
    intro m hm
    have h1 := hQxdeg m hm
    have h2 : m.sum (fun i c => (133671 - i.val) * c) ≤ 133671 * 308 := by
      have htot : m.sum (fun _ c => c) ≤ 308 := (MvPolynomial.le_totalDegree hm).trans hQbox.1
      calc m.sum (fun i c => (133671 - i.val) * c)
          ≤ m.sum (fun _ c => 133671 * c) := Finsupp.sum_le_sum fun i _ => Nat.mul_le_mul_right _ (Nat.sub_le _ _)
        _ = 133671 * m.sum (fun _ c => c) := by
            rw [Finsupp.sum_fintype _ _ (fun _ => by simp), Finsupp.sum_fintype _ _ (fun _ => rfl), Finset.mul_sum]
        _ ≤ 133671 * 308 := Nat.mul_le_mul_left _ htot
    omega
  -- Factor `Q_230` in the UFD `Row 4`!
  let M := UniqueFactorizationMonoid.factors Q_230
  let facs : Finset (Row 4) := M.toFinset.filter fun F => 1 ≤ (shape F).b
  have hfac_irr : ∀ F ∈ facs, Irreducible F := fun F hF =>
    UniqueFactorizationMonoid.irreducible_of_factor F (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hF).1)
  have hfac_b1 : ∀ F ∈ facs, 1 ≤ (shape F).b := fun F hF => (Finset.mem_filter.mp hF).2
  have hfac_dvd : ∀ F ∈ facs, F ∣ Q_230 := fun F hF =>
    UniqueFactorizationMonoid.dvd_of_mem_factors (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hF).1)
  have hfac_box : ∀ F ∈ facs, InBox (shape F) ⟨308, 129, 43⟩ := fun F hF => by
    obtain ⟨R, hR⟩ := hfac_dvd F hF
    have hF0 : F ≠ 0 := (hfac_irr F hF).ne_zero
    have hR0 : R ≠ 0 := fun h0 => hQ0 (by rw [hR, h0, mul_zero])
    have hmul := shape4_mul_eq (fun h => hF0 (toGen_injective (h.trans (map_zero _).symm)))
      (fun h => hR0 (toGen_injective (h.trans (map_zero _).symm)))
    rw [← map_mul, ← hR, shape4_toGen, shape4_toGen, shape4_toGen] at hmul
    rcases hQbox with ⟨hqb, hqj, hqt⟩
    rcases hmul with ⟨hmb, hmj, hmt⟩
    exact ⟨by omega, by omega, by omega⟩
  have hfac_xdeg : ∀ F ∈ facs, ∀ m ∈ F.support, (F.coeff m).natDegree ≤ 41393099 := fun F hF => by
    have hd1 : F ^ 1 ∣ Q_230 := by simpa using hfac_dvd F hF
    have h := natDegree_pow_dvd_row4 (by decide : 0 < 1) hQ0 hd1 hQxdeg
    simpa using h
  have hfac_tw : ∀ F ∈ facs, K1_13.TrueWeightLE F 2000000000 := fun F hF =>
    trueWeight_of_dvd_row4 hQ0 (hfac_dvd F hF) hQ_tw
  -- Sum of `totalDegree` of `facs` is `≤ (shape Q_230).b ≤ 308`!
  have hfac_sum_b : (∑ F ∈ facs, (shape F).b) ≤ 308 := by
    have hprod_dvd : (∏ F ∈ facs, F) ∣ Q_230 := by
      have hsub : facs.val ≤ M := (Multiset.filter_le _ _).trans (Multiset.dedup_le M)
      obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod hQ0
      have hd1 : (∏ F ∈ facs, F) ∣ M.prod := by
        change (facs.val.map id).prod ∣ M.prod
        rw [Multiset.map_id]
        exact Multiset.prod_dvd_prod_of_le hsub
      exact hd1.trans ⟨(u : Row 4), hu.symm⟩
    obtain ⟨R, hR⟩ := hprod_dvd
    have hprod_ne : ∀ S : Finset (Row 4), (∀ F ∈ S, F ≠ 0) →
        (∏ F ∈ S, F) ≠ 0 ∧ (shape (∏ F ∈ S, F)).b = ∑ F ∈ S, (shape F).b := by
      intro S; induction S using Finset.induction with
      | empty =>
        intro _; refine ⟨one_ne_zero, ?_⟩
        change (1 : Row 4).totalDegree = 0; exact MvPolynomial.totalDegree_one
      | @insert a S haS ih =>
        intro hne
        have hS := ih (fun F hF => hne F (Finset.mem_insert_of_mem hF))
        have ha0 := hne a (Finset.mem_insert_self a S)
        rw [Finset.prod_insert haS, Finset.sum_insert haS]
        refine ⟨mul_ne_zero ha0 hS.1, ?_⟩
        have hmul := shape4_mul_eq (fun h => ha0 (toGen_injective (h.trans (map_zero _).symm)))
          (fun h => hS.1 (toGen_injective (h.trans (map_zero _).symm)))
        rw [← map_mul, shape4_toGen, shape4_toGen, shape4_toGen] at hmul
        omega
    have hP := hprod_ne facs (fun F hF => (hfac_irr F hF).ne_zero)
    have hR0 : R ≠ 0 := fun h0 => hQ0 (by rw [hR, h0, mul_zero])
    have hmul := shape4_mul_eq (fun h => hP.1 (toGen_injective (h.trans (map_zero _).symm)))
      (fun h => hR0 (toGen_injective (h.trans (map_zero _).symm)))
    rw [← map_mul, ← hR, shape4_toGen, shape4_toGen, shape4_toGen] at hmul
    have hqb : (shape Q_230).b ≤ 308 := hQbox.1
    have hP2 : (shape (∏ F ∈ facs, F)).b = ∑ F ∈ facs, (shape F).b := hP.2
    have hmb : (shape Q_230).b = (shape (∏ F ∈ facs, F)).b + (shape R).b := hmul.1
    omega
  -- Every prime `ZP` containing `toGeneric Q_230` contains `toGeneric F` for some `F ∈ facs`!
  have hQ_mem_fac : ∀ ZP : Ideal GeoJets, ZP.IsPrime → toGeneric Q_230 ∈ ZP →
      ∃ F ∈ facs, toGeneric F ∈ ZP := by
    intro ZP hZp hQZ
    obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod hQ0
    have hQZ' : toGeneric M.prod * toGeneric (u : Row 4) ∈ ZP := by
      unfold toGeneric at hQZ ⊢; rw [← map_mul, hu]; exact hQZ
    have hu_unit : IsUnit (toGeneric (u : Row 4)) := by
      unfold toGeneric; exact u.isUnit.map (MvPolynomial.map K1_13_6.genericCoeffs)
    have hM_in : toGeneric M.prod ∈ ZP := (hZp.mem_or_mem hQZ').resolve_right fun h =>
      hZp.ne_top (Ideal.eq_top_of_isUnit_mem ZP h hu_unit)
    have hex_m : ∀ L : Multiset (Row 4), toGeneric L.prod ∈ ZP → ∃ F ∈ L, toGeneric F ∈ ZP := by
      intro L; induction L using Multiset.induction with
      | empty =>
        intro h; exfalso
        have h1 : (1 : GeoJets) ∈ ZP := by unfold toGeneric at h; simpa using h
        exact hZp.ne_top (Ideal.eq_top_of_isUnit_mem ZP h1 isUnit_one)
      | @cons a s ih =>
        intro h; rw [Multiset.prod_cons] at h
        have h' : toGeneric a * toGeneric s.prod ∈ ZP := by unfold toGeneric at h ⊢; rwa [map_mul] at h
        rcases hZp.mem_or_mem h' with ha | hs
        · exact ⟨a, Multiset.mem_cons_self a s, ha⟩
        · obtain ⟨F, hFs, hFZ⟩ := ih hs; exact ⟨F, Multiset.mem_cons_of_mem hFs, hFZ⟩
    obtain ⟨F, hFM, hFZ⟩ := hex_m M hM_in
    have hF_irr := UniqueFactorizationMonoid.irreducible_of_factor F hFM
    have hFb1 : 1 ≤ (shape F).b := by
      by_contra h0; push Not at h0
      have htd0 : F.totalDegree = 0 := by change (shape F).b = 0; omega
      have hC : F = MvPolynomial.C (F.coeff 0) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp htd0
      have hc0 : F.coeff 0 ≠ 0 := fun h => hF_irr.ne_zero (by rw [hC, h, map_zero])
      have hgu : IsUnit (toGeneric F) := by
        rw [hC]; unfold toGeneric; rw [MvPolynomial.map_C]
        exact (isUnit_iff_ne_zero.mpr (by
          have hinj := (algebraMap GenericField GeoField).injective.comp
            (IsFractionRing.injective (Polynomial Geom) GenericField)
          exact (map_ne_zero_iff _ hinj).mpr hc0)).map MvPolynomial.C
      exact hZp.ne_top (Ideal.eq_top_of_isUnit_mem ZP hFZ hgu)
    exact ⟨F, Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hFM, hFb1⟩, hFZ⟩
  -- For `B_8K30`, transport `rg8` via `h8K_same_U / h8K_same_max / h8K_same_box / h8K_same_d`!
  let rg8_30 : ∀ r ∈ Finset.Icc 1 B_8K30.maxOrder, Fin (B_8K30.d r) → Row 4 :=
    fun r hr i => rg8 r (h8K_same_max ▸ hr) (Fin.cast (h8K_same_d r) i)
  have hspan8_30 : ∀ r (hr : r ∈ Finset.Icc 1 B_8K30.maxOrder),
      Submodule.span GenericField (Set.range (fun i => toGen (rg8_30 r hr i))) = B_8K30.U r := by
    intro r hr
    have hrg_eq : Set.range (fun i : Fin (B_8K30.d r) => toGen (rg8_30 r hr i)) =
        Set.range (fun i : Fin (B_8K60.d r) => toGen (rg8 r (h8K_same_max ▸ hr) i)) := by
      ext x; constructor
      · rintro ⟨i, rfl⟩; exact ⟨Fin.cast (h8K_same_d r) i, rfl⟩
      · rintro ⟨i, rfl⟩; exact ⟨Fin.cast (h8K_same_d r).symm i, by simp [rg8_30]⟩
    rw [hrg_eq, h8K_same_U r]; exact hspan8 r (h8K_same_max ▸ hr)
  have hrg8_30_props : ∀ r (hr : r ∈ Finset.Icc 1 B_8K30.maxOrder) (i : Fin (B_8K30.d r)),
      rg8_30 r hr i ≠ 0 ∧ InBox (shape (rg8_30 r hr i)) B_8K30.box ∧ K1_13.TrueWeightLE (rg8_30 r hr i) 2000000000 ∧
      ∀ γ ∈ Γ, OrderAt (rg8_30 r hr i) (extend (s γ)) r := fun r hr i => by
    have h := hrg8_props r (h8K_same_max ▸ hr) (Fin.cast (h8K_same_d r) i)
    rw [h8K_same_box]; exact h
  -- Construct per-factor pairs `pairsOf F`!
  have hex_S0 : ∀ F : Row 4, F ∈ facs → (shape F).t = 0 →
      ∃ S : Finset (Row 4),
        (∀ H ∈ S, Irreducible H ∧ 1 ≤ (shape H).t ∧ (shape H).b ≤ (shape F).b ∧
          (shape H).j ≤ 3 * (shape H).b ∧ K1_13.TrueWeightLE H 2000000000) ∧
        (∑ H ∈ S, (shape H).b) ≤ (shape F).b ∧
        (∀ ZP : Ideal GeoJets, ZP.IsPrime → toGeneric F ∈ ZP →
          ∀ g : Row 4, toGeneric g ∈ ZP → toGeneric (separant g) ∉ ZP → Invariant g ZP →
            ∃ H ∈ S, toGeneric H ∈ ZP) := fun F hF _ =>
    exists_liftChain_t1 308 F (hfac_irr F hF) (hfac_b1 F hF) (hfac_box F hF).1 le_rfl (hfac_xdeg F hF)
  have hex_cut_8K60 : ∀ F : Row 4, F ∈ facs → 1 ≤ (shape F).t → ¬ IsKeptFactor B_8K60 (toGen F) →
      ∃ (r k : ℕ) (Q₁ : Row 4),
        r ∈ Finset.Icc (B_8K60.shift + 1) B_8K60.maxOrder ∧ k < r - B_8K60.shift ∧
        Q₁ ≠ 0 ∧ ¬ F ∣ Q₁ ∧ InBox (shape Q₁) B_8K60.box ∧ K1_13.TrueWeightLE Q₁ 2000000000 ∧
        (∀ γ ∈ Γ, atJet (separant F) (extend (s γ)) ≠ 0 → OrderAt Q₁ (extend (s γ)) (B_8K60.shift + 1)) ∧
        toGen (F ^ k * Q₁) ∈ B_8K60.U r := fun F hF ht1 hnk =>
    exists_basis_cut_of_not_kept_tw B_8K60 rg8 hspan8 hrg8_props (hfac_irr F hF) ht1
      (toGen_irreducible_of_irred (hfac_irr F hF) ht1) hnk
  have hex_cut_8K30 : ∀ F : Row 4, F ∈ facs → 1 ≤ (shape F).t → ¬ IsKeptFactor B_8K30 (toGen F) →
      ∃ (r k : ℕ) (Q₁ : Row 4),
        r ∈ Finset.Icc (B_8K30.shift + 1) B_8K30.maxOrder ∧ k < r - B_8K30.shift ∧
        Q₁ ≠ 0 ∧ ¬ F ∣ Q₁ ∧ InBox (shape Q₁) B_8K30.box ∧ K1_13.TrueWeightLE Q₁ 2000000000 ∧
        (∀ γ ∈ Γ, atJet (separant F) (extend (s γ)) ≠ 0 → OrderAt Q₁ (extend (s γ)) (B_8K30.shift + 1)) ∧
        toGen (F ^ k * Q₁) ∈ B_8K30.U r := fun F hF ht1 hnk =>
    exists_basis_cut_of_not_kept_tw B_8K30 rg8_30 hspan8_30 hrg8_30_props (hfac_irr F hF) ht1
      (toGen_irreducible_of_irred (hfac_irr F hF) ht1) hnk
  have hex_cut_PR0 : ∀ F : Row 4, F ∈ facs → 1 ≤ (shape F).t → ¬ IsKeptFactor B_PR0 (toGen F) →
      ∃ (r k : ℕ) (Q₁ : Row 4),
        r ∈ Finset.Icc (B_PR0.shift + 1) B_PR0.maxOrder ∧ k < r - B_PR0.shift ∧
        Q₁ ≠ 0 ∧ ¬ F ∣ Q₁ ∧ InBox (shape Q₁) B_PR0.box ∧ K1_13.TrueWeightLE Q₁ 2000000000 ∧
        (∀ γ ∈ Γ, atJet (separant F) (extend (s γ)) ≠ 0 → OrderAt Q₁ (extend (s γ)) (B_PR0.shift + 1)) ∧
        toGen (F ^ k * Q₁) ∈ B_PR0.U r := fun F hF ht1 hnk =>
    exists_basis_cut_of_not_kept_tw B_PR0 rgPR hspanPR hrgPR_props (hfac_irr F hF) ht1
      (toGen_irreducible_of_irred (hfac_irr F hF) ht1) hnk
  -- Assemble per-factor pair finsets!
  let pairs0 (F : Row 4) : Finset (Row 4 × Row 4) :=
    if h : F ∈ facs ∧ (shape F).t = 0 then
      (Classical.choose (hex_S0 F h.1 h.2)).image fun H => (H, F)
    else ∅
  let pairs1_sep (F : Row 4) : Finset (Row 4 × Row 4) :=
    if F ∈ facs ∧ 1 ≤ (shape F).t then {(F, separant F)} else ∅
  let pairs1_8K (F : Row 4) : Finset (Row 4 × Row 4) :=
    if h : F ∈ facs ∧ 1 ≤ (shape F).t ∧ ¬ IsKeptFactor B_8K60 (toGen F) then
      {(F, Classical.choose (Classical.choose_spec (Classical.choose_spec (hex_cut_8K60 F h.1 h.2.1 h.2.2))))}
    else if h : F ∈ facs ∧ 1 ≤ (shape F).t ∧ ¬ IsKeptFactor B_8K30 (toGen F) then
      {(F, Classical.choose (Classical.choose_spec (Classical.choose_spec (hex_cut_8K30 F h.1 h.2.1 h.2.2))))}
    else ∅
  let pairs1_PR0 (F : Row 4) : Finset (Row 4 × Row 4) :=
    if h : F ∈ facs ∧ 1 ≤ (shape F).t ∧ ¬ IsKeptFactor B_PR0 (toGen F) then
      {(F, Classical.choose (Classical.choose_spec (Classical.choose_spec (hex_cut_PR0 F h.1 h.2.1 h.2.2))))}
    else ∅
  -- Notice: if `¬ IsKeptFactor B_8K60 (toGen F)`, `pairs1_8K` gives `Q_{8K60}` (`b ≤ 10667`), which ALSO works for `B_8K30` (since `k < r - 60 < r - 30` and `OrderAt ≥ 61 ≥ 31`!!),
  -- so we don't even need a separate `pairs1_8K30` — ONE `Q_8K` per factor suffices!
  let pairsOf (F : Row 4) : Finset (Row 4 × Row 4) :=
    pairs0 F ∪ pairs1_sep F ∪ pairs1_8K F ∪ pairs1_PR0 F
  let BadPairs : Finset (Row 4 × Row 4) := facs.biUnion pairsOf
  -- Helper: `¬ F ∣ separant F` for `F ∈ facs, 1 ≤ (shape F).t`!
  have hndvd_sep : ∀ F ∈ facs, 1 ≤ (shape F).t → ¬ F ∣ separant F := fun F hF ht1 =>
    not_dvd_separant_of_irred_aux (hfac_irr F hF) ht1
      (lt_of_le_of_lt (hfac_box F hF).2.2 (by dsimp only; omega))
  -- Verify `hBad` for every `pq ∈ BadPairs`!
  have hBad : ∀ pq ∈ BadPairs, ∃ b_a j_a t_a : ℕ,
      Irreducible pq.1 ∧ InBox (shape pq.1) ⟨b_a, j_a, t_a⟩ ∧ 1 ≤ (shape pq.1).t ∧
      t_a < K1.p ∧ j_a < K1.p ∧ ¬ (j_a = 3 ∧ t_a = 1) ∧ ¬ pq.1 ∣ pq.2 ∧
      K1_13.TrueWeightLE pq.1 2000000000 ∧ K1_13.TrueWeightLE pq.2 2000000000 := by
    intro pq hpq
    obtain ⟨F, hF, hpqF⟩ := Finset.mem_biUnion.mp hpq
    have hFbox := hfac_box F hF
    rcases hFbox with ⟨hFb_le, hFj_le, hFt_le⟩
    dsimp only at hFb_le hFj_le hFt_le
    rcases Finset.mem_union.mp hpqF with h123 | hPR
    · rcases Finset.mem_union.mp h123 with h12 | h8K
      · rcases Finset.mem_union.mp h12 with h0 | hsep
        · dsimp only [pairs0] at h0; split_ifs at h0 with hc
          · obtain ⟨H, hHS, rfl⟩ := Finset.mem_image.mp h0
            have hspec := (Classical.choose_spec (hex_S0 F hc.1 hc.2)).1 H hHS
            have hHb : (shape H).b ≤ 308 := hspec.2.2.1.trans hFb_le
            have hHj : (shape H).j ≤ 924 := by have := hspec.2.2.2.1; omega
            have hHt : (shape H).t ≤ 308 := by
              have h3 : 3 * (shape H).t ≤ (shape H).j := by
                have := shape4_three_t_le_j (toGen H); rwa [shape4_toGen] at this
              omega
            refine ⟨(shape H).b, max (shape H).j 4, (shape H).t, hspec.1,
              ⟨le_rfl, le_max_left _ _, le_rfl⟩, hspec.2.1, by omega, by omega, by omega, ?_,
              hspec.2.2.2.2, hfac_tw F hF⟩
            rintro ⟨R, hR⟩
            dsimp only at hR
            have hF0 : F ≠ 0 := (hfac_irr F hF).ne_zero
            have hR0 : R ≠ 0 := fun h0 => hF0 (by rw [hR, h0, mul_zero])
            have hmul := shape4_mul_eq (fun h => hspec.1.ne_zero (toGen_injective (h.trans (map_zero _).symm)))
              (fun h => hR0 (toGen_injective (h.trans (map_zero _).symm)))
            rw [← map_mul, ← hR, shape4_toGen, shape4_toGen, shape4_toGen] at hmul
            have hmt := hmul.2.2; have hFt0 := hc.2; have hHt1 := hspec.2.1; omega
          · exact (Finset.notMem_empty _ h0).elim
        · dsimp only [pairs1_sep] at hsep; split_ifs at hsep with hc
          · rw [Finset.mem_singleton] at hsep; subst hsep
            exact ⟨(shape F).b, max (shape F).j 4, (shape F).t, hfac_irr F hF,
              ⟨le_rfl, le_max_left _ _, le_rfl⟩, hc.2, by omega, by omega, by omega,
              hndvd_sep F hF hc.2, hfac_tw F hF, trueWeight_separant_of_le (hfac_tw F hF)⟩
          · exact (Finset.notMem_empty _ hsep).elim
      · dsimp only [pairs1_8K] at h8K
        split_ifs at h8K with hc60 hc30
        · rw [Finset.mem_singleton] at h8K; subst h8K
          have hsp := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hex_cut_8K60 F hc60.1 hc60.2.1 hc60.2.2)))
          exact ⟨(shape F).b, max (shape F).j 4, (shape F).t, hfac_irr F hF,
            ⟨le_rfl, le_max_left _ _, le_rfl⟩, hc60.2.1, by omega, by omega, by omega,
            hsp.2.2.2.1, hfac_tw F hF, hsp.2.2.2.2.2.1⟩
        · rw [Finset.mem_singleton] at h8K; subst h8K
          have hsp := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hex_cut_8K30 F hc30.1 hc30.2.1 hc30.2.2)))
          exact ⟨(shape F).b, max (shape F).j 4, (shape F).t, hfac_irr F hF,
            ⟨le_rfl, le_max_left _ _, le_rfl⟩, hc30.2.1, by omega, by omega, by omega,
            hsp.2.2.2.1, hfac_tw F hF, hsp.2.2.2.2.2.1⟩
        · exact (Finset.notMem_empty _ h8K).elim
    · dsimp only [pairs1_PR0] at hPR; split_ifs at hPR with hcPR
      · rw [Finset.mem_singleton] at hPR; subst hPR
        have hsp := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hex_cut_PR0 F hcPR.1 hcPR.2.1 hcPR.2.2)))
        exact ⟨(shape F).b, max (shape F).j 4, (shape F).t, hfac_irr F hF,
          ⟨le_rfl, le_max_left _ _, le_rfl⟩, hcPR.2.1, by omega, by omega, by omega,
          hsp.2.2.2.1, hfac_tw F hF, hsp.2.2.2.2.2.1⟩
      · exact (Finset.notMem_empty _ hPR).elim
  -- Bound `(GlobalDim2Cont Γ s BadPairs).card ≤ 1,300,000,000,000`!
  have hBad_card : (GlobalDim2Cont Γ s BadPairs).card ≤ 1300000000000 := by
    have hg2 := globalDim2Cont_card_le hm BadPairs (fun pq hpq => by
      obtain ⟨_, _, _, h1, _, h2, _, _, _, h3, _, _⟩ := hBad pq hpq; exact ⟨h1, h2, h3⟩)
    have hsum_le : ∑ pq ∈ BadPairs, (shape pq.1).b * (shape pq.2).b ≤ 308 * 14999 := by
      have hbi : ∑ pq ∈ BadPairs, (shape pq.1).b * (shape pq.2).b ≤
          ∑ F ∈ facs, ∑ pq ∈ pairsOf F, (shape pq.1).b * (shape pq.2).b := finset_sum_biUnion_le_nat _ _ _
      have hper (F : Row 4) (hF : F ∈ facs) :
          ∑ pq ∈ pairsOf F, (shape pq.1).b * (shape pq.2).b ≤ (shape F).b * 14999 := by
        have hFbox := hfac_box F hF
        have hu1 := Koala6978.Jet4.Subcase2b.finset_sum_union_le_nat (pairs0 F ∪ pairs1_sep F ∪ pairs1_8K F) (pairs1_PR0 F)
          (fun pq : Row 4 × Row 4 => (shape pq.1).b * (shape pq.2).b)
        have hu2 := Koala6978.Jet4.Subcase2b.finset_sum_union_le_nat (pairs0 F ∪ pairs1_sep F) (pairs1_8K F)
          (fun pq : Row 4 × Row 4 => (shape pq.1).b * (shape pq.2).b)
        have hu3 := Koala6978.Jet4.Subcase2b.finset_sum_union_le_nat (pairs0 F) (pairs1_sep F)
          (fun pq : Row 4 × Row 4 => (shape pq.1).b * (shape pq.2).b)
        have hs0 : ∑ pq ∈ pairs0 F, (shape pq.1).b * (shape pq.2).b ≤ (shape F).b * 308 := by
          dsimp only [pairs0]; split_ifs with hc
          · calc ∑ pq ∈ (Classical.choose (hex_S0 F hc.1 hc.2)).image (fun H => (H, F)), (shape pq.1).b * (shape pq.2).b
                = ∑ H ∈ Classical.choose (hex_S0 F hc.1 hc.2), (shape H).b * (shape F).b :=
                  Finset.sum_image fun a _ b _ h => (Prod.mk.inj h).1
              _ = (∑ H ∈ Classical.choose (hex_S0 F hc.1 hc.2), (shape H).b) * (shape F).b := (Finset.sum_mul _ _ _).symm
              _ ≤ (shape F).b * (shape F).b := Nat.mul_le_mul_right _ (Classical.choose_spec (hex_S0 F hc.1 hc.2)).2.1
              _ ≤ (shape F).b * 308 := Nat.mul_le_mul_left _ hFbox.1
          · simp
        have hsep : ∑ pq ∈ pairs1_sep F, (shape pq.1).b * (shape pq.2).b ≤ (shape F).b * 308 := by
          dsimp only [pairs1_sep]; split_ifs with hc
          · rw [Finset.sum_singleton]
            exact Nat.mul_le_mul_left _ ((shape_separant_le hFbox).1.trans (by decide : 308 - 1 ≤ 308))
          · simp
        have h8K : ∑ pq ∈ pairs1_8K F, (shape pq.1).b * (shape pq.2).b ≤ (shape F).b * 10667 := by
          dsimp only [pairs1_8K]; split_ifs with hc60 hc30
          · rw [Finset.sum_singleton]
            have hsp := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hex_cut_8K60 F hc60.1 hc60.2.1 hc60.2.2)))
            exact Nat.mul_le_mul_left _ (hsp.2.2.2.2.1.1.trans (by omega))
          · rw [Finset.sum_singleton]
            have hsp := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hex_cut_8K30 F hc30.1 hc30.2.1 hc30.2.2)))
            exact Nat.mul_le_mul_left _ (hsp.2.2.2.2.1.1.trans (by omega))
          · simp
        have hPR : ∑ pq ∈ pairs1_PR0 F, (shape pq.1).b * (shape pq.2).b ≤ (shape F).b * 4024 := by
          dsimp only [pairs1_PR0]; split_ifs with hcPR
          · rw [Finset.sum_singleton]
            have hsp := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hex_cut_PR0 F hcPR.1 hcPR.2.1 hcPR.2.2)))
            exact Nat.mul_le_mul_left _ (hsp.2.2.2.2.1.1.trans (by omega))
          · simp
        -- Note `pairs0 F` and `pairs1_sep F` are mutually exclusive (`t = 0` vs `1 ≤ t`)!
        by_cases ht0 : (shape F).t = 0
        · have hsep0 : pairs1_sep F = ∅ := if_neg (by omega)
          have h8K0 : pairs1_8K F = ∅ := by dsimp only [pairs1_8K]; rw [dif_neg (by omega), dif_neg (by omega)]
          have hPR0 : pairs1_PR0 F = ∅ := dif_neg (by omega)
          have heq : pairsOf F = pairs0 F := by simp [pairsOf, hsep0, h8K0, hPR0]
          rw [heq]; exact hs0.trans (Nat.mul_le_mul_left _ (by decide))
        · have h0e : pairs0 F = ∅ := dif_neg (by omega)
          have hs0' : ∑ pq ∈ pairs0 F, (shape pq.1).b * (shape pq.2).b = 0 := by rw [h0e, Finset.sum_empty]
          have hcomb : (shape F).b * 308 + (shape F).b * 10667 + (shape F).b * 4024 = (shape F).b * 14999 := by ring
          calc ∑ pq ∈ pairsOf F, (shape pq.1).b * (shape pq.2).b
              ≤ (∑ pq ∈ pairs0 F ∪ pairs1_sep F ∪ pairs1_8K F, (shape pq.1).b * (shape pq.2).b) +
                ∑ pq ∈ pairs1_PR0 F, (shape pq.1).b * (shape pq.2).b := hu1
            _ ≤ ((∑ pq ∈ pairs0 F ∪ pairs1_sep F, (shape pq.1).b * (shape pq.2).b) +
                ∑ pq ∈ pairs1_8K F, (shape pq.1).b * (shape pq.2).b) +
                ∑ pq ∈ pairs1_PR0 F, (shape pq.1).b * (shape pq.2).b := Nat.add_le_add_right hu2 _
            _ ≤ (((∑ pq ∈ pairs0 F, (shape pq.1).b * (shape pq.2).b) +
                ∑ pq ∈ pairs1_sep F, (shape pq.1).b * (shape pq.2).b) +
                ∑ pq ∈ pairs1_8K F, (shape pq.1).b * (shape pq.2).b) +
                ∑ pq ∈ pairs1_PR0 F, (shape pq.1).b * (shape pq.2).b :=
                  Nat.add_le_add_right (Nat.add_le_add_right hu3 _) _
            _ ≤ (0 + (shape F).b * 308) + (shape F).b * 10667 + (shape F).b * 4024 := by
                  rw [hs0']; exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left hsep 0) h8K) hPR
            _ = (shape F).b * 14999 := by rw [zero_add, hcomb]
      calc ∑ pq ∈ BadPairs, (shape pq.1).b * (shape pq.2).b
          ≤ ∑ F ∈ facs, ∑ pq ∈ pairsOf F, (shape pq.1).b * (shape pq.2).b := hbi
        _ ≤ ∑ F ∈ facs, (shape F).b * 14999 := Finset.sum_le_sum hper
        _ = (∑ F ∈ facs, (shape F).b) * 14999 := (Finset.sum_mul _ _ _).symm
        _ ≤ 308 * 14999 := Nat.mul_le_mul_right _ hfac_sum_b
    calc (GlobalDim2Cont Γ s BadPairs).card
        ≤ 2 * (133671 * ∑ pq ∈ BadPairs, (shape pq.1).b * (shape pq.2).b) := hg2
      _ ≤ 2 * (133671 * (308 * 14999)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hsum_le)
      _ ≤ 1300000000000 := by norm_num
  -- Helper: `intersectionIdeal A B ≤ ZP` from `toGeneric A ∈ ZP ∧ toGeneric B ∈ ZP`!
  have hinter_le : ∀ {A B : Row 4} {ZP : Ideal GeoJets}, toGeneric A ∈ ZP → toGeneric B ∈ ZP →
      intersectionIdeal A B ≤ ZP := fun hA hB => by
    rw [intersectionIdeal, Ideal.span_le]; intro g hg
    rcases Set.mem_insert_iff.mp hg with rfl | hg'
    · exact hA
    · rw [Set.mem_singleton_iff.mp hg']; exact hB
  refine ⟨BadPairs, facs, fun F hF => ⟨hfac_irr F hF, hfac_b1 F hF, hfac_dvd F hF⟩,
    hQ_mem_fac, hBad, hBad_card, ?_, ?_, ?_⟩
  · -- Export `Q₁` for `¬ IsKeptFactor B_8K30`!
    intro F hF ht1 hnk30
    have hsep_mem : (F, separant F) ∈ BadPairs :=
      Finset.mem_biUnion.mpr ⟨F, hF, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (by dsimp only [pairs1_sep]; rw [if_pos ⟨hF, ht1⟩]; exact Finset.mem_singleton_self _)))⟩
    refine ⟨hsep_mem, ?_⟩
    by_cases hnk60 : ¬ IsKeptFactor B_8K60 (toGen F)
    · let r := Classical.choose (hex_cut_8K60 F hF ht1 hnk60)
      let k := Classical.choose (Classical.choose_spec (hex_cut_8K60 F hF ht1 hnk60))
      let Q₁ := Classical.choose (Classical.choose_spec (Classical.choose_spec (hex_cut_8K60 F hF ht1 hnk60)))
      have hsp := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hex_cut_8K60 F hF ht1 hnk60)))
      refine ⟨Q₁, hsp.2.2.2.1, h8K_same_box ▸ hsp.2.2.2.2.1, ?_, fun γ hγ hs =>
        orderAt_mono_aux (hsp.2.2.2.2.2.2.1 γ hγ hs) (by omega)⟩
      exact Finset.mem_biUnion.mpr ⟨F, hF, Finset.mem_union_left _ (Finset.mem_union_right _
        (by dsimp only [pairs1_8K]; rw [dif_pos ⟨hF, ht1, hnk60⟩]; exact Finset.mem_singleton_self _))⟩
    · let Q₁ := Classical.choose (Classical.choose_spec (Classical.choose_spec (hex_cut_8K30 F hF ht1 hnk30)))
      have hsp := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hex_cut_8K30 F hF ht1 hnk30)))
      refine ⟨Q₁, hsp.2.2.2.1, hsp.2.2.2.2.1, ?_, fun γ hγ hs =>
        by rw [show (31 : ℕ) = B_8K30.shift + 1 by omega]; exact hsp.2.2.2.2.2.2.1 γ hγ hs⟩
      exact Finset.mem_biUnion.mpr ⟨F, hF, Finset.mem_union_left _ (Finset.mem_union_right _
        (by dsimp only [pairs1_8K]; rw [dif_neg (fun h => hnk60 h.2.2), dif_pos ⟨hF, ht1, hnk30⟩]; exact Finset.mem_singleton_self _))⟩
  · -- Export `Q₁` for `¬ IsKeptFactor B_PR0`!
    intro F hF ht1 hnkPR
    have hsep_mem : (F, separant F) ∈ BadPairs :=
      Finset.mem_biUnion.mpr ⟨F, hF, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (by dsimp only [pairs1_sep]; rw [if_pos ⟨hF, ht1⟩]; exact Finset.mem_singleton_self _)))⟩
    let Q₁ := Classical.choose (Classical.choose_spec (Classical.choose_spec (hex_cut_PR0 F hF ht1 hnkPR)))
    have hsp := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hex_cut_PR0 F hF ht1 hnkPR)))
    refine ⟨hsep_mem, Q₁, hsp.2.2.2.1, hsp.2.2.2.2.1, ?_, fun γ hγ hs =>
      by rw [show (1 : ℕ) = B_PR0.shift + 1 by omega]; exact hsp.2.2.2.2.2.2.1 γ hγ hs⟩
    exact Finset.mem_biUnion.mpr ⟨F, hF, Finset.mem_union_right _
      (by dsimp only [pairs1_PR0]; rw [dif_pos ⟨hF, ht1, hnkPR⟩]; exact Finset.mem_singleton_self _)⟩
  · -- Universal `hT_in` containment property!
    intro ZP hZp hZht hQZ g hgZ hsep_g hinv_g
    obtain ⟨F, hF, hFZ⟩ := hQ_mem_fac ZP hZp hQZ
    have hhandle_t0 : (shape F).t = 0 → ∃ pq ∈ BadPairs, intersectionIdeal pq.1 pq.2 ≤ ZP := fun ht0 => by
      obtain ⟨H, hHS, hHZ⟩ := (Classical.choose_spec (hex_S0 F hF ht0)).2.2 ZP hZp hFZ g hgZ hsep_g hinv_g
      refine ⟨(H, F), Finset.mem_biUnion.mpr ⟨F, hF, Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (by dsimp only [pairs0]; rw [dif_pos ⟨hF, ht0⟩]; exact Finset.mem_image_of_mem _ hHS)))⟩,
        hinter_le hHZ hFZ⟩
    have hhandle_nk60 : 1 ≤ (shape F).t → ¬ IsKeptFactor B_8K60 (toGen F) →
        (IsKeptSurface B_8K60 ZP ∨ IsKeptSurface B_8K30 ZP) →
        ∃ pq ∈ BadPairs, intersectionIdeal pq.1 pq.2 ≤ ZP := fun ht1 hnk60 hkept => by
      by_cases hsepF : toGeneric (separant F) ∈ ZP
      · refine ⟨(F, separant F), Finset.mem_biUnion.mpr ⟨F, hF, Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (by dsimp only [pairs1_sep]; rw [if_pos ⟨hF, ht1⟩]; exact Finset.mem_singleton_self _)))⟩,
          hinter_le hFZ hsepF⟩
      · let r := Classical.choose (hex_cut_8K60 F hF ht1 hnk60)
        let k := Classical.choose (Classical.choose_spec (hex_cut_8K60 F hF ht1 hnk60))
        let Q₁ := Classical.choose (Classical.choose_spec (Classical.choose_spec (hex_cut_8K60 F hF ht1 hnk60)))
        have hsp := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hex_cut_8K60 F hF ht1 hnk60)))
        have hQ₁Z : toGeneric Q₁ ∈ ZP := by
          rcases hkept with hk60 | hk30
          · exact mem_of_pow_mul_mem_U_of_kept hZp hZht hk60 (hfac_irr F hF).ne_zero hsp.2.2.1 hFZ hsepF hsp.1 hsp.2.1 hsp.2.2.2.2.2.2.2
          · have hr30 : r ∈ Finset.Icc (B_8K30.shift + 1) B_8K30.maxOrder :=
              Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hsp.1).1; omega, h8K_same_max ▸ (Finset.mem_Icc.mp hsp.1).2⟩
            have hk30' : k < r - B_8K30.shift := by have := hsp.2.1; omega
            exact mem_of_pow_mul_mem_U_of_kept hZp hZht hk30 (hfac_irr F hF).ne_zero hsp.2.2.1 hFZ hsepF hr30 hk30'
              (h8K_same_U r ▸ hsp.2.2.2.2.2.2.2)
        refine ⟨(F, Q₁), Finset.mem_biUnion.mpr ⟨F, hF, Finset.mem_union_left _ (Finset.mem_union_right _
          (by dsimp only [pairs1_8K]; rw [dif_pos ⟨hF, ht1, hnk60⟩]; exact Finset.mem_singleton_self _))⟩,
          hinter_le hFZ hQ₁Z⟩
    have hhandle_nk30 : 1 ≤ (shape F).t → ¬ IsKeptFactor B_8K30 (toGen F) → IsKeptSurface B_8K30 ZP →
        ∃ pq ∈ BadPairs, intersectionIdeal pq.1 pq.2 ≤ ZP := fun ht1 hnk30 hk30 => by
      by_cases hnk60 : ¬ IsKeptFactor B_8K60 (toGen F)
      · exact hhandle_nk60 ht1 hnk60 (Or.inr hk30)
      · by_cases hsepF : toGeneric (separant F) ∈ ZP
        · refine ⟨(F, separant F), Finset.mem_biUnion.mpr ⟨F, hF, Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_right _ (by dsimp only [pairs1_sep]; rw [if_pos ⟨hF, ht1⟩]; exact Finset.mem_singleton_self _)))⟩,
            hinter_le hFZ hsepF⟩
        · let r := Classical.choose (hex_cut_8K30 F hF ht1 hnk30)
          let k := Classical.choose (Classical.choose_spec (hex_cut_8K30 F hF ht1 hnk30))
          let Q₁ := Classical.choose (Classical.choose_spec (Classical.choose_spec (hex_cut_8K30 F hF ht1 hnk30)))
          have hsp := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hex_cut_8K30 F hF ht1 hnk30)))
          have hQ₁Z := mem_of_pow_mul_mem_U_of_kept hZp hZht hk30 (hfac_irr F hF).ne_zero hsp.2.2.1 hFZ hsepF hsp.1 hsp.2.1 hsp.2.2.2.2.2.2.2
          refine ⟨(F, Q₁), Finset.mem_biUnion.mpr ⟨F, hF, Finset.mem_union_left _ (Finset.mem_union_right _
            (by dsimp only [pairs1_8K]; rw [dif_neg (fun h => hnk60 h.2.2), dif_pos ⟨hF, ht1, hnk30⟩]; exact Finset.mem_singleton_self _))⟩,
            hinter_le hFZ hQ₁Z⟩
    have hhandle_nkPR : 1 ≤ (shape F).t → ¬ IsKeptFactor B_PR0 (toGen F) → IsKeptSurface B_PR0 ZP →
        ∃ pq ∈ BadPairs, intersectionIdeal pq.1 pq.2 ≤ ZP := fun ht1 hnkPR hkPR => by
      by_cases hsepF : toGeneric (separant F) ∈ ZP
      · refine ⟨(F, separant F), Finset.mem_biUnion.mpr ⟨F, hF, Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (by dsimp only [pairs1_sep]; rw [if_pos ⟨hF, ht1⟩]; exact Finset.mem_singleton_self _)))⟩,
          hinter_le hFZ hsepF⟩
      · let r := Classical.choose (hex_cut_PR0 F hF ht1 hnkPR)
        let k := Classical.choose (Classical.choose_spec (hex_cut_PR0 F hF ht1 hnkPR))
        let Q₁ := Classical.choose (Classical.choose_spec (Classical.choose_spec (hex_cut_PR0 F hF ht1 hnkPR)))
        have hsp := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hex_cut_PR0 F hF ht1 hnkPR)))
        have hQ₁Z := mem_of_pow_mul_mem_U_of_kept hZp hZht hkPR (hfac_irr F hF).ne_zero hsp.2.2.1 hFZ hsepF hsp.1 hsp.2.1 hsp.2.2.2.2.2.2.2
        refine ⟨(F, Q₁), Finset.mem_biUnion.mpr ⟨F, hF, Finset.mem_union_right _
          (by dsimp only [pairs1_PR0]; rw [dif_pos ⟨hF, ht1, hnkPR⟩]; exact Finset.mem_singleton_self _)⟩,
          hinter_le hFZ hQ₁Z⟩
    refine ⟨?_, ?_, ?_⟩
    · intro hk60 hno60
      by_cases ht0 : (shape F).t = 0
      · exact hhandle_t0 ht0
      · have ht1 : 1 ≤ (shape F).t := by omega
        by_cases hkF : IsKeptFactor B_8K60 (toGen F)
        · exact absurd hFZ (hno60 F hF ht1 hkF)
        · exact hhandle_nk60 ht1 hkF (Or.inl hk60)
    · intro hk30 hno30
      by_cases ht0 : (shape F).t = 0
      · exact hhandle_t0 ht0
      · have ht1 : 1 ≤ (shape F).t := by omega
        by_cases hkF : IsKeptFactor B_8K30 (toGen F)
        · exact absurd hFZ (hno30 F hF ht1 hkF)
        · exact hhandle_nk30 ht1 hkF hk30
    · intro hk30 hkPR hno30PR
      by_cases ht0 : (shape F).t = 0
      · exact hhandle_t0 ht0
      · have ht1 : 1 ≤ (shape F).t := by omega
        by_cases hkF30 : IsKeptFactor B_8K30 (toGen F)
        · by_cases hkFPR : IsKeptFactor B_PR0 (toGen F)
          · exact absurd hFZ (hno30PR F hF ht1 hkF30 hkFPR)
          · exact hhandle_nkPR ht1 hkFPR hkPR
        · exact hhandle_nk30 ht1 hkF30 hk30

end
end Koala6978.Jet4.Subcase2bAncAux
