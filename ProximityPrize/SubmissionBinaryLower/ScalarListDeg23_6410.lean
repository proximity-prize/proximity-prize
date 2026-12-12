import ProximityPrize.SubmissionBinaryLower.ScalarListCore6410
import ProximityPrize.SubmissionBinaryLower.CubicCaseS36410
import ProximityPrize.SubmissionBinaryLower.QuadraticCase6410
import ProximityPrize.SubmissionBinaryLower.Binary6410CertsT1T2
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6410ScalarListHelpers

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params hiding A
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6401KerD2 B6402HardFactor B6402MixedDegree
open B6407HybridP64 (A linePow eval_linePow arklibBoundPowQ)
open B6401FactorBound (G_val cLiftZ evalZContact_cLiftZ cLiftZ_natDegree cLiftZ_wdeg
  cLiftZ_sum_kerDBasisPoly wdegBi_ge_natDegree_mul)
open B6407HardScalarResidual (fits)
open BCHKSSubstitutionVanish
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 6500

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X

/-! ### Part 3: Cubic scalar factor (`d = 3`, `≤ 5_000_000_016`) -/

theorem card_roots_biPoly_le {g : BiPoly K} (hg : g ≠ 0) (T : Finset (Polynomial K))
    (hT : ∀ P ∈ T, g.eval P = 0) : T.card ≤ g.natDegree := by
  have hsub : T ⊆ g.roots.toFinset := fun P hP =>
    Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hg).mpr (hT P hP))
  exact (Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' g))

private lemma finset_sum_coeff_bi {R : Type*} [Semiring R] {ι : Type*} (s : Finset ι)
    (f : ι → Polynomial R) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Polynomial.coeff_add, ih, Finset.sum_insert ha]

theorem not_irred_kerD2_coeff1_zero {F0 : ContactPoly K}
    (hirr : Irreducible F0) (hD : contactDeriv F0 = 0) (hdeg : F0.natDegree = 2) (hf1 : F0.coeff 1 = 0) :
    False := by
  classical
  have ⟨hf2_d, _, _, _, hf0_d, _⟩ := B6401SmallAlg.kerD2_pde_facts hD (le_of_eq hdeg)
  have hf0_evY : ∀ j, j % 2 = 1 → (F0.coeff 0).coeff j = 0 :=
    (B6401SmallAlg.deriv_eq_zero_iff_even_coeffs (F0.coeff 0)).mp (by rw [hf0_d, hf1, B6401FactorBound.dXBi_zero])
  have hf2_evY : ∀ j, j % 2 = 1 → (F0.coeff 2).coeff j = 0 :=
    (B6401SmallAlg.deriv_eq_zero_iff_even_coeffs (F0.coeff 2)).mp hf2_d
  have hX_ev : ∀ k j i, i % 2 = 1 → (((F0.coeff k).coeff j).coeff i) = 0 := by
    intro k j i hi
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ 3 ≤ k by omega) with rfl | rfl | rfl | hk3
    · have h0 := congrArg (fun Q : ContactPoly K => ((Q.coeff 0).coeff j).coeff (i - 1)) hD
      rw [coeff_contactDeriv, Polynomial.coeff_zero, Polynomial.coeff_zero, Polynomial.coeff_zero] at h0
      simp only [↓reduceIte, add_zero, coeff_dXBi, Polynomial.coeff_derivative] at h0
      have hi1 : i - 1 + 1 = i := by omega
      have hcast : ((i - 1 : ℕ) : K) + 1 = 1 := by
        have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
        have : ((i - 1 : ℕ) : K) = 0 := by
          rw [show i - 1 = 2 * ((i - 1) / 2) by omega]; push_cast; rw [h2, zero_mul]
        rw [this, zero_add]
      rw [hi1, hcast, mul_one] at h0; exact h0
    · rw [hf1]; simp
    · have h2d := congrArg (fun Q : ContactPoly K => ((Q.coeff 2).coeff j).coeff (i - 1)) hD
      simp only [coeff_contactDeriv, show (2 : ℕ) ≠ 0 by decide, ↓reduceIte, show (2 : ℕ) - 1 = 1 by rfl,
        hf1, Polynomial.derivative_zero, add_zero, Polynomial.coeff_zero, coeff_dXBi,
        Polynomial.coeff_derivative] at h2d
      have hi1 : i - 1 + 1 = i := by omega
      have hcast : ((i - 1 : ℕ) : K) + 1 = 1 := by
        have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
        have : ((i - 1 : ℕ) : K) = 0 := by
          rw [show i - 1 = 2 * ((i - 1) / 2) by omega]; push_cast; rw [h2, zero_mul]
        rw [this, zero_add]
      rw [hi1, hcast, mul_one] at h2d; exact h2d
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (p := F0) (by omega), Polynomial.coeff_zero, Polynomial.coeff_zero]
  have hY_ev : ∀ k j, j % 2 = 1 → (F0.coeff k).coeff j = 0 := by
    intro k j hj
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ 3 ≤ k by omega) with rfl | rfl | rfl | hk3
    · exact hf0_evY j hj
    · rw [hf1]; simp
    · exact hf2_evY j hj
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (p := F0) (by omega), Polynomial.coeff_zero]
  have hfrob_surj : Function.Surjective (frobenius K 2) :=
    Finite.surjective_of_injective (frobenius_inj K 2)
  let sqrtF (a : K) : K := Classical.choose (hfrob_surj a)
  have hsqrtF : ∀ a : K, (sqrtF a) ^ 2 = a := fun a => Classical.choose_spec (hfrob_surj a)
  let mkBi (g : BiPoly K) : BiPoly K :=
    ∑ j ∈ Finset.range (g.natDegree / 2 + 1), Polynomial.monomial j
      (∑ i ∈ Finset.range ((g.coeff (2 * j)).natDegree / 2 + 1),
        Polynomial.monomial i (sqrtF ((g.coeff (2 * j)).coeff (2 * i))))
  have hmkBi_sq : ∀ g : BiPoly K,
      (∀ j, j % 2 = 1 → g.coeff j = 0) → (∀ j i, i % 2 = 1 → (g.coeff j).coeff i = 0) →
      (mkBi g) ^ 2 = g := by
    intro g hgY hgX
    dsimp only [mkBi]
    rw [sum_pow_char 2]
    apply Polynomial.ext; intro j; apply Polynomial.ext; intro i
    rw [finset_sum_coeff_bi, finset_sum_coeff_bi]
    by_cases hj : j % 2 = 0
    · by_cases hj_le : j / 2 < g.natDegree / 2 + 1
      · rw [Finset.sum_eq_single (j / 2)]
        · rw [sq, Polynomial.monomial_mul_monomial, ← sq, sum_pow_char 2, show j / 2 + j / 2 = j by omega,
            Polynomial.coeff_monomial_same, finset_sum_coeff_bi, show 2 * (j / 2) = j by omega]
          by_cases hi : i % 2 = 0
          · by_cases hi_le : i / 2 < (g.coeff j).natDegree / 2 + 1
            · rw [Finset.sum_eq_single (i / 2)]
              · rw [sq, Polynomial.monomial_mul_monomial, ← sq, hsqrtF, show i / 2 + i / 2 = i by omega,
                  show 2 * (i / 2) = i by omega, Polynomial.coeff_monomial_same]
              · intro i' _ hne
                rw [sq, Polynomial.monomial_mul_monomial]
                simp only [Polynomial.coeff_monomial, Finsupp.single_apply, if_neg (show i' + i' ≠ i by omega)]
              · intro h; exact absurd (Finset.mem_range.mpr hi_le) h
            · rw [Finset.sum_eq_zero]
              · symm; exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
              · intro i' hi'; rw [sq, Polynomial.monomial_mul_monomial]
                simp only [Polynomial.coeff_monomial, Finsupp.single_apply,
                  if_neg (show i' + i' ≠ i by have := Finset.mem_range.mp hi'; omega)]
          · rw [Finset.sum_eq_zero, hgX j i (by omega)]
            intro i' _; rw [sq, Polynomial.monomial_mul_monomial]
            simp only [Polynomial.coeff_monomial, Finsupp.single_apply, if_neg (show i' + i' ≠ i by omega)]
        · intro j' _ hne
          rw [sq, Polynomial.monomial_mul_monomial]
          simp only [Polynomial.coeff_monomial, Finsupp.single_apply, if_neg (show j' + j' ≠ j by omega), Polynomial.coeff_zero]
        · intro h; exact absurd (Finset.mem_range.mpr hj_le) h
      · rw [Finset.sum_eq_zero]
        · symm; rw [Polynomial.coeff_eq_zero_of_natDegree_lt (p := g) (by omega), Polynomial.coeff_zero]
        · intro j' hj'; rw [sq, Polynomial.monomial_mul_monomial]
          simp only [Polynomial.coeff_monomial, Finsupp.single_apply,
            if_neg (show j' + j' ≠ j by have := Finset.mem_range.mp hj'; omega), Polynomial.coeff_zero]
    · rw [Finset.sum_eq_zero, hgY j (by omega), Polynomial.coeff_zero]
      intro j' _; rw [sq, Polynomial.monomial_mul_monomial]
      simp only [Polynomial.coeff_monomial, Finsupp.single_apply, if_neg (show j' + j' ≠ j by omega), Polynomial.coeff_zero]
  let H0 : ContactPoly K := Polynomial.C (mkBi (F0.coeff 0)) + Polynomial.C (mkBi (F0.coeff 2)) * Polynomial.X
  have hH0_sq : H0 ^ 2 = F0 := by
    have h2C : (2 : ContactPoly K) = 0 := CharTwo.two_eq_zero
    have hsq : H0 ^ 2 = Polynomial.C ((mkBi (F0.coeff 0)) ^ 2) + Polynomial.C ((mkBi (F0.coeff 2)) ^ 2) * Polynomial.X ^ 2 := by
      dsimp only [H0]; rw [map_pow, map_pow]
      linear_combination (Polynomial.C (mkBi (F0.coeff 0)) * Polynomial.C (mkBi (F0.coeff 2)) * Polynomial.X) * h2C
    rw [hsq, hmkBi_sq (F0.coeff 0) (hY_ev 0) (hX_ev 0), hmkBi_sq (F0.coeff 2) (hY_ev 2) (hX_ev 2)]
    apply Polynomial.ext; intro k
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ 3 ≤ k by omega) with rfl | rfl | rfl | hk3
    · simp [Polynomial.coeff_C_mul_X_pow]
    · simp [hf1, Polynomial.coeff_C_mul_X_pow]
    · simp [Polynomial.coeff_C_mul_X_pow]
    · rw [Polynomial.coeff_add, Polynomial.coeff_C, if_neg (by omega), zero_add,
        Polynomial.coeff_C_mul_X_pow, if_neg (by omega), Polynomial.coeff_eq_zero_of_natDegree_lt (p := F0) (by omega)]
  have hH0_deg : H0.natDegree = 1 := by
    have hH0_ne : H0 ≠ 0 := fun h0 => hirr.ne_zero (by rw [← hH0_sq, h0, zero_pow (by norm_num)])
    have h1 := Polynomial.natDegree_mul hH0_ne hH0_ne
    rw [← sq, hH0_sq, hdeg] at h1; omega
  rcases hirr.isUnit_or_isUnit (by rw [← hH0_sq, sq] : F0 = H0 * H0) with hu | hu <;>
    exact absurd (Polynomial.natDegree_eq_zero_of_isUnit hu) (by omega)

private theorem scalar_wYZ1_le_194 {W s : ℕ} (hW : W ≤ 20740523)
    (F₀ : ContactPoly K) (hD : contactDeriv F₀ = 0) (hdeg : F₀.natDegree ≤ s) (hw : wdeg wY F₀ ≤ W) :
    wYZ 1 (cLiftZ F₀) ≤ 194 := by
  obtain ⟨f_coord, hF0_eq, _⟩ :=
    (mem_kerD_iff_exists_unique_coords (wY := wY) (W := W) (s := s) (by decide) F₀).mp ⟨hD, hdeg, hw⟩
  let fc : KerDIdx wY W s → K[X] := fun e => Polynomial.C (f_coord e)
  have hF : cLiftZ F₀ = ∑ e, cC (fc e) * kerDBasisPoly e.1 := by
    rw [← cLiftZ_sum_kerDBasisPoly, ← hF0_eq]
  rw [hF]
  apply wYZ_sum_kerDBasisPoly_le (by decide : 0 < wY) fc
  intro e _
  have grade := B6402Moments.global_grade_le wY W s (by decide) e
  unfold B6402SeedCoordinates.grade at grade
  have room : W / (wY - 1) ≤ 194 := (Nat.div_le_div_right hW).trans (by decide : 20740523 / (wY - 1) ≤ 194)
  simp only [fc, Polynomial.natDegree_C, zero_add, one_mul]
  clear * - grade room
  omega

theorem cubic_scalar_6410 (u : I → K) (F₀ : ContactPoly K)
    (hirr : Irreducible F₀) (hD : contactDeriv F₀ = 0)
    (hdeg : F₀.natDegree = 3) (hW : wdeg wY F₀ ≤ 20740523)
    (T : Finset (K[X]))
    (hT : ∀ P ∈ T, P.natDegree ≤ wY ∧ A ≤ (fits u P).card ∧ evalContact F₀ P = 0) :
    T.card ≤ 5_000_000_016 := by
  classical
  let W := wdeg wY F₀
  let f3 := F₀.coeff 3
  have hf3 : f3 ≠ 0 := by
    have h1 : f3 = F₀.leadingCoeff := by dsimp only [f3]; rw [← hdeg, Polynomial.coeff_natDegree]
    rw [h1]; exact Polynomial.leadingCoeff_ne_zero.mpr hirr.ne_zero
  have hf3_deriv : f3.derivative = 0 := by
    have h := congrArg (fun p : ContactPoly K => p.coeff 4) hD
    rw [coeff_contactDeriv, Polynomial.coeff_zero,
        Polynomial.coeff_eq_zero_of_natDegree_lt (p := F₀) (by omega)] at h
    simpa [f3, B6401FactorBound.dXBi_zero] using h
  obtain ⟨b, hb⟩ := B6410KerD3Orders.even_natDegree_of_derivative_zero (R := Polynomial K) hf3 hf3_deriv
  have hdb : f3.natDegree = 2 * b := by omega
  have hweight := B6401PointSurplus.wdegBi_coeff_le_of_wdeg (W := W) (le_refl (wdeg wY F₀)) 3 hf3
  have hY := wdegBi_ge_natDegree_mul wY f3 hf3
  have hw : wY = 1048575 := rfl
  have hlo : (3 + 2 * b) * wY - 3 ≤ W := by
    dsimp only [f3] at hY hdb
    rw [hw] at hweight hY ⊢; rw [hdb] at hY; omega
  have hb8 : b ≤ 8 := by change W ≤ 20740523 at hW; rw [hw] at hlo; omega
  have hdeg3 : f3.natDegree ≤ 16 := by omega
  let Tf3 := T.filter fun P => f3.eval P = 0
  let clean := T.filter fun P => f3.eval P ≠ 0
  have hTf3 : Tf3.card ≤ 16 :=
    (card_roots_biPoly_le hf3 Tf3 (fun P hP => (Finset.mem_filter.mp hP).2)).trans hdeg3
  have hclean : clean.card ≤ 5_000_000_000 := by
    by_cases hnon : clean.Nonempty
    · obtain ⟨P₀, hP₀⟩ := hnon
      obtain ⟨hP₀T, hP₀ne⟩ := Finset.mem_filter.mp hP₀
      obtain ⟨f_coord, hF0_eq, _⟩ :=
        (mem_kerD_iff_exists_unique_coords (wY := wY) (W := W) (s := 3) (by decide) F₀).mp ⟨hD, hdeg.le, le_rfl⟩
      let fc : KerDIdx wY W 3 → K[X] := fun e => Polynomial.C (f_coord e)
      let F : ContactPoly K[X] := cLiftZ F₀
      have hF : F = ∑ e, cC (fc e) * kerDBasisPoly e.1 := by
        rw [← cLiftZ_sum_kerDBasisPoly, ← hF0_eq]
      have hirrF : Irreducible F := B6402ScalarLift.irreducible F₀ hirr
      have hDF : F.natDegree = 3 := (cLiftZ_natDegree F₀).trans hdeg
      have hWF : wdeg wY F = W := cLiftZ_wdeg
      have hZ : wYZ 1 F ≤ 213 := (scalar_wYZ1_le_194 hW F₀ hD hdeg.le le_rfl).trans (by decide)
      let L (i : I) := ∑ e, locC (fc e) *
        kerDLocalPoly (C (BinaryIRSProfile.domain i)) (linePow u (fun _ => 0) 1 i) e.1
      have hL (i : I) : L i ≠ 0 := B6401PointSurplus.localShift_ne_zero _ _ fc (hF ▸ hirrF.ne_zero)
      let k (i : I) := B6401PointSurplus.exactTwOrd (L i)
      have hk (i : I) : twOrdGE (L i) (k i) ∧ ∃ p q, p + q = k i ∧ twCoeff (L i) p q ≠ 0 :=
        ⟨B6401PointSurplus.twOrdGE_exactTwOrd (hL i), B6401PointSurplus.exists_twCoeff_exactTwOrd (hL i)⟩
      have hFz : f3 = (∑ e : KerDIdx wY W 3, cC ((fc e).eval 0) * kerDBasisPoly e.1).coeff 3 := by
        simp only [f3, fc, Polynomial.eval_C, ← hF0_eq]
      have hloc (i : I) := B6401PointSurplus.twOrdGE_evalZLocal_sum (BinaryIRSProfile.domain i) (linePow u (fun _ => 0) 1 i) fc 0 (hk i).1
      have hwt : wdegBi wY f3 ≤ W - 3 * (wY - 1) := Nat.le_sub_of_add_le hweight
      have hm := B6401KerD2.sum_biMultGE_eval_le BinaryIRSProfile.domain (fits u P₀) wY _ f3 P₀
        (fun i => B6410KerD3Orders.cubicMultiplicity (k i)) (hT P₀ hP₀T).1 hwt hP₀ne (by
          intro i hi
          rw [show P₀.eval (BinaryIRSProfile.domain i) = u i from (Finset.mem_filter.mp hi).2, hFz]
          exact B6410KerD3Orders.cubic_biMultGE (by decide) _ _ _ (by simpa [eval_linePow] using hloc i))
      have hdlc : f3.leadingCoeff.natDegree ≤ W - 3 * (wY - 1) - 2 * b * wY := by
        have hx := (wdegBi_le_iff _ _ _).mp hwt f3.natDegree f3.leadingCoeff.natDegree
          (by rw [Polynomial.coeff_natDegree, Polynomial.coeff_natDegree]
              exact Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hf3))
        rw [hdb] at hx; omega
      have hlead := B6401KerD2.sum_ord_univariate_le BinaryIRSProfile.domain Finset.univ f3.leadingCoeff
        (Polynomial.leadingCoeff_ne_zero.mpr hf3) (fun i => B6410KerD3Orders.leadingMultiplicity b (k i)) (by
          intro i _
          exact B6410KerD3Orders.leadingCoeff_pow_dvd (by decide) _ _ _ (by simpa [eval_linePow] using hloc i) hFz hdb)
      obtain ⟨c, hc, hcb, hcl, hcu⟩ := B6410CubicCase.interval_cover b W hb8 hlo hW
      obtain ⟨t, ht, hs⟩ := B6410CubicCase.exists_ticket c hc k (fits u P₀) BinaryIRSProfile.card_index (hT P₀ hP₀T).2.1
        (hm.trans (Nat.sub_le_sub_right hcu _)) (by
          rw [hcb]
          exact hlead.trans (hdlc.trans (Nat.sub_le_sub_right (Nat.sub_le_sub_right hcu _) _)))
      have ht' := List.all_eq_true.mp hc.1 t ht
      have ht_valid := ht'
      unfold B6410CubicCase.Ticket.valid at ht_valid
      obtain ⟨hm_pos, hdeg_t, hH_t, hwidth_t, hcap_t⟩ := of_decide_eq_true ht_valid
      have hN : Fintype.card I = N := BinaryIRSProfile.card_index
      have hsur := B6410CubicCase.quotient_surplus t ht' hcl hN hs
      let k' (i : I) := min (k i) t.m
      have hex : ∀ i : I,
          let Li := ∑ e, locC (fc e) *
            kerDLocalPoly (C (BinaryIRSProfile.domain i)) (linePow u (fun _ => 0) 1 i) e.1
          k' i ≤ t.m ∧ (k' i < t.m → twOrdGE Li (k' i) ∧ ∃ p q, p + q = k' i ∧ twCoeff Li p q ≠ 0) := by
        intro i; refine ⟨min_le_right _ _, fun h => ?_⟩
        have he : k' i = k i := by dsimp [k'] at *; omega
        simpa only [he] using hk i
      rw [← hN] at hsur
      obtain ⟨G, hGne, _, hGdeg, hGW, _, hGZ, hndvd, hGvan, _⟩ :=
        B6401QuotBridge.exists_quotient_contact_interpolant_wtd_any
          (dy := 1) (d := 3) (D_ZF := 213) (W_F := W)
          (m := t.m) (W := t.weight) (s := t.s) (D_Z' := t.height)
          BinaryIRSProfile.domain (linePow u (fun _ => 0) 1) (by decide) hdeg_t hH_t
          (by simpa using hwidth_t) (B6407HybridP64.linePow_natDegree_le u (fun _ => 0) 1)
          fc (hF ▸ hZ) (hF ▸ hirrF.ne_zero) (hF ▸ hDF) (hF ▸ hWF) k' hex (by simpa using hsur)
      let Φ := Polynomial.resultant F G 3 t.s
      have hΦ : Φ ≠ 0 := resultant_ne_zero_of_not_dvd F G 3 t.s
        (B6401Main.irreducible_liftCRat_of_irred hirrF (by omega)) hDF (by decide) hGdeg hGne
        (fun hdvd => hndvd (by rwa [← hF]))
      have hWmin : 3 * (wY - 1) ≤ W := by rw [hw] at hlo ⊢; omega
      have hΦW := weightedSupportDegree_resultant_le F G wY W t.weight 3 t.s hWF.le hGW hWmin
      have hB : Φ.natDegree ≤ t.degree c.upper := by
        apply (natDegree_le_weightedSupportDegree_div Φ wY (by decide)).trans
        apply Nat.div_le_div_right
        exact hΦW.trans (Nat.add_le_add_left (Nat.mul_le_mul_left t.s (Nat.sub_le_sub_right hcu _)) _)
      have hHZ : ∀ j a, ((Φ.coeff j).coeff a).natDegree ≤ t.resultantHeight :=
        degZ_resultant_le F G 3 t.s 213 t.height (natDegree_Z_le_of_wYZ hZ) hGZ
      have hH_le : t.resultantHeight ≤ B6410CubicCase.quotCap := by
        exact_mod_cast (le_max_left (t.resultantHeight : ℚ) _).trans hcap_t
      have hdeg_le : t.degree c.upper ≤ 5_000_000_000 := by
        rcases Nat.eq_zero_or_pos (t.degree c.upper) with h0 | hpos
        · omega
        · have h1 : ((1048576 * t.degree c.upper : ℕ) : ℚ) ≤ (B6410CubicCase.quotCap : ℚ) := by
            have hge := arklibBoundPowQ_one_ge (deg := t.degree c.upper) (height := t.resultantHeight) hpos
            have heq : arklibBoundPowQ 1 (t.degree c.upper) t.resultantHeight =
                B6410CubicCase.arklibBoundPowQ 1 (t.degree c.upper) t.resultantHeight := rfl
            rw [heq] at hge
            exact hge.trans ((le_max_right _ _).trans hcap_t)
          have h2 : 1048576 * t.degree c.upper ≤ B6410CubicCase.quotCap := by exact_mod_cast h1
          unfold B6410CubicCase.quotCap at h2; omega
      have hroom : (∅ : Finset K).card + t.resultantHeight < Fintype.card K := by
        rw [Finset.card_empty, zero_add, BF64.card_ext3]
        exact hH_le.trans_lt (by unfold B6410CubicCase.quotCap; norm_num)
      have hΦvan : ∀ z ∉ (∅ : Finset K), ∀ P ∈ clean, triEval Φ z P = 0 := by
        intro z _ P hP
        have hPT := (Finset.mem_filter.mp hP).1
        have hFP : evalContact (evalZContact F z) P = 0 := by
          rw [evalZContact_cLiftZ]; exact (hT P hPT).2.2
        have onG : evalContact (evalZContact G z) P = 0 := by
          apply hGvan A
            (by unfold B6410CubicCase.Ticket.weight B6410CubicCase.A A
                have hpos : 1 ≤ 2 * 1481466 * t.m := Nat.le_trans (by decide) (Nat.mul_le_mul_left _ hm_pos)
                omega)
            z P (hT P hPT).1 (fits u P) (hT P hPT).2.1
          · intro i hi; rw [eval_linePow]; simpa using (Finset.mem_filter.mp hi).2
          · exact hF ▸ hFP
        exact triEval_resultant_eq_zero F G 3 t.s hDF.le hGdeg (by omega) z P hFP onG
      exact (B6402ScalarEquation.count Φ hΦ t.resultantHeight hHZ ∅ hroom clean hΦvan).trans (hB.trans hdeg_le)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hnon, Finset.card_empty]; omega
  have hcov : T ⊆ clean ∪ Tf3 := by
    intro P hP
    by_cases h0 : f3.eval P = 0
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hP, h0⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hP, h0⟩)
  have htot := (Finset.card_le_card hcov).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add hclean hTf3))
  omega

/-! ### Part 4: Quadratic scalar factor (`d = 2`, `≤ 1_500_000_000_050`) -/

private theorem scalar_of_tilted_cover {d2 dg d1 ds mode : ℕ} {l uq : ℚ}
    (cover : B6410TiltedT3.Covers d2 dg d1 ds mode l uq)
    {u : I → K} {F₀ : ContactPoly K} (model : B6407WeightedQuadratic.Model u (fun _ => 0))
    (lift : model.F = cLiftZ F₀) (seed : mixed 1 model.F ≤ 196)
    (r : I → ℕ) (fz : Finset I) (g : ℚ)
    (lo : l ≤ (model.WF : ℚ) / wY) (hi : (model.WF : ℚ) / wY ≤ uq)
    (gl : (dg : ℚ) ≤ g) (gu : g ≤ B6410TiltedT3.top d2 dg d1 ((model.WF : ℚ) / wY))
    (geom : B6410TiltedT3.Profile d2 dg d1 ds mode model.k r fz ((model.WF : ℚ) / wY) g)
    (T : Finset (K[X]))
    (hP : ∀ P ∈ T, P.natDegree ≤ wY)
    (hmany : ∀ P ∈ T, A ≤ (fits u P).card)
    (hvan : ∀ P ∈ T, evalContact F₀ P = 0)
    (hnonzero : ∀ P ∈ T, (F₀.coeff 1).eval P ≠ 0) :
    T.card ≤ 99950 := by
  obtain ⟨p, ok, price, rfl, rfl, rfl, rfl, rfl, low, high⟩ := cover _ lo hi
  obtain ⟨R, ne, rb, cap, zero⟩ := B6410TiltedT3.from_plan model (seed.trans (by decide)) p ok r fz g low high gl gu geom
  have hroom : (∅ : Finset K).card + B6410TiltedT3.height p < Fintype.card K := by
    rw [Finset.card_empty, zero_add, BF64.card_ext3]
    exact price.2.2
  have hRvan : ∀ z ∉ (∅ : Finset K), ∀ P ∈ T, triEval R z P = 0 := by
    intro z _ P hPT
    have hv : evalContact (evalZContact model.F z) P = 0 := by
      rw [lift, evalZContact_cLiftZ]; exact hvan P hPT
    have hnz : triEval (model.F.coeff 1) z P ≠ 0 := by
      rw [lift]
      have hc := congrArg (fun q : ContactPoly K => q.coeff 1) (evalZContact_cLiftZ F₀ z)
      simp only [evalZContact, Polynomial.coeff_map, Polynomial.coe_mapRingHom] at hc
      change (((cLiftZ F₀).coeff 1).map (Polynomial.mapRingHom (evalRingHom z))).eval P ≠ 0
      rw [hc]
      exact hnonzero P hPT
    exact zero z P (fits u P) (hP P hPT) (hmany P hPT)
      (fun i hi => by simpa using (Finset.mem_filter.mp hi).2) hv hnz
  exact (B6402ScalarEquation.count R ne (B6410TiltedT3.height p) cap ∅ hroom T hRvan).trans (rb.trans price.2.1)

private theorem scalar_of_t2_recovery
    {u : I → K} {F₀ : ContactPoly K} (model : B6407WeightedQuadratic.Model u (fun _ => 0))
    (lift : model.F = cLiftZ F₀) (seed : mixed 1 model.F ≤ 196)
    (fz : Finset I)
    (lo : (47 : ℚ) / 20 ≤ (model.WF : ℚ) / wY) (hi : (model.WF : ℚ) / wY ≤ 5 / 2)
    (geom : B6410TiltedT3.T2Profile model.k fz ((model.WF : ℚ) / wY))
    (T : Finset (K[X]))
    (hP : ∀ P ∈ T, P.natDegree ≤ wY)
    (hmany : ∀ P ∈ T, A ≤ (fits u P).card)
    (hvan : ∀ P ∈ T, evalContact F₀ P = 0)
    (hnonzero : ∀ P ∈ T, (F₀.coeff 1).eval P ≠ 0) :
    T.card ≤ 99950 := by
  obtain ⟨R, ne, rb, cap, zero⟩ := B6410TiltedT3.from_t2_recovery model (seed.trans (by decide)) fz lo hi geom
  have hroom : (∅ : Finset K).card + B6410TiltedT3.t2Height < Fintype.card K := by
    rw [Finset.card_empty, zero_add, BF64.card_ext3]
    exact B6410TiltedT3.t2Priced.2.2
  have hRvan : ∀ z ∉ (∅ : Finset K), ∀ P ∈ T, triEval R z P = 0 := by
    intro z _ P hPT
    have hv : evalContact (evalZContact model.F z) P = 0 := by
      rw [lift, evalZContact_cLiftZ]; exact hvan P hPT
    have hnz : triEval (model.F.coeff 1) z P ≠ 0 := by
      rw [lift]
      have hc := congrArg (fun q : ContactPoly K => q.coeff 1) (evalZContact_cLiftZ F₀ z)
      simp only [evalZContact, Polynomial.coeff_map, Polynomial.coe_mapRingHom] at hc
      change (((cLiftZ F₀).coeff 1).map (Polynomial.mapRingHom (evalRingHom z))).eval P ≠ 0
      rw [hc]
      exact hnonzero P hPT
    exact zero z P (fits u P) (hP P hPT) (hmany P hPT)
      (fun i hi => by simpa using (Finset.mem_filter.mp hi).2) hv hnz
  exact (B6402ScalarEquation.count R ne B6410TiltedT3.t2Height cap ∅ hroom T hRvan).trans (rb.trans B6410TiltedT3.t2Priced.2.1)

private lemma mapC_kerDLocalPoly (x0 y0 : K) (e : ℕ × ℕ × ℕ × ℕ) :
    (kerDLocalPoly x0 y0 e).map (Polynomial.mapRingHom (Polynomial.mapRingHom Polynomial.C)) =
      kerDLocalPoly (Polynomial.C x0) (Polynomial.C y0) e := by
  let ψ : LocalPoly K →+* LocalPoly (Polynomial K) :=
    Polynomial.mapRingHom (Polynomial.mapRingHom (Polynomial.mapRingHom (Polynomial.C : K →+* Polynomial K)))
  change ψ (kerDLocalPoly x0 y0 e) = kerDLocalPoly (Polynomial.C x0) (Polynomial.C y0) e
  have hC : ∀ a : K, ψ (locC a) = locC (Polynomial.C a) := fun a => by unfold ψ locC; simp [Polynomial.map_C]
  have hR : ψ locR = locR := by unfold ψ locR; simp [Polynomial.map_C, Polynomial.map_X]
  have hW : ψ locW = locW := by unfold ψ locW; simp [Polynomial.map_C, Polynomial.map_X]
  have hT : ψ locT = locT := by unfold ψ locT; simp [Polynomial.map_X]
  have hU : ψ localU = localU := by unfold localU; rw [map_add, map_pow, map_mul, map_pow, hW, hT, hR]
  unfold kerDLocalPoly
  rw [map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow,
    map_add, map_add, map_mul, map_add, map_add,
    hR, hW, hT, hU, hC, hC, hC, hC, map_pow, map_pow]

theorem htw_lift_const {W_F d : ℕ} (u : I → K) (fc : KerDIdx wY W_F d → K) (i : I) (r : ℕ) :
    (twOrdGE (∑ e : KerDIdx wY W_F d, locC (fc e) * kerDLocalPoly (BinaryIRSProfile.domain i) (u i) e.1) r →
     twOrdGE (∑ e : KerDIdx wY W_F d, locC (Polynomial.C (fc e)) *
       kerDLocalPoly (C (BinaryIRSProfile.domain i)) (C (u i)) e.1) r) ∧
    ((∃ p q, p + q = r ∧ twCoeff (∑ e : KerDIdx wY W_F d, locC (fc e) *
        kerDLocalPoly (BinaryIRSProfile.domain i) (u i) e.1) p q ≠ 0) →
     (∃ p q, p + q = r ∧ twCoeff (∑ e : KerDIdx wY W_F d, locC (Polynomial.C (fc e)) *
        kerDLocalPoly (C (BinaryIRSProfile.domain i)) (C (u i)) e.1) p q ≠ 0)) := by
  have hlocal_lift :
      (∑ e : KerDIdx wY W_F d, locC (Polynomial.C (fc e)) *
        kerDLocalPoly (Polynomial.C (BinaryIRSProfile.domain i)) (Polynomial.C (u i)) e.1) =
      (∑ e : KerDIdx wY W_F d, locC (fc e) * kerDLocalPoly (BinaryIRSProfile.domain i) (u i) e.1).map
        (Polynomial.mapRingHom (Polynomial.mapRingHom Polynomial.C)) := by
    let ψ : LocalPoly K →+* LocalPoly (Polynomial K) :=
      Polynomial.mapRingHom (Polynomial.mapRingHom (Polynomial.mapRingHom (Polynomial.C : K →+* Polynomial K)))
    change _ = ψ _
    rw [map_sum]
    apply Finset.sum_congr rfl; intro e _
    rw [map_mul]
    exact congrArg₂ (· * ·) (by unfold ψ locC; simp [Polynomial.map_C])
      (mapC_kerDLocalPoly (BinaryIRSProfile.domain i) (u i) e.1).symm
  rw [hlocal_lift]
  constructor
  · intro h p q hpq
    simp only [twCoeff, Polynomial.coeff_map, Polynomial.coe_mapRingHom]
    change Polynomial.map Polynomial.C (twCoeff _ p q) = 0
    rw [h p q hpq, Polynomial.map_zero]
  · rintro ⟨p, q, hpq, hne⟩
    refine ⟨p, q, hpq, ?_⟩
    simp only [twCoeff, Polynomial.coeff_map, Polynomial.coe_mapRingHom]
    exact (Polynomial.map_ne_zero_iff Polynomial.C_injective).mpr hne

theorem quadratic_scalar_6410 (u : I → K) (F₀ : ContactPoly K)
    (hirr : Irreducible F₀) (hD : contactDeriv F₀ = 0)
    (hdeg : F₀.natDegree = 2) (hW : wdeg wY F₀ ≤ 20740523)
    (T : Finset (K[X]))
    (hT : ∀ P ∈ T, P.natDegree ≤ wY ∧ A ≤ (fits u P).card ∧ evalContact F₀ P = 0) :
    T.card ≤ 1_500_000_000_050 := by
  classical
  let W_F := wdeg wY F₀
  have hWF_hi : (W_F : ℚ) / (wY : ℚ) ≤ B6410CertsT1T2.cMax := by
    rw [div_le_iff₀ (by decide : (0 : ℚ) < wY)]
    have h : (W_F : ℚ) ≤ 20740523 := by exact_mod_cast hW
    norm_num [wY, B6410CertsT1T2.cMax]; linarith
  by_cases hf1 : F₀.coeff 1 = 0
  · exact False.elim (not_irred_kerD2_coeff1_zero hirr hD hdeg hf1)
  · obtain ⟨f_coord, hF0_eq, _⟩ :=
      (mem_kerD_iff_exists_unique_coords (wY := wY) (W := W_F) (s := 2) (by norm_num [wY]) F₀).mp ⟨hD, le_of_eq hdeg, le_rfl⟩
    have hf2_ne : F₀.coeff 2 ≠ 0 := by
      rw [← hdeg, Polynomial.coeff_natDegree]; exact Polynomial.leadingCoeff_ne_zero.mpr hirr.ne_zero
    have hWF_lo : 2 * (wY - 1) ≤ W_F :=
      (Nat.le_add_left _ _).trans (B6401PointSurplus.wdegBi_coeff_le_of_wdeg (le_rfl : wdeg wY F₀ ≤ W_F) 2 hf2_ne)
    have hd1_le25 : (F₀.coeff 1).natDegree ≤ 25 := by
      have hw1 := B6401PointSurplus.wdegBi_le_of_wdeg_coeff hW 1
      have h1 := wdegBi_ge_natDegree_mul wY (F₀.coeff 1) hf1
      have hle := h1.trans hw1
      have hw : wY = 1048575 := rfl; rw [hw] at hle; omega
    have hd2_le25 : (F₀.coeff 2).natDegree ≤ 25 := by
      have hw2 := B6401PointSurplus.wdegBi_le_of_wdeg_coeff hW 2
      have h1 := wdegBi_ge_natDegree_mul wY (F₀.coeff 2) hf2_ne
      have hle := h1.trans hw2
      have hw : wY = 1048575 := rfl; rw [hw] at hle; omega
    let TF1 := T.filter fun P => (F₀.coeff 1).eval P = 0
    let TF2 := T.filter fun P => (F₀.coeff 2).eval P = 0
    let TF_cl := T.filter fun P => (F₀.coeff 1).eval P ≠ 0 ∧ (F₀.coeff 2).eval P ≠ 0
    have hTF1 : TF1.card ≤ 25 := (card_roots_biPoly_le hf1 TF1 (fun P hP => (Finset.mem_filter.mp hP).2)).trans hd1_le25
    have hTF2 : TF2.card ≤ 25 := (card_roots_biPoly_le hf2_ne TF2 (fun P hP => (Finset.mem_filter.mp hP).2)).trans hd2_le25
    have hTF_split : T.card ≤ TF_cl.card + 50 := by
      have hsub : T ⊆ TF_cl ∪ (TF1 ∪ TF2) := by
        intro P hP; simp only [Finset.mem_union, TF_cl, TF1, TF2, Finset.mem_filter]
        by_cases h1 : (F₀.coeff 1).eval P = 0
        · exact Or.inr (Or.inl ⟨hP, h1⟩)
        · by_cases h2 : (F₀.coeff 2).eval P = 0
          · exact Or.inr (Or.inr ⟨hP, h2⟩)
          · exact Or.inl ⟨hP, h1, h2⟩
      have hle := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_left (Finset.card_union_le _ _) _))
      omega
    have htw_lift := fun fc i r => htw_lift_const (W_F := W_F) (d := 2) u fc i r
    have hdeg_lift : (cLiftZ F₀).natDegree = F₀.natDegree := cLiftZ_natDegree F₀
    have hirr_rat := B6401Main.irreducible_liftCRat_of_irred (B6402ScalarLift.irreducible F₀ hirr) (by rw [hdeg_lift]; omega)
    have hwdeg_lift : wdeg wY (cLiftZ F₀) = W_F := cLiftZ_wdeg
    have hcl_card : TF_cl.card ≤ 1_500_000_000_000 := by
      by_cases hemp : TF_cl.Nonempty
      · obtain ⟨P₀, hP₀⟩ := hemp
        obtain ⟨hP₀T, hP₀1, hP₀2⟩ := Finset.mem_filter.mp hP₀
        let Loc (i : I) : LocalPoly K :=
          ∑ e : KerDIdx wY W_F 2, locC (f_coord e) * kerDLocalPoly (BinaryIRSProfile.domain i) (u i) e.1
        have hLoc_ne : ∀ i : I, Loc i ≠ 0 := fun i =>
          B6401PointSurplus.localShift_ne_zero (BinaryIRSProfile.domain i) (u i) f_coord (hF0_eq ▸ hirr.ne_zero)
        let k : I → ℕ := fun i => B6401PointSurplus.exactTwOrd (Loc i)
        have hvan : ∀ i, twOrdGE (Loc i) (k i) := fun i => B6401PointSurplus.twOrdGE_exactTwOrd (hLoc_ne i)
        have hcop_all : ∀ p : Polynomial (RatFunc K),
            p ∣ (F₀.coeff 0).map (algebraMap (Polynomial K) (RatFunc K)) →
            p ∣ (F₀.coeff 1).map (algebraMap (Polynomial K) (RatFunc K)) →
            p ∣ (F₀.coeff 2).map (algebraMap (Polynomial K) (RatFunc K)) →
            IsUnit p := fun p hp0 hp1 hp2 =>
          B6401PointSurplus.no_common_irred_factor_of_irred hirr (by omega) p fun k' => by
            rcases (show k' = 0 ∨ k' = 1 ∨ k' = 2 ∨ 3 ≤ k' by omega) with rfl | rfl | rfl | hk3
            · exact hp0
            · exact hp1
            · exact hp2
            · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), Polynomial.map_zero]; exact dvd_zero _
        rcases B6410QuadraticCase.t23_surplus_of_point f_coord u k hvan P₀ (hT P₀ hP₀T).1 (fits u P₀)
            (hT P₀ hP₀T).2.1 (fun i hi => (Finset.mem_filter.mp hi).2)
            (by rw [← hF0_eq]; exact hf1) (by rw [← hF0_eq]; exact hf2_ne)
            (by rw [← hF0_eq]; exact hP₀1) (by rw [← hF0_eq]; exact hP₀2)
            hWF_hi (by rw [← hF0_eq]; exact hcop_all) with ordinary | recovery
        · obtain ⟨m, s, cHiNum, cHiDen, δN, δD, hm, hs, hcHiD, hδN, hδD, hc_hi, hsurp, hchk⟩ := ordinary
          have hlift_eq : ∑ e : KerDIdx wY W_F 2, cC (Polynomial.C (f_coord e)) * kerDBasisPoly e.1 = cLiftZ F₀ := by
            rw [← cLiftZ_sum_kerDBasisPoly, ← hF0_eq]
          have hpos : (0 : ℚ) < (δN : ℚ) / (δD : ℚ) := div_pos (by exact_mod_cast hδN) (by exact_mod_cast hδD)
          exact card_le_of_degZ_zero_surplus_6410 u hchk (by omega) hs hm hcHiD hWF_lo hc_hi f_coord
            (by rw [hlift_eq]; exact hirr_rat) (by rw [hlift_eq, hdeg_lift, hdeg])
            (by rw [hlift_eq, hwdeg_lift]) k
            (fun i => ⟨(htw_lift f_coord i (k i)).1 (hvan i), fun _ =>
              (htw_lift f_coord i (k i)).2 (B6401PointSurplus.exists_twCoeff_exactTwOrd (hLoc_ne i))⟩)
            (hpos.trans hsurp) TF_cl (fun P hP => by
              have hPT := (Finset.mem_filter.mp hP).1
              exact ⟨(hT P hPT).1, (hT P hPT).2.1, by rw [← hF0_eq]; exact (hT P hPT).2.2⟩)
        · let F := cLiftZ F₀
          let fc (e : KerDIdx wY W_F 2) := Polynomial.C (f_coord e)
          have eq : F = ∑ e, cC (fc e) * kerDBasisPoly e.1 := by
            rw [← cLiftZ_sum_kerDBasisPoly, ← hF0_eq]
          have inv : contactDeriv F = 0 := by
            apply ((mem_kerD_iff_exists_unique_coords (wY := wY) (W := W_F) (s := 2) (by decide) F).mpr ?_).1
            refine ⟨fc, eq, ?_⟩
            intro c hc; funext i
            rw [← B6402SeedCoordinates.coord_sum (by decide : 0 < wY) c i, ← hc, eq,
              B6402SeedCoordinates.coord_sum (by decide : 0 < wY)]
          have sd : F.natDegree = 2 := hdeg_lift.trans hdeg
          have inputSeed : wYZ 1 F ≤ 194 := scalar_wYZ1_le_194 hW F₀ hD hdeg.le le_rfl
          have seed : mixed 1 F ≤ 196 := by
            apply (B6402MixedDegree.at_most_input 1 F).trans
            rw [sd, one_mul]; omega
          have line (i : I) : linePow u (fun _ => 0) 1 i = Polynomial.C (u i) := by simp [linePow]
          let model : B6407WeightedQuadratic.Model u (fun _ => 0) := {
            WF := W_F, fc := fc, F := F, eq := eq, weight := hwdeg_lift, slope := sd, invariant := inv,
            irreducible := B6402ScalarLift.irreducible F₀ hirr, lifted := hirr_rat, k := k,
            ord := fun i => by simpa only [line, B6402PrimarySystem.localized, fc] using (htw_lift f_coord i (k i)).1 (hvan i),
            exactOrd := fun i => by simpa only [line, B6402PrimarySystem.localized, fc] using
              (htw_lift f_coord i (k i)).2 (B6401PointSurplus.exists_twCoeff_exactTwOrd (hLoc_ne i)),
            lower := hWF_lo }
          rcases recovery with ⟨rr, g, lo, hi, gl, gu, prof⟩ | ⟨rr, g, lo, hi, gl, gu, prof⟩ | ⟨rr, g, lo, hi, gl, gu, prof⟩ | ⟨rr, g, lo, hi, gl, gu, prof⟩ | ⟨rr, g, lo, hi, gl, gu, prof⟩ | ⟨rr, g, lo, hi, gl, gu, prof⟩ | ⟨rr, g, lo, hi, gl, gu, prof⟩ | ⟨lo, hi, prof⟩
          · exact (scalar_of_tilted_cover B6410TiltedT3.cover0 model rfl seed rr (fits u P₀) g lo hi gl gu prof
              TF_cl (fun P hP => (hT P (Finset.mem_filter.mp hP).1).1)
              (fun P hP => (hT P (Finset.mem_filter.mp hP).1).2.1)
              (fun P hP => (hT P (Finset.mem_filter.mp hP).1).2.2)
              (fun P hP => (Finset.mem_filter.mp hP).2.1)).trans (by decide)
          · exact (scalar_of_tilted_cover B6410TiltedT3.cover1 model rfl seed rr (fits u P₀) g lo hi gl gu prof
              TF_cl (fun P hP => (hT P (Finset.mem_filter.mp hP).1).1)
              (fun P hP => (hT P (Finset.mem_filter.mp hP).1).2.1)
              (fun P hP => (hT P (Finset.mem_filter.mp hP).1).2.2)
              (fun P hP => (Finset.mem_filter.mp hP).2.1)).trans (by decide)
          · exact (scalar_of_tilted_cover B6410TiltedT3.cover2 model rfl seed rr (fits u P₀) g lo hi gl gu prof
              TF_cl (fun P hP => (hT P (Finset.mem_filter.mp hP).1).1)
              (fun P hP => (hT P (Finset.mem_filter.mp hP).1).2.1)
              (fun P hP => (hT P (Finset.mem_filter.mp hP).1).2.2)
              (fun P hP => (Finset.mem_filter.mp hP).2.1)).trans (by decide)
          · exact (scalar_of_tilted_cover B6410TiltedT3.cover3 model rfl seed rr (fits u P₀) g lo hi gl gu prof
              TF_cl (fun P hP => (hT P (Finset.mem_filter.mp hP).1).1)
              (fun P hP => (hT P (Finset.mem_filter.mp hP).1).2.1)
              (fun P hP => (hT P (Finset.mem_filter.mp hP).1).2.2)
              (fun P hP => (Finset.mem_filter.mp hP).2.1)).trans (by decide)
          · exact (scalar_of_tilted_cover B6410TiltedT3.cover4 model rfl seed rr (fits u P₀) g lo hi gl gu prof
              TF_cl (fun P hP => (hT P (Finset.mem_filter.mp hP).1).1)
              (fun P hP => (hT P (Finset.mem_filter.mp hP).1).2.1)
              (fun P hP => (hT P (Finset.mem_filter.mp hP).1).2.2)
              (fun P hP => (Finset.mem_filter.mp hP).2.1)).trans (by decide)
          · exact (scalar_of_tilted_cover B6410TiltedT3.cover5 model rfl seed rr (fits u P₀) g lo hi gl gu prof
              TF_cl (fun P hP => (hT P (Finset.mem_filter.mp hP).1).1)
              (fun P hP => (hT P (Finset.mem_filter.mp hP).1).2.1)
              (fun P hP => (hT P (Finset.mem_filter.mp hP).1).2.2)
              (fun P hP => (Finset.mem_filter.mp hP).2.1)).trans (by decide)
          · exact (scalar_of_tilted_cover B6410TiltedT3.cover6 model rfl seed rr (fits u P₀) g lo hi gl gu prof
              TF_cl (fun P hP => (hT P (Finset.mem_filter.mp hP).1).1)
              (fun P hP => (hT P (Finset.mem_filter.mp hP).1).2.1)
              (fun P hP => (hT P (Finset.mem_filter.mp hP).1).2.2)
              (fun P hP => (Finset.mem_filter.mp hP).2.1)).trans (by decide)
          · exact (scalar_of_t2_recovery model rfl seed (fits u P₀) lo hi prof
              TF_cl (fun P hP => (hT P (Finset.mem_filter.mp hP).1).1)
              (fun P hP => (hT P (Finset.mem_filter.mp hP).1).2.1)
              (fun P hP => (hT P (Finset.mem_filter.mp hP).1).2.2)
              (fun P hP => (Finset.mem_filter.mp hP).2.1)).trans (by decide)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.card_empty]; omega
    omega

end ProximityPrize.SubmissionBinaryLower.B6410ScalarListHelpers
