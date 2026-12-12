import ProximityPrize.SubmissionLower.Jet4_Cutoff77
import ProximityPrize.SubmissionLower.Jet4_Subcase2b5D
import ProximityPrize.SubmissionLower.Jet4_Subcase2b5DCutA
import ProximityPrize.SubmissionLower.Jet4_Subcase2b5DCutB
import ProximityPrize.SubmissionLower.Jet4_Subcase2b5DCut
import ProximityPrize.SubmissionLower.Jet4_Subcase2bBudgets
import ProximityPrize.SubmissionLower.Jet4_Subcase2bBank230

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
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
open K1_13_6 (GenericField GeoField GeoJets toGeneric markIdeal separant intersectionIdeal Invariant)
open K1_13_6_2 (GeoJets5)
open K1_13_6_2_4 (cylinder sectionIdeal pointIdeal oldEmbedding)
open Koala6978.Jet4 (GeoJets5Alg toGenericField5)
open Koala6978.Jet4.AlgGeo (cycleLength principalCut_cycleLength_ge hasseDeriv multiOrder VanishesTo coeff_hasseDeriv shiftPoly_hasseDeriv hasseDeriv_leibniz)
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
  bkk_4cut_gen_5D_bvp bkk_4cut_gen_5D_bvp_swap bkk_4cut_gen_5D_enext bkk_4cut_bvp_5D_gen
  evalAlg5_oldEmbedding_5d atJet_eq_zero_of_orderAt_5d div_le_cdivNat_q
  GlobalDim2Cont simpleCut_invariant_5d surface_degree_bound_5d)
open Koala6978.Jet4.Subcase2bBudgets (bjhMixFast bjhMixFast_eq cdivNat bvpTerm enxTerm
  mainSharedCostBvp mainSharedCostEnx pureSingCost singNiKTerm singNiKCost singNiKCost_eq_sum
  box4CardParity box4CardExact)
open scoped BigOperators

lemma map_ne_zero_gf {d : Polynomial Geom} (hd : d ≠ 0) :
    algebraMap (Polynomial Geom) GenericField d ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial Geom) GenericField)).mpr hd

private theorem hasseDeriv_mem_of_mem_pow {n : ℕ} {k : Type*} [CommRing k]
    {P : Ideal (MvPolynomial (Fin n) k)} {d : ℕ} {f : MvPolynomial (Fin n) k} (hf : f ∈ P ^ d) :
    ∀ α : Fin n →₀ ℕ, multiOrder α < d → hasseDeriv α f ∈ P := by
  induction d generalizing f with
  | zero => intro α hα; omega
  | succ m ih =>
    intro α hα
    rw [pow_succ] at hf
    refine Submodule.mul_induction_on hf (fun a ha b hb => ?_) (fun x y hx hy => ?_)
    · rw [hasseDeriv_leibniz]
      refine Ideal.sum_mem P fun uv huv => ?_
      have hadd : uv.1 + uv.2 = α := Finset.mem_antidiagonal.mp huv
      have hmo : multiOrder uv.1 + multiOrder uv.2 = multiOrder α := by
        unfold multiOrder; rw [← hadd, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
      by_cases h2 : uv.2 = 0
      · have hhd : hasseDeriv uv.2 b = b := by
          rw [h2]; ext u; rw [coeff_hasseDeriv]; simp
        rw [hhd]; exact Ideal.mul_mem_left P _ hb
      · have hpos : 0 < multiOrder uv.2 := by
          by_contra h0; push_neg at h0
          apply h2; ext i
          have hle : uv.2 i ≤ multiOrder uv.2 := by
            by_cases hi : i ∈ uv.2.support
            · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
            · simp [Finsupp.notMem_support_iff.mp hi]
          simp only [Finsupp.coe_zero, Pi.zero_apply]; omega
        exact Ideal.mul_mem_right _ P (ih ha uv.1 (by omega))
    · rw [map_add]; exact P.add_mem hx hy

private theorem hasseDeriv_mem_of_mem_maximalIdeal_pow {n : ℕ} {k : Type*} [Field k]
    {P : Ideal (MvPolynomial (Fin n) k)} (hPp : P.IsPrime) {d : ℕ} {Q : MvPolynomial (Fin n) k}
    (hmem : algebraMap (MvPolynomial (Fin n) k) (Localization.AtPrime P) Q ∈
      IsLocalRing.maximalIdeal (Localization.AtPrime P) ^ d) :
    ∀ α : Fin n →₀ ℕ, multiOrder α < d → hasseDeriv α Q ∈ P := by
  classical
  haveI : P.IsPrime := hPp
  have hmap : IsLocalRing.maximalIdeal (Localization.AtPrime P) ^ d =
      (P ^ d).map (algebraMap (MvPolynomial (Fin n) k) (Localization.AtPrime P)) := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_pow]
  rw [hmap, IsLocalization.mem_map_algebraMap_iff P.primeCompl] at hmem
  obtain ⟨⟨⟨a, ha⟩, s⟩, heq⟩ := hmem
  rw [← map_mul, IsLocalization.eq_iff_exists P.primeCompl] at heq
  obtain ⟨c, hc⟩ := heq
  let t : MvPolynomial (Fin n) k := c.1 * s.1
  have ht_not : t ∉ P := P.primeCompl.mul_mem c.2 s.2
  have htQ : t * Q ∈ P ^ d := by
    have : t * Q = c.1 * a := by
      dsimp only [t]; linear_combination hc
    rw [this]; exact Ideal.mul_mem_left (P ^ d) c.1 ha
  intro α hα
  induction hmo : multiOrder α using Nat.strong_induction_on generalizing α with
  | _ m ih =>
    have hprod : hasseDeriv α (t * Q) ∈ P := hasseDeriv_mem_of_mem_pow htQ α (by omega)
    rw [hasseDeriv_leibniz] at hprod
    have hmem0 : ((0 : Fin n →₀ ℕ), α) ∈ Finset.antidiagonal α := Finset.mem_antidiagonal.mpr (zero_add α)
    rw [← Finset.add_sum_erase _ _ hmem0] at hprod
    have hrest : ∑ uv ∈ (Finset.antidiagonal α).erase (0, α), hasseDeriv uv.1 t * hasseDeriv uv.2 Q ∈ P := by
      refine Ideal.sum_mem P fun uv huv => ?_
      have hne : uv ≠ (0, α) := (Finset.mem_erase.mp huv).1
      have hadd : uv.1 + uv.2 = α := Finset.mem_antidiagonal.mp (Finset.mem_erase.mp huv).2
      have hmo_add : multiOrder uv.1 + multiOrder uv.2 = multiOrder α := by
        unfold multiOrder; rw [← hadd, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
      have h1ne : uv.1 ≠ 0 := fun h0 => hne (Prod.ext h0 (by simpa [h0] using hadd))
      have hpos : 0 < multiOrder uv.1 := by
        by_contra h0; push_neg at h0
        apply h1ne; ext i
        have hle : uv.1 i ≤ multiOrder uv.1 := by
          by_cases hi : i ∈ uv.1.support
          · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
          · simp [Finsupp.notMem_support_iff.mp hi]
        simp only [Finsupp.coe_zero, Pi.zero_apply]; omega
      exact Ideal.mul_mem_left P _ (ih (multiOrder uv.2) (by omega) uv.2 (by omega) rfl)
    have h0mem : hasseDeriv 0 t * hasseDeriv α Q ∈ P := by
      have := P.sub_mem hprod hrest; simpa using this
    have ht0 : hasseDeriv (0 : Fin n →₀ ℕ) t = t := by ext u; rw [coeff_hasseDeriv]; simp
    rw [ht0] at h0mem
    exact (hPp.mem_or_mem h0mem).resolve_left ht_not

/-! ### Section 1: Exact Minimum-Degree Additivity (`orderAt_div_pow_ge`) -/

private def deg4 (m : Fin 4 →₀ ℕ) : ℕ := m.sum fun _ c => c

private def lexKey4 (m : Fin 4 →₀ ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  (deg4 m, m 0, m 1, m 2, m 3)

private theorem lexKey4_inj {a b : Fin 4 →₀ ℕ} (h : lexKey4 a = lexKey4 b) : a = b := by
  unfold lexKey4 at h
  have h0 : a 0 = b 0 := by injection h with _ h1; injection h1 with h0 _
  have h1 : a 1 = b 1 := by injection h with _ h1; injection h1 with _ h2; injection h2 with h1 _
  have h2 : a 2 = b 2 := by injection h with _ h1; injection h1 with _ h2; injection h2 with _ h3; injection h3 with h2 _
  have h3 : a 3 = b 3 := by injection h with _ h1; injection h1 with _ h2; injection h2 with _ h3; injection h3 with _ h3
  ext i; fin_cases i <;> assumption

private theorem deg4_add (a b : Fin 4 →₀ ℕ) : deg4 (a + b) = deg4 a + deg4 b :=
  Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

/-- For nonzero `A, B : MvPolynomial (Fin 4) R` over a domain `R`, if `A` has a monomial of
    total degree `≤ M` and `B` has a monomial of total degree `< d`, then `A * B` has a
    monomial of total degree `< M + d`! -/
private theorem exists_support_mul_deg_lt {R : Type*} [CommRing R] [IsDomain R]
    {A B : MvPolynomial (Fin 4) R} {M d : ℕ}
    (hA : ∃ a ∈ A.support, deg4 a ≤ M) (hB : ∃ b ∈ B.support, deg4 b < d) :
    ∃ m ∈ (A * B).support, deg4 m < M + d := by
  classical
  -- Use `Prod.Lex` linear order on `lexKey4`!
  let key (m : Fin 4 →₀ ℕ) : ℕ ×ₗ (ℕ ×ₗ (ℕ ×ₗ (ℕ ×ₗ ℕ))) :=
    toLex (deg4 m, toLex (m 0, toLex (m 1, toLex (m 2, m 3))))
  have hkey_inj : Function.Injective key := fun a b hab => by
    apply lexKey4_inj
    simp only [key, toLex_inj, Prod.mk.injEq] at hab
    rcases hab with ⟨hd, h0, h1, h2, h3⟩
    exact Prod.ext hd (Prod.ext h0 (Prod.ext h1 (Prod.ext h2 h3)))
  have hkey_add_lt : ∀ a₁ a₂ b₁ b₂ : Fin 4 →₀ ℕ,
      key a₁ ≤ key a₂ → key b₁ ≤ key b₂ → (a₁ ≠ a₂ ∨ b₁ ≠ b₂) → key (a₁ + b₁) < key (a₂ + b₂) := by
    intro a₁ a₂ b₁ b₂ ha hb hne
    have hlt_or : (key a₁ < key a₂ ∧ key b₁ ≤ key b₂) ∨ (key a₁ ≤ key a₂ ∧ key b₁ < key b₂) := by
      rcases hne with h1 | h2
      · exact Or.inl ⟨lt_of_le_of_ne ha (fun heq => h1 (hkey_inj heq)), hb⟩
      · exact Or.inr ⟨ha, lt_of_le_of_ne hb (fun heq => h2 (hkey_inj heq))⟩
    simp only [key, Prod.Lex.le_iff, Prod.Lex.lt_iff, deg4_add, Finsupp.add_apply, ofLex_toLex] at ha hb hlt_or ⊢
    rcases ha with hdA | ⟨hdA, h0A | ⟨h0A, h1A | ⟨h1A, h2A | ⟨h2A, h3A⟩⟩⟩⟩ <;>
    rcases hb with hdB | ⟨hdB, h0B | ⟨h0B, h1B | ⟨h1B, h2B | ⟨h2B, h3B⟩⟩⟩⟩ <;>
    first
    | exact Or.inl (by omega)
    | exact Or.inr ⟨by omega, Or.inl (by omega)⟩
    | exact Or.inr ⟨by omega, Or.inr ⟨by omega, Or.inl (by omega)⟩⟩
    | exact Or.inr ⟨by omega, Or.inr ⟨by omega, Or.inr ⟨by omega, Or.inl (by omega)⟩⟩⟩
    | exact Or.inr ⟨by omega, Or.inr ⟨by omega, Or.inr ⟨by omega, Or.inr ⟨by omega, by
        rcases hlt_or with ⟨hltA, _⟩ | ⟨_, hltB⟩ <;> omega⟩⟩⟩⟩
  have hAne : A.support.Nonempty := by obtain ⟨a, ha, _⟩ := hA; exact ⟨a, ha⟩
  have hBne : B.support.Nonempty := by obtain ⟨b, hb, _⟩ := hB; exact ⟨b, hb⟩
  obtain ⟨a₀, ha₀_mem, ha₀_min⟩ := Finset.exists_min_image A.support key hAne
  obtain ⟨b₀, hb₀_mem, hb₀_min⟩ := Finset.exists_min_image B.support key hBne
  have hdeg_a₀ : deg4 a₀ ≤ M := by
    obtain ⟨a, ha, hda⟩ := hA
    have hle := ha₀_min a ha
    simp only [key, Prod.Lex.le_iff, ofLex_toLex] at hle
    rcases hle with h | ⟨h, _⟩ <;> omega
  have hdeg_b₀ : deg4 b₀ < d := by
    obtain ⟨b, hb, hdb⟩ := hB
    have hle := hb₀_min b hb
    simp only [key, Prod.Lex.le_iff, ofLex_toLex] at hle
    rcases hle with h | ⟨h, _⟩ <;> omega
  refine ⟨a₀ + b₀, ?_, by rw [deg4_add]; omega⟩
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul]
  rw [Finset.sum_eq_single (a₀, b₀)]
  · exact mul_ne_zero (MvPolynomial.mem_support_iff.mp ha₀_mem) (MvPolynomial.mem_support_iff.mp hb₀_mem)
  · intro ab hab hne
    obtain ⟨a, b⟩ := ab
    by_cases ha : a ∈ A.support
    · by_cases hb : b ∈ B.support
      · exfalso
        have hsum : a + b = a₀ + b₀ := Finset.mem_antidiagonal.mp hab
        have hne' : a₀ ≠ a ∨ b₀ ≠ b := by
          by_contra hc; push_neg at hc; exact hne (Prod.ext hc.1.symm hc.2.symm)
        have hlt := hkey_add_lt a₀ a b₀ b (ha₀_min a ha) (hb₀_min b hb) hne'
        rw [hsum] at hlt; exact lt_irrefl _ hlt
      · rw [MvPolynomial.notMem_support_iff.mp hb, mul_zero]
    · rw [MvPolynomial.notMem_support_iff.mp ha, zero_mul]
  · intro hnot; exact (hnot (Finset.mem_antidiagonal.mpr rfl)).elim

/-- Exact `OrderAt` cancellation of `F^k`: if `OrderAt (F^k * Q') S r` and `¬ OrderAt F S (M + 1)`,
    then `OrderAt Q' S (r - M * k)`! -/
theorem orderAt_div_pow_ge {F Q' : Row 4} {S : Polynomial Geom} {k r M : ℕ}
    (hord : OrderAt (F ^ k * Q') S r) (hF : ¬ OrderAt F S (M + 1)) :
    OrderAt Q' S (r - M * k) := by
  induction k generalizing r with
  | zero => simpa using hord
  | succ n ih =>
    have hF_ex : ∃ a ∈ (K1_13.shiftJet F S).support, deg4 a ≤ M := by
      unfold OrderAt at hF; push_neg at hF
      obtain ⟨a, ha, hlt⟩ := hF; exact ⟨a, ha, by unfold deg4; omega⟩
    have hstep : OrderAt (F ^ n * Q') S (r - M) := by
      intro b hb; by_contra hlt; push_neg at hlt
      have hmul_sh : K1_13.shiftJet (F ^ (n + 1) * Q') S =
          K1_13.shiftJet F S * K1_13.shiftJet (F ^ n * Q') S := by
        rw [pow_succ', mul_assoc]; exact MvPolynomial.eval₂_mul _ _
      obtain ⟨m, hm, hdeg⟩ := exists_support_mul_deg_lt hF_ex ⟨b, hb, hlt⟩
      rw [← hmul_sh] at hm
      have hge := hord m hm
      unfold deg4 at hdeg; omega
    have hrec := ih hstep
    have hsub : r - M - M * n = r - M * (n + 1) := by rw [Nat.mul_succ, Nat.sub_sub, add_comm]
    rwa [hsub] at hrec

/-- Any regular mark (`atJet (separant F) S ≠ 0`) has `¬ OrderAt F S 2`! -/
theorem not_orderAt_two_of_separant_ne_zero {F : Row 4} {S : Polynomial Geom}
    (hsep : atJet (separant F) S ≠ 0) : ¬ OrderAt F S 2 := by
  intro hord
  -- The coefficient of `single 3 1` in `shiftJet F S` is `atJet (pderiv 3 F) S = atJet (separant F) S ≠ 0`!
  have hc : (K1_13.shiftJet F S).coeff (Finsupp.single (3 : Fin 4) 1) = atJet (separant F) S := by
    have hpd : ∀ P : Row 4, (K1_13.shiftJet P S).coeff (Finsupp.single (3 : Fin 4) 1) =
        atJet (MvPolynomial.pderiv (3 : Fin 4) P) S := fun P => by
      induction P using MvPolynomial.induction_on with
      | C c => simp [K1_13.shiftJet, K1_13.atJet, MvPolynomial.coeff_C, Ne.symm (Finsupp.single_ne_zero.mpr one_ne_zero)]
      | add p q ihp ihq =>
        simp only [K1_13.shiftJet, K1_13.atJet, MvPolynomial.eval₂_add, MvPolynomial.coeff_add,
          map_add] at ihp ihq ⊢
        rw [ihp, ihq]
      | mul_X p i ih =>
        have hsh : K1_13.shiftJet (p * MvPolynomial.X i) S =
            K1_13.shiftJet p S * (MvPolynomial.X i + MvPolynomial.C (K1_13.jet S i)) := by
          unfold K1_13.shiftJet; rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
        rw [hsh, mul_add, MvPolynomial.coeff_add, mul_comm _ (MvPolynomial.C _), MvPolynomial.coeff_C_mul,
          Derivation.leibniz, smul_eq_mul, smul_eq_mul]
        simp only [K1_13.atJet, map_add, map_mul, MvPolynomial.eval_X] at ih ⊢
        have hc0_all : ∀ q : Row 4, (K1_13.shiftJet q S).coeff 0 = atJet q S := fun q => by
          rw [← MvPolynomial.constantCoeff_eq, ← MvPolynomial.eval_zero]
          induction q using MvPolynomial.induction_on with
          | C c => simp [K1_13.shiftJet, K1_13.atJet]
          | add a b iha ihb =>
            simp only [K1_13.shiftJet, K1_13.atJet, MvPolynomial.eval₂_add, map_add] at iha ihb ⊢
            rw [iha, ihb]
          | mul_X a j ihj =>
            simp only [K1_13.shiftJet, K1_13.atJet, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X,
              map_mul, MvPolynomial.eval_add, MvPolynomial.eval_C, MvPolynomial.eval_X,
              Pi.zero_apply, zero_add] at ihj ⊢
            rw [ihj]
        have hc0 := hc0_all p
        by_cases hi : i = (3 : Fin 4)
        · subst hi
          have hmulX : (K1_13.shiftJet p S * MvPolynomial.X (3 : Fin 4)).coeff (Finsupp.single (3 : Fin 4) 1) =
              (K1_13.shiftJet p S).coeff 0 := by
            rw [MvPolynomial.coeff_mul_X', if_pos (by simp), tsub_self]
          unfold K1_13.atJet at hc0; rw [hmulX, hc0, ih, MvPolynomial.pderiv_X_self, map_one, mul_one]
        · have hmulX : (K1_13.shiftJet p S * MvPolynomial.X i).coeff (Finsupp.single (3 : Fin 4) 1) = 0 := by
            rw [MvPolynomial.coeff_mul_X', if_neg (by intro hmem; rw [Finsupp.mem_support_iff, Finsupp.single_apply, if_neg (Ne.symm hi)] at hmem; exact hmem rfl)]
          rw [hmulX, zero_add, ih, MvPolynomial.pderiv_X, Pi.single_eq_of_ne hi, map_zero, mul_zero, zero_add]
    exact hpd F
  have hmem : Finsupp.single (3 : Fin 4) 1 ∈ (K1_13.shiftJet F S).support :=
    MvPolynomial.mem_support_iff.mpr (hc.symm ▸ hsep)
  have hge := hord (Finsupp.single (3 : Fin 4) 1) hmem
  simp at hge

/-! ### Section 2: `checkFactorFailBox4Weff` Soundness & Bank Cut Extraction -/

private theorem inBox_of_supp_eq {Γ : Finset K} {s : K → Polynomial K}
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

private def shiftBank4Data {Γ : Finset K} {s : K → Polynomial K} (B : Bank4Data Γ s) :
    Bank4Data Γ s where
  box := B.box
  box_ch := B.box_ch
  maxOrder := B.maxOrder - B.shift
  symCount := B.symCount
  layerNeed := B.layerNeed - B.shift * B.symCount
  cols := B.cols
  hcols_box := B.hcols_box
  d := fun r => B.d (B.shift + r)
  U := fun r => B.U (B.shift + r)
  hsum := by
    have hsp : Finset.Icc 1 B.maxOrder =
        Finset.Icc 1 B.shift ∪ Finset.Icc (B.shift + 1) B.maxOrder := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_union]; have := B.hshift_lt; omega
    have hdisj : Disjoint (Finset.Icc 1 B.shift) (Finset.Icc (B.shift + 1) B.maxOrder) :=
      Finset.disjoint_left.mpr fun r h1 h2 => by simp only [Finset.mem_Icc] at h1 h2; omega
    have hhead : ∑ r ∈ Finset.Icc 1 B.shift, B.d r ≤ B.shift * B.symCount := by
      calc ∑ r ∈ Finset.Icc 1 B.shift, B.d r ≤ ∑ _ ∈ Finset.Icc 1 B.shift, B.symCount :=
            Finset.sum_le_sum fun r _ => B.hd_le r
        _ = B.shift * B.symCount := by simp
    have htail : ∑ r ∈ Finset.Icc (B.shift + 1) B.maxOrder, B.d r =
        ∑ r' ∈ Finset.Icc 1 (B.maxOrder - B.shift), B.d (B.shift + r') := by
      refine Finset.sum_nbij (fun r => r - B.shift)
        (fun r hr => by simp only [Finset.mem_Icc] at hr ⊢; omega)
        (fun r₁ hr₁ r₂ hr₂ h => by
          have h1 := Finset.mem_Icc.mp hr₁; have h2 := Finset.mem_Icc.mp hr₂
          dsimp only at h; omega)
        (fun r' hr' => by
          have h' := Finset.mem_Icc.mp hr'
          exact ⟨B.shift + r', Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by dsimp only; omega⟩)
        (fun r hr => by simp only [Finset.mem_Icc] at hr; congr 1; omega)
    have htot := B.hsum
    rw [hsp, Finset.sum_union hdisj, htail] at htot
    omega
  hd_le := fun r => B.hd_le (B.shift + r)
  hfin := fun r hr => B.hfin (B.shift + r) (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hr).1; omega,
    by have := (Finset.mem_Icc.mp hr).2; have := B.hshift_lt; omega⟩)
  hsupp := fun r hr => B.hsupp (B.shift + r) (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hr).1; omega,
    by have := (Finset.mem_Icc.mp hr).2; have := B.hshift_lt; omega⟩)
  hclear := fun r hr P hPU hP0 => by
    have hr1 : B.shift + r ∈ Finset.Icc 1 B.maxOrder :=
      Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hr).1; omega,
        by have := (Finset.mem_Icc.mp hr).2; have := B.hshift_lt; omega⟩
    obtain ⟨Q, hQ0, hQsupp, hQc, hQord⟩ := B.hclear (B.shift + r) hr1 P hPU hP0
    exact ⟨Q, hQ0, hQsupp, hQc, fun γ hγ m hm => (Nat.le_add_left r B.shift).trans (hQord γ hγ m hm)⟩
  shift := 0
  hshift_lt := by have := B.hshift_lt; omega

/-- Helper: clear denominators of `P' : GenJets` into `Q' : Row 4` (`toGen Q' = C d * P'`). -/
theorem clearDenom_genJets (P' : GenJets) (hP'0 : P' ≠ 0) :
    ∃ (Q' : Row 4) (d : Polynomial Geom), Q' ≠ 0 ∧ d ≠ 0 ∧
      toGen Q' = MvPolynomial.C (algebraMap (Polynomial Geom) GenericField d) * P' := by
  classical
  have hfrac : ∀ m ∈ P'.support, ∃ num den : Polynomial Geom, den ≠ 0 ∧
      P'.coeff m = algebraMap (Polynomial Geom) GenericField num /
        algebraMap (Polynomial Geom) GenericField den := fun m _ => by
    obtain ⟨⟨num, den⟩, hden⟩ := IsLocalization.surj (nonZeroDivisors (Polynomial Geom)) (P'.coeff m)
    refine ⟨num, den.val, mem_nonZeroDivisors_iff_ne_zero.mp den.property, ?_⟩
    rw [eq_div_iff (map_ne_zero_gf (mem_nonZeroDivisors_iff_ne_zero.mp den.property))]
    exact hden
  choose num den hden0 hcoeff using hfrac
  let d : Polynomial Geom := ∏ m ∈ P'.support.attach, den m.1 m.2
  have hd0 : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun m _ => hden0 m.1 m.2
  let Q' : Row 4 := ∑ m ∈ P'.support.attach,
    MvPolynomial.monomial m.1 (num m.1 m.2 * ∏ m' ∈ P'.support.attach.erase m, den m'.1 m'.2)
  have hto : toGen Q' = MvPolynomial.C (algebraMap (Polynomial Geom) GenericField d) * P' := by
    ext m; unfold Q' toGen; rw [map_sum, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul]
    by_cases hm : m ∈ P'.support
    · let m0 : {x // x ∈ P'.support} := ⟨m, hm⟩
      rw [Finset.sum_eq_single m0]
      · rw [MvPolynomial.map_monomial, MvPolynomial.coeff_monomial, if_pos rfl, hcoeff m hm]
        have hprod : d = den m hm * ∏ m' ∈ P'.support.attach.erase m0, den m'.1 m'.2 :=
          (Finset.mul_prod_erase P'.support.attach (fun x => den x.1 x.2) (Finset.mem_attach _ _)).symm
        rw [hprod, map_mul, map_mul]
        have hdi : algebraMap (Polynomial Geom) GenericField (den m hm) ≠ 0 :=
          map_ne_zero_gf (hden0 m hm)
        field_simp [hdi]; ring
      · intro x _ hne; rw [MvPolynomial.map_monomial, MvPolynomial.coeff_monomial, if_neg (fun h => hne (Subtype.ext h))]
      · intro hnot; exact (hnot (Finset.mem_attach _ _)).elim
    · rw [MvPolynomial.notMem_support_iff.mp hm, mul_zero]
      refine Finset.sum_eq_zero fun x _ => ?_
      rw [MvPolynomial.map_monomial, MvPolynomial.coeff_monomial, if_neg (fun (h : x.1 = m) => hm (h ▸ x.2))]
  have hQ'0 : Q' ≠ 0 := fun h0 => by
    rw [h0, map_zero] at hto
    have hdnz : algebraMap (Polynomial Geom) GenericField d ≠ 0 := map_ne_zero_gf hd0
    apply hP'0; ext m; have := congrArg (fun R : GenJets => R.coeff m) hto.symm
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_zero] at this
    exact (mul_eq_zero.mp this).resolve_left hdnz
  exact ⟨Q', d, hQ'0, hd0, hto⟩

/-- Exact `orderAtPrime` lower bound on `Q'` when `u • toGen (f^k * Q') ∈ B.U r` and `ZP` is a kept height-2 surface! -/
theorem orderAtPrime_div_pow_of_keptSurface {Γ : Finset K} {s : K → Polynomial K}
    (B : Bank4Data Γ s) (ZP : Ideal GeoJets) (hZp : ZP.IsPrime) (hZht : ZP.height = 2)
    (hkept : IsKeptSurface B ZP)
    {f Q' : Row 4} (hf0 : f ≠ 0) (hQ'0 : Q' ≠ 0)
    {r k : ℕ} (hr : r ∈ Finset.Icc (B.shift + 1) B.maxOrder)
    (hu : ∃ u : GenericField, u ≠ 0 ∧ u • toGen (f ^ k * Q') ∈ B.U r) :
    r - B.shift - orderAtPrime ZP (toGeneric f) * k ≤ orderAtPrime ZP (toGeneric Q') := by
  classical
  haveI : ZP.IsPrime := hZp
  obtain ⟨u, hu0, huU⟩ := hu
  have hsym := hkept r hr (u • toGen (f ^ k * Q')) huU (hZp.comap genToGeo)
  have hsym0 : MemSymbolicPower (ZP.comap genToGeo) (r - B.shift) (toGen (f ^ k * Q')) := by
    haveI : (ZP.comap genToGeo).IsPrime := hZp.comap genToGeo
    have hu_unit : IsUnit (MvPolynomial.C u : GenJets) := (isUnit_iff_ne_zero.mpr hu0).map MvPolynomial.C
    obtain ⟨v, hv⟩ := hu_unit.map (algebraMap GenJets (Localization.AtPrime (ZP.comap genToGeo)))
    have h1 : algebraMap GenJets (Localization.AtPrime (ZP.comap genToGeo)) (MvPolynomial.C u) *
        algebraMap GenJets (Localization.AtPrime (ZP.comap genToGeo)) (toGen (f ^ k * Q')) ∈
        IsLocalRing.maximalIdeal (Localization.AtPrime (ZP.comap genToGeo)) ^ (r - B.shift) := by
      rw [← map_mul, ← MvPolynomial.smul_eq_C_mul]; exact hsym
    have hmul := Ideal.mul_mem_left _ (↑v⁻¹) h1
    rwa [← mul_assoc, ← hv, Units.inv_mul, one_mul] at hmul
  have hord_mul : r - B.shift ≤ orderAtPrime ZP (toGeneric (f ^ k * Q')) := by
    have hne : toGeneric (f ^ k * Q') ≠ 0 := K1_13_6_3_6.toGeneric_ne_zero (mul_ne_zero (pow_ne_zero k hf0) hQ'0)
    have hmem_m : algebraMap GeoJets (Localization.AtPrime ZP) (toGeneric (f ^ k * Q')) ∈
        IsLocalRing.maximalIdeal (Localization.AtPrime ZP) ^ (r - B.shift) := by
      haveI : (ZP.comap genToGeo).IsPrime := hZp.comap genToGeo
      have hle_sub : (ZP.comap genToGeo).primeCompl ≤ Submonoid.comap genToGeo ZP.primeCompl := fun _ hx => hx
      let φ : Localization.AtPrime (ZP.comap genToGeo) →+* Localization.AtPrime ZP :=
        IsLocalization.map (Localization.AtPrime ZP) genToGeo hle_sub
      have hmap_m : (IsLocalRing.maximalIdeal (Localization.AtPrime (ZP.comap genToGeo))).map φ ≤
          IsLocalRing.maximalIdeal (Localization.AtPrime ZP) := by
        rw [Ideal.map_le_iff_le_comap]; intro z hz
        obtain ⟨⟨a, t⟩, hat⟩ := IsLocalization.surj (ZP.comap genToGeo).primeCompl z
        have ha : a ∈ ZP.comap genToGeo := by
          by_contra hnot
          have hu_a := IsLocalization.map_units (Localization.AtPrime (ZP.comap genToGeo)) (⟨a, hnot⟩ : (ZP.comap genToGeo).primeCompl)
          have hzt : z * algebraMap _ _ t.1 ∈ IsLocalRing.maximalIdeal _ := Ideal.mul_mem_right _ _ hz
          rw [hat] at hzt; exact ((IsLocalRing.mem_maximalIdeal _).mp hzt) hu_a
        have hφ_eq (x : GenJets) : φ (algebraMap GenJets (Localization.AtPrime (ZP.comap genToGeo)) x) =
            algebraMap GeoJets (Localization.AtPrime ZP) (genToGeo x) :=
          IsLocalization.map_eq hle_sub x
        have hφz : φ z * algebraMap GeoJets (Localization.AtPrime ZP) (genToGeo t.1) =
            algebraMap GeoJets (Localization.AtPrime ZP) (genToGeo a) := by
          rw [← hφ_eq t.1, ← map_mul, hat, hφ_eq a]
        obtain ⟨vt, hvt⟩ := IsLocalization.map_units (Localization.AtPrime ZP) (⟨genToGeo t.1, t.2⟩ : ZP.primeCompl)
        have hma : algebraMap GeoJets (Localization.AtPrime ZP) (genToGeo a) ∈ IsLocalRing.maximalIdeal (Localization.AtPrime ZP) := by
          rw [← Localization.AtPrime.map_eq_maximalIdeal]; exact Ideal.mem_map_of_mem _ ha
        have hmul := Ideal.mul_mem_right (↑vt⁻¹ : Localization.AtPrime ZP) _ (hφz ▸ hma)
        rwa [mul_assoc, ← hvt, Units.mul_inv, mul_one] at hmul
      have hpow_le : ((IsLocalRing.maximalIdeal (Localization.AtPrime (ZP.comap genToGeo))) ^ (r - B.shift)).map φ ≤
          IsLocalRing.maximalIdeal (Localization.AtPrime ZP) ^ (r - B.shift) := by
        rw [Ideal.map_pow]; exact Ideal.pow_right_mono hmap_m _
      have heq_to : genToGeo (toGen (f ^ k * Q')) = toGeneric (f ^ k * Q') := genToGeo_toGen _
      have hφ_eq (x : GenJets) : φ (algebraMap GenJets (Localization.AtPrime (ZP.comap genToGeo)) x) =
          algebraMap GeoJets (Localization.AtPrime ZP) (genToGeo x) := IsLocalization.map_eq hle_sub x
      rw [← heq_to, ← hφ_eq (toGen (f ^ k * Q'))]
      exact hpow_le (Ideal.mem_map_of_mem φ hsym0)
    exact le_orderAtPrime_of_mem_maxPow ZP hne hmem_m
  have hord_pow (n : ℕ) : orderAtPrime ZP (toGeneric (f ^ n)) = orderAtPrime ZP (toGeneric f) * n := by
    induction n with
    | zero =>
      rw [pow_zero, show toGeneric (1 : Row 4) = 1 from map_one _, Nat.mul_zero]
      by_contra hne
      exact hZp.ne_top (Ideal.eq_top_of_isUnit_mem ZP
        ((Koala6978.Jet4.Descent.orderAtPrime_ge_one_iff ZP one_ne_zero).mp (by omega)) isUnit_one)
    | succ m ih =>
      rw [pow_succ, show toGeneric (f ^ m * f) = toGeneric (f ^ m) * toGeneric f from map_mul _ _ _, Koala6978.Jet4.Descent.orderAtPrime_mul ZP hZht
        (K1_13_6_3_6.toGeneric_ne_zero (pow_ne_zero m hf0)) (K1_13_6_3_6.toGeneric_ne_zero hf0), ih]
      ring
  rw [show toGeneric (f ^ k * Q') = toGeneric (f ^ k) * toGeneric Q' from map_mul _ _ _, Koala6978.Jet4.Descent.orderAtPrime_mul ZP hZht
    (K1_13_6_3_6.toGeneric_ne_zero (pow_ne_zero k hf0)) (K1_13_6_3_6.toGeneric_ne_zero hQ'0), hord_pow k] at hord_mul
  omega

/-- **Exact `M`-Weighted `W_eff` Bank Cut Extraction (`exists_bank_cut_Weff`):**
    If `checkFactorFailBox4Weff B.box... (B.layerNeed - B.shift * B.symCount) M we = true`,
    extracts coprime `Q' : Row 4` (`¬ toGen F ∣ toGen Q'`, `¬ F ∣ Q'`, `InBox (shape Q') B.box`) such that:
    1. For every mark `γ ∈ Γ` with `¬ OrderAt F (extend (s γ)) 2`, `OrderAt Q' (extend (s γ)) (B.shift + we)`.
    2. For every kept height-2 surface `ZP` of `B` with `1 ≤ orderAtPrime ZP (toGeneric F) ≤ M`,
       `toGeneric Q' ∈ ZP` AND `we ≤ orderAtPrime ZP (toGeneric F) * orderAtPrime ZP (toGeneric Q')`! -/
theorem exists_bank_cut_split {Γ : Finset K} {s : K → Polynomial K}
    (B : Bank4Data Γ s) (F : Row 4) (hF_irr : Irreducible (toGen F))
    {b j t M we : ℕ} (hM : 1 ≤ M) (hwe : 1 ≤ we)
    (hb : b ≤ (shape4 (toGen F)).b) (hj : j ≤ (shape4 (toGen F)).j) (ht : t ≤ (shape4 (toGen F)).t)
    (hchk : checkFactorFailBox4Weff B.box.b B.box.j B.box.t b j t B.symCount
      (B.layerNeed - B.shift * B.symCount) M we = true ∨
      ((∀ r ∈ Finset.Icc 1 B.maxOrder, 596 < r → B.d r = 0) ∧
      Koala6978.Jet4.Subcase2bBoxUb.cutCheck (596 - B.shift) B.box.b B.box.j B.box.t b j t B.symCount
      (B.layerNeed - B.shift * B.symCount) M we = true)) :
    ∃ (r k : ℕ) (Q' : Row 4),
      r ∈ Finset.Icc (B.shift + 1) B.maxOrder ∧ rReq M we k ≤ r - B.shift ∧
      Q' ≠ 0 ∧ InBox (shape Q') B.box ∧ ¬ toGen F ∣ toGen Q' ∧ ¬ F ∣ Q' ∧
      (∀ γ ∈ Γ, ¬ OrderAt F (extend (s γ)) 2 → OrderAt Q' (extend (s γ)) (B.shift + we)) ∧
      (∀ γ ∈ Γ, OrderAt (F ^ k * Q') (extend (s γ)) r) ∧
      (∃ u : GenericField, u ≠ 0 ∧ u • toGen (F ^ k * Q') ∈ B.U r) ∧
      (∀ (ZP : Ideal GeoJets) [ZP.IsPrime], ZP.height = 2 → IsKeptSurface B ZP →
        1 ≤ orderAtPrime ZP (toGeneric F) → orderAtPrime ZP (toGeneric F) ≤ M →
        toGeneric Q' ∈ ZP ∧ we ≤ orderAtPrime ZP (toGeneric F) * orderAtPrime ZP (toGeneric Q')) := by
  classical
  have hF0 : F ≠ 0 := fun h0 => hF_irr.ne_zero (by rw [h0, map_zero])
  let Bsh := shiftBank4Data B
  obtain ⟨r', hr', k0, hrReq_le, P, hPU, hnot_dvd⟩ :
      ∃ r ∈ Finset.Icc 1 Bsh.maxOrder, ∃ k : ℕ, rReq M we k ≤ r ∧
        ∃ P ∈ Bsh.U r, ¬ (toGen F ^ (k + 1) ∣ P) := by
    rcases hchk with h | ⟨hz,h⟩
    · exact exists_layer_avoid_rReq Bsh (toGen F) hF_irr.ne_zero hb hj ht h
    · refine Koala6978.Jet4.Subcase2bBoxUb.cutAvoid (596 - B.shift) Bsh (toGen F)
        hF_irr.ne_zero hb hj ht ?_ h
      intro r hr hgt
      change r ∈ Finset.Icc 1 (B.maxOrder - B.shift) at hr
      rw [Finset.mem_Icc] at hr
      exact hz (B.shift + r) (Finset.mem_Icc.mpr ⟨by omega,by omega⟩) (by omega)
  have hr'_1 := (Finset.mem_Icc.mp hr').1
  have hr'_2 := (Finset.mem_Icc.mp hr').2
  let r := B.shift + r'
  have hr : r ∈ Finset.Icc (B.shift + 1) B.maxOrder :=
    Finset.mem_Icc.mpr ⟨by omega, by dsimp only [Bsh, shiftBank4Data] at hr'_2; have := B.hshift_lt; omega⟩
  have hr1 : r ∈ Finset.Icc 1 B.maxOrder := Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp hr).2⟩
  have hP0 : P ≠ 0 := fun h0 => hnot_dvd (h0 ▸ dvd_zero _)
  obtain ⟨Q_orig, hQ0, hQsupp, ⟨c, hc0, hQgen⟩, hQord⟩ := B.hclear r hr1 P hPU hP0
  have hQbox : InBox (shape Q_orig) B.box := inBox_of_supp_eq B hr1 hPU hQsupp
  have hnot_dvdQ : ¬ toGen F ^ (k0 + 1) ∣ toGen Q_orig := fun hd => by
    rw [hQgen] at hd
    have hcu : IsUnit (MvPolynomial.C (algebraMap (Polynomial Geom) GenericField c) : GenJets) :=
      (isUnit_iff_ne_zero.mpr (map_ne_zero_gf hc0)).map MvPolynomial.C
    exact hnot_dvd (hcu.dvd_mul_left.mp hd)
  have hstrip : ∃ (k : ℕ) (P' : GenJets), k ≤ k0 ∧ ¬ toGen F ∣ P' ∧ toGen Q_orig = toGen F ^ k * P' := by
    have hrec : ∀ n, ¬ toGen F ^ n ∣ toGen Q_orig →
        ∃ (k : ℕ) (P' : GenJets), k < n ∧ ¬ toGen F ∣ P' ∧ toGen Q_orig = toGen F ^ k * P' := by
      intro n; induction n with
      | zero => intro h; exact absurd (by simp) h
      | succ m ih =>
        intro hnd
        by_cases hm : toGen F ^ m ∣ toGen Q_orig
        · obtain ⟨P', hP'⟩ := hm
          refine ⟨m, P', Nat.lt_succ_self m, fun hd => hnd ?_, hP'⟩
          obtain ⟨R', hR'⟩ := hd; exact ⟨R', by rw [hP', hR', pow_succ]; ring⟩
        · obtain ⟨k, P', hkm, hnd', heq⟩ := ih hm; exact ⟨k, P', by omega, hnd', heq⟩
    obtain ⟨k, P', hlt, hnd, heq⟩ := hrec (k0 + 1) hnot_dvdQ
    exact ⟨k, P', by omega, hnd, heq⟩
  obtain ⟨k, P', hk_le, hF_not_P', hQ_eq_gen⟩ := hstrip
  have hP'0 : P' ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at hQ_eq_gen
    have : toGen Q_orig ≠ 0 := by rw [hQgen]; exact mul_ne_zero (by simp [map_ne_zero_gf hc0]) hP0
    exact this hQ_eq_gen
  obtain ⟨Q', d, hQ'0, hd0, hQ'gen⟩ := clearDenom_genJets P' hP'0
  have hrow_eq : MvPolynomial.C d * Q_orig = F ^ k * Q' := by
    apply MvPolynomial.map_injective _ (IsFractionRing.injective (Polynomial Geom) GenericField)
    change toGen (MvPolynomial.C d * Q_orig) = toGen (F ^ k * Q')
    rw [show toGen (MvPolynomial.C d * Q_orig) = MvPolynomial.C (algebraMap (Polynomial Geom) GenericField d) * toGen Q_orig by unfold toGen; rw [map_mul, MvPolynomial.map_C],
      show toGen (F ^ k * Q') = toGen F ^ k * toGen Q' by unfold toGen; rw [map_mul, map_pow], hQ_eq_gen, hQ'gen]; ring
  have hF_not_Q' : ¬ toGen F ∣ toGen Q' := fun hd => by
    rw [hQ'gen] at hd
    have hdu : IsUnit (MvPolynomial.C (algebraMap (Polynomial Geom) GenericField d) : GenJets) :=
      (isUnit_iff_ne_zero.mpr (map_ne_zero_gf hd0)).map MvPolynomial.C
    exact hF_not_P' (hdu.dvd_mul_left.mp hd)
  have hF_not_Q'_row : ¬ F ∣ Q' := fun ⟨R, hR⟩ => hF_not_Q' ⟨toGen R, by rw [hR, map_mul]⟩
  have hQ'box : InBox (shape Q') B.box := by
    have hsh_eq (R : Row 4) : shape4 (toGen R) = shape R := by
      have hsupp : (toGen R).support = R.support :=
        MvPolynomial.support_map_of_injective _ (IsFractionRing.injective (Polynomial Geom) GenericField)
      have hb' : (shape4 (toGen R)).b = (shape R).b := by simp only [shape4, shape, MvPolynomial.totalDegree, hsupp]
      have hj' : (shape4 (toGen R)).j = (shape R).j := by
        simp only [shape4, shape, MvPolynomial.weightedTotalDegree, indexDegree, hsupp]
        refine Finset.sup_congr rfl fun m _ => ?_
        change (Finsupp.weight (fun i : Fin 4 => i.val) m : ℕ) = m.sum (fun i c => i.val * c)
        rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Finsupp.sum_fintype _ _ (fun _ => by simp)]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [smul_eq_mul, mul_comm]
      have ht' : (shape4 (toGen R)).t = (shape R).t := by simp only [shape4, shape, MvPolynomial.degreeOf_eq_sup, hsupp]
      rcases h1 : shape4 (toGen R) with ⟨b1, j1, t1⟩
      rcases h2 : shape R with ⟨b2, j2, t2⟩
      rw [h1, h2] at hb' hj' ht'; dsimp only at hb' hj' ht'; subst hb'; subst hj'; subst ht'; rfl
    have hsh_mul : shape4 (toGen (F ^ k * Q')) = shape4 (toGen Q_orig) := by
      rw [← hrow_eq]
      have hmul : toGen (MvPolynomial.C d * Q_orig) = MvPolynomial.C (algebraMap (Polynomial Geom) GenericField d) * toGen Q_orig := by
        unfold toGen; rw [map_mul, MvPolynomial.map_C]
      rw [hmul]
      have hsupp : (MvPolynomial.C (algebraMap (Polynomial Geom) GenericField d) * toGen Q_orig).support = (toGen Q_orig).support := by
        ext m; simp only [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul]
        have hdnz : algebraMap (Polynomial Geom) GenericField d ≠ 0 := map_ne_zero_gf hd0
        exact ⟨fun h h0 => h (by rw [h0, mul_zero]), fun h h0 => h ((mul_eq_zero.mp h0).resolve_left hdnz)⟩
      unfold shape4; simp only [MvPolynomial.totalDegree, MvPolynomial.weightedTotalDegree, MvPolynomial.degreeOf_eq_sup, hsupp]
    have hsh_add := shape4_mul_eq (pow_ne_zero k hF_irr.ne_zero) (show toGen Q' ≠ 0 by
      rw [hQ'gen]; exact mul_ne_zero (by simp [map_ne_zero_gf hd0]) hP'0)
    have hto_mul : toGen (F ^ k * Q') = toGen F ^ k * toGen Q' := by unfold toGen; rw [map_mul, map_pow]
    rw [hto_mul, hsh_eq Q_orig] at hsh_mul
    have hb_eq : (shape4 (toGen F ^ k)).b + (shape4 (toGen Q')).b = (shape Q_orig).b :=
      hsh_add.1.symm.trans (congrArg Shape.b hsh_mul)
    have hj_eq : (shape4 (toGen F ^ k)).j + (shape4 (toGen Q')).j = (shape Q_orig).j :=
      hsh_add.2.1.symm.trans (congrArg Shape.j hsh_mul)
    have ht_eq : (shape4 (toGen F ^ k)).t + (shape4 (toGen Q')).t = (shape Q_orig).t :=
      hsh_add.2.2.symm.trans (congrArg Shape.t hsh_mul)
    rw [hsh_eq Q'] at hb_eq hj_eq ht_eq
    exact ⟨by have := hQbox.1; omega, by have := hQbox.2.1; omega, by have := hQbox.2.2; omega⟩
  have hcd0 : algebraMap (Polynomial Geom) GenericField (d * c) ≠ 0 :=
    map_ne_zero_gf (mul_ne_zero hd0 hc0)
  have hu_mem : ∃ u : GenericField, u ≠ 0 ∧ u • toGen (F ^ k * Q') ∈ B.U r := by
    refine ⟨(algebraMap (Polynomial Geom) GenericField (d * c))⁻¹, inv_ne_zero hcd0, ?_⟩
    have hP_val : toGen (F ^ k * Q') = (algebraMap (Polynomial Geom) GenericField (d * c)) • P := by
      rw [← hrow_eq]; unfold toGen; rw [map_mul, MvPolynomial.map_C]
      change MvPolynomial.C (algebraMap (Polynomial Geom) GenericField d) * toGen Q_orig = _
      rw [hQgen, ← mul_assoc, ← MvPolynomial.C_mul, ← map_mul, MvPolynomial.smul_eq_C_mul]
    rw [hP_val, inv_smul_smul₀ hcd0]; exact hPU
  have hrReq_k : rReq M we k ≤ r - B.shift := by
    have h1 := rReq_mono (W_eff := we) hM hk_le
    have h2 : r - B.shift = r' := by dsimp only [r]; omega
    omega
  refine ⟨r, k, Q', hr, hrReq_k, hQ'0, hQ'box, hF_not_Q', hF_not_Q'_row, ?_, ?_, hu_mem, ?_⟩
  · intro γ hγ hF2
    have hord_mul : OrderAt (F ^ k * Q') (extend (s γ)) r := by
      rw [← hrow_eq]; exact Koala6978.Jet4.Subcase2bCase2a.orderAt_C_mul_row d (hQord γ hγ)
    have ho := orderAt_div_pow_ge (M := 1) hord_mul hF2
    have hge_add := rReq_ge_add (W_eff := we) hM k
    intro m hm; exact (by omega : B.shift + we ≤ r - 1 * k).trans (ho m hm)
  · intro γ hγ; rw [← hrow_eq]; exact Koala6978.Jet4.Subcase2bCase2a.orderAt_C_mul_row d (hQord γ hγ)
  · intro ZP hZp hZht hkept hm1 hmM
    set m := orderAtPrime ZP (toGeneric F)
    have hordQ := orderAtPrime_div_pow_of_keptSurface B ZP hZp hZht hkept hF0 hQ'0 hr hu_mem
    have hreq_m := rReq_ge (M := M) (W_eff := we) (k := k) (m := m) hm1 hmM
    have hceil_le : (we + m - 1) / m ≤ orderAtPrime ZP (toGeneric Q') := by change r - B.shift - m * k ≤ _ at hordQ; omega
    have hceil_pos : 1 ≤ (we + m - 1) / m := by
      rw [Nat.le_div_iff_mul_le (by omega)]; omega
    have hQ'_in : toGeneric Q' ∈ ZP :=
      (Koala6978.Jet4.Descent.orderAtPrime_ge_one_iff ZP (K1_13_6_3_6.toGeneric_ne_zero hQ'0)).mp
        (hceil_pos.trans hceil_le)
    have hmul_ge : we ≤ m * ((we + m - 1) / m) := by
      have hdm := Nat.div_add_mod (we + m - 1) m
      have hml := Nat.mod_lt (we + m - 1) (by omega : 0 < m)
      omega
    exact ⟨hQ'_in, hmul_ge.trans (Nat.mul_le_mul_left m hceil_le)⟩

theorem exists_bank_cut_Weff {Γ : Finset K} {s : K → Polynomial K}
    (B : Bank4Data Γ s) (F : Row 4) (hF_irr : Irreducible (toGen F))
    {b j t M we : ℕ} (hM : 1 ≤ M) (hwe : 1 ≤ we)
    (hb : b ≤ (shape4 (toGen F)).b) (hj : j ≤ (shape4 (toGen F)).j) (ht : t ≤ (shape4 (toGen F)).t)
    (hchk : checkFactorFailBox4Weff B.box.b B.box.j B.box.t b j t B.symCount
      (B.layerNeed - B.shift * B.symCount) M we = true) :
    ∃ (r k : ℕ) (Q' : Row 4),
      r ∈ Finset.Icc (B.shift + 1) B.maxOrder ∧ rReq M we k ≤ r - B.shift ∧
      Q' ≠ 0 ∧ InBox (shape Q') B.box ∧ ¬ toGen F ∣ toGen Q' ∧ ¬ F ∣ Q' ∧
      (∀ γ ∈ Γ, ¬ OrderAt F (extend (s γ)) 2 → OrderAt Q' (extend (s γ)) (B.shift + we)) ∧
      (∀ γ ∈ Γ, OrderAt (F ^ k * Q') (extend (s γ)) r) ∧
      (∃ u : GenericField, u ≠ 0 ∧ u • toGen (F ^ k * Q') ∈ B.U r) ∧
      (∀ (ZP : Ideal GeoJets) [ZP.IsPrime], ZP.height = 2 → IsKeptSurface B ZP →
        1 ≤ orderAtPrime ZP (toGeneric F) → orderAtPrime ZP (toGeneric F) ≤ M →
        toGeneric Q' ∈ ZP ∧ we ≤ orderAtPrime ZP (toGeneric F) * orderAtPrime ZP (toGeneric Q')) := by
  exact exists_bank_cut_split B F hF_irr hM hwe hb hj ht (Or.inl hchk)

/-- Direct `¬ IsKeptFactor B (toGen F)` cut extraction (`M = 1`, regular marks have `OrderAt Q' (B.shift + 1)`). -/
theorem exists_bank_cut_of_not_kept {Γ : Finset K} {s : K → Polynomial K}
    (B : Bank4Data Γ s) (F : Row 4) (hF_irr : Irreducible (toGen F))
    (hnot_kept : ¬ IsKeptFactor B (toGen F)) :
    ∃ (r k : ℕ) (Q' : Row 4),
      r ∈ Finset.Icc (B.shift + 1) B.maxOrder ∧ k < r - B.shift ∧
      Q' ≠ 0 ∧ InBox (shape Q') B.box ∧ ¬ toGen F ∣ toGen Q' ∧
      (∀ γ ∈ Γ, atJet (separant F) (extend (s γ)) ≠ 0 → OrderAt Q' (extend (s γ)) (B.shift + 1)) ∧
      (∀ γ ∈ Γ, OrderAt (F ^ k * Q') (extend (s γ)) r) ∧
      (∃ u : GenericField, u ≠ 0 ∧ u • toGen (F ^ k * Q') ∈ B.U r) := by
  classical
  unfold IsKeptFactor at hnot_kept; push_neg at hnot_kept
  obtain ⟨r, hr, P, hPU, hnot_dvd⟩ := hnot_kept
  have hP0 : P ≠ 0 := fun h0 => hnot_dvd (h0 ▸ dvd_zero _)
  have hr1 : r ∈ Finset.Icc 1 B.maxOrder := Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hr).1; omega, (Finset.mem_Icc.mp hr).2⟩
  obtain ⟨Q_orig, hQ0, hQsupp, ⟨c, hc0, hQgen⟩, hQord⟩ := B.hclear r hr1 P hPU hP0
  have hQbox : InBox (shape Q_orig) B.box := inBox_of_supp_eq B hr1 hPU hQsupp
  have hnot_dvdQ : ¬ toGen F ^ (r - B.shift) ∣ toGen Q_orig := fun hd => by
    rw [hQgen] at hd
    have hcu : IsUnit (MvPolynomial.C (algebraMap (Polynomial Geom) GenericField c) : GenJets) :=
      (isUnit_iff_ne_zero.mpr (map_ne_zero_gf hc0)).map MvPolynomial.C
    exact hnot_dvd (hcu.dvd_mul_left.mp hd)
  have hstrip : ∃ (k : ℕ) (P' : GenJets), k < r - B.shift ∧ ¬ toGen F ∣ P' ∧ toGen Q_orig = toGen F ^ k * P' := by
    have hrec : ∀ n, ¬ toGen F ^ n ∣ toGen Q_orig →
        ∃ (k : ℕ) (P' : GenJets), k < n ∧ ¬ toGen F ∣ P' ∧ toGen Q_orig = toGen F ^ k * P' := by
      intro n; induction n with
      | zero => intro h; exact absurd (by simp) h
      | succ m ih =>
        intro hnd
        by_cases hm : toGen F ^ m ∣ toGen Q_orig
        · obtain ⟨P', hP'⟩ := hm
          refine ⟨m, P', Nat.lt_succ_self m, fun hd => hnd ?_, hP'⟩
          obtain ⟨R', hR'⟩ := hd; exact ⟨R', by rw [hP', hR', pow_succ]; ring⟩
        · obtain ⟨k, P', hkm, hnd', heq⟩ := ih hm; exact ⟨k, P', by omega, hnd', heq⟩
    exact hrec _ hnot_dvdQ
  obtain ⟨k, P', hk_lt, hF_not_P', hQ_eq_gen⟩ := hstrip
  have hP'0 : P' ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at hQ_eq_gen
    have : toGen Q_orig ≠ 0 := by rw [hQgen]; exact mul_ne_zero (by simp [map_ne_zero_gf hc0]) hP0
    exact this hQ_eq_gen
  obtain ⟨Q', hQ'0, d, hd0, hQ'gen⟩ : ∃ Q' : Row 4, Q' ≠ 0 ∧ ∃ d : Polynomial Geom, d ≠ 0 ∧
      toGen Q' = MvPolynomial.C (algebraMap (Polynomial Geom) GenericField d) * P' := by
    have hfrac : ∀ m ∈ P'.support, ∃ num den : Polynomial Geom, den ≠ 0 ∧
        P'.coeff m = algebraMap (Polynomial Geom) GenericField num /
          algebraMap (Polynomial Geom) GenericField den := fun m _ => by
      obtain ⟨⟨num, den⟩, hden⟩ := IsLocalization.surj (nonZeroDivisors (Polynomial Geom)) (P'.coeff m)
      refine ⟨num, den.val, mem_nonZeroDivisors_iff_ne_zero.mp den.property, ?_⟩
      rw [eq_div_iff (map_ne_zero_gf (mem_nonZeroDivisors_iff_ne_zero.mp den.property))]
      exact hden
    choose num den hden0 hcoeff using hfrac
    let d : Polynomial Geom := ∏ m ∈ P'.support.attach, den m.1 m.2
    have hd0 : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun m _ => hden0 m.1 m.2
    let Q' : Row 4 := ∑ m ∈ P'.support.attach,
      MvPolynomial.monomial m.1 (num m.1 m.2 * ∏ m' ∈ P'.support.attach.erase m, den m'.1 m'.2)
    have hto : toGen Q' = MvPolynomial.C (algebraMap (Polynomial Geom) GenericField d) * P' := by
      ext m; unfold Q' toGen; rw [map_sum, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul]
      by_cases hm : m ∈ P'.support
      · let m0 : {x // x ∈ P'.support} := ⟨m, hm⟩
        rw [Finset.sum_eq_single m0]
        · rw [MvPolynomial.map_monomial, MvPolynomial.coeff_monomial, if_pos rfl, hcoeff m hm]
          have hprod : d = den m hm * ∏ m' ∈ P'.support.attach.erase m0, den m'.1 m'.2 :=
            (Finset.mul_prod_erase P'.support.attach (fun x => den x.1 x.2) (Finset.mem_attach _ _)).symm
          rw [hprod, map_mul, map_mul]
          have hdi : algebraMap (Polynomial Geom) GenericField (den m hm) ≠ 0 :=
            map_ne_zero_gf (hden0 m hm)
          field_simp [hdi]; ring
        · intro x _ hne; rw [MvPolynomial.map_monomial, MvPolynomial.coeff_monomial, if_neg (fun h => hne (Subtype.ext h))]
        · intro hnot; exact (hnot (Finset.mem_attach _ _)).elim
      · rw [MvPolynomial.notMem_support_iff.mp hm, mul_zero]
        refine Finset.sum_eq_zero fun x _ => ?_
        rw [MvPolynomial.map_monomial, MvPolynomial.coeff_monomial, if_neg (fun (h : x.1 = m) => hm (h ▸ x.2))]
    have hQ'0 : Q' ≠ 0 := fun h0 => by
      rw [h0, map_zero] at hto
      have hdnz : algebraMap (Polynomial Geom) GenericField d ≠ 0 := map_ne_zero_gf hd0
      apply hP'0; ext m; have := congrArg (fun R : GenJets => R.coeff m) hto.symm
      rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_zero] at this
      exact (mul_eq_zero.mp this).resolve_left hdnz
    exact ⟨Q', hQ'0, d, hd0, hto⟩
  have hrow_eq : MvPolynomial.C d * Q_orig = F ^ k * Q' := by
    apply MvPolynomial.map_injective _ (IsFractionRing.injective (Polynomial Geom) GenericField)
    change toGen (MvPolynomial.C d * Q_orig) = toGen (F ^ k * Q')
    rw [show toGen (MvPolynomial.C d * Q_orig) = MvPolynomial.C (algebraMap (Polynomial Geom) GenericField d) * toGen Q_orig by unfold toGen; rw [map_mul, MvPolynomial.map_C],
      show toGen (F ^ k * Q') = toGen F ^ k * toGen Q' by unfold toGen; rw [map_mul, map_pow], hQ_eq_gen, hQ'gen]; ring
  have hF_not_Q' : ¬ toGen F ∣ toGen Q' := fun hd => by
    rw [hQ'gen] at hd
    have hdu : IsUnit (MvPolynomial.C (algebraMap (Polynomial Geom) GenericField d) : GenJets) :=
      (isUnit_iff_ne_zero.mpr (map_ne_zero_gf hd0)).map MvPolynomial.C
    exact hF_not_P' (hdu.dvd_mul_left.mp hd)
  have hQ'box : InBox (shape Q') B.box := by
    have hsh_eq (R : Row 4) : shape4 (toGen R) = shape R := by
      have hsupp : (toGen R).support = R.support :=
        MvPolynomial.support_map_of_injective _ (IsFractionRing.injective (Polynomial Geom) GenericField)
      have hb' : (shape4 (toGen R)).b = (shape R).b := by simp only [shape4, shape, MvPolynomial.totalDegree, hsupp]
      have hj' : (shape4 (toGen R)).j = (shape R).j := by
        simp only [shape4, shape, MvPolynomial.weightedTotalDegree, indexDegree, hsupp]
        refine Finset.sup_congr rfl fun m _ => ?_
        change (Finsupp.weight (fun i : Fin 4 => i.val) m : ℕ) = m.sum (fun i c => i.val * c)
        rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Finsupp.sum_fintype _ _ (fun _ => by simp)]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [smul_eq_mul, mul_comm]
      have ht' : (shape4 (toGen R)).t = (shape R).t := by simp only [shape4, shape, MvPolynomial.degreeOf_eq_sup, hsupp]
      rcases h1 : shape4 (toGen R) with ⟨b1, j1, t1⟩
      rcases h2 : shape R with ⟨b2, j2, t2⟩
      rw [h1, h2] at hb' hj' ht'; dsimp only at hb' hj' ht'; subst hb'; subst hj'; subst ht'; rfl
    have hsh_mul : shape4 (toGen (F ^ k * Q')) = shape4 (toGen Q_orig) := by
      rw [← hrow_eq]
      have hmul : toGen (MvPolynomial.C d * Q_orig) = MvPolynomial.C (algebraMap (Polynomial Geom) GenericField d) * toGen Q_orig := by
        unfold toGen; rw [map_mul, MvPolynomial.map_C]
      rw [hmul]
      have hsupp : (MvPolynomial.C (algebraMap (Polynomial Geom) GenericField d) * toGen Q_orig).support = (toGen Q_orig).support := by
        ext m; simp only [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul]
        have hdnz : algebraMap (Polynomial Geom) GenericField d ≠ 0 := map_ne_zero_gf hd0
        exact ⟨fun h h0 => h (by rw [h0, mul_zero]), fun h h0 => h ((mul_eq_zero.mp h0).resolve_left hdnz)⟩
      unfold shape4; simp only [MvPolynomial.totalDegree, MvPolynomial.weightedTotalDegree, MvPolynomial.degreeOf_eq_sup, hsupp]
    have hsh_add := shape4_mul_eq (pow_ne_zero k hF_irr.ne_zero) (show toGen Q' ≠ 0 by
      rw [hQ'gen]; exact mul_ne_zero (by simp [map_ne_zero_gf hd0]) hP'0)
    have hto_mul : toGen (F ^ k * Q') = toGen F ^ k * toGen Q' := by unfold toGen; rw [map_mul, map_pow]
    rw [hto_mul, hsh_eq Q_orig] at hsh_mul
    have hb_eq : (shape4 (toGen F ^ k)).b + (shape4 (toGen Q')).b = (shape Q_orig).b :=
      hsh_add.1.symm.trans (congrArg Shape.b hsh_mul)
    have hj_eq : (shape4 (toGen F ^ k)).j + (shape4 (toGen Q')).j = (shape Q_orig).j :=
      hsh_add.2.1.symm.trans (congrArg Shape.j hsh_mul)
    have ht_eq : (shape4 (toGen F ^ k)).t + (shape4 (toGen Q')).t = (shape Q_orig).t :=
      hsh_add.2.2.symm.trans (congrArg Shape.t hsh_mul)
    rw [hsh_eq Q'] at hb_eq hj_eq ht_eq
    exact ⟨by have := hQbox.1; omega, by have := hQbox.2.1; omega, by have := hQbox.2.2; omega⟩
  have hcd0 : algebraMap (Polynomial Geom) GenericField (d * c) ≠ 0 :=
    map_ne_zero_gf (mul_ne_zero hd0 hc0)
  refine ⟨r, k, Q', hr, hk_lt, hQ'0, hQ'box, hF_not_Q', ?_, ?_, (algebraMap (Polynomial Geom) GenericField (d * c))⁻¹, inv_ne_zero hcd0, ?_⟩
  · intro γ hγ hsep
    have hord_mul : OrderAt (F ^ k * Q') (extend (s γ)) r := by
      rw [← hrow_eq]; exact Koala6978.Jet4.Subcase2bCase2a.orderAt_C_mul_row d (hQord γ hγ)
    have ho := orderAt_div_pow_ge (M := 1) hord_mul (not_orderAt_two_of_separant_ne_zero hsep)
    intro m hm; exact (by omega : B.shift + 1 ≤ r - 1 * k).trans (ho m hm)
  · intro γ hγ; rw [← hrow_eq]; exact Koala6978.Jet4.Subcase2bCase2a.orderAt_C_mul_row d (hQord γ hγ)
  · have hP_val : toGen (F ^ k * Q') = (algebraMap (Polynomial Geom) GenericField (d * c)) • P := by
      rw [← hrow_eq]; unfold toGen; rw [map_mul, MvPolynomial.map_C]
      change MvPolynomial.C (algebraMap (Polynomial Geom) GenericField d) * toGen Q_orig = _
      rw [hQgen, ← mul_assoc, ← MvPolynomial.C_mul, ← map_mul, MvPolynomial.smul_eq_C_mul]
    rw [hP_val, inv_smul_smul₀ hcd0]; exact hPU

/-- If `ZP` is a prime of `GeoJets` with `¬ IsKeptSurface B ZP`, then `∃ Q_Z : Row 4`
    with `InBox (shape Q_Z) B.box`, `toGeneric Q_Z ∉ ZP`, and `∀ γ ∈ Γ, OrderAt Q_Z (s γ) (B.shift + 1)`! -/
theorem exists_surface_cut_of_not_kept {Γ : Finset K} {s : K → Polynomial K}
    (B : Bank4Data Γ s) (ZP : Ideal GeoJets) (hZp : ZP.IsPrime) (hZht : ZP.height = 2)
    (hlen : K1_13_6.cycleLength ((ZP.comap genToGeo).map genToGeo) ZP hZp < (K1.p : ℕ∞))
    (hnot_kept : ¬ IsKeptSurface B ZP) :
    ∃ Q_Z : Row 4, InBox (shape Q_Z) B.box ∧ toGeneric Q_Z ∉ ZP ∧
      ∀ γ ∈ Γ, OrderAt Q_Z (extend (s γ)) (B.shift + 1) := by
  classical
  unfold IsKeptSurface at hnot_kept; push_neg at hnot_kept
  obtain ⟨r, hr, P, hPU, _, hnot_sym⟩ := hnot_kept
  have hP0 : P ≠ 0 := fun h0 => hnot_sym (by rw [h0]; unfold MemSymbolicPower; rw [map_zero]; exact Ideal.zero_mem _)
  have hr1 : r ∈ Finset.Icc 1 B.maxOrder := Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hr).1; omega, (Finset.mem_Icc.mp hr).2⟩
  obtain ⟨R, _, hRsupp, ⟨c, hc0, hRgen⟩, hRord⟩ := B.hclear r hr1 P hPU hP0
  have hRbox : InBox (shape R) B.box := inBox_of_supp_eq B hr1 hPU hRsupp
  have hnot_symR : ¬ MemSymbolicPower (ZP.comap genToGeo) (r - B.shift) (toGen R) := fun hsym => by
    rw [hRgen] at hsym
    have hcu : IsUnit (MvPolynomial.C (algebraMap (Polynomial Geom) GenericField c) : GenJets) :=
      (isUnit_iff_ne_zero.mpr (map_ne_zero_gf hc0)).map MvPolynomial.C
    haveI : (ZP.comap genToGeo).IsPrime := hZp.comap genToGeo
    obtain ⟨u, hu⟩ := hcu.map (algebraMap GenJets (Localization.AtPrime (ZP.comap genToGeo)))
    have h1 : (algebraMap GenJets (Localization.AtPrime (ZP.comap genToGeo)))
        (MvPolynomial.C (algebraMap (Polynomial Geom) GenericField c)) *
        (algebraMap GenJets (Localization.AtPrime (ZP.comap genToGeo))) P ∈
        IsLocalRing.maximalIdeal (Localization.AtPrime (ZP.comap genToGeo)) ^ (r - B.shift) := by rw [← map_mul]; exact hsym
    have hmul := Ideal.mul_mem_left _ (↑u⁻¹) h1
    rw [← mul_assoc, ← hu, Units.inv_mul, one_mul] at hmul
    exact hnot_sym hmul
  have hnot_van : ¬ VanishesTo ZP (toGeneric R) (r - B.shift) := fun hv =>
    hnot_symR (mem_symPow_comap_of_vanishesTo hZp hZht hlen (genToGeo_toGen R ▸ hv))
  unfold VanishesTo at hnot_van; push_neg at hnot_van
  obtain ⟨α, hα_lt, hα_not⟩ := hnot_van
  -- Take `Q_Z := hasseDeriv α R` (in `Row 4`, same `InBox`!)
  let Q_Z : Row 4 := hasseDeriv α R
  have htoG : toGeneric Q_Z = hasseDeriv α (toGeneric R) := by
    ext m; unfold Q_Z toGeneric
    rw [MvPolynomial.coeff_map, coeff_hasseDeriv, coeff_hasseDeriv,
      map_mul, MvPolynomial.coeff_map]
    congr 1; simp [Finsupp.prod]
  have hQZ_box : InBox (shape Q_Z) B.box := by
    have hsupp : ∀ m ∈ Q_Z.support, m + α ∈ R.support := fun m hm => by
      rw [MvPolynomial.mem_support_iff, coeff_hasseDeriv] at hm
      rw [MvPolynomial.mem_support_iff]; intro h0; exact hm (by rw [h0, mul_zero])
    refine ⟨Finset.sup_le fun m hm => ?_, Finset.sup_le fun m hm => ?_, ?_⟩
    · have h1 := Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s.sum fun _ c => c) (hsupp m hm)
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)] at h1
      exact (Nat.le_add_right _ _).trans (h1.trans hRbox.1)
    · have h1 := Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s.sum fun i c => i.val * c) (hsupp m hm)
      rw [Finsupp.sum_add_index' (fun _ => Nat.mul_zero _) (fun _ _ _ => Nat.mul_add _ _ _)] at h1
      exact (Nat.le_add_right _ _).trans (h1.trans hRbox.2.1)
    · change Q_Z.degreeOf 3 ≤ B.box.t; rw [MvPolynomial.degreeOf_eq_sup]; refine Finset.sup_le fun m hm => ?_
      have h1 : (m + α) 3 ≤ R.degreeOf 3 := by rw [MvPolynomial.degreeOf_eq_sup]; exact Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s 3) (hsupp m hm)
      have : m 3 ≤ (m + α) 3 := by simp
      exact this.trans (h1.trans hRbox.2.2)
  refine ⟨Q_Z, hQZ_box, htoG.symm ▸ hα_not, fun γ hγ => ?_⟩
  -- `OrderAt (hasseDeriv α R) (extend (s γ)) (r - multiOrder α) ≥ B.shift + 1`!
  have hord_α : OrderAt Q_Z (extend (s γ)) (r - multiOrder α) := by
    intro m hm
    -- `shiftJet (hasseDeriv α R) S = hasseDeriv α (shiftJet R S)`!
    have hcomm : K1_13.shiftJet (hasseDeriv α R) (extend (s γ)) = hasseDeriv α (K1_13.shiftJet R (extend (s γ))) :=
      shiftPoly_hasseDeriv (K1_13.jet (extend (s γ))) α R
    rw [show Q_Z = hasseDeriv α R from rfl, hcomm] at hm
    have hma : m + α ∈ (K1_13.shiftJet R (extend (s γ))).support := by
      rw [MvPolynomial.mem_support_iff, coeff_hasseDeriv] at hm
      rw [MvPolynomial.mem_support_iff]; intro h0; exact hm (by rw [h0, mul_zero])
    have hge : r ≤ (m + α).sum (fun _ c => c) := hRord γ hγ (m + α) hma
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)] at hge
    have hmo : multiOrder α = α.sum (fun _ c => c) := rfl
    show r - multiOrder α ≤ m.sum (fun _ c => c)
    rw [hmo]; omega
  have hr_lo := (Finset.mem_Icc.mp hr).1
  have hle_ord : B.shift + 1 ≤ r - multiOrder α := by
    have : multiOrder α < r - B.shift := hα_lt
    omega
  intro m hm; exact hle_ord.trans (hord_α m hm)

/-- If `ZP ∈ T_prev` (`IsKeptSurface B_prev ZP`), `f ∈ ZP`, `separant f ∉ ZP`, and
    `toGen (f^k * Q') ∈ B_prev.U r` (`r ≥ B_prev.shift + 1`), then `VanishesTo ZP (toGeneric Q') (r - B_prev.shift - k)`! -/
theorem vanishesTo_div_pow_of_keptSurface {Γ : Finset K} {s : K → Polynomial K}
    (B_prev : Bank4Data Γ s) (ZP : Ideal GeoJets) (hZp : ZP.IsPrime) (hZht : ZP.height = 2)
    (hkept : IsKeptSurface B_prev ZP)
    {f Q' : Row 4} (hf0 : f ≠ 0) (hQ'0 : Q' ≠ 0) (hfZ : toGeneric f ∈ ZP) (hsepZ : toGeneric (separant f) ∉ ZP)
    {r k : ℕ} (hr : r ∈ Finset.Icc (B_prev.shift + 1) B_prev.maxOrder)
    (hu : ∃ u : GenericField, u ≠ 0 ∧ u • toGen (f ^ k * Q') ∈ B_prev.U r) :
    VanishesTo ZP (toGeneric Q') (r - B_prev.shift - k) := by
  classical
  haveI : ZP.IsPrime := hZp
  obtain ⟨u, hu0, huU⟩ := hu
  have hsym := hkept r hr (u • toGen (f ^ k * Q')) huU (hZp.comap genToGeo)
  have hsym0 : MemSymbolicPower (ZP.comap genToGeo) (r - B_prev.shift) (toGen (f ^ k * Q')) := by
    haveI : (ZP.comap genToGeo).IsPrime := hZp.comap genToGeo
    have hu_unit : IsUnit (MvPolynomial.C u : GenJets) := (isUnit_iff_ne_zero.mpr hu0).map MvPolynomial.C
    obtain ⟨v, hv⟩ := hu_unit.map (algebraMap GenJets (Localization.AtPrime (ZP.comap genToGeo)))
    have h1 : algebraMap GenJets (Localization.AtPrime (ZP.comap genToGeo)) (MvPolynomial.C u) *
        algebraMap GenJets (Localization.AtPrime (ZP.comap genToGeo)) (toGen (f ^ k * Q')) ∈
        IsLocalRing.maximalIdeal (Localization.AtPrime (ZP.comap genToGeo)) ^ (r - B_prev.shift) := by
      rw [← map_mul, ← MvPolynomial.smul_eq_C_mul]; exact hsym
    have hmul := Ideal.mul_mem_left _ (↑v⁻¹) h1
    rwa [← mul_assoc, ← hv, Units.inv_mul, one_mul] at hmul
  -- Push `MemSymbolicPower` from `GenJets` to `GeoJets` (`orderAtPrime ZP (toGeneric (f^k * Q')) ≥ r - B_prev.shift`)!
  have hord_mul : r - B_prev.shift ≤ orderAtPrime ZP (toGeneric (f ^ k * Q')) := by
    have hne : toGeneric (f ^ k * Q') ≠ 0 := K1_13_6_3_6.toGeneric_ne_zero (mul_ne_zero (pow_ne_zero k hf0) hQ'0)
    -- Map `GenJets → GeoJets` sends `MemSymbolicPower (ZP.comap genToGeo) m P` into `m_ZP ^ m`!
    have hmem_m : algebraMap GeoJets (Localization.AtPrime ZP) (toGeneric (f ^ k * Q')) ∈
        IsLocalRing.maximalIdeal (Localization.AtPrime ZP) ^ (r - B_prev.shift) := by
      -- Localize `genToGeo : GenJets →+* GeoJets`!
      haveI : (ZP.comap genToGeo).IsPrime := hZp.comap genToGeo
      have hle_sub : (ZP.comap genToGeo).primeCompl ≤ Submonoid.comap genToGeo ZP.primeCompl := fun _ hx => hx
      let φ : Localization.AtPrime (ZP.comap genToGeo) →+* Localization.AtPrime ZP :=
        IsLocalization.map (Localization.AtPrime ZP) genToGeo hle_sub
      have hmap_m : (IsLocalRing.maximalIdeal (Localization.AtPrime (ZP.comap genToGeo))).map φ ≤
          IsLocalRing.maximalIdeal (Localization.AtPrime ZP) := by
        rw [Ideal.map_le_iff_le_comap]; intro z hz
        obtain ⟨⟨a, t⟩, hat⟩ := IsLocalization.surj (ZP.comap genToGeo).primeCompl z
        have ha : a ∈ ZP.comap genToGeo := by
          by_contra hnot
          have hu_a := IsLocalization.map_units (Localization.AtPrime (ZP.comap genToGeo)) (⟨a, hnot⟩ : (ZP.comap genToGeo).primeCompl)
          have hzt : z * algebraMap _ _ t.1 ∈ IsLocalRing.maximalIdeal _ := Ideal.mul_mem_right _ _ hz
          rw [hat] at hzt; exact ((IsLocalRing.mem_maximalIdeal _).mp hzt) hu_a
        have hφ_eq (x : GenJets) : φ (algebraMap GenJets (Localization.AtPrime (ZP.comap genToGeo)) x) =
            algebraMap GeoJets (Localization.AtPrime ZP) (genToGeo x) :=
          IsLocalization.map_eq hle_sub x
        have hφz : φ z * algebraMap GeoJets (Localization.AtPrime ZP) (genToGeo t.1) =
            algebraMap GeoJets (Localization.AtPrime ZP) (genToGeo a) := by
          rw [← hφ_eq t.1, ← map_mul, hat, hφ_eq a]
        obtain ⟨vt, hvt⟩ := IsLocalization.map_units (Localization.AtPrime ZP) (⟨genToGeo t.1, t.2⟩ : ZP.primeCompl)
        have hma : algebraMap GeoJets (Localization.AtPrime ZP) (genToGeo a) ∈ IsLocalRing.maximalIdeal (Localization.AtPrime ZP) := by
          rw [← Localization.AtPrime.map_eq_maximalIdeal]; exact Ideal.mem_map_of_mem _ ha
        have hmul := Ideal.mul_mem_right (↑vt⁻¹ : Localization.AtPrime ZP) _ (hφz ▸ hma)
        rwa [mul_assoc, ← hvt, Units.mul_inv, mul_one] at hmul
      have hpow_le : ((IsLocalRing.maximalIdeal (Localization.AtPrime (ZP.comap genToGeo))) ^ (r - B_prev.shift)).map φ ≤
          IsLocalRing.maximalIdeal (Localization.AtPrime ZP) ^ (r - B_prev.shift) := by
        rw [Ideal.map_pow]; exact Ideal.pow_right_mono hmap_m _
      have heq_to : genToGeo (toGen (f ^ k * Q')) = toGeneric (f ^ k * Q') := genToGeo_toGen _
      have hφ_eq (x : GenJets) : φ (algebraMap GenJets (Localization.AtPrime (ZP.comap genToGeo)) x) =
          algebraMap GeoJets (Localization.AtPrime ZP) (genToGeo x) := IsLocalization.map_eq hle_sub x
      rw [← heq_to, ← hφ_eq (toGen (f ^ k * Q'))]
      exact hpow_le (Ideal.mem_map_of_mem φ hsym0)
    exact le_orderAtPrime_of_mem_maxPow ZP hne hmem_m
  -- Since `separant f ∉ ZP`, `orderAtPrime ZP (toGeneric f) = 1`!
  have hord_f : orderAtPrime ZP (toGeneric f) = 1 := by
    have hf_ne : toGeneric f ≠ 0 := K1_13_6_3_6.toGeneric_ne_zero hf0
    have hge1 : 1 ≤ orderAtPrime ZP (toGeneric f) :=
      (Koala6978.Jet4.Descent.orderAtPrime_ge_one_iff ZP hf_ne).mpr hfZ
    have hle1 : orderAtPrime ZP (toGeneric f) ≤ 1 := by
      by_contra hgt; push_neg at hgt
      have hsep_eq : toGeneric (separant f) = MvPolynomial.pderiv (3 : Fin 4) (toGeneric f) := MvPolynomial.pderiv_map.symm
      have hsep_ne : MvPolynomial.pderiv (3 : Fin 4) (toGeneric f) ≠ 0 := fun h0 =>
        hsepZ (by rw [hsep_eq, h0]; exact ZP.zero_mem)
      have hpd := orderAtPrime_pderiv_ge ZP (3 : Fin 4) hf_ne hsep_ne
      have hge1' : 1 ≤ orderAtPrime ZP (MvPolynomial.pderiv (3 : Fin 4) (toGeneric f)) := by omega
      rw [hsep_eq] at hsepZ
      exact hsepZ ((Koala6978.Jet4.Descent.orderAtPrime_ge_one_iff ZP hsep_ne).mp hge1')
    omega
  -- By `orderAtPrime_mul`: `orderAtPrime ZP (toGeneric (f^k * Q')) = k * 1 + orderAtPrime ZP (toGeneric Q')`!
  have hord_pow (n : ℕ) : orderAtPrime ZP (toGeneric (f ^ n)) = n := by
    induction n with
    | zero =>
      rw [pow_zero, show toGeneric (1 : Row 4) = 1 from map_one _]; by_contra hne
      have hge1 : 1 ≤ orderAtPrime ZP (1 : GeoJets) := by omega
      exact hZp.ne_top (Ideal.eq_top_of_isUnit_mem ZP ((Koala6978.Jet4.Descent.orderAtPrime_ge_one_iff ZP one_ne_zero).mp hge1) isUnit_one)
    | succ m ih =>
      rw [pow_succ, show toGeneric (f ^ m * f) = toGeneric (f ^ m) * toGeneric f from map_mul _ _ _, Koala6978.Jet4.Descent.orderAtPrime_mul ZP hZht
        (K1_13_6_3_6.toGeneric_ne_zero (pow_ne_zero m hf0)) (K1_13_6_3_6.toGeneric_ne_zero hf0), ih, hord_f]
  have hord_Q' : r - B_prev.shift - k ≤ orderAtPrime ZP (toGeneric Q') := by
    rw [show toGeneric (f ^ k * Q') = toGeneric (f ^ k) * toGeneric Q' from map_mul _ _ _, Koala6978.Jet4.Descent.orderAtPrime_mul ZP hZht
      (K1_13_6_3_6.toGeneric_ne_zero (pow_ne_zero k hf0)) (K1_13_6_3_6.toGeneric_ne_zero hQ'0), hord_pow k] at hord_mul
    omega
  intro α hα
  have hQ'_ne : toGeneric Q' ≠ 0 := K1_13_6_3_6.toGeneric_ne_zero hQ'0
  have hmem_pow : algebraMap GeoJets (Localization.AtPrime ZP) (toGeneric Q') ∈
      IsLocalRing.maximalIdeal (Localization.AtPrime ZP) ^ (r - B_prev.shift - k) :=
    (Ideal.pow_le_pow_right hord_Q') (Koala6978.Jet4.Descent.mem_maxPow_orderAtPrime ZP hQ'_ne)
  exact hasseDeriv_mem_of_mem_maximalIdeal_pow hZp hmem_pow α hα

/-- Generalized version of `vanishesTo_div_pow_of_keptSurface` for arbitrary surface multiplicity
    `orderAtPrime ZP (toGeneric f) ≤ M` (`1 ≤ M`): yields `VanishesTo ZP (toGeneric Q') (r - B_prev.shift - M * k)`! -/
theorem vanishesTo_div_pow_of_orderAtPrime_le {Γ : Finset K} {s : K → Polynomial K}
    (B_prev : Bank4Data Γ s) (ZP : Ideal GeoJets) (hZp : ZP.IsPrime) (hZht : ZP.height = 2)
    (hkept : IsKeptSurface B_prev ZP)
    {f Q' : Row 4} (hf0 : f ≠ 0) (hQ'0 : Q' ≠ 0) {M : ℕ}
    (hord_le : orderAtPrime ZP (toGeneric f) ≤ M)
    {r k : ℕ} (hr : r ∈ Finset.Icc (B_prev.shift + 1) B_prev.maxOrder)
    (hu : ∃ u : GenericField, u ≠ 0 ∧ u • toGen (f ^ k * Q') ∈ B_prev.U r) :
    VanishesTo ZP (toGeneric Q') (r - B_prev.shift - M * k) := by
  classical
  haveI : ZP.IsPrime := hZp
  obtain ⟨u, hu0, huU⟩ := hu
  have hsym := hkept r hr (u • toGen (f ^ k * Q')) huU (hZp.comap genToGeo)
  have hsym0 : MemSymbolicPower (ZP.comap genToGeo) (r - B_prev.shift) (toGen (f ^ k * Q')) := by
    haveI : (ZP.comap genToGeo).IsPrime := hZp.comap genToGeo
    have hu_unit : IsUnit (MvPolynomial.C u : GenJets) := (isUnit_iff_ne_zero.mpr hu0).map MvPolynomial.C
    obtain ⟨v, hv⟩ := hu_unit.map (algebraMap GenJets (Localization.AtPrime (ZP.comap genToGeo)))
    have h1 : algebraMap GenJets (Localization.AtPrime (ZP.comap genToGeo)) (MvPolynomial.C u) *
        algebraMap GenJets (Localization.AtPrime (ZP.comap genToGeo)) (toGen (f ^ k * Q')) ∈
        IsLocalRing.maximalIdeal (Localization.AtPrime (ZP.comap genToGeo)) ^ (r - B_prev.shift) := by
      rw [← map_mul, ← MvPolynomial.smul_eq_C_mul]; exact hsym
    have hmul := Ideal.mul_mem_left _ (↑v⁻¹) h1
    rwa [← mul_assoc, ← hv, Units.inv_mul, one_mul] at hmul
  have hord_mul : r - B_prev.shift ≤ orderAtPrime ZP (toGeneric (f ^ k * Q')) := by
    have hne : toGeneric (f ^ k * Q') ≠ 0 := K1_13_6_3_6.toGeneric_ne_zero (mul_ne_zero (pow_ne_zero k hf0) hQ'0)
    have hmem_m : algebraMap GeoJets (Localization.AtPrime ZP) (toGeneric (f ^ k * Q')) ∈
        IsLocalRing.maximalIdeal (Localization.AtPrime ZP) ^ (r - B_prev.shift) := by
      haveI : (ZP.comap genToGeo).IsPrime := hZp.comap genToGeo
      have hle_sub : (ZP.comap genToGeo).primeCompl ≤ Submonoid.comap genToGeo ZP.primeCompl := fun _ hx => hx
      let φ : Localization.AtPrime (ZP.comap genToGeo) →+* Localization.AtPrime ZP :=
        IsLocalization.map (Localization.AtPrime ZP) genToGeo hle_sub
      have hmap_m : (IsLocalRing.maximalIdeal (Localization.AtPrime (ZP.comap genToGeo))).map φ ≤
          IsLocalRing.maximalIdeal (Localization.AtPrime ZP) := by
        rw [Ideal.map_le_iff_le_comap]; intro z hz
        obtain ⟨⟨a, t⟩, hat⟩ := IsLocalization.surj (ZP.comap genToGeo).primeCompl z
        have ha : a ∈ ZP.comap genToGeo := by
          by_contra hnot
          have hu_a := IsLocalization.map_units (Localization.AtPrime (ZP.comap genToGeo)) (⟨a, hnot⟩ : (ZP.comap genToGeo).primeCompl)
          have hzt : z * algebraMap _ _ t.1 ∈ IsLocalRing.maximalIdeal _ := Ideal.mul_mem_right _ _ hz
          rw [hat] at hzt; exact ((IsLocalRing.mem_maximalIdeal _).mp hzt) hu_a
        have hφ_eq (x : GenJets) : φ (algebraMap GenJets (Localization.AtPrime (ZP.comap genToGeo)) x) =
            algebraMap GeoJets (Localization.AtPrime ZP) (genToGeo x) :=
          IsLocalization.map_eq hle_sub x
        have hφz : φ z * algebraMap GeoJets (Localization.AtPrime ZP) (genToGeo t.1) =
            algebraMap GeoJets (Localization.AtPrime ZP) (genToGeo a) := by
          rw [← hφ_eq t.1, ← map_mul, hat, hφ_eq a]
        obtain ⟨vt, hvt⟩ := IsLocalization.map_units (Localization.AtPrime ZP) (⟨genToGeo t.1, t.2⟩ : ZP.primeCompl)
        have hma : algebraMap GeoJets (Localization.AtPrime ZP) (genToGeo a) ∈ IsLocalRing.maximalIdeal (Localization.AtPrime ZP) := by
          rw [← Localization.AtPrime.map_eq_maximalIdeal]; exact Ideal.mem_map_of_mem _ ha
        have hmul := Ideal.mul_mem_right (↑vt⁻¹ : Localization.AtPrime ZP) _ (hφz ▸ hma)
        rwa [mul_assoc, ← hvt, Units.mul_inv, mul_one] at hmul
      have hpow_le : ((IsLocalRing.maximalIdeal (Localization.AtPrime (ZP.comap genToGeo))) ^ (r - B_prev.shift)).map φ ≤
          IsLocalRing.maximalIdeal (Localization.AtPrime ZP) ^ (r - B_prev.shift) := by
        rw [Ideal.map_pow]; exact Ideal.pow_right_mono hmap_m _
      have heq_to : genToGeo (toGen (f ^ k * Q')) = toGeneric (f ^ k * Q') := genToGeo_toGen _
      have hφ_eq (x : GenJets) : φ (algebraMap GenJets (Localization.AtPrime (ZP.comap genToGeo)) x) =
          algebraMap GeoJets (Localization.AtPrime ZP) (genToGeo x) := IsLocalization.map_eq hle_sub x
      rw [← heq_to, ← hφ_eq (toGen (f ^ k * Q'))]
      exact hpow_le (Ideal.mem_map_of_mem φ hsym0)
    exact le_orderAtPrime_of_mem_maxPow ZP hne hmem_m
  have hord_pow (n : ℕ) : orderAtPrime ZP (toGeneric (f ^ n)) ≤ M * n := by
    induction n with
    | zero =>
      rw [pow_zero, show toGeneric (1 : Row 4) = 1 from map_one _, Nat.mul_zero]
      by_contra hgt; push_neg at hgt
      exact hZp.ne_top (Ideal.eq_top_of_isUnit_mem ZP
        ((Koala6978.Jet4.Descent.orderAtPrime_ge_one_iff ZP one_ne_zero).mp hgt) isUnit_one)
    | succ m ih =>
      rw [pow_succ, show toGeneric (f ^ m * f) = toGeneric (f ^ m) * toGeneric f from map_mul _ _ _, Koala6978.Jet4.Descent.orderAtPrime_mul ZP hZht
        (K1_13_6_3_6.toGeneric_ne_zero (pow_ne_zero m hf0)) (K1_13_6_3_6.toGeneric_ne_zero hf0)]
      nlinarith
  have hord_Q' : r - B_prev.shift - M * k ≤ orderAtPrime ZP (toGeneric Q') := by
    rw [show toGeneric (f ^ k * Q') = toGeneric (f ^ k) * toGeneric Q' from map_mul _ _ _, Koala6978.Jet4.Descent.orderAtPrime_mul ZP hZht
      (K1_13_6_3_6.toGeneric_ne_zero (pow_ne_zero k hf0)) (K1_13_6_3_6.toGeneric_ne_zero hQ'0)] at hord_mul
    have := hord_pow k; omega
  intro α hα
  have hQ'_ne : toGeneric Q' ≠ 0 := K1_13_6_3_6.toGeneric_ne_zero hQ'0
  have hmem_pow : algebraMap GeoJets (Localization.AtPrime ZP) (toGeneric Q') ∈
      IsLocalRing.maximalIdeal (Localization.AtPrime ZP) ^ (r - B_prev.shift - M * k) :=
    (Ideal.pow_le_pow_right hord_Q') (Koala6978.Jet4.Descent.mem_maxPow_orderAtPrime ZP hQ'_ne)
  exact hasseDeriv_mem_of_mem_maximalIdeal_pow hZp hmem_pow α hα

/-! ### Section 3: Exact Structural Dichotomy for Singular Surfaces & Curves (`y_3`-Cylinder vs `separant^[k] f`) -/

/-- Shape of `separant g`: drops `b` by `≥ 1`, `j` by `≥ 3`, `t` by `≥ 1` when `1 ≤ (shape g).t`. -/
theorem shape_separant_le {g : Row 4} {b j t : ℕ} (hg : InBox (shape g) ⟨b, j, t⟩) :
    InBox (shape (separant g)) ⟨b - 1, j - 3, t - 1⟩ := by
  have hsupp : ∀ m ∈ (separant g).support, m + Finsupp.single (3 : Fin 4) 1 ∈ g.support := fun m hm => by
    rw [MvPolynomial.mem_support_iff] at hm ⊢
    change (MvPolynomial.pderiv 3 g).coeff m ≠ 0 at hm
    rw [MvPolynomial.coeff_pderiv] at hm
    intro h0; exact hm (by rw [h0, zero_mul])
  refine ⟨Finset.sup_le fun m hm => ?_, Finset.sup_le fun m hm => ?_, ?_⟩
  · have h1 := Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s.sum fun _ c => c) (hsupp m hm)
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl] at h1
    have hgb : g.totalDegree ≤ b := hg.1
    change (g.support.sup fun s => s.sum fun _ c => c) ≤ b at hgb
    change m.sum (fun _ c => c) ≤ b - 1; omega
  · have h1 : (m + Finsupp.single (3 : Fin 4) 1).sum (fun i c => i.val * c) ≤ K1_13.indexDegree g :=
      Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s.sum fun i c => i.val * c) (hsupp m hm)
    rw [Finsupp.sum_add_index' (fun _ => Nat.mul_zero _) (fun _ _ _ => Nat.mul_add _ _ _),
      Finsupp.sum_single_index (by simp)] at h1
    have hgj : K1_13.indexDegree g ≤ j := hg.2.1
    have hle : m.sum (fun i c => i.val * c) + 3 ≤ j := by
      have h31 : (3 : Fin 4).val * 1 = 3 := rfl
      have := h1.trans hgj; rwa [h31] at this
    change m.sum (fun i c => i.val * c) ≤ j - 3; omega
  · change (separant g).degreeOf 3 ≤ t - 1
    rw [MvPolynomial.degreeOf_eq_sup]; refine Finset.sup_le fun m hm => ?_
    have h1 : ((m + Finsupp.single (3 : Fin 4) 1 : Fin 4 →₀ ℕ) 3) ≤ g.degreeOf 3 := by
      rw [MvPolynomial.degreeOf_eq_sup]; exact Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s 3) (hsupp m hm)
    have hgt : g.degreeOf 3 ≤ t := hg.2.2
    have h3 : ((m + Finsupp.single (3 : Fin 4) 1 : Fin 4 →₀ ℕ) 3) = m 3 + 1 := by
      rw [Finsupp.add_apply, Finsupp.single_eq_same]
    omega

theorem shape_iter_separant_le {g : Row 4} {b j t : ℕ} (hg : InBox (shape g) ⟨b, j, t⟩) (k : ℕ) :
    InBox (shape (separant^[k] g)) ⟨b - k, j - 3 * k, t - k⟩ := by
  induction k with
  | zero => simpa using hg
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    have h1 := shape_separant_le ih
    exact ⟨by have := h1.1; omega, by have := h1.2.1; omega, by have := h1.2.2; omega⟩

theorem row4_allowed3_of_box {P : Row 4} {B0 J0 T0 : ℕ} (hP : InBox (shape P) ⟨B0, J0, T0⟩) :
    ∀ m ∈ (oldEmbedding (toGeneric P)).support, Allowed3 (B0, J0, 0) m := fun m hm => by
  rw [← Koala6978.Jet4.Descent.toAlg5_toGenericField5_liftRow4To5] at hm
  have hm' : m ∈ (liftRow4To5 P).support := by
    rw [MvPolynomial.mem_support_iff] at hm ⊢; intro hc; apply hm
    change (MvPolynomial.map (algebraMap GenericField GeoField)
      (MvPolynomial.map Koala6978.Jet4.polyToGeneric (liftRow4To5 P))).coeff m = 0
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_map, hc, map_zero, map_zero]
  exact allowed3Row5_liftRow4To5 hP m hm'

theorem flow_allowed3_of_box {g : Row 4} {B0 J0 T0 B1 J1 : ℕ}
    (hg : InBox (shape g) ⟨B0, J0, T0⟩) (hB : max B0 (J0 + 1) ≤ B1) (hJ : J0 + 1 ≤ J1) :
    ∀ m ∈ (toAlg5 (toGenericField5 (flowRow4To5 g))).support, Allowed3 (B1, J1, 1) m := fun m hm => by
  have hm' : m ∈ (flowRow4To5 g).support := by
    rw [MvPolynomial.mem_support_iff] at hm ⊢; intro hc; apply hm
    change (MvPolynomial.map (algebraMap GenericField GeoField)
      (MvPolynomial.map Koala6978.Jet4.polyToGeneric (flowRow4To5 g))).coeff m = 0
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_map, hc, map_zero, map_zero]
  have ht_le : (shape g).t ≤ indexDegree g := by
    change g.degreeOf 3 ≤ indexDegree g; rw [MvPolynomial.degreeOf_eq_sup]
    refine Finset.sup_le fun u hu => ?_
    have h2 : u.sum (fun i a => i.val * a) ≤ indexDegree g :=
      Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s.sum fun i a => i.val * a) hu
    rw [Finsupp.sum_fintype _ _ (fun _ => Nat.mul_zero _), Fin.sum_univ_four] at h2
    dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two] at h2; omega
  have hg' : InBox (shape g) ⟨B0, J0, J0⟩ := ⟨hg.1, hg.2.1, ht_le.trans hg.2.1⟩
  exact allowed3Row5_mono (a := (B0, J0 + 1, 1)) (b := (B1, J1, 1))
    ((le_max_left _ _).trans hB) hJ le_rfl (allowed3Row5_flowRow4To5 hg') m hm'

/-- Shape of `lowerFlow q` for `q : Row 3` with `totalDegree ≤ b` and `indexDegree ≤ j` (`1 ≤ b`, `2 ≤ j`). -/
theorem shape_lowerFlow_le {q : Row 3} {b j : ℕ} (hb : 1 ≤ b) (hj : 2 ≤ j)
    (hqb : q.totalDegree ≤ b) (hqj : K1_13.indexDegree q ≤ j) :
    InBox (shape (lowerFlow q)) ⟨b, j + 1, 1⟩ := by
  have lift_weight (w : Fin 4 → ℕ) :
      (liftLower q).weightedTotalDegree w = q.weightedTotalDegree (w ∘ Fin.castSucc) :=
    MvPolynomial.weightedTotalDegree_rename_of_injective (Fin.castSucc_injective 3)
  refine ⟨?_, ?_, ?_⟩
  · have h := K1_13_7_2_1.partialFlow_weight 1 b 0 (by simp) (fun _ => hb) (liftLower q) (by
      simpa only [lift_weight, show (1 : Fin 4 → ℕ) ∘ Fin.castSucc = 1 from rfl,
        MvPolynomial.weightedTotalDegree_one] using hqb)
    simpa only [shape, lowerFlow, MvPolynomial.weightedTotalDegree_one, Nat.add_zero] using h
  · have hidx (n : ℕ) (P : Row n) : P.weightedTotalDegree (Fin.val : Fin n → ℕ) = K1_13.indexDegree P := by
      unfold MvPolynomial.weightedTotalDegree K1_13.indexDegree
      refine Finset.sup_congr rfl fun m _ => ?_
      change m.sum (fun i c => c * i.val) = m.sum (fun i c => i.val * c)
      exact Finsupp.sum_congr fun _ _ => Nat.mul_comm _ _
    have h := K1_13_7_2_1.partialFlow_weight Fin.val j 1 (fun i => by simp [Fin.val_succ])
      (fun i => (Nat.le_of_lt_succ i.isLt).trans hj) (liftLower q) (by
        simpa only [lift_weight, show (Fin.val : Fin 4 → ℕ) ∘ Fin.castSucc = Fin.val from rfl, hidx 3 q] using hqj)
    change K1_13.indexDegree (K1_13_6.partialFlow (liftLower q)) ≤ j + 1
    exact (hidx 4 (K1_13_6.partialFlow (liftLower q))).symm.trans_le h
  · let w : Fin 4 → ℕ := Pi.single 3 1
    have h := K1_13_7_2_1.partialFlow_weight w 0 1 (fun i => by fin_cases i <;> decide)
      (fun i => by fin_cases i <;> decide) (liftLower q) (by
        simp [w, MvPolynomial.weightedTotalDegree_piSingle, K1_13_7_2_1.degreeOf_liftLower])
    simpa [shape, lowerFlow, w, MvPolynomial.weightedTotalDegree_piSingle] using h

/-- `separant (lowerFlow q) = C (C 3) * liftLower (pderiv 2 q)` for any `q : Row 3`! -/
theorem separant_lowerFlow_eq (q : Row 3) :
    separant (lowerFlow q) = MvPolynomial.C (Polynomial.C (3 : Geom)) * liftLower (MvPolynomial.pderiv (2 : Fin 3) q) := by
  unfold separant lowerFlow K1_13_6.partialFlow
  simp only [map_add, map_sum, Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two]
  have hp3_lift (r : Row 3) : MvPolynomial.pderiv (3 : Fin 4) (liftLower r) = 0 := by
    rw [MvPolynomial.pderiv_eq_zero_of_notMem_vars]
    intro hv; obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (MvPolynomial.vars_rename _ _ hv)
    exact Fin.castSucc_ne_last i hi
  have hp3_coeff : MvPolynomial.pderiv (3 : Fin 4) (K1_13_6.coefficientDerivative (liftLower q)) = 0 := by
    unfold K1_13_6.coefficientDerivative; rw [map_sum]
    refine Finset.sum_eq_zero fun u hu => ?_
    have hu3 : u 3 = 0 := by
      rw [liftLower] at hu
      have him : u ∈ Finset.image (Finsupp.mapDomain (Fin.castSucc : Fin 3 → Fin 4)) q.support := by
        rwa [← MvPolynomial.support_rename_of_injective (Fin.castSucc_injective 3)]
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp him
      simp [Finsupp.mapDomain_of_notMem_range]
    ext m; rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_monomial, if_neg (fun heq => by
      have := congrArg (fun f : Fin 4 →₀ ℕ => f 3) heq
      rw [Finsupp.add_apply, Finsupp.single_eq_same] at this; omega), zero_mul]; rfl
  have hp3_pd (i : Fin 3) :
      MvPolynomial.pderiv (3 : Fin 4) (MvPolynomial.pderiv i.castSucc (liftLower q)) = 0 := by
    rw [MvPolynomial.pderiv_comm, hp3_lift, map_zero]
  have hp3_X (j : Fin 4) : MvPolynomial.pderiv (3 : Fin 4) (MvPolynomial.X j : Row 4) = if j = 3 then 1 else 0 := by
    rw [MvPolynomial.pderiv_X]; by_cases h : j = 3
    · subst h; simp
    · simp [h, Pi.single_eq_of_ne h]
  simp only [Derivation.leibniz, smul_eq_mul, hp3_coeff, hp3_pd, hp3_X, MvPolynomial.pderiv_C, mul_zero, zero_mul, add_zero, zero_add]
  have h03 : Fin.succ (0 : Fin 3) ≠ (3 : Fin 4) := by decide
  have h13 : Fin.succ (1 : Fin 3) ≠ (3 : Fin 4) := by decide
  have h23 : Fin.succ (2 : Fin 3) = (3 : Fin 4) := rfl
  rw [if_neg h03, if_neg h13, if_pos h23]
  have hp2_eq : MvPolynomial.pderiv (2 : Fin 3).castSucc (liftLower q) = liftLower (MvPolynomial.pderiv (2 : Fin 3) q) := by
    ext m
    simp only [liftLower, MvPolynomial.coeff_pderiv]
    by_cases hm3 : m 3 = 0
    · let m3 : Fin 3 →₀ ℕ := m.comapDomain Fin.castSucc (Fin.castSucc_injective 3).injOn
      have hm_eq : m = Finsupp.mapDomain Fin.castSucc m3 := by
        ext i; refine Fin.lastCases ?_ (fun j => ?_) i
        · simp [hm3, Finsupp.mapDomain_of_notMem_range]
        · exact (Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective 3) m3 j).symm
      have hadd : m + Finsupp.single (2 : Fin 3).castSucc 1 = Finsupp.mapDomain Fin.castSucc (m3 + Finsupp.single (2 : Fin 3) 1) := by
        rw [hm_eq, Finsupp.mapDomain_add, Finsupp.mapDomain_single]
      rw [hadd, MvPolynomial.coeff_rename_mapDomain _ (Fin.castSucc_injective 3),
        hm_eq, MvPolynomial.coeff_rename_mapDomain _ (Fin.castSucc_injective 3), MvPolynomial.coeff_pderiv]
      congr 1; rw [← hm_eq]; rfl
    · have hnot : m ∉ Set.range (Finsupp.mapDomain (Fin.castSucc : Fin 3 → Fin 4)) := by
        rintro ⟨u, hu⟩; apply hm3; rw [← hu]; simp [Finsupp.mapDomain_of_notMem_range]
      have hnot' : m + Finsupp.single (2 : Fin 3).castSucc 1 ∉ Set.range (Finsupp.mapDomain (Fin.castSucc : Fin 3 → Fin 4)) := by
        rintro ⟨u, hu⟩; apply hm3
        have h3 := congrArg (fun f : Fin 4 →₀ ℕ => f 3) hu
        simp [Finsupp.mapDomain_of_notMem_range] at h3; exact h3.symm
      rw [MvPolynomial.coeff_rename_eq_zero _ _ _ (fun u hu => (hnot' ⟨u, hu⟩).elim),
        MvPolynomial.coeff_rename_eq_zero _ _ _ (fun u hu => (hnot ⟨u, hu⟩).elim), zero_mul]
  rw [hp2_eq]; norm_num; ring

theorem isUnit_natCast_geoJets {n : ℕ} (hndvd : ¬ K1.p ∣ n) : IsUnit (n : GeoJets) := by
  have hne : (n : K) ≠ 0 := fun h0 => hndvd ((CharP.cast_eq_zero_iff K K1.p n).mp h0)
  have h1 : (n : Geom) ≠ 0 := fun h0 => hne (K1_13.embed.injective (by rw [map_natCast, map_zero]; exact h0))
  have h2 : (n : Polynomial Geom) ≠ 0 := fun h0 => h1 (by
    have hc := congrArg (fun p : Polynomial Geom => p.coeff 0) h0
    simpa [Polynomial.C_eq_natCast] using hc)
  have h3 : (n : GenericField) ≠ 0 := fun h0 => h2 (IsFractionRing.injective (Polynomial Geom) GenericField (by rw [map_natCast, map_zero]; exact h0))
  have hneG : (n : GeoField) ≠ 0 := fun h0 => h3 ((algebraMap GenericField GeoField).injective (by rw [map_natCast, map_zero]; exact h0))
  have hc : (n : GeoJets) = MvPolynomial.C (n : GeoField) := (map_natCast MvPolynomial.C n).symm
  rw [hc]; exact (isUnit_iff_ne_zero.mpr hneG).map MvPolynomial.C

theorem isUnit_factorial_geoJets {n : ℕ} (hlt : n < K1.p) : IsUnit (n.factorial : GeoJets) :=
  isUnit_natCast_geoJets fun hdvd =>
    absurd ((Nat.Prime.dvd_factorial (CharP.char_is_prime_of_pos K K1.p).out).mp hdvd) (by omega)

theorem separant_lowerFlow_mem_iff {P : Ideal GeoJets} (hPp : P.IsPrime) (q : Row 3) :
    toGeneric (separant (lowerFlow q)) ∈ P ↔ toGeneric (liftLower (MvPolynomial.pderiv (2 : Fin 3) q)) ∈ P := by
  rw [separant_lowerFlow_eq]
  have hmul : toGeneric (MvPolynomial.C (Polynomial.C (3 : Geom)) * liftLower (MvPolynomial.pderiv (2 : Fin 3) q)) =
      (3 : GeoJets) * toGeneric (liftLower (MvPolynomial.pderiv (2 : Fin 3) q)) := by
    unfold toGeneric; rw [map_mul, MvPolynomial.map_C]
    have h3 : MvPolynomial.C (K1_13_6.genericCoeffs (Polynomial.C (3 : Geom))) = (3 : GeoJets) := by
      have : (3 : Geom) = ((3 : ℕ) : Geom) := by norm_num
      rw [this, Polynomial.C_eq_natCast, map_natCast, map_natCast]; norm_num
    rw [h3]
  rw [hmul]
  have h3u : IsUnit (3 : GeoJets) := by
    simpa using isUnit_natCast_geoJets (n := 3) (by decide)
  constructor
  · intro hmem; rcases hPp.mem_or_mem hmem with h1 | h2
    · exact absurd (Ideal.eq_top_of_isUnit_mem P h1 h3u) hPp.ne_top
    · exact h2
  · intro hmem; exact Ideal.mul_mem_left P _ hmem

/-- Any prime `P` hitting `Γ` and containing two coprime `Row 2` polynomials (`MvPolynomial (Fin 2) GeoField`)
    fixes `(y₀, y₁) = (s γ, (s γ)')` uniquely, so at most 1 mark `γ ∈ Γ` lies on `P`! -/
theorem card_le_one_of_coprime_row2_hit {w : I → K} {Γ : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w Γ s) (P : Ideal GeoJets) (hPp : P.IsPrime)
    (hhit : ∃ γ₀ ∈ Γ, P ≤ markIdeal (extend (s γ₀)))
    {u v : MvPolynomial (Fin 2) GeoField} (hrel : IsRelPrime u v)
    (huP : MvPolynomial.rename (fun i : Fin 2 => (⟨i.val, by omega⟩ : Fin 4)) u ∈ P)
    (hvP : MvPolynomial.rename (fun i : Fin 2 => (⟨i.val, by omega⟩ : Fin 4)) v ∈ P) :
    ∃ γ₀ ∈ Γ, ∀ γ ∈ Γ, P ≤ markIdeal (extend (s γ)) → γ = γ₀ := by
  classical
  obtain ⟨γ₀, hγ₀, hP₀⟩ := hhit
  refine ⟨γ₀, hγ₀, fun γ hγ hPγ => ?_⟩
  let emb2 : MvPolynomial (Fin 2) GeoField →+* GeoJets :=
    (MvPolynomial.rename (fun i : Fin 2 => (⟨i.val, by omega⟩ : Fin 4))).toRingHom
  let Q := P.comap emb2
  haveI : Q.IsPrime := hPp.comap emb2
  have hQ_max : Q.IsMaximal := by
    have huQ : u ∈ Q := huP; have hvQ : v ∈ Q := hvP
    have hne0 : u ≠ 0 := fun h0 => by
      rw [h0] at hrel
      exact ‹Q.IsPrime›.ne_top (Ideal.eq_top_of_isUnit_mem Q hvQ (hrel (dvd_zero v) dvd_rfl))
    obtain ⟨p, hp_irr, hp_dvd, hpQ⟩ : ∃ p, Irreducible p ∧ p ∣ u ∧ p ∈ Q := by
      obtain ⟨c, hc⟩ := UniqueFactorizationMonoid.factors_prod hne0
      have hmem_prod : (UniqueFactorizationMonoid.factors u).prod ∈ Q := by
        have : (UniqueFactorizationMonoid.factors u).prod = ↑c⁻¹ * u := by
          calc (UniqueFactorizationMonoid.factors u).prod
              = ↑c⁻¹ * ((UniqueFactorizationMonoid.factors u).prod * ↑c) := by
                  rw [mul_comm (UniqueFactorizationMonoid.factors u).prod (↑c), ← mul_assoc, Units.inv_mul, one_mul]
            _ = ↑c⁻¹ * u := by rw [hc]
        rw [this]; exact Ideal.mul_mem_left Q _ huQ
      have hlist : ∀ l : Multiset (MvPolynomial (Fin 2) GeoField), l.prod ∈ Q → ∃ p ∈ l, p ∈ Q := by
        intro l; induction l using Multiset.induction_on with
        | empty => intro h1; exact absurd (Ideal.eq_top_of_isUnit_mem Q h1 isUnit_one) ‹Q.IsPrime›.ne_top
        | cons a t ih =>
          intro hprod; rw [Multiset.prod_cons] at hprod
          rcases ‹Q.IsPrime›.mem_or_mem hprod with ha | ht
          · exact ⟨a, Multiset.mem_cons_self _ _, ha⟩
          · obtain ⟨p, hp, hpQ⟩ := ih ht; exact ⟨p, Multiset.mem_cons_of_mem hp, hpQ⟩
      obtain ⟨p, hpm, hpQ⟩ := hlist _ hmem_prod
      exact ⟨p, UniqueFactorizationMonoid.irreducible_of_factor p hpm, UniqueFactorizationMonoid.dvd_of_mem_factors hpm, hpQ⟩
    have hp_ndvd_v : ¬ p ∣ v := fun hdv => hp_irr.not_isUnit (hrel hp_dvd hdv)
    have hsp_lt : Ideal.span {p} < Q := by
      refine lt_of_le_of_ne ((Ideal.span_singleton_le_iff_mem Q).mpr hpQ) fun heq => ?_
      exact hp_ndvd_v (Ideal.mem_span_singleton.mp (heq ▸ hvQ))
    haveI : (Ideal.span {p}).IsPrime := (Ideal.span_singleton_prime hp_irr.ne_zero).mpr (UniqueFactorizationMonoid.irreducible_iff_prime.mp hp_irr)
    rw [Ideal.isMaximal_iff]; refine ⟨fun h1 => ‹Q.IsPrime›.ne_top ((Ideal.eq_top_iff_one Q).mpr h1), fun J x hQJ hxQ hxJ => ?_⟩
    by_contra h1J
    have hJtop : J ≠ ⊤ := fun ht => h1J (ht ▸ Submodule.mem_top)
    obtain ⟨M, hMmax, hJM⟩ := Ideal.exists_le_maximal J hJtop
    haveI : M.IsPrime := hMmax.isPrime
    have hQM : Q < M := lt_of_le_of_ne (hQJ.trans hJM) fun heq => hxQ (heq ▸ hJM hxJ)
    have hbot_lt : (⊥ : Ideal (MvPolynomial (Fin 2) GeoField)) < Ideal.span {p} :=
      bot_lt_iff_ne_bot.mpr (by rw [ne_eq, Ideal.span_singleton_eq_bot]; exact hp_irr.ne_zero)
    have h1 : (⊥ : Ideal (MvPolynomial (Fin 2) GeoField)).height < (Ideal.span {p}).height :=
      Ideal.height_strict_mono_of_isPrime hbot_lt
    have h2 : (Ideal.span {p}).height < Q.height := Ideal.height_strict_mono_of_isPrime hsp_lt
    have h3 : Q.height < M.height := Ideal.height_strict_mono_of_isPrime hQM
    have hMle := Ideal.height_le_ringKrullDim_of_isPrime (I := M)
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field] at hMle
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin, zero_add] at hMle
    have hM2 : M.height ≤ 2 := WithBot.coe_le_coe.mp hMle
    have hge3 : (3 : ℕ∞) ≤ M.height := by
      have hp1 : (1 : ℕ∞) ≤ (Ideal.span {p}).height := Order.succ_le_of_lt (lt_of_le_of_lt (bot_le : (0 : ℕ∞) ≤ _) h1)
      have hQ2 : (2 : ℕ∞) ≤ Q.height := Order.succ_le_of_lt (lt_of_le_of_lt hp1 h2)
      exact Order.succ_le_of_lt (lt_of_le_of_lt hQ2 h3)
    exact absurd (hge3.trans hM2) (by decide)
  have hQ_eq (γ' : K) (hP' : P ≤ markIdeal (extend (s γ'))) : Q = (markIdeal (extend (s γ'))).comap emb2 :=
    hQ_max.eq_of_le ((RingHom.ker_isPrime _).comap emb2).ne_top (Ideal.comap_mono hP')
  have heq : (markIdeal (extend (s γ))).comap emb2 = (markIdeal (extend (s γ₀))).comap emb2 :=
    (hQ_eq γ hPγ).symm.trans (hQ_eq γ₀ hP₀)
  have h0 : MvPolynomial.X (0 : Fin 2) - MvPolynomial.C (K1_13_6_2.actualPoint (extend (s γ₀)) 0) ∈
      (markIdeal (extend (s γ))).comap emb2 := by
    rw [heq]; change MvPolynomial.eval (K1_13_6_2.actualPoint (extend (s γ₀)))
      (emb2 (MvPolynomial.X 0 - MvPolynomial.C (K1_13_6_2.actualPoint (extend (s γ₀)) 0))) = 0
    simp [emb2]
  have hval : K1_13_6_2.actualPoint (extend (s γ)) 0 = K1_13_6_2.actualPoint (extend (s γ₀)) 0 := by
    have : MvPolynomial.eval (K1_13_6_2.actualPoint (extend (s γ)))
        (emb2 (MvPolynomial.X 0 - MvPolynomial.C (K1_13_6_2.actualPoint (extend (s γ₀)) 0))) = 0 := h0
    simp [emb2] at this; exact sub_eq_zero.mp this
  have hsg : extend (s γ) = extend (s γ₀) := by
    unfold K1_13_6_2.actualPoint K1_13.jet at hval
    simp only [Fin.val_zero, Polynomial.hasseDeriv_zero, LinearMap.id_apply] at hval
    exact ((algebraMap GenericField GeoField).injective.comp (IsFractionRing.injective (Polynomial Geom) GenericField)) hval
  have hs_eq : s γ = s γ₀ := Polynomial.map_injective K1_13.embed K1_13.embed.injective hsg
  exact hm.distinct hγ hγ₀ hs_eq

/-- Extract the `X 3`-coefficient `coeff3 f m : Row 3` of `f : Row 4`, satisfying
    `(coeff3 f m).totalDegree ≤ (shape f).b`, `indexDegree (coeff3 f m) ≤ (shape f).j`,
    and `f = ∑ m ∈ range ((shape f).t + 1), liftLower (coeff3 f m) * X 3 ^ m`. -/

def mvFinSuccLast (R : Type*) [CommSemiring R] (n : ℕ) :
    MvPolynomial (Fin (n + 1)) R ≃ₐ[R] Polynomial (MvPolynomial (Fin n) R) :=
  (MvPolynomial.renameEquiv R finSuccEquivLast).trans (MvPolynomial.optionEquivLeft R (Fin n))

theorem mvFinSuccLast_symm_C {R : Type*} [CommSemiring R] {n : ℕ}
    (P : MvPolynomial (Fin n) R) :
    (mvFinSuccLast R n).symm (Polynomial.C P) = MvPolynomial.rename Fin.castSucc P := by
  apply (mvFinSuccLast R n).injective
  rw [AlgEquiv.apply_symm_apply]
  have h : (mvFinSuccLast R n).toRingHom.comp (MvPolynomial.rename Fin.castSucc).toRingHom = Polynomial.C := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [mvFinSuccLast, MvPolynomial.algebraMap_eq]
    · intro i; simp [mvFinSuccLast]
  exact (RingHom.congr_fun h P).symm

theorem mvFinSuccLast_symm_X {R : Type*} [CommSemiring R] {n : ℕ} :
    (mvFinSuccLast R n).symm Polynomial.X = MvPolynomial.X (Fin.last n) := by
  apply (mvFinSuccLast R n).injective
  rw [AlgEquiv.apply_symm_apply]
  symm
  change MvPolynomial.optionEquivLeft R (Fin n)
    (MvPolynomial.rename finSuccEquivLast (MvPolynomial.X (Fin.last n))) = Polynomial.X
  rw [MvPolynomial.rename_X, finSuccEquivLast_last, MvPolynomial.optionEquivLeft_X_none]

theorem natDegree_mvFinSuccLast {R : Type*} [CommSemiring R] {n : ℕ}
    (F : MvPolynomial (Fin (n + 1)) R) :
    (mvFinSuccLast R n F).natDegree = F.degreeOf (Fin.last n) := by
  change (MvPolynomial.optionEquivLeft R (Fin n) (MvPolynomial.rename finSuccEquivLast F)).natDegree = _
  rw [MvPolynomial.natDegree_optionEquivLeft, ← finSuccEquivLast_last,
    MvPolynomial.degreeOf_rename_of_injective finSuccEquivLast.injective]

theorem coeff_coeff_mvFinSuccLast {R : Type*} [CommSemiring R] {n : ℕ}
    (F : MvPolynomial (Fin (n + 1)) R) (m : ℕ) (u : Fin n →₀ ℕ) :
    ((mvFinSuccLast R n F).coeff m).coeff u =
      F.coeff (Finsupp.mapDomain Fin.castSucc u + Finsupp.single (Fin.last n) m) := by
  classical
  have hmon : ∀ (e : Fin (n + 1) →₀ ℕ) (a : R),
      mvFinSuccLast R n (MvPolynomial.monomial e a) =
        Polynomial.monomial (e (Fin.last n))
          (MvPolynomial.monomial (e.comapDomain Fin.castSucc (Fin.castSucc_injective n).injOn) a) := by
    intro e a
    rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod, map_prod]
    have hC : mvFinSuccLast R n (MvPolynomial.C a) = Polynomial.C (MvPolynomial.C a) := by
      simp [mvFinSuccLast, MvPolynomial.algebraMap_eq]
    have hX_last : mvFinSuccLast R n (MvPolynomial.X (Fin.last n)) = Polynomial.X := by
      change MvPolynomial.optionEquivLeft R (Fin n)
        (MvPolynomial.rename finSuccEquivLast (MvPolynomial.X (Fin.last n))) = Polynomial.X
      rw [MvPolynomial.rename_X, finSuccEquivLast_last, MvPolynomial.optionEquivLeft_X_none]
    have hX_cast (j : Fin n) : mvFinSuccLast R n (MvPolynomial.X j.castSucc) = Polynomial.C (MvPolynomial.X j) := by
      simp [mvFinSuccLast]
    rw [hC]
    have hprod_eq : ∏ i ∈ e.support, mvFinSuccLast R n (MvPolynomial.X i ^ e i) =
        (∏ j : Fin n, Polynomial.C (MvPolynomial.X j ^ e j.castSucc)) * Polynomial.X ^ e (Fin.last n) := by
      rw [Finset.prod_subset (Finset.subset_univ e.support) (fun i _ hi => by
        rw [Finsupp.notMem_support_iff.mp hi, pow_zero, map_one])]
      rw [Fin.prod_univ_castSucc]; congr 1
      · refine Finset.prod_congr rfl fun j _ => by rw [map_pow, hX_cast, map_pow]
      · rw [map_pow, hX_last]
    rw [hprod_eq, ← map_prod, ← mul_assoc, ← map_mul, Polynomial.C_mul_X_pow_eq_monomial]
    congr 1; rw [MvPolynomial.monomial_eq]; congr 1
    rw [Finsupp.prod]
    symm; rw [Finset.prod_subset (Finset.subset_univ _) (fun j _ hj => by
      have : (e.comapDomain Fin.castSucc (Fin.castSucc_injective n).injOn) j = 0 := Finsupp.notMem_support_iff.mp hj
      rw [this, pow_zero])]
    rfl
  induction F using MvPolynomial.induction_on' with
  | monomial e a =>
    rw [hmon, Polynomial.coeff_monomial]
    by_cases h1 : e (Fin.last n) = m
    · subst h1
      rw [Finsupp.single_eq_same, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
      have hiff : e.comapDomain Fin.castSucc (Fin.castSucc_injective n).injOn = u ↔
          e = Finsupp.mapDomain Fin.castSucc u + Finsupp.single (Fin.last n) (e (Fin.last n)) := by
        constructor
        · intro heq; ext i; refine Fin.lastCases ?_ (fun j => ?_) i
          · simp [Finsupp.mapDomain_notin_range]
          · rw [← heq, Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective n),
              Finsupp.single_apply, if_neg (Fin.castSucc_ne_last j).symm, add_zero]; rfl
        · intro heq; ext j; rw [Finsupp.comapDomain_apply, heq, Finsupp.add_apply,
            Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective n),
            Finsupp.single_apply, if_neg (Fin.castSucc_ne_last j).symm, add_zero]
      by_cases h2 : e.comapDomain Fin.castSucc (Fin.castSucc_injective n).injOn = u
      · rw [if_pos h2, if_pos (hiff.mp h2)]
      · rw [if_neg h2, if_neg (mt hiff.mpr h2)]
    · rw [Finsupp.single_eq_of_ne (Ne.symm h1), MvPolynomial.coeff_monomial, if_neg]
      · rfl
      · intro heq; apply h1; have := congrArg (fun f : Fin (n + 1) →₀ ℕ => f (Fin.last n)) heq
        simpa [Finsupp.mapDomain_of_notMem_range] using this
  | add p q ihp ihq => simp only [map_add, Polynomial.coeff_add, MvPolynomial.coeff_add, ihp, ihq]

def coeff3 (f : Row 4) (m : ℕ) : Row 3 :=
  (mvFinSuccLast (Polynomial Geom) 3 f).coeff m

theorem coeff3_bounds (f : Row 4) (m : ℕ) :
    (coeff3 f m).totalDegree ≤ (shape f).b ∧ K1_13.indexDegree (coeff3 f m) ≤ (shape f).j := by
  have hsupp : ∀ u ∈ (coeff3 f m).support, Finsupp.mapDomain Fin.castSucc u + Finsupp.single (3 : Fin 4) m ∈ f.support := fun u hu => by
    rw [MvPolynomial.mem_support_iff] at hu ⊢
    have heq : (coeff3 f m).coeff u = f.coeff (Finsupp.mapDomain Fin.castSucc u + Finsupp.single (3 : Fin 4) m) := by
      unfold coeff3
      exact coeff_coeff_mvFinSuccLast f m u
    rwa [← heq]
  constructor
  · rw [MvPolynomial.totalDegree]; refine Finset.sup_le fun u hu => ?_
    have h1 := Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s.sum fun _ c => c) (hsupp u hu)
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)] at h1
    exact (Nat.le_add_right _ _).trans h1
  · unfold K1_13.indexDegree; refine Finset.sup_le fun u hu => ?_
    have h1 := Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s.sum fun i c => i.val * c) (hsupp u hu)
    rw [Finsupp.sum_add_index' (fun _ => Nat.mul_zero _) (fun _ _ _ => Nat.mul_add _ _ _),
      Finsupp.sum_mapDomain_index (fun _ => Nat.mul_zero _) (fun _ _ _ => Nat.mul_add _ _ _)] at h1
    exact (Nat.le_add_right _ _).trans h1

/-- Extract the `X 2`-coefficient `coeff2 q m : MvPolynomial (Fin 2) (Polynomial Geom)` of `q : Row 3`. -/
def coeff2 (q : Row 3) (m : ℕ) : MvPolynomial (Fin 2) (Polynomial Geom) :=
  (mvFinSuccLast (Polynomial Geom) 2 q).coeff m

/-- **Singular Prime Dichotomy (`sing_prime_dichotomy`):**
    For ANY prime `P : Ideal GeoJets` hitting `Γ` and containing irreducible `f` (`1 ≤ t_f < K1.p`,
    `¬ (j1 = 3 ∧ t1 = 1)`) and `separant f`:
    - Either `P` contains two coprime `Row 2` polynomials (`≤ 1` mark on `P`!),
    - Or `2 ≤ (shape f).t` and `∃ k ∈ [1, t_f - 1]`, `separant^[k] f ∈ P ∧ separant^[k+1] f ∉ P`,
    - Or ALL `X 3`-coefficients of `f` lie in `P` AND `∃ q_C : Row 3`,
      `q_C.totalDegree ≤ b1 ∧ indexDegree q_C ≤ j1 ∧ liftLower q_C ∈ P ∧ separant (lowerFlow q_C) ∉ P`!
      (And in the 3rd case, if `P` is a height-2 prime, then `lowerFlow q_C ∉ P` automatically!) -/

theorem row4_eq_sum_coeff3 (f : Row 4) :
    f = ∑ j ∈ Finset.range ((shape f).t + 1), liftLower (coeff3 f j) * MvPolynomial.X (3 : Fin 4) ^ j := by
  have h1 := (mvFinSuccLast (Polynomial Geom) 3).symm_apply_apply f
  conv_lhs => rw [← h1]
  rw [Polynomial.as_sum_range_C_mul_X_pow (mvFinSuccLast (Polynomial Geom) 3 f)]
  have hdeg_le : (mvFinSuccLast (Polynomial Geom) 3 f).natDegree ≤ (shape f).t := by
    rw [natDegree_mvFinSuccLast]; exact le_rfl
  rw [Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hdeg_le)) (fun j _ hj => by
    have h0 : (mvFinSuccLast (Polynomial Geom) 3 f).coeff j = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [Finset.mem_range] at hj; omega)
    simp [h0])]
  simp only [map_sum, map_mul, map_pow, mvFinSuccLast_symm_C, mvFinSuccLast_symm_X]; rfl

theorem row3_eq_sum_coeff2 (q : Row 3) :
    q = ∑ r ∈ Finset.range (q.degreeOf 2 + 1), MvPolynomial.rename Fin.castSucc (coeff2 q r) * MvPolynomial.X (2 : Fin 3) ^ r := by
  have h2 := (mvFinSuccLast (Polynomial Geom) 2).symm_apply_apply q
  conv_lhs => rw [← h2]
  rw [Polynomial.as_sum_range_C_mul_X_pow (mvFinSuccLast (Polynomial Geom) 2 q)]
  have hdeg_le : (mvFinSuccLast (Polynomial Geom) 2 q).natDegree ≤ q.degreeOf 2 := by
    rw [natDegree_mvFinSuccLast]; exact le_rfl
  rw [Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hdeg_le)) (fun j _ hj => by
    have h0 : (mvFinSuccLast (Polynomial Geom) 2 q).coeff j = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [Finset.mem_range] at hj; omega)
    simp [h0])]
  simp only [map_sum, map_mul, map_pow, mvFinSuccLast_symm_C, mvFinSuccLast_symm_X]; rfl

theorem trueWeight_liftLower_coeff3 {f : Row 4} {D : ℕ} (hTW : K1_13.TrueWeightLE f D) (m : ℕ) :
    K1_13.TrueWeightLE (liftLower (coeff3 f m)) D := by
  intro u hu
  have hu3 : u 3 = 0 := by
    by_contra hne
    have hmem := MvPolynomial.mem_support_iff.mp hu
    apply hmem
    unfold liftLower
    apply MvPolynomial.coeff_rename_eq_zero
    intro v hv; exfalso; apply hne; rw [← hv]; simp [Finsupp.mapDomain_notin_range]
  let u3 : Fin 3 →₀ ℕ := u.comapDomain Fin.castSucc (Fin.castSucc_injective 3).injOn
  have hu_eq : u = Finsupp.mapDomain Fin.castSucc u3 := by
    ext i; refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [hu3, Finsupp.mapDomain_notin_range]
    · exact (Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective 3) u3 j).symm
  have hcoeff : (liftLower (coeff3 f m)).coeff u = f.coeff (u + Finsupp.single (3 : Fin 4) m) := by
    rw [hu_eq, liftLower, MvPolynomial.coeff_rename_mapDomain _ (Fin.castSucc_injective 3)]
    unfold coeff3; exact coeff_coeff_mvFinSuccLast f m u3
  have hmemf : u + Finsupp.single (3 : Fin 4) m ∈ f.support := by
    rw [MvPolynomial.mem_support_iff] at hu ⊢; rwa [← hcoeff]
  have hle := hTW (u + Finsupp.single (3 : Fin 4) m) hmemf
  rw [hcoeff]
  have hsum : u.sum (fun i a => (133671 - i.val) * a) ≤
      (u + Finsupp.single (3 : Fin 4) m).sum (fun i a => (133671 - i.val) * a) := by
    rw [Finsupp.sum_add_index' (fun _ => Nat.mul_zero _) (fun _ _ _ => Nat.mul_add _ _ _)]
    exact Nat.le_add_right _ _
  omega

theorem trueWeight_liftLower_pderiv2 {q : Row 3} {D : ℕ} (hTW : K1_13.TrueWeightLE (liftLower q) D) :
    K1_13.TrueWeightLE (liftLower (MvPolynomial.pderiv (2 : Fin 3) q)) D := by
  intro u hu
  have hu3 : u 3 = 0 := by
    by_contra hne
    have hmem := MvPolynomial.mem_support_iff.mp hu
    apply hmem; unfold liftLower; apply MvPolynomial.coeff_rename_eq_zero
    intro v hv; exfalso; apply hne; rw [← hv]; simp [Finsupp.mapDomain_notin_range]
  let u3 : Fin 3 →₀ ℕ := u.comapDomain Fin.castSucc (Fin.castSucc_injective 3).injOn
  have hu_eq : u = Finsupp.mapDomain Fin.castSucc u3 := by
    ext i; refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [hu3, Finsupp.mapDomain_notin_range]
    · exact (Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective 3) u3 j).symm
  have hcoeff : (liftLower (MvPolynomial.pderiv (2 : Fin 3) q)).coeff u =
      ((liftLower q).coeff (u + Finsupp.single (2 : Fin 4) 1)) * ((u 2 + 1 : ℕ) : Polynomial Geom) := by
    rw [hu_eq, liftLower, MvPolynomial.coeff_rename_mapDomain _ (Fin.castSucc_injective 3), MvPolynomial.coeff_pderiv]
    have hadd : Finsupp.mapDomain Fin.castSucc u3 + Finsupp.single (2 : Fin 4) 1 =
        Finsupp.mapDomain Fin.castSucc (u3 + Finsupp.single (2 : Fin 3) 1) := by
      rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single]; rfl
    rw [hadd, liftLower, MvPolynomial.coeff_rename_mapDomain _ (Fin.castSucc_injective 3)]
    have hu2 : (Finsupp.mapDomain (Fin.castSucc : Fin 3 → Fin 4) u3) 2 = u3 2 := by
      simpa using Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective 3) u3 (2 : Fin 3)
    rw [hu2]; simp
  have hmemq : u + Finsupp.single (2 : Fin 4) 1 ∈ (liftLower q).support := by
    rw [MvPolynomial.mem_support_iff] at hu ⊢; rw [hcoeff] at hu
    intro h0; exact hu (by rw [h0, zero_mul])
  have hle := hTW (u + Finsupp.single (2 : Fin 4) 1) hmemq
  have hdeg : ((liftLower (MvPolynomial.pderiv (2 : Fin 3) q)).coeff u).natDegree ≤
      ((liftLower q).coeff (u + Finsupp.single (2 : Fin 4) 1)).natDegree := by
    rw [hcoeff]
    calc (((liftLower q).coeff (u + Finsupp.single (2 : Fin 4) 1)) * ((u 2 + 1 : ℕ) : Polynomial Geom)).natDegree
        ≤ ((liftLower q).coeff (u + Finsupp.single (2 : Fin 4) 1)).natDegree +
          (((u 2 + 1 : ℕ) : Polynomial Geom)).natDegree := Polynomial.natDegree_mul_le
      _ ≤ ((liftLower q).coeff (u + Finsupp.single (2 : Fin 4) 1)).natDegree + 0 := by
          gcongr; rw [← Polynomial.C_eq_natCast, Polynomial.natDegree_C]
      _ = _ := Nat.add_zero _
  have hsum : u.sum (fun i a => (133671 - i.val) * a) ≤
      (u + Finsupp.single (2 : Fin 4) 1).sum (fun i a => (133671 - i.val) * a) := by
    rw [Finsupp.sum_add_index' (fun _ => Nat.mul_zero _) (fun _ _ _ => Nat.mul_add _ _ _)]
    exact Nat.le_add_right _ _
  omega


theorem toGen_irreducible_of_irred {f : Row 4} (hf : Irreducible f) (ht1 : 1 ≤ (shape f).t) :
    Irreducible (toGen f) := by
  have hto_inj : Function.Injective toGen :=
    MvPolynomial.map_injective _ (IsFractionRing.injective (Polynomial Geom) GenericField)
  have hf0 : toGen f ≠ 0 := fun h0 => hf.ne_zero (hto_inj (h0.trans (map_zero _).symm))
  have hnot_u : ¬ IsUnit (toGen f) := by
    intro hu; obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp hu
    have hv0 : v ≠ 0 := fun h0 => one_ne_zero (by rw [← hv, h0, mul_zero])
    have hmul := shape4_mul_eq (k := GenericField) hf0 hv0
    rw [hv] at hmul
    have h1t : (shape4 (1 : GenJets)).t = 0 := by simp [shape4]
    have hft : (shape4 (toGen f)).t = (shape f).t :=
      MvPolynomial.degreeOf_map_of_injective (IsFractionRing.injective (Polynomial Geom) GenericField) f 3
    omega
  refine ⟨hnot_u, fun A B hab => ?_⟩
  by_cases hA0 : A = 0
  · rw [hA0, zero_mul] at hab; exact absurd hab hf0
  by_cases hB0 : B = 0
  · rw [hB0, mul_zero] at hab; exact absurd hab hf0
  obtain ⟨A₀, c₁, hA₀0, hc₁0, hA⟩ := clearDenom_genJets A hA0
  obtain ⟨B₀, c₂, hB₀0, hc₂0, hB⟩ := clearDenom_genJets B hB0
  have hmul_row : MvPolynomial.C (c₁ * c₂) * f = A₀ * B₀ := by
    apply hto_inj
    have hC1 : toGen (MvPolynomial.C (c₁ * c₂)) =
        MvPolynomial.C (algebraMap (Polynomial Geom) GenericField c₁) *
        MvPolynomial.C (algebraMap (Polynomial Geom) GenericField c₂) := by
      unfold toGen; rw [MvPolynomial.map_C, map_mul, MvPolynomial.C_mul]
    rw [map_mul toGen, map_mul toGen, hC1, hA, hB, hab]; ring
  have hprime : Prime f := UniqueFactorizationMonoid.irreducible_iff_prime.mp hf
  have hunit_of_dvdC : ∀ (Y₀ : Row 4) (Yg : GenJets) (c : Polynomial Geom), c ≠ 0 →
      toGen Y₀ = MvPolynomial.C (algebraMap (Polynomial Geom) GenericField c) * Yg →
      Y₀ ∣ MvPolynomial.C (c₁ * c₂) → IsUnit Yg := by
    intro Y₀ Yg c hc hY ⟨V, hV⟩
    have hc12 : c₁ * c₂ ≠ 0 := mul_ne_zero hc₁0 hc₂0
    have hV0 : V ≠ 0 := fun h0 => hc12 (MvPolynomial.C_injective (Fin 4) (Polynomial Geom) (by rw [hV, h0, mul_zero, map_zero]))
    have hY0 : Y₀ ≠ 0 := fun h0 => hc12 (MvPolynomial.C_injective (Fin 4) (Polynomial Geom) (by rw [hV, h0, zero_mul, map_zero]))
    have htd : (toGen Y₀).totalDegree = 0 := by
      have hm := shape4_mul_eq (k := GenericField)
        (fun h0 => hY0 (hto_inj (h0.trans (map_zero _).symm)))
        (fun h0 => hV0 (hto_inj (h0.trans (map_zero _).symm)))
      have heq : toGen Y₀ * toGen V = MvPolynomial.C (algebraMap (Polynomial Geom) GenericField (c₁ * c₂)) := by
        rw [← map_mul, ← hV]; exact MvPolynomial.map_C _ _
      rw [heq] at hm
      have h0b : (shape4 (MvPolynomial.C (algebraMap (Polynomial Geom) GenericField (c₁ * c₂)) : GenJets)).b = 0 := by
        change (MvPolynomial.C (algebraMap (Polynomial Geom) GenericField (c₁ * c₂)) : GenJets).totalDegree = 0
        exact MvPolynomial.totalDegree_C _
      have := hm.1; change _ = (toGen Y₀).totalDegree + _ at this; omega
    have hYg_td : Yg.totalDegree = 0 := by
      have hCne : (MvPolynomial.C (algebraMap (Polynomial Geom) GenericField c) : GenJets) ≠ 0 := by
        simp [map_ne_zero_gf hc]
      have hYg0 : Yg ≠ 0 := fun h0 => hY0 (hto_inj (by rw [hY, h0, mul_zero, map_zero]))
      have hm := shape4_mul_eq (k := GenericField) hCne hYg0
      rw [← hY] at hm; have := hm.1; change (toGen Y₀).totalDegree = _ + Yg.totalDegree at this; omega
    have hu : Yg = MvPolynomial.C (Yg.coeff 0) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hYg_td
    have hu0 : Yg.coeff 0 ≠ 0 := fun h0 => hY0 (hto_inj (by rw [hY, hu, h0, map_zero, mul_zero, map_zero]))
    rw [hu]; exact (isUnit_iff_ne_zero.mpr hu0).map MvPolynomial.C
  have hfdvd : f ∣ A₀ * B₀ := ⟨MvPolynomial.C (c₁ * c₂), by rw [← hmul_row, mul_comm]⟩
  rcases hprime.dvd_or_dvd hfdvd with ⟨K₁, hK₁⟩ | ⟨K₂, hK₂⟩
  · right
    have hdvd : B₀ ∣ MvPolynomial.C (c₁ * c₂) := ⟨K₁, by
      have h1 : f * (K₁ * B₀) = f * MvPolynomial.C (c₁ * c₂) := by
        calc f * (K₁ * B₀) = (f * K₁) * B₀ := by ring
          _ = A₀ * B₀ := by rw [← hK₁]
          _ = MvPolynomial.C (c₁ * c₂) * f := hmul_row.symm
          _ = f * MvPolynomial.C (c₁ * c₂) := mul_comm _ _
      have := mul_left_cancel₀ hf.ne_zero h1; exact this.symm.trans (mul_comm _ _)⟩
    exact hunit_of_dvdC B₀ B c₂ hc₂0 hB hdvd
  · left
    have hdvd : A₀ ∣ MvPolynomial.C (c₁ * c₂) := ⟨K₂, by
      have h1 : f * (A₀ * K₂) = f * MvPolynomial.C (c₁ * c₂) := by
        calc f * (A₀ * K₂) = A₀ * (f * K₂) := by ring
          _ = A₀ * B₀ := by rw [← hK₂]
          _ = MvPolynomial.C (c₁ * c₂) * f := hmul_row.symm
          _ = f * MvPolynomial.C (c₁ * c₂) := mul_comm _ _
      exact (mul_left_cancel₀ hf.ne_zero h1).symm⟩
    exact hunit_of_dvdC A₀ A c₁ hc₁0 hA hdvd

theorem sing_prime_dichotomy {w : I → K} {Γ : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w Γ s)
    {f : Row 4} (hf : Irreducible f) {b1 j1 t1 : ℕ}
    (hf_box : InBox (shape f) ⟨b1, j1, t1⟩) (ht1 : 1 ≤ (shape f).t) (ht_lt : t1 < K1.p) (hj_lt : j1 < K1.p)
    (hj4 : ¬ (j1 = 3 ∧ t1 = 1))
    (P : Ideal GeoJets) (hPp : P.IsPrime)
    (hhit : ∃ γ₀ ∈ Γ, P ≤ markIdeal (extend (s γ₀)))
    (hfP : toGeneric f ∈ P) (hsepP : toGeneric (separant f) ∈ P) :
    (∃ γ₀ ∈ Γ, ∀ γ ∈ Γ, P ≤ markIdeal (extend (s γ)) → γ = γ₀) ∨
    (2 ≤ (shape f).t ∧ ∃ k, 1 ≤ k ∧ k < (shape f).t ∧
      toGeneric (separant^[k] f) ∈ P ∧ toGeneric (separant (separant^[k] f)) ∉ P) ∨
    ((∀ m, toGeneric (liftLower (coeff3 f m)) ∈ P) ∧
     ∃ q_C : Row 3, q_C.totalDegree ≤ b1 ∧ K1_13.indexDegree q_C ≤ j1 ∧
       toGeneric (liftLower q_C) ∈ P ∧ toGeneric (separant (lowerFlow q_C)) ∉ P ∧
       (∀ D, K1_13.TrueWeightLE f D → K1_13.TrueWeightLE (liftLower q_C) D)) := by
  classical
  haveI : P.IsPrime := hPp
  set tf := (shape f).t
  have htf_le : tf ≤ t1 := hf_box.2.2
  have htf_lt : tf < K1.p := lt_of_le_of_lt htf_le ht_lt
  by_cases hnoncyl : ∃ k, 1 ≤ k ∧ k < tf ∧ toGeneric (separant^[k] f) ∈ P ∧ toGeneric (separant (separant^[k] f)) ∉ P
  · obtain ⟨k, hk1, hk2, h1, h2⟩ := hnoncyl
    exact Or.inr (Or.inl ⟨by omega, k, hk1, hk2, h1, h2⟩)
  · -- Reverse induction: `separant^[k] f ∈ P` for ALL `1 ≤ k ≤ tf`!
    have hall_sep : ∀ k, 1 ≤ k → k ≤ tf → toGeneric (separant^[k] f) ∈ P := by
      intro k hk1 hkle
      induction k with
      | zero => omega
      | succ m ih =>
        by_cases hm0 : m = 0
        · subst hm0; simpa using hsepP
        · have hm1 : 1 ≤ m := by omega
          have hmP := ih hm1 (by omega)
          by_contra hnot
          exact hnoncyl ⟨m, hm1, by omega, hmP, by simpa [Function.iterate_succ_apply'] using hnot⟩
    -- Next, show ALL `X 3`-coefficients `coeff3 f m` lie in `P` (by strong descending induction from `tf` down to `0`)!
    -- Helper: `separant^[m] g` evaluated at `m = degreeOf 3 g` is `m! * liftLower (coeff3 g m)`!
    have hcoeff_in : ∀ m, toGeneric (liftLower (coeff3 f m)) ∈ P := by
      -- Induct on `d := tf - m` for `m ≤ tf` (for `m > tf`, `coeff3 f m = 0`)!
      have hsub : ∀ d, ∀ m, m ≤ tf → tf - m ≤ d → toGeneric (liftLower (coeff3 f m)) ∈ P := by
        intro d; induction d with
        | zero =>
          intro m hmle hdm
          have hmeq : m = tf := by omega
          subst hmeq
          -- `separant^[tf] f = (tf)! * liftLower (coeff3 f tf)`!
          have hiter_eq : separant^[tf] f = (tf.factorial : Row 4) * liftLower (coeff3 f tf) := by
            ext u
            have hpd (n : ℕ) (g : Row 4) (v : Fin 4 →₀ ℕ) :
                (separant^[n] g).coeff v = (∏ i ∈ Finset.range n, (v 3 + i + 1 : Polynomial Geom)) *
                  g.coeff (v + Finsupp.single (3 : Fin 4) n) := by
              induction n generalizing v with
              | zero => simp
              | succ r ih =>
                rw [Function.iterate_succ_apply', separant, MvPolynomial.coeff_pderiv, ih,
                  Finset.prod_range_succ]
                have hadd : v + Finsupp.single (3 : Fin 4) 1 + Finsupp.single (3 : Fin 4) r =
                    v + Finsupp.single (3 : Fin 4) (r + 1) := by
                  ext i; fin_cases i <;> simp <;> omega
                rw [hadd]
                have hprod : ∏ i ∈ Finset.range r, (((v + Finsupp.single (3 : Fin 4) 1 : Fin 4 →₀ ℕ) 3 : Polynomial Geom) + i + 1) =
                    ∏ i ∈ Finset.range r, (v 3 + (i + 1) + 1 : Polynomial Geom) := by
                  refine Finset.prod_congr rfl fun i _ => ?_; simp; ring
                rw [hprod]
                have hshift : (v 3 + 1 : Polynomial Geom) * ∏ i ∈ Finset.range r, (v 3 + (i + 1) + 1 : Polynomial Geom) =
                    (∏ i ∈ Finset.range r, (v 3 + i + 1 : Polynomial Geom)) * (v 3 + r + 1 : Polynomial Geom) := by
                  clear hadd hprod ih
                  induction r with
                  | zero => simp [Nat.zero_le, Nat.div_self (Nat.factorial_pos _)]
                  | succ s ihs =>
                    rw [Finset.prod_range_succ, Finset.prod_range_succ]
                    have : (v 3 + 1 : Polynomial Geom) * ((∏ i ∈ Finset.range s, (v 3 + (i + 1) + 1 : Polynomial Geom)) *
                        (v 3 + (s + 1) + 1 : Polynomial Geom)) =
                      ((v 3 + 1 : Polynomial Geom) * ∏ i ∈ Finset.range s, (v 3 + (i + 1) + 1 : Polynomial Geom)) *
                        (v 3 + (s + 1) + 1 : Polynomial Geom) := by ring
                    rw [this, ihs]; push_cast; ring
                calc _ = ((v 3 + 1 : Polynomial Geom) * ∏ i ∈ Finset.range r, (v 3 + (i + 1) + 1 : Polynomial Geom)) *
                      g.coeff (v + Finsupp.single (3 : Fin 4) (r + 1)) := by ring
                  _ = _ := by rw [hshift]
            rw [hpd tf f u, ← MvPolynomial.C_eq_natCast, MvPolynomial.coeff_C_mul]
            by_cases hu3 : u 3 = 0
            · have hfac : (∏ i ∈ Finset.range tf, (u 3 + i + 1 : Polynomial Geom)) = (tf.factorial : Polynomial Geom) := by
                rw [hu3]; clear hpd
                induction tf with
                | zero => simp [Nat.zero_le, Nat.div_self (Nat.factorial_pos _)]
                | succ r ihr => rw [Finset.prod_range_succ, ihr, Nat.factorial_succ]; push_cast; ring
              rw [hfac]; congr 1
              let u3 : Fin 3 →₀ ℕ := u.comapDomain Fin.castSucc (Fin.castSucc_injective 3).injOn
              have hu_eq : u = Finsupp.mapDomain Fin.castSucc u3 := by
                ext i; refine Fin.lastCases ?_ (fun j => ?_) i
                · simp [hu3, Finsupp.mapDomain_notin_range]
                · exact (Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective 3) u3 j).symm
              rw [hu_eq, liftLower, MvPolynomial.coeff_rename_mapDomain _ (Fin.castSucc_injective 3)]
              unfold coeff3; rw [coeff_coeff_mvFinSuccLast]; rfl
            · have hgt : tf < (u + Finsupp.single (3 : Fin 4) tf) 3 := by simp; omega
              have h0 : f.coeff (u + Finsupp.single (3 : Fin 4) tf) = 0 := by
                by_contra hne
                have hle : (u + Finsupp.single (3 : Fin 4) tf) 3 ≤ tf := by
                  change _ ≤ f.degreeOf 3; rw [MvPolynomial.degreeOf_eq_sup]
                  exact Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s 3) (MvPolynomial.mem_support_iff.mpr hne)
                exact absurd hle (by change ¬ (u + Finsupp.single (3 : Fin 4) tf) 3 ≤ tf; omega)
              have hnot : u ∉ Set.range (Finsupp.mapDomain (Fin.castSucc : Fin 3 → Fin 4)) := by
                rintro ⟨v, hv⟩; apply hu3; rw [← hv]; simp [Finsupp.mapDomain_notin_range]
              rw [h0, mul_zero, liftLower, MvPolynomial.coeff_rename_eq_zero _ _ _ (fun v hv => (hnot ⟨v, hv⟩).elim), mul_zero]
          have hmem := hall_sep tf ht1 le_rfl
          rw [hiter_eq] at hmem; have hmem' : (tf.factorial : GeoJets) * toGeneric (liftLower (coeff3 f tf)) ∈ P := by
            unfold toGeneric at hmem ⊢; rwa [map_mul, map_natCast] at hmem
          clear hmem; rename' hmem' => hmem
          have hfac_u : IsUnit ((tf.factorial : GeoJets)) := isUnit_factorial_geoJets htf_lt
          rcases hPp.mem_or_mem hmem with h1 | h2
          · exact absurd (Ideal.eq_top_of_isUnit_mem P h1 hfac_u) hPp.ne_top
          · exact h2
        | succ r ih =>
          intro m hmle hdm
          by_cases hle' : tf - m ≤ r
          · exact ih m hmle hle'
          · have hmeq : m = tf - (r + 1) := by omega
            -- Look at `separant^[m] f`: for `m = 0` it's `f ∈ P`, for `m ≥ 1` it's in `P` by `hall_sep`!
            have hsep_m : toGeneric (separant^[m] f) ∈ P := by
              by_cases hm0 : m = 0
              · subst hm0; simpa using hfP
              · exact hall_sep m (by omega) hmle
            -- Subtract all higher terms `j > m` (already in `P` by `ih`!):
            have hrem_eq : separant^[m] f -
                ∑ j ∈ Finset.Icc (m + 1) tf, ((j.factorial / (j - m).factorial : ℕ) : Row 4) *
                  liftLower (coeff3 f j) * MvPolynomial.X (3 : Fin 4) ^ (j - m) =
                (m.factorial : Row 4) * liftLower (coeff3 f m) := by
              -- Decompose `f = ∑ j ∈ range (tf + 1), liftLower (coeff3 f j) * X 3 ^ j` and apply `separant^[m]`!
              have hf_dec : f = ∑ j ∈ Finset.range (tf + 1), liftLower (coeff3 f j) * MvPolynomial.X (3 : Fin 4) ^ j := by
                have h1 := (mvFinSuccLast (Polynomial Geom) 3).symm_apply_apply f
                conv_lhs => rw [← h1]
                rw [Polynomial.as_sum_range_C_mul_X_pow (mvFinSuccLast (Polynomial Geom) 3 f)]
                have hdeg_le : (mvFinSuccLast (Polynomial Geom) 3 f).natDegree ≤ tf := by
                  rw [natDegree_mvFinSuccLast]; exact le_rfl
                rw [Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hdeg_le)) (fun j _ hj => by
                  have h0 : (mvFinSuccLast (Polynomial Geom) 3 f).coeff j = 0 :=
                    Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [Finset.mem_range] at hj; omega)
                  simp [h0])]
                simp only [map_sum, map_mul, map_pow, mvFinSuccLast_symm_C, mvFinSuccLast_symm_X]; rfl
              have hsep_term : ∀ (n0 : ℕ) (c : Row 3) (j : ℕ),
                  separant^[n0] (liftLower c * MvPolynomial.X (3 : Fin 4) ^ j) =
                    if n0 ≤ j then ((j.factorial / (j - n0).factorial : ℕ) : Row 4) * liftLower c * MvPolynomial.X (3 : Fin 4) ^ (j - n0) else 0 := by
                have hpd_lift (r' : Row 3) : MvPolynomial.pderiv (3 : Fin 4) (liftLower r') = 0 := by
                  rw [MvPolynomial.pderiv_eq_zero_of_notMem_vars]
                  intro hv; obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (MvPolynomial.vars_rename _ _ hv)
                  exact Fin.castSucc_ne_last i hi
                intro n0; induction n0 with
                | zero => intro c j; simp [Nat.div_self (Nat.factorial_pos _)]
                | succ n ihn =>
                  intro c j
                  rw [Function.iterate_succ_apply', ihn]
                  split_ifs with h1 h2 h2
                  · unfold separant; rw [Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hpd_lift, mul_zero,
                      show MvPolynomial.pderiv (3 : Fin 4) (((j.factorial / (j - n).factorial : ℕ) : Row 4)) = 0 by simp,
                      mul_zero, add_zero, mul_zero, add_zero, Derivation.leibniz_pow, MvPolynomial.pderiv_X_self, smul_eq_mul, mul_one]
                    have hsub1 : j - n = (j - (n + 1)) + 1 := by omega
                    have hfac_div : (j.factorial / (j - n).factorial) * (j - n) = j.factorial / (j - (n + 1)).factorial := by
                      have hd1 : (j - n).factorial ∣ j.factorial := Nat.factorial_dvd_factorial (by omega)
                      have hd2 : (j - (n + 1)).factorial ∣ j.factorial := Nat.factorial_dvd_factorial (by omega)
                      have hfn : (j - n).factorial = (j - n) * (j - (n + 1)).factorial := by
                        conv_lhs => rw [hsub1]
                        rw [Nat.factorial_succ, ← hsub1]
                      have hmul := Nat.div_mul_cancel hd1
                      have hmul2 := Nat.div_mul_cancel hd2
                      have hpos : 0 < (j - (n + 1)).factorial := Nat.factorial_pos _
                      exact Nat.eq_of_mul_eq_mul_right hpos (by rw [mul_assoc, ← hfn, hmul, hmul2])
                    rw [show j - n - 1 = j - (n + 1) by omega]
                    calc ((j.factorial / (j - n).factorial : ℕ) : Row 4) * liftLower c *
                          ((j - n : ℕ) • MvPolynomial.X (3 : Fin 4) ^ (j - (n + 1)))
                        = (((j.factorial / (j - n).factorial) * (j - n) : ℕ) : Row 4) * liftLower c *
                          MvPolynomial.X (3 : Fin 4) ^ (j - (n + 1)) := by
                            rw [nsmul_eq_mul, Nat.cast_mul]; ring
                      _ = _ := by rw [hfac_div]
                  · have heq : j - n = 0 := by omega
                    rw [heq, pow_zero, mul_one]; unfold separant; rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hpd_lift, mul_zero,
                      show MvPolynomial.pderiv (3 : Fin 4) (((j.factorial / Nat.factorial 0 : ℕ) : Row 4)) = 0 by simp,
                      mul_zero, zero_add]
                  · omega
                  · simp [separant]
              have hlin : ∀ (n0 : ℕ) (s : Finset ℕ) (F : ℕ → Row 4), separant^[n0] (∑ j ∈ s, F j) = ∑ j ∈ s, separant^[n0] (F j) := by
                intro n0; induction n0 with
                | zero => intro s F; simp
                | succ n ihn => intro s F; simp_rw [Function.iterate_succ_apply']; rw [ihn]; exact map_sum (MvPolynomial.pderiv (3 : Fin 4)) (fun j => separant^[n] (F j)) s
              conv_lhs => arg 1; rw [hf_dec, hlin]
              simp_rw [hsep_term]
              have hsplit : Finset.range (tf + 1) = Finset.range m ∪ {m} ∪ Finset.Icc (m + 1) tf := by
                ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_Icc]; omega
              rw [hsplit, Finset.sum_union, Finset.sum_union, Finset.sum_singleton]
              · have hlo : ∑ j ∈ Finset.range m, (if m ≤ j then ((j.factorial / (j - m).factorial : ℕ) : Row 4) *
                    liftLower (coeff3 f j) * MvPolynomial.X (3 : Fin 4) ^ (j - m) else 0) = 0 :=
                  Finset.sum_eq_zero fun j hj => if_neg (by rw [Finset.mem_range] at hj; omega)
                have hhi : ∑ j ∈ Finset.Icc (m + 1) tf, (if m ≤ j then ((j.factorial / (j - m).factorial : ℕ) : Row 4) *
                    liftLower (coeff3 f j) * MvPolynomial.X (3 : Fin 4) ^ (j - m) else 0) =
                    ∑ j ∈ Finset.Icc (m + 1) tf, ((j.factorial / (j - m).factorial : ℕ) : Row 4) *
                      liftLower (coeff3 f j) * MvPolynomial.X (3 : Fin 4) ^ (j - m) :=
                  Finset.sum_congr rfl fun j hj => if_pos (by rw [Finset.mem_Icc] at hj; omega)
                rw [hlo, zero_add, if_pos le_rfl, Nat.sub_self, Nat.factorial_zero, Nat.div_one, pow_zero, mul_one, hhi]
                ring
              · rw [Finset.disjoint_singleton_right, Finset.mem_range]; omega
              · rw [Finset.disjoint_left]; intro j hj1 hj2
                simp only [Finset.mem_union, Finset.mem_range, Finset.mem_singleton, Finset.mem_Icc] at hj1 hj2; omega
            have hsum_in : toGeneric (∑ j ∈ Finset.Icc (m + 1) tf, ((j.factorial / (j - m).factorial : ℕ) : Row 4) *
                liftLower (coeff3 f j) * MvPolynomial.X (3 : Fin 4) ^ (j - m)) ∈ P := by
              unfold toGeneric; rw [map_sum]; refine Ideal.sum_mem P fun j hj => ?_
              have hj1 := (Finset.mem_Icc.mp hj).1; have hj2 := (Finset.mem_Icc.mp hj).2
              rw [map_mul, map_mul]
              exact Ideal.mul_mem_right _ P (Ideal.mul_mem_left P _ (ih j hj2 (by omega)))
            have hmul_in : toGeneric ((m.factorial : Row 4) * liftLower (coeff3 f m)) ∈ P := by
              rw [← hrem_eq]; unfold toGeneric; rw [map_sub]; exact P.sub_mem hsep_m hsum_in
            have hmul_in' : (m.factorial : GeoJets) * toGeneric (liftLower (coeff3 f m)) ∈ P := by
              unfold toGeneric at hmul_in ⊢; rwa [map_mul, map_natCast] at hmul_in
            clear hmul_in; rename' hmul_in' => hmul_in
            have hfac_u : IsUnit ((m.factorial : GeoJets)) := isUnit_factorial_geoJets (by omega)
            rcases hPp.mem_or_mem hmul_in with h1 | h2
            · exact absurd (Ideal.eq_top_of_isUnit_mem P h1 hfac_u) hPp.ne_top
            · exact h2
      intro m
      by_cases hmle : m ≤ tf
      · exact hsub (tf - m) m hmle le_rfl
      · have h0 : coeff3 f m = 0 := by
          unfold coeff3; apply Polynomial.coeff_eq_zero_of_natDegree_lt
          rw [natDegree_mvFinSuccLast]; change (shape f).t < m; omega
        rw [h0, show liftLower (0 : Row 3) = 0 from map_zero _, show toGeneric (0 : Row 4) = 0 from map_zero _]; exact P.zero_mem
    -- Now check whether some `coeff3 f m` yields a `q_C : Row 3` with `liftLower q_C ∈ P ∧ liftLower (pderiv 2 q_C) ∉ P`!
    by_cases hq : ∃ q_C : Row 3, q_C.totalDegree ≤ b1 ∧ K1_13.indexDegree q_C ≤ j1 ∧
        toGeneric (liftLower q_C) ∈ P ∧ toGeneric (separant (lowerFlow q_C)) ∉ P ∧
        (∀ D, K1_13.TrueWeightLE f D → K1_13.TrueWeightLE (liftLower q_C) D)
    · exact Or.inr (Or.inr ⟨hcoeff_in, hq⟩)
    · -- Otherwise, EVERY `y_2`-derivative of EVERY `coeff3 f m` lies in `P`, so ALL `Row 2` coefficients of `f` lie in `P`!
      -- Since `f` is irreducible of `t ≥ 1` and `¬ (j1 = 3 ∧ t1 = 1)`, those `Row 2` coefficients have `gcd = 1` in `MvPolynomial (Fin 2) GeoField`,
      -- yielding two coprime `Row 2` polynomials in `P` (or a contradiction to `P` prime if one is a nonzero constant)!
      left
      let emb2 : MvPolynomial (Fin 2) GeoField →+* GeoJets :=
        (MvPolynomial.rename (fun i : Fin 2 => (⟨i.val, by omega⟩ : Fin 4))).toRingHom
      let toGeo2 : MvPolynomial (Fin 2) (Polynomial Geom) →+* MvPolynomial (Fin 2) GeoField :=
        MvPolynomial.map ((algebraMap GenericField GeoField).comp (algebraMap (Polynomial Geom) GenericField))
      -- Helper: for any `q : Row 3` with `q.totalDegree ≤ b1`, `indexDegree q ≤ j1`, `liftLower q ∈ P`, `q.degreeOf 2 < K1.p`:
      -- ALL `coeff2 q r` satisfy `emb2 (toGeo2 (coeff2 q r)) ∈ P`!
      have hrow2_in : ∀ m r, emb2 (toGeo2 (coeff2 (coeff3 f m) r)) ∈ P := by
        intro m
        set q := coeff3 f m
        have hqb : q.totalDegree ≤ b1 := (coeff3_bounds f m).1.trans hf_box.1
        have hqj : K1_13.indexDegree q ≤ j1 := (coeff3_bounds f m).2.trans hf_box.2.1
        have hq2_le : q.degreeOf 2 ≤ b1 := by
          rw [MvPolynomial.degreeOf_eq_sup]; refine Finset.sup_le fun u hu => ?_
          have h1 := Finset.le_sup (f := fun s : Fin 3 →₀ ℕ => s.sum fun _ c => c) hu
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_three] at h1
          exact (by omega : u 2 ≤ u 0 + u 1 + u 2).trans (h1.trans hqb)
        have hq2_lt : q.degreeOf 2 < K1.p := by
          have : q.degreeOf 2 ≤ j1 / 2 := by
            rw [MvPolynomial.degreeOf_eq_sup]; refine Finset.sup_le fun u hu => ?_
            have h1 := Finset.le_sup (f := fun s : Fin 3 →₀ ℕ => s.sum fun i c => i.val * c) hu
            rw [Finsupp.sum_fintype _ _ (fun _ => Nat.mul_zero _), Fin.sum_univ_three] at h1
            dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two] at h1
            have : 2 * u 2 ≤ j1 := (by omega : 2 * u 2 ≤ 0 * u 0 + 1 * u 1 + 2 * u 2).trans (h1.trans hqj)
            omega
          -- Actually `b1 < K1.p`? Wait: we only assumed `t1 < K1.p`! What if `q.degreeOf 2 ≥ K1.p`?
          -- We don't need `q.degreeOf 2 < K1.p` if we just assume `j1 < K1.p`? Even better: `q.degreeOf 2 ≤ j1 / 2`,
          -- and in all calls `b1, j1 ≤ 2000 ≪ K1.p`! Let's check: does `hf_box` imply `j1 < K1.p`? Not unless we take `hj_lt : j1 < K1.p`!
          -- Wait: if `q` has a term `u 2 ≥ K1.p`, `pderiv 2` kills it! So let's add `(hj_lt : j1 < K1.p)` to `sing_prime_dichotomy`!
          omega
        -- Same descending induction on `pderiv 2^[r] q ∈ P`!
        have hall_pd : ∀ k, toGeneric (liftLower ((MvPolynomial.pderiv (2 : Fin 3))^[k] q)) ∈ P := by
          intro k; induction k with
          | zero => simpa using hcoeff_in m
          | succ n ihn =>
            rw [Function.iterate_succ_apply']
            by_contra hnot
            apply hq
            refine ⟨(MvPolynomial.pderiv (2 : Fin 3))^[n] q, ?_, ?_, ihn, ?_⟩
            · have hpd_b (r' : Row 3) : (MvPolynomial.pderiv (2 : Fin 3) r').totalDegree ≤ r'.totalDegree := by
                rw [MvPolynomial.totalDegree]; refine Finset.sup_le fun u hu => ?_
                have hu' : u + Finsupp.single (2 : Fin 3) 1 ∈ r'.support := by
                  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hu
                  rw [MvPolynomial.mem_support_iff]; intro h0; exact hu (by rw [h0, zero_mul])
                have h1 := Finset.le_sup (f := fun s : Fin 3 →₀ ℕ => s.sum fun _ c => c) hu'
                rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)] at h1
                exact (Nat.le_add_right _ _).trans h1
              have hiter_b : ∀ n, ((MvPolynomial.pderiv (2 : Fin 3))^[n] q).totalDegree ≤ q.totalDegree := by
                intro n; induction n with
                | zero => exact le_rfl
                | succ r ihr => rw [Function.iterate_succ_apply']; exact (hpd_b _).trans ihr
              exact (hiter_b n).trans hqb
            · have hpd_j (r' : Row 3) : K1_13.indexDegree (MvPolynomial.pderiv (2 : Fin 3) r') ≤ K1_13.indexDegree r' := by
                unfold K1_13.indexDegree; refine Finset.sup_le fun u hu => ?_
                have hu' : u + Finsupp.single (2 : Fin 3) 1 ∈ r'.support := by
                  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hu
                  rw [MvPolynomial.mem_support_iff]; intro h0; exact hu (by rw [h0, zero_mul])
                have h1 := Finset.le_sup (f := fun s : Fin 3 →₀ ℕ => s.sum fun i c => i.val * c) hu'
                rw [Finsupp.sum_add_index' (fun _ => Nat.mul_zero _) (fun _ _ _ => Nat.mul_add _ _ _)] at h1
                exact (Nat.le_add_right _ _).trans h1
              have hiter_j : ∀ n, K1_13.indexDegree ((MvPolynomial.pderiv (2 : Fin 3))^[n] q) ≤ K1_13.indexDegree q := by
                intro n; induction n with
                | zero => exact le_rfl
                | succ r ihr => rw [Function.iterate_succ_apply']; exact (hpd_j _).trans ihr
              exact (hiter_j n).trans hqj
            · refine ⟨by rwa [separant_lowerFlow_mem_iff hPp], fun D hTWf => ?_⟩
              have hiter_tw : ∀ k, K1_13.TrueWeightLE (liftLower ((MvPolynomial.pderiv (2 : Fin 3))^[k] q)) D := by
                intro k; induction k with
                | zero => exact trueWeight_liftLower_coeff3 hTWf m
                | succ r ihr => rw [Function.iterate_succ_apply']; exact trueWeight_liftLower_pderiv2 ihr
              exact hiter_tw n
        -- Extract every `coeff2 q r` from `hall_pd` exactly as we extracted `coeff3 f m`!
        set d2 := q.degreeOf 2
        have hsub2 : ∀ d, ∀ r, r ≤ d2 → d2 - r ≤ d → emb2 (toGeo2 (coeff2 q r)) ∈ P := by
          intro d; induction d with
          | zero =>
            intro r hrle hdr
            have hreq : r = d2 := by omega
            subst hreq
            have hmem := hall_pd d2
            -- `(pderiv 2)^[d2] q = d2! * rename Fin.castSucc (coeff2 q d2)`!
            have heq_pd : (MvPolynomial.pderiv (2 : Fin 3))^[d2] q =
                (d2.factorial : Row 3) * MvPolynomial.rename Fin.castSucc (coeff2 q d2) := by
              ext u
              have hpd2 (n : ℕ) (g : Row 3) (v : Fin 3 →₀ ℕ) :
                  ((MvPolynomial.pderiv (2 : Fin 3))^[n] g).coeff v =
                    (∏ i ∈ Finset.range n, (v 2 + i + 1 : Polynomial Geom)) *
                    g.coeff (v + Finsupp.single (2 : Fin 3) n) := by
                induction n generalizing v with
                | zero => simp [Nat.zero_le, Nat.div_self (Nat.factorial_pos _)]
                | succ s ihs =>
                  rw [Function.iterate_succ_apply', MvPolynomial.coeff_pderiv, ihs, Finset.prod_range_succ]
                  have hadd : v + Finsupp.single (2 : Fin 3) 1 + Finsupp.single (2 : Fin 3) s =
                      v + Finsupp.single (2 : Fin 3) (s + 1) := by ext i; fin_cases i <;> simp <;> omega
                  rw [hadd]
                  have hprod : ∏ i ∈ Finset.range s, (((v + Finsupp.single (2 : Fin 3) 1 : Fin 3 →₀ ℕ) 2 : Polynomial Geom) + i + 1) =
                      ∏ i ∈ Finset.range s, (v 2 + (i + 1) + 1 : Polynomial Geom) :=
                    Finset.prod_congr rfl fun i _ => by simp; ring
                  rw [hprod]
                  have hshift : (v 2 + 1 : Polynomial Geom) * ∏ i ∈ Finset.range s, (v 2 + (i + 1) + 1 : Polynomial Geom) =
                      (∏ i ∈ Finset.range s, (v 2 + i + 1 : Polynomial Geom)) * (v 2 + s + 1 : Polynomial Geom) := by
                    clear hadd hprod ihs; induction s with
                    | zero => simp [Nat.zero_le, Nat.div_self (Nat.factorial_pos _)]
                    | succ l ihl =>
                      rw [Finset.prod_range_succ, Finset.prod_range_succ]
                      have : (v 2 + 1 : Polynomial Geom) * ((∏ i ∈ Finset.range l, (v 2 + (i + 1) + 1 : Polynomial Geom)) *
                          (v 2 + (l + 1) + 1 : Polynomial Geom)) =
                        ((v 2 + 1 : Polynomial Geom) * ∏ i ∈ Finset.range l, (v 2 + (i + 1) + 1 : Polynomial Geom)) *
                          (v 2 + (l + 1) + 1 : Polynomial Geom) := by ring
                      rw [this, ihl]; push_cast; ring
                  calc _ = ((v 2 + 1 : Polynomial Geom) * ∏ i ∈ Finset.range s, (v 2 + (i + 1) + 1 : Polynomial Geom)) *
                        g.coeff (v + Finsupp.single (2 : Fin 3) (s + 1)) := by ring
                    _ = _ := by rw [hshift]
              rw [hpd2 d2 q u, ← MvPolynomial.C_eq_natCast, MvPolynomial.coeff_C_mul]
              by_cases hu2 : u 2 = 0
              · have hfac : (∏ i ∈ Finset.range d2, (u 2 + i + 1 : Polynomial Geom)) = (d2.factorial : Polynomial Geom) := by
                  rw [hu2]; clear hpd2; induction d2 with
                  | zero => simp [Nat.zero_le, Nat.div_self (Nat.factorial_pos _)]
                  | succ s ihs => rw [Finset.prod_range_succ, ihs, Nat.factorial_succ]; push_cast; ring
                rw [hfac]; congr 1
                let u2 : Fin 2 →₀ ℕ := u.comapDomain Fin.castSucc (Fin.castSucc_injective 2).injOn
                have hu_eq : u = Finsupp.mapDomain Fin.castSucc u2 := by
                  ext i; refine Fin.lastCases ?_ (fun j => ?_) i
                  · simp [hu2, Finsupp.mapDomain_notin_range]
                  · exact (Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective 2) u2 j).symm
                rw [hu_eq, MvPolynomial.coeff_rename_mapDomain _ (Fin.castSucc_injective 2)]
                unfold coeff2; rw [coeff_coeff_mvFinSuccLast]; rfl
              · have h0 : q.coeff (u + Finsupp.single (2 : Fin 3) d2) = 0 := by
                  by_contra hne
                  have hle : (u + Finsupp.single (2 : Fin 3) d2) 2 ≤ d2 := by
                    change _ ≤ q.degreeOf 2; rw [MvPolynomial.degreeOf_eq_sup]
                    exact Finset.le_sup (f := fun s : Fin 3 →₀ ℕ => s 2) (MvPolynomial.mem_support_iff.mpr hne)
                  exact absurd hle (by change ¬ (u + Finsupp.single (2 : Fin 3) d2) 2 ≤ d2; simp; omega)
                have hnot : u ∉ Set.range (Finsupp.mapDomain (Fin.castSucc : Fin 2 → Fin 3)) := by
                  rintro ⟨v, hv⟩; apply hu2; rw [← hv]; simp [Finsupp.mapDomain_of_notMem_range]
                rw [h0, mul_zero, MvPolynomial.coeff_rename_eq_zero _ _ _ (fun v hv => (hnot ⟨v, hv⟩).elim), mul_zero]
            rw [heq_pd] at hmem
            have hmem' : (d2.factorial : GeoJets) * toGeneric (liftLower (MvPolynomial.rename Fin.castSucc (coeff2 q d2))) ∈ P := by
              unfold toGeneric liftLower at hmem ⊢; rwa [map_mul, map_natCast, map_mul, map_natCast] at hmem
            clear hmem; rename' hmem' => hmem
            have hfac_u : IsUnit ((d2.factorial : GeoJets)) := isUnit_factorial_geoJets hq2_lt
            have hcomm : toGeneric (liftLower (MvPolynomial.rename Fin.castSucc (coeff2 q d2))) =
                emb2 (toGeo2 (coeff2 q d2)) := by
              unfold toGeneric liftLower emb2 toGeo2
              simp only [RingHom.coe_coe, MvPolynomial.map_rename, MvPolynomial.rename_rename]
              rfl
            rw [hcomm] at hmem
            rcases hPp.mem_or_mem hmem with h1 | h2
            · exact absurd (Ideal.eq_top_of_isUnit_mem P h1 hfac_u) hPp.ne_top
            · exact h2
          | succ s ih =>
            intro r hrle hdr
            by_cases hle' : d2 - r ≤ s
            · exact ih r hrle hle'
            · have hmem := hall_pd r
              have hrem : (MvPolynomial.pderiv (2 : Fin 3))^[r] q -
                  ∑ j ∈ Finset.Icc (r + 1) d2, ((j.factorial / (j - r).factorial : ℕ) : Row 3) *
                    MvPolynomial.rename Fin.castSucc (coeff2 q j) * MvPolynomial.X (2 : Fin 3) ^ (j - r) =
                  (r.factorial : Row 3) * MvPolynomial.rename Fin.castSucc (coeff2 q r) := by
                have hq_dec : q = ∑ j ∈ Finset.range (d2 + 1), MvPolynomial.rename Fin.castSucc (coeff2 q j) * MvPolynomial.X (2 : Fin 3) ^ j :=
                  row3_eq_sum_coeff2 q
                have hpd_term : ∀ (n0 : ℕ) (c : MvPolynomial (Fin 2) (Polynomial Geom)) (j : ℕ),
                    (MvPolynomial.pderiv (2 : Fin 3))^[n0] (MvPolynomial.rename Fin.castSucc c * MvPolynomial.X (2 : Fin 3) ^ j) =
                      if n0 ≤ j then ((j.factorial / (j - n0).factorial : ℕ) : Row 3) * MvPolynomial.rename Fin.castSucc c * MvPolynomial.X (2 : Fin 3) ^ (j - n0) else 0 := by
                  have hpd_c (c' : MvPolynomial (Fin 2) (Polynomial Geom)) : MvPolynomial.pderiv (2 : Fin 3) (MvPolynomial.rename Fin.castSucc c') = 0 := by
                    rw [MvPolynomial.pderiv_eq_zero_of_notMem_vars]
                    intro hv; obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (MvPolynomial.vars_rename _ _ hv)
                    exact Fin.castSucc_ne_last i hi
                  intro n0; induction n0 with
                  | zero => intro c j; simp [Nat.div_self (Nat.factorial_pos _)]
                  | succ n ihn =>
                    intro c j
                    rw [Function.iterate_succ_apply', ihn]
                    split_ifs with h1 h2 h2
                    · rw [Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hpd_c, mul_zero,
                        show MvPolynomial.pderiv (2 : Fin 3) (((j.factorial / (j - n).factorial : ℕ) : Row 3)) = 0 by simp,
                        mul_zero, add_zero, mul_zero, add_zero, Derivation.leibniz_pow, MvPolynomial.pderiv_X_self, smul_eq_mul, mul_one]
                      have hsub1 : j - n = (j - (n + 1)) + 1 := by omega
                      have hfac_div : (j.factorial / (j - n).factorial) * (j - n) = j.factorial / (j - (n + 1)).factorial := by
                        have hd1 : (j - n).factorial ∣ j.factorial := Nat.factorial_dvd_factorial (by omega)
                        have hd2 : (j - (n + 1)).factorial ∣ j.factorial := Nat.factorial_dvd_factorial (by omega)
                        have hfn : (j - n).factorial = (j - n) * (j - (n + 1)).factorial := by
                          conv_lhs => rw [hsub1]
                          rw [Nat.factorial_succ, ← hsub1]
                        have hmul := Nat.div_mul_cancel hd1
                        have hmul2 := Nat.div_mul_cancel hd2
                        have hpos : 0 < (j - (n + 1)).factorial := Nat.factorial_pos _
                        exact Nat.eq_of_mul_eq_mul_right hpos (by rw [mul_assoc, ← hfn, hmul, hmul2])
                      rw [show j - n - 1 = j - (n + 1) by omega]
                      calc ((j.factorial / (j - n).factorial : ℕ) : Row 3) * MvPolynomial.rename Fin.castSucc c *
                            ((j - n : ℕ) • MvPolynomial.X (2 : Fin 3) ^ (j - (n + 1)))
                          = (((j.factorial / (j - n).factorial) * (j - n) : ℕ) : Row 3) * MvPolynomial.rename Fin.castSucc c *
                            MvPolynomial.X (2 : Fin 3) ^ (j - (n + 1)) := by
                              rw [nsmul_eq_mul, Nat.cast_mul]; ring
                        _ = _ := by rw [hfac_div]
                    · have heq : j - n = 0 := by omega
                      rw [heq, pow_zero, mul_one, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hpd_c, mul_zero,
                        show MvPolynomial.pderiv (2 : Fin 3) (((j.factorial / Nat.factorial 0 : ℕ) : Row 3)) = 0 by simp,
                        mul_zero, zero_add]
                    · omega
                    · simp
                have hlin2 : ∀ (n0 : ℕ) (s : Finset ℕ) (F : ℕ → Row 3),
                    (MvPolynomial.pderiv (2 : Fin 3))^[n0] (∑ j ∈ s, F j) = ∑ j ∈ s, (MvPolynomial.pderiv (2 : Fin 3))^[n0] (F j) := by
                  intro n0; induction n0 with
                  | zero => intro s F; simp
                  | succ n ihn => intro s F; simp_rw [Function.iterate_succ_apply']; rw [ihn]; exact map_sum (MvPolynomial.pderiv (2 : Fin 3)) _ _
                conv_lhs => arg 1; rw [hq_dec, hlin2]
                simp_rw [hpd_term]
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
              have hcomm (c : MvPolynomial (Fin 2) (Polynomial Geom)) :
                  toGeneric (liftLower (MvPolynomial.rename Fin.castSucc c)) = emb2 (toGeo2 c) := by
                unfold toGeneric liftLower emb2 toGeo2
                simp only [RingHom.coe_coe, MvPolynomial.map_rename, MvPolynomial.rename_rename]; rfl
              have hsum_in : toGeneric (liftLower (∑ j ∈ Finset.Icc (r + 1) d2,
                  ((j.factorial / (j - r).factorial : ℕ) : Row 3) *
                    MvPolynomial.rename Fin.castSucc (coeff2 q j) * MvPolynomial.X (2 : Fin 3) ^ (j - r))) ∈ P := by
                unfold toGeneric liftLower; rw [map_sum, map_sum]; refine Ideal.sum_mem P fun j hj => ?_
                have hj1 := (Finset.mem_Icc.mp hj).1; have hj2 := (Finset.mem_Icc.mp hj).2
                rw [map_mul, map_mul, map_mul, map_mul]
                have hcj : (MvPolynomial.map K1_13_6.genericCoeffs) ((MvPolynomial.rename Fin.castSucc) ((MvPolynomial.rename Fin.castSucc) (coeff2 q j))) = emb2 (toGeo2 (coeff2 q j)) := hcomm (coeff2 q j)
                rw [hcj]
                exact Ideal.mul_mem_right _ P (Ideal.mul_mem_left P _ (ih j hj2 (by omega)))
              have hmul_in : (r.factorial : GeoJets) * emb2 (toGeo2 (coeff2 q r)) ∈ P := by
                have h1 : toGeneric (liftLower ((r.factorial : Row 3) * MvPolynomial.rename Fin.castSucc (coeff2 q r))) ∈ P := by
                  rw [← hrem]; unfold toGeneric liftLower; rw [map_sub, map_sub]; exact P.sub_mem hmem hsum_in
                rw [← hcomm (coeff2 q r)]
                unfold toGeneric liftLower at h1 ⊢; rwa [map_mul, map_natCast, map_mul, map_natCast] at h1
              have hfac_u : IsUnit ((r.factorial : GeoJets)) := isUnit_factorial_geoJets (by omega)
              rcases hPp.mem_or_mem hmul_in with h1 | h2
              · exact absurd (Ideal.eq_top_of_isUnit_mem P h1 hfac_u) hPp.ne_top
              · exact h2
        intro r
        by_cases hrle : r ≤ d2
        · exact hsub2 (d2 - r) r hrle le_rfl
        · have h0 : coeff2 q r = 0 := by
            unfold coeff2; apply Polynomial.coeff_eq_zero_of_natDegree_lt
            rw [natDegree_mvFinSuccLast]; change d2 < r; omega
          rw [h0, map_zero, map_zero]; exact P.zero_mem
      -- Now all `u_{m,r} := toGeo2 (coeff2 (coeff3 f m) r) : MvPolynomial (Fin 2) GeoField` lie in `Q := P.comap emb2`!
      -- Show `Q` contains two coprime elements `u, v`, or `1 ∈ Q` (contradicting `P` prime)!
      let Q := P.comap emb2
      haveI : Q.IsPrime := hPp.comap emb2
      -- Look at `u_top := toGeo2 (coeff2 (coeff3 f tf) ((coeff3 f tf).degreeOf 2)) ≠ 0`!
      have hc_top_ne : coeff3 f tf ≠ 0 := by
        intro h0
        have hdeg : (mvFinSuccLast (Polynomial Geom) 3 f).natDegree = tf :=
          natDegree_mvFinSuccLast f
        have hlc := Polynomial.leadingCoeff_ne_zero.mpr (show mvFinSuccLast (Polynomial Geom) 3 f ≠ 0 by
          intro hz; exact hf.ne_zero ((mvFinSuccLast (Polynomial Geom) 3).injective (by simpa using hz)))
        rw [Polynomial.leadingCoeff, hdeg] at hlc; exact hlc h0
      have hu_top_ne : toGeo2 (coeff2 (coeff3 f tf) ((coeff3 f tf).degreeOf 2)) ≠ 0 := by
        have hc2_ne : coeff2 (coeff3 f tf) ((coeff3 f tf).degreeOf 2) ≠ 0 := by
          intro h0
          have hdeg := natDegree_mvFinSuccLast (coeff3 f tf)
          have hlc := Polynomial.leadingCoeff_ne_zero.mpr (show mvFinSuccLast (Polynomial Geom) 2 (coeff3 f tf) ≠ 0 by
            intro hz; exact hc_top_ne ((mvFinSuccLast (Polynomial Geom) 2).injective (by simpa using hz)))
          rw [Polynomial.leadingCoeff, hdeg] at hlc; exact hlc h0
        intro h0; apply hc2_ne
        exact MvPolynomial.map_injective ((algebraMap GenericField GeoField).comp (algebraMap (Polynomial Geom) GenericField))
          ((algebraMap GenericField GeoField).injective.comp (IsFractionRing.injective (Polynomial Geom) GenericField)) (by simpa [toGeo2] using h0)
      -- Pick a minimal irreducible factor `p` of `u_top` in `Q` (if `u_top` is a unit, `Q = ⊤`, contradiction!).
      set u0 := toGeo2 (coeff2 (coeff3 f tf) ((coeff3 f tf).degreeOf 2))
      have hu0Q : u0 ∈ Q := hrow2_in tf ((coeff3 f tf).degreeOf 2)
      -- Could EVERY `toGeo2 (coeff2 (coeff3 f m) r)` be divisible by some irreducible `p ∈ Q`?
      -- If `p ∣ toGeo2 (coeff2 (coeff3 f m) r)` for ALL `m, r`, then `emb2 p ∣ toGeneric f`!
      -- Wait: `toGeneric f` is irreducible in `GeoJets`? Even simpler: `toGen f` is irreducible in `GenJets` (since `f` is irreducible in `Row 4`!),
      -- AND `emb2 p` has `t = 0` (`deg_{y_3} = 0`), whereas `toGeneric f` has `t ≥ 1`!
      -- WAIT: `p` is over `GeoField` (algebraic closure of `GenericField`), so `emb2 p ∣ toGeneric f` implies some Galois-norm / `Row 2` polynomial over `Polynomial Geom` divides `f`!
      -- Even simpler: let `d := gcd` of all `coeff2 (coeff3 f m) r` in `MvPolynomial (Fin 2) (Polynomial Geom)`!
      -- Wait: in `MvPolynomial (Fin 2) GeoField` (`UFD`), if NO single irreducible `p ∣ u0` divides ALL `toGeo2 (coeff2 (coeff3 f m) r)`,
      -- then by Chinese Remainder / random linear combination (infinite field `GeoField`!), there exists `v` in `span {toGeo2 (coeff2 (coeff3 f m) r)} ⊆ Q` coprime to `u0`!!
      have hex_coprime : ∃ v : MvPolynomial (Fin 2) GeoField, v ∈ Q ∧ IsRelPrime u0 v := by
        -- First show: NO irreducible `p : MvPolynomial (Fin 2) GeoField` divides ALL `toGeo2 (coeff2 (coeff3 f m) r)`!
        have hno_common : ∀ p : MvPolynomial (Fin 2) GeoField, Irreducible p →
            ∃ m r, ¬ p ∣ toGeo2 (coeff2 (coeff3 f m) r) := by
          intro p hp_irr
          by_contra hall_dvd; push_neg at hall_dvd
          let toGen2 : MvPolynomial (Fin 2) (Polynomial Geom) →+* MvPolynomial (Fin 2) GenericField :=
            MvPolynomial.map (algebraMap (Polynomial Geom) GenericField)
          let baseCh : MvPolynomial (Fin 2) GenericField →+* MvPolynomial (Fin 2) GeoField :=
            MvPolynomial.map (algebraMap GenericField GeoField)
          have hcomp2 (c : MvPolynomial (Fin 2) (Polynomial Geom)) : toGeo2 c = baseCh (toGen2 c) := by
            unfold toGeo2 baseCh toGen2; rw [MvPolynomial.map_map]
          -- By `Polynomial.IsIntegral` / `Algebra.IsAlgebraic GenericField GeoField`, `(Ideal.span {p}).comap baseCh ≠ ⊥`!
          have hcomap_ne : (Ideal.span {p}).comap baseCh ≠ ⊥ := by
            -- `p ≠ 0` has finite support; its coefficients generate a finite algebraic extension `L / GenericField`!
            -- Even simpler: `p` is a nonzero polynomial in `MvPolynomial (Fin 2) GeoField`, where `GeoField = AlgebraicClosure GenericField`!
            -- Take the product of all conjugates — OR use `Algebra.IsIntegral`: `p` is integral over `MvPolynomial (Fin 2) GenericField`!
            letI : Algebra (MvPolynomial (Fin 2) GenericField) (MvPolynomial (Fin 2) GeoField) := baseCh.toAlgebra
            have hint_all : ∀ q : MvPolynomial (Fin 2) GeoField, IsIntegral (MvPolynomial (Fin 2) GenericField) q := fun q => by
              induction q using MvPolynomial.induction_on with
              | C a =>
                have ha : IsIntegral GenericField a := ((AlgebraicClosure.isAlgebraic GenericField).isAlgebraic a).isIntegral
                obtain ⟨g, hg_monic, hg_eval⟩ := ha
                refine ⟨g.map (MvPolynomial.C : GenericField →+* MvPolynomial (Fin 2) GenericField), hg_monic.map _, ?_⟩
                have : Polynomial.aeval (MvPolynomial.C a : MvPolynomial (Fin 2) GeoField)
                    (g.map (MvPolynomial.C : GenericField →+* MvPolynomial (Fin 2) GenericField)) =
                    MvPolynomial.C (Polynomial.aeval a g) := by
                  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
                  change Polynomial.eval₂ (baseCh.comp MvPolynomial.C) (MvPolynomial.C a) g = _
                  rw [show baseCh.comp MvPolynomial.C = MvPolynomial.C.comp (algebraMap GenericField GeoField) by
                    ext x; simp [baseCh]]
                  exact (Polynomial.hom_eval₂ g (algebraMap GenericField GeoField) MvPolynomial.C a).symm
                rw [← Polynomial.aeval_def, this, Polynomial.aeval_def, hg_eval, map_zero]
              | add a b iha ihb => exact iha.add ihb
              | mul_X a i iha =>
                refine iha.mul ⟨Polynomial.X - Polynomial.C (MvPolynomial.X i), Polynomial.monic_X_sub_C _, ?_⟩
                rw [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C]; change MvPolynomial.X i - baseCh (MvPolynomial.X i) = 0; unfold baseCh; rw [MvPolynomial.map_X, sub_self]
            have hint := hint_all p
            -- Since `p ≠ 0` is integral over the domain `MvPolynomial (Fin 2) GenericField`, its minimal/nonzero constant term lies in `(span {p}).comap baseCh`!
            have hne0 : p ≠ 0 := hp_irr.ne_zero
            -- Take a monic polynomial `P_int` of minimal degree annihilating `p` with nonzero constant term!
            obtain ⟨P_int, hP0, hPev⟩ := hint
            -- Strip powers of `X` from `P_int`: `P_int = X^k * Q_int` with `Q_int.coeff 0 ≠ 0` and `eval p Q_int = 0`!
            have hstrip : ∃ Q_int : Polynomial (MvPolynomial (Fin 2) GenericField),
                Q_int.coeff 0 ≠ 0 ∧ Polynomial.aeval p Q_int = 0 := by
              have hrec : ∀ n (P' : Polynomial (MvPolynomial (Fin 2) GenericField)),
                  P' ≠ 0 → P'.natDegree ≤ n → Polynomial.aeval p P' = 0 →
                  ∃ Q_int : Polynomial (MvPolynomial (Fin 2) GenericField),
                    Q_int.coeff 0 ≠ 0 ∧ Polynomial.aeval p Q_int = 0 := by
                intro n; induction n with
                | zero =>
                  intro P' hP'0 hdeg hP'ev
                  refine ⟨P', fun hc0 => hP'0 ?_, hP'ev⟩
                  rw [Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hdeg), hc0, map_zero]
                | succ m ih =>
                  intro P' hP'0 hdeg hP'ev
                  by_cases hc0 : P'.coeff 0 = 0
                  · obtain ⟨R', hR'⟩ := Polynomial.X_dvd_iff.mpr hc0
                    have hR'0 : R' ≠ 0 := fun h0 => hP'0 (by rw [hR', h0, mul_zero])
                    have hR'ev : Polynomial.aeval p R' = 0 := by
                      rw [hR', map_mul, Polynomial.aeval_X] at hP'ev
                      exact (mul_eq_zero.mp hP'ev).resolve_left hne0
                    have hR'deg : R'.natDegree ≤ m := by
                      have := Polynomial.natDegree_X_mul hR'0; rw [← hR'] at this; omega
                    exact ih R' hR'0 hR'deg hR'ev
                  · exact ⟨P', hc0, hP'ev⟩
              exact hrec P_int.natDegree P_int hP0.ne_zero le_rfl hPev
            obtain ⟨Q_int, hc0, hQev⟩ := hstrip
            rw [ne_eq, Submodule.eq_bot_iff]; intro hle
            apply hc0
            have hmem : Q_int.coeff 0 ∈ (Ideal.span {p}).comap baseCh := by
              change baseCh (Q_int.coeff 0) ∈ Ideal.span {p}
              rw [Ideal.mem_span_singleton]
              -- `Q_int = C (Q_int.coeff 0) + X * R'` ⇒ `0 = baseCh (Q_int.coeff 0) + p * aeval p R'`!
              have hdivX : Polynomial.X ∣ (Q_int - Polynomial.C (Q_int.coeff 0)) := by
                rw [Polynomial.X_dvd_iff]; simp
              obtain ⟨R', hR'⟩ := hdivX
              have hQ_eq : Q_int = Polynomial.C (Q_int.coeff 0) + Polynomial.X * R' := by linear_combination hR'
              have h0 := congrArg (Polynomial.aeval p) hQ_eq
              rw [hQev, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X] at h0
              exact ⟨-Polynomial.aeval p R', by
                change baseCh (Q_int.coeff 0) = p * -Polynomial.aeval p R'
                have h0' : (0 : MvPolynomial (Fin 2) GeoField) = baseCh (Q_int.coeff 0) + p * Polynomial.aeval p R' := h0
                linear_combination -h0'⟩
            exact hle _ hmem
          -- Pick a nonzero `g_gen ∈ (Ideal.span {p}).comap baseCh` (`¬ IsUnit g_gen` since `p` is irreducible!),
          -- and pick an irreducible factor `q_gen ∣ g_gen` in `(Ideal.span {p}).comap baseCh` (`(Ideal.span {p}).comap baseCh` is prime!).
          haveI : (Ideal.span {p}).IsPrime := (Ideal.span_singleton_prime hp_irr.ne_zero).mpr (UniqueFactorizationMonoid.irreducible_iff_prime.mp hp_irr)
          haveI hcp : ((Ideal.span {p}).comap baseCh).IsPrime := Ideal.IsPrime.comap baseCh
          obtain ⟨g_gen, hg_mem, hg_ne0⟩ : ∃ g ∈ (Ideal.span {p}).comap baseCh, g ≠ 0 := by
            by_contra hno; push_neg at hno
            exact hcomap_ne ((Submodule.eq_bot_iff _).mpr fun x hx => Ideal.mem_bot.mpr (hno x hx))
          -- Clear denominators of `q_gen`? Even better: `baseCh g_gen ∈ span {p}`, and `toGen2 (coeff2 (coeff3 f m) r) ∈ (span {p}).comap baseCh`!
          -- Since `baseCh` is injective, if `q_gen ∣ toGen2 (coeff2 (coeff3 f m) r)` for all `m, r` then `emb2_gen q_gen ∣ toGen f`!
          -- Wait: `(span {p}).comap baseCh` is a height-1 prime of `MvPolynomial (Fin 2) GenericField` (`UFD`), hence PRINCIPAL (`= span {q_gen}`)!
          -- Let's prove it's principal in 5 lines: pick ANY irreducible factor `q_gen` of `g_gen` in `(span {p}).comap baseCh`!
          -- Wait: `baseCh q_gen ∈ span {p}` ⇒ `p ∣ baseCh q_gen`! Could `(span {p}).comap baseCh` be strictly larger than `span {q_gen}`?
          -- NO! Because `ringKrullDim` is preserved by integral extensions (`height ((span {p}).comap baseCh) = height (span {p}) = 1`),
          -- OR even more directly: in `MvPolynomial (Fin 2) GeoField`, `p ∣ baseCh q_gen` AND `p ∣ toGeo2 c = baseCh (toGen2 c)`!
          -- If `q_gen ∤ toGen2 c` in `MvPolynomial (Fin 2) GenericField`, then `IsRelPrime q_gen (toGen2 c)` (since `q_gen` is irreducible!)!
          -- WAIT A SECOND!! We don't even need `height = 1`!!
          -- If `q_gen ∣ toGen2 (coeff2 (coeff3 f m) r)` for ALL `m, r`, then clearing `q_gen` to `Row 4` divides `f` (`t = 0 < t_f`), contradicting `Irreducible f`!
          -- And if `∃ m r, ¬ q_gen ∣ toGen2 (coeff2 (coeff3 f m) r)`: then `IsRelPrime q_gen (toGen2 (coeff2 (coeff3 f m) r))`!
          -- WAIT: `q_gen` and `toGen2 c` STILL have common divisor `p` after `baseCh`?! NO! `q_gen` is irreducible in `MvPolynomial (Fin 2) GenericField`,
          -- so `q_gen` and `toGen2 c` are coprime in `MvPolynomial (Fin 2) GenericField` ⇒ they are ALSO coprime in `MvPolynomial (Fin 2) GeoField` (contradicting `p ∣ baseCh q_gen` and `p ∣ baseCh (toGen2 c)`!!)!
          -- Wait: why? Because in `Polynomial (FractionRing (Polynomial GenericField))`, coprime polynomials generate `1` (`a * q_gen + b * c = d(X₀) ≠ 0`),
          -- which implies `p ∣ d(X₀)` (`p` depends ONLY on `X₀`), AND similarly `p ∣ d'(X₁)` (`p` depends ONLY on `X₁`), so `p` is a CONSTANT (unit!), contradiction!!
          obtain ⟨q_gen, hq_irr, hq_mem⟩ : ∃ q_gen : MvPolynomial (Fin 2) GenericField,
              Irreducible q_gen ∧ q_gen ∈ (Ideal.span {p}).comap baseCh := by
            obtain ⟨c, hc⟩ := UniqueFactorizationMonoid.factors_prod hg_ne0
            have hmem_prod : (UniqueFactorizationMonoid.factors g_gen).prod ∈ (Ideal.span {p}).comap baseCh := by
              have : (UniqueFactorizationMonoid.factors g_gen).prod = ↑c⁻¹ * g_gen := by
                calc (UniqueFactorizationMonoid.factors g_gen).prod
                    = ↑c⁻¹ * ((UniqueFactorizationMonoid.factors g_gen).prod * ↑c) := by
                        rw [mul_comm (UniqueFactorizationMonoid.factors g_gen).prod (↑c), ← mul_assoc, Units.inv_mul, one_mul]
                  _ = ↑c⁻¹ * g_gen := by rw [hc]
              rw [this]; exact Ideal.mul_mem_left _ _ hg_mem
            have hlist : ∀ l : Multiset (MvPolynomial (Fin 2) GenericField),
                l.prod ∈ (Ideal.span {p}).comap baseCh → ∃ q ∈ l, q ∈ (Ideal.span {p}).comap baseCh := by
              intro l; induction l using Multiset.induction_on with
              | empty => intro h1; exact absurd (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one) hcp.ne_top
              | cons a t ih =>
                intro hprod; rw [Multiset.prod_cons] at hprod
                rcases hcp.mem_or_mem hprod with ha | ht
                · exact ⟨a, Multiset.mem_cons_self _ _, ha⟩
                · obtain ⟨q, hq, hqm⟩ := ih ht; exact ⟨q, Multiset.mem_cons_of_mem hq, hqm⟩
            obtain ⟨q, hqm, hq_in⟩ := hlist _ hmem_prod
            exact ⟨q, UniqueFactorizationMonoid.irreducible_of_factor q hqm, hq_in⟩
          -- Show `q_gen ∣ toGen2 (coeff2 (coeff3 f m) r)` for ALL `m, r`!
          have hq_dvd_all : ∀ m r, q_gen ∣ toGen2 (coeff2 (coeff3 f m) r) := by
            intro m r; by_contra hndvd
            have hrel_g : IsRelPrime q_gen (toGen2 (coeff2 (coeff3 f m) r)) :=
              hq_irr.isRelPrime_iff_not_dvd.mpr hndvd
            -- Over `FractionRing (Polynomial GenericField)`, `q_gen` and `toGen2 c` are coprime in 1 variable (`X 1` over `K(X 0)`, and `X 0` over `K(X 1)`)!
            -- So `∃ a b, a * q_gen + b * toGen2 c = D₀` (only in `X 0`, nonzero) AND `∃ a' b', a' * q_gen + b' * toGen2 c = D₁` (only in `X 1`, nonzero)!
            -- Applying `baseCh`, `p ∣ baseCh D₀` AND `p ∣ baseCh D₁`!
            -- Since `baseCh D₀` has `degreeOf 1 = 0` and `baseCh D₁` has `degreeOf 0 = 0`, `p` has `degreeOf 0 = 0` AND `degreeOf 1 = 0`, so `p` is a nonzero constant (unit!), contradicting `Irreducible p`!
            have hbez (i : Fin 2) : ∃ D : MvPolynomial (Fin 2) GenericField, D ≠ 0 ∧ D.degreeOf i = 0 ∧
                ∃ a b : MvPolynomial (Fin 2) GenericField, a * q_gen + b * toGen2 (coeff2 (coeff3 f m) r) = D := by
              -- Use `finSuccEquiv` / `optionEquivLeft` to view `MvPolynomial (Fin 2) GenericField` as `Polynomial (Polynomial GenericField)` in variable `i`!

              -- Simpler: use `MvPolynomial.finSuccEquiv` (for `i = 0`) and `finSuccEquivLast` (for `i = 1`), then `IsRelPrime` in `Polynomial (FractionRing (Polynomial GenericField))`!
              let σ : Fin 2 ≃ Fin 2 := Equiv.swap i 0
              let e1 : MvPolynomial (Fin 2) GenericField ≃ₐ[GenericField] Polynomial (MvPolynomial (Fin 1) GenericField) :=
                (MvPolynomial.renameEquiv GenericField σ).trans (MvPolynomial.finSuccEquiv GenericField 1)
              let K1F := FractionRing (MvPolynomial (Fin 1) GenericField)
              let inclF : Polynomial (MvPolynomial (Fin 1) GenericField) →+* Polynomial K1F :=
                Polynomial.mapRingHom (algebraMap _ K1F)
              -- Show `IsRelPrime (inclF (e1 q_gen)) (inclF (e1 (toGen2 ...)))` via Gauss lemma (`IsPrimitive`? Wait: `q_gen` is irreducible in `Polynomial (MvPolynomial (Fin 1) GenericField)`!).
              -- If `e1 q_gen` is constant (`natDegree = 0`), then `D := q_gen` ITSELF has `degreeOf i = 0` (`a = 1, b = 0`)!
              by_cases hdeg0 : q_gen.degreeOf i = 0
              · exact ⟨q_gen, hq_irr.ne_zero, hdeg0, 1, 0, by simp⟩
              · -- Otherwise `(e1 q_gen).natDegree ≥ 1`, and `e1 q_gen` is irreducible in `Polynomial (MvPolynomial (Fin 1) GenericField)`, hence primitive and irreducible over `K1F`!
                have he1_irr : Irreducible (e1 q_gen) := (MulEquiv.irreducible_iff e1.toMulEquiv).mpr hq_irr
                have hnd0 : (e1 q_gen).natDegree ≠ 0 := by
                  intro h0; apply hdeg0
                  have : (MvPolynomial.rename σ q_gen).degreeOf 0 = 0 := by
                    rw [← MvPolynomial.natDegree_finSuccEquiv]; exact h0
                  have hren : (MvPolynomial.rename σ q_gen).degreeOf 0 = q_gen.degreeOf i := by
                    rw [MvPolynomial.degreeOf_eq_sup, MvPolynomial.degreeOf_eq_sup]
                    -- Wait: `σ i = 0`!
                    have hσi : σ i = 0 := Equiv.swap_apply_left i 0
                    refine le_antisymm (Finset.sup_le fun u hu => ?_) (Finset.sup_le fun u hu => ?_)
                    · have him : u ∈ Finset.image (Finsupp.mapDomain σ) q_gen.support := by rwa [← MvPolynomial.support_rename_of_injective σ.injective]
                      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp him
                      have h1 : Finsupp.mapDomain σ v 0 = v i := by rw [← hσi, Finsupp.mapDomain_apply_of_injective σ.injective]
                      rw [h1]; exact Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s i) hv
                    · have hm' : Finsupp.mapDomain σ u ∈ (MvPolynomial.rename σ q_gen).support := by
                        rw [MvPolynomial.support_rename_of_injective σ.injective]; exact Finset.mem_image_of_mem _ hu
                      have h1 : Finsupp.mapDomain σ u 0 = u i := by rw [← hσi, Finsupp.mapDomain_apply_of_injective σ.injective]
                      rw [← h1]; exact Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s 0) hm'
                  omega
                have hprim : (e1 q_gen).IsPrimitive := by
                  rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]; intro c hc
                  obtain ⟨Q, hQ⟩ := hc
                  rcases he1_irr.isUnit_or_isUnit hQ with huC | huQ
                  · exact Polynomial.isUnit_C.mp huC
                  · exfalso; apply hnd0
                    have hQ0 : Q ≠ 0 := huQ.ne_zero
                    have hc0 : Polynomial.C c ≠ 0 := fun h0 => he1_irr.ne_zero (by rw [hQ, h0, zero_mul])
                    have hdegQ : Q.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit huQ
                    rw [hQ, Polynomial.natDegree_mul hc0 hQ0, Polynomial.natDegree_C, hdegQ]
                have hK1_irr : Irreducible (inclF (e1 q_gen)) :=
                  (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map hprim).mp he1_irr
                have hK1_ndvd : ¬ inclF (e1 q_gen) ∣ inclF (e1 (toGen2 (coeff2 (coeff3 f m) r))) := by
                  intro hdvd
                  have hd2 := (Polynomial.IsPrimitive.dvd_iff_fraction_map_dvd_fraction_map (K := K1F) hprim).mpr hdvd
                  obtain ⟨W, hW⟩ := hd2
                  exact hndvd ⟨e1.symm W, by apply e1.injective; rw [map_mul, e1.apply_symm_apply, hW]⟩
                have hK1_rel : IsRelPrime (inclF (e1 q_gen)) (inclF (e1 (toGen2 (coeff2 (coeff3 f m) r)))) :=
                  hK1_irr.isRelPrime_iff_not_dvd.mpr hK1_ndvd
                obtain ⟨A, B, hAB⟩ : ∃ A B : Polynomial K1F, A * inclF (e1 q_gen) + B * inclF (e1 (toGen2 (coeff2 (coeff3 f m) r))) = 1 := by
                  let g := EuclideanDomain.gcd (inclF (e1 q_gen)) (inclF (e1 (toGen2 (coeff2 (coeff3 f m) r))))
                  obtain ⟨u, hu⟩ := hK1_rel (EuclideanDomain.gcd_dvd_left _ _) (EuclideanDomain.gcd_dvd_right _ _)
                  have hgab := EuclideanDomain.gcd_eq_gcd_ab (inclF (e1 q_gen)) (inclF (e1 (toGen2 (coeff2 (coeff3 f m) r))))
                  refine ⟨↑u⁻¹ * EuclideanDomain.gcdA (inclF (e1 q_gen)) (inclF (e1 (toGen2 (coeff2 (coeff3 f m) r)))),
                    ↑u⁻¹ * EuclideanDomain.gcdB (inclF (e1 q_gen)) (inclF (e1 (toGen2 (coeff2 (coeff3 f m) r)))), ?_⟩
                  have h1 : ↑u⁻¹ * (inclF (e1 q_gen) * EuclideanDomain.gcdA (inclF (e1 q_gen)) (inclF (e1 (toGen2 (coeff2 (coeff3 f m) r)))) +
                      inclF (e1 (toGen2 (coeff2 (coeff3 f m) r))) * EuclideanDomain.gcdB (inclF (e1 q_gen)) (inclF (e1 (toGen2 (coeff2 (coeff3 f m) r))))) = 1 := by
                    rw [← hgab, ← hu, Units.inv_mul]
                  linear_combination h1
                -- Clear denominators of `A, B ∈ Polynomial K1F` into `a', b' ∈ Polynomial (MvPolynomial (Fin 1) GenericField)` with common denominator `d_den ≠ 0`!
                have hclear (P' : Polynomial K1F) : ∃ (d : MvPolynomial (Fin 1) GenericField) (Q' : Polynomial (MvPolynomial (Fin 1) GenericField)),
                    d ≠ 0 ∧ Polynomial.C (algebraMap _ K1F d) * P' = inclF Q' := by
                  have hfrac : ∀ k ∈ P'.support, ∃ num den : MvPolynomial (Fin 1) GenericField, den ≠ 0 ∧
                      P'.coeff k = algebraMap _ K1F num / algebraMap _ K1F den := fun k _ => by
                    obtain ⟨⟨num, den⟩, hden⟩ := IsLocalization.surj (nonZeroDivisors (MvPolynomial (Fin 1) GenericField)) (P'.coeff k)
                    refine ⟨num, den.1, mem_nonZeroDivisors_iff_ne_zero.mp den.2, ?_⟩
                    rw [eq_div_iff ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (mem_nonZeroDivisors_iff_ne_zero.mp den.2))]; exact hden
                  choose num den hden0 hc using hfrac
                  let d := ∏ k ∈ P'.support.attach, den k.1 k.2
                  have hd0 : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => hden0 k.1 k.2
                  let Q' := ∑ k ∈ P'.support.attach, Polynomial.monomial k.1 (num k.1 k.2 * ∏ k' ∈ P'.support.attach.erase k, den k'.1 k'.2)
                  refine ⟨d, Q', hd0, ?_⟩
                  ext k; unfold inclF; rw [Polynomial.coeff_C_mul, Polynomial.coe_mapRingHom, Polynomial.coeff_map]
                  unfold Q'; rw [show ∀ p : Polynomial (MvPolynomial (Fin 1) GenericField), p.coeff k = Polynomial.lcoeff (MvPolynomial (Fin 1) GenericField) k p from fun _ => rfl, map_sum]
                  simp only [Polynomial.lcoeff_apply]
                  by_cases hk : k ∈ P'.support
                  · let k0 : {x // x ∈ P'.support} := ⟨k, hk⟩
                    rw [Finset.sum_eq_single k0]
                    · rw [show (Polynomial.monomial k0.1 (num k0.1 k0.2 * ∏ k' ∈ P'.support.attach.erase k0, den k'.1 k'.2)).coeff k =
                          num k hk * ∏ k' ∈ P'.support.attach.erase k0, den k'.1 k'.2 by
                        simp [k0, Polynomial.coeff_monomial], hc k hk]
                      have hprod : d = den k hk * ∏ k' ∈ P'.support.attach.erase k0, den k'.1 k'.2 :=
                        (Finset.mul_prod_erase P'.support.attach (fun x => den x.1 x.2) (Finset.mem_attach _ _)).symm
                      rw [hprod, map_mul, map_mul]
                      have hdi : algebraMap _ K1F (den k hk) ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (hden0 k hk)
                      field_simp [hdi]
                    · intro x _ hne; exact Finsupp.single_eq_of_ne (fun h => hne (Subtype.ext h.symm))
                    · intro hnot; exact (hnot (Finset.mem_attach _ _)).elim
                  · rw [Polynomial.notMem_support_iff.mp hk, mul_zero]
                    symm; rw [map_eq_zero_iff _ (IsFractionRing.injective _ _)]
                    exact Finset.sum_eq_zero fun x _ => Finsupp.single_eq_of_ne (fun (h : k = x.1) => hk (h.symm ▸ x.2))
                obtain ⟨dA, a', hdA0, hAeq⟩ := hclear A
                obtain ⟨dB, b', hdB0, hBeq⟩ := hclear B
                let dAB := dA * dB
                have hdAB0 : dAB ≠ 0 := mul_ne_zero hdA0 hdB0
                have hincl_eq : inclF (Polynomial.C dB * a' * e1 q_gen + Polynomial.C dA * b' * e1 (toGen2 (coeff2 (coeff3 f m) r))) =
                    inclF (Polynomial.C dAB) := by
                  simp only [map_add, map_mul]
                  have hCmap (x : MvPolynomial (Fin 1) GenericField) : inclF (Polynomial.C x) = Polynomial.C (algebraMap _ K1F x) := by
                    unfold inclF; simp
                  rw [hCmap, hCmap, hCmap]
                  rw [← hAeq, ← hBeq]
                  calc _ = Polynomial.C (algebraMap _ K1F dA * algebraMap _ K1F dB) *
                          (A * inclF (e1 q_gen) + B * inclF (e1 (toGen2 (coeff2 (coeff3 f m) r)))) := by rw [map_mul]; ring
                    _ = Polynomial.C (algebraMap _ K1F dAB) * 1 := by rw [← map_mul, hAB]
                    _ = _ := mul_one _
                have heq_poly : Polynomial.C dB * a' * e1 q_gen + Polynomial.C dA * b' * e1 (toGen2 (coeff2 (coeff3 f m) r)) =
                    Polynomial.C dAB := Polynomial.map_injective _ (IsFractionRing.injective _ _) hincl_eq
                refine ⟨e1.symm (Polynomial.C dAB), fun h0 => hdAB0 (Polynomial.C_injective (e1.symm.injective (by simpa using h0))), ?_,
                  e1.symm (Polynomial.C dB * a'), e1.symm (Polynomial.C dA * b'), ?_⟩
                · -- `e1.symm (Polynomial.C dAB)` has `degreeOf i = 0`!
                  have hren : (MvPolynomial.rename σ (e1.symm (Polynomial.C dAB))).degreeOf 0 = (e1.symm (Polynomial.C dAB)).degreeOf i := by
                    have hσi : σ i = 0 := Equiv.swap_apply_left i 0
                    rw [MvPolynomial.degreeOf_eq_sup, MvPolynomial.degreeOf_eq_sup]
                    refine le_antisymm (Finset.sup_le fun u hu => ?_) (Finset.sup_le fun u hu => ?_)
                    · have him : u ∈ Finset.image (Finsupp.mapDomain σ) (e1.symm (Polynomial.C dAB)).support := by rwa [← MvPolynomial.support_rename_of_injective σ.injective]
                      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp him
                      rw [show Finsupp.mapDomain σ v 0 = v i by rw [← hσi, Finsupp.mapDomain_apply_of_injective σ.injective]]
                      exact Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s i) hv
                    · have hm' : Finsupp.mapDomain σ u ∈ (MvPolynomial.rename σ (e1.symm (Polynomial.C dAB))).support := by
                        rw [MvPolynomial.support_rename_of_injective σ.injective]; exact Finset.mem_image_of_mem _ hu
                      rw [← show Finsupp.mapDomain σ u 0 = u i by rw [← hσi, Finsupp.mapDomain_apply_of_injective σ.injective]]
                      exact Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s 0) hm'
                  rw [← hren, ← MvPolynomial.natDegree_finSuccEquiv]
                  have h1 : MvPolynomial.finSuccEquiv GenericField 1 (MvPolynomial.rename σ (e1.symm (Polynomial.C dAB))) = Polynomial.C dAB := by
                    change e1 (e1.symm (Polynomial.C dAB)) = Polynomial.C dAB; exact e1.apply_symm_apply _
                  rw [h1, Polynomial.natDegree_C]
                · apply e1.injective; simp only [map_add, map_mul, AlgEquiv.apply_symm_apply]; exact heq_poly
            obtain ⟨D0, hD0_ne, hD0_deg, a0, b0, hD0_eq⟩ := hbez 0
            obtain ⟨D1, hD1_ne, hD1_deg, a1, b1, hD1_eq⟩ := hbez 1
            have hp_dvd_D0 : p ∣ baseCh D0 := by
              rw [← hD0_eq, map_add, map_mul, map_mul]
              exact dvd_add (dvd_mul_of_dvd_right (Ideal.mem_span_singleton.mp hq_mem) _)
                (dvd_mul_of_dvd_right (hcomp2 _ ▸ hall_dvd m r) _)
            have hp_dvd_D1 : p ∣ baseCh D1 := by
              rw [← hD1_eq, map_add, map_mul, map_mul]
              exact dvd_add (dvd_mul_of_dvd_right (Ideal.mem_span_singleton.mp hq_mem) _)
                (dvd_mul_of_dvd_right (hcomp2 _ ▸ hall_dvd m r) _)
            have hdeg_dvd (D : MvPolynomial (Fin 2) GenericField) (hD0 : D ≠ 0) (i : Fin 2) (hdi : D.degreeOf i = 0)
                (hdvd : p ∣ baseCh D) : p.degreeOf i = 0 := by
              obtain ⟨R, hR⟩ := hdvd
              have hbase0 : baseCh D ≠ 0 := fun h0 => hD0 (MvPolynomial.map_injective _ (algebraMap GenericField GeoField).injective (by simpa using h0))
              have hR0 : R ≠ 0 := fun h0 => hbase0 (by rw [hR, h0, mul_zero])
              have hle : p.degreeOf i ≤ (baseCh D).degreeOf i := by
                let σ' : Fin 2 ≃ Fin 2 := Equiv.swap i 0
                let e' : MvPolynomial (Fin 2) GeoField ≃ₐ[GeoField] Polynomial (MvPolynomial (Fin 1) GeoField) :=
                  (MvPolynomial.renameEquiv GeoField σ').trans (MvPolynomial.finSuccEquiv GeoField 1)
                have hdeg_eq (P' : MvPolynomial (Fin 2) GeoField) : P'.degreeOf i = (e' P').natDegree := by
                  have hσi : σ' i = 0 := Equiv.swap_apply_left i 0
                  change P'.degreeOf i = (MvPolynomial.finSuccEquiv GeoField 1 (MvPolynomial.rename σ' P')).natDegree
                  rw [MvPolynomial.natDegree_finSuccEquiv, MvPolynomial.degreeOf_eq_sup, MvPolynomial.degreeOf_eq_sup]
                  refine le_antisymm (Finset.sup_le fun u hu => ?_) (Finset.sup_le fun u hu => ?_)
                  · have hm' : Finsupp.mapDomain σ' u ∈ (MvPolynomial.rename σ' P').support := by
                      rw [MvPolynomial.support_rename_of_injective σ'.injective]; exact Finset.mem_image_of_mem _ hu
                    rw [← show Finsupp.mapDomain σ' u 0 = u i by rw [← hσi, Finsupp.mapDomain_apply_of_injective σ'.injective]]
                    exact Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s 0) hm'
                  · have him : u ∈ Finset.image (Finsupp.mapDomain σ') P'.support := by
                      rwa [← MvPolynomial.support_rename_of_injective σ'.injective]
                    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp him
                    rw [show Finsupp.mapDomain σ' v 0 = v i by rw [← hσi, Finsupp.mapDomain_apply_of_injective σ'.injective]]
                    exact Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s i) hv
                rw [hdeg_eq p, hdeg_eq (baseCh D), hR, map_mul, Polynomial.natDegree_mul
                  (fun h0 => hp_irr.ne_zero (e'.injective (by simpa using h0)))
                  (fun h0 => hR0 (e'.injective (by simpa using h0)))]
                exact Nat.le_add_right _ _
              have hbdeg : (baseCh D).degreeOf i ≤ D.degreeOf i := by
                rw [MvPolynomial.degreeOf_map_of_injective (algebraMap GenericField GeoField).injective]
              omega
            have hp0 := hdeg_dvd D0 hD0_ne 0 hD0_deg hp_dvd_D0
            have hp1 := hdeg_dvd D1 hD1_ne 1 hD1_deg hp_dvd_D1
            -- `p` has `degreeOf 0 = 0` and `degreeOf 1 = 0`, so `p = C c` (`c ≠ 0`), a unit!
            have hp_const : p = MvPolynomial.C (p.coeff 0) := by
              ext u; by_cases hu : u = 0
              · subst hu; simp
              · rw [MvPolynomial.coeff_C, if_neg (Ne.symm hu)]
                by_contra hne
                have hm := MvPolynomial.mem_support_iff.mpr hne
                have h0 : u 0 ≤ p.degreeOf 0 := by rw [MvPolynomial.degreeOf_eq_sup]; exact Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s 0) hm
                have h1 : u 1 ≤ p.degreeOf 1 := by rw [MvPolynomial.degreeOf_eq_sup]; exact Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s 1) hm
                apply hu; ext i; fin_cases i
                · change u 0 = 0; omega
                · change u 1 = 0; omega
            have hc_ne0 : p.coeff 0 ≠ 0 := fun h0 => hp_irr.ne_zero (by rw [hp_const, h0, map_zero])
            exact hp_irr.not_isUnit (by rw [hp_const]; exact (isUnit_iff_ne_zero.mpr hc_ne0).map MvPolynomial.C)
          -- Now `q_gen ∣ toGen2 (coeff2 (coeff3 f m) r)` for ALL `m, r` ⇒ `emb2_gen q_gen ∣ toGen f`, contradicting `Irreducible f`!
          let emb2_gen : MvPolynomial (Fin 2) GenericField →+* GenJets :=
            (MvPolynomial.rename (fun i : Fin 2 => (⟨i.val, by omega⟩ : Fin 4))).toRingHom
          have hdvd_gen : emb2_gen q_gen ∣ toGen f := by
            have hf_dec : toGen f = ∑ m ∈ Finset.range (tf + 1),
                (∑ r ∈ Finset.range ((coeff3 f m).degreeOf 2 + 1),
                  emb2_gen (toGen2 (coeff2 (coeff3 f m) r)) * MvPolynomial.X (2 : Fin 4) ^ r) *
                MvPolynomial.X (3 : Fin 4) ^ m := by
              have hcomm (c : MvPolynomial (Fin 2) (Polynomial Geom)) :
                  toGen (liftLower (MvPolynomial.rename Fin.castSucc c)) = emb2_gen (toGen2 c) := by
                unfold toGen liftLower emb2_gen toGen2
                simp only [MvPolynomial.map_rename, MvPolynomial.rename_rename]; rfl
              conv_lhs => rw [row4_eq_sum_coeff3 f]
              rw [map_sum]
              refine Finset.sum_congr rfl fun m _ => ?_
              rw [map_mul, map_pow, show toGen (MvPolynomial.X (3 : Fin 4)) = MvPolynomial.X 3 from MvPolynomial.map_X _ _]
              congr 1
              conv_lhs => rw [row3_eq_sum_coeff2 (coeff3 f m)]
              unfold toGen liftLower; rw [map_sum, map_sum]
              refine Finset.sum_congr rfl fun r _ => ?_
              rw [map_mul, map_pow, map_mul, map_pow]
              have hcm : MvPolynomial.map (algebraMap (Polynomial Geom) GenericField) (MvPolynomial.rename Fin.castSucc (MvPolynomial.rename Fin.castSucc (coeff2 (coeff3 f m) r))) = emb2_gen (toGen2 (coeff2 (coeff3 f m) r)) := hcomm _
              rw [hcm, MvPolynomial.rename_X, MvPolynomial.map_X]; rfl
            rw [hf_dec]; refine Finset.dvd_sum fun m _ => dvd_mul_of_dvd_left (Finset.dvd_sum fun r _ => ?_) _
            exact dvd_mul_of_dvd_left (map_dvd emb2_gen (hq_dvd_all m r)) _
          -- `toGen f` is irreducible in `GenJets` (by `K1_13_6_3_6` / `clearDenom_irred_genToRow4`!),
          -- while `emb2_gen q_gen` is NOT a unit (`q_gen` irreducible ⇒ `totalDegree ≥ 1`) and has `(shape4 (emb2_gen q_gen)).t = 0 < (shape4 (toGen f)).t`!
          have hgen_irr : Irreducible (toGen f) := toGen_irreducible_of_irred hf ht1
          have hq_nu : ¬ IsUnit (emb2_gen q_gen) := by
            intro hu
            have htd : (emb2_gen q_gen).totalDegree = 0 := by
              obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp hu
              have hv0 : v ≠ 0 := fun h0 => one_ne_zero (by rw [← hv, h0, mul_zero])
              have h1 := shape4_mul_eq (k := GenericField) hu.ne_zero hv0; rw [hv] at h1
              have h0b : (shape4 (1 : GenJets)).b = 0 := by simp [shape4]
              have := h1.1; change _ = (emb2_gen q_gen).totalDegree + _ at this; omega
            have htd_q : q_gen.totalDegree = 0 := by
              have hinj : Function.Injective (fun i : Fin 2 => (⟨i.val, by omega⟩ : Fin 4)) := fun a b h => Fin.ext (by simpa using congrArg Fin.val h)
              have := MvPolynomial.weightedTotalDegree_rename_of_injective (w := (1 : Fin 4 → ℕ)) hinj (P := q_gen)
              simp only [MvPolynomial.weightedTotalDegree_one] at this
              have hw1 : (1 : Fin 4 → ℕ) ∘ (fun i : Fin 2 => (⟨i.val, by omega⟩ : Fin 4)) = (1 : Fin 2 → ℕ) := rfl
              rw [hw1, MvPolynomial.weightedTotalDegree_one] at this
              change (emb2_gen q_gen).totalDegree = q_gen.totalDegree at this; omega
            have hc := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp htd_q
            exact hq_irr.not_isUnit (by rw [hc]; exact (isUnit_iff_ne_zero.mpr (fun h0 => hq_irr.ne_zero (by rw [hc, h0, map_zero]))).map MvPolynomial.C)
          obtain ⟨R, hR⟩ := hdvd_gen
          rcases hgen_irr.isUnit_or_isUnit hR with h1 | h2
          · exact hq_nu h1
          · -- `R` is a unit (`C c`), so `(shape4 (toGen f)).t = (shape4 (emb2_gen q_gen)).t = 0`, contradicting `1 ≤ (shape f).t`!
            have hR0 : R ≠ 0 := h2.ne_zero
            have hRt : (shape4 R).t = 0 := by
              obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp h2
              have hv0 : v ≠ 0 := fun h0 => one_ne_zero (by rw [← hv, h0, mul_zero])
              have h1 := shape4_mul_eq (k := GenericField) hR0 hv0; rw [hv] at h1
              have h0t : (shape4 (1 : GenJets)).t = 0 := by simp [shape4]
              have := h1.2.2; omega
            have hqt : (shape4 (emb2_gen q_gen)).t = 0 := by
              change (MvPolynomial.rename (fun i : Fin 2 => (⟨i.val, by omega⟩ : Fin 4)) q_gen).degreeOf 3 = 0
              rw [MvPolynomial.degreeOf_eq_sup]; apply Nat.eq_zero_of_le_zero; refine Finset.sup_le fun u hu => ?_
              have him : u ∈ Finset.image (Finsupp.mapDomain (fun i : Fin 2 => (⟨i.val, by omega⟩ : Fin 4))) q_gen.support := by
                rwa [← MvPolynomial.support_rename_of_injective (fun a b h => Fin.ext (by simpa using congrArg Fin.val h))]
              obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp him
              have h3 : (Finsupp.mapDomain (fun i : Fin 2 => (⟨i.val, by omega⟩ : Fin 4)) v) 3 = 0 := by
                rw [Finsupp.mapDomain_notin_range]; rintro ⟨i, hi⟩; have hi2 := i.isLt; have hv := congrArg Fin.val hi; dsimp only at hv; omega
              exact h3.le
            have hsh := shape4_mul_eq (show emb2_gen q_gen ≠ 0 from fun h0 => by rw [h0, zero_mul] at hR; exact hgen_irr.ne_zero hR) hR0
            rw [← hR] at hsh
            have hft : (shape4 (toGen f)).t = (shape f).t := by
              change (MvPolynomial.map (algebraMap (Polynomial Geom) GenericField) f).degreeOf 3 = f.degreeOf 3
              exact MvPolynomial.degreeOf_map_of_injective (IsFractionRing.injective (Polynomial Geom) GenericField) f 3
            have : (shape4 (toGen f)).t = 0 := by have := hsh.2.2; omega
            omega
        -- Now build `v ∈ Q` coprime to `u0` via prime avoidance over the infinite field `GeoField`!
        let Facs : Finset (MvPolynomial (Fin 2) GeoField) := (UniqueFactorizationMonoid.factors u0).toFinset
        have hfac_ex : ∀ p ∈ Facs, ∃ w_p : MvPolynomial (Fin 2) GeoField, w_p ∈ Q ∧ ¬ p ∣ w_p := fun p hp => by
          have hp_irr := UniqueFactorizationMonoid.irreducible_of_factor p (Multiset.mem_toFinset.mp hp)
          obtain ⟨m, r, hnd⟩ := hno_common p hp_irr
          exact ⟨toGeo2 (coeff2 (coeff3 f m) r), hrow2_in m r, hnd⟩
        choose w_p hwQ hnd_p using hfac_ex
        -- By prime avoidance (`Ideal.subset_union_prime` / induction on `Facs` over infinite field `GeoField`!),
        -- there exists a `GeoField`-linear combination `v` of `{w_p | p ∈ Facs}` with `¬ p ∣ v` for ALL `p ∈ Facs`!
        have hcomb : ∀ (S : Finset (MvPolynomial (Fin 2) GeoField)), S ⊆ Facs →
            ∃ v ∈ Q, ∀ p ∈ S, ¬ p ∣ v := by
          intro S; induction S using Finset.induction with
          | empty => intro _; exact ⟨0, Q.zero_mem, fun _ h => (Finset.notMem_empty _ h).elim⟩
          | @insert q S hqS ih =>
            intro hsub
            obtain ⟨v0, hv0Q, hv0_nd⟩ := ih ((Finset.subset_insert _ _).trans hsub)
            have hqF : q ∈ Facs := hsub (Finset.mem_insert_self _ _)
            -- Find `c : GeoField` such that `v := v0 + C c * w_p q hqF` is not divisible by `q` or any `p ∈ S`!
            -- For each `p ∈ insert q S`, AT MOST ONE `c : GeoField` can make `p ∣ v0 + C c * w_p q hqF`!
            -- (Because if `p ∣ v0 + C c₁ * w` and `p ∣ v0 + C c₂ * w` with `c₁ ≠ c₂`, then `p ∣ C (c₁ - c₂) * w` ⇒ `p ∣ w`,
            --  and for `p ∈ S`, `p ∤ v0` already forces at most one `c` (if `p ∣ w` then `c` is arbitrary, if `p ∤ w` then at most one `c`!)!)
            let bad (p : MvPolynomial (Fin 2) GeoField) (c : GeoField) : Prop := p ∣ v0 + MvPolynomial.C c * w_p q hqF
            have hbad_sub (p : MvPolynomial (Fin 2) GeoField) (hp : p ∈ insert q S) :
                Set.Subsingleton {c : GeoField | bad p c} := by
              intro c1 hc1 c2 hc2
              by_contra hne
              have hd_diff : p ∣ MvPolynomial.C (c1 - c2) * w_p q hqF := by
                have h1 := dvd_sub hc1 hc2
                rwa [show (v0 + MvPolynomial.C c1 * w_p q hqF) - (v0 + MvPolynomial.C c2 * w_p q hqF) =
                  MvPolynomial.C (c1 - c2) * w_p q hqF by rw [map_sub]; ring] at h1
              have hu_c : IsUnit (MvPolynomial.C (c1 - c2) : MvPolynomial (Fin 2) GeoField) :=
                (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne)).map MvPolynomial.C
              have hp_w : p ∣ w_p q hqF := hu_c.dvd_mul_left.mp hd_diff
              rcases Finset.mem_insert.mp hp with rfl | hpS
              · exact hnd_p p hqF hp_w
              · have hp_v0 : p ∣ v0 := by
                  have h2 := dvd_sub hc1 (dvd_mul_of_dvd_right hp_w (MvPolynomial.C c1))
                  rwa [add_sub_cancel_right] at h2
                exact hv0_nd p hpS hp_v0
            have hfin : (⋃ p ∈ (insert q S : Finset _), {c : GeoField | bad p c}).Finite :=
              (Finset.finite_toSet _).biUnion fun p hp => (hbad_sub p hp).finite
            have hinf : (Set.univ : Set GeoField).Infinite := Set.infinite_univ
            obtain ⟨c, _, hc_not⟩ := (hinf.diff hfin).nonempty
            refine ⟨v0 + MvPolynomial.C c * w_p q hqF, Q.add_mem hv0Q (Ideal.mul_mem_left Q _ (hwQ q hqF)), fun p hp hpd => ?_⟩
            exact hc_not (Set.mem_biUnion hp hpd)
        obtain ⟨v, hvQ, hv_nd⟩ := hcomb Facs (Finset.Subset.refl Facs)
        refine ⟨v, hvQ, ?_⟩
        -- `IsRelPrime u0 v`: any common divisor `d` has no irreducible factor (every irreducible factor of `u0` is associated to some `p ∈ Facs`)!
        intro d hd1 hd2
        by_contra hnu
        have hd0 : d ≠ 0 := fun h0 => hu_top_ne (zero_dvd_iff.mp (h0 ▸ hd1))
        obtain ⟨p0, hp0_irr, hp0_dvd⟩ : ∃ p0, Irreducible p0 ∧ p0 ∣ d := by
          have hf_ne : UniqueFactorizationMonoid.factors d ≠ 0 := fun h0 => hnu (by
            obtain ⟨c, hc⟩ := UniqueFactorizationMonoid.factors_prod hd0
            rw [h0, Multiset.prod_zero, one_mul] at hc; rw [← hc]; exact c.isUnit)
          obtain ⟨p0, hp0m⟩ := Multiset.exists_mem_of_ne_zero hf_ne
          exact ⟨p0, UniqueFactorizationMonoid.irreducible_of_factor p0 hp0m, UniqueFactorizationMonoid.dvd_of_mem_factors hp0m⟩
        obtain ⟨p, hpm, hass⟩ := UniqueFactorizationMonoid.exists_mem_factors_of_dvd hu_top_ne hp0_irr (hp0_dvd.trans hd1)
        exact hv_nd p (Multiset.mem_toFinset.mpr hpm) (hass.symm.dvd.trans (hp0_dvd.trans hd2))
      obtain ⟨v, hvQ, hrel⟩ := hex_coprime
      exact card_le_one_of_coprime_row2_hit hm P hPp hhit hrel hu0Q hvQ


end

end Koala6978.Jet4.Subcase2bSing
